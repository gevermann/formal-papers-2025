module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter A. Perry, "The modified
   Novikov-Veslov Equation and the Inverse Scattering Transform", arXiv:2511.20579,
   https://arxiv.org/abs/2511.20579. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20579.ScatteringMaps
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.Circle.Reciprocal


/-!
# Cubic Born Counterexample for Lemma 3.1(iii)

This module constructs an explicit complex-valued smooth compactly supported Schwartz potential
$w \in \mathcal{S}(\mathbb{C}, \mathbb{C})$ establishing that the cubic Born discrepancy
between $\mathcal{R}(\overline{u})(0)$ and $\overline{\mathcal{R}(u)(0)}$ for $u = 2w$ in
Section 3, Lemma 3.1(iii) (`\label{lemma:R.map}`, line 229 of `arXiv:2511.20579v1`) is nonzero
in general.
-/

namespace Papers.arxiv_2511_20579

open Complex MeasureTheory Metric Filter Topology
open scoped ContDiff SchwartzMap

private noncomputable def radialBumpSchwartz (rInSq rOutSq : ℝ)
    (hIn : 0 < rInSq) (hOut : rInSq < rOutSq) : 𝓢(ℂ, ℂ) :=
  let b : ContDiffBump (0 : ℝ) := ⟨rInSq, rOutSq, hIn, hOut⟩
  let f : ℂ → ℝ := fun z ↦ b (Complex.normSq z)
  have hnsq_cd : ContDiff ℝ ∞ Complex.normSq := by
    have heq : Complex.normSq = fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2 := by
      ext z; simp [Complex.normSq_apply, sq]
    rw [heq]
    exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  have hcs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℂ) (max rOutSq 1)) ?_
    intro z hz
    rw [Function.mem_support] at hz
    rw [mem_closedBall, dist_zero_right]
    by_contra hlt
    rw [not_le] at hlt
    have h1_le : 1 ≤ ‖z‖ := (le_max_right rOutSq 1).trans hlt.le
    have hr_le : rOutSq ≤ ‖z‖ := (le_max_left rOutSq 1).trans hlt.le
    have hnsq_ge : rOutSq ≤ Complex.normSq z := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith
    have hb0 : b (Complex.normSq z) = 0 :=
      b.zero_of_le_dist (by simpa [dist_zero_right, Real.norm_of_nonneg (Complex.normSq_nonneg z)]
        using hnsq_ge)
    exact hz hb0
  (hcs.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (b.contDiff.comp hnsq_cd))

private theorem radialBumpSchwartz_apply (rInSq rOutSq : ℝ)
    (hIn : 0 < rInSq) (hOut : rInSq < rOutSq) (z : ℂ) :
    radialBumpSchwartz rInSq rOutSq hIn hOut z =
      ((⟨rInSq, rOutSq, hIn, hOut⟩ : ContDiffBump (0 : ℝ)) (Complex.normSq z) : ℂ) :=
  rfl

private theorem radialBumpSchwartz_one_of_norm_le (rInSq rOutSq : ℝ)
    (hIn : 0 < rInSq) (hOut : rInSq < rOutSq) {z : ℂ} (hz : ‖z‖ ^ 2 ≤ rInSq) :
    radialBumpSchwartz rInSq rOutSq hIn hOut z = 1 := by
  rw [radialBumpSchwartz_apply]
  have hmem : Complex.normSq z ∈ closedBall (0 : ℝ) rInSq := by
    rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (Complex.normSq_nonneg z),
      Complex.normSq_eq_norm_sq]
    exact hz
  have h1 : (⟨rInSq, rOutSq, hIn, hOut⟩ : ContDiffBump (0 : ℝ)) (Complex.normSq z) = 1 :=
    ContDiffBump.one_of_mem_closedBall _ hmem
  rw [h1, Complex.ofReal_one]

private theorem radialBumpSchwartz_zero_of_le_norm_sq (rInSq rOutSq : ℝ)
    (hIn : 0 < rInSq) (hOut : rInSq < rOutSq) {z : ℂ} (hz : rOutSq ≤ ‖z‖ ^ 2) :
    radialBumpSchwartz rInSq rOutSq hIn hOut z = 0 := by
  rw [radialBumpSchwartz_apply]
  have hdist : rOutSq ≤ dist (Complex.normSq z) (0 : ℝ) := by
    rw [dist_zero_right, Real.norm_of_nonneg (Complex.normSq_nonneg z),
      Complex.normSq_eq_norm_sq]
    exact hz
  have h0 : (⟨rInSq, rOutSq, hIn, hOut⟩ : ContDiffBump (0 : ℝ)) (Complex.normSq z) = 0 :=
    ContDiffBump.zero_of_le_dist _ hdist
  rw [h0, Complex.ofReal_zero]

private theorem radialBumpSchwartz_re_nonneg (rInSq rOutSq : ℝ)
    (hIn : 0 < rInSq) (hOut : rInSq < rOutSq) (z : ℂ) :
    0 ≤ (radialBumpSchwartz rInSq rOutSq hIn hOut z).re := by
  rw [radialBumpSchwartz_apply, Complex.ofReal_re]
  exact ContDiffBump.nonneg _

private theorem radialBumpSchwartz_conj (rInSq rOutSq : ℝ)
    (hIn : 0 < rInSq) (hOut : rInSq < rOutSq) :
    SchwartzMap.conjSchwartz (radialBumpSchwartz rInSq rOutSq hIn hOut) =
      radialBumpSchwartz rInSq rOutSq hIn hOut := by
  ext z
  rw [SchwartzMap.conjSchwartz_apply, radialBumpSchwartz_apply, Complex.conj_ofReal]

private theorem integral_inv_conjWirtingerDeriv_of_zero (f : 𝓢(ℂ, ℂ)) (hf0 : f 0 = 0) :
    ∫ z : ℂ, z⁻¹ * (SchwartzMap.conjWirtingerDerivCLM ℂ f z) = 0 := by
  have hct := SchwartzMap.cauchyTransform_conjWirtingerDeriv f 0
  rw [hf0] at hct
  simp only [TauCeti.cauchyTransform_apply, smul_eq_mul] at hct
  have hrew : (fun z : ℂ ↦ ((0 : ℂ) - z)⁻¹ * SchwartzMap.conjWirtingerDerivCLM ℂ f z) =
      fun z : ℂ ↦ -(z⁻¹ * SchwartzMap.conjWirtingerDerivCLM ℂ f z) := by
    funext z; simp [inv_neg]
  rw [hrew, integral_neg] at hct
  have hneg0 := (mul_eq_zero.mp hct).resolve_left
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  exact neg_eq_zero.mp hneg0

private theorem integral_conj_inv_wirtingerDeriv_of_zero (f : 𝓢(ℂ, ℂ)) (hf0 : f 0 = 0) :
    ∫ z : ℂ, (starRingEnd ℂ z)⁻¹ * (SchwartzMap.wirtingerDerivCLM ℂ f z) = 0 := by
  have hct := SchwartzMap.conjCauchyTransform_wirtingerDeriv f 0
  rw [hf0] at hct
  simp only [Complex.conjCauchyTransform_apply] at hct
  have hrew : (fun z : ℂ ↦ (starRingEnd ℂ ((0 : ℂ) - z))⁻¹ * SchwartzMap.wirtingerDerivCLM ℂ f z) =
      fun z : ℂ ↦ -((starRingEnd ℂ z)⁻¹ * SchwartzMap.wirtingerDerivCLM ℂ f z) := by
    funext z; simp [inv_neg]
  rw [hrew, integral_neg] at hct
  have hneg0 := (mul_eq_zero.mp hct).resolve_left
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  exact neg_eq_zero.mp hneg0

private theorem integral_conjWirtingerDeriv_wirtingerDeriv_mul_normSq (χ : 𝓢(ℂ, ℂ)) :
    ∫ z : ℂ,
      (SchwartzMap.conjWirtingerDerivCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ χ) z) *
        ((‖z‖ ^ 2 : ℝ) : ℂ) =
      ∫ z : ℂ, χ z := by
  let idC : ℂ → ℂ := fun z ↦ z
  have hidC : idC.HasTemperateGrowth := (ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth
  let nsqC : ℂ → ℂ := fun z ↦ z * starRingEnd ℂ z
  have hnsqC_tg : nsqC.HasTemperateGrowth :=
    (ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth.mul
      Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth
  have hnsqC_eq : ∀ z : ℂ, nsqC z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    dsimp only [nsqC]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  let dχ : 𝓢(ℂ, ℂ) := SchwartzMap.wirtingerDerivCLM ℂ χ
  let ddχ : 𝓢(ℂ, ℂ) := SchwartzMap.conjWirtingerDerivCLM ℂ dχ
  let g₁ : 𝓢(ℂ, ℂ) := SchwartzMap.smulLeftCLM ℂ idC (SchwartzMap.smulLeftCLM ℂ nsqC dχ)
  have hg₁0 : g₁ 0 = 0 := by
    dsimp only [g₁]
    rw [SchwartzMap.smulLeftCLM_apply_apply hidC]
    simp [idC]
  have hg₁_dbar : ∀ z : ℂ, z ≠ 0 →
      z⁻¹ * SchwartzMap.conjWirtingerDerivCLM ℂ g₁ z = z * dχ z + ddχ z * nsqC z := by
    intro z hz
    let p : ℂ → ℂ := fun w ↦ w ^ 2 * starRingEnd ℂ w
    have hp_eq : (g₁ : ℂ → ℂ) = fun w ↦ p w * (dχ : ℂ → ℂ) w := by
      funext w
      dsimp only [g₁, p, idC, nsqC]
      rw [SchwartzMap.smulLeftCLM_apply_apply hidC,
        SchwartzMap.smulLeftCLM_apply_apply hnsqC_tg, smul_eq_mul, smul_eq_mul]
      ring
    have hfd_id : HasFDerivAt (fun w : ℂ ↦ w) (ContinuousLinearMap.id ℝ ℂ) z :=
      (ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
    have hfd_sq : HasFDerivAt (fun w : ℂ ↦ w ^ 2)
        (z • ContinuousLinearMap.id ℝ ℂ + z • ContinuousLinearMap.id ℝ ℂ) z := by
      rw [show (fun w : ℂ ↦ w ^ 2) = (fun w : ℂ ↦ w) * (fun w : ℂ ↦ w) from funext sq]
      exact hfd_id.mul hfd_id
    have hfd_p : HasFDerivAt p
        ((z ^ 2) • Complex.conjCLE.toContinuousLinearMap +
          (starRingEnd ℂ z) •
            (z • ContinuousLinearMap.id ℝ ℂ + z • ContinuousLinearMap.id ℝ ℂ)) z :=
      hfd_sq.mul Complex.conjCLE.hasFDerivAt
    have hfd_d : HasFDerivAt (dχ : ℂ → ℂ) (fderiv ℝ (dχ : ℂ → ℂ) z) z :=
      (((dχ.smooth ⊤).differentiable (by simp)).differentiableAt).hasFDerivAt
    have hfd_g₁ : HasFDerivAt (g₁ : ℂ → ℂ)
        ((p z) • fderiv ℝ (dχ : ℂ → ℂ) z +
          (dχ z) • ((z ^ 2) • Complex.conjCLE.toContinuousLinearMap +
            (starRingEnd ℂ z) •
              (z • ContinuousLinearMap.id ℝ ℂ + z • ContinuousLinearMap.id ℝ ℂ))) z := by
      rw [hp_eq]
      exact hfd_p.mul hfd_d
    rw [SchwartzMap.conjWirtingerDerivCLM_apply, TauCeti.conjWirtingerDeriv_apply, hfd_g₁.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, Complex.conj_I, map_one, smul_eq_mul, mul_one, p, nsqC]
    have hdbar_ddχ : (2 : ℂ)⁻¹ *
        (fderiv ℝ (dχ : ℂ → ℂ) z 1 + Complex.I * fderiv ℝ (dχ : ℂ → ℂ) z Complex.I) = ddχ z := by
      dsimp only [ddχ]
      rw [SchwartzMap.conjWirtingerDerivCLM_apply, TauCeti.conjWirtingerDeriv_apply]
      simp [smul_eq_mul]
    have hcalc : (2 : ℂ)⁻¹ *
        ((z ^ 2 * starRingEnd ℂ z * fderiv ℝ (dχ : ℂ → ℂ) z 1 +
          dχ z * (z ^ 2 * 1 + starRingEnd ℂ z * (z * 1 + z * 1))) +
         Complex.I *
          (z ^ 2 * starRingEnd ℂ z * fderiv ℝ (dχ : ℂ → ℂ) z Complex.I +
            dχ z * (z ^ 2 * -Complex.I + starRingEnd ℂ z * (z * Complex.I + z * Complex.I)))) =
        z ^ 2 * dχ z +
          (z ^ 2 * starRingEnd ℂ z) *
            ((2 : ℂ)⁻¹ *
              (fderiv ℝ (dχ : ℂ → ℂ) z 1 + Complex.I * fderiv ℝ (dχ : ℂ → ℂ) z Complex.I)) := by
      linear_combination
        (2 : ℂ)⁻¹ * (2 * z * starRingEnd ℂ z - z ^ 2) * (dχ z) * Complex.I_sq
    simp only [mul_one] at hcalc
    rw [hcalc, hdbar_ddχ]
    calc z⁻¹ * (z ^ 2 * dχ z + z ^ 2 * starRingEnd ℂ z * ddχ z)
        = (z⁻¹ * z) * (z * dχ z + ddχ z * (z * starRingEnd ℂ z)) := by ring
      _ = z * dχ z + ddχ z * (z * starRingEnd ℂ z) := by rw [inv_mul_cancel₀ hz, one_mul]
  have hint_g₁ := integral_inv_conjWirtingerDeriv_of_zero g₁ hg₁0
  have hae_g₁ : (fun z : ℂ ↦ z⁻¹ * SchwartzMap.conjWirtingerDerivCLM ℂ g₁ z) =ᵐ[volume]
      fun z : ℂ ↦ z * dχ z + ddχ z * nsqC z := by
    filter_upwards [volume.ae_ne 0] with z hz
    exact hg₁_dbar z hz
  rw [integral_congr_ae hae_g₁] at hint_g₁
  have hint_zd : Integrable (fun z : ℂ ↦ z * dχ z) volume := by
    have hrew : (fun z : ℂ ↦ z * dχ z) = (SchwartzMap.smulLeftCLM ℂ idC dχ : ℂ → ℂ) := by
      ext z; rw [SchwartzMap.smulLeftCLM_apply_apply hidC, smul_eq_mul]
    rw [hrew]
    exact (SchwartzMap.smulLeftCLM ℂ idC dχ).integrable
  have hint_ddn : Integrable (fun z : ℂ ↦ ddχ z * nsqC z) volume := by
    have hrew : (fun z : ℂ ↦ ddχ z * nsqC z) = (SchwartzMap.smulLeftCLM ℂ nsqC ddχ : ℂ → ℂ) := by
      ext z; rw [SchwartzMap.smulLeftCLM_apply_apply hnsqC_tg, smul_eq_mul]; ring
    rw [hrew]
    exact (SchwartzMap.smulLeftCLM ℂ nsqC ddχ).integrable
  rw [integral_add hint_zd hint_ddn] at hint_g₁
  let g₂ : 𝓢(ℂ, ℂ) := SchwartzMap.smulLeftCLM ℂ nsqC χ
  have hg₂0 : g₂ 0 = 0 := by
    dsimp only [g₂]
    rw [SchwartzMap.smulLeftCLM_apply_apply hnsqC_tg]
    simp [nsqC]
  have hg₂_d : ∀ z : ℂ, z ≠ 0 →
      (starRingEnd ℂ z)⁻¹ * SchwartzMap.wirtingerDerivCLM ℂ g₂ z = χ z + z * dχ z := by
    intro z hz
    have hcz : starRingEnd ℂ z ≠ 0 := by simpa using hz
    have hp_eq : (g₂ : ℂ → ℂ) = fun w ↦ nsqC w * (χ : ℂ → ℂ) w := by
      funext w
      dsimp only [g₂]
      rw [SchwartzMap.smulLeftCLM_apply_apply hnsqC_tg, smul_eq_mul]
    have hfd_χ : HasFDerivAt (χ : ℂ → ℂ) (fderiv ℝ (χ : ℂ → ℂ) z) z :=
      (((χ.smooth ⊤).differentiable (by simp)).differentiableAt).hasFDerivAt
    have hfd_g₂ : HasFDerivAt (g₂ : ℂ → ℂ)
        ((nsqC z) • fderiv ℝ (χ : ℂ → ℂ) z +
          (χ z) • (z • Complex.conjCLE.toContinuousLinearMap +
            (starRingEnd ℂ z) • ContinuousLinearMap.id ℝ ℂ)) z := by
      rw [hp_eq]
      exact ((ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.mul Complex.conjCLE.hasFDerivAt).mul hfd_χ
    rw [SchwartzMap.wirtingerDerivCLM_apply, TauCeti.wirtingerDeriv_apply, hfd_g₂.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, Complex.conj_I, map_one, smul_eq_mul, mul_one, nsqC]
    have hd_χ : (2 : ℂ)⁻¹ *
        (fderiv ℝ (χ : ℂ → ℂ) z 1 - Complex.I * fderiv ℝ (χ : ℂ → ℂ) z Complex.I) = dχ z := by
      dsimp only [dχ]
      rw [SchwartzMap.wirtingerDerivCLM_apply, TauCeti.wirtingerDeriv_apply]
      simp [smul_eq_mul]
    have hcalc : (2 : ℂ)⁻¹ *
        ((z * starRingEnd ℂ z * fderiv ℝ (χ : ℂ → ℂ) z 1 +
          χ z * (z * 1 + starRingEnd ℂ z * 1)) -
         Complex.I *
          (z * starRingEnd ℂ z * fderiv ℝ (χ : ℂ → ℂ) z Complex.I +
            χ z * (z * -Complex.I + starRingEnd ℂ z * Complex.I))) =
        starRingEnd ℂ z * χ z +
          (z * starRingEnd ℂ z) *
            ((2 : ℂ)⁻¹ *
              (fderiv ℝ (χ : ℂ → ℂ) z 1 - Complex.I * fderiv ℝ (χ : ℂ → ℂ) z Complex.I)) := by
      linear_combination
        -(2 : ℂ)⁻¹ * (starRingEnd ℂ z - z) * (χ z) * Complex.I_sq
    simp only [mul_one] at hcalc
    rw [hcalc, hd_χ]
    calc (starRingEnd ℂ z)⁻¹ * (starRingEnd ℂ z * χ z + z * starRingEnd ℂ z * dχ z)
        = ((starRingEnd ℂ z)⁻¹ * starRingEnd ℂ z) * (χ z + z * dχ z) := by ring
      _ = χ z + z * dχ z := by rw [inv_mul_cancel₀ hcz, one_mul]
  have hint_g₂ := integral_conj_inv_wirtingerDeriv_of_zero g₂ hg₂0
  have hae_g₂ : (fun z : ℂ ↦ (starRingEnd ℂ z)⁻¹ * SchwartzMap.wirtingerDerivCLM ℂ g₂ z) =ᵐ[volume]
      fun z : ℂ ↦ χ z + z * dχ z := by
    filter_upwards [volume.ae_ne 0] with z hz
    exact hg₂_d z hz
  rw [integral_congr_ae hae_g₂, integral_add χ.integrable hint_zd] at hint_g₂
  have hrew_nsq : (fun z : ℂ ↦ ddχ z * ((‖z‖ ^ 2 : ℝ) : ℂ)) =
      fun z : ℂ ↦ ddχ z * nsqC z := by
    funext z; rw [hnsqC_eq]
  change ∫ z : ℂ, ddχ z * ((‖z‖ ^ 2 : ℝ) : ℂ) = ∫ z : ℂ, χ z
  rw [hrew_nsq]
  linear_combination hint_g₁ - hint_g₂

public noncomputable section

/-- **Counterexample for Lemma 3.1(iii) (`\label{lemma:R.map}`, line 229)**:
for complex Schwartz potential $u = 2w \in \mathcal{S}(\mathbb{C}, \mathbb{C})$, the cubic
Born discrepancy at $k = 0$ between $\mathcal{R}(\overline{u})(0)$ and
$\overline{\mathcal{R}(u)(0)}$,
$$\frac{2}{\pi}\int_{\mathbb{C}} \overline{w(z)}\bigl((\partial^{-1}\overline{w})(z)
  (\overline{\partial}^{-1}w)(z) - (\overline{\partial}^{-1}\overline{w})(z)
  (\partial^{-1}w)(z)\bigr)\,dA(z),$$
is nonzero in general. -/
theorem errata_lemmaRmap_conj_counterexample :
    ∃ w : 𝓢(ℂ, ℂ),
      (2 / (Real.pi : ℂ)) * ∫ z : ℂ,
        starRingEnd ℂ (w z) *
          (dInv (SchwartzMap.conjSchwartz w) z * dbarInv w z -
           dbarInv (SchwartzMap.conjSchwartz w) z * dInv w z) ≠ 0 := by
  let ζ₈ : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I)
  have hζ₈_mul_conj : ζ₈ * starRingEnd ℂ ζ₈ = 1 := by
    dsimp only [ζ₈]
    simp only [map_mul, map_inv₀, Complex.conj_ofReal, map_add, map_one, Complex.conj_I]
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    calc (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I)) *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 - Complex.I))
        = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2)⁻¹ * (1 - Complex.I ^ 2) := by ring
      _ = 1 := by rw [hsq2, Complex.I_sq]; norm_num
  have hζ₈_sq : ζ₈ ^ 2 = Complex.I := by
    dsimp only [ζ₈]
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    calc (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I)) ^ 2
        = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2)⁻¹ * (1 + 2 * Complex.I + Complex.I ^ 2) := by ring
      _ = Complex.I := by rw [hsq2, Complex.I_sq]; ring
  have hζ₈_four : ζ₈ ^ 4 = -1 := by
    calc ζ₈ ^ 4 = (ζ₈ ^ 2) ^ 2 := by ring
      _ = Complex.I ^ 2 := by rw [hζ₈_sq]
      _ = -1 := Complex.I_sq
  have hζ₈_norm : ‖ζ₈‖ = 1 := by
    have hnsq : Complex.normSq ζ₈ = 1 := by
      have hc : (Complex.normSq ζ₈ : ℂ) = 1 := by
        rw [← Complex.mul_conj ζ₈, hζ₈_mul_conj]
      exact Complex.ofReal_injective hc
    have h1 : ‖ζ₈‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, hnsq]
    nlinarith [norm_nonneg ζ₈]
  let rot8 : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z ↦ ζ₈ * z
      invFun := fun z ↦ starRingEnd ℂ ζ₈ * z
      left_inv := fun z ↦ by
        calc starRingEnd ℂ ζ₈ * (ζ₈ * z) = (ζ₈ * starRingEnd ℂ ζ₈) * z := by ring
          _ = z := by rw [hζ₈_mul_conj, one_mul]
      right_inv := fun z ↦ by
        calc ζ₈ * (starRingEnd ℂ ζ₈ * z) = (ζ₈ * starRingEnd ℂ ζ₈) * z := by ring
          _ = z := by rw [hζ₈_mul_conj, one_mul]
      map_add' := fun x y ↦ mul_add ζ₈ x y
      map_smul' := fun r x ↦ by
        simp only [Complex.real_smul, RingHom.id_apply]; ring
      norm_map' := fun z ↦ by simp [hζ₈_norm] }
  let rotME : ℂ ≃ᵐ ℂ := rot8.toHomeomorph.toMeasurableEquiv
  have hrotME_mp : MeasurePreserving rotME volume volume := rot8.measurePreserving
  let idC : ℂ → ℂ := fun z ↦ z
  have hidC : idC.HasTemperateGrowth := (ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth
  let η : 𝓢(ℂ, ℂ) := radialBumpSchwartz 1 4 zero_lt_one (by norm_num)
  let zη : 𝓢(ℂ, ℂ) := SchwartzMap.smulLeftCLM ℂ idC η
  let w₁ : 𝓢(ℂ, ℂ) := SchwartzMap.conjWirtingerDerivCLM ℂ zη
  have hdbar_w₁ : dbarInv w₁ = (zη : ℂ → ℂ) := by
    ext z
    exact SchwartzMap.cauchyTransform_conjWirtingerDeriv zη z
  have hd_conj_w₁ : dInv (SchwartzMap.conjSchwartz w₁) =
      (SchwartzMap.conjSchwartz zη : ℂ → ℂ) := by
    ext z
    rw [dInv_apply, ← starRingEnd_self_apply (Complex.conjCauchyTransform _ z),
      Complex.conj_conjCauchyTransform]
    simp only [TauCeti.cauchyTransform_apply, smul_eq_mul,
      SchwartzMap.conjSchwartz_apply, starRingEnd_self_apply]
    have hdbar_eq : ((Real.pi : ℂ)⁻¹ * ∫ ζ : ℂ, (z - ζ)⁻¹ * w₁ ζ) = dbarInv w₁ z := by
      simp only [dbarInv_apply, TauCeti.cauchyTransform_apply, smul_eq_mul]
    rw [hdbar_eq, hdbar_w₁]
  let h : ℂ → ℂ := dInv w₁
  have hw₁_rot : ∀ z : ℂ, w₁ (ζ₈ * z) = ζ₈ ^ 2 * w₁ z := by
    intro z
    have hη_rot : (fun ζ : ℂ ↦ η (ζ₈ * ζ)) = (η : ℂ → ℂ) := by
      ext ζ
      simp only [η, radialBumpSchwartz_apply, Complex.normSq_mul]
      have hnsq : Complex.normSq ζ₈ = 1 := by
        have hc : (Complex.normSq ζ₈ : ℂ) = 1 := by rw [← Complex.mul_conj ζ₈, hζ₈_mul_conj]
        exact Complex.ofReal_injective hc
      rw [hnsq, one_mul]
    have hzη_rot : (fun ζ : ℂ ↦ zη (ζ₈ * ζ)) = fun ζ : ℂ ↦ ζ₈ * zη ζ := by
      ext ζ
      rw [SchwartzMap.smulLeftCLM_apply_apply hidC, SchwartzMap.smulLeftCLM_apply_apply hidC,
        smul_eq_mul, smul_eq_mul, congrFun hη_rot ζ]
      dsimp only [idC]
      ring
    rw [SchwartzMap.conjWirtingerDerivCLM_apply, SchwartzMap.conjWirtingerDerivCLM_apply,
      TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply]
    have hd : DifferentiableAt ℝ (zη : ℂ → ℂ) (ζ₈ * z) :=
      ((zη.smooth ⊤).differentiable (by simp)).differentiableAt
    let rotCLM : ℂ →L[ℝ] ℂ := rot8.toContinuousLinearEquiv.toContinuousLinearMap
    have hcomp : HasFDerivAt (fun ζ : ℂ ↦ zη (ζ₈ * ζ))
        ((fderiv ℝ (zη : ℂ → ℂ) (ζ₈ * z)).comp rotCLM) z :=
      hd.hasFDerivAt.comp z rotCLM.hasFDerivAt
    rw [hzη_rot] at hcomp
    have hmul : HasFDerivAt (fun ζ : ℂ ↦ ζ₈ * zη ζ)
        (rotCLM.comp (fderiv ℝ (zη : ℂ → ℂ) z)) z :=
      rotCLM.hasFDerivAt.comp z
        (((zη.smooth ⊤).differentiable (by simp)).differentiableAt).hasFDerivAt
    have hfeq := hcomp.unique hmul
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) hfeq
    have hI := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L Complex.I) hfeq
    have hrot_apply : ∀ v : ℂ, rotCLM v = ζ₈ * v := fun _ ↦ rfl
    simp only [ContinuousLinearMap.comp_apply, hrot_apply, mul_one] at h1 hI
    let c : ℝ := (Real.sqrt 2)⁻¹
    have hζ₈_decomp : ζ₈ = c • (1 : ℂ) + c • Complex.I := by
      simp only [Complex.real_smul, mul_one]
      dsimp only [ζ₈, c]
      rw [Complex.ofReal_inv]
      ring
    have hζ₈I_decomp : ζ₈ * Complex.I = (-c) • (1 : ℂ) + c • Complex.I := by
      simp only [Complex.real_smul, Complex.ofReal_neg, mul_one]
      dsimp only [ζ₈, c]
      rw [Complex.ofReal_inv]
      linear_combination ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I_sq
    conv_lhs at h1 => rw [hζ₈_decomp]
    rw [map_add, map_smul, map_smul] at h1
    conv_lhs at hI => rw [hζ₈I_decomp]
    rw [map_add, map_smul, map_smul] at hI
    simp only [Complex.real_smul, Complex.ofReal_neg, smul_eq_mul, mul_one] at h1 hI ⊢
    have hc_eq : ((c : ℂ) + (c : ℂ) * Complex.I) = ζ₈ := by
      dsimp only [ζ₈, c]
      rw [Complex.ofReal_inv]
      ring
    rw [hc_eq] at h1
    have hconj_decomp : starRingEnd ℂ ζ₈ = (c : ℂ) - (c : ℂ) * Complex.I := by
      dsimp only [ζ₈, c]
      simp only [map_mul, map_inv₀, Complex.conj_ofReal, Complex.ofReal_inv,
        map_add, map_one, Complex.conj_I]
      ring
    have hsum_eq : starRingEnd ℂ ζ₈ *
        (fderiv ℝ (zη : ℂ → ℂ) (ζ₈ * z) 1 + Complex.I * fderiv ℝ (zη : ℂ → ℂ) (ζ₈ * z) Complex.I) =
        ζ₈ * (fderiv ℝ (zη : ℂ → ℂ) z 1 + Complex.I * fderiv ℝ (zη : ℂ → ℂ) z Complex.I) := by
      calc starRingEnd ℂ ζ₈ *
              (fderiv ℝ (zη : ℂ → ℂ) (ζ₈ * z) 1 +
               Complex.I * fderiv ℝ (zη : ℂ → ℂ) (ζ₈ * z) Complex.I)
          = ((c : ℂ) * fderiv ℝ (zη : ℂ → ℂ) (ζ₈ * z) 1 +
              (c : ℂ) * fderiv ℝ (zη : ℂ → ℂ) (ζ₈ * z) Complex.I) +
            Complex.I *
              (-(c : ℂ) * fderiv ℝ (zη : ℂ → ℂ) (ζ₈ * z) 1 +
                (c : ℂ) * fderiv ℝ (zη : ℂ → ℂ) (ζ₈ * z) Complex.I) := by
            rw [hconj_decomp]
            linear_combination -(c : ℂ) * fderiv ℝ (zη : ℂ → ℂ) (ζ₈ * z) Complex.I * Complex.I_sq
        _ = ζ₈ * (fderiv ℝ (zη : ℂ → ℂ) z 1 + Complex.I * fderiv ℝ (zη : ℂ → ℂ) z Complex.I) := by
            rw [h1, hI]; ring
    calc (2 : ℂ)⁻¹ *
            (fderiv ℝ (zη : ℂ → ℂ) (ζ₈ * z) 1 +
              Complex.I * fderiv ℝ (zη : ℂ → ℂ) (ζ₈ * z) Complex.I)
        = (ζ₈ * starRingEnd ℂ ζ₈) *
            ((2 : ℂ)⁻¹ *
              (fderiv ℝ (zη : ℂ → ℂ) (ζ₈ * z) 1 +
                Complex.I * fderiv ℝ (zη : ℂ → ℂ) (ζ₈ * z) Complex.I)) := by
          rw [hζ₈_mul_conj, one_mul]
      _ = (2 : ℂ)⁻¹ * ζ₈ *
            (starRingEnd ℂ ζ₈ *
              (fderiv ℝ (zη : ℂ → ℂ) (ζ₈ * z) 1 +
                Complex.I * fderiv ℝ (zη : ℂ → ℂ) (ζ₈ * z) Complex.I)) := by
          ring
      _ = ζ₈ ^ 2 *
            ((2 : ℂ)⁻¹ *
              (fderiv ℝ (zη : ℂ → ℂ) z 1 + Complex.I * fderiv ℝ (zη : ℂ → ℂ) z Complex.I)) := by
          rw [hsum_eq]; ring
  have hh_rot : ∀ z : ℂ, h (ζ₈ * z) = ζ₈ ^ 3 * h z := by
    intro z
    dsimp only [h]
    simp only [dInv_apply, Complex.conjCauchyTransform_apply]
    have hmp : ∫ ζ : ℂ, (starRingEnd ℂ (ζ₈ * z - rotME ζ))⁻¹ * w₁ (rotME ζ) =
        ∫ ζ : ℂ, (starRingEnd ℂ (ζ₈ * z - ζ))⁻¹ * w₁ ζ :=
      hrotME_mp.integral_comp'
        (fun ζ : ℂ ↦ (starRingEnd ℂ (ζ₈ * z - ζ))⁻¹ * w₁ ζ)
    rw [← hmp]
    have hfun : (fun ζ : ℂ ↦
          (starRingEnd ℂ (ζ₈ * z - rotME ζ))⁻¹ * w₁ (rotME ζ)) =
        fun ζ : ℂ ↦ ζ₈ ^ 3 * ((starRingEnd ℂ (z - ζ))⁻¹ * w₁ ζ) := by
      funext ζ
      change (starRingEnd ℂ (ζ₈ * z - ζ₈ * ζ))⁻¹ * w₁ (ζ₈ * ζ) = _
      rw [hw₁_rot ζ]
      have hsub : ζ₈ * z - ζ₈ * ζ = ζ₈ * (z - ζ) := by ring
      have hconj_inv : (starRingEnd ℂ ζ₈)⁻¹ = ζ₈ := by
        calc (starRingEnd ℂ ζ₈)⁻¹ = (ζ₈ * starRingEnd ℂ ζ₈) * (starRingEnd ℂ ζ₈)⁻¹ := by
              rw [hζ₈_mul_conj, one_mul]
          _ = ζ₈ * (starRingEnd ℂ ζ₈ * (starRingEnd ℂ ζ₈)⁻¹) := by ring
          _ = ζ₈ := by
              have hne : starRingEnd ℂ ζ₈ ≠ 0 := by
                intro h0
                rw [h0, mul_zero] at hζ₈_mul_conj
                exact zero_ne_one hζ₈_mul_conj
              rw [mul_inv_cancel₀ hne, mul_one]
      rw [hsub, map_mul, mul_inv, hconj_inv]
      ring
    rw [hfun, integral_const_mul]
    ring
  have hw₁_ball : ∀ z ∈ ball (0 : ℂ) 1, w₁ z = 0 := by
    intro z hz
    have hev : (zη : ℂ → ℂ) =ᶠ[𝓝 z] fun w : ℂ ↦ w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [mem_ball, dist_zero_right] at hw
      have hη1 : η w = 1 :=
        radialBumpSchwartz_one_of_norm_le 1 4 zero_lt_one (by norm_num)
          (by nlinarith [norm_nonneg w])
      rw [SchwartzMap.smulLeftCLM_apply_apply hidC, smul_eq_mul]
      dsimp only [idC]
      rw [hη1, mul_one]
    rw [SchwartzMap.conjWirtingerDerivCLM_apply, hev.conjWirtingerDeriv_eq,
      TauCeti.conjWirtingerDeriv_apply]
    have hfd : fderiv ℝ (fun w : ℂ ↦ w) z = ContinuousLinearMap.id ℝ ℂ :=
      (hasFDerivAt_id z).fderiv
    rw [hfd]
    simp only [ContinuousLinearMap.id_apply, smul_eq_mul]
    norm_num [Complex.I_sq]
  let g : ℂ → ℂ := fun z ↦ starRingEnd ℂ (h z)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := by
    intro z hz
    have hh_eq2 : h = fun w ↦ starRingEnd ℂ
        (TauCeti.cauchyTransform (SchwartzMap.conjSchwartz w₁) w) := by
      ext w
      dsimp only [h]
      apply (starRingEnd ℂ).injective
      rw [dInv_apply, Complex.conj_conjCauchyTransform, starRingEnd_self_apply]
      rfl
    have hcd : ContDiff ℝ ∞ h := by
      rw [hh_eq2]
      exact Complex.conjCLE.contDiff.comp (SchwartzMap.contDiff_cauchyTransform _)
    have hd_h : DifferentiableAt ℝ h z := (hcd.differentiable (by simp)).differentiableAt
    have hd_h_zero : TauCeti.wirtingerDeriv h z 1 = 0 := by
      rw [hh_eq2]
      have hconj_d : TauCeti.wirtingerDeriv
          (fun w ↦ starRingEnd ℂ (TauCeti.cauchyTransform (SchwartzMap.conjSchwartz w₁) w)) z 1 =
          starRingEnd ℂ (TauCeti.conjWirtingerDeriv
            (TauCeti.cauchyTransform (SchwartzMap.conjSchwartz w₁)) z 1) := by
        rw [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply]
        have hdc : DifferentiableAt ℝ
            (TauCeti.cauchyTransform (SchwartzMap.conjSchwartz w₁)) z :=
          ((SchwartzMap.contDiff_cauchyTransform _).differentiable (by simp)).differentiableAt
        have hfd : HasFDerivAt
            (fun w ↦ starRingEnd ℂ (TauCeti.cauchyTransform (SchwartzMap.conjSchwartz w₁) w))
            ((Complex.conjCLE.toContinuousLinearMap).comp
              (fderiv ℝ (TauCeti.cauchyTransform (SchwartzMap.conjSchwartz w₁)) z)) z :=
          Complex.conjCLE.hasFDerivAt.comp z hdc.hasFDerivAt
        rw [hfd.fderiv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          Complex.conjCLE_apply, Complex.conj_I, smul_eq_mul, map_add, map_mul, map_inv₀, map_ofNat]
        ring
      rw [hconj_d, SchwartzMap.conjWirtingerDeriv_cauchyTransform,
        SchwartzMap.conjSchwartz_apply, hw₁_ball z hz, map_zero, map_zero]
    have hd_g : DifferentiableAt ℝ g z := Complex.conjCLE.differentiableAt.comp z hd_h
    have hdbar_g : TauCeti.conjWirtingerDeriv g z 1 = 0 := by
      rw [TauCeti.wirtingerDeriv_apply] at hd_h_zero
      rw [TauCeti.conjWirtingerDeriv_apply]
      have hfd : HasFDerivAt g
          ((Complex.conjCLE.toContinuousLinearMap).comp (fderiv ℝ h z)) z :=
        Complex.conjCLE.hasFDerivAt.comp z hd_h.hasFDerivAt
      rw [hfd.fderiv]
      have h0 := congrArg (starRingEnd ℂ) hd_h_zero
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply, Complex.conj_I, smul_eq_mul, mul_one,
        map_sub, map_mul, map_inv₀, map_ofNat, map_zero] at h0 ⊢
      linear_combination h0
    have hlin_I : fderiv ℝ g z Complex.I = Complex.I * fderiv ℝ g z 1 := by
      rw [TauCeti.conjWirtingerDeriv_apply] at hdbar_g
      simp only [smul_eq_mul, mul_one] at hdbar_g
      have hsum : fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I = 0 :=
        (mul_eq_zero.mp hdbar_g).resolve_left (by norm_num)
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -Complex.I * hsum + (fderiv ℝ g z Complex.I) * hI2
    have hcdiff : DifferentiableAt ℂ g z := by
      refine ⟨(fderiv ℝ g z 1) • ContinuousLinearMap.id ℂ ℂ, ?_⟩
      have hfr := hd_g.hasFDerivAt
      rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hfr ⊢
      refine hfr.congr' (Eventually.of_forall fun δ ↦ ?_) EventuallyEq.rfl
      have hδ : δ = (δ.re : ℝ) • (1 : ℂ) + (δ.im : ℝ) • Complex.I := by
        simp [Complex.real_smul, Complex.re_add_im]
      dsimp only
      rw [hδ, map_add, map_smul, map_smul, hlin_I]
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        Complex.real_smul, smul_eq_mul]
      ring
    exact hcdiff.differentiableWithinAt
  have hg_rot : ∀ z : ℂ, g (ζ₈ * z) = (starRingEnd ℂ ζ₈) ^ 3 * g z := by
    intro z
    dsimp only [g]
    rw [hh_rot z, map_mul, map_pow]
  have hg0 : g 0 = 0 := by
    have h0 := hg_rot 0
    rw [mul_zero] at h0
    have hmul := congrArg (fun w : ℂ ↦ ζ₈ ^ 3 * w) h0
    have hpow3 : ζ₈ ^ 3 * (starRingEnd ℂ ζ₈) ^ 3 = 1 := by
      calc ζ₈ ^ 3 * (starRingEnd ℂ ζ₈) ^ 3 = (ζ₈ * starRingEnd ℂ ζ₈) ^ 3 := by ring
        _ = 1 := by rw [hζ₈_mul_conj, one_pow]
    have h1 : ζ₈ ^ 3 * g 0 = g 0 := by
      calc ζ₈ ^ 3 * g 0 = ζ₈ ^ 3 * ((starRingEnd ℂ ζ₈) ^ 3 * g 0) := hmul
        _ = (ζ₈ ^ 3 * (starRingEnd ℂ ζ₈) ^ 3) * g 0 := by ring
        _ = g 0 := by rw [hpow3, one_mul]
    have hfac : (ζ₈ ^ 3 - 1) * g 0 = 0 := by linear_combination h1
    have hne : ζ₈ ^ 3 - 1 ≠ 0 := by
      intro hzero
      have h3 : ζ₈ ^ 3 = 1 := sub_eq_zero.mp hzero
      have h4 : ζ₈ ^ 4 = ζ₈ := by
        calc ζ₈ ^ 4 = ζ₈ * ζ₈ ^ 3 := by ring
          _ = ζ₈ := by rw [h3, mul_one]
      rw [hζ₈_four] at h4
      have hre := congrArg Complex.re h4
      have hζre : ζ₈.re = (Real.sqrt 2)⁻¹ := by
        dsimp only [ζ₈]
        rw [← Complex.ofReal_inv]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.one_re, Complex.I_re, Complex.add_im, Complex.one_im, Complex.I_im]
        ring
      rw [Complex.neg_re, Complex.one_re, hζre] at hre
      have hpos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
      linarith
    exact (mul_eq_zero.mp hfac).resolve_left hne
  have hdg0 : deriv g 0 = 0 := by
    have hd0 : DifferentiableAt ℂ g 0 :=
      hg_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    let rot0 : ℂ → ℂ := fun z ↦ ζ₈ * z
    have hrot0 : HasDerivAt rot0 ζ₈ 0 := by
      simpa [rot0] using (hasDerivAt_id (0 : ℂ)).const_mul ζ₈
    have hd0' : HasDerivAt g (deriv g 0) (rot0 0) := by
      simpa [rot0] using hd0.hasDerivAt
    have h1 : HasDerivAt (fun z : ℂ ↦ g (ζ₈ * z)) (deriv g 0 * ζ₈) 0 :=
      hd0'.comp (0 : ℂ) hrot0
    have h2 : HasDerivAt (fun z : ℂ ↦ (starRingEnd ℂ ζ₈) ^ 3 * g z)
        ((starRingEnd ℂ ζ₈) ^ 3 * deriv g 0) 0 :=
      hd0.hasDerivAt.const_mul ((starRingEnd ℂ ζ₈) ^ 3)
    have hrew : (fun z : ℂ ↦ g (ζ₈ * z)) = fun z : ℂ ↦ (starRingEnd ℂ ζ₈) ^ 3 * g z :=
      funext hg_rot
    rw [hrew] at h1
    have heq := h1.unique h2
    have hmul := congrArg (fun w : ℂ ↦ ζ₈ ^ 3 * w) heq
    have hpow3 : ζ₈ ^ 3 * (starRingEnd ℂ ζ₈) ^ 3 = 1 := by
      calc ζ₈ ^ 3 * (starRingEnd ℂ ζ₈) ^ 3 = (ζ₈ * starRingEnd ℂ ζ₈) ^ 3 := by ring
        _ = 1 := by rw [hζ₈_mul_conj, one_pow]
    have h4 : -deriv g 0 = deriv g 0 := by
      calc -deriv g 0 = ζ₈ ^ 4 * deriv g 0 := by rw [hζ₈_four]; ring
        _ = ζ₈ ^ 3 * (deriv g 0 * ζ₈) := by ring
        _ = ζ₈ ^ 3 * ((starRingEnd ℂ ζ₈) ^ 3 * deriv g 0) := hmul
        _ = (ζ₈ ^ 3 * (starRingEnd ℂ ζ₈) ^ 3) * deriv g 0 := by ring
        _ = deriv g 0 := by rw [hpow3, one_mul]
    have h2eq : (2 : ℂ) * deriv g 0 = 0 := by linear_combination -h4
    exact (mul_eq_zero.mp h2eq).resolve_left (by norm_num)
  let g₁ : ℂ → ℂ := dslope g 0
  have hg₁_diff : DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1) := fun z hz ↦
    ((hg_diff.analyticOnNhd isOpen_ball z hz).dslope 0).differentiableAt.differentiableWithinAt
  have hg₁_0 : g₁ 0 = 0 := by
    dsimp only [g₁]
    rw [dslope_same, hdg0]
  let q : ℂ → ℂ := dslope g₁ 0
  have hq_diff : DifferentiableOn ℂ q (ball (0 : ℂ) 1) := fun z hz ↦
    (((hg_diff.analyticOnNhd isOpen_ball z hz).dslope 0).dslope
      0).differentiableAt.differentiableWithinAt
  have hsub_ball : closedBall (0 : ℂ) (1 / 2) ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball (by norm_num)
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (x := (0 : ℂ)) (r := 1 / 2)).exists_bound_of_continuousOn
      (hq_diff.continuousOn.mono hsub_ball)
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hh_quad : ∀ z ∈ closedBall (0 : ℂ) (1 / 2), ‖h z‖ ≤ M * ‖z‖ ^ 2 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      have hh0 : h 0 = 0 := by
        dsimp only [g] at hg0
        rw [← Complex.conj_conj (h 0), hg0, map_zero]
      simp [hh0]
    · have h1 : z * g₁ z = g z := by
        simpa [g₁, hg0] using sub_smul_dslope g 0 z
      have h2 : z * q z = g₁ z := by
        simpa [q, hg₁_0] using sub_smul_dslope g₁ 0 z
      have hg_eq : g z = z ^ 2 * q z := by
        rw [← h1, ← h2]; ring
      have hnorm_g : ‖h z‖ = ‖g z‖ := (Complex.norm_conj (h z)).symm
      rw [hnorm_g, hg_eq, norm_mul, norm_pow]
      calc ‖z‖ ^ 2 * ‖q z‖ = ‖q z‖ * ‖z‖ ^ 2 := mul_comm _ _
        _ ≤ M * ‖z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right ((hM₀ z hz).trans (le_max_left _ _)) (sq_nonneg _)
  let χ₁ : 𝓢(ℂ, ℂ) := radialBumpSchwartz (1 / 4) 1 (by norm_num) (by norm_num)
  let w₀₁ : 𝓢(ℂ, ℂ) := SchwartzMap.conjWirtingerDerivCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ χ₁)
  let Csup : ℝ := max ‖w₀₁.toBoundedContinuousFunction‖ 1
  have hCsup_pos : 0 < Csup := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := min (1 / 2) (1 / (8 * Csup * M ^ 2 + 1))
  have hδ_pos : 0 < δ :=
    lt_min (by norm_num) (div_pos zero_lt_one (by positivity))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_bound : δ ≤ 1 / (8 * Csup * M ^ 2 + 1) := min_le_right _ _
  let scaleFn : ℂ → ℂ := fun z ↦ δ⁻¹ • z
  have hscale_tg : scaleFn.HasTemperateGrowth :=
    ((δ⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth
  have hscale_upper : ∃ (k : ℕ) (C : ℝ), ∀ x : ℂ, ‖x‖ ≤ C * (1 + ‖scaleFn x‖) ^ k := by
    refine ⟨1, δ, fun x ↦ ?_⟩
    dsimp only [scaleFn]
    rw [pow_one, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
    have hmul : δ * (δ⁻¹ * ‖x‖) = ‖x‖ := by field_simp [hδ_pos.ne']
    nlinarith [norm_nonneg x]
  let χδ : 𝓢(ℂ, ℂ) := SchwartzMap.compCLM ℂ hscale_tg hscale_upper χ₁
  let w₀ : 𝓢(ℂ, ℂ) := SchwartzMap.conjWirtingerDerivCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ χδ)
  have hχδ_apply : ∀ z : ℂ, χδ z = χ₁ (δ⁻¹ • z) := fun z ↦ by
    dsimp only [χδ]
    rw [SchwartzMap.compCLM_apply]
    rfl
  have hχδ_conj : SchwartzMap.conjSchwartz χδ = χδ := by
    ext z
    rw [SchwartzMap.conjSchwartz_apply, hχδ_apply,
      ← SchwartzMap.conjSchwartz_apply, radialBumpSchwartz_conj]
  have hw₀_conj : SchwartzMap.conjSchwartz w₀ = w₀ := by
    have hf : FourierTransform.fourier
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjWirtingerDerivCLM ℂ χδ)) =
        FourierTransform.fourier
          (SchwartzMap.conjWirtingerDerivCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ χδ)) := by
      ext ξ
      rw [SchwartzMap.fourier_wirtingerDerivCLM_apply,
        SchwartzMap.fourier_conjWirtingerDerivCLM_apply,
        SchwartzMap.fourier_conjWirtingerDerivCLM_apply,
        SchwartzMap.fourier_wirtingerDerivCLM_apply, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
      ring
    let lhs : 𝓢(ℂ, ℂ) := SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjWirtingerDerivCLM ℂ χδ)
    let rhs : 𝓢(ℂ, ℂ) := SchwartzMap.conjWirtingerDerivCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ χδ)
    have hcoe : FourierTransform.fourier (lhs : ℂ → ℂ) =
        FourierTransform.fourier (rhs : ℂ → ℂ) := by
      rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe, hf]
    ext z
    dsimp only [w₀]
    rw [SchwartzMap.conjSchwartz_apply, SchwartzMap.conj_conjWirtingerDerivCLM_apply]
    have hd_conj : (SchwartzMap.wirtingerDerivCLM ℂ χδ).conjSchwartz =
        SchwartzMap.conjWirtingerDerivCLM ℂ χδ := by
      ext w
      rw [SchwartzMap.conjSchwartz_apply, SchwartzMap.conj_wirtingerDerivCLM_apply, hχδ_conj]
    rw [hd_conj]
    change lhs z = rhs z
    calc lhs z = FourierTransform.fourierInv (FourierTransform.fourier (lhs : ℂ → ℂ)) z :=
          congrFun (lhs.continuous.fourierInv_fourier_eq lhs.integrable
            (FourierTransform.fourier lhs).integrable).symm z
      _ = FourierTransform.fourierInv (FourierTransform.fourier (rhs : ℂ → ℂ)) z := by rw [hcoe]
      _ = rhs z :=
          congrFun (rhs.continuous.fourierInv_fourier_eq rhs.integrable
            (FourierTransform.fourier rhs).integrable) z
  have hw₀_outside : ∀ z : ℂ, δ < ‖z‖ → w₀ z = 0 ∧ dbarInv w₀ z = 0 ∧ dInv w₀ z = 0 := by
    intro z hz
    have hball_sub : ball z (‖z‖ - δ) ⊆ {w : ℂ | δ < ‖w‖} := by
      intro w hw
      rw [mem_ball, dist_eq_norm] at hw
      have htri : ‖z‖ ≤ ‖w‖ + ‖w - z‖ := by
        calc ‖z‖ = ‖w + (z - w)‖ := by ring_nf
          _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
          _ = ‖w‖ + ‖w - z‖ := by rw [norm_sub_rev]
      calc δ = ‖z‖ - (‖z‖ - δ) := by ring
        _ < ‖z‖ - ‖w - z‖ := sub_lt_sub_left hw _
        _ ≤ ‖w‖ := sub_le_iff_le_add.mpr htri
    have hnhds : ball z (‖z‖ - δ) ∈ 𝓝 z :=
      isOpen_ball.mem_nhds (mem_ball_self (sub_pos.mpr hz))
    have hχ_ev : (χδ : ℂ → ℂ) =ᶠ[𝓝 z] 0 := by
      filter_upwards [hnhds] with w hw
      have hw_gt : δ < ‖w‖ := hball_sub hw
      rw [Pi.zero_apply, hχδ_apply]
      refine radialBumpSchwartz_zero_of_le_norm_sq (1 / 4) 1 (by norm_num) (by norm_num) ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
      have h1_le : 1 ≤ δ⁻¹ * ‖w‖ := by
        rw [inv_mul_eq_div, one_le_div hδ_pos]
        exact hw_gt.le
      nlinarith
    have hd_ev : (SchwartzMap.wirtingerDerivCLM ℂ χδ : ℂ → ℂ) =ᶠ[𝓝 z] 0 := by
      have hnhds2 : ∀ᶠ w in 𝓝 z, ball z (‖z‖ - δ) ∈ 𝓝 w :=
        eventually_nhds_iff.mpr ⟨ball z (‖z‖ - δ), fun _ hu ↦ isOpen_ball.mem_nhds hu,
          isOpen_ball, mem_ball_self (sub_pos.mpr hz)⟩
      filter_upwards [hnhds2] with w hw
      have hsub_ev : (χδ : ℂ → ℂ) =ᶠ[𝓝 w] 0 := by
        filter_upwards [hw] with u hu
        have hu_gt : δ < ‖u‖ := hball_sub hu
        rw [Pi.zero_apply, hχδ_apply]
        refine radialBumpSchwartz_zero_of_le_norm_sq (1 / 4) 1 (by norm_num) (by norm_num) ?_
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
        have h1_le : 1 ≤ δ⁻¹ * ‖u‖ := by
          rw [inv_mul_eq_div, one_le_div hδ_pos]
          exact hu_gt.le
        nlinarith
      rw [Pi.zero_apply, SchwartzMap.wirtingerDerivCLM_apply, hsub_ev.wirtingerDeriv_eq]
      simp
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [w₀]
      rw [SchwartzMap.conjWirtingerDerivCLM_apply, hd_ev.conjWirtingerDeriv_eq]
      simp
    · dsimp only [w₀]
      rw [dbarInv_dbar]
      exact hd_ev.self_of_nhds
    · dsimp only [w₀]
      have hdinv_eq :
          dInv (SchwartzMap.conjWirtingerDerivCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ χδ)) z =
            SchwartzMap.conjWirtingerDerivCLM ℂ χδ z := by
        rw [dInv_apply, ← SchwartzMap.conjWirtingerDeriv_conjCauchyTransform,
          funext (SchwartzMap.conjCauchyTransform_wirtingerDeriv χδ),
          SchwartzMap.conjWirtingerDerivCLM_apply]
      rw [hdinv_eq, SchwartzMap.conjWirtingerDerivCLM_apply, hχ_ev.conjWirtingerDeriv_eq]
      simp
  have hw₀_formula : ∀ z : ℂ, w₀ z = ((δ⁻¹ : ℝ) : ℂ) ^ 2 * w₀₁ (δ⁻¹ • z) := by
    intro z
    let scaleCLM : ℂ →L[ℝ] ℂ := (δ⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ
    have hχ_cd : ContDiff ℝ ∞ (χ₁ : ℂ → ℂ) := χ₁.smooth ⊤
    have hd_rel : (SchwartzMap.wirtingerDerivCLM ℂ χδ : ℂ → ℂ) =
        fun w : ℂ ↦ ((δ⁻¹ : ℝ) : ℂ) * SchwartzMap.wirtingerDerivCLM ℂ χ₁ (δ⁻¹ • w) := by
      funext w
      have hfn : (χδ : ℂ → ℂ) = (χ₁ : ℂ → ℂ) ∘ scaleCLM := funext hχδ_apply
      have hfd : HasFDerivAt (χδ : ℂ → ℂ)
          ((fderiv ℝ (χ₁ : ℂ → ℂ) (scaleCLM w)).comp scaleCLM) w := by
        rw [hfn]
        exact ((hχ_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.comp w
          scaleCLM.hasFDerivAt
      rw [SchwartzMap.wirtingerDerivCLM_apply, SchwartzMap.wirtingerDerivCLM_apply,
        TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, hfd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, scaleCLM, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply]
      rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
      simp only [Complex.real_smul, smul_eq_mul]
      ring
    have hd1_cd : ContDiff ℝ ∞ (SchwartzMap.wirtingerDerivCLM ℂ χ₁ : ℂ → ℂ) :=
      (SchwartzMap.wirtingerDerivCLM ℂ χ₁).smooth ⊤
    have hfd2 : HasFDerivAt (SchwartzMap.wirtingerDerivCLM ℂ χδ : ℂ → ℂ)
        (((δ⁻¹ : ℝ) : ℂ) • ((fderiv ℝ (SchwartzMap.wirtingerDerivCLM ℂ χ₁ : ℂ → ℂ)
          (scaleCLM z)).comp scaleCLM)) z := by
      rw [hd_rel]
      have hcomp : HasFDerivAt
          (fun w : ℂ ↦ (SchwartzMap.wirtingerDerivCLM ℂ χ₁ : ℂ → ℂ) (scaleCLM w))
          ((fderiv ℝ (SchwartzMap.wirtingerDerivCLM ℂ χ₁ : ℂ → ℂ) (scaleCLM z)).comp scaleCLM) z :=
        ((hd1_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.comp z
          scaleCLM.hasFDerivAt
      exact hcomp.const_mul ((δ⁻¹ : ℝ) : ℂ)
    dsimp only [w₀, w₀₁]
    rw [SchwartzMap.conjWirtingerDerivCLM_apply, SchwartzMap.conjWirtingerDerivCLM_apply,
      TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hfd2.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      scaleCLM, ContinuousLinearMap.id_apply]
    rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
    simp only [Complex.real_smul, smul_eq_mul]
    ring
  have hw₀_re_bound : ∀ z : ℂ, |(w₀ z).re| ≤ δ⁻¹ ^ 2 * Csup := by
    intro z
    calc |(w₀ z).re| ≤ ‖w₀ z‖ := Complex.abs_re_le_norm _
      _ = ‖((δ⁻¹ : ℝ) : ℂ) ^ 2 * w₀₁ (δ⁻¹ • z)‖ := by rw [hw₀_formula z]
      _ = δ⁻¹ ^ 2 * ‖w₀₁ (δ⁻¹ • z)‖ := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
      _ ≤ δ⁻¹ ^ 2 * Csup :=
          mul_le_mul_of_nonneg_left
            ((w₀₁.toBoundedContinuousFunction.norm_coe_le_norm _).trans (le_max_left _ _))
            (sq_nonneg _)
  by_contra hall
  push Not at hall
  have hdInv_eq_conj_dbarInv : ∀ (f : 𝓢(ℂ, ℂ)) (z : ℂ),
      dInv (f : ℂ → ℂ) z = starRingEnd ℂ (dbarInv (SchwartzMap.conjSchwartz f : ℂ → ℂ) z) := by
    intro f z
    apply (starRingEnd ℂ).injective
    rw [dInv_apply, dbarInv_apply, Complex.conj_conjCauchyTransform, Complex.conj_conj]
    rfl
  let I : 𝓢(ℂ, ℂ) → ℂ := fun w ↦
    ∫ z : ℂ, starRingEnd ℂ (w z) *
      (dInv (SchwartzMap.conjSchwartz w) z * dbarInv w z -
       dbarInv (SchwartzMap.conjSchwartz w) z * dInv w z)
  have hI_zero : ∀ w : 𝓢(ℂ, ℂ), I w = 0 := by
    intro w
    have hw := hall w
    exact (mul_eq_zero.mp hw).resolve_left
      (div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  let B : 𝓢(ℂ, ℂ) → 𝓢(ℂ, ℂ) → 𝓢(ℂ, ℂ) → ℂ → ℂ := fun a b c z ↦
    starRingEnd ℂ (a z) *
      (dInv (SchwartzMap.conjSchwartz b) z * dbarInv c z -
       dbarInv (SchwartzMap.conjSchwartz b) z * dInv c z)
  have hB_int : ∀ a b c : 𝓢(ℂ, ℂ), Integrable (B a b c) volume := by
    intro a b c
    have htg1 : (fun z : ℂ ↦ dInv (SchwartzMap.conjSchwartz b) z * dbarInv c z -
        dbarInv (SchwartzMap.conjSchwartz b) z * dInv c z).HasTemperateGrowth := by
      have h1 : (dInv (SchwartzMap.conjSchwartz b)).HasTemperateGrowth := by
        have hconj_bb : SchwartzMap.conjSchwartz (SchwartzMap.conjSchwartz b) = b := by
          ext z
          simp
        have hrew : dInv (SchwartzMap.conjSchwartz b) =
            fun z : ℂ ↦ starRingEnd ℂ (dbarInv b z) := by
          ext z
          rw [hdInv_eq_conj_dbarInv, hconj_bb]
        rw [hrew]
        exact Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp
          (SchwartzMap.hasTemperateGrowth_cauchyTransform b)
      have h2 : (dbarInv c).HasTemperateGrowth :=
        SchwartzMap.hasTemperateGrowth_cauchyTransform c
      have h3 : (dbarInv (SchwartzMap.conjSchwartz b)).HasTemperateGrowth :=
        SchwartzMap.hasTemperateGrowth_cauchyTransform _
      have h4 : (dInv c).HasTemperateGrowth := by
        have hrew : dInv c =
            fun z : ℂ ↦ starRingEnd ℂ (dbarInv (SchwartzMap.conjSchwartz c) z) := by
          ext z
          rw [hdInv_eq_conj_dbarInv]
        rw [hrew]
        exact Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp
          (SchwartzMap.hasTemperateGrowth_cauchyTransform _)
      exact (h1.mul h2).sub (h3.mul h4)
    let g_tg : ℂ → ℂ := fun z : ℂ ↦
      dInv (SchwartzMap.conjSchwartz b) z * dbarInv c z -
        dbarInv (SchwartzMap.conjSchwartz b) z * dInv c z
    have hrew : B a b c =
        (SchwartzMap.smulLeftCLM ℂ g_tg (SchwartzMap.conjSchwartz a) : ℂ → ℂ) := by
      ext z
      rw [SchwartzMap.smulLeftCLM_apply_apply htg1, SchwartzMap.conjSchwartz_apply, smul_eq_mul]
      dsimp only [B, g_tg]
      ring
    rw [hrew]
    exact (SchwartzMap.smulLeftCLM ℂ g_tg (SchwartzMap.conjSchwartz a)).integrable
  have hI_expand : ∀ (t : ℝ),
      I (w₀ + (t : ℂ) • w₁) =
        ∫ z : ℂ, (B w₀ w₀ w₀ z +
          (t : ℂ) * (B w₁ w₀ w₀ z + B w₀ w₁ w₀ z + B w₀ w₀ w₁ z) +
          (t : ℂ) ^ 2 * (B w₀ w₁ w₁ z + B w₁ w₀ w₁ z + B w₁ w₁ w₀ z) +
          (t : ℂ) ^ 3 * B w₁ w₁ w₁ z) := by
    intro t
    dsimp only [I]
    congr 1
    funext z
    have hconj_lin : SchwartzMap.conjSchwartz (w₀ + (t : ℂ) • w₁) =
        SchwartzMap.conjSchwartz w₀ + (t : ℂ) • SchwartzMap.conjSchwartz w₁ := by
      ext ζ
      simp only [SchwartzMap.conjSchwartz_apply, add_apply, smul_apply, smul_eq_mul,
        map_add, map_mul, Complex.conj_ofReal]
    have hdbar_lin : ∀ (a b : 𝓢(ℂ, ℂ)) (α : ℂ),
        dbarInv (⇑(a + α • b)) z = dbarInv (⇑a) z + α * dbarInv (⇑b) z := by
      intro a b α
      rw [dbarInv_apply, dbarInv_apply, dbarInv_apply,
        TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply]
      have hfun : (fun z₁ : ℂ ↦ (z - z₁)⁻¹ • (a + α • b) z₁) =
          fun z₁ : ℂ ↦ (z - z₁)⁻¹ • a z₁ + α * ((z - z₁)⁻¹ • b z₁) := by
        ext z₁
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      rw [hfun, integral_add (SchwartzMap.integrable_sub_inv_smul a z)
        ((SchwartzMap.integrable_sub_inv_smul b z).const_mul α),
        integral_const_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    have hd_lin : ∀ (a b : 𝓢(ℂ, ℂ)) (α : ℂ),
        dInv (⇑(a + α • b)) z = dInv (⇑a) z + α * dInv (⇑b) z := by
      intro a b α
      have hconj_ab : SchwartzMap.conjSchwartz (a + α • b) =
          SchwartzMap.conjSchwartz a + (starRingEnd ℂ α) • SchwartzMap.conjSchwartz b := by
        ext w
        simp only [SchwartzMap.conjSchwartz_apply, add_apply, smul_apply, smul_eq_mul,
          map_add, map_mul]
      rw [hdInv_eq_conj_dbarInv, hdInv_eq_conj_dbarInv, hdInv_eq_conj_dbarInv,
        hconj_ab, hdbar_lin, map_add, map_mul, Complex.conj_conj]
    dsimp only [B]
    rw [hconj_lin, hdbar_lin, hdbar_lin, hd_lin, hd_lin]
    simp only [add_apply, smul_apply, smul_eq_mul, map_add, map_mul, Complex.conj_ofReal]
    ring
  have hC2 : ∫ z : ℂ, (B w₀ w₁ w₁ z + B w₁ w₀ w₁ z + B w₁ w₁ w₀ z) = 0 := by
    have h0 := hI_zero w₀
    have h1 := hI_zero (w₀ + (1 : ℂ) • w₁)
    have hm1 := hI_zero (w₀ + (-1 : ℂ) • w₁)
    have he1 := hI_expand 1
    have hem1 := hI_expand (-1)
    simp only [one_smul] at h1
    simp only [Complex.ofReal_one, one_smul, Complex.ofReal_neg] at he1 hem1
    have hsplit : ∀ (t : ℂ),
        ∫ z : ℂ, (B w₀ w₀ w₀ z +
          t * (B w₁ w₀ w₀ z + B w₀ w₁ w₀ z + B w₀ w₀ w₁ z) +
          t ^ 2 * (B w₀ w₁ w₁ z + B w₁ w₀ w₁ z + B w₁ w₁ w₀ z) +
          t ^ 3 * B w₁ w₁ w₁ z) =
        (∫ z : ℂ, B w₀ w₀ w₀ z) +
          t * (∫ z : ℂ, (B w₁ w₀ w₀ z + B w₀ w₁ w₀ z + B w₀ w₀ w₁ z)) +
          t ^ 2 * (∫ z : ℂ, (B w₀ w₁ w₁ z + B w₁ w₀ w₁ z + B w₁ w₁ w₀ z)) +
          t ^ 3 * (∫ z : ℂ, B w₁ w₁ w₁ z) := by
      intro t
      have i0 := hB_int w₀ w₀ w₀
      have i1 := ((hB_int w₁ w₀ w₀).add (hB_int w₀ w₁ w₀)).add (hB_int w₀ w₀ w₁)
      have i2 := ((hB_int w₀ w₁ w₁).add (hB_int w₁ w₀ w₁)).add (hB_int w₁ w₁ w₀)
      have i3 := hB_int w₁ w₁ w₁
      have s1 : ∫ z : ℂ, (B w₀ w₀ w₀ z +
            t * (B w₁ w₀ w₀ z + B w₀ w₁ w₀ z + B w₀ w₀ w₁ z) +
            t ^ 2 * (B w₀ w₁ w₁ z + B w₁ w₀ w₁ z + B w₁ w₁ w₀ z) +
            t ^ 3 * B w₁ w₁ w₁ z) =
          (∫ z : ℂ, (B w₀ w₀ w₀ z +
              t * (B w₁ w₀ w₀ z + B w₀ w₁ w₀ z + B w₀ w₀ w₁ z) +
              t ^ 2 * (B w₀ w₁ w₁ z + B w₁ w₀ w₁ z + B w₁ w₁ w₀ z))) +
            (∫ z : ℂ, t ^ 3 * B w₁ w₁ w₁ z) :=
        integral_add ((i0.add (i1.const_mul t)).add (i2.const_mul (t ^ 2)))
          (i3.const_mul (t ^ 3))
      have s2 : ∫ z : ℂ, (B w₀ w₀ w₀ z +
            t * (B w₁ w₀ w₀ z + B w₀ w₁ w₀ z + B w₀ w₀ w₁ z) +
            t ^ 2 * (B w₀ w₁ w₁ z + B w₁ w₀ w₁ z + B w₁ w₁ w₀ z)) =
          (∫ z : ℂ, (B w₀ w₀ w₀ z +
              t * (B w₁ w₀ w₀ z + B w₀ w₁ w₀ z + B w₀ w₀ w₁ z))) +
            (∫ z : ℂ, t ^ 2 * (B w₀ w₁ w₁ z + B w₁ w₀ w₁ z + B w₁ w₁ w₀ z)) :=
        integral_add (i0.add (i1.const_mul t)) (i2.const_mul (t ^ 2))
      have s3 : ∫ z : ℂ, (B w₀ w₀ w₀ z +
            t * (B w₁ w₀ w₀ z + B w₀ w₁ w₀ z + B w₀ w₀ w₁ z)) =
          (∫ z : ℂ, B w₀ w₀ w₀ z) +
            (∫ z : ℂ, t * (B w₁ w₀ w₀ z + B w₀ w₁ w₀ z + B w₀ w₀ w₁ z)) :=
        integral_add i0 (i1.const_mul t)
      rw [s1, s2, s3, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [he1, hsplit 1] at h1
    rw [hem1, hsplit (-1)] at hm1
    have h0' : ∫ z : ℂ, B w₀ w₀ w₀ z = 0 := h0
    have h2c : (2 : ℂ) * ∫ z : ℂ, (B w₀ w₁ w₁ z + B w₁ w₀ w₁ z + B w₁ w₁ w₀ z) = 0 := by
      linear_combination h1 + hm1 - 2 * h0'
    exact (mul_eq_zero.mp h2c).resolve_left (by norm_num)
  have hB101 : ∀ z : ℂ, B w₁ w₀ w₁ z = 0 := by
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp [B, hw₁_ball z hz]
    · rw [mem_ball, dist_zero_right, not_lt] at hz
      have hgt : δ < ‖z‖ := lt_of_lt_of_le (lt_of_le_of_lt hδ_le_half (by norm_num)) hz
      obtain ⟨_, hdbar0, hd0⟩ := hw₀_outside z hgt
      simp [B, hw₀_conj, hdbar0, hd0]
  have hB110 : ∀ z : ℂ, B w₁ w₁ w₀ z = 0 := by
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp [B, hw₁_ball z hz]
    · rw [mem_ball, dist_zero_right, not_lt] at hz
      have hgt : δ < ‖z‖ := lt_of_lt_of_le (lt_of_le_of_lt hδ_le_half (by norm_num)) hz
      obtain ⟨_, hdbar0, hd0⟩ := hw₀_outside z hgt
      simp [B, hdbar0, hd0]
  have hC2_simp : ∫ z : ℂ, B w₀ w₁ w₁ z = 0 := by
    have hrew : (fun z : ℂ ↦ B w₀ w₁ w₁ z + B w₁ w₀ w₁ z + B w₁ w₁ w₀ z) =
        fun z : ℂ ↦ B w₀ w₁ w₁ z := by
      funext z
      rw [hB101 z, hB110 z, add_zero, add_zero]
    rw [hrew] at hC2
    exact hC2
  have hB011_eq : ∀ z : ℂ, B w₀ w₁ w₁ z =
      ((w₀ z).re : ℂ) * (((‖z‖ ^ 2 : ℝ) : ℂ) - ((‖h z‖ ^ 2 : ℝ) : ℂ)) := by
    intro z
    by_cases hz : z ∈ closedBall (0 : ℂ) (1 / 2)
    · dsimp only [B]
      have hw₀_val : starRingEnd ℂ (w₀ z) = ((w₀ z).re : ℂ) := by
        have hc : starRingEnd ℂ (w₀ z) = w₀ z := by
          rw [← SchwartzMap.conjSchwartz_apply, hw₀_conj]
        have him : (w₀ z).im = 0 := by
          have h1 : (starRingEnd ℂ (w₀ z)).im = (w₀ z).im := congrArg Complex.im hc
          simp only [Complex.conj_im] at h1
          linarith
        rw [hc, ← Complex.re_add_im (w₀ z), him]
        simp
      have hη1 : η z = 1 :=
        radialBumpSchwartz_one_of_norm_le 1 4 zero_lt_one (by norm_num) (by
          rw [mem_closedBall, dist_zero_right] at hz
          nlinarith [norm_nonneg z])
      have hdbar_w₁_val : dbarInv w₁ z = z := by
        rw [hdbar_w₁, SchwartzMap.smulLeftCLM_apply_apply hidC, smul_eq_mul]
        dsimp only [idC]
        rw [hη1, mul_one]
      have hzη_val : zη z = z := by
        rw [← hdbar_w₁, hdbar_w₁_val]
      have hd_conj_w₁_val : dInv (SchwartzMap.conjSchwartz w₁) z = starRingEnd ℂ z := by
        rw [hd_conj_w₁, SchwartzMap.conjSchwartz_apply, hzη_val]
      have hdbar_conj_w₁_val : dbarInv (SchwartzMap.conjSchwartz w₁) z = starRingEnd ℂ (h z) := by
        dsimp only [h]
        rw [dInv_apply, Complex.conj_conjCauchyTransform, dbarInv_apply]
        rfl
      rw [hw₀_val, hd_conj_w₁_val, hdbar_w₁_val, hdbar_conj_w₁_val]
      have hzz : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hhh : starRingEnd ℂ (h z) * h z = ((‖h z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hzz, hhh]
    · rw [mem_closedBall, dist_zero_right, not_le] at hz
      have hgt : δ < ‖z‖ := lt_of_le_of_lt hδ_le_half hz
      obtain ⟨hw0, _, _⟩ := hw₀_outside z hgt
      simp [B, hw0]
  let nsqC : ℂ → ℂ := fun z ↦ z * starRingEnd ℂ z
  have hnsqC_tg : nsqC.HasTemperateGrowth :=
    (ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth.mul
      Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth
  have hnsqC_eq : ∀ z : ℂ, nsqC z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    dsimp only [nsqC]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hw0_normSq_int :
      ∫ z : ℂ, w₀ z * ((‖z‖ ^ 2 : ℝ) : ℂ) = ∫ z : ℂ, χδ z :=
    integral_conjWirtingerDeriv_wirtingerDeriv_mul_normSq χδ
  have hχδ_re_ge : (Real.pi / 4) * δ ^ 2 ≤ ∫ z : ℂ, (χδ z).re := by
    have hvol_lt : volume (closedBall (0 : ℂ) (δ / 2)) < ⊤ := by
      rw [Complex.volume_closedBall]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top
    have h1_int : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) (closedBall (0 : ℂ) (δ / 2)) volume :=
      integrableOn_const (hs := hvol_lt.ne)
    have hset_le : ∫ z in closedBall (0 : ℂ) (δ / 2), (1 : ℝ) ≤
        ∫ z in closedBall (0 : ℂ) (δ / 2), (χδ z).re := by
      refine setIntegral_mono_on h1_int
        (Complex.reCLM.integrable_comp χδ.integrable).integrableOn measurableSet_closedBall
        fun z hz ↦ ?_
      rw [mem_closedBall, dist_zero_right] at hz
      have hχ1 : χδ z = 1 := by
        rw [hχδ_apply]
        refine radialBumpSchwartz_one_of_norm_le (1 / 4) 1 (by norm_num) (by norm_num) ?_
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
        have hle : δ⁻¹ * ‖z‖ ≤ 1 / 2 := by
          rw [inv_mul_eq_div, div_le_iff₀ hδ_pos]
          linarith
        nlinarith [mul_nonneg (inv_nonneg.mpr hδ_pos.le) (norm_nonneg z)]
      simp [hχ1]
    have hset_all : ∫ z in closedBall (0 : ℂ) (δ / 2), (χδ z).re ≤ ∫ z : ℂ, (χδ z).re :=
      setIntegral_le_integral (Complex.reCLM.integrable_comp χδ.integrable)
        (Eventually.of_forall fun z ↦ by
          dsimp only
          rw [hχδ_apply]
          exact radialBumpSchwartz_re_nonneg (1 / 4) 1 (by norm_num) (by norm_num) _)
    have hvol_eq : ∫ z in closedBall (0 : ℂ) (δ / 2), (1 : ℝ) = (Real.pi / 4) * δ ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Complex.volume_closedBall]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ δ / 2),
        ENNReal.coe_toReal, NNReal.coe_real_pi]
      ring
    linarith
  have herr_le : ∫ z : ℂ, (w₀ z).re * ‖h z‖ ^ 2 ≤ Real.pi * Csup * M ^ 2 * δ ^ 4 := by
    have hvol_lt : volume (closedBall (0 : ℂ) δ) < ⊤ := by
      rw [Complex.volume_closedBall]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top
    have hint_ind : Integrable ((closedBall (0 : ℂ) δ).indicator
        (fun _ : ℂ ↦ Csup * M ^ 2 * δ ^ 2)) volume :=
      (integrableOn_const (hs := hvol_lt.ne)).integrable_indicator measurableSet_closedBall
    have hpt : ∀ z : ℂ, (w₀ z).re * ‖h z‖ ^ 2 ≤
        (closedBall (0 : ℂ) δ).indicator (fun _ : ℂ ↦ Csup * M ^ 2 * δ ^ 2) z := by
      intro z
      by_cases hz : z ∈ closedBall (0 : ℂ) δ
      · rw [Set.indicator_of_mem hz]
        rw [mem_closedBall, dist_zero_right] at hz
        have hz_half : z ∈ closedBall (0 : ℂ) (1 / 2) := by
          rw [mem_closedBall, dist_zero_right]
          exact hz.trans hδ_le_half
        have h1 : (w₀ z).re ≤ δ⁻¹ ^ 2 * Csup := (le_abs_self _).trans (hw₀_re_bound z)
        have h2 : ‖h z‖ ^ 2 ≤ M ^ 2 * δ ^ 4 := by
          have hl := hh_quad z hz_half
          have hsq : ‖h z‖ ^ 2 ≤ (M * ‖z‖ ^ 2) ^ 2 := by nlinarith [norm_nonneg (h z)]
          have hz2 : ‖z‖ ^ 2 ≤ δ ^ 2 := by nlinarith [norm_nonneg z]
          have hz4 : ‖z‖ ^ 4 ≤ δ ^ 4 := by nlinarith [sq_nonneg ‖z‖, sq_nonneg δ]
          calc ‖h z‖ ^ 2 ≤ (M * ‖z‖ ^ 2) ^ 2 := hsq
            _ = M ^ 2 * ‖z‖ ^ 4 := by ring
            _ ≤ M ^ 2 * δ ^ 4 := mul_le_mul_of_nonneg_left hz4 (sq_nonneg M)
        have hprod : (δ⁻¹ ^ 2 * Csup) * (M ^ 2 * δ ^ 4) = Csup * M ^ 2 * δ ^ 2 := by
          have hcancel : δ⁻¹ ^ 2 * δ ^ 2 = 1 := by field_simp [hδ_pos.ne']
          calc (δ⁻¹ ^ 2 * Csup) * (M ^ 2 * δ ^ 4)
              = (δ⁻¹ ^ 2 * δ ^ 2) * (Csup * M ^ 2 * δ ^ 2) := by ring
            _ = Csup * M ^ 2 * δ ^ 2 := by rw [hcancel, one_mul]
        calc (w₀ z).re * ‖h z‖ ^ 2
            ≤ (δ⁻¹ ^ 2 * Csup) * (M ^ 2 * δ ^ 4) :=
              mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
          _ = Csup * M ^ 2 * δ ^ 2 := hprod
      · rw [Set.indicator_of_notMem hz]
        rw [mem_closedBall, dist_zero_right, not_le] at hz
        obtain ⟨hw0, _, _⟩ := hw₀_outside z hz
        simp [hw0]
    have hint_lhs : Integrable (fun z : ℂ ↦ (w₀ z).re * ‖h z‖ ^ 2) volume := by
      have hre_eq : (fun z : ℂ ↦ (w₀ z).re * ‖h z‖ ^ 2) =
          fun z : ℂ ↦ ((w₀ z).re * ‖z‖ ^ 2) - (B w₀ w₁ w₁ z).re := by
        funext z
        rw [hB011_eq z]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
          zero_mul, sub_zero]
        ring
      rw [hre_eq]
      have h1 : Integrable (fun z : ℂ ↦ (w₀ z).re * ‖z‖ ^ 2) volume := by
        have h1c : Integrable (fun z : ℂ ↦ w₀ z * ((‖z‖ ^ 2 : ℝ) : ℂ)) volume := by
          have hrew : (fun z : ℂ ↦ w₀ z * ((‖z‖ ^ 2 : ℝ) : ℂ)) =
              (SchwartzMap.smulLeftCLM ℂ nsqC w₀ : ℂ → ℂ) := by
            ext z; rw [SchwartzMap.smulLeftCLM_apply_apply hnsqC_tg, hnsqC_eq, smul_eq_mul]; ring
          rw [hrew]
          exact (SchwartzMap.smulLeftCLM ℂ nsqC w₀).integrable
        refine (Complex.reCLM.integrable_comp h1c).congr (Eventually.of_forall fun z ↦ ?_)
        simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
      exact h1.sub (Complex.reCLM.integrable_comp (hB_int w₀ w₁ w₁))
    calc ∫ z : ℂ, (w₀ z).re * ‖h z‖ ^ 2
        ≤ ∫ z : ℂ, (closedBall (0 : ℂ) δ).indicator
            (fun _ : ℂ ↦ Csup * M ^ 2 * δ ^ 2) z :=
          integral_mono hint_lhs hint_ind hpt
      _ = (volume.real (closedBall (0 : ℂ) δ)) * (Csup * M ^ 2 * δ ^ 2) := by
          rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
      _ = Real.pi * Csup * M ^ 2 * δ ^ 4 := by
          rw [measureReal_def, Complex.volume_closedBall]
          simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal hδ_pos.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
          ring
  have hre_main : ∫ z : ℂ, (w₀ z).re * ‖z‖ ^ 2 = ∫ z : ℂ, (χδ z).re := by
    have h1c : Integrable (fun z : ℂ ↦ w₀ z * ((‖z‖ ^ 2 : ℝ) : ℂ)) volume := by
      have hrew : (fun z : ℂ ↦ w₀ z * ((‖z‖ ^ 2 : ℝ) : ℂ)) =
          (SchwartzMap.smulLeftCLM ℂ nsqC w₀ : ℂ → ℂ) := by
        ext z; rw [SchwartzMap.smulLeftCLM_apply_apply hnsqC_tg, hnsqC_eq, smul_eq_mul]; ring
      rw [hrew]
      exact (SchwartzMap.smulLeftCLM ℂ nsqC w₀).integrable
    have hcomm1 : (∫ z : ℂ, w₀ z * ((‖z‖ ^ 2 : ℝ) : ℂ)).re =
        ∫ z : ℂ, (w₀ z * ((‖z‖ ^ 2 : ℝ) : ℂ)).re :=
      (Complex.reCLM.integral_comp_comm h1c).symm
    have hre1 : (∫ z : ℂ, w₀ z * ((‖z‖ ^ 2 : ℝ) : ℂ)).re =
        ∫ z : ℂ, (w₀ z).re * ‖z‖ ^ 2 := by
      rw [hcomm1]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hre2 : (∫ z : ℂ, χδ z).re = ∫ z : ℂ, (χδ z).re :=
      (Complex.reCLM.integral_comp_comm χδ.integrable).symm
    rw [← hre1, ← hre2, hw0_normSq_int]
  have hre_B011 : ∫ z : ℂ, (B w₀ w₁ w₁ z).re =
      (∫ z : ℂ, (w₀ z).re * ‖z‖ ^ 2) - (∫ z : ℂ, (w₀ z).re * ‖h z‖ ^ 2) := by
    have h1 : Integrable (fun z : ℂ ↦ (w₀ z).re * ‖z‖ ^ 2) volume := by
      have h1c : Integrable (fun z : ℂ ↦ w₀ z * ((‖z‖ ^ 2 : ℝ) : ℂ)) volume := by
        have hrew : (fun z : ℂ ↦ w₀ z * ((‖z‖ ^ 2 : ℝ) : ℂ)) =
            (SchwartzMap.smulLeftCLM ℂ nsqC w₀ : ℂ → ℂ) := by
          ext z; rw [SchwartzMap.smulLeftCLM_apply_apply hnsqC_tg, hnsqC_eq, smul_eq_mul]; ring
        rw [hrew]
        exact (SchwartzMap.smulLeftCLM ℂ nsqC w₀).integrable
      refine (Complex.reCLM.integrable_comp h1c).congr (Eventually.of_forall fun z ↦ ?_)
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    have h2 : Integrable (fun z : ℂ ↦ (w₀ z).re * ‖h z‖ ^ 2) volume := by
      have hre_eq : (fun z : ℂ ↦ (w₀ z).re * ‖h z‖ ^ 2) =
          fun z : ℂ ↦ ((w₀ z).re * ‖z‖ ^ 2) - (B w₀ w₁ w₁ z).re := by
        funext z
        rw [hB011_eq z]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
          zero_mul, sub_zero]
        ring
      rw [hre_eq]
      exact h1.sub (Complex.reCLM.integrable_comp (hB_int w₀ w₁ w₁))
    have hfun : (fun z : ℂ ↦ (B w₀ w₁ w₁ z).re) =
        fun z : ℂ ↦ (w₀ z).re * ‖z‖ ^ 2 - (w₀ z).re * ‖h z‖ ^ 2 := by
      funext z
      rw [hB011_eq z]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        zero_mul, sub_zero]
      ring
    rw [hfun, integral_sub h1 h2]
  have hre_zero : ∫ z : ℂ, (B w₀ w₁ w₁ z).re = 0 := by
    have hcomm := (Complex.reCLM.integral_comp_comm (hB_int w₀ w₁ w₁)).symm
    rw [hC2_simp] at hcomm
    simp only [map_zero, Complex.reCLM_apply] at hcomm
    exact hcomm.symm
  have hsmall : Csup * M ^ 2 * δ ^ 2 ≤ 1 / 8 := by
    have hmul1 : (8 * Csup * M ^ 2 + 1) * δ ≤ 1 := by
      rw [← le_div_iff₀' (by positivity)]
      exact hδ_le_bound
    have hmul2 : Csup * M ^ 2 * δ ≤ 1 / 8 := by nlinarith
    have hmul3 : Csup * M ^ 2 * δ ^ 2 = (Csup * M ^ 2 * δ) * δ := by ring
    nlinarith [sq_nonneg δ]
  have hstrict : Real.pi * Csup * M ^ 2 * δ ^ 4 < (Real.pi / 4) * δ ^ 2 := by
    have hpiδ : 0 < Real.pi * δ ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hδ_pos)
    calc Real.pi * Csup * M ^ 2 * δ ^ 4
        = (Real.pi * δ ^ 2) * (Csup * M ^ 2 * δ ^ 2) := by ring
      _ ≤ (Real.pi * δ ^ 2) * (1 / 8) :=
          mul_le_mul_of_nonneg_left hsmall hpiδ.le
      _ < (Real.pi / 4) * δ ^ 2 := by linarith
  linarith

end

end Papers.arxiv_2511_20579

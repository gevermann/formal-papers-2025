module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, Yutong Yan, "The predicable
   dance of random walk: local limit theorems on finitely-generated abelian groups",
   arXiv:2507.00399 (v1), https://arxiv.org/abs/2507.00399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gaussian.Density
public import Papers.arxiv_2507_00399.GaussianMoments

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Heat Kernel, Local Limit Integral Approximation & Uniform Time-Shift

This module defines the Gaussian heat kernel `heatKernel` (using the inverse covariance matrix
`(walkCovMatrix p)⁻¹`), bridges it to `TauCeti.Probability.multivariateGaussianPDFReal`, proves its
Fourier inversion integral formula `ofReal_heatKernel_eq_fourier_integral`, establishes the uniform
local Gaussian integral approximation `exists_torusBox_local_limit_approx` (Lemma 4.6), and proves
the uniform time-shift asymptotics `tendsto_uniform_heatKernel_shift` used in Theorem 3.5 of
Evan Randles and Yutong Yan, *"The predicable dance of random walk: local limit theorems on
finitely-generated abelian groups"*, `arXiv:2507.00399v1`, under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2507_00399

open Asymptotics Filter MeasureTheory Multiplicative ProbabilityTheory
open scoped BigOperators ENNReal Matrix MeasureTheory NNReal Real Topology

/-! ### Heat Kernel `heatKernel`, Gaussian PDF Bridge, Lemma 4.6 & Uniform Time-Shift -/
/-- Gaussian heat kernel
`K_p^t(y) = (2\pi t)^{-d/2} (\sqrt{\det \Gamma})^{-1} \exp(- (y \cdot \Gamma^{-1} y) / (2t))`. -/
def heatKernel {d : ℕ} (p : PMF (Fin d → ℤ)) (t : ℝ) (y : Fin d → ℝ) : ℝ :=
  (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * (Real.sqrt (walkCovMatrix p).det)⁻¹ *
    Real.exp (-(y ⬝ᵥ (walkCovMatrix p)⁻¹ *ᵥ y) / (2 * t))
theorem heatKernel_def {d : ℕ} (p : PMF (Fin d → ℤ)) (t : ℝ) (y : Fin d → ℝ) :
    heatKernel p t y = (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * (Real.sqrt (walkCovMatrix p).det)⁻¹ *
      Real.exp (-(y ⬝ᵥ (walkCovMatrix p)⁻¹ *ᵥ y) / (2 * t)) := by rfl
@[simp] theorem heatKernel_apply {d : ℕ} (p : PMF (Fin d → ℤ)) (t : ℝ) (y : Fin d → ℝ) :
    heatKernel p t y = (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * (Real.sqrt (walkCovMatrix p).det)⁻¹ *
      Real.exp (-(y ⬝ᵥ (walkCovMatrix p)⁻¹ *ᵥ y) / (2 * t)) := by rfl
/-- For `0 < t` and `(walkCovMatrix p).PosDef`, `heatKernel p t y` is strictly positive. -/
theorem heatKernel_pos {d : ℕ} {p : PMF (Fin d → ℤ)} {t : ℝ} (ht : 0 < t)
    (hpos : (walkCovMatrix p).PosDef) (y : Fin d → ℝ) : 0 < heatKernel p t y := by
  have := hpos.det_pos; rw [heatKernel_def]; positivity
private lemma inv_smul_matrix_of_posDef {d : ℕ} {t : ℝ} (ht : 0 < t)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hpos : Γ.PosDef) : (t • Γ)⁻¹ = t⁻¹ • Γ⁻¹ := by
  let _ := hpos.isUnit.invertible
  exact Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul,
      Matrix.mul_inv_of_invertible])
private lemma inner_toEuclideanLin_toLp {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℝ) :
    inner ℝ (WithLp.toLp 2 y) (M.toEuclideanLin (WithLp.toLp 2 y)) = y ⬝ᵥ M *ᵥ y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]; exact dotProduct_comm (M *ᵥ y) y
/-- Canonical bridge identifying `heatKernel p t y` with
`TauCeti.Probability.multivariateGaussianPDFReal 0 (t • walkCovMatrix p) (WithLp.toLp 2 y)`. -/
theorem heatKernel_eq_multivariateGaussianPDFReal {d : ℕ} {p : PMF (Fin d → ℤ)} {t : ℝ}
    (ht : 0 < t) (hpos : (walkCovMatrix p).PosDef) (y : Fin d → ℝ) :
    heatKernel p t y =
      TauCeti.Probability.multivariateGaussianPDFReal
        0 (t • walkCovMatrix p) (WithLp.toLp 2 y) := by
  have hdet : 0 < (walkCovMatrix p).det := hpos.det_pos
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rw [Fintype.card_fin, sub_zero, inv_smul_matrix_of_posDef ht hpos, map_smul,
    LinearMap.smul_apply, inner_smul_right, inner_toEuclideanLin_toLp, Matrix.det_smul,
    Fintype.card_fin, Real.mul_rpow (pow_nonneg ht.le d) hdet.le, ← Real.rpow_natCast t d,
    ← Real.rpow_mul ht.le, show (d : ℝ) * (-(1 : ℝ) / 2) = -(d : ℝ) / 2 by ring,
    ← mul_assoc ((2 * Real.pi) ^ (-(d : ℝ) / 2)), ← Real.mul_rpow Real.two_pi_pos.le ht.le,
    show (walkCovMatrix p).det ^ (-(1 : ℝ) / 2) = (Real.sqrt (walkCovMatrix p).det)⁻¹ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdet.le]; congr 1; ring,
    heatKernel_def]
  congr 2; ring
/-- Fourier inversion representation of the Gaussian heat kernel `heatKernel p t y`. -/
theorem ofReal_heatKernel_eq_fourier_integral {d : ℕ} {p : PMF (Fin d → ℤ)} {t : ℝ}
    (ht : 0 < t) (hpos : (walkCovMatrix p).PosDef) (y : Fin d → ℝ) :
    (heatKernel p t y : ℂ) = (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
      ∫ β : Fin d → ℝ,
        Complex.exp (-(t : ℂ) * ((β ⬝ᵥ walkCovMatrix p *ᵥ β : ℝ) : ℂ) / 2) *
          Complex.exp (-Complex.I * ((β ⬝ᵥ y : ℝ) : ℂ)) := by
  let Γ := walkCovMatrix p
  have hdet : 0 < Γ.det := hpos.det_pos
  let S : Matrix (Fin d) (Fin d) ℝ := (t • Γ)⁻¹
  have hS_pos : S.PosDef := (hpos.smul ht).inv
  have hS_inv : S⁻¹ = t • Γ := by
    let _ := (hpos.smul ht).isUnit.invertible; exact Matrix.inv_inv_of_invertible (t • Γ)
  have hS_det : S.det = (t ^ d * Γ.det)⁻¹ := by
    let _ := (hpos.smul ht).isUnit.invertible
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Matrix.det_smul, Fintype.card_fin]
  have hcf := ProbabilityTheory.charFun_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin d)))
    hS_pos.posSemidef (WithLp.toLp 2 (-y))
  rw [MeasureTheory.charFun_apply, TauCeti.Probability.multivariateGaussian_eq_withDensity hS_pos 0,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S)
      (Filter.Eventually.of_forall fun x ↦
        TauCeti.Probability.multivariateGaussianPDF_lt_top 0 S x),
    ← (PiLp.volume_preserving_toLp (Fin d)).map_eq, ← MeasurableEquiv.coe_toLp 2 (Fin d → ℝ),
    MeasureTheory.integral_map_equiv (MeasurableEquiv.toLp 2 (Fin d → ℝ))] at hcf
  let C : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * (t ^ d * Γ.det) ^ ((1 : ℝ) / 2)
  have hpdf (β : Fin d → ℝ) :
      (TauCeti.Probability.multivariateGaussianPDF 0 S
        (MeasurableEquiv.toLp 2 (Fin d → ℝ) β)).toReal =
      C * Real.exp (-t * (β ⬝ᵥ Γ *ᵥ β) / 2) := by
    rw [TauCeti.Probability.toReal_multivariateGaussianPDF,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only [MeasurableEquiv.coe_toLp]
    rw [Fintype.card_fin, sub_zero, hS_inv, map_smul, LinearMap.smul_apply, inner_smul_right,
      inner_toEuclideanLin_toLp, hS_det, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), show -(-(1 : ℝ) / 2) = (1 : ℝ) / 2 by ring]
    dsimp only [C]; congr 1; congr 1; ring
  have hlhs_eq :
      (∫ β : Fin d → ℝ,
        (TauCeti.Probability.multivariateGaussianPDF 0 S
          (MeasurableEquiv.toLp 2 (Fin d → ℝ) β)).toReal •
          Complex.exp (↑(inner ℝ (MeasurableEquiv.toLp 2 (Fin d → ℝ) β)
            (MeasurableEquiv.toLp 2 (Fin d → ℝ) (-y))) * Complex.I)) =
      (C : ℂ) * ∫ β : Fin d → ℝ,
        Complex.exp (-(t : ℂ) * ((β ⬝ᵥ Γ *ᵥ β : ℝ) : ℂ) / 2) *
          Complex.exp (-Complex.I * ((β ⬝ᵥ y : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun β ↦ ?_)
    have hβ := hpdf β; dsimp only at hβ ⊢
    rw [hβ, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc]
    congr 1; congr 1
    · congr 1; push_cast; ring
    · congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, MeasurableEquiv.coe_toLp, WithLp.ofLp_toLp, neg_dotProduct,
        dotProduct_comm y β]
      push_cast; ring
  have hrhs_eq :
      Complex.exp (↑(inner ℝ (MeasurableEquiv.toLp 2 (Fin d → ℝ) (-y))
        (0 : EuclideanSpace ℝ (Fin d))) * Complex.I -
        (((MeasurableEquiv.toLp 2 (Fin d → ℝ) (-y)).ofLp ⬝ᵥ S *ᵥ
          (MeasurableEquiv.toLp 2 (Fin d → ℝ) (-y)).ofLp : ℝ) : ℂ) / 2) =
      (Real.exp (-(y ⬝ᵥ Γ⁻¹ *ᵥ y) / (2 * t)) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1
    dsimp only [S, Γ, MeasurableEquiv.coe_toLp, WithLp.ofLp_toLp]
    rw [inv_smul_matrix_of_posDef ht hpos]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.mulVec_neg,
      neg_dotProduct, dotProduct_neg, neg_neg]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    push_cast; ring
  rw [hlhs_eq, hrhs_eq] at hcf
  have hpre : (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * (Real.sqrt Γ.det)⁻¹ * C =
      (2 * Real.pi) ^ (-(d : ℝ)) := by
    have ht_pow : (t ^ d * Γ.det) ^ ((1 : ℝ) / 2) = t ^ ((d : ℝ) / 2) * Real.sqrt Γ.det := by
      rw [Real.mul_rpow (pow_nonneg ht.le d) hdet.le, ← Real.rpow_natCast t d,
        ← Real.rpow_mul ht.le, show (d : ℝ) * ((1 : ℝ) / 2) = (d : ℝ) / 2 by ring,
        Real.sqrt_eq_rpow]
    dsimp only [C]; rw [ht_pow, Real.mul_rpow Real.two_pi_pos.le ht.le]
    have ht0 : t ^ (-(d : ℝ) / 2) * t ^ ((d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add ht, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have hπ2 : (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) =
        (2 * Real.pi) ^ (-(d : ℝ)) := by
      rw [← Real.rpow_add Real.two_pi_pos]; congr 1; ring
    calc (2 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * (Real.sqrt Γ.det)⁻¹ *
            ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (t ^ ((d : ℝ) / 2) * Real.sqrt Γ.det))
        = ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
            (t ^ (-(d : ℝ) / 2) * t ^ ((d : ℝ) / 2)) *
            ((Real.sqrt Γ.det)⁻¹ * Real.sqrt Γ.det) := by ring
      _ = (2 * Real.pi) ^ (-(d : ℝ)) := by
          rw [hπ2, ht0, inv_mul_cancel₀ (Real.sqrt_pos.mpr hdet).ne']; ring
  dsimp only [Γ] at hcf hpre
  rw [heatKernel_def, Complex.ofReal_mul, ← hcf, ← mul_assoc, ← Complex.ofReal_mul, hpre]
private lemma integrable_exp_neg_mul_quadForm {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hpos : Γ.PosDef) {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : Fin d → ℝ ↦ Real.exp (-c * (u ⬝ᵥ Γ *ᵥ u))) := by
  let S : Matrix (Fin d) (Fin d) ℝ := ((2 * c) • Γ)⁻¹
  have hS_pos : S.PosDef := (hpos.smul (by positivity : 0 < 2 * c)).inv
  have hS_inv : S⁻¹ = (2 * c) • Γ := by
    let _ := (hpos.smul (by positivity : 0 < 2 * c)).isUnit.invertible
    exact Matrix.inv_inv_of_invertible ((2 * c) • Γ)
  have hl : (∫⁻ u : Fin d → ℝ,
      TauCeti.Probability.multivariateGaussianPDF 0 S (MeasurableEquiv.toLp 2 (Fin d → ℝ) u)) ≠
      ⊤ := by
    rw [← MeasureTheory.lintegral_map_equiv _ (MeasurableEquiv.toLp 2 (Fin d → ℝ)),
      MeasurableEquiv.coe_toLp, (PiLp.volume_preserving_toLp (Fin d)).map_eq, ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ,
      ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS_pos 0]
    simp
  have hint_pdf : Integrable (fun u : Fin d → ℝ ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 S
        (MeasurableEquiv.toLp 2 (Fin d → ℝ) u)) :=
    ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 S).comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable |>.aestronglyMeasurable,
      lt_top_iff_ne_top.mpr <| ne_top_of_le_ne_top hl <| lintegral_mono fun u ↦ by
        rw [TauCeti.Probability.multivariateGaussianPDF_def, ← ofReal_norm,
          Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S _)]⟩
  let K : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hK_pos : 0 < K := by have := hS_pos.det_pos; positivity
  rw [show (fun u : Fin d → ℝ ↦ Real.exp (-c * (u ⬝ᵥ Γ *ᵥ u))) =
    fun u ↦ K⁻¹ * TauCeti.Probability.multivariateGaussianPDFReal 0 S
      (MeasurableEquiv.toLp 2 (Fin d → ℝ) u) by
    ext u; rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only [MeasurableEquiv.coe_toLp]
    rw [Fintype.card_fin, sub_zero, hS_inv, map_smul, LinearMap.smul_apply, inner_smul_right,
      inner_toEuclideanLin_toLp, ← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
    congr 1; ring]
  exact hint_pdf.const_mul K⁻¹
private lemma mem_euclidBox_sqrt_iff {d : ℕ} {δ : ℝ} {n : ℕ} (hn : 1 ≤ n) {u : Fin d → ℝ} :
    u ∈ euclidBox d (Real.sqrt n * δ) ↔ (Real.sqrt n)⁻¹ • u ∈ euclidBox d δ := by
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  refine ⟨fun hu ↦ mem_euclidBox.mpr fun i ↦ ?_, fun hu ↦ mem_euclidBox.mpr fun i ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := mem_euclidBox.mp hu i
    rw [Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [inv_mul_cancel₀ hsn.ne', inv_pos.mpr hsn],
      (inv_mul_lt_iff₀ hsn).mpr h2⟩
  · obtain ⟨h1, h2⟩ := mem_euclidBox.mp hu i
    rw [Pi.smul_apply, smul_eq_mul] at h1 h2
    have h1' : (Real.sqrt n)⁻¹ * (-u i) < δ := by linarith
    have h1'' := (inv_mul_lt_iff₀ hsn).mp h1'
    have h2' := (inv_mul_lt_iff₀ hsn).mp h2
    exact ⟨by linarith, h2'⟩
private lemma tendsto_gaussian_tail_integral {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hpos : Γ.PosDef) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
      ∫ u : Fin d → ℝ, (euclidBox d (Real.sqrt n * δ))ᶜ.indicator
        (fun u ↦ Real.exp (-(u ⬝ᵥ Γ *ᵥ u) / 2)) u) atTop (𝓝 0) := by
  have hdom : Integrable (fun u : Fin d → ℝ ↦ Real.exp (-(u ⬝ᵥ Γ *ᵥ u) / 2)) := by
    simpa [show ∀ x : ℝ, -x / 2 = -(1 / 2) * x from fun _ ↦ by ring] using
      integrable_exp_neg_mul_quadForm hpos (by positivity : (0 : ℝ) < 1 / 2)
  have hs_open (n : ℕ) : IsOpen (euclidBox d (Real.sqrt n * δ)) :=
    euclidBox_def d _ ▸ isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hsqrt : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h0 : Tendsto (fun n : ℕ ↦ ∫ u : Fin d → ℝ,
      (euclidBox d (Real.sqrt n * δ))ᶜ.indicator (fun u ↦ Real.exp (-(u ⬝ᵥ Γ *ᵥ u) / 2)) u)
      atTop (𝓝 (∫ _ : Fin d → ℝ, (0 : ℝ))) :=
    tendsto_integral_of_dominated_convergence (fun u ↦ Real.exp (-(u ⬝ᵥ Γ *ᵥ u) / 2))
      (fun n ↦ hdom.aestronglyMeasurable.indicator (hs_open n).measurableSet.compl) hdom
      (fun n ↦ Filter.Eventually.of_forall fun u ↦ by
        by_cases hu : u ∈ (euclidBox d (Real.sqrt n * δ))ᶜ <;>
          simp [hu, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_nonneg])
      (Filter.Eventually.of_forall fun u ↦ tendsto_const_nhds.congr' (by
        have hdiv : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ * ‖u‖) atTop (𝓝 0) := by
          simpa using hsqrt.mul_const ‖u‖
        filter_upwards [eventually_ge_atTop 1, hdiv.eventually (Iio_mem_nhds hδ)] with n hn hlt
        have humem : u ∈ euclidBox d (Real.sqrt n * δ) :=
          (mem_euclidBox_sqrt_iff hn).mpr <| mem_euclidBox.mpr fun i ↦ abs_lt.mp <| by
            rw [Pi.smul_apply, smul_eq_mul, abs_mul,
              abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n))]
            exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i)
              (inv_nonneg.mpr (Real.sqrt_nonneg n))).trans_lt hlt
        simp [humem]))
  rwa [integral_zero] at h0
private lemma tendsto_box_remainder_integral {d : ℕ} (hd : 0 < d) {p : PMF (Fin d → ℤ)}
    (hp2 : HasFiniteSecondMoment p) (hpos : (walkCovMatrix p).PosDef)
    {δ : ℝ} (hδ : 0 < δ)
    (henv : ∀ u ∈ euclidBox d δ,
      ‖fourierTransformIntVec p u‖ ≤ Real.exp (-(u ⬝ᵥ walkCovMatrix p *ᵥ u) / 4))
    (hnz : ∀ u ∈ euclidBox d δ, fourierTransformIntVec p u ≠ 0) :
    Tendsto (fun n : ℕ ↦ ∫ u : Fin d → ℝ,
      (euclidBox d (Real.sqrt n * δ)).indicator (fun u ↦
        ‖fourierTransformIntVec p ((Real.sqrt n)⁻¹ • u) ^ n -
          Complex.exp (Complex.I * ((Real.sqrt n : ℂ) * ((walkMean p ⬝ᵥ u : ℝ) : ℂ)) -
            ((u ⬝ᵥ walkCovMatrix p *ᵥ u : ℝ) : ℂ) / 2)‖) u) atTop (𝓝 0) := by
  let Γ := walkCovMatrix p; let μ := walkMean p
  let s : ℕ → Set (Fin d → ℝ) := fun n ↦ euclidBox d (Real.sqrt n * δ)
  let f : ℕ → (Fin d → ℝ) → ℝ := fun n u ↦ (s n).indicator (fun u ↦
    ‖fourierTransformIntVec p ((Real.sqrt n)⁻¹ • u) ^ n -
      Complex.exp (Complex.I * ((Real.sqrt n : ℂ) * ((μ ⬝ᵥ u : ℝ) : ℂ)) -
        ((u ⬝ᵥ Γ *ᵥ u : ℝ) : ℂ) / 2)‖) u
  have hs_open (n : ℕ) : IsOpen (s n) := by
    dsimp only [s]; rw [euclidBox_def]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hdom : Integrable (fun u : Fin d → ℝ ↦ 2 * Real.exp (-(u ⬝ᵥ Γ *ᵥ u) / 4)) := by
    simpa [show ∀ x : ℝ, -x / 4 = -(1 / 4) * x from fun _ ↦ by ring] using
      (integrable_exp_neg_mul_quadForm hpos (by positivity : (0 : ℝ) < 1 / 4)).const_mul 2
  have hf_meas (n : ℕ) : AEStronglyMeasurable (f n) volume := by
    have hc1 : Continuous fun u : Fin d → ℝ ↦
        fourierTransformIntVec p ((Real.sqrt n)⁻¹ • u) ^ n :=
      ((continuous_fourierTransformIntVec p).comp (continuous_id.const_smul (Real.sqrt n)⁻¹)).pow n
    have hc2 : Continuous fun u : Fin d → ℝ ↦
        Complex.exp (Complex.I * ((Real.sqrt n : ℂ) * ((μ ⬝ᵥ u : ℝ) : ℂ)) -
          ((u ⬝ᵥ Γ *ᵥ u : ℝ) : ℂ) / 2) := by
      simp only [dotProduct, Matrix.mulVec]; fun_prop
    exact (hc1.sub hc2).norm.aestronglyMeasurable.indicator (hs_open n).measurableSet
  have hf_bound (n : ℕ) (u : Fin d → ℝ) :
      ‖f n u‖ ≤ 2 * Real.exp (-(u ⬝ᵥ Γ *ᵥ u) / 4) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hs0 : s 0 = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ by
        have h := mem_euclidBox.mp hx ⟨0, hd⟩; simp at h
      simp only [f, hs0, Set.indicator_empty, norm_zero]; positivity
    · by_cases hu : u ∈ s n
      · simp only [f, Set.indicator_of_mem hu, Real.norm_of_nonneg (norm_nonneg _)]
        have h1 : ‖fourierTransformIntVec p ((Real.sqrt n)⁻¹ • u) ^ n‖ ≤
            Real.exp (-(u ⬝ᵥ Γ *ᵥ u) / 4) := by
          rw [norm_pow]
          have he : ‖fourierTransformIntVec p ((Real.sqrt n)⁻¹ • u)‖ ≤
              Real.exp (-(((Real.sqrt n)⁻¹ • u) ⬝ᵥ Γ *ᵥ ((Real.sqrt n)⁻¹ • u)) / 4) :=
            henv _ ((mem_euclidBox_sqrt_iff hn).mp hu)
          rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
            ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at he
          refine (pow_le_pow_left₀ (norm_nonneg _) he n).trans_eq ?_
          rw [← Real.exp_nat_mul]; congr 1
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp
        have h2 : ‖Complex.exp (Complex.I * ((Real.sqrt n : ℂ) * ((μ ⬝ᵥ u : ℝ) : ℂ)) -
            ((u ⬝ᵥ Γ *ᵥ u : ℝ) : ℂ) / 2)‖ ≤ Real.exp (-(u ⬝ᵥ Γ *ᵥ u) / 4) := by
          rw [Complex.norm_exp, show Complex.I * ((Real.sqrt n : ℂ) * ((μ ⬝ᵥ u : ℝ) : ℂ)) -
              ((u ⬝ᵥ Γ *ᵥ u : ℝ) : ℂ) / 2 =
            ((-(u ⬝ᵥ Γ *ᵥ u) / 2 : ℝ) : ℂ) +
              ((Real.sqrt n * (μ ⬝ᵥ u) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
          have hq : 0 ≤ u ⬝ᵥ Γ *ᵥ u := by simpa using hpos.posSemidef.dotProduct_mulVec_nonneg u
          exact Real.exp_le_exp.mpr (by linarith)
        exact (norm_sub_le _ _).trans (by linarith)
      · simp only [f, Set.indicator_of_notMem hu, norm_zero]; positivity
  have hsqrt : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hf_tendsto (u : Fin d → ℝ) : Tendsto (fun n ↦ f n u) atTop (𝓝 0) := by
    let R : (Fin d → ℝ) → ℂ := fun v ↦ Complex.log (fourierTransformIntVec p v) -
      (Complex.I * ((μ ⬝ᵥ v : ℝ) : ℂ) - ((v ⬝ᵥ Γ *ᵥ v : ℝ) : ℂ) / 2)
    have hsmul : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ • u) atTop (𝓝 0) := by
      simpa using hsqrt.smul_const u
    have hnR : Tendsto (fun n : ℕ ↦ (n : ℂ) * R ((Real.sqrt n)⁻¹ • u)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro η hη
      by_cases hu0 : u = 0
      · subst hu0; filter_upwards with n; simp [R, hη]
      · have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
        have ho_ev := hsmul.eventually ((Asymptotics.isLittleO_iff.mp
          (isLittleO_log_fourierTransformIntVec hp2)) (show 0 < η / (2 * ‖u‖ ^ 2) by positivity))
        filter_upwards [eventually_ge_atTop 1, ho_ev] with n hn hle
        rw [dist_zero_right, norm_mul, Complex.norm_natCast]
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n)), mul_pow, inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg n)] at hle
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        calc (n : ℝ) * ‖R ((Real.sqrt n)⁻¹ • u)‖
            ≤ (n : ℝ) * (η / (2 * ‖u‖ ^ 2) * ((n : ℝ)⁻¹ * ‖u‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)
          _ = η / 2 := by field_simp
          _ < η := by linarith
    have hexp0 : Tendsto (fun n : ℕ ↦ Complex.exp ((n : ℂ) * R ((Real.sqrt n)⁻¹ • u)) - 1)
        atTop (𝓝 0) := by
      simpa using ((Complex.continuous_exp.tendsto 0).comp hnR).sub
        (tendsto_const_nhds (x := (1 : ℂ)))
    have hexp_tendsto := hexp0.norm.mul_const (Real.exp (-(u ⬝ᵥ Γ *ᵥ u) / 2))
    rw [norm_zero, zero_mul] at hexp_tendsto
    refine hexp_tendsto.congr' ?_
    have hdiv : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ * ‖u‖) atTop (𝓝 0) := by
      simpa using hsqrt.mul_const ‖u‖
    filter_upwards [eventually_ge_atTop 1, hdiv.eventually (Iio_mem_nhds hδ)] with n hn hlt
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hus : u ∈ s n := (mem_euclidBox_sqrt_iff hn).mpr <|
      mem_euclidBox.mpr fun i ↦ abs_lt.mp <| by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n))]
        exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i)
          (inv_nonneg.mpr (Real.sqrt_nonneg n))).trans_lt hlt
    simp only [f, Set.indicator_of_mem hus]
    have hpow : fourierTransformIntVec p ((Real.sqrt n)⁻¹ • u) ^ n =
        Complex.exp ((n : ℂ) * Complex.log (fourierTransformIntVec p ((Real.sqrt n)⁻¹ • u))) := by
      rw [Complex.exp_nat_mul, Complex.exp_log (hnz _ ((mem_euclidBox_sqrt_iff hn).mp hus))]
    have hlin : (n : ℂ) * Complex.log (fourierTransformIntVec p ((Real.sqrt n)⁻¹ • u)) =
        (Complex.I * ((Real.sqrt n : ℂ) * ((μ ⬝ᵥ u : ℝ) : ℂ)) -
          ((u ⬝ᵥ Γ *ᵥ u : ℝ) : ℂ) / 2) + (n : ℂ) * R ((Real.sqrt n)⁻¹ • u) := by
      have hn_sqrt_real : (n : ℝ) * (Real.sqrt n)⁻¹ = Real.sqrt n := by
        calc (n : ℝ) * (Real.sqrt n)⁻¹
            = (Real.sqrt n * Real.sqrt n) * (Real.sqrt n)⁻¹ := by
              rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
          _ = Real.sqrt n * (Real.sqrt n * (Real.sqrt n)⁻¹) := mul_assoc _ _ _
          _ = Real.sqrt n := by rw [mul_inv_cancel₀ hsn.ne', mul_one]
      have hn_sqrt : (n : ℂ) * ((Real.sqrt n)⁻¹ : ℝ) = (Real.sqrt n : ℂ) := by
        exact_mod_cast hn_sqrt_real
      have hn_inv : (n : ℂ) * (((n : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
        norm_cast; exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
      have hsq_inv : (Real.sqrt n)⁻¹ * ((Real.sqrt n)⁻¹ * (u ⬝ᵥ Γ *ᵥ u)) =
          (n : ℝ)⁻¹ * (u ⬝ᵥ Γ *ᵥ u) := by
        rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      dsimp only [R]
      rw [dotProduct_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hsq_inv, Complex.ofReal_mul, Complex.ofReal_mul]
      linear_combination (Complex.I * ((μ ⬝ᵥ u : ℝ) : ℂ)) * hn_sqrt -
        (((u ⬝ᵥ Γ *ᵥ u : ℝ) : ℂ) / 2) * hn_inv
    rw [hpow, hlin, Complex.exp_add, show
      Complex.exp (Complex.I * ((Real.sqrt n : ℂ) * ((μ ⬝ᵥ u : ℝ) : ℂ)) -
        ((u ⬝ᵥ Γ *ᵥ u : ℝ) : ℂ) / 2) * Complex.exp ((n : ℂ) * R ((Real.sqrt n)⁻¹ • u)) -
      Complex.exp (Complex.I * ((Real.sqrt n : ℂ) * ((μ ⬝ᵥ u : ℝ) : ℂ)) -
        ((u ⬝ᵥ Γ *ᵥ u : ℝ) : ℂ) / 2) =
      Complex.exp (Complex.I * ((Real.sqrt n : ℂ) * ((μ ⬝ᵥ u : ℝ) : ℂ)) -
        ((u ⬝ᵥ Γ *ᵥ u : ℝ) : ℂ) / 2) * (Complex.exp ((n : ℂ) * R ((Real.sqrt n)⁻¹ • u)) - 1)
      by ring, norm_mul, Complex.norm_exp,
      show Complex.I * ((Real.sqrt n : ℂ) * ((μ ⬝ᵥ u : ℝ) : ℂ)) -
          ((u ⬝ᵥ Γ *ᵥ u : ℝ) : ℂ) / 2 =
        ((-(u ⬝ᵥ Γ *ᵥ u) / 2 : ℝ) : ℂ) +
          ((Real.sqrt n * (μ ⬝ᵥ u) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [mul_comm]
  simpa using tendsto_integral_of_dominated_convergence
    (fun u ↦ 2 * Real.exp (-(u ⬝ᵥ Γ *ᵥ u) / 4)) hf_meas hdom
    (fun n ↦ Filter.Eventually.of_forall (hf_bound n))
    (Filter.Eventually.of_forall hf_tendsto)
/-- Local Gaussian integral approximation on arbitrarily small neighborhoods `torusBox d δ` of `0`
in `Torus d`, uniformly in `b ∈ ℤ^d`. -/
theorem exists_torusBox_local_limit_approx {d : ℕ} (hd : 0 < d) {p : PMF (Fin d → ℤ)}
    (hp2 : HasFiniteSecondMoment p) (hdim : IsGenuinelyFullDimWalk p)
    {ε δ_max : ℝ} (hε : 0 < ε) (hδ_max : 0 < δ_max) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (min δ_max Real.pi),
      (∀ u ∈ euclidBox d δ,
        ‖fourierTransformIntVec p u‖ ≤ Real.exp (-(u ⬝ᵥ walkCovMatrix p *ᵥ u) / 4)) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ b : Fin d → ℤ,
        ‖(∫ η in torusBox d δ,
            fourierTransform p (torusDualEquiv d (Multiplicative.ofAdd η)) ^ n *
              charEval (torusDualEquiv d (Multiplicative.ofAdd η)) (-b) ∂(torusHaar d)) -
          (heatKernel p n (intCastVec b - (n : ℝ) • walkMean p) : ℂ)‖ <
            ε / (n : ℝ) ^ ((d : ℝ) / 2) := by
  have hpos := posDef_walkCovMatrix hp2 hdim
  obtain ⟨δ₀, ⟨hδ₀_pos, _⟩, henv₀⟩ := exists_euclidBox_norm_fourierTransformIntVec_le hp2 hdim
  obtain ⟨δ₁, hδ₁_pos, hδ₁_nz⟩ := Metric.eventually_nhds_iff.mp
    (((continuous_fourierTransformIntVec p).continuousAt (x := 0)).eventually_ne
      (y := (0 : ℂ)) (by simp))
  let m : ℝ := min (min δ₀ δ₁) (min δ_max Real.pi)
  have hm_pos : 0 < m := lt_min (lt_min hδ₀_pos hδ₁_pos) (lt_min hδ_max Real.pi_pos)
  let δ : ℝ := m / 2
  have hδ_pos : 0 < δ := half_pos hm_pos
  have hδ_lt_m : δ < m := half_lt_self hm_pos
  have hδ_lt_min : δ < min δ_max Real.pi := hδ_lt_m.trans_le (min_le_right _ _)
  have hδ_π : δ ≤ Real.pi := hδ_lt_min.le.trans (min_le_right _ _)
  have hδ_le_δ₀ : δ ≤ δ₀ := hδ_lt_m.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_le_δ₁ : δ ≤ δ₁ := hδ_lt_m.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have henv : ∀ u ∈ euclidBox d δ,
      ‖fourierTransformIntVec p u‖ ≤ Real.exp (-(u ⬝ᵥ walkCovMatrix p *ᵥ u) / 4) := fun u hu ↦
    henv₀ u (mem_euclidBox.mpr fun i ↦
      ⟨by linarith [(mem_euclidBox.mp hu i).1], by linarith [(mem_euclidBox.mp hu i).2]⟩)
  have hnz_box : ∀ u ∈ euclidBox d δ, fourierTransformIntVec p u ≠ 0 := fun u hu ↦
    hδ₁_nz <| by
      simpa [dist_zero_right] using
        ((pi_norm_lt_iff hδ_pos).mpr fun i ↦ by
          rw [Real.norm_eq_abs]; exact abs_lt.mpr (mem_euclidBox.mp hu i)).trans_le hδ_le_δ₁
  refine ⟨δ, ⟨hδ_pos, hδ_lt_min⟩, henv, ?_⟩
  have hsum_tendsto := (tendsto_box_remainder_integral hd hp2 hpos hδ_pos henv hnz_box).add
    (tendsto_gaussian_tail_integral hpos hδ_pos)
  rw [add_zero] at hsum_tendsto
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop 1).and (hsum_tendsto.eventually (Iio_mem_nhds hε)))
  refine ⟨N₀, fun n hn b ↦ ?_⟩
  obtain ⟨hn1, hsum_lt⟩ := hN₀ n hn
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hnd_pos : 0 < (n : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  rw [lt_div_iff₀ hnd_pos, mul_comm]
  let s : Set (Fin d → ℝ) := euclidBox d (Real.sqrt n * δ)
  have hs_open : IsOpen s := by
    dsimp only [s]; rw [euclidBox_def]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have htorus_cont : Continuous fun η : Torus d ↦
      fourierTransform p (torusDualEquiv d (Multiplicative.ofAdd η)) ^ n *
        charEval (torusDualEquiv d (Multiplicative.ofAdd η)) (-b) :=
    (((continuous_fourierTransform p).comp
      ((torusDualEquiv d).continuous.comp continuous_ofAdd)).pow n).mul
      ((continuous_charEval (-b)).comp ((torusDualEquiv d).continuous.comp continuous_ofAdd))
  rw [setIntegral_torusBox_eq hδ_pos hδ_π htorus_cont.continuousOn,
    ofReal_heatKernel_eq_fourier_integral hn_pos hpos (intCastVec b - (n : ℝ) • walkMean p),
    Complex.ofReal_natCast]
  have hjac : (((Real.sqrt n)⁻¹ ^ Module.finrank ℝ (Fin d → ℝ))⁻¹ : ℝ) =
      (n : ℝ) ^ ((d : ℝ) / 2) := by
    rw [Module.finrank_fin_fun, inv_pow, inv_inv, ← Real.rpow_natCast, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hn_pos.le]; congr 1; ring
  have hbox_chg :
      (n : ℝ) ^ ((d : ℝ) / 2) • ∫ u in euclidBox d δ,
        fourierTransform p (torusDualEquiv d (Multiplicative.ofAdd (realToTorus u))) ^ n *
          charEval (torusDualEquiv d (Multiplicative.ofAdd (realToTorus u))) (-b) =
      ∫ u in s, fourierTransformIntVec p ((Real.sqrt n)⁻¹ • u) ^ n *
        Complex.exp (-Complex.I * ((((Real.sqrt n)⁻¹ • u) ⬝ᵥ intCastVec b : ℝ) : ℂ)) := by
    have hbox_open : MeasurableSet (euclidBox d δ) :=
      (euclidBox_def d δ ▸ isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet
    rw [← integral_indicator hbox_open, ← integral_indicator hs_open.measurableSet]
    have hcomp := Measure.integral_comp_smul_of_nonneg volume
      ((euclidBox d δ).indicator fun v : Fin d → ℝ ↦
        fourierTransform p (torusDualEquiv d (Multiplicative.ofAdd (realToTorus v))) ^ n *
          charEval (torusDualEquiv d (Multiplicative.ofAdd (realToTorus v))) (-b))
      (Real.sqrt n)⁻¹ (hR := by positivity)
    rw [hjac] at hcomp; rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ s
    · have huv : (Real.sqrt n)⁻¹ • u ∈ euclidBox d δ := (mem_euclidBox_sqrt_iff hn1).mp hu
      simp only [Set.indicator_of_mem hu, Set.indicator_of_mem huv, fourierTransformIntVec_def,
        charEval_torusDualEquiv_realToTorus, intCastVec_neg, dotProduct_neg, Complex.ofReal_neg,
        mul_neg, neg_mul]
    · have huv : (Real.sqrt n)⁻¹ • u ∉ euclidBox d δ :=
        fun h ↦ hu ((mem_euclidBox_sqrt_iff hn1).mpr h)
      simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem huv]
  let G_int : (Fin d → ℝ) → ℂ := fun u ↦
    Complex.exp (-((u ⬝ᵥ walkCovMatrix p *ᵥ u : ℝ) : ℂ) / 2) *
      Complex.exp (-Complex.I *
        ((((Real.sqrt n)⁻¹ • u) ⬝ᵥ (intCastVec b - (n : ℝ) • walkMean p) : ℝ) : ℂ))
  have hgauss_chg :
      (n : ℝ) ^ ((d : ℝ) / 2) • ∫ β : Fin d → ℝ,
        Complex.exp (-(n : ℂ) * ((β ⬝ᵥ walkCovMatrix p *ᵥ β : ℝ) : ℂ) / 2) *
          Complex.exp (-Complex.I * ((β ⬝ᵥ (intCastVec b - (n : ℝ) • walkMean p) : ℝ) : ℂ)) =
      ∫ u : Fin d → ℝ, G_int u := by
    have hcomp := Measure.integral_comp_smul_of_nonneg volume
      (fun β : Fin d → ℝ ↦ Complex.exp (-(n : ℂ) * ((β ⬝ᵥ walkCovMatrix p *ᵥ β : ℝ) : ℂ) / 2) *
        Complex.exp (-Complex.I * ((β ⬝ᵥ (intCastVec b - (n : ℝ) • walkMean p) : ℝ) : ℂ)))
      (Real.sqrt n)⁻¹ (hR := by positivity)
    rw [hjac] at hcomp; rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [G_int]; congr 2
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hn_pos.le]
    have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hn_c]
  have hdom2 : Integrable (fun u : Fin d → ℝ ↦ Real.exp (-(u ⬝ᵥ walkCovMatrix p *ᵥ u) / 2)) := by
    simpa [show ∀ x : ℝ, -x / 2 = -(1 / 2) * x from fun _ ↦ by ring] using
      integrable_exp_neg_mul_quadForm hpos (by positivity : (0 : ℝ) < 1 / 2)
  have hG_int : Integrable G_int volume :=
    Integrable.mono' hdom2
      (by dsimp only [G_int]; simp only [dotProduct, Matrix.mulVec, Pi.smul_apply, Pi.sub_apply]
          exact Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun u ↦ by
        dsimp only [G_int]
        rw [norm_mul, show -Complex.I *
            ((((Real.sqrt n)⁻¹ • u) ⬝ᵥ (intCastVec b - (n : ℝ) • walkMean p) : ℝ) : ℂ) =
            (((-(((Real.sqrt n)⁻¹ • u) ⬝ᵥ (intCastVec b - (n : ℝ) • walkMean p))) : ℝ) : ℂ) *
              Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp]
        simp [Complex.div_ofNat_re])
  have h2pi_nn : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ)) := Real.rpow_nonneg Real.two_pi_pos.le _
  have h2pi_lt : (2 * Real.pi) ^ (-(d : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith [Real.two_le_pi])
      (neg_neg_of_pos (Nat.cast_pos.mpr hd))
  have hscale_diff :
      (n : ℝ) ^ ((d : ℝ) / 2) *
        ‖((2 * Real.pi) ^ (-(d : ℝ)) • ∫ u in euclidBox d δ,
            fourierTransform p (torusDualEquiv d (Multiplicative.ofAdd (realToTorus u))) ^ n *
              charEval (torusDualEquiv d (Multiplicative.ofAdd (realToTorus u))) (-b)) -
          (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) * ∫ β : Fin d → ℝ,
            Complex.exp (-(n : ℂ) * ((β ⬝ᵥ walkCovMatrix p *ᵥ β : ℝ) : ℂ) / 2) *
              Complex.exp (-Complex.I * ((β ⬝ᵥ (intCastVec b - (n : ℝ) • walkMean p) : ℝ) : ℂ))‖ ≤
      ‖(∫ u in s, fourierTransformIntVec p ((Real.sqrt n)⁻¹ • u) ^ n *
          Complex.exp (-Complex.I * ((((Real.sqrt n)⁻¹ • u) ⬝ᵥ intCastVec b : ℝ) : ℂ))) -
        ∫ u : Fin d → ℝ, G_int u‖ := by
    rw [← Complex.real_smul (x := (2 * Real.pi) ^ (-(d : ℝ))), ← smul_sub, norm_smul,
      Real.norm_of_nonneg h2pi_nn,
      ← mul_assoc, mul_comm ((n : ℝ) ^ ((d : ℝ) / 2)), mul_assoc,
      show (n : ℝ) ^ ((d : ℝ) / 2) *
        ‖(∫ u in euclidBox d δ,
            fourierTransform p (torusDualEquiv d (Multiplicative.ofAdd (realToTorus u))) ^ n *
              charEval (torusDualEquiv d (Multiplicative.ofAdd (realToTorus u))) (-b)) -
          ∫ β : Fin d → ℝ,
            Complex.exp (-(n : ℂ) * ((β ⬝ᵥ walkCovMatrix p *ᵥ β : ℝ) : ℂ) / 2) *
              Complex.exp (-Complex.I * ((β ⬝ᵥ (intCastVec b - (n : ℝ) • walkMean p) : ℝ) : ℂ))‖ =
        ‖(∫ u in s, fourierTransformIntVec p ((Real.sqrt n)⁻¹ • u) ^ n *
            Complex.exp (-Complex.I * ((((Real.sqrt n)⁻¹ • u) ⬝ᵥ intCastVec b : ℝ) : ℂ))) -
          ∫ u : Fin d → ℝ, G_int u‖ by
        rw [← hbox_chg, ← hgauss_chg, ← smul_sub, norm_smul, Real.norm_of_nonneg hnd_pos.le]]
    exact mul_le_of_le_one_left (norm_nonneg _) h2pi_lt.le
  have hF1_int : IntegrableOn
      (fun u : Fin d → ℝ ↦ fourierTransformIntVec p ((Real.sqrt n)⁻¹ • u) ^ n *
        Complex.exp (-Complex.I * ((((Real.sqrt n)⁻¹ • u) ⬝ᵥ intCastVec b : ℝ) : ℂ))) s := by
    have hcont : Continuous fun u : Fin d → ℝ ↦
        fourierTransformIntVec p ((Real.sqrt n)⁻¹ • u) ^ n *
          Complex.exp (-Complex.I * ((((Real.sqrt n)⁻¹ • u) ⬝ᵥ intCastVec b : ℝ) : ℂ)) := by
      refine (((continuous_fourierTransformIntVec p).comp
        (continuous_id.const_smul (Real.sqrt n)⁻¹)).pow n).mul ?_
      simp only [dotProduct, Pi.smul_apply]; fun_prop
    refine (hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Fin d → ℝ) (Real.sqrt n * δ))).mono_set fun u hu ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; rw [Real.norm_eq_abs, abs_le]
    exact ⟨(mem_euclidBox.mp hu i).1.le, (mem_euclidBox.mp hu i).2.le⟩
  rw [← integral_add_compl hs_open.measurableSet hG_int] at hscale_diff
  refine (hscale_diff.trans ?_).trans_lt hsum_lt
  rw [sub_add_eq_sub_sub, ← integral_sub hF1_int hG_int.integrableOn]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [← integral_indicator hs_open.measurableSet]
    refine (norm_integral_le_integral_norm _).trans_eq <|
      integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ s
    · have hexp_eq :
          Complex.exp (-((u ⬝ᵥ walkCovMatrix p *ᵥ u : ℝ) : ℂ) / 2) * Complex.exp (-Complex.I *
            ((((Real.sqrt n)⁻¹ • u) ⬝ᵥ (intCastVec b - (n : ℝ) • walkMean p) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((Real.sqrt n : ℂ) * ((walkMean p ⬝ᵥ u : ℝ) : ℂ)) -
            ((u ⬝ᵥ walkCovMatrix p *ᵥ u : ℝ) : ℂ) / 2) *
            Complex.exp (-Complex.I * ((((Real.sqrt n)⁻¹ • u) ⬝ᵥ intCastVec b : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
        have hdot_sub : (((Real.sqrt n)⁻¹ • u) ⬝ᵥ (intCastVec b - (n : ℝ) • walkMean p)) =
            (((Real.sqrt n)⁻¹ • u) ⬝ᵥ intCastVec b) - Real.sqrt n * (walkMean p ⬝ᵥ u) := by
          simp only [dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
            dotProduct_comm u (walkMean p)]
          have hsq_n : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          have hmul : (Real.sqrt n)⁻¹ * ((n : ℝ) * (walkMean p ⬝ᵥ u)) =
              Real.sqrt n * (walkMean p ⬝ᵥ u) := by
            calc (Real.sqrt n)⁻¹ * ((n : ℝ) * (walkMean p ⬝ᵥ u))
                = ((Real.sqrt n)⁻¹ * (Real.sqrt n * Real.sqrt n)) * (walkMean p ⬝ᵥ u) := by
                  rw [hsq_n, mul_assoc]
              _ = Real.sqrt n * (walkMean p ⬝ᵥ u) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hsn_pos.ne', one_mul]
          linarith [hmul]
        rw [hdot_sub]; push_cast; ring
      have hus : u ∈ euclidBox d (Real.sqrt n * δ) := hu
      simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hus, G_int]
      rw [hexp_eq, ← sub_mul, norm_mul,
        show -Complex.I * ((((Real.sqrt n)⁻¹ • u) ⬝ᵥ intCastVec b : ℝ) : ℂ) =
          (((-(((Real.sqrt n)⁻¹ • u) ⬝ᵥ intCastVec b)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · have hus : u ∉ euclidBox d (Real.sqrt n * δ) := hu
      simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hus]
  · rw [← integral_indicator hs_open.measurableSet.compl]
    refine (norm_integral_le_integral_norm _).trans_eq <|
      integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ sᶜ
    · have hus : u ∈ (euclidBox d (Real.sqrt n * δ))ᶜ := hu
      simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hus, G_int, norm_mul]
      rw [show -Complex.I *
          ((((Real.sqrt n)⁻¹ • u) ⬝ᵥ (intCastVec b - (n : ℝ) • walkMean p) : ℝ) : ℂ) =
          (((-(((Real.sqrt n)⁻¹ • u) ⬝ᵥ (intCastVec b - (n : ℝ) • walkMean p))) : ℝ) : ℂ) *
            Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp]
      simp [Complex.div_ofNat_re]
    · have hus : u ∉ (euclidBox d (Real.sqrt n * δ))ᶜ := hu
      simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hus]
/-- Uniform time-shift asymptotics `n^{d/2} |K_p^{n+k}(y) - K_p^n(y)| \to 0` uniformly in
`y ∈ ℝ^d` as `n \to \infty`. -/
theorem tendsto_uniform_heatKernel_shift {d : ℕ} (hd : 0 < d) {p : PMF (Fin d → ℤ)}
    (hpos : (walkCovMatrix p).PosDef) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ y : Fin d → ℝ,
      (n : ℝ) ^ ((d : ℝ) / 2) * |heatKernel p (n + k) y - heatKernel p n y| < ε := by
  let Γ := walkCovMatrix p
  have hdet : 0 < Γ.det := hpos.det_pos
  let C : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sqrt Γ.det)⁻¹
  have hC_pos : 0 < C := by positivity
  have hk0 : Tendsto (fun n : ℕ ↦ (k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + (k : ℝ))) ^ ((d : ℝ) / 2))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 + (k : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hk0).inv₀ (by norm_num)
    have hbase := h1.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [one_add_div hn0, inv_div])
    have hr := hbase.rpow_const (p := (d : ℝ) / 2) (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at hr
  have herr_tendsto : Tendsto
      (fun n : ℕ ↦ C * ((1 - ((n : ℝ) / ((n : ℝ) + (k : ℝ))) ^ ((d : ℝ) / 2)) +
        (k : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hratio).add hk0).const_mul C
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop 1).and (herr_tendsto.eventually (Iio_mem_nhds hε)))
  refine ⟨N₀, fun n hn y ↦ ?_⟩
  obtain ⟨hn1, herr_lt⟩ := hN₀ n hn
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos : 0 < (n : ℝ) + (k : ℝ) := by positivity
  let z : ℝ := (y ⬝ᵥ Γ⁻¹ *ᵥ y) / (2 * ((n : ℝ) + (k : ℝ)))
  have hz_nn : 0 ≤ z := div_nonneg (hpos.inv.posSemidef.dotProduct_mulVec_nonneg y) (by positivity)
  let r : ℝ := ((n : ℝ) / ((n : ℝ) + (k : ℝ))) ^ ((d : ℝ) / 2)
  have hr_le : r ≤ 1 :=
    Real.rpow_le_one (div_nonneg hn_pos.le hnk_pos.le)
      ((div_le_one hnk_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      (by have : (0 : ℝ) < d := Nat.cast_pos.mpr hd; positivity)
  have hterm1 : (n : ℝ) ^ ((d : ℝ) / 2) * heatKernel p ((n : ℝ) + (k : ℝ)) y =
      C * (r * Real.exp (-z)) := by
    dsimp only [heatKernel, Γ, C, r, z]
    rw [Real.mul_rpow Real.two_pi_pos.le hnk_pos.le, Real.div_rpow hn_pos.le hnk_pos.le,
      neg_div, Real.rpow_neg hnk_pos.le, neg_div]
    ring
  have hterm2 : (n : ℝ) ^ ((d : ℝ) / 2) * heatKernel p n y =
      C * Real.exp (-z - ((k : ℝ) / (n : ℝ)) * z) := by
    dsimp only [heatKernel, C, z]
    rw [Real.mul_rpow Real.two_pi_pos.le hn_pos.le]
    have hn_cancel : (n : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) ^ (-(d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hn_pos, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    rw [show -(y ⬝ᵥ Γ⁻¹ *ᵥ y) / (2 * (n : ℝ)) =
        -(y ⬝ᵥ Γ⁻¹ *ᵥ y / (2 * ((n : ℝ) + (k : ℝ)))) -
          ((k : ℝ) / (n : ℝ)) * (y ⬝ᵥ Γ⁻¹ *ᵥ y / (2 * ((n : ℝ) + (k : ℝ)))) by
      field_simp [hn_pos.ne', hnk_pos.ne']; ring]
    linear_combination (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sqrt Γ.det)⁻¹ *
      Real.exp (-(y ⬝ᵥ Γ⁻¹ *ᵥ y / (2 * ((n : ℝ) + (k : ℝ)))) -
        ((k : ℝ) / (n : ℝ)) * (y ⬝ᵥ Γ⁻¹ *ᵥ y / (2 * ((n : ℝ) + (k : ℝ))))) * hn_cancel
  have hz_exp_le1 : z * Real.exp (-z) ≤ 1 := by
    have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp z) (Real.exp_nonneg (-z))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, add_mul, one_mul] at h2
    linarith [Real.exp_nonneg (-z)]
  have h1_sub_exp : |1 - Real.exp (-(((k : ℝ) / (n : ℝ)) * z))| ≤ ((k : ℝ) / (n : ℝ)) * z := by
    have hw_nn : 0 ≤ ((k : ℝ) / (n : ℝ)) * z := by positivity
    have hle1 : Real.exp (-(((k : ℝ) / (n : ℝ)) * z)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_of_nonneg (by linarith)]
    linarith [Real.add_one_le_exp (-(((k : ℝ) / (n : ℝ)) * z))]
  have hcore : |r * Real.exp (-z) - Real.exp (-z - ((k : ℝ) / (n : ℝ)) * z)| ≤
      (1 - r) + (k : ℝ) / (n : ℝ) := by
    rw [show r * Real.exp (-z) - Real.exp (-z - ((k : ℝ) / (n : ℝ)) * z) =
        Real.exp (-z) * (r - 1) + Real.exp (-z) * (1 - Real.exp (-(((k : ℝ) / (n : ℝ)) * z))) by
      rw [sub_eq_add_neg (-z), Real.exp_add]; ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonpos (by linarith)]
      nlinarith [Real.exp_pos (-z), Real.exp_le_one_iff.mpr (show -z ≤ 0 by linarith)]
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-z) * |1 - Real.exp (-(((k : ℝ) / (n : ℝ)) * z))|
          ≤ Real.exp (-z) * (((k : ℝ) / (n : ℝ)) * z) :=
            mul_le_mul_of_nonneg_left h1_sub_exp (Real.exp_nonneg _)
        _ = ((k : ℝ) / (n : ℝ)) * (z * Real.exp (-z)) := by ring
        _ ≤ (k : ℝ) / (n : ℝ) := mul_le_of_le_one_right (by positivity) hz_exp_le1
  have hnd_pos : 0 < (n : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  calc (n : ℝ) ^ ((d : ℝ) / 2) * |heatKernel p (n + k) y - heatKernel p n y|
      = |(n : ℝ) ^ ((d : ℝ) / 2)| * |heatKernel p ((n : ℝ) + (k : ℝ)) y - heatKernel p n y| := by
        rw [abs_of_pos hnd_pos]
    _ = |(n : ℝ) ^ ((d : ℝ) / 2) * heatKernel p ((n : ℝ) + (k : ℝ)) y -
          (n : ℝ) ^ ((d : ℝ) / 2) * heatKernel p n y| := by
        rw [← abs_mul, mul_sub]
    _ = C * |r * Real.exp (-z) - Real.exp (-z - ((k : ℝ) / (n : ℝ)) * z)| := by
        rw [hterm1, hterm2, ← mul_sub, abs_mul, abs_of_pos hC_pos]
    _ ≤ C * ((1 - r) + (k : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left hcore hC_pos.le
    _ < ε := herr_lt
end Papers.arxiv_2507_00399
end
end

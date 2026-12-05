module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukul Chauhan, Waseem Z. Lone, Amit K.
   Verma, "A Novel Two-Dimensional Wigner Distribution Framework via the Quadratic Phase Fourier
   Transform with a Non-Separable Kernel", arXiv:2509.19310 (v1),
   https://arxiv.org/abs/2509.19310. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19310.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Marginals, Moyal's Identity, Energy Conservation, and Convolution Property

This module formalizes Section 3 Properties 3, 4 (Moyal's formula
`\label{S3E6}`), Remark 3.1, and 9 (convolution property
`\label{S3E21}`) of `arXiv:2509.19310v1` inside `Papers.arxiv_2509_19310`.

## Main declarations

- `Papers.arxiv_2509_19310.invCouplingMul`: Inverse coupling map $B^{-1}\boldsymbol{\omega}$.
- `Papers.arxiv_2509_19310.integral_nsqpwd_time_marginal`,
  `Papers.arxiv_2509_19310.integral_nsqpwd_time_marginal_of_chirp_eq`: Time marginal
  (`\eqref{S3E5}`), expressing $\int_{\mathbb{R}^2} \mathcal{W}_f^\Omega(\mathbf{x},
  \boldsymbol{\omega})\,d\mathbf{x}$ as the product of $\mathcal{Q}_\Omega[f](\boldsymbol{\omega})$
  and the conjugate-kernel integral $\int_{\mathbb{R}^2} \overline{f(\mathbf{y})}\,
  \overline{\mathcal{K}_\Omega(\boldsymbol{\omega}, \mathbf{y})}\,d\mathbf{y}$.
- `Papers.arxiv_2509_19310.integral_nsqpwd_freq_marginal`,
  `Papers.arxiv_2509_19310.integral_nsqpwd_freq_marginal_unscaled`: Frequency marginal (repaired
  `\eqref{S3E7}`), recovering $|f(\mathbf{x})|^2$ by integrating in frequency.
- `Papers.arxiv_2509_19310.moyal_nsqpwd`: Moyal's identity (`\eqref{S3E6}`) for $f, g \in
  L^2(\mathbb{R}^2)$.
- `Papers.arxiv_2509_19310.energy_conservation_nsqpwd`: Energy conservation (`\eqref{S3E8}`,
  Remark 3.1 `\label{S2R2}`) for $f \in L^2(\mathbb{R}^2)$.
- `Papers.arxiv_2509_19310.conv2D`, `Papers.arxiv_2509_19310.conv2D_eq_convolution`,
  `Papers.arxiv_2509_19310.nsqpwd_half_eq_conv2D`,
  `Papers.arxiv_2509_19310.nsqpwd_convolution_of_quad_zero`,
  `Papers.arxiv_2509_19310.nsqpwd_convolution`: Two-dimensional convolution, half-argument
  convolution identity (`\eqref{S2E5}`), and the convolution property (`\eqref{S3E21}`).

## Source correspondence

- `arXiv:2509.19310v1`, Section 2, and Section 3, Properties 3, 4, Remark 3.1, and 9.

## Formalization notes

- In Property 3a, evaluating the integral directly yields
  $\int_{\mathbb{R}^2} \overline{f(\bar{\mathbf{x}})}\,\overline{\mathcal{K}_\Omega(
  \boldsymbol{\omega}, \bar{\mathbf{x}})}\,d\bar{\mathbf{x}}$ as the second factor (which already
  includes $\overline{\Lambda(B, 2)} = \frac{-i\overline{\sqrt{\det B}}}{2\pi}$ and places
  $\boldsymbol{\omega}$ in the first slot of $\mathcal{K}_\Omega$). When $\mathbf{k} = \mathbf{m}$,
  the kernel is symmetric in its arguments and this factor coincides with
  `invNsqpftRaw Ω (fun y ↦ star (f y)) ω`.
- In Property 3b, $\mathcal{C}_{\mathbf{m}-\mathbf{k}}(B^{-1}\boldsymbol{\omega})$
  depends on the integration variable $\boldsymbol{\omega}$ and is kept inside the integral.
- In Property 9, the identity $(f * g)_{\mathbf{m}} = f_{\mathbf{m}} *
  g_{\mathbf{m}}$ holds when the quadratic chirp coefficients $k_1, k_2, k_3, m_1, m_2, m_3$ vanish
  (in particular, when $\mathbf{k} = \mathbf{m} = 0$).
-/

public section

namespace Papers.arxiv_2509_19310

open MeasureTheory Complex
open scoped FourierTransform RealInnerProductSpace

/-! ### Measure-Preserving Change-of-Variables & Fourier Helpers -/

private noncomputable def diamondEquiv : Vec2 × Vec2 ≃ᵐ Vec2 × Vec2 where
  toFun p := (p.1 + (1 / 2 : ℝ) • p.2, p.1 - (1 / 2 : ℝ) • p.2)
  invFun q := ((1 / 2 : ℝ) • (q.1 + q.2), q.1 - q.2)
  left_inv p := by
    ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  right_inv q := by
    ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  measurable_toFun := (by fun_prop : Continuous fun p : Vec2 × Vec2 ↦
    (p.1 + (1 / 2 : ℝ) • p.2, p.1 - (1 / 2 : ℝ) • p.2)).measurable
  measurable_invFun := (by fun_prop : Continuous fun q : Vec2 × Vec2 ↦
    ((1 / 2 : ℝ) • (q.1 + q.2), q.1 - q.2)).measurable

private theorem measurePreserving_diamondEquiv :
    MeasurePreserving diamondEquiv volume volume := by
  have he₁ : MeasurePreserving (fun p : Vec2 × Vec2 ↦ (p.1 + (1 / 2 : ℝ) • p.2, p.2))
      volume volume := by
    have hskew : MeasurePreserving
        (fun q : Vec2 × Vec2 ↦ (q.1, (1 / 2 : ℝ) • q.1 + q.2)) volume volume :=
      (MeasurePreserving.id volume).skew_product (by fun_prop)
        (Filter.Eventually.of_forall fun y ↦ map_add_left_eq_self volume ((1 / 2 : ℝ) • y))
    have hswap : MeasurePreserving (Prod.swap : Vec2 × Vec2 → Vec2 × Vec2) volume volume := by
      rw [Measure.volume_eq_prod Vec2 Vec2]
      exact Measure.measurePreserving_swap
    convert (hswap.comp hskew).comp hswap using 1
    funext ⟨x, ξ⟩
    apply Prod.ext
    · simp [add_comm]
    · rfl
  have he₂ : MeasurePreserving (fun p : Vec2 × Vec2 ↦ (p.1, p.1 - p.2)) volume volume :=
    (MeasurePreserving.id volume).skew_product (by fun_prop)
      (Filter.Eventually.of_forall fun u ↦ by
        have h1 : (fun v : Vec2 ↦ u - v) = (fun w : Vec2 ↦ u + w) ∘ Neg.neg :=
          funext fun v ↦ sub_eq_add_neg u v
        have hmap : Measure.map (fun v : Vec2 ↦ u - v) volume =
            Measure.map ((fun w : Vec2 ↦ u + w) ∘ Neg.neg) volume := by rw [h1]
        rw [hmap, ← Measure.map_map (by fun_prop) (by fun_prop),
          Measure.map_neg_eq_self volume, map_add_left_eq_self])
  convert he₂.comp he₁ using 1
  funext ⟨x, ξ⟩
  apply Prod.ext
  · rfl
  · simp only [diamondEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Function.comp_apply]
    module

private theorem integral_diamond_vec2 (F : Vec2 × Vec2 → ℂ) :
    ∫ p : Vec2 × Vec2, F (p.1 + (1 / 2 : ℝ) • p.2, p.1 - (1 / 2 : ℝ) • p.2) =
      ∫ p : Vec2 × Vec2, F p :=
  measurePreserving_diamondEquiv.integral_comp' F

private theorem integral_cle_vec2 (e : Vec2 ≃L[ℝ] Vec2) (F : Vec2 → ℂ) :
    ∫ x : Vec2, F (e x) = |(e : Vec2 →ₗ[ℝ] Vec2).det|⁻¹ • ∫ y : Vec2, F y := by
  let m : Vec2 ≃ᵐ Vec2 := e.toHomeomorph.toMeasurableEquiv
  have hm : (m : Vec2 → Vec2) = e := rfl
  have hdet : LinearMap.det (e : Vec2 →ₗ[ℝ] Vec2) ≠ 0 := e.toLinearEquiv.isUnit_det'.ne_zero
  calc
    ∫ x : Vec2, F (e x) = ∫ x : Vec2, F (m x) := by simp [hm]
    _ = ∫ y : Vec2, F y ∂(Measure.map m volume) := (m.measurableEmbedding.integral_map F).symm
    _ = ∫ y : Vec2, F y ∂(Measure.map (e : Vec2 →ₗ[ℝ] Vec2) volume) := by rw [hm]; rfl
    _ = ∫ y : Vec2, F y ∂(ENNReal.ofReal |(e : Vec2 →ₗ[ℝ] Vec2).det⁻¹| • volume) := by
        rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet]
    _ = |(e : Vec2 →ₗ[ℝ] Vec2).det|⁻¹ • ∫ y : Vec2, F y := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

private theorem inner_vec2_eq (x y : Vec2) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem bilinForm_eq_inner (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.IsSymm)
    (ω ξ : Vec2) :
    bilinForm B ω ξ = ⟪ξ, B.toEuclideanLin ω⟫ := by
  have h10 : B 1 0 = B 0 1 := by
    have := congr_fun (congr_fun hB 0) 1; simpa using this
  simp only [bilinForm_def, inner_vec2_eq, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, h10]
  ring

private theorem vec2_fourier_eq (g : Vec2 → ℂ) (w : Vec2) :
    𝓕 g w = ∫ ξ : Vec2, g ξ *
      Complex.exp (Complex.I * ((((-2 * Real.pi) • w) 0 * ξ 0 +
        ((-2 * Real.pi) • w) 1 * ξ 1 : ℝ) : ℂ)) := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 1
  simp only [inner_vec2_eq, PiLp.smul_apply, smul_eq_mul]
  push_cast; ring

private theorem vec2_fourierInv_eq (h : Vec2 → ℂ) (ξ₀ : Vec2) :
    𝓕⁻ h ξ₀ = ∫ w : Vec2, h w *
      Complex.exp (-Complex.I * ((((-2 * Real.pi) • w) 0 * ξ₀ 0 +
        ((-2 * Real.pi) • w) 1 * ξ₀ 1 : ℝ) : ℂ)) := by
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 1
  simp only [inner_vec2_eq, PiLp.smul_apply, smul_eq_mul]
  push_cast; ring

private theorem det_smul_id_vec2 (c : ℝ) :
    LinearMap.det (c • (LinearMap.id : Vec2 →ₗ[ℝ] Vec2)) = c ^ 2 := by
  rw [LinearMap.det_smul, LinearMap.det_id]
  have hfin : Module.finrank ℝ Vec2 = 2 := by simp
  rw [hfin, mul_one]

private theorem det_smul_id_clm_vec2 (c : ℝ) :
    (c • ContinuousLinearMap.id ℝ Vec2).det = c ^ 2 := by
  change LinearMap.det (c • (LinearMap.id : Vec2 →ₗ[ℝ] Vec2)) = c ^ 2
  exact det_smul_id_vec2 c

private theorem integral_smul_vec2 {r : ℝ} (hr : 0 < r) (F : Vec2 → ℂ) :
    ∫ ξ : Vec2, F (r • ξ) = ((r ^ 2)⁻¹ : ℂ) • ∫ ζ : Vec2, F ζ := by
  let e : Vec2 ≃L[ℝ] Vec2 :=
    (r • ContinuousLinearMap.id ℝ Vec2).toContinuousLinearEquivOfDetNeZero
      (by rw [det_smul_id_clm_vec2]; exact pow_ne_zero 2 hr.ne')
  have he_apply (ξ : Vec2) : e ξ = r • ξ := rfl
  have hdet : |(e : Vec2 →ₗ[ℝ] Vec2).det| = r ^ 2 := by
    change |LinearMap.det (r • (LinearMap.id : Vec2 →ₗ[ℝ] Vec2))| = r ^ 2
    rw [det_smul_id_vec2, abs_of_pos (pow_pos hr 2)]
  simpa [he_apply, hdet, Complex.real_smul] using integral_cle_vec2 e F

private theorem integral_sub_right_vec2 (c : Vec2) (F : Vec2 → ℂ) :
    ∫ ξ : Vec2, F (ξ - c) = ∫ ξ : Vec2, F ξ := by
  let e : Vec2 ≃ᵐ Vec2 := (Homeomorph.subRight c).toMeasurableEquiv
  have hmp : MeasurePreserving (fun ξ : Vec2 ↦ ξ - c) volume volume :=
    measurePreserving_sub_right volume c
  calc
    ∫ ξ : Vec2, F (ξ - c) = ∫ ξ : Vec2, F (e ξ) := rfl
    _ = ∫ ζ : Vec2, F ζ ∂(Measure.map e volume) := (e.measurableEmbedding.integral_map F).symm
    _ = ∫ ζ : Vec2, F ζ := by
        have he : (e : Vec2 → Vec2) = fun ξ ↦ ξ - c := rfl
        rw [he, hmp.map_eq]

private noncomputable def halfSmulMeasEquiv : Vec2 ≃ᵐ Vec2 :=
  (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Vec2).toContinuousLinearEquivOfDetNeZero
    (by rw [det_smul_id_clm_vec2]; norm_num)).toHomeomorph.toMeasurableEquiv

private theorem halfSmulMeasEquiv_apply (ξ : Vec2) :
    halfSmulMeasEquiv ξ = (1 / 2 : ℝ) • ξ :=
  rfl

private theorem measurePreserving_half_smul :
    MeasurePreserving (fun ξ : Vec2 ↦ (1 / 2 : ℝ) • ξ) volume (ENNReal.ofReal 4 • volume) where
  measurable := by fun_prop
  map_eq := by
    let e : Vec2 ≃L[ℝ] Vec2 :=
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Vec2).toContinuousLinearEquivOfDetNeZero
        (by rw [det_smul_id_clm_vec2]; norm_num)
    have hdet : LinearMap.det (e : Vec2 →ₗ[ℝ] Vec2) ≠ 0 := e.toLinearEquiv.isUnit_det'.ne_zero
    have hdet_val : |(e : Vec2 →ₗ[ℝ] Vec2).det⁻¹| = 4 := by
      change |(LinearMap.det ((1 / 2 : ℝ) • (LinearMap.id : Vec2 →ₗ[ℝ] Vec2)))⁻¹| = 4
      rw [det_smul_id_vec2]
      norm_num
    change Measure.map (e : Vec2 →ₗ[ℝ] Vec2) volume = ENNReal.ofReal 4 • volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet, hdet_val]

private theorem measurePreserving_sub_left_vec2 (x : Vec2) :
    MeasurePreserving (fun v : Vec2 ↦ x - v) volume volume := by
  have h1 : (fun v : Vec2 ↦ x - v) = (fun w : Vec2 ↦ x + w) ∘ Neg.neg :=
    funext fun v ↦ sub_eq_add_neg x v
  rw [h1]
  exact (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)

private theorem integrable_shift_half_add {h : Vec2 → ℂ} (hh : Integrable h volume) (x : Vec2) :
    Integrable (fun ξ : Vec2 ↦ h (x + (1 / 2 : ℝ) • ξ)) volume := by
  have h1 : Integrable (fun v : Vec2 ↦ h (x + v)) volume :=
    ((measurePreserving_add_left volume x).integrable_comp_emb
      (Homeomorph.addLeft x).toMeasurableEquiv.measurableEmbedding).mpr hh
  have h2 := (measurePreserving_half_smul.integrable_comp_emb
    halfSmulMeasEquiv.measurableEmbedding).mpr (h1.smul_measure (by norm_num))
  simpa [Function.comp_def, halfSmulMeasEquiv_apply] using h2

private theorem integrable_shift_half_sub {h : Vec2 → ℂ} (hh : Integrable h volume) (x : Vec2) :
    Integrable (fun ξ : Vec2 ↦ h (x - (1 / 2 : ℝ) • ξ)) volume := by
  have h1 : Integrable (fun v : Vec2 ↦ h (x - v)) volume :=
    ((measurePreserving_sub_left_vec2 x).integrable_comp_emb
      (Homeomorph.subLeft x).toMeasurableEquiv.measurableEmbedding).mpr hh
  have h2 := (measurePreserving_half_smul.integrable_comp_emb
    halfSmulMeasEquiv.measurableEmbedding).mpr (h1.smul_measure (by norm_num))
  simpa [Function.comp_def, halfSmulMeasEquiv_apply] using h2

private theorem memLp_shift_half_add {p : ENNReal} {h : Vec2 → ℂ}
    (hh : MemLp h p volume) (x : Vec2) :
    MemLp (fun ξ : Vec2 ↦ h (x + (1 / 2 : ℝ) • ξ)) p volume :=
  ((hh.comp_measurePreserving (measurePreserving_add_left volume x)).smul_measure
    (by norm_num : ENNReal.ofReal 4 ≠ ⊤)).comp_measurePreserving measurePreserving_half_smul

private theorem memLp_shift_half_sub {p : ENNReal} {h : Vec2 → ℂ}
    (hh : MemLp h p volume) (x : Vec2) :
    MemLp (fun ξ : Vec2 ↦ h (x - (1 / 2 : ℝ) • ξ)) p volume :=
  ((hh.comp_measurePreserving (measurePreserving_sub_left_vec2 x)).smul_measure
    (by norm_num : ENNReal.ofReal 4 ≠ ⊤)).comp_measurePreserving measurePreserving_half_smul

private theorem memLp_top_chirpC (q : Fin 5 → ℝ) : MemLp (chirpC q) ⊤ volume :=
  memLp_top_of_bound (aestronglyMeasurable_chirpC q) 1
    (Filter.Eventually.of_forall fun t ↦ (norm_chirpC q t).le)

private theorem two_pi_sq_ne_zero : ((2 * Real.pi : ℂ) ^ 2) ≠ 0 :=
  pow_ne_zero 2 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

private theorem vec2_fourier_inversion (g : Vec2 → ℂ) (hg_cont : Continuous g)
    (hg_int : Integrable g volume) (hhat_int : Integrable (𝓕 g) volume) (ξ₀ : Vec2) :
    (((2 * Real.pi : ℂ) ^ 2)⁻¹) *
      ∫ ω : Vec2, (∫ ξ : Vec2, g ξ * Complex.exp (Complex.I * ((ω 0 * ξ 0 + ω 1 * ξ 1 : ℝ) : ℂ))) *
        Complex.exp (-Complex.I * ((ω 0 * ξ₀ 0 + ω 1 * ξ₀ 1 : ℝ) : ℂ)) = g ξ₀ := by
  have hc : (-2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  let e : Vec2 ≃L[ℝ] Vec2 :=
    ((-2 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ Vec2).toContinuousLinearEquivOfDetNeZero
      (by rw [det_smul_id_clm_vec2]; exact pow_ne_zero 2 hc)
  have he_apply (w : Vec2) : e w = (-2 * Real.pi : ℝ) • w := rfl
  have hdet : |(e : Vec2 →ₗ[ℝ] Vec2).det| = (2 * Real.pi) ^ 2 := by
    change |LinearMap.det ((-2 * Real.pi : ℝ) • (LinearMap.id : Vec2 →ₗ[ℝ] Vec2))| =
      (2 * Real.pi) ^ 2
    rw [det_smul_id_vec2, neg_mul, neg_sq, abs_of_pos (by positivity)]
  have hcov := integral_cle_vec2 e (fun ω : Vec2 ↦
    (∫ ξ : Vec2, g ξ * Complex.exp (Complex.I * ((ω 0 * ξ 0 + ω 1 * ξ 1 : ℝ) : ℂ))) *
      Complex.exp (-Complex.I * ((ω 0 * ξ₀ 0 + ω 1 * ξ₀ 1 : ℝ) : ℂ)))
  simp only [he_apply, ← vec2_fourier_eq] at hcov
  have hinv : 𝓕⁻ (𝓕 g) ξ₀ = g ξ₀ := by
    rw [hg_cont.fourierInv_fourier_eq hg_int hhat_int]
  rw [vec2_fourierInv_eq] at hinv
  rw [hinv, hdet, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at hcov
  exact hcov.symm

private theorem norm_nsqpftKernel_le (Ω : KernelMatrices) (x ω : Vec2) :
    ‖nsqpftKernel Ω x ω‖ ≤ Real.sqrt |Ω.B.det| / (2 * Real.pi) := by
  have hsq : sqrtDetC Ω.B * star (sqrtDetC Ω.B) = ((|Ω.B.det| : ℝ) : ℂ) := normSq_sqrtDetC Ω.B
  have hn2 : ‖sqrtDetC Ω.B‖ ^ 2 = |Ω.B.det| := by
    have := congrArg Complex.re hsq
    simp only [Complex.mul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re] at this
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linarith
  have hn : ‖sqrtDetC Ω.B‖ = Real.sqrt |Ω.B.det| := by
    rw [← Real.sqrt_sq (norm_nonneg _), hn2]
  rw [nsqpftKernel_def]
  simp only [norm_mul, norm_div, Complex.norm_I, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, hn, le_rfl]

private theorem continuous_nsqpftKernel_fst (Ω : KernelMatrices) (ω : Vec2) :
    Continuous (fun x : Vec2 ↦ nsqpftKernel Ω x ω) := by
  simp only [nsqpftKernel_def, quadForm_def, bilinForm_def, onesLinForm_def]
  fun_prop

private theorem continuous_nsqpftKernel_snd (Ω : KernelMatrices) (x : Vec2) :
    Continuous (fun ω : Vec2 ↦ nsqpftKernel Ω x ω) := by
  simp only [nsqpftKernel_def, quadForm_def, bilinForm_def, onesLinForm_def]
  fun_prop

/-! ### Property 3a: Time Marginal -/

private theorem integrable_wigner_kernel_prod (Ω : KernelMatrices) (f : Vec2 → ℂ)
    (hf : Integrable f volume) (ω : Vec2) :
    Integrable (fun p : Vec2 × Vec2 ↦
      f (p.1 + (1 / 2 : ℝ) • p.2) * star (f (p.1 - (1 / 2 : ℝ) • p.2)) *
        nsqpftKernel Ω (p.1 + (1 / 2 : ℝ) • p.2) ω *
        star (nsqpftKernel Ω ω (p.1 - (1 / 2 : ℝ) • p.2))) volume := by
  have hint1 : Integrable (fun u : Vec2 ↦ f u * nsqpftKernel Ω u ω) volume := by
    refine Integrable.mono' (hf.norm.const_mul (Real.sqrt |Ω.B.det| / (2 * Real.pi)))
      (hf.aestronglyMeasurable.mul (continuous_nsqpftKernel_fst Ω ω).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_nsqpftKernel_le Ω u ω) (norm_nonneg _)
  have hint2 : Integrable (fun v : Vec2 ↦ star (f v) * star (nsqpftKernel Ω ω v)) volume := by
    refine Integrable.mono' (hf.norm.const_mul (Real.sqrt |Ω.B.det| / (2 * Real.pi)))
      (hf.aestronglyMeasurable.star.mul
        (continuous_nsqpftKernel_snd Ω ω).star.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [norm_mul, norm_star, norm_star, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_nsqpftKernel_le Ω ω v) (norm_nonneg _)
  have hprod : Integrable (fun q : Vec2 × Vec2 ↦
      f q.1 * star (f q.2) * nsqpftKernel Ω q.1 ω * star (nsqpftKernel Ω ω q.2)) volume := by
    rw [Measure.volume_eq_prod Vec2 Vec2]
    refine (hint1.mul_prod hint2).congr (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only; ring
  have hcomp : Integrable
      ((fun q : Vec2 × Vec2 ↦
        f q.1 * star (f q.2) * nsqpftKernel Ω q.1 ω * star (nsqpftKernel Ω ω q.2)) ∘
        diamondEquiv) volume :=
    (measurePreserving_diamondEquiv.integrable_comp_emb
      diamondEquiv.measurableEmbedding).mpr hprod
  exact hcomp

/-- **Property 3a (Time marginal)**: Integrating the 2D-NSQPWD over time
$\mathbf{x} \in \mathbb{R}^2$ factors into the forward 2D-NSQPFT
$\mathcal{Q}_\Omega[f](\boldsymbol{\omega})$ times the conjugate-kernel integral
$\int_{\mathbb{R}^2} \overline{f(\mathbf{y})}\,\overline{\mathcal{K}_\Omega(\boldsymbol{\omega},
\mathbf{y})}\,d\mathbf{y}$. -/
theorem integral_nsqpwd_time_marginal (Ω : KernelMatrices) (f : Vec2 → ℂ)
    (hf : Integrable f volume) (ω : Vec2) :
    ∫ x : Vec2, nsqpwd Ω f x ω =
      nsqpft Ω f ω * ∫ y : Vec2, star (f y) * star (nsqpftKernel Ω ω y) := by
  simp_rw [nsqpwd_eq_kernel_integral]
  have hint_prod : Integrable (fun p : Vec2 × Vec2 ↦
      f (p.1 + (1 / 2 : ℝ) • p.2) * star (f (p.1 - (1 / 2 : ℝ) • p.2)) *
        nsqpftKernel Ω (p.1 + (1 / 2 : ℝ) • p.2) ω *
        star (nsqpftKernel Ω ω (p.1 - (1 / 2 : ℝ) • p.2))) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod Vec2 Vec2]
    exact integrable_wigner_kernel_prod Ω f hf ω
  rw [← integral_prod _ hint_prod, ← Measure.volume_eq_prod Vec2 Vec2]
  rw [integral_diamond_vec2 (fun q : Vec2 × Vec2 ↦
    f q.1 * star (f q.2) * nsqpftKernel Ω q.1 ω * star (nsqpftKernel Ω ω q.2))]
  have hsplit :
      (∫ q : Vec2 × Vec2,
        f q.1 * star (f q.2) * nsqpftKernel Ω q.1 ω * star (nsqpftKernel Ω ω q.2)) =
      ∫ q : Vec2 × Vec2,
        (f q.1 * nsqpftKernel Ω q.1 ω) * (star (f q.2) * star (nsqpftKernel Ω ω q.2)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only; ring
  rw [hsplit, Measure.volume_eq_prod Vec2 Vec2,
    integral_prod_mul (fun a ↦ f a * nsqpftKernel Ω a ω)
      (fun b ↦ star (f b) * star (nsqpftKernel Ω ω b)), nsqpft_def]

/-- When $\mathbf{k} = \mathbf{m}$, the kernel is symmetric in $(\mathbf{x}, \boldsymbol{\omega})$
and the second factor in Property 3a coincides with `invNsqpftRaw Ω (fun y ↦ star (f y)) ω`. -/
theorem integral_nsqpwd_time_marginal_of_chirp_eq (Ω : KernelMatrices)
    (hkm : Ω.chirpK = Ω.chirpM) (f : Vec2 → ℂ) (hf : Integrable f volume) (ω : Vec2) :
    ∫ x : Vec2, nsqpwd Ω f x ω =
      nsqpft Ω f ω * invNsqpftRaw Ω (fun y ↦ star (f y)) ω := by
  rw [integral_nsqpwd_time_marginal Ω f hf ω, invNsqpftRaw_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hker : nsqpftKernel Ω ω y = nsqpftKernel Ω y ω := by
    rw [nsqpftKernel_eq_chirp, nsqpftKernel_eq_chirp, hkm]
    congr 1
    · ring
    · congr 2; push_cast; ring
  dsimp only
  rw [hker]

/-! ### Property 3b: Frequency Marginal -/

/-- Inverse bilinear-coupling frequency map $B^{-1}\boldsymbol{\omega} \in \mathbb{R}^2$. -/
noncomputable def invCouplingMul (Ω : KernelMatrices) (ω : Vec2) : Vec2 :=
  (Matrix.toEuclideanCLE Ω.B Ω.B_det_ne_zero).symm ω

theorem invCouplingMul_def (Ω : KernelMatrices) (ω : Vec2) :
    invCouplingMul Ω ω = (Matrix.toEuclideanCLE Ω.B Ω.B_det_ne_zero).symm ω := by
  unfold invCouplingMul
  rfl

@[simp]
theorem bilinForm_invCouplingMul (Ω : KernelMatrices) (ω ξ : Vec2) :
    bilinForm Ω.B (invCouplingMul Ω ω) ξ = ω 0 * ξ 0 + ω 1 * ξ 1 := by
  rw [bilinForm_eq_inner Ω.B Ω.B_symm, invCouplingMul_def,
    ← Matrix.toEuclideanCLE_apply Ω.B Ω.B_det_ne_zero,
    ContinuousLinearEquiv.apply_symm_apply, inner_vec2_eq]
  ring

/-- **Equation `\eqref{S3E7}` (repaired)**: Fourier-inversion recovery of the modulated lag product
$f_{\mathbf{m}}(\mathbf{x} + \tfrac{1}{2}\boldsymbol{\xi})
\overline{f_{\mathbf{k}}(\mathbf{x} - \tfrac{1}{2}\boldsymbol{\xi})}$ from
$\mathcal{W}_f^\Omega(\mathbf{x}, B^{-1}\boldsymbol{\omega})$. -/
theorem integral_nsqpwd_freq_marginal_unscaled (Ω : KernelMatrices) (f : Vec2 → ℂ)
    (hf_cont : Continuous f) (x : Vec2)
    (hslice_int : Integrable (fun ξ : Vec2 ↦
      chirpModM Ω f (x + (1 / 2 : ℝ) • ξ) *
        star (chirpModK Ω f (x - (1 / 2 : ℝ) • ξ))) volume)
    (hhat_int : Integrable (𝓕 (fun ξ : Vec2 ↦
      chirpModM Ω f (x + (1 / 2 : ℝ) • ξ) *
        star (chirpModK Ω f (x - (1 / 2 : ℝ) • ξ)))) volume)
    (ξ₀ : Vec2) :
    chirpModM Ω f (x + (1 / 2 : ℝ) • ξ₀) * star (chirpModK Ω f (x - (1 / 2 : ℝ) • ξ₀)) =
      ((|Ω.B.det| : ℝ) : ℂ)⁻¹ *
        ∫ ω : Vec2,
          chirpC (Ω.chirpM - Ω.chirpK) (invCouplingMul Ω ω) *
            nsqpwd Ω f x (invCouplingMul Ω ω) *
            Complex.exp (-Complex.I * ((ω 0 * ξ₀ 0 + ω 1 * ξ₀ 1 : ℝ) : ℂ)) := by
  let g : Vec2 → ℂ := fun ξ ↦
    chirpModM Ω f (x + (1 / 2 : ℝ) • ξ) * star (chirpModK Ω f (x - (1 / 2 : ℝ) • ξ))
  have hg_cont : Continuous g := by
    dsimp only [g]
    simp only [chirpModM_apply, chirpModK_apply]
    have hm := continuous_chirpC Ω.chirpM
    have hk := continuous_chirpC Ω.chirpK
    fun_prop
  have hinv := vec2_fourier_inversion g hg_cont hslice_int hhat_int ξ₀
  have hdet0 : ((|Ω.B.det| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr Ω.B_det_ne_zero)
  have hintegrand :
      (fun ω : Vec2 ↦
        chirpC (Ω.chirpM - Ω.chirpK) (invCouplingMul Ω ω) *
          nsqpwd Ω f x (invCouplingMul Ω ω) *
          Complex.exp (-Complex.I * ((ω 0 * ξ₀ 0 + ω 1 * ξ₀ 1 : ℝ) : ℂ))) =
      fun ω : Vec2 ↦
        (((|Ω.B.det| : ℝ) : ℂ) * (((2 * Real.pi : ℂ) ^ 2)⁻¹)) *
          ((∫ ξ : Vec2, g ξ * Complex.exp (Complex.I * ((ω 0 * ξ 0 + ω 1 * ξ 1 : ℝ) : ℂ))) *
            Complex.exp (-Complex.I * ((ω 0 * ξ₀ 0 + ω 1 * ξ₀ 1 : ℝ) : ℂ))) := by
    ext ω
    rw [nsqpwd_def]
    have hch : chirpC (Ω.chirpM - Ω.chirpK) (invCouplingMul Ω ω) *
        chirpC (Ω.chirpK - Ω.chirpM) (invCouplingMul Ω ω) = 1 := by
      rw [← chirpC_add_param]
      have hz : (Ω.chirpM - Ω.chirpK) + (Ω.chirpK - Ω.chirpM) = 0 := by ext i; simp
      rw [hz, chirpC_zero_param]
    have hinner :
        (∫ ξ : Vec2, chirpModM Ω f (x + (1 / 2 : ℝ) • ξ) *
          star (chirpModK Ω f (x - (1 / 2 : ℝ) • ξ)) *
          Complex.exp (Complex.I * (bilinForm Ω.B (invCouplingMul Ω ω) ξ : ℂ))) =
        ∫ ξ : Vec2, g ξ * Complex.exp (Complex.I * ((ω 0 * ξ 0 + ω 1 * ξ 1 : ℝ) : ℂ)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      simp only [g, bilinForm_invCouplingMul]
    rw [hinner]
    linear_combination
      (((|Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2) *
        (∫ ξ : Vec2, g ξ * Complex.exp (Complex.I * ((ω 0 * ξ 0 + ω 1 * ξ 1 : ℝ) : ℂ))) *
        Complex.exp (-Complex.I * ((ω 0 * ξ₀ 0 + ω 1 * ξ₀ 1 : ℝ) : ℂ))) * hch
  rw [hintegrand, integral_const_mul]
  calc
    g ξ₀ = (((2 * Real.pi : ℂ) ^ 2)⁻¹) *
        ∫ ω : Vec2,
          (∫ ξ : Vec2, g ξ * Complex.exp (Complex.I * ((ω 0 * ξ 0 + ω 1 * ξ 1 : ℝ) : ℂ))) *
            Complex.exp (-Complex.I * ((ω 0 * ξ₀ 0 + ω 1 * ξ₀ 1 : ℝ) : ℂ)) := hinv.symm
    _ = ((|Ω.B.det| : ℝ) : ℂ)⁻¹ *
        (((|Ω.B.det| : ℝ) : ℂ) * (((2 * Real.pi : ℂ) ^ 2)⁻¹) *
          ∫ ω : Vec2,
            (∫ ξ : Vec2, g ξ * Complex.exp (Complex.I * ((ω 0 * ξ 0 + ω 1 * ξ 1 : ℝ) : ℂ))) *
              Complex.exp (-Complex.I * ((ω 0 * ξ₀ 0 + ω 1 * ξ₀ 1 : ℝ) : ℂ))) := by
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hdet0, one_mul]

/-- **Property 3b (Frequency marginal, repaired `\label{S3E7}`)**: Evaluating `\eqref{S3E7}` at
$\boldsymbol{\xi}_0 = 0$ recovers the instantaneous signal power $|f(\mathbf{x})|^2$. -/
theorem integral_nsqpwd_freq_marginal (Ω : KernelMatrices) (f : Vec2 → ℂ)
    (hf_cont : Continuous f) (x : Vec2)
    (hslice_int : Integrable (fun ξ : Vec2 ↦
      chirpModM Ω f (x + (1 / 2 : ℝ) • ξ) *
        star (chirpModK Ω f (x - (1 / 2 : ℝ) • ξ))) volume)
    (hhat_int : Integrable (𝓕 (fun ξ : Vec2 ↦
      chirpModM Ω f (x + (1 / 2 : ℝ) • ξ) *
        star (chirpModK Ω f (x - (1 / 2 : ℝ) • ξ)))) volume) :
    ((‖f x‖ ^ 2 : ℝ) : ℂ) =
      (chirpC (Ω.chirpK - Ω.chirpM) x / ((|Ω.B.det| : ℝ) : ℂ)) *
        ∫ ω : Vec2,
          chirpC (Ω.chirpM - Ω.chirpK) (invCouplingMul Ω ω) *
            nsqpwd Ω f x (invCouplingMul Ω ω) := by
  have h := integral_nsqpwd_freq_marginal_unscaled Ω f hf_cont x hslice_int hhat_int 0
  simp only [smul_zero, add_zero, sub_zero, chirpModM_apply, chirpModK_apply, star_mul',
    WithLp.ofLp_zero, Pi.zero_apply, mul_zero, Complex.ofReal_zero,
    Complex.exp_zero, mul_one] at h
  have hch : chirpC (Ω.chirpK - Ω.chirpM) x *
      (chirpC Ω.chirpM x * star (chirpC Ω.chirpK x)) = 1 := by
    rw [chirpC_mul_star_chirpC, ← chirpC_add_param]
    have hz : (Ω.chirpK - Ω.chirpM) + (Ω.chirpM - Ω.chirpK) = 0 := by ext i; simp
    rw [hz, chirpC_zero_param]
  have hnorm : ((‖f x‖ ^ 2 : ℝ) : ℂ) = f x * star (f x) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      RCLike.star_def, mul_comm]
  rw [hnorm]
  calc
    f x * star (f x) =
        chirpC (Ω.chirpK - Ω.chirpM) x *
          (f x * chirpC Ω.chirpM x * (star (f x) * star (chirpC Ω.chirpK x))) := by
        linear_combination -(f x * star (f x)) * hch
    _ = (chirpC (Ω.chirpK - Ω.chirpM) x / ((|Ω.B.det| : ℝ) : ℂ)) *
          ∫ ω : Vec2,
            chirpC (Ω.chirpM - Ω.chirpK) (invCouplingMul Ω ω) *
              nsqpwd Ω f x (invCouplingMul Ω ω) := by
        rw [h]; ring

/-! ### Property 4: Moyal's Identity & Remark 3.1 -/

private theorem mul_star_self_eq_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

private theorem vec2_fourier_bilin_inner (Ω : KernelMatrices) (Φ₁ Φ₂ : Vec2 → ℂ)
    (h1_int : Integrable Φ₁ volume) (h1_l2 : MemLp Φ₁ 2 volume)
    (h2_int : Integrable Φ₂ volume) (h2_l2 : MemLp Φ₂ 2 volume) :
    ∫ ω : Vec2,
      (∫ ξ : Vec2, Φ₁ ξ * Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) *
        star (∫ ζ : Vec2, Φ₂ ζ * Complex.exp (Complex.I * (bilinForm Ω.B ω ζ : ℂ))) =
      (((2 * Real.pi : ℂ) ^ 2) / ((|Ω.B.det| : ℝ) : ℂ)) *
        ∫ ξ : Vec2, Φ₁ ξ * star (Φ₂ ξ) := by
  let eB : Vec2 ≃L[ℝ] Vec2 := Matrix.toEuclideanCLE Ω.B Ω.B_det_ne_zero
  let eS : Vec2 ≃L[ℝ] Vec2 :=
    ((-2 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ Vec2).toContinuousLinearEquivOfDetNeZero
      (by
        rw [det_smul_id_clm_vec2]
        exact pow_ne_zero 2 (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  let e : Vec2 ≃L[ℝ] Vec2 := eS.trans eB.symm
  have he_apply (w : Vec2) : e w = invCouplingMul Ω ((-2 * Real.pi : ℝ) • w) := rfl
  have hdet_eB : LinearMap.det (eB : Vec2 →ₗ[ℝ] Vec2) = Ω.B.det :=
    Matrix.det_toEuclideanCLE Ω.B Ω.B_det_ne_zero
  have hdet_eB_symm : LinearMap.det (eB.symm : Vec2 →ₗ[ℝ] Vec2) = Ω.B.det⁻¹ := by
    have hmul : LinearMap.det (eB.symm : Vec2 →ₗ[ℝ] Vec2) *
        LinearMap.det (eB : Vec2 →ₗ[ℝ] Vec2) = 1 := by
      rw [← LinearMap.det_comp]
      have hid : (eB.symm : Vec2 →ₗ[ℝ] Vec2) ∘ₗ (eB : Vec2 →ₗ[ℝ] Vec2) = LinearMap.id :=
        LinearMap.ext fun x ↦ eB.symm_apply_apply x
      rw [hid, LinearMap.det_id]
    rw [hdet_eB] at hmul
    exact eq_inv_of_mul_eq_one_left hmul
  have hdet : |(e : Vec2 →ₗ[ℝ] Vec2).det| = (2 * Real.pi) ^ 2 * |Ω.B.det|⁻¹ := by
    have hcomp : (e : Vec2 →ₗ[ℝ] Vec2) =
        (eB.symm : Vec2 →ₗ[ℝ] Vec2).comp (eS : Vec2 →ₗ[ℝ] Vec2) := rfl
    rw [hcomp, LinearMap.det_comp, hdet_eB_symm]
    have hdetS : LinearMap.det (eS : Vec2 →ₗ[ℝ] Vec2) = (-2 * Real.pi) ^ 2 := by
      change LinearMap.det ((-2 * Real.pi : ℝ) • (LinearMap.id : Vec2 →ₗ[ℝ] Vec2)) = _
      exact det_smul_id_vec2 (-2 * Real.pi)
    rw [hdetS, abs_mul, abs_inv, neg_mul, neg_sq,
      abs_of_pos (pow_pos (mul_pos (by norm_num) Real.pi_pos) 2), mul_comm]
  have hcov := integral_cle_vec2 e (fun ω : Vec2 ↦
    (∫ ξ : Vec2, Φ₁ ξ * Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) *
      star (∫ ζ : Vec2, Φ₂ ζ * Complex.exp (Complex.I * (bilinForm Ω.B ω ζ : ℂ))))
  have hrewrite :
      (fun w : Vec2 ↦
        (∫ ξ : Vec2, Φ₁ ξ * Complex.exp (Complex.I * (bilinForm Ω.B (e w) ξ : ℂ))) *
          star (∫ ζ : Vec2, Φ₂ ζ * Complex.exp (Complex.I * (bilinForm Ω.B (e w) ζ : ℂ)))) =
      fun w : Vec2 ↦ 𝓕 Φ₁ w * star (𝓕 Φ₂ w) := by
    ext w
    simp only [he_apply, bilinForm_invCouplingMul, ← vec2_fourier_eq]
  rw [hrewrite] at hcov
  have hplanch : ∫ w : Vec2, 𝓕 Φ₁ w * star (𝓕 Φ₂ w) = ∫ ξ : Vec2, Φ₁ ξ * star (Φ₂ ξ) := by
    have hlp := MeasureTheory.Lp.inner_fourier_eq (h2_l2.toLp Φ₂) (h1_l2.toLp Φ₁)
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at hlp
    have hL :
        (∫ w : Vec2, inner ℂ ((𝓕 (h2_l2.toLp Φ₂) : Lp ℂ 2 volume) w)
          ((𝓕 (h1_l2.toLp Φ₁) : Lp ℂ 2 volume) w)) =
        ∫ w : Vec2, 𝓕 Φ₁ w * star (𝓕 Φ₂ w) := by
      refine integral_congr_ae ?_
      filter_upwards [h1_int.coeFn_fourier_toLp h1_l2, h2_int.coeFn_fourier_toLp h2_l2] with
        w hw1 hw2
      rw [hw1, hw2, RCLike.inner_apply, RCLike.star_def, mul_comm]
    have hR :
        (∫ ξ : Vec2, inner ℂ ((h2_l2.toLp Φ₂) ξ) ((h1_l2.toLp Φ₁) ξ)) =
        ∫ ξ : Vec2, Φ₁ ξ * star (Φ₂ ξ) := by
      refine integral_congr_ae ?_
      filter_upwards [h1_l2.coeFn_toLp, h2_l2.coeFn_toLp] with ξ hξ1 hξ2
      rw [hξ1, hξ2, RCLike.inner_apply, RCLike.star_def, mul_comm]
    rwa [hL, hR] at hlp
  rw [hplanch, hdet, Complex.real_smul, mul_inv, inv_inv, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat] at hcov
  have hpi0 : ((2 * Real.pi : ℂ) ^ 2) ≠ 0 := two_pi_sq_ne_zero
  have hdet0 : ((|Ω.B.det| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr Ω.B_det_ne_zero)
  rw [hcov]
  field_simp [hpi0, hdet0]

private theorem memLp_two_chirpModM {f : Vec2 → ℂ} (Ω : KernelMatrices) (hf : MemLp f 2 volume) :
    MemLp (chirpModM Ω f) 2 volume :=
  hf.of_le_mul (c := 1) (hf.aestronglyMeasurable.mul (aestronglyMeasurable_chirpC Ω.chirpM))
    (Filter.Eventually.of_forall fun t ↦ by simp [chirpModM_apply])

private theorem memLp_two_chirpModK {f : Vec2 → ℂ} (Ω : KernelMatrices) (hf : MemLp f 2 volume) :
    MemLp (chirpModK Ω f) 2 volume :=
  hf.of_le_mul (c := 1) (hf.aestronglyMeasurable.mul (aestronglyMeasurable_chirpC Ω.chirpK))
    (Filter.Eventually.of_forall fun t ↦ by simp [chirpModK_apply])

private noncomputable def lagProd (Ω : KernelMatrices) (f g : Vec2 → ℂ) (x ξ : Vec2) : ℂ :=
  chirpModM Ω f (x + (1 / 2 : ℝ) • ξ) * star (chirpModK Ω g (x - (1 / 2 : ℝ) • ξ))

private theorem integrable_lagProd_slice (Ω : KernelMatrices) {f g : Vec2 → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (x : Vec2) :
    Integrable (lagProd Ω f g x) volume :=
  (memLp_shift_half_add (memLp_two_chirpModM Ω hf) x).integrable_mul
    (memLp_shift_half_sub (memLp_two_chirpModK Ω hg) x).star

private theorem integrable_norm_sq_lagProd_prod (Ω : KernelMatrices) {f : Vec2 → ℂ}
    (hf : MemLp f 2 volume) :
    Integrable (fun p : Vec2 × Vec2 ↦ ‖lagProd Ω f f p.1 p.2‖ ^ 2) volume := by
  have hf_sq : Integrable (fun a : Vec2 ↦ ‖f a‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hf_prod : Integrable (fun q : Vec2 × Vec2 ↦ ‖f q.1‖ ^ 2 * ‖f q.2‖ ^ 2) volume := by
    rw [Measure.volume_eq_prod Vec2 Vec2]
    exact hf_sq.mul_prod hf_sq
  have hcomp := (measurePreserving_diamondEquiv.integrable_comp_emb
    diamondEquiv.measurableEmbedding).mpr hf_prod
  refine hcomp.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [Function.comp_apply, diamondEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    lagProd, chirpModM_apply, chirpModK_apply, norm_mul, norm_star, norm_chirpC, mul_one, mul_pow]

private theorem memLp_two_lagProd_prod (Ω : KernelMatrices) {f : Vec2 → ℂ}
    (hf : MemLp f 2 volume) :
    MemLp (fun p : Vec2 × Vec2 ↦ lagProd Ω f f p.1 p.2) 2 volume := by
  have hqmp₁ : QuasiMeasurePreserving (fun p : Vec2 × Vec2 ↦ p.1 + (1 / 2 : ℝ) • p.2)
      volume volume := by
    have hfst : QuasiMeasurePreserving (Prod.fst : Vec2 × Vec2 → Vec2) volume volume := by
      rw [Measure.volume_eq_prod Vec2 Vec2]
      exact Measure.quasiMeasurePreserving_fst
    exact hfst.comp measurePreserving_diamondEquiv.quasiMeasurePreserving
  have hqmp₂ : QuasiMeasurePreserving (fun p : Vec2 × Vec2 ↦ p.1 - (1 / 2 : ℝ) • p.2)
      volume volume := by
    have hsnd : QuasiMeasurePreserving (Prod.snd : Vec2 × Vec2 → Vec2) volume volume := by
      rw [Measure.volume_eq_prod Vec2 Vec2]
      exact Measure.quasiMeasurePreserving_snd
    exact hsnd.comp measurePreserving_diamondEquiv.quasiMeasurePreserving
  have haesm : AEStronglyMeasurable (fun p : Vec2 × Vec2 ↦ lagProd Ω f f p.1 p.2) volume :=
    ((memLp_two_chirpModM Ω hf).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp₁).mul
      ((memLp_two_chirpModK Ω hf).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp₂).star
  exact (memLp_two_iff_integrable_sq_norm haesm).mpr (integrable_norm_sq_lagProd_prod Ω hf)

private theorem ae_memLp_two_lagProd (Ω : KernelMatrices) {f : Vec2 → ℂ}
    (hf : MemLp f 2 volume) :
    ∀ᵐ x : Vec2, MemLp (lagProd Ω f f x) 2 volume := by
  have hsq : Integrable (fun p : Vec2 × Vec2 ↦ ‖lagProd Ω f f p.1 p.2‖ ^ 2)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod Vec2 Vec2]
    exact integrable_norm_sq_lagProd_prod Ω hf
  filter_upwards [hsq.prod_right_ae] with x hx
  exact (memLp_two_iff_integrable_sq_norm
    (integrable_lagProd_slice Ω hf hf x).aestronglyMeasurable).mpr hx

private theorem nsqpwd_mul_star_nsqpwd (Ω : KernelMatrices) (f g : Vec2 → ℂ) (x ω : Vec2) :
    nsqpwd Ω f x ω * star (nsqpwd Ω g x ω) =
      (((|Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) ^ 2 *
        ((∫ ξ : Vec2, lagProd Ω f f x ξ * Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) *
          star (∫ ζ : Vec2, lagProd Ω g g x ζ *
            Complex.exp (Complex.I * (bilinForm Ω.B ω ζ : ℂ)))) := by
  simp only [nsqpwd_def, lagProd]
  have hch : chirpC (Ω.chirpK - Ω.chirpM) ω * star (chirpC (Ω.chirpK - Ω.chirpM) ω) = 1 := by
    rw [chirpC_mul_star_chirpC, sub_self, chirpC_zero_param]
  have hstar_c : star (((|Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) =
      ((|Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2) := by
    rw [RCLike.star_def, map_div₀, Complex.conj_ofReal, map_pow, map_mul, Complex.conj_ofNat,
      Complex.conj_ofReal]
  calc
    (((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) ω / ((2 * Real.pi : ℂ) ^ 2)) *
        (∫ ξ : Vec2, chirpModM Ω f (x + (1 / 2 : ℝ) • ξ) *
          star (chirpModK Ω f (x - (1 / 2 : ℝ) • ξ)) *
          Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) *
        star ((((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) ω / ((2 * Real.pi : ℂ) ^ 2)) *
          (∫ ζ : Vec2, chirpModM Ω g (x + (1 / 2 : ℝ) • ζ) *
            star (chirpModK Ω g (x - (1 / 2 : ℝ) • ζ)) *
            Complex.exp (Complex.I * (bilinForm Ω.B ω ζ : ℂ))))
      = ((((|Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
          star (((|Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2))) *
          (chirpC (Ω.chirpK - Ω.chirpM) ω * star (chirpC (Ω.chirpK - Ω.chirpM) ω)) *
          ((∫ ξ : Vec2, chirpModM Ω f (x + (1 / 2 : ℝ) • ξ) *
            star (chirpModK Ω f (x - (1 / 2 : ℝ) • ξ)) *
            Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) *
          star (∫ ζ : Vec2, chirpModM Ω g (x + (1 / 2 : ℝ) • ζ) *
            star (chirpModK Ω g (x - (1 / 2 : ℝ) • ζ)) *
            Complex.exp (Complex.I * (bilinForm Ω.B ω ζ : ℂ)))) := by
        simp only [div_eq_mul_inv, star_mul']; ring
    _ = (((|Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) ^ 2 *
          ((∫ ξ : Vec2, chirpModM Ω f (x + (1 / 2 : ℝ) • ξ) *
            star (chirpModK Ω f (x - (1 / 2 : ℝ) • ξ)) *
            Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) *
          star (∫ ζ : Vec2, chirpModM Ω g (x + (1 / 2 : ℝ) • ζ) *
            star (chirpModK Ω g (x - (1 / 2 : ℝ) • ζ)) *
            Complex.exp (Complex.I * (bilinForm Ω.B ω ζ : ℂ)))) := by
        rw [hstar_c, hch]; ring

private theorem integral_nsqpwd_mul_star_nsqpwd_freq (Ω : KernelMatrices) {f g : Vec2 → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) {x : Vec2}
    (hx1 : MemLp (lagProd Ω f f x) 2 volume) (hx2 : MemLp (lagProd Ω g g x) 2 volume) :
    ∫ ω : Vec2, nsqpwd Ω f x ω * star (nsqpwd Ω g x ω) =
      (((|Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
        ∫ ξ : Vec2, lagProd Ω f f x ξ * star (lagProd Ω g g x ξ) := by
  simp_rw [nsqpwd_mul_star_nsqpwd]
  rw [integral_const_mul, vec2_fourier_bilin_inner Ω _ _
    (integrable_lagProd_slice Ω hf hf x) hx1 (integrable_lagProd_slice Ω hg hg x) hx2]
  have hpi0 : ((2 * Real.pi : ℂ) ^ 2) ≠ 0 := two_pi_sq_ne_zero
  have hdet0 : ((|Ω.B.det| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr Ω.B_det_ne_zero)
  field_simp [hpi0, hdet0]

private theorem aestronglyMeasurable_nsqpwd (Ω : KernelMatrices) {f : Vec2 → ℂ}
    (hf : MemLp f 2 volume) :
    AEStronglyMeasurable (fun p : Vec2 × Vec2 ↦ nsqpwd Ω f p.1 p.2) volume := by
  have hqmp_proj : QuasiMeasurePreserving (fun q : (Vec2 × Vec2) × Vec2 ↦ (q.1.1, q.2))
      volume volume := by
    rw [Measure.volume_eq_prod (Vec2 × Vec2) Vec2, Measure.volume_eq_prod Vec2 Vec2]
    exact Measure.quasiMeasurePreserving_fst.prodMap (QuasiMeasurePreserving.id volume)
  have hqmp₁ : QuasiMeasurePreserving
      (fun q : (Vec2 × Vec2) × Vec2 ↦ q.1.1 + (1 / 2 : ℝ) • q.2) volume volume := by
    have hfst : QuasiMeasurePreserving (Prod.fst : Vec2 × Vec2 → Vec2) volume volume := by
      rw [Measure.volume_eq_prod Vec2 Vec2]
      exact Measure.quasiMeasurePreserving_fst
    exact hfst.comp (measurePreserving_diamondEquiv.quasiMeasurePreserving.comp hqmp_proj)
  have hqmp₂ : QuasiMeasurePreserving
      (fun q : (Vec2 × Vec2) × Vec2 ↦ q.1.1 - (1 / 2 : ℝ) • q.2) volume volume := by
    have hsnd : QuasiMeasurePreserving (Prod.snd : Vec2 × Vec2 → Vec2) volume volume := by
      rw [Measure.volume_eq_prod Vec2 Vec2]
      exact Measure.quasiMeasurePreserving_snd
    exact hsnd.comp (measurePreserving_diamondEquiv.quasiMeasurePreserving.comp hqmp_proj)
  have hcont_exp : Continuous (fun q : (Vec2 × Vec2) × Vec2 ↦
      Complex.exp (Complex.I * (bilinForm Ω.B q.1.2 q.2 : ℂ))) := by
    simp only [bilinForm_def]; fun_prop
  have haesm_prod : AEStronglyMeasurable (fun q : (Vec2 × Vec2) × Vec2 ↦
      chirpModM Ω f (q.1.1 + (1 / 2 : ℝ) • q.2) *
        star (chirpModK Ω f (q.1.1 - (1 / 2 : ℝ) • q.2)) *
        Complex.exp (Complex.I * (bilinForm Ω.B q.1.2 q.2 : ℂ)))
      ((volume : Measure (Vec2 × Vec2)).prod (volume : Measure Vec2)) := by
    rw [← Measure.volume_eq_prod (Vec2 × Vec2) Vec2]
    exact (((memLp_two_chirpModM Ω hf).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp₁).mul
      ((memLp_two_chirpModK Ω hf).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp₂).star).mul
      hcont_exp.aestronglyMeasurable
  have haesm_int : AEStronglyMeasurable (fun p : Vec2 × Vec2 ↦
      ∫ ξ : Vec2, chirpModM Ω f (p.1 + (1 / 2 : ℝ) • ξ) *
        star (chirpModK Ω f (p.1 - (1 / 2 : ℝ) • ξ)) *
        Complex.exp (Complex.I * (bilinForm Ω.B p.2 ξ : ℂ))) volume :=
    haesm_prod.integral_prod_right'
  have hcont_pre : Continuous (fun p : Vec2 × Vec2 ↦
      ((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) p.2 / ((2 * Real.pi : ℂ) ^ 2)) := by
    have hch := continuous_chirpC (Ω.chirpK - Ω.chirpM)
    fun_prop
  exact (hcont_pre.aestronglyMeasurable.mul haesm_int).congr
    (Filter.Eventually.of_forall fun p ↦ (nsqpwd_def Ω f p.1 p.2).symm)

private theorem memLp_two_nsqpwd (Ω : KernelMatrices) {f : Vec2 → ℂ} (hf : MemLp f 2 volume) :
    MemLp (fun p : Vec2 × Vec2 ↦ nsqpwd Ω f p.1 p.2) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_nsqpwd Ω hf),
    Measure.volume_eq_prod Vec2 Vec2,
    integrable_prod_iff (by
      rw [← Measure.volume_eq_prod Vec2 Vec2]
      exact (aestronglyMeasurable_nsqpwd Ω hf).norm.pow 2)]
  let eB : Vec2 ≃L[ℝ] Vec2 := Matrix.toEuclideanCLE Ω.B Ω.B_det_ne_zero
  let eS : Vec2 ≃L[ℝ] Vec2 :=
    ((-2 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ Vec2).toContinuousLinearEquivOfDetNeZero
      (by
        rw [det_smul_id_clm_vec2]
        exact pow_ne_zero 2 (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  let e : Vec2 ≃L[ℝ] Vec2 := eS.trans eB.symm
  have hdet_ne : LinearMap.det (e.symm : Vec2 →ₗ[ℝ] Vec2) ≠ 0 :=
    e.symm.toLinearEquiv.isUnit_det'.ne_zero
  have hmp_esymm : MeasurePreserving (e.symm : Vec2 → Vec2) volume
      (ENNReal.ofReal |(e.symm : Vec2 →ₗ[ℝ] Vec2).det⁻¹| • volume) :=
    { measurable := e.symm.continuous.measurable
      map_eq := by
        change Measure.map (e.symm : Vec2 →ₗ[ℝ] Vec2) volume = _
        rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne] }
  have hae_slice : ∀ᵐ x : Vec2, Integrable (fun ω : Vec2 ↦ ‖nsqpwd Ω f x ω‖ ^ 2) volume ∧
      ∫ ω : Vec2, ‖nsqpwd Ω f x ω‖ ^ 2 =
        (|Ω.B.det| / (2 * Real.pi) ^ 2) * ∫ ξ : Vec2, ‖lagProd Ω f f x ξ‖ ^ 2 := by
    filter_upwards [ae_memLp_two_lagProd Ω hf] with x hx
    have h1_int := integrable_lagProd_slice Ω hf hf x
    have hfour_l2 : MemLp (𝓕 (lagProd Ω f f x)) 2 volume :=
      (Lp.memLp (𝓕 (hx.toLp (lagProd Ω f f x)))).ae_eq (h1_int.coeFn_fourier_toLp hx)
    have hcomp_l2 : MemLp (fun ω : Vec2 ↦ 𝓕 (lagProd Ω f f x) (e.symm ω)) 2 volume :=
      (hfour_l2.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hmp_esymm
    have hnsq_eq : nsqpwd Ω f x = fun ω : Vec2 ↦
        (((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) ω / ((2 * Real.pi : ℂ) ^ 2)) *
          𝓕 (lagProd Ω f f x) (e.symm ω) := by
      ext ω
      rw [nsqpwd_def]
      congr 1
      have hew : e (e.symm ω) = ω := e.apply_symm_apply ω
      conv_lhs => rw [← hew]
      change ∫ ξ : Vec2, lagProd Ω f f x ξ *
        Complex.exp (Complex.I *
          (bilinForm Ω.B (invCouplingMul Ω ((-2 * Real.pi : ℝ) • e.symm ω)) ξ : ℂ)) = _
      simp only [bilinForm_invCouplingMul, ← vec2_fourier_eq]
    have hnsq_l2 : MemLp (nsqpwd Ω f x) 2 volume := by
      rw [hnsq_eq]
      have hch := continuous_chirpC (Ω.chirpK - Ω.chirpM)
      refine hcomp_l2.of_le_mul (c := |Ω.B.det| / (2 * Real.pi) ^ 2)
        ((by fun_prop : Continuous _).aestronglyMeasurable.mul hcomp_l2.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_abs,
        norm_chirpC, mul_one, norm_pow, Complex.norm_ofNat, abs_of_pos Real.pi_pos, le_rfl]
    have hint_ω : Integrable (fun ω : Vec2 ↦ ‖nsqpwd Ω f x ω‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hnsq_l2.aestronglyMeasurable).mp hnsq_l2
    refine ⟨hint_ω, ?_⟩
    have hfreq := congrArg Complex.re (integral_nsqpwd_mul_star_nsqpwd_freq Ω hf hf hx hx)
    have hL : (∫ ω : Vec2, nsqpwd Ω f x ω * star (nsqpwd Ω f x ω)).re =
        ∫ ω : Vec2, ‖nsqpwd Ω f x ω‖ ^ 2 := by
      have hpt : (fun ω : Vec2 ↦ nsqpwd Ω f x ω * star (nsqpwd Ω f x ω)) =
          fun ω ↦ ((‖nsqpwd Ω f x ω‖ ^ 2 : ℝ) : ℂ) := by
        ext ω; exact mul_star_self_eq_norm_sq _
      have hint_real : (∫ ω : Vec2, ((‖nsqpwd Ω f x ω‖ ^ 2 : ℝ) : ℂ)) =
          ((∫ ω : Vec2, ‖nsqpwd Ω f x ω‖ ^ 2 : ℝ) : ℂ) :=
        integral_ofReal
      rw [hpt, hint_real, Complex.ofReal_re]
    have hR : ((((|Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
        ∫ ξ : Vec2, lagProd Ω f f x ξ * star (lagProd Ω f f x ξ)).re =
        (|Ω.B.det| / (2 * Real.pi) ^ 2) * ∫ ξ : Vec2, ‖lagProd Ω f f x ξ‖ ^ 2 := by
      have hpt : (fun ξ : Vec2 ↦ lagProd Ω f f x ξ * star (lagProd Ω f f x ξ)) =
          fun ξ ↦ ((‖lagProd Ω f f x ξ‖ ^ 2 : ℝ) : ℂ) := by
        ext ξ; exact mul_star_self_eq_norm_sq _
      have hint_real : (∫ ξ : Vec2, ((‖lagProd Ω f f x ξ‖ ^ 2 : ℝ) : ℂ)) =
          ((∫ ξ : Vec2, ‖lagProd Ω f f x ξ‖ ^ 2 : ℝ) : ℂ) :=
        integral_ofReal
      have hcast : (((|Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
          ((∫ ξ : Vec2, ‖lagProd Ω f f x ξ‖ ^ 2 : ℝ) : ℂ) =
          (((|Ω.B.det| / (2 * Real.pi) ^ 2) * ∫ ξ : Vec2, ‖lagProd Ω f f x ξ‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hpt, hint_real, hcast, Complex.ofReal_re]
    rwa [hL, hR] at hfreq
  refine ⟨hae_slice.mono fun _ h ↦ h.1, ?_⟩
  have hsq_prod : Integrable (fun p : Vec2 × Vec2 ↦ ‖lagProd Ω f f p.1 p.2‖ ^ 2)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod Vec2 Vec2]
    exact integrable_norm_sq_lagProd_prod Ω hf
  have hint_x : Integrable (fun x : Vec2 ↦
      (|Ω.B.det| / (2 * Real.pi) ^ 2) * ∫ ξ : Vec2, ‖lagProd Ω f f x ξ‖ ^ 2) volume :=
    hsq_prod.integral_prod_left.const_mul _
  refine hint_x.congr ?_
  filter_upwards [hae_slice] with x hx
  rw [← hx.2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

/-- **Property 4 (Moyal's identity)**: For square-integrable signals
$f, g \in L^2(\mathbb{R}^2)$,
$\int_{\mathbb{R}^4} \mathcal{W}_f^\Omega(\mathbf{x}, \boldsymbol{\omega})\,
\overline{\mathcal{W}_g^\Omega(\mathbf{x}, \boldsymbol{\omega})}\,d\mathbf{x}\,d\boldsymbol{\omega}
= \frac{|\det B|}{(2\pi)^2}\,|\langle f, g \rangle_{L^2(\mathbb{R}^2)}|^2$. -/
theorem moyal_nsqpwd (Ω : KernelMatrices) {f g : Vec2 → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ p : Vec2 × Vec2, nsqpwd Ω f p.1 p.2 * star (nsqpwd Ω g p.1 p.2) =
      (((|Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
        ((‖∫ x : Vec2, f x * star (g x)‖ ^ 2 : ℝ) : ℂ) := by
  have hint : Integrable (fun p : Vec2 × Vec2 ↦ nsqpwd Ω f p.1 p.2 * star (nsqpwd Ω g p.1 p.2))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod Vec2 Vec2]
    exact (memLp_two_nsqpwd Ω hf).integrable_mul (memLp_two_nsqpwd Ω hg).star
  rw [Measure.volume_eq_prod Vec2 Vec2, integral_prod _ hint]
  have hae : (fun x : Vec2 ↦ ∫ ω : Vec2, nsqpwd Ω f x ω * star (nsqpwd Ω g x ω)) =ᶠ[ae volume]
      fun x : Vec2 ↦ (((|Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
        ∫ ξ : Vec2, lagProd Ω f f x ξ * star (lagProd Ω g g x ξ) := by
    filter_upwards [ae_memLp_two_lagProd Ω hf, ae_memLp_two_lagProd Ω hg] with x hx1 hx2
    exact integral_nsqpwd_mul_star_nsqpwd_freq Ω hf hg hx1 hx2
  rw [integral_congr_ae hae, integral_const_mul]
  have hint_lag : Integrable (fun p : Vec2 × Vec2 ↦
      lagProd Ω f f p.1 p.2 * star (lagProd Ω g g p.1 p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod Vec2 Vec2]
    exact (memLp_two_lagProd_prod Ω hf).integrable_mul (memLp_two_lagProd_prod Ω hg).star
  have hdiam :
      (∫ z : Vec2 × Vec2, lagProd Ω f f z.1 z.2 * star (lagProd Ω g g z.1 z.2)) =
      ∫ q : Vec2 × Vec2,
        (chirpModM Ω f q.1 * star (chirpModK Ω f q.2)) *
          star (chirpModM Ω g q.1 * star (chirpModK Ω g q.2)) :=
    integral_diamond_vec2 (fun q : Vec2 × Vec2 ↦
      (chirpModM Ω f q.1 * star (chirpModK Ω f q.2)) *
        star (chirpModM Ω g q.1 * star (chirpModK Ω g q.2)))
  rw [← integral_prod _ hint_lag, ← Measure.volume_eq_prod Vec2 Vec2, hdiam]
  have hsplit :
      (∫ q : Vec2 × Vec2,
        (chirpModM Ω f q.1 * star (chirpModK Ω f q.2)) *
          star (chirpModM Ω g q.1 * star (chirpModK Ω g q.2))) =
      ∫ q : Vec2 × Vec2, (f q.1 * star (g q.1)) * star (f q.2 * star (g q.2)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    simp only [chirpModM_apply, chirpModK_apply]
    have hm : chirpC Ω.chirpM q.1 * star (chirpC Ω.chirpM q.1) = 1 := by
      rw [chirpC_mul_star_chirpC, sub_self, chirpC_zero_param]
    have hk : star (chirpC Ω.chirpK q.2) * star (star (chirpC Ω.chirpK q.2)) = 1 := by
      rw [star_star, mul_comm, chirpC_mul_star_chirpC, sub_self, chirpC_zero_param]
    calc
      f q.1 * chirpC Ω.chirpM q.1 * star (f q.2 * chirpC Ω.chirpK q.2) *
          star (g q.1 * chirpC Ω.chirpM q.1 * star (g q.2 * chirpC Ω.chirpK q.2))
        = (f q.1 * star (g q.1)) * star (f q.2 * star (g q.2)) *
            (chirpC Ω.chirpM q.1 * star (chirpC Ω.chirpM q.1)) *
            (star (chirpC Ω.chirpK q.2) * star (star (chirpC Ω.chirpK q.2))) := by
          simp only [star_mul']; ring
      _ = (f q.1 * star (g q.1)) * star (f q.2 * star (g q.2)) := by
          rw [hm, hk]; ring
  rw [hsplit, Measure.volume_eq_prod Vec2 Vec2,
    integral_prod_mul (fun a ↦ f a * star (g a)) (fun b ↦ star (f b * star (g b)))]
  congr 1
  have hconj : (∫ y : Vec2, star (f y * star (g y))) = star (∫ y : Vec2, f y * star (g y)) :=
    integral_conj
  rw [hconj]
  exact mul_star_self_eq_norm_sq _

/-- **Remark 3.1 (`\label{S2R2}`, Energy conservation)**: Specializing Moyal's
identity to $f = g$ yields
$\int_{\mathbb{R}^4} |\mathcal{W}_f^\Omega(\mathbf{x}, \boldsymbol{\omega})|^2\,d\mathbf{x}\,
d\boldsymbol{\omega} = \frac{|\det B|}{(2\pi)^2}\,\|f\|_{L^2(\mathbb{R}^2)}^4$. -/
theorem energy_conservation_nsqpwd (Ω : KernelMatrices) {f : Vec2 → ℂ}
    (hf : MemLp f 2 volume) :
    ∫ p : Vec2 × Vec2, ((‖nsqpwd Ω f p.1 p.2‖ ^ 2 : ℝ) : ℂ) =
      (((|Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
        (((∫ x : Vec2, ‖f x‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  have hm := moyal_nsqpwd Ω hf hf
  have hL :
      (∫ p : Vec2 × Vec2, ((‖nsqpwd Ω f p.1 p.2‖ ^ 2 : ℝ) : ℂ)) =
      ∫ p : Vec2 × Vec2, nsqpwd Ω f p.1 p.2 * star (nsqpwd Ω f p.1 p.2) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    exact (mul_star_self_eq_norm_sq _).symm
  have hR : ‖∫ x : Vec2, f x * star (f x)‖ = ∫ x : Vec2, ‖f x‖ ^ 2 := by
    have hpt : (fun x : Vec2 ↦ f x * star (f x)) = fun x : Vec2 ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
      ext x; exact mul_star_self_eq_norm_sq _
    have hint_sq : Integrable (fun x : Vec2 ↦ ‖f x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    have hcoe : (∫ x : Vec2, ((‖f x‖ ^ 2 : ℝ) : ℂ)) = ((∫ x : Vec2, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
      simpa using Complex.ofRealCLM.integral_comp_comm hint_sq
    rw [hpt, hcoe, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun x ↦ sq_nonneg _)]
  rw [hL, hm, hR]

/-! ### Property 9: Convolution Property -/

/-- Two-dimensional convolution $(f * g)(\mathbf{x}) = \int_{\mathbb{R}^2}
f(\boldsymbol{\zeta})\,g(\mathbf{x} - \boldsymbol{\zeta})\,d\boldsymbol{\zeta}$
(`\eqref{S2E4}`). -/
noncomputable def conv2D (f g : Vec2 → ℂ) (x : Vec2) : ℂ :=
  ∫ ζ : Vec2, f ζ * g (x - ζ)

theorem conv2D_def (f g : Vec2 → ℂ) (x : Vec2) :
    conv2D f g x = ∫ ζ : Vec2, f ζ * g (x - ζ) := by
  unfold conv2D
  rfl

/-- `conv2D` coincides with Mathlib's `MeasureTheory.convolution` for complex multiplication. -/
theorem conv2D_eq_convolution (f g : Vec2 → ℂ) (x : Vec2) :
    conv2D f g x =
      MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℂ) volume x := by
  unfold conv2D
  rfl

/-- **Equation `\eqref{S2E5}` (Section 2)**: Evaluating the 2D-NSQPWD at half the spatial
argument $\tfrac{1}{2}\mathbf{x}$ expresses $\mathcal{W}_f^\Omega(\tfrac{1}{2}\mathbf{x},
\boldsymbol{\omega})$ as $4$ times the 2D convolution of
$t \mapsto f(t)\mathcal{K}_\Omega(t, \boldsymbol{\omega})$ and
$t \mapsto \overline{f(t)\mathcal{K}_\Omega(\boldsymbol{\omega}, t)}$. -/
theorem nsqpwd_half_eq_conv2D (Ω : KernelMatrices) (f : Vec2 → ℂ) (x ω : Vec2) :
    nsqpwd Ω f ((1 / 2 : ℝ) • x) ω =
      4 * conv2D (fun t ↦ f t * nsqpftKernel Ω t ω)
        (fun t ↦ star (f t * nsqpftKernel Ω ω t)) x := by
  rw [nsqpwd_eq_kernel_integral, conv2D_def]
  have hdil := integral_smul_vec2 (by norm_num : (0 : ℝ) < 2)
    (fun ξ : Vec2 ↦
      f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ξ) *
        star (f ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • ξ)) *
        nsqpftKernel Ω ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ξ) ω *
        star (nsqpftKernel Ω ω ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • ξ)))
  have hshift := integral_sub_right_vec2 ((1 / 2 : ℝ) • x)
    (fun η : Vec2 ↦
      f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • η)) *
        star (f ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • ((2 : ℝ) • η))) *
        nsqpftKernel Ω ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • η)) ω *
        star (nsqpftKernel Ω ω ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • ((2 : ℝ) • η))))
  have hscale :
      (∫ ξ : Vec2,
        f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ξ) *
          star (f ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • ξ)) *
          nsqpftKernel Ω ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ξ) ω *
          star (nsqpftKernel Ω ω ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • ξ))) =
      4 * ∫ ζ : Vec2,
        f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • (ζ - (1 / 2 : ℝ) • x))) *
          star (f ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • ((2 : ℝ) • (ζ - (1 / 2 : ℝ) • x)))) *
          nsqpftKernel Ω ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • (ζ - (1 / 2 : ℝ) • x))) ω *
          star (nsqpftKernel Ω ω
            ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • ((2 : ℝ) • (ζ - (1 / 2 : ℝ) • x)))) := by
    calc
      _ = 4 * ∫ η : Vec2,
          f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • η)) *
            star (f ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • ((2 : ℝ) • η))) *
            nsqpftKernel Ω ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • η)) ω *
            star (nsqpftKernel Ω ω ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • ((2 : ℝ) • η))) := by
        rw [hdil, smul_eq_mul, ← mul_assoc]
        norm_num
      _ = _ := by rw [← hshift]
  rw [hscale]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
  have h1 : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • (ζ - (1 / 2 : ℝ) • x)) = ζ := by module
  have h2 : (1 / 2 : ℝ) • x - (1 / 2 : ℝ) • ((2 : ℝ) • (ζ - (1 / 2 : ℝ) • x)) = x - ζ := by module
  dsimp only
  rw [h1, h2, star_mul']
  ring

private theorem quadPhase_add_of_quad_zero {p : Fin 5 → ℝ}
    (hp0 : p 0 = 0) (hp1 : p 1 = 0) (hp2 : p 2 = 0) (a b : Vec2) :
    quadPhase p (a + b) = quadPhase p a + quadPhase p b := by
  simp only [quadPhase_def, hp0, hp1, hp2, PiLp.add_apply]
  ring

private theorem chirpC_add_of_quad_zero {p : Fin 5 → ℝ}
    (hp0 : p 0 = 0) (hp1 : p 1 = 0) (hp2 : p 2 = 0) (a b : Vec2) :
    chirpC p (a + b) = chirpC p a * chirpC p b := by
  simp only [chirpC_apply, quadPhase_add_of_quad_zero hp0 hp1 hp2, Complex.ofReal_add,
    mul_add, Complex.exp_add]

private theorem chirpModM_conv2D_of_quad_zero (Ω : KernelMatrices)
    (hm0 : Ω.chirpM 0 = 0) (hm1 : Ω.chirpM 1 = 0) (hm2 : Ω.chirpM 2 = 0)
    (f g : Vec2 → ℂ) (t : Vec2) :
    chirpModM Ω (conv2D f g) t =
      ∫ ζ : Vec2, chirpModM Ω f ζ * chirpModM Ω g (t - ζ) := by
  rw [chirpModM_apply, conv2D_def, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
  have ht : t = ζ + (t - ζ) := (add_sub_cancel ζ t).symm
  have hch : chirpC Ω.chirpM t = chirpC Ω.chirpM ζ * chirpC Ω.chirpM (t - ζ) := by
    conv_lhs => rw [ht]
    exact chirpC_add_of_quad_zero hm0 hm1 hm2 ζ (t - ζ)
  simp only [chirpModM_apply, hch]
  ring

private theorem star_chirpModK_conv2D_of_quad_zero (Ω : KernelMatrices)
    (hk0 : Ω.chirpK 0 = 0) (hk1 : Ω.chirpK 1 = 0) (hk2 : Ω.chirpK 2 = 0)
    (f g : Vec2 → ℂ) (t : Vec2) :
    star (chirpModK Ω (conv2D f g) t) =
      ∫ ζ' : Vec2, star (chirpModK Ω f ζ') * star (chirpModK Ω g (t - ζ')) := by
  rw [chirpModK_apply, conv2D_def, star_mul']
  change starRingEnd ℂ (∫ ζ' : Vec2, f ζ' * g (t - ζ')) * _ = _
  rw [← integral_conj, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ' ↦ ?_)
  have ht : t = ζ' + (t - ζ') := (add_sub_cancel ζ' t).symm
  have hch : chirpC Ω.chirpK t = chirpC Ω.chirpK ζ' * chirpC Ω.chirpK (t - ζ') := by
    conv_lhs => rw [ht]
    exact chirpC_add_of_quad_zero hk0 hk1 hk2 ζ' (t - ζ')
  simp only [chirpModK_apply, hch, star_mul', RCLike.star_def, map_mul]
  ring

private noncomputable def convTripleIntegrand (Ω : KernelMatrices) (f g : Vec2 → ℂ)
    (x ω : Vec2) (p : (Vec2 × Vec2) × Vec2) : ℂ :=
  chirpModM Ω f p.1.1 * chirpModM Ω g (x + (1 / 2 : ℝ) • p.2 - p.1.1) *
    (star (chirpModK Ω f p.1.2) * star (chirpModK Ω g (x - (1 / 2 : ℝ) • p.2 - p.1.2))) *
    Complex.exp (Complex.I * (bilinForm Ω.B ω p.2 : ℂ))

private theorem integral_norm_sq_shift_half_add (g : Vec2 → ℂ) (y : Vec2) :
    ∫ ξ : Vec2, ‖g (y + (1 / 2 : ℝ) • ξ)‖ ^ 2 = 4 * ∫ z : Vec2, ‖g z‖ ^ 2 := by
  have h1 : (∫ ξ : Vec2, ‖g (y + (1 / 2 : ℝ) • ξ)‖ ^ 2) =
      ∫ v : Vec2, ‖g (y + v)‖ ^ 2 ∂(Measure.map halfSmulMeasEquiv volume) := by
    simpa [Function.comp_def, halfSmulMeasEquiv_apply] using
      (halfSmulMeasEquiv.measurableEmbedding.integral_map (fun v : Vec2 ↦ ‖g (y + v)‖ ^ 2)).symm
  have hmap : Measure.map (halfSmulMeasEquiv : Vec2 → Vec2) volume = ENNReal.ofReal 4 • volume :=
    measurePreserving_half_smul.map_eq
  rw [h1, hmap, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
    integral_add_left_eq_self (fun v : Vec2 ↦ ‖g v‖ ^ 2) y]
  rfl

private theorem integral_norm_sq_shift_half_sub (g : Vec2 → ℂ) (y : Vec2) :
    ∫ ξ : Vec2, ‖g (y - (1 / 2 : ℝ) • ξ)‖ ^ 2 = 4 * ∫ z : Vec2, ‖g z‖ ^ 2 := by
  have h1 : (∫ ξ : Vec2, ‖g (y - (1 / 2 : ℝ) • ξ)‖ ^ 2) =
      ∫ v : Vec2, ‖g (y - v)‖ ^ 2 ∂(Measure.map halfSmulMeasEquiv volume) := by
    simpa [Function.comp_def, halfSmulMeasEquiv_apply] using
      (halfSmulMeasEquiv.measurableEmbedding.integral_map (fun v : Vec2 ↦ ‖g (y - v)‖ ^ 2)).symm
  have hmap : Measure.map (halfSmulMeasEquiv : Vec2 → Vec2) volume = ENNReal.ofReal 4 • volume :=
    measurePreserving_half_smul.map_eq
  rw [h1, hmap, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num)]
  let eSub : Vec2 ≃ᵐ Vec2 := (Homeomorph.subLeft y).toMeasurableEquiv
  have hsub : (∫ v : Vec2, ‖g (y - v)‖ ^ 2) = ∫ z : Vec2, ‖g z‖ ^ 2 := by
    have h2 : (∫ v : Vec2, ‖g (y - v)‖ ^ 2) =
        ∫ z : Vec2, ‖g z‖ ^ 2 ∂(Measure.map eSub volume) := by
      simpa [Function.comp_def, eSub] using
        (eSub.measurableEmbedding.integral_map (fun z : Vec2 ↦ ‖g z‖ ^ 2)).symm
    have hemap : Measure.map (eSub : Vec2 → Vec2) volume = volume :=
      (measurePreserving_sub_left_vec2 y).map_eq
    rw [h2, hemap]
  rw [hsub]
  rfl

private theorem integrable_convTripleIntegrand (Ω : KernelMatrices)
    {f g : Vec2 → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg₂ : MemLp g 2 volume) (x ω : Vec2) :
    Integrable (convTripleIntegrand Ω f g x ω) volume := by
  have hqmp_11 : QuasiMeasurePreserving (fun p : (Vec2 × Vec2) × Vec2 ↦ p.1.1) volume volume := by
    rw [Measure.volume_eq_prod (Vec2 × Vec2) Vec2, Measure.volume_eq_prod Vec2 Vec2]
    exact Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst
  have hqmp_12 : QuasiMeasurePreserving (fun p : (Vec2 × Vec2) × Vec2 ↦ p.1.2) volume volume := by
    rw [Measure.volume_eq_prod (Vec2 × Vec2) Vec2, Measure.volume_eq_prod Vec2 Vec2]
    exact Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst
  have hqmp_proj1 : QuasiMeasurePreserving (fun p : (Vec2 × Vec2) × Vec2 ↦ (p.1.1, p.2))
      volume volume := by
    rw [Measure.volume_eq_prod (Vec2 × Vec2) Vec2, Measure.volume_eq_prod Vec2 Vec2]
    exact Measure.quasiMeasurePreserving_fst.prodMap (QuasiMeasurePreserving.id volume)
  have hqmp_proj2 : QuasiMeasurePreserving (fun p : (Vec2 × Vec2) × Vec2 ↦ (p.1.2, p.2))
      volume volume := by
    rw [Measure.volume_eq_prod (Vec2 × Vec2) Vec2, Measure.volume_eq_prod Vec2 Vec2]
    exact Measure.quasiMeasurePreserving_snd.prodMap (QuasiMeasurePreserving.id volume)
  have hqmp_half : QuasiMeasurePreserving (fun ξ : Vec2 ↦ (1 / 2 : ℝ) • ξ) volume volume :=
    ⟨by fun_prop, by
      rw [measurePreserving_half_smul.map_eq]
      exact Measure.smul_absolutelyContinuous⟩
  have hqmp_half_map :
      QuasiMeasurePreserving (fun q : Vec2 × Vec2 ↦ (q.1, (1 / 2 : ℝ) • q.2)) volume volume := by
    rw [Measure.volume_eq_prod Vec2 Vec2]
    exact (QuasiMeasurePreserving.id volume).prodMap hqmp_half
  have hmp_half_pair :
      QuasiMeasurePreserving (fun p : (Vec2 × Vec2) × Vec2 ↦ (p.1.1, (1 / 2 : ℝ) • p.2))
        volume volume :=
    hqmp_half_map.comp hqmp_proj1
  have hmp_half_pair2 :
      QuasiMeasurePreserving (fun p : (Vec2 × Vec2) × Vec2 ↦ (p.1.2, (1 / 2 : ℝ) • p.2))
        volume volume :=
    hqmp_half_map.comp hqmp_proj2
  have hqmp_skew1 :
      QuasiMeasurePreserving (fun q : Vec2 × Vec2 ↦ x - q.1 + q.2) volume volume := by
    have hsnd : QuasiMeasurePreserving (Prod.snd : Vec2 × Vec2 → Vec2) volume volume := by
      rw [Measure.volume_eq_prod Vec2 Vec2]
      exact Measure.quasiMeasurePreserving_snd
    have hskew : MeasurePreserving (fun q : Vec2 × Vec2 ↦ (q.1, x - q.1 + q.2)) volume volume :=
      (MeasurePreserving.id volume).skew_product (by fun_prop)
        (Filter.Eventually.of_forall fun u ↦ map_add_left_eq_self volume (x - u))
    exact hsnd.comp hskew.quasiMeasurePreserving
  have hqmp_skew2 :
      QuasiMeasurePreserving (fun q : Vec2 × Vec2 ↦ x - q.1 - q.2) volume volume := by
    have hsnd : QuasiMeasurePreserving (Prod.snd : Vec2 × Vec2 → Vec2) volume volume := by
      rw [Measure.volume_eq_prod Vec2 Vec2]
      exact Measure.quasiMeasurePreserving_snd
    have hskew : MeasurePreserving (fun q : Vec2 × Vec2 ↦ (q.1, x - q.1 - q.2)) volume volume :=
      (MeasurePreserving.id volume).skew_product (by fun_prop)
        (Filter.Eventually.of_forall fun u ↦ (measurePreserving_sub_left_vec2 (x - u)).map_eq)
    exact hsnd.comp hskew.quasiMeasurePreserving
  have hqmp_g1 :
      QuasiMeasurePreserving (fun p : (Vec2 × Vec2) × Vec2 ↦ x + (1 / 2 : ℝ) • p.2 - p.1.1)
        volume volume := by
    have heq : (fun p : (Vec2 × Vec2) × Vec2 ↦ x + (1 / 2 : ℝ) • p.2 - p.1.1) =
        (fun q : Vec2 × Vec2 ↦ x - q.1 + q.2) ∘
          (fun p : (Vec2 × Vec2) × Vec2 ↦ (p.1.1, (1 / 2 : ℝ) • p.2)) := by
      funext p; dsimp only [Function.comp_apply]; abel
    rw [heq]
    exact hqmp_skew1.comp hmp_half_pair
  have hqmp_g2 :
      QuasiMeasurePreserving (fun p : (Vec2 × Vec2) × Vec2 ↦ x - (1 / 2 : ℝ) • p.2 - p.1.2)
        volume volume := by
    have heq : (fun p : (Vec2 × Vec2) × Vec2 ↦ x - (1 / 2 : ℝ) • p.2 - p.1.2) =
        (fun q : Vec2 × Vec2 ↦ x - q.1 - q.2) ∘
          (fun p : (Vec2 × Vec2) × Vec2 ↦ (p.1.2, (1 / 2 : ℝ) • p.2)) := by
      funext p; dsimp only [Function.comp_apply]; abel
    rw [heq]
    exact hqmp_skew2.comp hmp_half_pair2
  have haesm : AEStronglyMeasurable (convTripleIntegrand Ω f g x ω) volume := by
    have h1 := (memLp_two_chirpModM Ω hf₂).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_11
    have h2 := (memLp_two_chirpModM Ω hg₂).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_g1
    have h3 := (memLp_two_chirpModK Ω hf₂).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_12
    have h4 := (memLp_two_chirpModK Ω hg₂).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_g2
    have h5 : Continuous (fun p : (Vec2 × Vec2) × Vec2 ↦
        Complex.exp (Complex.I * (bilinForm Ω.B ω p.2 : ℂ))) := by
      simp only [bilinForm_def]; fun_prop
    exact ((h1.mul h2).mul (h3.star.mul h4.star)).mul h5.aestronglyMeasurable
  rw [Measure.volume_eq_prod (Vec2 × Vec2) Vec2,
    integrable_prod_iff (by rwa [← Measure.volume_eq_prod (Vec2 × Vec2) Vec2])]
  have hslice : ∀ q : Vec2 × Vec2,
      Integrable (fun ξ : Vec2 ↦ convTripleIntegrand Ω f g x ω (q, ξ)) volume ∧
      ∫ ξ : Vec2, ‖convTripleIntegrand Ω f g x ω (q, ξ)‖ ≤
        4 * (∫ z : Vec2, ‖g z‖ ^ 2) * (‖f q.1‖ * ‖f q.2‖) := by
    intro q
    have hg1_l2 := memLp_shift_half_add hg₂ (x - q.1)
    have hg2_l2 := memLp_shift_half_sub hg₂ (x - q.2)
    have hg1_mod_l2 := memLp_shift_half_add (memLp_two_chirpModM Ω hg₂) (x - q.1)
    have hg2_mod_l2 := memLp_shift_half_sub (memLp_two_chirpModK Ω hg₂) (x - q.2)
    have haesm_slice :
        AEStronglyMeasurable (fun ξ : Vec2 ↦ convTripleIntegrand Ω f g x ω (q, ξ)) volume := by
      have ha1 (ξ : Vec2) : x + (1 / 2 : ℝ) • ξ - q.1 = (x - q.1) + (1 / 2 : ℝ) • ξ := by abel
      have ha2 (ξ : Vec2) : x - (1 / 2 : ℝ) • ξ - q.2 = (x - q.2) - (1 / 2 : ℝ) • ξ := by abel
      have h5 : Continuous (fun ξ : Vec2 ↦
          Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) := by
        simp only [bilinForm_def]; fun_prop
      have hprod : AEStronglyMeasurable (fun ξ : Vec2 ↦
          chirpModM Ω f q.1 * chirpModM Ω g ((x - q.1) + (1 / 2 : ℝ) • ξ) *
            (star (chirpModK Ω f q.2) *
              star (chirpModK Ω g ((x - q.2) - (1 / 2 : ℝ) • ξ))) *
            Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) volume :=
        ((aestronglyMeasurable_const.mul hg1_mod_l2.aestronglyMeasurable).mul
          (aestronglyMeasurable_const.mul hg2_mod_l2.aestronglyMeasurable.star)).mul
          h5.aestronglyMeasurable
      exact hprod.congr
        (Filter.Eventually.of_forall fun ξ ↦ by simp only [convTripleIntegrand, ha1, ha2])
    have hsq1 : Integrable (fun ξ : Vec2 ↦ ‖g ((x - q.1) + (1 / 2 : ℝ) • ξ)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hg1_l2.aestronglyMeasurable).mp hg1_l2
    have hsq2 : Integrable (fun ξ : Vec2 ↦ ‖g ((x - q.2) - (1 / 2 : ℝ) • ξ)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hg2_l2.aestronglyMeasurable).mp hg2_l2
    have hdom : Integrable (fun ξ : Vec2 ↦
        (‖f q.1‖ * ‖f q.2‖) * ((1 / 2 : ℝ) *
          (‖g ((x - q.1) + (1 / 2 : ℝ) • ξ)‖ ^ 2 +
            ‖g ((x - q.2) - (1 / 2 : ℝ) • ξ)‖ ^ 2))) volume :=
      ((hsq1.add hsq2).const_mul (1 / 2 : ℝ)).const_mul (‖f q.1‖ * ‖f q.2‖)
    have hpt_le : ∀ ξ : Vec2,
        ‖convTripleIntegrand Ω f g x ω (q, ξ)‖ ≤
          (‖f q.1‖ * ‖f q.2‖) * ((1 / 2 : ℝ) *
            (‖g ((x - q.1) + (1 / 2 : ℝ) • ξ)‖ ^ 2 +
              ‖g ((x - q.2) - (1 / 2 : ℝ) • ξ)‖ ^ 2)) := by
      intro ξ
      have ha1 : x + (1 / 2 : ℝ) • ξ - q.1 = (x - q.1) + (1 / 2 : ℝ) • ξ := by abel
      have ha2 : x - (1 / 2 : ℝ) • ξ - q.2 = (x - q.2) - (1 / 2 : ℝ) • ξ := by abel
      have hnorm : ‖convTripleIntegrand Ω f g x ω (q, ξ)‖ =
          (‖f q.1‖ * ‖f q.2‖) *
            (‖g ((x - q.1) + (1 / 2 : ℝ) • ξ)‖ * ‖g ((x - q.2) - (1 / 2 : ℝ) • ξ)‖) := by
        simp only [convTripleIntegrand, chirpModM_apply, chirpModK_apply, norm_mul, norm_star,
          norm_chirpC, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, ha1, ha2]
        ring
      rw [hnorm]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      nlinarith [sq_nonneg (‖g ((x - q.1) + (1 / 2 : ℝ) • ξ)‖ -
        ‖g ((x - q.2) - (1 / 2 : ℝ) • ξ)‖)]
    have hint_slice : Integrable (fun ξ : Vec2 ↦ convTripleIntegrand Ω f g x ω (q, ξ)) volume :=
      hdom.mono' haesm_slice (Filter.Eventually.of_forall hpt_le)
    refine ⟨hint_slice, ?_⟩
    calc
      ∫ ξ : Vec2, ‖convTripleIntegrand Ω f g x ω (q, ξ)‖
        ≤ ∫ ξ : Vec2, (‖f q.1‖ * ‖f q.2‖) * ((1 / 2 : ℝ) *
            (‖g ((x - q.1) + (1 / 2 : ℝ) • ξ)‖ ^ 2 +
              ‖g ((x - q.2) - (1 / 2 : ℝ) • ξ)‖ ^ 2)) :=
          integral_mono hint_slice.norm hdom hpt_le
      _ = (‖f q.1‖ * ‖f q.2‖) * ((1 / 2 : ℝ) *
            ((∫ ξ : Vec2, ‖g ((x - q.1) + (1 / 2 : ℝ) • ξ)‖ ^ 2) +
              (∫ ξ : Vec2, ‖g ((x - q.2) - (1 / 2 : ℝ) • ξ)‖ ^ 2))) := by
          rw [integral_const_mul, integral_const_mul, integral_add hsq1 hsq2]
      _ = 4 * (∫ z : Vec2, ‖g z‖ ^ 2) * (‖f q.1‖ * ‖f q.2‖) := by
          rw [integral_norm_sq_shift_half_add g (x - q.1),
            integral_norm_sq_shift_half_sub g (x - q.2)]
          ring
  refine ⟨Filter.Eventually.of_forall fun q ↦ (hslice q).1, ?_⟩
  have hmaj : Integrable (fun q : Vec2 × Vec2 ↦
      4 * (∫ z : Vec2, ‖g z‖ ^ 2) * (‖f q.1‖ * ‖f q.2‖)) volume := by
    rw [Measure.volume_eq_prod Vec2 Vec2]
    exact (hf₁.norm.mul_prod hf₁.norm).const_mul _
  refine hmaj.mono'
    ((by rw [← Measure.volume_eq_prod (Vec2 × Vec2) Vec2]; exact haesm.norm :
      AEStronglyMeasurable (fun p ↦ ‖convTripleIntegrand Ω f g x ω p‖)
        (volume.prod volume)).integral_prod_right')
    (Filter.Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact (hslice q).2

/-- **Property 9 (Convolution property under vanishing quadratic chirp parameters)**: When the
quadratic chirp coefficients $k_1, k_2, k_3, m_1, m_2, m_3$ vanish,
$\mathcal{W}_{f * g}^\Omega(\mathbf{x}, \boldsymbol{\omega}) =
\frac{(2\pi)^2\,\mathcal{C}_{\mathbf{m}-\mathbf{k}}(\boldsymbol{\omega})}{|\det B|}
\int_{\mathbb{R}^2} \mathcal{W}_f^\Omega(\mathbf{u}, \boldsymbol{\omega})\,
\mathcal{W}_g^\Omega(\mathbf{x} - \mathbf{u}, \boldsymbol{\omega})\,d\mathbf{u}$. -/
theorem nsqpwd_convolution_of_quad_zero (Ω : KernelMatrices)
    (hk0 : Ω.chirpK 0 = 0) (hk1 : Ω.chirpK 1 = 0) (hk2 : Ω.chirpK 2 = 0)
    (hm0 : Ω.chirpM 0 = 0) (hm1 : Ω.chirpM 1 = 0) (hm2 : Ω.chirpM 2 = 0)
    {f g : Vec2 → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg₂ : MemLp g 2 volume) (x ω : Vec2) :
    nsqpwd Ω (conv2D f g) x ω =
      (((2 * Real.pi : ℂ) ^ 2) * chirpC (Ω.chirpM - Ω.chirpK) ω / ((|Ω.B.det| : ℝ) : ℂ)) *
        ∫ u : Vec2, nsqpwd Ω f u ω * nsqpwd Ω g (x - u) ω := by
  have hΦ := integrable_convTripleIntegrand Ω hf₁ hf₂ hg₂ x ω
  have hstep1 :
      (∫ ξ : Vec2,
        chirpModM Ω (conv2D f g) (x + (1 / 2 : ℝ) • ξ) *
          star (chirpModK Ω (conv2D f g) (x - (1 / 2 : ℝ) • ξ)) *
          Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) =
      ∫ q : Vec2 × Vec2, ∫ ξ : Vec2, convTripleIntegrand Ω f g x ω (q, ξ) := by
    have hrew :
        (∫ ξ : Vec2,
          chirpModM Ω (conv2D f g) (x + (1 / 2 : ℝ) • ξ) *
            star (chirpModK Ω (conv2D f g) (x - (1 / 2 : ℝ) • ξ)) *
            Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) =
        ∫ ξ : Vec2, ∫ q : Vec2 × Vec2, convTripleIntegrand Ω f g x ω (q, ξ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [chirpModM_conv2D_of_quad_zero Ω hm0 hm1 hm2,
        star_chirpModK_conv2D_of_quad_zero Ω hk0 hk1 hk2,
        ← integral_prod_mul, ← integral_mul_const, ← Measure.volume_eq_prod Vec2 Vec2]
      rfl
    have hΦp : Integrable (convTripleIntegrand Ω f g x ω) (volume.prod volume) := by
      rwa [← Measure.volume_eq_prod (Vec2 × Vec2) Vec2]
    rw [hrew, ← integral_prod_symm _ hΦp, integral_prod _ hΦp]
  have hstep2 :
      (∫ q : Vec2 × Vec2, ∫ ξ : Vec2, convTripleIntegrand Ω f g x ω (q, ξ)) =
      ∫ u : Vec2,
        (∫ ν : Vec2,
          chirpModM Ω f (u + (1 / 2 : ℝ) • ν) * star (chirpModK Ω f (u - (1 / 2 : ℝ) • ν)) *
            Complex.exp (Complex.I * (bilinForm Ω.B ω ν : ℂ))) *
        (∫ ν' : Vec2,
          chirpModM Ω g ((x - u) + (1 / 2 : ℝ) • ν') *
            star (chirpModK Ω g ((x - u) - (1 / 2 : ℝ) • ν')) *
            Complex.exp (Complex.I * (bilinForm Ω.B ω ν' : ℂ))) := by
    rw [← integral_diamond_vec2 (fun q : Vec2 × Vec2 ↦
      ∫ ξ : Vec2, convTripleIntegrand Ω f g x ω (q, ξ))]
    have hmp_inner :
        Integrable (fun r : Vec2 × Vec2 ↦
          ∫ ξ : Vec2, convTripleIntegrand Ω f g x ω (diamondEquiv r, ξ)) volume := by
      have hcomp :
          Integrable (fun p : (Vec2 × Vec2) × Vec2 ↦
            convTripleIntegrand Ω f g x ω (diamondEquiv p.1, p.2)) volume := by
        rw [Measure.volume_eq_prod (Vec2 × Vec2) Vec2]
        have hmp_prod :=
          measurePreserving_diamondEquiv.prod (MeasurePreserving.id (volume : Measure Vec2))
        exact (hmp_prod.integrable_comp_emb
          (diamondEquiv.prodCongr (MeasurableEquiv.refl Vec2)).measurableEmbedding).mpr
            (by rwa [← Measure.volume_eq_prod (Vec2 × Vec2) Vec2])
      have hcomp_p : Integrable (fun p : (Vec2 × Vec2) × Vec2 ↦
          convTripleIntegrand Ω f g x ω (diamondEquiv p.1, p.2)) (volume.prod volume) := by
        rwa [← Measure.volume_eq_prod (Vec2 × Vec2) Vec2]
      exact hcomp_p.integral_prod_left
    change (∫ r : Vec2 × Vec2, ∫ ξ : Vec2, convTripleIntegrand Ω f g x ω (diamondEquiv r, ξ)) = _
    rw [Measure.volume_eq_prod Vec2 Vec2,
      integral_prod _ (by rwa [← Measure.volume_eq_prod Vec2 Vec2])]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ν ↦ ?_)
    dsimp only
    have htrans := integral_add_right_eq_self (μ := volume)
      (fun ξ : Vec2 ↦ convTripleIntegrand Ω f g x ω (diamondEquiv (u, ν), ξ)) ν
    rw [← htrans, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ν' ↦ ?_)
    dsimp only
    have ha1 : x + (1 / 2 : ℝ) • (ν' + ν) - (u + (1 / 2 : ℝ) • ν) =
        (x - u) + (1 / 2 : ℝ) • ν' := by module
    have ha2 : x - (1 / 2 : ℝ) • (ν' + ν) - (u - (1 / 2 : ℝ) • ν) =
        (x - u) - (1 / 2 : ℝ) • ν' := by module
    have hb : bilinForm Ω.B ω (ν' + ν) = bilinForm Ω.B ω ν + bilinForm Ω.B ω ν' := by
      simp only [bilinForm_def, PiLp.add_apply]; ring
    simp only [convTripleIntegrand, diamondEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      ha1, ha2, hb, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  rw [nsqpwd_def, hstep1, hstep2]
  simp_rw [nsqpwd_def]
  have hpi0 : ((2 * Real.pi : ℂ) ^ 2) ≠ 0 := two_pi_sq_ne_zero
  have hdet0 : ((|Ω.B.det| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr Ω.B_det_ne_zero)
  have hchirp : chirpC (Ω.chirpM - Ω.chirpK) ω * chirpC (Ω.chirpK - Ω.chirpM) ω = 1 := by
    rw [← chirpC_add_param, sub_add_sub_cancel', sub_self, chirpC_zero_param]
  have hfactor :
      ∀ u : Vec2,
        (((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) ω / ((2 * Real.pi : ℂ) ^ 2) *
          ∫ ν : Vec2, chirpModM Ω f (u + (1 / 2 : ℝ) • ν) *
            star (chirpModK Ω f (u - (1 / 2 : ℝ) • ν)) *
            Complex.exp (Complex.I * (bilinForm Ω.B ω ν : ℂ))) *
        (((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) ω / ((2 * Real.pi : ℂ) ^ 2) *
          ∫ ν' : Vec2, chirpModM Ω g ((x - u) + (1 / 2 : ℝ) • ν') *
            star (chirpModK Ω g ((x - u) - (1 / 2 : ℝ) • ν')) *
            Complex.exp (Complex.I * (bilinForm Ω.B ω ν' : ℂ))) =
        ((((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) ω /
          ((2 * Real.pi : ℂ) ^ 2)) ^ 2) *
        ((∫ ν : Vec2, chirpModM Ω f (u + (1 / 2 : ℝ) • ν) *
            star (chirpModK Ω f (u - (1 / 2 : ℝ) • ν)) *
            Complex.exp (Complex.I * (bilinForm Ω.B ω ν : ℂ))) *
          (∫ ν' : Vec2, chirpModM Ω g ((x - u) + (1 / 2 : ℝ) • ν') *
            star (chirpModK Ω g ((x - u) - (1 / 2 : ℝ) • ν')) *
            Complex.exp (Complex.I * (bilinForm Ω.B ω ν' : ℂ)))) := by
    intro u; ring
  simp_rw [hfactor, integral_const_mul]
  have hpref :
      ((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) ω / ((2 * Real.pi : ℂ) ^ 2) =
        (((2 * Real.pi : ℂ) ^ 2) * chirpC (Ω.chirpM - Ω.chirpK) ω / ((|Ω.B.det| : ℝ) : ℂ)) *
          ((((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) ω /
            ((2 * Real.pi : ℂ) ^ 2)) ^ 2) := by
    calc
      ((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) ω / ((2 * Real.pi : ℂ) ^ 2)
        = (((2 * Real.pi : ℂ) ^ 2) *
            (chirpC (Ω.chirpM - Ω.chirpK) ω * chirpC (Ω.chirpK - Ω.chirpM) ω) /
            ((|Ω.B.det| : ℝ) : ℂ)) *
            ((((|Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) ^ 2 *
              chirpC (Ω.chirpK - Ω.chirpM) ω) := by
          rw [hchirp]; field_simp [hpi0, hdet0]
      _ = _ := by ring
  rw [← mul_assoc, ← hpref]

/-- **Property 9 (Convolution property)**: Specialization to vanishing chirp
parameters $\mathbf{k} = \mathbf{m} = 0$. -/
theorem nsqpwd_convolution (Ω : KernelMatrices) (hk : Ω.chirpK = 0) (hm : Ω.chirpM = 0)
    {f g : Vec2 → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg₂ : MemLp g 2 volume) (x ω : Vec2) :
    nsqpwd Ω (conv2D f g) x ω =
      (((2 * Real.pi : ℂ) ^ 2) * chirpC (Ω.chirpM - Ω.chirpK) ω / ((|Ω.B.det| : ℝ) : ℂ)) *
        ∫ u : Vec2, nsqpwd Ω f u ω * nsqpwd Ω g (x - u) ω :=
  nsqpwd_convolution_of_quad_zero Ω (by simp [hk]) (by simp [hk]) (by simp [hk])
    (by simp [hm]) (by simp [hm]) (by simp [hm]) hf₁ hf₂ hg₂ x ω

end Papers.arxiv_2509_19310

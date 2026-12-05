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
public import Papers.arxiv_2509_19310.SpecialCases
public import Papers.arxiv_2509_19310.SymmetryShift

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Counterexamples for Unguarded Statements in `arXiv:2509.19310v1`

This module provides explicit, machine-checked counterexamples on genuine `KernelMatrices` and
smooth Gaussian signals for seven statements in `arXiv:2509.19310v1` whose exact versions require
adjusted prefactors, coordinate order, integral placement, or chirp-vanishing hypotheses:

1. `erratum_gyrator_pi_div_two_counterexample`: Remark 2.2(iv), where $\theta = \pi / 2$ yields
   $\mathcal{W}_f(\mathbf{x}, J\boldsymbol{\omega})$ with swapped frequency coordinates
   $J\boldsymbol{\omega} = (\omega_2, \omega_1)$ rather than
   $\mathcal{W}_f(\mathbf{x}, \boldsymbol{\omega})$.
2. `erratum_timeReverse_counterexample`: Section 3 Property 2, which requires vanishing linear
chirp parameters $k_4 = k_5 = m_4 = m_5 = 0$.
3. `erratum_time_marginal_counterexample`: Section 3 Property 3a, where the second factor
already incorporates the inverse prefactor
   $\overline{\Lambda(B, 2)}$ rather than carrying an extra $\mathcal{Q}_\Omega^{-1}$ prefactor.
4. `erratum_freq_marginal_counterexample`: Section 3 Property 3b, where
$\mathcal{C}_{\mathbf{m}-\mathbf{k}}(B^{-1}\boldsymbol{\omega})$ cannot
   be pulled outside the $\boldsymbol{\omega}$-integral when $\mathbf{k} \neq \mathbf{m}$.
5. `erratum_stft_jacobian_counterexample`: Section 3 Property 7, which omits the 2D
change-of-variables Jacobian factor $2^2 = 4$.
6. `Papers.arxiv_2509_19310.erratum_dilation_counterexample`: Section 3 Property 8, which
   requires rescaling $\Omega \mapsto \Omega_r$ (or $\mathbf{k} = \mathbf{m} = 0$).
7. `erratum_convolution_counterexample`: Section 3 Property 9, which requires vanishing
quadratic chirp coefficients
   $k_1 = k_2 = k_3 = m_1 = m_2 = m_3 = 0$.

## Source correspondence

- `arXiv:2509.19310v1`, Section 2 Remark 2.2(iv), Section 3 Property 2, Property 3, Property 7,
  Property 8, and Property 9.
-/

public section

namespace Papers.arxiv_2509_19310

open MeasureTheory Complex
open scoped FourierTransform RealInnerProductSpace

/-! ### Two-Dimensional Gaussian Integral Helpers on `Vec2` -/

private lemma norm_sq_vec2 (v : Vec2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma star_cexp_neg_ofReal (r : ℝ) :
    star (Complex.exp (-(r : ℂ))) = Complex.exp (-(r : ℂ)) := by
  rw [RCLike.star_def, ← Complex.exp_conj, map_neg, Complex.conj_ofReal]

private lemma star_cexp_I_mul_ofReal (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma cpow_half_sq {z : ℂ} (hz : z ≠ 0) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [sq, ← Complex.cpow_add _ _ hz]
  norm_num

private lemma gaussIso_chirpMod_prod (Ω : KernelMatrices) (x ω ξ : Vec2) :
    chirpModM Ω (fun t : Vec2 ↦ Complex.exp (-((‖t‖ ^ 2 : ℝ) : ℂ))) (x + (1 / 2 : ℝ) • ξ) *
        star (chirpModK Ω (fun t : Vec2 ↦ Complex.exp (-((‖t‖ ^ 2 : ℝ) : ℂ)))
          (x - (1 / 2 : ℝ) • ξ)) *
        Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ)) =
      Complex.exp (-((‖x + (1 / 2 : ℝ) • ξ‖ ^ 2 + ‖x - (1 / 2 : ℝ) • ξ‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((quadPhase Ω.chirpM (x + (1 / 2 : ℝ) • ξ) -
          quadPhase Ω.chirpK (x - (1 / 2 : ℝ) • ξ) + bilinForm Ω.B ω ξ : ℝ) : ℂ)) := by
  simp only [chirpModM_apply, chirpModK_apply, chirpC_apply, star_mul',
    star_cexp_neg_ofReal, star_cexp_I_mul_ofReal]
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma integral_vec2_cexp_quad_lin {b₀ b₁ : ℂ} (hb₀ : 0 < b₀.re) (hb₁ : 0 < b₁.re)
    (c₀ c₁ : ℂ) :
    ∫ v : Vec2, Complex.exp (-b₀ * (v 0 : ℂ) ^ 2 - b₁ * (v 1 : ℂ) ^ 2 +
        c₀ * (v 0 : ℂ) + c₁ * (v 1 : ℂ)) =
      ((Real.pi : ℂ) / b₀) ^ (1 / 2 : ℂ) * Complex.exp (c₀ ^ 2 / (4 * b₀)) *
        (((Real.pi : ℂ) / b₁) ^ (1 / 2 : ℂ) * Complex.exp (c₁ ^ 2 / (4 * b₁))) := by
  let b : Fin 2 → ℂ := ![b₀, b₁]
  let c : Fin 2 → ℂ := ![c₀, c₁]
  have hb : ∀ i : Fin 2, 0 < (b i).re := by intro i; fin_cases i <;> assumption
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)
  have hrew :
      (∫ v : Vec2, Complex.exp (-b₀ * (v 0 : ℂ) ^ 2 - b₁ * (v 1 : ℂ) ^ 2 +
          c₀ * (v 0 : ℂ) + c₁ * (v 1 : ℂ))) =
        ∫ u : Fin 2 → ℝ, Complex.exp (-∑ i : Fin 2, b i * (u i : ℂ) ^ 2 +
          ∑ i : Fin 2, c i * (u i : ℂ)) := by
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [MeasurableEquiv.toLp_symm_apply, Fin.sum_univ_two, b, c,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1; ring
  rw [hrew, GaussianFourier.integral_cexp_neg_sum_mul_add hb c, Fin.prod_univ_two]
  simp [b, c]

private lemma integral_vec2_cexp_neg_mul_norm_sq {b : ℂ} (hb : 0 < b.re) :
    ∫ v : Vec2, Complex.exp (-b * ((‖v‖ ^ 2 : ℝ) : ℂ)) = (Real.pi : ℂ) / b := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := Vec2) hb
  have hfin : (Module.finrank ℝ Vec2 : ℂ) / 2 = 1 := by simp
  rw [hfin, Complex.cpow_one] at h
  simpa [Complex.ofReal_pow] using h

private lemma integral_vec2_rexp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) :
    ∫ v : Vec2, Real.exp (-b * ‖v‖ ^ 2) = Real.pi / b := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vec2) hb
  have hfin : (Module.finrank ℝ Vec2 : ℝ) / 2 = 1 := by simp
  rwa [hfin, Real.rpow_one] at h

/-! ### 1. Remark 2.2(iv): Gyrator Specialization at $\theta = \pi / 2$ -/

private lemma classicalWigner2D_aniso_zero (ω₀ ω₁ : ℝ) :
    classicalWigner2D
        (fun x : Vec2 ↦ Complex.exp (-(((x 0) ^ 2 + 2 * (x 1) ^ 2 : ℝ) : ℂ)))
        0 (mkVec2 ω₀ ω₁) =
      ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-((ω₀ : ℂ) ^ 2) / 2) *
        (((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) * Complex.exp (-((ω₁ : ℂ) ^ 2) / 4)) := by
  have hrew :
      classicalWigner2D
          (fun x : Vec2 ↦ Complex.exp (-(((x 0) ^ 2 + 2 * (x 1) ^ 2 : ℝ) : ℂ)))
          0 (mkVec2 ω₀ ω₁) =
        ∫ ξ : Vec2, Complex.exp (-(1 / 2 : ℂ) * (ξ 0 : ℂ) ^ 2 - (1 : ℂ) * (ξ 1 : ℂ) ^ 2 +
          (-Complex.I * (ω₀ : ℂ)) * (ξ 0 : ℂ) + (-Complex.I * (ω₁ : ℂ)) * (ξ 1 : ℂ)) := by
    rw [classicalWigner2D_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [star_cexp_neg_ofReal, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [zero_add, zero_sub, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      mkVec2_zero_coord, mkVec2_one_coord]
    push_cast; ring
  rw [hrew, integral_vec2_cexp_quad_lin (by norm_num) (by norm_num)]
  congr 1
  · congr 1; congr 1
    calc
      (-Complex.I * (ω₀ : ℂ)) ^ 2 / (4 * (1 / 2 : ℂ))
        = (Complex.I ^ 2) * ((ω₀ : ℂ) ^ 2) / 2 := by ring
      _ = -((ω₀ : ℂ) ^ 2) / 2 := by rw [Complex.I_sq]; ring
  · congr 1; congr 1
    calc
      (-Complex.I * (ω₁ : ℂ)) ^ 2 / (4 * (1 : ℂ))
        = (Complex.I ^ 2) * ((ω₁ : ℂ) ^ 2) / 4 := by ring
      _ = -((ω₁ : ℂ) ^ 2) / 4 := by rw [Complex.I_sq]; ring

/-- Counterexample to Remark 2.2(iv): at $\theta = \pi / 2$, the Gyrator
2D-NSQPWD evaluates the classical 2D Wigner distribution at swapped frequency
$(\omega_2, \omega_1)$, which differs from $\mathcal{W}_f(\mathbf{x}, (\omega_1, \omega_2))$ on
anisotropic signals such as $f(\mathbf{x}) = \exp(-(x_0^2 + 2 x_1^2))$. -/
theorem erratum_gyrator_pi_div_two_counterexample
    (hθ : Real.sin (Real.pi / 2) ≠ 0 := by simp) :
    let f : Vec2 → ℂ := fun x ↦ Complex.exp (-(((x 0) ^ 2 + 2 * (x 1) ^ 2 : ℝ) : ℂ))
    ((2 * Real.pi : ℂ) ^ 2) * nsqpwd (gyratorKernelMatrices (Real.pi / 2) hθ) f 0 (mkVec2 1 0) ≠
      classicalWigner2D f 0 (mkVec2 1 0) := by
  intro f
  have hgyr := nsqpwd_gyrator_pi_div_two hθ f 0 (mkVec2 1 0)
  simp only [mkVec2_zero_coord, mkVec2_one_coord] at hgyr
  rw [hgyr]
  dsimp only [f]
  rw [classicalWigner2D_aniso_zero 0 1, classicalWigner2D_aniso_zero 1 0]
  have hp1 : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)))
  have hp2 : ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) one_ne_zero))
  intro heq
  have hexp : Complex.exp (-(1 : ℂ) / 4) = Complex.exp (-(1 : ℂ) / 2) := by
    have h1 :
        ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
          (((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) * Complex.exp (-(1 : ℂ) / 4)) =
        ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
          (((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) * Complex.exp (-(1 : ℂ) / 2)) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using heq
    exact mul_left_cancel₀ hp2 (mul_left_cancel₀ hp1 h1)
  have hre : (Complex.exp (-(1 : ℂ) / 4)).re = (Complex.exp (-(1 : ℂ) / 2)).re :=
    congrArg Complex.re hexp
  have hcast1 : (-(1 : ℂ) / 4) = (((-(1 / 4 : ℝ)) : ℝ) : ℂ) := by push_cast; ring
  have hcast2 : (-(1 : ℂ) / 2) = (((-(1 / 2 : ℝ)) : ℝ) : ℂ) := by push_cast; ring
  rw [hcast1, hcast2, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
    Complex.ofReal_re, Complex.ofReal_re, Real.exp_eq_exp] at hre
  linarith

/-! ### 2. Section 3 Property 2: Time-Reversal with Nonzero Linear Chirp -/

/-- Counterexample to Section 3 Property 2: when linear frequency chirp parameters
are nonzero ($A = C = E = 0$, $B = I$, $D = \mathrm{diag}(1, 0)$), $\mathcal{W}_{\check{f}}^\Omega(
\mathbf{x}, \boldsymbol{\omega}) \neq \mathcal{W}_f^{\Omega''}(-\mathbf{x}, \boldsymbol{\omega})$
even for the radial Gaussian $f(\mathbf{t}) = \exp(-\|\mathbf{t}\|^2)$ at
$\mathbf{x} = (1, 0)^T, \boldsymbol{\omega} = 0$. -/
theorem erratum_timeReverse_counterexample :
    let Ω : KernelMatrices :=
      { A := 0, B := 1, C := 0, D := Matrix.of ![![1, 0], ![0, 0]], E := 0,
        B_symm := Matrix.isSymm_one, B_det_ne_zero := by simp }
    let f : Vec2 → ℂ := fun t ↦ Complex.exp (-((‖t‖ ^ 2 : ℝ) : ℂ))
    nsqpwd Ω (fun t ↦ f (-t)) (mkVec2 1 0) 0 ≠
      nsqpwd (negCouplingMatrices Ω) f (-(mkVec2 1 0)) 0 := by
  intro Ω f
  have hfeven : (fun t : Vec2 ↦ f (-t)) = f := by ext t; simp [f, norm_neg]
  rw [hfeven]
  have hdet1 : ((|Ω.B.det| : ℝ) : ℂ) = 1 := by simp [Ω]
  have hdet2 : ((|(negCouplingMatrices Ω).B.det| : ℝ) : ℂ) = 1 := by
    simp [negCouplingMatrices_B, Ω, Matrix.det_fin_two]
  have hpref_ne : (1 / ((2 * Real.pi : ℂ) ^ 2)) ≠ 0 :=
    div_ne_zero one_ne_zero (pow_ne_zero 2 (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hLHS :
      nsqpwd Ω f (mkVec2 1 0) 0 =
        (1 / ((2 * Real.pi : ℂ) ^ 2)) *
          (Complex.exp (-2 - Complex.I) *
            (((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
              Complex.exp ((Complex.I / 2) ^ 2 / (4 * (1 / 2 : ℂ))) *
              (((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp 0))) := by
    rw [nsqpwd_def, hdet1, chirpC_zero_vec, mul_one]
    congr 1
    have hint :
        (∫ ξ : Vec2, chirpModM Ω f (mkVec2 1 0 + (1 / 2 : ℝ) • ξ) *
          star (chirpModK Ω f (mkVec2 1 0 - (1 / 2 : ℝ) • ξ)) *
          Complex.exp (Complex.I * (bilinForm Ω.B 0 ξ : ℂ))) =
        Complex.exp (-2 - Complex.I) *
          ∫ ξ : Vec2, Complex.exp (-(1 / 2 : ℂ) * (ξ 0 : ℂ) ^ 2 - (1 / 2 : ℂ) * (ξ 1 : ℂ) ^ 2 +
            (Complex.I / 2) * (ξ 0 : ℂ) + 0 * (ξ 1 : ℂ)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [f]
      rw [gaussIso_chirpMod_prod]
      rw [← Complex.exp_add]
      congr 1
      simp only [quadPhase_def, KernelMatrices.chirpM_def, KernelMatrices.chirpK_def, Ω,
        Matrix.zero_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, bilinForm_def, PiLp.zero_apply, zero_mul, add_zero, norm_sq_vec2,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkVec2_zero_coord,
        mkVec2_one_coord]
      push_cast; ring
    rw [hint, integral_vec2_cexp_quad_lin (by norm_num) (by norm_num)]
    simp
  have hRHS :
      nsqpwd (negCouplingMatrices Ω) f (-(mkVec2 1 0)) 0 =
        (1 / ((2 * Real.pi : ℂ) ^ 2)) *
          (Complex.exp (-2 + Complex.I) *
            (((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
              Complex.exp ((Complex.I / 2) ^ 2 / (4 * (1 / 2 : ℂ))) *
              (((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp 0))) := by
    rw [nsqpwd_def, hdet2, chirpC_zero_vec, mul_one]
    congr 1
    have hint :
        (∫ ξ : Vec2, chirpModM (negCouplingMatrices Ω) f (-(mkVec2 1 0) + (1 / 2 : ℝ) • ξ) *
          star (chirpModK (negCouplingMatrices Ω) f (-(mkVec2 1 0) - (1 / 2 : ℝ) • ξ)) *
          Complex.exp (Complex.I * (bilinForm (negCouplingMatrices Ω).B 0 ξ : ℂ))) =
        Complex.exp (-2 + Complex.I) *
          ∫ ξ : Vec2, Complex.exp (-(1 / 2 : ℂ) * (ξ 0 : ℂ) ^ 2 - (1 / 2 : ℂ) * (ξ 1 : ℂ) ^ 2 +
            (Complex.I / 2) * (ξ 0 : ℂ) + 0 * (ξ 1 : ℂ)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [f]
      rw [gaussIso_chirpMod_prod]
      rw [← Complex.exp_add]
      congr 1
      rw [negCouplingMatrices_B, negCouplingMatrices_chirpM, negCouplingMatrices_chirpK]
      simp only [quadPhase_def, KernelMatrices.chirpM_def, KernelMatrices.chirpK_def, Ω,
        Matrix.neg_apply, Matrix.zero_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, bilinForm_def, PiLp.zero_apply, zero_mul,
        add_zero, norm_sq_vec2, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
        PiLp.smul_apply, smul_eq_mul, mkVec2_zero_coord, mkVec2_one_coord]
      push_cast; ring
    rw [hint, integral_vec2_cexp_quad_lin (by norm_num) (by norm_num)]
    simp
  rw [hLHS, hRHS]
  have hgauss_ne :
      (((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp ((Complex.I / 2) ^ 2 / (4 * (1 / 2 : ℂ))) *
        (((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp 0)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _))
      (mul_ne_zero ?_ (Complex.exp_ne_zero _)) <;>
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)))
  intro heq
  have hexp : Complex.exp (-2 - Complex.I) = Complex.exp (-2 + Complex.I) :=
    mul_right_cancel₀ hgauss_ne (mul_left_cancel₀ hpref_ne heq)
  have hsub :
      Complex.exp (-2) * Complex.exp (-Complex.I) = Complex.exp (-2) * Complex.exp Complex.I := by
    simpa [sub_eq_add_neg, Complex.exp_add] using hexp
  have hi : Complex.exp (-Complex.I) = Complex.exp Complex.I :=
    mul_left_cancel₀ (Complex.exp_ne_zero _) hsub
  have him : (Complex.exp (-Complex.I)).im = (Complex.exp Complex.I).im :=
    congrArg Complex.im hi
  have h1 : (Complex.exp (-Complex.I)).im = -Real.sin 1 := by
    have hc1 : (-Complex.I : ℂ) = ((-1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hc1, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have h2 : (Complex.exp Complex.I).im = Real.sin 1 := by
    have hc2 : (Complex.I : ℂ) = ((1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hc2, Complex.exp_ofReal_mul_I_im]
  rw [h1, h2] at him
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  linarith

/-! ### 3. Section 3 Property 3a: Time Marginal Prefactor -/

private lemma nsqpwd_classical_gaussIso (x ω : Vec2) :
    nsqpwd classicalKernelMatrices
        (fun y : Vec2 ↦ Complex.exp (-((‖y‖ ^ 2 : ℝ) : ℂ))) x ω =
      (1 / (2 * (Real.pi : ℂ))) *
        Complex.exp (-2 * ((‖x‖ ^ 2 : ℝ) : ℂ) - ((‖ω‖ ^ 2 : ℝ) : ℂ) / 2) := by
  have h0 := nsqpwd_classicalKernelMatrices
    (fun y : Vec2 ↦ Complex.exp (-((‖y‖ ^ 2 : ℝ) : ℂ))) x ω
  have hw :
      classicalWigner2D
          (fun y : Vec2 ↦ Complex.exp (-((‖y‖ ^ 2 : ℝ) : ℂ))) x (-ω) =
        (2 * (Real.pi : ℂ)) *
          Complex.exp (-2 * ((‖x‖ ^ 2 : ℝ) : ℂ) - ((‖ω‖ ^ 2 : ℝ) : ℂ) / 2) := by
    rw [classicalWigner2D_def]
    dsimp only
    have hint :
        (∫ ξ : Vec2,
          Complex.exp (-((‖x + (1 / 2 : ℝ) • ξ‖ ^ 2 : ℝ) : ℂ)) *
            star (Complex.exp (-((‖x - (1 / 2 : ℝ) • ξ‖ ^ 2 : ℝ) : ℂ))) *
            Complex.exp (-Complex.I * (((-ω) 0 * ξ 0 + (-ω) 1 * ξ 1 : ℝ) : ℂ))) =
        Complex.exp (-2 * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
          ∫ ξ : Vec2, Complex.exp (-(1 / 2 : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
            Complex.I * (inner ℝ ω ξ : ℂ)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [star_cexp_neg_ofReal, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [← Complex.ofReal_pow, norm_sq_vec2, PiLp.add_apply, PiLp.sub_apply,
        PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
        RCLike.inner_apply, conj_trivial]
      push_cast; ring
    rw [hint, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Vec2) (by norm_num)]
    have hfin : (Module.finrank ℝ Vec2 : ℂ) / 2 = 1 := by simp
    have hdiv : (Real.pi : ℂ) / (1 / 2 : ℂ) = 2 * (Real.pi : ℂ) := by ring
    rw [hfin, Complex.cpow_one, hdiv, ← mul_assoc, mul_comm (Complex.exp _), mul_assoc,
      ← Complex.exp_add]
    congr 1
    have hi2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    push_cast
    rw [hi2]
    ring
  rw [hw] at h0
  have hpi2 : ((2 * Real.pi : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc
    nsqpwd classicalKernelMatrices
        (fun y : Vec2 ↦ Complex.exp (-((‖y‖ ^ 2 : ℝ) : ℂ))) x ω
      = (((2 * Real.pi : ℂ) ^ 2) *
          nsqpwd classicalKernelMatrices
            (fun y : Vec2 ↦ Complex.exp (-((‖y‖ ^ 2 : ℝ) : ℂ))) x ω) /
          ((2 * Real.pi : ℂ) ^ 2) := by rw [mul_div_cancel_left₀ _ hpi2]
    _ = ((2 * (Real.pi : ℂ)) *
          Complex.exp (-2 * ((‖x‖ ^ 2 : ℝ) : ℂ) - ((‖ω‖ ^ 2 : ℝ) : ℂ) / 2)) /
          ((2 * Real.pi : ℂ) ^ 2) := by rw [h0]
    _ = (1 / (2 * (Real.pi : ℂ))) *
          Complex.exp (-2 * ((‖x‖ ^ 2 : ℝ) : ℂ) - ((‖ω‖ ^ 2 : ℝ) : ℂ) / 2) := by
          field_simp [hpi]

private lemma classicalKernelMatrices_det_eq_one :
    |classicalKernelMatrices.B.det| = 1 := by
  let Ω := classicalKernelMatrices
  let Φ : Vec2 → ℂ := fun ξ ↦
    chirpC Ω.chirpM ((1 / 2 : ℝ) • ξ) * star (chirpC Ω.chirpK (-(1 / 2 : ℝ) • ξ))
  let G : Vec2 → ℂ := fun ξ ↦ Complex.exp (-(1 / 2 : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * Φ ξ
  have hG_norm (ξ : Vec2) : ‖G ξ‖ = Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ 2) := by
    have hnormΦ : ‖Φ ξ‖ = 1 := by simp [Φ]
    have hcast : -(1 / 2 : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = (((-(1 / 2 : ℝ) * ‖ξ‖ ^ 2 : ℝ)) : ℂ) := by
      push_cast; ring
    rw [norm_mul, hnormΦ, mul_one, hcast, Complex.norm_exp_ofReal]
  have hG_cont : Continuous G := by
    have h1 : Continuous (fun ξ : Vec2 ↦ Complex.exp (-(1 / 2 : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) := by
      fun_prop
    have h2 : Continuous Φ :=
      ((continuous_chirpC Ω.chirpM).comp (by fun_prop)).mul
        ((continuous_chirpC Ω.chirpK).comp (by fun_prop)).star
    exact h1.mul h2
  have hG_int : Integrable G volume := by
    have hb : Integrable
        (fun ξ : Vec2 ↦ Complex.exp (-(1 / 2 : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
          (0 : ℂ) * (inner ℝ (0 : Vec2) ξ : ℂ))) volume :=
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Vec2) (by norm_num) 0 0
    refine Integrable.mono' hb.norm hG_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [hG_norm]
    have hcast :
        -(1 / 2 : ℂ) * (‖ξ‖ : ℂ) ^ 2 + (0 : ℂ) * (inner ℝ (0 : Vec2) ξ : ℂ) =
          (((-(1 / 2 : ℝ) * ‖ξ‖ ^ 2 : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_exp_ofReal]
  have hG_sq_norm (ξ : Vec2) : ‖G ξ‖ ^ 2 = Real.exp (-1 * ‖ξ‖ ^ 2) := by
    rw [hG_norm, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hG_l2 : MemLp G 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hG_cont.aestronglyMeasurable]
    simp_rw [hG_sq_norm]
    have hb : Integrable
        (fun ξ : Vec2 ↦ Complex.exp (-(1 : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
          (0 : ℂ) * (inner ℝ (0 : Vec2) ξ : ℂ))) volume :=
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Vec2) (by norm_num) 0 0
    refine hb.norm.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    have hcast :
        -(1 : ℂ) * (‖ξ‖ : ℂ) ^ 2 + (0 : ℂ) * (inner ℝ (0 : Vec2) ξ : ℂ) =
          (((-1 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_exp_ofReal]
  have hfourier_eq (w : Vec2) :
      ((|Ω.B.det| : ℝ) : ℂ) * 𝓕 G w =
        (2 * Real.pi : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ)) := by
    let fw : Vec2 → ℂ := fun y ↦
      Complex.exp (-((‖y‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * (((-2 * Real.pi : ℝ) * (w 0 * y 0 + w 1 * y 1) : ℝ) : ℂ))
    have hcl := nsqpwd_classicalKernelMatrices fw 0 0
    rw [neg_zero] at hcl
    have hL :
        ((2 * Real.pi : ℂ) ^ 2) * nsqpwd Ω fw 0 0 = ((|Ω.B.det| : ℝ) : ℂ) * 𝓕 G w := by
      rw [nsqpwd_def, chirpC_zero_vec, mul_one, Real.fourier_eq']
      have hpi2 : ((2 * Real.pi : ℂ) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      rw [← mul_assoc, mul_div_cancel₀ _ hpi2]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm (Complex.exp _)]
      simp only [fw, G, Φ, chirpModM_apply, chirpModK_apply, bilinForm_def, PiLp.zero_apply,
        zero_mul, add_zero, zero_add, zero_sub, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        mul_one, RCLike.star_def, ← Complex.exp_conj, map_add, map_neg, map_mul, Complex.conj_I,
        Complex.conj_ofReal, neg_smul]
      set cM := chirpC Ω.chirpM ((1 / 2 : ℝ) • ξ)
      set cK := (starRingEnd ℂ) (chirpC Ω.chirpK (-((1 / 2 : ℝ) • ξ)))
      have hgroup :
          Complex.exp (-((‖(1 / 2 : ℝ) • ξ‖ ^ 2 : ℝ) : ℂ) +
              Complex.I * (((-2 * Real.pi : ℝ) * (w 0 * ((1 / 2 : ℝ) • ξ) 0 +
                w 1 * ((1 / 2 : ℝ) • ξ) 1) : ℝ) : ℂ)) * cM *
              (Complex.exp (-((‖-((1 / 2 : ℝ) • ξ)‖ ^ 2 : ℝ) : ℂ) +
                -Complex.I * (((-2 * Real.pi : ℝ) * (w 0 * (-((1 / 2 : ℝ) • ξ)) 0 +
                  w 1 * (-((1 / 2 : ℝ) • ξ)) 1) : ℝ) : ℂ)) * cK) =
            (cM * cK) *
              (Complex.exp (-((‖(1 / 2 : ℝ) • ξ‖ ^ 2 : ℝ) : ℂ) +
                Complex.I * (((-2 * Real.pi : ℝ) * (w 0 * ((1 / 2 : ℝ) • ξ) 0 +
                  w 1 * ((1 / 2 : ℝ) • ξ) 1) : ℝ) : ℂ)) *
              Complex.exp (-((‖-((1 / 2 : ℝ) • ξ)‖ ^ 2 : ℝ) : ℂ) +
                -Complex.I * (((-2 * Real.pi : ℝ) * (w 0 * (-((1 / 2 : ℝ) • ξ)) 0 +
                  w 1 * (-((1 / 2 : ℝ) • ξ)) 1) : ℝ) : ℂ))) := by ring
      have hgroupR :
          Complex.exp (-(1 / 2 : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * (cM * cK) *
              Complex.exp (((-2 * Real.pi * inner ℝ ξ w : ℝ) : ℂ) * Complex.I) =
            (cM * cK) *
              (Complex.exp (-(1 / 2 : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
              Complex.exp (((-2 * Real.pi * inner ℝ ξ w : ℝ) : ℂ) * Complex.I)) := by ring
      rw [hgroup, hgroupR]
      congr 1
      simp only [← Complex.exp_add]
      congr 1
      simp only [norm_sq_vec2, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      push_cast; ring
    have hR :
        classicalWigner2D fw 0 0 =
          (2 * Real.pi : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ)) := by
      rw [classicalWigner2D_def]
      have hint :
          (∫ ξ : Vec2, fw (0 + (1 / 2 : ℝ) • ξ) * star (fw (0 - (1 / 2 : ℝ) • ξ)) *
            Complex.exp (-Complex.I * (((0 : Vec2) 0 * ξ 0 + (0 : Vec2) 1 * ξ 1 : ℝ) : ℂ))) =
          ∫ ξ : Vec2, Complex.exp (-(1 / 2 : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
            ((-2 * Real.pi : ℂ) * Complex.I) * (inner ℝ w ξ : ℂ)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        simp only [fw, zero_add, zero_sub, PiLp.zero_apply, zero_mul, add_zero,
          Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, RCLike.star_def,
          ← Complex.exp_conj, map_add, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
          ← Complex.exp_add, ← Complex.ofReal_pow, norm_sq_vec2, PiLp.neg_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
        congr 1; push_cast; ring
      rw [hint, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Vec2) (by norm_num)]
      have hfin : (Module.finrank ℝ Vec2 : ℂ) / 2 = 1 := by simp
      rw [hfin, Complex.cpow_one]
      have hdiv : (Real.pi : ℂ) / (1 / 2 : ℂ) = 2 * (Real.pi : ℂ) := by ring
      rw [hdiv]
      congr 1
      have hi2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      calc
        Complex.exp (((-2 * Real.pi : ℂ) * Complex.I) ^ 2 * (‖w‖ : ℂ) ^ 2 / (4 * (1 / 2 : ℂ)))
          = Complex.exp (4 * (Real.pi : ℂ) ^ 2 * (Complex.I : ℂ) ^ 2 *
              ((‖w‖ ^ 2 : ℝ) : ℂ) / 2) := by
              congr 1; rw [Complex.ofReal_pow]; ring
        _ = Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ)) := by
              rw [hi2]; congr 1; ring
    rw [← hL, hcl, hR]
  have hplanch : ∫ w : Vec2, ‖𝓕 G w‖ ^ 2 = Real.pi := by
    have hlp := MeasureTheory.Lp.norm_fourier_eq (hG_l2.toLp G)
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hlp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      RCLike.re_to_complex, RCLike.re_to_complex,
      MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at hsq
    have hL :
        (∫ w : Vec2, inner ℂ ((𝓕 (hG_l2.toLp G) : Lp ℂ 2 volume) w)
          ((𝓕 (hG_l2.toLp G) : Lp ℂ 2 volume) w)).re =
        ∫ w : Vec2, ‖𝓕 G w‖ ^ 2 := by
      change Complex.reCLM (∫ w : Vec2, inner ℂ ((𝓕 (hG_l2.toLp G) : Lp ℂ 2 volume) w)
          ((𝓕 (hG_l2.toLp G) : Lp ℂ 2 volume) w)) = _
      rw [← Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [hG_int.coeFn_fourier_toLp hG_l2] with w hw
      change (inner ℂ ((𝓕 (hG_l2.toLp G) : Lp ℂ 2 volume) w)
          ((𝓕 (hG_l2.toLp G) : Lp ℂ 2 volume) w)).re = ‖𝓕 G w‖ ^ 2
      rw [hw, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
    have hR :
        (∫ ξ : Vec2, inner ℂ ((hG_l2.toLp G) ξ) ((hG_l2.toLp G) ξ)).re =
        ∫ ξ : Vec2, ‖G ξ‖ ^ 2 := by
      change Complex.reCLM (∫ ξ : Vec2, inner ℂ ((hG_l2.toLp G) ξ) ((hG_l2.toLp G) ξ)) = _
      rw [← Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [hG_l2.coeFn_toLp] with ξ hξ
      change (inner ℂ ((hG_l2.toLp G) ξ) ((hG_l2.toLp G) ξ)).re = ‖G ξ‖ ^ 2
      rw [hξ, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
    rw [hL, hR] at hsq
    simp_rw [hG_sq_norm] at hsq
    rw [integral_vec2_rexp_neg_mul_norm_sq zero_lt_one, div_one] at hsq
    exact hsq
  have hRHS_int :
      ∫ w : Vec2, ‖((|Ω.B.det| : ℝ) : ℂ) * 𝓕 G w‖ ^ 2 = Real.pi := by
    have hpt : (fun w : Vec2 ↦ ‖((|Ω.B.det| : ℝ) : ℂ) * 𝓕 G w‖ ^ 2) =
        fun w : Vec2 ↦ (2 * Real.pi) ^ 2 * Real.exp (-(4 * Real.pi ^ 2) * ‖w‖ ^ 2) := by
      ext w
      rw [hfourier_eq w, norm_mul, mul_pow]
      have h1 : ‖(2 * Real.pi : ℂ)‖ ^ 2 = (2 * Real.pi) ^ 2 := by
        simp [abs_of_pos Real.pi_pos]
      have hcast :
          -2 * (Real.pi : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) =
            (((-(2 * Real.pi ^ 2) * ‖w‖ ^ 2 : ℝ)) : ℂ) := by
        push_cast; ring
      rw [h1, hcast, Complex.norm_exp_ofReal, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hpt, integral_const_mul, integral_vec2_rexp_neg_mul_norm_sq (by positivity)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    norm_num
  have hdet_sq : |Ω.B.det| ^ 2 * Real.pi = Real.pi := by
    have h1 :
        (∫ w : Vec2, ‖((|Ω.B.det| : ℝ) : ℂ) * 𝓕 G w‖ ^ 2) =
          |Ω.B.det| ^ 2 * ∫ w : Vec2, ‖𝓕 G w‖ ^ 2 := by
      simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs, mul_pow,
        integral_const_mul]
    rw [h1, hplanch] at hRHS_int
    exact hRHS_int
  have hdet_sq1 : |Ω.B.det| ^ 2 = 1 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc
      |Ω.B.det| ^ 2 = (|Ω.B.det| ^ 2 * Real.pi) / Real.pi := by
          rw [mul_div_cancel_right₀ _ hpi]
      _ = Real.pi / Real.pi := by rw [hdet_sq]
      _ = 1 := div_self hpi
  nlinarith [abs_nonneg Ω.B.det]

/-- Counterexample to Section 3 Property 3a: for `classicalKernelMatrices` and
$f(\mathbf{x}) = \exp(-\|\mathbf{x}\|^2)$ at $\boldsymbol{\omega} = 0$, the time marginal is
$1 / 4$, whereas $\mathcal{Q}_\Omega[f](0)\,\mathcal{Q}_\Omega^{-1}[\overline{f}](0) =
-i / (8\pi)$ due to the duplicate prefactor $\overline{\Lambda(B, 2)}$ in
$\mathcal{Q}_\Omega^{-1}$. -/
theorem erratum_time_marginal_counterexample :
    let f : Vec2 → ℂ := fun x ↦ Complex.exp (-((‖x‖ ^ 2 : ℝ) : ℂ))
    (∫ x : Vec2, nsqpwd classicalKernelMatrices f x 0) ≠
      nsqpft classicalKernelMatrices f 0 *
        invNsqpft classicalKernelMatrices (fun y ↦ star (f y)) 0 := by
  intro f
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hLHS : (∫ x : Vec2, nsqpwd classicalKernelMatrices f x 0) = (1 / 4 : ℂ) := by
    have hfun : (fun x : Vec2 ↦ nsqpwd classicalKernelMatrices f x 0) =
        fun x : Vec2 ↦ (1 / (2 * (Real.pi : ℂ))) * Complex.exp (-2 * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
      ext x
      have h := nsqpwd_classical_gaussIso x 0
      simpa [f] using h
    rw [hfun, integral_const_mul, integral_vec2_cexp_neg_mul_norm_sq (by norm_num)]
    have h4 : (4 : ℂ) = 2 * 2 := by norm_num
    rw [h4]
    field_simp [hpi]
  rw [hLHS]
  intro heq
  have hnorm_eq := congrArg norm heq
  have hL_norm : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have hdet1 : |classicalKernelMatrices.B.det| = 1 := classicalKernelMatrices_det_eq_one
  have hsqrt_norm : ‖sqrtDetC classicalKernelMatrices.B‖ = 1 := by
    have hsq : sqrtDetC classicalKernelMatrices.B * star (sqrtDetC classicalKernelMatrices.B) =
        ((|classicalKernelMatrices.B.det| : ℝ) : ℂ) := normSq_sqrtDetC _
    have hn2 : ‖sqrtDetC classicalKernelMatrices.B‖ ^ 2 = 1 := by
      have h1 : ((‖sqrtDetC classicalKernelMatrices.B‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', ← RCLike.star_def, hsq, hdet1,
          Complex.ofReal_one]
      exact Complex.ofReal_injective h1
    rw [← Real.sqrt_sq (norm_nonneg _), hn2, Real.sqrt_one]
  have hker_norm (x y : Vec2) :
      ‖nsqpftKernel classicalKernelMatrices x y‖ = 1 / (2 * Real.pi) := by
    simp only [nsqpftKernel_def, norm_mul, norm_div, Complex.norm_I,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, hsqrt_norm]
  have hf_norm_int : (∫ x : Vec2, ‖f x‖) = Real.pi := by
    have hpt : (fun x : Vec2 ↦ ‖f x‖) = fun x : Vec2 ↦ Real.exp (-1 * ‖x‖ ^ 2) := by
      ext x
      have hcast : -((‖x‖ ^ 2 : ℝ) : ℂ) = (((-1 * ‖x‖ ^ 2 : ℝ)) : ℂ) := by push_cast; ring
      simp only [f, hcast, Complex.norm_exp_ofReal]
    rw [hpt, integral_vec2_rexp_neg_mul_norm_sq zero_lt_one, div_one]
  have h1 : ‖nsqpft classicalKernelMatrices f 0‖ ≤ 1 / 2 := by
    rw [nsqpft_def]
    calc
      ‖∫ x : Vec2, f x * nsqpftKernel classicalKernelMatrices x 0‖
        ≤ ∫ x : Vec2, ‖f x * nsqpftKernel classicalKernelMatrices x 0‖ :=
          norm_integral_le_integral_norm _
      _ = (1 / (2 * Real.pi)) * ∫ x : Vec2, ‖f x‖ := by
          simp_rw [norm_mul, hker_norm, mul_comm _ (1 / (2 * Real.pi))]
          rw [integral_const_mul]
      _ = 1 / 2 := by rw [hf_norm_int]; field_simp [Real.pi_ne_zero]
  have h2 : ‖invNsqpft classicalKernelMatrices (fun y ↦ star (f y)) 0‖ ≤ 1 / (4 * Real.pi) := by
    rw [invNsqpft_def, invNsqpftRaw_def, norm_mul]
    have hpref : ‖-Complex.I * star (sqrtDetC classicalKernelMatrices.B) / (2 * Real.pi : ℂ)‖ =
        1 / (2 * Real.pi) := by
      simp only [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_star, hsqrt_norm,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hint :
        ‖∫ ω : Vec2, star (f ω) * star (nsqpftKernel classicalKernelMatrices ω 0)‖ ≤ 1 / 2 := by
      calc
        ‖∫ ω : Vec2, star (f ω) * star (nsqpftKernel classicalKernelMatrices ω 0)‖
          ≤ ∫ ω : Vec2, ‖star (f ω) * star (nsqpftKernel classicalKernelMatrices ω 0)‖ :=
            norm_integral_le_integral_norm _
        _ = (1 / (2 * Real.pi)) * ∫ ω : Vec2, ‖f ω‖ := by
            simp_rw [norm_mul, norm_star, hker_norm, mul_comm _ (1 / (2 * Real.pi))]
            rw [integral_const_mul]
        _ = 1 / 2 := by rw [hf_norm_int]; field_simp [Real.pi_ne_zero]
    rw [hpref]
    calc
      (1 / (2 * Real.pi)) *
          ‖∫ ω : Vec2, star (f ω) * star (nsqpftKernel classicalKernelMatrices ω 0)‖
        ≤ (1 / (2 * Real.pi)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = 1 / (4 * Real.pi) := by ring
  rw [hL_norm, norm_mul] at hnorm_eq
  have hbound : ‖nsqpft classicalKernelMatrices f 0‖ *
      ‖invNsqpft classicalKernelMatrices (fun y ↦ star (f y)) 0‖ ≤
      (1 / 2) * (1 / (4 * Real.pi)) :=
    mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  have hpi_gt : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hlt : (1 / 2 : ℝ) * (1 / (4 * Real.pi)) < 1 / 4 := by
    rw [show (1 / 2 : ℝ) * (1 / (4 * Real.pi)) = 1 / (8 * Real.pi) by ring]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-! ### 4. Section 3 Property 3b: Frequency Marginal Chirp Dependence -/

/-- Counterexample to Section 3 Property 3b: when $\mathbf{k} \neq \mathbf{m}$
(here $A = \mathrm{diag}(1, 0), B = I, C = D = E = 0$), factoring
$\mathcal{C}_{\mathbf{m}-\mathbf{k}}(B^{-1}\boldsymbol{\omega})$ outside the
$\boldsymbol{\omega}$-integral leaves a non-constant function of $\boldsymbol{\omega}$ whose
values at $\boldsymbol{\omega} = 0$ and $\boldsymbol{\omega} = (\sqrt{\pi}, 0)^T$ have opposite
signs, so the unguarded formula cannot equal $|f(\mathbf{x})|^2$ for all $\boldsymbol{\omega}$. -/
theorem erratum_freq_marginal_counterexample :
    let Ω : KernelMatrices :=
      { A := Matrix.of ![![1, 0], ![0, 0]], B := 1, C := 0, D := 0, E := 0,
        B_symm := Matrix.isSymm_one, B_det_ne_zero := by simp }
    let f : Vec2 → ℂ := fun x ↦ Complex.exp (-((‖x‖ ^ 2 : ℝ) : ℂ))
    ¬ ∀ ω : Vec2,
      ((‖f 0‖ ^ 2 : ℝ) : ℂ) =
        (chirpC (Ω.chirpK - Ω.chirpM) 0 *
            chirpC (Ω.chirpM - Ω.chirpK)
              (mkVec2 (Ω.B⁻¹ 0 0 * ω 0 + Ω.B⁻¹ 0 1 * ω 1)
                (Ω.B⁻¹ 1 0 * ω 0 + Ω.B⁻¹ 1 1 * ω 1)) /
            ((|Ω.B.det| : ℝ) : ℂ)) *
          ∫ ω' : Vec2, nsqpwd Ω f 0
            (mkVec2 (Ω.B⁻¹ 0 0 * ω' 0 + Ω.B⁻¹ 0 1 * ω' 1)
              (Ω.B⁻¹ 1 0 * ω' 0 + Ω.B⁻¹ 1 1 * ω' 1)) := by
  intro Ω f hall
  have hBinv : Ω.B⁻¹ = 1 := inv_one
  have hinv_id : ∀ v : Vec2,
      mkVec2 (Ω.B⁻¹ 0 0 * v 0 + Ω.B⁻¹ 0 1 * v 1)
        (Ω.B⁻¹ 1 0 * v 0 + Ω.B⁻¹ 1 1 * v 1) = v := by
    intro v
    apply vec2_ext <;> simp [hBinv]
  have hdet : ((|Ω.B.det| : ℝ) : ℂ) = 1 := by simp [Ω]
  let I₀ : ℂ := ∫ ω' : Vec2, nsqpwd Ω f 0
    (mkVec2 (Ω.B⁻¹ 0 0 * ω' 0 + Ω.B⁻¹ 0 1 * ω' 1)
      (Ω.B⁻¹ 1 0 * ω' 0 + Ω.B⁻¹ 1 1 * ω' 1))
  have hI₀ :
      I₀ =
        (1 / ((2 * Real.pi : ℂ) ^ 2)) *
          (((Real.pi : ℂ) / (1 / 2 + Complex.I / 4)) ^ (1 / 2 : ℂ) *
            ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) *
          (((Real.pi : ℂ) / (2 / 5 - 6 / 5 * Complex.I)) ^ (1 / 2 : ℂ) *
            ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) := by
    dsimp only [I₀]
    have hinner (ω' : Vec2) :
        nsqpwd Ω f 0
            (mkVec2 (Ω.B⁻¹ 0 0 * ω' 0 + Ω.B⁻¹ 0 1 * ω' 1)
              (Ω.B⁻¹ 1 0 * ω' 0 + Ω.B⁻¹ 1 1 * ω' 1)) =
          (1 / ((2 * Real.pi : ℂ) ^ 2)) *
            (((Real.pi : ℂ) / (1 / 2 + Complex.I / 4)) ^ (1 / 2 : ℂ) *
              ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) *
            Complex.exp (-(2 / 5 - 6 / 5 * Complex.I) * (ω' 0 : ℂ) ^ 2 -
              (1 / 2 : ℂ) * (ω' 1 : ℂ) ^ 2 + 0 * (ω' 0 : ℂ) + 0 * (ω' 1 : ℂ)) := by
      rw [hinv_id, nsqpwd_def, hdet]
      have hch : chirpC (Ω.chirpK - Ω.chirpM) ω' = Complex.exp (Complex.I * (ω' 0 : ℂ) ^ 2) := by
        simp [chirpC_apply, quadPhase_def, KernelMatrices.chirpK_def, KernelMatrices.chirpM_def, Ω]
      have hξ :
          (∫ ξ : Vec2, chirpModM Ω f (0 + (1 / 2 : ℝ) • ξ) *
            star (chirpModK Ω f (0 - (1 / 2 : ℝ) • ξ)) *
            Complex.exp (Complex.I * (bilinForm Ω.B ω' ξ : ℂ))) =
          ((Real.pi : ℂ) / (1 / 2 + Complex.I / 4)) ^ (1 / 2 : ℂ) *
            ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (((Complex.I * (ω' 0 : ℂ)) ^ 2 / (4 * (1 / 2 + Complex.I / 4))) +
              ((Complex.I * (ω' 1 : ℂ)) ^ 2 / (4 * (1 / 2 : ℂ)))) := by
        have hrew :
            (∫ ξ : Vec2, chirpModM Ω f (0 + (1 / 2 : ℝ) • ξ) *
              star (chirpModK Ω f (0 - (1 / 2 : ℝ) • ξ)) *
              Complex.exp (Complex.I * (bilinForm Ω.B ω' ξ : ℂ))) =
            ∫ ξ : Vec2, Complex.exp (-(1 / 2 + Complex.I / 4) * (ξ 0 : ℂ) ^ 2 -
              (1 / 2 : ℂ) * (ξ 1 : ℂ) ^ 2 +
              (Complex.I * (ω' 0 : ℂ)) * (ξ 0 : ℂ) + (Complex.I * (ω' 1 : ℂ)) * (ξ 1 : ℂ)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
          dsimp only [f]
          rw [gaussIso_chirpMod_prod]
          congr 1
          simp only [quadPhase_def, KernelMatrices.chirpM_def, KernelMatrices.chirpK_def, Ω,
            Matrix.zero_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, bilinForm_def, zero_add, zero_sub, PiLp.neg_apply,
            PiLp.smul_apply, smul_eq_mul, norm_sq_vec2]
          push_cast; ring
        rw [hrew, integral_vec2_cexp_quad_lin (by norm_num) (by norm_num)]
        have hexp :
            Complex.exp ((Complex.I * (ω' 0 : ℂ)) ^ 2 / (4 * (1 / 2 + Complex.I / 4))) *
              Complex.exp ((Complex.I * (ω' 1 : ℂ)) ^ 2 / (4 * (1 / 2 : ℂ))) =
            Complex.exp (((Complex.I * (ω' 0 : ℂ)) ^ 2 / (4 * (1 / 2 + Complex.I / 4))) +
              ((Complex.I * (ω' 1 : ℂ)) ^ 2 / (4 * (1 / 2 : ℂ)))) := by
          rw [← Complex.exp_add]
        calc
          ((Real.pi : ℂ) / (1 / 2 + Complex.I / 4)) ^ (1 / 2 : ℂ) *
              Complex.exp ((Complex.I * (ω' 0 : ℂ)) ^ 2 / (4 * (1 / 2 + Complex.I / 4))) *
              (((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
                Complex.exp ((Complex.I * (ω' 1 : ℂ)) ^ 2 / (4 * (1 / 2 : ℂ))))
            = ((Real.pi : ℂ) / (1 / 2 + Complex.I / 4)) ^ (1 / 2 : ℂ) *
                ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
                (Complex.exp ((Complex.I * (ω' 0 : ℂ)) ^ 2 / (4 * (1 / 2 + Complex.I / 4))) *
                  Complex.exp ((Complex.I * (ω' 1 : ℂ)) ^ 2 / (4 * (1 / 2 : ℂ)))) := by ring
          _ = ((Real.pi : ℂ) / (1 / 2 + Complex.I / 4)) ^ (1 / 2 : ℂ) *
                ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
                Complex.exp (((Complex.I * (ω' 0 : ℂ)) ^ 2 / (4 * (1 / 2 + Complex.I / 4))) +
                  ((Complex.I * (ω' 1 : ℂ)) ^ 2 / (4 * (1 / 2 : ℂ)))) := by rw [hexp]
      rw [hch, hξ]
      have hquad :
          Complex.exp (Complex.I * (ω' 0 : ℂ) ^ 2) *
            Complex.exp (((Complex.I * (ω' 0 : ℂ)) ^ 2 / (4 * (1 / 2 + Complex.I / 4))) +
              ((Complex.I * (ω' 1 : ℂ)) ^ 2 / (4 * (1 / 2 : ℂ)))) =
          Complex.exp (-(2 / 5 - 6 / 5 * Complex.I) * (ω' 0 : ℂ) ^ 2 -
            (1 / 2 : ℂ) * (ω' 1 : ℂ) ^ 2 + 0 * (ω' 0 : ℂ) + 0 * (ω' 1 : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        have h2i : (2 + Complex.I) ≠ 0 := by
          intro h; have := congrArg Complex.re h; norm_num at this
        have h4 : 4 * (1 / 2 + Complex.I / 4) = 2 + Complex.I := by ring
        have hi0 : (Complex.I * (ω' 0 : ℂ)) ^ 2 = -((ω' 0 : ℂ) ^ 2) := by
          calc
            (Complex.I * (ω' 0 : ℂ)) ^ 2 = (Complex.I ^ 2) * (ω' 0 : ℂ) ^ 2 := by ring
            _ = -((ω' 0 : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
        have hi1 : (Complex.I * (ω' 1 : ℂ)) ^ 2 = -((ω' 1 : ℂ) ^ 2) := by
          calc
            (Complex.I * (ω' 1 : ℂ)) ^ 2 = (Complex.I ^ 2) * (ω' 1 : ℂ) ^ 2 := by ring
            _ = -((ω' 1 : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
        rw [h4, hi0, hi1]
        field_simp [h2i]
        ring_nf
        rw [Complex.I_sq]
        ring
      calc
        (1 * Complex.exp (Complex.I * (ω' 0 : ℂ) ^ 2) / ((2 * Real.pi : ℂ) ^ 2)) *
            (((Real.pi : ℂ) / (1 / 2 + Complex.I / 4)) ^ (1 / 2 : ℂ) *
              ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
              Complex.exp (((Complex.I * (ω' 0 : ℂ)) ^ 2 / (4 * (1 / 2 + Complex.I / 4))) +
                ((Complex.I * (ω' 1 : ℂ)) ^ 2 / (4 * (1 / 2 : ℂ)))))
          = (1 / ((2 * Real.pi : ℂ) ^ 2)) *
              (((Real.pi : ℂ) / (1 / 2 + Complex.I / 4)) ^ (1 / 2 : ℂ) *
                ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) *
              (Complex.exp (Complex.I * (ω' 0 : ℂ) ^ 2) *
                Complex.exp (((Complex.I * (ω' 0 : ℂ)) ^ 2 / (4 * (1 / 2 + Complex.I / 4))) +
                  ((Complex.I * (ω' 1 : ℂ)) ^ 2 / (4 * (1 / 2 : ℂ))))) := by ring
        _ = (1 / ((2 * Real.pi : ℂ) ^ 2)) *
              (((Real.pi : ℂ) / (1 / 2 + Complex.I / 4)) ^ (1 / 2 : ℂ) *
                ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) *
              Complex.exp (-(2 / 5 - 6 / 5 * Complex.I) * (ω' 0 : ℂ) ^ 2 -
                (1 / 2 : ℂ) * (ω' 1 : ℂ) ^ 2 + 0 * (ω' 0 : ℂ) + 0 * (ω' 1 : ℂ)) := by rw [hquad]
    simp_rw [hinner]
    rw [integral_const_mul, integral_vec2_cexp_quad_lin (by norm_num) (by norm_num)]
    simp
  have hI₀_ne : I₀ ≠ 0 := by
    rw [hI₀]
    refine mul_ne_zero (mul_ne_zero ?_ (mul_ne_zero ?_ ?_)) (mul_ne_zero ?_ ?_)
    · exact div_ne_zero one_ne_zero (pow_ne_zero 2 (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    · refine Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ?_))
      intro h; have := congrArg Complex.re h; norm_num at this
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)))
    · refine Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ?_))
      intro h; have := congrArg Complex.re h; norm_num at this
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)))
  have heq :
      (chirpC (Ω.chirpK - Ω.chirpM) 0 *
          chirpC (Ω.chirpM - Ω.chirpK)
            (mkVec2 (Ω.B⁻¹ 0 0 * (0 : Vec2) 0 + Ω.B⁻¹ 0 1 * (0 : Vec2) 1)
              (Ω.B⁻¹ 1 0 * (0 : Vec2) 0 + Ω.B⁻¹ 1 1 * (0 : Vec2) 1)) /
          ((|Ω.B.det| : ℝ) : ℂ)) * I₀ =
        (chirpC (Ω.chirpK - Ω.chirpM) 0 *
          chirpC (Ω.chirpM - Ω.chirpK)
            (mkVec2 (Ω.B⁻¹ 0 0 * (mkVec2 (Real.sqrt Real.pi) 0) 0 +
                Ω.B⁻¹ 0 1 * (mkVec2 (Real.sqrt Real.pi) 0) 1)
              (Ω.B⁻¹ 1 0 * (mkVec2 (Real.sqrt Real.pi) 0) 0 +
                Ω.B⁻¹ 1 1 * (mkVec2 (Real.sqrt Real.pi) 0) 1)) /
          ((|Ω.B.det| : ℝ) : ℂ)) * I₀ :=
    (hall 0).symm.trans (hall (mkVec2 (Real.sqrt Real.pi) 0))
  rw [hinv_id 0, hinv_id (mkVec2 (Real.sqrt Real.pi) 0), hdet, chirpC_zero_vec, chirpC_zero_vec,
    one_mul, one_mul, div_one, div_one] at heq
  have hch1 :
      chirpC (Ω.chirpM - Ω.chirpK) (mkVec2 (Real.sqrt Real.pi) 0) = -1 := by
    have hsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_nonneg
    have hqp : quadPhase (Ω.chirpM - Ω.chirpK) (mkVec2 (Real.sqrt Real.pi) 0) = -Real.pi := by
      rw [quadPhase_sub_param]
      simp [quadPhase_def, KernelMatrices.chirpM_def, KernelMatrices.chirpK_def, Ω, hsq]
    rw [chirpC_apply, hqp]
    have hpi_i : Complex.I * (((-Real.pi : ℝ) : ℂ)) = -((Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hpi_i, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hch1] at heq
  have h1_eq_neg1 : (1 : ℂ) = -1 := mul_right_cancel₀ hI₀_ne heq
  norm_num at h1_eq_neg1

/-! ### 5. Section 3 Property 7: Missing 2D STFT Jacobian Factor $4$ -/

/-- Counterexample to Section 3 Property 7: omitting the 2D change-of-variables
Jacobian factor $2^2 = 4$ makes the STFT representation fail by a factor of $4$ on
$f(\mathbf{x}) = \exp(-\|\mathbf{x}\|^2)$ at $\mathbf{x} = \boldsymbol{\omega} = 0$. -/
theorem erratum_stft_jacobian_counterexample :
    let f : Vec2 → ℂ := fun x ↦ Complex.exp (-((‖x‖ ^ 2 : ℝ) : ℂ))
    nsqpwd classicalKernelMatrices f ((1 / 2 : ℝ) • 0)
        (invNegCouplingVec classicalKernelMatrices 0) ≠
      (stftPrefactor classicalKernelMatrices 0 0 / 4) *
        stft2D f (stftWindow classicalKernelMatrices f 0 0) 0 0 := by
  intro f
  have hstft := nsqpwd_eq_stft2D classicalKernelMatrices f 0 0
  have hne :
      nsqpwd classicalKernelMatrices f ((1 / 2 : ℝ) • 0)
          (invNegCouplingVec classicalKernelMatrices 0) ≠ 0 := by
    rw [smul_zero]
    have hval := nsqpwd_classical_gaussIso 0 (invNegCouplingVec classicalKernelMatrices 0)
    change nsqpwd classicalKernelMatrices f 0 (invNegCouplingVec classicalKernelMatrices 0) = _
      at hval
    rw [hval]
    exact mul_ne_zero
      (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (Complex.exp_ne_zero _)
  rw [hstft] at hne ⊢
  intro heq
  apply hne
  linear_combination (4 / 3 : ℂ) * heq

/-! ### 6. Section 3 Property 8: Dilation with Nonzero Quadratic Chirp -/

private lemma nsqpwd_diagC_gaussIso (u : Vec2) :
    let Ω : KernelMatrices :=
      { A := 0, B := 1, C := Matrix.of ![![1, 0], ![0, 0]], D := 0, E := 0,
        B_symm := Matrix.isSymm_one, B_det_ne_zero := by simp }
    let f : Vec2 → ℂ := fun x ↦ Complex.exp (-((‖x‖ ^ 2 : ℝ) : ℂ))
    nsqpwd Ω f u 0 =
      (1 / ((2 * Real.pi : ℂ) ^ 2)) *
        (((Real.pi : ℂ) / (1 / 2 - Complex.I / 4)) ^ (1 / 2 : ℂ) *
          ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) *
        Complex.exp (-((12 / 5 - 4 / 5 * Complex.I) * (u 0 : ℂ) ^ 2 +
          2 * (u 1 : ℂ) ^ 2)) := by
  intro Ω f
  have hdet : ((|Ω.B.det| : ℝ) : ℂ) = 1 := by simp [Ω]
  rw [nsqpwd_def, hdet, chirpC_zero_vec, mul_one]
  have hpt :
      (fun ξ : Vec2 ↦ chirpModM Ω f (u + (1 / 2 : ℝ) • ξ) *
        star (chirpModK Ω f (u - (1 / 2 : ℝ) • ξ)) *
        Complex.exp (Complex.I * (bilinForm Ω.B 0 ξ : ℂ))) =
      fun ξ : Vec2 ↦
        Complex.exp (-2 * ((‖u‖ ^ 2 : ℝ) : ℂ) + Complex.I * (u 0 : ℂ) ^ 2) *
          Complex.exp (-(1 / 2 - Complex.I / 4) * (ξ 0 : ℂ) ^ 2 -
            (1 / 2 : ℂ) * (ξ 1 : ℂ) ^ 2 + (Complex.I * (u 0 : ℂ)) * (ξ 0 : ℂ) +
            0 * (ξ 1 : ℂ)) := by
    ext ξ
    dsimp only [f]
    rw [gaussIso_chirpMod_prod, ← Complex.exp_add]
    congr 1
    simp only [quadPhase_def, KernelMatrices.chirpM_def, KernelMatrices.chirpK_def, Ω,
      Matrix.zero_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, bilinForm_def, PiLp.zero_apply, zero_mul, add_zero, norm_sq_vec2,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast; ring
  rw [hpt, integral_const_mul, integral_vec2_cexp_quad_lin (by norm_num) (by norm_num)]
  simp only [zero_pow two_ne_zero, zero_div, Complex.exp_zero, mul_one]
  have hexp :
      Complex.exp (-2 * ((‖u‖ ^ 2 : ℝ) : ℂ) + Complex.I * (u 0 : ℂ) ^ 2) *
        Complex.exp ((Complex.I * (u 0 : ℂ)) ^ 2 / (4 * (1 / 2 - Complex.I / 4))) =
      Complex.exp (-((12 / 5 - 4 / 5 * Complex.I) * (u 0 : ℂ) ^ 2 + 2 * (u 1 : ℂ) ^ 2)) := by
    rw [← Complex.exp_add]
    congr 1
    have h2i : (2 - Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    have h4 : 4 * (1 / 2 - Complex.I / 4) = 2 - Complex.I := by ring
    have hi2 : (Complex.I * (u 0 : ℂ)) ^ 2 = -((u 0 : ℂ) ^ 2) := by
      calc
        (Complex.I * (u 0 : ℂ)) ^ 2 = (Complex.I ^ 2) * (u 0 : ℂ) ^ 2 := by ring
        _ = -((u 0 : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
    rw [h4, hi2, norm_sq_vec2]
    push_cast
    field_simp [h2i]
    ring_nf
    rw [Complex.I_sq]
    ring
  calc
    (1 / ((2 * Real.pi : ℂ) ^ 2)) *
        (Complex.exp (-2 * ((‖u‖ ^ 2 : ℝ) : ℂ) + Complex.I * (u 0 : ℂ) ^ 2) *
          (((Real.pi : ℂ) / (1 / 2 - Complex.I / 4)) ^ (1 / 2 : ℂ) *
            Complex.exp ((Complex.I * (u 0 : ℂ)) ^ 2 / (4 * (1 / 2 - Complex.I / 4))) *
            ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)))
      = (1 / ((2 * Real.pi : ℂ) ^ 2)) *
          (((Real.pi : ℂ) / (1 / 2 - Complex.I / 4)) ^ (1 / 2 : ℂ) *
            ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) *
          (Complex.exp (-2 * ((‖u‖ ^ 2 : ℝ) : ℂ) + Complex.I * (u 0 : ℂ) ^ 2) *
            Complex.exp ((Complex.I * (u 0 : ℂ)) ^ 2 / (4 * (1 / 2 - Complex.I / 4)))) := by
        ring
    _ = (1 / ((2 * Real.pi : ℂ) ^ 2)) *
          (((Real.pi : ℂ) / (1 / 2 - Complex.I / 4)) ^ (1 / 2 : ℂ) *
            ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) *
          Complex.exp (-((12 / 5 - 4 / 5 * Complex.I) * (u 0 : ℂ) ^ 2 +
            2 * (u 1 : ℂ) ^ 2)) := by rw [hexp]

/-- Counterexample to Section 3 Property 8: when quadratic chirp parameters are nonzero
($A = D = E = 0, B = I, C = \mathrm{diag}(1, 0)$), $\mathcal{W}_{D_r f}^\Omega(\mathbf{x},
\boldsymbol{\omega}) \neq r^{-1}\mathcal{W}_f^\Omega(r\mathbf{x}, r^{-1}\boldsymbol{\omega})$ for
$f(\mathbf{x}) = \exp(-\|\mathbf{x}\|^2)$ and $r = 2$ at $\mathbf{x} = \boldsymbol{\omega} = 0$. -/
theorem erratum_dilation_counterexample :
    let Ω : KernelMatrices :=
      { A := 0, B := 1, C := Matrix.of ![![1, 0], ![0, 0]], D := 0, E := 0,
        B_symm := Matrix.isSymm_one, B_det_ne_zero := by simp }
    let f : Vec2 → ℂ := fun x ↦ Complex.exp (-((‖x‖ ^ 2 : ℝ) : ℂ))
    nsqpwd Ω (dilate2D 2 f) 0 0 ≠ (2 : ℂ)⁻¹ * nsqpwd Ω f 0 0 := by
  intro Ω f
  have hdet : ((|Ω.B.det| : ℝ) : ℂ) = 1 := by simp [Ω]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hLHS :
      nsqpwd Ω (dilate2D 2 f) 0 0 =
        (2 / ((2 * Real.pi : ℂ) ^ 2)) *
          (((Real.pi : ℂ) / (2 - Complex.I / 4)) ^ (1 / 2 : ℂ) *
            ((Real.pi : ℂ) / 2) ^ (1 / 2 : ℂ)) := by
    rw [nsqpwd_def, hdet, chirpC_zero_vec, mul_one]
    have hpt :
        (fun ξ : Vec2 ↦ chirpModM Ω (dilate2D 2 f) (0 + (1 / 2 : ℝ) • ξ) *
          star (chirpModK Ω (dilate2D 2 f) (0 - (1 / 2 : ℝ) • ξ)) *
          Complex.exp (Complex.I * (bilinForm Ω.B 0 ξ : ℂ))) =
        fun ξ : Vec2 ↦ (2 : ℂ) * Complex.exp (-(2 - Complex.I / 4) * (ξ 0 : ℂ) ^ 2 -
          (2 : ℂ) * (ξ 1 : ℂ) ^ 2 + 0 * (ξ 0 : ℂ) + 0 * (ξ 1 : ℂ)) := by
      ext ξ
      have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
      simp only [f, dilate2D_def, chirpModM_apply, chirpModK_apply, chirpC_apply, RCLike.star_def,
        map_mul, map_neg, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
      have hrearr :
          (Real.sqrt 2 : ℂ) * Complex.exp (-((‖(2 : ℝ) • (0 + (1 / 2 : ℝ) • ξ)‖ ^ 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (quadPhase Ω.chirpM (0 + (1 / 2 : ℝ) • ξ) : ℂ)) *
              ((Real.sqrt 2 : ℂ) *
                Complex.exp (-((‖(2 : ℝ) • (0 - (1 / 2 : ℝ) • ξ)‖ ^ 2 : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * (quadPhase Ω.chirpK (0 - (1 / 2 : ℝ) • ξ) : ℂ))) *
              Complex.exp (Complex.I * (bilinForm Ω.B 0 ξ : ℂ)) =
            ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) *
              (Complex.exp (-((‖(2 : ℝ) • (0 + (1 / 2 : ℝ) • ξ)‖ ^ 2 : ℝ) : ℂ)) *
               Complex.exp (Complex.I * (quadPhase Ω.chirpM (0 + (1 / 2 : ℝ) • ξ) : ℂ)) *
               Complex.exp (-((‖(2 : ℝ) • (0 - (1 / 2 : ℝ) • ξ)‖ ^ 2 : ℝ) : ℂ)) *
               Complex.exp (-Complex.I * (quadPhase Ω.chirpK (0 - (1 / 2 : ℝ) • ξ) : ℂ)) *
               Complex.exp (Complex.I * (bilinForm Ω.B 0 ξ : ℂ))) := by ring
      rw [hrearr, hsq2, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      simp only [quadPhase_def, KernelMatrices.chirpM_def, KernelMatrices.chirpK_def, Ω,
        Matrix.zero_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, bilinForm_def, zero_mul, add_zero, zero_add,
        zero_sub, norm_sq_vec2, PiLp.zero_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hpt, integral_const_mul, integral_vec2_cexp_quad_lin (by norm_num) (by norm_num)]
    norm_num
    ring
  have hRHS :
      (2 : ℂ)⁻¹ * nsqpwd Ω f 0 0 =
        ((2 : ℂ)⁻¹ / ((2 * Real.pi : ℂ) ^ 2)) *
          (((Real.pi : ℂ) / (1 / 2 - Complex.I / 4)) ^ (1 / 2 : ℂ) *
            ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) := by
    rw [nsqpwd_diagC_gaussIso 0]
    simp only [PiLp.zero_apply, Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero,
      add_zero, neg_zero, Complex.exp_zero, mul_one]
    ring
  rw [hLHS, hRHS]
  intro heq
  have hsq := congrArg (fun z : ℂ ↦ z ^ 2) heq
  have hd1 : (2 - Complex.I / 4 : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have hd2 : (1 / 2 - Complex.I / 4 : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  simp only [mul_pow] at hsq
  rw [cpow_half_sq (div_ne_zero hpi hd1), cpow_half_sq (div_ne_zero hpi (by norm_num)),
    cpow_half_sq (div_ne_zero hpi hd2), cpow_half_sq (div_ne_zero hpi (by norm_num))] at hsq
  have hLHS_sq :
      (2 / (2 ^ 2 * (Real.pi : ℂ) ^ 2)) ^ 2 *
          (((Real.pi : ℂ) / (2 - Complex.I / 4)) * ((Real.pi : ℂ) / 2)) =
        (1 : ℂ) / (2 * (Real.pi : ℂ) ^ 2 * (2 * 4 - Complex.I)) := by
    field_simp [hpi, hd1]; ring
  have hRHS_sq :
      ((2 : ℂ)⁻¹ / (2 ^ 2 * (Real.pi : ℂ) ^ 2)) ^ 2 *
          (((Real.pi : ℂ) / (1 / 2 - Complex.I / 4)) * ((Real.pi : ℂ) / (1 / 2 : ℂ))) =
        (1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (4 - 2 * Complex.I)) := by
    field_simp [hpi, hd2]; ring
  rw [hLHS_sq, hRHS_sq] at hsq
  have h8i : (2 * (Real.pi : ℂ) ^ 2 * (2 * 4 - Complex.I) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi))
      (by intro h; have := congrArg Complex.re h; norm_num at this)
  have h42i : (4 * (Real.pi : ℂ) ^ 2 * (4 - 2 * Complex.I) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi))
      (by intro h; have := congrArg Complex.re h; norm_num at this)
  have hpi_sq : (Real.pi : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hpi
  have hcross := (div_eq_div_iff h8i h42i).mp hsq
  have hcross' : (Real.pi : ℂ) ^ 2 * (4 * (4 - 2 * Complex.I)) =
      (Real.pi : ℂ) ^ 2 * (2 * (2 * 4 - Complex.I)) := by
    linear_combination hcross
  have hden := mul_left_cancel₀ hpi_sq hcross'
  have him := congrArg Complex.im hden
  norm_num at him

/-! ### 7. Section 3 Property 9: Convolution with Nonzero Quadratic Chirp -/

private lemma conv_gaussIso_self (x : Vec2) :
    MeasureTheory.convolution
        (fun y : Vec2 ↦ Complex.exp (-((‖y‖ ^ 2 : ℝ) : ℂ)))
        (fun y : Vec2 ↦ Complex.exp (-((‖y‖ ^ 2 : ℝ) : ℂ)))
        (ContinuousLinearMap.mul ℝ ℂ) volume x =
      ((Real.pi : ℂ) / 2) * Complex.exp (-(1 / 2 : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
  simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
  rw [← integral_sub_right_vec2 (-((1 / 2 : ℝ) • x))]
  have hrew :
      (∫ ζ : Vec2,
        Complex.exp (-((‖ζ - -((1 / 2 : ℝ) • x)‖ ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-((‖x - (ζ - -((1 / 2 : ℝ) • x))‖ ^ 2 : ℝ) : ℂ))) =
      Complex.exp (-(1 / 2 : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
        ∫ ζ : Vec2, Complex.exp (-2 * ((‖ζ‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
    simp only [← Complex.exp_add, norm_sq_vec2, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul]
    congr 1; push_cast; ring
  rw [hrew, integral_vec2_cexp_neg_mul_norm_sq (by norm_num)]
  ring

/-- Counterexample to Section 3 Property 9: when quadratic chirp coefficients are
nonzero ($A = D = E = 0, B = I, C = \mathrm{diag}(1, 0)$) and $f = g = \exp(-\|\cdot\|^2)$ at
$\mathbf{x} = \boldsymbol{\omega} = 0$, the identity
$(f * g)_{\mathbf{m}} = f_{\mathbf{m}} * g_{\mathbf{m}}$ fails because quadratic phase terms do
not distribute additively over convolution. -/
theorem erratum_convolution_counterexample :
    let Ω : KernelMatrices :=
      { A := 0, B := 1, C := Matrix.of ![![1, 0], ![0, 0]], D := 0, E := 0,
        B_symm := Matrix.isSymm_one, B_det_ne_zero := by simp }
    let f : Vec2 → ℂ := fun x ↦ Complex.exp (-((‖x‖ ^ 2 : ℝ) : ℂ))
    nsqpwd Ω (MeasureTheory.convolution f f (ContinuousLinearMap.mul ℝ ℂ) volume) 0 0 ≠
      (((2 * Real.pi : ℂ) ^ 2) * chirpC (Ω.chirpM - Ω.chirpK) 0 / ((|Ω.B.det| : ℝ) : ℂ)) *
        ∫ u : Vec2, nsqpwd Ω f u 0 * nsqpwd Ω f (-u) 0 := by
  intro Ω f
  have hdet : ((|Ω.B.det| : ℝ) : ℂ) = 1 := by simp [Ω]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hLHS :
      nsqpwd Ω (MeasureTheory.convolution f f (ContinuousLinearMap.mul ℝ ℂ) volume) 0 0 =
        (((Real.pi : ℂ) / 2) ^ 2 / ((2 * Real.pi : ℂ) ^ 2)) *
          (((Real.pi : ℂ) / (1 / 4 - Complex.I / 4)) ^ (1 / 2 : ℂ) *
            ((Real.pi : ℂ) / (1 / 4 : ℂ)) ^ (1 / 2 : ℂ)) := by
    rw [nsqpwd_def, hdet, chirpC_zero_vec, mul_one]
    have hpt :
        (fun ξ : Vec2 ↦
          chirpModM Ω (MeasureTheory.convolution f f (ContinuousLinearMap.mul ℝ ℂ) volume)
              (0 + (1 / 2 : ℝ) • ξ) *
            star (chirpModK Ω (MeasureTheory.convolution f f (ContinuousLinearMap.mul ℝ ℂ) volume)
              (0 - (1 / 2 : ℝ) • ξ)) *
            Complex.exp (Complex.I * (bilinForm Ω.B 0 ξ : ℂ))) =
        fun ξ : Vec2 ↦ ((Real.pi : ℂ) / 2) ^ 2 *
          Complex.exp (-(1 / 4 - Complex.I / 4) * (ξ 0 : ℂ) ^ 2 -
            (1 / 4 : ℂ) * (ξ 1 : ℂ) ^ 2 + 0 * (ξ 0 : ℂ) + 0 * (ξ 1 : ℂ)) := by
      ext ξ
      dsimp only [f]
      simp only [chirpModM_apply, chirpModK_apply, conv_gaussIso_self, chirpC_apply,
        RCLike.star_def, map_mul, map_div₀, map_neg, map_one, map_ofNat,
        ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
      have hrearr :
          ((Real.pi : ℂ) / 2) *
              Complex.exp (-(1 / 2 : ℂ) * ((‖0 + (1 / 2 : ℝ) • ξ‖ ^ 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (quadPhase Ω.chirpM (0 + (1 / 2 : ℝ) • ξ) : ℂ)) *
              (((Real.pi : ℂ) / 2) *
                Complex.exp (-(1 / 2 : ℂ) * ((‖0 - (1 / 2 : ℝ) • ξ‖ ^ 2 : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * (quadPhase Ω.chirpK (0 - (1 / 2 : ℝ) • ξ) : ℂ))) *
              Complex.exp (Complex.I * (bilinForm Ω.B 0 ξ : ℂ)) =
            ((Real.pi : ℂ) / 2) ^ 2 *
              (Complex.exp (-(1 / 2 : ℂ) * ((‖0 + (1 / 2 : ℝ) • ξ‖ ^ 2 : ℝ) : ℂ)) *
               Complex.exp (Complex.I * (quadPhase Ω.chirpM (0 + (1 / 2 : ℝ) • ξ) : ℂ)) *
               Complex.exp (-(1 / 2 : ℂ) * ((‖0 - (1 / 2 : ℝ) • ξ‖ ^ 2 : ℝ) : ℂ)) *
               Complex.exp (-Complex.I * (quadPhase Ω.chirpK (0 - (1 / 2 : ℝ) • ξ) : ℂ)) *
               Complex.exp (Complex.I * (bilinForm Ω.B 0 ξ : ℂ))) := by ring
      rw [hrearr, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      simp only [quadPhase_def, KernelMatrices.chirpM_def, KernelMatrices.chirpK_def, Ω,
        Matrix.zero_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, bilinForm_def, zero_mul, add_zero, zero_add,
        zero_sub, norm_sq_vec2, PiLp.zero_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hpt, integral_const_mul, integral_vec2_cexp_quad_lin (by norm_num) (by norm_num)]
    norm_num
    ring
  have hRHS :
      (((2 * Real.pi : ℂ) ^ 2) * chirpC (Ω.chirpM - Ω.chirpK) 0 / ((|Ω.B.det| : ℝ) : ℂ)) *
          (∫ u : Vec2, nsqpwd Ω f u 0 * nsqpwd Ω f (-u) 0) =
        (1 / ((2 * Real.pi : ℂ) ^ 2)) *
          (((Real.pi : ℂ) / (1 / 2 - Complex.I / 4)) * ((Real.pi : ℂ) / (1 / 2 : ℂ))) *
          (((Real.pi : ℂ) / (24 / 5 - 8 / 5 * Complex.I)) ^ (1 / 2 : ℂ) *
            ((Real.pi : ℂ) / 4) ^ (1 / 2 : ℂ)) := by
    rw [hdet, chirpC_zero_vec, mul_one, div_one]
    have hpt :
        (fun u : Vec2 ↦ nsqpwd Ω f u 0 * nsqpwd Ω f (-u) 0) =
        fun u : Vec2 ↦
          ((1 / ((2 * Real.pi : ℂ) ^ 2)) ^ 2 *
            (((Real.pi : ℂ) / (1 / 2 - Complex.I / 4)) * ((Real.pi : ℂ) / (1 / 2 : ℂ)))) *
          Complex.exp (-(24 / 5 - 8 / 5 * Complex.I) * (u 0 : ℂ) ^ 2 -
            (4 : ℂ) * (u 1 : ℂ) ^ 2 + 0 * (u 0 : ℂ) + 0 * (u 1 : ℂ)) := by
      ext u
      rw [nsqpwd_diagC_gaussIso u, nsqpwd_diagC_gaussIso (-u)]
      have hd_a : (1 / 2 - Complex.I / 4 : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.re h; norm_num at this
      have hsq1 := cpow_half_sq (div_ne_zero hpi hd_a)
      have hsq2 := cpow_half_sq (z := (Real.pi : ℂ) / (1 / 2 : ℂ)) (div_ne_zero hpi (by norm_num))
      simp only [PiLp.neg_apply, Complex.ofReal_neg, neg_sq]
      have hexp :
          Complex.exp (-((12 / 5 - 4 / 5 * Complex.I) * (u 0 : ℂ) ^ 2 + 2 * (u 1 : ℂ) ^ 2)) *
            Complex.exp (-((12 / 5 - 4 / 5 * Complex.I) * (u 0 : ℂ) ^ 2 + 2 * (u 1 : ℂ) ^ 2)) =
          Complex.exp (-(24 / 5 - 8 / 5 * Complex.I) * (u 0 : ℂ) ^ 2 -
            (4 : ℂ) * (u 1 : ℂ) ^ 2 + 0 * (u 0 : ℂ) + 0 * (u 1 : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc
        (1 / ((2 * Real.pi : ℂ) ^ 2)) *
            (((Real.pi : ℂ) / (1 / 2 - Complex.I / 4)) ^ (1 / 2 : ℂ) *
              ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) *
            Complex.exp (-((12 / 5 - 4 / 5 * Complex.I) * (u 0 : ℂ) ^ 2 +
              2 * (u 1 : ℂ) ^ 2)) *
            ((1 / ((2 * Real.pi : ℂ) ^ 2)) *
              (((Real.pi : ℂ) / (1 / 2 - Complex.I / 4)) ^ (1 / 2 : ℂ) *
                ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) *
              Complex.exp (-((12 / 5 - 4 / 5 * Complex.I) * (u 0 : ℂ) ^ 2 +
                2 * (u 1 : ℂ) ^ 2)))
          = (1 / ((2 * Real.pi : ℂ) ^ 2)) ^ 2 *
              ((((Real.pi : ℂ) / (1 / 2 - Complex.I / 4)) ^ (1 / 2 : ℂ)) ^ 2 *
                (((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 2) *
              (Complex.exp (-((12 / 5 - 4 / 5 * Complex.I) * (u 0 : ℂ) ^ 2 +
                2 * (u 1 : ℂ) ^ 2)) *
              Complex.exp (-((12 / 5 - 4 / 5 * Complex.I) * (u 0 : ℂ) ^ 2 +
                2 * (u 1 : ℂ) ^ 2))) := by ring
        _ = ((1 / ((2 * Real.pi : ℂ) ^ 2)) ^ 2 *
              (((Real.pi : ℂ) / (1 / 2 - Complex.I / 4)) * ((Real.pi : ℂ) / (1 / 2 : ℂ)))) *
              Complex.exp (-(24 / 5 - 8 / 5 * Complex.I) * (u 0 : ℂ) ^ 2 -
                (4 : ℂ) * (u 1 : ℂ) ^ 2 + 0 * (u 0 : ℂ) + 0 * (u 1 : ℂ)) := by
            rw [hsq1, hsq2, hexp]
    rw [hpt, integral_const_mul, integral_vec2_cexp_quad_lin (by norm_num) (by norm_num)]
    norm_num
    have hpi2 : ((2 * Real.pi : ℂ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero two_ne_zero hpi)
    field_simp [hpi2]
  rw [hLHS, hRHS]
  intro heq
  have hsq := congrArg (fun z : ℂ ↦ z ^ 2) heq
  have hd1 : (1 / 4 - Complex.I / 4 : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have hd2 : (1 / 2 - Complex.I / 4 : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have hd3 : (24 / 5 - 8 / 5 * Complex.I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  simp only [mul_pow] at hsq
  rw [cpow_half_sq (div_ne_zero hpi hd1), cpow_half_sq (div_ne_zero hpi (by norm_num)),
    cpow_half_sq (div_ne_zero hpi hd3), cpow_half_sq (div_ne_zero hpi (by norm_num))] at hsq
  have hLHS_sq :
      (((Real.pi : ℂ) / 2) ^ 2 / (2 ^ 2 * (Real.pi : ℂ) ^ 2)) ^ 2 *
          (((Real.pi : ℂ) / (1 / 4 - Complex.I / 4)) * ((Real.pi : ℂ) / (1 / 4 : ℂ))) =
        (Real.pi : ℂ) ^ 2 / (64 * (1 / 4 - Complex.I / 4)) := by
    field_simp [hpi, hd1]; ring
  have hRHS_sq :
      (1 / (2 ^ 2 * (Real.pi : ℂ) ^ 2)) ^ 2 *
          (((Real.pi : ℂ) / (1 / 2 - Complex.I / 4)) ^ 2 * ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ 2) *
          (((Real.pi : ℂ) / (24 / 5 - 8 / 5 * Complex.I)) * ((Real.pi : ℂ) / 4)) =
        (Real.pi : ℂ) ^ 2 /
          (16 * (1 / 2 - Complex.I / 4) ^ 2 * (24 / 5 - 8 / 5 * Complex.I)) := by
    field_simp [hpi, hd2, hd3]; ring
  rw [hLHS_sq, hRHS_sq] at hsq
  have hd64 : (64 * (1 / 4 - Complex.I / 4) : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hd1
  have hd16 : (16 * (1 / 2 - Complex.I / 4) ^ 2 * (24 / 5 - 8 / 5 * Complex.I) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd2)) hd3
  have hpi_sq : (Real.pi : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hpi
  have hden := mul_left_cancel₀ hpi_sq ((div_eq_div_iff hd64 hd16).mp hsq)
  have hval1 :
      (16 * (1 / 2 - Complex.I / 4) ^ 2 * (24 / 5 - 8 / 5 * Complex.I) : ℂ) =
        8 - 24 * Complex.I := by
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    ring_nf
    rw [hI3, hI2]
    ring
  have hval2 : (64 * (1 / 4 - Complex.I / 4) : ℂ) = 16 - 16 * Complex.I := by ring
  rw [hval1, hval2] at hden
  have hre := congrArg Complex.re hden
  norm_num at hre

end Papers.arxiv_2509_19310

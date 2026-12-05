module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijia Zhai, "Is the Frequency Principle
   always valid?", arXiv:2508.17323 (v1), https://arxiv.org/abs/2508.17323. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17323.VariableDirection
public import PaperLib.Analysis.MvPolynomial.FunkHecke

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Funk–Hecke Global Harmonic Expansions for Shallow ReLU Networks on $\mathbb{S}^2$

Formalizes the global spherical harmonic coefficient formulas and $L^2(\mathbb{S}^2)$ series
expansions from Sections 4.1–4.2 (`sphereharmoic0331.tex`, lines 1201–1276) of `arXiv:2508.17323v1`
(*Is the Frequency Principle always valid?* by Qijia Zhai):
1. **Funk–Hecke eigenvalue bridge**: exact identification between the 3D Funk–Hecke eigenvalue
   `MvPolynomial.funkHeckeEigenvalue ℓ Real.relu` and the polar-aligned ReLU zonal coefficient
   `reluHarmonicCoeff ℓ`, together with the complex 3D Funk–Hecke formula for `sphereHarmonicCoeff`.
2. **Global single-neuron, shallow-network, and residual harmonic coefficients**: intrinsic and
   polar-coordinate spherical harmonic coefficient formulas (`\eqref{reluglobalform}`) for arbitrary
   neuron directions $w_i \in \mathbb{R}^3$, unit-norm specializations, and residual formulas for
   `sphereError` and `polarError`.
3. **$L^2(\mathbb{S}^2)$ convergence of truncated global expansions**: convergence to zero in
   $L^2(\mathbb{S}^2)$ of the degree-$N$ truncated global Wigner–spherical-harmonic series for both
   single ReLU neurons and arbitrary finite-width shallow ReLU networks as $N \to \infty$.

All proofs in this module rely only on standard Lean axioms.

## Main declarations

* **Funk–Hecke eigenvalue bridge**: `reluHarmonicCoeff_eq_funkHeckeEigenvalue`,
  `funkHeckeEigenvalue_relu_eq`, `sphereHarmonicCoeff_comp_inner`.
* **Global neuron, network, and error harmonic coefficients**: `sphereHarmonicCoeff_relu_inner`,
  `sphereHarmonicCoeff_relu_inner_of_norm_one`, `polarHarmonicCoeffReal_relu_inner`,
  `sphereHarmonicCoeff_shallowReluSphere`, `polarHarmonicCoeffReal_shallowReluPolar`,
  `polarHarmonicCoeffReal_shallowReluPolar_of_norm_one`, `sphereHarmonicCoeff_sphereError`,
  `polarHarmonicCoeffReal_polarError`.
* **$L^2(\mathbb{S}^2)$ series convergence**: `tendsto_l2_relu_inner_wignerZonal_sum`,
  `tendsto_l2_shallowReluSphere_wignerZonal_sum`.

## Source correspondence

* Section 4.1, `\label{subsec:NeuronExpansionVariableDir}` (`sphereharmoic0331.tex`, lines
  1201–1222): single-neuron global spherical harmonic expansion `\eqref{reluglobalform}` and
  modal coefficients $c_\ell D_{j, 0}^{(\ell)}(R_{w_i})$.
* Section 4.2 (`sphereharmoic0331.tex`, lines 1223–1276): full shallow ReLU network global
  spherical harmonic expansion, modal coefficients $\sum_{i=1}^m a_i c_\ell D_{j, 0}^{(\ell)}(w_i)$,
  and residual modal decomposition.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17323

open MeasureTheory
open scoped Real Topology RealInnerProductSpace

/-! ### 1. Funk–Hecke Eigenvalue Bridge and Single-Neuron Harmonic Coefficients -/

private lemma eval_map_ofReal_fin_three (q : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    MvPolynomial.eval (fun i ↦ (x i : ℂ)) (MvPolynomial.map (algebraMap ℝ ℂ) q) =
      ((MvPolynomial.eval x q : ℝ) : ℂ) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Expression of `reluHarmonicCoeff ℓ` in terms of the 3D Funk–Hecke eigenvalue
`MvPolynomial.funkHeckeEigenvalue ℓ Real.relu`. -/
theorem reluHarmonicCoeff_eq_funkHeckeEigenvalue (ℓ : ℕ) :
    reluHarmonicCoeff ℓ =
      Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) *
        MvPolynomial.funkHeckeEigenvalue ℓ Real.relu := by
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ :=
    fun ω ↦ (Real.relu (inner ℝ northPole (ω : EuclideanSpace ℝ (Fin 3))) : ℂ)
  have hg_cont : Continuous g :=
    Complex.continuous_ofReal.comp
      (Real.continuous_relu.comp (continuous_const.inner continuous_subtype_val))
  have hg_int : Integrable g
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpolar : polarHarmonicCoeffReal (fun τ _ ↦ Real.relu (Real.cos τ)) ℓ 0 =
      sphereHarmonicCoeff g ℓ 0 := by
    rw [polarHarmonicCoeffReal_apply, sphereHarmonicCoeff_eq_polarHarmonicCoeff hg_int ℓ 0]
    congr 1; ext τ φ; simp [g]
  rw [reluHarmonicCoeff_def, hpolar, sphereHarmonicCoeff_apply]
  let f0 (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
    Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) *
      ((Polynomial.legendre ℓ).eval
        (inner ℝ (northPoleSphere : EuclideanSpace ℝ (Fin 3)) (ω : EuclideanSpace ℝ (Fin 3))) *
        Real.relu
          (inner ℝ (northPoleSphere : EuclideanSpace ℝ (Fin 3)) (ω : EuclideanSpace ℝ (Fin 3))))
  have hfun : (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        g ω * star (SphericalHarmonic.sphereHarmonic3D ℓ 0 ω)) = fun ω ↦ (f0 ω : ℂ) := by
    ext ω
    rw [sphereHarmonic3D_zero_right, Complex.star_def, Complex.conj_ofReal]
    simp only [g, f0, coe_northPoleSphere, Complex.ofReal_mul]
    ring
  have hreal : (∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (f0 ω : ℂ) ∂
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
      ((∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f0 ω ∂
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere : ℝ) :
        ℂ) := integral_ofReal
  rw [hfun, hreal, Complex.ofReal_re]
  dsimp only [f0]
  rw [integral_const_mul]
  have hf_int : IntervalIntegrable
      (fun t : ℝ ↦ (Polynomial.legendre ℓ).eval t * Real.relu t) volume (-1) 1 :=
    ((Polynomial.legendre ℓ).continuous.mul Real.continuous_relu).intervalIntegrable (-1) 1
  rw [MvPolynomial.integral_toSphere_comp_inner_fin_three northPoleSphere
      (f := fun t ↦ (Polynomial.legendre ℓ).eval t * Real.relu t) hf_int,
    MvPolynomial.funkHeckeEigenvalue_def]

/-- Exact identification between the 3D Funk–Hecke eigenvalue `MvPolynomial.funkHeckeEigenvalue ℓ
Real.relu` and the zonal harmonic coefficient `reluHarmonicCoeff ℓ`. -/
theorem funkHeckeEigenvalue_relu_eq (ℓ : ℕ) :
    MvPolynomial.funkHeckeEigenvalue ℓ Real.relu =
      Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) * reluHarmonicCoeff ℓ := by
  rw [reluHarmonicCoeff_eq_funkHeckeEigenvalue, ← mul_assoc]
  have hmul : Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) *
      Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    field_simp [(by positivity : (2 * (ℓ : ℝ) + 1) ≠ 0), (by positivity : (4 * π : ℝ) ≠ 0)]
    exact Real.sqrt_one
  rw [hmul, one_mul]

/-- Complex 3D Funk–Hecke formula for `sphereHarmonicCoeff`: for any pole $\omega_0 \in
\mathbb{S}^2$ and interval-integrable profile $f : \mathbb{R} \to \mathbb{R}$ on $[-1, 1]$, the
$(\ell, j)$ spherical harmonic coefficient of $\omega \mapsto f(\langle \omega_0, \omega \rangle)$
equals $\lambda_\ell(f) \overline{Y_\ell^j(\omega_0)}$. -/
theorem sphereHarmonicCoeff_comp_inner (ω₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1) (ℓ : ℕ) (j : ℤ) :
    sphereHarmonicCoeff
        (fun ω ↦ (f (inner ℝ (ω₀ : EuclideanSpace ℝ (Fin 3))
          (ω : EuclideanSpace ℝ (Fin 3))) : ℂ)) ℓ j =
      (MvPolynomial.funkHeckeEigenvalue ℓ f : ℂ) *
        star (SphericalHarmonic.sphereHarmonic3D ℓ j ω₀) := by
  obtain ⟨pRe, hpRe, pIm, hpIm, hp_eq⟩ :=
    SphericalHarmonic.exists_realHarmonic_decomp_complexHarmonicHomog3D
      (SphericalHarmonic.solidHarmonicPoly3D_mem_complexHarmonicHomog3D ℓ j)
  let YRe : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ :=
    ⟨MvPolynomial.sphereEval pRe, MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule hpRe⟩
  let YIm : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ :=
    ⟨MvPolynomial.sphereEval pIm, MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule hpIm⟩
  have hstar (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      star (SphericalHarmonic.sphereHarmonic3D ℓ j ω) =
        (YRe.1 ω : ℂ) - Complex.I * (YIm.1 ω : ℂ) := by
    rw [SphericalHarmonic.sphereHarmonic3D_def, SphericalHarmonic.sphereEval3DC_apply, hp_eq]
    simp only [YRe, YIm, map_add, map_mul, MvPolynomial.eval_C, eval_map_ofReal_fin_three,
      MvPolynomial.sphereEval_apply, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, neg_mul]
    ring
  rw [sphereHarmonicCoeff_apply]
  let fRe (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
    f (inner ℝ (ω₀ : EuclideanSpace ℝ (Fin 3)) (ω : EuclideanSpace ℝ (Fin 3))) * YRe.1 ω
  let fIm (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
    f (inner ℝ (ω₀ : EuclideanSpace ℝ (Fin 3)) (ω : EuclideanSpace ℝ (Fin 3))) * YIm.1 ω
  have hint_reC : Integrable (fun ω ↦ (fRe ω : ℂ))
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    (MvPolynomial.integrable_toSphere_comp_inner_mul_harmonic ω₀ hf YRe).ofReal
  have hint_imC : Integrable (fun ω ↦ Complex.I * (fIm ω : ℂ))
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    (MvPolynomial.integrable_toSphere_comp_inner_mul_harmonic ω₀ hf YIm).ofReal.const_mul Complex.I
  have hfun : (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (f (inner ℝ (ω₀ : EuclideanSpace ℝ (Fin 3)) (ω : EuclideanSpace ℝ (Fin 3))) : ℂ) *
          star (SphericalHarmonic.sphereHarmonic3D ℓ j ω)) =
      fun ω ↦ (fRe ω : ℂ) - Complex.I * (fIm ω : ℂ) := by
    ext ω; rw [hstar ω]; dsimp only [fRe, fIm]; push_cast; ring
  have hreal_re : (∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (fRe ω : ℂ) ∂
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
      ((∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, fRe ω ∂
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere : ℝ) :
        ℂ) := integral_ofReal
  have hreal_im : (∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (fIm ω : ℂ) ∂
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
      ((∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, fIm ω ∂
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere : ℝ) :
        ℂ) := integral_ofReal
  rw [hfun, integral_sub hint_reC hint_imC, integral_const_mul, hreal_re, hreal_im]
  dsimp only [fRe, fIm]
  rw [MvPolynomial.integral_toSphere_funkHecke_fin_three ω₀ hf YRe,
    MvPolynomial.integral_toSphere_funkHecke_fin_three ω₀ hf YIm, hstar ω₀]
  push_cast; ring

/-- Global single-neuron spherical harmonic coefficient formula for arbitrary direction vector
$w \in \mathbb{R}^3$:
$\widehat{\mathrm{ReLU}(w^\top \cdot)}_{\ell, j} = \|w\|\,c_\ell\,D_{j, 0}^{(\ell)}(w)$. -/
theorem sphereHarmonicCoeff_relu_inner (w : EuclideanSpace ℝ (Fin 3)) (ℓ : ℕ) (j : ℤ) :
    sphereHarmonicCoeff
        (fun ω ↦ (Real.relu (inner ℝ w (ω : EuclideanSpace ℝ (Fin 3))) : ℂ)) ℓ j =
      ((‖w‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j w := by
  by_cases hw : w = 0
  · subst hw; simp [sphereHarmonicCoeff_apply]
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let ω₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne'])⟩
    have hw_eq : w = ‖w‖ • (ω₀ : EuclideanSpace ℝ (Fin 3)) := by
      change w = ‖w‖ • (‖w‖⁻¹ • w)
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hscale : (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          (Real.relu (inner ℝ w (ω : EuclideanSpace ℝ (Fin 3))) : ℂ) *
            star (SphericalHarmonic.sphereHarmonic3D ℓ j ω)) =
        fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (‖w‖ : ℂ) *
          ((Real.relu (inner ℝ (ω₀ : EuclideanSpace ℝ (Fin 3))
              (ω : EuclideanSpace ℝ (Fin 3))) : ℂ) *
            star (SphericalHarmonic.sphereHarmonic3D ℓ j ω)) := by
      ext ω; conv_lhs => rw [hw_eq]
      rw [real_inner_smul_left, Real.relu_smul_of_nonneg hpos.le, Complex.ofReal_mul, mul_assoc]
    rw [sphereHarmonicCoeff_apply, hscale, integral_const_mul, ← sphereHarmonicCoeff_apply,
      sphereHarmonicCoeff_comp_inner ω₀ (Real.continuous_relu.intervalIntegrable (-1) 1) ℓ j,
      funkHeckeEigenvalue_relu_eq ℓ]
    have hwig : wignerZonal ℓ j (ω₀ : EuclideanSpace ℝ (Fin 3)) = wignerZonal ℓ j w :=
      wignerZonal_smul_pos ℓ j (inv_pos.mpr hpos) w
    rw [← hwig, wignerZonal_sphere]
    push_cast; ring

/-- Unit-norm specialization of `sphereHarmonicCoeff_relu_inner` for $w \in \mathbb{S}^2$. -/
theorem sphereHarmonicCoeff_relu_inner_of_norm_one {w : EuclideanSpace ℝ (Fin 3)}
    (hw : ‖w‖ = 1) (ℓ : ℕ) (j : ℤ) :
    sphereHarmonicCoeff
        (fun ω ↦ (Real.relu (inner ℝ w (ω : EuclideanSpace ℝ (Fin 3))) : ℂ)) ℓ j =
      (reluHarmonicCoeff ℓ : ℂ) * wignerZonal ℓ j w := by
  rw [sphereHarmonicCoeff_relu_inner, hw, one_mul]

/-- Polar-coordinate single-neuron spherical harmonic coefficient formula for arbitrary
$w \in \mathbb{R}^3$. -/
theorem polarHarmonicCoeffReal_relu_inner (w : EuclideanSpace ℝ (Fin 3)) (ℓ : ℕ) (j : ℤ) :
    polarHarmonicCoeffReal
        (fun τ φ ↦ Real.relu
          (inner ℝ w (SphericalHarmonic.colatSpherePoint τ φ : EuclideanSpace ℝ (Fin 3)))) ℓ j =
      ((‖w‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j w := by
  have hcont : Continuous (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (Real.relu (inner ℝ w (ω : EuclideanSpace ℝ (Fin 3))) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_relu.comp (continuous_const.inner continuous_subtype_val))
  have hint : Integrable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (Real.relu (inner ℝ w (ω : EuclideanSpace ℝ (Fin 3))) : ℂ))
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [polarHarmonicCoeffReal_apply, ← sphereHarmonicCoeff_eq_polarHarmonicCoeff hint ℓ j,
    sphereHarmonicCoeff_relu_inner]

/-! ### 2. Shallow ReLU Network and Residual Harmonic Coefficients -/

/-- Global full-network spherical harmonic coefficient formula in intrinsic coordinates for
arbitrary weights $a_i \in \mathbb{R}$ and directions $w_i \in \mathbb{R}^3$. -/
theorem sphereHarmonicCoeff_shallowReluSphere {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3)) (ℓ : ℕ) (j : ℤ) :
    sphereHarmonicCoeff (fun ω ↦ (shallowReluSphere a w ω : ℂ)) ℓ j =
      ∑ i : Fin m, ((a i * ‖w i‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w i) := by
  rw [sphereHarmonicCoeff_apply]
  have hsum_eq : (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (shallowReluSphere a w ω : ℂ) * star (SphericalHarmonic.sphereHarmonic3D ℓ j ω)) =
      fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ ∑ i : Fin m, (a i : ℂ) *
        ((Real.relu (inner ℝ (w i) (ω : EuclideanSpace ℝ (Fin 3))) : ℂ) *
          star (SphericalHarmonic.sphereHarmonic3D ℓ j ω)) := by
    ext ω
    simp only [shallowReluSphere_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
      mul_assoc]
  have hint (i : Fin m) : Integrable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (a i : ℂ) * ((Real.relu (inner ℝ (w i) (ω : EuclideanSpace ℝ (Fin 3))) : ℂ) *
        star (SphericalHarmonic.sphereHarmonic3D ℓ j ω)))
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
    have hcont : Continuous (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (a i : ℂ) * ((Real.relu (inner ℝ (w i) (ω : EuclideanSpace ℝ (Fin 3))) : ℂ) *
          star (SphericalHarmonic.sphereHarmonic3D ℓ j ω))) :=
      continuous_const.mul
        ((Complex.continuous_ofReal.comp
          (Real.continuous_relu.comp (continuous_const.inner continuous_subtype_val))).mul
          (continuous_star.comp (SphericalHarmonic.sphereHarmonic3D ℓ j).continuous))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hsum_eq, integral_finsetSum _ (fun i _ ↦ hint i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, ← sphereHarmonicCoeff_apply, sphereHarmonicCoeff_relu_inner]
  push_cast; ring

/-- Polar-coordinate global full-network spherical harmonic coefficient formula for arbitrary
directions $w_i \in \mathbb{R}^3$. -/
theorem polarHarmonicCoeffReal_shallowReluPolar {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3)) (ℓ : ℕ) (j : ℤ) :
    polarHarmonicCoeffReal (shallowReluPolar a w) ℓ j =
      ∑ i : Fin m, ((a i * ‖w i‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w i) := by
  have hint : Integrable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (shallowReluSphere a w ω : ℂ))
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    (Complex.continuous_ofReal.comp (continuous_shallowReluSphere a w))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [polarHarmonicCoeffReal_apply, shallowReluPolar_def,
    ← sphereHarmonicCoeff_eq_polarHarmonicCoeff hint ℓ j, sphereHarmonicCoeff_shallowReluSphere]

/-- Unit-norm polar global full-network spherical harmonic coefficient formula: for $\|w_i\| = 1$,
$\hat{u}_{\ell, j} = \sum_{i=1}^m a_i c_\ell D_{j, 0}^{(\ell)}(w_i)$. -/
theorem polarHarmonicCoeffReal_shallowReluPolar_of_norm_one {m : ℕ} (a : Fin m → ℝ)
    {w : Fin m → EuclideanSpace ℝ (Fin 3)} (hw : ∀ i, ‖w i‖ = 1) (ℓ : ℕ) (j : ℤ) :
    polarHarmonicCoeffReal (shallowReluPolar a w) ℓ j =
      ∑ i : Fin m, ((a i * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w i) := by
  rw [polarHarmonicCoeffReal_shallowReluPolar]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hw i, mul_one]

/-- Spherical harmonic coefficient of the intrinsic approximation residual `sphereError a w h` on
$\mathbb{S}^2$ for any surface-integrable target $h$. -/
theorem sphereHarmonicCoeff_sphereError {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3))
    {h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hh : Integrable h
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
    (ℓ : ℕ) (j : ℤ) :
    sphereHarmonicCoeff (fun ω ↦ (sphereError a w h ω : ℂ)) ℓ j =
      (∑ i : Fin m, ((a i * ‖w i‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w i)) -
        sphereHarmonicCoeff (fun ω ↦ (h ω : ℂ)) ℓ j := by
  let μS := (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
  have hstar_cont : Continuous
      (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        star (SphericalHarmonic.sphereHarmonic3D ℓ j ω)) :=
    continuous_star.comp (SphericalHarmonic.sphereHarmonic3D ℓ j).continuous
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hstar_cont.continuousOn
  have hint_u : Integrable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (shallowReluSphere a w ω : ℂ) * star (SphericalHarmonic.sphereHarmonic3D ℓ j ω)) μS :=
    ((Complex.continuous_ofReal.comp (continuous_shallowReluSphere a w)).mul hstar_cont)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_h : Integrable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (h ω : ℂ) * star (SphericalHarmonic.sphereHarmonic3D ℓ j ω)) μS :=
    (hh.ofReal.bdd_mul hstar_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ hC ω (Set.mem_univ ω))).congr
      (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
  have hsub : (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (sphereError a w h ω : ℂ) * star (SphericalHarmonic.sphereHarmonic3D ℓ j ω)) =
      fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (shallowReluSphere a w ω : ℂ) * star (SphericalHarmonic.sphereHarmonic3D ℓ j ω) -
          (h ω : ℂ) * star (SphericalHarmonic.sphereHarmonic3D ℓ j ω) := by
    ext ω; simp [sphereError_apply, sub_mul]
  rw [sphereHarmonicCoeff_apply, hsub, integral_sub hint_u hint_h, ← sphereHarmonicCoeff_apply,
    ← sphereHarmonicCoeff_apply, sphereHarmonicCoeff_shallowReluSphere]

private lemma polarHarmonicCoeffReal_sub {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (ℓ : ℕ) (j : ℤ) :
    polarHarmonicCoeffReal (fun τ φ ↦ f τ φ - g τ φ) ℓ j =
      polarHarmonicCoeffReal f ℓ j - polarHarmonicCoeffReal g ℓ j := by
  have hcont_prod (k : ℝ → ℝ → ℝ) (hk : Continuous (Function.uncurry k)) :
      Continuous (Function.uncurry fun τ φ ↦ (k τ φ : ℂ) * star (polarHarmonic ℓ j τ φ)) :=
    (Complex.continuous_ofReal.comp hk).mul (continuous_star.comp (continuous_polarHarmonic ℓ j))
  have hcont_outer (k : ℝ → ℝ → ℝ) (hk : Continuous (Function.uncurry k)) :
      Continuous (fun τ : ℝ ↦
        (∫ φ in (0 : ℝ)..(2 * π), (k τ φ : ℂ) * star (polarHarmonic ℓ j τ φ)) *
          (Real.sin τ : ℂ)) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hcont_prod k hk) 0 (2 * π)).mul (Complex.continuous_ofReal.comp Real.continuous_sin)
  simp only [polarHarmonicCoeffReal_apply, polarHarmonicCoeff_apply, Complex.ofReal_sub, sub_mul]
  have hinner (τ : ℝ) :
      (∫ φ in (0 : ℝ)..(2 * π),
        (f τ φ : ℂ) * star (polarHarmonic ℓ j τ φ) -
          (g τ φ : ℂ) * star (polarHarmonic ℓ j τ φ)) =
        (∫ φ in (0 : ℝ)..(2 * π), (f τ φ : ℂ) * star (polarHarmonic ℓ j τ φ)) -
          ∫ φ in (0 : ℝ)..(2 * π), (g τ φ : ℂ) * star (polarHarmonic ℓ j τ φ) :=
    intervalIntegral.integral_sub
      (((hcont_prod f hf).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      (((hcont_prod g hg).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  simp_rw [hinner, sub_mul]
  exact intervalIntegral.integral_sub
    ((hcont_outer f hf).intervalIntegrable _ _)
    ((hcont_outer g hg).intervalIntegrable _ _)

/-- Polar spherical harmonic coefficient of `polarError a w h` for any jointly continuous polar
target $h : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
theorem polarHarmonicCoeffReal_polarError {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3)) {h : ℝ → ℝ → ℝ}
    (hh : Continuous (Function.uncurry h)) (ℓ : ℕ) (j : ℤ) :
    polarHarmonicCoeffReal (polarError a w h) ℓ j =
      (∑ i : Fin m, ((a i * ‖w i‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w i)) -
        polarHarmonicCoeffReal h ℓ j := by
  rw [polarError_def, polarHarmonicCoeffReal_sub (continuous_shallowReluPolar a w) hh,
    polarHarmonicCoeffReal_shallowReluPolar]

/-! ### 3. $L^2(\mathbb{S}^2)$ Convergence of Global Spherical Harmonic Expansions -/

private lemma wignerZonal_degree_sum_eq_legendre {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (ℓ : ℕ) :
    ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
        ((‖w‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j w *
          SphericalHarmonic.sphereHarmonic3D ℓ j ω =
      ((‖w‖ * ((Real.sqrt (2 * π))⁻¹ * reluHarmonicCoeff ℓ *
        SphericalHarmonic.assocLegendreOrthonormal 0 ℓ
          (inner ℝ (‖w‖⁻¹ • w) (ω : EuclideanSpace ℝ (Fin 3)))) : ℝ) : ℂ) := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u : EuclideanSpace ℝ (Fin 3) := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have hwig (j : ℤ) : wignerZonal ℓ j w = wignerZonal ℓ j u :=
    (wignerZonal_smul_pos ℓ j (inv_pos.mpr hpos) w).symm
  simp_rw [hwig, mul_assoc (((‖w‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ)), ← Finset.mul_sum,
    ← zonalHarmonic_inner_eq_sum_wignerZonal hu ω ℓ]
  rw [SphericalHarmonic.assocLegendreOrthonormal_def, Int.natAbs_zero, zero_add,
    SphericalHarmonic.normFactor_zero_right, Real.assocLegendre_zero_right, ← Complex.ofReal_mul]
  congr 1
  have h2pi : (Real.sqrt (2 * π))⁻¹ * Real.sqrt (2 * π) = 1 :=
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
  linear_combination ‖w‖ * reluHarmonicCoeff ℓ *
    Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) *
    (Polynomial.legendre ℓ).eval (inner ℝ u (ω : EuclideanSpace ℝ (Fin 3))) * (-h2pi)

/-- $L^2(\mathbb{S}^2)$ convergence of the global single-neuron spherical harmonic expansion as the
truncation degree $N \to \infty$. -/
theorem tendsto_l2_relu_inner_wignerZonal_sum (w : EuclideanSpace ℝ (Fin 3)) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖(Real.relu (inner ℝ w (ω : EuclideanSpace ℝ (Fin 3))) : ℂ) -
          ∑ ℓ ∈ Finset.range N, ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
            ((‖w‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j w *
              SphericalHarmonic.sphereHarmonic3D ℓ j ω‖ ^ 2 ∂
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
      Filter.atTop (nhds 0) := by
  by_cases hw : w = 0
  · subst hw; simp
  · set μ1 := (volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)
    have : IsFiniteMeasure μ1 := ⟨by simp [μ1]⟩
    let b := SphericalHarmonic.assocLegendreHilbertBasis 0
    have hr_mem : MemLp (fun t : ℝ ↦ (Real.relu t : ℂ)) 2 μ1 := by
      refine (memLp_top_of_bound
        (Complex.continuous_ofReal.comp Real.continuous_relu).aestronglyMeasurable 1 ?_
        ).mono_exponent le_top
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp only [Function.comp_apply]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.relu_nonneg t)]
      exact (Real.relu_le_abs t).trans (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
    let rLp : Lp ℂ 2 μ1 := hr_mem.toLp (fun t ↦ (Real.relu t : ℂ))
    have hrepr (ℓ : ℕ) : b.repr rLp ℓ =
        (((Real.sqrt (2 * π))⁻¹ * reluHarmonicCoeff ℓ : ℝ) : ℂ) := by
      rw [b.repr_apply_apply, L2.inner_def]
      have hae := ((SphericalHarmonic.coeFn_assocLegendreModeLp 0 ℓ).and hr_mem.coeFn_toLp).mono
        fun t ⟨h1, h2⟩ ↦ show @inner ℂ _ _ (b ℓ t) (rLp t) =
          ((SphericalHarmonic.assocLegendreOrthonormal 0 ℓ t * Real.relu t : ℝ) : ℂ) by
          rw [show b ℓ = SphericalHarmonic.assocLegendreModeLp 0 ℓ from
            congrFun (SphericalHarmonic.coe_assocLegendreHilbertBasis 0) ℓ, h1, h2,
            RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
      have hreal : ∫ t,
          ((SphericalHarmonic.assocLegendreOrthonormal 0 ℓ t * Real.relu t : ℝ) : ℂ) ∂μ1 =
          ((∫ t, SphericalHarmonic.assocLegendreOrthonormal 0 ℓ t * Real.relu t ∂μ1 : ℝ) : ℂ) :=
        integral_ofReal
      rw [integral_congr_ae hae, hreal, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      congr 1
      simp_rw [SphericalHarmonic.assocLegendreOrthonormal_def, Int.natAbs_zero, zero_add,
        SphericalHarmonic.normFactor_zero_right, Real.assocLegendre_zero_right, mul_assoc]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        reluHarmonicCoeff_eq_funkHeckeEigenvalue, MvPolynomial.funkHeckeEigenvalue_def]
      have h2pi_ne : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [h2pi_ne]
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * π)]
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let ω₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne'])⟩
    have hw_eq : w = ‖w‖ • (ω₀ : EuclideanSpace ℝ (Fin 3)) := by
      change w = ‖w‖ • (‖w‖⁻¹ • w)
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hN_eq (N : ℕ) :
        (∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖(Real.relu (inner ℝ w (ω : EuclideanSpace ℝ (Fin 3))) : ℂ) -
            ∑ ℓ ∈ Finset.range N, ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
              ((‖w‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j w *
                SphericalHarmonic.sphereHarmonic3D ℓ j ω‖ ^ 2 ∂
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
        (2 * π * ‖w‖ ^ 2) * ‖rLp - ∑ ℓ ∈ Finset.range N, b.repr rLp ℓ • b ℓ‖ ^ 2 := by
      let qN (t : ℝ) : ℝ := Real.relu t - ∑ ℓ ∈ Finset.range N,
        (Real.sqrt (2 * π))⁻¹ * reluHarmonicCoeff ℓ *
          SphericalHarmonic.assocLegendreOrthonormal 0 ℓ t
      have hqN_cont : Continuous qN := by
        refine Real.continuous_relu.sub (continuous_finsetSum _ fun ℓ _ ↦ ?_)
        have hterm : (fun t : ℝ ↦ (Real.sqrt (2 * π))⁻¹ * reluHarmonicCoeff ℓ *
            SphericalHarmonic.assocLegendreOrthonormal 0 ℓ t) =
            fun t : ℝ ↦ ((Real.sqrt (2 * π))⁻¹ * reluHarmonicCoeff ℓ *
              (Real.sqrt (2 * π) * SphericalHarmonic.normFactor ℓ 0)) *
              (Polynomial.legendre ℓ).eval t := by
          ext t
          simp only [SphericalHarmonic.assocLegendreOrthonormal_def, Int.natAbs_zero, zero_add,
            Real.assocLegendre_zero_right]
          ring
        rw [hterm]
        exact continuous_const.mul (Polynomial.legendre ℓ).continuous
      have hpt (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          ‖(Real.relu (inner ℝ w (ω : EuclideanSpace ℝ (Fin 3))) : ℂ) -
            ∑ ℓ ∈ Finset.range N, ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
              ((‖w‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j w *
                SphericalHarmonic.sphereHarmonic3D ℓ j ω‖ ^ 2 =
          ‖w‖ ^ 2 * (qN (inner ℝ (ω₀ : EuclideanSpace ℝ (Fin 3))
            (ω : EuclideanSpace ℝ (Fin 3)))) ^ 2 := by
        simp_rw [wignerZonal_degree_sum_eq_legendre hw ω]
        have hrw : Real.relu (inner ℝ w (ω : EuclideanSpace ℝ (Fin 3))) =
            ‖w‖ * Real.relu (inner ℝ (ω₀ : EuclideanSpace ℝ (Fin 3))
              (ω : EuclideanSpace ℝ (Fin 3))) := by
          conv_lhs => rw [hw_eq]
          rw [real_inner_smul_left, Real.relu_smul_of_nonneg hpos.le]
        rw [hrw, ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, show (‖w‖ * Real.relu (inner ℝ (ω₀ : EuclideanSpace ℝ (Fin 3))
              (ω : EuclideanSpace ℝ (Fin 3))) -
            ∑ ℓ ∈ Finset.range N, ‖w‖ * ((Real.sqrt (2 * π))⁻¹ * reluHarmonicCoeff ℓ *
              SphericalHarmonic.assocLegendreOrthonormal 0 ℓ
                (inner ℝ (‖w‖⁻¹ • w) (ω : EuclideanSpace ℝ (Fin 3))))) =
            ‖w‖ * qN (inner ℝ (ω₀ : EuclideanSpace ℝ (Fin 3))
              (ω : EuclideanSpace ℝ (Fin 3))) by
            dsimp only [qN, ω₀]; rw [← Finset.mul_sum]; ring, mul_pow]
      simp_rw [hpt]
      rw [integral_const_mul, MvPolynomial.integral_toSphere_comp_inner_fin_three ω₀
          (f := fun t ↦ (qN t) ^ 2) ((hqN_cont.pow 2).intervalIntegrable (-1) 1)]
      have hLp_norm : ‖rLp - ∑ ℓ ∈ Finset.range N, b.repr rLp ℓ • b ℓ‖ ^ 2 =
          ∫ t in (-1 : ℝ)..1, (qN t) ^ 2 := by
        set uLp : Lp ℂ 2 μ1 := rLp - ∑ ℓ ∈ Finset.range N, b.repr rLp ℓ • b ℓ
        have hsum_ae : ∀ ℓ : ℕ, (b.repr rLp ℓ • b ℓ : Lp ℂ 2 μ1) =ᵐ[μ1] fun t ↦
            (((Real.sqrt (2 * π))⁻¹ * reluHarmonicCoeff ℓ *
              SphericalHarmonic.assocLegendreOrthonormal 0 ℓ t : ℝ) : ℂ) := fun ℓ ↦ by
          filter_upwards [Lp.coeFn_smul (b.repr rLp ℓ) (b ℓ),
            SphericalHarmonic.coeFn_assocLegendreModeLp 0 ℓ] with t ht1 ht2
          change ((b.repr rLp ℓ • b ℓ : Lp ℂ 2 μ1) : ℝ → ℂ) t = _
          rw [ht1, Pi.smul_apply, show b ℓ = SphericalHarmonic.assocLegendreModeLp 0 ℓ from
            congrFun (SphericalHarmonic.coe_assocLegendreHilbertBasis 0) ℓ, ht2, hrepr ℓ,
            smul_eq_mul, ← Complex.ofReal_mul]
        have hfin_ae : ((∑ ℓ ∈ Finset.range N, b.repr rLp ℓ • b ℓ : Lp ℂ 2 μ1) : ℝ → ℂ) =ᵐ[μ1]
            fun t ↦ ∑ ℓ ∈ Finset.range N,
              (((Real.sqrt (2 * π))⁻¹ * reluHarmonicCoeff ℓ *
                SphericalHarmonic.assocLegendreOrthonormal 0 ℓ t : ℝ) : ℂ) := by
          refine (Lp.coeFn_fun_finsetSum (Finset.range N)
            (fun ℓ ↦ b.repr rLp ℓ • b ℓ)).trans ?_
          have hall : ∀ᵐ t ∂μ1, ∀ ℓ ∈ Finset.range N,
              ((b.repr rLp ℓ • b ℓ : Lp ℂ 2 μ1) : ℝ → ℂ) t =
                (((Real.sqrt (2 * π))⁻¹ * reluHarmonicCoeff ℓ *
                  SphericalHarmonic.assocLegendreOrthonormal 0 ℓ t : ℝ) : ℂ) :=
            (Filter.eventually_all_finset (Finset.range N)).mpr fun ℓ _ ↦ hsum_ae ℓ
          filter_upwards [hall] with t ht
          exact Finset.sum_congr rfl fun ℓ hℓ ↦ ht ℓ hℓ
        have hu_ae : (uLp : ℝ → ℂ) =ᵐ[μ1] fun t ↦ (qN t : ℂ) := by
          filter_upwards [Lp.coeFn_sub rLp _, hr_mem.coeFn_toLp, hfin_ae] with t ht_sub ht_r ht_s
          rw [ht_sub, Pi.sub_apply, ht_r, ht_s, ← Complex.ofReal_sum, ← Complex.ofReal_sub]
        have hnorm_re : ‖uLp‖ ^ 2 = RCLike.re (@inner ℂ _ _ uLp uLp) := by
          rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
        rw [hnorm_re, L2.inner_def]
        have hint_eq : ∫ t, @inner ℂ _ _ (uLp t) (uLp t) ∂μ1 =
            ∫ t, (((qN t) ^ 2 : ℝ) : ℂ) ∂μ1 := by
          refine integral_congr_ae (hu_ae.mono fun t ht ↦ ?_)
          dsimp only
          rw [ht, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
        have hreal : ∫ t, (((qN t) ^ 2 : ℝ) : ℂ) ∂μ1 = ((∫ t, (qN t) ^ 2 ∂μ1 : ℝ) : ℂ) :=
          integral_ofReal
        rw [hint_eq, hreal, RCLike.re_to_complex, Complex.ofReal_re,
          ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      rw [hLp_norm]; ring
    simp_rw [hN_eq]
    have htend : Filter.Tendsto
        (fun N : ℕ ↦ ‖rLp - ∑ ℓ ∈ Finset.range N, b.repr rLp ℓ • b ℓ‖ ^ 2)
        Filter.atTop (nhds 0) := by
      simpa [sub_self] using (((b.hasSum_repr rLp).tendsto_sum_nat.const_sub rLp).norm.pow 2)
    simpa using htend.const_mul (2 * π * ‖w‖ ^ 2)

/-- $L^2(\mathbb{S}^2)$ convergence of the global shallow ReLU network spherical harmonic expansion
as the truncation degree $N \to \infty$. -/
theorem tendsto_l2_shallowReluSphere_wignerZonal_sum {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3)) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖(shallowReluSphere a w ω : ℂ) -
          ∑ ℓ ∈ Finset.range N, ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
            (∑ i : Fin m,
              ((a i * ‖w i‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w i)) *
              SphericalHarmonic.sphereHarmonic3D ℓ j ω‖ ^ 2 ∂
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
      Filter.atTop (nhds 0) := by
  let μS := (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
  let E (i : Fin m) (N : ℕ) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℂ :=
    (Real.relu (inner ℝ (w i) (ω : EuclideanSpace ℝ (Fin 3))) : ℂ) -
      ∑ ℓ ∈ Finset.range N, ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
        ((‖w i‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w i) *
          SphericalHarmonic.sphereHarmonic3D ℓ j ω
  have hE_cont (i : Fin m) (N : ℕ) : Continuous (E i N) := by
    refine (Complex.continuous_ofReal.comp
      (Real.continuous_relu.comp (continuous_const.inner continuous_subtype_val))).sub ?_
    exact continuous_finsetSum _ fun ℓ _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (SphericalHarmonic.sphereHarmonic3D ℓ j).continuous
  have hupper : Filter.Tendsto
      (fun N : ℕ ↦ (m : ℝ) * ∑ i : Fin m, a i ^ 2 * ∫ ω, ‖E i N ω‖ ^ 2 ∂μS)
      Filter.atTop (nhds 0) := by
    have hsum := tendsto_finsetSum Finset.univ fun i _ ↦
      (tendsto_l2_relu_inner_wignerZonal_sum (w i)).const_mul (a i ^ 2)
    have hzero : ((m : ℝ) * ∑ i : Fin m, a i ^ 2 * 0) = 0 := by simp
    exact hzero ▸ hsum.const_mul (m : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun N ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun N ↦ ?_
  have hpt (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      ‖(shallowReluSphere a w ω : ℂ) -
        ∑ ℓ ∈ Finset.range N, ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
          (∑ i : Fin m,
            ((a i * ‖w i‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w i)) *
            SphericalHarmonic.sphereHarmonic3D ℓ j ω‖ ^ 2 ≤
      (m : ℝ) * ∑ i : Fin m, a i ^ 2 * ‖E i N ω‖ ^ 2 := by
    have hrewrite : (shallowReluSphere a w ω : ℂ) -
        ∑ ℓ ∈ Finset.range N, ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
          (∑ i : Fin m,
            ((a i * ‖w i‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w i)) *
            SphericalHarmonic.sphereHarmonic3D ℓ j ω =
        ∑ i : Fin m, (a i : ℂ) * E i N ω := by
      simp only [E, shallowReluSphere_apply, Complex.ofReal_sum, Complex.ofReal_mul, mul_sub,
        Finset.sum_sub_distrib]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrewrite]
    calc ‖∑ i : Fin m, (a i : ℂ) * E i N ω‖ ^ 2
      _ ≤ (∑ i : Fin m, ‖(a i : ℂ) * E i N ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (Finset.univ.card : ℝ) * ∑ i : Fin m, ‖(a i : ℂ) * E i N ω‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (m : ℝ) * ∑ i : Fin m, a i ^ 2 * ‖E i N ω‖ ^ 2 := by
          rw [Finset.card_univ, Fintype.card_fin]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hint_lhs : Integrable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ‖(shallowReluSphere a w ω : ℂ) -
        ∑ ℓ ∈ Finset.range N, ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
          (∑ i : Fin m,
            ((a i * ‖w i‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w i)) *
            SphericalHarmonic.sphereHarmonic3D ℓ j ω‖ ^ 2) μS := by
    have hcont : Continuous (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ‖(shallowReluSphere a w ω : ℂ) -
          ∑ ℓ ∈ Finset.range N, ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
            (∑ i : Fin m,
              ((a i * ‖w i‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w i)) *
              SphericalHarmonic.sphereHarmonic3D ℓ j ω‖ ^ 2) :=
      (((Complex.continuous_ofReal.comp (continuous_shallowReluSphere a w)).sub
        (continuous_finsetSum _ fun ℓ _ ↦ continuous_finsetSum _ fun j _ ↦
          continuous_const.mul (SphericalHarmonic.sphereHarmonic3D ℓ j).continuous)).norm).pow 2
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_rhs (i : Fin m) : Integrable (fun ω ↦ a i ^ 2 * ‖E i N ω‖ ^ 2) μS :=
    (continuous_const.mul (((hE_cont i N).norm).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (integral_mono hint_lhs ((integrable_finsetSum _ fun i _ ↦ hint_rhs i).const_mul (m : ℝ))
    hpt).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_rhs i]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

end Papers.arxiv_2508_17323

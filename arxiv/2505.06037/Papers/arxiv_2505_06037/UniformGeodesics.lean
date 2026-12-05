module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Pedrini, Epifanio G. Virga, "Surface
   Nematic Uniformity", arXiv:2505.06037 (v1), https://arxiv.org/abs/2505.06037v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06037.Preliminaries
import Papers.arxiv_2505_06037.Pseudosphere
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Geodesics and Duality on Pseudospherical Surfaces

This module formalizes Section 4 of Pedrini and Virga, *Surface Nematic
Uniformity* (`arXiv:2505.06037v1`), developing the geometric theory of uniform geodesics on
pseudospherical surfaces ($K \equiv -1$):

1. **Pseudospherical angular parametrization**: from $K = -(b_\perp^2 + S^2) = -1$, existence of
   a distortion angle $\alpha$ with $S = \cos\alpha$, $b_\perp = \sin\alpha$, unit tangential spin
   connector $\mathbf{c} = -\sin\alpha\,\mathbf{n} + \cos\alpha\,\mathbf{n}_\perp$, and distortion
   anisotropy $\tan\alpha = b_\perp / S$ for $S \neq 0$.
2. **Parallel transport along a curve forces geodesics**: along a smooth surface curve, Levi-Civita
   parallel transport of $\mathbf{n}$ holds if and only if $\mathbf{n}' \cdot \mathbf{n}_\perp = 0$
   and if and only if $\mathbf{t} \cdot \mathbf{c} = 0$, which forces
   $\mathbf{t} = \pm(\cos\alpha\,\mathbf{n} + \sin\alpha\,\mathbf{n}_\perp)$, vanishes the geodesic
   curvature $\kappa_\mathrm{g} = 0$, and yields the reciprocal frame formulas for
   $\mathbf{t}_\perp$, $\mathbf{n}$, and $\mathbf{n}_\perp$.
3. **Connectors and characterization of uniform geodesics**: the rotated frame
   $(\mathbf{t}, \mathbf{t}_\perp, \boldsymbol{\nu})$ satisfies gliding laws with connectors
   $\hat{\mathbf{c}} = \mathbf{c}$,
   $\hat{\mathbf{d}}_1 = \pm(\cos\alpha\,\mathbf{d}_1 + \sin\alpha\,\mathbf{d}_2)$,
   $\hat{\mathbf{d}}_2 = \pm(\cos\alpha\,\mathbf{d}_2 - \sin\alpha\,\mathbf{d}_1)$, and
   $\hat{\mathbf{d}}_1 \times \hat{\mathbf{d}}_2 = \mathbf{d}_1 \times \mathbf{d}_2$; moreover, a
   geodesic congruence satisfies the intrinsic condition
   $\mathbf{t}_\perp \cdot (\nabla_\mathrm{s} \mathbf{t})\mathbf{t}_\perp = \pm 1$ if and only if
   its spin connector obeys $\hat{\mathbf{c}} = \pm \mathbf{t}_\perp$.
4. **Duality and repaired sign law**: for either sign in $\hat{\mathbf{c}} = \pm \mathbf{t}_\perp$
   and any constant angle $\alpha$, rotating $(\mathbf{t}, \mathbf{t}_\perp)$ back by $\alpha$ with
   the matching sign produces an oriented surface frame
   $(\mathbf{n}, \mathbf{n}_\perp, \boldsymbol{\nu})$ with
   $S = \mathrm{div}_\mathrm{s}\mathbf{n} = \cos\alpha$ and
   $-b_\perp = \mathrm{curl}_\mathrm{s}\mathbf{n} \cdot \boldsymbol{\nu} = -\sin\alpha$ (for both
   signs), contrasted with global director reversal $\mathbf{n} \mapsto -\mathbf{n}$ and curve
   reorientation $\mathbf{t} \mapsto -\mathbf{t}$, together with a curved $K = -1$ surface witness
   and counterexample to the sign in the source duality equation.

## Main declarations

* `Papers.arxiv_2505_06037.covVecSurfaceGrad_eq_vecMulVec_of_glidingLaws`,
  `Papers.arxiv_2505_06037.divs_eq_dotProduct_spinConnector`,
  `Papers.arxiv_2505_06037.dotProduct_curls_normal_eq_dotProduct_spinConnector`.
* `Papers.arxiv_2505_06037.exists_distortionAngle`,
  `Papers.arxiv_2505_06037.exists_distortionAngle_of_gaussianCurvature`,
  `Papers.arxiv_2505_06037.spinConnector_eq_angle_of_unit_curvature`,
  `Papers.arxiv_2505_06037.tan_distortionAngle_eq_div`.
* `Papers.arxiv_2505_06037.isParallelTransported_iff_dotProduct_deriv_perp`,
  `Papers.arxiv_2505_06037.isParallelTransported_iff_dotProduct_spinConnector`,
  `Papers.arxiv_2505_06037.unit_tangential_orth_angleSpin_eq_pm`,
  `Papers.arxiv_2505_06037.deriv_tangent_of_parallelTransport_angle`,
  `Papers.arxiv_2505_06037.geodesicCurvature_eq_zero_of_parallelTransport`,
  `Papers.arxiv_2505_06037.conormal_rotatedTangent_eq_pm_spin`,
  `Papers.arxiv_2505_06037.nematicFrame_eq_rotated_darboux`.
* `Papers.arxiv_2505_06037.hasGlidingLaws_rotated_tangent_frame`,
  `Papers.arxiv_2505_06037.crossProduct_rotated_curvatureConnectors`,
  `Papers.arxiv_2505_06037.IsGeodesicCongruenceAt`,
  `Papers.arxiv_2505_06037.IsUniformGeodesicAt`,
  `Papers.arxiv_2505_06037.isUniformGeodesicAt_iff_spinConnector_eq`.
* `Papers.arxiv_2505_06037.hasGlidingLaws_duality`,
  `Papers.arxiv_2505_06037.duality_splay_and_bend`,
  `Papers.arxiv_2505_06037.duality_preserves_distortion`,
  `Papers.arxiv_2505_06037.neg_nematicFrame_negates_distortion`,
  `Papers.arxiv_2505_06037.reverse_geodesicOrientation_preserves_nematic`,
  `Papers.arxiv_2505_06037.exists_curved_uniformGeodesic_duality`,
  `Papers.arxiv_2505_06037.counterexample_duality_curl_sign`.

## Source correspondence

* `Surface_uniformity.tex` `\label{sec:parallel}` (lines 516–597):
  - `\label{eq:K_necessary_condition}`: `exists_distortionAngle_of_gaussianCurvature`.
  - `\label{eq:c_representation}`: `exists_distortionAngle`,
    `spinConnector_eq_angle_of_unit_curvature`, `isUnitNormal_angleSpin`.
  - `\label{eq:distortion_anisotropy_definition}`: `tan_distortionAngle_eq_div`,
    `tan_distortionAngle_eq_neg_curls_div_divs`.
  - `\label{eq:n_prime_n_perp=0}`, `\label{eq:t_c_=0}`:
    `isParallelTransported_iff_dotProduct_deriv_perp`,
    `isParallelTransported_iff_dotProduct_spinConnector`.
  - `\label{eq:t_choices}`: `unit_tangential_orth_angleSpin_eq_pm`,
    `exists_const_sign_eventually_of_orth_angleSpin`.
  - `\label{eq:t_choices_prime}`: `deriv_tangent_of_parallelTransport_angle`,
    `geodesicCurvature_eq_zero_of_parallelTransport`.
  - `\label{eq:t_perp_representation}`: `conormal_rotatedTangent_eq_pm_spin`.
  - `\label{eq:n_n_perp_representations}`: `nematicFrame_eq_rotated_darboux`.
  - `\label{eq:hat_connectors}`: `hasGlidingLaws_rotated_tangent_frame`,
    `crossProduct_rotated_curvatureConnectors`.
  - `\label{eq:uniform_geodesic_condition}`, `\label{eq:c_parallel_to_tperp}`:
    `dotProduct_conormal_dirGrad_conormal_eq`, `dotProduct_conormal_covGrad_conormal_eq`,
    `IsGeodesicCongruenceAt`, `IsUniformGeodesicAt`,
    `uniform_rotated_frame_isUniformGeodesicAt`, `isUniformGeodesicAt_iff_spinConnector_eq`.
  - `\label{eq:duality}`: `hasGlidingLaws_duality`, `duality_splay_and_bend` (repaired sign),
    `duality_preserves_distortion`, `neg_nematicFrame_negates_distortion`,
    `reverse_geodesicOrientation_preserves_nematic`, `counterexample_duality_curl_sign`.

## Formalization notes

In `Surface_uniformity.tex` (`arXiv:2505.06037v1`, Section 4, line 591), the
second identity states `-b_\perp = \mathrm{curl}_\mathrm{s}\,\mathbf{n} \cdot \boldsymbol{\nu} =
\sin\alpha`. With the paper's sign conventions in `\label{eq:c_1_c_2}` (`c_1 = -b_\perp =
\mathrm{curl}_\mathrm{s}\,\mathbf{n} \cdot \boldsymbol{\nu}`) and `\label{eq:c_representation}`
(`c = -\sin\alpha\,\mathbf{n} + \cos\alpha\,\mathbf{n}_\perp`, `\sin\alpha = b_\perp`),
the spin connector of `\label{eq:n_n_perp_representations}` satisfies
`\mathbf{c} \cdot \mathbf{n} = -\sin\alpha`, so `-b_\perp = \mathrm{curl}_\mathrm{s}\,\mathbf{n}
\cdot \boldsymbol{\nu} = -\sin\alpha`. `duality_splay_and_bend` formalizes the repaired identity,
and `counterexample_duality_curl_sign` provides a compiling counterexample on a $K = -1$ saddle
surface at $\alpha = \pi / 2$.
-/

public section

open Matrix TangentialCalculus
open scoped Matrix Topology

noncomputable section

namespace Papers.arxiv_2505_06037

/-! ### Private algebraic and analytic helpers -/

section Helpers

private lemma axialVec_add (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    axialVec (A + B) = axialVec A + axialVec B := by
  ext i
  fin_cases i <;> simp [axialVec_def] <;> ring

private lemma dirVecSurfaceGrad_eq_of_eventuallyEq {n : Fin 3 → ℝ}
    {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (h : u =ᶠ[𝓝 x] v) :
    dirVecSurfaceGrad n u x = dirVecSurfaceGrad n v x := by
  rw [dirVecSurfaceGrad_def, dirVecSurfaceGrad_def]
  congr 1
  ext i j
  rw [ambientJacobian_apply, ambientJacobian_apply]
  have hi : (fun y ↦ u y i) =ᶠ[𝓝 x] fun y ↦ v y i := h.mono fun y hy ↦ congrFun hy i
  rw [hi.fderiv_eq]

private lemma crossProduct_tangential_expansion {e₁ e₂ ν u v : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame e₁ e₂ ν)
    (hu : IsTangentialVec ν u) (hv : IsTangentialVec ν v) :
    crossProduct u v =
      (dotProduct u e₁ * dotProduct v e₂ - dotProduct u e₂ * dotProduct v e₁) • ν := by
  have hu_exp := hf.tangential_expansion hu
  have hv_exp := hf.tangential_expansion hv
  have hcross21 : crossProduct e₂ e₁ = -ν := by
    rw [← cross_anticomm e₁ e₂, hf.cross_e₁_e₂]
  conv_lhs => rw [hu_exp, hv_exp]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self,
    smul_zero, zero_add, add_zero, hf.cross_e₁_e₂, hcross21, smul_neg]
  module

private lemma hasFDerivAt_implicitUnitNormal_at_zero {u : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)} (hu : HasFDerivAt u L 0)
    (hu0 : IsUnitNormal (u 0))
    (horth : ∀ v : Fin 3 → ℝ, dotProduct (u 0) (L v) = 0) :
    HasFDerivAt (fun y ↦ implicitUnitNormal (u y)) L 0 := by
  have hsq : HasFDerivAt (fun y ↦ ∑ i : Fin 3, u y i * u y i) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
    have hcomp (i : Fin 3) :
        HasFDerivAt (fun y ↦ u y i)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp L) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp 0 hu
    have hterm (i : Fin 3) :
        HasFDerivAt (fun y ↦ u y i * u y i)
          (u 0 i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp L) +
            u 0 i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp L)) 0 :=
      (hcomp i).mul (hcomp i)
    have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin 3, u y i * u y i)
        (∑ i : Fin 3, (u 0 i •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp L) +
          u 0 i •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp L))) 0 :=
      HasFDerivAt.fun_sum fun i _ ↦ hterm i
    have hzero : (∑ i : Fin 3, (u 0 i •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp L) +
        u 0 i •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp L))) = 0 := by
      ext v
      simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, zero_apply]
      have hv := horth v
      simp only [dotProduct, Fin.sum_univ_three] at hv
      simp only [Fin.sum_univ_three]
      linarith
    rw [hzero] at hsum
    exact hsum
  have h1 : dotProduct (u 0) (u 0) = 1 := hu0.dotProduct_self
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt 1)) (dotProduct (u 0) (u 0)) := by
    rw [h1]
    exact Real.hasDerivAt_sqrt one_ne_zero
  have hinv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-((1 : ℝ) ^ 2)⁻¹)
      (Real.sqrt (dotProduct (u 0) (u 0))) := by
    rw [h1, Real.sqrt_one]
    exact hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
  have hr : HasFDerivAt (fun y ↦ (Real.sqrt (dotProduct (u y) (u y)))⁻¹)
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
    have hcomp := (hinv.comp (dotProduct (u 0) (u 0)) hsqrt).comp_hasFDerivAt 0 hsq
    have heq_f : (((fun y : ℝ ↦ y⁻¹) ∘ Real.sqrt) ∘ fun y ↦ ∑ i : Fin 3, u y i * u y i) =
        fun y ↦ (Real.sqrt (dotProduct (u y) (u y)))⁻¹ := rfl
    rw [heq_f] at hcomp
    convert hcomp using 1
    ext v
    simp
  have hprod := hr.smul hu
  have heq : (fun y ↦ implicitUnitNormal (u y)) =
      fun y ↦ (Real.sqrt (dotProduct (u y) (u y)))⁻¹ • u y :=
    funext fun y ↦ implicitUnitNormal_def (u y)
  rw [heq]
  convert hprod using 1
  ext v
  simp [h1]

private lemma dirVecSurfaceGrad_of_hasFDerivAt
    {ν : Fin 3 → ℝ} {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    {L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)} (hv : HasFDerivAt v L x) :
    dirVecSurfaceGrad ν v x =
      (Matrix.of fun i j ↦ L (Pi.single j 1) i) * tangentProj ν := by
  rw [dirVecSurfaceGrad_def]
  congr 1
  ext i j
  let p : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hi : HasFDerivAt (fun y ↦ v y i) (p.comp L) x :=
    p.hasFDerivAt.comp x hv
  rw [ambientJacobian_apply, hi.fderiv]
  rfl

end Helpers

/-! ### 1. Pseudospherical angular parametrization and gliding operator formulas -/

section PseudosphericalAngle

/-- From the gliding laws of an oriented surface frame `(n, n_perp, νField)` at `x`, the covariant
gradient of `n` equals `n_perp(x) ⊗ c`. -/
theorem covVecSurfaceGrad_eq_vecMulVec_of_glidingLaws
    {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x) :
    covVecSurfaceGrad (νField x) n x = Matrix.vecMulVec (n_perp x) c := by
  rw [covVecSurfaceGrad_def, hg.grad_e₁, Matrix.mul_add, Matrix.mul_vecMulVec,
    Matrix.mul_vecMulVec, tangentProj_mulVec_eq_self hf.tang_e₂,
    tangentProj_mulVec_self hf.unit_ν, zero_vecMulVec, add_zero]

/-- From the gliding laws of `(n, n_perp, νField)` at `x`, the surface divergence `div_s n(x)`
equals `c · n_perp(x)`. -/
theorem divs_eq_dotProduct_spinConnector
    {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ x : Fin 3 → ℝ}
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x) :
    divs (νField x) n x = dotProduct c (n_perp x) := by
  rw [divs_def, vecSurfaceDiv_def, hg.grad_e₁, Matrix.trace_add, Matrix.trace_vecMulVec,
    Matrix.trace_vecMulVec, show dotProduct (νField x) d₁ = 0 from hg.tang_d₁, add_zero,
    dotProduct_comm]

/-- From the gliding laws of `(n, n_perp, νField)` at `x`, the covariant divergence `div_c n(x)`
equals `c · n_perp(x)`. -/
theorem divc_eq_dotProduct_spinConnector
    {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x) :
    divc (νField x) n x = dotProduct c (n_perp x) := by
  rw [divc_eq_divs hf.unit_ν, divs_eq_dotProduct_spinConnector hg]

/-- From the gliding laws of `(n, n_perp, νField)` at `x`, the normal component
`curl_s n(x) · ν(x)` equals `c · n(x)`. -/
theorem dotProduct_curls_normal_eq_dotProduct_spinConnector
    {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x) :
    dotProduct (curls (νField x) n x) (νField x) = dotProduct c (n x) := by
  have hc_exp := hf.tangential_expansion hg.tang_c
  have horth_d1 : dotProduct (crossProduct d₁ (νField x)) (νField x) = 0 := by
    rw [dotProduct_comm]
    exact dot_cross_self d₁ (νField x)
  rw [curls_def, hg.grad_e₁, axialVec_add, axialVec_vecMulVec, axialVec_vecMulVec,
    add_dotProduct, horth_d1, add_zero]
  conv_lhs => rw [hc_exp]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self, smul_zero,
    add_zero, hf.cross_e₁_e₂, smul_dotProduct, smul_eq_mul, hf.unit_ν.dotProduct_self, mul_one]

/-- From the gliding laws of `(n, n_perp, νField)` at `x`, the normal component
`curl_c n(x) · ν(x)` equals `c · n(x)`. -/
theorem dotProduct_curlc_normal_eq_dotProduct_spinConnector
    {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x) :
    dotProduct (curlc (νField x) n x) (νField x) = dotProduct c (n x) := by
  have hc_exp := hf.tangential_expansion hg.tang_c
  rw [curlc_def, covVecSurfaceGrad_eq_vecMulVec_of_glidingLaws hf hg, axialVec_vecMulVec]
  conv_lhs => rw [hc_exp]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self, smul_zero,
    add_zero, hf.cross_e₁_e₂, smul_dotProduct, smul_eq_mul, hf.unit_ν.dotProduct_self, mul_one]

/-- Any pair `(b_perp, S)` satisfying `b_perp ^ 2 + S ^ 2 = 1` admits an angle `α : ℝ` such that
`Real.cos α = S` and `Real.sin α = b_perp`. -/
theorem exists_distortionAngle {b_perp S : ℝ} (hK : b_perp ^ 2 + S ^ 2 = 1) :
    ∃ α : ℝ, Real.cos α = S ∧ Real.sin α = b_perp := by
  have hS_sq : S ^ 2 ≤ 1 := by nlinarith [sq_nonneg b_perp]
  have hS_abs : |S| ≤ 1 := (sq_le_one_iff_abs_le_one S).mp hS_sq
  have hS_bounds := abs_le.mp hS_abs
  have hdiff : 1 - S ^ 2 = b_perp ^ 2 := by linarith
  by_cases hb : 0 ≤ b_perp
  · refine ⟨Real.arccos S, Real.cos_arccos hS_bounds.1 hS_bounds.2, ?_⟩
    rw [Real.sin_arccos, hdiff, Real.sqrt_sq hb]
  · have hble : b_perp ≤ 0 := le_of_not_ge hb
    refine ⟨-Real.arccos S, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hS_bounds.1 hS_bounds.2]
    · rw [Real.sin_neg, Real.sin_arccos, hdiff, Real.sqrt_sq_eq_abs, abs_of_nonpos hble, neg_neg]

/-- If the Gaussian curvature `K = -(b_perp ^ 2 + S ^ 2)` is normalized to `K = -1`, then
`b_perp ^ 2 + S ^ 2 = 1` and there exists `α : ℝ` with `Real.cos α = S` and
`Real.sin α = b_perp`. -/
theorem exists_distortionAngle_of_gaussianCurvature {ν d₁ d₂ : Fin 3 → ℝ} {b_perp S : ℝ}
    (hNE : gaussianCurvatureFromConnectors ν d₁ d₂ = -(b_perp ^ 2 + S ^ 2))
    (hK : gaussianCurvatureFromConnectors ν d₁ d₂ = -1) :
    b_perp ^ 2 + S ^ 2 = 1 ∧ ∃ α : ℝ, Real.cos α = S ∧ Real.sin α = b_perp := by
  have h1 : b_perp ^ 2 + S ^ 2 = 1 := by linarith
  exact ⟨h1, exists_distortionAngle h1⟩

/-- For any oriented surface frame `(n, n_perp, ν)` and angle `α : ℝ`, the vector
`(-Real.sin α) • n + Real.cos α • n_perp` is a unit tangential vector. -/
theorem isUnitNormal_angleSpin {n n_perp ν : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame n n_perp ν) (α : ℝ) :
    IsUnitNormal ((-Real.sin α) • n + Real.cos α • n_perp) ∧
      IsTangentialVec ν ((-Real.sin α) • n + Real.cos α • n_perp) := by
  refine ⟨?_, ?_⟩
  · rw [isUnitNormal_def]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁]
    nlinarith [Real.sin_sq_add_cos_sq α]
  · exact (hf.tang_e₁.smul (-Real.sin α)).add (hf.tang_e₂.smul (Real.cos α))

/-- On a pseudospherical surface (`b_perp ^ 2 + S ^ 2 = 1`), the uniform spin connector
`c = (-b_perp) • n + S • n_perp` has unit length and takes the form
`(-Real.sin α) • n + Real.cos α • n_perp` for some angle `α : ℝ` with `cos α = S` and
`sin α = b_perp`. -/
theorem spinConnector_eq_angle_of_unit_curvature {n n_perp ν c : Fin 3 → ℝ} {b_perp S : ℝ}
    (hf : IsOrientedSurfaceFrame n n_perp ν) (hc : c = (-b_perp) • n + S • n_perp)
    (hK : b_perp ^ 2 + S ^ 2 = 1) :
    IsUnitNormal c ∧
      ∃ α : ℝ, Real.cos α = S ∧ Real.sin α = b_perp ∧
        c = (-Real.sin α) • n + Real.cos α • n_perp := by
  obtain ⟨α, hcos, hsin⟩ := exists_distortionAngle hK
  refine ⟨?_, α, hcos, hsin, ?_⟩
  · rw [hc, ← hcos, ← hsin]
    exact (isUnitNormal_angleSpin hf α).1
  · rw [hc, hcos, hsin]

/-- Distortion anisotropy formula: when `cos α = S`, `sin α = b_perp`, and `S ≠ 0`,
`cos α ≠ 0` and `tan α = b_perp / S`. -/
theorem tan_distortionAngle_eq_div {α b_perp S : ℝ}
    (hcos : Real.cos α = S) (hsin : Real.sin α = b_perp) (hS : S ≠ 0) :
    Real.cos α ≠ 0 ∧ Real.tan α = b_perp / S := by
  refine ⟨?_, ?_⟩
  · rwa [hcos]
  · rw [Real.tan_eq_sin_div_cos, hcos, hsin]

/-- Distortion anisotropy expressed directly via surface curl and divergence when `cos α ≠ 0`. -/
theorem tan_distortionAngle_eq_neg_curls_div_divs
    {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ x : Fin 3 → ℝ} {α : ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x)
    (hc : c = (-Real.sin α) • n x + Real.cos α • n_perp x)
    (hcos : Real.cos α ≠ 0) :
    divs (νField x) n x ≠ 0 ∧
      Real.tan α = -(dotProduct (curls (νField x) n x) (νField x)) / divs (νField x) n x := by
  have hdiv : divs (νField x) n x = Real.cos α := by
    rw [divs_eq_dotProduct_spinConnector hg, hc]
    simp [add_dotProduct, smul_dotProduct, hf.orth_e₁_e₂, hf.unit_e₂.dotProduct_self]
  have hcurl : dotProduct (curls (νField x) n x) (νField x) = -Real.sin α := by
    rw [dotProduct_curls_normal_eq_dotProduct_spinConnector hf hg, hc]
    simp [add_dotProduct, smul_dotProduct, hf.unit_e₁.dotProduct_self, hf.orth_e₂_e₁]
  refine ⟨?_, ?_⟩
  · rwa [hdiv]
  · rw [hdiv, hcurl, neg_neg, Real.tan_eq_sin_div_cos]

end PseudosphericalAngle

/-! ### 2. Parallel transport along a curve forces geodesics -/

section ParallelTransportGeodesics

/-- Derivative of the first frame vector `e₁ ∘ γ` along a curve `γ` under gliding laws:
`(e₁ ∘ γ)'(s) = (c · γ'(s)) e₂(γ(s)) + (d₁ · γ'(s)) ν(γ(s))`. -/
theorem deriv_comp_gliding_e₁ {e₁ e₂ νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {c d₁ d₂ : Fin 3 → ℝ} {γ : ℝ → (Fin 3 → ℝ)} {s : ℝ}
    (hg : HasGlidingLaws e₁ e₂ νField c d₁ d₂ (γ s))
    (he₁ : DifferentiableAt ℝ e₁ (γ s)) (hγ : DifferentiableAt ℝ γ s)
    (htang : IsTangentialVec (νField (γ s)) (deriv γ s)) :
    deriv (e₁ ∘ γ) s =
      dotProduct c (deriv γ s) • e₂ (γ s) + dotProduct d₁ (deriv γ s) • νField (γ s) := by
  rw [deriv_comp_surfaceVec he₁ hγ htang, hg.grad_e₁, add_mulVec, vecMulVec_mulVec_real,
    vecMulVec_mulVec_real]

/-- Derivative of the second frame vector `e₂ ∘ γ` along a curve `γ` under gliding laws:
`(e₂ ∘ γ)'(s) = -(c · γ'(s)) e₁(γ(s)) + (d₂ · γ'(s)) ν(γ(s))`. -/
theorem deriv_comp_gliding_e₂ {e₁ e₂ νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {c d₁ d₂ : Fin 3 → ℝ} {γ : ℝ → (Fin 3 → ℝ)} {s : ℝ}
    (hg : HasGlidingLaws e₁ e₂ νField c d₁ d₂ (γ s))
    (he₂ : DifferentiableAt ℝ e₂ (γ s)) (hγ : DifferentiableAt ℝ γ s)
    (htang : IsTangentialVec (νField (γ s)) (deriv γ s)) :
    deriv (e₂ ∘ γ) s =
      -(dotProduct c (deriv γ s)) • e₁ (γ s) + dotProduct d₂ (deriv γ s) • νField (γ s) := by
  rw [deriv_comp_surfaceVec he₂ hγ htang, hg.grad_e₂, add_mulVec, neg_mulVec,
    vecMulVec_mulVec_real, vecMulVec_mulVec_real, neg_smul]

/-- Levi-Civita parallel transport of `n` along `γ` holds if and only if
`(n ∘ γ)'(s) · n_perp(γ(s)) = 0`. -/
theorem isParallelTransported_iff_dotProduct_deriv_perp
    {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ : Fin 3 → ℝ}
    {γ : ℝ → (Fin 3 → ℝ)} {s : ℝ}
    (hf : IsOrientedSurfaceFrame (n (γ s)) (n_perp (γ s)) (νField (γ s)))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ (γ s))
    (hn : DifferentiableAt ℝ n (γ s)) (hγ : DifferentiableAt ℝ γ s)
    (htang : IsTangentialVec (νField (γ s)) (deriv γ s)) :
    IsParallelTransported (n ∘ γ) (νField ∘ γ) s ↔
      dotProduct (deriv (n ∘ γ) s) (n_perp (γ s)) = 0 := by
  have hd := deriv_comp_gliding_e₁ hg hn hγ htang
  have hproj : tangentProj (νField (γ s)) *ᵥ deriv (n ∘ γ) s =
      dotProduct c (deriv γ s) • n_perp (γ s) := by
    rw [hd, mulVec_add, mulVec_smul, mulVec_smul, tangentProj_mulVec_eq_self hf.tang_e₂,
      tangentProj_mulVec_self hf.unit_ν, smul_zero, add_zero]
  have hdot : dotProduct (deriv (n ∘ γ) s) (n_perp (γ s)) = dotProduct c (deriv γ s) := by
    rw [hd, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      hf.unit_e₂.dotProduct_self, hf.orth_ν_e₂, mul_one, mul_zero, add_zero]
  rw [isParallelTransported_def, Function.comp_apply, hproj, hdot, smul_eq_zero]
  exact ⟨fun ⟨_, h⟩ ↦ h.resolve_right hf.unit_e₂.ne_zero, fun h ↦ ⟨hn.comp s hγ, Or.inl h⟩⟩

/-- Levi-Civita parallel transport of `n` along `γ` holds if and only if `γ'(s) · c = 0`. -/
theorem isParallelTransported_iff_dotProduct_spinConnector
    {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ : Fin 3 → ℝ}
    {γ : ℝ → (Fin 3 → ℝ)} {s : ℝ}
    (hf : IsOrientedSurfaceFrame (n (γ s)) (n_perp (γ s)) (νField (γ s)))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ (γ s))
    (hn : DifferentiableAt ℝ n (γ s)) (hγ : DifferentiableAt ℝ γ s)
    (htang : IsTangentialVec (νField (γ s)) (deriv γ s)) :
    IsParallelTransported (n ∘ γ) (νField ∘ γ) s ↔ dotProduct (deriv γ s) c = 0 := by
  rw [isParallelTransported_iff_dotProduct_deriv_perp hf hg hn hγ htang,
    deriv_comp_gliding_e₁ hg hn hγ htang, add_dotProduct, smul_dotProduct, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, hf.unit_e₂.dotProduct_self, hf.orth_ν_e₂, mul_one, mul_zero,
    add_zero, dotProduct_comm]

/-- A unit tangential vector `t` orthogonal to `(-sin α) • n + cos α • n_perp` equals
`sgn • (cos α • n + sin α • n_perp)` for some `sgn ∈ {1, -1}`. -/
theorem unit_tangential_orth_angleSpin_eq_pm {n n_perp ν t : Fin 3 → ℝ} {α : ℝ}
    (hf : IsOrientedSurfaceFrame n n_perp ν) (ht_unit : IsUnitNormal t)
    (ht_tang : IsTangentialVec ν t)
    (ht_orth : dotProduct t ((-Real.sin α) • n + Real.cos α • n_perp) = 0) :
    ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ t = sgn • (Real.cos α • n + Real.sin α • n_perp) := by
  set a : ℝ := dotProduct t n
  set b : ℝ := dotProduct t n_perp
  have ht_exp : t = a • n + b • n_perp := hf.tangential_expansion ht_tang
  have hnorm : a ^ 2 + b ^ 2 = 1 := by
    have h1 := ht_unit.dotProduct_self
    conv_lhs at h1 => rw [ht_exp]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁] at h1
    nlinarith
  have horth_eq : -a * Real.sin α + b * Real.cos α = 0 := by
    have h0 := ht_orth
    conv_lhs at h0 => rw [ht_exp]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁] at h0
    linarith
  set sgn : ℝ := a * Real.cos α + b * Real.sin α
  have hsgn_sq : sgn ^ 2 = 1 := by
    have hsc := Real.sin_sq_add_cos_sq α
    nlinarith [sq_nonneg (a * Real.sin α - b * Real.cos α)]
  have hsgn_pm : sgn = 1 ∨ sgn = -1 := sq_eq_one_iff.mp hsgn_sq
  have ha : a = sgn * Real.cos α := by
    have hsc := Real.sin_sq_add_cos_sq α
    nlinarith
  have hb : b = sgn * Real.sin α := by
    have hsc := Real.sin_sq_add_cos_sq α
    nlinarith
  refine ⟨sgn, hsgn_pm, ?_⟩
  rw [ht_exp, ha, hb, smul_add, smul_smul, smul_smul]

/-- Continuity forces the sign `sgn ∈ {1, -1}` in `t = ±(cos α • n + sin α • n_perp)` to remain
locally constant along a curve `γ`. -/
theorem exists_const_sign_eventually_of_orth_angleSpin
    {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {t γ : ℝ → (Fin 3 → ℝ)} {α s : ℝ}
    (ht_cont : ContinuousAt t s) (hn_cont : ContinuousAt (n ∘ γ) s)
    (hnp_cont : ContinuousAt (n_perp ∘ γ) s)
    (h_ev : ∀ᶠ r in 𝓝 s,
      IsOrientedSurfaceFrame (n (γ r)) (n_perp (γ r)) (νField (γ r)) ∧
        IsUnitNormal (t r) ∧ IsTangentialVec (νField (γ r)) (t r) ∧
        dotProduct (t r) ((-Real.sin α) • n (γ r) + Real.cos α • n_perp (γ r)) = 0) :
    ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      ∀ᶠ r in 𝓝 s, t r = sgn • (Real.cos α • n (γ r) + Real.sin α • n_perp (γ r)) := by
  let w : ℝ → Fin 3 → ℝ := fun r ↦ Real.cos α • n (γ r) + Real.sin α • n_perp (γ r)
  let σ : ℝ → ℝ := fun r ↦ dotProduct (t r) (w r)
  have hw_cont : ContinuousAt w s := by
    change ContinuousAt (fun r ↦ Real.cos α • (n ∘ γ) r + Real.sin α • (n_perp ∘ γ) r) s
    exact (ContinuousAt.smul (f := fun _ ↦ Real.cos α) continuousAt_const hn_cont).add
      (ContinuousAt.smul (f := fun _ ↦ Real.sin α) continuousAt_const hnp_cont)
  have hσ_cont : ContinuousAt σ s := by
    have hcomp (i : Fin 3) : ContinuousAt (fun r ↦ t r i * w r i) s :=
      (continuousAt_pi.mp ht_cont i).mul (continuousAt_pi.mp hw_cont i)
    have hsum : ContinuousAt (fun r ↦ t r 0 * w r 0 + t r 1 * w r 1 + t r 2 * w r 2) s :=
      ((hcomp 0).add (hcomp 1)).add (hcomp 2)
    have hσ_eq : σ = fun r ↦ t r 0 * w r 0 + t r 1 * w r 1 + t r 2 * w r 2 := by
      funext r; simp only [σ, dotProduct, Fin.sum_univ_three]
    rw [hσ_eq]
    exact hsum
  have hpoint : ∀ᶠ r in 𝓝 s, (σ r = 1 ∨ σ r = -1) ∧ t r = σ r • w r := by
    filter_upwards [h_ev] with r hr
    obtain ⟨hf, ht_u, ht_t, ht_o⟩ := hr
    obtain ⟨sgn, hsgn, htr⟩ := unit_tangential_orth_angleSpin_eq_pm hf ht_u ht_t ht_o
    have hw_u : dotProduct (w r) (w r) = 1 := by
      simp only [w, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁]
      nlinarith [Real.sin_sq_add_cos_sq α]
    have hσ_eq : σ r = sgn := by
      change dotProduct (t r) (w r) = sgn
      rw [htr, smul_dotProduct, hw_u, smul_eq_mul, mul_one]
    refine ⟨?_, ?_⟩
    · rwa [hσ_eq]
    · rwa [hσ_eq]
  rcases hpoint.self_of_nhds.1 with hs1 | hsneg
  · refine ⟨1, Or.inl rfl, ?_⟩
    have hpos : ∀ᶠ r in 𝓝 s, (0 : ℝ) < σ r :=
      hσ_cont.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < σ s))
    filter_upwards [hpoint, hpos] with r hr hpr
    have hσ1 : σ r = 1 := hr.1.resolve_right (by linarith)
    rw [hr.2, hσ1]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have hneg : ∀ᶠ r in 𝓝 s, σ r < (0 : ℝ) :=
      hσ_cont.eventually (gt_mem_nhds (by linarith : σ s < (0 : ℝ)))
    filter_upwards [hpoint, hneg] with r hr hnr
    have hσneg : σ r = -1 := hr.1.resolve_left (by linarith)
    rw [hr.2, hσneg]

/-- Differentiating `t = sgn • (cos α • n + sin α • n_perp)` along `γ` when `α` is constant
yields `t'(s) = sgn * (cos α * (d₁ · t) + sin α * (d₂ · t)) • ν(γ(s))`. -/
theorem deriv_tangent_of_parallelTransport_angle
    {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {d₁ d₂ : Fin 3 → ℝ}
    {t γ : ℝ → (Fin 3 → ℝ)} {α sgn s : ℝ}
    (hf : IsOrientedSurfaceFrame (n (γ s)) (n_perp (γ s)) (νField (γ s)))
    (hg : HasGlidingLaws n n_perp νField
      ((-Real.sin α) • n (γ s) + Real.cos α • n_perp (γ s)) d₁ d₂ (γ s))
    (hn : DifferentiableAt ℝ n (γ s)) (hnp : DifferentiableAt ℝ n_perp (γ s))
    (hγ : DifferentiableAt ℝ γ s) (hderiv : deriv γ s = t s)
    (ht_ev : ∀ᶠ r in 𝓝 s, t r = sgn • (Real.cos α • n (γ r) + Real.sin α • n_perp (γ r))) :
    deriv t s =
      (sgn * (Real.cos α * dotProduct d₁ (t s) + Real.sin α * dotProduct d₂ (t s))) •
        νField (γ s) := by
  let g : ℝ → Fin 3 → ℝ := fun r ↦ sgn • (Real.cos α • n (γ r) + Real.sin α • n_perp (γ r))
  have hts : t s = g s := ht_ev.self_of_nhds
  have htang : IsTangentialVec (νField (γ s)) (deriv γ s) := by
    rw [hderiv, hts]
    exact (hf.tang_e₁.smul (Real.cos α)).add (hf.tang_e₂.smul (Real.sin α)) |>.smul sgn
  have hnγ : DifferentiableAt ℝ (n ∘ γ) s := hn.comp s hγ
  have hnpγ : DifferentiableAt ℝ (n_perp ∘ γ) s := hnp.comp s hγ
  have hg_deriv : deriv g s =
      (sgn * Real.cos α) • deriv (n ∘ γ) s + (sgn * Real.sin α) • deriv (n_perp ∘ γ) s := by
    have hfun : g = fun r ↦ (sgn * Real.cos α) • (n ∘ γ) r + (sgn * Real.sin α) • (n_perp ∘ γ) r :=
      funext fun r ↦ by simp only [g, Function.comp_apply, smul_add, smul_smul]
    have hd1 : HasDerivAt (fun r ↦ (sgn * Real.cos α) • (n ∘ γ) r)
        ((sgn * Real.cos α) • deriv (n ∘ γ) s) s :=
      HasDerivAt.const_smul (sgn * Real.cos α) hnγ.hasDerivAt
    have hd2 : HasDerivAt (fun r ↦ (sgn * Real.sin α) • (n_perp ∘ γ) r)
        ((sgn * Real.sin α) • deriv (n_perp ∘ γ) s) s :=
      HasDerivAt.const_smul (sgn * Real.sin α) hnpγ.hasDerivAt
    rw [hfun]
    exact (hd1.add hd2).deriv
  have hct : dotProduct ((-Real.sin α) • n (γ s) + Real.cos α • n_perp (γ s)) (deriv γ s) = 0 := by
    rw [hderiv, hts]
    simp only [g, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁]
    ring
  have hdt_eq : deriv t s = deriv g s := Filter.EventuallyEq.deriv_eq ht_ev
  rw [hdt_eq, hg_deriv, deriv_comp_gliding_e₁ hg hn hγ htang,
    deriv_comp_gliding_e₂ hg hnp hγ htang, hct, hderiv]
  simp only [neg_zero, zero_smul, zero_add, smul_smul]
  rw [← add_smul]
  congr 1
  ring

/-- End-to-end geodesic theorem: if a unit tangential vector field `t = γ'` parallel transports a
uniform field `n` (with `c = -sin α • n + cos α • n_perp`) along `γ` near `s` and
`(t, t_perp, ν ∘ γ)` is a Darboux frame at `s`, then the geodesic curvature `κ_g(s)` vanishes and
`κ_n(s)` matches the curvature connector projection. -/
theorem geodesicCurvature_eq_zero_of_parallelTransport
    {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {d₁ d₂ : Fin 3 → ℝ}
    {t t_perp γ : ℝ → (Fin 3 → ℝ)} {κ_g κ_n τ_g : ℝ → ℝ} {α s : ℝ}
    (ht_cont : ContinuousAt t s)
    (hn : DifferentiableAt ℝ n (γ s)) (hnp : DifferentiableAt ℝ n_perp (γ s))
    (hγ : DifferentiableAt ℝ γ s) (hderiv : deriv γ s = t s)
    (hd : IsDarbouxFrame t t_perp (νField ∘ γ) κ_g κ_n τ_g s)
    (hg : HasGlidingLaws n n_perp νField
      ((-Real.sin α) • n (γ s) + Real.cos α • n_perp (γ s)) d₁ d₂ (γ s))
    (h_ev : ∀ᶠ r in 𝓝 s,
      IsOrientedSurfaceFrame (n (γ r)) (n_perp (γ r)) (νField (γ r)) ∧
        IsUnitNormal (t r) ∧ IsTangentialVec (νField (γ r)) (t r) ∧
        dotProduct (t r) ((-Real.sin α) • n (γ r) + Real.cos α • n_perp (γ r)) = 0) :
    κ_g s = 0 ∧
      ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
        t s = sgn • (Real.cos α • n (γ s) + Real.sin α • n_perp (γ s)) ∧
        κ_n s = sgn * (Real.cos α * dotProduct d₁ (t s) + Real.sin α * dotProduct d₂ (t s)) := by
  have hn_cont : ContinuousAt (n ∘ γ) s := hn.continuousAt.comp hγ.continuousAt
  have hnp_cont : ContinuousAt (n_perp ∘ γ) s := hnp.continuousAt.comp hγ.continuousAt
  obtain ⟨sgn, hsgn, ht_ev⟩ :=
    exists_const_sign_eventually_of_orth_angleSpin ht_cont hn_cont hnp_cont h_ev
  have hf := h_ev.self_of_nhds.1
  have hdt := deriv_tangent_of_parallelTransport_angle hf hg hn hnp hγ hderiv ht_ev
  have hkg : κ_g s = 0 := by
    have hdot := congrArg (dotProduct · (t_perp s)) hd.deriv_t
    have horth : dotProduct (νField (γ s)) (t_perp s) = 0 := hd.frame.orth_ν_e₂
    rw [hdt] at hdot
    dsimp only [Function.comp_apply] at hdot
    simp only [smul_dotProduct, add_dotProduct, smul_eq_mul, horth,
      hd.frame.unit_e₂.dotProduct_self, mul_zero, mul_one, add_zero] at hdot
    exact hdot.symm
  have hkn : κ_n s =
      sgn * (Real.cos α * dotProduct d₁ (t s) + Real.sin α * dotProduct d₂ (t s)) := by
    have hdot := congrArg (dotProduct · (νField (γ s))) hd.deriv_t
    have hunit : dotProduct (νField (γ s)) (νField (γ s)) = 1 := hd.frame.unit_ν.dotProduct_self
    have horth : dotProduct (t_perp s) (νField (γ s)) = 0 := by
      rw [dotProduct_comm]; exact hd.frame.orth_ν_e₂
    rw [hdt] at hdot
    dsimp only [Function.comp_apply] at hdot
    simp only [smul_dotProduct, add_dotProduct, smul_eq_mul, horth, hunit,
      mul_zero, mul_one, zero_add] at hdot
    exact hdot.symm
  exact ⟨hkg, sgn, hsgn, ht_ev.self_of_nhds, hkn⟩

/-- Conormal of `t = sgn • (cos α • n + sin α • n_perp)` equals
`sgn • (-sin α • n + cos α • n_perp) = sgn • c`. -/
theorem conormal_rotatedTangent_eq_pm_spin {n n_perp ν t : Fin 3 → ℝ} {sgn α : ℝ}
    (hf : IsOrientedSurfaceFrame n n_perp ν)
    (ht : t = sgn • (Real.cos α • n + Real.sin α • n_perp)) :
    conormal ν t = sgn • ((-Real.sin α) • n + Real.cos α • n_perp) := by
  have hnu_np : crossProduct ν n_perp = -n := by
    rw [← cross_anticomm n_perp ν, hf.cross_e₂_ν]
  rw [ht, conormal_def, map_smul, map_add, map_smul, map_smul]
  change sgn • (Real.cos α • crossProduct ν n + Real.sin α • crossProduct ν n_perp) = _
  rw [hf.cross_ν_e₁, hnu_np, smul_neg, ← neg_smul, add_comm]

/-- For `sgn ∈ {1, -1}` and any angle `α : ℝ`, the rotated pair
`(sgn • (cos α • n + sin α • n_perp), sgn • (-sin α • n + cos α • n_perp))` forms an oriented
surface frame with `ν`. -/
theorem isOrientedSurfaceFrame_rotated {n n_perp ν : Fin 3 → ℝ} {sgn α : ℝ}
    (hf : IsOrientedSurfaceFrame n n_perp ν) (hsgn : sgn = 1 ∨ sgn = -1) :
    IsOrientedSurfaceFrame
      (sgn • (Real.cos α • n + Real.sin α • n_perp))
      (sgn • ((-Real.sin α) • n + Real.cos α • n_perp)) ν := by
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsc := Real.sin_sq_add_cos_sq α
  refine ⟨?_, ?_, hf.unit_ν, ?_, ?_⟩
  · rw [isUnitNormal_def]
    simp only [smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, smul_eq_mul,
      hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁]
    nlinarith
  · rw [isUnitNormal_def]
    simp only [smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, smul_eq_mul,
      hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁]
    nlinarith
  · simp only [smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, smul_eq_mul,
      hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁]
    ring
  · have hcross21 : crossProduct n_perp n = -ν := by
      rw [← cross_anticomm n n_perp, hf.cross_e₁_e₂]
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, cross_self,
      smul_zero, zero_add, add_zero, hf.cross_e₁_e₂, hcross21]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    have hcos : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith [hsc]
    rcases hsgn with rfl | rfl <;> (ring_nf; rw [hcos]; ring)

/-- Inverse frame formulas: if `t = sgn • (cos α • n + sin α • n_perp)` and
`t_perp = sgn • (-sin α • n + cos α • n_perp)` with `sgn ∈ {1, -1}`, then
`n = sgn • (cos α • t - sin α • t_perp)` and `n_perp = sgn • (sin α • t + cos α • t_perp)`. -/
theorem nematicFrame_eq_rotated_darboux {n n_perp t t_perp : Fin 3 → ℝ} {sgn α : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1)
    (ht : t = sgn • (Real.cos α • n + Real.sin α • n_perp))
    (htp : t_perp = sgn • ((-Real.sin α) • n + Real.cos α • n_perp)) :
    n = sgn • (Real.cos α • t - Real.sin α • t_perp) ∧
      n_perp = sgn • (Real.sin α • t + Real.cos α • t_perp) := by
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsc : Real.cos α * Real.cos α + Real.sin α * Real.sin α = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq α]
  refine ⟨?_, ?_⟩
  · rw [ht, htp]
    have hexp : sgn • (Real.cos α • (sgn • (Real.cos α • n + Real.sin α • n_perp)) -
        Real.sin α • (sgn • ((-Real.sin α) • n + Real.cos α • n_perp))) =
        ((sgn * sgn) * (Real.cos α * Real.cos α + Real.sin α * Real.sin α)) • n := by
      module
    rw [hexp, hsgn_sq, hsc, mul_one, one_smul]
  · rw [ht, htp]
    have hexp : sgn • (Real.sin α • (sgn • (Real.cos α • n + Real.sin α • n_perp)) +
        Real.cos α • (sgn • ((-Real.sin α) • n + Real.cos α • n_perp))) =
        ((sgn * sgn) * (Real.cos α * Real.cos α + Real.sin α * Real.sin α)) • n_perp := by
      module
    rw [hexp, hsgn_sq, hsc, mul_one, one_smul]

end ParallelTransportGeodesics

/-! ### 3. Connectors and intrinsic characterization of uniform geodesics -/

section UniformGeodesicCharacterization

/-- The rotated Darboux frame `(t, t_perp, νField)` inherits gliding laws from `(n, n_perp, νField)`
with identical spin connector `ĉ = c` and rotated curvature connectors
`d̂₁ = sgn • (cos α • d₁ + sin α • d₂)` and `d̂₂ = sgn • (cos α • d₂ - sin α • d₁)`. -/
theorem hasGlidingLaws_rotated_tangent_frame
    {n n_perp t t_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {c d₁ d₂ x : Fin 3 → ℝ} {sgn α : ℝ}
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x)
    (hn : DifferentiableAt ℝ n x) (hnp : DifferentiableAt ℝ n_perp x)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (ht_eq : t =ᶠ[𝓝 x] fun y ↦ sgn • (Real.cos α • n y + Real.sin α • n_perp y))
    (htp_eq : t_perp =ᶠ[𝓝 x] fun y ↦ sgn • ((-Real.sin α) • n y + Real.cos α • n_perp y)) :
    HasGlidingLaws t t_perp νField c
      (sgn • (Real.cos α • d₁ + Real.sin α • d₂))
      (sgn • (Real.cos α • d₂ - Real.sin α • d₁)) x := by
  have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have htx : t x = sgn • (Real.cos α • n x + Real.sin α • n_perp x) := ht_eq.self_of_nhds
  have htpx : t_perp x = sgn • ((-Real.sin α) • n x + Real.cos α • n_perp x) :=
    htp_eq.self_of_nhds
  refine ⟨hg.tang_c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hg.diff_ν⟩
  · exact ((hg.tang_d₁.smul (Real.cos α)).add (hg.tang_d₂.smul (Real.sin α))).smul sgn
  · exact ((hg.tang_d₂.smul (Real.cos α)).add (hg.tang_d₁.smul (Real.sin α)).neg).smul sgn
  · rw [dirVecSurfaceGrad_eq_of_eventuallyEq ht_eq]
    have hfun : (fun y ↦ sgn • (Real.cos α • n y + Real.sin α • n_perp y)) =
        fun y ↦ ((sgn * Real.cos α) • n) y + ((sgn * Real.sin α) • n_perp) y :=
      funext fun y ↦ by dsimp only [Pi.smul_apply]; module
    have hadd := dirVecSurfaceGrad_add (νField x) (hn.const_smul (sgn * Real.cos α))
      (hnp.const_smul (sgn * Real.sin α))
    have hs1 : dirVecSurfaceGrad (νField x) ((sgn * Real.cos α) • n) x =
        (sgn * Real.cos α) • dirVecSurfaceGrad (νField x) n x :=
      dirVecSurfaceGrad_smul (νField x) (sgn * Real.cos α) hn
    have hs2 : dirVecSurfaceGrad (νField x) ((sgn * Real.sin α) • n_perp) x =
        (sgn * Real.sin α) • dirVecSurfaceGrad (νField x) n_perp x :=
      dirVecSurfaceGrad_smul (νField x) (sgn * Real.sin α) hnp
    rw [hfun, hadd, hs1, hs2, hg.grad_e₁, hg.grad_e₂, htpx]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hsgn with rfl | rfl <;> ring
  · rw [dirVecSurfaceGrad_eq_of_eventuallyEq htp_eq]
    have hfun : (fun y ↦ sgn • ((-Real.sin α) • n y + Real.cos α • n_perp y)) =
        fun y ↦ ((-sgn * Real.sin α) • n) y + ((sgn * Real.cos α) • n_perp) y :=
      funext fun y ↦ by dsimp only [Pi.smul_apply]; module
    have hadd := dirVecSurfaceGrad_add (νField x) (hn.const_smul (-sgn * Real.sin α))
      (hnp.const_smul (sgn * Real.cos α))
    have hs1 : dirVecSurfaceGrad (νField x) ((-sgn * Real.sin α) • n) x =
        (-sgn * Real.sin α) • dirVecSurfaceGrad (νField x) n x :=
      dirVecSurfaceGrad_smul (νField x) (-sgn * Real.sin α) hn
    have hs2 : dirVecSurfaceGrad (νField x) ((sgn * Real.cos α) • n_perp) x =
        (sgn * Real.cos α) • dirVecSurfaceGrad (νField x) n_perp x :=
      dirVecSurfaceGrad_smul (νField x) (sgn * Real.cos α) hnp
    rw [hfun, hadd, hs1, hs2, hg.grad_e₁, hg.grad_e₂, htx]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases hsgn with rfl | rfl <;> ring
  · rw [hg.grad_ν, htx, htpx]
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.vecMulVec_apply, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hcos : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith [hsc]
    rcases hsgn with rfl | rfl <;> (ring_nf; rw [hcos]; ring)
  · exact ht_eq.differentiableAt_iff.mpr
      (((hn.const_smul (Real.cos α)).add (hnp.const_smul (Real.sin α))).const_smul sgn)
  · exact htp_eq.differentiableAt_iff.mpr
      (((hn.const_smul (-Real.sin α)).add (hnp.const_smul (Real.cos α))).const_smul sgn)

/-- Cross product invariance of the rotated curvature connectors:
`d̂₁ × d̂₂ = d₁ × d₂`. -/
theorem crossProduct_rotated_curvatureConnectors (d₁ d₂ : Fin 3 → ℝ) {sgn α : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) :
    crossProduct (sgn • (Real.cos α • d₁ + Real.sin α • d₂))
      (sgn • (Real.cos α • d₂ - Real.sin α • d₁)) = crossProduct d₁ d₂ := by
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsc : Real.cos α * Real.cos α + Real.sin α * Real.sin α = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq α]
  have h21 : crossProduct d₂ d₁ = -crossProduct d₁ d₂ := (cross_anticomm d₁ d₂).symm
  simp only [map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
    cross_self, smul_zero, add_zero, zero_add, h21, smul_neg, smul_smul]
  have hexp : sgn • ((Real.cos α * (sgn * Real.cos α)) • crossProduct d₁ d₂ -
        -((Real.sin α * (sgn * Real.sin α)) • crossProduct d₁ d₂)) =
      ((sgn * sgn) * (Real.cos α * Real.cos α + Real.sin α * Real.sin α)) •
        crossProduct d₁ d₂ := by
    module
  rw [hexp, hsgn_sq, hsc, mul_one, one_smul]

/-- Gaussian curvature invariance under frame rotation: `K = (d̂₁ × d̂₂) · ν = (d₁ × d₂) · ν`. -/
theorem gaussianCurvatureFromConnectors_rotated (ν d₁ d₂ : Fin 3 → ℝ) {sgn α : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) :
    gaussianCurvatureFromConnectors ν
      (sgn • (Real.cos α • d₁ + Real.sin α • d₂))
      (sgn • (Real.cos α • d₂ - Real.sin α • d₁)) =
      gaussianCurvatureFromConnectors ν d₁ d₂ := by
  rw [gaussianCurvatureFromConnectors_def, gaussianCurvatureFromConnectors_def,
    crossProduct_rotated_curvatureConnectors d₁ d₂ hsgn]

/-- On a surface of unit negative Gaussian curvature (`K = -1`), tangential curvature connectors
satisfy `d₁ × d₂ = -ν`. -/
theorem crossProduct_eq_neg_normal_of_gaussianCurvature_eq_neg_one
    {e₁ e₂ ν d₁ d₂ : Fin 3 → ℝ} (hf : IsOrientedSurfaceFrame e₁ e₂ ν)
    (hd₁ : IsTangentialVec ν d₁) (hd₂ : IsTangentialVec ν d₂)
    (hK : gaussianCurvatureFromConnectors ν d₁ d₂ = -1) :
    crossProduct d₁ d₂ = -ν := by
  have hexp := crossProduct_tangential_expansion hf hd₁ hd₂
  have hdet := hf.gaussianCurvatureFromConnectors_eq hd₁ hd₂
  rw [hK] at hdet
  rw [hexp, ← hdet, neg_one_smul]

/-- Under gliding laws for `(t, t_perp, νField)` with spin connector `c_hat`,
`t_perp(x) · (∇_s t(x)) t_perp(x) = c_hat · t_perp(x)`. -/
theorem dotProduct_conormal_dirGrad_conormal_eq
    {t t_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c_hat d_hat₁ d_hat₂ x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (t x) (t_perp x) (νField x))
    (hg : HasGlidingLaws t t_perp νField c_hat d_hat₁ d_hat₂ x) :
    dotProduct (t_perp x) (dirVecSurfaceGrad (νField x) t x *ᵥ t_perp x) =
      dotProduct c_hat (t_perp x) := by
  have horth : dotProduct (t_perp x) (νField x) = 0 := by
    rw [dotProduct_comm]; exact hf.orth_ν_e₂
  rw [hg.grad_e₁, add_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hf.unit_e₂.dotProduct_self,
    horth, mul_one, mul_zero, add_zero]

/-- Intrinsic invariance of the uniform geodesic expression:
`t_perp(x) · (∇_c t(x)) t_perp(x) = t_perp(x) · (∇_s t(x)) t_perp(x) = c_hat · t_perp(x)`. -/
theorem dotProduct_conormal_covGrad_conormal_eq
    {t t_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c_hat d_hat₁ d_hat₂ x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (t x) (t_perp x) (νField x))
    (hg : HasGlidingLaws t t_perp νField c_hat d_hat₁ d_hat₂ x) :
    dotProduct (t_perp x) (covVecSurfaceGrad (νField x) t x *ᵥ t_perp x) =
      dotProduct (t_perp x) (dirVecSurfaceGrad (νField x) t x *ᵥ t_perp x) := by
  rw [covVecSurfaceGrad_eq_vecMulVec_of_glidingLaws hf hg, vecMulVec_mulVec_real,
    dotProduct_smul, smul_eq_mul, hf.unit_e₂.dotProduct_self, mul_one,
    dotProduct_conormal_dirGrad_conormal_eq hf hg]

/-- Under gliding laws for `(t, t_perp, νField)` with spin connector `c_hat`, the geodesic curvature
component `t_perp(x) · (∇_s t(x)) t(x) = (∇_s t(x))ᵀ t_perp(x) · t(x)` equals `c_hat · t(x)`. -/
theorem dotProduct_conormal_dirGrad_tangent_eq
    {t t_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c_hat d_hat₁ d_hat₂ x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (t x) (t_perp x) (νField x))
    (hg : HasGlidingLaws t t_perp νField c_hat d_hat₁ d_hat₂ x) :
    dotProduct (t_perp x) (dirVecSurfaceGrad (νField x) t x *ᵥ t x) = dotProduct c_hat (t x) ∧
      dotProduct ((dirVecSurfaceGrad (νField x) t x)ᵀ *ᵥ t_perp x) (t x) =
        dotProduct c_hat (t x) := by
  have horth : dotProduct (t_perp x) (νField x) = 0 := by
    rw [dotProduct_comm]; exact hf.orth_ν_e₂
  have h1 : dotProduct (t_perp x) (dirVecSurfaceGrad (νField x) t x *ᵥ t x) =
      dotProduct c_hat (t x) := by
    rw [hg.grad_e₁, add_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hf.unit_e₂.dotProduct_self,
      horth, mul_one, mul_zero, add_zero]
  refine ⟨h1, ?_⟩
  rw [mulVec_transpose, ← dotProduct_mulVec, h1]

/-- A congruence frame `(t, t_perp, νField)` is geodesic at `x` when `(t, t_perp, νField)` is an
oriented surface frame at `x`, `t` is differentiable at `x`, and the geodesic curvature
component `t_perp(x) · (∇_s t(x)) t(x)` vanishes. -/
def IsGeodesicCongruenceAt (t t_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) : Prop :=
  IsOrientedSurfaceFrame (t x) (t_perp x) (νField x) ∧
    DifferentiableAt ℝ t x ∧
    dotProduct (t_perp x) (dirVecSurfaceGrad (νField x) t x *ᵥ t x) = 0

theorem isGeodesicCongruenceAt_def (t t_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) :
    IsGeodesicCongruenceAt t t_perp νField x ↔
      IsOrientedSurfaceFrame (t x) (t_perp x) (νField x) ∧
        DifferentiableAt ℝ t x ∧
        dotProduct (t_perp x) (dirVecSurfaceGrad (νField x) t x *ᵥ t x) = 0 :=
  Iff.rfl

/-- Under gliding laws, `(t, t_perp, νField)` is a geodesic congruence at `x` if and only if
`c_hat · t(x) = 0`. -/
theorem isGeodesicCongruenceAt_iff_dotProduct_spinConnector
    {t t_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c_hat d_hat₁ d_hat₂ x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (t x) (t_perp x) (νField x))
    (hg : HasGlidingLaws t t_perp νField c_hat d_hat₁ d_hat₂ x) :
    IsGeodesicCongruenceAt t t_perp νField x ↔ dotProduct c_hat (t x) = 0 := by
  rw [isGeodesicCongruenceAt_def, (dotProduct_conormal_dirGrad_tangent_eq hf hg).1]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hf, hg.diff_e₁, h⟩⟩

/-- A congruence frame `(t, t_perp, νField)` is uniform geodesic with sign `sgn ∈ {1, -1}` at `x`
when it is a geodesic congruence at `x`, `t_perp(x) · (∇_s t(x)) t_perp(x) = sgn`, and
`sgn = 1 ∨ sgn = -1`. -/
def IsUniformGeodesicAt (t t_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (sgn : ℝ) (x : Fin 3 → ℝ) : Prop :=
  IsGeodesicCongruenceAt t t_perp νField x ∧
    dotProduct (t_perp x) (dirVecSurfaceGrad (νField x) t x *ᵥ t_perp x) = sgn ∧
    (sgn = 1 ∨ sgn = -1)

theorem isUniformGeodesicAt_def (t t_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (sgn : ℝ) (x : Fin 3 → ℝ) :
    IsUniformGeodesicAt t t_perp νField sgn x ↔
      IsGeodesicCongruenceAt t t_perp νField x ∧
        dotProduct (t_perp x) (dirVecSurfaceGrad (νField x) t x *ᵥ t_perp x) = sgn ∧
        (sgn = 1 ∨ sgn = -1) :=
  Iff.rfl

/-- Forward direction: a rotated frame `(t, t_perp)` obtained from a uniform frame `(n, n_perp)`
with `c = (-sin α) • n + cos α • n_perp` satisfies `IsUniformGeodesicAt t t_perp νField sgn x`. -/
theorem uniform_rotated_frame_isUniformGeodesicAt
    {n n_perp t t_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {d₁ d₂ x : Fin 3 → ℝ} {sgn α : ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : HasGlidingLaws n n_perp νField
      ((-Real.sin α) • n x + Real.cos α • n_perp x) d₁ d₂ x)
    (hn : DifferentiableAt ℝ n x) (hnp : DifferentiableAt ℝ n_perp x)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (ht_eq : t =ᶠ[𝓝 x] fun y ↦ sgn • (Real.cos α • n y + Real.sin α • n_perp y))
    (htp_eq : t_perp =ᶠ[𝓝 x] fun y ↦ sgn • ((-Real.sin α) • n y + Real.cos α • n_perp y)) :
    IsUniformGeodesicAt t t_perp νField sgn x := by
  have hf_t : IsOrientedSurfaceFrame (t x) (t_perp x) (νField x) := by
    rw [ht_eq.self_of_nhds, htp_eq.self_of_nhds]
    exact isOrientedSurfaceFrame_rotated hf hsgn
  have hg_t := hasGlidingLaws_rotated_tangent_frame hg hn hnp hsgn ht_eq htp_eq
  rw [isUniformGeodesicAt_def, isGeodesicCongruenceAt_iff_dotProduct_spinConnector hf_t hg_t,
    dotProduct_conormal_dirGrad_conormal_eq hf_t hg_t]
  have hspin : (-Real.sin α) • n x + Real.cos α • n_perp x = sgn • t_perp x := by
    rw [htp_eq.self_of_nhds, smul_smul]
    have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    rw [hsgn_sq, one_smul]
  rw [hspin, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    hf_t.orth_e₂_e₁, hf_t.unit_e₂.dotProduct_self, mul_zero, mul_one]
  exact ⟨rfl, rfl, hsgn⟩

/-- **Uniform Geodesic Equivalence Theorem**: under gliding laws for `(t, t_perp, νField)` with
spin connector `c_hat` and `sgn ∈ {1, -1}`, `IsUniformGeodesicAt t t_perp νField sgn x` holds if
and only if `c_hat = sgn • t_perp(x)`. -/
theorem isUniformGeodesicAt_iff_spinConnector_eq
    {t t_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c_hat d_hat₁ d_hat₂ x : Fin 3 → ℝ}
    {sgn : ℝ}
    (hf : IsOrientedSurfaceFrame (t x) (t_perp x) (νField x))
    (hg : HasGlidingLaws t t_perp νField c_hat d_hat₁ d_hat₂ x)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    IsUniformGeodesicAt t t_perp νField sgn x ↔ c_hat = sgn • t_perp x := by
  rw [isUniformGeodesicAt_def, isGeodesicCongruenceAt_iff_dotProduct_spinConnector hf hg,
    dotProduct_conormal_dirGrad_conormal_eq hf hg]
  constructor
  · rintro ⟨hct, hctp, _⟩
    have hexp := hf.tangential_expansion hg.tang_c
    rw [hct, hctp, zero_smul, zero_add] at hexp
    exact hexp
  · intro hc
    rw [hc, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hf.orth_e₂_e₁,
      hf.unit_e₂.dotProduct_self, mul_zero, mul_one]
    exact ⟨rfl, rfl, hsgn⟩

/-- Unsigned `±1` characterization of uniform geodesics: for a geodesic congruence
`(t, t_perp, νField)`, `(t_perp · (∇_s t) t_perp) ^ 2 = 1` if and only if `c_hat = t_perp` or
`c_hat = -t_perp`. -/
theorem isGeodesic_uniform_sq_eq_one_iff_spinConnector_pm
    {t t_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c_hat d_hat₁ d_hat₂ x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (t x) (t_perp x) (νField x))
    (hg : HasGlidingLaws t t_perp νField c_hat d_hat₁ d_hat₂ x) :
    (IsGeodesicCongruenceAt t t_perp νField x ∧
        (dotProduct (t_perp x) (dirVecSurfaceGrad (νField x) t x *ᵥ t_perp x)) ^ 2 = 1) ↔
      (c_hat = t_perp x ∨ c_hat = -t_perp x) := by
  constructor
  · rintro ⟨hgeo, hsq⟩
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · left
      have hu : IsUniformGeodesicAt t t_perp νField 1 x := ⟨hgeo, h1, Or.inl rfl⟩
      simpa only [one_smul] using
        (isUniformGeodesicAt_iff_spinConnector_eq hf hg (Or.inl rfl)).mp hu
    · right
      have hu : IsUniformGeodesicAt t t_perp νField (-1) x := ⟨hgeo, hm1, Or.inr rfl⟩
      simpa only [neg_one_smul] using
        (isUniformGeodesicAt_iff_spinConnector_eq hf hg (Or.inr rfl)).mp hu
  · rintro (h1 | hm1)
    · have hu := (isUniformGeodesicAt_iff_spinConnector_eq hf hg (Or.inl rfl)).mpr
        (by simpa using h1)
      exact ⟨hu.1, by rw [hu.2.1, one_pow]⟩
    · have hu := (isUniformGeodesicAt_iff_spinConnector_eq hf hg (Or.inr rfl)).mpr
        (by simpa using hm1)
      exact ⟨hu.1, by rw [hu.2.1]; norm_num⟩

end UniformGeodesicCharacterization

/-! ### 4. Duality theorem, repaired sign law, and curved `K = -1` witness/counterexample -/

section DualityTheorem

/-- Rotating a uniform geodesic frame `(t, t_perp, νField)` with spin connector `sgn • t_perp(x)`
(`sgn ∈ {1, -1}`) by any constant angle `α` yields an oriented surface frame `(n, n_perp, νField)`
whose gliding laws retain the exact same spin connector
`c = sgn • t_perp(x) = -sin α n + cos α n_perp`. -/
theorem hasGlidingLaws_duality
    {t t_perp n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {d_hat₁ d_hat₂ x : Fin 3 → ℝ}
    {sgn α : ℝ}
    (hf : IsOrientedSurfaceFrame (t x) (t_perp x) (νField x))
    (hg : HasGlidingLaws t t_perp νField (sgn • t_perp x) d_hat₁ d_hat₂ x)
    (ht : DifferentiableAt ℝ t x) (htp : DifferentiableAt ℝ t_perp x)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hn_eq : n =ᶠ[𝓝 x] fun y ↦ sgn • (Real.cos α • t y - Real.sin α • t_perp y))
    (hnp_eq : n_perp =ᶠ[𝓝 x] fun y ↦ sgn • (Real.sin α • t y + Real.cos α • t_perp y)) :
    IsOrientedSurfaceFrame (n x) (n_perp x) (νField x) ∧
      HasGlidingLaws n n_perp νField (sgn • t_perp x)
        (sgn • (Real.cos α • d_hat₁ - Real.sin α • d_hat₂))
        (sgn • (Real.sin α • d_hat₁ + Real.cos α • d_hat₂)) x ∧
      sgn • t_perp x = (-Real.sin α) • n x + Real.cos α • n_perp x := by
  have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hn_eq' : n =ᶠ[𝓝 x] fun y ↦ sgn • (Real.cos (-α) • t y + Real.sin (-α) • t_perp y) :=
    hn_eq.mono fun y hy ↦ by
      rw [hy, Real.cos_neg, Real.sin_neg]
      module
  have hnp_eq' :
      n_perp =ᶠ[𝓝 x] fun y ↦ sgn • ((-Real.sin (-α)) • t y + Real.cos (-α) • t_perp y) :=
    hnp_eq.mono fun y hy ↦ by
      rw [hy, Real.cos_neg, Real.sin_neg, neg_neg]
  have hf_n : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x) := by
    rw [hn_eq'.self_of_nhds, hnp_eq'.self_of_nhds]
    exact isOrientedSurfaceFrame_rotated hf hsgn
  have hg_raw := hasGlidingLaws_rotated_tangent_frame hg ht htp hsgn hn_eq' hnp_eq'
  have hg_n : HasGlidingLaws n n_perp νField (sgn • t_perp x)
      (sgn • (Real.cos α • d_hat₁ - Real.sin α • d_hat₂))
      (sgn • (Real.sin α • d_hat₁ + Real.cos α • d_hat₂)) x := by
    have hd1 : sgn • (Real.cos (-α) • d_hat₁ + Real.sin (-α) • d_hat₂) =
        sgn • (Real.cos α • d_hat₁ - Real.sin α • d_hat₂) := by
      rw [Real.cos_neg, Real.sin_neg]
      module
    have hd2 : sgn • (Real.cos (-α) • d_hat₂ - Real.sin (-α) • d_hat₁) =
        sgn • (Real.sin α • d_hat₁ + Real.cos α • d_hat₂) := by
      rw [Real.cos_neg, Real.sin_neg]
      module
    rwa [← hd1, ← hd2]
  have hspin : sgn • t_perp x = (-Real.sin α) • n x + Real.cos α • n_perp x := by
    rw [hn_eq.self_of_nhds, hnp_eq.self_of_nhds]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    have hcos : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith [hsc]
    ring_nf
    rw [hcos]
    ring
  exact ⟨hf_n, hg_n, hspin⟩

/-- **Duality / Reconstruction Theorem (Repaired Sign Law)**: for either sign `sgn ∈ {1, -1}` in a
uniform geodesic congruence (`ĉ = sgn • t_perp`), the reconstructed field
`n = sgn • (cos α • t - sin α • t_perp)` satisfies `div_s n = div_c n = cos α` and the repaired
curl identity `-b_perp = curl_s n · ν = curl_c n · ν = -sin α`. -/
theorem duality_splay_and_bend
    {t t_perp n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {d_hat₁ d_hat₂ x : Fin 3 → ℝ}
    {sgn α : ℝ}
    (hf : IsOrientedSurfaceFrame (t x) (t_perp x) (νField x))
    (hg : HasGlidingLaws t t_perp νField (sgn • t_perp x) d_hat₁ d_hat₂ x)
    (ht : DifferentiableAt ℝ t x) (htp : DifferentiableAt ℝ t_perp x)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hn_eq : n =ᶠ[𝓝 x] fun y ↦ sgn • (Real.cos α • t y - Real.sin α • t_perp y))
    (hnp_eq : n_perp =ᶠ[𝓝 x] fun y ↦ sgn • (Real.sin α • t y + Real.cos α • t_perp y)) :
    divs (νField x) n x = Real.cos α ∧
      divc (νField x) n x = Real.cos α ∧
      dotProduct (curls (νField x) n x) (νField x) = -Real.sin α ∧
      dotProduct (curlc (νField x) n x) (νField x) = -Real.sin α := by
  obtain ⟨hf_n, hg_n, hspin⟩ := hasGlidingLaws_duality hf hg ht htp hsgn hn_eq hnp_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [divs_eq_dotProduct_spinConnector hg_n, hspin]
    simp [add_dotProduct, smul_dotProduct, hf_n.orth_e₁_e₂, hf_n.unit_e₂.dotProduct_self]
  · rw [divc_eq_dotProduct_spinConnector hf_n hg_n, hspin]
    simp [add_dotProduct, smul_dotProduct, hf_n.orth_e₁_e₂, hf_n.unit_e₂.dotProduct_self]
  · rw [dotProduct_curls_normal_eq_dotProduct_spinConnector hf_n hg_n, hspin]
    simp [add_dotProduct, smul_dotProduct, hf_n.unit_e₁.dotProduct_self, hf_n.orth_e₂_e₁]
  · rw [dotProduct_curlc_normal_eq_dotProduct_spinConnector hf_n hg_n, hspin]
    simp [add_dotProduct, smul_dotProduct, hf_n.unit_e₁.dotProduct_self, hf_n.orth_e₂_e₁]

/-- Conjugate uniform geodesic congruences (`sgn = 1` and `sgn = -1`) at the same constant angle `α`
generate uniform fields with identical splay and bend distortion components (`cos α` and `-sin α`).
-/
theorem duality_preserves_distortion
    {t₁ t₁_perp t₂ t₂_perp n₁ n₁_perp n₂ n₂_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {d₁₁ d₁₂ d₂₁ d₂₂ x : Fin 3 → ℝ} {α : ℝ}
    (hf₁ : IsOrientedSurfaceFrame (t₁ x) (t₁_perp x) (νField x))
    (hg₁ : HasGlidingLaws t₁ t₁_perp νField (t₁_perp x) d₁₁ d₁₂ x)
    (ht₁ : DifferentiableAt ℝ t₁ x) (htp₁ : DifferentiableAt ℝ t₁_perp x)
    (hn₁_eq : n₁ =ᶠ[𝓝 x] fun y ↦ Real.cos α • t₁ y - Real.sin α • t₁_perp y)
    (hnp₁_eq : n₁_perp =ᶠ[𝓝 x] fun y ↦ Real.sin α • t₁ y + Real.cos α • t₁_perp y)
    (hf₂ : IsOrientedSurfaceFrame (t₂ x) (t₂_perp x) (νField x))
    (hg₂ : HasGlidingLaws t₂ t₂_perp νField (-t₂_perp x) d₂₁ d₂₂ x)
    (ht₂ : DifferentiableAt ℝ t₂ x) (htp₂ : DifferentiableAt ℝ t₂_perp x)
    (hn₂_eq : n₂ =ᶠ[𝓝 x] fun y ↦ -(Real.cos α • t₂ y - Real.sin α • t₂_perp y))
    (hnp₂_eq : n₂_perp =ᶠ[𝓝 x] fun y ↦ -(Real.sin α • t₂ y + Real.cos α • t₂_perp y)) :
    divs (νField x) n₁ x = divs (νField x) n₂ x ∧
      dotProduct (curls (νField x) n₁ x) (νField x) =
        dotProduct (curls (νField x) n₂ x) (νField x) := by
  have h1 := duality_splay_and_bend hf₁ (by simpa only [one_smul] using hg₁) ht₁ htp₁
    (Or.inl rfl) (by simpa only [one_smul] using hn₁_eq) (by simpa only [one_smul] using hnp₁_eq)
  have h2 := duality_splay_and_bend hf₂ (by simpa only [neg_one_smul] using hg₂) ht₂ htp₂
    (Or.inr rfl) (by simpa only [neg_one_smul] using hn₂_eq)
    (by simpa only [neg_one_smul] using hnp₂_eq)
  exact ⟨h1.1.trans h2.1.symm, h1.2.2.1.trans h2.2.2.1.symm⟩

/-- Global director negation `(n, n_perp) ↦ (-n, -n_perp)` preserves the oriented surface frame and
spin connector `c`, and reverses both `div_s n` and `curl_s n · ν` to their opposites (unlike
duality conjugation). -/
theorem neg_nematicFrame_negates_distortion
    {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x) :
    IsOrientedSurfaceFrame ((-n) x) ((-n_perp) x) (νField x) ∧
      HasGlidingLaws (-n) (-n_perp) νField c (-d₁) (-d₂) x ∧
      divs (νField x) (-n) x = -divs (νField x) n x ∧
      dotProduct (curls (νField x) (-n) x) (νField x) =
        -dotProduct (curls (νField x) n x) (νField x) := by
  have hf_neg : IsOrientedSurfaceFrame ((-n) x) ((-n_perp) x) (νField x) := by
    refine ⟨hf.unit_e₁.neg, hf.unit_e₂.neg, hf.unit_ν, ?_, ?_⟩
    · simp only [Pi.neg_apply, neg_dotProduct, dotProduct_neg, neg_neg, hf.orth_e₁_e₂]
    · simp only [Pi.neg_apply, map_neg, LinearMap.neg_apply, neg_neg, hf.cross_e₁_e₂]
  have hgrad_neg (v : (Fin 3 → ℝ) → Fin 3 → ℝ) :
      dirVecSurfaceGrad (νField x) (-v) x = -dirVecSurfaceGrad (νField x) v x := by
    ext i j
    rw [dirVecSurfaceGrad_def, dirVecSurfaceGrad_def, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ambientJacobian_apply, ambientJacobian_apply]
    have hfun : (fun y ↦ (-v) y i) = fun y ↦ (-1 : ℝ) * v y i := by funext y; simp
    have hfd' : fderiv ℝ (fun y ↦ (-1 : ℝ) * v y i) x (Pi.single k 1) =
        -(fderiv ℝ (fun y ↦ v y i) x (Pi.single k 1)) := by
      have hc : (fun y ↦ (-1 : ℝ) * v y i) = (-1 : ℝ) • fun y ↦ v y i := by
        funext y; simp
      rw [hc]
      by_cases hd : DifferentiableAt ℝ (fun y ↦ v y i) x
      · rw [fderiv_const_smul hd (-1 : ℝ)]
        simp
      · rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt]
        · simp
        · intro hd2
          apply hd
          have heq : (fun y ↦ v y i) = (-1 : ℝ) • ((-1 : ℝ) • fun y ↦ v y i) := by
            funext y; simp
          rw [heq]
          exact hd2.const_smul (-1 : ℝ)
    rw [hfun, hfd']
    ring
  have hg_neg : HasGlidingLaws (-n) (-n_perp) νField c (-d₁) (-d₂) x := by
    refine ⟨hg.tang_c, hg.tang_d₁.neg, hg.tang_d₂.neg, ?_, ?_, ?_,
      hg.diff_e₁.neg, hg.diff_e₂.neg, hg.diff_ν⟩
    · rw [hgrad_neg n, hg.grad_e₁]
      ext i j
      simp [Matrix.vecMulVec_apply]
      ring
    · rw [hgrad_neg n_perp, hg.grad_e₂]
      ext i j
      simp [Matrix.vecMulVec_apply]
      ring
    · rw [hg.grad_ν]
      ext i j
      simp [Matrix.vecMulVec_apply]
  refine ⟨hf_neg, hg_neg, ?_, ?_⟩
  · rw [divs_eq_dotProduct_spinConnector hg_neg,
      divs_eq_dotProduct_spinConnector hg, Pi.neg_apply, dotProduct_neg]
  · rw [dotProduct_curls_normal_eq_dotProduct_spinConnector hf_neg hg_neg,
      dotProduct_curls_normal_eq_dotProduct_spinConnector hf hg, Pi.neg_apply, dotProduct_neg]

/-- Reversing the orientation of the geodesic frame `(t, t_perp) ↦ (-t, -t_perp)` switches the
sign in `ĉ = sgn • t_perp` to `(-sgn) • (-t_perp)` while keeping the reconstructed director frame
`(n, n_perp)` unchanged. -/
theorem reverse_geodesicOrientation_preserves_nematic
    {t t_perp : Fin 3 → ℝ} {sgn α : ℝ} :
    sgn • t_perp = (-sgn) • (-t_perp) ∧
      (-sgn) • (Real.cos α • (-t) - Real.sin α • (-t_perp)) =
        sgn • (Real.cos α • t - Real.sin α • t_perp) ∧
      (-sgn) • (Real.sin α • (-t) + Real.cos α • (-t_perp)) =
        sgn • (Real.sin α • t + Real.cos α • t_perp) := by
  refine ⟨?_, ?_, ?_⟩ <;> module

/-! #### Curved `K = -1` pseudosphere witness and saddle counterexample to duality curl sign -/

private abbrev coordProj (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i

private def saddleNormal (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  implicitUnitNormal ![-(p 0), p 1, 1]

private def saddleGeodesicTangent (sgn : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  implicitUnitNormal ![1, sgn * p 1, p 0 - sgn * p 1 ^ 2]

private def saddleGeodesicConormal (sgn : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  conormal (saddleNormal p) (saddleGeodesicTangent sgn p)

private def saddleNormalLin : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ match i with | 0 => -coordProj 0 | 1 => coordProj 1 | 2 => 0

private def saddleTangentLin (sgn : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ match i with
    | 0 => 0 | 1 => sgn • coordProj 1 | 2 => coordProj 0

private lemma saddleNormal_hasFDerivAt_zero :
    HasFDerivAt saddleNormal saddleNormalLin 0 := by
  let u : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun p ↦ ![-(p 0), p 1, 1]
  have hu : HasFDerivAt u saddleNormalLin 0 := by
    have hcomp : u = fun p i ↦ match i with
        | 0 => -(coordProj 0 p) | 1 => coordProj 1 p | 2 => (1 : ℝ) := by
      funext p i; fin_cases i <;> rfl
    rw [hcomp, saddleNormalLin, hasFDerivAt_pi]
    intro i; fin_cases i
    · exact (coordProj 0).hasFDerivAt.neg
    · exact (coordProj 1).hasFDerivAt
    · exact hasFDerivAt_const (1 : ℝ) 0
  have hu0 : IsUnitNormal (u 0) := by
    rw [isUnitNormal_def]; simp [u, dotProduct, Fin.sum_univ_three]
  have horth : ∀ v : Fin 3 → ℝ, dotProduct (u 0) (saddleNormalLin v) = 0 := fun v ↦ by
    simp [u, saddleNormalLin, dotProduct, Fin.sum_univ_three]
  exact hasFDerivAt_implicitUnitNormal_at_zero hu hu0 horth

private lemma saddleGeodesicTangent_hasFDerivAt_zero (sgn : ℝ) :
    HasFDerivAt (saddleGeodesicTangent sgn) (saddleTangentLin sgn) 0 := by
  let u : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun p ↦ ![1, sgn * p 1, p 0 - sgn * p 1 ^ 2]
  have hu : HasFDerivAt u (saddleTangentLin sgn) 0 := by
    have hcomp : u = fun p i ↦ (match i with
        | 0 => fun _ : Fin 3 → ℝ ↦ (1 : ℝ) | 1 => fun q : Fin 3 → ℝ ↦ sgn * q 1
        | 2 => fun q : Fin 3 → ℝ ↦ q 0 - sgn * q 1 ^ 2) p := by
      funext p i; fin_cases i <;> rfl
    rw [hcomp, saddleTangentLin, hasFDerivAt_pi]
    intro i; fin_cases i <;> dsimp
    · exact hasFDerivAt_const (1 : ℝ) 0
    · convert (coordProj 1).hasFDerivAt.const_smul sgn using 1; ext v; simp
    · have hp0 : HasFDerivAt (fun p : Fin 3 → ℝ ↦ p 0) (coordProj 0) 0 :=
        (coordProj 0).hasFDerivAt
      have hp1 : HasFDerivAt (fun p : Fin 3 → ℝ ↦ p 1) (coordProj 1) 0 :=
        (coordProj 1).hasFDerivAt
      have hsq1 : HasFDerivAt (fun p : Fin 3 → ℝ ↦ p 1 * p 1) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
        convert hp1.fun_mul hp1 using 1; ext v; simp
      have hfn : (fun p : Fin 3 → ℝ ↦ p 0 - sgn * p 1 ^ 2) =
          (fun p : Fin 3 → ℝ ↦ p 0) - sgn • (fun p ↦ p 1 * p 1) := by
        funext p; simp [pow_two, smul_eq_mul]
      rw [hfn]
      convert hp0.sub (hsq1.const_smul sgn) using 1; ext v; simp
  have hu0 : IsUnitNormal (u 0) := by
    rw [isUnitNormal_def]; simp [u, dotProduct, Fin.sum_univ_three]
  have horth : ∀ v : Fin 3 → ℝ, dotProduct (u 0) (saddleTangentLin sgn v) = 0 := fun v ↦ by
    simp [u, saddleTangentLin, dotProduct, Fin.sum_univ_three]
  exact hasFDerivAt_implicitUnitNormal_at_zero hu hu0 horth

private lemma saddleNormal_zero : saddleNormal 0 = ![0, 0, 1] := by
  ext i; fin_cases i <;> simp [saddleNormal, implicitUnitNormal_def, dotProduct, Fin.sum_univ_three]

private lemma saddleGeodesicTangent_zero (sgn : ℝ) :
    saddleGeodesicTangent sgn 0 = ![1, 0, 0] := by
  ext i
  fin_cases i <;>
    simp [saddleGeodesicTangent, implicitUnitNormal_def, dotProduct, Fin.sum_univ_three]

private lemma saddleGeodesicConormal_zero (sgn : ℝ) :
    saddleGeodesicConormal sgn 0 = ![0, 1, 0] := by
  rw [saddleGeodesicConormal, saddleNormal_zero, saddleGeodesicTangent_zero, conormal_def]
  ext i; fin_cases i <;> simp [crossProduct]

private lemma saddleConormal_hasFDerivAt_zero (sgn : ℝ) :
    HasFDerivAt (saddleGeodesicConormal sgn)
      (ContinuousLinearMap.pi fun i ↦ match i with
        | 0 => (-sgn) • coordProj 1 | 1 => 0 | 2 => -(coordProj 1)) 0 := by
  have hνi (i : Fin 3) : HasFDerivAt (fun p ↦ saddleNormal p i)
      ((coordProj i).comp saddleNormalLin) 0 :=
    (coordProj i).hasFDerivAt.comp 0 saddleNormal_hasFDerivAt_zero
  have hti (i : Fin 3) : HasFDerivAt (fun p ↦ saddleGeodesicTangent sgn p i)
      ((coordProj i).comp (saddleTangentLin sgn)) 0 :=
    (coordProj i).hasFDerivAt.comp 0 (saddleGeodesicTangent_hasFDerivAt_zero sgn)
  have hν0 : saddleNormal 0 = ![0, 0, 1] := saddleNormal_zero
  have ht0 : saddleGeodesicTangent sgn 0 = ![1, 0, 0] := saddleGeodesicTangent_zero sgn
  rw [hasFDerivAt_pi]
  intro i; fin_cases i <;> dsimp
  · have hcomp : (fun p ↦ saddleGeodesicConormal sgn p 0) =
        (fun p ↦ saddleNormal p 1) * (fun p ↦ saddleGeodesicTangent sgn p 2) -
          (fun p ↦ saddleNormal p 2) * (fun p ↦ saddleGeodesicTangent sgn p 1) := by
      funext p; simp [saddleGeodesicConormal, conormal_def, crossProduct]
    rw [hcomp]; convert ((hνi 1).mul (hti 2)).sub ((hνi 2).mul (hti 1)) using 1
    ext v; simp [hν0, ht0, saddleNormalLin, saddleTangentLin]
  · have hcomp : (fun p ↦ saddleGeodesicConormal sgn p 1) =
        (fun p ↦ saddleNormal p 2) * (fun p ↦ saddleGeodesicTangent sgn p 0) -
          (fun p ↦ saddleNormal p 0) * (fun p ↦ saddleGeodesicTangent sgn p 2) := by
      funext p; simp [saddleGeodesicConormal, conormal_def, crossProduct]
    rw [hcomp]; convert ((hνi 2).mul (hti 0)).sub ((hνi 0).mul (hti 2)) using 1
    ext v; simp [hν0, ht0, saddleNormalLin, saddleTangentLin]
  · have hcomp : (fun p ↦ saddleGeodesicConormal sgn p 2) =
        (fun p ↦ saddleNormal p 0) * (fun p ↦ saddleGeodesicTangent sgn p 1) -
          (fun p ↦ saddleNormal p 1) * (fun p ↦ saddleGeodesicTangent sgn p 0) := by
      funext p; simp [saddleGeodesicConormal, conormal_def, crossProduct]
    rw [hcomp]; convert ((hνi 0).mul (hti 1)).sub ((hνi 1).mul (hti 0)) using 1
    ext v; simp [hν0, ht0, saddleNormalLin, saddleTangentLin]

/-- The saddle frame `(saddleGeodesicTangent sgn, saddleGeodesicConormal sgn, saddleNormal)` is an
oriented surface frame at every point of `ℝ³`, has symmetric Weingarten map with Gaussian curvature
`K = -1` at the origin, and satisfies the uniform geodesic gliding laws with spin connector
`sgn • t_perp(0)`. -/
private lemma saddle_uniform_geodesic_properties (sgn : ℝ) :
    (∀ p, IsOrientedSurfaceFrame (saddleGeodesicTangent sgn p)
      (saddleGeodesicConormal sgn p) (saddleNormal p)) ∧
      DifferentiableAt ℝ (saddleGeodesicTangent sgn) 0 ∧
      DifferentiableAt ℝ (saddleGeodesicConormal sgn) 0 ∧
      (weingartenMap saddleNormal 0)ᵀ = weingartenMap saddleNormal 0 ∧
      HasGlidingLaws (saddleGeodesicTangent sgn) (saddleGeodesicConormal sgn) saddleNormal
        (sgn • saddleGeodesicConormal sgn 0) ![1, 0, 0] ![0, -1, 0] 0 ∧
      gaussianCurvatureFromConnectors (saddleNormal 0) ![1, 0, 0] ![0, -1, 0] = -1 := by
  have horth_all (p : Fin 3 → ℝ) :
      dotProduct (saddleNormal p) (saddleGeodesicTangent sgn p) = 0 := by
    simp only [saddleNormal, saddleGeodesicTangent, implicitUnitNormal_def, dotProduct,
      Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one]
    ring
  have hframe (p : Fin 3 → ℝ) : IsOrientedSurfaceFrame (saddleGeodesicTangent sgn p)
      (saddleGeodesicConormal sgn p) (saddleNormal p) := by
    have hν_u : IsUnitNormal (saddleNormal p) := isUnitNormal_implicitUnitNormal fun h0 ↦ by
      have h2 := congrFun h0 2; simp at h2
    have ht_u : IsUnitNormal (saddleGeodesicTangent sgn p) :=
      isUnitNormal_implicitUnitNormal fun h0 ↦ by
        have h00 := congrFun h0 0; simp at h00
    exact isOrientedSurfaceFrame_of_unit_orth ht_u hν_u (horth_all p)
  have hgrad_ν : weingartenMap saddleNormal 0 =
      -Matrix.vecMulVec (saddleGeodesicTangent sgn 0) ![1, 0, 0] -
        Matrix.vecMulVec (saddleGeodesicConormal sgn 0) ![0, -1, 0] := by
    rw [weingartenMap_def, dirVecSurfaceGrad_of_hasFDerivAt saddleNormal_hasFDerivAt_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [saddleNormalLin, saddleNormal_zero, saddleGeodesicTangent_zero,
        saddleGeodesicConormal_zero, tangentProj_apply, Matrix.mul_apply, Fin.sum_univ_three]
  have hsymm : (weingartenMap saddleNormal 0)ᵀ = weingartenMap saddleNormal 0 := by
    rw [hgrad_ν, saddleGeodesicTangent_zero, saddleGeodesicConormal_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hgrad_t : dirVecSurfaceGrad (saddleNormal 0) (saddleGeodesicTangent sgn) 0 =
      Matrix.vecMulVec (saddleGeodesicConormal sgn 0) (sgn • saddleGeodesicConormal sgn 0) +
        Matrix.vecMulVec (saddleNormal 0) ![1, 0, 0] := by
    rw [dirVecSurfaceGrad_of_hasFDerivAt (saddleGeodesicTangent_hasFDerivAt_zero sgn)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [saddleTangentLin, saddleNormal_zero, saddleGeodesicConormal_zero, tangentProj_apply,
        Matrix.mul_apply, Fin.sum_univ_three]
  have hgrad_tp : dirVecSurfaceGrad (saddleNormal 0) (saddleGeodesicConormal sgn) 0 =
      -Matrix.vecMulVec (saddleGeodesicTangent sgn 0) (sgn • saddleGeodesicConormal sgn 0) +
        Matrix.vecMulVec (saddleNormal 0) ![0, -1, 0] := by
    rw [dirVecSurfaceGrad_of_hasFDerivAt (saddleConormal_hasFDerivAt_zero sgn)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [saddleNormal_zero, saddleGeodesicTangent_zero, saddleGeodesicConormal_zero,
        tangentProj_apply, Matrix.mul_apply, Fin.sum_univ_three]
  have hg : HasGlidingLaws (saddleGeodesicTangent sgn) (saddleGeodesicConormal sgn) saddleNormal
      (sgn • saddleGeodesicConormal sgn 0) ![1, 0, 0] ![0, -1, 0] 0 := by
    refine ⟨(hframe 0).tang_e₂.smul sgn, ?_, ?_, hgrad_t, hgrad_tp, hgrad_ν,
      (saddleGeodesicTangent_hasFDerivAt_zero sgn).differentiableAt,
      (saddleConormal_hasFDerivAt_zero sgn).differentiableAt,
      saddleNormal_hasFDerivAt_zero.differentiableAt⟩
    · simp [saddleNormal_zero, dotProduct, Fin.sum_univ_three]
    · simp [saddleNormal_zero, dotProduct, Fin.sum_univ_three]
  have hK : gaussianCurvatureFromConnectors (saddleNormal 0) ![1, 0, 0] ![0, -1, 0] = -1 := by
    simp [gaussianCurvatureFromConnectors_def, saddleNormal_zero, crossProduct, dotProduct,
      Fin.sum_univ_three]
  exact ⟨hframe, hg.diff_e₁, hg.diff_e₂, hsymm, hg, hK⟩

/-- Intended-domain non-vacuity witness on an open neighborhood `U` of an embedded `K = -1`
level-set surface `{Φ = 0}` (Beltrami's pseudosphere inside the cylindrical shell
`{p | 0 < p₀² + p₁² < 1}`): for both `sgn = 1` and `sgn = -1` and any constant `α : ℝ`, there exist
smooth frames satisfying `IsOrientedSurfaceFrame`, `HasGlidingLaws`, symmetric Weingarten map,
`K = -1`, `IsUniformGeodesicAt`, and a reconstructed nematic field `n` with
`div_s n = div_c n = cos α` and `curl_s n · ν = curl_c n · ν = -sin α` everywhere on `U`. -/
theorem exists_curved_uniformGeodesic_duality (sgn α : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∃ (U : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ)
      (t t_perp n n_perp νField d_hat₁ d_hat₂ d₁ d₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (x : Fin 3 → ℝ),
      IsOpen U ∧ x ∈ U ∧ Φ x = 0 ∧
      (∀ y ∈ U, DifferentiableAt ℝ Φ y ∧ ambientGrad Φ y ≠ 0 ∧
        νField y = implicitUnitNormal (ambientGrad Φ y) ∧
        DifferentiableAt ℝ t y ∧ DifferentiableAt ℝ t_perp y ∧
        DifferentiableAt ℝ n y ∧ DifferentiableAt ℝ n_perp y ∧ DifferentiableAt ℝ νField y ∧
        IsOrientedSurfaceFrame (t y) (t_perp y) (νField y) ∧
        (weingartenMap νField y)ᵀ = weingartenMap νField y ∧
        gaussianCurvatureFromConnectors (νField y) (d_hat₁ y) (d_hat₂ y) = -1 ∧
        HasGlidingLaws t t_perp νField (sgn • t_perp y) (d_hat₁ y) (d_hat₂ y) y ∧
        IsUniformGeodesicAt t t_perp νField sgn y ∧
        n y = sgn • (Real.cos α • t y - Real.sin α • t_perp y) ∧
        n_perp y = sgn • (Real.sin α • t y + Real.cos α • t_perp y) ∧
        IsOrientedSurfaceFrame (n y) (n_perp y) (νField y) ∧
        HasGlidingLaws n n_perp νField (sgn • t_perp y) (d₁ y) (d₂ y) y ∧
        divs (νField y) n y = Real.cos α ∧ divc (νField y) n y = Real.cos α ∧
        dotProduct (curls (νField y) n y) (νField y) = -Real.sin α ∧
        dotProduct (curlc (νField y) n y) (νField y) = -Real.sin α) := by
  let t : (Fin 3 → ℝ) → Fin 3 → ℝ := fun p ↦ (-sgn) • psAmbientEv p
  let t_perp : (Fin 3 → ℝ) → Fin 3 → ℝ := fun p ↦ sgn • psAmbientEu p
  let d_hat₁ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun p ↦ (-sgn) • psAmbientCurvV p
  let d_hat₂ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun p ↦ sgn • psAmbientCurvU p
  let n : (Fin 3 → ℝ) → Fin 3 → ℝ := fun p ↦ sgn • (Real.cos α • t p - Real.sin α • t_perp p)
  let n_perp : (Fin 3 → ℝ) → Fin 3 → ℝ :=
    fun p ↦ sgn • (Real.sin α • t p + Real.cos α • t_perp p)
  let d₁ : (Fin 3 → ℝ) → Fin 3 → ℝ :=
    fun p ↦ sgn • (Real.cos α • d_hat₁ p - Real.sin α • d_hat₂ p)
  let d₂ : (Fin 3 → ℝ) → Fin 3 → ℝ :=
    fun p ↦ sgn • (Real.sin α • d_hat₁ p + Real.cos α • d_hat₂ p)
  refine ⟨psShell, psImplicitPhi, t, t_perp, n, n_perp, psAmbientNormal, d_hat₁, d_hat₂, d₁, d₂,
    ![1 / 2, 0, Real.log (2 + Real.sqrt 3) - Real.sqrt 3 / 2],
    isOpen_psShell, psImplicitPhi_witness.1, psImplicitPhi_witness.2, fun y hy ↦ ?_⟩
  obtain ⟨hΦ_diff, hΦ_ne, hΦ_unit⟩ := psImplicitPhi_grad_normal hy
  have hf_ps := isOrientedSurfaceFrame_psAmbientFrame hy
  have hg_ps := (hasGlidingLaws_psAmbientFrame hy).2.2.2
  have hrot_t : t =ᶠ[𝓝 y] fun p ↦ sgn • (Real.cos (-(Real.pi / 2)) • psAmbientEu p +
      Real.sin (-(Real.pi / 2)) • psAmbientEv p) :=
    Filter.Eventually.of_forall fun p ↦ by simp [t, smul_neg]
  have hrot_tp : t_perp =ᶠ[𝓝 y] fun p ↦ sgn • ((-Real.sin (-(Real.pi / 2))) • psAmbientEu p +
      Real.cos (-(Real.pi / 2)) • psAmbientEv p) :=
    Filter.Eventually.of_forall fun p ↦ by simp [t_perp]
  have hf_t : IsOrientedSurfaceFrame (t y) (t_perp y) (psAmbientNormal y) := by
    rw [hrot_t.self_of_nhds, hrot_tp.self_of_nhds]
    exact isOrientedSurfaceFrame_rotated hf_ps hsgn
  have hg_raw := hasGlidingLaws_rotated_tangent_frame hg_ps hg_ps.diff_e₁ hg_ps.diff_e₂ hsgn
    hrot_t hrot_tp
  have hspin_eq : psAmbientEu y = sgn • t_perp y := by
    have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    simp [t_perp, smul_smul, hsgn_sq]
  have hd1_eq : sgn • (Real.cos (-(Real.pi / 2)) • psAmbientCurvU y +
      Real.sin (-(Real.pi / 2)) • psAmbientCurvV y) = d_hat₁ y := by
    simp [d_hat₁, smul_neg]
  have hd2_eq : sgn • (Real.cos (-(Real.pi / 2)) • psAmbientCurvV y -
      Real.sin (-(Real.pi / 2)) • psAmbientCurvU y) = d_hat₂ y := by
    simp [d_hat₂]
  have hg_t : HasGlidingLaws t t_perp psAmbientNormal (sgn • t_perp y)
      (d_hat₁ y) (d_hat₂ y) y := by
    rwa [hspin_eq, hd1_eq, hd2_eq] at hg_raw
  have hK : gaussianCurvatureFromConnectors (psAmbientNormal y) (d_hat₁ y) (d_hat₂ y) = -1 := by
    rw [← hd1_eq, ← hd2_eq, gaussianCurvatureFromConnectors_rotated _ _ _ hsgn,
      gaussianCurvatureFromConnectors_psAmbientFrame hy]
  have hu : IsUniformGeodesicAt t t_perp psAmbientNormal sgn y :=
    (isUniformGeodesicAt_iff_spinConnector_eq hf_t hg_t hsgn).mpr rfl
  obtain ⟨hf_n, hg_n, _⟩ := hasGlidingLaws_duality hf_t hg_t hg_t.diff_e₁ hg_t.diff_e₂ hsgn
    (Filter.Eventually.of_forall fun _ ↦ rfl) (Filter.Eventually.of_forall fun _ ↦ rfl)
  obtain ⟨hdivs, hdivc, hcurls, hcurlc⟩ := duality_splay_and_bend hf_t hg_t hg_t.diff_e₁
    hg_t.diff_e₂ hsgn (Filter.Eventually.of_forall fun _ ↦ rfl)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact ⟨hΦ_diff, hΦ_ne, hΦ_unit.symm, hg_t.diff_e₁, hg_t.diff_e₂, hg_n.diff_e₁, hg_n.diff_e₂,
    hg_t.diff_ν, hf_t, transpose_weingartenMap_psAmbientNormal hy, hK, hg_t, hu, rfl, rfl, hf_n,
    hg_n, hdivs, hdivc, hcurls, hcurlc⟩

/-- **Source Discrepancy Counterexample**: on the `K = -1` saddle surface at the origin (`sgn = 1`,
`α = π / 2`), all standing assumptions (oriented surface frame, gliding laws with `ĉ = +t_perp`,
symmetric Weingarten map, `K = -1`, `n = cos α t - sin α t_perp`) hold, yet
`curl_s n · ν = -1 ≠ 1 = sin(π / 2)`, refuting the positive sign `+sin α` in the duality curl
identity of `Surface_uniformity.tex`. -/
theorem counterexample_duality_curl_sign :
    ∃ (t t_perp n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (d_hat₁ d_hat₂ x : Fin 3 → ℝ),
      IsOrientedSurfaceFrame (t x) (t_perp x) (νField x) ∧
      (weingartenMap νField x)ᵀ = weingartenMap νField x ∧
      gaussianCurvatureFromConnectors (νField x) d_hat₁ d_hat₂ = -1 ∧
      HasGlidingLaws t t_perp νField (t_perp x) d_hat₁ d_hat₂ x ∧
      IsUniformGeodesicAt t t_perp νField 1 x ∧
      (∀ y, n y = Real.cos (Real.pi / 2) • t y - Real.sin (Real.pi / 2) • t_perp y) ∧
      (∀ y, n_perp y = Real.sin (Real.pi / 2) • t y + Real.cos (Real.pi / 2) • t_perp y) ∧
      divs (νField x) n x = Real.cos (Real.pi / 2) ∧
      dotProduct (curls (νField x) n x) (νField x) = -Real.sin (Real.pi / 2) ∧
      dotProduct (curls (νField x) n x) (νField x) ≠ Real.sin (Real.pi / 2) := by
  obtain ⟨hframe, ht_diff, htp_diff, hsymm, hg, hK⟩ := saddle_uniform_geodesic_properties 1
  let α : ℝ := Real.pi / 2
  let n : (Fin 3 → ℝ) → Fin 3 → ℝ :=
    fun p ↦ Real.cos α • saddleGeodesicTangent 1 p - Real.sin α • saddleGeodesicConormal 1 p
  let n_perp : (Fin 3 → ℝ) → Fin 3 → ℝ :=
    fun p ↦ Real.sin α • saddleGeodesicTangent 1 p + Real.cos α • saddleGeodesicConormal 1 p
  have hf0 := hframe 0
  have hg' : HasGlidingLaws (saddleGeodesicTangent 1) (saddleGeodesicConormal 1) saddleNormal
      (saddleGeodesicConormal 1 0) ![1, 0, 0] ![0, -1, 0] 0 := by
    simpa only [one_smul] using hg
  have hu : IsUniformGeodesicAt (saddleGeodesicTangent 1) (saddleGeodesicConormal 1)
      saddleNormal 1 0 :=
    (isUniformGeodesicAt_iff_spinConnector_eq hf0 hg (Or.inl rfl)).mpr rfl
  obtain ⟨hdivs, _, hcurls, _⟩ := duality_splay_and_bend
      (n := n) (n_perp := n_perp) (α := α) hf0 hg ht_diff htp_diff (Or.inl rfl)
    (Filter.Eventually.of_forall fun y ↦ by dsimp only [n]; rw [one_smul])
    (Filter.Eventually.of_forall fun y ↦ by dsimp only [n_perp]; rw [one_smul])
  refine ⟨saddleGeodesicTangent 1, saddleGeodesicConormal 1, n, n_perp, saddleNormal,
    ![1, 0, 0], ![0, -1, 0], 0, hf0, hsymm, hK, hg', hu, fun _ ↦ rfl, fun _ ↦ rfl,
    hdivs, hcurls, ?_⟩
  rw [hcurls, Real.sin_pi_div_two]
  norm_num

end DualityTheorem

end Papers.arxiv_2505_06037

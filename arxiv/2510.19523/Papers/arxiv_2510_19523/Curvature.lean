module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Feng, Bingzhe Hou, Kui Ji,
   "Cowen-Douglas operators on quaternionic Hilbert spaces", arXiv:2510.19523,
   https://arxiv.org/abs/2510.19523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19523.CanonicalMatrix

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Rank-1 Bundle Curvature for Quaternionic Cowen--Douglas Operators

Formalizes the rank-$1$ bundle curvature theory of Section 5.2 of `arXiv:2510.19523`
(`sn-article.tex`, lines 1387--1404) under standard Lean axioms:

- `wirtingerDzDbar`, `wirtingerDzDbar_eq_laplacian_partials`: the Wirtinger--Laplacian
  $\frac{\partial^2}{\partial\omega\partial\overline{\omega}} = \frac{1}{4}(\partial_x^2 +
  \partial_y^2)$.
- `complexBundleCurvature`, `complexBundleCurvature_eq_inner_formula`: classical Cowen--Douglas
  curvature formula for holomorphic sections into complex Hilbert spaces.
- `quatBundleCurvature`, `quatBundleCurvature_eq_complex_formula`, `quatBundleCurvature_nonpos`,
  `quatBundleCurvature_op_smul_holom`, `quatBundleCurvature_eq_of_norm_sq_eq`,
  `quatBundleCurvature_eq_of_rightHolomorphicFrame`, `quatBundleCurvature_comp_unitary`,
  `IsQuatUnitarilyEquiv.quatBundleCurvature_eq`: rank-$1$ quaternionic bundle curvature, its
  complex inner-product formula, nonpositivity, frame-scaling invariance, and unitary invariance.

## Formalization Notes

None in the curvature definitions and formulas; Example 5.5 and its erratum are formalized in
`Papers.arxiv_2510_19523.CurvatureExample`.
-/

public section

open Filter Set Topology MulOpposite
open scoped Quaternion RealInnerProductSpace ComplexInnerProductSpace InnerProductSpace
open scoped RightActions ENNReal NNReal

namespace Papers.arxiv_2510_19523

/-! ### 1. Curvature of Rank-$1$ Hermitian Right Holomorphic Vector Bundles -/

section BundleCurvature

/-- Real Wirtinger--Laplacian $\frac{\partial^2 u}{\partial \omega \partial \overline{\omega}} =
\frac{1}{4}(u_{xx} + u_{yy})$ via directional real Fréchet derivatives along $1$ and $i$. -/
noncomputable def wirtingerDzDbar (u : ℂ → ℝ) (ω : ℂ) : ℝ :=
  (1 / 4 : ℝ) * (fderiv ℝ (fun z ↦ fderiv ℝ u z 1) ω 1 +
    fderiv ℝ (fun z ↦ fderiv ℝ u z Complex.I) ω Complex.I)

/-- Definitional unfolding of `wirtingerDzDbar`. -/
theorem wirtingerDzDbar_def (u : ℂ → ℝ) (ω : ℂ) :
    wirtingerDzDbar u ω = (1 / 4 : ℝ) * (fderiv ℝ (fun z ↦ fderiv ℝ u z 1) ω 1 +
      fderiv ℝ (fun z ↦ fderiv ℝ u z Complex.I) ω Complex.I) := by rw [wirtingerDzDbar]

/-- Local germ invariance of `wirtingerDzDbar`. -/
theorem wirtingerDzDbar_eq_of_eventuallyEq {u₁ u₂ : ℂ → ℝ} {ω : ℂ} (h : u₁ =ᶠ[𝓝 ω] u₂) :
    wirtingerDzDbar u₁ ω = wirtingerDzDbar u₂ ω := by
  have hdir : ∀ v : ℂ, (fun z ↦ fderiv ℝ u₁ z v) =ᶠ[𝓝 ω] (fun z ↦ fderiv ℝ u₂ z v) := fun _ ↦
    h.eventuallyEq_nhds.mono fun _ hz ↦ by dsimp only; rw [hz.fderiv_eq]
  rw [wirtingerDzDbar_def, wirtingerDzDbar_def, (hdir 1).fderiv_eq, (hdir Complex.I).fderiv_eq]

/-- Coordinate partial-derivative formula $\frac{\partial^2 u}{\partial \omega \partial
\overline{\omega}}(\omega) = \frac{1}{4}(u_{xx}(\omega) + u_{yy}(\omega))$. -/
theorem wirtingerDzDbar_eq_laplacian_partials {u : ℂ → ℝ} {ω : ℂ}
    (hu : ∀ᶠ z in 𝓝 ω, DifferentiableAt ℝ u z)
    (h1 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ u z 1) ω)
    (hI : DifferentiableAt ℝ (fun z ↦ fderiv ℝ u z Complex.I) ω) :
    wirtingerDzDbar u ω =
      (1 / 4 : ℝ) * (deriv (fun x : ℝ ↦ deriv (fun t : ℝ ↦ u ⟨t, ω.im⟩) x) ω.re +
        deriv (fun y : ℝ ↦ deriv (fun s : ℝ ↦ u ⟨ω.re, s⟩) y) ω.im) := by
  have hslice : ∀ (g : ℝ → ℂ) (v : ℂ) (t₀ : ℝ), (∀ t, HasDerivAt g v t) → g t₀ = ω →
      DifferentiableAt ℝ (fun z ↦ fderiv ℝ u z v) ω →
      deriv (fun t ↦ deriv (fun s ↦ u (g s)) t) t₀ = fderiv ℝ (fun z ↦ fderiv ℝ u z v) ω v := by
    intro g v t₀ hg hgt hv
    have htend : Tendsto g (𝓝 t₀) (𝓝 ω) :=
      hgt ▸ (continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt).tendsto t₀
    have hev : (fun t ↦ deriv (fun s ↦ u (g s)) t) =ᶠ[𝓝 t₀] fun t ↦ fderiv ℝ u (g t) v :=
      (htend.eventually hu).mono fun t ht ↦ (ht.hasFDerivAt.comp_hasDerivAt t (hg t)).deriv
    rw [hev.deriv_eq]
    have hv' : DifferentiableAt ℝ (fun z ↦ fderiv ℝ u z v) (g t₀) := hgt.symm ▸ hv
    simpa only [Function.comp_def, hgt] using (hv'.hasFDerivAt.comp_hasDerivAt t₀ (hg t₀)).deriv
  have h_re : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (⟨t, ω.im⟩ : ℂ)) 1 x := fun x ↦ by
    rw [show (fun t : ℝ ↦ (⟨t, ω.im⟩ : ℂ)) = fun t : ℝ ↦ (t : ℂ) + (ω.im : ℂ) * Complex.I from
      funext fun _ ↦ Complex.ext (by simp) (by simp)]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((ω.im : ℂ) * Complex.I)
  have h_im : ∀ y : ℝ, HasDerivAt (fun s : ℝ ↦ (⟨ω.re, s⟩ : ℂ)) Complex.I y := fun y ↦ by
    rw [show (fun s : ℝ ↦ (⟨ω.re, s⟩ : ℂ)) = fun s : ℝ ↦ (ω.re : ℂ) + (s : ℂ) * Complex.I from
      funext fun _ ↦ Complex.ext (by simp) (by simp)]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (ω.re : ℂ)
  rw [wirtingerDzDbar_def, hslice _ 1 ω.re h_re (Complex.eta ω) h1,
    hslice _ Complex.I ω.im h_im (Complex.eta ω) hI]

/-- Curvature $-\frac{\partial^2 \log \|\gamma(\omega)\|^2}{\partial \omega \partial
\overline{\omega}}$ of a rank-$1$ Hermitian holomorphic complex vector bundle along $\gamma$. -/
noncomputable def complexBundleCurvature {H : Type*} [NormedAddCommGroup H]
    (γ : ℂ → H) (ω : ℂ) : ℝ := -wirtingerDzDbar (fun w ↦ Real.log (‖γ w‖ ^ 2)) ω

/-- Definitional unfolding of `complexBundleCurvature`. -/
theorem complexBundleCurvature_def {H : Type*} [NormedAddCommGroup H] (γ : ℂ → H) (ω : ℂ) :
    complexBundleCurvature γ ω = -wirtingerDzDbar (fun w ↦ Real.log (‖γ w‖ ^ 2)) ω := by
  rw [complexBundleCurvature]

section ComplexCurvatureFormula

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def reComplexInnerCLM : H →L[ℝ] H →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y : H ↦ (⟪x, y⟫_ℂ).re)
      (fun _ _ _ ↦ by rw [inner_add_left, Complex.add_re])
      (fun r x y ↦ by
        change (⟪(r : ℂ) • x, y⟫_ℂ).re = r * (⟪x, y⟫_ℂ).re
        rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul])
      (fun _ _ _ ↦ by rw [inner_add_right, Complex.add_re])
      (fun r x y ↦ by
        change (⟪x, (r : ℂ) • y⟫_ℂ).re = r * (⟪x, y⟫_ℂ).re
        rw [inner_smul_right, Complex.re_ofReal_mul]))
    1 fun x y ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm ⟪x, y⟫_ℂ).trans (norm_inner_le_norm x y)

private theorem reComplexInnerCLM_symm (x y : H) : reComplexInnerCLM x y = reComplexInnerCLM y x :=
  by change (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re; rw [← inner_conj_symm y x, Complex.conj_re]

private theorem hasFDerivAt_reComplexInner_of_hasDerivAt {f g : ℂ → H} {f' g' : H} {z : ℂ}
    (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) :
    HasFDerivAt (𝕜 := ℝ) (fun w ↦ reComplexInnerCLM (f w) (g w))
      ((reComplexInnerCLM (f z)).comp
          (((ContinuousLinearMap.id ℂ ℂ).smulRight g').restrictScalars ℝ) +
        (reComplexInnerCLM.flip (g z)).comp
          (((ContinuousLinearMap.id ℂ ℂ).smulRight f').restrictScalars ℝ)) z := by
  have hreal : ∀ {φ : ℂ → H} {φ' : H}, HasDerivAt φ φ' z →
      HasFDerivAt (𝕜 := ℝ) φ (((ContinuousLinearMap.id ℂ ℂ).smulRight φ').restrictScalars ℝ) z :=
    fun hφ ↦ by
      rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero] at hφ
      rwa [hasFDerivAt_iff_isLittleO_nhds_zero]
  exact reComplexInnerCLM.hasFDerivAt_of_bilinear (hreal hf) (hreal hg)

private theorem hasFDerivAt_log_norm_sq_dir [CompleteSpace H] {Δ : Set ℂ} {γ : ℂ → H} {ω : ℂ}
    (hΔ : IsOpen Δ) (hγ : DifferentiableOn ℂ γ Δ) (hω : ω ∈ Δ) (hne : γ ω ≠ 0) (v : ℂ) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ Real.log (‖γ w‖ ^ 2)) z v) ω v =
      (2 * (‖v • deriv γ ω‖ ^ 2 +
          reComplexInnerCLM (v • (v • deriv (deriv γ) ω)) (γ ω)) * ‖γ ω‖ ^ 2 -
        4 * reComplexInnerCLM (v • deriv γ ω) (γ ω) ^ 2) / (‖γ ω‖ ^ 4) := by
  have han : AnalyticOnNhd ℂ γ Δ := hγ.analyticOnNhd hΔ
  let N : ℂ → ℝ := fun z ↦ reComplexInnerCLM (γ z) (γ z)
  have hN_eq : ∀ z, N z = ‖γ z‖ ^ 2 := fun z ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (γ z)
  let gv : ℂ → ℝ := fun z ↦ reComplexInnerCLM (v • deriv γ z) (γ z)
  have hN_fd : ∀ z ∈ Δ, HasFDerivAt (𝕜 := ℝ) N
      ((reComplexInnerCLM (γ z)).comp
          (((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv γ z)).restrictScalars ℝ) +
        (reComplexInnerCLM.flip (γ z)).comp
          (((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv γ z)).restrictScalars ℝ)) z :=
    fun z hz ↦ hasFDerivAt_reComplexInner_of_hasDerivAt
      (han z hz).differentiableAt.hasDerivAt (han z hz).differentiableAt.hasDerivAt
  have hev : (fun z ↦ fderiv ℝ (fun w ↦ Real.log (‖γ w‖ ^ 2)) z v) =ᶠ[𝓝 ω]
      fun z ↦ (2 : ℝ) * gv z * (N z)⁻¹ := by
    refine Filter.Eventually.mono
      (Filter.Eventually.and (hΔ.mem_nhds hω) ((han ω hω).continuousAt.eventually_ne hne)) ?_
    rintro z ⟨hz, hgz⟩
    have hNz : N z ≠ 0 := by rw [hN_eq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hgz)
    dsimp only
    rw [show (fun w ↦ Real.log (‖γ w‖ ^ 2)) = fun w ↦ Real.log (N w) from
        funext fun w ↦ congrArg Real.log (hN_eq w).symm, ((hN_fd z hz).log hNz).fderiv]
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    rw [reComplexInnerCLM_symm (γ z) (v • deriv γ z)]
    change (N z)⁻¹ * (gv z + gv z) = 2 * gv z * (N z)⁻¹; ring
  have hNω : N ω ≠ 0 := by rw [hN_eq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hgv_fd := hasFDerivAt_reComplexInner_of_hasDerivAt
    ((han.deriv ω hω).differentiableAt.hasDerivAt.const_smul v)
    (han ω hω).differentiableAt.hasDerivAt
  have hq := (hgv_fd.const_smul (2 : ℝ)).fun_mul ((hasFDerivAt_inv hNω).comp ω (hN_fd ω hω))
  have hfun2 : (fun z ↦ (2 : ℝ) * gv z * (N z)⁻¹) =
      fun z ↦ ((2 : ℝ) • fun w ↦ reComplexInnerCLM ((v • deriv γ) w) (γ w)) z *
        ((fun x ↦ x⁻¹) ∘ N) z := funext fun z ↦ by simp [gv, smul_eq_mul]
  rw [hev.fderiv_eq, hfun2, hq.fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul, Pi.smul_apply, Function.comp_apply]
  rw [show reComplexInnerCLM (v • deriv γ ω) (v • deriv γ ω) = ‖v • deriv γ ω‖ ^ 2 from
      inner_self_eq_norm_sq (𝕜 := ℂ) _, reComplexInnerCLM_symm (γ ω) (v • deriv γ ω),
    show ‖γ ω‖ ^ 4 = N ω ^ 2 from by rw [hN_eq]; ring, ← hN_eq ω]
  change 2 * gv ω * ((gv ω + gv ω) * -(N ω ^ 2)⁻¹) + (N ω)⁻¹ *
    (2 * (‖v • deriv γ ω‖ ^ 2 + reComplexInnerCLM (v • (v • deriv (deriv γ) ω)) (γ ω))) = _
  field_simp [hNω]; ring

/-- Classical Cowen--Douglas curvature formula for a nowhere-vanishing holomorphic section
$\gamma : \mathbb{C} \to H$ into a complete complex Hilbert space. -/
theorem complexBundleCurvature_eq_inner_formula [CompleteSpace H] {Δ : Set ℂ} {γ : ℂ → H} {ω : ℂ}
    (hΔ : IsOpen Δ) (hγ : DifferentiableOn ℂ γ Δ) (hω : ω ∈ Δ) (hne : γ ω ≠ 0) :
    complexBundleCurvature γ ω =
      (‖⟪deriv γ ω, γ ω⟫_ℂ‖ ^ 2 - ‖deriv γ ω‖ ^ 2 * ‖γ ω‖ ^ 2) / (‖γ ω‖ ^ 4) := by
  have h1 := hasFDerivAt_log_norm_sq_dir hΔ hγ hω hne 1
  have hI := hasFDerivAt_log_norm_sq_dir hΔ hγ hω hne Complex.I
  rw [one_smul, one_smul, one_smul] at h1
  rw [norm_smul, Complex.norm_I, one_mul, smul_smul, Complex.I_mul_I, neg_one_smul,
    map_neg, neg_apply] at hI
  have hg_sq : reComplexInnerCLM (deriv γ ω) (γ ω) ^ 2 +
      reComplexInnerCLM (Complex.I • deriv γ ω) (γ ω) ^ 2 = ‖⟪deriv γ ω, γ ω⟫_ℂ‖ ^ 2 := by
    have hgI : reComplexInnerCLM (Complex.I • deriv γ ω) (γ ω) = (⟪deriv γ ω, γ ω⟫_ℂ).im := by
      change (⟪Complex.I • deriv γ ω, γ ω⟫_ℂ).re = _; rw [inner_smul_left]; simp
    change (⟪deriv γ ω, γ ω⟫_ℂ).re ^ 2 + _ ^ 2 = _
    rw [hgI, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [complexBundleCurvature_def, wirtingerDzDbar_def, h1, hI, ← add_div, ← hg_sq]; ring

end ComplexCurvatureFormula

section QuatCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]

/-- Curvature $\mathcal{K}_T(\omega) = -\frac{\partial^2 \log \|\gamma(\omega)\|^2}{\partial \omega
\partial \overline{\omega}}$ of a rank-$1$ Hermitian right holomorphic quaternionic bundle. -/
noncomputable def quatBundleCurvature (γ : ℂ → E) (ω : ℂ) : ℝ :=
  -((1 / 4 : ℝ) *
    (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ Real.log (‖γ w‖ ^ 2)) z 1) ω 1 +
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ Real.log (‖γ w‖ ^ 2)) z Complex.I) ω Complex.I))

omit [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- Definitional unfolding of `quatBundleCurvature`. -/
theorem quatBundleCurvature_def (γ : ℂ → E) (ω : ℂ) :
    quatBundleCurvature γ ω =
      -((1 / 4 : ℝ) *
        (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ Real.log (‖γ w‖ ^ 2)) z 1) ω 1 +
          fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ Real.log (‖γ w‖ ^ 2)) z Complex.I) ω
            Complex.I)) := by rw [quatBundleCurvature]

omit [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- `quatBundleCurvature` equals `-wirtingerDzDbar` applied to $w \mapsto \log \|\gamma(w)\|^2$. -/
theorem quatBundleCurvature_eq_neg_wirtingerDzDbar (γ : ℂ → E) (ω : ℂ) :
    quatBundleCurvature γ ω = -wirtingerDzDbar (fun w ↦ Real.log (‖γ w‖ ^ 2)) ω := by
  rw [quatBundleCurvature, wirtingerDzDbar]

/-- `quatBundleCurvature` coincides with `complexBundleCurvature` of `ComplexRep.ofQuat ∘ γ`. -/
theorem quatBundleCurvature_eq_complexBundleCurvature_ofQuat (γ : ℂ → E) (ω : ℂ) :
    quatBundleCurvature γ ω = complexBundleCurvature (fun w ↦ ComplexRep.ofQuat (γ w)) ω := by
  simp only [quatBundleCurvature_eq_neg_wirtingerDzDbar, complexBundleCurvature_def,
    ComplexRep.norm_ofQuat]

omit [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- Sections with equal squared norms on an open neighborhood of $\omega$ have equal curvature. -/
theorem quatBundleCurvature_eq_of_norm_sq_eq {Δ : Set ℂ} {γ₁ γ₂ : ℂ → E} {ω : ℂ}
    (hΔ : IsOpen Δ) (h : ∀ z ∈ Δ, ‖γ₁ z‖ ^ 2 = ‖γ₂ z‖ ^ 2) (hω : ω ∈ Δ) :
    quatBundleCurvature γ₁ ω = quatBundleCurvature γ₂ ω := by
  rw [quatBundleCurvature_eq_neg_wirtingerDzDbar, quatBundleCurvature_eq_neg_wirtingerDzDbar]
  exact congrArg Neg.neg <| wirtingerDzDbar_eq_of_eventuallyEq <|
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Δ, hΔ.mem_nhds hω, fun z hz ↦ congrArg Real.log (h z hz)⟩

/-- Complex inner-product curvature formula for a right holomorphic section $\gamma$ (line 1399). -/
theorem quatBundleCurvature_eq_complex_formula [CompleteSpace E]
    {Δ : Set ℂ} {γ : ℂ → E} {ω : ℂ}
    (hΔ : IsOpen Δ) (hγ : IsRightHolomorphicOn γ Δ) (hω : ω ∈ Δ) (hne : γ ω ≠ 0) :
    quatBundleCurvature γ ω =
      (‖⟪ComplexRep.ofQuat (rightHolomDeriv γ ω), ComplexRep.ofQuat (γ ω)⟫_ℂ‖ ^ 2 -
        ‖rightHolomDeriv γ ω‖ ^ 2 * ‖γ ω‖ ^ 2) / (‖γ ω‖ ^ 4) := by
  have hdiff := (isRightHolomorphicOn_iff_differentiableOn_ofQuat hΔ).mp hγ
  have hneC : ComplexRep.ofQuat (γ ω) ≠ 0 := fun h0 ↦ hne (congrArg ComplexRep.toQuat h0)
  rw [quatBundleCurvature_eq_complexBundleCurvature_ofQuat,
    complexBundleCurvature_eq_inner_formula hΔ hdiff hω hneC,
    ← ofQuat_rightHolomDeriv, ComplexRep.norm_ofQuat, ComplexRep.norm_ofQuat]

/-- Nonpositivity of rank-$1$ quaternionic bundle curvature: $\mathcal{K}(\omega) \le 0$. -/
theorem quatBundleCurvature_nonpos [CompleteSpace E]
    {Δ : Set ℂ} {γ : ℂ → E} {ω : ℂ}
    (hΔ : IsOpen Δ) (hγ : IsRightHolomorphicOn γ Δ) (hω : ω ∈ Δ) (hne : γ ω ≠ 0) :
    quatBundleCurvature γ ω ≤ 0 := by
  rw [quatBundleCurvature_eq_complex_formula hΔ hγ hω hne]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (ComplexRep.ofQuat (rightHolomDeriv γ ω))
    (ComplexRep.ofQuat (γ ω))
  rw [ComplexRep.norm_ofQuat, ComplexRep.norm_ofQuat] at hcs
  linarith [pow_le_pow_left₀ (norm_nonneg _) hcs 2, mul_pow ‖rightHolomDeriv γ ω‖ ‖γ ω‖ 2]

/-- Frame-scaling invariance of `quatBundleCurvature` under right multiplication by a
nowhere-vanishing complex holomorphic function. -/
theorem quatBundleCurvature_op_smul_holom [CompleteSpace E]
    {Δ : Set ℂ} {γ : ℂ → E} {f : ℂ → ℂ} {ω : ℂ}
    (hΔ : IsOpen Δ) (hγ : IsRightHolomorphicOn γ Δ) (hf : DifferentiableOn ℂ f Δ)
    (hω : ω ∈ Δ) (hne : γ ω ≠ 0) (hfω : f ω ≠ 0) :
    quatBundleCurvature (fun z ↦ γ z <• (f z : ℍ)) ω = quatBundleCurvature γ ω := by
  have hγf_ne : γ ω <• (f ω : ℍ) ≠ 0 := fun h0 ↦ by
    have hn : ‖γ ω <• (f ω : ℍ)‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, norm_op, ← Quaternion.sliceEmbed_imI,
      Quaternion.norm_sliceEmbed Quaternion.imI_mem_imaginaryUnitSphere,
      mul_eq_zero, norm_eq_zero, norm_eq_zero] at hn
    exact hn.elim hfω hne
  have hderiv : rightHolomDeriv (fun z ↦ γ z <• (f z : ℍ)) ω =
      γ ω <• ((deriv f ω : ℂ) : ℍ) + rightHolomDeriv γ ω <• (f ω : ℍ) :=
    ((hγ ω hω).hasRightHolomDerivAt.op_smul_coeComplex
      ((hf ω hω).differentiableAt (hΔ.mem_nhds hω)).hasDerivAt).rightHolomDeriv_eq
  rw [quatBundleCurvature_eq_complex_formula hΔ (hγ.op_smul_coeComplex hΔ hf) hω hγf_ne,
    quatBundleCurvature_eq_complex_formula hΔ hγ hω hne, hderiv]
  set a := ComplexRep.ofQuat (rightHolomDeriv γ ω); set b := ComplexRep.ofQuat (γ ω)
  set c := f ω; set d := deriv f ω
  have h_of_b : ComplexRep.ofQuat (γ ω <• (c : ℍ)) = c • b := rfl
  have h_of_a : ComplexRep.ofQuat (γ ω <• ((d : ℂ) : ℍ) + rightHolomDeriv γ ω <• (c : ℍ)) =
      d • b + c • a := rfl
  rw [h_of_b, h_of_a, ← ComplexRep.norm_ofQuat (γ ω),
    ← ComplexRep.norm_ofQuat (rightHolomDeriv γ ω),
    ← ComplexRep.norm_ofQuat (γ ω <• (c : ℍ)), h_of_b,
    ← ComplexRep.norm_ofQuat (γ ω <• ((d : ℂ) : ℍ) + rightHolomDeriv γ ω <• (c : ℍ)), h_of_a]
  have hinner1 : ⟪d • b + c • a, c • b⟫_ℂ =
      (star d * c) * ((‖b‖ ^ 2 : ℝ) : ℂ) + (‖c‖ ^ 2 : ℝ) * ⟪a, b⟫_ℂ := by
    rw [inner_add_left, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ) b]
    have hcc : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    change starRingEnd ℂ d * (c * ((‖b‖ : ℂ) ^ 2)) + starRingEnd ℂ c * (c * ⟪a, b⟫_ℂ) = _
    rw [← mul_assoc (starRingEnd ℂ c) c, hcc, Complex.star_def]; push_cast; ring
  have hnorm_sum_sq : ‖d • b + c • a‖ ^ 2 =
      ‖d‖ ^ 2 * ‖b‖ ^ 2 + ‖c‖ ^ 2 * ‖a‖ ^ 2 + 2 * ((star c * d) * ⟪a, b⟫_ℂ).re := by
    rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, mul_pow, mul_pow]
    have hre : RCLike.re ⟪d • b, c • a⟫_ℂ = ((star c * d) * ⟪a, b⟫_ℂ).re := by
      change (⟪d • b, c • a⟫_ℂ).re = _
      rw [← Complex.conj_re ⟪d • b, c • a⟫_ℂ, inner_conj_symm (c • a) (d • b),
        inner_smul_left, inner_smul_right]
      congr 1; change starRingEnd ℂ c * (d * ⟪a, b⟫_ℂ) = _; rw [Complex.star_def]; ring
    rw [hre]; ring
  have hnorm_inner_sq : ‖⟪d • b + c • a, c • b⟫_ℂ‖ ^ 2 =
      ‖d‖ ^ 2 * ‖c‖ ^ 2 * ‖b‖ ^ 4 + ‖c‖ ^ 4 * ‖⟪a, b⟫_ℂ‖ ^ 2 +
        2 * ‖c‖ ^ 2 * ‖b‖ ^ 2 * ((star c * d) * ⟪a, b⟫_ℂ).re := by
    rw [hinner1, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    set u : ℂ := (star d * c) * ((‖b‖ ^ 2 : ℝ) : ℂ)
    set v : ℂ := ((‖c‖ ^ 2 : ℝ) : ℂ) * ⟪a, b⟫_ℂ
    have hu : Complex.normSq u = ‖d‖ ^ 2 * ‖c‖ ^ 2 * ‖b‖ ^ 4 := by
      simp only [u, map_mul, Complex.normSq_eq_norm_sq, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)]; ring
    have hv : Complex.normSq v = ‖c‖ ^ 4 * ‖⟪a, b⟫_ℂ‖ ^ 2 := by
      simp only [v, map_mul, Complex.normSq_eq_norm_sq, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)]; ring
    have huv : (u * starRingEnd ℂ v).re = ‖c‖ ^ 2 * ‖b‖ ^ 2 * ((star c * d) * ⟪a, b⟫_ℂ).re := by
      rw [← Complex.conj_re (u * starRingEnd ℂ v), show starRingEnd ℂ (u * starRingEnd ℂ v) =
        (((‖c‖ ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ)) * ((star c * d) * ⟪a, b⟫_ℂ) from by
          simp only [u, v, map_mul, starRingEnd_self_apply, Complex.conj_ofReal, Complex.star_def]
          push_cast; ring, Complex.re_ofReal_mul]
    rw [hu, hv, huv]; ring
  rw [hnorm_inner_sq, hnorm_sum_sq, norm_smul c b, mul_pow, mul_pow]
  field_simp [pow_ne_zero 4 (norm_ne_zero_iff.mpr hfω)]; ring

/-- Any two rank-$1$ right holomorphic frames of `cowenDouglasCurve T` yield identical curvature. -/
theorem quatBundleCurvature_eq_of_rightHolomorphicFrame [CompleteSpace E]
    {Δ : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E} {γ₁ γ₂ : ℂ → E} {ω : ℂ}
    (hΔ : IsOpen Δ) (hIm : ∀ z ∈ Δ, z.im ≠ 0)
    (hγ₁ : RightHolomorphicFrame (cowenDouglasCurve T) Δ 1 (fun _ ↦ γ₁))
    (hγ₂ : RightHolomorphicFrame (cowenDouglasCurve T) Δ 1 (fun _ ↦ γ₂))
    (hω : ω ∈ Δ) : quatBundleCurvature γ₁ ω = quatBundleCurvature γ₂ ω := by
  obtain ⟨f, hf_diff, hf_ne, hf_eq⟩ := exists_holomorphic_scale_of_rankOne_frames hΔ hIm hγ₁ hγ₂
  rw [quatBundleCurvature_eq_of_norm_sq_eq (γ₁ := γ₂) (γ₂ := fun z ↦ γ₁ z <• (f z : ℍ))
      hΔ (fun z hz ↦ by rw [hf_eq z hz]) hω,
    quatBundleCurvature_op_smul_holom hΔ (hγ₁.isRightHolomorphicOn 0) hf_diff hω
      ((hγ₁.linearIndependent hω).ne_zero 0) (hf_ne ω hω)]

/-- Unitary invariance of `quatBundleCurvature`. -/
theorem quatBundleCurvature_comp_unitary [CompleteSpace E]
    {U : E →L[ℍᵐᵒᵖ] E} (hU : IsQuatUnitary U) (γ : ℂ → E) (ω : ℂ) :
    quatBundleCurvature (fun z ↦ U (γ z)) ω = quatBundleCurvature γ ω :=
  quatBundleCurvature_eq_of_norm_sq_eq isOpen_univ
    (fun z _ ↦ by rw [← re_quatInner_self, ← re_quatInner_self, ((isQuatUnitary_iff U).mp hU).2])
    trivial

/-- Quaternionic unitary equivalence preserves rank-$1$ bundle curvature. -/
theorem IsQuatUnitarilyEquiv.quatBundleCurvature_eq [CompleteSpace E]
    {Δ : Set ℂ} {T₁ T₂ : E →L[ℍᵐᵒᵖ] E} {γ₁ γ₂ : ℂ → E} {ω : ℂ}
    (h : IsQuatUnitarilyEquiv T₁ T₂) (hΔ : IsOpen Δ) (hIm : ∀ z ∈ Δ, z.im ≠ 0)
    (hγ₁ : RightHolomorphicFrame (cowenDouglasCurve T₁) Δ 1 (fun _ ↦ γ₁))
    (hγ₂ : RightHolomorphicFrame (cowenDouglasCurve T₂) Δ 1 (fun _ ↦ γ₂))
    (hω : ω ∈ Δ) : quatBundleCurvature γ₁ ω = quatBundleCurvature γ₂ ω := by
  obtain ⟨U, hU, hUT⟩ := h
  rw [← quatBundleCurvature_comp_unitary hU γ₁ ω]
  exact quatBundleCurvature_eq_of_rightHolomorphicFrame hΔ hIm (hγ₁.comp_unitary hU hUT) hγ₂ hω

end QuatCurvature
end BundleCurvature
end Papers.arxiv_2510_19523

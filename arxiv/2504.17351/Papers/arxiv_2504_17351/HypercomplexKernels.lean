module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Gryshchuk, S. A. Plaksa, "A
   hypercomplex method for solving piecewise continuous biharmonic problem in domains with
   corner points", arXiv:2504.17351, https://arxiv.org/abs/2504.17351. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17351.BiharmonicProblem
public import Papers.arxiv_2504_17351.SchwarzKernel
public import Papers.arxiv_2504_17351.ConformalQuotients
public import Papers.arxiv_2504_17351.CornerDomainWitness

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Hypercomplex Conformal Lift, Cauchy Kernel Decompositions, and Singular Integral System

Formalizes Section 4 (`\eqref{widetildSigm}`–`\eqref{BVC13-circCorPo}`) of S. V. Gryshchuk and
S. A. Plaksa, "A hypercomplex method for solving piecewise continuous biharmonic problem in domains
with corner points" (`arXiv:2504.17351`, `main.tex`), proved under
standard Lean axioms:
* `conformalLift`, `conformalLiftHomeomorph`, `conformalLiftDeriv`, `conformalLift_sub_inv_eq`:
  biharmonic-plane conformal lift `\widetilde{σ}`, homeomorphism, contour derivative, and inverse.
* `pullbackDensity`, `pullbackBiharmonicDensity`, `kernelOmega1`, `kernelOmega2`,
  `biharmonicOmega1`, `biharmonicOmega2`, `kernelOmega2_eq_cross_diff`, `kernelOmega2Reg`,
  `kernelOmega2_eq_cauchyUnitCircleK_add_reg`: kernels, cross-difference, and `cauchyUnitCircleK`
  cancellation decomposition isolating the non-vanishing radial jump of `Ω₂`.
* `unitDisk_const_density_satisfies_lemma10c`, `kernelOmega2_unitDisk_one_sub_eq`,
  `not_lemma10_literal_omega2_interior`: disproof of the literal interior `\eqref{omeg-loc-bound}`
  bound for `Ω₂` on the unit disk (`Erratum 3`, `Ω₂(1, 1 - r) = i / 2`).
* `kernelOmegaStar1`, `kernelOmegaStar2`, `cauchyCircleIntegral`, `cauchyBoundaryPV`,
  `biharmonicCauchyIntegral_eq_omega_sum`, `biharmonicCauchyIntegral_eq_e₁_add_e₂`,
  `comp1_biharmonicCauchyIntegral_eq`, `comp3_biharmonicCauchyIntegral_eq`, `IsInClassK`,
  `SatisfiesCornerProductBound`, `SolvesBiharmonicIntegralSystem`: interior Cauchy–Schwarz
  decomposition, corner-weighted boundary classes, and singular integral equation system.
-/

public section
noncomputable section
namespace Papers.arxiv_2504_17351

open Complex Complex.BiharmonicAlgebra Filter MeasureTheory Metric Set Topology
open scoped Real

/-! ### Section 1: Conformal Lift and Hypercomplex Contour Derivative -/

section ConformalLift

/-- Biharmonic-plane lift `\widetilde{σ}(Z) = ofPlane (σ Z)` of a planar conformal map `σ`. -/
def conformalLift (σ : ℂ → ℂ) (Z : ℂ) : BiharmonicAlgebra := ofPlane (σ Z)
theorem conformalLift_def : conformalLift = fun σ Z ↦ ofPlane (σ Z) := by rfl
@[simp, grind =] theorem conformalLift_apply (σ : ℂ → ℂ) (Z : ℂ) :
    conformalLift σ Z = ofPlane (σ Z) := by rfl

/-- Coordinate expansion `conformalLift σ Z = conformalRe σ Z • e₁ + conformalIm σ Z • e₂`. -/
theorem conformalLift_eq_smul_e₁_add_smul_e₂ (σ : ℂ → ℂ) (Z : ℂ) :
    conformalLift σ Z = (conformalRe σ Z : ℝ) • e₁ + (conformalIm σ Z : ℝ) • e₂ := by
  rw [conformalLift_apply, ofPlane_def, conformalRe_apply, conformalIm_apply]

/-- The image of a planar set `s` under `conformalLift σ` equals `ofPlane '' (σ '' s)`. -/
theorem image_conformalLift_eq (σ : ℂ → ℂ) (s : Set ℂ) :
    conformalLift σ '' s = ofPlane '' (σ '' s) := by rw [conformalLift_def, ← Set.image_comp]; rfl

/-- Continuity of `conformalLift σ` on any set where `σ` is continuous. -/
theorem conformalLift_continuousOn {σ : ℂ → ℂ} {s : Set ℂ} (hσ : ContinuousOn σ s) :
    ContinuousOn (conformalLift σ) s := by
  rw [conformalLift_def]; exact ofPlane.continuous.comp_continuousOn hσ

/-- Injectivity of `conformalLift σ` on any set where `σ` is injective. -/
theorem conformalLift_injOn {σ : ℂ → ℂ} {s : Set ℂ} (hσ : Set.InjOn σ s) :
    Set.InjOn (conformalLift σ) s := by
  rw [conformalLift_def]; exact ofPlane.injective.injOn.comp hσ (mapsTo_univ _ _)

/-- Bijection of `conformalLift σ` from `closedBall 0 1` onto its image when `σ` is injective. -/
theorem conformalLift_bijOn_closedBall {σ : ℂ → ℂ} (hσ : Set.InjOn σ (closedBall (0 : ℂ) 1)) :
    Set.BijOn (conformalLift σ) (closedBall (0 : ℂ) 1) (conformalLift σ '' closedBall (0 : ℂ) 1) :=
  (conformalLift_injOn hσ).bijOn_image

/-- Homeomorphism between `closedBall (0 : ℂ) 1` and `conformalLift σ '' closedBall (0 : ℂ) 1`
induced by a continuous injective map `σ` on `closedBall (0 : ℂ) 1`. -/
def conformalLiftHomeomorph {σ : ℂ → ℂ} (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1)) :
    (closedBall (0 : ℂ) 1 : Set ℂ) ≃ₜ
      (conformalLift σ '' closedBall (0 : ℂ) 1 : Set BiharmonicAlgebra) :=
  let e : (closedBall (0 : ℂ) 1 : Set ℂ) ≃
      (conformalLift σ '' closedBall (0 : ℂ) 1 : Set BiharmonicAlgebra) :=
    Equiv.ofBijective (fun x ↦ ⟨conformalLift σ x, mem_image_of_mem _ x.2⟩)
      ⟨fun x y h ↦ Subtype.ext (conformalLift_injOn hσ_inj x.2 y.2 (Subtype.ext_iff.mp h)),
        by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩
  have he : Continuous e := ((conformalLift_continuousOn hσ_cont).comp_continuous
    continuous_subtype_val fun x ↦ x.2).subtype_mk _
  { toEquiv := e, continuous_toFun := he, continuous_invFun := by
      have : CompactSpace (closedBall (0 : ℂ) 1 : Set ℂ) :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
      rw [continuous_iff_isClosed]; intro F hF; change IsClosed (e.symm ⁻¹' F)
      rw [show e.symm ⁻¹' F = e '' F by
        ext y; exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
          by rintro ⟨x, hx, rfl⟩; simpa using hx⟩]
      exact (hF.isCompact.image he).isClosed }

@[simp] theorem coe_conformalLiftHomeomorph_apply {σ : ℂ → ℂ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1)) (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (Z : (closedBall (0 : ℂ) 1 : Set ℂ)) :
    (conformalLiftHomeomorph hσ_cont hσ_inj Z : BiharmonicAlgebra) = conformalLift σ Z := by
  simp [conformalLiftHomeomorph]

/-- Hypercomplex contour derivative `\widetilde{σ}'(S) = σ'(S) • e₁ - (i / 2) σ₂'(S) • ρ`. -/
def conformalLiftDeriv (σ'Γ : ℂ → ℂ) (S : ℂ) : BiharmonicAlgebra :=
  (σ'Γ S) • e₁ - ((Complex.I / 2) * circleDerivIm σ'Γ S) • ρ
theorem conformalLiftDeriv_def : conformalLiftDeriv = fun σ'Γ S ↦
    (σ'Γ S) • e₁ - ((Complex.I / 2) * circleDerivIm σ'Γ S) • ρ := by rfl
@[simp, grind =] theorem conformalLiftDeriv_apply (σ'Γ : ℂ → ℂ) (S : ℂ) :
    conformalLiftDeriv σ'Γ S = (σ'Γ S) • e₁ - ((Complex.I / 2) * circleDerivIm σ'Γ S) • ρ := by rfl

theorem dualFst_conformalLiftDeriv (σ'Γ : ℂ → ℂ) (S : ℂ) :
    dualFst (conformalLiftDeriv σ'Γ S) = σ'Γ S := by simp [conformalLiftDeriv_apply]
theorem dualSnd_conformalLiftDeriv (σ'Γ : ℂ → ℂ) (S : ℂ) :
    dualSnd (conformalLiftDeriv σ'Γ S) = -((Complex.I / 2) * circleDerivIm σ'Γ S) := by
  simp [conformalLiftDeriv_apply]

/-- Decomposition of `conformalLiftDeriv` in `(e₁, e₂)` via `circleDerivRe`, `circleDerivIm`. -/
theorem conformalLiftDeriv_eq_circleDeriv (σ'Γ : ℂ → ℂ) (S : ℂ) :
    conformalLiftDeriv σ'Γ S = circleDerivRe σ'Γ S • e₁ + circleDerivIm σ'Γ S • e₂ := by
  apply ext_dual
  · simp only [dualFst_conformalLiftDeriv, dualFst_add, dualFst_smul, dualFst_e₁, mul_one,
      dualFst_e₂, mul_comm _ Complex.I]; exact (circleDerivRe_add_I_mul_circleDerivIm σ'Γ S).symm
  · simp [mul_comm]

private lemma starRingEnd_eq_inv_of_mem_unitSphere {S : ℂ} (hS : S ∈ sphere (0 : ℂ) 1) :
    starRingEnd ℂ S = S⁻¹ := eq_inv_of_mul_eq_one_right <| by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp hS]; norm_num

/-- On the unit circle, `ofPlane (σ'Γ S * (S * i)) = (S * i) • conformalLiftDeriv σ'Γ S`. -/
theorem ofPlane_mul_I_eq_smul_conformalLiftDeriv {σ'Γ : ℂ → ℂ} {S : ℂ}
    (hS : S ∈ sphere (0 : ℂ) 1) :
    ofPlane (σ'Γ S * (S * Complex.I)) = (S * Complex.I) • conformalLiftDeriv σ'Γ S := by
  have hS_ne : S ≠ 0 := norm_ne_zero_iff.mp (by linarith [mem_sphere_zero_iff_norm.mp hS])
  have him : ((σ'Γ S * (S * Complex.I)).im : ℂ) = (S * Complex.I) * circleDerivIm σ'Γ S := by
    rw [show (((σ'Γ S * (S * Complex.I)).im : ℝ) : ℂ) =
      (σ'Γ S * (S * Complex.I) - starRingEnd ℂ (σ'Γ S * (S * Complex.I))) / (2 * Complex.I) by
      rw [Complex.sub_conj]; push_cast; field_simp [Complex.I_ne_zero],
      circleDerivIm_apply, map_mul, map_mul, starRingEnd_eq_inv_of_mem_unitSphere hS,
      Complex.conj_I, show S ^ (-2 : ℤ) = (S ^ 2)⁻¹ by simp [zpow_neg]]
    field_simp [hS_ne, Complex.I_ne_zero]; ring
  rw [ofPlane_eq_add_smul_ρ]; apply ext_dual
  · simp [mul_comm]
  · simp only [dualSnd_sub, dualSnd_smul, dualSnd_e₁, mul_zero, dualSnd_ρ, mul_one, zero_sub,
      dualSnd_conformalLiftDeriv, him]; ring

/-- Along `circleMap 0 1 θ`, the planar differential factor in `biharmonicCauchyIntegral` equals
`(circleMap 0 1 θ * i) • conformalLiftDeriv σ'Γ (circleMap 0 1 θ)`. -/
theorem ofPlane_mul_circleMap_I_eq {σ'Γ : ℂ → ℂ} {θ : ℝ} :
    ofPlane (σ'Γ (circleMap 0 1 θ) * (circleMap 0 1 θ * Complex.I)) =
      (circleMap 0 1 θ * Complex.I) • conformalLiftDeriv σ'Γ (circleMap 0 1 θ) :=
  ofPlane_mul_I_eq_smul_conformalLiftDeriv (circleMap_mem_sphere 0 zero_le_one θ)

/-- Continuity of `conformalLiftDeriv σ'Γ` on `sphere (0 : ℂ) 1 \ cornerSet X`. -/
theorem continuousOn_conformalLiftDeriv {m : ℕ} {X : Fin m → ℂ} {σ'Γ : ℂ → ℂ}
    (hσ'Γ : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X)) :
    ContinuousOn (conformalLiftDeriv σ'Γ) (sphere (0 : ℂ) 1 \ cornerSet X) := by
  have hzpow : ContinuousOn (fun S : ℂ ↦ S ^ (-2 : ℤ)) (sphere (0 : ℂ) 1 \ cornerSet X) :=
    ContinuousOn.zpow₀ continuousOn_id (-2) fun S hS ↦ Or.inl fun h0 ↦ by
      rw [id_eq] at h0; simpa [h0] using mem_sphere_zero_iff_norm.mp hS.1
  have him : ContinuousOn (circleDerivIm σ'Γ) (sphere (0 : ℂ) 1 \ cornerSet X) := by
    rw [show circleDerivIm σ'Γ = fun S ↦
      (σ'Γ S + starRingEnd ℂ (σ'Γ S) * S ^ (-2 : ℤ)) * (2 * Complex.I)⁻¹ from funext fun S ↦ by
      rw [circleDerivIm_apply, div_eq_mul_inv]]
    exact (hσ'Γ.add ((Complex.continuous_conj.comp_continuousOn hσ'Γ).mul hzpow)).mul
      continuousOn_const
  rw [conformalLiftDeriv_def]
  exact (hσ'Γ.smul continuousOn_const).sub ((continuousOn_const.mul him).smul continuousOn_const)

/-- Contour differentiability of `conformalLift σ` along `sphere (0 : ℂ) 1 \ cornerSet X`. -/
theorem hasDerivWithinAt_conformalLift {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ} {S : ℂ}
    (hS : S ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (hderiv : HasDerivWithinAt σ (σ'Γ S) (sphere (0 : ℂ) 1 \ cornerSet X) S) :
    HasDerivWithinAt (conformalLift σ) (conformalLiftDeriv σ'Γ S)
      (sphere (0 : ℂ) 1 \ cornerSet X) S := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hderiv ⊢
  have hS_ne : S ≠ 0 := norm_ne_zero_iff.mp (by linarith [mem_sphere_zero_iff_norm.mp hS.1])
  have hconj := Complex.continuous_conj.continuousAt.tendsto.comp hderiv
  have hinv : Tendsto (fun T : ℂ ↦ (T * S)⁻¹)
      (𝓝[(sphere (0 : ℂ) 1 \ cornerSet X) \ {S}] S) (𝓝 (S ^ (-2 : ℤ))) :=
    (show (S * S)⁻¹ = S ^ (-2 : ℤ) by simp [zpow_neg, sq]) ▸ ((continuousAt_id.mul
      continuousAt_const).inv₀ (mul_ne_zero hS_ne hS_ne)).tendsto.mono_left nhdsWithin_le_nhds
  have hre : Tendsto (fun T : ℂ ↦ (slope σ S T - starRingEnd ℂ (slope σ S T) * (T * S)⁻¹) / 2)
      (𝓝[(sphere (0 : ℂ) 1 \ cornerSet X) \ {S}] S) (𝓝 (circleDerivRe σ'Γ S)) := by
    rw [circleDerivRe_apply]; exact (hderiv.sub (hconj.mul hinv)).div_const 2
  have him : Tendsto
      (fun T : ℂ ↦ (slope σ S T + starRingEnd ℂ (slope σ S T) * (T * S)⁻¹) / (2 * Complex.I))
      (𝓝[(sphere (0 : ℂ) 1 \ cornerSet X) \ {S}] S) (𝓝 (circleDerivIm σ'Γ S)) := by
    rw [circleDerivIm_apply]; exact (hderiv.add (hconj.mul hinv)).div_const (2 * Complex.I)
  rw [conformalLiftDeriv_eq_circleDeriv]
  refine ((hre.smul_const e₁).add (him.smul_const e₂)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hTS_ne : T - S ≠ 0 := sub_ne_zero.mpr hT.2
  have hT_ne : T ≠ 0 := norm_ne_zero_iff.mp (by linarith [mem_sphere_zero_iff_norm.mp hT.1.1])
  have hsub : σ T - σ S = slope σ S T * (T - S) := by rw [slope_def_field, div_mul_cancel₀ _ hTS_ne]
  have hconj_sub : starRingEnd ℂ (σ T - σ S) =
      -starRingEnd ℂ (slope σ S T) * (T * S)⁻¹ * (T - S) := by
    rw [hsub, map_mul, map_sub, starRingEnd_eq_inv_of_mem_unitSphere hT.1.1,
      starRingEnd_eq_inv_of_mem_unitSphere hS.1]; field_simp [hT_ne, hS_ne]; ring
  have hre_eq : (slope σ S T - starRingEnd ℂ (slope σ S T) * (T * S)⁻¹) / 2 =
      (((σ T).re - (σ S).re : ℝ) : ℂ) / (T - S) := by
    rw [← Complex.sub_re, show (((σ T - σ S).re : ℝ) : ℂ) =
      ((σ T - σ S) + starRingEnd ℂ (σ T - σ S)) / 2 by rw [Complex.add_conj]; push_cast; ring,
      hconj_sub, hsub]; field_simp [hTS_ne]; ring
  have him_eq : (slope σ S T + starRingEnd ℂ (slope σ S T) * (T * S)⁻¹) / (2 * Complex.I) =
      (((σ T).im - (σ S).im : ℝ) : ℂ) / (T - S) := by
    rw [← Complex.sub_im, show (((σ T - σ S).im : ℝ) : ℂ) =
      ((σ T - σ S) - starRingEnd ℂ (σ T - σ S)) / (2 * Complex.I) by
      rw [Complex.sub_conj]; push_cast; field_simp [Complex.I_ne_zero], hconj_sub, hsub]
    field_simp [hTS_ne, Complex.I_ne_zero]; ring
  rw [hre_eq, him_eq, slope_def_module, conformalLift_eq_smul_e₁_add_smul_e₂,
    conformalLift_eq_smul_e₁_add_smul_e₂, conformalRe_apply, conformalRe_apply,
    conformalIm_apply, conformalIm_apply]
  ext <;> simp [div_eq_inv_mul, sub_eq_add_neg, mul_add]

/-- Difference-quotient limit `(T - S)⁻¹ • (conformalLift σ T - conformalLift σ S) →
conformalLiftDeriv σ'Γ S` along `sphere (0 : ℂ) 1 \ cornerSet X \ {S}`. -/
theorem tendsto_conformalLift_div_sub {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ} {S : ℂ}
    (hS : S ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (hderiv : HasDerivWithinAt σ (σ'Γ S) (sphere (0 : ℂ) 1 \ cornerSet X) S) :
    Tendsto (fun T ↦ (T - S)⁻¹ • (conformalLift σ T - conformalLift σ S))
      (𝓝[(sphere (0 : ℂ) 1 \ cornerSet X) \ {S}] S) (𝓝 (conformalLiftDeriv σ'Γ S)) :=
  (hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_conformalLift hS hderiv)).congr
    fun T ↦ slope_def_module (conformalLift σ) S T

/-- Parametric derivative of `θ ↦ conformalLift σ (circleMap 0 1 θ)` along the unit circle. -/
theorem hasDerivAt_conformalLift_circleMap {σ σ'Γ : ℂ → ℂ} {θ : ℝ}
    (hderiv : HasDerivWithinAt σ (σ'Γ (circleMap 0 1 θ)) (sphere (0 : ℂ) 1) (circleMap 0 1 θ)) :
    HasDerivAt (fun t : ℝ ↦ conformalLift σ (circleMap 0 1 t))
      ((circleMap 0 1 θ * Complex.I) • conformalLiftDeriv σ'Γ (circleMap 0 1 θ)) θ := by
  have hcomp : HasDerivAt (fun t : ℝ ↦ σ (circleMap 0 1 t))
      (σ'Γ (circleMap 0 1 θ) * (circleMap 0 1 θ * Complex.I)) θ := by
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
      hderiv.scomp_hasDerivAt θ (hasDerivAt_circleMap 0 1 θ) (circleMap_mem_sphere 0 zero_le_one)
  rw [← ofPlane_mul_circleMap_I_eq, hasDerivAt_iff_tendsto_slope]
  refine (ofPlane.continuous.continuousAt.tendsto.comp
    (hasDerivAt_iff_tendsto_slope.mp hcomp)).congr fun t ↦ ?_
  simp only [Function.comp_apply, slope_def_module, conformalLift_apply, map_smul, map_sub]

/-- Dual-basis formula for `(conformalLift σ S - conformalLift σ Z)⁻¹` for all `S, Z : ℂ`
(including totalized zero when `σ S = σ Z`). -/
theorem conformalLift_sub_inv_eq (σ : ℂ → ℂ) (S Z : ℂ) :
    (conformalLift σ S - conformalLift σ Z)⁻¹ = (σ S - σ Z)⁻¹ • e₁ +
      ((Complex.I / 2) * (((conformalIm σ S - conformalIm σ Z : ℝ) : ℂ) / (σ S - σ Z) ^ 2)) • ρ :=
  by rw [conformalLift_apply, conformalLift_apply, ofPlane_sub_inv_eq, conformalIm_apply,
    conformalIm_apply, mul_div_assoc]

end ConformalLift

/-! ### Section 2: Scalar and Hypercomplex Kernels `Ω₁`, `Ω₂` and Cancellation Decomposition -/

section KernelsAndCancellation

/-- Pullback `\widetilde{φ}(S) = φ(σ(S))` of a real boundary function `φ` along `σ`. -/
def pullbackDensity (φ : ℂ → ℝ) (σ : ℂ → ℂ) (S : ℂ) : ℝ := φ (σ S)
theorem pullbackDensity_def : pullbackDensity = fun φ σ S ↦ φ (σ S) := by rfl
@[simp, grind =] theorem pullbackDensity_apply (φ : ℂ → ℝ) (σ : ℂ → ℂ) (S : ℂ) :
    pullbackDensity φ σ S = φ (σ S) := by rfl

/-- Pullback `\widetilde{φ}(S) = \widetilde{φ}_1(S) • e₁ + \widetilde{φ}_3(S) • e₂` in
`BiharmonicAlgebra`. -/
def pullbackBiharmonicDensity (φ₁ φ₃ : ℂ → ℝ) (σ : ℂ → ℂ) (S : ℂ) : BiharmonicAlgebra :=
  pullbackDensity φ₁ σ S • e₁ + pullbackDensity φ₃ σ S • e₂
theorem pullbackBiharmonicDensity_def : pullbackBiharmonicDensity = fun φ₁ φ₃ σ S ↦
    pullbackDensity φ₁ σ S • e₁ + pullbackDensity φ₃ σ S • e₂ := by rfl
@[simp, grind =] theorem pullbackBiharmonicDensity_apply (φ₁ φ₃ : ℂ → ℝ) (σ : ℂ → ℂ) (S : ℂ) :
    pullbackBiharmonicDensity φ₁ φ₃ σ S =
      pullbackDensity φ₁ σ S • e₁ + pullbackDensity φ₃ σ S • e₂ := by rfl

/-- Compatibility of `pullbackBiharmonicDensity` with `biharmonicBoundaryDensity`. -/
theorem pullbackBiharmonicDensity_eq_biharmonicBoundaryDensity (φ₁ φ₃ : ℂ → ℝ) (σ : ℂ → ℂ)
    (S : ℂ) : pullbackBiharmonicDensity φ₁ φ₃ σ S = biharmonicBoundaryDensity φ₁ φ₃ (σ S) := by
  rw [pullbackBiharmonicDensity_apply, pullbackDensity_apply, pullbackDensity_apply,
    biharmonicBoundaryDensity_def]

/-- Scalar Cauchy-difference kernel `Ω₁^ψ(S, Z) = ψ(S) * (σ'(S) / d(S, Z) - 1)`. -/
def kernelOmega1 (ψ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ) (S Z : ℂ) : ℂ :=
  (ψ S : ℂ) * (σ'Γ S / conformalQuot σ S Z - 1)
theorem kernelOmega1_def :
    kernelOmega1 = fun ψ σ σ'Γ S Z ↦ (ψ S : ℂ) * (σ'Γ S / conformalQuot σ S Z - 1) := by rfl
@[simp, grind =] theorem kernelOmega1_apply (ψ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ) (S Z : ℂ) :
    kernelOmega1 ψ σ σ'Γ S Z = (ψ S : ℂ) * (σ'Γ S / conformalQuot σ S Z - 1) := by rfl

/-- Scalar nilpotent-part kernel `Ω₂^ψ(S, Z)` along the unit circle. -/
def kernelOmega2 (ψ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ) (S Z : ℂ) : ℂ :=
  ((ψ S : ℂ) / 2) * (σ'Γ S * conformalQuotIm σ S Z / (conformalQuot σ S Z) ^ 2 -
    circleDerivIm σ'Γ S / conformalQuot σ S Z)
theorem kernelOmega2_def : kernelOmega2 = fun ψ σ σ'Γ S Z ↦
    ((ψ S : ℂ) / 2) * (σ'Γ S * conformalQuotIm σ S Z / (conformalQuot σ S Z) ^ 2 -
      circleDerivIm σ'Γ S / conformalQuot σ S Z) := by rfl
@[simp, grind =] theorem kernelOmega2_apply (ψ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ) (S Z : ℂ) :
    kernelOmega2 ψ σ σ'Γ S Z = ((ψ S : ℂ) / 2) *
      (σ'Γ S * conformalQuotIm σ S Z / (conformalQuot σ S Z) ^ 2 -
        circleDerivIm σ'Γ S / conformalQuot σ S Z) := by rfl

/-- Hypercomplex kernel `Ω₁^{\widetilde{φ}}(S, Z)` valued in `BiharmonicAlgebra`. -/
def biharmonicOmega1 (φ₁ φ₃ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ) (S Z : ℂ) : BiharmonicAlgebra :=
  kernelOmega1 (pullbackDensity φ₁ σ) σ σ'Γ S Z • e₁ +
    kernelOmega1 (pullbackDensity φ₃ σ) σ σ'Γ S Z • e₂
theorem biharmonicOmega1_def : biharmonicOmega1 = fun φ₁ φ₃ σ σ'Γ S Z ↦
    kernelOmega1 (pullbackDensity φ₁ σ) σ σ'Γ S Z • e₁ +
      kernelOmega1 (pullbackDensity φ₃ σ) σ σ'Γ S Z • e₂ := by rfl
@[simp, grind =] theorem biharmonicOmega1_apply (φ₁ φ₃ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ) (S Z : ℂ) :
    biharmonicOmega1 φ₁ φ₃ σ σ'Γ S Z = kernelOmega1 (pullbackDensity φ₁ σ) σ σ'Γ S Z • e₁ +
      kernelOmega1 (pullbackDensity φ₃ σ) σ σ'Γ S Z • e₂ := by rfl

/-- Hypercomplex kernel `Ω₂^{\widetilde{φ}}(S, Z)` valued in `BiharmonicAlgebra`. -/
def biharmonicOmega2 (φ₁ φ₃ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ) (S Z : ℂ) : BiharmonicAlgebra :=
  kernelOmega2 (pullbackDensity φ₁ σ) σ σ'Γ S Z • e₁ +
    kernelOmega2 (pullbackDensity φ₃ σ) σ σ'Γ S Z • e₂
theorem biharmonicOmega2_def : biharmonicOmega2 = fun φ₁ φ₃ σ σ'Γ S Z ↦
    kernelOmega2 (pullbackDensity φ₁ σ) σ σ'Γ S Z • e₁ +
      kernelOmega2 (pullbackDensity φ₃ σ) σ σ'Γ S Z • e₂ := by rfl
@[simp, grind =] theorem biharmonicOmega2_apply (φ₁ φ₃ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ) (S Z : ℂ) :
    biharmonicOmega2 φ₁ φ₃ σ σ'Γ S Z = kernelOmega2 (pullbackDensity φ₁ σ) σ σ'Γ S Z • e₁ +
      kernelOmega2 (pullbackDensity φ₃ σ) σ σ'Γ S Z • e₂ := by rfl

/-- Factorization of `biharmonicOmega1` as scalar action on `pullbackBiharmonicDensity`. -/
theorem biharmonicOmega1_eq_smul (φ₁ φ₃ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ) (S Z : ℂ) :
    biharmonicOmega1 φ₁ φ₃ σ σ'Γ S Z =
      (σ'Γ S / conformalQuot σ S Z - 1) • pullbackBiharmonicDensity φ₁ φ₃ σ S := by
  ext <;> simp [biharmonicOmega1_apply, kernelOmega1_apply, pullbackBiharmonicDensity_apply,
    mul_comm]

/-- Factorization of `biharmonicOmega2` as scalar action on `pullbackBiharmonicDensity`. -/
theorem biharmonicOmega2_eq_smul (φ₁ φ₃ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ) (S Z : ℂ) :
    biharmonicOmega2 φ₁ φ₃ σ σ'Γ S Z =
      (((1 : ℂ) / 2) * (σ'Γ S * conformalQuotIm σ S Z / (conformalQuot σ S Z) ^ 2 -
        circleDerivIm σ'Γ S / conformalQuot σ S Z)) • pullbackBiharmonicDensity φ₁ φ₃ σ S := by
  ext <;> simp [biharmonicOmega2_apply, kernelOmega2_apply, pullbackBiharmonicDensity_apply] <;>
    ring

/-- Cross-difference algebraic identity for `kernelOmega2`, valid for all `S, Z : ℂ` (including
totalized zero when `conformalQuot σ S Z = 0`). -/
theorem kernelOmega2_eq_cross_diff (ψ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ) (S Z : ℂ) :
    kernelOmega2 ψ σ σ'Γ S Z = ((ψ S : ℂ) / 2) *
      ((conformalQuotIm σ S Z * (circleDerivRe σ'Γ S - conformalQuotRe σ S Z) -
        conformalQuotRe σ S Z * (circleDerivIm σ'Γ S - conformalQuotIm σ S Z)) /
        (conformalQuot σ S Z) ^ 2) := by
  rw [kernelOmega2_apply]
  by_cases hd : conformalQuot σ S Z = 0
  · rw [hd]; simp
  · congr 1
    rw [← show σ'Γ S * conformalQuotIm σ S Z - circleDerivIm σ'Γ S * conformalQuot σ S Z =
      conformalQuotIm σ S Z * (circleDerivRe σ'Γ S - conformalQuotRe σ S Z) -
        conformalQuotRe σ S Z * (circleDerivIm σ'Γ S - conformalQuotIm σ S Z) by
      rw [← circleDerivRe_add_I_mul_circleDerivIm σ'Γ S,
        ← conformalQuotRe_add_I_mul_conformalQuotIm σ S Z]; ring]
    field_simp [hd]

/-- Hypercomplex cross-difference algebraic identity for `biharmonicOmega2`. -/
theorem biharmonicOmega2_eq_cross_diff (φ₁ φ₃ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ) (S Z : ℂ) :
    biharmonicOmega2 φ₁ φ₃ σ σ'Γ S Z = (((1 : ℂ) / 2) *
      ((conformalQuotIm σ S Z * (circleDerivRe σ'Γ S - conformalQuotRe σ S Z) -
        conformalQuotRe σ S Z * (circleDerivIm σ'Γ S - conformalQuotIm σ S Z)) /
        (conformalQuot σ S Z) ^ 2)) • pullbackBiharmonicDensity φ₁ φ₃ σ S := by
  rw [biharmonicOmega2_apply, kernelOmega2_eq_cross_diff, kernelOmega2_eq_cross_diff,
    pullbackBiharmonicDensity_apply]; ext <;> simp <;> ring

/-- Regular remainder kernel `kernelOmega2Reg` after subtracting `cauchyUnitCircleK` from
`kernelOmega2`. -/
def kernelOmega2Reg (ψ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ) (S Z : ℂ) : ℂ :=
  -((ψ S : ℂ) / (4 * Complex.I)) *
    ((σ'Γ S * starRingEnd ℂ (conformalQuot σ S Z) / (conformalQuot σ S Z) ^ 2 -
        starRingEnd ℂ (σ'Γ S) / σ'Γ S) * ((starRingEnd ℂ S - starRingEnd ℂ Z) / (S - Z)) +
      starRingEnd ℂ (σ'Γ S) * ((conformalQuot σ S Z)⁻¹ - (σ'Γ S)⁻¹) * S ^ (-2 : ℤ))
theorem kernelOmega2Reg_def : kernelOmega2Reg = fun ψ σ σ'Γ S Z ↦ -((ψ S : ℂ) / (4 * Complex.I)) *
    ((σ'Γ S * starRingEnd ℂ (conformalQuot σ S Z) / (conformalQuot σ S Z) ^ 2 -
        starRingEnd ℂ (σ'Γ S) / σ'Γ S) * ((starRingEnd ℂ S - starRingEnd ℂ Z) / (S - Z)) +
      starRingEnd ℂ (σ'Γ S) * ((conformalQuot σ S Z)⁻¹ - (σ'Γ S)⁻¹) * S ^ (-2 : ℤ)) := by rfl
@[simp, grind =] theorem kernelOmega2Reg_apply (ψ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ) (S Z : ℂ) :
    kernelOmega2Reg ψ σ σ'Γ S Z = -((ψ S : ℂ) / (4 * Complex.I)) *
      ((σ'Γ S * starRingEnd ℂ (conformalQuot σ S Z) / (conformalQuot σ S Z) ^ 2 -
          starRingEnd ℂ (σ'Γ S) / σ'Γ S) * ((starRingEnd ℂ S - starRingEnd ℂ Z) / (S - Z)) +
        starRingEnd ℂ (σ'Γ S) * ((conformalQuot σ S Z)⁻¹ - (σ'Γ S)⁻¹) * S ^ (-2 : ℤ)) := by rfl

/-- Cancellation-kernel decomposition of `kernelOmega2 ψ σ σ'Γ S Z` for `S` on the unit circle. -/
theorem kernelOmega2_eq_cauchyUnitCircleK_add_reg (ψ : ℂ → ℝ) {σ σ'Γ : ℂ → ℂ} {S Z : ℂ}
    (hS : S ∈ sphere (0 : ℂ) 1) (hSZ : S ≠ Z) (hσ' : σ'Γ S ≠ 0) (hd : conformalQuot σ S Z ≠ 0) :
    kernelOmega2 ψ σ σ'Γ S Z =
      ((ψ S : ℂ) / (4 * Complex.I)) * (starRingEnd ℂ (σ'Γ S) / σ'Γ S) * (S - Z) *
        cauchyUnitCircleK S Z + kernelOmega2Reg ψ σ σ'Γ S Z := by
  have hS_ne : S ≠ 0 := norm_ne_zero_iff.mp (by linarith [mem_sphere_zero_iff_norm.mp hS])
  have hSZ_ne : S - Z ≠ 0 := sub_ne_zero.mpr hSZ
  have hconjS : starRingEnd ℂ S = S⁻¹ := starRingEnd_eq_inv_of_mem_unitSphere hS
  have hd_im : conformalQuotIm σ S Z = (conformalQuot σ S Z -
      starRingEnd ℂ (conformalQuot σ S Z) * ((S⁻¹ - starRingEnd ℂ Z) / (S - Z))) /
      (2 * Complex.I) := by
    have hσ_sub : σ S - σ Z = conformalQuot σ S Z * (S - Z) := by
      rw [conformalQuot_apply, div_mul_cancel₀ _ hSZ_ne]
    rw [conformalQuotIm_apply, conformalIm_apply, conformalIm_apply,
      show (((σ S).im - (σ Z).im : ℝ) : ℂ) = ((σ S - σ Z) - starRingEnd ℂ (σ S - σ Z)) /
        (2 * Complex.I) by rw [← Complex.sub_im, Complex.sub_conj]; push_cast; field_simp,
      hσ_sub, map_mul, map_sub, hconjS]; field_simp [hSZ_ne]
  have hK : (S - Z) * cauchyUnitCircleK S Z = -((S⁻¹ - starRingEnd ℂ Z) / (S - Z) + S⁻¹ ^ 2) := by
    rw [cauchyUnitCircleK_def]; field_simp [hSZ_ne, hS_ne]; ring
  rw [kernelOmega2_apply, kernelOmega2Reg_apply, hd_im, circleDerivIm_apply, hconjS,
    show S ^ (-2 : ℤ) = S⁻¹ ^ 2 by simp [zpow_neg, inv_pow],
    mul_assoc (((ψ S : ℂ) / (4 * Complex.I)) * (starRingEnd ℂ (σ'Γ S) / σ'Γ S)), hK]
  field_simp [Complex.I_ne_zero, hd, hσ', hSZ_ne, hS_ne]; ring

/-- Quotient form of the cancellation-kernel decomposition of `kernelOmega2 ψ σ σ'Γ S Z / (S - Z)`
on the unit circle. -/
theorem kernelOmega2_div_sub_eq_cauchyUnitCircleK_add_reg (ψ : ℂ → ℝ) {σ σ'Γ : ℂ → ℂ} {S Z : ℂ}
    (hS : S ∈ sphere (0 : ℂ) 1) (hSZ : S ≠ Z) (hσ' : σ'Γ S ≠ 0) (hd : conformalQuot σ S Z ≠ 0) :
    kernelOmega2 ψ σ σ'Γ S Z / (S - Z) =
      ((ψ S : ℂ) / (4 * Complex.I)) * (starRingEnd ℂ (σ'Γ S) / σ'Γ S) *
        cauchyUnitCircleK S Z + kernelOmega2Reg ψ σ σ'Γ S Z / (S - Z) := by
  rw [kernelOmega2_eq_cauchyUnitCircleK_add_reg ψ hS hSZ hσ' hd, add_div]
  congr 1; field_simp [sub_ne_zero.mpr hSZ]

end KernelsAndCancellation

/-! ### Section 3: Erratum 3 — Disproof of Literal Interior Modulus Bound for `Ω₂` -/

section Erratum3Counterexample

/-- On the unit disk with corner `zCorner 0 = -1` and exponent `α 0 = 1 / 2`, the constant density
`φ₁ = fun _ ↦ 1` is continuous on `sphere 0 1 \ {-1}` and satisfies the corner growth bound
`|φ₁ z| ≤ 2 * ‖z - (-1)‖ ^ (-(1 / 2 : ℝ))`. -/
theorem unitDisk_const_density_satisfies_lemma10c :
    ContinuousOn (fun _ : ℂ ↦ (1 : ℝ)) (sphere (0 : ℂ) 1 \ {(-1 : ℂ)}) ∧
      ∀ z ∈ sphere (0 : ℂ) 1 \ {(-1 : ℂ)},
        |(1 : ℝ)| ≤ 2 * ‖z - (-1 : ℂ)‖ ^ (-(1 / 2 : ℝ)) := by
  refine ⟨continuousOn_const, fun z hz ↦ ?_⟩
  have hz_pos : 0 < ‖z - (-1 : ℂ)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Set.mem_singleton_iff.not.mp hz.2))
  have hrpow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖z - (-1 : ℂ)‖ ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hz_pos
      ((norm_sub_le _ _).trans (by rw [mem_sphere_zero_iff_norm.mp hz.1]; norm_num)) (by norm_num)
  have htwo : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 : (2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
      calc (2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add two_pos]; norm_num
    rw [h1]; simpa using Real.rpow_le_rpow zero_le_one one_le_two (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [abs_one]; exact htwo.trans (mul_le_mul_of_nonneg_left hrpow zero_le_two)

/-- Along the radial segment `Z = 1 - r ∈ ball 0 1` (`r ∈ Ioo 0 1`) approaching `S = 1` on the
unit disk (`σ = id`, `σ'Γ = 1`, `φ₁ = 1`), `kernelOmega2` equals `Complex.I / 2`. -/
theorem kernelOmega2_unitDisk_one_sub_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ((1 - r : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 ∧
      (1 : ℂ) ∈ sphere (0 : ℂ) 1 \ cornerSet (fun _ : Fin 1 ↦ (-1 : ℂ)) ∧
      kernelOmega2 (pullbackDensity (fun _ ↦ 1) id) id (fun _ ↦ 1) 1 ((1 - r : ℝ) : ℂ) =
        Complex.I / 2 ∧
      ‖kernelOmega2 (pullbackDensity (fun _ ↦ 1) id) id (fun _ ↦ 1) 1 ((1 - r : ℝ) : ℂ)‖ =
        1 / 2 := by
  have hZ : ((1 - r : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hr.2])]
    linarith [hr.1]
  have hS : (1 : ℂ) ∈ sphere (0 : ℂ) 1 \ cornerSet (fun _ : Fin 1 ↦ (-1 : ℂ)) :=
    ⟨by simp, by rw [mem_cornerSet_iff]; rintro ⟨_, h⟩; norm_num at h⟩
  have hquot : conformalQuot id 1 ((1 - r : ℝ) : ℂ) = 1 := by
    rw [conformalQuot_apply, id_eq, id_eq, show (1 : ℂ) - ((1 - r : ℝ) : ℂ) = (r : ℂ) by
      push_cast; ring, div_self (Complex.ofReal_ne_zero.mpr hr.1.ne')]
  have hdim : circleDerivIm (fun _ ↦ (1 : ℂ)) 1 = -Complex.I := by
    rw [circleDerivIm_apply]; simp only [map_one, one_zpow, mul_one]
    field_simp [Complex.I_ne_zero]; rw [sq, Complex.I_mul_I]; ring
  have hval : kernelOmega2 (pullbackDensity (fun _ ↦ 1) id) id (fun _ ↦ 1) 1 ((1 - r : ℝ) : ℂ) =
      Complex.I / 2 := by
    rw [kernelOmega2_apply, pullbackDensity_apply, hquot, conformalQuotIm_apply, conformalIm_apply,
      conformalIm_apply, hdim]; simp; field_simp
  exact ⟨hZ, hS, hval, by rw [hval, norm_div, Complex.norm_I, Complex.norm_ofNat]⟩

private lemma mathcalR_fin_one (x₀ z : ℂ) : mathcalR (fun _ : Fin 1 ↦ x₀) z = ‖z - x₀‖ := by
  let X : Fin 1 → ℂ := fun _ ↦ x₀
  refine le_antisymm (mathcalR_le_norm_sub X z 0) ?_; by_contra! hlt
  exact (lt_mathcalR_of_mem_sdiff_cornerNbhd zero_lt_one (E := univ) (r := mathcalR X z)
    ⟨mem_univ z, fun hmem ↦ by
      obtain ⟨k, _, hk⟩ := mem_cornerNbhd_iff.mp hmem; rw [Fin.eq_zero k] at hk; linarith⟩).false

/-- Disproof of the literal interior local modulus bound for `kernelOmega2` on the unit disk
(`m = 1`, `X 0 = -1`, `σ = id`, `σ'Γ = 1`, `r₀ = 1 / 8`, `ω₁ = ω₁' = sqrtCapModulus`, `φ₁ = 1`). -/
theorem not_lemma10_literal_omega2_interior :
    let X : Fin 1 → ℂ := fun _ ↦ -1
    let ψ : ℂ → ℝ := pullbackDensity (fun _ ↦ 1) id
    ¬ ∃ C : ℝ, ∀ Z ∈ ball (0 : ℂ) 1, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖kernelOmega2 ψ id (fun _ ↦ 1) S Z‖ ≤
        (C / (mathcalR X S) ^ (1 / 2 : ℝ)) *
          min (cornerModulus X (1 / 8) sqrtCapModulus sqrtCapModulus Z ‖S - Z‖ /
              cornerModulus X (1 / 8) sqrtCapModulus sqrtCapModulus Z (mathcalR X Z / 2)) 1 := by
  intro X ψ ⟨C, hC⟩
  let M : ℝ := max C 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let r : ℝ := min (1 / 4) (1 / (64 * M ^ 2))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_q : r ≤ 1 / 4 := min_le_left _ _; have hr_M : r ≤ 1 / (64 * M ^ 2) := min_le_right _ _
  obtain ⟨hZ_ball, hS_mem, _, hnorm_om⟩ := kernelOmega2_unitDisk_one_sub_eq ⟨hr_pos, by linarith⟩
  let Z : ℂ := ((1 - r : ℝ) : ℂ)
  have hR1 : mathcalR X 1 = 2 := by
    rw [mathcalR_fin_one (-1) 1, show (1 : ℂ) - (-1) = (2 : ℂ) by ring, Complex.norm_ofNat]
  have hRZ : mathcalR X Z = 2 - r := by
    rw [mathcalR_fin_one (-1) Z, show Z - (-1) = ((2 - r : ℝ) : ℂ) by dsimp [Z]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hRZ_gt : (1 / 8 : ℝ) / 2 < mathcalR X Z := by rw [hRZ]; linarith
  have hSZ_norm : ‖(1 : ℂ) - Z‖ = r := by
    rw [show (1 : ℂ) - Z = (r : ℂ) by dsimp [Z]; push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hnum : cornerModulus X (1 / 8) sqrtCapModulus sqrtCapModulus Z ‖(1 : ℂ) - Z‖ =
      2 * Real.sqrt r := by
    rw [cornerModulus_of_gt X (1 / 8) sqrtCapModulus sqrtCapModulus hRZ_gt, hSZ_norm,
      sqrtCapModulus_apply, min_eq_left (by linarith)]; ring
  have hden : cornerModulus X (1 / 8) sqrtCapModulus sqrtCapModulus Z (mathcalR X Z / 2) =
      2 * Real.sqrt ((2 - r) / 2) := by
    rw [cornerModulus_of_gt X (1 / 8) sqrtCapModulus sqrtCapModulus hRZ_gt, hRZ,
      sqrtCapModulus_apply, min_eq_left (by linarith)]; ring
  have hden_ge : 1 ≤ 2 * Real.sqrt ((2 - r) / 2) := by
    have h1 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq zero_le_two]
    linarith [Real.sqrt_le_sqrt (show (1 / 4 : ℝ) ≤ (2 - r) / 2 by linarith)]
  have hnum_le : 2 * Real.sqrt r ≤ 1 / (4 * M) := by
    have hsq : Real.sqrt r ≤ 1 / (8 * M) := (Real.sqrt_le_sqrt hr_M).trans (by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, show (64 : ℝ) * M ^ 2 = (8 * M) ^ 2 by ring,
        Real.sqrt_sq (by positivity)])
    calc 2 * Real.sqrt r ≤ 2 * (1 / (8 * M)) := mul_le_mul_of_nonneg_left hsq zero_le_two
      _ = 1 / (4 * M) := by ring
  let ratio : ℝ := cornerModulus X (1 / 8) sqrtCapModulus sqrtCapModulus Z ‖(1 : ℂ) - Z‖ /
    cornerModulus X (1 / 8) sqrtCapModulus sqrtCapModulus Z (mathcalR X Z / 2)
  have hratio_nn : 0 ≤ ratio := by dsimp only [ratio]; rw [hnum, hden]; positivity
  have hratio_le : ratio ≤ 1 / (4 * M) := by
    dsimp only [ratio]; rw [hnum, hden]; exact (div_le_self (by positivity) hden_ge).trans hnum_le
  have hrpow2 : 1 ≤ (mathcalR X 1) ^ (1 / 2 : ℝ) := by
    rw [hR1]; simpa using Real.rpow_le_rpow zero_le_one one_le_two (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hcoeff : C / (mathcalR X 1) ^ (1 / 2 : ℝ) ≤ M :=
    (div_le_div_of_nonneg_right (le_max_left C 1) (by linarith)).trans
      (div_le_self hM_pos.le hrpow2)
  have hbd := hC Z hZ_ball 1 hS_mem; rw [hnorm_om] at hbd
  have hprod : (C / (mathcalR X 1) ^ (1 / 2 : ℝ)) * min ratio 1 ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right hcoeff (le_min hratio_nn zero_le_one)).trans
      ((mul_le_mul_of_nonneg_left ((min_le_left ratio 1).trans hratio_le) hM_pos.le).trans_eq
        (by field_simp [hM_pos.ne']))
  linarith

end Erratum3Counterexample

/-! ### Section 4: Integral Decomposition, Operators, Class `K{γ_j}`, and Integral System -/

section IntegralDecompositionAndSystem

/-- Combined first-component kernel `Ω_* = Ω₁^{ψ₁} + 2i Ω₂^{ψ₁} - 2 Ω₂^{ψ₃}`. -/
def kernelOmegaStar1 (ψ₁ ψ₃ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ) (S Z : ℂ) : ℂ :=
  kernelOmega1 ψ₁ σ σ'Γ S Z + 2 * Complex.I * kernelOmega2 ψ₁ σ σ'Γ S Z -
    2 * kernelOmega2 ψ₃ σ σ'Γ S Z
theorem kernelOmegaStar1_def : kernelOmegaStar1 = fun ψ₁ ψ₃ σ σ'Γ S Z ↦
    kernelOmega1 ψ₁ σ σ'Γ S Z + 2 * Complex.I * kernelOmega2 ψ₁ σ σ'Γ S Z -
      2 * kernelOmega2 ψ₃ σ σ'Γ S Z := by rfl
@[simp, grind =] theorem kernelOmegaStar1_apply (ψ₁ ψ₃ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ) (S Z : ℂ) :
    kernelOmegaStar1 ψ₁ ψ₃ σ σ'Γ S Z = kernelOmega1 ψ₁ σ σ'Γ S Z +
      2 * Complex.I * kernelOmega2 ψ₁ σ σ'Γ S Z - 2 * kernelOmega2 ψ₃ σ σ'Γ S Z := by rfl

/-- Combined third-component kernel `Ω_{**} = Ω₁^{ψ₃} - 2i Ω₂^{ψ₃} - 2 Ω₂^{ψ₁}`. -/
def kernelOmegaStar2 (ψ₁ ψ₃ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ) (S Z : ℂ) : ℂ :=
  kernelOmega1 ψ₃ σ σ'Γ S Z - 2 * Complex.I * kernelOmega2 ψ₃ σ σ'Γ S Z -
    2 * kernelOmega2 ψ₁ σ σ'Γ S Z
theorem kernelOmegaStar2_def : kernelOmegaStar2 = fun ψ₁ ψ₃ σ σ'Γ S Z ↦
    kernelOmega1 ψ₃ σ σ'Γ S Z - 2 * Complex.I * kernelOmega2 ψ₃ σ σ'Γ S Z -
      2 * kernelOmega2 ψ₁ σ σ'Γ S Z := by rfl
@[simp, grind =] theorem kernelOmegaStar2_apply (ψ₁ ψ₃ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ) (S Z : ℂ) :
    kernelOmegaStar2 ψ₁ ψ₃ σ σ'Γ S Z = kernelOmega1 ψ₃ σ σ'Γ S Z -
      2 * Complex.I * kernelOmega2 ψ₃ σ σ'Γ S Z - 2 * kernelOmega2 ψ₁ σ σ'Γ S Z := by rfl

/-- Cauchy-type unit-circle integral `\mathcal{I}[Ω](Z) = (2πi)⁻¹ ∮_{|S|=1} Ω(S, Z)/(S - Z) dS`. -/
def cauchyCircleIntegral (Ω : ℂ → ℂ → ℂ) (Z : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ • ∮ S in C(0, 1), Ω S Z / (S - Z)
theorem cauchyCircleIntegral_def : cauchyCircleIntegral = fun Ω Z ↦
    (2 * Real.pi * Complex.I)⁻¹ • ∮ S in C(0, 1), Ω S Z / (S - Z) := by rfl
@[simp, grind =] theorem cauchyCircleIntegral_apply (Ω : ℂ → ℂ → ℂ) (Z : ℂ) :
    cauchyCircleIntegral Ω Z = (2 * Real.pi * Complex.I)⁻¹ • ∮ S in C(0, 1), Ω S Z / (S - Z) :=
  by rfl

/-- Principal-value Cauchy integral `\mathcal{I}[Ω](Z₀) = (2πi)⁻¹ \mathrm{p.v.} ∮ Ω/(S - Z₀)`. -/
def cauchyBoundaryPV (Ω : ℂ → ℂ → ℂ) (Z₀ : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ • cauchyPV (fun S ↦ Ω S Z₀) Z₀
theorem cauchyBoundaryPV_def : cauchyBoundaryPV = fun Ω Z₀ ↦
    (2 * Real.pi * Complex.I)⁻¹ • cauchyPV (fun S ↦ Ω S Z₀) Z₀ := by rfl
@[simp, grind =] theorem cauchyBoundaryPV_apply (Ω : ℂ → ℂ → ℂ) (Z₀ : ℂ) :
    cauchyBoundaryPV Ω Z₀ = (2 * Real.pi * Complex.I)⁻¹ • cauchyPV (fun S ↦ Ω S Z₀) Z₀ := by rfl

/-- Inside `ball 0 1`, `cauchyBoundaryPV` agrees with `cauchyCircleIntegral`. -/
theorem cauchyBoundaryPV_eq_cauchyCircleIntegral_of_mem_ball {Ω : ℂ → ℂ → ℂ} {Z : ℂ}
    (hZ : Z ∈ ball (0 : ℂ) 1) : cauchyBoundaryPV Ω Z = cauchyCircleIntegral Ω Z := by
  rw [cauchyBoundaryPV_apply, cauchyCircleIntegral_apply, cauchyPV_eq_circleIntegral_of_mem_ball hZ]

/-- When `S ↦ Ω S Z₀ / (S - Z₀)` is circle integrable, `cauchyBoundaryPV` equals
`cauchyCircleIntegral`. -/
theorem cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable {Ω : ℂ → ℂ → ℂ} {Z₀ : ℂ}
    (hInt : CircleIntegrable (fun S ↦ Ω S Z₀ / (S - Z₀)) 0 1) :
    cauchyBoundaryPV Ω Z₀ = cauchyCircleIntegral Ω Z₀ := by
  rw [cauchyBoundaryPV_apply, cauchyCircleIntegral_apply, cauchyPV_eq_circleIntegral hInt]

private lemma circleIntegrable_const_mul {f : ℂ → ℂ} (c : ℂ) (hf : CircleIntegrable f 0 1) :
    CircleIntegrable (fun S ↦ c * f S) 0 1 := by
  simpa only [smul_eq_mul] using hf.const_fun_smul (a := c)

private lemma circleIntegrable_ofReal_of_real {ψ : ℂ → ℝ} (hψ : CircleIntegrable ψ 0 1) :
    CircleIntegrable (fun S ↦ (ψ S : ℂ)) 0 1 :=
  ⟨Complex.ofRealCLM.integrable_comp hψ.1, Complex.ofRealCLM.integrable_comp hψ.2⟩

private lemma circleIntegrable_mul_circleDerivIm {ψ : ℂ → ℝ} {σ'Γ : ℂ → ℂ}
    (hψ_σ' : CircleIntegrable (fun S ↦ (ψ S : ℂ) * σ'Γ S) 0 1) :
    CircleIntegrable (fun S ↦ (ψ S : ℂ) * circleDerivIm σ'Γ S) 0 1 := by
  let conjL : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hconj : CircleIntegrable (fun S ↦ starRingEnd ℂ ((ψ S : ℂ) * σ'Γ S)) 0 1 :=
    ⟨conjL.integrable_comp hψ_σ'.1, conjL.integrable_comp hψ_σ'.2⟩
  have hzpow : ContinuousOn (fun S : ℂ ↦ S ^ (-2 : ℤ)) (sphere (0 : ℂ) |(1 : ℝ)|) := by
    rw [abs_one]; exact ContinuousOn.zpow₀ continuousOn_id (-2) fun S hS ↦ Or.inl fun h0 ↦ by
      rw [id_eq] at h0; simpa [h0] using mem_sphere_zero_iff_norm.mp hS
  refine ((hψ_σ'.fun_add (hconj.fun_mul_continuousOn hzpow)).fun_mul_continuousOn
    (continuousOn_const (c := (2 * Complex.I)⁻¹))).congr fun θ _ ↦ ?_
  dsimp only; simp only [circleDerivIm_apply, map_mul, Complex.conj_ofReal]; ring

private lemma continuousOn_conformalQuot_sphere_of_mem_ball {σ : ℂ → ℂ} {Z : ℂ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1)) (hZ : Z ∈ ball (0 : ℂ) 1) :
    ContinuousOn (fun S ↦ conformalQuot σ S Z) (sphere (0 : ℂ) |(1 : ℝ)|) ∧
      (∀ S ∈ sphere (0 : ℂ) |(1 : ℝ)|, conformalQuot σ S Z ≠ 0) ∧
      ContinuousOn (fun S ↦ conformalQuotIm σ S Z) (sphere (0 : ℂ) |(1 : ℝ)|) ∧
      (∀ S ∈ sphere (0 : ℂ) |(1 : ℝ)|, S - Z ≠ 0) := by
  rw [abs_one]
  have hSZ : ∀ S ∈ sphere (0 : ℂ) 1, S - Z ≠ 0 := fun S hS ↦
    sub_ne_zero.mpr (ne_of_mem_of_not_mem hS (Set.disjoint_right.mp Metric.sphere_disjoint_ball hZ))
  have hσS := hσ_cont.mono sphere_subset_closedBall
  refine ⟨?_, fun S hS ↦ ?_, ?_, hSZ⟩
  · rw [show (fun S ↦ conformalQuot σ S Z) = fun S ↦ (σ S - σ Z) / (S - Z) from
      funext fun S ↦ conformalQuot_apply σ S Z]
    exact (hσS.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) hSZ
  · rw [conformalQuot_apply]
    exact div_ne_zero (sub_ne_zero.mpr (hσ_inj.ne (sphere_subset_closedBall hS)
      (ball_subset_closedBall hZ) (sub_ne_zero.mp (hSZ S hS)))) (hSZ S hS)
  · rw [show (fun S ↦ conformalQuotIm σ S Z) = fun S ↦ (((σ S - σ Z).im : ℝ) : ℂ) / (S - Z) by
      ext S; simp [conformalQuotIm_apply]]
    exact ((Complex.continuous_ofReal.comp Complex.continuous_im).comp_continuousOn
      (hσS.sub continuousOn_const)).div (continuousOn_id.sub continuousOn_const) hSZ

private lemma circleIntegrable_kernelOmega1_div {ψ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ} {Z : ℂ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1)) (hψ : CircleIntegrable ψ 0 1)
    (hψ_σ' : CircleIntegrable (fun S ↦ (ψ S : ℂ) * σ'Γ S) 0 1) (hZ : Z ∈ ball (0 : ℂ) 1) :
    CircleIntegrable (fun S ↦ kernelOmega1 ψ σ σ'Γ S Z / (S - Z)) 0 1 := by
  obtain ⟨hq, hq_ne, _, hSZ⟩ := continuousOn_conformalQuot_sphere_of_mem_ball hσ_cont hσ_inj hZ
  have hc2 : ContinuousOn (fun S ↦ (S - Z)⁻¹) (sphere (0 : ℂ) |(1 : ℝ)|) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hSZ
  have hc1 : ContinuousOn (fun S ↦ (conformalQuot σ S Z)⁻¹ * (S - Z)⁻¹)
      (sphere (0 : ℂ) |(1 : ℝ)|) := (hq.inv₀ hq_ne).mul hc2
  refine ((hψ_σ'.fun_mul_continuousOn hc1).fun_sub
    ((circleIntegrable_ofReal_of_real hψ).fun_mul_continuousOn hc2)).congr fun θ _ ↦ ?_
  dsimp only; simp only [kernelOmega1_apply, div_eq_mul_inv]; ring

private lemma circleIntegrable_kernelOmega2_div {ψ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ} {Z : ℂ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hψ_σ' : CircleIntegrable (fun S ↦ (ψ S : ℂ) * σ'Γ S) 0 1) (hZ : Z ∈ ball (0 : ℂ) 1) :
    CircleIntegrable (fun S ↦ kernelOmega2 ψ σ σ'Γ S Z / (S - Z)) 0 1 := by
  obtain ⟨hq, hq_ne, hqim, hSZ⟩ := continuousOn_conformalQuot_sphere_of_mem_ball hσ_cont hσ_inj hZ
  have hc_sz : ContinuousOn (fun S ↦ (S - Z)⁻¹) (sphere (0 : ℂ) |(1 : ℝ)|) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hSZ
  have hc1 : ContinuousOn
      (fun S ↦ ((1 : ℂ) / 2) * conformalQuotIm σ S Z * ((conformalQuot σ S Z) ^ 2)⁻¹ * (S - Z)⁻¹)
      (sphere (0 : ℂ) |(1 : ℝ)|) := ((continuousOn_const.mul hqim).mul
    ((hq.pow 2).inv₀ fun S hS ↦ pow_ne_zero 2 (hq_ne S hS))).mul hc_sz
  have hc2 : ContinuousOn (fun S ↦ ((1 : ℂ) / 2) * (conformalQuot σ S Z)⁻¹ * (S - Z)⁻¹)
      (sphere (0 : ℂ) |(1 : ℝ)|) := (continuousOn_const.mul (hq.inv₀ hq_ne)).mul hc_sz
  refine ((hψ_σ'.fun_mul_continuousOn hc1).fun_sub
    ((circleIntegrable_mul_circleDerivIm hψ_σ').fun_mul_continuousOn hc2)).congr fun θ _ ↦ ?_
  dsimp only; simp only [kernelOmega2_apply, div_eq_mul_inv]; ring

private lemma circleIntegrable_schwarz_pieces {ψ : ℂ → ℝ} {Z : ℂ}
    (hψ : CircleIntegrable ψ 0 1) (hZ : Z ∈ ball (0 : ℂ) 1) :
    CircleIntegrable (fun S ↦ (ψ S : ℂ) / S) 0 1 ∧
      CircleIntegrable (fun S ↦ ((ψ S : ℂ) / S) * ((S + Z) / (S - Z))) 0 1 ∧
      CircleIntegrable (fun S ↦ ((ψ S : ℂ) / S) * (1 + (S + Z) / (S - Z))) 0 1 := by
  have hS_ne : ∀ S ∈ sphere (0 : ℂ) |(1 : ℝ)|, S ≠ 0 := by
    rw [abs_one]
    exact fun S hS ↦ norm_ne_zero_iff.mp (by linarith [mem_sphere_zero_iff_norm.mp hS])
  have hSZ_ne : ∀ S ∈ sphere (0 : ℂ) |(1 : ℝ)|, S - Z ≠ 0 := by
    rw [abs_one]; exact fun S hS ↦ sub_ne_zero.mpr (ne_of_mem_of_not_mem hS
      (Set.disjoint_right.mp Metric.sphere_disjoint_ball hZ))
  have hc_hr : ContinuousOn (fun S : ℂ ↦ (S + Z) / (S - Z)) (sphere (0 : ℂ) |(1 : ℝ)|) :=
    (continuousOn_id.add continuousOn_const).div (continuousOn_id.sub continuousOn_const) hSZ_ne
  have h1 : CircleIntegrable (fun S ↦ (ψ S : ℂ) / S) 0 1 :=
    ((circleIntegrable_ofReal_of_real hψ).fun_mul_continuousOn (continuousOn_id.inv₀ hS_ne)).congr
      fun _ _ ↦ (div_eq_mul_inv _ _).symm
  exact ⟨h1, h1.fun_mul_continuousOn hc_hr, h1.fun_mul_continuousOn (continuousOn_const.add hc_hr)⟩

private lemma circleIntegral_smul_const {g : ℂ → ℂ} (hg : CircleIntegrable g 0 1)
    (a : BiharmonicAlgebra) : CircleIntegrable (fun S ↦ g S • a) 0 1 ∧
      (∮ S in C(0, 1), g S • a) = (∮ S in C(0, 1), g S) • a := by
  refine ⟨hg.fun_smul_continuousOn continuousOn_const, ?_⟩
  let L : ℂ →L[ℂ] BiharmonicAlgebra := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a
  have hlhs : (∫ θ in (0 : ℝ)..2 * Real.pi,
      L (deriv (circleMap 0 1) θ • g (circleMap 0 1 θ))) = ∮ S in C(0, 1), g S • a :=
    intervalIntegral.integral_congr fun θ _ ↦ by simp [L, smul_eq_mul, mul_smul]
  have hrhs : L (∫ θ in (0 : ℝ)..2 * Real.pi,
      deriv (circleMap 0 1) θ • g (circleMap 0 1 θ)) = (∮ S in C(0, 1), g S) • a := by
    simp [L, circleIntegral]
  exact hlhs ▸ hrhs ▸ L.intervalIntegral_comp_comm hg.out

private lemma circleIntegral_smul_add_smul {f₁ f₃ : ℂ → ℂ}
    (hf₁ : CircleIntegrable f₁ 0 1) (hf₃ : CircleIntegrable f₃ 0 1) (a₁ a₃ : BiharmonicAlgebra) :
    CircleIntegrable (fun S ↦ f₁ S • a₁ + f₃ S • a₃) 0 1 ∧
      (∮ S in C(0, 1), (f₁ S • a₁ + f₃ S • a₃)) =
        (∮ S in C(0, 1), f₁ S) • a₁ + (∮ S in C(0, 1), f₃ S) • a₃ := by
  obtain ⟨hi₁, he₁⟩ := circleIntegral_smul_const hf₁ a₁
  obtain ⟨hi₃, he₃⟩ := circleIntegral_smul_const hf₃ a₃
  exact ⟨hi₁.fun_add hi₃, by rw [circleIntegral.integral_add hi₁ hi₃, he₁, he₃]⟩

private lemma biharmonic_integrand_pointwise_eq (φ₁ φ₃ : ℂ → ℝ) {σ σ'Γ : ℂ → ℂ} {S Z : ℂ}
    (hS_ne : S ≠ 0) (hSZ_ne : S - Z ≠ 0) (hσSZ_ne : σ S - σ Z ≠ 0) :
    (φ₁ (σ S) • e₁ + φ₃ (σ S) • e₂) * (ofPlane (σ S) - conformalLift σ Z)⁻¹ *
        ((S * Complex.I) • conformalLiftDeriv σ'Γ S) =
      (S * Complex.I) • ((S - Z)⁻¹ • biharmonicOmega1 φ₁ φ₃ σ σ'Γ S Z +
        ((2 * Complex.I) • e₁ - (2 : ℂ) • e₂) *
          ((S - Z)⁻¹ • biharmonicOmega2 φ₁ φ₃ σ σ'Γ S Z) +
        (2 : ℂ)⁻¹ • (((1 + (S + Z) / (S - Z)) / S) • pullbackBiharmonicDensity φ₁ φ₃ σ S)) := by
  have hd_ne : conformalQuot σ S Z ≠ 0 := by
    rw [conformalQuot_apply]; exact div_ne_zero hσSZ_ne hSZ_ne
  have hσ_eq : σ S - σ Z = conformalQuot σ S Z * (S - Z) := by
    rw [conformalQuot_apply, div_mul_cancel₀ _ hSZ_ne]
  have him_eq : (((conformalIm σ S - conformalIm σ Z : ℝ) : ℂ)) =
      conformalQuotIm σ S Z * (S - Z) := by rw [conformalQuotIm_apply, div_mul_cancel₀ _ hSZ_ne]
  let b1 : ℂ := (σ'Γ S / conformalQuot σ S Z - 1) / (S - Z)
  let b3 : ℂ := ((1 : ℂ) / 2) * ((1 + (S + Z) / (S - Z)) / S)
  let a2 : ℂ := (σ'Γ S * conformalQuotIm σ S Z / (conformalQuot σ S Z) ^ 2 -
    circleDerivIm σ'Γ S / conformalQuot σ S Z) / (S - Z)
  have hker : (conformalLift σ S - conformalLift σ Z)⁻¹ * conformalLiftDeriv σ'Γ S =
      (b1 + b3) • e₁ + ((Complex.I / 2) * a2) • ρ := by
    rw [conformalLift_sub_inv_eq, conformalLiftDeriv_apply]; apply ext_dual
    · simp only [dualFst_mul, dualFst_add, dualFst_sub, dualFst_smul, dualFst_e₁, mul_one,
        dualFst_ρ, mul_zero, add_zero, sub_zero, b1, b3]
      rw [hσ_eq]; field_simp [hd_ne, hSZ_ne, hS_ne]; ring
    · simp only [dualSnd_mul, dualFst_add, dualFst_sub, dualFst_smul, dualFst_e₁, mul_one,
        dualFst_ρ, mul_zero, add_zero, sub_zero, dualSnd_add, dualSnd_sub, dualSnd_smul,
        dualSnd_e₁, dualSnd_ρ, zero_add, zero_sub, a2]
      rw [hσ_eq, him_eq]; field_simp [hd_ne, hSZ_ne]; ring
  let Ψ : BiharmonicAlgebra := pullbackBiharmonicDensity φ₁ φ₃ σ S
  have hΨ : φ₁ (σ S) • e₁ + φ₃ (σ S) • e₂ = Ψ := by
    dsimp only [Ψ]
    rw [pullbackBiharmonicDensity_apply, pullbackDensity_apply, pullbackDensity_apply]
  have hom1 : (S - Z)⁻¹ • biharmonicOmega1 φ₁ φ₃ σ σ'Γ S Z = b1 • Ψ := by
    rw [biharmonicOmega1_eq_smul, smul_smul]; congr 1; dsimp only [b1]; ring
  have hom2 : (S - Z)⁻¹ • biharmonicOmega2 φ₁ φ₃ σ σ'Γ S Z = (((1 : ℂ) / 2) * a2) • Ψ := by
    rw [biharmonicOmega2_eq_smul, smul_smul]; congr 1; dsimp only [a2]; ring
  have hom3 : (2 : ℂ)⁻¹ • (((1 + (S + Z) / (S - Z)) / S) • Ψ) = b3 • Ψ := by
    rw [smul_smul]; congr 1; dsimp only [b3]; ring
  rw [hΨ, ← conformalLift_apply σ S, mul_smul_comm, mul_assoc, hker, hom1, hom2, hom3,
    ← I_smul_ρ]
  congr 1; rw [mul_add, mul_smul_comm, e₁_def, mul_one, add_smul, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, mul_comm Ψ ρ, smul_smul, show Complex.I / 2 * a2 = Complex.I * (1 / 2 * a2) by
    ring]; abel

/-- Interior decomposition of `biharmonicCauchyIntegral` at `conformalLift σ Z` (`Z ∈ ball 0 1`)
into unit-circle integrals of `biharmonicOmega1`, `biharmonicOmega2`, and the Herglotz–Schwarz
boundary kernel. -/
theorem biharmonicCauchyIntegral_eq_omega_sum {φ₁ φ₃ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ} {Z : ℂ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1)) (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hφ₁ : CircleIntegrable (pullbackDensity φ₁ σ) 0 1)
    (hφ₃ : CircleIntegrable (pullbackDensity φ₃ σ) 0 1)
    (hφ₁_σ' : CircleIntegrable (fun S ↦ (pullbackDensity φ₁ σ S : ℂ) * σ'Γ S) 0 1)
    (hφ₃_σ' : CircleIntegrable (fun S ↦ (pullbackDensity φ₃ σ S : ℂ) * σ'Γ S) 0 1)
    (hZ : Z ∈ ball (0 : ℂ) 1) :
    biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ (conformalLift σ Z) =
      e₁ * ((2 * Real.pi * Complex.I)⁻¹ •
          ∮ S in C(0, 1), (S - Z)⁻¹ • biharmonicOmega1 φ₁ φ₃ σ σ'Γ S Z) +
        ((2 * Complex.I) • e₁ - (2 : ℂ) • e₂) * ((2 * Real.pi * Complex.I)⁻¹ •
          ∮ S in C(0, 1), (S - Z)⁻¹ • biharmonicOmega2 φ₁ φ₃ σ σ'Γ S Z) +
        e₁ * ((4 * Real.pi * Complex.I)⁻¹ • ∮ S in C(0, 1),
          ((1 + (S + Z) / (S - Z)) / S) • pullbackBiharmonicDensity φ₁ φ₃ σ S) := by
  let ψ₁ := pullbackDensity φ₁ σ; let ψ₃ := pullbackDensity φ₃ σ
  let c₀ : BiharmonicAlgebra := (2 * Complex.I) • e₁ - (2 : ℂ) • e₂
  have h1_1 := circleIntegrable_kernelOmega1_div hσ_cont hσ_inj hφ₁ hφ₁_σ' hZ
  have h1_3 := circleIntegrable_kernelOmega1_div hσ_cont hσ_inj hφ₃ hφ₃_σ' hZ
  have h2_1 := circleIntegrable_kernelOmega2_div hσ_cont hσ_inj hφ₁_σ' hZ
  have h2_3 := circleIntegrable_kernelOmega2_div hσ_cont hσ_inj hφ₃_σ' hZ
  have hs_1 := (circleIntegrable_schwarz_pieces hφ₁ hZ).2.2
  have hs_3 := (circleIntegrable_schwarz_pieces hφ₃ hZ).2.2
  let F₁ : ℂ → BiharmonicAlgebra := fun S ↦ (S - Z)⁻¹ • biharmonicOmega1 φ₁ φ₃ σ σ'Γ S Z
  let F₂ : ℂ → BiharmonicAlgebra := fun S ↦ (S - Z)⁻¹ • biharmonicOmega2 φ₁ φ₃ σ σ'Γ S Z
  let F₃ : ℂ → BiharmonicAlgebra :=
    fun S ↦ ((1 + (S + Z) / (S - Z)) / S) • pullbackBiharmonicDensity φ₁ φ₃ σ S
  have hF₁_eq : F₁ = fun S ↦ (kernelOmega1 ψ₁ σ σ'Γ S Z / (S - Z)) • e₁ +
      (kernelOmega1 ψ₃ σ σ'Γ S Z / (S - Z)) • e₂ := by
    ext S <;> simp [F₁, biharmonicOmega1_apply, ψ₁, ψ₃, div_eq_inv_mul]
  have hF₂_eq : F₂ = fun S ↦ (kernelOmega2 ψ₁ σ σ'Γ S Z / (S - Z)) • e₁ +
      (kernelOmega2 ψ₃ σ σ'Γ S Z / (S - Z)) • e₂ := by
    ext S <;> simp [F₂, biharmonicOmega2_apply, ψ₁, ψ₃, div_eq_inv_mul]
  have hcF₂_eq : (fun S ↦ c₀ * F₂ S) = fun S ↦ (kernelOmega2 ψ₁ σ σ'Γ S Z / (S - Z)) • (c₀ * e₁) +
      (kernelOmega2 ψ₃ σ σ'Γ S Z / (S - Z)) • (c₀ * e₂) :=
    funext fun S ↦ by simp only [hF₂_eq, mul_add, mul_smul_comm]
  have hF₃_eq : F₃ = fun S ↦ (((ψ₁ S : ℂ) / S) * (1 + (S + Z) / (S - Z))) • e₁ +
      (((ψ₃ S : ℂ) / S) * (1 + (S + Z) / (S - Z))) • e₂ := by
    ext S <;> simp [F₃, pullbackBiharmonicDensity_apply, ψ₁, ψ₃] <;> ring
  have hF₁_ci := hF₁_eq ▸ (circleIntegral_smul_add_smul h1_1 h1_3 e₁ e₂).1
  obtain ⟨hcF₂_ci, hcF₂_int⟩ := circleIntegral_smul_add_smul h2_1 h2_3 (c₀ * e₁) (c₀ * e₂)
  have hcF₂_ci' : CircleIntegrable (fun S ↦ c₀ * F₂ S) 0 1 := hcF₂_eq ▸ hcF₂_ci
  have hcF₂_mul : (∮ S in C(0, 1), c₀ * F₂ S) = c₀ * (∮ S in C(0, 1), F₂ S) := by
    rw [hcF₂_eq, hcF₂_int, hF₂_eq, (circleIntegral_smul_add_smul h2_1 h2_3 e₁ e₂).2,
      mul_add, mul_smul_comm, mul_smul_comm]
  have hF₃_ci :=
    (hF₃_eq ▸ (circleIntegral_smul_add_smul hs_1 hs_3 e₁ e₂).1).const_fun_smul (a := (2 : ℂ)⁻¹)
  rw [biharmonicCauchyIntegral_def, show (∫ θ in (0 : ℝ)..2 * Real.pi,
      (φ₁ (σ (circleMap 0 1 θ)) • e₁ + φ₃ (σ (circleMap 0 1 θ)) • e₂) *
        (ofPlane (σ (circleMap 0 1 θ)) - conformalLift σ Z)⁻¹ *
        ofPlane (σ'Γ (circleMap 0 1 θ) * (circleMap 0 1 θ * Complex.I))) =
      ∮ S in C(0, 1), (F₁ S + c₀ * F₂ S + (2 : ℂ)⁻¹ • F₃ S) by
    rw [circleIntegral]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    set S := circleMap 0 1 θ; have hS := circleMap_mem_sphere 0 zero_le_one θ
    have hSZ := ne_of_mem_of_not_mem hS (Set.disjoint_right.mp Metric.sphere_disjoint_ball hZ)
    rw [ofPlane_mul_circleMap_I_eq, biharmonic_integrand_pointwise_eq φ₁ φ₃
      (circleMap_ne_center one_ne_zero) (sub_ne_zero.mpr hSZ)
      (sub_ne_zero.mpr (hσ_inj.ne (sphere_subset_closedBall hS) (ball_subset_closedBall hZ) hSZ)),
      deriv_circleMap],
    circleIntegral.integral_add (hF₁_ci.fun_add hcF₂_ci') hF₃_ci,
    circleIntegral.integral_add hF₁_ci hcF₂_ci', hcF₂_mul,
    show (∮ S in C(0, 1), (2 : ℂ)⁻¹ • F₃ S) = (2 : ℂ)⁻¹ • ∮ S in C(0, 1), F₃ S by
      rw [circleIntegral, circleIntegral, ← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun θ _ ↦ smul_comm _ _ _]
  simp only [c₀, e₁_def, one_mul, smul_add, mul_smul_comm, smul_smul]
  congr 2; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]; ring

private lemma circleIntegral_linear_combo {f g h : ℂ → ℂ} (α β : ℂ)
    (hf : CircleIntegrable f 0 1) (hg : CircleIntegrable g 0 1) (hh : CircleIntegrable h 0 1) :
    CircleIntegrable (fun S ↦ f S + α * g S - β * h S) 0 1 ∧
      (∮ S in C(0, 1), (f S + α * g S - β * h S)) =
        (∮ S in C(0, 1), f S) + α * (∮ S in C(0, 1), g S) - β * (∮ S in C(0, 1), h S) := by
  have hgα := circleIntegrable_const_mul α hg; have hhβ := circleIntegrable_const_mul β hh
  refine ⟨(hf.fun_add hgα).fun_sub hhβ, ?_⟩
  rw [circleIntegral.integral_sub (hf.fun_add hgα) hhβ, circleIntegral.integral_add hf hgα,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]

private lemma circleIntegral_omega_pair {φ₁ φ₃ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ} {Z : ℂ}
    (k : (ℂ → ℝ) → (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ → ℂ)
    (b : (ℂ → ℝ) → (ℂ → ℝ) → (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ → BiharmonicAlgebra)
    (hb : ∀ S, b φ₁ φ₃ σ σ'Γ S Z =
      k (pullbackDensity φ₁ σ) σ σ'Γ S Z • e₁ + k (pullbackDensity φ₃ σ) σ σ'Γ S Z • e₂)
    (h1 : CircleIntegrable (fun S ↦ k (pullbackDensity φ₁ σ) σ σ'Γ S Z / (S - Z)) 0 1)
    (h3 : CircleIntegrable (fun S ↦ k (pullbackDensity φ₃ σ) σ σ'Γ S Z / (S - Z)) 0 1) :
    (∮ S in C(0, 1), (S - Z)⁻¹ • b φ₁ φ₃ σ σ'Γ S Z) =
      (∮ S in C(0, 1), k (pullbackDensity φ₁ σ) σ σ'Γ S Z / (S - Z)) • e₁ +
        (∮ S in C(0, 1), k (pullbackDensity φ₃ σ) σ σ'Γ S Z / (S - Z)) • e₂ := by
  rw [show (fun S ↦ (S - Z)⁻¹ • b φ₁ φ₃ σ σ'Γ S Z) =
      fun S ↦ (k (pullbackDensity φ₁ σ) σ σ'Γ S Z / (S - Z)) • e₁ +
        (k (pullbackDensity φ₃ σ) σ σ'Γ S Z / (S - Z)) • e₂ from funext fun S ↦ by
    rw [hb, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul],
    (circleIntegral_smul_add_smul h1 h3 e₁ e₂).2]

/-- Basis decomposition of `biharmonicCauchyIntegral` on `ball 0 1` in `(e₁, e₂)` in terms of
`cauchyCircleIntegral`, `schwarzIntegral`, and `schwarzConst`. -/
theorem biharmonicCauchyIntegral_eq_e₁_add_e₂ {φ₁ φ₃ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ} {Z : ℂ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1)) (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hφ₁ : CircleIntegrable (pullbackDensity φ₁ σ) 0 1)
    (hφ₃ : CircleIntegrable (pullbackDensity φ₃ σ) 0 1)
    (hφ₁_σ' : CircleIntegrable (fun S ↦ (pullbackDensity φ₁ σ S : ℂ) * σ'Γ S) 0 1)
    (hφ₃_σ' : CircleIntegrable (fun S ↦ (pullbackDensity φ₃ σ S : ℂ) * σ'Γ S) 0 1)
    (hZ : Z ∈ ball (0 : ℂ) 1) :
    biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ (conformalLift σ Z) =
      (cauchyCircleIntegral
          (kernelOmegaStar1 (pullbackDensity φ₁ σ) (pullbackDensity φ₃ σ) σ σ'Γ) Z +
        (1 / 2 : ℂ) * schwarzIntegral (pullbackDensity φ₁ σ) Z +
        schwarzConst (pullbackDensity φ₁ σ)) • e₁ +
      (cauchyCircleIntegral
          (kernelOmegaStar2 (pullbackDensity φ₁ σ) (pullbackDensity φ₃ σ) σ σ'Γ) Z +
        (1 / 2 : ℂ) * schwarzIntegral (pullbackDensity φ₃ σ) Z +
        schwarzConst (pullbackDensity φ₃ σ)) • e₂ := by
  let ψ₁ := pullbackDensity φ₁ σ; let ψ₃ := pullbackDensity φ₃ σ
  have h1_1 := circleIntegrable_kernelOmega1_div hσ_cont hσ_inj hφ₁ hφ₁_σ' hZ
  have h1_3 := circleIntegrable_kernelOmega1_div hσ_cont hσ_inj hφ₃ hφ₃_σ' hZ
  have h2_1 := circleIntegrable_kernelOmega2_div hσ_cont hσ_inj hφ₁_σ' hZ
  have h2_3 := circleIntegrable_kernelOmega2_div hσ_cont hσ_inj hφ₃_σ' hZ
  obtain ⟨hs1_a, hs1_b, hs1_c⟩ := circleIntegrable_schwarz_pieces hφ₁ hZ
  obtain ⟨hs3_a, hs3_b, hs3_c⟩ := circleIntegrable_schwarz_pieces hφ₃ hZ
  rw [biharmonicCauchyIntegral_eq_omega_sum hσ_cont hσ_inj hφ₁ hφ₃ hφ₁_σ' hφ₃_σ' hZ]
  have hI₁ := circleIntegral_omega_pair (φ₁ := φ₁) (φ₃ := φ₃) (σ := σ) (σ'Γ := σ'Γ) (Z := Z)
    kernelOmega1 biharmonicOmega1 (fun S ↦ biharmonicOmega1_apply φ₁ φ₃ σ σ'Γ S Z) h1_1 h1_3
  have hI₂ := circleIntegral_omega_pair (φ₁ := φ₁) (φ₃ := φ₃) (σ := σ) (σ'Γ := σ'Γ) (Z := Z)
    kernelOmega2 biharmonicOmega2 (fun S ↦ biharmonicOmega2_apply φ₁ φ₃ σ σ'Γ S Z) h2_1 h2_3
  have hsp : ∀ {ψ : ℂ → ℝ}, CircleIntegrable (fun S ↦ (ψ S : ℂ) / S) 0 1 →
      CircleIntegrable (fun S ↦ ((ψ S : ℂ) / S) * ((S + Z) / (S - Z))) 0 1 →
      (∮ S in C(0, 1), ((ψ S : ℂ) / S) * (1 + (S + Z) / (S - Z))) =
        (∮ S in C(0, 1), (ψ S : ℂ) / S) + ∮ S in C(0, 1), ((ψ S : ℂ) / S) * ((S + Z) / (S - Z)) :=
    fun ha hb ↦ by
      rw [← circleIntegral.integral_add ha hb]
      exact circleIntegral.integral_congr zero_le_one fun _ _ ↦ by ring
  have hI₃ : (∮ S in C(0, 1),
      ((1 + (S + Z) / (S - Z)) / S) • pullbackBiharmonicDensity φ₁ φ₃ σ S) =
        ((∮ S in C(0, 1), (ψ₁ S : ℂ) / S) +
          ∮ S in C(0, 1), ((ψ₁ S : ℂ) / S) * ((S + Z) / (S - Z))) • e₁ +
        ((∮ S in C(0, 1), (ψ₃ S : ℂ) / S) +
          ∮ S in C(0, 1), ((ψ₃ S : ℂ) / S) * ((S + Z) / (S - Z))) • e₂ := by
    rw [show (fun S ↦ ((1 + (S + Z) / (S - Z)) / S) • pullbackBiharmonicDensity φ₁ φ₃ σ S) =
        fun S ↦ (((ψ₁ S : ℂ) / S) * (1 + (S + Z) / (S - Z))) • e₁ +
          (((ψ₃ S : ℂ) / S) * (1 + (S + Z) / (S - Z))) • e₂ by
      ext S <;> simp [pullbackBiharmonicDensity_apply, ψ₁, ψ₃] <;> ring,
      (circleIntegral_smul_add_smul hs1_c hs3_c e₁ e₂).2, hsp hs1_a hs1_b, hsp hs3_a hs3_b]
  have hstar1 : (∮ S in C(0, 1), kernelOmegaStar1 ψ₁ ψ₃ σ σ'Γ S Z / (S - Z)) =
      (∮ S in C(0, 1), kernelOmega1 ψ₁ σ σ'Γ S Z / (S - Z)) +
        (2 * Complex.I) * (∮ S in C(0, 1), kernelOmega2 ψ₁ σ σ'Γ S Z / (S - Z)) -
        2 * (∮ S in C(0, 1), kernelOmega2 ψ₃ σ σ'Γ S Z / (S - Z)) := by
    rw [show (fun S ↦ kernelOmegaStar1 ψ₁ ψ₃ σ σ'Γ S Z / (S - Z)) =
        fun S ↦ kernelOmega1 ψ₁ σ σ'Γ S Z / (S - Z) +
          (2 * Complex.I) * (kernelOmega2 ψ₁ σ σ'Γ S Z / (S - Z)) -
          2 * (kernelOmega2 ψ₃ σ σ'Γ S Z / (S - Z)) by ext S; rw [kernelOmegaStar1_apply]; ring,
      (circleIntegral_linear_combo (2 * Complex.I) 2 h1_1 h2_1 h2_3).2]
  have hstar2 : (∮ S in C(0, 1), kernelOmegaStar2 ψ₁ ψ₃ σ σ'Γ S Z / (S - Z)) =
      (∮ S in C(0, 1), kernelOmega1 ψ₃ σ σ'Γ S Z / (S - Z)) -
        (2 * Complex.I) * (∮ S in C(0, 1), kernelOmega2 ψ₃ σ σ'Γ S Z / (S - Z)) -
        2 * (∮ S in C(0, 1), kernelOmega2 ψ₁ σ σ'Γ S Z / (S - Z)) := by
    rw [show (fun S ↦ kernelOmegaStar2 ψ₁ ψ₃ σ σ'Γ S Z / (S - Z)) =
        fun S ↦ kernelOmega1 ψ₃ σ σ'Γ S Z / (S - Z) +
          (-2 * Complex.I) * (kernelOmega2 ψ₃ σ σ'Γ S Z / (S - Z)) -
          2 * (kernelOmega2 ψ₁ σ σ'Γ S Z / (S - Z)) by ext S; rw [kernelOmegaStar2_apply]; ring,
      (circleIntegral_linear_combo (-2 * Complex.I) 2 h1_3 h2_3 h2_1).2]; ring
  rw [hI₁, hI₂, hI₃, cauchyCircleIntegral_apply, cauchyCircleIntegral_apply, hstar1, hstar2,
    schwarzIntegral_def, schwarzIntegral_def, schwarzConst_def, schwarzConst_def,
    show (4 * Real.pi * Complex.I)⁻¹ = (2 : ℂ)⁻¹ * (2 * Real.pi * Complex.I)⁻¹ by
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]; ring]
  simp only [smul_eq_mul]
  generalize (2 * Real.pi * Complex.I)⁻¹ = κ
  generalize (∮ S in C(0, 1), kernelOmega1 ψ₁ σ σ'Γ S Z / (S - Z)) = a₁
  generalize (∮ S in C(0, 1), kernelOmega1 ψ₃ σ σ'Γ S Z / (S - Z)) = a₃
  generalize (∮ S in C(0, 1), kernelOmega2 ψ₁ σ σ'Γ S Z / (S - Z)) = b₁
  generalize (∮ S in C(0, 1), kernelOmega2 ψ₃ σ σ'Γ S Z / (S - Z)) = b₃
  generalize (∮ S in C(0, 1), (ψ₁ S : ℂ) / S) = c₁
  generalize (∮ S in C(0, 1), (ψ₃ S : ℂ) / S) = c₃
  generalize (∮ S in C(0, 1), ((ψ₁ S : ℂ) / S) * ((S + Z) / (S - Z))) = d₁
  generalize (∮ S in C(0, 1), ((ψ₃ S : ℂ) / S) * ((S + Z) / (S - Z))) = d₃
  apply ext_dual
  · simp only [dualFst_add, dualFst_sub, dualFst_mul, dualFst_smul, dualFst_e₁, dualFst_e₂]
    ring_nf; simp only [Complex.I_sq]; ring
  · simp only [dualSnd_add, dualSnd_sub, dualSnd_mul, dualSnd_smul, dualSnd_e₁, dualSnd_e₂,
      dualFst_add, dualFst_sub, dualFst_smul, dualFst_e₁, dualFst_e₂]
    ring_nf

/-- First real component `\mathrm{U}_1[\Phi(\widetilde{σ}(Z))]` on `ball 0 1`. -/
theorem comp1_biharmonicCauchyIntegral_eq {φ₁ φ₃ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ} {Z : ℂ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1)) (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hφ₁ : CircleIntegrable (pullbackDensity φ₁ σ) 0 1)
    (hφ₃ : CircleIntegrable (pullbackDensity φ₃ σ) 0 1)
    (hφ₁_σ' : CircleIntegrable (fun S ↦ (pullbackDensity φ₁ σ S : ℂ) * σ'Γ S) 0 1)
    (hφ₃_σ' : CircleIntegrable (fun S ↦ (pullbackDensity φ₃ σ S : ℂ) * σ'Γ S) 0 1)
    (hZ : Z ∈ ball (0 : ℂ) 1) :
    comp1 (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ (conformalLift σ Z)) =
      (cauchyCircleIntegral
          (kernelOmegaStar1 (pullbackDensity φ₁ σ) (pullbackDensity φ₃ σ) σ σ'Γ) Z +
        (1 / 2 : ℂ) * schwarzIntegral (pullbackDensity φ₁ σ) Z).re +
      (schwarzConst (pullbackDensity φ₁ σ)).re := by
  rw [biharmonicCauchyIntegral_eq_e₁_add_e₂ hσ_cont hσ_inj hφ₁ hφ₃ hφ₁_σ' hφ₃_σ' hZ,
    comp1_smul_e₁_add_smul_e₂, Complex.add_re]

/-- Third real component `\mathrm{U}_3[\Phi(\widetilde{σ}(Z))]` on `ball 0 1`. -/
theorem comp3_biharmonicCauchyIntegral_eq {φ₁ φ₃ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ} {Z : ℂ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1)) (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hφ₁ : CircleIntegrable (pullbackDensity φ₁ σ) 0 1)
    (hφ₃ : CircleIntegrable (pullbackDensity φ₃ σ) 0 1)
    (hφ₁_σ' : CircleIntegrable (fun S ↦ (pullbackDensity φ₁ σ S : ℂ) * σ'Γ S) 0 1)
    (hφ₃_σ' : CircleIntegrable (fun S ↦ (pullbackDensity φ₃ σ S : ℂ) * σ'Γ S) 0 1)
    (hZ : Z ∈ ball (0 : ℂ) 1) :
    comp3 (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ (conformalLift σ Z)) =
      (cauchyCircleIntegral
          (kernelOmegaStar2 (pullbackDensity φ₁ σ) (pullbackDensity φ₃ σ) σ σ'Γ) Z +
        (1 / 2 : ℂ) * schwarzIntegral (pullbackDensity φ₃ σ) Z).re +
      (schwarzConst (pullbackDensity φ₃ σ)).re := by
  rw [biharmonicCauchyIntegral_eq_e₁_add_e₂ hσ_cont hσ_inj hφ₁ hφ₃ hφ₁_σ' hφ₃_σ' hZ,
    comp3_smul_e₁_add_smul_e₂, Complex.add_re]

/-- Expansion of `\mathrm{Re}(\mathcal{I}[Ω_*](Z₀))` into real and imaginary parts of the
individual Cauchy integrals when the component quotients are circle integrable. -/
theorem re_cauchyBoundaryPV_kernelOmegaStar1_eq {ψ₁ ψ₃ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ} {Z₀ : ℂ}
    (h1_1 : CircleIntegrable (fun S ↦ kernelOmega1 ψ₁ σ σ'Γ S Z₀ / (S - Z₀)) 0 1)
    (h2_1 : CircleIntegrable (fun S ↦ kernelOmega2 ψ₁ σ σ'Γ S Z₀ / (S - Z₀)) 0 1)
    (h2_3 : CircleIntegrable (fun S ↦ kernelOmega2 ψ₃ σ σ'Γ S Z₀ / (S - Z₀)) 0 1) :
    (cauchyBoundaryPV (kernelOmegaStar1 ψ₁ ψ₃ σ σ'Γ) Z₀).re =
      (cauchyBoundaryPV (kernelOmega1 ψ₁ σ σ'Γ) Z₀).re -
        2 * (cauchyBoundaryPV (kernelOmega2 ψ₁ σ σ'Γ) Z₀).im -
        2 * (cauchyBoundaryPV (kernelOmega2 ψ₃ σ σ'Γ) Z₀).re := by
  obtain ⟨hInt', hlin⟩ := circleIntegral_linear_combo (2 * Complex.I) 2 h1_1 h2_1 h2_3
  have hfun : (fun S ↦ kernelOmegaStar1 ψ₁ ψ₃ σ σ'Γ S Z₀ / (S - Z₀)) = fun S ↦
      kernelOmega1 ψ₁ σ σ'Γ S Z₀ / (S - Z₀) +
        (2 * Complex.I) * (kernelOmega2 ψ₁ σ σ'Γ S Z₀ / (S - Z₀)) -
        2 * (kernelOmega2 ψ₃ σ σ'Γ S Z₀ / (S - Z₀)) := by ext S; rw [kernelOmegaStar1_apply]; ring
  rw [cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable (hfun ▸ hInt'),
    cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable h1_1,
    cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable h2_1,
    cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable h2_3]
  simp only [cauchyCircleIntegral_apply, hfun, hlin, smul_eq_mul, mul_sub, mul_add, Complex.add_re,
    Complex.sub_re]
  simp [Complex.mul_re]; ring

/-- Expansion of `\mathrm{Re}(\mathcal{I}[Ω_{**}](Z₀))` into real and imaginary parts of the
individual Cauchy integrals when the component quotients are circle integrable. -/
theorem re_cauchyBoundaryPV_kernelOmegaStar2_eq {ψ₁ ψ₃ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ} {Z₀ : ℂ}
    (h1_3 : CircleIntegrable (fun S ↦ kernelOmega1 ψ₃ σ σ'Γ S Z₀ / (S - Z₀)) 0 1)
    (h2_3 : CircleIntegrable (fun S ↦ kernelOmega2 ψ₃ σ σ'Γ S Z₀ / (S - Z₀)) 0 1)
    (h2_1 : CircleIntegrable (fun S ↦ kernelOmega2 ψ₁ σ σ'Γ S Z₀ / (S - Z₀)) 0 1) :
    (cauchyBoundaryPV (kernelOmegaStar2 ψ₁ ψ₃ σ σ'Γ) Z₀).re =
      (cauchyBoundaryPV (kernelOmega1 ψ₃ σ σ'Γ) Z₀).re +
        2 * (cauchyBoundaryPV (kernelOmega2 ψ₃ σ σ'Γ) Z₀).im -
        2 * (cauchyBoundaryPV (kernelOmega2 ψ₁ σ σ'Γ) Z₀).re := by
  obtain ⟨hInt', hlin⟩ := circleIntegral_linear_combo (-2 * Complex.I) 2 h1_3 h2_3 h2_1
  have hfun : (fun S ↦ kernelOmegaStar2 ψ₁ ψ₃ σ σ'Γ S Z₀ / (S - Z₀)) = fun S ↦
      kernelOmega1 ψ₃ σ σ'Γ S Z₀ / (S - Z₀) +
        (-2 * Complex.I) * (kernelOmega2 ψ₃ σ σ'Γ S Z₀ / (S - Z₀)) -
        2 * (kernelOmega2 ψ₁ σ σ'Γ S Z₀ / (S - Z₀)) := by ext S; rw [kernelOmegaStar2_apply]; ring
  rw [cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable (hfun ▸ hInt'),
    cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable h1_3,
    cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable h2_3,
    cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable h2_1]
  simp only [cauchyCircleIntegral_apply, hfun, hlin, smul_eq_mul, mul_sub, mul_add, Complex.add_re,
    Complex.sub_re]
  simp [Complex.mul_re]; ring

/-- The corner-weighted function class `\mathcal{K}\{γ_j\}` on `sphere (0 : ℂ) 1 \ cornerSet X`. -/
def IsInClassK {m : ℕ} (X : Fin m → ℂ) (γ : Fin m → ℝ) (ψ : ℂ → ℝ) : Prop :=
  (∀ j, γ j < 1) ∧ ContinuousOn ψ (sphere (0 : ℂ) 1 \ cornerSet X) ∧
    ∃ c ≥ 0, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, |ψ S| ≤ c * ∏ j, ‖S - X j‖ ^ (-(γ j))
theorem isInClassK_def {m : ℕ} (X : Fin m → ℂ) (γ : Fin m → ℝ) (ψ : ℂ → ℝ) :
    IsInClassK X γ ψ ↔ (∀ j, γ j < 1) ∧ ContinuousOn ψ (sphere (0 : ℂ) 1 \ cornerSet X) ∧
      ∃ c ≥ 0, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, |ψ S| ≤ c * ∏ j, ‖S - X j‖ ^ (-(γ j)) :=
  Iff.rfl
@[simp, grind =] theorem isInClassK_iff {m : ℕ} (X : Fin m → ℂ) (γ : Fin m → ℝ) (ψ : ℂ → ℝ) :
    IsInClassK X γ ψ ↔ (∀ j, γ j < 1) ∧ ContinuousOn ψ (sphere (0 : ℂ) 1 \ cornerSet X) ∧
      ∃ c ≥ 0, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, |ψ S| ≤ c * ∏ j, ‖S - X j‖ ^ (-(γ j)) :=
  Iff.rfl

/-- Global boundary corner-product growth condition on `frontier D \ Set.range zCorner`. -/
def SatisfiesCornerProductBound {m : ℕ} (D : Set ℂ) (zCorner : Fin m → ℂ) (α : Fin m → ℝ)
    (f : ℂ → ℝ) : Prop :=
  ContinuousOn f (frontier D \ Set.range zCorner) ∧
    ∃ c ≥ 0, ∀ z ∈ frontier D \ Set.range zCorner, |f z| ≤ c * ∏ j, ‖z - zCorner j‖ ^ (-(α j))
theorem satisfiesCornerProductBound_def {m : ℕ} (D : Set ℂ) (zCorner : Fin m → ℂ) (α : Fin m → ℝ)
    (f : ℂ → ℝ) : SatisfiesCornerProductBound D zCorner α f ↔
      ContinuousOn f (frontier D \ Set.range zCorner) ∧
        ∃ c ≥ 0, ∀ z ∈ frontier D \ Set.range zCorner,
          |f z| ≤ c * ∏ j, ‖z - zCorner j‖ ^ (-(α j)) := Iff.rfl
@[simp, grind =] theorem satisfiesCornerProductBound_iff {m : ℕ} (D : Set ℂ) (zCorner : Fin m → ℂ)
    (α : Fin m → ℝ) (f : ℂ → ℝ) : SatisfiesCornerProductBound D zCorner α f ↔
      ContinuousOn f (frontier D \ Set.range zCorner) ∧
        ∃ c ≥ 0, ∀ z ∈ frontier D \ Set.range zCorner,
          |f z| ≤ c * ∏ j, ‖z - zCorner j‖ ^ (-(α j)) := Iff.rfl

/-- Coupled singular integral equation system on `sphere (0 : ℂ) 1 \ cornerSet X`. -/
def SolvesBiharmonicIntegralSystem {m : ℕ} (X : Fin m → ℂ) (σ σ'Γ : ℂ → ℂ)
    (uTil₁ uTil₃ ψ₁ ψ₃ : ℂ → ℝ) : Prop :=
  ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
    (1 / 2 : ℝ) * ψ₁ Z₀ + (cauchyBoundaryPV (kernelOmega1 ψ₁ σ σ'Γ) Z₀).re -
      2 * (cauchyBoundaryPV (kernelOmega2 ψ₁ σ σ'Γ) Z₀).im -
      2 * (cauchyBoundaryPV (kernelOmega2 ψ₃ σ σ'Γ) Z₀).re + (schwarzConst ψ₁).re = uTil₁ Z₀ ∧
    (1 / 2 : ℝ) * ψ₃ Z₀ + (cauchyBoundaryPV (kernelOmega1 ψ₃ σ σ'Γ) Z₀).re +
      2 * (cauchyBoundaryPV (kernelOmega2 ψ₃ σ σ'Γ) Z₀).im -
      2 * (cauchyBoundaryPV (kernelOmega2 ψ₁ σ σ'Γ) Z₀).re + (schwarzConst ψ₃).re = uTil₃ Z₀
theorem solvesBiharmonicIntegralSystem_def {m : ℕ} (X : Fin m → ℂ) (σ σ'Γ : ℂ → ℂ)
    (uTil₁ uTil₃ ψ₁ ψ₃ : ℂ → ℝ) : SolvesBiharmonicIntegralSystem X σ σ'Γ uTil₁ uTil₃ ψ₁ ψ₃ ↔
      ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        (1 / 2 : ℝ) * ψ₁ Z₀ + (cauchyBoundaryPV (kernelOmega1 ψ₁ σ σ'Γ) Z₀).re -
          2 * (cauchyBoundaryPV (kernelOmega2 ψ₁ σ σ'Γ) Z₀).im -
          2 * (cauchyBoundaryPV (kernelOmega2 ψ₃ σ σ'Γ) Z₀).re + (schwarzConst ψ₁).re = uTil₁ Z₀ ∧
        (1 / 2 : ℝ) * ψ₃ Z₀ + (cauchyBoundaryPV (kernelOmega1 ψ₃ σ σ'Γ) Z₀).re +
          2 * (cauchyBoundaryPV (kernelOmega2 ψ₃ σ σ'Γ) Z₀).im -
          2 * (cauchyBoundaryPV (kernelOmega2 ψ₁ σ σ'Γ) Z₀).re + (schwarzConst ψ₃).re = uTil₃ Z₀ :=
  Iff.rfl
@[simp, grind =] theorem solvesBiharmonicIntegralSystem_iff {m : ℕ} (X : Fin m → ℂ)
    (σ σ'Γ : ℂ → ℂ) (uTil₁ uTil₃ ψ₁ ψ₃ : ℂ → ℝ) :
    SolvesBiharmonicIntegralSystem X σ σ'Γ uTil₁ uTil₃ ψ₁ ψ₃ ↔
      ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        (1 / 2 : ℝ) * ψ₁ Z₀ + (cauchyBoundaryPV (kernelOmega1 ψ₁ σ σ'Γ) Z₀).re -
          2 * (cauchyBoundaryPV (kernelOmega2 ψ₁ σ σ'Γ) Z₀).im -
          2 * (cauchyBoundaryPV (kernelOmega2 ψ₃ σ σ'Γ) Z₀).re + (schwarzConst ψ₁).re = uTil₁ Z₀ ∧
        (1 / 2 : ℝ) * ψ₃ Z₀ + (cauchyBoundaryPV (kernelOmega1 ψ₃ σ σ'Γ) Z₀).re +
          2 * (cauchyBoundaryPV (kernelOmega2 ψ₃ σ σ'Γ) Z₀).im -
          2 * (cauchyBoundaryPV (kernelOmega2 ψ₁ σ σ'Γ) Z₀).re + (schwarzConst ψ₃).re = uTil₃ Z₀ :=
  Iff.rfl

/-- Reformulation of `SolvesBiharmonicIntegralSystem` via `cauchyCircleIntegral` when circle
integrable at every `Z₀ ∈ sphere 0 1 \ cornerSet X`. -/
theorem solvesBiharmonicIntegralSystem_iff_cauchyCircleIntegral {m : ℕ} {X : Fin m → ℂ}
    {σ σ'Γ : ℂ → ℂ} {uTil₁ uTil₃ ψ₁ ψ₃ : ℂ → ℝ}
    (h1_1 : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      CircleIntegrable (fun S ↦ kernelOmega1 ψ₁ σ σ'Γ S Z₀ / (S - Z₀)) 0 1)
    (h1_3 : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      CircleIntegrable (fun S ↦ kernelOmega1 ψ₃ σ σ'Γ S Z₀ / (S - Z₀)) 0 1)
    (h2_1 : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      CircleIntegrable (fun S ↦ kernelOmega2 ψ₁ σ σ'Γ S Z₀ / (S - Z₀)) 0 1)
    (h2_3 : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      CircleIntegrable (fun S ↦ kernelOmega2 ψ₃ σ σ'Γ S Z₀ / (S - Z₀)) 0 1) :
    SolvesBiharmonicIntegralSystem X σ σ'Γ uTil₁ uTil₃ ψ₁ ψ₃ ↔
      ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        (1 / 2 : ℝ) * ψ₁ Z₀ + (cauchyCircleIntegral (kernelOmega1 ψ₁ σ σ'Γ) Z₀).re -
          2 * (cauchyCircleIntegral (kernelOmega2 ψ₁ σ σ'Γ) Z₀).im -
          2 * (cauchyCircleIntegral (kernelOmega2 ψ₃ σ σ'Γ) Z₀).re +
          (schwarzConst ψ₁).re = uTil₁ Z₀ ∧
        (1 / 2 : ℝ) * ψ₃ Z₀ + (cauchyCircleIntegral (kernelOmega1 ψ₃ σ σ'Γ) Z₀).re +
          2 * (cauchyCircleIntegral (kernelOmega2 ψ₃ σ σ'Γ) Z₀).im -
          2 * (cauchyCircleIntegral (kernelOmega2 ψ₁ σ σ'Γ) Z₀).re +
          (schwarzConst ψ₃).re = uTil₃ Z₀ := by
  rw [solvesBiharmonicIntegralSystem_iff]; refine forall₂_congr fun Z₀ hZ₀ ↦ ?_
  rw [cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable (h1_1 Z₀ hZ₀),
    cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable (h1_3 Z₀ hZ₀),
    cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable (h2_1 Z₀ hZ₀),
    cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable (h2_3 Z₀ hZ₀)]

/-- Reformulation of `SolvesBiharmonicIntegralSystem` via `kernelOmegaStar1` and
`kernelOmegaStar2` when the component Cauchy kernels are circle integrable. -/
theorem solvesBiharmonicIntegralSystem_iff_kernelOmegaStar {m : ℕ} {X : Fin m → ℂ}
    {σ σ'Γ : ℂ → ℂ} {uTil₁ uTil₃ ψ₁ ψ₃ : ℂ → ℝ}
    (h1_1 : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      CircleIntegrable (fun S ↦ kernelOmega1 ψ₁ σ σ'Γ S Z₀ / (S - Z₀)) 0 1)
    (h1_3 : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      CircleIntegrable (fun S ↦ kernelOmega1 ψ₃ σ σ'Γ S Z₀ / (S - Z₀)) 0 1)
    (h2_1 : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      CircleIntegrable (fun S ↦ kernelOmega2 ψ₁ σ σ'Γ S Z₀ / (S - Z₀)) 0 1)
    (h2_3 : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      CircleIntegrable (fun S ↦ kernelOmega2 ψ₃ σ σ'Γ S Z₀ / (S - Z₀)) 0 1) :
    SolvesBiharmonicIntegralSystem X σ σ'Γ uTil₁ uTil₃ ψ₁ ψ₃ ↔
      ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        (1 / 2 : ℝ) * ψ₁ Z₀ + (cauchyBoundaryPV (kernelOmegaStar1 ψ₁ ψ₃ σ σ'Γ) Z₀).re +
          (schwarzConst ψ₁).re = uTil₁ Z₀ ∧
        (1 / 2 : ℝ) * ψ₃ Z₀ + (cauchyBoundaryPV (kernelOmegaStar2 ψ₁ ψ₃ σ σ'Γ) Z₀).re +
          (schwarzConst ψ₃).re = uTil₃ Z₀ := by
  rw [solvesBiharmonicIntegralSystem_iff]; refine forall₂_congr fun Z₀ hZ₀ ↦ ?_
  rw [re_cauchyBoundaryPV_kernelOmegaStar1_eq (h1_1 Z₀ hZ₀) (h2_1 Z₀ hZ₀) (h2_3 Z₀ hZ₀),
    re_cauchyBoundaryPV_kernelOmegaStar2_eq (h1_3 Z₀ hZ₀) (h2_3 Z₀ hZ₀) (h2_1 Z₀ hZ₀)]
  constructor <;> rintro ⟨h1, h3⟩ <;> exact ⟨by linarith, by linarith⟩

end IntegralDecompositionAndSystem

end Papers.arxiv_2504_17351

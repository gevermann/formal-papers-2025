module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Martinez-del-Rio, Robert S. MacKay,
   "Numerical tests of formulae for volume enclosed by flux surfaces of integrable magnetic
   fields", arXiv:2510.01957 (v1), https://arxiv.org/abs/2510.01957, DOI:
   https://doi.org/10.3390/math13233772. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2510_01957.CartanMagnetic
public import Papers.arxiv_2510_01957.Defs
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.Pi

/-!
# Integrable Magnetic Fields: Return-Time Cylinder Volume, Theorem 4, and Appendix Reduction

Formalization of the general return-time cylinder volume formula (Section 2, Eq. (1)), the
general integrable magnetic field volume formula `dV = T̄ dΦ` with loop magnetic flux
`Φ(Ψ) = ∮_{γ(Ψ)} A^♭` (Section 2.4, Theorem 4), Weyl equidistribution on the unit circle for
Poincaré return-map averaging, the Appendix level-set formula `dV/dΨ = ∫_{∂D(Ψ)} T λ` (Appendix,
Eq. (23)), and Euclidean non-vacuity witnesses for David Martinez-del-Rio and Robert S. MacKay,
*Numerical tests of formulae for volume enclosed by flux surfaces of integrable magnetic fields*
(`arXiv:2510.01957v1`).

## Main declarations

- `Papers.arxiv_2510_01957.tubeMap`, `tubeMap_pullback_volumeForm_eq`,
  `returnTimeCylinderVolume_eq_eq1`: flow-tube volume reduction `V = ∫_D T β` (Eq. (1)).
- `Papers.arxiv_2510_01957.loopMagneticFlux`, `loopMagneticFlux_add_mextDeriv_eq`,
  `hasDerivAt_loopMagneticFlux`, `flowTubeShellVolume`, `fluxWeightedReturnTimeAvg`,
  `hasDerivAt_flowTubeShellVolume`, `hasDerivAt_enclosedVolume_thm4`: loop magnetic flux,
  exact-gauge invariance, ribbon Stokes derivative, 3D flow-tube shell volume, and Theorem 4.
- `Papers.arxiv_2510_01957.crossingReturnTimeAvg`,
  `tendsto_birkhoffAverage_irrational_rotation`, `tendsto_crossingReturnTimeAvg_eq_fluxWeighted`,
  `tendsto_crossingReturnTimeAvg_fluxDeriv`: Weyl equidistribution and Poincaré return-map
  convergence to Theorem 4's flux-weighted average return time.
- `Papers.arxiv_2510_01957.mextDeriv_levelSet_tangent_eq_zero`,
  `mextDeriv_levelSet_transverse_eq_one`, `hasDerivAt_fluxShellVolume_eq23`: Appendix Eq. (23).
- `Papers.arxiv_2510_01957.nonvacuity_integrableVolume_example`,
  `nonvacuity_theorem4_poincare_example`: Euclidean witnesses for Eq. (1), Appendix Eq. (23),
  Theorem 4, and Poincaré return-map convergence.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_01957

open Bundle Filter Manifold MeasureTheory Module TauCeti VectorField intervalIntegral
open scoped ContDiff Manifold Topology

section PartialDerivs
variable {E₁ H₁ M₁ E₂ H₂ M₂ E H M : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

private theorem mfderiv_prod_fst {f : M₁ × M₂ → M}
    (hf : ContMDiff (I₁.prod I₂) I ∞ f) (x : M₁) (y : M₂) (v : TangentSpace I₁ x) :
    mfderiv (I₁.prod I₂) I f (x, y) (v, 0) =
      mfderiv I₁ I (fun x' ↦ f (x', y)) x v := by
  have h1 : mfderiv I₁ (I₁.prod I₂) (fun x' : M₁ ↦ (x', y)) x v = (v, 0) :=
    DFunLike.congr_fun ((hasMFDerivAt_id (I := I₁) x).prodMk
      (hasMFDerivAt_const (I := I₁) (I' := I₂) y x)).mfderiv v
  have hin : ContMDiff I₁ (I₁.prod I₂) ∞ (fun x' : M₁ ↦ (x', y)) :=
    contMDiff_id.prodMk contMDiff_const
  have hcomp := DFunLike.congr_fun (mfderiv_comp (I := I₁) (I' := I₁.prod I₂) (I'' := I) x
    (hf.mdifferentiable (by simp) _) (hin.mdifferentiable (by simp) x)) v
  rw [ContinuousLinearMap.comp_apply, h1] at hcomp; exact hcomp.symm

private theorem mfderiv_prod_snd {f : M₁ × M₂ → M}
    (hf : ContMDiff (I₁.prod I₂) I ∞ f) (x : M₁) (y : M₂) (w : TangentSpace I₂ y) :
    mfderiv (I₁.prod I₂) I f (x, y) (0, w) =
      mfderiv I₂ I (fun y' ↦ f (x, y')) y w := by
  have h2 : mfderiv I₂ (I₁.prod I₂) (fun y' : M₂ ↦ (x, y')) y w = (0, w) :=
    DFunLike.congr_fun ((hasMFDerivAt_const (I := I₂) (I' := I₁) x y).prodMk
      (hasMFDerivAt_id (I := I₂) y)).mfderiv w
  have hin : ContMDiff I₂ (I₁.prod I₂) ∞ (fun y' : M₂ ↦ (x, y')) :=
    contMDiff_const.prodMk contMDiff_id
  have hcomp := DFunLike.congr_fun (mfderiv_comp (I := I₂) (I' := I₁.prod I₂) (I'' := I) y
    (hf.mdifferentiable (by simp) _) (hin.mdifferentiable (by simp) y)) w
  rw [ContinuousLinearMap.comp_apply, h2] at hcomp; exact hcomp.symm

private theorem mfderiv_prod_space_fst {f : E₁ × E₂ → M}
    (hf : ContMDiff 𝓘(ℝ, E₁ × E₂) I ∞ f) (x : E₁) (y : E₂) (v : E₁) :
    mfderiv 𝓘(ℝ, E₁ × E₂) I f (x, y) (v, 0) =
      mfderiv 𝓘(ℝ, E₁) I (fun x' ↦ f (x', y)) x v := by
  have hfd : HasFDerivAt (fun x' : E₁ ↦ (x', y))
      ((ContinuousLinearMap.id ℝ E₁).prod (0 : E₁ →L[ℝ] E₂)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have h1 : mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₁ × E₂) (fun x' : E₁ ↦ (x', y)) x v = (v, 0) :=
    DFunLike.congr_fun hfd.hasMFDerivAt.mfderiv v
  have hin : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₁ × E₂) ∞ (fun x' : E₁ ↦ (x', y)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hcomp := DFunLike.congr_fun (mfderiv_comp (I := 𝓘(ℝ, E₁)) (I' := 𝓘(ℝ, E₁ × E₂))
    (I'' := I) x (hf.mdifferentiable (by simp) _) (hin.mdifferentiable (by simp) x)) v
  exact (congrArg (mfderiv 𝓘(ℝ, E₁ × E₂) I f (x, y)) h1.symm).trans hcomp.symm

private theorem mfderiv_prod_space_snd {f : E₁ × E₂ → M}
    (hf : ContMDiff 𝓘(ℝ, E₁ × E₂) I ∞ f) (x : E₁) (y : E₂) (w : E₂) :
    mfderiv 𝓘(ℝ, E₁ × E₂) I f (x, y) (0, w) =
      mfderiv 𝓘(ℝ, E₂) I (fun y' ↦ f (x, y')) y w := by
  have hfd : HasFDerivAt (fun y' : E₂ ↦ (x, y'))
      ((0 : E₂ →L[ℝ] E₁).prod (ContinuousLinearMap.id ℝ E₂)) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have h2 : mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₁ × E₂) (fun y' : E₂ ↦ (x, y')) y w = (0, w) :=
    DFunLike.congr_fun hfd.hasMFDerivAt.mfderiv w
  have hin : ContMDiff 𝓘(ℝ, E₂) 𝓘(ℝ, E₁ × E₂) ∞ (fun y' : E₂ ↦ (x, y')) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have hcomp := DFunLike.congr_fun (mfderiv_comp (I := 𝓘(ℝ, E₂)) (I' := 𝓘(ℝ, E₁ × E₂))
    (I'' := I) y (hf.mdifferentiable (by simp) _) (hin.mdifferentiable (by simp) y)) w
  exact (congrArg (mfderiv 𝓘(ℝ, E₁ × E₂) I f (x, y)) h2.symm).trans hcomp.symm

end PartialDerivs

/-! ### Section 2, Equation (1): Return-Time Cylinder Volume Reduction -/

section ReturnTimeCylinder

/-- Flow-tube parameterization `(t, y) ↦ Φ_t(σ(y))` generated by a flow `Φ` from a transverse
parameterization `σ : (Fin 2 → ℝ) → M`. -/
def tubeMap {M : Type*} (Φ : ℝ → M → M) (σ : (Fin 2 → ℝ) → M) (p : ℝ × (Fin 2 → ℝ)) : M :=
  Φ p.1 (σ p.2)

/-- Definitional equation for `tubeMap`. -/
theorem tubeMap_def {M : Type*} (Φ : ℝ → M → M) (σ : (Fin 2 → ℝ) → M) (p : ℝ × (Fin 2 → ℝ)) :
    tubeMap Φ σ p = Φ p.1 (σ p.2) := by rfl

/-- Pointwise evaluation of `tubeMap`. -/
@[simp, grind =] theorem tubeMap_apply {M : Type*} (Φ : ℝ → M → M) (σ : (Fin 2 → ℝ) → M)
    (t : ℝ) (y : Fin 2 → ℝ) : tubeMap Φ σ (t, y) = Φ t (σ y) := by rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smoothness of the flow-tube map `(t, y) ↦ Φ_t(σ(y))`. -/
theorem contMDiff_tubeMap {Ω : SmoothForm I M ℝ 3}
    {B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {Φ : ℝ → M → M}
    (hΦ : IsVolumePreservingFlow Ω B Φ) {σ : (Fin 2 → ℝ) → M}
    (hσ : ContMDiff (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) I ∞ σ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))) I ∞ (tubeMap Φ σ) :=
  hΦ.contMDiff.comp (contMDiff_fst.prodMk (hσ.comp contMDiff_snd))

private theorem mfderiv_flow_field {Ω : SmoothForm I M ℝ 3}
    {B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {Φ : ℝ → M → M}
    (hΦ : IsVolumePreservingFlow Ω B Φ) (t : ℝ) (z : M) :
    mfderiv I I (Φ t) z (B z) = B (Φ t z) := by
  have hΦt : ContMDiff I I ∞ (Φ t) := hΦ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hΦz : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun s ↦ Φ s z) :=
    hΦ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hL : mfderiv 𝓘(ℝ, ℝ) I ((Φ t) ∘ fun s ↦ Φ s z) 0 1 = mfderiv I I (Φ t) z (B z) := by
    have hcomp := DFunLike.congr_fun
      (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := I) (0 : ℝ)
        (hΦt.mdifferentiable (by simp) (Φ 0 z)) (hΦz.mdifferentiable (by simp) 0)) 1
    rw [ContinuousLinearMap.comp_apply, hΦ.deriv_time 0 z, hΦ.map_zero z] at hcomp; exact hcomp
  have hfun : ((Φ t) ∘ fun s ↦ Φ s z) = (fun r ↦ Φ r z) ∘ (fun s : ℝ ↦ s + t) := by
    ext s; simp only [Function.comp_apply, ← hΦ.map_add, add_comm]
  have hadd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ ↦ s + t) :=
    (contDiff_id.add contDiff_const).contMDiff
  have hR : mfderiv 𝓘(ℝ, ℝ) I ((fun r ↦ Φ r z) ∘ fun s : ℝ ↦ s + t) 0 1 = B (Φ t z) := by
    have hcomp := DFunLike.congr_fun
      (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I) (0 : ℝ)
        (hΦz.mdifferentiable (by simp) (0 + t)) (hadd.mdifferentiable (by simp) 0)) 1
    have hshift : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ s + t) 0 1 = (1 : ℝ) :=
      DFunLike.congr_fun ((hasFDerivAt_id (0 : ℝ)).add_const t).hasMFDerivAt.mfderiv 1
    simp only [ContinuousLinearMap.comp_apply, hshift] at hcomp
    exact (hcomp.trans (hΦ.deriv_time (0 + t) z)).trans
      (congrArg (fun r : ℝ ↦ (B (Φ r z) : E)) (zero_add t))
  exact hL.symm.trans (by rw [hfun]; exact hR)

/-- Flow invariance of the pulled-back volume density along trajectories: for a volume-preserving
flow `Φ` of `B`, `(tubeMap Φ σ)^* Ω (∂_t, ∂_{y₁}, ∂_{y₂}) = (σ^* β)(∂_{y₁}, ∂_{y₂})` is
independent of `t`. -/
theorem tubeMap_pullback_volumeForm_eq {Ω : SmoothForm I M ℝ 3}
    {B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {Φ : ℝ → M → M}
    (hΦ : IsVolumePreservingFlow Ω B Φ) {σ : (Fin 2 → ℝ) → M}
    (hσ : ContMDiff (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) I ∞ σ)
    (t : ℝ) (y : Fin 2 → ℝ) :
    (SmoothForm.mpullback (tubeMap Φ σ) (contMDiff_tubeMap hΦ hσ) Ω).1 (t, y)
        ![(1, 0), (0, Pi.single 0 1), (0, Pi.single 1 1)] =
      (SmoothForm.mpullback σ hσ (fluxForm Ω B)).1 y ![Pi.single 0 1, Pi.single 1 1] := by
  let I2 := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  have hΦt : ContMDiff I I ∞ (Φ t) := hΦ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have ht_eq : mfderiv (𝓘(ℝ, ℝ).prod I2) I (tubeMap Φ σ) (t, y) (1, 0) =
      mfderiv I I (Φ t) (σ y) (B (σ y)) :=
    (mfderiv_prod_fst (contMDiff_tubeMap hΦ hσ) t y 1).trans
      ((hΦ.deriv_time t (σ y)).trans (mfderiv_flow_field hΦ t (σ y)).symm)
  have hy_eq (w : Fin 2 → ℝ) : mfderiv (𝓘(ℝ, ℝ).prod I2) I (tubeMap Φ σ) (t, y) (0, w) =
      mfderiv I I (Φ t) (σ y) (mfderiv I2 I σ y w) := by
    rw [mfderiv_prod_snd (contMDiff_tubeMap hΦ hσ) t y w]
    exact DFunLike.congr_fun (mfderiv_comp (I := I2) (I' := I) (I'' := I) y
      (hΦt.mdifferentiable (by simp) _) (hσ.mdifferentiable (by simp) y)) w
  have hvec : (fun i : Fin 3 ↦ mfderiv (𝓘(ℝ, ℝ).prod I2) I (tubeMap Φ σ) (t, y)
      (![(1, 0), (0, Pi.single 0 1), (0, Pi.single 1 1)] i)) =
      fun i : Fin 3 ↦ mfderiv I I (Φ t) (σ y)
        (![B (σ y), mfderiv I2 I σ y (Pi.single 0 1), mfderiv I2 I σ y (Pi.single 1 1)] i) := by
    ext i; fin_cases i
    · exact ht_eq
    · exact hy_eq (Pi.single 0 1)
    · exact hy_eq (Pi.single 1 1)
  rw [SmoothForm.mpullback_apply]
  refine (congrArg (Ω.1 (Φ t (σ y))) hvec).trans ?_
  rw [← SmoothForm.mpullback_apply (Φ t) hΦt Ω (σ y), hΦ.preserves_volumeForm t,
    SmoothForm.mpullback_apply, fluxForm_apply]
  congr 1; ext i; fin_cases i <;> rfl

/-- **Equation (1)**: for a volume-preserving flow `Φ` of `B` and a smooth transverse
parameterization `σ`, the volume integral over the return-time cylinder `{(t, y) : y ∈ D, 0 ≤ t ≤
T(y)}` reduces to the two-dimensional flux integral `∫ y in D, T(y) * (σ^* β)(∂_{y₁}, ∂_{y₂})`. -/
theorem returnTimeCylinderVolume_eq_eq1 {Ω : SmoothForm I M ℝ 3}
    {B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {Φ : ℝ → M → M}
    (hΦ : IsVolumePreservingFlow Ω B Φ) {σ : (Fin 2 → ℝ) → M}
    (hσ : ContMDiff (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) I ∞ σ)
    {D : Set (Fin 2 → ℝ)} (hD : MeasurableSet D) (T : (Fin 2 → ℝ) → ℝ) :
    (∫ y in D, ∫ t in (0 : ℝ)..(T y),
        (SmoothForm.mpullback (tubeMap Φ σ) (contMDiff_tubeMap hΦ hσ) Ω).1 (t, y)
          ![(1, 0), (0, Pi.single 0 1), (0, Pi.single 1 1)]) =
      ∫ y in D, T y * (SmoothForm.mpullback σ hσ (fluxForm Ω B)).1 y
        ![Pi.single 0 1, Pi.single 1 1] := by
  refine setIntegral_congr_fun (g := fun y ↦ T y *
      (SmoothForm.mpullback σ hσ (fluxForm Ω B)).1 y ![Pi.single 0 1, Pi.single 1 1])
    hD fun y _ ↦ ?_
  simp_rw [tubeMap_pullback_volumeForm_eq hΦ hσ]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

end ReturnTimeCylinder

/-! ### Section 2.4, Theorem 4: Loop Magnetic Flux and Enclosed Volume Derivative -/

section TheoremFour

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Magnetic loop flux `Φ(Ψ) = ∮_{γ(·, Ψ)} A^♭` defined as the path integral of the vector-potential
1-form `A^♭` along `s ↦ γ s Ψ` over `[0, L]`. -/
noncomputable def loopMagneticFlux [IsManifold I 1 M] (Aflat : SmoothForm I M ℝ 1)
    (γ : ℝ → ℝ → M) (L Ψ : ℝ) : ℝ :=
  TauCeti.pathIntegral (Aflat : RoughForm I M ℝ 1) (fun s ↦ γ s Ψ) 0 L

/-- Definitional equation for `loopMagneticFlux`. -/
theorem loopMagneticFlux_def [IsManifold I 1 M] (Aflat : SmoothForm I M ℝ 1)
    (γ : ℝ → ℝ → M) (L Ψ : ℝ) :
    loopMagneticFlux Aflat γ L Ψ =
      TauCeti.pathIntegral (Aflat : RoughForm I M ℝ 1) (fun s ↦ γ s Ψ) 0 L := by rfl

/-- Explicit interval-integral representation of `loopMagneticFlux` in terms of the tangent
velocity `∂_s γ(s, Ψ)`. -/
theorem loopMagneticFlux_eq_integral_pair [IsManifold I 1 M] (Aflat : SmoothForm I M ℝ 1)
    (γ : ℝ → ℝ → M) (L Ψ : ℝ) :
    loopMagneticFlux Aflat γ L Ψ =
      ∫ s in (0 : ℝ)..L, Aflat.1 (γ s Ψ) ![mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ) s 1] := by
  rw [loopMagneticFlux_def, TauCeti.pathIntegral_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [Manifold.curveVelocity_apply]; congr 1; ext i; fin_cases i; rfl

/-- Gauge invariance of `loopMagneticFlux`: adding an exact 1-form `dg` leaves the loop integral
unchanged around any closed curve `γ(L, Ψ) = γ(0, Ψ)`. -/
theorem loopMagneticFlux_add_mextDeriv_eq [IsManifold I ∞ M] (Aflat : SmoothForm I M ℝ 1)
    (g : C^∞⟮I, M; ℝ⟯) {γ : ℝ → ℝ → M} {L Ψ : ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun s ↦ γ s Ψ)) (hclosed : γ L Ψ = γ 0 Ψ) :
    loopMagneticFlux (Aflat + mextDerivₗ I 0 (SmoothForm.ofFunction g)) γ L Ψ =
      loopMagneticFlux Aflat γ L Ψ := by
  rw [loopMagneticFlux_def, loopMagneticFlux_def]
  have hcoe : ((Aflat + mextDerivₗ I 0 (SmoothForm.ofFunction g) :
      SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) =
      (Aflat : RoughForm I M ℝ 1) + mextDeriv (RoughForm.ofFunction I (g : M → ℝ)) := by
    rw [SmoothForm.add_toRoughForm]; congr 1; ext x v; rw [mextDerivₗ_apply,
      SmoothForm.coe_ofFunction]
  have hdg : IsSmoothForm I 0 (mextDeriv (RoughForm.ofFunction I (g : M → ℝ))) := by
    have hsm := (mextDerivₗ I 0 (SmoothForm.ofFunction g)).isSmoothForm.of_le (m := 0) (by simp)
    have heq : ((mextDerivₗ I 0 (SmoothForm.ofFunction g) : SmoothForm I M ℝ 1) :
        RoughForm I M ℝ 1) = mextDeriv (RoughForm.ofFunction I (g : M → ℝ)) := by
      ext x v; rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction]
    rwa [heq] at hsm
  rw [hcoe,
    TauCeti.pathIntegral_add
      ((Aflat.isSmoothForm.of_le (by simp)).intervalIntegrable_apply_curveVelocity hγ 0 L)
      (hdg.intervalIntegrable_apply_curveVelocity hγ 0 L),
    TauCeti.pathIntegral_mextDeriv_ofFunction (g.contMDiff.of_le (by simp)) hγ 0 L, hclosed,
    sub_self, add_zero]

private theorem hasDerivAt_loopMagneticFlux_pullback [IsManifold I ∞ M] {Ω : SmoothForm I M ℝ 3}
    {B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {Aflat : SmoothForm I M ℝ 1}
    (hβ : fluxForm Ω B = mextDerivₗ I 1 Aflat) {γ : ℝ → ℝ → M}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ ↦ γ p.1 p.2))
    {L : ℝ} (hclosed : ∀ Ψ : ℝ, γ L Ψ = γ 0 Ψ) (Ψ₁ : ℝ) :
    HasDerivAt (fun Ψ ↦ loopMagneticFlux Aflat γ L Ψ)
      (∫ s in (0 : ℝ)..L, TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ ↦ γ p.2 p.1)
        (fluxForm Ω B).1 (Ψ₁, s) ![(1, 0), (0, 1)]) Ψ₁ := by
  let u : ℝ × ℝ → M := fun p ↦ γ p.2 p.1
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u :=
    hγ.comp (contDiff_snd.contMDiff.prodMk contDiff_fst.contMDiff)
  let F : ℝ → ℝ := fun Ψ' ↦ ∫ s in (0 : ℝ)..L,
    TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I u (fluxForm Ω B).1 (Ψ', s) ![(1, 0), (0, 1)]
  have hF_cont : Continuous F :=
    TauCeti.continuous_integral_mpullback ((fluxForm Ω B).isSmoothForm.of_le (by simp))
      (hu.of_le (by simp)) 0 L
  have hstokes (Ψ : ℝ) : loopMagneticFlux Aflat γ L Ψ = loopMagneticFlux Aflat γ L 0 +
      ∫ Ψ' in (0 : ℝ)..Ψ, F Ψ' := by
    have hrect := TauCeti.rectangleIntegral_mextDeriv (α := (Aflat : RoughForm I M ℝ 1))
      (Aflat.isSmoothForm.of_le (by simp)) (hu.of_le (by simp)) (0, 0) (Ψ, L)
    have hd : mextDeriv (Aflat : RoughForm I M ℝ 1) = (fluxForm Ω B : RoughForm I M ℝ 2) := by
      rw [hβ, mextDerivₗ_apply]
    rw [hd, TauCeti.rectangleIntegral_def, show (fun Ψ' : ℝ ↦ u (Ψ', L)) = fun Ψ' ↦ u (Ψ', 0) from
      funext hclosed, sub_self, sub_zero] at hrect
    change ∫ Ψ' in (0 : ℝ)..Ψ, F Ψ' = loopMagneticFlux Aflat γ L Ψ - loopMagneticFlux Aflat γ L 0
      at hrect
    linarith
  have hftc := (hasDerivAt_const Ψ₁ (loopMagneticFlux Aflat γ L 0)).add
    (intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 Ψ₁)
      (hF_cont.stronglyMeasurableAtFilter volume (𝓝 Ψ₁)) hF_cont.continuousAt)
  rw [zero_add] at hftc
  exact hftc.congr_of_eventuallyEq (Filter.Eventually.of_forall hstokes)

/-- **Ribbon Stokes derivative for loop magnetic flux**: if `β = dA^♭` and `(s, Ψ) ↦ γ s Ψ` is a
smooth family of closed curves (`γ(L, Ψ) = γ(0, Ψ)`), then `Φ(Ψ) = ∮_{γ(·, Ψ)} A^♭` has
derivative `∫_0^L β(∂_Ψ γ, ∂_s γ) ds`. -/
theorem hasDerivAt_loopMagneticFlux [IsManifold I ∞ M] {Ω : SmoothForm I M ℝ 3}
    {B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {Aflat : SmoothForm I M ℝ 1}
    (hβ : fluxForm Ω B = mextDerivₗ I 1 Aflat) {γ : ℝ → ℝ → M}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ ↦ γ p.1 p.2))
    {L : ℝ} (hclosed : ∀ Ψ : ℝ, γ L Ψ = γ 0 Ψ) (Ψ₁ : ℝ) :
    HasDerivAt (fun Ψ ↦ loopMagneticFlux Aflat γ L Ψ)
      (∫ s in (0 : ℝ)..L, (fluxForm Ω B).1 (γ s Ψ₁)
        ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ s Ψ') Ψ₁ 1,
          mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ₁) s 1]) Ψ₁ := by
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ ↦ γ p.2 p.1) :=
    hγ.comp (contDiff_snd.contMDiff.prodMk contDiff_fst.contMDiff)
  convert hasDerivAt_loopMagneticFlux_pullback hβ hγ hclosed Ψ₁ using 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [TauCeti.mpullback_apply]; congr 1; ext i; fin_cases i
  · exact (mfderiv_prod_space_fst hu Ψ₁ s 1).symm
  · exact (mfderiv_prod_space_snd hu Ψ₁ s 1).symm

/-- Skew-symmetric variant of `hasDerivAt_loopMagneticFlux` ordered along `(∂_s γ, ∂_Ψ γ)`. -/
theorem hasDerivAt_loopMagneticFlux_neg_frame [IsManifold I ∞ M] {Ω : SmoothForm I M ℝ 3}
    {B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {Aflat : SmoothForm I M ℝ 1}
    (hβ : fluxForm Ω B = mextDerivₗ I 1 Aflat) {γ : ℝ → ℝ → M}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ ↦ γ p.1 p.2))
    {L : ℝ} (hclosed : ∀ Ψ : ℝ, γ L Ψ = γ 0 Ψ) (Ψ₁ : ℝ) :
    HasDerivAt (fun Ψ ↦ loopMagneticFlux Aflat γ L Ψ)
      (-∫ s in (0 : ℝ)..L, (fluxForm Ω B).1 (γ s Ψ₁)
        ![mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ₁) s 1,
          mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ s Ψ') Ψ₁ 1]) Ψ₁ := by
  convert hasDerivAt_loopMagneticFlux hβ hγ hclosed Ψ₁ using 1
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hswap := ((fluxForm Ω B).1 (γ s Ψ₁)).toAlternatingMap.map_swap
    (v := ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ s Ψ') Ψ₁ 1,
      mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ₁) s 1]) (i := 0) (j := 1) (by decide)
  have hv : (![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ s Ψ') Ψ₁ 1,
      mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ₁) s 1] ∘ Equiv.swap (0 : Fin 2) 1) =
      ![mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ₁) s 1,
        mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ s Ψ') Ψ₁ 1] := by ext i; fin_cases i <;> rfl
  rw [hv] at hswap
  change -((fluxForm Ω B).1 (γ s Ψ₁)).toAlternatingMap _ =
    ((fluxForm Ω B).1 (γ s Ψ₁)).toAlternatingMap _
  linarith

/-- Smoothness of the 2-parameter surface parameterization `(Ψ, s) ↦ γ(s, Ψ)` on `Fin 2 → ℝ`. -/
theorem contMDiff_curveSurface {γ : ℝ → ℝ → M}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ ↦ γ p.1 p.2)) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) I ∞
      (fun y : Fin 2 → ℝ ↦ γ (y 1) (y 0)) :=
  hγ.comp (ContMDiff.prodMk
    (contMDiff_apply (i := (1 : Fin 2)))
    (contMDiff_apply (i := (0 : Fin 2))))

private theorem pullback_curveSurface_fluxForm_apply [IsManifold I ∞ M]
    (Ω : SmoothForm I M ℝ 3) (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {γ : ℝ → ℝ → M} (hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ ↦ γ p.1 p.2))
    (Ψ' s : ℝ) :
    (SmoothForm.mpullback (fun y : Fin 2 → ℝ ↦ γ (y 1) (y 0)) (contMDiff_curveSurface hγ)
      (fluxForm Ω B)).1 ![Ψ', s] ![Pi.single 0 1, Pi.single 1 1] =
      (fluxForm Ω B).1 (γ s Ψ')
        ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ'' ↦ γ s Ψ'') Ψ' 1,
          mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ') s 1] := by
  let I2 := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  let σ : (Fin 2 → ℝ) → M := fun y ↦ γ (y 1) (y 0)
  let hσ : ContMDiff I2 I ∞ σ := contMDiff_curveSurface hγ
  have hu0 : mfderiv I2 I σ ![Ψ', s] (Pi.single 0 1) =
      mfderiv 𝓘(ℝ, ℝ) I (fun Ψ'' ↦ γ s Ψ'') Ψ' 1 := by
    let g₀ : ℝ → (Fin 2 → ℝ) := fun Ψ'' ↦ ![Ψ'', s]
    have hg₀ : HasMFDerivAt 𝓘(ℝ, ℝ) I2 g₀ Ψ'
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          Fin.cases (ContinuousLinearMap.id ℝ ℝ) (fun _ ↦ 0) i) := by
      refine TauCeti.hasMFDerivAt_pi (I := fun _ : Fin 2 ↦ 𝓘(ℝ)) fun i ↦ ?_
      fin_cases i
      · exact hasMFDerivAt_id Ψ'
      · exact hasMFDerivAt_const s Ψ'
    have hcomp := DFunLike.congr_fun (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I2) (I'' := I) Ψ'
      (hσ.mdifferentiable (by simp) _) hg₀.mdifferentiableAt) 1
    have hpi : mfderiv 𝓘(ℝ, ℝ) I2 g₀ Ψ' 1 = (Pi.single 0 1 : Fin 2 → ℝ) := by
      rw [hg₀.mfderiv]; funext i
      change (ContinuousLinearMap.pi fun j : Fin 2 ↦
        (Fin.cases (ContinuousLinearMap.id ℝ ℝ) (fun _ ↦ 0) j : ℝ →L[ℝ] ℝ)) 1 i = _
      rw [ContinuousLinearMap.pi_apply]; fin_cases i <;> rfl
    rw [ContinuousLinearMap.comp_apply, hpi] at hcomp; exact hcomp.symm
  have hu1 : mfderiv I2 I σ ![Ψ', s] (Pi.single 1 1) =
      mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ') s 1 := by
    let g₁ : ℝ → (Fin 2 → ℝ) := fun s' ↦ ![Ψ', s']
    have hg₁ : HasMFDerivAt 𝓘(ℝ, ℝ) I2 g₁ s
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          Fin.cases (0 : ℝ →L[ℝ] ℝ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) i) := by
      refine TauCeti.hasMFDerivAt_pi (I := fun _ : Fin 2 ↦ 𝓘(ℝ)) fun i ↦ ?_
      fin_cases i
      · exact hasMFDerivAt_const Ψ' s
      · exact hasMFDerivAt_id s
    have hcomp := DFunLike.congr_fun (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I2) (I'' := I) s
      (hσ.mdifferentiable (by simp) _) hg₁.mdifferentiableAt) 1
    have hpi : mfderiv 𝓘(ℝ, ℝ) I2 g₁ s 1 = (Pi.single 1 1 : Fin 2 → ℝ) := by
      rw [hg₁.mfderiv]; funext i
      change (ContinuousLinearMap.pi fun j : Fin 2 ↦
        (Fin.cases (0 : ℝ →L[ℝ] ℝ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) j : ℝ →L[ℝ] ℝ)) 1 i = _
      rw [ContinuousLinearMap.pi_apply]; fin_cases i <;> rfl
    rw [ContinuousLinearMap.comp_apply, hpi] at hcomp; exact hcomp.symm
  rw [SmoothForm.mpullback_apply]
  change (fluxForm Ω B).1 (γ s Ψ') _ = _
  congr 1; funext i; fin_cases i
  · exact hu0
  · exact hu1

private theorem continuous_fluxForm_curveFrame [IsManifold I ∞ M]
    (Ω : SmoothForm I M ℝ 3) (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {γ : ℝ → ℝ → M} (hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ ↦ γ p.1 p.2)) :
    Continuous fun p : ℝ × ℝ ↦ (fluxForm Ω B).1 (γ p.2 p.1)
      ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ p.2 Ψ') p.1 1,
        mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' p.1) p.2 1] := by
  let u : ℝ × ℝ → M := fun p ↦ γ p.2 p.1
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u :=
    hγ.comp (contDiff_snd.contMDiff.prodMk contDiff_fst.contMDiff)
  have heq : (fun p : ℝ × ℝ ↦ (fluxForm Ω B).1 (γ p.2 p.1)
      ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ p.2 Ψ') p.1 1,
        mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' p.1) p.2 1]) =
      fun p : ℝ × ℝ ↦ TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I u (fluxForm Ω B).1 p ![(1, 0), (0, 1)] := by
    ext p
    rw [TauCeti.mpullback_apply]
    congr 1; ext i; fin_cases i
    · exact (mfderiv_prod_space_fst hu p.1 p.2 1).symm
    · exact (mfderiv_prod_space_snd hu p.1 p.2 1).symm
  rw [heq]
  exact ((fluxForm Ω B).isSmoothForm.of_le (by simp)).continuous_mpullback_apply
    (hu.of_le (by simp)) ![(1, 0), (0, 1)]

/-- Three-dimensional flow-tube shell volume `V(Ψ)` generated by integrating `(tubeMap Φ σ)^* Ω`
over the return-time cylinder `{(t, Ψ', s) : Ψ' ∈ [Ψ₀, Ψ], s ∈ [0, L], t ∈ [0, T(s, Ψ')]}` for
`σ(Ψ', s) = γ(s, Ψ')`. -/
noncomputable def flowTubeShellVolume [IsManifold I ∞ M]
    {Ω : SmoothForm I M ℝ 3} {B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {Φ : ℝ → M → M}
    (hΦ : IsVolumePreservingFlow Ω B Φ) {γ : ℝ → ℝ → M}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ ↦ γ p.1 p.2))
    (T : ℝ → ℝ → ℝ) (L Ψ₀ Ψ : ℝ) : ℝ :=
  ∫ Ψ' in Ψ₀..Ψ, ∫ s in (0 : ℝ)..L, ∫ t in (0 : ℝ)..(T s Ψ'),
    (SmoothForm.mpullback (tubeMap Φ (fun y : Fin 2 → ℝ ↦ γ (y 1) (y 0)))
      (contMDiff_tubeMap hΦ (contMDiff_curveSurface hγ)) Ω).1 (t, ![Ψ', s])
      ![(1, 0), (0, Pi.single 0 1), (0, Pi.single 1 1)]

/-- Definitional equation for `flowTubeShellVolume`. -/
theorem flowTubeShellVolume_def [IsManifold I ∞ M]
    {Ω : SmoothForm I M ℝ 3} {B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {Φ : ℝ → M → M}
    (hΦ : IsVolumePreservingFlow Ω B Φ) {γ : ℝ → ℝ → M}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ ↦ γ p.1 p.2))
    (T : ℝ → ℝ → ℝ) (L Ψ₀ Ψ : ℝ) :
    flowTubeShellVolume hΦ hγ T L Ψ₀ Ψ =
      ∫ Ψ' in Ψ₀..Ψ, ∫ s in (0 : ℝ)..L, ∫ t in (0 : ℝ)..(T s Ψ'),
        (SmoothForm.mpullback (tubeMap Φ (fun y : Fin 2 → ℝ ↦ γ (y 1) (y 0)))
          (contMDiff_tubeMap hΦ (contMDiff_curveSurface hγ)) Ω).1 (t, ![Ψ', s])
          ![(1, 0), (0, Pi.single 0 1), (0, Pi.single 1 1)] := by rfl

/-- Flux-weighted average return time `(∫_0^L T(s, Ψ₁) β(∂_Ψ γ, ∂_s γ) ds) /
(∫_0^L β(∂_Ψ γ, ∂_s γ) ds)` along the closed loop `s ↦ γ(s, Ψ₁)`. -/
noncomputable def fluxWeightedReturnTimeAvg [IsManifold I ∞ M]
    (Ω : SmoothForm I M ℝ 3) (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (γ : ℝ → ℝ → M) (T : ℝ → ℝ → ℝ) (L Ψ₁ : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..L, T s Ψ₁ * (fluxForm Ω B).1 (γ s Ψ₁)
    ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ s Ψ') Ψ₁ 1,
      mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ₁) s 1]) /
  (∫ s in (0 : ℝ)..L, (fluxForm Ω B).1 (γ s Ψ₁)
    ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ s Ψ') Ψ₁ 1,
      mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ₁) s 1])

/-- Definitional equation for `fluxWeightedReturnTimeAvg`. -/
theorem fluxWeightedReturnTimeAvg_def [IsManifold I ∞ M]
    (Ω : SmoothForm I M ℝ 3) (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (γ : ℝ → ℝ → M) (T : ℝ → ℝ → ℝ) (L Ψ₁ : ℝ) :
    fluxWeightedReturnTimeAvg Ω B γ T L Ψ₁ =
      (∫ s in (0 : ℝ)..L, T s Ψ₁ * (fluxForm Ω B).1 (γ s Ψ₁)
        ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ s Ψ') Ψ₁ 1,
          mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ₁) s 1]) /
      (∫ s in (0 : ℝ)..L, (fluxForm Ω B).1 (γ s Ψ₁)
        ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ s Ψ') Ψ₁ 1,
          mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ₁) s 1]) := by rfl

/-- Derivative of the 3D flow-tube shell volume via Eq. (1) and the Fundamental Theorem of
Calculus: `dV/dΨ(Ψ₁) = ∫_0^L T(s, Ψ₁) β(∂_Ψ γ, ∂_s γ) ds`. -/
theorem hasDerivAt_flowTubeShellVolume [IsManifold I ∞ M]
    {Ω : SmoothForm I M ℝ 3} {B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {Φ : ℝ → M → M}
    (hΦ : IsVolumePreservingFlow Ω B Φ) {γ : ℝ → ℝ → M}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ ↦ γ p.1 p.2))
    {T : ℝ → ℝ → ℝ} (hT : Continuous fun p : ℝ × ℝ ↦ T p.1 p.2) (L Ψ₀ Ψ₁ : ℝ) :
    HasDerivAt (fun Ψ ↦ flowTubeShellVolume hΦ hγ T L Ψ₀ Ψ)
      (∫ s in (0 : ℝ)..L, T s Ψ₁ * (fluxForm Ω B).1 (γ s Ψ₁)
        ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ s Ψ') Ψ₁ 1,
          mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ₁) s 1]) Ψ₁ := by
  let G : ℝ → ℝ := fun Ψ' ↦ ∫ s in (0 : ℝ)..L, T s Ψ' * (fluxForm Ω B).1 (γ s Ψ')
    ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ'' ↦ γ s Ψ'') Ψ' 1,
      mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ') s 1]
  have hcont : Continuous (Function.uncurry fun Ψ' s : ℝ ↦
      T s Ψ' * (fluxForm Ω B).1 (γ s Ψ')
        ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ'' ↦ γ s Ψ'') Ψ' 1,
          mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ') s 1]) :=
    (hT.comp continuous_swap).mul (continuous_fluxForm_curveFrame Ω B hγ)
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 L
  have hvol (Ψ : ℝ) : flowTubeShellVolume hΦ hγ T L Ψ₀ Ψ = ∫ Ψ' in Ψ₀..Ψ, G Ψ' := by
    rw [flowTubeShellVolume_def]
    refine intervalIntegral.integral_congr fun Ψ' _ ↦ intervalIntegral.integral_congr fun s _ ↦ ?_
    simp_rw [tubeMap_pullback_volumeForm_eq hΦ (contMDiff_curveSurface hγ)]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      pullback_curveSurface_fluxForm_apply Ω B hγ Ψ' s]
  exact (intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable Ψ₀ Ψ₁)
    (hG_cont.stronglyMeasurableAtFilter volume (𝓝 Ψ₁)) hG_cont.continuousAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hvol)

/-- **Theorem 4**: for a volume-preserving flow `Φ` of `B` with exact flux 2-form `β = dA^♭`,
smooth family of closed loops `γ(·, Ψ)` (`γ(L, Ψ) = γ(0, Ψ)`), continuous return time `T`, and
nonvanishing loop-flux derivative `(dΦ/dΨ)(Ψ₁) ≠ 0`, the 3D flow-tube shell volume satisfies
`dV/dΨ(Ψ₁) = T̄_β(Ψ₁) · (dΦ/dΨ)(Ψ₁)` where `T̄_β` is `fluxWeightedReturnTimeAvg`. -/
theorem hasDerivAt_enclosedVolume_thm4 [IsManifold I ∞ M]
    {Ω : SmoothForm I M ℝ 3} {B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {Φ : ℝ → M → M}
    (hΦ : IsVolumePreservingFlow Ω B Φ) {Aflat : SmoothForm I M ℝ 1}
    (hβ : fluxForm Ω B = mextDerivₗ I 1 Aflat) {γ : ℝ → ℝ → M}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ ↦ γ p.1 p.2))
    {L : ℝ} (hclosed : ∀ Ψ : ℝ, γ L Ψ = γ 0 Ψ)
    {T : ℝ → ℝ → ℝ} (hT : Continuous fun p : ℝ × ℝ ↦ T p.1 p.2) (Ψ₀ Ψ₁ : ℝ)
    (hΦ_ne : deriv (loopMagneticFlux Aflat γ L) Ψ₁ ≠ 0) :
    HasDerivAt (fun Ψ ↦ flowTubeShellVolume hΦ hγ T L Ψ₀ Ψ)
      (fluxWeightedReturnTimeAvg Ω B γ T L Ψ₁ * deriv (loopMagneticFlux Aflat γ L) Ψ₁) Ψ₁ := by
  have hdΦ : deriv (loopMagneticFlux Aflat γ L) Ψ₁ =
      ∫ s in (0 : ℝ)..L, (fluxForm Ω B).1 (γ s Ψ₁)
        ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ s Ψ') Ψ₁ 1,
          mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ₁) s 1] :=
    (hasDerivAt_loopMagneticFlux hβ hγ hclosed Ψ₁).deriv
  have hden_ne : (∫ s in (0 : ℝ)..L, (fluxForm Ω B).1 (γ s Ψ₁)
      ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ s Ψ') Ψ₁ 1,
        mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ₁) s 1]) ≠ 0 := hdΦ ▸ hΦ_ne
  have hval : fluxWeightedReturnTimeAvg Ω B γ T L Ψ₁ * deriv (loopMagneticFlux Aflat γ L) Ψ₁ =
      ∫ s in (0 : ℝ)..L, T s Ψ₁ * (fluxForm Ω B).1 (γ s Ψ₁)
        ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ s Ψ') Ψ₁ 1,
          mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ₁) s 1] := by
    rw [fluxWeightedReturnTimeAvg_def, hdΦ, div_mul_cancel₀ _ hden_ne]
  rw [hval]
  exact hasDerivAt_flowTubeShellVolume hΦ hγ hT L Ψ₀ Ψ₁

/-- Birkhoff `N`-crossing average return time `N⁻¹ ∑_{k=0}^{N-1} τ₁(P^[k] x₀)` along a Poincaré
return map `P`. -/
noncomputable def crossingReturnTimeAvg {α : Type*} (P : α → α) (τ₁ : α → ℝ) (N : ℕ)
    (x₀ : α) : ℝ :=
  birkhoffAverage ℝ P τ₁ N x₀

/-- Definitional equation for `crossingReturnTimeAvg`. -/
theorem crossingReturnTimeAvg_def {α : Type*} (P : α → α) (τ₁ : α → ℝ) (N : ℕ) (x₀ : α) :
    crossingReturnTimeAvg P τ₁ N x₀ = birkhoffAverage ℝ P τ₁ N x₀ := by rfl

end TheoremFour

/-! ### Weyl Equidistribution on `AddCircle 1` and Poincaré Return-Map Convergence -/

section WeylEquidistribution

local instance instFactOnePos_weyl : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private theorem iterate_add_const (α θ₀ : ℝ) (k : ℕ) :
    (fun θ : ℝ ↦ θ + α)^[k] θ₀ = θ₀ + (k : ℝ) * α := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring

private theorem fourier_irrational_ne_one {α : ℝ} (hα : Irrational α) {n : ℤ} (hn : n ≠ 0) :
    @fourier (1 : ℝ) n (α : AddCircle (1 : ℝ)) ≠ 1 := by
  rw [fourier_coe_apply, Complex.ofReal_one, div_one, Ne, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have hpi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : (n : ℂ) * (α : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi (by linear_combination hk)
  have hreal : (n : ℝ) * α = (k : ℝ) := by
    simpa [Complex.mul_re] using congrArg Complex.re hmul
  exact hα.ne_rational k n (eq_div_of_mul_eq (Int.cast_ne_zero.mpr hn) (by linarith))

private theorem tendsto_birkhoffAverage_fourier (α : ℝ) (hα : Irrational α) (n : ℤ) (θ₀ : ℝ) :
    Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ (fun θ ↦ θ + α)
        (fun θ ↦ @fourier (1 : ℝ) n (θ : AddCircle (1 : ℝ))) N θ₀) atTop
      (𝓝 (∫ θ in (0 : ℝ)..1, @fourier (1 : ℝ) n (θ : AddCircle (1 : ℝ)))) := by
  have hint_eq : (∫ θ in (0 : ℝ)..1, @fourier (1 : ℝ) n (θ : AddCircle (1 : ℝ))) =
      if n = 0 then (1 : ℂ) else 0 := by
    have hc := fourierCoeff_eq_intervalIntegral (T := (1 : ℝ)) (@fourier (1 : ℝ) n) 0 0
    have h0 := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) n) 0
    rw [hc, neg_zero] at h0
    simp only [one_div_one, one_smul, zero_add, fourier_zero, smul_eq_mul,
      one_mul, Pi.single_apply] at h0
    convert h0 using 1
    by_cases hn : n = 0 <;> simp [hn, eq_comm]
  rw [hint_eq]
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, fourier_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (birkhoffAverage_apply_of_comp_eq ℝ (f := fun θ : ℝ ↦ θ + α)
      (g := fun _ : ℝ ↦ (1 : ℂ)) rfl (Nat.cast_ne_zero.mpr (by omega)) θ₀).symm
  · simp only [hn, ↓reduceIte]
    let z : ℂ := @fourier (1 : ℝ) n (α : AddCircle (1 : ℝ))
    let w₀ : ℂ := @fourier (1 : ℝ) n (θ₀ : AddCircle (1 : ℝ))
    have hz_ne : z ≠ 1 := fourier_irrational_ne_one hα hn
    have hz_norm : ‖z‖ = 1 := Circle.norm_coe _
    have hw₀_norm : ‖w₀‖ = 1 := Circle.norm_coe _
    have hterm (k : ℕ) :
        @fourier (1 : ℝ) n (((fun θ ↦ θ + α)^[k] θ₀ : ℝ) : AddCircle (1 : ℝ)) = w₀ * z ^ k := by
      rw [iterate_add_const, fourier_coe_apply, Complex.ofReal_one, div_one]
      have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ↑n * ↑(θ₀ + (k : ℝ) * α) =
          (2 * ↑Real.pi * Complex.I * ↑n * ↑θ₀) +
            (k : ℂ) * (2 * ↑Real.pi * Complex.I * ↑n * ↑α) := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_nat_mul]
      simp [w₀, z]
    have hbd (N : ℕ) : ‖birkhoffAverage ℝ (fun θ ↦ θ + α)
        (fun θ ↦ @fourier (1 : ℝ) n (θ : AddCircle (1 : ℝ))) N θ₀‖ ≤ (N : ℝ)⁻¹ * (2 / ‖z - 1‖) := by
      rw [birkhoffAverage, birkhoffSum]
      simp_rw [hterm, ← Finset.mul_sum, geom_sum_eq hz_ne]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)), norm_mul,
        hw₀_norm, one_mul, norm_div]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (norm_nonneg _))
        (inv_nonneg.mpr (Nat.cast_nonneg N))
      calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ ^ N + 1 := by simp [norm_pow]
        _ = 2 := by rw [hz_norm, one_pow]; norm_num
    have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (2 / ‖z - 1‖)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        (2 / ‖z - 1‖)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun N ↦ norm_nonneg _)
      (Filter.Eventually.of_forall hbd) hlim)

private noncomputable def weylGoodSubmodule (α : ℝ) :
    Submodule ℂ C(AddCircle (1 : ℝ), ℂ) where
  carrier := {f : C(AddCircle (1 : ℝ), ℂ) | ∀ θ₀ : ℝ,
    Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ (fun θ ↦ θ + α)
        (fun θ ↦ f (θ : AddCircle (1 : ℝ))) N θ₀) atTop
      (𝓝 (∫ θ in (0 : ℝ)..1, f (θ : AddCircle (1 : ℝ))))}
  zero_mem' θ₀ := by
    simp only [ContinuousMap.coe_zero, Pi.zero_apply, intervalIntegral.integral_zero]
    refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun N ↦ ?_)
    simp [birkhoffAverage, birkhoffSum]
  add_mem' {f₁ f₂} hf₁ hf₂ θ₀ := by
    have hint : (∫ θ in (0 : ℝ)..1, (f₁ + f₂) (θ : AddCircle (1 : ℝ))) =
        (∫ θ in (0 : ℝ)..1, f₁ (θ : AddCircle (1 : ℝ))) +
          (∫ θ in (0 : ℝ)..1, f₂ (θ : AddCircle (1 : ℝ))) := by
      simp only [ContinuousMap.add_apply]
      exact intervalIntegral.integral_add
        ((f₁.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1)
        ((f₂.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1)
    have havg : (fun N : ℕ ↦ birkhoffAverage ℝ (fun θ ↦ θ + α)
        (fun θ ↦ (f₁ + f₂) (θ : AddCircle (1 : ℝ))) N θ₀) =
        fun N : ℕ ↦ birkhoffAverage ℝ (fun θ ↦ θ + α)
            (fun θ ↦ f₁ (θ : AddCircle (1 : ℝ))) N θ₀ +
          birkhoffAverage ℝ (fun θ ↦ θ + α) (fun θ ↦ f₂ (θ : AddCircle (1 : ℝ))) N θ₀ := by
      ext N; exact birkhoffAverage_add_apply ℝ N θ₀
    rw [hint, havg]; exact (hf₁ θ₀).add (hf₂ θ₀)
  smul_mem' c {f} hf θ₀ := by
    have hint : (∫ θ in (0 : ℝ)..1, (c • f) (θ : AddCircle (1 : ℝ))) =
        c * ∫ θ in (0 : ℝ)..1, f (θ : AddCircle (1 : ℝ)) := by
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact intervalIntegral.integral_const_mul c _
    have havg : (fun N : ℕ ↦ birkhoffAverage ℝ (fun θ ↦ θ + α)
        (fun θ ↦ (c • f) (θ : AddCircle (1 : ℝ))) N θ₀) =
        fun N : ℕ ↦ c * birkhoffAverage ℝ (fun θ ↦ θ + α)
          (fun θ ↦ f (θ : AddCircle (1 : ℝ))) N θ₀ := by
      ext N
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, birkhoffAverage, birkhoffSum,
        ← Finset.mul_sum, Complex.real_smul]
      ring
    rw [hint, havg]; exact (hf θ₀).const_mul c

private theorem mem_weylGoodSubmodule_of_irrational {α : ℝ} (hα : Irrational α)
    (f : C(AddCircle (1 : ℝ), ℂ)) : f ∈ weylGoodSubmodule α := by
  have hspan : Submodule.span ℂ (Set.range (@fourier (1 : ℝ))) ≤ weylGoodSubmodule α := by
    rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩ θ₀; exact tendsto_birkhoffAverage_fourier α hα n θ₀
  have hdense : f ∈ (Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  intro θ₀; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨p, hp_mem, hfp⟩ := Metric.mem_closure_iff.mp hdense (ε / 3) (by linarith)
  have hp_norm : ‖f - p‖ < ε / 3 := by rwa [dist_eq_norm] at hfp
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hspan hp_mem θ₀) (ε / 3) (by linarith)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hNN₀ : N₀ ≤ N := (le_max_left N₀ 1).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_right N₀ 1).trans hN))
  have havg_diff :
      ‖birkhoffAverage ℝ (fun θ ↦ θ + α) (fun θ ↦ f (θ : AddCircle (1 : ℝ))) N θ₀ -
        birkhoffAverage ℝ (fun θ ↦ θ + α) (fun θ ↦ p (θ : AddCircle (1 : ℝ))) N θ₀‖ ≤
        ‖f - p‖ := by
    rw [← birkhoffAverage_sub_apply N θ₀, birkhoffAverage, birkhoffSum, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    have hsum_le : ‖∑ k ∈ Finset.range N, (f ((fun θ ↦ θ + α)^[k] θ₀ : AddCircle (1 : ℝ)) -
        p ((fun θ ↦ θ + α)^[k] θ₀ : AddCircle (1 : ℝ)))‖ ≤ (N : ℝ) * ‖f - p‖ := by
      refine (norm_sum_le _ _).trans ?_
      simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦
        ContinuousMap.norm_coe_le_norm (f - p) ((fun θ ↦ θ + α)^[k] θ₀ : AddCircle (1 : ℝ))
    calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, (f ((fun θ ↦ θ + α)^[k] θ₀ : AddCircle (1 : ℝ)) -
          p ((fun θ ↦ θ + α)^[k] θ₀ : AddCircle (1 : ℝ)))‖
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ‖f - p‖) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)
      _ = ‖f - p‖ := by rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  have hint_diff :
      ‖(∫ θ in (0 : ℝ)..1, f (θ : AddCircle (1 : ℝ))) -
        (∫ θ in (0 : ℝ)..1, p (θ : AddCircle (1 : ℝ)))‖ ≤ ‖f - p‖ := by
    have hf_int : IntervalIntegrable (fun θ : ℝ ↦ f (θ : AddCircle (1 : ℝ))) volume 0 1 :=
      (f.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
    have hp_int : IntervalIntegrable (fun θ : ℝ ↦ p (θ : AddCircle (1 : ℝ))) volume 0 1 :=
      (p.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hf_int hp_int]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    simpa using intervalIntegral.integral_mono_on zero_le_one (hf_int.sub hp_int).norm
      intervalIntegrable_const fun θ _ ↦
        ContinuousMap.norm_coe_le_norm (f - p) (θ : AddCircle (1 : ℝ))
  have hp_dist :
      ‖birkhoffAverage ℝ (fun θ ↦ θ + α) (fun θ ↦ p (θ : AddCircle (1 : ℝ))) N θ₀ -
        (∫ θ in (0 : ℝ)..1, p (θ : AddCircle (1 : ℝ)))‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hN₀ N hNN₀
  rw [dist_eq_norm]
  have htri1 := norm_sub_le_norm_sub_add_norm_sub
    (birkhoffAverage ℝ (fun θ ↦ θ + α) (fun θ ↦ f (θ : AddCircle (1 : ℝ))) N θ₀)
    (birkhoffAverage ℝ (fun θ ↦ θ + α) (fun θ ↦ p (θ : AddCircle (1 : ℝ))) N θ₀)
    (∫ θ in (0 : ℝ)..1, f (θ : AddCircle (1 : ℝ)))
  have htri2 := norm_sub_le_norm_sub_add_norm_sub
    (birkhoffAverage ℝ (fun θ ↦ θ + α) (fun θ ↦ p (θ : AddCircle (1 : ℝ))) N θ₀)
    (∫ θ in (0 : ℝ)..1, p (θ : AddCircle (1 : ℝ)))
    (∫ θ in (0 : ℝ)..1, f (θ : AddCircle (1 : ℝ)))
  have hint_diff' :
      ‖(∫ θ in (0 : ℝ)..1, p (θ : AddCircle (1 : ℝ))) -
        (∫ θ in (0 : ℝ)..1, f (θ : AddCircle (1 : ℝ)))‖ < ε / 3 := by
    rw [norm_sub_rev]; exact lt_of_le_of_lt hint_diff hp_norm
  have havg_diff' :
      ‖birkhoffAverage ℝ (fun θ ↦ θ + α) (fun θ ↦ f (θ : AddCircle (1 : ℝ))) N θ₀ -
        birkhoffAverage ℝ (fun θ ↦ θ + α) (fun θ ↦ p (θ : AddCircle (1 : ℝ))) N θ₀‖ < ε / 3 :=
    lt_of_le_of_lt havg_diff hp_norm
  linarith

/-- **Weyl equidistribution on `AddCircle 1`**: for any irrational translation `θ ↦ θ + α` and
any continuous `1`-periodic function `g : ℝ → ℝ`, the Birkhoff average converges at every starting
point `θ₀` to `∫_0^1 g(θ) dθ`. -/
theorem tendsto_birkhoffAverage_irrational_rotation (α : ℝ) (hα : Irrational α)
    (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_per : ∀ θ : ℝ, g (θ + 1) = g θ) (θ₀ : ℝ) :
    Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ (fun θ ↦ θ + α) g N θ₀) atTop
      (𝓝 (∫ θ in (0 : ℝ)..1, g θ)) := by
  have hperC : Function.Periodic (fun θ : ℝ ↦ (g θ : ℂ)) 1 :=
    fun θ ↦ congrArg Complex.ofReal (hg_per θ)
  let f : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨hperC.lift, (Complex.continuous_ofReal.comp hg_cont).quotient_liftOn' _⟩
  have hf_coe (θ : ℝ) : f (θ : AddCircle (1 : ℝ)) = (g θ : ℂ) := Function.Periodic.lift_coe hperC θ
  have hf_lim : Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ (fun θ ↦ θ + α) (fun θ ↦ (g θ : ℂ)) N θ₀)
      atTop (𝓝 (∫ θ in (0 : ℝ)..1, (g θ : ℂ))) := by
    simpa only [hf_coe] using mem_weylGoodSubmodule_of_irrational hα f θ₀
  have hre := (Complex.reCLM.continuous.continuousAt.tendsto).comp hf_lim
  have havg_re (N : ℕ) :
      Complex.reCLM (birkhoffAverage ℝ (fun θ ↦ θ + α) (fun θ ↦ (g θ : ℂ)) N θ₀) =
        birkhoffAverage ℝ (fun θ ↦ θ + α) g N θ₀ :=
    map_birkhoffAverage ℝ ℝ Complex.reCLM (fun θ ↦ θ + α) (fun θ ↦ (g θ : ℂ)) N θ₀
  have hint_re : Complex.reCLM (∫ θ in (0 : ℝ)..1, (g θ : ℂ)) = ∫ θ in (0 : ℝ)..1, g θ := by
    change Complex.reCLM (∫ θ in (0 : ℝ)..1, (g θ : ℂ)) =
      ∫ θ in (0 : ℝ)..1, Complex.reCLM (g θ : ℂ)
    exact (Complex.reCLM.intervalIntegral_comp_comm
      ((Complex.continuous_ofReal.comp hg_cont).intervalIntegrable 0 1)).symm
  have hcomp : (⇑Complex.reCLM ∘ fun N ↦ birkhoffAverage ℝ (fun θ ↦ θ + α)
      (fun θ ↦ (g θ : ℂ)) N θ₀) = fun N ↦ birkhoffAverage ℝ (fun θ ↦ θ + α) g N θ₀ :=
    funext havg_re
  rwa [hcomp, hint_re] at hre

end WeylEquidistribution

section PoincareConvergence

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **Poincaré return-map convergence in Theorem 4**: if `γ(·, Ψ₁)` admits a `C¹` flux-normalizing
circle coordinate `h` (`h' = β(∂_Ψ γ, ∂_s γ) / (dΦ/dΨ)(Ψ₁) > 0`, `h(0) = 0`, `h(L) = 1`,
`h(s + L) = h(s) + 1`) conjugating the Poincaré return map `P` to an irrational rotation
`h(P s) = h s + α`, then the `N`-crossing return-time average converges at every `s₀` to
`fluxWeightedReturnTimeAvg`. -/
theorem tendsto_crossingReturnTimeAvg_eq_fluxWeighted [IsManifold I ∞ M]
    {Ω : SmoothForm I M ℝ 3} {B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {Aflat : SmoothForm I M ℝ 1} (hβ : fluxForm Ω B = mextDerivₗ I 1 Aflat)
    {γ : ℝ → ℝ → M} (hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ ↦ γ p.1 p.2))
    {L : ℝ} (hL : 0 < L) (hclosed : ∀ Ψ : ℝ, γ L Ψ = γ 0 Ψ)
    {T : ℝ → ℝ → ℝ} (hT : Continuous fun p : ℝ × ℝ ↦ T p.1 p.2)
    {Ψ₁ : ℝ} (hT_per : ∀ s : ℝ, T (s + L) Ψ₁ = T s Ψ₁)
    (hΦ_pos : 0 < deriv (loopMagneticFlux Aflat γ L) Ψ₁)
    {P h : ℝ → ℝ} {α : ℝ}
    (hh0 : h 0 = 0) (hhL : h L = 1) (hh_per : ∀ s : ℝ, h (s + L) = h s + 1)
    (hh_deriv : ∀ s : ℝ, HasDerivAt h ((fluxForm Ω B).1 (γ s Ψ₁)
      ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ s Ψ') Ψ₁ 1,
        mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ₁) s 1] / deriv (loopMagneticFlux Aflat γ L) Ψ₁) s)
    (hν_pos : ∀ s : ℝ, 0 < (fluxForm Ω B).1 (γ s Ψ₁)
      ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ s Ψ') Ψ₁ 1,
        mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ₁) s 1])
    (hconj : ∀ s : ℝ, h (P s) = h s + α) (hα : Irrational α) (s₀ : ℝ) :
    Tendsto (fun N ↦ crossingReturnTimeAvg P (fun s ↦ T s Ψ₁) N s₀) atTop
      (𝓝 (fluxWeightedReturnTimeAvg Ω B γ T L Ψ₁)) := by
  let ν : ℝ → ℝ := fun s ↦ (fluxForm Ω B).1 (γ s Ψ₁)
    ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ s Ψ') Ψ₁ 1,
      mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ₁) s 1]
  have hν_cont : Continuous ν :=
    (continuous_fluxForm_curveFrame Ω B hγ).comp (continuous_const.prodMk continuous_id)
  have hdΦ_eq : deriv (loopMagneticFlux Aflat γ L) Ψ₁ = ∫ s in (0 : ℝ)..L, ν s :=
    (hasDerivAt_loopMagneticFlux hβ hγ hclosed Ψ₁).deriv
  have hh_diff : Differentiable ℝ h := fun s ↦ (hh_deriv s).differentiableAt
  have hh_cont : Continuous h := hh_diff.continuous
  have hh_mono : StrictMono h := strictMono_of_deriv_pos fun s ↦ by
    rw [(hh_deriv s).deriv]; exact div_pos (hν_pos s) hΦ_pos
  have hh_nat (n : ℕ) : h ((n : ℝ) * L) = (n : ℝ) := by
    induction n with
    | zero => simpa using hh0
    | succ n ih => rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hh_per, ih]
  have hh_neg_nat (n : ℕ) : h (-(n : ℝ) * L) = -(n : ℝ) := by
    induction n with
    | zero => simpa using hh0
    | succ n ih =>
      have hstep := hh_per (-(↑(n + 1) : ℝ) * L)
      have heq : -(↑(n + 1) : ℝ) * L + L = -(n : ℝ) * L := by push_cast; ring
      rw [heq, ih] at hstep; push_cast at hstep ⊢; linarith
  have hh_surj : Function.Surjective h := by
    intro y; obtain ⟨N, hN⟩ := exists_nat_gt |y|
    have hmem : y ∈ Set.Icc (h (-(N : ℝ) * L)) (h ((N : ℝ) * L)) := by
      rw [hh_neg_nat, hh_nat]; exact ⟨by linarith [abs_lt.mp hN], (abs_lt.mp hN).2.le⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (by nlinarith) hh_cont.continuousOn hmem
    exact ⟨s, hs⟩
  let e : ℝ ≃o ℝ := hh_mono.orderIsoOfSurjective h hh_surj
  let hinv : ℝ → ℝ := e.symm
  have hhinv_cont : Continuous hinv := OrderIso.continuous e.symm
  have hhinv_left (s : ℝ) : hinv (h s) = s := e.symm_apply_apply s
  have hhinv_right (θ : ℝ) : h (hinv θ) = θ := e.apply_symm_apply θ
  have hhinv_per (θ : ℝ) : hinv (θ + 1) = hinv θ + L :=
    hh_mono.injective (by rw [hh_per, hhinv_right, hhinv_right])
  let g : ℝ → ℝ := fun θ ↦ T (hinv θ) Ψ₁
  have hg_cont : Continuous g := hT.comp (hhinv_cont.prodMk continuous_const)
  have hg_per : ∀ θ : ℝ, g (θ + 1) = g θ := fun θ ↦ by dsimp [g]; rw [hhinv_per, hT_per]
  have hconj_iter (k : ℕ) : h (P^[k] s₀) = (fun θ ↦ θ + α)^[k] (h s₀) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hconj, ih]
  have hiter (k : ℕ) : P^[k] s₀ = hinv ((fun θ ↦ θ + α)^[k] (h s₀)) := by
    rw [← hconj_iter k, hhinv_left]
  have havg_eq (N : ℕ) :
      crossingReturnTimeAvg P (fun s ↦ T s Ψ₁) N s₀ =
        birkhoffAverage ℝ (fun θ ↦ θ + α) g N (h s₀) := by
    rw [crossingReturnTimeAvg_def, birkhoffAverage, birkhoffAverage, birkhoffSum, birkhoffSum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [g]; rw [hiter k]
  have hweyl := tendsto_birkhoffAverage_irrational_rotation α hα g hg_cont hg_per (h s₀)
  have hsub : (∫ s in (0 : ℝ)..L, (g ∘ h) s * (ν s / deriv (loopMagneticFlux Aflat γ L) Ψ₁)) =
      ∫ θ in (h 0)..(h L), g θ :=
    intervalIntegral.integral_comp_mul_deriv' (fun s _ ↦ hh_deriv s)
      (hν_cont.div_const _).continuousOn hg_cont.continuousOn
  have hint_eq : (∫ θ in (0 : ℝ)..1, g θ) = fluxWeightedReturnTimeAvg Ω B γ T L Ψ₁ := by
    rw [← hh0, ← hhL, ← hsub, fluxWeightedReturnTimeAvg_def, ← hdΦ_eq]
    have hcomp (s : ℝ) : (g ∘ h) s * (ν s / deriv (loopMagneticFlux Aflat γ L) Ψ₁) =
        (T s Ψ₁ * ν s) / deriv (loopMagneticFlux Aflat γ L) Ψ₁ := by
      dsimp [g]; rw [hhinv_left, mul_div_assoc']
    simp_rw [hcomp, intervalIntegral.integral_div]; rfl
  rw [← hint_eq]
  simpa only [← havg_eq] using hweyl

/-- **Theorem 4 Poincaré convergence**: combining `tendsto_crossingReturnTimeAvg_eq_fluxWeighted`
with `hasDerivAt_enclosedVolume_thm4`, the `N`-crossing return-time average times `(dΦ/dΨ)(Ψ₁)`
converges to the shell-volume derivative `dV/dΨ(Ψ₁)`. -/
theorem tendsto_crossingReturnTimeAvg_fluxDeriv [IsManifold I ∞ M]
    {Ω : SmoothForm I M ℝ 3} {B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {Φ : ℝ → M → M}
    (hΦ : IsVolumePreservingFlow Ω B Φ) {Aflat : SmoothForm I M ℝ 1}
    (hβ : fluxForm Ω B = mextDerivₗ I 1 Aflat) {γ : ℝ → ℝ → M}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ ↦ γ p.1 p.2))
    {L : ℝ} (hL : 0 < L) (hclosed : ∀ Ψ : ℝ, γ L Ψ = γ 0 Ψ)
    {T : ℝ → ℝ → ℝ} (hT : Continuous fun p : ℝ × ℝ ↦ T p.1 p.2)
    (Ψ₀ : ℝ) {Ψ₁ : ℝ} (hT_per : ∀ s : ℝ, T (s + L) Ψ₁ = T s Ψ₁)
    (hΦ_pos : 0 < deriv (loopMagneticFlux Aflat γ L) Ψ₁)
    {P h : ℝ → ℝ} {α : ℝ}
    (hh0 : h 0 = 0) (hhL : h L = 1) (hh_per : ∀ s : ℝ, h (s + L) = h s + 1)
    (hh_deriv : ∀ s : ℝ, HasDerivAt h ((fluxForm Ω B).1 (γ s Ψ₁)
      ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ s Ψ') Ψ₁ 1,
        mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ₁) s 1] / deriv (loopMagneticFlux Aflat γ L) Ψ₁) s)
    (hν_pos : ∀ s : ℝ, 0 < (fluxForm Ω B).1 (γ s Ψ₁)
      ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ s Ψ') Ψ₁ 1,
        mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ₁) s 1])
    (hconj : ∀ s : ℝ, h (P s) = h s + α) (hα : Irrational α) (s₀ : ℝ) :
    Tendsto (fun N ↦ crossingReturnTimeAvg P (fun s ↦ T s Ψ₁) N s₀ *
        deriv (loopMagneticFlux Aflat γ L) Ψ₁) atTop
      (𝓝 (deriv (fun Ψ ↦ flowTubeShellVolume hΦ hγ T L Ψ₀ Ψ) Ψ₁)) := by
  have hdV := (hasDerivAt_enclosedVolume_thm4 hΦ hβ hγ hclosed hT Ψ₀ Ψ₁ hΦ_pos.ne').deriv
  rw [hdV]
  exact (tendsto_crossingReturnTimeAvg_eq_fluxWeighted hβ hγ hL hclosed hT hT_per hΦ_pos
    hh0 hhL hh_per hh_deriv hν_pos hconj hα s₀).mul_const _

end PoincareConvergence

/-! ### Appendix Equation (23): Level-Set Reduction `dV/dΨ = ∫_{∂D(Ψ)} T λ` -/

section AppendixEq23

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Differentiating `Ψfn(γ(s, Ψ)) = Ψ` with respect to `s` shows `dΨ(∂_s γ) = 0`. -/
theorem mextDeriv_levelSet_tangent_eq_zero (Ψfn : C^∞⟮I, M; ℝ⟯) {γ : ℝ → ℝ → M}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ ↦ γ p.1 p.2))
    (hγ_level : ∀ s Ψ : ℝ, Ψfn (γ s Ψ) = Ψ) (s Ψ : ℝ) :
    (mextDerivₗ I 0 (SmoothForm.ofFunction Ψfn)).1 (γ s Ψ)
      ![mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ) s 1] = 0 := by
  rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply]
  have hγs : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun s' ↦ γ s' Ψ) :=
    hγ.comp (contMDiff_id.prodMk contMDiff_const)
  have hcomp := DFunLike.congr_fun (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := 𝓘(ℝ, ℝ)) s
    (Ψfn.contMDiff.mdifferentiable (by simp) _) (hγs.mdifferentiable (by simp) s)) 1
  rw [ContinuousLinearMap.comp_apply] at hcomp
  have hconst : ((Ψfn : M → ℝ) ∘ fun s' ↦ γ s' Ψ) = fun _ : ℝ ↦ Ψ := funext fun s' ↦ hγ_level s' Ψ
  rw [← hcomp, hconst]
  exact DFunLike.congr_fun (mfderiv_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (c := Ψ) (x := s)) 1

/-- Differentiating `Ψfn(γ(s, Ψ)) = Ψ` with respect to `Ψ` shows `dΨ(∂_Ψ γ) = 1`. -/
theorem mextDeriv_levelSet_transverse_eq_one (Ψfn : C^∞⟮I, M; ℝ⟯) {γ : ℝ → ℝ → M}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ ↦ γ p.1 p.2))
    (hγ_level : ∀ s Ψ : ℝ, Ψfn (γ s Ψ) = Ψ) (s Ψ : ℝ) :
    (mextDerivₗ I 0 (SmoothForm.ofFunction Ψfn)).1 (γ s Ψ)
      ![mfderiv 𝓘(ℝ, ℝ) I (fun Ψ' ↦ γ s Ψ') Ψ 1] = 1 := by
  rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply]
  have hγΨ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun Ψ' ↦ γ s Ψ') :=
    hγ.comp (contMDiff_const.prodMk contMDiff_id)
  have hcomp := DFunLike.congr_fun (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := 𝓘(ℝ, ℝ)) Ψ
    (Ψfn.contMDiff.mdifferentiable (by simp) _) (hγΨ.mdifferentiable (by simp) Ψ)) 1
  rw [ContinuousLinearMap.comp_apply] at hcomp
  have hid : ((Ψfn : M → ℝ) ∘ fun Ψ' ↦ γ s Ψ') = id := funext fun Ψ' ↦ hγ_level s Ψ'
  rw [← hcomp, hid, mfderiv_id]; rfl

/-- **Appendix Equation (23)**: on a 3-manifold, for an integrable magnetic field `B` (`ι_B dΨ = 0`)
and transverse normalization `n` (`ι_n dΨ = 1`), differentiating the flux-shell volume integral
`V(Ψ) = ∫_{Ψ₀}^Ψ ∫_0^L ∫_0^{T(s, Ψ')} β(∂_s γ, ∂_Ψ γ) dt ds dΨ'` yields
`dV/dΨ(Ψ₁) = ∫_0^L T(s, Ψ₁) λ(∂_s γ) ds` where `λ = ι_B ι_n Ω`. -/
theorem hasDerivAt_fluxShellVolume_eq23 [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    (Ω : SmoothForm I M ℝ 3) (B n : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Ψfn : C^∞⟮I, M; ℝ⟯)
    (hBΨ : (mextDerivₗ I 0 (SmoothForm.ofFunction Ψfn)).interior B = 0)
    (hnΨ : (mextDerivₗ I 0 (SmoothForm.ofFunction Ψfn)).interior n = SmoothForm.ofFunction 1)
    {γ : ℝ → ℝ → M}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ ↦ γ p.1 p.2))
    (hγ_level : ∀ s Ψ : ℝ, Ψfn (γ s Ψ) = Ψ)
    {T : ℝ → ℝ → ℝ} (hT : Continuous (fun p : ℝ × ℝ ↦ T p.1 p.2)) (L Ψ₀ Ψ₁ : ℝ) :
    HasDerivAt
      (fun Ψ ↦ ∫ Ψ' in Ψ₀..Ψ, ∫ s in (0 : ℝ)..L, ∫ _ in (0 : ℝ)..(T s Ψ'),
        (fluxForm Ω B).1 (γ s Ψ')
          ![mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ') s 1,
            mfderiv 𝓘(ℝ, ℝ) I (fun Ψ'' ↦ γ s Ψ'') Ψ' 1])
      (∫ s in (0 : ℝ)..L, T s Ψ₁ * (transverseFluxOneForm Ω B n).1 (γ s Ψ₁)
        ![mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ₁) s 1]) Ψ₁ := by
  let u : ℝ × ℝ → M := fun p ↦ γ p.1 p.2
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u :=
    hγ.comp (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff)
  let G : ℝ → ℝ := fun Ψ' ↦ ∫ s in (0 : ℝ)..L, T s Ψ' *
    (transverseFluxOneForm Ω B n).1 (γ s Ψ') ![mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ') s 1]
  have hG_eq (Ψ' : ℝ) : G Ψ' = ∫ s in (0 : ℝ)..L, T s Ψ' *
      TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I u (transverseFluxOneForm Ω B n).1 (s, Ψ') ![(1, 0)] := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_; rw [TauCeti.mpullback_apply]
    congr 2; ext i; fin_cases i; exact (mfderiv_prod_space_fst hu s Ψ' 1).symm
  have hG_cont : Continuous G := by
    rw [funext hG_eq]
    have hcont : Continuous (Function.uncurry fun Ψ' s : ℝ ↦ T s Ψ' *
        TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I u (transverseFluxOneForm Ω B n).1 (s, Ψ') ![(1, 0)]) :=
      (hT.mul (((transverseFluxOneForm Ω B n).isSmoothForm.of_le
        (by simp)).continuous_mpullback_apply (hu.of_le (by simp)) ![(1, 0)])).comp continuous_swap
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 L
  have hvol (Ψ : ℝ) :
      (∫ Ψ' in Ψ₀..Ψ, ∫ s in (0 : ℝ)..L, ∫ _ in (0 : ℝ)..(T s Ψ'),
        (fluxForm Ω B).1 (γ s Ψ')
          ![mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ s' Ψ') s 1,
            mfderiv 𝓘(ℝ, ℝ) I (fun Ψ'' ↦ γ s Ψ'') Ψ' 1]) =
      ∫ Ψ' in Ψ₀..Ψ, G Ψ' := by
    refine intervalIntegral.integral_congr fun Ψ' _ ↦ intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      fluxForm_apply_transverse_frame hdim Ω B n Ψfn hBΨ hnΨ (γ s Ψ') _ _
        (mextDeriv_levelSet_tangent_eq_zero Ψfn hγ hγ_level s Ψ')
        (mextDeriv_levelSet_transverse_eq_one Ψfn hγ hγ_level s Ψ')]
  exact (intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable Ψ₀ Ψ₁)
    (hG_cont.stronglyMeasurableAtFilter volume (𝓝 Ψ₁)) hG_cont.continuousAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hvol)

end AppendixEq23

/-! ### Intended-Domain Non-Vacuity Witness on `ℝ³` -/

section NonVacuity

private theorem isVolumePreservingFlow_yShift :
    let B : Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
        (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯ :=
      ⟨fun _ ↦ ![0, 1, 0], contMDiff_euclid_vectorField _
        (contMDiff_const (c := (![0, 1, 0] : Fin 3 → ℝ)))⟩
    let Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t x ↦ x + ![0, t, 0]
    IsVolumePreservingFlow stdEuclideanVolumeForm B Φ := by
  intro B Φ
  refine
    { contMDiff := by
        refine contMDiff_pi_module_iff.mpr fun i ↦ ?_; fin_cases i
        · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
            (0 : Fin 3)).contMDiff.comp contMDiff_snd).add contMDiff_const
        · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
            (1 : Fin 3)).contMDiff.comp contMDiff_snd).add contMDiff_fst
        · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
            (2 : Fin 3)).contMDiff.comp contMDiff_snd).add contMDiff_const
      map_zero := fun x ↦ by ext i; simp only [Φ, Pi.add_apply]; fin_cases i <;> simp
      map_add := fun s t x ↦ by ext i; simp only [Φ, Pi.add_apply]; fin_cases i <;> simp; ring
      deriv_time := fun t x ↦ by
        have hfun : (fun s : ℝ ↦ Φ s x) =
            fun s ↦ x + ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 1 s := by
          funext s; ext i; simp only [Φ, Pi.add_apply, ContinuousLinearMap.single_apply]
          fin_cases i <;> simp
        have hcurve : HasFDerivAt (fun s : ℝ ↦ Φ s x)
            (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 1) t := by
          rw [hfun]
          exact (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.const_add x
        exact (DFunLike.congr_fun hcurve.hasMFDerivAt.mfderiv 1).trans (by
          funext i
          change (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 1 1 : Fin 3 → ℝ) i =
            (![0, 1, 0] : Fin 3 → ℝ) i
          rw [ContinuousLinearMap.single_apply]; fin_cases i <;> simp)
      preserves_volumeForm := fun t ↦ by
        have hmf (x : Fin 3 → ℝ) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
            (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Φ t) x v : Fin 3 → ℝ) = (v : Fin 3 → ℝ) :=
          DFunLike.congr_fun
            (((hasFDerivAt_id x).add_const (![0, t, 0] : Fin 3 → ℝ)).hasMFDerivAt.mfderiv) v
        ext x v; rw [SmoothForm.mpullback_apply, stdEuclideanVolumeForm_apply,
          stdEuclideanVolumeForm_apply]
        congr 1; ext i j; exact congrFun (hmf x (v j)) i }

/-- Intended-domain inhabitation check: on `Fin 3 → ℝ` with `stdEuclideanVolumeForm` and uniform
field `B = (0, 1, 0)`, the flow `Φ_t(x) = x + (0, t, 0)` satisfies `IsVolumePreservingFlow`,
reduces the return-time cylinder integral over `D = closedBall 0 1` with `T ≡ 1` to
`volume.real D > 0` (Eq. (1)), and verifies the flux-shell volume derivative `dV/dΨ = 1` along
`Ψ(x) = x₀` with transverse normal `n = (1, 0, 0)` and `γ(s, Ψ) = (Ψ, 0, s)` (Appendix Eq. (23)). -/
theorem nonvacuity_integrableVolume_example :
    let B : Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
        (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯ :=
      ⟨fun _ ↦ ![0, 1, 0], contMDiff_euclid_vectorField _
        (contMDiff_const (c := (![0, 1, 0] : Fin 3 → ℝ)))⟩
    let Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t x ↦ x + ![0, t, 0]
    let I2 := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
    let σ : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun y ↦ ![1 + y 1, 0, y 0]
    let htube : ContMDiff (𝓘(ℝ, ℝ).prod I2) 𝓘(ℝ, Fin 3 → ℝ) ∞ (tubeMap Φ σ) := by
      refine contMDiff_pi_module_iff.mpr fun i ↦ ?_
      fin_cases i
      · exact (contMDiff_const.add
          ((contMDiff_apply (i := (1 : Fin 2))).comp contMDiff_snd)).add contMDiff_const
      · exact contMDiff_const.add contMDiff_fst
      · exact ((contMDiff_apply (i := (0 : Fin 2))).comp contMDiff_snd).add contMDiff_const
    let D : Set (Fin 2 → ℝ) := Metric.closedBall 0 1
    let γ : ℝ → ℝ → (Fin 3 → ℝ) := fun s Ψ ↦ ![Ψ, 0, s]
    IsVolumePreservingFlow stdEuclideanVolumeForm B Φ ∧
      (∫ y in D, ∫ t in (0 : ℝ)..(1 : ℝ),
        (SmoothForm.mpullback (tubeMap Φ σ) htube
          stdEuclideanVolumeForm).1 (t, y) ![(1, 0), (0, Pi.single 0 1), (0, Pi.single 1 1)]) =
        volume.real D ∧
      0 < volume.real D ∧
      HasDerivAt
        (fun Ψ ↦ ∫ Ψ' in (0 : ℝ)..Ψ, ∫ s in (0 : ℝ)..(1 : ℝ), ∫ _ in (0 : ℝ)..(1 : ℝ),
          (fluxForm stdEuclideanVolumeForm B).1 (γ s Ψ')
            ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun s' ↦ γ s' Ψ') s 1,
              mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun Ψ'' ↦ γ s Ψ'') Ψ' 1])
        1 1 := by
  intro B Φ I2 σ htube D γ
  have hσ : ContMDiff I2 𝓘(ℝ, Fin 3 → ℝ) ∞ σ := by
    refine contMDiff_pi_module_iff.mpr fun i ↦ ?_; fin_cases i
    · exact contMDiff_const.add (contMDiff_apply (i := (1 : Fin 2)))
    · exact contMDiff_const
    · exact contMDiff_apply (i := (0 : Fin 2))
  have hΦ : IsVolumePreservingFlow stdEuclideanVolumeForm B Φ := isVolumePreservingFlow_yShift
  refine ⟨hΦ, ?_, ?_, ?_⟩
  · rw [returnTimeCylinderVolume_eq_eq1 hΦ hσ measurableSet_closedBall (fun _ ↦ (1 : ℝ))]
    have hσ_eq : σ = fun y ↦ (![1, 0, 0] : Fin 3 → ℝ) +
        ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 0 (y 1) +
        ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 2 (y 0) := by
      ext y i; simp only [σ, Pi.add_apply, ContinuousLinearMap.single_apply]; fin_cases i <;> simp
    have hσ_mfderiv (y : Fin 2 → ℝ) : HasMFDerivAt I2 𝓘(ℝ, Fin 3 → ℝ) σ y
        ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 0).comp (ContinuousLinearMap.proj 1) +
          (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 2).comp
            (ContinuousLinearMap.proj 0)) := by
      rw [hσ_eq]
      have h1 := HasMFDerivAt.comp (I := I2) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Fin 3 → ℝ)) y
        ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 0).hasMFDerivAt (x := y 1))
        (TauCeti.hasMFDerivAt_apply 1 y)
      have h2 := HasMFDerivAt.comp (I := I2) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Fin 3 → ℝ)) y
        ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 2).hasMFDerivAt (x := y 0))
        (TauCeti.hasMFDerivAt_apply 0 y)
      have h0 : HasMFDerivAt I2 𝓘(ℝ, Fin 3 → ℝ)
          (fun y : Fin 2 → ℝ ↦ (![1, 0, 0] : Fin 3 → ℝ) +
            ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 0 (y 1)) y
          ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 0).comp
            (ContinuousLinearMap.proj 1)) := by
        have hc := (hasMFDerivAt_const (I := I2) (I' := 𝓘(ℝ, Fin 3 → ℝ))
          (![1, 0, 0] : Fin 3 → ℝ) y).add h1
        exact (show (0 : TangentSpace I2 y →L[ℝ] Fin 3 → ℝ) +
            (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 0).comp
              (ContinuousLinearMap.proj 1) =
            (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 0).comp
              (ContinuousLinearMap.proj 1) from zero_add _) ▸ hc
      exact h0.add h2
    have hval (y : Fin 2 → ℝ) :
        (SmoothForm.mpullback σ hσ (fluxForm stdEuclideanVolumeForm B)).1 y
          ![Pi.single 0 1, Pi.single 1 1] = 1 := by
      rw [SmoothForm.mpullback_apply, fluxForm_apply, stdEuclideanVolumeForm_apply]
      have hmf := (hσ_mfderiv y).mfderiv
      have hd0 : (mfderiv I2 𝓘(ℝ, Fin 3 → ℝ) σ y (Pi.single 0 1 : TangentSpace I2 y) :
          Fin 3 → ℝ) = ![0, 0, 1] :=
        (DFunLike.congr_fun hmf (Pi.single 0 1 : TangentSpace I2 y)).trans (by
          funext i
          change ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 0)
              ((Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 1) +
            (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 2)
              ((Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 0)) i = ![0, 0, 1] i
          fin_cases i <;> simp)
      have hd1 : (mfderiv I2 𝓘(ℝ, Fin 3 → ℝ) σ y (Pi.single 1 1 : TangentSpace I2 y) :
          Fin 3 → ℝ) = ![1, 0, 0] :=
        (DFunLike.congr_fun hmf (Pi.single 1 1 : TangentSpace I2 y)).trans (by
          funext i
          change ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 0)
              ((Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 1) +
            (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 2)
              ((Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 0)) i = ![1, 0, 0] i
          fin_cases i <;> simp)
      have hB : (B (σ y) : Fin 3 → ℝ) = ![0, 1, 0] := rfl
      have hmat : (Matrix.of fun i j : Fin 3 ↦
          (Matrix.vecCons (B (σ y))
            (fun k : Fin 2 ↦ mfderiv I2 𝓘(ℝ, Fin 3 → ℝ) σ y
              (![Pi.single 0 1, Pi.single 1 1] k)) j : Fin 3 → ℝ) i) =
          Matrix.of fun i j : Fin 3 ↦ ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]] j i := by
        ext i j; fin_cases j
        · exact congrFun hB i
        · exact congrFun hd0 i
        · exact congrFun hd1 i
      exact (congrArg Matrix.det hmat).trans (by rw [Matrix.det_fin_three]; norm_num)
    simp only [hval, mul_one, setIntegral_const, smul_eq_mul, D]
  · rw [measureReal_def]
    exact ENNReal.toReal_pos
      (Metric.measure_closedBall_pos volume (0 : Fin 2 → ℝ) zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  · let n : Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
        (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯ :=
      ⟨fun _ ↦ ![1, 0, 0], contMDiff_euclid_vectorField _
        (contMDiff_const (c := (![1, 0, 0] : Fin 3 → ℝ)))⟩
    have hL0 (x : Fin 3 → ℝ) : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ⇑(stdCoordProj 0) x =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 := by
      have h : (⇑(stdCoordProj 0) : (Fin 3 → ℝ) → ℝ) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 :=
        funext (stdCoordProj_apply 0)
      rw [h]; exact (ContinuousLinearMap.proj (R := ℝ) (φ :=
        fun _ : Fin 3 ↦ ℝ) 0).hasMFDerivAt.mfderiv
    have hBΨ : (mextDerivₗ 𝓘(ℝ, Fin 3 → ℝ) 0
        (SmoothForm.ofFunction (stdCoordProj 0))).interior B = 0 := by
      ext x w; have hvec : Matrix.vecCons (B x) w = ![B x] := by ext i; fin_cases i; rfl
      rw [SmoothForm.interior_apply, mextDerivₗ_apply, SmoothForm.coe_ofFunction, hvec,
        mextDeriv_ofFunction_apply, hL0]; rfl
    have hnΨ : (mextDerivₗ 𝓘(ℝ, Fin 3 → ℝ) 0
        (SmoothForm.ofFunction (stdCoordProj 0))).interior n = SmoothForm.ofFunction 1 := by
      ext x w; have hvec : Matrix.vecCons (n x) w = ![n x] := by ext i; fin_cases i; rfl
      rw [SmoothForm.interior_apply, mextDerivₗ_apply, SmoothForm.coe_ofFunction, hvec,
        mextDeriv_ofFunction_apply, hL0, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]; rfl
    have hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin 3 → ℝ) ∞
        (fun p : ℝ × ℝ ↦ γ p.1 p.2) := by
      refine contMDiff_pi_module_iff.mpr fun i ↦ ?_; fin_cases i
      · exact contMDiff_snd
      · exact contMDiff_const
      · exact contMDiff_fst
    have heq23 := hasDerivAt_fluxShellVolume_eq23 (Module.finrank_fin_fun ℝ)
      stdEuclideanVolumeForm B n (stdCoordProj 0) hBΨ hnΨ hγ (fun s Ψ ↦ by simp [γ,
        stdCoordProj_apply])
      (T := fun _ _ ↦ (1 : ℝ)) continuous_const 1 0 1
    have hderiv : (∫ s in (0 : ℝ)..(1 : ℝ), (1 : ℝ) *
        (transverseFluxOneForm stdEuclideanVolumeForm B n).1 (γ s 1)
          ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun s' ↦ γ s' 1) s 1]) = 1 := by
      have hint (s : ℝ) : (transverseFluxOneForm stdEuclideanVolumeForm B n).1 (γ s 1)
          ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun s' ↦ γ s' 1) s 1] = 1 := by
        have hds : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun s' ↦ γ s' 1) s 1 = ![0, 0, 1] := by
          have hfun : (fun s' : ℝ ↦ γ s' 1) = fun s' ↦ (![1, 0, 0] : Fin 3 → ℝ) +
              ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 2 s' := by
            funext s'; ext i; simp only [γ, Pi.add_apply, ContinuousLinearMap.single_apply]
            fin_cases i <;> simp
          have hf : HasFDerivAt (fun s' ↦ γ s' 1)
              (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 2) s := by
            rw [hfun]
            exact (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt.const_add
              ![1, 0, 0]
          have hmf :
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun s' ↦ γ s' 1) s 1 : Fin 3 → ℝ) =
                ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 2 1 :=
            DFunLike.congr_fun hf.hasMFDerivAt.mfderiv 1
          exact hmf.trans (by
            funext i; simp only [ContinuousLinearMap.single_apply]; fin_cases i <;> simp)
        rw [transverseFluxOneForm_def, SmoothForm.interior_apply, SmoothForm.interior_apply,
          stdEuclideanVolumeForm_apply, hds]
        have hmat : (Matrix.of fun i j : Fin 3 ↦
            (Matrix.vecCons (n (γ s 1))
              (Matrix.vecCons (B (γ s 1)) ![![0, 0, 1]]) j : Fin 3 → ℝ) i) =
            Matrix.of fun i j : Fin 3 ↦ ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] j i := by
          ext i j; fin_cases j <;> rfl
        exact (congrArg Matrix.det hmat).trans (by rw [Matrix.det_fin_three]; norm_num)
      simp only [hint, mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rwa [hderiv] at heq23

/-- Intended-domain inhabitation check for Theorem 4 and Poincaré return-map convergence: on
`Fin 3 → ℝ` with `stdEuclideanVolumeForm`, constant field `B = (0, 1, 0)`, flow
`Φ_t(x) = x + (0, t, 0)`, vector potential `A^♭ = x₂ dx₀`, closed circular loop family
`γ(s, Ψ) = (Ψ sin(2π s), 0, Ψ cos(2π s))` (`L = 1`), return time `T(s, Ψ) = 2 + cos(2π s)`,
and irrational rotation Poincaré map `P(s) = s + √2`, `hasDerivAt_enclosedVolume_thm4`,
`tendsto_crossingReturnTimeAvg_eq_fluxWeighted`, and `tendsto_crossingReturnTimeAvg_fluxDeriv`
all apply jointly and evaluate explicitly to `T̄_β(1) = 2`, `Φ'(1) = 2π`, and `V'(1) = 4π`. -/
theorem nonvacuity_theorem4_poincare_example :
    let B : Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
        (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯ :=
      ⟨fun _ ↦ ![0, 1, 0], contMDiff_euclid_vectorField _
        (contMDiff_const (c := (![0, 1, 0] : Fin 3 → ℝ)))⟩
    let Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t x ↦ x + ![0, t, 0]
    let Aflat : SmoothForm 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ℝ 1 :=
      SmoothForm.wedge (SmoothForm.ofFunction (stdCoordProj 2))
        (mextDerivₗ 𝓘(ℝ, Fin 3 → ℝ) 0 (SmoothForm.ofFunction (stdCoordProj 0)))
    let γ : ℝ → ℝ → (Fin 3 → ℝ) :=
      fun s Ψ ↦ ![Ψ * Real.sin (2 * Real.pi * s), 0, Ψ * Real.cos (2 * Real.pi * s)]
    let T : ℝ → ℝ → ℝ := fun s _ ↦ 2 + Real.cos (2 * Real.pi * s)
    let P : ℝ → ℝ := fun s ↦ s + Real.sqrt 2
    ∃ (hΦ : IsVolumePreservingFlow stdEuclideanVolumeForm B Φ)
      (hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin 3 → ℝ) ∞
        (fun p : ℝ × ℝ ↦ γ p.1 p.2)),
      HasDerivAt (fun Ψ ↦ flowTubeShellVolume hΦ hγ T 1 0 Ψ) (4 * Real.pi) 1 ∧
      deriv (loopMagneticFlux Aflat γ 1) 1 = 2 * Real.pi ∧
      fluxWeightedReturnTimeAvg stdEuclideanVolumeForm B γ T 1 1 = 2 ∧
      Tendsto (fun N ↦ crossingReturnTimeAvg P (fun s ↦ T s 1) N 0) atTop (𝓝 2) ∧
      Tendsto (fun N ↦ crossingReturnTimeAvg P (fun s ↦ T s 1) N 0 *
        deriv (loopMagneticFlux Aflat γ 1) 1) atTop
        (𝓝 (deriv (fun Ψ ↦ flowTubeShellVolume hΦ hγ T 1 0 Ψ) 1)) := by
  intro B Φ Aflat γ T P
  have hΦ : IsVolumePreservingFlow stdEuclideanVolumeForm B Φ := isVolumePreservingFlow_yShift
  have hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun p : ℝ × ℝ ↦ γ p.1 p.2) := by
    refine contMDiff_pi_module_iff.mpr fun i ↦ ?_; fin_cases i
    · exact contMDiff_snd.mul
        ((Real.contDiff_sin (n := ∞)).contMDiff.comp (contMDiff_const.mul contMDiff_fst))
    · exact contMDiff_const
    · exact contMDiff_snd.mul
        ((Real.contDiff_cos (n := ∞)).contMDiff.comp (contMDiff_const.mul contMDiff_fst))
  have hβ : fluxForm stdEuclideanVolumeForm B = mextDerivₗ 𝓘(ℝ, Fin 3 → ℝ) 1 Aflat := by
    ext x v
    rw [fluxForm_apply, stdEuclideanVolumeForm_apply, mextDerivₗ_apply]
    dsimp only [Aflat]
    rw [SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply]
    have hd2 : mextDeriv (mextDerivₗ 𝓘(ℝ, Fin 3 → ℝ) 0
        (SmoothForm.ofFunction (stdCoordProj 0))).1 = 0 := by
      rw [← mextDerivₗ_apply (I := 𝓘(ℝ, Fin 3 → ℝ)) 1]
      exact congrArg Subtype.val (LinearMap.congr_fun
        (mextDerivₗ_comp_mextDerivₗ 𝓘(ℝ, Fin 3 → ℝ) 0) (SmoothForm.ofFunction (stdCoordProj 0)))
    have hzero (η : RoughForm 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ℝ 2) (hη : η = 0)
        (f : Fin 2 → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
        (RoughForm.wedge (SmoothForm.ofFunction (stdCoordProj 2)).1 η x) f = 0 := by
      subst hη; rw [RoughForm.wedge_zero_right]; rfl
    rw [hzero _ hd2, smul_zero, add_zero]
    have hvcast : (v ∘ Fin.cast (show 0 + 1 + 1 = 0 + 1 + 1 by omega)) = v := rfl
    have hdx2 : mextDeriv (SmoothForm.ofFunction (stdCoordProj 2)).1 =
        (mextDerivₗ 𝓘(ℝ, Fin 3 → ℝ) 0 (SmoothForm.ofFunction (stdCoordProj 2))).1 :=
      (mextDerivₗ_apply (I := 𝓘(ℝ, Fin 3 → ℝ)) 0 _).symm
    rw [hvcast, hdx2, ← SmoothForm.coe_wedge, wedge_one_one_apply]
    have hproj (k : Fin 3) (y : Fin 3 → ℝ) (w : Fin 1 → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) :
        (mextDerivₗ 𝓘(ℝ, Fin 3 → ℝ) 0 (SmoothForm.ofFunction (stdCoordProj k))).1 y w =
          (w 0 : Fin 3 → ℝ) k := by
      have hw : w = ![w 0] := by ext i; fin_cases i; rfl
      rw [hw, mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply]
      have h : (⇑(stdCoordProj k) : (Fin 3 → ℝ) → ℝ) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k :=
        funext (stdCoordProj_apply k)
      rw [h, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasMFDerivAt.mfderiv]
      rfl
    rw [hproj 2 x ![v 0], hproj 0 x ![v 1], hproj 2 x ![v 1], hproj 0 x ![v 0]]
    let w₀ : Fin 3 → ℝ := v 0
    let w₁ : Fin 3 → ℝ := v 1
    have hmat : (Matrix.of fun i j : Fin 3 ↦
        (Matrix.vecCons (B x) v j : Fin 3 → ℝ) i) =
        Matrix.of fun i j : Fin 3 ↦ ![![0, 1, 0], w₀, w₁] j i := by
      ext i j; fin_cases j <;> rfl
    refine (congrArg Matrix.det hmat).trans ?_
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    change 0 * w₀ 1 * w₁ 2 - 0 * w₁ 1 * w₀ 2 - w₀ 0 * 1 * w₁ 2 + w₀ 0 * w₁ 1 * 0 +
      w₁ 0 * 1 * w₀ 2 - w₁ 0 * w₀ 1 * 0 = w₀ 2 * w₁ 0 - w₁ 2 * w₀ 0
    ring
  have hclosed : ∀ Ψ : ℝ, γ 1 Ψ = γ 0 Ψ := fun Ψ ↦ by ext i; fin_cases i <;> simp [γ]
  have hdΨ (s Ψ : ℝ) :
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun Ψ' ↦ γ s Ψ') Ψ 1 : Fin 3 → ℝ) =
        ![Real.sin (2 * Real.pi * s), 0, Real.cos (2 * Real.pi * s)] := by
    let u : Fin 3 → ℝ := ![Real.sin (2 * Real.pi * s), 0, Real.cos (2 * Real.pi * s)]
    have hfun : (fun Ψ' ↦ γ s Ψ') = fun Ψ' : ℝ ↦ Ψ' • u := by
      ext Ψ' i; fin_cases i <;> simp [γ, u]
    have hf : HasDerivAt (fun Ψ' ↦ γ s Ψ') u Ψ := by
      simpa [hfun] using (hasDerivAt_id Ψ).smul_const u
    exact (DFunLike.congr_fun hf.hasFDerivAt.hasMFDerivAt.mfderiv 1).trans (by
      change (ContinuousLinearMap.toSpanSingleton ℝ u 1 : Fin 3 → ℝ) = u
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul])
  have hds (s Ψ : ℝ) :
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun s' ↦ γ s' Ψ) s 1 : Fin 3 → ℝ) =
        ![2 * Real.pi * Ψ * Real.cos (2 * Real.pi * s), 0,
          -(2 * Real.pi * Ψ * Real.sin (2 * Real.pi * s))] := by
    have hs1 : HasDerivAt (fun s' ↦ Ψ * Real.sin (2 * Real.pi * s'))
        (2 * Real.pi * Ψ * Real.cos (2 * Real.pi * s)) s :=
      ((((hasDerivAt_id s).const_mul (2 * Real.pi)).sin).const_mul Ψ).congr_deriv (by simp; ring)
    have hs2 : HasDerivAt (fun s' ↦ Ψ * Real.cos (2 * Real.pi * s'))
        (-(2 * Real.pi * Ψ * Real.sin (2 * Real.pi * s))) s :=
      ((((hasDerivAt_id s).const_mul (2 * Real.pi)).cos).const_mul Ψ).congr_deriv (by simp; ring)
    have hfun : (fun s' ↦ γ s' Ψ) =
        (fun s' ↦ (Ψ * Real.sin (2 * Real.pi * s')) • (![1, 0, 0] : Fin 3 → ℝ)) +
          (fun s' ↦ (Ψ * Real.cos (2 * Real.pi * s')) • (![0, 0, 1] : Fin 3 → ℝ)) := by
      ext s' i; fin_cases i <;> simp [γ]
    let w : Fin 3 → ℝ :=
      (2 * Real.pi * Ψ * Real.cos (2 * Real.pi * s)) • (![1, 0, 0] : Fin 3 → ℝ) +
        (-(2 * Real.pi * Ψ * Real.sin (2 * Real.pi * s))) • (![0, 0, 1] : Fin 3 → ℝ)
    have htot : HasDerivAt (fun s' ↦ γ s' Ψ) w s := by
      rw [hfun]; exact (hs1.smul_const (![1, 0, 0] : Fin 3 → ℝ)).add
        (hs2.smul_const (![0, 0, 1] : Fin 3 → ℝ))
    exact (DFunLike.congr_fun htot.hasFDerivAt.hasMFDerivAt.mfderiv 1).trans (by
      change (ContinuousLinearMap.toSpanSingleton ℝ w 1 : Fin 3 → ℝ) = _
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      funext i; fin_cases i <;> simp [w])
  have hν1 (s : ℝ) :
      (fluxForm stdEuclideanVolumeForm B).1 (γ s 1)
        ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun Ψ' ↦ γ s Ψ') 1 1,
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun s' ↦ γ s' 1) s 1] = 2 * Real.pi := by
    rw [fluxForm_apply, stdEuclideanVolumeForm_apply]
    have hmat : (Matrix.of fun i j : Fin 3 ↦
        (Matrix.vecCons (B (γ s 1))
          ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun Ψ' ↦ γ s Ψ') 1 1,
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun s' ↦ γ s' 1) s 1] j : Fin 3 → ℝ) i) =
        Matrix.of fun i j : Fin 3 ↦
          ![![0, 1, 0],
            ![Real.sin (2 * Real.pi * s), 0, Real.cos (2 * Real.pi * s)],
            ![2 * Real.pi * Real.cos (2 * Real.pi * s), 0,
              -(2 * Real.pi * Real.sin (2 * Real.pi * s))]] j i := by
      ext i j; fin_cases j
      · rfl
      · exact congrFun (hdΨ s 1) i
      · exact (congrFun (hds s 1) i).trans (by
          change ![(2 * Real.pi * 1 * Real.cos (2 * Real.pi * s)), 0,
            -(2 * Real.pi * 1 * Real.sin (2 * Real.pi * s))] i =
            ![2 * Real.pi * Real.cos (2 * Real.pi * s), 0,
              -(2 * Real.pi * Real.sin (2 * Real.pi * s))] i
          fin_cases i <;> simp)
    refine (congrArg Matrix.det hmat).trans ?_
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    have htrig := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    linear_combination 2 * Real.pi * htrig
  have hconst_int : (∫ _ : ℝ in (0 : ℝ)..1, (2 * Real.pi : ℝ)) = 2 * Real.pi := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  have hdΦ_eq : deriv (loopMagneticFlux Aflat γ 1) 1 = 2 * Real.pi := by
    rw [(hasDerivAt_loopMagneticFlux hβ hγ hclosed 1).deriv]; simp_rw [hν1]; exact hconst_int
  have hcos_int : (∫ s in (0 : ℝ)..1, Real.cos (2 * Real.pi * s)) = 0 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u ↦ Real.sin (2 * Real.pi * u) / (2 * Real.pi))
          (Real.cos (2 * Real.pi * s)) s := fun s _ ↦
      ((((hasDerivAt_id s).const_mul (2 * Real.pi)).sin).div_const (2 * Real.pi)).congr_deriv
        (by simp [Real.two_pi_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    simp
  have havg_eq : fluxWeightedReturnTimeAvg stdEuclideanVolumeForm B γ T 1 1 = 2 := by
    rw [fluxWeightedReturnTimeAvg_def]
    have hnum : (∫ s in (0 : ℝ)..1, T s 1 * (fluxForm stdEuclideanVolumeForm B).1 (γ s 1)
        ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun Ψ' ↦ γ s Ψ') 1 1,
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun s' ↦ γ s' 1) s 1]) = 2 * (2 * Real.pi) := by
      simp_rw [hν1, intervalIntegral.integral_mul_const (r := 2 * Real.pi) (f := fun s ↦ T s 1)]
      have hadd : (∫ s in (0 : ℝ)..1, (2 : ℝ) + Real.cos (2 * Real.pi * s)) =
          (∫ _ : ℝ in (0 : ℝ)..1, (2 : ℝ)) + ∫ s in (0 : ℝ)..1, Real.cos (2 * Real.pi * s) :=
        intervalIntegral.integral_add intervalIntegrable_const
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
      have hT_int : (∫ s in (0 : ℝ)..1, T s 1) = 2 := by
        change (∫ s in (0 : ℝ)..1, (2 : ℝ) + Real.cos (2 * Real.pi * s)) = 2
        rw [hadd, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, hcos_int,
          add_zero]
      rw [hT_int]
    have hden : (∫ s in (0 : ℝ)..1, (fluxForm stdEuclideanVolumeForm B).1 (γ s 1)
        ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun Ψ' ↦ γ s Ψ') 1 1,
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun s' ↦ γ s' 1) s 1]) = 2 * Real.pi := by
      simp_rw [hν1]; exact hconst_int
    rw [hnum, hden, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
  have hT_cont : Continuous fun p : ℝ × ℝ ↦ T p.1 p.2 :=
    continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_fst))
  have hT_per : ∀ s : ℝ, T (s + 1) 1 = T s 1 := fun s ↦ by
    dsimp [T]; rw [mul_add, mul_one, Real.cos_add_two_pi]
  have hh_deriv : ∀ s : ℝ, HasDerivAt id ((fluxForm stdEuclideanVolumeForm B).1 (γ s 1)
      ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun Ψ' ↦ γ s Ψ') 1 1,
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun s' ↦ γ s' 1) s 1] /
      deriv (loopMagneticFlux Aflat γ 1) 1) s := fun s ↦ by
    rw [hν1, hdΦ_eq, div_self Real.two_pi_pos.ne']; exact hasDerivAt_id s
  have hν_pos : ∀ s : ℝ, 0 < (fluxForm stdEuclideanVolumeForm B).1 (γ s 1)
      ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun Ψ' ↦ γ s Ψ') 1 1,
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun s' ↦ γ s' 1) s 1] := fun s ↦ by
    rw [hν1]; exact Real.two_pi_pos
  have hΦ_pos : 0 < deriv (loopMagneticFlux Aflat γ 1) 1 := by rw [hdΦ_eq]; exact Real.two_pi_pos
  have hthm4 := hasDerivAt_enclosedVolume_thm4 hΦ hβ hγ hclosed hT_cont 0 1 hΦ_pos.ne'
  rw [havg_eq, hdΦ_eq, show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring] at hthm4
  have hweyl := tendsto_crossingReturnTimeAvg_eq_fluxWeighted hβ hγ zero_lt_one hclosed hT_cont
    hT_per hΦ_pos (h := id) (α := Real.sqrt 2) rfl rfl (fun _ ↦ rfl) hh_deriv hν_pos
    (fun _ ↦ rfl) irrational_sqrt_two 0
  rw [havg_eq] at hweyl
  have hflux := tendsto_crossingReturnTimeAvg_fluxDeriv hΦ hβ hγ zero_lt_one hclosed hT_cont 0
    hT_per hΦ_pos (h := id) (α := Real.sqrt 2) rfl rfl (fun _ ↦ rfl) hh_deriv hν_pos
    (fun _ ↦ rfl) irrational_sqrt_two 0
  exact ⟨hΦ, hγ, hthm4, hdΦ_eq, havg_eq, hweyl, hflux⟩

end NonVacuity

end Papers.arxiv_2510_01957

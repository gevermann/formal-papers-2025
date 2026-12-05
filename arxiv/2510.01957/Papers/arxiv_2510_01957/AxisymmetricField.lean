module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Martinez-del-Rio, Robert S. MacKay,
   "Numerical tests of formulae for volume enclosed by flux surfaces of integrable magnetic
   fields", arXiv:2510.01957 (v2), https://arxiv.org/abs/2510.01957, DOI:
   https://doi.org/10.3390/math13233772. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2510_01957.Defs

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Axisymmetric Tokamak Magnetic Field Model (Sections 3.1 & 4.1)

Formalizes the analytical axisymmetric tokamak magnetic field of Section 3.1 (adapted from Burby,
Hirvijoki, and Leok), its genuine `IsQuasisymmetric` structure on the open cylindrical half-space
`R > 0`, and its exact enclosed volume, fieldline return-time, and contour-discretization
identities from Section 4.1 of David Martinez-del-Rio and Robert S. MacKay, *Numerical tests of
formulae for volume enclosed by flux surfaces of integrable magnetic fields* (`arXiv:2510.01957v2`).
-/

public section

namespace Papers.arxiv_2510_01957

open Bundle Filter Manifold MeasureTheory Module Real Set TauCeti VectorField intervalIntegral
open scoped ContDiff Manifold Topology

/-! ### Field, Flux Function, Volume Form, Symmetry, and Magnetic Axis -/

/-- Contravariant components `(B^R, B^φ, B^z) = (-z/R, C/R², (R - 1)/R)` (Eq. (6)). -/
noncomputable def axisymField (C : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-x 2 / x 0, C / (x 0 ^ 2), (x 0 - 1) / x 0]

/-- Radial component `B^R = -z / R`. -/
@[simp, grind =]
theorem axisymField_zero (C : ℝ) (x : Fin 3 → ℝ) : axisymField C x 0 = -x 2 / x 0 := by rfl

/-- Toroidal component `B^φ = C / R²`. -/
@[simp, grind =]
theorem axisymField_one (C : ℝ) (x : Fin 3 → ℝ) : axisymField C x 1 = C / (x 0 ^ 2) := by rfl

/-- Vertical component `B^z = (R - 1) / R`. -/
@[simp, grind =]
theorem axisymField_two (C : ℝ) (x : Fin 3 → ℝ) : axisymField C x 2 = (x 0 - 1) / x 0 := by rfl

/-- Flux label function `Ψ(R, φ, z) = ((R - 1)² + z²) / 2` (Eq. (7)). -/
noncomputable def axisymFlux (x : Fin 3 → ℝ) : ℝ := ((x 0 - 1) ^ 2 + x 2 ^ 2) / 2

/-- Definitional equation for `axisymFlux`. -/
theorem axisymFlux_def (x : Fin 3 → ℝ) : axisymFlux x = ((x 0 - 1) ^ 2 + x 2 ^ 2) / 2 := by rfl

/-- Axisymmetric rotational symmetry vector field `u = ∂_φ = (0, 1, 0)`. -/
def axisymSymmetry : Fin 3 → ℝ := ![0, 1, 0]

/-- Cylindrical volume 3-form `Ω = R dR ∧ dφ ∧ dz` evaluated on `(v₀, v₁, v₂)`. -/
noncomputable def axisymVolumeEval (x : Fin 3 → ℝ) (v₀ v₁ v₂ : Fin 3 → ℝ) : ℝ :=
  x 0 * Matrix.det (Matrix.of ![v₀, v₁, v₂])

/-- Cylindrical divergence `R⁻¹ ∂_R(R B^R) + ∂_φ B^φ + ∂_z B^z` vanishes (`R ≠ 0`). -/
theorem axisymField_div_eq_zero (C R φ z : ℝ) (hR : R ≠ 0) :
    (deriv (fun R' ↦ R' * axisymField C ![R', φ, z] 0) R) / R +
      deriv (fun φ' ↦ axisymField C ![R, φ', z] 1) φ +
      deriv (fun z' ↦ axisymField C ![R, φ, z'] 2) z = 0 := by
  have h1 : (fun R' ↦ R' * axisymField C ![R', φ, z] 0) =ᶠ[nhds R] fun _ ↦ -z := by
    filter_upwards [eventually_ne_nhds hR] with R' hR'; simp [axisymField_zero]; field_simp [hR']
  have h2 : (fun φ' ↦ axisymField C ![R, φ', z] 1) = fun _ ↦ C / (R ^ 2) := rfl
  have h3 : (fun z' ↦ axisymField C ![R, φ, z'] 2) = fun _ ↦ (R - 1) / R := rfl
  rw [h1.deriv_eq, h2, h3]; simp

/-- Tangency to flux surfaces: `B · ∇Ψ = 0` for `R ≠ 0`. -/
theorem axisymField_dot_grad_flux_eq_zero (C R φ z : ℝ) (hR : R ≠ 0) :
    axisymField C ![R, φ, z] 0 * deriv (fun R' ↦ axisymFlux ![R', φ, z]) R +
      axisymField C ![R, φ, z] 1 * deriv (fun φ' ↦ axisymFlux ![R, φ', z]) φ +
      axisymField C ![R, φ, z] 2 * deriv (fun z' ↦ axisymFlux ![R, φ, z']) z = 0 := by
  have hdR : HasDerivAt (fun R' ↦ axisymFlux ![R', φ, z]) (R - 1) R :=
    (((hasDerivAt_id R).sub_const 1).pow 2 |>.add_const (z ^ 2) |>.div_const 2).congr_deriv
      (by simp)
  have hdφ : deriv (fun φ' ↦ axisymFlux ![R, φ', z]) φ = 0 :=
    deriv_const φ (((R - 1) ^ 2 + z ^ 2) / 2)
  have hdz : HasDerivAt (fun z' ↦ axisymFlux ![R, φ, z']) z z :=
    (((hasDerivAt_id z).pow 2).const_add ((R - 1) ^ 2) |>.div_const 2).congr_deriv (by simp)
  rw [hdR.deriv, hdφ, hdz.deriv]
  simp only [axisymField_zero, axisymField_one, axisymField_two, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp [hR]; ring

/-- Hamiltonian identity `ι_u β = dΨ` (`Ω(u, B, δx) = dΨ(δx)`) for `u = ∂_φ` and `R ≠ 0`. -/
theorem axisymField_interior_symmetry_eq_deriv_flux (C R φ z : ℝ) (hR : R ≠ 0)
    (δx : Fin 3 → ℝ) :
    axisymVolumeEval ![R, φ, z] axisymSymmetry (axisymField C ![R, φ, z]) δx =
      (R - 1) * δx 0 + z * δx 2 := by
  dsimp [axisymVolumeEval, axisymSymmetry, axisymField]
  rw [Matrix.det_fin_three]; simp; field_simp [hR]; ring

/-- Covariant components `(B_R, B_φ, B_z) = (B^R, R² B^φ, B^z)` are independent of `φ`. -/
theorem axisymField_covariant_phi_independent (C R φ₁ φ₂ z : ℝ) :
    axisymField C ![R, φ₁, z] 0 = axisymField C ![R, φ₂, z] 0 ∧
      R ^ 2 * axisymField C ![R, φ₁, z] 1 = R ^ 2 * axisymField C ![R, φ₂, z] 1 ∧
      axisymField C ![R, φ₁, z] 2 = axisymField C ![R, φ₂, z] 2 := by simp [axisymField]

/-- Poloidal flux 2-form restriction `β_P = Ω(B, ∂_R, ∂_z) = -C / R` on `φ = const` (Eq. (21)). -/
theorem axisymPoloidalFluxCoeff (C R φ z : ℝ) (hR : R ≠ 0) :
    axisymVolumeEval ![R, φ, z] (axisymField C ![R, φ, z]) ![1, 0, 0] ![0, 0, 1] = -C / R := by
  dsimp [axisymVolumeEval, axisymField]; rw [Matrix.det_fin_three]; simp; field_simp [hR]

/-- Magnetic axis (`R = 1, z = 0`, Section 3.1): `Ψ(1, φ, 0) = 0`,
`B(1, φ, 0) = (0, C, 0)`, and `t ↦ (1, φ₀ + C t, 0)` is an integral curve on `Ψ = 0`. -/
theorem axisymField_magneticAxis (C φ₀ : ℝ) :
    (∀ φ : ℝ, axisymFlux ![1, φ, 0] = 0 ∧ axisymField C ![1, φ, 0] = ![0, C, 0]) ∧
      ∀ t : ℝ,
        axisymFlux ![1, φ₀ + C * t, 0] = 0 ∧
        HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) (axisymField C ![1, φ₀ + C * t, 0] 0) t ∧
        HasDerivAt (fun s : ℝ ↦ φ₀ + C * s) (axisymField C ![1, φ₀ + C * t, 0] 1) t ∧
        HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (axisymField C ![1, φ₀ + C * t, 0] 2) t :=
  ⟨fun φ ↦ by simp [axisymFlux, axisymField], fun t ↦ ⟨by simp [axisymFlux],
    by simpa [axisymField] using hasDerivAt_const t (1 : ℝ),
    by simpa [axisymField] using ((hasDerivAt_id t).const_mul C).const_add φ₀,
    by simpa [axisymField] using hasDerivAt_const t (0 : ℝ)⟩⟩

/-! ### Genuine Quasisymmetry on the Open Cylindrical Half-Space `R > 0` -/

/-- Open cylindrical half-space `{x = (R, φ, z) ∈ ℝ³ | R > 0}` (Section 3.1). -/
def axisymOpenSet : TopologicalSpace.Opens (Fin 3 → ℝ) :=
  ⟨{x : Fin 3 → ℝ | 0 < x 0}, isOpen_lt continuous_const (continuous_apply 0)⟩

/-- Smooth open submanifold `R > 0` in cylindrical coordinates `(R, φ, z)`. -/
abbrev AxisymDomain := axisymOpenSet

/-- Smooth `i`-th coordinate function on `AxisymDomain`. -/
noncomputable def axisymCoord (i : Fin 3) : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), AxisymDomain; ℝ⟯ :=
  ⟨fun x : AxisymDomain ↦ x.1 i,
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contMDiff.comp
      contMDiff_subtype_val)⟩

/-- Pointwise evaluation of `axisymCoord i`. -/
@[simp]
theorem axisymCoord_apply (i : Fin 3) (x : AxisymDomain) : axisymCoord i x = x.1 i := by rfl

private theorem extChartAt_axisym_symm_coe (x : AxisymDomain) {z : Fin 3 → ℝ} (hz : 0 < z 0) :
    ((extChartAt 𝓘(ℝ, Fin 3 → ℝ) x).symm z).1 = z := by
  have hne : Nonempty axisymOpenSet := ⟨x⟩
  have htar : z ∈ ((chartAt (Fin 3 → ℝ) x.1).subtypeRestr hne).target :=
    ⟨mem_univ z, ⟨⟨z, hz⟩, mem_univ _, rfl⟩⟩
  simpa [extChartAt, TopologicalSpace.Opens.chartAt_eq] using
    OpenPartialHomeomorph.subtypeRestr_symm_apply (e := chartAt (Fin 3 → ℝ) x.1) hne htar

private theorem mfderiv_axisymCoord (i : Fin 3) (x : AxisymDomain)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ⇑(axisymCoord i) x v = (v : Fin 3 → ℝ) i := by
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hcomp := mfderiv_comp x ((L.contMDiff (n := ∞)).mdifferentiable (by norm_num) x.1)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by norm_num) x)
  change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) (L ∘ Subtype.val) x v = L (v : Fin 3 → ℝ)
  rw [hcomp, ContinuousLinearMap.comp_apply, (L.hasMFDerivAt (x := x.1)).mfderiv,
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  rfl

/-- Cylindrical volume 3-form `Ω = R dR ∧ dφ ∧ dz` on `AxisymDomain`. -/
noncomputable def axisymCylVolumeForm : SmoothForm 𝓘(ℝ, Fin 3 → ℝ) AxisymDomain ℝ 3 :=
  axisymCoord 0 • SmoothForm.wedge
    (SmoothForm.wedge
      (mextDerivₗ 𝓘(ℝ, Fin 3 → ℝ) 0 (SmoothForm.ofFunction (axisymCoord 0)))
      (mextDerivₗ 𝓘(ℝ, Fin 3 → ℝ) 0 (SmoothForm.ofFunction (axisymCoord 1))))
    (mextDerivₗ 𝓘(ℝ, Fin 3 → ℝ) 0 (SmoothForm.ofFunction (axisymCoord 2)))

private theorem wedge_one_one_apply (α η : SmoothForm 𝓘(ℝ, Fin 3 → ℝ) AxisymDomain ℝ 1)
    (x : AxisymDomain) (v : Fin 2 → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    (SmoothForm.wedge α η).1 x v =
      α.1 x ![v 0] * η.1 x ![v 1] - α.1 x ![v 1] * η.1 x ![v 0] := by
  rw [SmoothForm.wedge_apply, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_one]
  have h1 (f : Fin 1 → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) : f = ![f 0] := by ext i; fin_cases i; rfl
  simp [h1, Equiv.Perm.decomposeFin_symm_apply_zero, smul_eq_mul]; ring

private theorem wedge_one_one_one_apply
    (θ₀ θ₁ θ₂ : SmoothForm 𝓘(ℝ, Fin 3 → ℝ) AxisymDomain ℝ 1)
    (x : AxisymDomain) (v : Fin 3 → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    (SmoothForm.wedge (SmoothForm.wedge θ₀ θ₁) θ₂).1 x v =
      θ₀.1 x ![v 0] * θ₁.1 x ![v 1] * θ₂.1 x ![v 2] -
      θ₀.1 x ![v 0] * θ₁.1 x ![v 2] * θ₂.1 x ![v 1] -
      θ₀.1 x ![v 1] * θ₁.1 x ![v 0] * θ₂.1 x ![v 2] +
      θ₀.1 x ![v 1] * θ₁.1 x ![v 2] * θ₂.1 x ![v 0] +
      θ₀.1 x ![v 2] * θ₁.1 x ![v 0] * θ₂.1 x ![v 1] -
      θ₀.1 x ![v 2] * θ₁.1 x ![v 1] * θ₂.1 x ![v 0] := by
  have hw11 := wedge_one_one_apply θ₀ θ₁ x
  rw [SmoothForm.wedge_apply, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_one]
  have h2 (f : Fin 2 → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) : f = ![f 0, f 1] := by
    ext i; fin_cases i <;> rfl
  have h1 (f : Fin 1 → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) : f = ![f 0] := by ext i; fin_cases i; rfl
  have hb1 (a : Fin 3) (σ : Equiv.Perm (Fin 2)) :
      Equiv.Perm.decomposeFin.symm (a, σ) 1 = (Equiv.swap 0 a) (σ 0).succ :=
    Equiv.Perm.decomposeFin_symm_apply_succ σ a 0
  have hb2 (a : Fin 3) (σ : Equiv.Perm (Fin 2)) :
      Equiv.Perm.decomposeFin.symm (a, σ) 2 = (Equiv.swap 0 a) (σ 1).succ :=
    Equiv.Perm.decomposeFin_symm_apply_succ σ a 1
  have hsw01 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := rfl
  have hsw02 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := rfl
  simp [h2, h1, hw11, Equiv.Perm.decomposeFin_symm_apply_zero, hb1, hb2, hsw01, hsw02,
    smul_eq_mul]; ring

/-- Pointwise evaluation of `axisymCylVolumeForm`. -/
theorem axisymCylVolumeForm_apply (x : AxisymDomain)
    (v : Fin 3 → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    axisymCylVolumeForm.1 x v =
      x.1 0 * Matrix.det (Matrix.of fun i j : Fin 3 ↦ (v j : Fin 3 → ℝ) i) := by
  rw [axisymCylVolumeForm, SmoothForm.smul_contMDiffMap_apply, axisymCoord_apply,
    wedge_one_one_one_apply]
  simp only [mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply,
    mfderiv_axisymCoord, Matrix.det_fin_three, Matrix.of_apply, smul_eq_mul]

private noncomputable def cylInnerCLM (R : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ v 0 * w 0 + R ^ 2 * (v 1 * w 1) + v 2 * w 2
          map_add' := fun w₁ w₂ ↦ by simp only [Pi.add_apply]; ring
          map_smul' := fun r w ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun v₁ v₂ ↦ by ext w; simp only [LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, add_apply, Pi.add_apply]; ring
      map_smul' := fun r v ↦ by
        ext w; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]; ring }

private theorem contDiff_cylInnerCLM : ContDiff ℝ ∞ cylInnerCLM := by
  let _ : NormedAddCommGroup ((Fin 3 → ℝ) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ ((Fin 3 → ℝ) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let M : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ v 1 * w 1
          map_add' := fun w₁ w₂ ↦ by simp only [Pi.add_apply]; ring
          map_smul' := fun r w ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun v₁ v₂ ↦ by ext w; simp only [LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, add_apply, Pi.add_apply]; ring
      map_smul' := fun r v ↦ by
        ext w; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]; ring }
  let L : ℝ →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSpanSingleton ℝ M
  have heq : cylInnerCLM = fun R : ℝ ↦ cylInnerCLM 0 + L (R ^ 2) := by
    ext R v w; simp only [L, M, ContinuousLinearMap.toSpanSingleton_apply, cylInnerCLM,
      add_apply, smul_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul]; ring
  rw [heq]; exact contDiff_const.add (L.contDiff.comp (contDiff_id.pow 2))

/-- Cylindrical Riemannian metric `g = dR² + R² dφ² + dz²` on `AxisymDomain`. -/
noncomputable def axisymCylMetric :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin 3 → ℝ) ∞ (Fin 3 → ℝ)
      (fun x : AxisymDomain ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) where
  inner x := cylInnerCLM (x.1 0)
  symm x v w := by
    let u : Fin 3 → ℝ := v; let z : Fin 3 → ℝ := w
    change u 0 * z 0 + (x.1 0) ^ 2 * (u 1 * z 1) + u 2 * z 2 =
      z 0 * u 0 + (x.1 0) ^ 2 * (z 1 * u 1) + z 2 * u 2; ring
  pos x v hv := by
    let u : Fin 3 → ℝ := v
    change 0 < u 0 * u 0 + (x.1 0) ^ 2 * (u 1 * u 1) + u 2 * u 2
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    fin_cases i <;> dsimp at hi <;>
      nlinarith [mul_self_pos.mpr hi, mul_pos (sq_pos_of_pos x.2) (mul_self_pos.mpr hi),
        mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2)]
  isVonNBounded x := by
    set B : ℝ := max 1 (x.1 0)⁻¹
    refine (NormedSpace.isVonNBounded_ball (𝕜 := ℝ) (E := Fin 3 → ℝ) B).subset fun v hv ↦ ?_
    let u : Fin 3 → ℝ := v
    change u 0 * u 0 + (x.1 0) ^ 2 * (u 1 * u 1) + u 2 * u 2 < 1 at hv
    have hR0 : 0 < x.1 0 := x.2
    have h0 : |u 0| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one, sq]; nlinarith [mul_self_nonneg (u 1), mul_self_nonneg (u 2)]
    have h2 : |u 2| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one, sq]; nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1)]
    have h1 : |u 1| < (x.1 0)⁻¹ := by
      have habs : |x.1 0 * u 1| < 1 := by
        rw [← sq_lt_one_iff_abs_lt_one]; nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 2)]
      rw [abs_mul, abs_of_pos hR0] at habs
      simpa [hR0.ne'] using mul_lt_mul_of_pos_left habs (inv_pos.mpr hR0)
    change u ∈ Metric.ball (0 : Fin 3 → ℝ) B
    rw [Metric.mem_ball, dist_zero_right,
      pi_norm_lt_iff (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    intro i; fin_cases i
    · exact lt_of_lt_of_le h0 (le_max_left _ _)
    · exact lt_of_lt_of_le h1 (le_max_right _ _)
    · exact lt_of_lt_of_le h2 (le_max_left _ _)
  contMDiff x₀ := by
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    let g₀ : ∀ y : AxisymDomain, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y →L[ℝ] ℝ := fun y ↦ cylInnerCLM (y.1 0)
    have htriv : trivializationAt ℝ (fun _ : AxisymDomain ↦ ℝ) x₀ =
        Bundle.Trivial.trivialization AxisymDomain ℝ :=
      Bundle.Trivial.eq_trivialization AxisymDomain ℝ _
    have hin : (fun x : AxisymDomain ↦ ContinuousLinearMap.inCoordinates
        (Fin 3 → ℝ) (TangentSpace 𝓘(ℝ, Fin 3 → ℝ))
        ((Fin 3 → ℝ) →L[ℝ] ℝ) (fun y : AxisymDomain ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y →L[ℝ] ℝ)
        x₀ x x₀ x (g₀ x)) =ᶠ[𝓝 x₀] fun x ↦ cylInnerCLM (x.1 0) := by
      filter_upwards [
        (trivializationAt (Fin 3 → ℝ) (TangentSpace 𝓘(ℝ, Fin 3 → ℝ)) x₀).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt (Fin 3 → ℝ) (TangentSpace 𝓘(ℝ, Fin 3 → ℝ)) x₀),
        TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
          (I := 𝓘(ℝ, Fin 3 → ℝ)) x₀] with x hx hsymm
      have hxr : x ∈ (trivializationAt ℝ (fun _ : AxisymDomain ↦ ℝ) x₀).baseSet := by
        rw [htriv]; trivial
      have hsymm_eq (u : Fin 3 → ℝ) :
          (trivializationAt (Fin 3 → ℝ) (TangentSpace 𝓘(ℝ, Fin 3 → ℝ)) x₀).symm x u =
            (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm u := by
        have h := hsymm u
        rw [TangentBundle.symmL_model_space, Bundle.Trivialization.symmL_apply _ hx,
          TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at h
        exact (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).injective h
      ext v w
      rw [inCoordinates_apply_eq₂ hx hx hxr, Trivialization.coe_linearMapAt_of_mem _ hxr,
        hsymm_eq v, hsymm_eq w]
      simp only [htriv, Bundle.Trivial.trivialization_apply, g₀]; rfl
    exact (contDiff_cylInnerCLM.contMDiff.comp (axisymCoord 0).contMDiff x₀).congr_of_eventuallyEq
      hin

/-- Pointwise inner product formula for `axisymCylMetric`. -/
@[simp]
theorem axisymCylMetric_inner (x : AxisymDomain)
    (v w : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    axisymCylMetric.inner x v w =
      (v : Fin 3 → ℝ) 0 * (w : Fin 3 → ℝ) 0 +
        (x.1 0) ^ 2 * ((v : Fin 3 → ℝ) 1 * (w : Fin 3 → ℝ) 1) +
        (v : Fin 3 → ℝ) 2 * (w : Fin 3 → ℝ) 2 := by rfl

private theorem contMDiff_axisymDomain_vectorField
    (s : ∀ x : AxisymDomain, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x)
    (hs : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun x ↦ (s x : Fin 3 → ℝ))) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) ∞
      (fun x ↦ Bundle.TotalSpace.mk (F := Fin 3 → ℝ) x (s x)) := by
  intro x₀; rw [Bundle.contMDiffAt_section_iff]
  have hev : (fun x : AxisymDomain ↦
      (trivializationAt (Fin 3 → ℝ) (TangentSpace 𝓘(ℝ, Fin 3 → ℝ)) x₀
        (Bundle.TotalSpace.mk' (Fin 3 → ℝ) x (s x))).2) =ᶠ[𝓝 x₀]
      fun x ↦ (s x : Fin 3 → ℝ) := by
    filter_upwards with x
    rw [TangentBundle.trivializationAt_apply]; dsimp only
    have hcomp : extChartAt 𝓘(ℝ, Fin 3 → ℝ) x₀ ∘ (extChartAt 𝓘(ℝ, Fin 3 → ℝ) x).symm =ᶠ[𝓝 x.1]
        id := by
      filter_upwards [axisymOpenSet.isOpen.mem_nhds x.2] with z hz
      exact extChartAt_axisym_symm_coe x hz
    have hx' : (chartAt (Fin 3 → ℝ) x).extend 𝓘(ℝ, Fin 3 → ℝ) x = x.1 := rfl
    change (fderivWithin ℝ
        (extChartAt 𝓘(ℝ, Fin 3 → ℝ) x₀ ∘ (extChartAt 𝓘(ℝ, Fin 3 → ℝ) x).symm)
        (range 𝓘(ℝ, Fin 3 → ℝ)) ((chartAt (Fin 3 → ℝ) x).extend 𝓘(ℝ, Fin 3 → ℝ) x))
        (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x (s x)) = (s x : Fin 3 → ℝ)
    rw [hx', hcomp.fderivWithin_eq_of_nhds, modelWithCornersSelf_coe, range_id,
      fderivWithin_univ, fderiv_id]; rfl
  exact (hs x₀).congr_of_eventuallyEq hev

/-- Smooth axisymmetric magnetic field `B` on `AxisymDomain` (`R > 0`). -/
noncomputable def axisymDomainField (C : ℝ) :
    Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ, (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : AxisymDomain → Type _)⟯ :=
  ⟨fun x ↦ axisymField C x.1, contMDiff_axisymDomain_vectorField _ fun x ↦ by
    rw [contMDiffAt_pi_module_iff]; intro i; fin_cases i
    · exact (axisymCoord 2).contMDiff.neg.div₀ (axisymCoord 0).contMDiff (fun y ↦ y.2.ne') x
    · exact contMDiffAt_const.div₀ ((axisymCoord 0).contMDiff.pow 2 x) (sq_pos_of_pos x.2).ne'
    · exact ((axisymCoord 0).contMDiff.sub contMDiff_const).div₀ (axisymCoord 0).contMDiff
        (fun y ↦ y.2.ne') x⟩

/-- Pointwise evaluation of `axisymDomainField C`. -/
@[simp]
theorem axisymDomainField_apply (C : ℝ) (x : AxisymDomain) :
    (axisymDomainField C x : Fin 3 → ℝ) = axisymField C x.1 := by rfl

/-- Smooth rotational symmetry generator `u = ∂_φ` on `AxisymDomain`. -/
noncomputable def axisymDomainSymmetry :
    Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ, (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : AxisymDomain → Type _)⟯ :=
  ⟨fun _ ↦ axisymSymmetry, contMDiff_axisymDomain_vectorField _ contMDiff_const⟩

/-- Pointwise evaluation of `axisymDomainSymmetry`. -/
@[simp]
theorem axisymDomainSymmetry_apply (x : AxisymDomain) :
    (axisymDomainSymmetry x : Fin 3 → ℝ) = axisymSymmetry := by rfl

private theorem lieDeriv_axisymSymmetry_eq_zero_of_phi_indep {k : ℕ}
    (ψ : SmoothForm 𝓘(ℝ, Fin 3 → ℝ) AxisymDomain ℝ (k + 1))
    (hψ : ∀ x y : AxisymDomain, x.1 0 = y.1 0 → x.1 2 = y.1 2 → ψ.1 x = ψ.1 y) :
    SmoothForm.lieDeriv axisymDomainSymmetry ψ = 0 := by
  ext x v
  change (SmoothForm.lieDeriv axisymDomainSymmetry ψ : RoughForm 𝓘(ℝ, Fin 3 → ℝ) AxisymDomain ℝ
    (k + 1)) x v = 0
  rw [SmoothForm.coe_lieDeriv]
  let W : Fin (k + 1) → (y : AxisymDomain) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y :=
    fun i y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm
      (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x (v i))
  have hWx : (W · x) = v :=
    funext fun i ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm_apply_apply (v i)
  have hWd (i : Fin (k + 1)) : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent
      (fun y ↦ (W i y : TangentBundle 𝓘(ℝ, Fin 3 → ℝ) AxisymDomain)) x :=
    (contMDiff_axisymDomain_vectorField (W i) contMDiff_const).mdifferentiableAt (by simp)
  rw [← hWx, mlieDerivForm_apply_vectorField (ψ.mdifferentiableAt x) hWd]
  have hf_deriv : mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y : AxisymDomain ↦ ψ.1 y (W · y)) x
      (axisymDomainSymmetry x) = 0 := by
    let g : ℝ → AxisymDomain := fun t ↦ ⟨x.1 + t • axisymSymmetry, by
      change 0 < (x.1 + t • axisymSymmetry) 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, axisymSymmetry,
        Matrix.cons_val_zero, mul_zero, add_zero]
      exact x.2⟩
    have hg0 : g 0 = x := Subtype.ext (by ext j; simp [g])
    have hconst : (fun t : ℝ ↦ ψ.1 (g t) (W · (g t))) = fun _ ↦ ψ.1 x (W · x) := funext fun t ↦
      DFunLike.congr (hψ (g t) x (by simp [g, axisymSymmetry]) (by simp [g, axisymSymmetry])) rfl
    have hg_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) g 0 := by
      rw [← TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff]
      exact (contMDiffAt_const.add ((contMDiffAt_id (n := ∞)).smul
        contMDiffAt_const)).mdifferentiableAt (by simp)
    have hmf_g : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) g 0 1 = axisymDomainSymmetry x := by
      have hd : HasDerivAt (fun t : ℝ ↦ x.1 + t • axisymSymmetry) axisymSymmetry 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const axisymSymmetry).const_add x.1
      have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Subtype.val ∘ g) 0 1 =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun t : ℝ ↦ x.1 + t • axisymSymmetry) 0 1 := rfl
      rw [TauCeti.Manifold.mfderiv_subtype_val_comp_apply, hd.hasFDerivAt.hasMFDerivAt.mfderiv]
        at h1
      refine (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).injective
        ((congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) (g 0)) h1).trans ?_)
      change (ContinuousLinearMap.toSpanSingleton ℝ axisymSymmetry : ℝ →L[ℝ] Fin 3 → ℝ) 1 =
        axisymSymmetry
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    have hcomp := mfderiv_comp 0 (hg0 ▸ ψ.mdifferentiableAt_apply_vectorField hWd) hg_diff
    have h0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ ψ.1 (g t) (W · (g t))) 0 1 =
        mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y : AxisymDomain ↦ ψ.1 y (W · y)) x
          (axisymDomainSymmetry x) := by
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((fun y : AxisymDomain ↦ ψ.1 y (W · y)) ∘ g) 0 1 = _
      rw [hcomp, ContinuousLinearMap.comp_apply, hmf_g, hg0, mvfderiv_apply_eq_mfderiv_apply]
    exact h0.symm.trans (by rw [hconst, mfderiv_const]; rfl)
  have hbr_zero (i : Fin (k + 1)) :
      mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (⇑axisymDomainSymmetry) (W i) x = 0 := by
    have hV := axisymDomainSymmetry.contMDiff.mdifferentiableAt (by simp) (x := x)
    refine (TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt (I := 𝓘(ℝ, Fin 3 → ℝ))
      (x := x) hV (hWd i) (v := 0) ?_).symm
    have hchart : (extChartAt 𝓘(ℝ, Fin 3 → ℝ) x : AxisymDomain → Fin 3 → ℝ) = Subtype.val := by
      ext z j; simp [extChartAt, TopologicalSpace.Opens.chartAt_eq]
    have hev : ∀ y : AxisymDomain,
        mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (extChartAt 𝓘(ℝ, Fin 3 → ℝ) x) y (W i y) =
          tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x (v i) := fun y ↦ by
      rw [hchart, TauCeti.Manifold.mvfderiv_subtype_val_apply]; rfl
    have hevV : ∀ y : AxisymDomain,
        mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (extChartAt 𝓘(ℝ, Fin 3 → ℝ) x) y (axisymDomainSymmetry y) =
          axisymSymmetry := fun y ↦ by
      rw [hchart, TauCeti.Manifold.mvfderiv_subtype_val_apply]; rfl
    simp_rw [hev, hevV, mvfderiv_const, map_zero, zero_apply, sub_self]
  simp only [hbr_zero]
  rw [Finset.sum_eq_zero fun i _ ↦ (ψ.1 x).map_coord_zero i (Function.update_self i 0 _), sub_zero]
  exact hf_deriv

private noncomputable def transportVec {x y : AxisymDomain} {m : ℕ}
    (w : Fin m → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) : Fin m → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y :=
  fun i ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm
    (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x (w i))

/-- **Genuine quasisymmetry on the open half-space `R > 0`** (Section 3.1):
`IsQuasisymmetric axisymCylMetric axisymCylVolumeForm (axisymDomainField C) axisymDomainSymmetry`
(`L_u β = 0`, `L_u Ω = 0`, and `L_u B^♭ = 0`). -/
theorem axisymDomain_isQuasisymmetric (C : ℝ) :
    IsQuasisymmetric axisymCylMetric axisymCylVolumeForm
      (axisymDomainField C) axisymDomainSymmetry where
  lieDeriv_fluxForm := by
    refine lieDeriv_axisymSymmetry_eq_zero_of_phi_indep _ fun x y h0 h2 ↦ ?_
    ext w
    change (fluxForm axisymCylVolumeForm (axisymDomainField C)).1 x w =
      (fluxForm axisymCylVolumeForm (axisymDomainField C)).1 y (transportVec w)
    rw [fluxForm_apply, fluxForm_apply, axisymCylVolumeForm_apply, axisymCylVolumeForm_apply, h0]
    congr 2; ext i j; refine Fin.cases ?_ (fun _ ↦ rfl) j
    simp only [axisymDomainField_apply, axisymField]; fin_cases i <;> simp [h0, h2]
  lieDeriv_volumeForm := by
    refine lieDeriv_axisymSymmetry_eq_zero_of_phi_indep _ fun x y h0 _ ↦ ?_
    ext w
    change axisymCylVolumeForm.1 x w = axisymCylVolumeForm.1 y (transportVec w)
    rw [axisymCylVolumeForm_apply, axisymCylVolumeForm_apply, h0]; rfl
  lieDeriv_bFlat := by
    refine lieDeriv_axisymSymmetry_eq_zero_of_phi_indep _ fun x y h0 h2 ↦ ?_
    ext w
    change (smoothMusicalFlat axisymCylMetric (axisymDomainField C)).1 x w =
      (smoothMusicalFlat axisymCylMetric (axisymDomainField C)).1 y (transportVec w)
    rw [smoothMusicalFlat_apply, smoothMusicalFlat_apply, axisymCylMetric_inner,
      axisymCylMetric_inner]
    simp only [transportVec, axisymDomainField_apply, axisymField, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, h0, h2]; rfl

/-! ### Exact Enclosed Volume `V(Ψ) = 4π² Ψ` (Eq. (8)) and First-Return Time `T(Ψ) = 2π` -/

/-- Jacobian determinant `det ∂(R, φ, z) / ∂(ρ, φ, θ) = ρ` for cylindrical-to-toric
coordinates `(R, φ, z) = (1 + ρ cos θ, φ, ρ sin θ)`. -/
theorem axisymCyl_jacobian_det (ρ θ : ℝ) :
    Matrix.det ![![Real.cos θ, 0, -ρ * Real.sin θ], ![0, (1 : ℝ), 0],
      ![Real.sin θ, 0, ρ * Real.cos θ]] = ρ := by
  change Matrix.det (Matrix.of ![![Real.cos θ, 0, -ρ * Real.sin θ], ![0, (1 : ℝ), 0],
    ![Real.sin θ, 0, ρ * Real.cos θ]]) = ρ
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero, zero_mul, sub_zero, mul_one]
  calc Real.cos θ * (ρ * Real.cos θ) - -ρ * Real.sin θ * Real.sin θ
      = ρ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = ρ := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Exact volume enclosed inside `Ψ ≤ Ψ₀` (`0 < Ψ₀ < 1/2`) in toric coordinates. -/
noncomputable def axisymEnclosedVolume (Ψ₀ : ℝ) : ℝ :=
  ∫ _ in (0 : ℝ)..(2 * Real.pi),
    ∫ ρ in (0 : ℝ)..Real.sqrt (2 * Ψ₀),
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 + ρ * Real.cos θ) * ρ

/-- **Exact enclosed volume formula** (Eq. (8)): `V(Ψ₀) = 4π² Ψ₀` for `Ψ₀ ≥ 0`. -/
theorem axisymEnclosedVolume_eq {Ψ₀ : ℝ} (hΨ : 0 ≤ Ψ₀) :
    axisymEnclosedVolume Ψ₀ = 4 * Real.pi ^ 2 * Ψ₀ := by
  have hθ (ρ : ℝ) :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 + ρ * Real.cos θ) * ρ = 2 * Real.pi * ρ := by
    have hfun : (fun θ ↦ (1 + ρ * Real.cos θ) * ρ) = fun θ ↦ ρ + ρ ^ 2 * Real.cos θ := by
      ext θ; ring
    rw [hfun, intervalIntegral.integral_add (f := fun _ ↦ ρ) (g := fun θ ↦ ρ ^ 2 * Real.cos θ)
      intervalIntegrable_const ((continuous_const.mul continuous_cos).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_cos, sin_two_pi, sin_zero, sub_self, mul_zero,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, add_zero]
  have hρ : ∫ ρ in (0 : ℝ)..Real.sqrt (2 * Ψ₀), 2 * Real.pi * ρ = 2 * Real.pi * Ψ₀ := by
    rw [intervalIntegral.integral_const_mul, integral_id, zero_pow two_ne_zero, sub_zero,
      Real.sq_sqrt (by positivity)]; ring
  dsimp [axisymEnclosedVolume]; simp_rw [hθ]
  rw [hρ, intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring

/-- Derivative of the enclosed volume with respect to `Ψ`: `dV/dΨ = 4π²` (`Ψ₀ > 0`). -/
theorem hasDerivAt_axisymEnclosedVolume {Ψ₀ : ℝ} (hΨ : 0 < Ψ₀) :
    HasDerivAt axisymEnclosedVolume (4 * Real.pi ^ 2) Ψ₀ := by
  have hev : axisymEnclosedVolume =ᶠ[nhds Ψ₀] fun Ψ ↦ 4 * Real.pi ^ 2 * Ψ := by
    filter_upwards [eventually_gt_nhds hΨ] with Ψ hΨ'; exact axisymEnclosedVolume_eq hΨ'.le
  exact (((hasDerivAt_id Ψ₀).const_mul (4 * Real.pi ^ 2)).congr_deriv
    (by ring)).congr_of_eventuallyEq hev

/-- Exact integral-curve verification for `axisymField C` parameterized by poloidal angle `θ(t)`. -/
theorem axisym_isIntegralCurve {C Ψ₀ : ℝ} {θ φ : ℝ → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (1 / (1 + Real.sqrt (2 * Ψ₀) * Real.cos (θ t))) t)
    (hφ : HasDerivAt φ (C / (1 + Real.sqrt (2 * Ψ₀) * Real.cos (θ t)) ^ 2) t)
    (hR_ne : 1 + Real.sqrt (2 * Ψ₀) * Real.cos (θ t) ≠ 0) :
    let R : ℝ → ℝ := fun s ↦ 1 + Real.sqrt (2 * Ψ₀) * Real.cos (θ s)
    let z : ℝ → ℝ := fun s ↦ Real.sqrt (2 * Ψ₀) * Real.sin (θ s)
    HasDerivAt R (axisymField C ![R t, φ t, z t] 0) t ∧
      HasDerivAt φ (axisymField C ![R t, φ t, z t] 1) t ∧
      HasDerivAt z (axisymField C ![R t, φ t, z t] 2) t := by
  intro R z; refine ⟨?_, by refine hφ.congr_deriv ?_; simp [R, axisymField_one], ?_⟩
  · refine (((Real.hasDerivAt_cos (θ t)).comp t hθ).const_mul
        (Real.sqrt (2 * Ψ₀)) |>.const_add 1).congr_deriv ?_
    simp only [R, z, axisymField_zero, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact eq_div_of_mul_eq hR_ne (by field_simp [hR_ne])
  · refine (((Real.hasDerivAt_sin (θ t)).comp t hθ).const_mul (Real.sqrt (2 * Ψ₀))).congr_deriv ?_
    simp only [R, z, axisymField_two, Matrix.cons_val_zero]
    exact eq_div_of_mul_eq hR_ne (by field_simp [hR_ne]; ring)

/-- Elapsed fieldline travel time `t(θ) = θ + √(2Ψ₀) sin θ` as a function of poloidal angle `θ`. -/
noncomputable def axisymAngleTime (Ψ₀ θ : ℝ) : ℝ :=
  θ + Real.sqrt (2 * Ψ₀) * Real.sin θ

/-- Definitional equation for `axisymAngleTime`. -/
theorem axisymAngleTime_def (Ψ₀ θ : ℝ) :
    axisymAngleTime Ψ₀ θ = θ + Real.sqrt (2 * Ψ₀) * Real.sin θ := by rfl

/-- Derivative `dt/dθ = 1 + √(2Ψ₀) cos θ` of `axisymAngleTime Ψ₀`. -/
theorem hasDerivAt_axisymAngleTime (Ψ₀ θ : ℝ) :
    HasDerivAt (axisymAngleTime Ψ₀) (1 + Real.sqrt (2 * Ψ₀) * Real.cos θ) θ :=
  (hasDerivAt_id θ).add ((Real.hasDerivAt_sin θ).const_mul (Real.sqrt (2 * Ψ₀)))

private theorem sqrt_two_mul_lt_one {Ψ₀ : ℝ} (hΨ₁ : Ψ₀ < 1 / 2) : Real.sqrt (2 * Ψ₀) < 1 :=
  (Real.sqrt_lt' zero_lt_one).mpr (by linarith)

private theorem one_add_sqrt_cos_pos {Ψ₀ : ℝ} (hΨ₁ : Ψ₀ < 1 / 2) (θ : ℝ) :
    0 < 1 + Real.sqrt (2 * Ψ₀) * Real.cos θ := by
  have hs0 : 0 ≤ Real.sqrt (2 * Ψ₀) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (2 * Ψ₀) < 1 := sqrt_two_mul_lt_one hΨ₁
  have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  nlinarith

/-- Strict monotonicity of `θ ↦ θ + √(2Ψ₀) sin θ` for `Ψ₀ < 1 / 2`. -/
theorem strictMono_axisymAngleTime {Ψ₀ : ℝ} (hΨ₁ : Ψ₀ < 1 / 2) :
    StrictMono (axisymAngleTime Ψ₀) := by
  refine strictMono_of_deriv_pos fun θ ↦ ?_
  rw [(hasDerivAt_axisymAngleTime Ψ₀ θ).deriv]; exact one_add_sqrt_cos_pos hΨ₁ θ

private noncomputable def axisymAngleTimeOrderIso {Ψ₀ : ℝ} (hΨ₁ : Ψ₀ < 1 / 2) : ℝ ≃o ℝ :=
  (strictMono_axisymAngleTime hΨ₁).orderIsoOfSurjective (axisymAngleTime Ψ₀) fun t ↦ by
    have hs0 : 0 ≤ Real.sqrt (2 * Ψ₀) := Real.sqrt_nonneg _
    have hs1 : Real.sqrt (2 * Ψ₀) ≤ 1 := (sqrt_two_mul_lt_one hΨ₁).le
    have hlo : axisymAngleTime Ψ₀ (t - 1) ≤ t := by
      rw [axisymAngleTime_def]; nlinarith [Real.sin_le_one (t - 1)]
    have hhi : t ≤ axisymAngleTime Ψ₀ (t + 1) := by
      rw [axisymAngleTime_def]; nlinarith [Real.neg_one_le_sin (t + 1)]
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (by linarith : t - 1 ≤ t + 1)
      (continuous_id.add (continuous_const.mul Real.continuous_sin)).continuousOn ⟨hlo, hhi⟩
    exact ⟨θ, hθ⟩

/-- Global inverse `θ(t)` of `t(θ) = θ + √(2Ψ₀) sin θ` along a fieldline. -/
noncomputable def axisymFlowAngle (Ψ₀ : ℝ) : ℝ → ℝ := Function.invFun (axisymAngleTime Ψ₀)

private theorem axisymFlowAngle_apply {Ψ₀ : ℝ} (hΨ₁ : Ψ₀ < 1 / 2) (t : ℝ) :
    axisymFlowAngle Ψ₀ t = (axisymAngleTimeOrderIso hΨ₁).symm t := by
  let e := axisymAngleTimeOrderIso hΨ₁
  have h1 : e (Function.invFun e t) = t := Function.invFun_eq ⟨e.symm t, e.apply_symm_apply t⟩
  exact (e.symm_apply_apply (Function.invFun e t)).symm.trans (congrArg e.symm h1)

/-- Initial poloidal angle `θ(0) = 0`. -/
theorem axisymFlowAngle_zero {Ψ₀ : ℝ} (hΨ₁ : Ψ₀ < 1 / 2) : axisymFlowAngle Ψ₀ 0 = 0 := by
  rw [axisymFlowAngle_apply hΨ₁, OrderIso.symm_apply_eq]
  change 0 = axisymAngleTime Ψ₀ 0; simp [axisymAngleTime]

/-- Differential equation `θ'(t) = 1 / (1 + √(2Ψ₀) cos θ(t))` solved by `axisymFlowAngle Ψ₀`. -/
theorem hasDerivAt_axisymFlowAngle {Ψ₀ : ℝ} (hΨ₁ : Ψ₀ < 1 / 2) (t : ℝ) :
    HasDerivAt (axisymFlowAngle Ψ₀)
      (1 / (1 + Real.sqrt (2 * Ψ₀) * Real.cos (axisymFlowAngle Ψ₀ t))) t := by
  have hfun : axisymFlowAngle Ψ₀ = ⇑(axisymAngleTimeOrderIso hΨ₁).symm :=
    funext (axisymFlowAngle_apply hΨ₁)
  rw [hfun, one_div]
  let e := axisymAngleTimeOrderIso hΨ₁
  refine HasDerivAt.of_local_left_inverse (f := axisymAngleTime Ψ₀)
    e.toHomeomorph.symm.continuous.continuousAt (hasDerivAt_axisymAngleTime Ψ₀ (e.symm t))
    (one_add_sqrt_cos_pos hΨ₁ (e.symm t)).ne' ?_
  filter_upwards with y; exact e.apply_symm_apply y

/-- Exact return condition to the `u`-line `θ = 2π`: `θ(t) = 2π ↔ t = 2π`. -/
theorem axisymFlowAngle_eq_two_pi_iff {Ψ₀ : ℝ} (hΨ₁ : Ψ₀ < 1 / 2) (t : ℝ) :
    axisymFlowAngle Ψ₀ t = 2 * Real.pi ↔ t = 2 * Real.pi := by
  rw [axisymFlowAngle_apply hΨ₁, OrderIso.symm_apply_eq]
  have hval : (axisymAngleTimeOrderIso hΨ₁) (2 * Real.pi) = 2 * Real.pi := by
    change axisymAngleTime Ψ₀ (2 * Real.pi) = 2 * Real.pi; simp [axisymAngleTime]
  rw [hval]

/-- Strict confinement `0 < θ(t) < 2π` before the first return time `t = 2π`. -/
theorem axisymFlowAngle_mem_Ioo {Ψ₀ : ℝ} (hΨ₁ : Ψ₀ < 1 / 2)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 2 * Real.pi) :
    0 < axisymFlowAngle Ψ₀ t ∧ axisymFlowAngle Ψ₀ t < 2 * Real.pi := by
  have h0 : axisymFlowAngle Ψ₀ 0 = 0 := axisymFlowAngle_zero hΨ₁
  have h2pi : axisymFlowAngle Ψ₀ (2 * Real.pi) = 2 * Real.pi :=
    (axisymFlowAngle_eq_two_pi_iff hΨ₁ (2 * Real.pi)).mpr rfl
  rw [axisymFlowAngle_apply hΨ₁] at h0 h2pi ⊢
  exact ⟨h0 ▸ (axisymAngleTimeOrderIso hΨ₁).symm.strictMono ht₀,
    h2pi ▸ (axisymAngleTimeOrderIso hΨ₁).symm.strictMono ht₁⟩

/-- First return time `T(Ψ₀) = ∫_0^{2π} R(θ) dθ = ∫_0^{2π} (1 + √(2Ψ₀) cos θ) dθ`. -/
noncomputable def axisymReturnTime (Ψ₀ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 + Real.sqrt (2 * Ψ₀) * Real.cos θ)

/-- Exact evaluation of the return time: `T(Ψ₀) = 2π` for all `Ψ₀`. -/
theorem axisymReturnTime_eq_two_pi (Ψ₀ : ℝ) : axisymReturnTime Ψ₀ = 2 * Real.pi := by
  dsimp [axisymReturnTime]
  rw [intervalIntegral.integral_add (f := fun _ ↦ (1 : ℝ))
      (g := fun θ ↦ Real.sqrt (2 * Ψ₀) * Real.cos θ) intervalIntegrable_const
      ((continuous_const.mul continuous_cos).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_cos, sin_two_pi, sin_zero, sub_self, mul_zero,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, add_zero]; ring

/-- **Analytical verification of Theorem 1**: `τ * T(Ψ₀) = 4π² = dV/dΨ(Ψ₀)`. -/
theorem axisym_thm1_verification {Ψ₀ : ℝ} (hΨ : 0 < Ψ₀) :
    (2 * Real.pi) * axisymReturnTime Ψ₀ = deriv axisymEnclosedVolume Ψ₀ := by
  rw [axisymReturnTime_eq_two_pi, (hasDerivAt_axisymEnclosedVolume hΨ).deriv]; ring

/-- For `0 < Ψ₀ < 1 / 2`, the integral curve starting on the `u`-line `{R = 1 + √(2Ψ₀), z = 0}`
at `t = 0` remains off the `u`-line for all `0 < t < 2π` and first returns to the `u`-line at
`t = 2π = axisymReturnTime Ψ₀`. -/
theorem axisym_firstReturnTime_eq {Ψ₀ : ℝ} (hΨ₀ : 0 < Ψ₀) (hΨ₁ : Ψ₀ < 1 / 2) :
    let R : ℝ → ℝ := fun t ↦ 1 + Real.sqrt (2 * Ψ₀) * Real.cos (axisymFlowAngle Ψ₀ t)
    let z : ℝ → ℝ := fun t ↦ Real.sqrt (2 * Ψ₀) * Real.sin (axisymFlowAngle Ψ₀ t)
    (R 0 = 1 + Real.sqrt (2 * Ψ₀) ∧ z 0 = 0) ∧
      (∀ t : ℝ, 0 < t → t < 2 * Real.pi → ¬(R t = 1 + Real.sqrt (2 * Ψ₀) ∧ z t = 0)) ∧
      (R (2 * Real.pi) = 1 + Real.sqrt (2 * Ψ₀) ∧ z (2 * Real.pi) = 0) ∧
      2 * Real.pi = axisymReturnTime Ψ₀ := by
  intro R z
  refine ⟨by simp [R, z, axisymFlowAngle_zero hΨ₁], fun t ht₀ ht₁ ⟨hRt, hzt⟩ ↦ ?_,
    by simp [R, z, (axisymFlowAngle_eq_two_pi_iff hΨ₁ (2 * Real.pi)).mpr rfl],
    (axisymReturnTime_eq_two_pi Ψ₀).symm⟩
  have hsq : 0 < Real.sqrt (2 * Ψ₀) := Real.sqrt_pos.mpr (by positivity)
  have hθ := axisymFlowAngle_mem_Ioo hΨ₁ ht₀ ht₁
  have hcos : Real.cos (axisymFlowAngle Ψ₀ t) = 1 := by dsimp [R] at hRt; nlinarith
  have hsin : Real.sin (axisymFlowAngle Ψ₀ t) = 0 :=
    (mul_eq_zero.mp (by simpa [z] using hzt)).resolve_left hsq.ne'
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hk0 : (0 : ℤ) < k := Int.cast_pos.mp
    ((mul_pos_iff_of_pos_right Real.pi_pos).mp (hk.symm ▸ hθ.1))
  have hk2 : k < 2 := by exact_mod_cast (mul_lt_mul_iff_left₀ Real.pi_pos).mp (hk.symm ▸ hθ.2)
  have hk1 : k = 1 := by omega
  have hθ_pi : axisymFlowAngle Ψ₀ t = Real.pi := by rw [← hk, hk1]; simp
  rw [hθ_pi, Real.cos_pi] at hcos; linarith

/-! ### Appendix Contour Discretization Identity (Eq. (24)) -/

/-- Normal vector specification for Eq. (24) (Section 4): at
`ν_j = (1 + √(2Ψ) cos θ_j, 0, √(2Ψ) sin θ_j)` (`Ψ > 0`), `|∇Ψ|² = 2Ψ`, so
`n = (cos θ_j, 0, sin θ_j) / √(2Ψ)` satisfies `n = ∇Ψ / |∇Ψ|²` and `n · ∇Ψ = 1`. -/
theorem axisym_discrete_contour_normal_spec {Ψ : ℝ} {N : ℕ} (j : ℕ) (hΨ : 0 < Ψ) :
    let h := 2 * Real.pi / N
    let θ_j : ℝ := j * h
    let ν_j : Fin 3 → ℝ :=
      ![1 + Real.sqrt (2 * Ψ) * Real.cos θ_j, 0, Real.sqrt (2 * Ψ) * Real.sin θ_j]
    let gradΨ : Fin 3 → ℝ :=
      ![deriv (fun R' ↦ axisymFlux ![R', ν_j 1, ν_j 2]) (ν_j 0),
        deriv (fun φ' ↦ axisymFlux ![ν_j 0, φ', ν_j 2]) (ν_j 1),
        deriv (fun z' ↦ axisymFlux ![ν_j 0, ν_j 1, z']) (ν_j 2)]
    let gradNormSq : ℝ := ∑ i : Fin 3, gradΨ i ^ 2
    let n : Fin 3 → ℝ :=
      ![Real.cos θ_j / Real.sqrt (2 * Ψ), 0, Real.sin θ_j / Real.sqrt (2 * Ψ)]
    gradNormSq = 2 * Ψ ∧
      (∀ i : Fin 3, n i = gradΨ i / gradNormSq) ∧
      (∑ i : Fin 3, n i * gradΨ i) = 1 := by
  intro h θ_j ν_j gradΨ gradNormSq n
  have hdR : deriv (fun R' ↦ axisymFlux ![R', ν_j 1, ν_j 2]) (ν_j 0) =
      Real.sqrt (2 * Ψ) * Real.cos θ_j := by
    have hd : HasDerivAt (fun R' ↦ axisymFlux ![R', ν_j 1, ν_j 2]) (ν_j 0 - 1) (ν_j 0) :=
      (((hasDerivAt_id (ν_j 0)).sub_const 1).pow 2 |>.add_const (ν_j 2 ^ 2) |>.div_const
        2).congr_deriv (by simp)
    rw [hd.deriv]; dsimp [ν_j]; ring
  have hdφ : deriv (fun φ' ↦ axisymFlux ![ν_j 0, φ', ν_j 2]) (ν_j 1) = 0 :=
    deriv_const (ν_j 1) (((ν_j 0 - 1) ^ 2 + ν_j 2 ^ 2) / 2)
  have hdz : deriv (fun z' ↦ axisymFlux ![ν_j 0, ν_j 1, z']) (ν_j 2) =
      Real.sqrt (2 * Ψ) * Real.sin θ_j := by
    have hd : HasDerivAt (fun z' ↦ axisymFlux ![ν_j 0, ν_j 1, z']) (ν_j 2) (ν_j 2) :=
      (((hasDerivAt_id (ν_j 2)).pow 2).const_add ((ν_j 0 - 1) ^ 2) |>.div_const 2).congr_deriv
        (by simp)
    exact hd.deriv
  have hsqrt_ne : Real.sqrt (2 * Ψ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : Real.sqrt (2 * Ψ) ^ 2 = 2 * Ψ := Real.sq_sqrt (by positivity)
  have hnorm : gradNormSq = 2 * Ψ := by
    simp only [gradNormSq, Fin.sum_univ_three, gradΨ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hdR, hdφ, hdz]
    linear_combination (Real.sqrt (2 * Ψ) ^ 2) * Real.cos_sq_add_sin_sq θ_j + hsq
  refine ⟨hnorm, fun i ↦ ?_, ?_⟩
  · rw [hnorm, ← hsq]; fin_cases i <;> dsimp [n, gradΨ]
    · rw [hdR]; field_simp [hsqrt_ne]
    · rw [hdφ]; simp
    · rw [hdz]; field_simp [hsqrt_ne]
  · simp only [Fin.sum_univ_three, n, gradΨ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hdR, hdφ, hdz]
    calc (Real.cos θ_j / Real.sqrt (2 * Ψ)) * (Real.sqrt (2 * Ψ) * Real.cos θ_j) +
          0 * 0 + (Real.sin θ_j / Real.sqrt (2 * Ψ)) * (Real.sqrt (2 * Ψ) * Real.sin θ_j)
        = (Real.sqrt (2 * Ψ) / Real.sqrt (2 * Ψ)) * (Real.cos θ_j ^ 2 + Real.sin θ_j ^ 2) := by
          ring
      _ = 1 := by rw [div_self hsqrt_ne, Real.cos_sq_add_sin_sq, mul_one]

/-- Discrete contour term (Eq. (24), Section 4):
`Ω_{ν_j}(n, B(ν_j), ε_j) = C sin(2π / N) / R_j`. -/
theorem axisym_discrete_contour_term_eq {C Ψ : ℝ} {N : ℕ} (j : ℕ)
    (hΨ : 0 < Ψ) (hR : 1 + Real.sqrt (2 * Ψ) * Real.cos (2 * Real.pi * j / N) ≠ 0) :
    let h := 2 * Real.pi / N
    let θ (k : ℤ) : ℝ := k * h
    let ν (k : ℤ) : Fin 3 → ℝ :=
      ![1 + Real.sqrt (2 * Ψ) * Real.cos (θ k), 0, Real.sqrt (2 * Ψ) * Real.sin (θ k)]
    let n : Fin 3 → ℝ :=
      ![Real.cos (θ j) / Real.sqrt (2 * Ψ), 0, Real.sin (θ j) / Real.sqrt (2 * Ψ)]
    let ε : Fin 3 → ℝ := (1 / 2 : ℝ) • (ν (j + 1) - ν (j - 1))
    axisymVolumeEval (ν j) n (axisymField C (ν j)) ε =
      C * Real.sin (2 * Real.pi / N) /
        (1 + Real.sqrt (2 * Ψ) * Real.cos (2 * Real.pi * j / N)) := by
  intro h θ ν n ε
  have hθj : θ j = 2 * Real.pi * j / N := by dsimp [θ, h]; push_cast; ring
  have hθ_plus : θ (j + 1) = θ j + h := by dsimp [θ]; push_cast; ring
  have hθ_minus : θ (j - 1) = θ j - h := by dsimp [θ]; push_cast; ring
  have hε0 : ε 0 = -Real.sqrt (2 * Ψ) * Real.sin (θ j) * Real.sin h := by
    simp [ε, ν, hθ_plus, hθ_minus, Real.cos_add, Real.cos_sub]; ring
  have hε2 : ε 2 = Real.sqrt (2 * Ψ) * Real.cos (θ j) * Real.sin h := by
    simp [ε, ν, hθ_plus, hθ_minus, Real.sin_add, Real.sin_sub]; ring
  have hsqrt_ne : Real.sqrt (2 * Ψ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2 : Real.sqrt 2 * Real.sqrt Ψ ≠ 0 := by rw [← Real.sqrt_mul two_pos.le]; exact hsqrt_ne
  dsimp [axisymVolumeEval, axisymField]; rw [Matrix.det_fin_three]
  suffices ν j 0 * ((Real.cos (θ j) / (Real.sqrt 2 * Real.sqrt Ψ)) * (C / ν j 0 ^ 2) *
        (Real.sqrt 2 * Real.sqrt Ψ * Real.cos (θ j) * Real.sin h) +
        (Real.sin (θ j) / (Real.sqrt 2 * Real.sqrt Ψ)) * (C / ν j 0 ^ 2) *
        (Real.sqrt 2 * Real.sqrt Ψ * Real.sin (θ j) * Real.sin h)) =
      C * Real.sin (2 * Real.pi / N) /
        (1 + Real.sqrt (2 * Ψ) * Real.cos (2 * Real.pi * j / N)) by
    simpa [hε0, show ε 1 = 0 by simp [ε, ν], hε2, n] using this
  calc ν j 0 * ((Real.cos (θ j) / (Real.sqrt 2 * Real.sqrt Ψ)) * (C / ν j 0 ^ 2) *
        (Real.sqrt 2 * Real.sqrt Ψ * Real.cos (θ j) * Real.sin h) +
        (Real.sin (θ j) / (Real.sqrt 2 * Real.sqrt Ψ)) * (C / ν j 0 ^ 2) *
        (Real.sqrt 2 * Real.sqrt Ψ * Real.sin (θ j) * Real.sin h))
      = (ν j 0 / ν j 0 ^ 2) * ((Real.sqrt 2 * Real.sqrt Ψ) / (Real.sqrt 2 * Real.sqrt Ψ)) *
          (C * Real.sin h) * (Real.cos (θ j) ^ 2 + Real.sin (θ j) ^ 2) := by ring
    _ = C * Real.sin (2 * Real.pi / N) /
          (1 + Real.sqrt (2 * Ψ) * Real.cos (2 * Real.pi * j / N)) := by
        rw [div_self h2, Real.cos_sq_add_sin_sq]; dsimp [ν, h]; rw [hθj]; field_simp [hR]

end Papers.arxiv_2510_01957

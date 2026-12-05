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

public import PaperLib.Geometry.Manifold.CartanCalculus
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Torus
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions for Integrable Magnetic Fields and Flux-Surface Volumes

Shared geometric, Riemannian, flow, and Arnol'd–Liouville coordinate definitions for David
Martinez-del-Rio and Robert S. MacKay, *Numerical tests of formulae for volume enclosed by flux
surfaces of integrable magnetic fields* (`arXiv:2510.01957v1`).

## Main declarations

- `Papers.arxiv_2510_01957.fluxForm`, `smoothMusicalFlat`, `fieldNormSq`, `fieldNorm`.
- `Papers.arxiv_2510_01957.IsQuasisymmetric`, `IsWeaklyQuasisymmetric`,
  `IsFluxFormSymmetric`, `IsDensityPreservingSymmetry`.
- `Papers.arxiv_2510_01957.smoothInv`, `IsTopFormNondegenerate`, `transverseFluxOneForm`,
  `IsVolumePreservingFlow`.
- `Papers.arxiv_2510_01957.ALToroidalLeaf`, `ALFoliatedSpace`, `alAngleForm`, `alFluxForm`,
  `alCoordVolumeForm`, `alVolumeDensity`, `harmonicDensityInv`, `harmonicDensity`,
  `periodicOrbitLatticeMatrix`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_01957

open Bundle Filter Manifold MeasureTheory Module TauCeti VectorField intervalIntegral
open scoped ContDiff Manifold Topology

section SmoothInv
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth reciprocal `ρ⁻¹` of a nowhere-zero smooth real function `ρ`. -/
noncomputable def smoothInv (ρ : C^∞⟮I, M; ℝ⟯) (hρ : ∀ x : M, ρ x ≠ 0) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ (ρ x)⁻¹, ρ.contMDiff.inv₀ hρ⟩

/-- Pointwise evaluation of `smoothInv ρ hρ`. -/
@[simp, grind =] theorem smoothInv_apply (ρ : C^∞⟮I, M; ℝ⟯) (hρ : ∀ x : M, ρ x ≠ 0) (x : M) :
    smoothInv ρ hρ x = (ρ x)⁻¹ := by rfl

/-- Left inverse identity `(smoothInv ρ hρ) * ρ = 1`. -/
@[simp] theorem smoothInv_mul_self (ρ : C^∞⟮I, M; ℝ⟯) (hρ : ∀ x : M, ρ x ≠ 0) :
    smoothInv ρ hρ * ρ = 1 :=
  ContMDiffMap.ext fun x ↦ inv_mul_cancel₀ (hρ x)

/-- Right inverse identity `ρ * (smoothInv ρ hρ) = 1`. -/
@[simp] theorem mul_smoothInv_self (ρ : C^∞⟮I, M; ℝ⟯) (hρ : ∀ x : M, ρ x ≠ 0) :
    ρ * smoothInv ρ hρ = 1 :=
  ContMDiffMap.ext fun x ↦ mul_inv_cancel₀ (hρ x)

end SmoothInv

section MagneticDefs
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The magnetic flux 2-form `β = ι_B Ω` associated to a vector field `B` and a 3-form `Ω`. -/
noncomputable def fluxForm (Ω : SmoothForm I M ℝ 3)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : SmoothForm I M ℝ 2 :=
  Ω.interior B

/-- Definitional equation for `fluxForm`. -/
theorem fluxForm_def (Ω : SmoothForm I M ℝ 3)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : fluxForm Ω B = Ω.interior B := by rfl

/-- Pointwise evaluation of `fluxForm Ω B`. -/
@[simp, grind =] theorem fluxForm_apply (Ω : SmoothForm I M ℝ 3)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : Fin 2 → TangentSpace I x) :
    (fluxForm Ω B).1 x v = Ω.1 x (Matrix.vecCons (B x) v) :=
  SmoothForm.interior_apply Ω B x v

/-- Smooth metric-dual 1-form `B^♭` induced by a smooth Riemannian metric `g`. -/
noncomputable def smoothMusicalFlat
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : SmoothForm I M ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm
    ⟨fun x ↦ g.inner x (B x),
      g.contMDiff.clm_bundle_apply
        (E₁ := fun x : M ↦ TangentSpace I x)
        (E₂ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) B.contMDiff⟩

/-- Pointwise evaluation of `smoothMusicalFlat g B`. -/
@[simp] theorem smoothMusicalFlat_apply
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : Fin 1 → TangentSpace I x) :
    (smoothMusicalFlat g B).1 x v = g.inner x (B x) (v 0) :=
  SmoothForm.degreeOneEquiv_symm_apply_apply _ x v

/-- Smooth squared magnetic field strength `|B|² = g(B, B)`. -/
noncomputable def fieldNormSq
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : C^∞⟮I, M; ℝ⟯ :=
  SmoothForm.evalVectorField (smoothMusicalFlat g B) B

/-- Pointwise evaluation of `fieldNormSq g B`. -/
@[simp] theorem fieldNormSq_apply
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    fieldNormSq g B x = g.inner x (B x) (B x) := by
  rw [fieldNormSq, SmoothForm.evalVectorField_apply, smoothMusicalFlat,
    SmoothForm.degreeOneEquiv.apply_symm_apply]
  rfl

/-- Smooth magnetic field magnitude `|B| = √(g(B, B))` for a nowhere-zero vector field `B`. -/
noncomputable def fieldNorm
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hB : ∀ x : M, B x ≠ 0) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ Real.sqrt (g.inner x (B x) (B x)), fun x ↦ by
    have hsq : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ g.inner y (B y) (B y)) x := by
      simpa only [← fieldNormSq_apply g B] using (fieldNormSq g B).contMDiff x
    exact (Real.contDiffAt_sqrt (g.pos x (B x) (hB x)).ne').contMDiffAt.comp x hsq⟩

/-- Pointwise evaluation of `fieldNorm g B hB`. -/
@[simp] theorem fieldNorm_apply
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hB : ∀ x : M, B x ≠ 0) (x : M) :
    fieldNorm g B hB x = Real.sqrt (g.inner x (B x) (B x)) := by rfl

/-- Positivity of `fieldNorm g B hB` everywhere. -/
theorem fieldNorm_pos
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hB : ∀ x : M, B x ≠ 0) (x : M) :
    0 < fieldNorm g B hB x :=
  Real.sqrt_pos.mpr (g.pos x (B x) (hB x))

/-- Squaring `fieldNorm g B hB` recovers `fieldNormSq g B`. -/
theorem fieldNorm_sq
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hB : ∀ x : M, B x ≠ 0) :
    fieldNorm g B hB * fieldNorm g B hB = fieldNormSq g B := by
  ext x
  rw [ContMDiffMap.coe_mul, Pi.mul_apply, fieldNorm_apply, fieldNormSq_apply]
  exact Real.mul_self_sqrt (g.pos x (B x) (hB x)).le

/-- Quasisymmetry condition: `L_u β = 0`, `L_u Ω = 0`, and `L_u B^♭ = 0`. -/
structure IsQuasisymmetric
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (Ω : SmoothForm I M ℝ 3) (B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : Prop where
  /-- `u` preserves the magnetic flux 2-form `β = ι_B Ω`. -/
  lieDeriv_fluxForm : SmoothForm.lieDeriv u (fluxForm Ω B) = 0
  /-- `u` preserves the volume form `Ω`. -/
  lieDeriv_volumeForm : SmoothForm.lieDeriv u Ω = 0
  /-- `u` preserves the metric-dual 1-form `B^♭`. -/
  lieDeriv_bFlat : SmoothForm.lieDeriv u (smoothMusicalFlat g B) = 0

/-- Weak quasisymmetry condition: `L_u β = 0`, `L_u Ω = 0`, and `L_u |B|² = 0`. -/
structure IsWeaklyQuasisymmetric
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (Ω : SmoothForm I M ℝ 3) (B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : Prop where
  /-- `u` preserves the magnetic flux 2-form `β = ι_B Ω`. -/
  lieDeriv_fluxForm : SmoothForm.lieDeriv u (fluxForm Ω B) = 0
  /-- `u` preserves the volume form `Ω`. -/
  lieDeriv_volumeForm : SmoothForm.lieDeriv u Ω = 0
  /-- `u` preserves the squared field strength `|B|² = g(B, B)`. -/
  lieDeriv_bNormSq : SmoothForm.lieDeriv u (SmoothForm.ofFunction (fieldNormSq g B)) = 0

/-- Flux-form symmetry condition: `L_u β = 0` and `L_u Ω = 0`. -/
structure IsFluxFormSymmetric (Ω : SmoothForm I M ℝ 3)
    (B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : Prop where
  /-- `u` preserves the magnetic flux 2-form `β = ι_B Ω`. -/
  lieDeriv_fluxForm : SmoothForm.lieDeriv u (fluxForm Ω B) = 0
  /-- `u` preserves the volume form `Ω`. -/
  lieDeriv_volumeForm : SmoothForm.lieDeriv u Ω = 0

/-- Density-preserving symmetry condition: `L_u β = 0` and `L_u (ρ Ω) = 0`. -/
structure IsDensityPreservingSymmetry (Ω : SmoothForm I M ℝ 3)
    (B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (ρ : C^∞⟮I, M; ℝ⟯) : Prop where
  /-- `u` preserves the magnetic flux 2-form `β = ι_B Ω`. -/
  lieDeriv_fluxForm : SmoothForm.lieDeriv u (fluxForm Ω B) = 0
  /-- `u` preserves the weighted volume form `ρ Ω`. -/
  lieDeriv_densityVolume : SmoothForm.lieDeriv u (ρ • Ω) = 0

/-- Non-degeneracy of a smooth `(k + 1)`-form `Ω`. -/
@[expose] def IsTopFormNondegenerate {k : ℕ} (Ω : SmoothForm I M ℝ (k + 1)) : Prop :=
  ∀ (x : M) (w : TangentSpace I x),
    (∀ v : Fin k → TangentSpace I x, Ω.1 x (Matrix.vecCons w v) = 0) → w = 0

/-- The transverse flux 1-form `λ = ι_B (ι_n Ω)`. -/
noncomputable def transverseFluxOneForm (Ω : SmoothForm I M ℝ 3)
    (B n : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : SmoothForm I M ℝ 1 :=
  (Ω.interior n).interior B

/-- Definitional equation for `transverseFluxOneForm`. -/
theorem transverseFluxOneForm_def (Ω : SmoothForm I M ℝ 3)
    (B n : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    transverseFluxOneForm Ω B n = (Ω.interior n).interior B := by rfl

/-- Smooth global flow `Φ : ℝ → M → M` generated by `B` and preserving `Ω`. -/
structure IsVolumePreservingFlow (Ω : SmoothForm I M ℝ 3)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (Φ : ℝ → M → M) : Prop where
  /-- Joint smoothness of `(t, x) ↦ Φ t x`. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ Φ p.1 p.2)
  /-- Identity at time `0`. -/
  map_zero : ∀ x : M, Φ 0 x = x
  /-- Flow group law `Φ (s + t) = Φ s ∘ Φ t`. -/
  map_add : ∀ (s t : ℝ) (x : M), Φ (s + t) x = Φ s (Φ t x)
  /-- Infinitesimal generator condition `d/dt Φ_t(x) = B(Φ_t(x))`. -/
  deriv_time : ∀ (t : ℝ) (x : M), mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ Φ s x) t 1 = B (Φ t x)
  /-- Volume preservation `Φ_t^* Ω = Ω` for every `t : ℝ`. -/
  preserves_volumeForm : ∀ t : ℝ,
    SmoothForm.mpullback (Φ t) (contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) Ω = Ω

end MagneticDefs

section ArnoldLiouvilleDefs
/-- Unit-period 2-torus `(Fin 2 → AddCircle (1 : ℝ))` carrying angle coordinates `(θ₁, θ₂)`. -/
abbrev ALToroidalLeaf := Fin 2 → AddCircle (1 : ℝ)
/-- Arnol'd–Liouville foliated 3-manifold `𝕋² × ℝ` with coordinates `(θ₁, θ₂, Ψ)`. -/
abbrev ALFoliatedSpace := ALToroidalLeaf × ℝ
/-- Model tangent space `(Fin 2 → ℝ) × ℝ` of `ALFoliatedSpace`. -/
abbrev ALModelTangent := (Fin 2 → ℝ) × ℝ
/-- Smooth model with corners on `ALFoliatedSpace`. -/
noncomputable abbrev alModelWithCorners := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ)

local instance instFactOnePos : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- Coordinate 1-form `dθ_i` (`i ∈ {0, 1}`) on `ALFoliatedSpace`. -/
noncomputable def alAngleForm (i : Fin 2) : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 1 :=
  SmoothForm.mpullback Prod.fst contMDiff_fst (torusTimeForm (fun _ : Fin 2 ↦ (1 : ℝ)) i)

/-- Pointwise evaluation of `alAngleForm i` gives `w_θ i`. -/
@[simp] theorem alAngleForm_apply (i : Fin 2) (x : ALFoliatedSpace)
    (w : Fin 1 → TangentSpace alModelWithCorners x) : (alAngleForm i).1 x w = (w 0).1 i := by
  dsimp [alAngleForm]; rw [SmoothForm.mpullback_apply, mfderiv_fst, torusTimeForm_apply]; rfl

/-- Coordinate 1-form `dΨ` on `ALFoliatedSpace`, obtained as `d(Prod.snd)`. -/
noncomputable def alFluxForm : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 1 :=
  mextDerivₗ alModelWithCorners 0 (SmoothForm.ofFunction ⟨Prod.snd, contMDiff_snd⟩)

/-- Pointwise evaluation of `alFluxForm` gives `w_Ψ`. -/
@[simp] theorem alFluxForm_apply (x : ALFoliatedSpace)
    (w : Fin 1 → TangentSpace alModelWithCorners x) : alFluxForm.1 x w = (w 0).2 := by
  let fΨ : C^∞⟮alModelWithCorners, ALFoliatedSpace; ℝ⟯ := ⟨Prod.snd, contMDiff_snd⟩
  have hfΨ : (fΨ : ALFoliatedSpace → ℝ) = Prod.snd := rfl
  have hΨ : alFluxForm = mextDerivₗ alModelWithCorners 0 (SmoothForm.ofFunction fΨ) := rfl
  have hw : w = ![w 0] := by ext i; fin_cases i; rfl
  rw [hw, hΨ, mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply,
    hfΨ, mfderiv_snd]; rfl

/-- Canonical coordinate 3-form `dθ₁ ∧ dθ₂ ∧ dΨ` on `ALFoliatedSpace`. -/
noncomputable def alCoordVolumeForm : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 3 :=
  SmoothForm.wedge (SmoothForm.wedge (alAngleForm 0) (alAngleForm 1)) alFluxForm

/-- Definitional equation for `alCoordVolumeForm`. -/
theorem alCoordVolumeForm_def : alCoordVolumeForm =
    SmoothForm.wedge (SmoothForm.wedge (alAngleForm 0) (alAngleForm 1)) alFluxForm := by rfl

/-- Pointwise volume density `Ω(∂_{θ₁}, ∂_{θ₂}, ∂_Ψ)` on `ALFoliatedSpace`. -/
noncomputable def alVolumeDensity
    (Ω : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 3) (θ₁ θ₂ Ψ : ℝ) : ℝ :=
  Ω.1 (((fun i : Fin 2 ↦ if i = 0 then (θ₁ : AddCircle (1 : ℝ)) else (θ₂ : AddCircle (1 : ℝ))), Ψ))
    ![((Pi.single 0 1 : Fin 2 → ℝ), 0), ((Pi.single 1 1 : Fin 2 → ℝ), 0), ((0 : Fin 2 → ℝ), 1)]

/-- Definitional equation for `alVolumeDensity`. -/
theorem alVolumeDensity_def (Ω : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 3) (θ₁ θ₂ Ψ : ℝ) :
    alVolumeDensity Ω θ₁ θ₂ Ψ =
      Ω.1 (((fun i : Fin 2 ↦ if i = 0 then (θ₁ : AddCircle (1 : ℝ)) else (θ₂ : AddCircle (1 : ℝ))),
        Ψ)) ![(Pi.single 0 1, 0), (Pi.single 1 1, 0), ((0 : Fin 2 → ℝ), 1)] := by rfl

/-- Reciprocal harmonic average `1 / ρ̂(Ψ) = ∫_0^1 ∫_0^1 (1 / ρ(θ₁, θ₂, Ψ)) dθ₂ dθ₁`. -/
noncomputable def harmonicDensityInv (ρ : ℝ → ℝ → ℝ → ℝ) (Ψ : ℝ) : ℝ :=
  ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1, (1 / ρ θ₁ θ₂ Ψ)

/-- Definitional equation for `harmonicDensityInv`. -/
theorem harmonicDensityInv_def (ρ : ℝ → ℝ → ℝ → ℝ) (Ψ : ℝ) :
    harmonicDensityInv ρ Ψ = ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1, (1 / ρ θ₁ θ₂ Ψ) := by rfl

/-- Harmonic average `ρ̂(Ψ) = (∫_0^1 ∫_0^1 (1 / ρ(θ₁, θ₂, Ψ)) dθ₂ dθ₁)⁻¹`. -/
noncomputable def harmonicDensity (ρ : ℝ → ℝ → ℝ → ℝ) (Ψ : ℝ) : ℝ := (harmonicDensityInv ρ Ψ)⁻¹

/-- Definitional equation for `harmonicDensity`. -/
theorem harmonicDensity_def (ρ : ℝ → ℝ → ℝ → ℝ) (Ψ : ℝ) :
    harmonicDensity ρ Ψ = (harmonicDensityInv ρ Ψ)⁻¹ := by rfl

/-- `(ρ̂(Ψ))⁻¹ = harmonicDensityInv ρ Ψ`. -/
@[simp] theorem inv_harmonicDensity (ρ : ℝ → ℝ → ℝ → ℝ) (Ψ : ℝ) :
    (harmonicDensity ρ Ψ)⁻¹ = harmonicDensityInv ρ Ψ := by rw [harmonicDensity_def, inv_inv]

/-- `1 / ρ̂(Ψ) = harmonicDensityInv ρ Ψ`. -/
theorem one_div_harmonicDensity (ρ : ℝ → ℝ → ℝ → ℝ) (Ψ : ℝ) :
    1 / harmonicDensity ρ Ψ = harmonicDensityInv ρ Ψ := by rw [one_div, inv_harmonicDensity]

/-- Period lattice generator matrix `𝒯 = [[τ, -c], [0, T]]`. -/
noncomputable def periodicOrbitLatticeMatrix (τ c T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![τ, -c; 0, T]

/-- Definitional equation for `periodicOrbitLatticeMatrix`. -/
theorem periodicOrbitLatticeMatrix_def (τ c T : ℝ) :
    periodicOrbitLatticeMatrix τ c T = !![τ, -c; 0, T] := by rfl

/-- Determinant `Δ = det 𝒯 = τ * T` of the periodic-orbit lattice generator matrix. -/
@[simp] theorem det_periodicOrbitLatticeMatrix (τ c T : ℝ) :
    Matrix.det (periodicOrbitLatticeMatrix τ c T) = τ * T := by
  rw [periodicOrbitLatticeMatrix_def, Matrix.det_fin_two]; simp

end ArnoldLiouvilleDefs

end Papers.arxiv_2510_01957

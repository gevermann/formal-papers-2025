module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Mohebujjaman, Mengying Xiao, Cheng
   Zhang, "A simple-to-implement nonlinear preconditioning of Newton's method for solving the
   steady Navier-Stokes equations", arXiv:2501.08855, https://arxiv.org/abs/2501.08855. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.SteadyNavierStokes.SaddlePoint

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Planar Solenoidal Vortex Witnesses on the Unit Disk

Under standard Lean axioms, this module constructs smooth compactly supported two-dimensional
solenoidal velocity fields in `TauCeti.PDE.solenoidalH10Submodule unitDisk2D` on the open unit disk
`unitDisk2D = B(0, 1) ⊆ ℝ²` for the steady incompressible Navier–Stokes equations:

1. **Planar domain geometry (`unitDisk2D`)**: nonemptiness, boundedness, connectedness, explicit
   Dirichlet Poincaré constant `2`, and positive Temam trilinear continuity constant.
2. **Smooth stream-function curl embedding (`curlStreamVec`, `curlStreamSolenoidal`)**: embeds
   `planarStreamCurl ψ = (-∂₁ ψ, ∂₀ ψ)` for `ψ ∈ 𝓓(Ω, ℝ)` into `solenoidalH10Submodule Ω` with
   almost-everywhere value/Jacobian formulas and smooth integral formulas for `velocityGradForm`
   and `temamTrilinearForm`.
3. **Infinite `galerkinGradForm`-orthonormal Beltrami annulus family (`unitAnnulusVortex`,
   `radialVortex`, `radialVortex2`)**: disjointly supported radial stream-function vortices whose
   self-convection is a smooth compactly supported pressure gradient, giving `b*(u, w, v) = 0` on
   their span, infinite dimensionality of `solenoidalH10Submodule unitDisk2D`, and closed-form
   Oseen–Picard evaluation.
4. **Non-Beltrami convective witness (`nonBeltramiVortex`,
   `exists_galerkinTemamForm_ne_zero_unitDisk2D`)**: a cubic-polynomial bump stream function whose
   solenoidal curl has strictly positive self-convective pairing against `radialVortex`, proving
   nonlinearity of `solenoidalOseenPicardMap` on `solenoidalH10Submodule unitDisk2D`.

## Main declarations

- `unitDisk2D`, `nonempty_unitDisk2D`, `isBounded_unitDisk2D`, `isConnected_unitDisk2D`,
  `exists_temamBound_unitDisk2D`.
- `planarStreamCurl`, `curlStreamVec`, `curlStreamVec_mem_solenoidal`, `curlStreamSolenoidal`,
  `velocityGradForm_curlStreamVec`, `temamTrilinearForm_curlStreamVec`.
- `annulusStreamFun`, `annulusVortex`, `unitAnnulusVortex`, `radialVortex`, `radialVortex2`,
  `galerkinGradForm_unitAnnulusVortex`, `linearIndependent_unitAnnulusVortex`,
  `not_finiteDimensional_solenoidalH10Submodule_unitDisk2D`,
  `galerkinTemamForm_eq_zero_of_mem_span_unitAnnulusVortex`, `linearIndependent_radialVortex_pair`,
  `solenoidalOseenPicardMap_eq_of_mem_span_unitAnnulusVortex`.
- `nonBeltramiStreamFun`, `nonBeltramiVortex`, `galerkinTemamForm_nonBeltramiVortex_pos`,
  `exists_galerkinTemamForm_ne_zero_unitDisk2D`, `solenoidalOseenPicardMap_nonBeltramiVortex_ne`.

## Source correspondence

- Supports the function-space standing hypotheses (Section 2 of `AAPicardNewton_7_30_25.tex`),
  intended-domain non-vacuity of the Anderson-accelerated Picard–Newton trajectories (Section 3),
  and concrete solenoidal Sobolev witnesses on `Ω = B(0, 1)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08855

open Bornology Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- Local `NormedAddCommGroup` instance on `SobolevH10Vec`. -/
local instance (priority := high) instNormedAddCommGroupSobolevH10Vec_vw {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `InnerProductSpace` instance on `SobolevH10Vec`. -/
local instance (priority := high) instInnerProductSpaceSobolevH10Vec_vw {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `NormedSpace` instance on `SobolevH10Vec`. -/
local instance (priority := high) instNormedSpaceSobolevH10Vec_vw {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `AddCommGroup` instance on `SobolevH10Vec`. -/
local instance (priority := high) instAddCommGroupSobolevH10Vec_vw {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    AddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `Module` instance on `SobolevH10Vec`. -/
local instance (priority := high) instModuleSobolevH10Vec_vw {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    Module ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `AddCommGroup` instance on submodules of `SobolevH10Vec`. -/
local instance (priority := high) instAddCommGroupSubmoduleSobolevH10Vec_vw {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (V : Submodule ℝ (SobolevH10Vec Ω)) : AddCommGroup V := Submodule.addCommGroup V
/-- Local `Module` instance on submodules of `SobolevH10Vec`. -/
local instance (priority := high) instModuleSubmoduleSobolevH10Vec_vw {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (V : Submodule ℝ (SobolevH10Vec Ω)) : Module ℝ V := Submodule.module V

/-! ### Section 1: Open Unit Disk Geometry in `ℝ²` -/

/-- The open unit disk `B(0, 1) ⊆ ℝ²` as an `Opens (EuclideanSpace ℝ (Fin 2))` domain. -/
def unitDisk2D : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

theorem unitDisk2D_def :
    unitDisk2D = ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ := by rfl

@[simp, grind =]
theorem coe_unitDisk2D : (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1 := by rfl

@[simp, grind =]
theorem mem_unitDisk2D_iff (x : EuclideanSpace ℝ (Fin 2)) : x ∈ unitDisk2D ↔ ‖x‖ < 1 := by
  change x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ ‖x‖ < 1
  simp [Metric.mem_ball, dist_zero_right]

theorem zero_mem_unitDisk2D : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitDisk2D := by simp

/-- `unitDisk2D` is nonempty. -/
theorem nonempty_unitDisk2D : (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨0, zero_mem_unitDisk2D⟩

/-- `unitDisk2D` is metrically bounded in `ℝ²`. -/
theorem isBounded_unitDisk2D : IsBounded (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) :=
  Metric.isBounded_ball

/-- `unitDisk2D` is topologically connected in `ℝ²`. -/
theorem isConnected_unitDisk2D : IsConnected (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) :=
  (Metric.isPathConnected_ball zero_lt_one).isConnected

/-- `unitDisk2D` is preconnected in `ℝ²`. -/
theorem isPreconnected_unitDisk2D : IsPreconnected (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) :=
  isConnected_unitDisk2D.isPreconnected

/-- Explicit Dirichlet Poincaré bound on `unitDisk2D` with constant `2`. -/
theorem poincare_unitDisk2D (u : SobolevH10Vec unitDisk2D) :
    formNorm (velocityL2Form unitDisk2D) u ≤ 2 * formNorm (velocityGradForm unitDisk2D) u := by
  simpa using poincare_velocityH10_of_subset_ball (c := (0 : EuclideanSpace ℝ (Fin 2)))
    (R := 1) zero_le_one Subset.rfl u

attribute [irreducible] unitDisk2D

private theorem generic_temam_grad_bound {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) :
    ∃ M > 0, ∀ (V : Submodule ℝ (SobolevH10Vec Ω)) (u v w : V),
      |galerkinTemamForm hb hd1 hd3 V u v w| ≤
        M * formNorm (galerkinGradForm V) u * formNorm (galerkinGradForm V) v *
          formNorm (galerkinGradForm V) w := by
  obtain ⟨Cp, hCp_pos, hCp⟩ := exists_poincare_velocityH10 (Ω := Ω) hb
  obtain ⟨M, hM_pos, _, hM⟩ := exists_temamCoupledConst hb hd1 hd3 hCp_pos hCp
  exact ⟨M, hM_pos, fun V u v w ↦ by
    simpa only [galerkinTemamForm_apply, formNorm_galerkinGradForm_eq] using hM u.1 v.1 w.1⟩

/-- Existence of a positive Temam trilinear continuity constant `M > 0` on
`solenoidalH10Submodule unitDisk2D` relative to `galerkinGradForm`. -/
theorem exists_temamBound_unitDisk2D
    (hb : IsBounded (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) := isBounded_unitDisk2D)
    (hd1 : 1 ≤ 2 := by decide) (hd3 : 2 ≤ 3 := by decide) :
    ∃ M > 0, ∀ u v w : solenoidalH10Submodule unitDisk2D,
      |galerkinTemamForm (Ω := unitDisk2D) hb hd1 hd3 (solenoidalH10Submodule unitDisk2D) u v w| ≤
        M * formNorm (galerkinGradForm (Ω := unitDisk2D) (solenoidalH10Submodule unitDisk2D)) u *
          formNorm (galerkinGradForm (Ω := unitDisk2D) (solenoidalH10Submodule unitDisk2D)) v *
          formNorm (galerkinGradForm (Ω := unitDisk2D) (solenoidalH10Submodule unitDisk2D)) w := by
  obtain ⟨M, hM, hsub⟩ := generic_temam_grad_bound (Ω := unitDisk2D) hb hd1 hd3
  exact ⟨M, hM, hsub _⟩

/-! ### Section 2: Smooth Planar Stream-Function Curl Embedding -/

section StreamCurl

private abbrev e2D (i : Fin 2) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i (1 : ℝ)
private abbrev proj2D (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i

private theorem norm_e2D (i : Fin 2) : ‖e2D i‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i

/-- Pointwise planar curl `(-∂₁ g(x), ∂₀ g(x))` of a scalar stream function `g : ℝ² → ℝ`. -/
def planarStreamCurl (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦
    if j = 0 then -fderiv ℝ g x (EuclideanSpace.single 1 1)
    else fderiv ℝ g x (EuclideanSpace.single 0 1)

theorem planarStreamCurl_def (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarStreamCurl g x = WithLp.toLp 2 fun j : Fin 2 ↦
      if j = 0 then -fderiv ℝ g x (EuclideanSpace.single 1 1)
      else fderiv ℝ g x (EuclideanSpace.single 0 1) := by rfl

@[simp, grind =]
theorem planarStreamCurl_apply_zero (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarStreamCurl g x 0 = -fderiv ℝ g x (EuclideanSpace.single 1 1) := by rfl

@[simp, grind =]
theorem planarStreamCurl_apply_one (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarStreamCurl g x 1 = fderiv ℝ g x (EuclideanSpace.single 0 1) := by rfl

private theorem contDiff_fderiv_e2D {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ fderiv ℝ g x (e2D i)) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

private theorem tsupport_fderiv_e2D_subset (g : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 2) :
    tsupport (fun x ↦ fderiv ℝ g x (e2D i)) ⊆ tsupport g :=
  closure_minimal (fun x hx ↦ by
    by_contra hnot; exact hx (by simp [fderiv_of_notMem_tsupport ℝ hnot])) isClosed_closure

private theorem contDiff_planarStreamCurl_coord {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ planarStreamCurl g x j) := by
  fin_cases j
  · exact (contDiff_fderiv_e2D hg 1).neg
  · exact contDiff_fderiv_e2D hg 0

private theorem tsupport_planarStreamCurl_coord_subset
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (j : Fin 2) :
    tsupport (fun x ↦ planarStreamCurl g x j) ⊆ tsupport g := by
  fin_cases j
  · exact (tsupport_neg (fun x ↦ fderiv ℝ g x (e2D 1))).symm ▸ tsupport_fderiv_e2D_subset g 1
  · exact tsupport_fderiv_e2D_subset g 0

private def streamCurlCoordTestFun {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (ψ : 𝓓(Ω, ℝ)) (j : Fin 2) : 𝓓(Ω, ℝ) :=
  ⟨fun x ↦ planarStreamCurl (ψ : _ → ℝ) x j, contDiff_planarStreamCurl_coord ψ.contDiff j,
    ψ.hasCompactSupport.of_isClosed_subset isClosed_closure
      (tsupport_planarStreamCurl_coord_subset _ j),
    (tsupport_planarStreamCurl_coord_subset _ j).trans ψ.tsupport_subset⟩

private theorem streamCurlCoordTestFun_add {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (ψ₁ ψ₂ : 𝓓(Ω, ℝ)) (j : Fin 2) :
    streamCurlCoordTestFun (ψ₁ + ψ₂) j =
      streamCurlCoordTestFun ψ₁ j + streamCurlCoordTestFun ψ₂ j := by
  ext x
  have hd₁ := ψ₁.contDiff.differentiable (by simp) x
  have hd₂ := ψ₂.contDiff.differentiable (by simp) x
  fin_cases j
  · change -fderiv ℝ ((ψ₁ : _ → ℝ) + (ψ₂ : _ → ℝ)) x (e2D 1) =
      -fderiv ℝ (ψ₁ : _ → ℝ) x (e2D 1) + -fderiv ℝ (ψ₂ : _ → ℝ) x (e2D 1)
    rw [fderiv_add hd₁ hd₂, add_apply]; ring
  · change fderiv ℝ ((ψ₁ : _ → ℝ) + (ψ₂ : _ → ℝ)) x (e2D 0) =
      fderiv ℝ (ψ₁ : _ → ℝ) x (e2D 0) + fderiv ℝ (ψ₂ : _ → ℝ) x (e2D 0)
    rw [fderiv_add hd₁ hd₂, add_apply]

private theorem streamCurlCoordTestFun_smul {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (c : ℝ) (ψ : 𝓓(Ω, ℝ)) (j : Fin 2) :
    streamCurlCoordTestFun (c • ψ) j = c • streamCurlCoordTestFun ψ j := by
  ext x; have hd := ψ.contDiff.differentiable (by simp) x
  fin_cases j
  · change -fderiv ℝ (c • (ψ : _ → ℝ)) x (e2D 1) = c * -fderiv ℝ (ψ : _ → ℝ) x (e2D 1)
    rw [fderiv_const_smul hd, smul_apply, smul_eq_mul]; ring
  · change fderiv ℝ (c • (ψ : _ → ℝ)) x (e2D 0) = c * fderiv ℝ (ψ : _ → ℝ) x (e2D 0)
    rw [fderiv_const_smul hd, smul_apply, smul_eq_mul]

/-- Embedding of the planar curl `(-∂₁ ψ, ∂₀ ψ)` of a smooth compactly supported stream function
`ψ ∈ 𝓓(Ω, ℝ)` into `SobolevH10Vec Ω`. -/
def curlStreamVec {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (ψ : 𝓓(Ω, ℝ)) : SobolevH10Vec Ω :=
  WithLp.toLp 2 fun j : Fin 2 ↦ ⟨W1p.ofTestFunctionₗ volume Ω 2 (streamCurlCoordTestFun ψ j),
    W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩

@[simp, grind =]
theorem curlStreamVec_add {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (ψ₁ ψ₂ : 𝓓(Ω, ℝ)) :
    curlStreamVec (ψ₁ + ψ₂) = curlStreamVec ψ₁ + curlStreamVec ψ₂ :=
  PiLp.ext fun j ↦ Subtype.ext <| by
    change W1p.ofTestFunctionₗ volume Ω 2 (streamCurlCoordTestFun (ψ₁ + ψ₂) j) = _
    rw [streamCurlCoordTestFun_add, map_add]; rfl

@[simp, grind =]
theorem curlStreamVec_smul {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (c : ℝ) (ψ : 𝓓(Ω, ℝ)) :
    curlStreamVec (c • ψ) = c • curlStreamVec ψ :=
  PiLp.ext fun j ↦ Subtype.ext <| by
    change W1p.ofTestFunctionₗ volume Ω 2 (streamCurlCoordTestFun (c • ψ) j) = _
    rw [streamCurlCoordTestFun_smul, map_smul]; rfl

@[simp, grind =]
theorem curlStreamVec_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))} :
    curlStreamVec (0 : 𝓓(Ω, ℝ)) = 0 := by simpa using curlStreamVec_smul (0 : ℝ) (0 : 𝓓(Ω, ℝ))

@[simp, grind =]
theorem curlStreamVec_neg {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (ψ : 𝓓(Ω, ℝ)) :
    curlStreamVec (-ψ) = -curlStreamVec ψ := by simpa using curlStreamVec_smul (-1 : ℝ) ψ

@[simp, grind =]
theorem curlStreamVec_sub {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (ψ₁ ψ₂ : 𝓓(Ω, ℝ)) :
    curlStreamVec (ψ₁ - ψ₂) = curlStreamVec ψ₁ - curlStreamVec ψ₂ := by
  rw [sub_eq_add_neg, curlStreamVec_add, curlStreamVec_neg, sub_eq_add_neg]

/-- Almost-everywhere evaluation of `W1p.value` on `curlStreamVec ψ`. -/
theorem value_curlStreamVec_ae {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (ψ : 𝓓(Ω, ℝ)) (j : Fin 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      W1p.value (curlStreamVec ψ j : W1p volume Ω 2) x =
        planarStreamCurl (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x j :=
  W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) (streamCurlCoordTestFun ψ j)

/-- Almost-everywhere evaluation of `w1pPartialDerivL` on `curlStreamVec ψ`. -/
theorem w1pPartialDerivL_curlStreamVec_ae {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (ψ : 𝓓(Ω, ℝ)) (i j : Fin 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      w1pPartialDerivL i (curlStreamVec ψ j : W1p volume Ω 2) x =
        fderiv ℝ (fun y ↦ planarStreamCurl (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) y j) x
          (EuclideanSpace.single i 1) :=
  w1pPartialDerivL_ofTestFunctionₗ_ae i (streamCurlCoordTestFun ψ j)

/-- Every planar stream-function curl `curlStreamVec ψ` has vanishing weak divergence and therefore
belongs to `solenoidalH10Submodule Ω`. -/
theorem curlStreamVec_mem_solenoidal {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (ψ : 𝓓(Ω, ℝ)) :
    curlStreamVec ψ ∈ solenoidalH10Submodule Ω := by
  rw [mem_solenoidalH10Submodule_iff, sobolevDivH10L_apply, sobolevDivL_apply, Fin.sum_univ_two,
    sobolevH10VecInclL_apply, sobolevH10VecInclL_apply]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (w1pPartialDerivL 0 (curlStreamVec ψ 0 : W1p volume Ω 2))
      (w1pPartialDerivL 1 (curlStreamVec ψ 1 : W1p volume Ω 2)),
    w1pPartialDerivL_curlStreamVec_ae ψ 0 0, w1pPartialDerivL_curlStreamVec_ae ψ 1 1,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    with x hadd h0 h1 hz
  rw [hadd, Pi.add_apply, h0, h1, hz, Pi.zero_apply]
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := ψ
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (ψ.contDiff.fderiv_right (m := (2 : ℕ∞)) (by simp)).differentiable (by simp) x
  have hf0 : fderiv ℝ (fun y ↦ planarStreamCurl g y 0) x (e2D 0) =
      -(fderiv ℝ (fderiv ℝ g) x (e2D 0) (e2D 1)) := by
    change fderiv ℝ (-fun y ↦ fderiv ℝ g y (e2D 1)) x (e2D 0) = _
    rw [(hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const (e2D 1) x)).neg.fderiv]; simp
  have hf1 : fderiv ℝ (fun y ↦ planarStreamCurl g y 1) x (e2D 1) =
      fderiv ℝ (fderiv ℝ g) x (e2D 1) (e2D 0) := by
    change fderiv ℝ (fun y ↦ fderiv ℝ g y (e2D 0)) x (e2D 1) = _
    rw [(hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const (e2D 0) x)).fderiv]; simp
  rw [hf0, hf1, (ψ.contDiff.contDiffAt.isSymmSndFDerivAt (by simp)) (e2D 0) (e2D 1),
    neg_add_cancel]

/-- Linear map embedding `𝓓(Ω, ℝ)` directly into `solenoidalH10Submodule Ω` via `curlStreamVec`. -/
def curlStreamSolenoidal {Ω : Opens (EuclideanSpace ℝ (Fin 2))} :
    𝓓(Ω, ℝ) →ₗ[ℝ] solenoidalH10Submodule Ω where
  toFun ψ := ⟨curlStreamVec ψ, curlStreamVec_mem_solenoidal ψ⟩
  map_add' ψ₁ ψ₂ := Subtype.ext (curlStreamVec_add ψ₁ ψ₂)
  map_smul' c ψ := Subtype.ext (curlStreamVec_smul c ψ)

theorem curlStreamSolenoidal_def {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (ψ : 𝓓(Ω, ℝ)) :
    curlStreamSolenoidal ψ = ⟨curlStreamVec ψ, curlStreamVec_mem_solenoidal ψ⟩ := by rfl

@[simp, grind =]
theorem coe_curlStreamSolenoidal {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (ψ : 𝓓(Ω, ℝ)) :
    (curlStreamSolenoidal ψ : SobolevH10Vec Ω) = curlStreamVec ψ := by rfl

/-- Smooth integral representation of `velocityGradForm Ω` on planar stream-function curls. -/
theorem velocityGradForm_curlStreamVec {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (ψ₁ ψ₂ : 𝓓(Ω, ℝ)) :
    velocityGradForm Ω (curlStreamVec ψ₁) (curlStreamVec ψ₂) =
      ∑ j : Fin 2, ∑ i : Fin 2, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        fderiv ℝ (fun y ↦ planarStreamCurl (ψ₁ : EuclideanSpace ℝ (Fin 2) → ℝ) y j) x
          (EuclideanSpace.single i 1) *
        fderiv ℝ (fun y ↦ planarStreamCurl (ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ) y j) x
          (EuclideanSpace.single i 1) := by
  rw [velocityGradForm_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sobolevH10VecGradL_apply, sobolevH10VecGradL_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [w1pPartialDerivL_curlStreamVec_ae ψ₁ i j,
    w1pPartialDerivL_curlStreamVec_ae ψ₂ i j] with x h₁ h₂
  rw [real_inner_comm, RCLike.inner_apply, conj_trivial, h₁, h₂]

/-- Smooth-left integral representation of `temamTrilinearForm` when the first two arguments are
planar stream-function curls and the third argument is an arbitrary `w ∈ SobolevH10Vec Ω`. -/
theorem temamTrilinearForm_curlStreamVec_left {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (hd1 : 1 ≤ 2) (hd3 : 2 ≤ 3)
    (ψ₁ ψ₂ : 𝓓(Ω, ℝ)) (w : SobolevH10Vec Ω) :
    temamTrilinearForm hb hd1 hd3 (curlStreamVec ψ₁) (curlStreamVec ψ₂) w =
      ∑ i : Fin 2, ∑ j : Fin 2, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        planarStreamCurl (ψ₁ : EuclideanSpace ℝ (Fin 2) → ℝ) x i *
          fderiv ℝ (fun y ↦ planarStreamCurl (ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ) y j) x
            (EuclideanSpace.single i 1) *
          W1p.value (w j : W1p volume Ω 2) x := by
  rw [temamTrilinearForm_eq_convective_of_mem_solenoidal hb hd1 hd3
    (curlStreamVec_mem_solenoidal ψ₁), sobolevConvectiveForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ?_
  filter_upwards [value_curlStreamVec_ae ψ₁ i, w1pPartialDerivL_curlStreamVec_ae ψ₂ i j]
    with x h₁ h₂
  rw [h₁, h₂]

/-- Exact smooth integral representation of `temamTrilinearForm` on any triple of planar
stream-function curls `curlStreamVec ψ₁`, `curlStreamVec ψ₂`, `curlStreamVec ψ₃`. -/
theorem temamTrilinearForm_curlStreamVec {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (hd1 : 1 ≤ 2) (hd3 : 2 ≤ 3)
    (ψ₁ ψ₂ ψ₃ : 𝓓(Ω, ℝ)) :
    temamTrilinearForm hb hd1 hd3 (curlStreamVec ψ₁) (curlStreamVec ψ₂) (curlStreamVec ψ₃) =
      ∑ i : Fin 2, ∑ j : Fin 2, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        planarStreamCurl (ψ₁ : EuclideanSpace ℝ (Fin 2) → ℝ) x i *
          fderiv ℝ (fun y ↦ planarStreamCurl (ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ) y j) x
            (EuclideanSpace.single i 1) *
          planarStreamCurl (ψ₃ : EuclideanSpace ℝ (Fin 2) → ℝ) x j := by
  rw [temamTrilinearForm_curlStreamVec_left]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ?_
  filter_upwards [value_curlStreamVec_ae ψ₃ j] with x h₃; rw [h₃]

/-- Disjointly supported stream functions have `velocityGradForm`-orthogonal curls. -/
theorem velocityGradForm_curlStreamVec_eq_zero_of_disjoint
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {ψ₁ ψ₂ : 𝓓(Ω, ℝ)}
    (hdisj : Disjoint (tsupport (ψ₁ : EuclideanSpace ℝ (Fin 2) → ℝ))
      (tsupport (ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ))) :
    velocityGradForm Ω (curlStreamVec ψ₁) (curlStreamVec ψ₂) = 0 := by
  rw [velocityGradForm_curlStreamVec]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  have hpt (x : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (fun y ↦ planarStreamCurl (ψ₁ : _ → ℝ) y j) x (e2D i) *
        fderiv ℝ (fun y ↦ planarStreamCurl (ψ₂ : _ → ℝ) y j) x (e2D i) = 0 := by
    by_cases hx : x ∈ tsupport (ψ₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    · have hx₂ := Set.disjoint_left.mp hdisj hx
      have hx₂' : x ∉ tsupport (fun y ↦
          fderiv ℝ (fun z ↦ planarStreamCurl (ψ₂ : _ → ℝ) z j) y (e2D i)) :=
        fun hm ↦ hx₂ (tsupport_planarStreamCurl_coord_subset _ j
          (tsupport_fderiv_e2D_subset _ i hm))
      rw [image_eq_zero_of_notMem_tsupport hx₂', mul_zero]
    · have hx₁' : x ∉ tsupport (fun y ↦
          fderiv ℝ (fun z ↦ planarStreamCurl (ψ₁ : _ → ℝ) z j) y (e2D i)) :=
        fun hm ↦ hx (tsupport_planarStreamCurl_coord_subset _ j
          (tsupport_fderiv_e2D_subset _ i hm))
      rw [image_eq_zero_of_notMem_tsupport hx₁', zero_mul]
  simp [hpt]

/-- Disjointly supported stream functions have vanishing cross-convection in `SobolevH10Vec Ω`. -/
theorem temamTrilinearForm_curlStreamVec_eq_zero_of_disjoint
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (hd1 : 1 ≤ 2) (hd3 : 2 ≤ 3)
    {ψ₁ ψ₂ : 𝓓(Ω, ℝ)}
    (hdisj : Disjoint (tsupport (ψ₁ : EuclideanSpace ℝ (Fin 2) → ℝ))
      (tsupport (ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ)))
    (w : SobolevH10Vec Ω) :
    temamTrilinearForm hb hd1 hd3 (curlStreamVec ψ₁) (curlStreamVec ψ₂) w = 0 := by
  rw [temamTrilinearForm_curlStreamVec_left]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hpt (x : EuclideanSpace ℝ (Fin 2)) :
      planarStreamCurl (ψ₁ : _ → ℝ) x i *
        fderiv ℝ (fun y ↦ planarStreamCurl (ψ₂ : _ → ℝ) y j) x (e2D i) *
        W1p.value (w j : W1p volume Ω 2) x = 0 := by
    by_cases hx : x ∈ tsupport (ψ₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    · have hx₂ := Set.disjoint_left.mp hdisj hx
      have hx₂' : x ∉ tsupport (fun y ↦
          fderiv ℝ (fun z ↦ planarStreamCurl (ψ₂ : _ → ℝ) z j) y (e2D i)) :=
        fun hm ↦ hx₂ (tsupport_planarStreamCurl_coord_subset _ j
          (tsupport_fderiv_e2D_subset _ i hm))
      rw [image_eq_zero_of_notMem_tsupport hx₂', mul_zero, zero_mul]
    · have hx₁' : x ∉ tsupport (fun y ↦ planarStreamCurl (ψ₁ : _ → ℝ) y i) :=
        fun hm ↦ hx (tsupport_planarStreamCurl_coord_subset _ i hm)
      rw [image_eq_zero_of_notMem_tsupport hx₁', zero_mul, zero_mul]
  simp [hpt]

/-- If `ψ ∈ 𝓓(Ω, ℝ)` takes a nonzero value at some point `x₀`, then `curlStreamVec ψ ≠ 0`. -/
theorem curlStreamVec_ne_zero_of_apply_ne_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {ψ : 𝓓(Ω, ℝ)} {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : ψ x₀ ≠ 0) :
    curlStreamVec ψ ≠ 0 := by
  intro h0
  have h1 : (curlStreamVec ψ 1 : W1p volume Ω 2) = 0 := by
    simpa using congrArg (fun u : SobolevH10Vec Ω ↦ (u 1 : W1p volume Ω 2)) h0
  have hval0 : W1p.value (curlStreamVec ψ 1 : W1p volume Ω 2) = 0 := by
    rw [h1, ← W1p.valueL_apply, map_zero]
  have hae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x (e2D 0) = 0 := by
    filter_upwards [value_curlStreamVec_ae ψ 1,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))] with x hv hz
    have hv' : W1p.value (curlStreamVec ψ 1 : W1p volume Ω 2) x = 0 := by
      rw [hval0, hz, Pi.zero_apply]
    simpa [planarStreamCurl_apply_one] using hv.symm.trans hv'
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x (e2D 0)) :=
    (contDiff_fderiv_e2D ψ.contDiff 0).continuous
  have hzero_all (x : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x (e2D 0) = 0 := by
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    · by_contra hne
      let U := (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩
        {y | fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) y (e2D 0) ≠ 0}
      have hUopen : IsOpen U := Ω.isOpen.inter (isOpen_ne.preimage hcont)
      have hUpos : 0 < volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) U := by
        rw [Measure.restrict_apply hUopen.measurableSet, inter_eq_left.mpr inter_subset_left]
        exact hUopen.measure_pos volume ⟨x, hx, hne⟩
      exact hUpos.ne' (measure_mono_null (fun _ hy ↦ hy.2) hae)
    · rw [fderiv_of_notMem_tsupport ℝ (fun hm ↦ hx (ψ.tsupport_subset hm))]; simp
  let line : ℝ → ℝ := fun t ↦ ψ (x₀ + t • e2D 0)
  have hderiv (t : ℝ) : HasDerivAt line
      (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ + t • e2D 0) (e2D 0)) t :=
    (ψ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const (e2D 0)).const_add x₀)
  obtain ⟨R, hR⟩ := ψ.hasCompactSupport.isBounded.subset_ball x₀
  let t : ℝ := max R 0 + 1
  have hconst : line t = line 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ by rw [(hderiv s).deriv, hzero_all]) t 0
  have hnotmem : x₀ + t • e2D 0 ∉ tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun hm ↦ by
    have hlt := Metric.mem_ball.mp (hR hm)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_e2D, mul_one,
      Real.norm_of_nonneg (by positivity)] at hlt
    linarith [le_max_left R 0]
  exact hx₀ ((show line 0 = ψ x₀ by simp [line]).symm.trans
    (hconst.symm.trans (image_eq_zero_of_notMem_tsupport
      (f := (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)) hnotmem)))

/-- Weak gradient orthogonality: `∑ j, ∫_Ω ∂_j P(x) u_j(x) dx = 0` for `P ∈ 𝓓(Ω, ℝ)` and
`u ∈ solenoidalH10Submodule Ω`. -/
theorem sum_integral_fderiv_mul_solenoidal_eq_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (P : 𝓓(Ω, ℝ))
    {u : SobolevH10Vec Ω} (hu : u ∈ solenoidalH10Submodule Ω) :
    (∑ j : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      fderiv ℝ (P : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1) *
        W1p.value (u j : W1p volume Ω 2) x) = 0 := by
  let q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    W1p.value (W1p.ofTestFunctionₗ volume Ω 2 P)
  have hterm (j : Fin d) :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        fderiv ℝ (P : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1) *
          W1p.value (u j : W1p volume Ω 2) x) =
      -⟪w1pPartialDerivL (Ω := Ω) j (sobolevH10VecInclL (Ω := Ω) u j), q⟫_ℝ := by
    let ej := EuclideanSpace.single j (1 : ℝ)
    have hweak := (W1p.hasWeakFDerivOn (u j : W1p volume Ω 2)).hasWeakLineDerivOn ej
    have hibp := hweak.integral_lineDeriv_smul_eq_neg_integral_smul P
    have hlhs : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        fderiv ℝ (P : _ → ℝ) x ej * W1p.value (u j : W1p volume Ω 2) x) =
        ∫ x, lineDeriv ℝ (P : _ → ℝ) x ej • W1p.value (u j : W1p volume Ω 2) x := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).trans ?_
      · rw [fderiv_of_notMem_tsupport ℝ (fun hm ↦ hx (P.tsupport_subset hm)),
          zero_apply, zero_mul]
      · exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          dsimp only
          rw [(P.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, smul_eq_mul])
    have hrhs : (∫ x, (P : _ → ℝ) x • innerSL ℝ (W1p.gradient (u j : W1p volume Ω 2) x) ej) =
        ⟪w1pPartialDerivL (Ω := Ω) j (sobolevH10VecInclL (Ω := Ω) u j), q⟫_ℝ := by
      rw [L2.inner_def, sobolevH10VecInclL_apply (Ω := Ω)]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm.trans
        (integral_congr_ae ?_)
      · rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (P.tsupport_subset hm)), zero_smul]
      · filter_upwards [w1pPartialDerivL_apply_ae (Ω := Ω) j (u j : W1p volume Ω 2),
          W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) P] with x hpd hP
        rw [innerSL_apply_apply, ← hpd, smul_eq_mul, RCLike.inner_apply, conj_trivial]
        dsimp only [q]; rw [hP]
    exact hlhs.trans (hibp.trans (congrArg Neg.neg hrhs))
  have hdiv : (∑ j : Fin d, w1pPartialDerivL (Ω := Ω) j (sobolevH10VecInclL (Ω := Ω) u j)) = 0 := by
    have h0 := (mem_solenoidalH10Submodule_iff u).mp hu
    rwa [sobolevDivH10L_apply, sobolevDivL_apply] at h0
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_neg_distrib, ← sum_inner, hdiv,
    inner_zero_left, neg_zero]

end StreamCurl

/-! ### Section 3: Radial Stream-Function Calculus and Disjoint Annulus Beltrami Vortices -/

section RadialAnnulusVortices

private theorem hasFDerivAt_comp_norm_sq {F : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hF : DifferentiableAt ℝ F (‖x‖ ^ 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ F (‖y‖ ^ 2))
      (deriv F (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
  hF.hasDerivAt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt

private theorem fderiv_comp_norm_sq_e2D {F : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hF : DifferentiableAt ℝ F (‖x‖ ^ 2)) (i : Fin 2) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ F (‖y‖ ^ 2)) x (e2D i) =
      2 * deriv F (‖x‖ ^ 2) * x i := by
  rw [(hasFDerivAt_comp_norm_sq hF).fderiv]
  simp only [smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial,
    one_mul, smul_eq_mul]
  ring

private theorem planarStreamCurl_comp_norm_sq_zero {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarStreamCurl (fun y ↦ χ (‖y‖ ^ 2)) x 0 = -(2 * deriv χ (‖x‖ ^ 2) * x 1) := by
  rw [planarStreamCurl_apply_zero]
  exact congrArg Neg.neg (fderiv_comp_norm_sq_e2D (hχ.differentiable (by simp) _) 1)

private theorem planarStreamCurl_comp_norm_sq_one {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarStreamCurl (fun y ↦ χ (‖y‖ ^ 2)) x 1 = 2 * deriv χ (‖x‖ ^ 2) * x 0 := by
  rw [planarStreamCurl_apply_one]
  exact fderiv_comp_norm_sq_e2D (hχ.differentiable (by simp) _) 0

private theorem fderiv_radial_mul_coord {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (k i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ w (‖y‖ ^ 2) * y k) x (e2D i) =
      2 * deriv w (‖x‖ ^ 2) * x i * x k + w (‖x‖ ^ 2) * (e2D i k) := by
  let f1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ w (‖y‖ ^ 2)
  let f2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y k
  have hd₁ : HasFDerivAt f1 (deriv w (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
    hasFDerivAt_comp_norm_sq (hw.differentiable (by simp) _)
  have hd₂ : HasFDerivAt f2 (proj2D k) x := (proj2D k).hasFDerivAt
  change fderiv ℝ (fun y ↦ f1 y * f2 y) x (e2D i) = _
  rw [fderiv_fun_mul hd₁.differentiableAt hd₂.differentiableAt, hd₁.fderiv, hd₂.fderiv,
    add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
    PiLp.proj_apply]
  dsimp only [f1, f2]
  simp only [smul_eq_mul]
  ring

private theorem convective_radial_stream_pointwise {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    (∑ i : Fin 2,
      planarStreamCurl (fun y ↦ χ (‖y‖ ^ 2)) x i *
        fderiv ℝ (fun y ↦ planarStreamCurl (fun z ↦ χ (‖z‖ ^ 2)) y j) x (e2D i)) =
      -((2 * deriv χ (‖x‖ ^ 2)) ^ 2 * x j) := by
  let w : ℝ → ℝ := fun s ↦ 2 * deriv χ s
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := contDiff_const.mul (contDiff_infty_iff_deriv.mp hχ).2
  have hc0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ planarStreamCurl (fun z ↦ χ (‖z‖ ^ 2)) y 0) =
      fun y ↦ -(w (‖y‖ ^ 2) * y 1) :=
    funext fun y ↦ planarStreamCurl_comp_norm_sq_zero hχ y
  have hc1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ planarStreamCurl (fun z ↦ χ (‖z‖ ^ 2)) y 1) =
      fun y ↦ w (‖y‖ ^ 2) * y 0 :=
    funext fun y ↦ planarStreamCurl_comp_norm_sq_one hχ y
  have he00 : e2D 0 0 = 1 := by simp [e2D]
  have he01 : e2D 0 1 = 0 := by simp [e2D]
  have he10 : e2D 1 0 = 0 := by simp [e2D]
  have he11 : e2D 1 1 = 1 := by simp [e2D]
  rw [Fin.sum_univ_two]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [hc0]
    have hd (i : Fin 2) :
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(w (‖y‖ ^ 2) * y 1)) x (e2D i) =
          -(2 * deriv w (‖x‖ ^ 2) * x i * x 1 + w (‖x‖ ^ 2) * e2D i 1) := by
      let g1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ w (‖y‖ ^ 2) * y 1
      change fderiv ℝ (-g1) x (e2D i) = _
      rw [fderiv_neg, neg_apply, fderiv_radial_mul_coord hw 1 i x]
    rw [hd 0, hd 1, planarStreamCurl_comp_norm_sq_zero hχ, planarStreamCurl_comp_norm_sq_one hχ,
      he01, he11]
    dsimp [w]; ring
  · rw [hc1, fderiv_radial_mul_coord hw 0 0 x, fderiv_radial_mul_coord hw 0 1 x,
      planarStreamCurl_comp_norm_sq_zero hχ, planarStreamCurl_comp_norm_sq_one hχ, he00, he10]
    dsimp [w]; ring

private def radialPressurePrim (w : ℝ → ℝ) (b s : ℝ) : ℝ :=
  -∫ t in s..b, (1 / 2 : ℝ) * (w t) ^ 2

private theorem hasDerivAt_radialPressurePrim {w : ℝ → ℝ} (hw : Continuous w) (b s : ℝ) :
    HasDerivAt (radialPressurePrim w b) ((1 / 2 : ℝ) * (w s) ^ 2) s := by
  have hg : Continuous (fun t ↦ (1 / 2 : ℝ) * (w t) ^ 2) := continuous_const.mul (hw.pow 2)
  have heq : radialPressurePrim w b = fun r ↦ ∫ t in b..r, (1 / 2 : ℝ) * (w t) ^ 2 :=
    funext fun r ↦ by dsimp [radialPressurePrim]; rw [intervalIntegral.integral_symm, neg_neg]
  rw [heq]
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable b s)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

private theorem contDiff_radialPressurePrim {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (radialPressurePrim w b) := by
  have hderiv : deriv (radialPressurePrim w b) = fun s ↦ (1 / 2 : ℝ) * (w s) ^ 2 :=
    funext fun s ↦ (hasDerivAt_radialPressurePrim hw.continuous b s).deriv
  have hdiff : Differentiable ℝ (radialPressurePrim w b) :=
    fun s ↦ (hasDerivAt_radialPressurePrim hw.continuous b s).differentiableAt
  exact contDiff_infty_iff_deriv.mpr ⟨hdiff, hderiv ▸ contDiff_const.mul (hw.pow 2)⟩

private theorem radialPressurePrim_eq_zero_of_le {w : ℝ → ℝ} {b s : ℝ}
    (hw : ∀ t, b ≤ t → w t = 0) (hbs : b ≤ s) : radialPressurePrim w b s = 0 := by
  dsimp [radialPressurePrim]
  rw [intervalIntegral.integral_symm, neg_neg]
  exact (intervalIntegral.integral_congr fun t ht ↦ by
    rw [Set.uIcc_of_le hbs] at ht; simp [hw t ht.1]).trans intervalIntegral.integral_zero

private theorem radial_stream_self_eq_zero_of_subset
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hd1 : 1 ≤ 2) (hd3 : 2 ≤ 3)
    (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {b : ℝ} (hb_pos : 0 < b) (hb_lt : b < 1)
    (hχ_zero : ∀ s, b ≤ s → χ s = 0) (ψ : 𝓓(Ω, ℝ))
    (hψ : ∀ x : EuclideanSpace ℝ (Fin 2), (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x = χ (‖x‖ ^ 2))
    {u : SobolevH10Vec Ω} (hu : u ∈ solenoidalH10Submodule Ω) :
    temamTrilinearForm hb hd1 hd3 (curlStreamVec ψ) (curlStreamVec ψ) u = 0 := by
  let bMid : ℝ := (b + 1) / 2
  have hb_lt_mid : b < bMid := by dsimp [bMid]; linarith
  have hmid_pos : 0 < bMid := hb_pos.trans hb_lt_mid
  have hmid_lt : bMid < 1 := by dsimp [bMid]; linarith
  let w : ℝ → ℝ := fun s ↦ 2 * deriv χ s
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := contDiff_const.mul (contDiff_infty_iff_deriv.mp hχ).2
  have hw_zero (t : ℝ) (hbt : bMid ≤ t) : w t = 0 := by
    have hev : χ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds (hb_lt_mid.trans_le hbt)) fun r (hr : b < r) ↦
        hχ_zero r hr.le
    dsimp [w]; rw [hev.deriv_eq]; simp
  let Pfun : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ radialPressurePrim w bMid (‖x‖ ^ 2)
  have hP_supp : tsupport Pfun ⊆ Metric.closedBall 0 (Real.sqrt bMid) := by
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    have hsq : bMid ≤ ‖x‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg bMid) hnot.le 2
      rwa [Real.sq_sqrt hmid_pos.le] at h1
    exact hx (radialPressurePrim_eq_zero_of_le hw_zero hsq)
  have hsqrt_lt : Real.sqrt bMid < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hmid_pos.le hmid_lt
  let P : 𝓓(Ω, ℝ) :=
    ⟨Pfun, (contDiff_radialPressurePrim hw bMid).comp (contDiff_norm_sq ℝ (n := (⊤ : ℕ∞))),
      (isCompact_closedBall 0 (Real.sqrt bMid)).of_isClosed_subset isClosed_closure hP_supp,
      hP_supp.trans fun x hx ↦ hball (Metric.mem_ball.mpr
        ((Metric.mem_closedBall.mp hx).trans_lt hsqrt_lt))⟩
  have hψ_eq : (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) = fun x ↦ χ (‖x‖ ^ 2) := funext hψ
  have hP_fderiv (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
      fderiv ℝ (P : EuclideanSpace ℝ (Fin 2) → ℝ) x (e2D j) = (w (‖x‖ ^ 2)) ^ 2 * x j := by
    have hd := hasDerivAt_radialPressurePrim hw.continuous bMid (‖x‖ ^ 2)
    change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ radialPressurePrim w bMid (‖y‖ ^ 2)) x
      (e2D j) = _
    rw [fderiv_comp_norm_sq_e2D hd.differentiableAt j, hd.deriv]; ring
  rw [temamTrilinearForm_curlStreamVec_left, Finset.sum_comm]
  have hint_smooth (i j : Fin 2) :
      Integrable (fun x ↦ planarStreamCurl (ψ : _ → ℝ) x i *
        fderiv ℝ (fun y ↦ planarStreamCurl (ψ : _ → ℝ) y j) x (e2D i) *
        W1p.value (u j : W1p volume Ω 2) x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (integrable_convective_component hb hd1 hd3 (curlStreamVec ψ) (curlStreamVec ψ) u i j).congr
      (by
        filter_upwards [value_curlStreamVec_ae ψ i, w1pPartialDerivL_curlStreamVec_ae ψ i j]
          with x h₁ h₂
        dsimp only [e2D]; rw [h₁, h₂])
  have hinner (j : Fin 2) :
      (∑ i : Fin 2, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        planarStreamCurl (ψ : _ → ℝ) x i *
          fderiv ℝ (fun y ↦ planarStreamCurl (ψ : _ → ℝ) y j) x (e2D i) *
          W1p.value (u j : W1p volume Ω 2) x) =
      -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        fderiv ℝ (P : EuclideanSpace ℝ (Fin 2) → ℝ) x (e2D j) *
          W1p.value (u j : W1p volume Ω 2) x) := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_smooth i j, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hconv : (∑ i : Fin 2, planarStreamCurl (ψ : _ → ℝ) x i *
        fderiv ℝ (fun y ↦ planarStreamCurl (ψ : _ → ℝ) y j) x (e2D i)) =
        -((2 * deriv χ (‖x‖ ^ 2)) ^ 2 * x j) := by
      rw [hψ_eq]; exact convective_radial_stream_pointwise hχ x j
    dsimp only
    rw [← Finset.sum_mul, hconv, hP_fderiv x j]
    dsimp [w]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ hinner j, Finset.sum_neg_distrib, neg_eq_zero]
  exact sum_integral_fderiv_mul_solenoidal_eq_zero P hu

/-- Any radial stream function `ψ(x) = χ(‖x‖²)` on `unitDisk2D` whose profile `χ ∈ C^∞(ℝ)`
vanishes on `[b, ∞)` (`0 < b < 1`) satisfies Beltrami self-convection orthogonality
`temamTrilinearForm hb hd1 hd3 (curlStreamVec ψ) (curlStreamVec ψ) v.1 = 0` for every
`v ∈ solenoidalH10Submodule unitDisk2D`. -/
theorem temamTrilinearForm_radial_stream_self_eq_zero
    (hb : IsBounded (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))
    (hd1 : 1 ≤ 2) (hd3 : 2 ≤ 3)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {b : ℝ} (hb_pos : 0 < b) (hb_lt : b < 1)
    (hχ_zero : ∀ s, b ≤ s → χ s = 0) (ψ : 𝓓(unitDisk2D, ℝ))
    (hψ : ∀ x : EuclideanSpace ℝ (Fin 2), (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x = χ (‖x‖ ^ 2))
    (v : solenoidalH10Submodule unitDisk2D) :
    temamTrilinearForm (Ω := unitDisk2D) hb hd1 hd3 (curlStreamVec ψ) (curlStreamVec ψ) v.1 = 0 :=
  radial_stream_self_eq_zero_of_subset hb hd1 hd3 (by rw [coe_unitDisk2D]) hχ hb_pos hb_lt
    hχ_zero ψ hψ v.2

private def annulusLo (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 4)
private def annulusHi (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 3)
private def annulusMid (n : ℕ) : ℝ := (annulusLo n + annulusHi n) / 2
private def annulusRad (n : ℕ) : ℝ := (annulusHi n - annulusLo n) / 8
private theorem annulusLo_pos (n : ℕ) : 0 < annulusLo n := by dsimp [annulusLo]; positivity
private theorem annulusHi_eq_two_mul_lo (n : ℕ) : annulusHi n = 2 * annulusLo n := by
  dsimp [annulusHi, annulusLo]; ring
private theorem annulusRad_pos (n : ℕ) : 0 < annulusRad n := by
  dsimp [annulusRad]; rw [annulusHi_eq_two_mul_lo]; linarith [annulusLo_pos n]
private theorem annulusHi_le_eighth (n : ℕ) : annulusHi n ≤ 1 / 8 :=
  (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 3 ≤ n + 3)).trans_eq (by norm_num)
private def annulusBump1D (n : ℕ) : ContDiffBump (annulusMid n) :=
  ⟨annulusRad n, 2 * annulusRad n, annulusRad_pos n, by linarith [annulusRad_pos n]⟩

private theorem tsupport_annulusComp_bounds (n : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ tsupport (fun y : EuclideanSpace ℝ (Fin 2) ↦ annulusBump1D n (‖y‖ ^ 2))) :
    annulusLo n < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 < annulusHi n := by
  have hmem : x ∈ {y : EuclideanSpace ℝ (Fin 2) |
      annulusMid n - 2 * annulusRad n ≤ ‖y‖ ^ 2 ∧
        ‖y‖ ^ 2 ≤ annulusMid n + 2 * annulusRad n} := by
    refine closure_minimal (fun y hy ↦ ?_) (isClosed_Icc.preimage (continuous_norm.pow 2)) hx
    by_contra hnot
    have hrad := annulusRad_pos n
    refine hy ((annulusBump1D n).zero_of_le_dist ?_)
    change 2 * annulusRad n ≤ |‖y‖ ^ 2 - annulusMid n|
    change ¬(annulusMid n - 2 * annulusRad n ≤ ‖y‖ ^ 2 ∧
      ‖y‖ ^ 2 ≤ annulusMid n + 2 * annulusRad n) at hnot
    rcases not_and_or.mp hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  obtain ⟨h1, h2⟩ := hmem
  have hlo := annulusLo_pos n; have hhi := annulusHi_eq_two_mul_lo n
  dsimp [annulusMid, annulusRad] at h1 h2; constructor <;> linarith

private theorem tsupport_annulusComp_subset_halfBall (n : ℕ) :
    tsupport (fun x : EuclideanSpace ℝ (Fin 2) ↦ annulusBump1D n (‖x‖ ^ 2)) ⊆
      Metric.closedBall 0 (1 / 2) := fun x hx ↦ by
  have hsq := (tsupport_annulusComp_bounds n hx).2.trans_le (annulusHi_le_eighth n)
  rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg x]

/-- Smooth compactly supported radial stream function `ψ_n ∈ 𝓓(unitDisk2D, ℝ)` supported strictly
inside the `n`-th dyadic annulus `{x ∈ ℝ² | 2^{-(n+4)} < ‖x‖² < 2^{-(n+3)}} ⊂ B(0, 1/2)`. -/
def annulusStreamFun (n : ℕ) : 𝓓(unitDisk2D, ℝ) :=
  ⟨fun x ↦ annulusBump1D n (‖x‖ ^ 2),
    ((annulusBump1D n).contDiff (n := (⊤ : ℕ∞))).comp (contDiff_norm_sq ℝ (n := (⊤ : ℕ∞))),
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)).of_isClosed_subset
      isClosed_closure (tsupport_annulusComp_subset_halfBall n),
    (tsupport_annulusComp_subset_halfBall n).trans fun x hx ↦ by
      rw [coe_unitDisk2D, Metric.mem_ball]
      exact (Metric.mem_closedBall.mp hx).trans_lt (by norm_num)⟩

private theorem exists_annulusStreamFun_eq_one (n : ℕ) :
    ∃ x₀ : EuclideanSpace ℝ (Fin 2), annulusStreamFun n x₀ = 1 := by
  have hmid_pos : 0 < annulusMid n := by
    dsimp [annulusMid]; rw [annulusHi_eq_two_mul_lo]; linarith [annulusLo_pos n]
  refine ⟨Real.sqrt (annulusMid n) • e2D 0, ?_⟩
  change annulusBump1D n (‖Real.sqrt (annulusMid n) • e2D 0‖ ^ 2) = 1
  rw [norm_smul, norm_e2D, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hmid_pos.le]
  exact (annulusBump1D n).one_of_mem_closedBall
    (Metric.mem_closedBall_self (annulusBump1D n).rIn_pos.le)

/-- Pairwise disjoint topological supports of `annulusStreamFun n` and `annulusStreamFun m` for
`n ≠ m`. -/
theorem disjoint_tsupport_annulusStreamFun {n m : ℕ} (hnm : n ≠ m) :
    Disjoint (tsupport (annulusStreamFun n : EuclideanSpace ℝ (Fin 2) → ℝ))
      (tsupport (annulusStreamFun m : EuclideanSpace ℝ (Fin 2) → ℝ)) := by
  rw [Set.disjoint_left]; intro x hxn hxm
  obtain ⟨hlo_n, hhi_n⟩ := tsupport_annulusComp_bounds n hxn
  obtain ⟨hlo_m, hhi_m⟩ := tsupport_annulusComp_bounds m hxm
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · linarith [show annulusHi m ≤ annulusLo n from
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)]
  · exact hnm rfl
  · linarith [show annulusHi n ≤ annulusLo m from
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)]

/-- Unnormalized `n`-th dyadic annulus radial vortex in `solenoidalH10Submodule unitDisk2D`. -/
def annulusVortex (n : ℕ) : solenoidalH10Submodule unitDisk2D :=
  ⟨curlStreamVec (annulusStreamFun n), curlStreamVec_mem_solenoidal (annulusStreamFun n)⟩

theorem annulusVortex_def (n : ℕ) :
    annulusVortex n =
      ⟨curlStreamVec (annulusStreamFun n), curlStreamVec_mem_solenoidal (annulusStreamFun n)⟩ := by
  rfl

@[simp, grind =]
theorem coe_annulusVortex (n : ℕ) :
    (annulusVortex n : SobolevH10Vec unitDisk2D) = curlStreamVec (annulusStreamFun n) := by rfl

attribute [irreducible] annulusVortex

private theorem ne_zero_of_eq {α : Type*} [Zero α] {x y : α} (h : x = y) (hy : y ≠ 0) : x ≠ 0 :=
  h ▸ hy

/-- Each `annulusVortex n` is nonzero in `solenoidalH10Submodule unitDisk2D`. -/
theorem annulusVortex_ne_zero (n : ℕ) : annulusVortex n ≠ 0 := by
  intro h0; obtain ⟨x₀, hx₀⟩ := exists_annulusStreamFun_eq_one n
  exact curlStreamVec_ne_zero_of_apply_ne_zero (by rw [hx₀]; exact one_ne_zero)
    ((coe_annulusVortex n).symm.trans (congrArg Subtype.val h0))

private theorem galerkinGradForm_eq_of_coe_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {V : Submodule ℝ (SobolevH10Vec Ω)} {u v : V} {u' v' : SobolevH10Vec Ω}
    (hu : u.1 = u') (hv : v.1 = v') : galerkinGradForm V u v = velocityGradForm Ω u' v' :=
  (galerkinGradForm_apply V u v).trans (congrArg₂ (fun x y ↦ velocityGradForm Ω x y) hu hv)

private theorem galerkinTemamForm_eq_of_coe_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {V : Submodule ℝ (SobolevH10Vec Ω)} {u v w : V} {u' v' w' : SobolevH10Vec Ω}
    (hu : u.1 = u') (hv : v.1 = v') (hw : w.1 = w') :
    galerkinTemamForm hb hd1 hd3 V u v w = temamTrilinearForm hb hd1 hd3 u' v' w' := by
  rw [galerkinTemamForm_apply, hu, hv, hw]

private theorem abstract_formNorm_unit {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {x u : E} (hpos : 0 < formNorm A x)
    (hu : u = (formNorm A x)⁻¹ • x) : formNorm A u = 1 := by
  rw [hu, formNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

private theorem abstract_ne_zero_of_formNorm_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {u : E} (h1 : formNorm A u = 1) : u ≠ 0 := by
  intro h0; rw [h0, formNorm_zero] at h1; norm_num at h1

private theorem abstract_orthonormal_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) {a u : ℕ → E}
    (hu : ∀ n, u n = (formNorm A (a n))⁻¹ • a n) (hunorm : ∀ n, formNorm A (u n) = 1)
    (horth : ∀ {i j}, i ≠ j → A (a i) (a j) = 0) (i j : ℕ) :
    A (u i) (u j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ← formNorm_sq hA (u i), hunorm, one_pow]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim, hu i, hu j, map_smul, map_smul,
      LinearMap.smul_apply, horth hij, smul_zero, smul_zero]

private theorem abstract_linearIndependent_of_orthonormal {E : Type*} [AddCommGroup E]
    [Module ℝ E] {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {u : ℕ → E}
    (horth : ∀ i j, A (u i) (u j) = if i = j then 1 else 0) : LinearIndependent ℝ u := by
  rw [linearIndependent_iff']; intro s c hsum i his
  have happ := congrArg (fun x ↦ A x (u i)) hsum
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    horth, map_zero, LinearMap.zero_apply] at happ
  simpa [his] using happ

private theorem abstract_linearIndependent_pair {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : A x y = 0) : LinearIndependent ℝ ![x, y] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at hg
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have happ := congrArg (fun z ↦ A z x) hg
    have hyx : A y x = 0 := (hA.symm y x).trans hxy
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      map_zero, LinearMap.zero_apply, hyx, mul_zero, add_zero] at happ
    exact (mul_eq_zero.mp happ).resolve_right (hA.apply_self_pos hx).ne'
  · have happ := congrArg (fun z ↦ A z y) hg
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      map_zero, LinearMap.zero_apply, hxy, mul_zero, zero_add] at happ
    exact (mul_eq_zero.mp happ).resolve_right (hA.apply_self_pos hy).ne'

private theorem abstract_mem_span_unit {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {a u : ℕ → E}
    (hpos : ∀ n, 0 < formNorm A (a n))
    (hu : ∀ n, u n = (formNorm A (a n))⁻¹ • a n) (n : ℕ) :
    a n ∈ Submodule.span ℝ (Set.range u) := by
  have heq : a n = formNorm A (a n) • u n := by
    rw [hu n, smul_smul, mul_inv_cancel₀ (hpos n).ne', one_smul]
  rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

private theorem abstract_trilin_unit_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {c₁ c₂ : ℝ} {x₁ x₂ u₁ u₂ v : E}
    (hu₁ : u₁ = c₁ • x₁) (hu₂ : u₂ = c₂ • x₂) (h0 : B x₁ x₂ v = 0) : B u₁ u₂ v = 0 := by
  rw [hu₁, hu₂, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, h0, smul_zero, smul_zero]

private theorem abstract_trilin_span_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {g : ℕ → E}
    (hbase : ∀ i j v, B (g i) (g j) v = 0) {u w : E}
    (hu : u ∈ Submodule.span ℝ (Set.range g))
    (hw : w ∈ Submodule.span ℝ (Set.range g)) (v : E) : B u w v = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    induction hw using Submodule.span_induction with
    | mem y hy => rcases hy with ⟨j, rfl⟩; exact hbase i j v
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]
    | smul c y _ ih => rw [map_smul, LinearMap.smul_apply, ih, smul_zero]
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, ih₁, ih₂, add_zero]
  | smul c x _ ih =>
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, ih, smul_zero]

private theorem stokesForcing_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ν : ℝ) (uStar v : solenoidalH10Submodule Ω) :
    (ν • solenoidalGradBilinL Ω uStar).toLinearMap v =
      ν * galerkinGradForm (solenoidalH10Submodule Ω) uStar v :=
  congrArg (ν * ·) (solenoidalGradBilinL_apply uStar v)

private theorem generic_dualFormNorm_stokesForcing {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {ν : ℝ} (hν : 0 ≤ ν)
    (uStar : solenoidalH10Submodule Ω) :
    dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
        (ν • solenoidalGradBilinL Ω uStar).toLinearMap =
      ν * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) uStar := by
  have hlin : (ν • solenoidalGradBilinL Ω uStar).toLinearMap =
      ν • galerkinGradForm (solenoidalH10Submodule Ω) uStar :=
    LinearMap.ext fun v ↦ stokesForcing_apply ν uStar v
  rw [hlin, dualFormNorm_smul, abs_of_nonneg hν,
    dualFormNorm_apply_left (isInnerProductForm_galerkinGradForm hb _) uStar]

private theorem generic_isWeakSteadyNS_stokesForcing {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (ν : ℝ) {uStar : solenoidalH10Submodule Ω}
    (hb0 : ∀ v, galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) uStar uStar v = 0) :
    IsWeakSteadyNSSolution (galerkinGradForm (solenoidalH10Submodule Ω))
      (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν
      (ν • solenoidalGradBilinL Ω uStar).toLinearMap uStar :=
  isWeakSteadyNSSolution_iff.mpr fun v ↦
    (congrArg (_ + ·) (hb0 v)).trans ((add_zero _).trans (stokesForcing_apply ν uStar v).symm)

private theorem generic_solenoidalOseenPicard_eq {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {ν : ℝ} (hν : 0 < ν) {uStar uPrev : solenoidalH10Submodule Ω}
    (hb0 : ∀ v, galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) uPrev uStar v = 0) :
    solenoidalOseenPicardMap hb hd1 hd3 hν (ν • solenoidalGradBilinL Ω uStar) uPrev = uStar :=
  (eq_solenoidalOseenPicardMap_of_isOseenPicardStep hb hd1 hd3 hν _
    (isOseenPicardStep_iff.mpr fun v ↦
      (congrArg (_ + ·) (hb0 v)).trans
        ((add_zero _).trans (stokesForcing_apply ν uStar v).symm))).symm

private theorem abstract_not_isOseenPicardStep_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {B : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hskew : ∀ x y z : E, B x y z = -B x z y)
    {ν c t : ℝ} (hc : c ≠ 0) (ht : t ≠ 0) {f : E →ₗ[ℝ] ℝ} {η r uNext : E}
    (hf : f η = ν * A (c • r) η) (hpos : 0 < B η η r)
    (hstep : IsOseenPicardStep A B ν f (t • η) uNext) (heq : uNext = c • r) : False := by
  subst heq
  have hspec := isOseenPicardStep_iff.mp hstep η
  have hb : B (t • η) (c • r) η = -(t * c * B η η r) := by
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      hskew η η r, smul_eq_mul, smul_eq_mul]; ring
  rw [hb, hf] at hspec
  exact mul_ne_zero (mul_ne_zero ht hc) hpos.ne' (by linarith)

private theorem generic_solenoidalOseenPicard_ne {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {ν c t : ℝ} (hν : 0 < ν) (hc : c ≠ 0) (ht : t ≠ 0) {η r : solenoidalH10Submodule Ω}
    (hpos : 0 < galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) η η r) :
    solenoidalOseenPicardMap hb hd1 hd3 hν
        (ν • solenoidalGradBilinL Ω (c • r)) (t • η) ≠ c • r :=
  fun heq ↦ abstract_not_isOseenPicardStep_smul (galerkinTemamForm_skew hb hd1 hd3 _) hc ht
    (stokesForcing_apply ν (c • r) η) hpos
    (solenoidalOseenPicardMap_spec hb hd1 hd3 hν _ (t • η)) heq

/-- Each `annulusVortex n` has strictly positive Dirichlet gradient norm. -/
theorem formNorm_annulusVortex_pos (n : ℕ) :
    0 < formNorm (galerkinGradForm (Ω := unitDisk2D) (solenoidalH10Submodule unitDisk2D))
      (annulusVortex n) :=
  (formNorm_pos_iff
    (isInnerProductForm_galerkinGradForm (Ω := unitDisk2D) isBounded_unitDisk2D _)).mpr
      (annulusVortex_ne_zero n)

/-- Distinct `annulusVortex` modes are orthogonal in `galerkinGradForm`. -/
theorem galerkinGradForm_annulusVortex_of_ne {i j : ℕ} (hij : i ≠ j) :
    galerkinGradForm (Ω := unitDisk2D) (solenoidalH10Submodule unitDisk2D)
        (annulusVortex i) (annulusVortex j) = 0 :=
  (galerkinGradForm_eq_of_coe_eq (coe_annulusVortex i) (coe_annulusVortex j)).trans
    (velocityGradForm_curlStreamVec_eq_zero_of_disjoint (disjoint_tsupport_annulusStreamFun hij))

/-- Vanishing Temam convective pairing `b*(annulusVortex i, annulusVortex j, v) = 0` for all
`i, j : ℕ` and every weak solenoidal test field `v ∈ solenoidalH10Submodule unitDisk2D`. -/
theorem galerkinTemamForm_annulusVortex
    (hb : IsBounded (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))
    (hd1 : 1 ≤ 2) (hd3 : 2 ≤ 3) (i j : ℕ) (v : solenoidalH10Submodule unitDisk2D) :
    galerkinTemamForm (Ω := unitDisk2D) hb hd1 hd3 (solenoidalH10Submodule unitDisk2D)
      (annulusVortex i) (annulusVortex j) v = 0 := by
  refine (galerkinTemamForm_eq_of_coe_eq (Ω := unitDisk2D) hb hd1 hd3
    (coe_annulusVortex i) (coe_annulusVortex j) rfl).trans ?_
  by_cases hij : i = j
  · subst hij
    refine temamTrilinearForm_radial_stream_self_eq_zero hb hd1 hd3
      (annulusBump1D i).contDiff (by linarith [annulusLo_pos i, annulusHi_eq_two_mul_lo i])
      ((annulusHi_le_eighth i).trans_lt (by norm_num)) (fun s hs ↦ ?_)
      (annulusStreamFun i) (fun _ ↦ rfl) v
    refine (annulusBump1D i).zero_of_le_dist ?_
    change 2 * annulusRad i ≤ |s - annulusMid i|
    have hlo := annulusLo_pos i; have hhi := annulusHi_eq_two_mul_lo i
    dsimp [annulusMid, annulusRad]; rw [abs_of_pos (by linarith)]; linarith
  · exact temamTrilinearForm_curlStreamVec_eq_zero_of_disjoint (Ω := unitDisk2D) hb hd1 hd3
      (disjoint_tsupport_annulusStreamFun hij) v.1

/-- Infinite sequence of unit-gradient-norm solenoidal Beltrami vortices in
`solenoidalH10Submodule unitDisk2D` supported on pairwise disjoint dyadic annuli. -/
def unitAnnulusVortex (n : ℕ) : solenoidalH10Submodule unitDisk2D :=
  (formNorm (galerkinGradForm (Ω := unitDisk2D) (solenoidalH10Submodule unitDisk2D))
      (annulusVortex n))⁻¹ •
    annulusVortex n

theorem unitAnnulusVortex_def (n : ℕ) :
    unitAnnulusVortex n =
      (formNorm (galerkinGradForm (Ω := unitDisk2D) (solenoidalH10Submodule unitDisk2D))
          (annulusVortex n))⁻¹ •
        annulusVortex n := by rfl

attribute [irreducible] unitAnnulusVortex

theorem formNorm_unitAnnulusVortex (n : ℕ) :
    formNorm (galerkinGradForm (Ω := unitDisk2D) (solenoidalH10Submodule unitDisk2D))
      (unitAnnulusVortex n) = 1 :=
  abstract_formNorm_unit (formNorm_annulusVortex_pos n) (unitAnnulusVortex_def n)

theorem unitAnnulusVortex_ne_zero (n : ℕ) : unitAnnulusVortex n ≠ 0 :=
  abstract_ne_zero_of_formNorm_one (formNorm_unitAnnulusVortex n)

/-- Orthonormality of `unitAnnulusVortex` with respect to `galerkinGradForm`. -/
theorem galerkinGradForm_unitAnnulusVortex (i j : ℕ) :
    galerkinGradForm (Ω := unitDisk2D) (solenoidalH10Submodule unitDisk2D)
        (unitAnnulusVortex i) (unitAnnulusVortex j) =
      if i = j then 1 else 0 :=
  abstract_orthonormal_apply
    (isInnerProductForm_galerkinGradForm (Ω := unitDisk2D) isBounded_unitDisk2D _)
    unitAnnulusVortex_def formNorm_unitAnnulusVortex galerkinGradForm_annulusVortex_of_ne i j

/-- The infinite family `unitAnnulusVortex : ℕ → solenoidalH10Submodule unitDisk2D` is linearly
independent over `ℝ`. -/
theorem linearIndependent_unitAnnulusVortex : LinearIndependent ℝ unitAnnulusVortex :=
  abstract_linearIndependent_of_orthonormal galerkinGradForm_unitAnnulusVortex

/-- `solenoidalH10Submodule unitDisk2D` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_solenoidalH10Submodule_unitDisk2D :
    ¬ FiniteDimensional ℝ (solenoidalH10Submodule unitDisk2D) := fun _ ↦ by
  let _ : Finite ℕ := linearIndependent_unitAnnulusVortex.finite
  exact _root_.not_finite ℕ

/-- `solenoidalH10Submodule unitDisk2D` is nontrivial. -/
theorem nontrivial_solenoidalH10Submodule_unitDisk2D :
    Nontrivial (solenoidalH10Submodule unitDisk2D) :=
  ⟨⟨unitAnnulusVortex 0, 0, unitAnnulusVortex_ne_zero 0⟩⟩

/-- Vanishing Temam convective pairing `b*(unitAnnulusVortex i, unitAnnulusVortex j, v) = 0` for
all `i, j : ℕ` and every `v ∈ solenoidalH10Submodule unitDisk2D`. -/
theorem galerkinTemamForm_unitAnnulusVortex
    (hb : IsBounded (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))
    (hd1 : 1 ≤ 2) (hd3 : 2 ≤ 3) (i j : ℕ) (v : solenoidalH10Submodule unitDisk2D) :
    galerkinTemamForm (Ω := unitDisk2D) hb hd1 hd3 (solenoidalH10Submodule unitDisk2D)
      (unitAnnulusVortex i) (unitAnnulusVortex j) v = 0 :=
  abstract_trilin_unit_eq_zero (unitAnnulusVortex_def i) (unitAnnulusVortex_def j)
    (galerkinTemamForm_annulusVortex hb hd1 hd3 i j v)

/-- Vanishing Temam convective pairing `b*(u, w, v) = 0` for all
`u, w ∈ Submodule.span ℝ (Set.range unitAnnulusVortex)` and `v ∈ solenoidalH10Submodule unitDisk2D`.
-/
theorem galerkinTemamForm_eq_zero_of_mem_span_unitAnnulusVortex
    (hb : IsBounded (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))
    (hd1 : 1 ≤ 2) (hd3 : 2 ≤ 3) {u w : solenoidalH10Submodule unitDisk2D}
    (hu : u ∈ Submodule.span ℝ (Set.range unitAnnulusVortex))
    (hw : w ∈ Submodule.span ℝ (Set.range unitAnnulusVortex))
    (v : solenoidalH10Submodule unitDisk2D) :
    galerkinTemamForm (Ω := unitDisk2D) hb hd1 hd3 (solenoidalH10Submodule unitDisk2D) u w v =
      0 :=
  abstract_trilin_span_eq_zero (galerkinTemamForm_unitAnnulusVortex hb hd1 hd3) hu hw v

/-- First canonical radial stream-function vortex on `unitDisk2D` (`annulusVortex 0`). -/
def radialVortex : solenoidalH10Submodule unitDisk2D := annulusVortex 0
theorem radialVortex_def : radialVortex = annulusVortex 0 := by rfl

/-- Second canonical radial stream-function vortex on `unitDisk2D` (`annulusVortex 1`), disjointly
supported from `radialVortex`. -/
def radialVortex2 : solenoidalH10Submodule unitDisk2D := annulusVortex 1
theorem radialVortex2_def : radialVortex2 = annulusVortex 1 := by rfl

attribute [irreducible] radialVortex radialVortex2

theorem radialVortex_ne_zero : radialVortex ≠ 0 :=
  ne_zero_of_eq radialVortex_def (annulusVortex_ne_zero 0)
theorem formNorm_radialVortex_pos :
    0 < formNorm (galerkinGradForm (Ω := unitDisk2D) (solenoidalH10Submodule unitDisk2D))
      radialVortex :=
  radialVortex_def ▸ formNorm_annulusVortex_pos 0

theorem radialVortex2_ne_zero : radialVortex2 ≠ 0 :=
  ne_zero_of_eq radialVortex2_def (annulusVortex_ne_zero 1)
theorem formNorm_radialVortex2_pos :
    0 < formNorm (galerkinGradForm (Ω := unitDisk2D) (solenoidalH10Submodule unitDisk2D))
      radialVortex2 :=
  radialVortex2_def ▸ formNorm_annulusVortex_pos 1

/-- `radialVortex` and `radialVortex2` are orthogonal with respect to `galerkinGradForm`. -/
theorem galerkinGradForm_radialVortex_radialVortex2 :
    galerkinGradForm (Ω := unitDisk2D) (solenoidalH10Submodule unitDisk2D)
      radialVortex radialVortex2 = 0 :=
  radialVortex_def ▸ radialVortex2_def ▸ galerkinGradForm_annulusVortex_of_ne (by decide)

/-- `radialVortex` and `radialVortex2` are linearly independent over `ℝ`. -/
theorem linearIndependent_radialVortex_pair :
    LinearIndependent ℝ ![radialVortex, radialVortex2] :=
  abstract_linearIndependent_pair
    (isInnerProductForm_galerkinGradForm (Ω := unitDisk2D) isBounded_unitDisk2D _)
    radialVortex_ne_zero radialVortex2_ne_zero galerkinGradForm_radialVortex_radialVortex2

theorem galerkinTemamForm_radialVortex_self
    (hb : IsBounded (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))
    (hd1 : 1 ≤ 2) (hd3 : 2 ≤ 3) (v : solenoidalH10Submodule unitDisk2D) :
    galerkinTemamForm (Ω := unitDisk2D) hb hd1 hd3 (solenoidalH10Submodule unitDisk2D)
      radialVortex radialVortex v = 0 :=
  radialVortex_def ▸ galerkinTemamForm_annulusVortex hb hd1 hd3 0 0 v

theorem galerkinTemamForm_radialVortex_radialVortex2
    (hb : IsBounded (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))
    (hd1 : 1 ≤ 2) (hd3 : 2 ≤ 3) (v : solenoidalH10Submodule unitDisk2D) :
    galerkinTemamForm (Ω := unitDisk2D) hb hd1 hd3 (solenoidalH10Submodule unitDisk2D)
      radialVortex radialVortex2 v = 0 :=
  radialVortex_def ▸ radialVortex2_def ▸ galerkinTemamForm_annulusVortex hb hd1 hd3 0 1 v

theorem galerkinTemamForm_radialVortex2_radialVortex
    (hb : IsBounded (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))
    (hd1 : 1 ≤ 2) (hd3 : 2 ≤ 3) (v : solenoidalH10Submodule unitDisk2D) :
    galerkinTemamForm (Ω := unitDisk2D) hb hd1 hd3 (solenoidalH10Submodule unitDisk2D)
      radialVortex2 radialVortex v = 0 :=
  radialVortex2_def ▸ radialVortex_def ▸ galerkinTemamForm_annulusVortex hb hd1 hd3 1 0 v

theorem galerkinTemamForm_radialVortex2_self
    (hb : IsBounded (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))
    (hd1 : 1 ≤ 2) (hd3 : 2 ≤ 3) (v : solenoidalH10Submodule unitDisk2D) :
    galerkinTemamForm (Ω := unitDisk2D) hb hd1 hd3 (solenoidalH10Submodule unitDisk2D)
      radialVortex2 radialVortex2 v = 0 :=
  radialVortex2_def ▸ galerkinTemamForm_annulusVortex hb hd1 hd3 1 1 v

theorem annulusVortex_mem_span_unitAnnulusVortex (n : ℕ) :
    annulusVortex n ∈ Submodule.span ℝ (Set.range unitAnnulusVortex) :=
  abstract_mem_span_unit formNorm_annulusVortex_pos unitAnnulusVortex_def n

/-- Exact dual norm of the Stokes forcing `ν • solenoidalGradBilinL unitDisk2D uStar`. -/
theorem dualFormNorm_stokesForcing_unitDisk2D {ν : ℝ} (hν : 0 ≤ ν)
    (uStar : solenoidalH10Submodule unitDisk2D) :
    dualFormNorm (galerkinGradForm (Ω := unitDisk2D) (solenoidalH10Submodule unitDisk2D))
        (ν • solenoidalGradBilinL unitDisk2D uStar).toLinearMap =
      ν * formNorm (galerkinGradForm (Ω := unitDisk2D) (solenoidalH10Submodule unitDisk2D))
        uStar :=
  generic_dualFormNorm_stokesForcing (Ω := unitDisk2D) isBounded_unitDisk2D hν uStar

/-- Any `uStar ∈ Submodule.span ℝ (Set.range unitAnnulusVortex)` is an exact weak steady
Navier–Stokes solution for Stokes forcing `ν • solenoidalGradBilinL unitDisk2D uStar`. -/
theorem isWeakSteadyNSSolution_of_mem_span_unitAnnulusVortex
    (hb : IsBounded (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))
    (hd1 : 1 ≤ 2) (hd3 : 2 ≤ 3) (ν : ℝ) {uStar : solenoidalH10Submodule unitDisk2D}
    (huStar : uStar ∈ Submodule.span ℝ (Set.range unitAnnulusVortex)) :
    IsWeakSteadyNSSolution (galerkinGradForm (Ω := unitDisk2D) (solenoidalH10Submodule unitDisk2D))
      (galerkinTemamForm (Ω := unitDisk2D) hb hd1 hd3 (solenoidalH10Submodule unitDisk2D)) ν
      (ν • solenoidalGradBilinL unitDisk2D uStar).toLinearMap uStar :=
  generic_isWeakSteadyNS_stokesForcing (Ω := unitDisk2D) hb hd1 hd3 ν
    (galerkinTemamForm_eq_zero_of_mem_span_unitAnnulusVortex hb hd1 hd3 huStar huStar)

/-- Closed-form Oseen–Picard evaluation along the Beltrami span: for any
`uStar, uPrev ∈ Submodule.span ℝ (Set.range unitAnnulusVortex)` and `ν > 0`,
`solenoidalOseenPicardMap` with forcing `ν • solenoidalGradBilinL unitDisk2D uStar` maps `uPrev`
directly to `uStar`. -/
theorem solenoidalOseenPicardMap_eq_of_mem_span_unitAnnulusVortex
    (hb : IsBounded (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))
    (hd1 : 1 ≤ 2) (hd3 : 2 ≤ 3) {ν : ℝ} (hν : 0 < ν)
    {uStar uPrev : solenoidalH10Submodule unitDisk2D}
    (huStar : uStar ∈ Submodule.span ℝ (Set.range unitAnnulusVortex))
    (huPrev : uPrev ∈ Submodule.span ℝ (Set.range unitAnnulusVortex)) :
    solenoidalOseenPicardMap (Ω := unitDisk2D) hb hd1 hd3 hν
        (ν • solenoidalGradBilinL unitDisk2D uStar) uPrev = uStar :=
  generic_solenoidalOseenPicard_eq (Ω := unitDisk2D) hb hd1 hd3 hν
    (galerkinTemamForm_eq_zero_of_mem_span_unitAnnulusVortex hb hd1 hd3 huPrev huStar)

end RadialAnnulusVortices

/-! ### Section 4: Non-Beltrami Convective Witness on `unitDisk2D` -/

section NonBeltramiWitness

private def outerCoreBump1D : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

private theorem tsupport_nonBeltramiFun_subset :
    tsupport (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 + x 0 ^ 3) * outerCoreBump1D (‖x‖ ^ 2)) ⊆
      Metric.closedBall 0 (9 / 10) := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  by_contra hnot
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  have hdist : outerCoreBump1D.rOut ≤ dist (‖x‖ ^ 2) 0 := by
    change (3 / 4 : ℝ) ≤ |‖x‖ ^ 2 - 0|
    rw [sub_zero, abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg x]
  refine hx ?_
  dsimp only
  rw [outerCoreBump1D.zero_of_le_dist hdist, mul_zero]

private theorem contDiff_nonBeltramiFun :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 + x 0 ^ 3) * outerCoreBump1D (‖x‖ ^ 2)) := by
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (proj2D 1).contDiff
  have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (proj2D 0).contDiff
  have hcb : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ outerCoreBump1D (‖x‖ ^ 2)) :=
    (outerCoreBump1D.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_norm_sq ℝ (n := (⊤ : ℕ∞)))
  exact (hc1.add (hc0.pow 3)).mul hcb

/-- Smooth compactly supported stream function `ψ₁(x) = (x₁ + x₀³) χ₁(‖x‖²)` on `unitDisk2D`,
equal to the cubic polynomial `x₁ + x₀³` on `B(0, 1/2)`. -/
def nonBeltramiStreamFun : 𝓓(unitDisk2D, ℝ) :=
  ⟨fun x ↦ (x 1 + x 0 ^ 3) * outerCoreBump1D (‖x‖ ^ 2),
    contDiff_nonBeltramiFun,
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)).of_isClosed_subset
      isClosed_closure tsupport_nonBeltramiFun_subset,
    tsupport_nonBeltramiFun_subset.trans fun x hx ↦ by
      rw [coe_unitDisk2D, Metric.mem_ball]
      exact (Metric.mem_closedBall.mp hx).trans_lt (by norm_num)⟩

/-- Explicit solenoidal velocity field `nonBeltramiVortex ∈ solenoidalH10Submodule unitDisk2D`
whose self-convection has nonzero curl on `B(0, 1/2)`. -/
def nonBeltramiVortex : solenoidalH10Submodule unitDisk2D :=
  ⟨curlStreamVec nonBeltramiStreamFun, curlStreamVec_mem_solenoidal nonBeltramiStreamFun⟩

theorem nonBeltramiVortex_def :
    nonBeltramiVortex =
      ⟨curlStreamVec nonBeltramiStreamFun, curlStreamVec_mem_solenoidal nonBeltramiStreamFun⟩ := by
  rfl

@[simp, grind =]
theorem coe_nonBeltramiVortex :
    (nonBeltramiVortex : SobolevH10Vec unitDisk2D) = curlStreamVec nonBeltramiStreamFun := by rfl

attribute [irreducible] nonBeltramiVortex

private theorem nonBeltramiStreamFun_eq_on_halfBall {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) :
    (nonBeltramiStreamFun : EuclideanSpace ℝ (Fin 2) → ℝ) x = x 1 + x 0 ^ 3 := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hmem : ‖x‖ ^ 2 ∈ Metric.closedBall (0 : ℝ) outerCoreBump1D.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
    change ‖x‖ ^ 2 ≤ 1 / 2; nlinarith [norm_nonneg x]
  change (x 1 + x 0 ^ 3) * outerCoreBump1D (‖x‖ ^ 2) = x 1 + x 0 ^ 3
  rw [outerCoreBump1D.one_of_mem_closedBall hmem, mul_one]

private theorem fderiv_cubicStreamPoly (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 + y 0 ^ 3) x =
      proj2D 1 + (3 * x 0 ^ 2) • proj2D 0 := by
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) (proj2D 1) x :=
    (proj2D 1).hasFDerivAt
  have hp03 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 3)
      ((3 * x 0 ^ 2) • proj2D 0) x := by
    simpa [Nat.succ_sub_one] using ((proj2D 0).hasFDerivAt (x := x)).pow 3
  rw [fderiv_fun_add hp1.differentiableAt hp03.differentiableAt, hp1.fderiv, hp03.fderiv]

private theorem planarStreamCurl_nonBeltrami_on_halfBall {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) :
    planarStreamCurl (nonBeltramiStreamFun : EuclideanSpace ℝ (Fin 2) → ℝ) x 0 = -1 ∧
      planarStreamCurl (nonBeltramiStreamFun : EuclideanSpace ℝ (Fin 2) → ℝ) x 1 =
        3 * x 0 ^ 2 := by
  have hev : (nonBeltramiStreamFun : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 x]
      fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 + y 0 ^ 3 :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy ↦
      nonBeltramiStreamFun_eq_on_halfBall hy
  have hd := fderiv_cubicStreamPoly x
  exact ⟨by rw [planarStreamCurl_apply_zero, hev.fderiv_eq, hd]; simp [proj2D],
    by rw [planarStreamCurl_apply_one, hev.fderiv_eq, hd]; simp [proj2D]⟩

private theorem fderiv_three_mul_sq_coord0 (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ 3 * y 0 ^ 2) x =
      (6 * x 0) • proj2D 0 := by
  have hp02 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2)
      ((2 * x 0) • proj2D 0) x := by
    simpa [Nat.succ_sub_one] using ((proj2D 0).hasFDerivAt (x := x)).pow 2
  rw [fderiv_const_mul hp02.differentiableAt, hp02.fderiv, smul_smul]
  congr 1; ring

private theorem nonBeltrami_curlStream_integral_pos :
    0 < ∑ i : Fin 2, ∑ j : Fin 2,
      ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
        planarStreamCurl (nonBeltramiStreamFun : _ → ℝ) x i *
          fderiv ℝ (fun y ↦ planarStreamCurl (nonBeltramiStreamFun : _ → ℝ) y j) x
            (EuclideanSpace.single i 1) *
          planarStreamCurl (annulusStreamFun 0 : _ → ℝ) x j := by
  let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ := nonBeltramiStreamFun
  let g₃ : EuclideanSpace ℝ (Fin 2) → ℝ := annulusStreamFun 0
  have htsupp₃ : tsupport g₃ ⊆ Metric.ball 0 (1 / 2) := fun x hx ↦ by
    have hsq := (tsupport_annulusComp_bounds 0 hx).2.trans_le (annulusHi_le_eighth 0)
    rw [Metric.mem_ball, dist_zero_right]; nlinarith [norm_nonneg x]
  have hterm (i j : Fin 2) :
      (∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
        planarStreamCurl g₁ x i *
          fderiv ℝ (fun y ↦ planarStreamCurl g₁ y j) x (EuclideanSpace.single i 1) *
          planarStreamCurl g₃ x j) =
      if i = 0 ∧ j = 1 then ∫ x, (-6 * x 0) * fderiv ℝ g₃ x (e2D 0) else 0 := by
    have hpt (x : EuclideanSpace ℝ (Fin 2)) :
        planarStreamCurl g₁ x i *
          fderiv ℝ (fun y ↦ planarStreamCurl g₁ y j) x (EuclideanSpace.single i 1) *
          planarStreamCurl g₃ x j =
        if i = 0 ∧ j = 1 then (-6 * x 0) * fderiv ℝ g₃ x (e2D 0) else 0 := by
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)
      · have hev0 : (fun y ↦ planarStreamCurl g₁ y 0) =ᶠ[𝓝 x] fun _ ↦ (-1 : ℝ) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy ↦
            (planarStreamCurl_nonBeltrami_on_halfBall hy).1
        have hev1 : (fun y ↦ planarStreamCurl g₁ y 1) =ᶠ[𝓝 x]
            fun y : EuclideanSpace ℝ (Fin 2) ↦ 3 * y 0 ^ 2 :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy ↦
            (planarStreamCurl_nonBeltrami_on_halfBall hy).2
        have hc0 : planarStreamCurl g₁ x 0 = -1 :=
          (planarStreamCurl_nonBeltrami_on_halfBall hx).1
        have hsq := fderiv_three_mul_sq_coord0 x
        have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) 0 = 1 := by simp
        have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) 0 = 0 := by simp
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 zero_ne_one, hev0.fderiv_eq,
            fderiv_const_apply, zero_apply, mul_zero, zero_mul]
        · simp only [Fin.isValue, and_self, ↓reduceIte]
          rw [hc0, hev1.fderiv_eq, hsq, planarStreamCurl_apply_one, smul_apply, PiLp.proj_apply,
            smul_eq_mul, he0]
          dsimp only [e2D]; ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 one_ne_zero, hev0.fderiv_eq,
            fderiv_const_apply, zero_apply, mul_zero, zero_mul]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 one_ne_zero, hev1.fderiv_eq, hsq,
            smul_apply, PiLp.proj_apply, smul_eq_mul, he1]
          ring
      · have hnot : x ∉ tsupport g₃ := fun hm ↦ hx (htsupp₃ hm)
        have hnot_c : x ∉ tsupport (fun y ↦ planarStreamCurl g₃ y j) :=
          fun hm ↦ hnot (tsupport_planarStreamCurl_coord_subset g₃ j hm)
        have hnot_d : x ∉ tsupport (fun y ↦ fderiv ℝ g₃ y (e2D 0)) :=
          fun hm ↦ hnot (tsupport_fderiv_e2D_subset g₃ 0 hm)
        rw [image_eq_zero_of_notMem_tsupport hnot_c, image_eq_zero_of_notMem_tsupport hnot_d,
          mul_zero, mul_zero]
        split_ifs <;> rfl
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
    split_ifs with hij
    · refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hnot : x ∉ tsupport (fun y ↦ fderiv ℝ g₃ y (e2D 0)) :=
        fun hm ↦ hx ((annulusStreamFun 0).tsupport_subset (tsupport_fderiv_e2D_subset g₃ 0 hm))
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    · exact MeasureTheory.integral_zero _ ℝ
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hterm 0 0, hterm 0 1, hterm 1 0,
    hterm 1 1]
  simp only [Fin.isValue, zero_ne_one, and_false, ↓reduceIte, and_self, one_ne_zero, false_and,
    zero_add, add_zero]
  let f1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -6 * x 0
  let hProd : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ f1 x * g₃ x
  have hh0 : ContDiff ℝ (⊤ : ℕ∞) f1 := contDiff_const.mul (proj2D 0).contDiff
  have hhProd_smooth : ContDiff ℝ (1 : ℕ∞) hProd :=
    (hh0.mul (annulusStreamFun 0).contDiff).of_le (by simp)
  have hibp := integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume) hhProd_smooth
    (annulusStreamFun 0).hasCompactSupport.mul_left (e2D 0)
  have hfderiv_prod (x : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ hProd x (e2D 0) = -6 * g₃ x + (-6 * x 0) * fderiv ℝ g₃ x (e2D 0) := by
    have hd1' : HasFDerivAt f1 ((-6 : ℝ) • proj2D 0) x :=
      ((proj2D 0).hasFDerivAt (x := x)).const_mul (-6 : ℝ)
    have hd2' := ((annulusStreamFun 0).contDiff.differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ (fun y ↦ f1 y * g₃ y) x (e2D 0) = _
    rw [fderiv_fun_mul hd1'.differentiableAt hd2'.differentiableAt, hd1'.fderiv, hd2'.fderiv,
      add_apply, smul_apply, smul_apply, smul_apply, PiLp.proj_apply]
    dsimp only [f1]
    simp only [smul_eq_mul]
    have he0 : e2D 0 0 = 1 := by simp [e2D]
    rw [he0]; ring
  have hint₁ : Integrable (fun x ↦ -6 * g₃ x) volume :=
    (continuous_const.mul (annulusStreamFun 0).contDiff.continuous).integrable_of_hasCompactSupport
      ((annulusStreamFun 0).hasCompactSupport.comp_left (mul_zero (-6 : ℝ)))
  have hint₂ : Integrable (fun x ↦ (-6 * x 0) * fderiv ℝ g₃ x (e2D 0)) volume := by
    have hcs_d : HasCompactSupport (fun x ↦ fderiv ℝ g₃ x (e2D 0)) :=
      (annulusStreamFun 0).hasCompactSupport.of_isClosed_subset isClosed_closure
        (tsupport_fderiv_e2D_subset g₃ 0)
    exact ((continuous_const.mul (proj2D 0).continuous).mul
      (contDiff_fderiv_e2D (annulusStreamFun 0).contDiff 0).continuous
      ).integrable_of_hasCompactSupport hcs_d.mul_left
  simp_rw [hfderiv_prod] at hibp
  rw [integral_add hint₁ hint₂, integral_const_mul] at hibp
  have heq : (∫ x, (-6 * x 0) * fderiv ℝ g₃ x (e2D 0)) = 6 * ∫ x, g₃ x := by linarith
  rw [heq]
  obtain ⟨x₀, hx₀⟩ := exists_annulusStreamFun_eq_one 0
  have hpos_int : 0 < ∫ x, g₃ x :=
    (annulusStreamFun 0).contDiff.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (annulusStreamFun 0).hasCompactSupport (fun x ↦ (annulusBump1D 0).nonneg' (‖x‖ ^ 2))
      (x := x₀) (by dsimp only [g₃]; rw [hx₀]; exact one_ne_zero)
  linarith

/-- Strictly positive self-convective Temam pairing
`0 < b*(nonBeltramiVortex, nonBeltramiVortex, radialVortex)` on `solenoidalH10Submodule unitDisk2D`.
-/
theorem galerkinTemamForm_nonBeltramiVortex_pos
    (hb : IsBounded (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))
    (hd1 : 1 ≤ 2) (hd3 : 2 ≤ 3) :
    0 < galerkinTemamForm (Ω := unitDisk2D) hb hd1 hd3 (solenoidalH10Submodule unitDisk2D)
      nonBeltramiVortex nonBeltramiVortex radialVortex := by
  have heq : galerkinTemamForm (Ω := unitDisk2D) hb hd1 hd3 (solenoidalH10Submodule unitDisk2D)
      nonBeltramiVortex nonBeltramiVortex radialVortex =
      ∑ i : Fin 2, ∑ j : Fin 2,
        ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
          planarStreamCurl (nonBeltramiStreamFun : _ → ℝ) x i *
            fderiv ℝ (fun y ↦ planarStreamCurl (nonBeltramiStreamFun : _ → ℝ) y j) x
              (EuclideanSpace.single i 1) *
            planarStreamCurl (annulusStreamFun 0 : _ → ℝ) x j :=
    (galerkinTemamForm_eq_of_coe_eq (Ω := unitDisk2D) hb hd1 hd3
      coe_nonBeltramiVortex coe_nonBeltramiVortex
      ((congrArg Subtype.val radialVortex_def).trans (coe_annulusVortex 0))).trans
      (temamTrilinearForm_curlStreamVec (Ω := unitDisk2D) hb hd1 hd3 _ _ _)
  exact heq ▸ nonBeltrami_curlStream_integral_pos

/-- Non-vanishing of `galerkinTemamForm` on `solenoidalH10Submodule unitDisk2D`. -/
theorem exists_galerkinTemamForm_ne_zero_unitDisk2D
    (hb : IsBounded (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))
    (hd1 : 1 ≤ 2) (hd3 : 2 ≤ 3) :
    ∃ η ζ ξ : solenoidalH10Submodule unitDisk2D,
      galerkinTemamForm (Ω := unitDisk2D) hb hd1 hd3 (solenoidalH10Submodule unitDisk2D) η ζ ξ ≠
        0 :=
  ⟨nonBeltramiVortex, nonBeltramiVortex, radialVortex,
    (galerkinTemamForm_nonBeltramiVortex_pos hb hd1 hd3).ne'⟩

theorem nonBeltramiVortex_ne_zero : nonBeltramiVortex ≠ 0 := by
  intro h0
  have h1 : (nonBeltramiStreamFun : EuclideanSpace ℝ (Fin 2) → ℝ) ((1 / 4 : ℝ) • e2D 1) ≠ 0 := by
    have hball : (1 / 4 : ℝ) • e2D 1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_e2D]; norm_num
    rw [nonBeltramiStreamFun_eq_on_halfBall hball]; simp [e2D]
  exact curlStreamVec_ne_zero_of_apply_ne_zero h1
    (coe_nonBeltramiVortex.symm.trans (congrArg Subtype.val h0))

/-- Nonlinearity of `solenoidalOseenPicardMap` on `solenoidalH10Submodule unitDisk2D`: for any
`c ≠ 0`, `t ≠ 0`, and `ν > 0`, stepping from `t • nonBeltramiVortex` under Stokes forcing
`ν • solenoidalGradBilinL unitDisk2D (c • radialVortex)` differs strictly from `c • radialVortex`.
-/
theorem solenoidalOseenPicardMap_nonBeltramiVortex_ne
    (hb : IsBounded (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))
    (hd1 : 1 ≤ 2) (hd3 : 2 ≤ 3) {ν c t : ℝ} (hν : 0 < ν) (hc : c ≠ 0) (ht : t ≠ 0) :
    solenoidalOseenPicardMap (Ω := unitDisk2D) hb hd1 hd3 hν
        (ν • solenoidalGradBilinL unitDisk2D (c • radialVortex)) (t • nonBeltramiVortex) ≠
      c • radialVortex :=
  generic_solenoidalOseenPicard_ne (Ω := unitDisk2D) hb hd1 hd3 hν hc ht
    (galerkinTemamForm_nonBeltramiVortex_pos hb hd1 hd3)

end NonBeltramiWitness

end Papers.arxiv_2501_08855

end

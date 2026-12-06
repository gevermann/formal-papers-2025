module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Paddeu, Alessandro Socionovo,
   "Strictly Abnormal Geodesics with a Degeneracy Point in the Interior of Their Domain",
   arXiv:2505.11284v1, https://arxiv.org/abs/2505.11284v1, DOI: https://doi.org/10.1137/25m1793997.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11284.Model

import TauCeti.Geometry.Manifold.VectorBundle.CurveInTotalSpace

/-!
# Cotangent Bundle Coordinates, Remark 2.1, and Unsquared Hamiltonian Non-Differentiability

Ambient coordinate bridge on `T*U` (`U : Opens ℝ³`), Hamiltonian differential invariance
(**Remark 2.1**), and a concrete counterexample showing that the literal unsquared support
Hamiltonian Eq. (2.10) (`main.tex:277`) is not differentiable along
`{ horizCovector = 0 }`:

1. **Ambient cotangent coordinate bridge**: `Papers.«arxiv-2505.11284».cotangentCoord`,
   `Papers.«arxiv-2505.11284».cotangentOfCoord`, `Papers.«arxiv-2505.11284».coordHamiltonian`,
   `Papers.«arxiv-2505.11284».hamiltonianVectorField_eq_coordHamiltonian`,
   `Papers.«arxiv-2505.11284».solvesHamiltonEquationsOn_iff_hasDerivWithinAt`,
   `Papers.«arxiv-2505.11284».solvesHamiltonEquationsOn_iff_of_fderiv_eq`.
2. **Remark 2.1 (`main.tex:262–265`)**:
   `Papers.«arxiv-2505.11284».solvesHamiltonEquationsOn_iff_of_mfderiv_eq` proving that if
   `mfderiv H (lam t) = mfderiv Htilde (lam t)` for all `t ∈ I`, then `lam` solves Hamilton's
   equations for `H` on `I` if and only if it solves Hamilton's equations for `Htilde` on `I`.
3. **Unsquared normal Hamiltonian non-differentiability (`main.tex:277`)**:
   `Papers.«arxiv-2505.11284».not_mdifferentiableAt_unsquaredNormalHamiltonian` proving on the
   model sub-Riemannian manifold `(modelBaseOpens, modelPsi b, modelMetric a α)` that
   `unsquaredNormalHamiltonian` is not manifold-differentiable at the zero covector over the origin.

## Main declarations

- `Papers.«arxiv-2505.11284».cotangentCoord`, `Papers.«arxiv-2505.11284».cotangentOfCoord`,
  `Papers.«arxiv-2505.11284».coordHamiltonian`,
  `Papers.«arxiv-2505.11284».hamiltonianVectorField_eq_coordHamiltonian`,
  `Papers.«arxiv-2505.11284».solvesHamiltonEquationsOn_iff_hasDerivWithinAt`,
  `Papers.«arxiv-2505.11284».solvesHamiltonEquationsOn_iff_of_fderiv_eq`.
- `Papers.«arxiv-2505.11284».solvesHamiltonEquationsOn_iff_of_mfderiv_eq`.
- `Papers.«arxiv-2505.11284».not_mdifferentiableAt_unsquaredNormalHamiltonian`.

## Source correspondence

- `main.tex` Section 2:
  - Eq. (2.8), Eq. (2.9) (`main.tex:248–258`):
    `Papers.«arxiv-2505.11284».hamiltonianVectorField_eq_coordHamiltonian`,
    `Papers.«arxiv-2505.11284».solvesHamiltonEquationsOn_iff_hasDerivWithinAt`.
  - Remark 2.1 (`main.tex:262–265`):
    `Papers.«arxiv-2505.11284».solvesHamiltonEquationsOn_iff_of_mfderiv_eq`.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped Bundle ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2505_11284

/-! ### Section 1: Cotangent Bundle Coordinates and Hamiltonian ODE Bridge -/

/-- Ambient coordinate pair `(x, p) ∈ ℝ³ × (ℝ³ →L[ℝ] ℝ)` of `ξ : T*U` over `U : Opens ℝ³`. -/
def cotangentCoord (U : Opens (ℝ × ℝ × ℝ))
    (ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U) :
    (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) :=
  ((ξ.proj : ℝ × ℝ × ℝ), (TauCeti.CotangentBundle.openInclusion U ξ).2.comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ξ.proj : ℝ × ℝ × ℝ)).symm.toContinuousLinearMap)

theorem cotangentCoord_def (U : Opens (ℝ × ℝ × ℝ))
    (ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U) :
    cotangentCoord U ξ = ((ξ.proj : ℝ × ℝ × ℝ),
      (TauCeti.CotangentBundle.openInclusion U ξ).2.comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (ξ.proj : ℝ × ℝ × ℝ)).symm.toContinuousLinearMap) := by rfl

@[simp, grind =] theorem cotangentCoord_fst (U : Opens (ℝ × ℝ × ℝ))
    (ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U) :
    (cotangentCoord U ξ).1 = (ξ.proj : ℝ × ℝ × ℝ) := by rfl

@[simp, grind =] theorem cotangentCoord_snd_apply (U : Opens (ℝ × ℝ × ℝ))
    (ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U) (v : ℝ × ℝ × ℝ) :
    (cotangentCoord U ξ).2 v = (TauCeti.CotangentBundle.openInclusion U ξ).2
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ξ.proj : ℝ × ℝ × ℝ)).symm v) := by rfl

/-- Reconstruction of a cotangent vector in `T*U` from ambient coordinates `(x, p)` with `x ∈ U`. -/
def cotangentOfCoord (U : Opens (ℝ × ℝ × ℝ)) (x : ℝ × ℝ × ℝ) (hx : x ∈ U)
    (p : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U :=
  TotalSpace.mk' ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) (⟨x, hx⟩ : U)
    (p.comp ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap.comp
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
        (⟨x, hx⟩ : U)).toContinuousLinearMap))

theorem cotangentOfCoord_def (U : Opens (ℝ × ℝ × ℝ)) (x : ℝ × ℝ × ℝ) (hx : x ∈ U)
    (p : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) :
    cotangentOfCoord U x hx p = TotalSpace.mk' ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) (⟨x, hx⟩ : U)
      (p.comp ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap.comp
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
          (⟨x, hx⟩ : U)).toContinuousLinearMap)) := by rfl

@[simp, grind =] theorem proj_cotangentOfCoord (U : Opens (ℝ × ℝ × ℝ)) (x : ℝ × ℝ × ℝ)
    (hx : x ∈ U) (p : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) :
    (cotangentOfCoord U x hx p).proj = ⟨x, hx⟩ := by rfl

@[simp, grind =] theorem cotangentCoord_cotangentOfCoord (U : Opens (ℝ × ℝ × ℝ))
    (x : ℝ × ℝ × ℝ) (hx : x ∈ U) (p : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) :
    cotangentCoord U (cotangentOfCoord U x hx p) = (x, p) := by
  refine Prod.ext rfl (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [cotangentCoord_snd_apply, TauCeti.CotangentBundle.openInclusion_snd_apply,
    cotangentOfCoord_def]
  dsimp only [TotalSpace.mk']
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

@[simp, grind =] theorem cotangentOfCoord_cotangentCoord (U : Opens (ℝ × ℝ × ℝ))
    (ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U) :
    cotangentOfCoord U ξ.proj.1 ξ.proj.2 (cotangentCoord U ξ).2 = ξ := by
  symm
  refine TauCeti.CotangentBundle.ext rfl fun v ↦ ?_
  rw [cotangentOfCoord_def]
  dsimp only [TotalSpace.mk']
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe, cotangentCoord_snd_apply,
    ContinuousLinearEquiv.symm_apply_apply, TauCeti.CotangentBundle.openInclusion_snd_apply]

/-- `cotangentCoord U` is injective on `T*U`. -/
theorem cotangentCoord_injective (U : Opens (ℝ × ℝ × ℝ)) :
    Function.Injective (cotangentCoord U) := fun ξ₁ ξ₂ h ↦ by
  have h1 : ξ₁.proj.1 = ξ₂.proj.1 := congrArg Prod.fst h
  have h2 : (cotangentCoord U ξ₁).2 = (cotangentCoord U ξ₂).2 := congrArg Prod.snd h
  rw [← cotangentOfCoord_cotangentCoord U ξ₁, ← cotangentOfCoord_cotangentCoord U ξ₂]
  grind

/-- Coordinate representation on `ℝ³ × (ℝ³ →L[ℝ] ℝ)` of `H : T*U → ℝ`, zero outside `U`. -/
def coordHamiltonian (U : Opens (ℝ × ℝ × ℝ))
    (H : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U → ℝ)
    (z : (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)) : ℝ := by
  classical
  exact if hz : z.1 ∈ U then H (cotangentOfCoord U z.1 hz z.2) else 0

theorem coordHamiltonian_def (U : Opens (ℝ × ℝ × ℝ))
    (H : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U → ℝ)
    (z : (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)) :
    coordHamiltonian U H z = @dite ℝ (z.1 ∈ U) (Classical.propDecidable _)
      (fun hz ↦ H (cotangentOfCoord U z.1 hz z.2)) (fun _ ↦ 0) := by rfl

theorem coordHamiltonian_apply_of_mem (U : Opens (ℝ × ℝ × ℝ))
    (H : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U → ℝ)
    {z : (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)} (hz : z.1 ∈ U) :
    coordHamiltonian U H z = H (cotangentOfCoord U z.1 hz z.2) := by
  rw [coordHamiltonian_def, dite_eq_left hz]

@[simp, grind =] theorem coordHamiltonian_cotangentCoord (U : Opens (ℝ × ℝ × ℝ))
    (H : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U → ℝ)
    (ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U) :
    coordHamiltonian U H (cotangentCoord U ξ) = H ξ := by
  have hz : (cotangentCoord U ξ).1 ∈ U := ξ.proj.2
  rw [coordHamiltonian_apply_of_mem U H hz]
  exact congrArg H (cotangentOfCoord_cotangentCoord U ξ)

private lemma extChartAt_opens_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Opens E) (x y : U) : extChartAt 𝓘(ℝ, E) x y = (y : E) := by
  simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

private lemma eventually_trivializationAt_cotangent_eq (U : Opens (ℝ × ℝ × ℝ)) (x₀ : U) :
    ∀ᶠ y in 𝓝 x₀, ∀ ξ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U, ξ.proj = y →
      (trivializationAt ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)
        (fun x : U ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x →L[ℝ] ℝ) x₀ ξ).2 =
        (cotangentCoord U ξ).2 := by
  filter_upwards [TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
    (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x₀] with y hy ξ hξ
  subst hξ
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, comp_apply,
    Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_apply, cotangentCoord_snd_apply,
    TauCeti.CotangentBundle.openInclusion_snd_apply]
  apply congrArg ξ.2
  apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) ξ.proj).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, hy v, TangentBundle.symmL_model_space]; rfl

private lemma extChartAt_cotangent_eventuallyEq (U : Opens (ℝ × ℝ × ℝ))
    (z₀ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U) :
    extChartAt (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ × ℝ) →L[ℝ] ℝ)) z₀ =ᶠ[𝓝 z₀]
      cotangentCoord U := by
  have hproj : ContinuousAt
      (TotalSpace.proj : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U → U) z₀ :=
    (FiberBundle.continuous_proj _ _).continuousAt
  filter_upwards [hproj.eventually (eventually_trivializationAt_cotangent_eq U z₀.proj)] with ξ hξ
  refine Prod.ext ?_ ?_
  · rw [TauCeti.CotangentBundle.extChartAt_apply]; exact extChartAt_opens_apply U z₀.proj ξ.proj
  · rw [TauCeti.Manifold.extChartAt_totalSpace_apply_snd]; exact hξ ξ rfl

private lemma extChartAt_cotangent_self (U : Opens (ℝ × ℝ × ℝ))
    (z₀ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U) :
    extChartAt (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ × ℝ) →L[ℝ] ℝ)) z₀ z₀ = cotangentCoord U z₀ :=
  (extChartAt_cotangent_eventuallyEq U z₀).self_of_nhds

private lemma coordHamiltonian_eventuallyEq_comp_symm (U : Opens (ℝ × ℝ × ℝ))
    (H : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U → ℝ)
    (z₀ : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U) :
    coordHamiltonian U H =ᶠ[𝓝 (cotangentCoord U z₀)]
      H ∘ (extChartAt (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ × ℝ) →L[ℝ] ℝ)) z₀).symm := by
  let J := 𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ × ℝ) →L[ℝ] ℝ)
  let φ := extChartAt J z₀
  have htarget_nhds : φ.target ∈ 𝓝 (cotangentCoord U z₀) := by
    rw [← extChartAt_cotangent_self U z₀]; exact extChartAt_target_mem_nhds z₀
  have hsymm_cont : ContinuousAt φ.symm (cotangentCoord U z₀) := by
    rw [← extChartAt_cotangent_self U z₀]; exact continuousAt_extChartAt_symm z₀
  have hev_chart : ∀ᶠ w in 𝓝 (cotangentCoord U z₀),
      φ (φ.symm w) = cotangentCoord U (φ.symm w) := by
    refine hsymm_cont.eventually (p := fun ξ ↦ φ ξ = cotangentCoord U ξ) ?_
    rw [show φ.symm (cotangentCoord U z₀) = z₀ by
      rw [← extChartAt_cotangent_self U z₀]; exact extChartAt_to_inv z₀]
    exact extChartAt_cotangent_eventuallyEq U z₀
  filter_upwards [htarget_nhds, hev_chart] with w hw hφw
  have hcw : cotangentCoord U (φ.symm w) = w := by rw [← hφw]; exact φ.right_inv hw
  conv_lhs => rw [← hcw]
  rw [coordHamiltonian_cotangentCoord, Function.comp_apply]

/-- The manifold Hamiltonian vector field of `H` on `T*U` read at `z` via `tangentSpaceCastModel`
equals the linear symplectic Hamiltonian vector field of `coordHamiltonian U H` at
`cotangentCoord U z`. -/
theorem hamiltonianVectorField_eq_coordHamiltonian (U : Opens (ℝ × ℝ × ℝ))
    (H : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U → ℝ)
    (z : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U) :
    tangentSpaceCastModel (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ × ℝ) →L[ℝ] ℝ)) z
        ((TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ, ℝ × ℝ × ℝ) U).hamiltonianVectorField H z) =
      (TauCeti.strongDualCotangentSymplecticForm (V := ℝ × ℝ × ℝ)).hamiltonianVectorField
        (coordHamiltonian U H) (cotangentCoord U z) := by
  let J := 𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ × ℝ) →L[ℝ] ℝ)
  let φ := extChartAt J z
  have hev := coordHamiltonian_eventuallyEq_comp_symm U H z
  have hwritten : writtenInExtChartAt J 𝓘(ℝ) z H = H ∘ φ.symm := by
    funext w; simp [writtenInExtChartAt, φ]
  have hiff : MDifferentiableAt J 𝓘(ℝ) H z ↔
      DifferentiableAt ℝ (coordHamiltonian U H) (cotangentCoord U z) := by
    constructor
    · intro hmd
      rw [mdifferentiableAt_iff] at hmd
      have hd : DifferentiableAt ℝ (H ∘ φ.symm) (cotangentCoord U z) := by
        have hd_within := hmd.2
        rwa [hwritten, ModelWithCorners.range_eq_univ, differentiableWithinAt_univ,
          extChartAt_cotangent_self U z] at hd_within
      exact hd.congr_of_eventuallyEq hev
    · intro hdf
      have h1 : DifferentiableAt ℝ (H ∘ φ.symm) (φ z) := by
        rw [extChartAt_cotangent_self U z]; exact hdf.congr_of_eventuallyEq hev.symm
      have heqH : H =ᶠ[𝓝 z] (H ∘ φ.symm) ∘ φ := by
        filter_upwards [extChartAt_source_mem_nhds (I := J) z] with y hy
        change H y = H (φ.symm (φ y)); rw [φ.left_inv hy]
      rw [mdifferentiableAt_iff]
      refine ⟨(h1.continuousAt.comp (continuousAt_extChartAt z)).congr heqH.symm, ?_⟩
      rwa [hwritten, ModelWithCorners.range_eq_univ, differentiableWithinAt_univ]
  have hmv : ∀ v : (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ),
      mvfderiv J H z ((tangentSpaceCastModel J z).symm v) =
        fderiv ℝ (coordHamiltonian U H) (cotangentCoord U z) v := fun v ↦ by
    rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv]
    split_ifs with hmd
    · rw [hwritten, ModelWithCorners.range_eq_univ, fderivWithin_univ]
      change fderiv ℝ (H ∘ φ.symm) (φ z) v = _
      rw [extChartAt_cotangent_self U z, ← hev.fderiv_eq]
    · have hnot : ¬ DifferentiableAt ℝ (coordHamiltonian U H) (cotangentCoord U z) :=
        mt hiff.mpr hmd
      have h0 : fderiv ℝ (coordHamiltonian U H) (cotangentCoord U z) = 0 := by
        rw [← fderivWithin_univ, fderivWithin_zero_of_not_differentiableWithinAt]
        simpa [differentiableWithinAt_univ] using hnot
      rw [h0]
      rfl
  rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  have heval :=
    TauCeti.CotangentBundle.isSymplectic_symplecticForm.isNondegenerate.eval₂_hamiltonianVectorField
      H z ((tangentSpaceCastModel J z).symm v)
  rw [TauCeti.CotangentBundle.eval₂_symplecticForm z] at heval
  exact heval.trans (hmv v)

private lemma continuousWithinAt_of_cotangentCoord {U : Opens (ℝ × ℝ × ℝ)}
    {lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U} {I : Set ℝ} {t : ℝ}
    (hc : ContinuousWithinAt (fun r ↦ cotangentCoord U (lam r)) I t) :
    ContinuousWithinAt lam I t := by
  let J := 𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ × ℝ) →L[ℝ] ℝ)
  let φ := extChartAt J (lam t)
  let f := fun r ↦ cotangentCoord U (lam r)
  have htarget_nhds : φ.target ∈ 𝓝 (f t) := by
    change φ.target ∈ 𝓝 (cotangentCoord U (lam t))
    rw [← extChartAt_cotangent_self U (lam t)]; exact extChartAt_target_mem_nhds (lam t)
  have hsymm_cont : ContinuousAt φ.symm (f t) := by
    change ContinuousAt φ.symm (cotangentCoord U (lam t))
    rw [← extChartAt_cotangent_self U (lam t)]; exact continuousAt_extChartAt_symm (lam t)
  have hev_chart : ∀ᶠ w in 𝓝 (f t), φ (φ.symm w) = cotangentCoord U (φ.symm w) := by
    refine hsymm_cont.eventually (p := fun ξ ↦ φ ξ = cotangentCoord U ξ) ?_
    rw [show φ.symm (f t) = lam t by
      change φ.symm (cotangentCoord U (lam t)) = lam t
      rw [← extChartAt_cotangent_self U (lam t)]; exact extChartAt_to_inv (lam t)]
    exact extChartAt_cotangent_eventuallyEq U (lam t)
  have hev_lam : lam =ᶠ[𝓝[I] t] φ.symm ∘ f := by
    filter_upwards [hc.eventually (Filter.inter_mem htarget_nhds hev_chart)] with r ⟨hrT, hrC⟩
    exact cotangentCoord_injective U (by rw [Function.comp_apply, ← hrC, φ.right_inv hrT])
  have hpt : lam t = (φ.symm ∘ f) t := by
    change lam t = φ.symm (cotangentCoord U (lam t))
    rw [← extChartAt_cotangent_self U (lam t), extChartAt_to_inv (lam t)]
  exact (hsymm_cont.comp_continuousWithinAt hc).congr_of_eventuallyEq hev_lam hpt

/-- Coordinate characterization of `SolvesHamiltonEquationsOn U H lam I`: `lam` solves Hamilton's
equations on `I` if and only if `t ↦ cotangentCoord U (lam t)` has derivative within `I` equal to
`(strongDualCotangentSymplecticForm).hamiltonianVectorField (coordHamiltonian U H)` on `I`. -/
theorem solvesHamiltonEquationsOn_iff_hasDerivWithinAt (U : Opens (ℝ × ℝ × ℝ))
    (H : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U → ℝ)
    (lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U) (I : Set ℝ) :
    SolvesHamiltonEquationsOn U H lam I ↔
      ∀ t ∈ I, HasDerivWithinAt (fun r ↦ cotangentCoord U (lam r))
        ((TauCeti.strongDualCotangentSymplecticForm (V := ℝ × ℝ × ℝ)).hamiltonianVectorField
          (coordHamiltonian U H) (cotangentCoord U (lam t))) I t := by
  rw [solvesHamiltonEquationsOn_iff]
  refine forall₂_congr fun t ht ↦ ?_
  let J := 𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ × ℝ) →L[ℝ] ℝ)
  set V := (TauCeti.strongDualCotangentSymplecticForm (V := ℝ × ℝ × ℝ)).hamiltonianVectorField
    (coordHamiltonian U H) (cotangentCoord U (lam t))
  have hV : (TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ, ℝ × ℝ × ℝ) U).hamiltonianVectorField H
      (lam t) = ((V.1, V.2) : TangentSpace J (lam t)) := by
    apply (tangentSpaceCastModel J (lam t)).injective
    exact hamiltonianVectorField_eq_coordHamiltonian U H (lam t)
  rw [hV, TauCeti.Manifold.hasMFDerivWithinAt_totalSpace_curve_iff]
  have hbase : (fun r ↦ extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) (lam t).proj (lam r).proj) =
      fun r ↦ (cotangentCoord U (lam r)).1 :=
    funext fun r ↦ extChartAt_opens_apply U (lam t).proj (lam r).proj
  rw [hbase]
  have htriv_of_cont : ContinuousWithinAt lam I t →
      (fun r ↦ (trivializationAt ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)
        (fun x : U ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x →L[ℝ] ℝ) (lam t).proj (lam r)).2) =ᶠ[𝓝[I] t]
        fun r ↦ (cotangentCoord U (lam r)).2 := fun hcont ↦ by
    have hproj := (FiberBundle.continuous_proj _ _).continuousAt.comp_continuousWithinAt hcont
    filter_upwards [hproj.eventually (eventually_trivializationAt_cotangent_eq U (lam t).proj)]
      with r hr using hr (lam r) rfl
  have hpt2 : (trivializationAt ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)
      (fun x : U ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x →L[ℝ] ℝ) (lam t).proj (lam t)).2 =
      (cotangentCoord U (lam t)).2 :=
    (eventually_trivializationAt_cotangent_eq U (lam t).proj).self_of_nhds (lam t) rfl
  constructor
  · rintro ⟨hcont, hd1, hd2⟩
    exact hd1.prodMk (hd2.congr_of_eventuallyEq (htriv_of_cont hcont).symm hpt2.symm)
  · intro hd
    have hcont := continuousWithinAt_of_cotangentCoord hd.continuousWithinAt
    have hd1 := (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ)
      ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hd
    have hd2 := (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ)
      ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hd
    exact ⟨hcont, hd1, hd2.congr_of_eventuallyEq (htriv_of_cont hcont) hpt2⟩

/-- Coordinate characterization of `SolvesHamiltonEquationsOn` for any ambient function `K`
agreeing in Fréchet derivative with `coordHamiltonian U H` along `lam` on `I`. -/
theorem solvesHamiltonEquationsOn_iff_of_fderiv_eq (U : Opens (ℝ × ℝ × ℝ))
    {H : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U → ℝ}
    {K : (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) → ℝ}
    {lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U} {I : Set ℝ}
    (hHK : ∀ t ∈ I, fderiv ℝ (coordHamiltonian U H) (cotangentCoord U (lam t)) =
      fderiv ℝ K (cotangentCoord U (lam t))) :
    SolvesHamiltonEquationsOn U H lam I ↔
      ∀ t ∈ I, HasDerivWithinAt (fun r ↦ cotangentCoord U (lam r))
        ((TauCeti.strongDualCotangentSymplecticForm (V := ℝ × ℝ × ℝ)).hamiltonianVectorField
          K (cotangentCoord U (lam t))) I t := by
  rw [solvesHamiltonEquationsOn_iff_hasDerivWithinAt]
  refine forall₂_congr fun t ht ↦ ?_
  rw [TauCeti.SymplecticForm.hamiltonianVectorField_def,
    TauCeti.SymplecticForm.hamiltonianVectorField_def, hHK t ht]

/-! ### Section 2: Remark 2.1 -/

/-- Differential invariance of Hamilton's equations: if `H, Htilde : T*U → ℝ` have equal
manifold differentials `mfderiv H (lam t) = mfderiv Htilde (lam t)` at every point `lam t`
(`t ∈ I`), then `lam` solves Hamilton's equations for `H` on `I` if and only if `lam` solves
Hamilton's equations for `Htilde` on `I`. -/
theorem solvesHamiltonEquationsOn_iff_of_mfderiv_eq (U : Opens (ℝ × ℝ × ℝ))
    {H Htilde : TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U → ℝ}
    {lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) U} {I : Set ℝ}
    (hd : ∀ t ∈ I,
      mfderiv (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ × ℝ) →L[ℝ] ℝ)) 𝓘(ℝ) H (lam t) =
        mfderiv (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ × ℝ) →L[ℝ] ℝ)) 𝓘(ℝ) Htilde (lam t)) :
    SolvesHamiltonEquationsOn U H lam I ↔ SolvesHamiltonEquationsOn U Htilde lam I := by
  rw [solvesHamiltonEquationsOn_iff, solvesHamiltonEquationsOn_iff]
  refine forall₂_congr fun t ht ↦ ?_
  have hmv : mvfderiv (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ × ℝ) →L[ℝ] ℝ)) H (lam t) =
      mvfderiv (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ × ℝ) →L[ℝ] ℝ)) Htilde (lam t) := by
    ext w
    rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply, hd t ht]
    rfl
  rw [TauCeti.SmoothTwoForm.hamiltonianVectorField_def,
    TauCeti.SmoothTwoForm.hamiltonianVectorField_def, hmv]

/-! ### Section 3: Non-Differentiability of the Literal Unsquared Normal Hamiltonian -/

/-- Counterexample to smoothness of the unsquared support Hamiltonian: for any `a b : ℕ` and
admissible `α` (`IsSmoothAlpha α`), `unsquaredNormalHamiltonian modelBaseOpens (modelPsi b)
(modelMetric a α)` is not manifold-differentiable at the zero covector over
`(0, 0, 0) ∈ modelManifoldOpens`. -/
theorem not_mdifferentiableAt_unsquaredNormalHamiltonian (a b : ℕ) {α : ℝ → ℝ}
    (hα : IsSmoothAlpha α) :
    let hx₀ : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ modelManifoldOpens := by
      simpa using modelGamma_mem_modelManifoldOpens (t := 0) ⟨by norm_num, by norm_num⟩
    ¬ MDifferentiableAt (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ × ℝ) →L[ℝ] ℝ)) 𝓘(ℝ)
        (unsquaredNormalHamiltonian modelBaseOpens (modelPsi b) (modelMetric a α))
        (cotangentOfCoord modelManifoldOpens (0, 0, 0) hx₀ 0) := by
  intro hx₀ hmd
  have hg := isSmoothHorizMetricOn_modelMetric a hα
  let J := 𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ × ℝ) →L[ℝ] ℝ)
  let H₀ := unsquaredNormalHamiltonian modelBaseOpens (modelPsi b) (modelMetric a α)
  let z₀ := cotangentOfCoord modelManifoldOpens (0, 0, 0) hx₀ 0
  let p₁ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  have hz₀_coord : cotangentCoord modelManifoldOpens z₀ =
      (((0 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ)) :=
    cotangentCoord_cotangentOfCoord modelManifoldOpens (0, 0, 0) hx₀ 0
  have hev := coordHamiltonian_eventuallyEq_comp_symm modelManifoldOpens H₀ z₀
  have hwritten : writtenInExtChartAt J 𝓘(ℝ) z₀ H₀ = H₀ ∘ (extChartAt J z₀).symm := by
    funext w; simp [writtenInExtChartAt]
  have hd_chart : DifferentiableAt ℝ (H₀ ∘ (extChartAt J z₀).symm)
      (cotangentCoord modelManifoldOpens z₀) := by
    rw [mdifferentiableAt_iff] at hmd
    have hd_within := hmd.2
    rwa [hwritten, ModelWithCorners.range_eq_univ, differentiableWithinAt_univ,
      extChartAt_cotangent_self modelManifoldOpens z₀] at hd_within
  have hd_coord : DifferentiableAt ℝ (coordHamiltonian modelManifoldOpens H₀)
      (((0 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ)) := by
    rw [← hz₀_coord]; exact hd_chart.congr_of_eventuallyEq hev
  let f : ℝ → (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) :=
    fun s ↦ (((0 : ℝ), (0 : ℝ), (0 : ℝ)), s • p₁)
  have hf_diff : DifferentiableAt ℝ f 0 :=
    (differentiableAt_const _).prodMk (differentiableAt_id.smul_const p₁)
  have hf0 : f 0 = (((0 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ)) := by
    simp [f, zero_smul]
  have hcomp_diff : DifferentiableAt ℝ (coordHamiltonian modelManifoldOpens H₀ ∘ f) 0 :=
    DifferentiableAt.comp 0 (by simpa only [hf0] using hd_coord) hf_diff
  have hcomp_eq : coordHamiltonian modelManifoldOpens H₀ ∘ f = fun s : ℝ ↦ |s| := by
    funext s
    let γs := cotangentOfCoord modelManifoldOpens (0, 0, 0) hx₀ (s • p₁)
    have hγs_coord : cotangentCoord modelManifoldOpens γs = f s :=
      cotangentCoord_cotangentOfCoord modelManifoldOpens (0, 0, 0) hx₀ (s • p₁)
    dsimp only [Function.comp_def, H₀]
    rw [← hγs_coord, coordHamiltonian_cotangentCoord,
      unsquaredNormalHamiltonian_eq_sqrt hg γs, normalKineticHamiltonian_apply]
    have hcov_s : horizCovector modelBaseOpens (modelPsi b) γs =
        s • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      refine ContinuousLinearMap.ext fun u ↦ ?_
      have hc := congrArg Prod.snd hγs_coord
      rw [horizCovector_apply, ← cotangentCoord_snd_apply, hc, proj_cotangentOfCoord,
        horizEmbedCLM_apply]
      simp [f, p₁]
    have hinv_fst : (modelMetric a α (0, 0, 0)).inverse (ContinuousLinearMap.fst ℝ ℝ ℝ) =
        (1, 0) := by
      have h1 : modelMetric a α (0, 0, 0) (1, 0) = ContinuousLinearMap.fst ℝ ℝ ℝ := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        rw [modelMetric_apply, modelPhi_apply]; simp
      have hinv := (hg.isInvertible hx₀).inverse_apply_self (1, 0)
      rwa [h1] at hinv
    rw [hcov_s, proj_cotangentOfCoord, map_smul, smul_apply, smul_eq_mul, hinv_fst]
    have hsq : 2 * (1 / 2 * (s * (s • ((1 : ℝ), (0 : ℝ))).1)) = s ^ 2 := by
      simp only [Prod.smul_fst, smul_eq_mul, mul_one]; ring
    rw [coe_fst', hsq, Real.sqrt_sq_eq_abs]
  rw [hcomp_eq] at hcomp_diff
  have hd_abs := hcomp_diff.hasDerivAt
  have hd_pos : HasDerivWithinAt (fun s : ℝ ↦ |s|) 1 (Ici 0) 0 :=
    (hasDerivAt_id 0).hasDerivWithinAt.congr (fun s (hs : 0 ≤ s) ↦ abs_of_nonneg hs) (by simp)
  have hd_neg : HasDerivWithinAt (fun s : ℝ ↦ |s|) (-1) (Iic 0) 0 :=
    (hasDerivAt_id 0).neg.hasDerivWithinAt.congr (fun s (hs : s ≤ 0) ↦ abs_of_nonpos hs) (by simp)
  have h1 := uniqueDiffWithinAt_Ici (0 : ℝ) |>.eq_deriv _ hd_pos hd_abs.hasDerivWithinAt
  have h2 := uniqueDiffWithinAt_Iic (0 : ℝ) |>.eq_deriv _ hd_neg hd_abs.hasDerivWithinAt
  linarith

end Papers.arxiv_2505_11284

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

public import Papers.arxiv_2505_11284.CotangentBridge
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.GeodesicFlow

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel

/-!
# Projected Riemannian Geodesics and Normal-Extremal Projection Criterion

This module links Levi-Civita geodesics of the projected planar Riemannian metric
`projectedRiemannianMetric hg` on `Ω : Opens (ℝ × ℝ)` to the planar kinetic Hamiltonian flow and
proves **Proposition 2.4** (`\label{prop:quando-normal}`), characterizing normality of abnormal
curves inside the singular locus `{ψ = 0, dψ = 0}` by projected Riemannian geodesicity:

1. **Planar kinetic Hamiltonian and Levi-Civita Christoffel bridge**:
   `Papers.«arxiv-2505.11284».planarKineticHamiltonian`,
   `Papers.«arxiv-2505.11284».hamiltonianVectorField_planarKineticHamiltonian`,
   `Papers.«arxiv-2505.11284».christoffelMap_projectedRiemannianMetric`,
   `Papers.«arxiv-2505.11284».IsProjectedRiemannianGeodesicOn.congr`,
   `Papers.«arxiv-2505.11284».isProjectedRiemannianGeodesicOn_iff_christoffel`,
   `Papers.«arxiv-2505.11284».isProjectedRiemannianGeodesicOn_iff_hamiltonian`.
2. **Normal-extremal projection criterion (Proposition 2.4, `\label{prop:quando-normal}`)**:
   `Papers.«arxiv-2505.11284».projToOpens`,
   `Papers.«arxiv-2505.11284».isNormalCurveOn_iff_isProjectedRiemannianGeodesicOn_of_horizontal`,
   `Papers.«arxiv-2505.11284».isNormalCurveOn_iff_isProjectedRiemannianGeodesicOn`,
   `Papers.«arxiv-2505.11284».isNormalCurveOn_iff_isProjectedRiemannianGeodesicOn_projToOpens`.

## Main declarations

- `Papers.«arxiv-2505.11284».planarKineticHamiltonian`,
  `Papers.«arxiv-2505.11284».hamiltonianVectorField_planarKineticHamiltonian`,
  `Papers.«arxiv-2505.11284».nondegenerate_projectedBilinField`,
  `Papers.«arxiv-2505.11284».christoffelMap_projectedRiemannianMetric`,
  `Papers.«arxiv-2505.11284».IsProjectedRiemannianGeodesicOn.congr`,
  `Papers.«arxiv-2505.11284».isProjectedRiemannianGeodesicOn_iff_christoffel`,
  `Papers.«arxiv-2505.11284».isProjectedRiemannianGeodesicOn_iff_hamiltonian`.
- `Papers.«arxiv-2505.11284».projToOpens`,
  `Papers.«arxiv-2505.11284».isNormalCurveOn_iff_isProjectedRiemannianGeodesicOn_of_horizontal`,
  `Papers.«arxiv-2505.11284».isNormalCurveOn_iff_isProjectedRiemannianGeodesicOn`,
  `Papers.«arxiv-2505.11284».isNormalCurveOn_iff_isProjectedRiemannianGeodesicOn_projToOpens`.

## Source correspondence

- `main.tex` Section 2:
  - Proposition 2.4 (`\label{prop:quando-normal}`, `main.tex:320–363`):
    `Papers.«arxiv-2505.11284».isNormalCurveOn_iff_isProjectedRiemannianGeodesicOn_of_horizontal`,
    `Papers.«arxiv-2505.11284».isNormalCurveOn_iff_isProjectedRiemannianGeodesicOn`,
    `Papers.«arxiv-2505.11284».isNormalCurveOn_iff_isProjectedRiemannianGeodesicOn_projToOpens`.

-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped Bundle ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2505_11284

/-! ### Section 1: Projected Levi-Civita Geodesics and Planar Kinetic Hamiltonian Bridge -/

private lemma extChartAt_opens_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Opens E) (x y : U) : extChartAt 𝓘(ℝ, E) x y = (y : E) := by
  simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

/-- Planar kinetic Hamiltonian `H̄(q, p̄) = p̄((ḡ_q)⁻¹ p̄) / 2` on `ℝ² × (ℝ² →L[ℝ] ℝ)`. -/
def planarKineticHamiltonian (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
    (z : (ℝ × ℝ) × ((ℝ × ℝ) →L[ℝ] ℝ)) : ℝ :=
  TauCeti.legendreHamiltonian (TauCeti.kineticLagrangian (projectedBilinField g))
    (fun w ↦ (projectedBilinField g w.1).inverse w.2) z

theorem planarKineticHamiltonian_def (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) :
    planarKineticHamiltonian g =
      TauCeti.legendreHamiltonian (TauCeti.kineticLagrangian (projectedBilinField g))
        (fun w ↦ (projectedBilinField g w.1).inverse w.2) := by rfl

@[simp, grind =] theorem planarKineticHamiltonian_apply
    (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (z : (ℝ × ℝ) × ((ℝ × ℝ) →L[ℝ] ℝ)) :
    planarKineticHamiltonian g z = z.2 ((projectedBilinField g z.1).inverse z.2) / 2 := by
  rw [planarKineticHamiltonian_def, TauCeti.legendreHamiltonian_kineticLagrangian]

private lemma isSymm_projectedBilinField {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    {q : ℝ × ℝ} (hq : q ∈ Ω) : (projectedBilinField g q).toBilinForm.IsSymm := by
  rw [ContinuousLinearMap.isSymm_toBilinForm_iff]
  intro u v; rw [projectedBilinField_apply]; exact hg.symm (mem_cylinderOpens_iff.mpr hq) u v

private lemma isInvertible_projectedBilinField {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    {q : ℝ × ℝ} (hq : q ∈ Ω) : (projectedBilinField g q).IsInvertible := by
  rw [projectedBilinField_apply]; exact hg.isInvertible (mem_cylinderOpens_iff.mpr hq)

/-- Nondegeneracy of the projected planar bilinear form `projectedBilinField g q` at `q ∈ Ω`. -/
theorem nondegenerate_projectedBilinField {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    {q : ℝ × ℝ} (hq : q ∈ Ω) : (projectedBilinField g q).toBilinForm.Nondegenerate := by
  refine (isSymm_projectedBilinField hg hq).isRefl.nondegenerate_iff_separatingLeft.mpr ?_
  intro u hu; by_contra hu0
  have hpos : 0 < projectedBilinField g q u u := by
    rw [projectedBilinField_apply]; exact hg.pos (mem_cylinderOpens_iff.mpr hq) hu0
  exact hpos.ne' (hu u)

private lemma contDiffAt_projectedBilinField {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    {q : ℝ × ℝ} (hq : q ∈ Ω) : ContDiffAt ℝ ∞ (projectedBilinField g) q :=
  (hg.contDiffOn_projectedBilinField q hq).contDiffAt (Ω.isOpen.mem_nhds hq)

/-- Explicit formula for the Hamiltonian vector field of `planarKineticHamiltonian g` on `Ω`. -/
theorem hamiltonianVectorField_planarKineticHamiltonian {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    {z : (ℝ × ℝ) × ((ℝ × ℝ) →L[ℝ] ℝ)} (hq : z.1 ∈ Ω) :
    (TauCeti.strongDualCotangentSymplecticForm (V := ℝ × ℝ)).hamiltonianVectorField
        (planarKineticHamiltonian g) z =
      ((projectedBilinField g z.1).inverse z.2,
        fderiv ℝ (fun y ↦ TauCeti.kineticLagrangian (projectedBilinField g)
          (y, (projectedBilinField g z.1).inverse z.2)) z.1) := by
  have hinv := isInvertible_projectedBilinField hg hq
  have hg_diff : DifferentiableAt ℝ (projectedBilinField g) z.1 :=
    (contDiffAt_projectedBilinField hg hq).differentiableAt (by simp)
  have hw : DifferentiableAt ℝ
      (fun w : (ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ) ↦ (projectedBilinField g w.1).inverse w.2) z := by
    have h1 : DifferentiableAt ℝ
        (fun w : (ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ) ↦ projectedBilinField g w.1) z :=
      hg_diff.comp z differentiableAt_fst
    have hi : DifferentiableAt ℝ ContinuousLinearMap.inverse (projectedBilinField g z.1) :=
      (hinv.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero
    exact (DifferentiableAt.comp (g := ContinuousLinearMap.inverse) z hi h1).clm_apply
      differentiableAt_snd
  have hp : fderiv ℝ (fun v ↦ TauCeti.kineticLagrangian (projectedBilinField g) (z.1, v))
      ((projectedBilinField g z.1).inverse z.2) = z.2 := by
    rw [TauCeti.fderiv_kineticLagrangian_snd (isSymm_projectedBilinField hg hq)]
    exact hinv.self_apply_inverse z.2
  rw [planarKineticHamiltonian_def]
  exact TauCeti.hamiltonianVectorField_legendreHamiltonian hw hg_diff.kineticLagrangian hp

private lemma isContMDiffRiemannianBundle_projected {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    [RiemannianBundle (fun x : Ω ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) x)]
    (hinner : ∀ (x : Ω) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
      @Inner.inner ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x) _ v w =
        (projectedRiemannianMetric hg).inner x v w) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 1 (ℝ × ℝ)
      (fun x : Ω ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :=
  ⟨(projectedRiemannianMetric hg).inner,
    (projectedRiemannianMetric hg).contMDiff.of_le (by norm_num), hinner⟩

/-- Identification of the Levi-Civita chart Christoffel map of `projectedRiemannianMetric hg` on
`Ω` with `TauCeti.Manifold.christoffelSecondKind (projectedBilinField g)`. -/
theorem christoffelMap_projectedRiemannianMetric {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    (q : Ω) (v u : ℝ × ℝ) :
    let _ : RiemannianBundle (fun x : Ω ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :=
      ⟨(projectedRiemannianMetric hg).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 1 (ℝ × ℝ)
        (fun x : Ω ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :=
      ⟨(projectedRiemannianMetric hg).inner, (projectedRiemannianMetric hg).contMDiff.of_le
        (by norm_num), Bundle.ContMDiffRiemannianMetric.inner_eq (projectedRiemannianMetric hg)⟩
    TauCeti.Manifold.christoffelMap (Module.finBasis ℝ (ℝ × ℝ))
      ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ × ℝ) Ω).isCovariantDerivativeOn
        (s := (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) q).baseSet)) q v u =
      TauCeti.Manifold.christoffelSecondKind (projectedBilinField g) q.1 u v := by
  intro _ _
  let G := (projectedRiemannianMetric hg).toNondegenerateMetric
  have hGinner : ∀ (x : Ω) (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) x), G x w₁ w₂ = inner ℝ w₁ w₂ := by
    intro x w₁ w₂
    rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
    exact (Bundle.ContMDiffRiemannianMetric.inner_eq (projectedRiemannianMetric hg) x w₁ w₂).symm
  have hLC : G.IsLeviCivitaConnection (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ × ℝ) Ω) :=
    (G.isLeviCivitaConnection_iff_of_apply_eq_inner hGinner).mpr
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, ℝ × ℝ))
  rw [hLC.christoffelMap_apply_eq_christoffelSecondKind (Module.finBasis ℝ (ℝ × ℝ))
    (mem_extChartAt_source q) (by simp) v u, extChartAt_opens_apply Ω q q]
  have hev : G.chartMetric q =ᶠ[𝓝 q.1] projectedBilinField g := by
    have htarget : (extChartAt 𝓘(ℝ, ℝ × ℝ) q).target = (Ω : Set (ℝ × ℝ)) :=
      Ω.extChartAt_opens_target q
    have hsymm_cont : ContinuousAt (extChartAt 𝓘(ℝ, ℝ × ℝ) q).symm q.1 := by
      rw [← extChartAt_opens_apply Ω q q]; exact continuousAt_extChartAt_symm q
    have hev_triv : ∀ᶠ z in 𝓝 q.1, ∀ w : ℝ × ℝ,
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ))
          ((extChartAt 𝓘(ℝ, ℝ × ℝ) q).symm z)
          ((trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) q).symm
            ((extChartAt 𝓘(ℝ, ℝ × ℝ) q).symm z) w) =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ)
            (((extChartAt 𝓘(ℝ, ℝ × ℝ) q).symm z : Ω) : ℝ × ℝ)).symm w := by
      refine hsymm_cont.eventually (p := fun y : Ω ↦ ∀ w : ℝ × ℝ,
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) y
          ((trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) q).symm y w) =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (y : ℝ × ℝ)).symm w) ?_
      rw [show (extChartAt 𝓘(ℝ, ℝ × ℝ) q).symm q.1 = q by
        rw [← extChartAt_opens_apply Ω q q]; exact extChartAt_to_inv q]
      filter_upwards [
        (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) q).open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt _ _ q),
        TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
          (I := 𝓘(ℝ, ℝ × ℝ)) q] with y hybase hy w
      rw [← Trivialization.symmL_apply (R := ℝ) _ hybase, hy w, TangentBundle.symmL_model_space]
      rfl
    filter_upwards [Ω.isOpen.mem_nhds q.2, hev_triv] with z hz htriv
    have hzT : z ∈ (extChartAt 𝓘(ℝ, ℝ × ℝ) q).target := htarget ▸ hz
    refine ContinuousLinearMap.ext fun w₁ ↦ ContinuousLinearMap.ext fun w₂ ↦ ?_
    rw [G.chartMetric_apply hzT w₁ w₂]
    dsimp only [G]
    rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      projectedRiemannianMetric_inner hg, htriv w₁, htriv w₂,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    have hcoe : (((extChartAt 𝓘(ℝ, ℝ × ℝ) q).symm z : Ω) : ℝ × ℝ) = z := by
      simpa using Ω.coe_extChartAt_symm_apply q hzT
    rw [hcoe]
  rw [TauCeti.Manifold.christoffelSecondKind_def, TauCeti.Manifold.christoffelSecondKind_def,
    hev.self_of_nhds, hev.fderiv_eq]

/-- Congruence of `IsProjectedRiemannianGeodesicOn` under equality on `I`. -/
theorem IsProjectedRiemannianGeodesicOn.congr {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} {hg : IsSmoothHorizMetricOn Ω g}
    {γbar₁ γbar₂ : ℝ → Ω} {I : Set ℝ}
    (h : IsProjectedRiemannianGeodesicOn hg γbar₁ I) (heq : EqOn γbar₂ γbar₁ I) :
    IsProjectedRiemannianGeodesicOn hg γbar₂ I := by
  rw [isProjectedRiemannianGeodesicOn_iff] at h ⊢
  let _ : RiemannianBundle (fun x : Ω ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :=
    ⟨(projectedRiemannianMetric hg).toRiemannianMetric⟩
  let _ := isContMDiffRiemannianBundle_projected hg
    (Bundle.ContMDiffRiemannianMetric.inner_eq (projectedRiemannianMetric hg))
  exact h.congr heq

/-- Coordinate second-order ODE characterization of `IsProjectedRiemannianGeodesicOn hg γbar I`
on any parameter set `I` with `UniqueDiffOn ℝ I`. -/
theorem isProjectedRiemannianGeodesicOn_iff_christoffel {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    {γbar : ℝ → Ω} {I : Set ℝ} (hI : UniqueDiffOn ℝ I) :
    IsProjectedRiemannianGeodesicOn hg γbar I ↔
      ContDiffOn ℝ 2 (fun t ↦ (γbar t : ℝ × ℝ)) I ∧
      ∀ t ∈ I, derivWithin (derivWithin (fun s ↦ (γbar s : ℝ × ℝ)) I) I t +
        TauCeti.Manifold.christoffelSecondKind (projectedBilinField g) (γbar t).1
          (derivWithin (fun s ↦ (γbar s : ℝ × ℝ)) I t)
          (derivWithin (fun s ↦ (γbar s : ℝ × ℝ)) I t) = 0 := by
  rw [isProjectedRiemannianGeodesicOn_iff]
  let _ : RiemannianBundle (fun x : Ω ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :=
    ⟨(projectedRiemannianMetric hg).toRiemannianMetric⟩
  let _ := isContMDiffRiemannianBundle_projected hg
    (Bundle.ContMDiffRiemannianMetric.inner_eq (projectedRiemannianMetric hg))
  rw [TauCeti.Manifold.isGeodesicCurveOn_iff_chart hI]
  have hcmd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 2 γbar I ↔
      ContDiffOn ℝ 2 (fun t ↦ (γbar t : ℝ × ℝ)) I :=
    forall₂_congr fun t _ ↦
      (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff γbar I t).symm.trans
        contMDiffWithinAt_iff_contDiffWithinAt
  rw [hcmd]
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  have hchart : (extChartAt 𝓘(ℝ, ℝ × ℝ) (γbar t) ∘ γbar) = fun s ↦ (γbar s : ℝ × ℝ) :=
    funext fun s ↦ extChartAt_opens_apply Ω (γbar t) (γbar s)
  rw [hchart, christoffelMap_projectedRiemannianMetric hg (γbar t)]

private lemma contDiffAt_planarKineticHamiltonian {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    {z : (ℝ × ℝ) × ((ℝ × ℝ) →L[ℝ] ℝ)} (hq : z.1 ∈ Ω) :
    ContDiffAt ℝ ∞ (planarKineticHamiltonian g) z := by
  have h1 : ContDiffAt ℝ ∞
      (fun w : (ℝ × ℝ) × ((ℝ × ℝ) →L[ℝ] ℝ) ↦ projectedBilinField g w.1) z :=
    (contDiffAt_projectedBilinField hg hq).comp z contDiffAt_fst
  have hinv : ContDiffAt ℝ ∞
      (fun w : (ℝ × ℝ) × ((ℝ × ℝ) →L[ℝ] ℝ) ↦ (projectedBilinField g w.1).inverse) z :=
    ContDiffAt.comp (g := ContinuousLinearMap.inverse) z
      (isInvertible_projectedBilinField hg hq).contDiffAt_map_inverse h1
  rw [funext (planarKineticHamiltonian_apply g)]
  exact (contDiffAt_snd.clm_apply (hinv.clm_apply contDiffAt_snd)).div_const 2

private lemma contDiffOn_planar_hamiltonianVectorField {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g) :
    ContDiffOn ℝ ∞
      ((TauCeti.strongDualCotangentSymplecticForm (V := ℝ × ℝ)).hamiltonianVectorField
        (planarKineticHamiltonian g))
      ((Ω : Set (ℝ × ℝ)) ×ˢ univ) := fun z hz ↦ by
  have hfd_at : ContDiffAt ℝ ∞ (fderiv ℝ (planarKineticHamiltonian g)) z :=
    (contDiffAt_planarKineticHamiltonian hg hz.1).fderiv_right (by simp)
  rw [funext
    ((TauCeti.strongDualCotangentSymplecticForm (V := ℝ × ℝ)).hamiltonianVectorField_def _)]
  exact ((TauCeti.strongDualCotangentSymplecticForm
    (V := ℝ × ℝ)).toBilinForm.toContinuousBilinearMap.inverse.contDiff.contDiffAt.comp z
      hfd_at).contDiffWithinAt

/-- Equivalence between `IsProjectedRiemannianGeodesicOn hg γbar I` and existence of a planar
momentum curve `p̄ : ℝ → (ℝ × ℝ) →L[ℝ] ℝ` solving Hamilton's equations for
`planarKineticHamiltonian g` within `I`. -/
theorem isProjectedRiemannianGeodesicOn_iff_hamiltonian {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    {γbar : ℝ → Ω} {I : Set ℝ} (hI : UniqueDiffOn ℝ I) :
    IsProjectedRiemannianGeodesicOn hg γbar I ↔
      ∃ pbar : ℝ → (ℝ × ℝ) →L[ℝ] ℝ, ∀ t ∈ I,
        HasDerivWithinAt (fun s ↦ ((γbar s : ℝ × ℝ), pbar s))
          ((TauCeti.strongDualCotangentSymplecticForm (V := ℝ × ℝ)).hamiltonianVectorField
            (planarKineticHamiltonian g) ((γbar t : ℝ × ℝ), pbar t)) I t := by
  rw [isProjectedRiemannianGeodesicOn_iff_christoffel hg hI]
  let q : ℝ → ℝ × ℝ := fun s ↦ (γbar s : ℝ × ℝ)
  let gbar := projectedBilinField g
  constructor
  · rintro ⟨hq2, hgeo⟩
    let v : ℝ → ℝ × ℝ := derivWithin q I
    refine ⟨fun s ↦ gbar (q s) (v s), fun t ht ↦ ?_⟩
    have hqt : q t ∈ Ω := (γbar t).2
    have hnd := nondegenerate_projectedBilinField hg hqt
    have hg_diff : DifferentiableAt ℝ gbar (q t) :=
      (contDiffAt_projectedBilinField hg hqt).differentiableAt (by simp)
    have hq_d : HasDerivWithinAt q (v t) I t :=
      (hq2.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    have hv_d : HasDerivWithinAt v (derivWithin v I t) I t :=
      ((hq2.derivWithin hI (by norm_num)).differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hacc : derivWithin v I t =
        -TauCeti.Manifold.christoffelSecondKind gbar (q t) (v t) (v t) :=
      eq_neg_of_add_eq_zero_left (hgeo t ht)
    rw [hamiltonianVectorField_planarKineticHamiltonian hg hqt]
    have hinv_p := (isInvertible_projectedBilinField hg hqt).inverse_apply_self (v t)
    dsimp only [gbar] at hinv_p ⊢
    rw [hinv_p]
    refine hq_d.prodMk (((hg_diff.hasFDerivAt.comp_hasDerivWithinAt t hq_d).clm_apply
      hv_d).congr_deriv (ContinuousLinearMap.ext fun w ↦ ?_))
    have hfst_apply := TauCeti.fderiv_kineticLagrangian_fst hg_diff (v t) w
    have hcomp_eq : (gbar ∘ q) t = gbar (q t) := rfl
    rw [add_apply, hfst_apply, hacc, map_neg, neg_apply, hcomp_eq]
    have hap : (projectedBilinField g (q t))
        (TauCeti.Manifold.christoffelSecondKind (projectedBilinField g) (q t) (v t) (v t)) w =
        TauCeti.Manifold.christoffelFirstKind (projectedBilinField g) (q t) (v t) (v t) w :=
      TauCeti.Manifold.apply_christoffelSecondKind hnd (v t) (v t) w
    dsimp only [gbar] at hap ⊢
    rw [hap, TauCeti.Manifold.christoffelFirstKind_apply]
    ring
  · rintro ⟨pbar, hham⟩
    let XH := (TauCeti.strongDualCotangentSymplecticForm (V := ℝ × ℝ)).hamiltonianVectorField
      (planarKineticHamiltonian g)
    let z : ℝ → (ℝ × ℝ) × ((ℝ × ℝ) →L[ℝ] ℝ) := fun s ↦ (q s, pbar s)
    have hXH_cd := contDiffOn_planar_hamiltonianVectorField hg
    have hz_maps : MapsTo z I ((Ω : Set (ℝ × ℝ)) ×ˢ univ) := fun s _ ↦ ⟨(γbar s).2, trivial⟩
    have hz_diff : DifferentiableOn ℝ z I := fun t ht ↦ (hham t ht).differentiableWithinAt
    have hz_deriv : ∀ t ∈ I, derivWithin z I t = XH (z t) :=
      fun t ht ↦ (hham t ht).derivWithin (hI t ht)
    have hz1 : ContDiffOn ℝ 1 z I := by
      rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_derivWithin hI]
      refine ⟨hz_diff, by simp, ?_⟩
      rw [Nat.cast_zero, contDiffOn_zero]
      exact (hXH_cd.continuousOn.comp hz_diff.continuousOn hz_maps).congr hz_deriv
    have hz2 : ContDiffOn ℝ 2 z I := by
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_derivWithin hI]
      exact ⟨hz_diff, by simp, ((hXH_cd.of_le (by simp)).comp hz1 hz_maps).congr hz_deriv⟩
    have hq2 : ContDiffOn ℝ 2 q I := contDiff_fst.comp_contDiffOn hz2
    refine ⟨hq2, fun t ht ↦ ?_⟩
    have hqt : q t ∈ Ω := (γbar t).2
    have hnd := nondegenerate_projectedBilinField hg hqt
    have hg_diff : DifferentiableAt ℝ gbar (q t) :=
      (contDiffAt_projectedBilinField hg hqt).differentiableAt (by simp)
    let v : ℝ → ℝ × ℝ := derivWithin q I
    have hveq : ∀ s ∈ I, v s = (gbar (q s)).inverse (pbar s) := fun s hs ↦ by
      have hs_ham := hham s hs
      rw [hamiltonianVectorField_planarKineticHamiltonian hg (γbar s).2] at hs_ham
      exact ((ContinuousLinearMap.fst ℝ (ℝ × ℝ)
        ((ℝ × ℝ) →L[ℝ] ℝ)).hasFDerivAt.comp_hasDerivWithinAt s hs_ham).derivWithin (hI s hs)
    have hpeq : ∀ s ∈ I, pbar s = gbar (q s) (v s) := fun s hs ↦ by
      rw [hveq s hs]
      exact ((isInvertible_projectedBilinField hg (γbar s).2).self_apply_inverse (pbar s)).symm
    have hq_d : HasDerivWithinAt q (v t) I t :=
      (hq2.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    have hv_d : HasDerivWithinAt v (derivWithin v I t) I t :=
      ((hq2.derivWithin hI (by norm_num)).differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hp_d1 :=
      ((hg_diff.hasFDerivAt.comp_hasDerivWithinAt t hq_d).clm_apply hv_d).congr hpeq (hpeq t ht)
    have hp_d2 : HasDerivWithinAt pbar
        (fderiv ℝ (fun y ↦ TauCeti.kineticLagrangian gbar (y, v t)) (q t)) I t := by
      have ht_ham := hham t ht
      rw [hamiltonianVectorField_planarKineticHamiltonian hg hqt, ← hveq t ht] at ht_ham
      exact (ContinuousLinearMap.snd ℝ (ℝ × ℝ)
        ((ℝ × ℝ) →L[ℝ] ℝ)).hasFDerivAt.comp_hasDerivWithinAt t ht_ham
    have hp_eq := (hp_d1.derivWithin (hI t ht)).symm.trans (hp_d2.derivWithin (hI t ht))
    refine sub_eq_zero.mp (hnd.1 _ fun w ↦ ?_)
    have hw := congrArg (fun φ : (ℝ × ℝ) →L[ℝ] ℝ ↦ φ w) hp_eq
    have hfst_apply := TauCeti.fderiv_kineticLagrangian_fst hg_diff (v t) w
    have hcomp_eq : (gbar ∘ q) t = gbar (q t) := rfl
    rw [add_apply, hfst_apply, hcomp_eq] at hw
    have hap : (projectedBilinField g (γbar t).1)
        (TauCeti.Manifold.christoffelSecondKind (projectedBilinField g) (γbar t).1
          (derivWithin (fun s ↦ (γbar s : ℝ × ℝ)) I t)
          (derivWithin (fun s ↦ (γbar s : ℝ × ℝ)) I t)) w =
        TauCeti.Manifold.christoffelFirstKind (projectedBilinField g) (γbar t).1
          (derivWithin (fun s ↦ (γbar s : ℝ × ℝ)) I t)
          (derivWithin (fun s ↦ (γbar s : ℝ × ℝ)) I t) w :=
      TauCeti.Manifold.apply_christoffelSecondKind hnd _ _ w
    rw [TauCeti.Manifold.christoffelFirstKind_apply] at hap
    rw [map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply,
      ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      ContinuousLinearMap.toBilinForm_apply, map_zero, zero_apply, sub_zero, hap]
    dsimp only [gbar, q, v] at hw ⊢
    linarith

/-! ### Section 2: Normal-Extremal Projection Criterion -/

/-- Planar projection of `η : ℝ → ℝ³` into `Ω : Opens (ℝ × ℝ)` with fallback `q₀ : Ω`. -/
def projToOpens (Ω : Opens (ℝ × ℝ)) (q₀ : Ω) (η : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : Ω := by
  classical
  exact if h : baseProj (η t) ∈ Ω then ⟨baseProj (η t), h⟩ else q₀

theorem projToOpens_def (Ω : Opens (ℝ × ℝ)) (q₀ : Ω) (η : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    projToOpens Ω q₀ η t = @dite Ω (baseProj (η t) ∈ Ω) (Classical.propDecidable _)
      (fun h ↦ ⟨baseProj (η t), h⟩) (fun _ ↦ q₀) := by rfl

@[simp, grind =] theorem coe_projToOpens_of_mem {Ω : Opens (ℝ × ℝ)} (q₀ : Ω)
    {η : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (h : η t ∈ cylinderOpens Ω) :
    (projToOpens Ω q₀ η t : ℝ × ℝ) = baseProj (η t) := by
  have hb : baseProj (η t) ∈ Ω := by simpa only [baseProj_apply] using mem_cylinderOpens_iff.mp h
  rw [projToOpens_def, dite_eq_left hb]

theorem coe_projToOpens_of_notMem {Ω : Opens (ℝ × ℝ)} (q₀ : Ω) {η : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (h : η t ∉ cylinderOpens Ω) : (projToOpens Ω q₀ η t : ℝ × ℝ) = (q₀ : ℝ × ℝ) := by
  have hb : baseProj (η t) ∉ Ω := fun hb ↦
    h (mem_cylinderOpens_iff.mpr (by simpa only [baseProj_apply] using hb))
  rw [projToOpens_def, dite_eq_right hb]

private def baseProjCLM : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

private def planeInlCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ))

private def covectorRestrCLM : ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ).flip planeInlCLM

private def covectorPullCLM : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ) ℝ).flip baseProjCLM

private lemma baseProjCLM_apply (x : ℝ × ℝ × ℝ) : baseProjCLM x = baseProj x := by
  rw [baseProj_apply]; rfl

private lemma baseProjCLM_planeInlCLM (u : ℝ × ℝ) : baseProjCLM (planeInlCLM u) = u := by
  ext <;> rfl

private lemma covectorRestr_covectorPull (pbar : (ℝ × ℝ) →L[ℝ] ℝ) :
    covectorRestrCLM (covectorPullCLM pbar) = pbar :=
  ContinuousLinearMap.ext fun _ ↦ rfl

private def liftedPlanarHamiltonian (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
    (w : (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)) : ℝ :=
  planarKineticHamiltonian g (baseProjCLM w.1, covectorRestrCLM w.2)

private lemma hamiltonianVectorField_liftedPlanarHamiltonian {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    {w : (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)} (hw : w.1 ∈ cylinderOpens Ω) :
    let u := (TauCeti.strongDualCotangentSymplecticForm (V := ℝ × ℝ)).hamiltonianVectorField
      (planarKineticHamiltonian g) (baseProjCLM w.1, covectorRestrCLM w.2)
    (TauCeti.strongDualCotangentSymplecticForm (V := ℝ × ℝ × ℝ)).hamiltonianVectorField
      (liftedPlanarHamiltonian g) w = (planeInlCLM u.1, covectorPullCLM u.2) := by
  intro u
  have hq : baseProjCLM w.1 ∈ Ω := mem_cylinderOpens_iff.mp hw
  let projPair : (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ]
      (ℝ × ℝ) × ((ℝ × ℝ) →L[ℝ] ℝ) :=
    (baseProjCLM.comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (covectorRestrCLM.comp (ContinuousLinearMap.snd ℝ _ _))
  have hHbar_diff : DifferentiableAt ℝ (planarKineticHamiltonian g) (projPair w) :=
    (contDiffAt_planarKineticHamiltonian hg hq).differentiableAt (by simp)
  have hfd : HasFDerivAt (liftedPlanarHamiltonian g)
      ((fderiv ℝ (planarKineticHamiltonian g) (projPair w)).comp projPair) w :=
    hHbar_diff.hasFDerivAt.comp w projPair.hasFDerivAt
  rw [eq_comm, TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff, hfd.fderiv]
  intro δ
  rw [comp_apply]
  have happ :=
    (TauCeti.strongDualCotangentSymplecticForm (V := ℝ × ℝ)).apply_hamiltonianVectorField
      (planarKineticHamiltonian g) (projPair w) (projPair δ)
  change TauCeti.strongDualCotangentSymplecticForm u (projPair δ) = _ at happ
  rw [← happ, TauCeti.strongDualCotangentSymplecticForm_apply,
    TauCeti.strongDualCotangentSymplecticForm_apply]
  rfl

private lemma fderiv_coordHamiltonian_eq_liftedPlanarHamiltonian {Ω : Opens (ℝ × ℝ)}
    {ψ : (ℝ × ℝ × ℝ) → ℝ} {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)) (hg : IsSmoothHorizMetricOn Ω g)
    (hg_inv : IsMetricVerticalInvariantOn Ω g)
    {w₀ : (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)} (hw₀ : w₀.1 ∈ cylinderOpens Ω)
    (hψ0 : ψ w₀.1 = 0) (hdψ0 : fderiv ℝ ψ w₀.1 = 0) :
    fderiv ℝ (coordHamiltonian (cylinderOpens Ω) (normalKineticHamiltonian Ω ψ g)) w₀ =
      fderiv ℝ (liftedPlanarHamiltonian g) w₀ := by
  let e₂ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let p₃ : (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 0, 1) : ℝ × ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ × ℝ) →L[ℝ] ℝ))
  let p₁₂ : (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
    covectorRestrCLM.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ × ℝ) →L[ℝ] ℝ))
  let A : (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) → ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] (ℝ × ℝ) :=
    fun w ↦ (projectedBilinField g (baseProjCLM w.1)).inverse
  let R : (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) → ℝ := fun w ↦
    (1 / 2 : ℝ) * (p₃ w * p₁₂ w (A w e₂) + p₃ w * e₂ (A w (p₁₂ w)) +
      ψ w.1 * (p₃ w ^ 2 * e₂ (A w e₂)))
  have hev : coordHamiltonian (cylinderOpens Ω) (normalKineticHamiltonian Ω ψ g) =ᶠ[𝓝 w₀]
      fun w ↦ liftedPlanarHamiltonian g w + ψ w.1 * R w := by
    have hopen : IsOpen ((cylinderOpens Ω : Set (ℝ × ℝ × ℝ)) ×ˢ
        (univ : Set ((ℝ × ℝ × ℝ) →L[ℝ] ℝ))) := (cylinderOpens Ω).isOpen.prod isOpen_univ
    filter_upwards [hopen.mem_nhds ⟨hw₀, trivial⟩] with w hw
    have hxw : w.1 ∈ cylinderOpens Ω := hw.1
    have hqw : baseProj w.1 ∈ Ω := by
      rw [baseProj_apply]; exact mem_cylinderOpens_iff.mp hxw
    rw [coordHamiltonian_apply_of_mem _ _ hxw, normalKineticHamiltonian_apply,
      proj_cotangentOfCoord]
    have hg_eq : g w.1 = projectedBilinField g (baseProjCLM w.1) := by
      have h1 := hg_inv.apply_vertical_eq hg hqw w.1.2.2
      rw [baseProj_apply] at h1
      simpa only [projectedBilinField_apply, baseProjCLM_apply, baseProj_apply] using h1
    have hcov_eq : horizCovector Ω ψ (cotangentOfCoord (cylinderOpens Ω) w.1 hxw w.2) =
        p₁₂ w + (ψ w.1 * p₃ w) • e₂ := by
      refine ContinuousLinearMap.ext fun u ↦ ?_
      have hc : (cotangentCoord (cylinderOpens Ω)
          (cotangentOfCoord (cylinderOpens Ω) w.1 hxw w.2)).2 = w.2 :=
        congrArg Prod.snd (cotangentCoord_cotangentOfCoord (cylinderOpens Ω) w.1 hxw w.2)
      rw [horizCovector_apply, ← cotangentCoord_snd_apply, hc, proj_cotangentOfCoord,
        horizEmbedCLM_apply]
      have hu : ((u.1, u.2, ψ w.1 * u.2) : ℝ × ℝ × ℝ) =
          planeInlCLM u + (ψ w.1 * u.2) • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
        ext <;> simp [planeInlCLM]
      rw [hu, map_add, map_smul, smul_eq_mul]
      simp only [add_apply, smul_apply, smul_eq_mul, p₁₂, p₃, e₂, covectorRestrCLM, comp_apply,
        flip_apply, compL_apply, coe_snd', apply_apply]
      ring
    rw [hg_eq, hcov_eq]
    dsimp only [liftedPlanarHamiltonian, A, R]
    rw [planarKineticHamiltonian_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, p₁₂, comp_apply, coe_snd']
    ring
  have hψ_at : DifferentiableAt ℝ ψ w₀.1 :=
    ((hψ w₀.1 hw₀).contDiffAt ((cylinderOpens Ω).isOpen.mem_nhds hw₀)).differentiableAt (by simp)
  have hψ_comp : HasFDerivAt (fun w : (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) ↦ ψ w.1)
      (0 : ((ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)) →L[ℝ] ℝ) w₀ := by
    have h1 := hψ_at.hasFDerivAt.comp w₀ hasFDerivAt_fst
    rwa [hdψ0, zero_comp] at h1
  have hA_diff : DifferentiableAt ℝ A w₀ := by
    have hq₀ : baseProjCLM w₀.1 ∈ Ω := mem_cylinderOpens_iff.mp hw₀
    have h1 : ContDiffAt ℝ ∞
        (fun w : (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) ↦ projectedBilinField g (baseProjCLM w.1))
        w₀ := (contDiffAt_projectedBilinField hg hq₀).comp w₀
          (baseProjCLM.contDiff.contDiffAt.comp w₀ contDiffAt_fst)
    exact (ContDiffAt.comp (g := ContinuousLinearMap.inverse) w₀
      (isInvertible_projectedBilinField hg hq₀).contDiffAt_map_inverse h1).differentiableAt
      (by simp)
  have hR_diff : DifferentiableAt ℝ R w₀ := by
    have hp3 : DifferentiableAt ℝ p₃ w₀ := p₃.differentiableAt
    have hp12 : DifferentiableAt ℝ p₁₂ w₀ := p₁₂.differentiableAt
    have hAe2 : DifferentiableAt ℝ (fun w ↦ A w e₂) w₀ :=
      hA_diff.clm_apply (differentiableAt_const _)
    have hAp12 : DifferentiableAt ℝ (fun w ↦ A w (p₁₂ w)) w₀ := hA_diff.clm_apply hp12
    have ht1 := hp3.mul (hp12.clm_apply hAe2)
    have ht2 := hp3.mul (e₂.differentiableAt.comp w₀ hAp12)
    have hsq : DifferentiableAt ℝ (fun w ↦ p₃ w ^ 2) w₀ := by
      have hp3_sq : DifferentiableAt ℝ (fun w ↦ p₃ w * p₃ w) w₀ := hp3.mul hp3
      simpa only [sq] using hp3_sq
    have ht3 : DifferentiableAt ℝ (fun w ↦ ψ w.1 * (p₃ w ^ 2 * e₂ (A w e₂))) w₀ :=
      hψ_comp.differentiableAt.mul (hsq.mul (e₂.differentiableAt.comp w₀ hAe2))
    exact (differentiableAt_const (1 / 2 : ℝ)).mul ((ht1.add ht2).add ht3)
  have hmul_fd : HasFDerivAt (fun w ↦ ψ w.1 * R w)
      (0 : ((ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)) →L[ℝ] ℝ) w₀ := by
    simpa only [hψ0, zero_smul, smul_zero, add_zero] using hψ_comp.fun_mul hR_diff.hasFDerivAt
  have hHtilde_diff : DifferentiableAt ℝ (liftedPlanarHamiltonian g) w₀ := by
    let projPair : (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ]
        (ℝ × ℝ) × ((ℝ × ℝ) →L[ℝ] ℝ) :=
      (baseProjCLM.comp (ContinuousLinearMap.fst ℝ _ _)).prod
        (covectorRestrCLM.comp (ContinuousLinearMap.snd ℝ _ _))
    exact ((contDiffAt_planarKineticHamiltonian hg
      (mem_cylinderOpens_iff.mp hw₀)).differentiableAt (by simp)).comp w₀ projPair.differentiableAt
  rw [hev.fderiv_eq]
  have hsum : HasFDerivAt (fun w ↦ liftedPlanarHamiltonian g w + ψ w.1 * R w)
      (fderiv ℝ (liftedPlanarHamiltonian g) w₀) w₀ := by
    simpa only [add_zero] using hHtilde_diff.hasFDerivAt.fun_add hmul_fd
  exact hsum.fderiv

private lemma ac_comp_nonexpansive {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : ℝ → X} {lipMap : X → Y} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hlip : ∀ x y, dist (lipMap x) (lipMap y) ≤ dist x y) :
    AbsolutelyContinuousOnInterval (fun t ↦ lipMap (f t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  exact ⟨δ, hδ, fun E hE hlen ↦ (Finset.sum_le_sum fun i _ ↦ hlip _ _).trans_lt (h E hE hlen)⟩

private lemma snd_snd_eq_of_isHorizontalOnInterval {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {η : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hη : IsHorizontalOnInterval Ω ψ η I)
    (hψ0 : ∀ t ∈ I, ψ (η t) = 0) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    (η s₁).2.2 = (η s₂).2.2 := by
  suffices hle_case : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → (η a).2.2 = (η b).2.2 by
    rcases le_total s₁ s₂ with h | h
    · exact hle_case s₁ hs₁ s₂ hs₂ h
    · exact (hle_case s₂ hs₂ s₁ hs₁ h).symm
  intro a ha b hb hab
  obtain ⟨-, hord, -, hsub⟩ := isHorizontalOnInterval_iff.mp hη
  obtain ⟨-, -, hac, hae⟩ := isHorizontalACCurveOn_iff.mp (hsub a ha b hb hab)
  let η₁ : ℝ → ℝ := fun t ↦ (η t).1
  let η₂ : ℝ → ℝ := fun t ↦ (η t).2.1
  let η₃ : ℝ → ℝ := fun t ↦ (η t).2.2
  have hac1 := ac_comp_nonexpansive (lipMap := Prod.fst) hac fun _ _ ↦ by
    simp only [Prod.dist_eq]; exact le_max_left _ _
  have hac2 := ac_comp_nonexpansive (lipMap := fun x : ℝ × ℝ × ℝ ↦ x.2.1) hac fun _ _ ↦ by
    simp only [Prod.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hac3 := ac_comp_nonexpansive (lipMap := fun x : ℝ × ℝ × ℝ ↦ x.2.2) hac fun _ _ ↦ by
    simp only [Prod.dist_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hae' := (ae_restrict_iff' measurableSet_Icc).mp hae
  have hzero : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt η₃ 0 t := by
    filter_upwards [hac1.ae_differentiableAt, hac2.ae_differentiableAt,
      hac3.ae_differentiableAt, hae'] with t hd1 hd2 hd3 hdist ht
    have ht_icc : t ∈ Icc a b := by rwa [uIcc_of_le hab] at ht
    have hd_all : HasDerivAt η (deriv η₁ t, deriv η₂ t, deriv η₃ t) t :=
      (hd1 ht).hasDerivAt.prodMk ((hd2 ht).hasDerivAt.prodMk (hd3 ht).hasDerivAt)
    have hmem := (mem_frameDistribution_horizFrame_iff ψ (η t) (deriv η t)).mp (hdist ht_icc)
    rw [hd_all.deriv, hψ0 t (hord.out ha hb ht_icc), mul_zero] at hmem
    exact hmem ▸ (hd3 ht).hasDerivAt
  obtain ⟨C, hC⟩ := hac3.const_of_ae_hasDerivAt_zero hzero
  exact (hC a left_mem_uIcc).trans (hC b right_mem_uIcc).symm

/-- Normal-extremal projection criterion for horizontal curves: if `η : ℝ → ℝ³` is horizontal on
`I` (`UniqueDiffOn ℝ I`) and satisfies `ψ(η(t)) = 0` and `fderiv ℝ ψ (η(t)) = 0` for all `t ∈ I`,
then `η` is normal on `I` if and only if its planar projection `γbar` into `Ω` is a Riemannian
geodesic for `projectedRiemannianMetric hg` on `I`. -/
theorem isNormalCurveOn_iff_isProjectedRiemannianGeodesicOn_of_horizontal {Ω : Opens (ℝ × ℝ)}
    {ψ : (ℝ × ℝ × ℝ) → ℝ} {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)) (hg : IsSmoothHorizMetricOn Ω g)
    (hg_inv : IsMetricVerticalInvariantOn Ω g) {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {η : ℝ → ℝ × ℝ × ℝ} (hη : IsHorizontalOnInterval Ω ψ η I)
    (hψ0 : ∀ t ∈ I, ψ (η t) = 0 ∧ fderiv ℝ ψ (η t) = 0)
    {γbar : ℝ → Ω} (hγbar : ∀ t ∈ I, (γbar t : ℝ × ℝ) = baseProj (η t)) :
    IsNormalCurveOn Ω ψ g η I ↔ IsProjectedRiemannianGeodesicOn hg γbar I := by
  rw [isNormalCurveOn_iff, and_iff_right hη, isProjectedRiemannianGeodesicOn_iff_hamiltonian hg hI]
  obtain ⟨⟨t₀, ht₀⟩, -, hmem, -⟩ := isHorizontalOnInterval_iff.mp hη
  let projPair : (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ]
      (ℝ × ℝ) × ((ℝ × ℝ) →L[ℝ] ℝ) :=
    (baseProjCLM.comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (covectorRestrCLM.comp (ContinuousLinearMap.snd ℝ _ _))
  constructor
  · rintro ⟨lam, hlift, hsol⟩
    rw [isCotangentLiftOn_iff] at hlift
    have hfd_eq : ∀ t ∈ I,
        fderiv ℝ (coordHamiltonian (cylinderOpens Ω) (normalKineticHamiltonian Ω ψ g))
          (cotangentCoord (cylinderOpens Ω) (lam t)) =
        fderiv ℝ (liftedPlanarHamiltonian g) (cotangentCoord (cylinderOpens Ω) (lam t)) :=
      fun t ht ↦ by
        have hfst : (cotangentCoord (cylinderOpens Ω) (lam t)).1 = η t :=
          (cotangentCoord_fst _ _).trans (hlift t ht)
        exact fderiv_coordHamiltonian_eq_liftedPlanarHamiltonian hψ hg hg_inv
          (hfst ▸ hmem t ht) (hfst ▸ (hψ0 t ht).1) (hfst ▸ (hψ0 t ht).2)
    have hham := (solvesHamiltonEquationsOn_iff_of_fderiv_eq (cylinderOpens Ω) hfd_eq).mp hsol
    refine ⟨fun s ↦ covectorRestrCLM (cotangentCoord (cylinderOpens Ω) (lam s)).2, fun t ht ↦ ?_⟩
    have ht_ham := hham t ht
    have hfst_t : (cotangentCoord (cylinderOpens Ω) (lam t)).1 = η t :=
      (cotangentCoord_fst _ _).trans (hlift t ht)
    rw [hamiltonianVectorField_liftedPlanarHamiltonian hg (hfst_t ▸ hmem t ht)] at ht_ham
    have hproj_d := projPair.hasFDerivAt.comp_hasDerivWithinAt t ht_ham
    let u_vec := (TauCeti.strongDualCotangentSymplecticForm (V := ℝ × ℝ)).hamiltonianVectorField
      (planarKineticHamiltonian g)
      (baseProjCLM (cotangentCoord (cylinderOpens Ω) (lam t)).1,
        covectorRestrCLM (cotangentCoord (cylinderOpens Ω) (lam t)).2)
    have hproj_vec : projPair (planeInlCLM u_vec.1, covectorPullCLM u_vec.2) = u_vec := by
      ext <;> simp [projPair, baseProjCLM_planeInlCLM, covectorRestr_covectorPull]
    change HasDerivWithinAt (projPair ∘ fun r ↦ cotangentCoord (cylinderOpens Ω) (lam r))
      (projPair (planeInlCLM u_vec.1, covectorPullCLM u_vec.2)) I t at hproj_d
    rw [hproj_vec] at hproj_d
    dsimp only [u_vec] at hproj_d
    rw [hfst_t, baseProjCLM_apply, ← hγbar t ht] at hproj_d
    have hpt_eq : ∀ s ∈ I, (projPair ∘ fun r ↦ cotangentCoord (cylinderOpens Ω) (lam r)) s =
        ((γbar s : ℝ × ℝ), covectorRestrCLM (cotangentCoord (cylinderOpens Ω) (lam s)).2) :=
      fun s hs ↦ by
        dsimp only [Function.comp_def, projPair]
        simp only [ContinuousLinearMap.prod_apply, comp_apply, coe_fst', coe_snd',
          cotangentCoord_fst, hlift s hs, baseProjCLM_apply, hγbar s hs]
    exact hproj_d.congr (fun s hs ↦ (hpt_eq s hs).symm) (hpt_eq t ht).symm
  · rintro ⟨pbar, hham⟩
    let lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) := fun s ↦ by
      classical
      exact if hs : η s ∈ cylinderOpens Ω then
        cotangentOfCoord (cylinderOpens Ω) (η s) hs (covectorPullCLM (pbar s))
      else cotangentOfCoord (cylinderOpens Ω) (η t₀) (hmem t₀ ht₀) 0
    have hlam_on : ∀ s ∈ I,
        cotangentCoord (cylinderOpens Ω) (lam s) = (η s, covectorPullCLM (pbar s)) := fun s hs ↦ by
      have hdef : lam s =
          cotangentOfCoord (cylinderOpens Ω) (η s) (hmem s hs) (covectorPullCLM (pbar s)) := by
        dsimp only [lam]; exact dite_eq_left (hmem s hs)
      rw [hdef, cotangentCoord_cotangentOfCoord]
    refine ⟨lam, isCotangentLiftOn_iff.mpr fun s hs ↦
      (cotangentCoord_fst _ _).symm.trans (congrArg Prod.fst (hlam_on s hs)), ?_⟩
    have hfd_eq : ∀ t ∈ I,
        fderiv ℝ (coordHamiltonian (cylinderOpens Ω) (normalKineticHamiltonian Ω ψ g))
          (cotangentCoord (cylinderOpens Ω) (lam t)) =
        fderiv ℝ (liftedPlanarHamiltonian g) (cotangentCoord (cylinderOpens Ω) (lam t)) :=
      fun t ht ↦ by
        rw [hlam_on t ht]
        exact fderiv_coordHamiltonian_eq_liftedPlanarHamiltonian hψ hg hg_inv
          (hmem t ht) (hψ0 t ht).1 (hψ0 t ht).2
    rw [solvesHamiltonEquationsOn_iff_of_fderiv_eq (cylinderOpens Ω) hfd_eq]
    intro t ht
    have hconst_z : ∀ s ∈ I, η s = planeInlCLM (γbar s).1 + (0, 0, (η t₀).2.2) := fun s hs ↦ by
      have hz := snd_snd_eq_of_isHorizontalOnInterval hη (fun r hr ↦ (hψ0 r hr).1) hs ht₀
      have hxy := hγbar s hs
      rw [baseProj_apply] at hxy
      have hx1 : (γbar s).1.1 = (η s).1 := congrArg Prod.fst hxy
      have hx2 : (γbar s).1.2 = (η s).2.1 := congrArg Prod.snd hxy
      ext <;> simp [planeInlCLM, hx1, hx2, hz]
    let liftPair : (ℝ × ℝ) × ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ]
        (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) :=
      (planeInlCLM.comp (ContinuousLinearMap.fst ℝ _ _)).prod
        (covectorPullCLM.comp (ContinuousLinearMap.snd ℝ _ _))
    let c₀ : (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) :=
      (((0, 0, (η t₀).2.2) : ℝ × ℝ × ℝ), (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ))
    have hd_ι : HasDerivWithinAt
        (fun s ↦ liftPair ((γbar s : ℝ × ℝ), pbar s) + c₀)
        (liftPair ((TauCeti.strongDualCotangentSymplecticForm (V := ℝ × ℝ)).hamiltonianVectorField
          (planarKineticHamiltonian g) ((γbar t : ℝ × ℝ), pbar t))) I t := by
      have h1 : HasDerivWithinAt
          (liftPair ∘ fun s ↦ ((γbar s : ℝ × ℝ), pbar s))
          (liftPair ((TauCeti.strongDualCotangentSymplecticForm (V := ℝ × ℝ)).hamiltonianVectorField
            (planarKineticHamiltonian g) ((γbar t : ℝ × ℝ), pbar t))) I t :=
        liftPair.hasFDerivAt.comp_hasDerivWithinAt t (hham t ht)
      simpa only [Function.comp_def, add_zero] using h1.fun_add (hasDerivWithinAt_const t I c₀)
    rw [hlam_on t ht, hamiltonianVectorField_liftedPlanarHamiltonian hg (hmem t ht)]
    simp only [baseProjCLM_apply, ← hγbar t ht, covectorRestr_covectorPull]
    have hpt_eq : ∀ s ∈ I, cotangentCoord (cylinderOpens Ω) (lam s) =
        liftPair ((γbar s : ℝ × ℝ), pbar s) + c₀ := fun s hs ↦ by
      rw [hlam_on s hs, hconst_z s hs]; ext <;> simp [liftPair, c₀]
    exact hd_ι.congr hpt_eq (hpt_eq t ht)

/-- Normal-extremal projection criterion: if an abnormal curve `η : ℝ → ℝ³` on `I`
(`UniqueDiffOn ℝ I`) satisfies `ψ(η(t)) = 0` and `fderiv ℝ ψ (η(t)) = 0` for all `t ∈ I`, then `η`
is normal on `I` if and only if its planar projection `γbar` into `Ω` is a Riemannian geodesic for
`projectedRiemannianMetric hg` on `I`. -/
theorem isNormalCurveOn_iff_isProjectedRiemannianGeodesicOn {Ω : Opens (ℝ × ℝ)}
    {ψ : (ℝ × ℝ × ℝ) → ℝ} {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    {ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1}
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)) (hg : IsSmoothHorizMetricOn Ω g)
    (hg_inv : IsMetricVerticalInvariantOn Ω g) {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {η : ℝ → ℝ × ℝ × ℝ} (habn : IsAbnormalCurveOn ψ ζ η I)
    (hψ0 : ∀ t ∈ I, ψ (η t) = 0 ∧ fderiv ℝ ψ (η t) = 0)
    {γbar : ℝ → Ω} (hγbar : ∀ t ∈ I, (γbar t : ℝ × ℝ) = baseProj (η t)) :
    IsNormalCurveOn Ω ψ g η I ↔ IsProjectedRiemannianGeodesicOn hg γbar I :=
  isNormalCurveOn_iff_isProjectedRiemannianGeodesicOn_of_horizontal hψ hg hg_inv hI
    (isAbnormalCurveOn_iff.mp habn).1 hψ0 hγbar

/-- `projToOpens` specialization of `isNormalCurveOn_iff_isProjectedRiemannianGeodesicOn`. -/
theorem isNormalCurveOn_iff_isProjectedRiemannianGeodesicOn_projToOpens {Ω : Opens (ℝ × ℝ)}
    {ψ : (ℝ × ℝ × ℝ) → ℝ} {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    {ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1}
    (q₀ : Ω) (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)) (hg : IsSmoothHorizMetricOn Ω g)
    (hg_inv : IsMetricVerticalInvariantOn Ω g) {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {η : ℝ → ℝ × ℝ × ℝ} (habn : IsAbnormalCurveOn ψ ζ η I)
    (hψ0 : ∀ t ∈ I, ψ (η t) = 0 ∧ fderiv ℝ ψ (η t) = 0) :
    IsNormalCurveOn Ω ψ g η I ↔ IsProjectedRiemannianGeodesicOn hg (projToOpens Ω q₀ η) I := by
  have hmem := (isHorizontalOnInterval_iff.mp (isAbnormalCurveOn_iff.mp habn).1).2.2.1
  exact isNormalCurveOn_iff_isProjectedRiemannianGeodesicOn hψ hg hg_inv hI habn hψ0
    fun t ht ↦ coe_projToOpens_of_mem q₀ (hmem t ht)

end Papers.arxiv_2505_11284

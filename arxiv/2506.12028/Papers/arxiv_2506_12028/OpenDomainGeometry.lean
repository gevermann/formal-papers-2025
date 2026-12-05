module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Maria Kuntz, Heinrich von Campe,
   Björn Malte Schäfer, "Rényi-Induced Information Geometry and Hartigan's Prior Family",
   arXiv:2506.12028v1, https://arxiv.org/abs/2506.12028v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.AffineDifferentialGeometry.ConjugateConnection
public import PaperLib.Geometry.AffineDifferentialGeometry.StatisticalConnection
public import PaperLib.Geometry.Riemannian.MatrixMetric
public import Papers.arxiv_2506_12028.CoordinateCalculus
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Open-Domain Matrix Riemannian Metrics, Christoffel Connections, and Levi-Civita Bridges

This module formalizes coordinate tangent frames and coframes, smooth matrix-valued Riemannian
metrics `openMatrixRiemannianMetric`, Christoffel-symbol affine connections
`openChristoffelConnection`, raising and lowering of Christoffel indices (`raiseChristoffel`),
coordinate Levi-Civita Christoffel symbols (`leviCivitaChristoffel1`, `leviCivitaChristoffel2`)
and their contracted trace identity `sum_leviCivitaChristoffel2_self`, torsion-freeness and
conjugate-connection equivalences, and agreement with `CovariantDerivative.leviCivitaConnection`
on open parameter domains `Θ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))` under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2506_12028.openTangentEquiv`,
  `Papers.arxiv_2506_12028.openCoordVecField`,
  `Papers.arxiv_2506_12028.openCoordCoframe`,
  `Papers.arxiv_2506_12028.extendOpenVecField`,
  `Papers.arxiv_2506_12028.contMDiff_openCoordVecField`: coordinate frames, dual coframes,
  and smoothness of coordinate vector fields on open parameter domains `Θ`.
- `Papers.arxiv_2506_12028.openMatrixRiemannianMetric`,
  `Papers.arxiv_2506_12028.raiseChristoffel`,
  `Papers.arxiv_2506_12028.leviCivitaChristoffel1`,
  `Papers.arxiv_2506_12028.leviCivitaChristoffel2`,
  `Papers.arxiv_2506_12028.sum_leviCivitaChristoffel2_self`: open-domain matrix Riemannian
  metric, index raising, Levi-Civita Christoffel symbols of the first and second kinds, and the
  contracted Levi-Civita trace identity `∑ k, Γ^{LC,k}_{ik} = ∂_i (log √(det g))`.
- `Papers.arxiv_2506_12028.openChristoffelConnection`,
  `Papers.arxiv_2506_12028.isTorsionFree_openChristoffelConnection_iff`,
  `Papers.arxiv_2506_12028.areConjugateConnections_openChristoffelConnection_iff`,
  `Papers.arxiv_2506_12028.isLeviCivitaConnection_openChristoffelConnection`,
  `Papers.arxiv_2506_12028.openChristoffelConnection_eq_leviCivitaConnection`: coordinate
  Christoffel connections, torsion-freeness, dual metric compatibility (`∂_i g_{jk} = Γ_{ij,k} +
  Γ*_{ik,j}`), and Levi-Civita uniqueness bridge.

## Source correspondence

- `renyi_volume_forms.tex`:
  - Section 2.1:
    `openChristoffelConnection`, `openChristoffelConnection_coordVec`,
    `neg_covariantDerivOneForm_coframe_eq_christoffel`, `openChristoffelConnection_midpoint_eq`.
  - Section 2.2:
    `raiseChristoffel`, `isTorsionFree_openChristoffelConnection_iff`,
    `areConjugateConnections_openChristoffelConnection_iff`,
    `isLeviCivitaConnection_openChristoffelConnection`.
  - Section 3.1:
    `leviCivitaChristoffel1`, `leviCivitaChristoffel2`, `sum_leviCivitaChristoffel2_self`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Set TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2506_12028

section OpenDomainGeometry

variable {n : ℕ}

/-- Canonical continuous linear equivalence identifying `TangentSpace (𝓡 n) x` on an open parameter
domain `Θ : Opens (EuclideanSpace ℝ (Fin n))` with `EuclideanSpace ℝ (Fin n)`. -/
def openTangentEquiv {Θ : Opens (EuclideanSpace ℝ (Fin n))} (x : Θ) :
    TangentSpace (𝓡 n) x ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) x).trans
    (NormedSpace.fromTangentSpace (x : EuclideanSpace ℝ (Fin n)))

/-- Coordinate basis vector field `e_i` on an open parameter domain `Θ`. -/
def openCoordVecField (Θ : Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    Π x : Θ, TangentSpace (𝓡 n) x :=
  fun x ↦ (openTangentEquiv x).symm (coordVec i)

/-- Definitional unfolding of `openCoordVecField`. -/
theorem openCoordVecField_def (Θ : Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n) (x : Θ) :
    openCoordVecField Θ i x = (openTangentEquiv x).symm (coordVec i) := by
  rw [openCoordVecField]

@[simp]
theorem openTangentEquiv_openCoordVecField (Θ : Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n)
    (x : Θ) :
    openTangentEquiv x (openCoordVecField Θ i x) = coordVec i := by
  rw [openCoordVecField_def, ContinuousLinearEquiv.apply_symm_apply]

/-- Dual coordinate `1`-form `e^k = dθ^k` at `x : Θ`. -/
def openCoordCoframe {Θ : Opens (EuclideanSpace ℝ (Fin n))} (x : Θ) (k : Fin n) :
    TangentSpace (𝓡 n) x →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) k).comp (openTangentEquiv x).toContinuousLinearMap

@[simp]
theorem openCoordCoframe_apply {Θ : Opens (EuclideanSpace ℝ (Fin n))} (x : Θ) (k : Fin n)
    (v : TangentSpace (𝓡 n) x) :
    openCoordCoframe x k v = (openTangentEquiv x v).ofLp k := by
  rw [openCoordCoframe]; rfl

theorem openCoordCoframe_openCoordVecField (Θ : Opens (EuclideanSpace ℝ (Fin n))) (k i : Fin n)
    (x : Θ) :
    openCoordCoframe x k (openCoordVecField Θ i x) = if k = i then 1 else 0 := by
  rw [openCoordCoframe_apply, openTangentEquiv_openCoordVecField, coordVec_ofLp]

/-- Extension of a vector field on `Θ` by `0` outside `Θ` as a map `E_n → E_n`. -/
def extendOpenVecField {Θ : Opens (EuclideanSpace ℝ (Fin n))}
    (Y : Π x : Θ, TangentSpace (𝓡 n) x) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if hz : z ∈ (Θ : Set (EuclideanSpace ℝ (Fin n))) then openTangentEquiv ⟨z, hz⟩ (Y ⟨z, hz⟩)
    else 0

theorem extendOpenVecField_eq_of_mem {Θ : Opens (EuclideanSpace ℝ (Fin n))}
    (Y : Π x : Θ, TangentSpace (𝓡 n) x) (x : Θ) :
    extendOpenVecField Y (x : EuclideanSpace ℝ (Fin n)) = openTangentEquiv x (Y x) := by
  simp only [extendOpenVecField]
  exact dite_eq_left x.2

theorem extendOpenVecField_comp_subtype {Θ : Opens (EuclideanSpace ℝ (Fin n))}
    (Y : Π x : Θ, TangentSpace (𝓡 n) x) :
    (extendOpenVecField Y ∘ (Subtype.val : Θ → EuclideanSpace ℝ (Fin n))) =
      fun y : Θ ↦ openTangentEquiv y (Y y) := by
  funext y
  exact extendOpenVecField_eq_of_mem Y y

private theorem trivializationAt_open_snd_eventuallyEq {Θ : Opens (EuclideanSpace ℝ (Fin n))}
    (x : Θ) (Y : Π y : Θ, TangentSpace (𝓡 n) y) :
    (fun y : Θ ↦ (trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : Θ → Type _) x ⟨y, Y y⟩).2) =ᶠ[𝓝 x]
      fun y : Θ ↦ openTangentEquiv y (Y y) := by
  filter_upwards [
    (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : Θ → Type _) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : Θ → Type _) x),
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := 𝓡 n) x] with y hy hsymm
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : Θ → Type _) x
  have h1 := hsymm (e ⟨y, Y y⟩).2
  have h2 : e.symmL ℝ y (e ⟨y, Y y⟩).2 = Y y := by
    rw [e.symmL_apply hy]
    exact e.symm_apply_apply_mk hy (Y y)
  rw [h2] at h1
  have h3 : (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : EuclideanSpace ℝ (Fin n) → Type _)
      (x : EuclideanSpace ℝ (Fin n))).symmL ℝ (y : EuclideanSpace ℝ (Fin n)) (e ⟨y, Y y⟩).2 =
      (NormedSpace.fromTangentSpace (y : EuclideanSpace ℝ (Fin n))).symm (e ⟨y, Y y⟩).2 := by
    rw [TangentBundle.symmL_model_space]; rfl
  rw [h3] at h1
  simpa [openTangentEquiv] using
    congrArg (NormedSpace.fromTangentSpace (y : EuclideanSpace ℝ (Fin n))) h1.symm

theorem mdifferentiableAt_open_section_iff {Θ : Opens (EuclideanSpace ℝ (Fin n))}
    {Y : Π y : Θ, TangentSpace (𝓡 n) y} {x : Θ} :
    MDiffAt (T% Y) x ↔
      DifferentiableAt ℝ (extendOpenVecField Y) (x : EuclideanSpace ℝ (Fin n)) := by
  rw [mdifferentiableAt_section]
  have hev := trivializationAt_open_snd_eventuallyEq x Y
  have hcongr : MDiffAt (fun y : Θ ↦ (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : Θ → Type _) x ⟨y, Y y⟩).2) x ↔
      MDiffAt (fun y : Θ ↦ openTangentEquiv y (Y y)) x :=
    ⟨fun h ↦ h.congr_of_eventuallyEq hev.symm, fun h ↦ h.congr_of_eventuallyEq hev⟩
  rw [hcongr, ← extendOpenVecField_comp_subtype Y,
    TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff, mdifferentiableAt_iff_differentiableAt]

theorem contMDiffOn_open_section_univ_iff {m : ℕ∞ω} {Θ : Opens (EuclideanSpace ℝ (Fin n))}
    {Y : Π y : Θ, TangentSpace (𝓡 n) y} :
    CMDiff[Set.univ] m (T% Y) ↔
      ContDiffOn ℝ m (extendOpenVecField Y) (Θ : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [contMDiffOn_univ]
  constructor
  · intro hY z hz
    let x : Θ := ⟨z, hz⟩
    have hx := hY x
    rw [contMDiffAt_section_iff] at hx
    have hev := trivializationAt_open_snd_eventuallyEq x Y
    have hx' : ContMDiffAt (𝓡 n) (𝓡 n) m (fun y : Θ ↦ openTangentEquiv y (Y y)) x :=
      hx.congr_of_eventuallyEq hev.symm
    rw [← extendOpenVecField_comp_subtype Y] at hx'
    have hsub : ContMDiffAt (𝓡 n) (𝓡 n) m (extendOpenVecField Y) (x : EuclideanSpace ℝ (Fin n)) :=
      contMDiffAt_subtype_iff.mp hx'
    exact (contMDiffAt_iff_contDiffAt.mp hsub).contDiffWithinAt
  · intro hY x
    rw [contMDiffAt_section_iff]
    have hdiffAt : ContDiffAt ℝ m (extendOpenVecField Y) (x : EuclideanSpace ℝ (Fin n)) :=
      (hY x x.2).contDiffAt (Θ.isOpen.mem_nhds x.2)
    have hsub : ContMDiffAt (𝓡 n) (𝓡 n) m (extendOpenVecField Y) (x : EuclideanSpace ℝ (Fin n)) :=
      contMDiffAt_iff_contDiffAt.mpr hdiffAt
    have hx' : ContMDiffAt (𝓡 n) (𝓡 n) m (fun y : Θ ↦ openTangentEquiv y (Y y)) x := by
      rw [← extendOpenVecField_comp_subtype Y]
      exact contMDiffAt_subtype_iff.mpr hsub
    exact hx'.congr_of_eventuallyEq (trivializationAt_open_snd_eventuallyEq x Y)

/-- Coordinate vector fields `openCoordVecField Θ i` are smooth (`C^∞`) on `Θ`. -/
theorem contMDiff_openCoordVecField (Θ : Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    CMDiff ∞ (T% (openCoordVecField Θ i)) := by
  rw [← contMDiffOn_univ, contMDiffOn_open_section_univ_iff]
  have heq : EqOn (extendOpenVecField (openCoordVecField Θ i))
      (fun _ ↦ coordVec i) (Θ : Set (EuclideanSpace ℝ (Fin n))) := fun z hz ↦ by
    change extendOpenVecField (openCoordVecField Θ i)
      ((⟨z, hz⟩ : Θ) : EuclideanSpace ℝ (Fin n)) = _
    rw [extendOpenVecField_eq_of_mem, openTangentEquiv_openCoordVecField]
  exact contDiffOn_const.congr heq

/-- Smooth (`C^m`) Riemannian metric on an open parameter domain `Θ ⊆ EuclideanSpace ℝ (Fin n)`
induced by a matrix-valued field `g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ` whose
entries are `C^m` on `Θ` and positive-definite at every `θ ∈ Θ`. -/
def openMatrixRiemannianMetric (Θ : Opens (EuclideanSpace ℝ (Fin n))) {m : ℕ∞ω}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hg_smooth : ∀ i j, ContDiffOn ℝ m (fun θ ↦ g θ i j) (Θ : Set (EuclideanSpace ℝ (Fin n))))
    (hg_pos : ∀ θ ∈ Θ, (g θ).PosDef) :
    ContMDiffRiemannianMetric (𝓡 n) m (EuclideanSpace ℝ (Fin n))
      (fun x : Θ ↦ TangentSpace (𝓡 n) x) where
  inner x :=
    TauCeti.Manifold.restrictOpenTangentSpaceBilinear
      (fun z ↦ (TauCeti.Manifold.matrixBilinearForm (g z)).bilinearComp
        (NormedSpace.fromTangentSpace z).toContinuousLinearMap
        (NormedSpace.fromTangentSpace z).toContinuousLinearMap) Θ x
  symm x v w := by
    rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
    exact TauCeti.Manifold.matrixBilinearForm_symm (hg_pos x x.2).isHermitian _ _
  pos x v hv := by
    rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
    have hv' : openTangentEquiv x v ≠ 0 := (openTangentEquiv x).map_ne_zero_iff.mpr hv
    have hpos := ((TauCeti.Manifold.matrix_posDef_iff_isSymm_and_sum_pos (g x)).1
      (hg_pos x x.2)).2 (openTangentEquiv x v) hv'
    simpa only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
      TauCeti.Manifold.matrixBilinearForm_apply, openTangentEquiv,
      ContinuousLinearEquiv.trans_apply] using hpos
  isVonNBounded x := by
    have hE : Bornology.IsVonNBounded ℝ
        {u : EuclideanSpace ℝ (Fin n) | TauCeti.Manifold.matrixBilinearForm (g x) u u < 1} :=
      (TauCeti.Manifold.matrixBilinearForm (g x)).isVonNBounded_setOf_lt_one_of_pos fun u hu ↦ by
        simpa only [TauCeti.Manifold.matrixBilinearForm_apply] using
          ((TauCeti.Manifold.matrix_posDef_iff_isSymm_and_sum_pos (g x)).1 (hg_pos x x.2)).2 u hu
    refine (hE.image (openTangentEquiv x).symm.toContinuousLinearMap).subset ?_
    intro v hv
    refine ⟨openTangentEquiv x v, ?_, (openTangentEquiv x).symm_apply_apply v⟩
    change TauCeti.Manifold.matrixBilinearForm (g x) (openTangentEquiv x v)
      (openTangentEquiv x v) < 1
    simpa only [Set.mem_ofPred_eq, TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
      ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe, openTangentEquiv,
      ContinuousLinearEquiv.trans_apply] using hv
  contMDiff x := by
    apply TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear
    rw [contMDiffAt_section_iff]
    have hform : ContDiffAt ℝ m (fun z ↦ TauCeti.Manifold.matrixBilinearForm (g z)) x := by
      rw [funext TauCeti.Manifold.matrixBilinearForm_def]
      exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
        ((hg_smooth i j x x.2).contDiffAt (Θ.isOpen.mem_nhds x.2)).smul contDiffAt_const
    refine hform.contMDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    ext u w; dsimp only
    rw [Bundle.trivializationAt_bilinearForm_apply (x₀ := (x : EuclideanSpace ℝ (Fin n)))
      (x := y) (by simp)]
    have hcc (z : EuclideanSpace ℝ (Fin n)) :
        tangentCoordChange (𝓡 n) (x : EuclideanSpace ℝ (Fin n)) y y z = z :=
      tangentCoordChange_self (I := 𝓡 n) (x := y) (by simp)
    rw [hcc u, hcc w]; rfl

/-- Definitional unfolding of `openMatrixRiemannianMetric.inner`. -/
theorem openMatrixRiemannianMetric_def (Θ : Opens (EuclideanSpace ℝ (Fin n))) {m : ℕ∞ω}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hg_smooth : ∀ i j, ContDiffOn ℝ m (fun θ ↦ g θ i j) (Θ : Set (EuclideanSpace ℝ (Fin n))))
    (hg_pos : ∀ θ ∈ Θ, (g θ).PosDef) (x : Θ) :
    (openMatrixRiemannianMetric Θ g hg_smooth hg_pos).inner x =
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear
        (fun z ↦ (TauCeti.Manifold.matrixBilinearForm (g z)).bilinearComp
          (NormedSpace.fromTangentSpace z).toContinuousLinearMap
          (NormedSpace.fromTangentSpace z).toContinuousLinearMap) Θ x := by
  rw [openMatrixRiemannianMetric]

/-- Coordinate inner-product formula for `openMatrixRiemannianMetric`. -/
@[simp, grind =]
theorem openMatrixRiemannianMetric_inner (Θ : Opens (EuclideanSpace ℝ (Fin n))) {m : ℕ∞ω}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hg_smooth : ∀ i j, ContDiffOn ℝ m (fun θ ↦ g θ i j) (Θ : Set (EuclideanSpace ℝ (Fin n))))
    (hg_pos : ∀ θ ∈ Θ, (g θ).PosDef) (x : Θ) (v w : TangentSpace (𝓡 n) x) :
    (openMatrixRiemannianMetric Θ g hg_smooth hg_pos).inner x v w =
      ∑ i : Fin n, ∑ j : Fin n,
        g x i j * (openTangentEquiv x v).ofLp i * (openTangentEquiv x w).ofLp j := by
  rw [openMatrixRiemannianMetric_def, TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
  exact TauCeti.Manifold.matrixBilinearForm_apply (g x) (openTangentEquiv x v)
    (openTangentEquiv x w)

/-- Pairing of coordinate basis vector fields under `openMatrixRiemannianMetric` recovers `g x i j`.
-/
theorem openMatrixRiemannianMetric_coordVec (Θ : Opens (EuclideanSpace ℝ (Fin n))) {m : ℕ∞ω}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hg_smooth : ∀ i j, ContDiffOn ℝ m (fun θ ↦ g θ i j) (Θ : Set (EuclideanSpace ℝ (Fin n))))
    (hg_pos : ∀ θ ∈ Θ, (g θ).PosDef) (x : Θ) (i j : Fin n) :
    (openMatrixRiemannianMetric Θ g hg_smooth hg_pos).inner x
        (openCoordVecField Θ i x) (openCoordVecField Θ j x) = g x i j := by
  simp [openMatrixRiemannianMetric_inner, coordVec_ofLp]

/-- Raising the last index of Christoffel symbols of the first kind `Γ_{ij,m}` via `(g θ)⁻¹`:
`Γ^k_{ij}(θ) = ∑ m, (g θ)⁻¹ k m * Γ₁ θ i j m`. -/
def raiseChristoffel (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Γ₁ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) : ℝ :=
  ∑ m : Fin n, (g θ)⁻¹ k m * Γ₁ θ i j m

/-- Definitional unfolding of `raiseChristoffel`. -/
theorem raiseChristoffel_def (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Γ₁ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    raiseChristoffel g Γ₁ θ i j k = ∑ m : Fin n, (g θ)⁻¹ k m * Γ₁ θ i j m := by
  rw [raiseChristoffel]

/-- Lowering the raised index of `raiseChristoffel` when `g θ` is symmetric positive-definite:
`∑ k, g θ l k * Γ^k_{ij}(θ) = Γ₁ θ i j l`. -/
@[simp]
theorem sum_mul_raiseChristoffel {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hg_pos : (g θ).PosDef)
    (Γ₁ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ) (i j l : Fin n) :
    (∑ k : Fin n, g θ l k * raiseChristoffel g Γ₁ θ i j k) = Γ₁ θ i j l := by
  have hdet : IsUnit (g θ).det := isUnit_iff_ne_zero.mpr hg_pos.det_pos.ne'
  have hmul : g θ * (g θ)⁻¹ = 1 := Matrix.mul_nonsing_inv (g θ) hdet
  calc ∑ k : Fin n, g θ l k * raiseChristoffel g Γ₁ θ i j k
    _ = ∑ k : Fin n, ∑ m : Fin n, g θ l k * (g θ)⁻¹ k m * Γ₁ θ i j m := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [raiseChristoffel_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = ∑ m : Fin n, (∑ k : Fin n, g θ l k * (g θ)⁻¹ k m) * Γ₁ θ i j m := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ m : Fin n, (g θ * (g θ)⁻¹) l m * Γ₁ θ i j m := rfl
    _ = Γ₁ θ i j l := by simp [hmul, Matrix.one_apply]

/-- Levi-Civita Christoffel symbols of the first kind in coordinates:
`Γ^{LC}_{ij,m}(θ) = (1 / 2) * (∂_i g_{jm}(θ) + ∂_j g_{im}(θ) - ∂_m g_{ij}(θ))`. -/
def leviCivitaChristoffel1 (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (i j m : Fin n) : ℝ :=
  (1 / 2 : ℝ) *
    (coordPartial i (fun x ↦ g x j m) θ +
      coordPartial j (fun x ↦ g x i m) θ -
      coordPartial m (fun x ↦ g x i j) θ)

/-- Definitional unfolding of `leviCivitaChristoffel1`. -/
theorem leviCivitaChristoffel1_def (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (i j m : Fin n) :
    leviCivitaChristoffel1 g θ i j m =
      (1 / 2 : ℝ) *
        (coordPartial i (fun x ↦ g x j m) θ +
          coordPartial j (fun x ↦ g x i m) θ -
          coordPartial m (fun x ↦ g x i j) θ) := by
  rw [leviCivitaChristoffel1]

/-- Levi-Civita Christoffel symbols of the second kind in coordinates:
`Γ^{LC,k}_{ij}(θ) = ∑ m, (g θ)⁻¹ k m * Γ^{LC}_{ij,m}(θ)`. -/
def leviCivitaChristoffel2 (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) : ℝ :=
  raiseChristoffel g (leviCivitaChristoffel1 g) θ i j k

/-- Definitional unfolding of `leviCivitaChristoffel2`. -/
theorem leviCivitaChristoffel2_def (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    leviCivitaChristoffel2 g θ i j k =
      raiseChristoffel g (leviCivitaChristoffel1 g) θ i j k := by
  rw [leviCivitaChristoffel2]

/-- Symmetry of `leviCivitaChristoffel1` in `(i, j)` for a symmetric matrix field `g`. -/
theorem leviCivitaChristoffel1_symm {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hsym : ∀ x, (g x).IsSymm) (θ : EuclideanSpace ℝ (Fin n)) (i j m : Fin n) :
    leviCivitaChristoffel1 g θ i j m = leviCivitaChristoffel1 g θ j i m := by
  have hij : (fun x ↦ g x j i) = fun x ↦ g x i j :=
    funext fun x ↦ congrFun (congrFun (hsym x) i) j
  rw [leviCivitaChristoffel1_def, leviCivitaChristoffel1_def, hij]
  ring

/-- Symmetry of `leviCivitaChristoffel2` in `(i, j)` for a symmetric matrix field `g`. -/
theorem leviCivitaChristoffel2_symm {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hsym : ∀ x, (g x).IsSymm) (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    leviCivitaChristoffel2 g θ i j k = leviCivitaChristoffel2 g θ j i k := by
  simp only [leviCivitaChristoffel2_def, raiseChristoffel_def, leviCivitaChristoffel1_symm hsym]

/-- Contracted Levi-Civita trace identity: for an entrywise differentiable symmetric
positive-definite matrix field `g`,
`∑ k, Γ^{LC,k}_{ik}(θ) = (1 / 2) * tr((g θ)⁻¹ * ∂_i g(θ)) = ∂_i (log √(det g))(θ)`. -/
theorem sum_leviCivitaChristoffel2_self (i : Fin n)
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {θ : EuclideanSpace ℝ (Fin n)}
    (hsym : ∀ x, (g x).IsSymm)
    (hg_diff : ∀ j k, DifferentiableAt ℝ (fun x ↦ g x j k) θ)
    (hg_pos : (g θ).PosDef) :
    (∑ k : Fin n, leviCivitaChristoffel2 g θ i k k) =
      (1 / 2 : ℝ) *
        Matrix.trace ((g θ)⁻¹ * Matrix.of (fun j k ↦ coordPartial i (fun x ↦ g x j k) θ)) ∧
    (∑ k : Fin n, leviCivitaChristoffel2 g θ i k k) =
      coordPartial i (fun x ↦ Real.log √((g x).det)) θ := by
  let A : Matrix (Fin n) (Fin n) ℝ := (g θ)⁻¹
  have hinv_sym : A.IsSymm := hg_pos.inv.isHermitian
  have hcancel : (∑ k : Fin n, ∑ m : Fin n,
      A k m * (coordPartial k (fun x ↦ g x i m) θ -
        coordPartial m (fun x ↦ g x i k) θ)) = 0 := by
    have hswap : (∑ k : Fin n, ∑ m : Fin n, A k m * coordPartial m (fun x ↦ g x i k) θ) =
        ∑ k : Fin n, ∑ m : Fin n, A k m * coordPartial k (fun x ↦ g x i m) θ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hkm : A m k = A k m := congrFun (congrFun hinv_sym k) m
      rw [hkm]
    have hdist : (∑ k : Fin n, ∑ m : Fin n,
        A k m * (coordPartial k (fun x ↦ g x i m) θ -
          coordPartial m (fun x ↦ g x i k) θ)) =
        (∑ k : Fin n, ∑ m : Fin n, A k m * coordPartial k (fun x ↦ g x i m) θ) -
        (∑ k : Fin n, ∑ m : Fin n, A k m * coordPartial m (fun x ↦ g x i k) θ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ mul_sub _ _ _
    rw [hdist, hswap, sub_self]
  have htrace : (∑ k : Fin n, leviCivitaChristoffel2 g θ i k k) =
      (1 / 2 : ℝ) *
        Matrix.trace (A * Matrix.of (fun j k ↦ coordPartial i (fun x ↦ g x j k) θ)) := by
    simp only [leviCivitaChristoffel2_def, raiseChristoffel_def, leviCivitaChristoffel1_def]
    change (∑ k : Fin n, ∑ m : Fin n,
        A k m * ((1 / 2 : ℝ) * (coordPartial i (fun x ↦ g x k m) θ +
          coordPartial k (fun x ↦ g x i m) θ - coordPartial m (fun x ↦ g x i k) θ))) = _
    have h1 : (∑ k : Fin n, ∑ m : Fin n,
        A k m * ((1 / 2 : ℝ) * (coordPartial i (fun x ↦ g x k m) θ +
          coordPartial k (fun x ↦ g x i m) θ - coordPartial m (fun x ↦ g x i k) θ))) =
        (1 / 2 : ℝ) * (∑ k : Fin n, ∑ m : Fin n,
          A k m * coordPartial i (fun x ↦ g x m k) θ) +
        (1 / 2 : ℝ) * (∑ k : Fin n, ∑ m : Fin n,
          A k m * (coordPartial k (fun x ↦ g x i m) θ -
            coordPartial m (fun x ↦ g x i k) θ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hkm : (fun x ↦ g x k m) = fun x ↦ g x m k :=
        funext fun x ↦ congrFun (congrFun (hsym x) m) k
      rw [hkm]; ring
    rw [h1, hcancel, mul_zero, add_zero]
    rfl
  exact ⟨htrace, htrace.trans (coordPartial_log_sqrt_det i hg_diff hg_pos).1.symm⟩

/-- Affine connection on an open parameter domain `Θ : Opens (EuclideanSpace ℝ (Fin n))` defined by
arbitrary Christoffel symbols `Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ`:
`(∇_v Y)^k(x) = DY^k(x)(v) + ∑_{i,j} v^i Y^j(x) Γ(x, i, j, k)`, where `Γ(x, i, j, k) = Γ^k_{ij}(x)`.
-/
def openChristoffelConnection (Θ : Opens (EuclideanSpace ℝ (Fin n)))
    (Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ) :
    CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (fun x : Θ ↦ TangentSpace (𝓡 n) x) where
  toFun Y x :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦
          (openTangentEquiv x).symm <| (WithLp.equiv 2 (Fin n → ℝ)).symm fun k ↦
            fderiv ℝ (fun z ↦ (extendOpenVecField Y z).ofLp k) (x : EuclideanSpace ℝ (Fin n))
              (openTangentEquiv x v) +
              ∑ i : Fin n, ∑ j : Fin n,
                (openTangentEquiv x v).ofLp i * (openTangentEquiv x (Y x)).ofLp j *
                  Γ (x : EuclideanSpace ℝ (Fin n)) i j k
        map_add' := fun u v ↦ by
          rw [← map_add]
          congr 1; ext k
          simp only [WithLp.equiv_symm_apply, PiLp.add_apply, map_add]
          have hsum : (∑ i : Fin n, ∑ j : Fin n,
              ((openTangentEquiv x u).ofLp i + (openTangentEquiv x v).ofLp i) *
                (openTangentEquiv x (Y x)).ofLp j * Γ (x : EuclideanSpace ℝ (Fin n)) i j k) =
              (∑ i : Fin n, ∑ j : Fin n,
                (openTangentEquiv x u).ofLp i * (openTangentEquiv x (Y x)).ofLp j *
                  Γ (x : EuclideanSpace ℝ (Fin n)) i j k) +
              (∑ i : Fin n, ∑ j : Fin n,
                (openTangentEquiv x v).ofLp i * (openTangentEquiv x (Y x)).ofLp j *
                  Γ (x : EuclideanSpace ℝ (Fin n)) i j k) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum]; ring
        map_smul' := fun c v ↦ by
          rw [RingHom.id_apply, ← map_smul]
          congr 1; ext k
          simp only [WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul, map_smul]
          have hsum : (∑ i : Fin n, ∑ j : Fin n,
              (c * (openTangentEquiv x v).ofLp i) * (openTangentEquiv x (Y x)).ofLp j *
                Γ (x : EuclideanSpace ℝ (Fin n)) i j k) =
              c * ∑ i : Fin n, ∑ j : Fin n,
                (openTangentEquiv x v).ofLp i * (openTangentEquiv x (Y x)).ofLp j *
                  Γ (x : EuclideanSpace ℝ (Fin n)) i j k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum]; ring }
  isCovariantDerivativeOnUniv :=
    { add := fun {Y Z x} hY hZ _ ↦ by
        have hY' := mdifferentiableAt_open_section_iff.mp hY
        have hZ' := mdifferentiableAt_open_section_iff.mp hZ
        ext v
        apply (openTangentEquiv x).injective
        ext k
        simp only [add_apply, map_add, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearEquiv.apply_symm_apply,
          WithLp.equiv_symm_apply, PiLp.add_apply]
        have hYq (q : Fin n) : DifferentiableAt ℝ (fun z ↦ (extendOpenVecField Y z).ofLp q) x :=
          ((EuclideanSpace.proj q : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp
            (x : EuclideanSpace ℝ (Fin n)) hY'.hasFDerivAt).differentiableAt
        have hZq (q : Fin n) : DifferentiableAt ℝ (fun z ↦ (extendOpenVecField Z z).ofLp q) x :=
          ((EuclideanSpace.proj q : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp
            (x : EuclideanSpace ℝ (Fin n)) hZ'.hasFDerivAt).differentiableAt
        have hev : (fun z ↦ (extendOpenVecField (Y + Z) z).ofLp k) =ᶠ[
            𝓝 (x : EuclideanSpace ℝ (Fin n))]
            ((fun z ↦ (extendOpenVecField Y z).ofLp k) +
              fun z ↦ (extendOpenVecField Z z).ofLp k) := by
          filter_upwards [Θ.isOpen.mem_nhds x.2] with z hz
          change (extendOpenVecField (Y + Z) ((⟨z, hz⟩ : Θ) : EuclideanSpace ℝ (Fin n))).ofLp k =
            (extendOpenVecField Y z).ofLp k + (extendOpenVecField Z z).ofLp k
          rw [extendOpenVecField_eq_of_mem,
            show extendOpenVecField Y z = openTangentEquiv ⟨z, hz⟩ (Y ⟨z, hz⟩) from
              extendOpenVecField_eq_of_mem Y ⟨z, hz⟩,
            show extendOpenVecField Z z = openTangentEquiv ⟨z, hz⟩ (Z ⟨z, hz⟩) from
              extendOpenVecField_eq_of_mem Z ⟨z, hz⟩]
          simp
        rw [hev.fderiv_eq, ((hYq k).hasFDerivAt.add (hZq k).hasFDerivAt).fderiv]
        simp only [add_apply, Pi.add_apply, map_add, PiLp.add_apply]
        have hsum : (∑ i : Fin n, ∑ j : Fin n,
            (openTangentEquiv x v).ofLp i *
              ((openTangentEquiv x (Y x)).ofLp j + (openTangentEquiv x (Z x)).ofLp j) *
              Γ (x : EuclideanSpace ℝ (Fin n)) i j k) =
            (∑ i : Fin n, ∑ j : Fin n,
              (openTangentEquiv x v).ofLp i * (openTangentEquiv x (Y x)).ofLp j *
                Γ (x : EuclideanSpace ℝ (Fin n)) i j k) +
            (∑ i : Fin n, ∑ j : Fin n,
              (openTangentEquiv x v).ofLp i * (openTangentEquiv x (Z x)).ofLp j *
                Γ (x : EuclideanSpace ℝ (Fin n)) i j k) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum]; ring
      leibniz := fun {Y f x} hY hf _ ↦ by
        have hY' := mdifferentiableAt_open_section_iff.mp hY
        let fExt : EuclideanSpace ℝ (Fin n) → ℝ := by
          classical
          exact fun z ↦ if hz : z ∈ (Θ : Set (EuclideanSpace ℝ (Fin n))) then f ⟨z, hz⟩ else 0
        have hf_eq : fExt ∘ (Subtype.val : Θ → EuclideanSpace ℝ (Fin n)) = f := by
          funext y; simp only [Function.comp_apply, fExt]; exact dite_eq_left y.2
        have hfExt : DifferentiableAt ℝ fExt (x : EuclideanSpace ℝ (Fin n)) := by
          rw [← mdifferentiableAt_iff_differentiableAt,
            ← TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff, hf_eq]
          exact hf
        have hmvf : ∀ v : TangentSpace (𝓡 n) x,
            (d% f x) v = fderiv ℝ fExt (x : EuclideanSpace ℝ (Fin n)) (openTangentEquiv x v) := by
          intro v
          rw [mvfderiv_apply_eq_mfderiv_apply, ← hf_eq,
            mfderiv_comp x hfExt.mdifferentiableAt
              (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
            ContinuousLinearMap.comp_apply, TauCeti.Manifold.mfderiv_subtype_val,
            ContinuousLinearEquiv.coe_coe, ← mvfderiv_apply_eq_mfderiv_apply,
            TauCeti.mvfderiv_eq_fderiv_apply]
          rfl
        ext v
        apply (openTangentEquiv x).injective
        ext k
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add,
          map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousLinearEquiv.apply_symm_apply, WithLp.equiv_symm_apply]
        have hYk : DifferentiableAt ℝ (fun z ↦ (extendOpenVecField Y z).ofLp k) x :=
          ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp
            (x : EuclideanSpace ℝ (Fin n)) hY'.hasFDerivAt).differentiableAt
        have hev : (fun z ↦ (extendOpenVecField (f • Y) z).ofLp k) =ᶠ[
            𝓝 (x : EuclideanSpace ℝ (Fin n))]
            (fExt * fun z ↦ (extendOpenVecField Y z).ofLp k) := by
          filter_upwards [Θ.isOpen.mem_nhds x.2] with z hz
          change (extendOpenVecField (f • Y) z).ofLp k = fExt z * (extendOpenVecField Y z).ofLp k
          have hz1 : extendOpenVecField (f • Y) z =
              openTangentEquiv ⟨z, hz⟩ (f ⟨z, hz⟩ • Y ⟨z, hz⟩) :=
            extendOpenVecField_eq_of_mem (f • Y) ⟨z, hz⟩
          have hz2 : extendOpenVecField Y z = openTangentEquiv ⟨z, hz⟩ (Y ⟨z, hz⟩) :=
            extendOpenVecField_eq_of_mem Y ⟨z, hz⟩
          have hz3 : fExt z = f ⟨z, hz⟩ := dite_eq_left hz
          rw [hz1, hz2, hz3, map_smul, PiLp.smul_apply, smul_eq_mul]
        have hfx : fExt (x : EuclideanSpace ℝ (Fin n)) = f x := dite_eq_left x.2
        have hsmulY (j : Fin n) :
            (openTangentEquiv x ((f • Y) x)).ofLp j = f x * (openTangentEquiv x (Y x)).ofLp j := by
          rw [Pi.smul_apply', map_smul, PiLp.smul_apply, smul_eq_mul]
        rw [hev.fderiv_eq, (hfExt.hasFDerivAt.mul hYk.hasFDerivAt).fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul, hfx, hmvf v, extendOpenVecField_eq_of_mem,
          hsmulY]
        have hsum : (∑ i : Fin n, ∑ j : Fin n,
            (openTangentEquiv x v).ofLp i * (f x * (openTangentEquiv x (Y x)).ofLp j) *
              Γ (x : EuclideanSpace ℝ (Fin n)) i j k) =
            f x * ∑ i : Fin n, ∑ j : Fin n,
              (openTangentEquiv x v).ofLp i * (openTangentEquiv x (Y x)).ofLp j *
                Γ (x : EuclideanSpace ℝ (Fin n)) i j k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum]; ring }

/-- Coordinate component evaluation of `openChristoffelConnection`. -/
@[simp, grind =]
theorem openTangentEquiv_openChristoffelConnection (Θ : Opens (EuclideanSpace ℝ (Fin n)))
    (Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ)
    (Y : Π x : Θ, TangentSpace (𝓡 n) x) (x : Θ) (v : TangentSpace (𝓡 n) x) (k : Fin n) :
    (openTangentEquiv x (openChristoffelConnection Θ Γ Y x v)).ofLp k =
      fderiv ℝ (fun z ↦ (extendOpenVecField Y z).ofLp k) (x : EuclideanSpace ℝ (Fin n))
          (openTangentEquiv x v) +
        ∑ i : Fin n, ∑ j : Fin n,
          (openTangentEquiv x v).ofLp i * (openTangentEquiv x (Y x)).ofLp j *
            Γ (x : EuclideanSpace ℝ (Fin n)) i j k := by
  simp [openChristoffelConnection]

/-- **Coordinate frame formula for Christoffel symbols**:
`∇_{e_i} e_j = ∑ k, Γ^k_{ij} • e_k` on `Θ`. -/
theorem openChristoffelConnection_coordVec (Θ : Opens (EuclideanSpace ℝ (Fin n)))
    (Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ)
    (x : Θ) (i j : Fin n) :
    openChristoffelConnection Θ Γ (openCoordVecField Θ j) x (openCoordVecField Θ i x) =
      ∑ k : Fin n, Γ (x : EuclideanSpace ℝ (Fin n)) i j k • openCoordVecField Θ k x := by
  apply (openTangentEquiv x).injective
  ext k
  rw [openTangentEquiv_openChristoffelConnection, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  have hev : (fun z ↦ (extendOpenVecField (openCoordVecField Θ j) z).ofLp k) =ᶠ[
      𝓝 (x : EuclideanSpace ℝ (Fin n))] fun _ ↦ (coordVec j).ofLp k := by
    filter_upwards [Θ.isOpen.mem_nhds x.2] with z hz
    rw [show extendOpenVecField (openCoordVecField Θ j) z =
        openTangentEquiv ⟨z, hz⟩ (openCoordVecField Θ j ⟨z, hz⟩) from
      extendOpenVecField_eq_of_mem _ ⟨z, hz⟩, openTangentEquiv_openCoordVecField]
  rw [hev.fderiv_eq, fderiv_const_apply]
  simp [openTangentEquiv_openCoordVecField, coordVec_ofLp]

/-- **Dual coframe pairing formula for Christoffel symbols**:
`⟨e^k, ∇_{e_i} e_j⟩ = Γ^k_{ij}(x)` on `Θ`. -/
theorem openChristoffelConnection_coframe_pairing (Θ : Opens (EuclideanSpace ℝ (Fin n)))
    (Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ)
    (x : Θ) (i j k : Fin n) :
    openCoordCoframe x k
      (openChristoffelConnection Θ Γ (openCoordVecField Θ j) x (openCoordVecField Θ i x)) =
      Γ (x : EuclideanSpace ℝ (Fin n)) i j k := by
  rw [openChristoffelConnection_coordVec, map_sum]
  simp

/-- Dual covariant derivative of the coordinate `1`-form `e^k = dθ^k` along `e_i` evaluated on
`e_j`: `-(∇_{e_i} e^k)(e_j) = Γ^k_{ij}(x)` (reflecting `(∇_{∂_i} ∂_j)^k = -(∇_{∂_i} dx^k)_j =
Γ^k_{ij}`). -/
theorem neg_covariantDerivOneForm_coframe_eq_christoffel (Θ : Opens (EuclideanSpace ℝ (Fin n)))
    (Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ)
    (x : Θ) (i j k : Fin n) :
    -(mvfderiv (𝓡 n) (fun y : Θ ↦ openCoordCoframe y k (openCoordVecField Θ j y)) x
        (openCoordVecField Θ i x) -
      openCoordCoframe x k
        (openChristoffelConnection Θ Γ (openCoordVecField Θ j) x (openCoordVecField Θ i x))) =
      Γ (x : EuclideanSpace ℝ (Fin n)) i j k := by
  have hconst : (fun y : Θ ↦ openCoordCoframe y k (openCoordVecField Θ j y)) =
      fun _ ↦ if k = j then (1 : ℝ) else 0 :=
    funext fun y ↦ openCoordCoframe_openCoordVecField Θ k j y
  rw [hconst, mvfderiv_const, zero_apply, zero_sub, neg_neg,
    openChristoffelConnection_coframe_pairing]

/-- Affine combination of two Christoffel-symbol connections on `Θ`:
`openChristoffelConnection Θ (fun z i j k ↦ a * Γ z i j k + b * Γ' z i j k)` agrees with
`a • ∇ + b • ∇'` whenever `a + b = 1`. -/
theorem openChristoffelConnection_affine_comb (Θ : Opens (EuclideanSpace ℝ (Fin n)))
    (Γ Γ' : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ)
    {a b : ℝ} (hab : a + b = 1)
    (Y : Π x : Θ, TangentSpace (𝓡 n) x) (x : Θ) (v : TangentSpace (𝓡 n) x) :
    openChristoffelConnection Θ (fun z i j k ↦ a * Γ z i j k + b * Γ' z i j k) Y x v =
      a • openChristoffelConnection Θ Γ Y x v + b • openChristoffelConnection Θ Γ' Y x v := by
  apply (openTangentEquiv x).injective
  ext k
  rw [openTangentEquiv_openChristoffelConnection, map_add, map_smul, map_smul,
    PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    openTangentEquiv_openChristoffelConnection, openTangentEquiv_openChristoffelConnection]
  have hsum : (∑ i : Fin n, ∑ j : Fin n,
      (openTangentEquiv x v).ofLp i * (openTangentEquiv x (Y x)).ofLp j *
        (a * Γ (x : EuclideanSpace ℝ (Fin n)) i j k +
          b * Γ' (x : EuclideanSpace ℝ (Fin n)) i j k)) =
      a * (∑ i : Fin n, ∑ j : Fin n,
        (openTangentEquiv x v).ofLp i * (openTangentEquiv x (Y x)).ofLp j *
          Γ (x : EuclideanSpace ℝ (Fin n)) i j k) +
      b * (∑ i : Fin n, ∑ j : Fin n,
        (openTangentEquiv x v).ofLp i * (openTangentEquiv x (Y x)).ofLp j *
          Γ' (x : EuclideanSpace ℝ (Fin n)) i j k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  linear_combination
    (fderiv ℝ (fun z ↦ (extendOpenVecField Y z).ofLp k) (x : EuclideanSpace ℝ (Fin n))
      (openTangentEquiv x v)) * hab.symm

/-- Midpoint of two Christoffel connections equals their `(1 / 2)`-`affineCombination`. -/
theorem openChristoffelConnection_midpoint_eq (Θ : Opens (EuclideanSpace ℝ (Fin n)))
    (Γ Γ' : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ) :
    openChristoffelConnection Θ (fun z i j k ↦ (1 / 2 : ℝ) * (Γ z i j k + Γ' z i j k)) =
      (openChristoffelConnection Θ Γ).affineCombination (openChristoffelConnection Θ Γ')
        (fun _ ↦ 1 / 2) := by
  ext Y x v
  simp only [CovariantDerivative.affineCombination_toFun, Pi.add_apply, Pi.smul_apply',
    Pi.sub_apply, Pi.one_apply, add_apply, smul_apply]
  have h := openChristoffelConnection_affine_comb Θ Γ Γ'
    (a := (1 / 2 : ℝ)) (b := (1 - (1 / 2 : ℝ))) (by ring) Y x v
  have hcongr : (fun z i j k ↦ (1 / 2 : ℝ) * (Γ z i j k + Γ' z i j k)) =
      fun z i j k ↦ (1 / 2 : ℝ) * Γ z i j k + (1 - (1 / 2 : ℝ)) * Γ' z i j k := by
    funext z i j k; ring
  rw [hcongr, h]

/-- Tensorial difference of two Christoffel connections on `Θ`:
`(∇_v Y - ∇'_v Y)^k = ∑_{i,j} v^i Y^j (Γ^k_{ij} - Γ'^k_{ij})`. -/
theorem openTangentEquiv_sub_openChristoffelConnection (Θ : Opens (EuclideanSpace ℝ (Fin n)))
    (Γ Γ' : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ)
    (Y : Π x : Θ, TangentSpace (𝓡 n) x) (x : Θ) (v : TangentSpace (𝓡 n) x) (k : Fin n) :
    (openTangentEquiv x
      (openChristoffelConnection Θ Γ Y x v - openChristoffelConnection Θ Γ' Y x v)).ofLp k =
      ∑ i : Fin n, ∑ j : Fin n,
        (openTangentEquiv x v).ofLp i * (openTangentEquiv x (Y x)).ofLp j *
          (Γ (x : EuclideanSpace ℝ (Fin n)) i j k - Γ' (x : EuclideanSpace ℝ (Fin n)) i j k) := by
  rw [map_sub, PiLp.sub_apply, openTangentEquiv_openChristoffelConnection,
    openTangentEquiv_openChristoffelConnection]
  have hsum : (∑ i : Fin n, ∑ j : Fin n,
      (openTangentEquiv x v).ofLp i * (openTangentEquiv x (Y x)).ofLp j *
        (Γ (x : EuclideanSpace ℝ (Fin n)) i j k - Γ' (x : EuclideanSpace ℝ (Fin n)) i j k)) =
      (∑ i : Fin n, ∑ j : Fin n,
        (openTangentEquiv x v).ofLp i * (openTangentEquiv x (Y x)).ofLp j *
          Γ (x : EuclideanSpace ℝ (Fin n)) i j k) -
      (∑ i : Fin n, ∑ j : Fin n,
        (openTangentEquiv x v).ofLp i * (openTangentEquiv x (Y x)).ofLp j *
          Γ' (x : EuclideanSpace ℝ (Fin n)) i j k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Smoothness (`ContMDiffCovariantDerivative ∞`) of `openChristoffelConnection Θ Γ` whenever all
Christoffel coefficients `Γ · i j k` are `C^∞` on `Θ`. -/
theorem contMDiffCovariantDerivative_openChristoffelConnection
    (Θ : Opens (EuclideanSpace ℝ (Fin n)))
    (Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ)
    (hΓ : ∀ i j k, ContDiffOn ℝ ∞ (fun z ↦ Γ z i j k) (Θ : Set (EuclideanSpace ℝ (Fin n)))) :
    (openChristoffelConnection Θ Γ).ContMDiffCovariantDerivative ∞ where
  contMDiff.contMDiff {Y} hY := by
    have hY_cd : ContDiffOn ℝ ∞ (extendOpenVecField Y) (Θ : Set (EuclideanSpace ℝ (Fin n))) :=
      (contMDiffOn_open_section_univ_iff (m := ∞)).mp hY
    rw [contMDiffOn_univ]
    intro x
    rw [contMDiffAt_section_iff]
    let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : Θ → Type _) x
    have hA : ContDiffAt ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin n) ↦
          fderiv ℝ (extendOpenVecField Y) z +
            ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              ((extendOpenVecField Y z).ofLp j * Γ z i j k) •
                (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i).smulRight (coordVec k))
        (x : EuclideanSpace ℝ (Fin n)) := by
      have hdf : ContDiffOn ℝ ∞ (fderiv ℝ (extendOpenVecField Y))
          (Θ : Set (EuclideanSpace ℝ (Fin n))) :=
        (hY_cd.fderivWithin Θ.isOpen.uniqueDiffOn (m := ∞) (by simp)).congr fun z hz ↦
          (fderivWithin_of_isOpen Θ.isOpen hz).symm
      refine (hdf x x.2 |>.contDiffAt (Θ.isOpen.mem_nhds x.2)).add <|
        ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦ ?_
      have hYj : ContDiffAt ℝ ∞ (fun z ↦ (extendOpenVecField Y z).ofLp j) x :=
        ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp_contDiffOn
          hY_cd x x.2).contDiffAt (Θ.isOpen.mem_nhds x.2)
      have hΓijk : ContDiffAt ℝ ∞ (fun z ↦ Γ z i j k) x :=
        (hΓ i j k x x.2).contDiffAt (Θ.isOpen.mem_nhds x.2)
      exact (hYj.mul hΓijk).smul contDiffAt_const
    have hsub : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∞
        (fun y : Θ ↦
          fderiv ℝ (extendOpenVecField Y) (y : EuclideanSpace ℝ (Fin n)) +
            ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              ((extendOpenVecField Y (y : EuclideanSpace ℝ (Fin n))).ofLp j *
                Γ (y : EuclideanSpace ℝ (Fin n)) i j k) •
                (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight
                  (coordVec k)) x :=
      contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr hA)
    refine hsub.congr_of_eventuallyEq ?_
    filter_upwards [
      e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x),
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := 𝓡 n) x]
      with y hy hsymm
    have hsymm_eq :
        ∀ u : EuclideanSpace ℝ (Fin n), e.symmL ℝ y u = (openTangentEquiv y).symm u := by
      intro u
      apply (openTangentEquiv y).injective
      dsimp only [e]
      have h1 := hsymm u
      rw [TangentBundle.symmL_model_space] at h1
      have h2 : (NormedSpace.fromTangentSpace (y : EuclideanSpace ℝ (Fin n)))
          ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) y)
            ((trivializationAt (EuclideanSpace ℝ (Fin n))
              (TangentSpace (𝓡 n) : Θ → Type _) x).symmL ℝ y u)) = u := by
        rw [h1]; rfl
      simpa only [openTangentEquiv, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.apply_symm_apply] using h2
    have hclm_eq :
        ∀ w : TangentSpace (𝓡 n) y, e.continuousLinearMapAt ℝ y w = openTangentEquiv y w := by
      intro w
      have h := hsymm_eq (e.continuousLinearMapAt ℝ y w)
      have hid : e.symmL ℝ y (e.continuousLinearMapAt ℝ y w) = w := by
        simp [e.symmL_apply hy, e.continuousLinearMapAt_apply ℝ y, e.linearMapAt_apply w, hy]
      rw [hid] at h
      simpa using congrArg (openTangentEquiv y) h.symm
    ext u k
    change (e.continuousLinearMapAt ℝ y
      (openChristoffelConnection Θ Γ Y y (e.symmL ℝ y u))).ofLp k = _
    rw [hclm_eq, hsymm_eq, openTangentEquiv_openChristoffelConnection,
      ContinuousLinearEquiv.apply_symm_apply]
    have hYdiff : DifferentiableAt ℝ (extendOpenVecField Y) (y : EuclideanSpace ℝ (Fin n)) :=
      ((hY_cd.differentiableOn (by simp)) y y.2).differentiableAt (Θ.isOpen.mem_nhds y.2)
    let P (q : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj q
    have hfd_proj : fderiv ℝ (fun z ↦ (extendOpenVecField Y z).ofLp k)
        (y : EuclideanSpace ℝ (Fin n)) u =
        (fderiv ℝ (extendOpenVecField Y) (y : EuclideanSpace ℝ (Fin n)) u).ofLp k := by
      change fderiv ℝ (P k ∘ extendOpenVecField Y) (y : EuclideanSpace ℝ (Fin n)) u =
        P k (fderiv ℝ (extendOpenVecField Y) (y : EuclideanSpace ℝ (Fin n)) u)
      rw [fderiv_comp _ (P k).differentiableAt hYdiff, (P k).fderiv,
        ContinuousLinearMap.comp_apply]
    rw [hfd_proj, add_apply, PiLp.add_apply]
    congr 1
    simp only [FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum,
      smul_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.smul_apply, smul_eq_mul, coordVec_ofLp, extendOpenVecField_eq_of_mem]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro m _ hmk; simp [Ne.symm hmk]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Coordinate expression for the manifold Lie bracket on `Θ`:
`(openTangentEquiv x [X, Y](x))^k = DY^k(x)(X x) - DX^k(x)(Y x)`. -/
theorem openTangentEquiv_mlieBracket {Θ : Opens (EuclideanSpace ℝ (Fin n))}
    {X Y : Π x : Θ, TangentSpace (𝓡 n) x} {x : Θ}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (k : Fin n) :
    (openTangentEquiv x (mlieBracket (𝓡 n) X Y x)).ofLp k =
      fderiv ℝ (fun z ↦ (extendOpenVecField Y z).ofLp k) (x : EuclideanSpace ℝ (Fin n))
          (openTangentEquiv x (X x)) -
        fderiv ℝ (fun z ↦ (extendOpenVecField X z).ofLp k) (x : EuclideanSpace ℝ (Fin n))
          (openTangentEquiv x (Y x)) := by
  let Pk : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj k
  let fk : Θ → ℝ := Pk ∘ Subtype.val
  have hfk_ext : fk = Pk ∘ Subtype.val := rfl
  have hfk_smooth : CMDiffAt 2 fk x :=
    contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr Pk.contDiff.contDiffAt)
  have hmvf_fk : ∀ (y : Θ) (w : TangentSpace (𝓡 n) y),
      mvfderiv (𝓡 n) fk y w = (openTangentEquiv y w).ofLp k := by
    intro y w
    rw [mvfderiv_apply_eq_mfderiv_apply, hfk_ext,
      mfderiv_comp y Pk.differentiableAt.mdifferentiableAt
        (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
      ContinuousLinearMap.comp_apply, TauCeti.Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe, ← mvfderiv_apply_eq_mfderiv_apply,
      TauCeti.mvfderiv_eq_fderiv_apply, Pk.fderiv]
    rfl
  have hbr := mvfderiv_mlieBracket (I := 𝓡 n) (𝕜 := ℝ) (F := ℝ) (n := 2) hfk_smooth (by simp) hX hY
  rw [hmvf_fk x (mlieBracket (𝓡 n) X Y x)] at hbr
  have h1 : mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) fk y (Y y)) x (X x) =
      fderiv ℝ (fun z ↦ (extendOpenVecField Y z).ofLp k) (x : EuclideanSpace ℝ (Fin n))
        (openTangentEquiv x (X x)) := by
    have hfun : (fun y : Θ ↦ mvfderiv (𝓡 n) fk y (Y y)) =
        (fun z : EuclideanSpace ℝ (Fin n) ↦ (extendOpenVecField Y z).ofLp k) ∘ Subtype.val := by
      funext y; simp [hmvf_fk, extendOpenVecField_eq_of_mem]
    have hYd : DifferentiableAt ℝ (fun z ↦ (extendOpenVecField Y z).ofLp k) x :=
      ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp
        (x : EuclideanSpace ℝ (Fin n)) (mdifferentiableAt_open_section_iff.mp hY).hasFDerivAt
        ).differentiableAt
    rw [hfun, mvfderiv_apply_eq_mfderiv_apply,
      mfderiv_comp x hYd.mdifferentiableAt (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
      ContinuousLinearMap.comp_apply, TauCeti.Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe, ← mvfderiv_apply_eq_mfderiv_apply,
      TauCeti.mvfderiv_eq_fderiv_apply]
    rfl
  have h2 : mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) fk y (X y)) x (Y x) =
      fderiv ℝ (fun z ↦ (extendOpenVecField X z).ofLp k) (x : EuclideanSpace ℝ (Fin n))
        (openTangentEquiv x (Y x)) := by
    have hfun : (fun y : Θ ↦ mvfderiv (𝓡 n) fk y (X y)) =
        (fun z : EuclideanSpace ℝ (Fin n) ↦ (extendOpenVecField X z).ofLp k) ∘ Subtype.val := by
      funext y; simp [hmvf_fk, extendOpenVecField_eq_of_mem]
    have hXd : DifferentiableAt ℝ (fun z ↦ (extendOpenVecField X z).ofLp k) x :=
      ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp
        (x : EuclideanSpace ℝ (Fin n)) (mdifferentiableAt_open_section_iff.mp hX).hasFDerivAt
        ).differentiableAt
    rw [hfun, mvfderiv_apply_eq_mfderiv_apply,
      mfderiv_comp x hXd.mdifferentiableAt (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
      ContinuousLinearMap.comp_apply, TauCeti.Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe, ← mvfderiv_apply_eq_mfderiv_apply,
      TauCeti.mvfderiv_eq_fderiv_apply]
    rfl
  rw [h1, h2] at hbr
  exact hbr

/-- Coordinate basis vector fields commute: `[e_i, e_j] = 0` on `Θ`. -/
@[simp]
theorem mlieBracket_openCoordVecField (Θ : Opens (EuclideanSpace ℝ (Fin n)))
    (i j : Fin n) (x : Θ) :
    mlieBracket (𝓡 n) (openCoordVecField Θ i) (openCoordVecField Θ j) x = 0 := by
  have hXi : MDiffAt (T% (openCoordVecField Θ i)) x :=
    (contMDiff_openCoordVecField Θ i x).mdifferentiableAt (by simp)
  have hXj : MDiffAt (T% (openCoordVecField Θ j)) x :=
    (contMDiff_openCoordVecField Θ j x).mdifferentiableAt (by simp)
  apply (openTangentEquiv x).injective
  ext k
  rw [openTangentEquiv_mlieBracket hXi hXj k, map_zero, PiLp.zero_apply]
  have hev_j : (fun z ↦ (extendOpenVecField (openCoordVecField Θ j) z).ofLp k) =ᶠ[
      𝓝 (x : EuclideanSpace ℝ (Fin n))] fun _ ↦ (coordVec j).ofLp k := by
    filter_upwards [Θ.isOpen.mem_nhds x.2] with z hz
    rw [show extendOpenVecField (openCoordVecField Θ j) z =
        openTangentEquiv ⟨z, hz⟩ (openCoordVecField Θ j ⟨z, hz⟩) from
      extendOpenVecField_eq_of_mem _ ⟨z, hz⟩, openTangentEquiv_openCoordVecField]
  have hev_i : (fun z ↦ (extendOpenVecField (openCoordVecField Θ i) z).ofLp k) =ᶠ[
      𝓝 (x : EuclideanSpace ℝ (Fin n))] fun _ ↦ (coordVec i).ofLp k := by
    filter_upwards [Θ.isOpen.mem_nhds x.2] with z hz
    rw [show extendOpenVecField (openCoordVecField Θ i) z =
        openTangentEquiv ⟨z, hz⟩ (openCoordVecField Θ i ⟨z, hz⟩) from
      extendOpenVecField_eq_of_mem _ ⟨z, hz⟩, openTangentEquiv_openCoordVecField]
  rw [hev_j.fderiv_eq, hev_i.fderiv_eq, fderiv_const_apply, fderiv_const_apply]
  simp

/-- **Torsion-freeness equivalence for Christoffel connections**:
`openChristoffelConnection Θ Γ` is torsion-free on `Θ` if and only if
`∀ x ∈ Θ, ∀ i j k, Γ x i j k = Γ x j i k`. -/
theorem isTorsionFree_openChristoffelConnection_iff (Θ : Opens (EuclideanSpace ℝ (Fin n)))
    (Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ) :
    (openChristoffelConnection Θ Γ).IsTorsionFree ↔
      ∀ x ∈ Θ, ∀ i j k : Fin n, Γ x i j k = Γ x j i k := by
  rw [CovariantDerivative.isTorsionFree_iff]
  constructor
  · intro ht z hz i j k
    let x : Θ := ⟨z, hz⟩
    have hXi : MDiffAt (T% (openCoordVecField Θ i)) x :=
      (contMDiff_openCoordVecField Θ i x).mdifferentiableAt (by simp)
    have hXj : MDiffAt (T% (openCoordVecField Θ j)) x :=
      (contMDiff_openCoordVecField Θ j x).mdifferentiableAt (by simp)
    have h := ht hXi hXj
    rw [mlieBracket_openCoordVecField] at h
    have hk := congrArg (openCoordCoframe x k) (sub_eq_zero.mp h)
    simpa only [openChristoffelConnection_coframe_pairing] using hk
  · intro hsym X Y x hX hY
    apply (openTangentEquiv x).injective
    ext k
    rw [map_sub, PiLp.sub_apply, openTangentEquiv_openChristoffelConnection,
      openTangentEquiv_openChristoffelConnection, openTangentEquiv_mlieBracket hX hY k]
    have hcancel : (∑ i : Fin n, ∑ j : Fin n,
        (openTangentEquiv x (X x)).ofLp i * (openTangentEquiv x (Y x)).ofLp j *
          Γ (x : EuclideanSpace ℝ (Fin n)) i j k) =
        ∑ i : Fin n, ∑ j : Fin n,
          (openTangentEquiv x (Y x)).ofLp i * (openTangentEquiv x (X x)).ofLp j *
            Γ (x : EuclideanSpace ℝ (Fin n)) i j k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsym x x.2 i j k]; ring
    linarith

/-- Directional derivative on `Θ` along `v` of a smooth function restricted from `E_n`:
`mvfderiv (𝓡 n) (f ∘ Subtype.val) x v = ∑ i, v^i * coordPartial i f x`. -/
theorem mvfderiv_comp_subtype_eq_sum_coordPartial {Θ : Opens (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : Θ}
    (hf : DifferentiableAt ℝ f (x : EuclideanSpace ℝ (Fin n))) (v : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) (f ∘ Subtype.val) x v =
      ∑ i : Fin n, (openTangentEquiv x v).ofLp i *
        coordPartial i f (x : EuclideanSpace ℝ (Fin n)) := by
  rw [mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_comp x hf.mdifferentiableAt (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply, TauCeti.Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, ← mvfderiv_apply_eq_mfderiv_apply,
    TauCeti.mvfderiv_eq_fderiv_apply]
  change fderiv ℝ f (x : EuclideanSpace ℝ (Fin n)) (openTangentEquiv x v) = _
  have hv_exp : openTangentEquiv x v = ∑ i : Fin n, (openTangentEquiv x v).ofLp i • coordVec i := by
    ext i
    simp [WithLp.ofLp_sum, coordVec_ofLp]
  conv_lhs => rw [hv_exp, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, coordPartial_def]

/-- **Coordinate characterization of dual metric compatibility (`AreConjugateConnections`)**:
for a `C^∞` positive-definite matrix field `g` on `Θ` and first-kind Christoffel symbols `Γ₁, Γ₁*`
raising to `Γ = raiseChristoffel g Γ₁` and `Γ* = raiseChristoffel g Γ₁*`, the connections
`openChristoffelConnection Θ Γ` and `openChristoffelConnection Θ Γ*` are `g`-conjugate on `Θ`
if and only if `∂_i g_{jk}(x) = Γ₁ x i j k + Γ₁* x i k j` for all `x ∈ Θ` and `i, j, k`. -/
theorem areConjugateConnections_openChristoffelConnection_iff
    (Θ : Opens (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun θ ↦ g θ i j) (Θ : Set (EuclideanSpace ℝ (Fin n))))
    (hg_pos : ∀ θ ∈ Θ, (g θ).PosDef)
    (Γ₁ Γ₁Dual : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ) :
    (openMatrixRiemannianMetric Θ g hg_smooth hg_pos).toNondegenerateMetric.AreConjugateConnections
        (openChristoffelConnection Θ (raiseChristoffel g Γ₁))
        (openChristoffelConnection Θ (raiseChristoffel g Γ₁Dual)) ↔
      ∀ x ∈ Θ, ∀ i j k : Fin n,
        coordPartial i (fun z ↦ g z j k) x = Γ₁ x i j k + Γ₁Dual x i k j := by
  let gM := (openMatrixRiemannianMetric Θ g hg_smooth hg_pos).toNondegenerateMetric
  let cov := openChristoffelConnection Θ (raiseChristoffel g Γ₁)
  let covD := openChristoffelConnection Θ (raiseChristoffel g Γ₁Dual)
  rw [gM.areConjugateConnections_iff cov covD]
  constructor
  · intro hconj z hz i j k
    let x : Θ := ⟨z, hz⟩
    have hYj : MDiffAt (T% (openCoordVecField Θ j)) x :=
      (contMDiff_openCoordVecField Θ j x).mdifferentiableAt (by simp)
    have hYk : MDiffAt (T% (openCoordVecField Θ k)) x :=
      (contMDiff_openCoordVecField Θ k x).mdifferentiableAt (by simp)
    have h := hconj hYj hYk (openCoordVecField Θ i x)
    have hfun : (fun y : Θ ↦ gM y (openCoordVecField Θ j y) (openCoordVecField Θ k y)) =
        (fun w : EuclideanSpace ℝ (Fin n) ↦ g w j k) ∘ Subtype.val := by
      funext y
      simp [gM, Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
    have hg_diff : DifferentiableAt ℝ (fun w ↦ g w j k) z :=
      (((hg_smooth j k).differentiableOn (by simp)) z hz).differentiableAt
        (Θ.isOpen.mem_nhds hz)
    rw [hfun, mvfderiv_comp_subtype_eq_sum_coordPartial hg_diff] at h
    simp only [openTangentEquiv_openCoordVecField, coordVec_ofLp, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    rw [h]
    have hterm1 : gM x (cov (openCoordVecField Θ j) x (openCoordVecField Θ i x))
        (openCoordVecField Θ k x) = Γ₁ z i j k := by
      rw [show gM x (cov (openCoordVecField Θ j) x (openCoordVecField Θ i x))
          (openCoordVecField Θ k x) =
          (openMatrixRiemannianMetric Θ g hg_smooth hg_pos).inner x
            (cov (openCoordVecField Θ j) x (openCoordVecField Θ i x))
            (openCoordVecField Θ k x) from
        (openMatrixRiemannianMetric Θ g hg_smooth hg_pos).toNondegenerateMetric_apply _ _ _]
      dsimp only [cov]
      rw [openMatrixRiemannianMetric_inner, openChristoffelConnection_coordVec,
        map_sum, openTangentEquiv_openCoordVecField]
      have hs : (∑ a : Fin n, ∑ b : Fin n,
          g z a b *
            (∑ c : Fin n,
              openTangentEquiv x (raiseChristoffel g Γ₁ z i j c • openCoordVecField Θ c x)).ofLp a *
            (coordVec k).ofLp b) =
          ∑ a : Fin n, g z k a * raiseChristoffel g Γ₁ z i j a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single k (fun b _ hbk ↦ by simp [coordVec_ofLp, hbk])
          (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
        rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single a
          (fun c _ hca ↦ by simp [openTangentEquiv_openCoordVecField, coordVec_ofLp, Ne.symm hca])
          (fun ha ↦ False.elim (ha (Finset.mem_univ a)))]
        have hsym : g z a k = g z k a := congrFun (congrFun (hg_pos z hz).isHermitian k) a
        simp [openTangentEquiv_openCoordVecField, coordVec_ofLp, hsym]
      rw [hs, sum_mul_raiseChristoffel (hg_pos z hz)]
    have hterm2 : gM x (openCoordVecField Θ j x)
        (covD (openCoordVecField Θ k) x (openCoordVecField Θ i x)) = Γ₁Dual z i k j := by
      rw [show gM x (openCoordVecField Θ j x)
          (covD (openCoordVecField Θ k) x (openCoordVecField Θ i x)) =
          (openMatrixRiemannianMetric Θ g hg_smooth hg_pos).inner x
            (openCoordVecField Θ j x)
            (covD (openCoordVecField Θ k) x (openCoordVecField Θ i x)) from
        (openMatrixRiemannianMetric Θ g hg_smooth hg_pos).toNondegenerateMetric_apply _ _ _]
      dsimp only [covD]
      rw [openMatrixRiemannianMetric_inner, openChristoffelConnection_coordVec,
        map_sum, openTangentEquiv_openCoordVecField]
      have hs : (∑ a : Fin n, ∑ b : Fin n,
          g z a b * (coordVec j).ofLp a *
            (∑ c : Fin n,
              openTangentEquiv x
                (raiseChristoffel g Γ₁Dual z i k c • openCoordVecField Θ c x)).ofLp b) =
          ∑ b : Fin n, g z j b * raiseChristoffel g Γ₁Dual z i k b := by
        rw [Finset.sum_eq_single j (fun a _ haj ↦ by simp [coordVec_ofLp, haj])
          (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single b
          (fun c _ hcb ↦ by simp [openTangentEquiv_openCoordVecField, coordVec_ofLp, Ne.symm hcb])
          (fun hb ↦ False.elim (hb (Finset.mem_univ b)))]
        simp [openTangentEquiv_openCoordVecField, coordVec_ofLp]
      rw [hs, sum_mul_raiseChristoffel (hg_pos z hz)]
    rw [hterm1, hterm2]
  · intro hcoord x Y Z hY hZ v
    have hY' := mdifferentiableAt_open_section_iff.mp hY
    have hZ' := mdifferentiableAt_open_section_iff.mp hZ
    have hYq (q : Fin n) : DifferentiableAt ℝ (fun z ↦ (extendOpenVecField Y z).ofLp q) x :=
      ((EuclideanSpace.proj q : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp
        (x : EuclideanSpace ℝ (Fin n)) hY'.hasFDerivAt).differentiableAt
    have hZq (q : Fin n) : DifferentiableAt ℝ (fun z ↦ (extendOpenVecField Z z).ofLp q) x :=
      ((EuclideanSpace.proj q : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp
        (x : EuclideanSpace ℝ (Fin n)) hZ'.hasFDerivAt).differentiableAt
    have hg_diff (a b : Fin n) : DifferentiableAt ℝ (fun z ↦ g z a b) x :=
      (((hg_smooth a b).differentiableOn (by simp)) x x.2).differentiableAt
        (Θ.isOpen.mem_nhds x.2)
    let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
      ∑ a : Fin n, ∑ b : Fin n,
        g z a b * (extendOpenVecField Y z).ofLp a * (extendOpenVecField Z z).ofLp b
    have hF_comp : (fun y : Θ ↦ gM y (Y y) (Z y)) = F ∘ Subtype.val := by
      funext y
      simp [gM, F, Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
        extendOpenVecField_eq_of_mem]
    have hF_diff : DifferentiableAt ℝ F (x : EuclideanSpace ℝ (Fin n)) :=
      DifferentiableAt.fun_sum fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦
        ((hg_diff a b).mul (hYq a)).mul (hZq b)
    rw [hF_comp, mvfderiv_comp_subtype_eq_sum_coordPartial hF_diff v]
    have hF_part (i : Fin n) : coordPartial i F x =
        ∑ a : Fin n, ∑ b : Fin n,
          ((Γ₁ x i a b + Γ₁Dual x i b a) *
              (openTangentEquiv x (Y x)).ofLp a * (openTangentEquiv x (Z x)).ofLp b +
            g x a b * coordPartial i (fun z ↦ (extendOpenVecField Y z).ofLp a) x *
              (openTangentEquiv x (Z x)).ofLp b +
            g x a b * (openTangentEquiv x (Y x)).ofLp a *
              coordPartial i (fun z ↦ (extendOpenVecField Z z).ofLp b) x) := by
      dsimp only [F]
      rw [coordPartial_finset_sum Finset.univ i
        (f := fun a z ↦ ∑ b : Fin n,
          g z a b * (extendOpenVecField Y z).ofLp a * (extendOpenVecField Z z).ofLp b)
        (fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦ ((hg_diff a b).mul (hYq a)).mul (hZq b))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [coordPartial_finset_sum Finset.univ i
        (f := fun b z ↦
          g z a b * (extendOpenVecField Y z).ofLp a * (extendOpenVecField Z z).ofLp b)
        (fun b _ ↦ ((hg_diff a b).mul (hYq a)).mul (hZq b))]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [coordPartial_mul i ((hg_diff a b).fun_mul (hYq a)) (hZq b),
        coordPartial_mul i (hg_diff a b) (hYq a), hcoord x x.2 i a b,
        extendOpenVecField_eq_of_mem Y x, extendOpenVecField_eq_of_mem Z x]
      ring
    simp_rw [hF_part]
    have hfdY (a : Fin n) :
        fderiv ℝ (fun z ↦ (extendOpenVecField Y z).ofLp a) x (openTangentEquiv x v) =
          ∑ i : Fin n, (openTangentEquiv x v).ofLp i *
            coordPartial i (fun z ↦ (extendOpenVecField Y z).ofLp a) x := by
      have hv : openTangentEquiv x v =
          ∑ i : Fin n, (openTangentEquiv x v).ofLp i • coordVec i := by
        ext i; simp [WithLp.ofLp_sum, coordVec_ofLp]
      conv_lhs => rw [hv, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, coordPartial_def]
    have hfdZ (b : Fin n) :
        fderiv ℝ (fun z ↦ (extendOpenVecField Z z).ofLp b) x (openTangentEquiv x v) =
          ∑ i : Fin n, (openTangentEquiv x v).ofLp i *
            coordPartial i (fun z ↦ (extendOpenVecField Z z).ofLp b) x := by
      have hv : openTangentEquiv x v =
          ∑ i : Fin n, (openTangentEquiv x v).ofLp i • coordVec i := by
        ext i; simp [WithLp.ofLp_sum, coordVec_ofLp]
      conv_lhs => rw [hv, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, coordPartial_def]
    rw [show gM x (cov Y x v) (Z x) =
        (openMatrixRiemannianMetric Θ g hg_smooth hg_pos).inner x (cov Y x v) (Z x) from
      (openMatrixRiemannianMetric Θ g hg_smooth hg_pos).toNondegenerateMetric_apply _ _ _,
      show gM x (Y x) (covD Z x v) =
        (openMatrixRiemannianMetric Θ g hg_smooth hg_pos).inner x (Y x) (covD Z x v) from
      (openMatrixRiemannianMetric Θ g hg_smooth hg_pos).toNondegenerateMetric_apply _ _ _,
      openMatrixRiemannianMetric_inner, openMatrixRiemannianMetric_inner]
    simp_rw [cov, covD, openTangentEquiv_openChristoffelConnection, hfdY, hfdZ]
    let G := g (x : EuclideanSpace ℝ (Fin n))
    let vx := openTangentEquiv x v
    let Yx := openTangentEquiv x (Y x)
    let Zx := openTangentEquiv x (Z x)
    let dY (i a : Fin n) := coordPartial i (fun z ↦ (extendOpenVecField Y z).ofLp a) x
    let dZ (i b : Fin n) := coordPartial i (fun z ↦ (extendOpenVecField Z z).ofLp b) x
    let R₁ := raiseChristoffel g Γ₁ (x : EuclideanSpace ℝ (Fin n))
    let R₂ := raiseChristoffel g Γ₁Dual (x : EuclideanSpace ℝ (Fin n))
    let C₁ := Γ₁ (x : EuclideanSpace ℝ (Fin n))
    let C₂ := Γ₁Dual (x : EuclideanSpace ℝ (Fin n))
    change ∑ i : Fin n, vx.ofLp i *
        ∑ a : Fin n, ∑ b : Fin n,
          ((C₁ i a b + C₂ i b a) * Yx.ofLp a * Zx.ofLp b +
            G a b * dY i a * Zx.ofLp b + G a b * Yx.ofLp a * dZ i b) =
      (∑ a : Fin n, ∑ b : Fin n,
        G a b * ((∑ i : Fin n, vx.ofLp i * dY i a) +
          ∑ i : Fin n, ∑ j : Fin n, vx.ofLp i * Yx.ofLp j * R₁ i j a) * Zx.ofLp b) +
      (∑ a : Fin n, ∑ b : Fin n,
        G a b * Yx.ofLp a * ((∑ i : Fin n, vx.ofLp i * dZ i b) +
          ∑ i : Fin n, ∑ k : Fin n, vx.ofLp i * Zx.ofLp k * R₂ i k b))
    have hraise1 (i j b : Fin n) : (∑ a : Fin n, G a b * R₁ i j a) = C₁ i j b := by
      have hsym : ∀ a, G a b = G b a := fun a ↦
        congrFun (congrFun (hg_pos x x.2).isHermitian b) a
      simp_rw [hsym]
      exact sum_mul_raiseChristoffel (hg_pos x x.2) Γ₁ i j b
    have hraise2 (i k a : Fin n) : (∑ b : Fin n, G a b * R₂ i k b) = C₂ i k a :=
      sum_mul_raiseChristoffel (hg_pos x x.2) Γ₁Dual i k a
    have hrhs1 : (∑ a : Fin n, ∑ b : Fin n,
        G a b * ((∑ i : Fin n, vx.ofLp i * dY i a) +
          ∑ i : Fin n, ∑ j : Fin n, vx.ofLp i * Yx.ofLp j * R₁ i j a) * Zx.ofLp b) =
        ∑ i : Fin n, vx.ofLp i * ∑ a : Fin n, ∑ b : Fin n,
          (G a b * dY i a * Zx.ofLp b + C₁ i a b * Yx.ofLp a * Zx.ofLp b) := by
      have hpull_a (a : Fin n) :
          (∑ b : Fin n,
            G a b * ((∑ i : Fin n, vx.ofLp i * dY i a) +
              ∑ i : Fin n, ∑ j : Fin n, vx.ofLp i * Yx.ofLp j * R₁ i j a) * Zx.ofLp b) =
          ∑ i : Fin n, vx.ofLp i * ∑ b : Fin n,
            (G a b * dY i a * Zx.ofLp b +
              ∑ j : Fin n, G a b * R₁ i j a * Yx.ofLp j * Zx.ofLp b) := by
        have hpull_b (b : Fin n) :
            G a b * ((∑ i : Fin n, vx.ofLp i * dY i a) +
              ∑ i : Fin n, ∑ j : Fin n, vx.ofLp i * Yx.ofLp j * R₁ i j a) * Zx.ofLp b =
            ∑ i : Fin n, vx.ofLp i *
              (G a b * dY i a * Zx.ofLp b +
                ∑ j : Fin n, G a b * R₁ i j a * Yx.ofLp j * Zx.ofLp b) := by
          have hp1 : G a b * (∑ i : Fin n, vx.ofLp i * dY i a) * Zx.ofLp b =
              ∑ i : Fin n, vx.ofLp i * (G a b * dY i a * Zx.ofLp b) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          have hp2 : G a b * (∑ i : Fin n, ∑ j : Fin n, vx.ofLp i * Yx.ofLp j * R₁ i j a) *
                Zx.ofLp b =
              ∑ i : Fin n, vx.ofLp i * ∑ j : Fin n, G a b * R₁ i j a * Yx.ofLp j * Zx.ofLp b := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [mul_add, add_mul, hp1, hp2, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        simp_rw [hpull_b]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      simp_rw [hpull_a]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      have hswap_ab (a : Fin n) :
          (∑ b : Fin n, (G a b * dY i a * Zx.ofLp b +
            ∑ j : Fin n, G a b * R₁ i j a * Yx.ofLp j * Zx.ofLp b)) =
          (∑ b : Fin n, G a b * dY i a * Zx.ofLp b) +
            ∑ b : Fin n, ∑ j : Fin n, G a b * R₁ i j a * Yx.ofLp j * Zx.ofLp b :=
        Finset.sum_add_distrib
      have hrhs_split :
          (∑ a : Fin n, ∑ b : Fin n,
            (G a b * dY i a * Zx.ofLp b + C₁ i a b * Yx.ofLp a * Zx.ofLp b)) =
          (∑ a : Fin n, ∑ b : Fin n, G a b * dY i a * Zx.ofLp b) +
            ∑ j : Fin n, ∑ b : Fin n, C₁ i j b * Yx.ofLp j * Zx.ofLp b := by
        simp_rw [Finset.sum_add_distrib]
      rw [hrhs_split]
      simp_rw [hswap_ab, Finset.sum_add_distrib]
      congr 1
      trans (∑ b : Fin n, ∑ j : Fin n, C₁ i j b * Yx.ofLp j * Zx.ofLp b)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc (∑ a : Fin n, G a b * R₁ i j a * Yx.ofLp j * Zx.ofLp b)
          _ = (∑ a : Fin n, G a b * R₁ i j a) * (Yx.ofLp j * Zx.ofLp b) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
          _ = C₁ i j b * Yx.ofLp j * Zx.ofLp b := by rw [hraise1 i j b]; ring
      · exact Finset.sum_comm
    have hrhs2 : (∑ a : Fin n, ∑ b : Fin n,
        G a b * Yx.ofLp a * ((∑ i : Fin n, vx.ofLp i * dZ i b) +
          ∑ i : Fin n, ∑ k : Fin n, vx.ofLp i * Zx.ofLp k * R₂ i k b)) =
        ∑ i : Fin n, vx.ofLp i * ∑ a : Fin n, ∑ b : Fin n,
          (G a b * Yx.ofLp a * dZ i b + C₂ i b a * Yx.ofLp a * Zx.ofLp b) := by
      have hpull_a (a : Fin n) :
          (∑ b : Fin n,
            G a b * Yx.ofLp a * ((∑ i : Fin n, vx.ofLp i * dZ i b) +
              ∑ i : Fin n, ∑ k : Fin n, vx.ofLp i * Zx.ofLp k * R₂ i k b)) =
          ∑ i : Fin n, vx.ofLp i * ∑ b : Fin n,
            (G a b * Yx.ofLp a * dZ i b +
              ∑ k : Fin n, G a b * R₂ i k b * Yx.ofLp a * Zx.ofLp k) := by
        have hpull_b (b : Fin n) :
            G a b * Yx.ofLp a * ((∑ i : Fin n, vx.ofLp i * dZ i b) +
              ∑ i : Fin n, ∑ k : Fin n, vx.ofLp i * Zx.ofLp k * R₂ i k b) =
            ∑ i : Fin n, vx.ofLp i *
              (G a b * Yx.ofLp a * dZ i b +
                ∑ k : Fin n, G a b * R₂ i k b * Yx.ofLp a * Zx.ofLp k) := by
          have hp1 : G a b * Yx.ofLp a * (∑ i : Fin n, vx.ofLp i * dZ i b) =
              ∑ i : Fin n, vx.ofLp i * (G a b * Yx.ofLp a * dZ i b) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          have hp2 : G a b * Yx.ofLp a *
                (∑ i : Fin n, ∑ k : Fin n, vx.ofLp i * Zx.ofLp k * R₂ i k b) =
              ∑ i : Fin n, vx.ofLp i *
                ∑ k : Fin n, G a b * R₂ i k b * Yx.ofLp a * Zx.ofLp k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
          rw [mul_add, hp1, hp2, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        simp_rw [hpull_b]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      simp_rw [hpull_a]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc (∑ b : Fin n, G a b * R₂ i k b * Yx.ofLp a * Zx.ofLp k)
        _ = (∑ b : Fin n, G a b * R₂ i k b) * (Yx.ofLp a * Zx.ofLp k) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        _ = C₂ i k a * Yx.ofLp a * Zx.ofLp k := by rw [hraise2 i k a]; ring
    rw [hrhs1, hrhs2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Levi-Civita connection bridge on open parameter domains**:
`openChristoffelConnection Θ (leviCivitaChristoffel2 g)` is a Levi-Civita connection of
`(openMatrixRiemannianMetric Θ g hg_smooth hg_pos).toNondegenerateMetric`, and agrees with
`CovariantDerivative.leviCivitaConnection (𝓡 n) Θ` (with the Riemannian metric installed via
`RiemannianBundle`) on all vector fields differentiable at `x`. -/
theorem isLeviCivitaConnection_openChristoffelConnection
    (Θ : Opens (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun θ ↦ g θ i j) (Θ : Set (EuclideanSpace ℝ (Fin n))))
    (hg_pos : ∀ θ ∈ Θ, (g θ).PosDef) :
    (openMatrixRiemannianMetric Θ g hg_smooth hg_pos).toNondegenerateMetric.IsLeviCivitaConnection
      (openChristoffelConnection Θ (leviCivitaChristoffel2 g)) := by
  let gM := (openMatrixRiemannianMetric Θ g hg_smooth hg_pos).toNondegenerateMetric
  have htors : (openChristoffelConnection Θ (leviCivitaChristoffel2 g)).IsTorsionFree := by
    rw [isTorsionFree_openChristoffelConnection_iff]
    intro x hx i j k
    have hij : (fun z ↦ g z j i) =ᶠ[𝓝 x] fun z ↦ g z i j := by
      filter_upwards [Θ.isOpen.mem_nhds hx] with z hz
      exact congrFun (congrFun (hg_pos z hz).isHermitian i) j
    simp only [leviCivitaChristoffel2_def, raiseChristoffel_def, leviCivitaChristoffel1_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coordPartial_congr (i := m) hij]; ring
  have hcomp : gM.IsMetricCompatible (openChristoffelConnection Θ (leviCivitaChristoffel2 g)) := by
    rw [← gM.areConjugateConnections_self_iff_isMetricCompatible]
    change gM.AreConjugateConnections
      (openChristoffelConnection Θ (raiseChristoffel g (leviCivitaChristoffel1 g)))
      (openChristoffelConnection Θ (raiseChristoffel g (leviCivitaChristoffel1 g)))
    rw [areConjugateConnections_openChristoffelConnection_iff]
    intro x hx i j k
    have hjk : (fun z ↦ g z k j) =ᶠ[𝓝 x] fun z ↦ g z j k := by
      filter_upwards [Θ.isOpen.mem_nhds hx] with z hz
      exact congrFun (congrFun (hg_pos z hz).isHermitian j) k
    rw [leviCivitaChristoffel1_def, leviCivitaChristoffel1_def,
      coordPartial_congr (i := i) hjk]
    ring
  exact ⟨hcomp, (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mp htors⟩

/-- Agreement of `openChristoffelConnection Θ (leviCivitaChristoffel2 g)` with Mathlib's
`CovariantDerivative.leviCivitaConnection (𝓡 n) Θ` on differentiable vector fields when
`openMatrixRiemannianMetric Θ g hg_smooth hg_pos` is installed as the `RiemannianBundle` metric. -/
theorem openChristoffelConnection_eq_leviCivitaConnection
    (Θ : Opens (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun θ ↦ g θ i j) (Θ : Set (EuclideanSpace ℝ (Fin n))))
    (hg_pos : ∀ θ ∈ Θ, (g θ).PosDef)
    {Y : Π x : Θ, TangentSpace (𝓡 n) x} {x : Θ} (hY : MDiffAt (T% Y) x) :
    let gR := openMatrixRiemannianMetric Θ g hg_smooth hg_pos
    let _ : RiemannianBundle (fun y : Θ ↦ TangentSpace (𝓡 n) y) := ⟨gR.toRiemannianMetric⟩
    openChristoffelConnection Θ (leviCivitaChristoffel2 g) Y x =
      CovariantDerivative.leviCivitaConnection (𝓡 n) Θ Y x := by
  intro gR _
  have _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : Θ ↦ TangentSpace (𝓡 n) y) := ⟨gR.inner, gR.contMDiff, fun _ _ _ ↦ rfl⟩
  have hLC1 := isLeviCivitaConnection_openChristoffelConnection Θ g hg_smooth hg_pos
  have hLC2 : gR.toNondegenerateMetric.IsLeviCivitaConnection
      (CovariantDerivative.leviCivitaConnection (𝓡 n) Θ) := by
    rw [gR.toNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner
      (fun y v w ↦ gR.toNondegenerateMetric_apply y v w)]
    exact CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (𝓡 n)
  ext v
  exact hLC1.uniqueness hLC2 hY v

end OpenDomainGeometry

end Papers.arxiv_2506_12028

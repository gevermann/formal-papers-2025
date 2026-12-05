module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajavardhan Talashila, "Uniqueness Theorem:
   With Normal Components Specified on External Spherical Surface", arXiv:2512.18486 (v1),
   https://arxiv.org/abs/2512.18486v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Electromagnetism.Basic
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import PaperLib.Analysis.LipschitzMaxwellRegularity.SurfaceGaussGreen
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Punctured Spherical Gauss--Green Theorem and Complex Poynting Flux Calculus

This module establishes the complex three-dimensional Gauss--Green divergence theorem, punctured
spherical domain geometry, and complex Poynting vector boundary calculus on punctured spherical
volumes $V = B(0, r_0) \setminus \bigcup_{j \in S} \overline{V_j} \subset \mathbb{R}^3$ bounded
externally by $S_e = \partial B(0, r_0)$ and internally by disjoint obstacle surfaces
$S_i = \bigcup_{j \in S} \partial V_j$. Where the prose of `arXiv:2512.18486v1` leaves internal
obstacle boundary regularity implicit, obstacles are modeled via `IsGaussGreenBoundaryDomain` and
instantiated on open Euclidean balls and bounded $C^{2,0}$ domains.

## Main declarations

* Coordinate bridge and complex Gauss--Green theorem: `Papers.arxiv_2512_18486.vec3RToEuclid3`,
  `Papers.arxiv_2512_18486.euclid3ToVec3R`,
  `Papers.arxiv_2512_18486.setIntegral_vec3RToEuclid3_preimage`,
  `Papers.arxiv_2512_18486.complex_gaussGreen_of_isGaussGreenBoundaryDomain`.
* Punctured spherical geometry and divergence theorem:
  `Papers.arxiv_2512_18486.puncturedSphericalVolume`,
  `Papers.arxiv_2512_18486.puncturedSphericalVolumeR`,
  `Papers.arxiv_2512_18486.IsPuncturedSphericalDomain`,
  `Papers.arxiv_2512_18486.exists_isGaussGreenBoundaryDomain_of_hasCkHolderBoundary`,
  `Papers.arxiv_2512_18486.isPuncturedSphericalDomain_twoBalls`,
  `Papers.arxiv_2512_18486.integral_div3DC_puncturedSphericalVolume`.
* Complex Poynting calculus and tangential boundary flux vanishing:
  `Papers.arxiv_2512_18486.complexPoyntingVector`,
  `Papers.arxiv_2512_18486.div3DC_complexPoyntingVector`,
  `Papers.arxiv_2512_18486.re_div3DC_complexPoyntingVector_of_maxwell`,
  `Papers.arxiv_2512_18486.TangentialComponent`,
  `Papers.arxiv_2512_18486.MatchesTangentialOn`, `Papers.arxiv_2512_18486.IsPECBoundaryOn`,
  `Papers.arxiv_2512_18486.boundaryPoyntingFlux`,
  `Papers.arxiv_2512_18486.boundaryPoyntingFlux_sub_eq_zero`.

## Source correspondence

Corresponds to `Unique_J_Sphere.tex` (`arXiv:2512.18486v1`):
* `\label{fig:Volume-description}` (lines 301--307, 320--324): `puncturedSphericalVolume`,
  `IsPuncturedSphericalDomain`, `integral_div3DC_puncturedSphericalVolume`.
* `\label{sec:Uniqueness-conventional}` (lines 119--137): `complexPoyntingVector`,
  `div3DC_complexPoyntingVector`, `re_div3DC_complexPoyntingVector_of_maxwell`,
  `MatchesTangentialOn`, `IsPECBoundaryOn`, `boundaryPoyntingFlux_sub_eq_zero`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_18486

open Electromagnetism Filter Metric Set
open MeasureTheory hiding Vec3C
open scoped ContDiff InnerProductSpace Matrix Topology

/-! ### Euclidean-Coordinate Bridge and Complex Gauss--Green Theorem -/

/-- Canonical coordinate identification $\mathbb{R}^3 \to \mathrm{EuclideanSpace}\,\mathbb{R}\,
(\mathrm{Fin}\,3)$. -/
def vec3RToEuclid3 (x : Vec3R) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 x
lemma vec3RToEuclid3_def (x : Vec3R) : vec3RToEuclid3 x = WithLp.toLp 2 x := by rfl
@[simp] lemma vec3RToEuclid3_apply (x : Vec3R) (i : Fin 3) : vec3RToEuclid3 x i = x i := by rfl

/-- Canonical coordinate extraction $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,3) \to
\mathbb{R}^3$. -/
def euclid3ToVec3R (x : EuclideanSpace ℝ (Fin 3)) : Vec3R := x.ofLp
lemma euclid3ToVec3R_def (x : EuclideanSpace ℝ (Fin 3)) : euclid3ToVec3R x = x.ofLp := by rfl
@[simp] lemma euclid3ToVec3R_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    euclid3ToVec3R x i = x i := by rfl
@[simp] lemma euclid3ToVec3R_vec3RToEuclid3 (x : Vec3R) :
    euclid3ToVec3R (vec3RToEuclid3 x) = x := by rfl
@[simp] lemma vec3RToEuclid3_euclid3ToVec3R (x : EuclideanSpace ℝ (Fin 3)) :
    vec3RToEuclid3 (euclid3ToVec3R x) = x := by rfl

/-- Compatibility between the `EuclideanSpace` norm and `Electromagnetism.euclidNormR`. -/
@[simp] theorem norm_vec3RToEuclid3 (x : Vec3R) : ‖vec3RToEuclid3 x‖ = euclidNormR x := by
  rw [EuclideanSpace.norm_eq, euclidNormR_def, normSqR_eq_sum_sq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

/-- Compatibility between `Electromagnetism.euclidNormR` and the `EuclideanSpace` norm. -/
@[simp] theorem euclidNormR_euclid3ToVec3R (x : EuclideanSpace ℝ (Fin 3)) :
    euclidNormR (euclid3ToVec3R x) = ‖x‖ := by
  rw [← norm_vec3RToEuclid3, vec3RToEuclid3_euclid3ToVec3R]

/-- Membership on the centered Euclidean sphere in terms of `euclidNormR`. -/
theorem mem_sphere_zero_iff_euclidNormR {x : EuclideanSpace ℝ (Fin 3)} {r₀ : ℝ} :
    x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) r₀ ↔ euclidNormR (euclid3ToVec3R x) = r₀ := by
  rw [mem_sphere_zero_iff_norm, euclidNormR_euclid3ToVec3R]

/-- The outward normal of `ballGaussGreenBundle3 0 r₀` agrees in coordinates with
`Electromagnetism.unitRadialNormal`. -/
theorem euclid3ToVec3R_ballGaussGreenBundle3_outwardNormal_zero (r₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    euclid3ToVec3R ((ballGaussGreenBundle3 0 r₀).outwardNormal x) =
      unitRadialNormal (euclid3ToVec3R x) := by
  ext i
  rw [euclid3ToVec3R_apply, ballGaussGreenBundle3_outwardNormal]
  dsimp only
  rw [sub_zero, PiLp.smul_apply, unitRadialNormal_def, Pi.smul_apply, euclidNormR_euclid3ToVec3R,
    euclid3ToVec3R_apply]

private def realPartEuclidField (F : Vec3R → Vec3C) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ (F x.ofLp i).re

private def imagPartEuclidField (F : Vec3R → Vec3C) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ (F x.ofLp i).im

private lemma contDiff_realPartEuclidField {F : Vec3R → Vec3C} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (realPartEuclidField F) := by
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] Vec3R := EuclideanSpace.equiv (Fin 3) ℝ
  let pRe : Vec3C →L[ℝ] Vec3R := ContinuousLinearMap.pi fun i ↦
    Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) i)
  exact e.symm.contDiff.comp (pRe.contDiff.comp (hF.comp e.contDiff))

private lemma contDiff_imagPartEuclidField {F : Vec3R → Vec3C} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (imagPartEuclidField F) := by
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] Vec3R := EuclideanSpace.equiv (Fin 3) ℝ
  let pIm : Vec3C →L[ℝ] Vec3R := ContinuousLinearMap.pi fun i ↦
    Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) i)
  exact e.symm.contDiff.comp (pIm.contDiff.comp (hF.comp e.contDiff))

private lemma div3DC_eq_fderivDivergence_re_add_im {F : Vec3R → Vec3C} (hF : ContDiff ℝ 1 F)
    (x : EuclideanSpace ℝ (Fin 3)) :
    div3DC F (euclid3ToVec3R x) =
      (fderivDivergence (realPartEuclidField F) x : ℂ) +
        Complex.I * (fderivDivergence (imagPartEuclidField F) x : ℂ) := by
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] Vec3R := EuclideanSpace.equiv (Fin 3) ℝ
  have hFd : DifferentiableAt ℝ F (e x) := hF.differentiable one_ne_zero (e x)
  rw [div3DC_def, euclid3ToVec3R_def, fderivDivergence_apply, fderivDivergence_apply,
    Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : Vec3C →L[ℝ] ℂ := ContinuousLinearMap.proj j
  have hFj : HasFDerivAt (fun y ↦ F y j) (pj.comp (fderiv ℝ F (e x))) (e x) :=
    pj.hasFDerivAt.comp (e x) hFd.hasFDerivAt
  have hRe : HasFDerivAt (fun z ↦ realPartEuclidField F z j)
      (Complex.reCLM.comp ((pj.comp (fderiv ℝ F (e x))).comp e.toContinuousLinearMap)) x :=
    Complex.reCLM.hasFDerivAt.comp x (hFj.comp x e.hasFDerivAt)
  have hIm : HasFDerivAt (fun z ↦ imagPartEuclidField F z j)
      (Complex.imCLM.comp ((pj.comp (fderiv ℝ F (e x))).comp e.toContinuousLinearMap)) x :=
    Complex.imCLM.hasFDerivAt.comp x (hFj.comp x e.hasFDerivAt)
  have hsingle : e (EuclideanSpace.single j 1) = stdBasisR j := by
    ext k; simp [e, stdBasisR_apply, eq_comm]
  rw [show x.ofLp = e x from rfl, hRe.fderiv, hIm.fderiv, partialDerivC_def, hFj.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hsingle,
    Complex.reCLM_apply, Complex.imCLM_apply]
  rw [mul_comm Complex.I]; exact (Complex.re_add_im _).symm

private lemma continuous_div3DC {F : Vec3R → Vec3C} (hF : ContDiff ℝ 1 F) :
    Continuous (div3DC F) := by
  have hfn : div3DC F = fun y ↦ ∑ j : Fin 3, fderiv ℝ (fun z ↦ F z j) y (stdBasisR j) := by
    ext y; rfl
  rw [hfn]; refine continuous_finsetSum _ fun j _ ↦ ?_
  exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).contDiff.comp
    hF).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma dotProduct_outwardNormal_eq_re_add_im (F : Vec3R → Vec3C)
    (ν x : EuclideanSpace ℝ (Fin 3)) :
    realToComplexVec (euclid3ToVec3R ν) ⬝ᵥ F (euclid3ToVec3R x) =
      (⟪realPartEuclidField F x, ν⟫_ℝ : ℂ) +
        Complex.I * (⟪imagPartEuclidField F x, ν⟫_ℝ : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_three, realToComplexVec_apply,
    euclid3ToVec3R_def, realPartEuclidField, imagPartEuclidField, Complex.ofReal_add,
    Complex.ofReal_mul]
  apply Complex.ext <;> simp

/-- Change-of-variables identity equating a Lebesgue set integral on `Vec3R` with that on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem setIntegral_vec3RToEuclid3_preimage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (g : Vec3R → E) :
    (∫ y in {y : Vec3R | vec3RToEuclid3 y ∈ Ω}, g y) = ∫ x in Ω, g (euclid3ToVec3R x) := by
  let me : Vec3R ≃ᵐ EuclideanSpace ℝ (Fin 3) := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hmp : MeasurePreserving me volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  exact hmp.setIntegral_preimage_emb me.measurableEmbedding (g ∘ euclid3ToVec3R) Ω

/-- **Complex Gauss--Green divergence theorem** on any domain carrying an
`IsGaussGreenBoundaryDomain` structure: for every $C^1$ complex vector field
$F : \mathbb{R}^3 \to \mathbb{C}^3$, the volume integral of $\nabla \cdot F$ equals the boundary
flux integral of $\nu \cdot F$. -/
theorem complex_gaussGreen_of_isGaussGreenBoundaryDomain
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {D : GaussGreenBundle 3}
    (hGG : IsGaussGreenBoundaryDomain Ω D) {F : Vec3R → Vec3C} (hF : ContDiff ℝ 1 F) :
    IntegrableOn (fun x ↦ div3DC F (euclid3ToVec3R x)) Ω volume ∧
    IntegrableOn (fun x ↦
      realToComplexVec (euclid3ToVec3R (D.outwardNormal x)) ⬝ᵥ F (euclid3ToVec3R x))
      (frontier Ω) D.boundaryMeasure ∧
    (∫ x in Ω, div3DC F (euclid3ToVec3R x)) =
      ∫ x in frontier Ω,
        realToComplexVec (euclid3ToVec3R (D.outwardNormal x)) ⬝ᵥ F (euclid3ToVec3R x)
          ∂D.boundaryMeasure := by
  rcases (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.2.2.2.2 _
    (contDiff_realPartEuclidField hF) with ⟨hdivRe, hbdRe, hggRe⟩
  rcases (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.2.2.2.2 _
    (contDiff_imagPartEuclidField hF) with ⟨hdivIm, hbdIm, hggIm⟩
  have hint_div : IntegrableOn (fun x ↦ div3DC F (euclid3ToVec3R x)) Ω volume := by
    rw [funext (div3DC_eq_fderivDivergence_re_add_im hF)]
    exact hdivRe.ofReal.add (hdivIm.ofReal.const_mul Complex.I)
  have hint_bd : IntegrableOn (fun x ↦
      realToComplexVec (euclid3ToVec3R (D.outwardNormal x)) ⬝ᵥ F (euclid3ToVec3R x))
      (frontier Ω) D.boundaryMeasure := by
    rw [funext fun x ↦ dotProduct_outwardNormal_eq_re_add_im F (D.outwardNormal x) x]
    exact hbdRe.ofReal.add (hbdIm.ofReal.const_mul Complex.I)
  refine ⟨hint_div, hint_bd, Complex.ext ?_ ?_⟩
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_div.integrable,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_bd.integrable]
    simpa [div3DC_eq_fderivDivergence_re_add_im hF, dotProduct_outwardNormal_eq_re_add_im]
      using hggRe
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_div.integrable,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_bd.integrable]
    simpa [div3DC_eq_fderivDivergence_re_add_im hF, dotProduct_outwardNormal_eq_re_add_im]
      using hggIm

/-! ### Punctured Spherical Volume Geometry and Divergence Theorem -/

/-- Punctured spherical volume $V = B(0, r_0) \setminus \bigcup_{j \in S} \overline{V_j}$ in
`EuclideanSpace ℝ (Fin 3)`. -/
def puncturedSphericalVolume (r₀ : ℝ) {ι : Type*} (S : Finset ι)
    (holes : ι → Set (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ball 0 r₀ \ ⋃ j ∈ S, closure (holes j)
lemma puncturedSphericalVolume_def (r₀ : ℝ) {ι : Type*} (S : Finset ι)
    (holes : ι → Set (EuclideanSpace ℝ (Fin 3))) :
    puncturedSphericalVolume r₀ S holes = ball 0 r₀ \ ⋃ j ∈ S, closure (holes j) := by rfl
@[simp] lemma mem_puncturedSphericalVolume {r₀ : ℝ} {ι : Type*} {S : Finset ι}
    {holes : ι → Set (EuclideanSpace ℝ (Fin 3))} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ puncturedSphericalVolume r₀ S holes ↔
      x ∈ ball 0 r₀ ∧ ∀ j ∈ S, x ∉ closure (holes j) := by simp [puncturedSphericalVolume]

/-- Coordinate representation of `puncturedSphericalVolume` as a subset of `Vec3R`. -/
def puncturedSphericalVolumeR (r₀ : ℝ) {ι : Type*} (S : Finset ι)
    (holes : ι → Set (EuclideanSpace ℝ (Fin 3))) : Set Vec3R :=
  {y : Vec3R | vec3RToEuclid3 y ∈ puncturedSphericalVolume r₀ S holes}
lemma puncturedSphericalVolumeR_def (r₀ : ℝ) {ι : Type*} (S : Finset ι)
    (holes : ι → Set (EuclideanSpace ℝ (Fin 3))) :
    puncturedSphericalVolumeR r₀ S holes =
      {y : Vec3R | vec3RToEuclid3 y ∈ puncturedSphericalVolume r₀ S holes} := by rfl
@[simp] lemma mem_puncturedSphericalVolumeR {r₀ : ℝ} {ι : Type*} {S : Finset ι}
    {holes : ι → Set (EuclideanSpace ℝ (Fin 3))} {y : Vec3R} :
    y ∈ puncturedSphericalVolumeR r₀ S holes ↔
      vec3RToEuclid3 y ∈ puncturedSphericalVolume r₀ S holes := by rfl

/-- Every punctured spherical volume $B(0, r_0) \setminus \bigcup_{j \in S} \overline{V_j}$ is
open in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_puncturedSphericalVolume (r₀ : ℝ) {ι : Type*} (S : Finset ι)
    (holes : ι → Set (EuclideanSpace ℝ (Fin 3))) :
    IsOpen (puncturedSphericalVolume r₀ S holes) :=
  isOpen_ball.sdiff (S.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure)

/-- Every `puncturedSphericalVolumeR` is open in `Vec3R`. -/
theorem isOpen_puncturedSphericalVolumeR (r₀ : ℝ) {ι : Type*} (S : Finset ι)
    (holes : ι → Set (EuclideanSpace ℝ (Fin 3))) :
    IsOpen (puncturedSphericalVolumeR r₀ S holes) :=
  (isOpen_puncturedSphericalVolume r₀ S holes).preimage
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous

/-- Geometric regularity predicate for a punctured spherical domain
$V = B(0, r_0) \setminus \bigcup_{j \in S} \overline{V_j}$: $r_0 > 0$, each obstacle $V_j$
($j \in S$) is an open `IsGaussGreenBoundaryDomain` with Lebesgue-null boundary strictly contained
in $B(0, r_0)$, and the obstacle closures $\overline{V_j}$ are pairwise disjoint. -/
def IsPuncturedSphericalDomain (r₀ : ℝ) {ι : Type*} (S : Finset ι)
    (holes : ι → Set (EuclideanSpace ℝ (Fin 3))) (holeBundles : ι → GaussGreenBundle 3) : Prop :=
  0 < r₀ ∧
  (∀ j ∈ S, IsOpen (holes j) ∧ IsGaussGreenBoundaryDomain (holes j) (holeBundles j) ∧
    volume (frontier (holes j)) = 0 ∧
    closure (holes j) ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) r₀) ∧
  (S : Set ι).PairwiseDisjoint (fun j ↦ closure (holes j))

lemma isPuncturedSphericalDomain_def (r₀ : ℝ) {ι : Type*} (S : Finset ι)
    (holes : ι → Set (EuclideanSpace ℝ (Fin 3))) (holeBundles : ι → GaussGreenBundle 3) :
    IsPuncturedSphericalDomain r₀ S holes holeBundles ↔
      0 < r₀ ∧
      (∀ j ∈ S, IsOpen (holes j) ∧ IsGaussGreenBoundaryDomain (holes j) (holeBundles j) ∧
        volume (frontier (holes j)) = 0 ∧
        closure (holes j) ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) r₀) ∧
      (S : Set ι).PairwiseDisjoint (fun j ↦ closure (holes j)) := by rfl

@[simp] lemma isPuncturedSphericalDomain_iff {r₀ : ℝ} {ι : Type*} {S : Finset ι}
    {holes : ι → Set (EuclideanSpace ℝ (Fin 3))} {holeBundles : ι → GaussGreenBundle 3} :
    IsPuncturedSphericalDomain r₀ S holes holeBundles ↔
      0 < r₀ ∧
      (∀ j ∈ S, IsOpen (holes j) ∧ IsGaussGreenBoundaryDomain (holes j) (holeBundles j) ∧
        volume (frontier (holes j)) = 0 ∧
        closure (holes j) ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) r₀) ∧
      (S : Set ι).PairwiseDisjoint (fun j ↦ closure (holes j)) := by rfl

/-- Any bounded open domain $\Omega_1 \subset \mathbb{R}^3$ with uniformly $C^{2,0}$ boundary
admits a canonical `GaussGreenBundle 3` satisfying `IsGaussGreenBoundaryDomain`. -/
theorem exists_isGaussGreenBoundaryDomain_of_hasCkHolderBoundary
    {Ω₁ : Set (EuclideanSpace ℝ (Fin 3))} {rChart MChart : ℝ}
    (hbdd : Bornology.IsBounded Ω₁) (hC2 : HasCkHolderBoundary 2 0 rChart MChart Ω₁) :
    ∃ D : GaussGreenBundle 3, IsGaussGreenBoundaryDomain Ω₁ D := by
  obtain ⟨ν, hν_cd, _, hν_unit, hν_gg⟩ := exists_contDiff_outwardNormal_and_gaussGreen hbdd hC2
  let σ : Measure (EuclideanSpace ℝ (Fin 3)) := (μHE[2] : Measure _).restrict (frontier Ω₁)
  have hfin : IsFiniteMeasure σ := ⟨by
    rw [Measure.restrict_apply_univ, Measure.euclideanHausdorffMeasure_lt_top_iff]
    exact hausdorffMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
      (isBoundedLipschitzDomain_iff.mpr ⟨hbdd, rChart, MChart, hC2.hasLipschitzBoundary⟩)⟩
  have hcompl : σ (frontier Ω₁)ᶜ = 0 := by
    rw [Measure.restrict_apply isClosed_frontier.measurableSet.compl, compl_inter_self,
      measure_empty]
  have hK : IsCompact (frontier Ω₁) := isCompact_of_isClosed_isBounded isClosed_frontier
    (hbdd.closure.subset frontier_subset_closure)
  refine ⟨⟨Ω₁, frontier Ω₁, volume, σ, ν⟩, isGaussGreenBoundaryDomain_iff.mpr
    ⟨rfl, rfl, rfl, hfin, hcompl, hν_cd.continuous.measurable, hν_unit, fun F hF ↦ ?_⟩⟩
  have hdiv_cont : Continuous (fderivDivergence F) := by
    rw [fderivDivergence_def]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact (((EuclideanSpace.proj j).contDiff.comp hF).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  have hflux_cont : Continuous (fun x ↦ ⟪F x, ν x⟫_ℝ) := hF.continuous.inner hν_cd.continuous
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hflux_cont.continuousOn
  have hae : ∀ᵐ x ∂σ, x ∈ frontier Ω₁ := by rw [ae_iff]; exact hcompl
  refine ⟨(hdiv_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hR,
    ?_, ?_⟩
  · rw [IntegrableOn, Measure.restrict_restrict_of_subset subset_rfl]
    exact Integrable.mono' (integrable_const C) hflux_cont.aestronglyMeasurable (hae.mono hC)
  · rw [Measure.restrict_restrict_of_subset subset_rfl]
    exact hν_gg F hF

/-- Any unpunctured open ball $B(0, r_0)$ ($r_0 > 0$) satisfies `IsPuncturedSphericalDomain` with
$S = \emptyset$. -/
theorem isPuncturedSphericalDomain_empty {r₀ : ℝ} (hr₀ : 0 < r₀) {ι : Type*}
    (holes : ι → Set (EuclideanSpace ℝ (Fin 3))) (holeBundles : ι → GaussGreenBundle 3) :
    IsPuncturedSphericalDomain r₀ (∅ : Finset ι) holes holeBundles :=
  isPuncturedSphericalDomain_iff.mpr ⟨hr₀, fun _ hj ↦ absurd hj (Finset.notMem_empty _), by simp⟩

/-- Any family of pairwise-disjoint closed Euclidean balls strictly inside $B(0, r_0)$ yields a
punctured spherical domain satisfying `IsPuncturedSphericalDomain`. -/
theorem isPuncturedSphericalDomain_balls {r₀ : ℝ} (hr₀ : 0 < r₀) {ι : Type*}
    (S : Finset ι) (centers : ι → EuclideanSpace ℝ (Fin 3)) (radii : ι → ℝ)
    (hradii : ∀ j ∈ S, 0 < radii j) (hsub : ∀ j ∈ S, ‖centers j‖ + radii j < r₀)
    (hdisj : (S : Set ι).PairwiseDisjoint (fun j ↦ closedBall (centers j) (radii j))) :
    IsPuncturedSphericalDomain r₀ S (fun j ↦ ball (centers j) (radii j))
      (fun j ↦ ballGaussGreenBundle3 (centers j) (radii j)) := by
  rw [isPuncturedSphericalDomain_iff]
  refine ⟨hr₀, fun j hj ↦ ?_, fun i hi j hj hij ↦ ?_⟩
  · have hrj : 0 < radii j := hradii j hj
    refine ⟨isOpen_ball, isGaussGreenBoundaryDomain_ball3 (centers j) hrj, ?_, ?_⟩
    · rw [frontier_ball (centers j) hrj.ne']
      exact volume.addHaar_sphere (centers j) (radii j)
    · rw [closure_ball (centers j) hrj.ne']
      intro x hx
      rw [mem_closedBall, dist_eq_norm] at hx
      rw [mem_ball_zero_iff]
      calc ‖x‖ = ‖(x - centers j) + centers j‖ := by abel_nf
        _ ≤ ‖x - centers j‖ + ‖centers j‖ := norm_add_le _ _
        _ ≤ radii j + ‖centers j‖ := add_le_add hx le_rfl
        _ < r₀ := by linarith [hsub j hj]
  · dsimp only [Function.onFun]
    rw [closure_ball (centers i) (hradii i hi).ne', closure_ball (centers j) (hradii j hj).ne']
    exact hdisj hi hj hij

/-- Concrete two-obstacle punctured spherical domain witness ($V_1, V_2 \subset B(0, r_0)$) with
nonempty interior $0 \in V$. -/
theorem isPuncturedSphericalDomain_twoBalls {r₀ : ℝ} (hr₀ : 0 < r₀) :
    let c : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![-(r₀ / 2) • EuclideanSpace.single 0 1, (r₀ / 2) • EuclideanSpace.single 0 1]
    let R : Fin 2 → ℝ := fun _ ↦ r₀ / 4
    IsPuncturedSphericalDomain r₀ Finset.univ (fun j ↦ ball (c j) (R j))
      (fun j ↦ ballGaussGreenBundle3 (c j) (R j)) ∧
      (0 : Vec3R) ∈ puncturedSphericalVolumeR r₀ Finset.univ (fun j ↦ ball (c j) (R j)) := by
  intro c R
  have he_norm : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simp [PiLp.norm_single]
  have hc_norm : ∀ j : Fin 2, ‖c j‖ = r₀ / 2 := fun j ↦ by
    fin_cases j <;> simp [c, norm_smul, he_norm, abs_of_pos hr₀]
  refine ⟨isPuncturedSphericalDomain_balls hr₀ Finset.univ c R
    (fun _ _ ↦ by dsimp [R]; positivity) (fun j _ ↦ by rw [hc_norm j]; dsimp [R]; linarith) ?_,
    ?_⟩
  · intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rw [mem_closedBall] at hxi hxj
    have hcdist : dist (c i) (c j) = r₀ := by
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hij ⊢
      · exact absurd rfl hij
      · have hdiff : c 0 - c 1 = (-r₀) • EuclideanSpace.single 0 1 := by
          ext k; by_cases hk : k = 0 <;> simp [c, hk]; ring
        rw [dist_eq_norm, hdiff, norm_smul, he_norm, Real.norm_eq_abs, abs_neg, abs_of_pos hr₀,
          mul_one]
      · have hdiff : c 1 - c 0 = r₀ • EuclideanSpace.single 0 1 := by
          ext k; by_cases hk : k = 0 <;> simp [c, hk]
        rw [dist_eq_norm, hdiff, norm_smul, he_norm, Real.norm_eq_abs, abs_of_pos hr₀, mul_one]
      · exact absurd rfl hij
    have htri := dist_triangle (c i) x (c j)
    rw [dist_comm (c i) x] at htri
    dsimp [R] at hxi hxj; linarith
  · have hv0 : vec3RToEuclid3 0 = 0 := by ext i; simp
    rw [mem_puncturedSphericalVolumeR, hv0, mem_puncturedSphericalVolume]
    refine ⟨mem_ball_self hr₀, fun j _ hj ↦ ?_⟩
    rw [closure_ball (c j) (by dsimp [R]; positivity), mem_closedBall, dist_zero_left,
      hc_norm j] at hj
    dsimp [R] at hj; linarith

/-- **Punctured spherical divergence theorem**: for any punctured spherical domain
$V = B(0, r_0) \setminus \bigcup_{j \in S} \overline{V_j}$ satisfying `IsPuncturedSphericalDomain`
and any $C^1$ complex vector field $F : \mathbb{R}^3 \to \mathbb{C}^3$, the volume integral of
$\nabla \cdot F$ over $V$ equals the outward spherical flux across $\partial B(0, r_0)$ minus the
sum of outward hole fluxes across $\partial V_j$. -/
theorem integral_div3DC_puncturedSphericalVolume {r₀ : ℝ} {ι : Type*} {S : Finset ι}
    {holes : ι → Set (EuclideanSpace ℝ (Fin 3))} {holeBundles : ι → GaussGreenBundle 3}
    (hV : IsPuncturedSphericalDomain r₀ S holes holeBundles)
    {F : Vec3R → Vec3C} (hF : ContDiff ℝ 1 F) :
    (∫ x in puncturedSphericalVolume r₀ S holes, div3DC F (euclid3ToVec3R x)) =
      (∫ x in frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀),
        realToComplexVec (unitRadialNormal (euclid3ToVec3R x)) ⬝ᵥ F (euclid3ToVec3R x)
          ∂(ballGaussGreenBundle3 0 r₀).boundaryMeasure) -
      ∑ j ∈ S, ∫ x in frontier (holes j),
        realToComplexVec (euclid3ToVec3R ((holeBundles j).outwardNormal x)) ⬝ᵥ
          F (euclid3ToVec3R x) ∂(holeBundles j).boundaryMeasure := by
  rcases isPuncturedSphericalDomain_iff.mp hV with ⟨hr₀, hholes, hdisj⟩
  let g : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ div3DC F (euclid3ToVec3R x)
  have hg_ball : IntegrableOn g (ball 0 r₀) volume :=
    (((continuous_div3DC hF).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 r₀)).mono_set ball_subset_closedBall
  let U : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ j ∈ S, closure (holes j)
  have hU_meas : MeasurableSet U :=
    (S.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure).measurableSet
  have hU_sub : U ⊆ ball 0 r₀ := iUnion₂_subset fun j hj ↦ (hholes j hj).2.2.2
  let V := puncturedSphericalVolume r₀ S holes
  have hsplit : (∫ x in ball 0 r₀, g x) = (∫ x in V, g x) + ∫ x in U, g x := by
    conv_lhs => rw [← sdiff_union_of_subset hU_sub]
    exact setIntegral_union disjoint_sdiff_left hU_meas (hg_ball.mono_set sdiff_subset)
      (hg_ball.mono_set hU_sub)
  have hU_sum : (∫ x in U, g x) = ∑ j ∈ S, ∫ x in closure (holes j), g x :=
    integral_biUnion_finset S (fun _ _ ↦ isClosed_closure.measurableSet) hdisj
      (fun j hj ↦ hg_ball.mono_set (hholes j hj).2.2.2)
  have hcl_eq : ∀ j ∈ S, (∫ x in closure (holes j), g x) = ∫ x in holes j, g x := fun j hj ↦ by
    rcases hholes j hj with ⟨hopen, _, hfr_null, _⟩
    exact setIntegral_congr_set (ae_eq_set.mpr ⟨by simpa [hopen.frontier_eq] using hfr_null,
      measure_mono_null (fun x hx ↦ absurd (subset_closure hx.1) hx.2) measure_empty⟩)
  have hhole_gg : ∀ j ∈ S, (∫ x in holes j, g x) =
      ∫ x in frontier (holes j),
        realToComplexVec (euclid3ToVec3R ((holeBundles j).outwardNormal x)) ⬝ᵥ
          F (euclid3ToVec3R x) ∂(holeBundles j).boundaryMeasure :=
    fun j hj ↦ (complex_gaussGreen_of_isGaussGreenBoundaryDomain (hholes j hj).2.1 hF).2.2
  have hball_gg :=
    (complex_gaussGreen_of_isGaussGreenBoundaryDomain (isGaussGreenBoundaryDomain_ball3 0 hr₀)
      hF).2.2
  simp_rw [euclid3ToVec3R_ballGaussGreenBundle3_outwardNormal_zero] at hball_gg
  have hsum_eq : (∫ x in U, g x) = ∑ j ∈ S, ∫ x in frontier (holes j),
      realToComplexVec (euclid3ToVec3R ((holeBundles j).outwardNormal x)) ⬝ᵥ
        F (euclid3ToVec3R x) ∂(holeBundles j).boundaryMeasure := by
    rw [hU_sum]; exact Finset.sum_congr rfl fun j hj ↦ (hcl_eq j hj).trans (hhole_gg j hj)
  exact eq_sub_of_add_eq (by rw [← hball_gg, ← hsum_eq, ← hsplit])

/-! ### Complex Poynting Vector Calculus and Boundary Flux Vanishing -/

/-- Complex Poynting vector field $S(x) = E(x) \times \overline{H(x)}$. -/
def complexPoyntingVector (E H : Vec3R → Vec3C) (x : Vec3R) : Vec3C := E x ⨯₃ star (H x)
lemma complexPoyntingVector_def (E H : Vec3R → Vec3C) (x : Vec3R) :
    complexPoyntingVector E H x = E x ⨯₃ star (H x) := by rfl
@[simp] lemma complexPoyntingVector_apply (E H : Vec3R → Vec3C) (x : Vec3R) :
    complexPoyntingVector E H x = E x ⨯₃ star (H x) := by rfl

/-- Smoothness of `complexPoyntingVector E H` for $C^1$ electric and magnetic fields. -/
theorem contDiff_complexPoyntingVector {E H : Vec3R → Vec3C}
    (hE : ContDiff ℝ 1 E) (hH : ContDiff ℝ 1 H) :
    ContDiff ℝ 1 (complexPoyntingVector E H) := by
  have hEi : ∀ i : Fin 3, ContDiff ℝ 1 (fun x ↦ E x i) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) i).contDiff.comp hE
  have hHi : ∀ i : Fin 3, ContDiff ℝ 1 (fun x ↦ star (H x i)) := fun i ↦
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) i).contDiff.comp hH)
  rw [contDiff_pi]; intro i; fin_cases i
  · exact ((hEi 1).mul (hHi 2)).sub ((hEi 2).mul (hHi 1))
  · exact ((hEi 2).mul (hHi 0)).sub ((hEi 0).mul (hHi 2))
  · exact ((hEi 0).mul (hHi 1)).sub ((hEi 1).mul (hHi 0))

private lemma partialDerivC_star {f : Vec3R → ℂ} {x : Vec3R} (hf : DifferentiableAt ℝ f x)
    (i : Fin 3) :
    partialDerivC i (fun y ↦ star (f y)) x = star (partialDerivC i f x) := by
  have hc : HasFDerivAt (fun y ↦ Complex.conjCLE (f y))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x)) x :=
    Complex.conjCLE.hasFDerivAt.comp x hf.hasFDerivAt
  change fderiv ℝ (fun y ↦ Complex.conjCLE (f y)) x (stdBasisR i) = _
  rw [hc.fderiv]; rfl

/-- **Pointwise complex Poynting divergence identity**:
$\nabla \cdot (E \times \overline{H}) = \langle H, \nabla \times E \rangle -
\overline{\langle E, \nabla \times H \rangle}$. -/
theorem div3DC_complexPoyntingVector {E H : Vec3R → Vec3C} {x : Vec3R}
    (hE : DifferentiableAt ℝ E x) (hH : DifferentiableAt ℝ H x) :
    div3DC (complexPoyntingVector E H) x =
      hermitianDot (H x) (curl3DC E x) - star (hermitianDot (E x) (curl3DC H x)) := by
  have hEd : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ E y j) x := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).differentiableAt.comp x hE
  have hHd : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ H y j) x := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).differentiableAt.comp x hH
  have hHsd : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ star (H y j)) x := fun j ↦
    Complex.conjCLE.differentiableAt.comp x (hHd j)
  have hp : ∀ i j k : Fin 3,
      partialDerivC i (fun y ↦ E y j * star (H y k) - E y k * star (H y j)) x =
        partialDerivC i (fun y ↦ E y j) x * star (H x k) +
          E x j * star (partialDerivC i (fun y ↦ H y k) x) -
        (partialDerivC i (fun y ↦ E y k) x * star (H x j) +
          E x k * star (partialDerivC i (fun y ↦ H y j) x)) := fun i j k ↦ by
    rw [partialDerivC_sub (f := fun y ↦ E y j * star (H y k))
      (g := fun y ↦ E y k * star (H y j)) ((hEd j).mul (hHsd k)) ((hEd k).mul (hHsd j)),
      partialDerivC_smul_field (hEd j) (hHsd k), partialDerivC_smul_field (hEd k) (hHsd j),
      partialDerivC_star (hHd k), partialDerivC_star (hHd j)]
  rw [div3DC_def, Fin.sum_univ_three, hermitianDot_conj_symm]
  simp only [complexPoyntingVector_apply, cross_apply, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hp,
    hermitianDot_def, Fin.sum_univ_three, curl3DC_apply_zero, curl3DC_apply_one,
    curl3DC_apply_two, star_sub]
  ring

private lemma re_hermitianDot_realToComplexMat (A : Mat3R) (u : Vec3C) :
    (hermitianDot u (realToComplexMat A *ᵥ u)).re =
      quadFormR A (fun i ↦ (u i).re) + quadFormR A (fun i ↦ (u i).im) := by
  simp only [hermitianDot_def, Matrix.mulVec, dotProduct, quadFormR_def, realToComplexMat_apply,
    Fin.sum_univ_three, Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma im_hermitianDot_realToComplexMat_of_isSymm {A : Mat3R} (hA : A.IsSymm) (u : Vec3C) :
    (hermitianDot u (realToComplexMat A *ᵥ u)).im = 0 := by
  have h01 : A 0 1 = A 1 0 := congr_fun (congr_fun hA.symm 0) 1
  have h02 : A 0 2 = A 2 0 := congr_fun (congr_fun hA.symm 0) 2
  have h12 : A 1 2 = A 2 1 := congr_fun (congr_fun hA.symm 1) 2
  simp only [hermitianDot_def, Matrix.mulVec, dotProduct, realToComplexMat_apply,
    Fin.sum_univ_three, Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    h01, h02, h12]
  ring

/-- **Real part of the complex Poynting divergence** for source-free time-harmonic Maxwell
fields in symmetric media:
$\mathrm{Re}\,\nabla \cdot (E \times \overline{H}) = -(\mathrm{Re}\,E)^T \sigma (\mathrm{Re}\,E)
- (\mathrm{Im}\,E)^T \sigma (\mathrm{Im}\,E)$. -/
theorem re_div3DC_complexPoyntingVector_of_maxwell {Ω : Set Vec3R}
    {ε μ σ : Vec3R → Mat3R} {angFreq : ℝ} (hangFreq : angFreq ≠ 0) {E H : Vec3R → Vec3C}
    (hMax : SatisfiesMaxwellEquations Ω ε μ σ 0 angFreq E H) {x : Vec3R} (hx : x ∈ Ω)
    (hE : DifferentiableAt ℝ E x) (hH : DifferentiableAt ℝ H x)
    (hε : (ε x).IsSymm) (hμ : (μ x).IsSymm) :
    (div3DC (complexPoyntingVector E H) x).re =
      -(quadFormR (σ x) (fun i ↦ (E x i).re) + quadFormR (σ x) (fun i ↦ (E x i).im)) := by
  rcases satisfiesMaxwellEquations_iff.mp hMax x hx with ⟨hcurlE, hcurlH⟩
  rw [Pi.zero_apply, add_zero, ← Matrix.smul_mulVec,
    neg_I_mul_omega_smul_relPermittivity ε σ hangFreq x, Matrix.add_mulVec,
    Matrix.smul_mulVec] at hcurlH
  rw [div3DC_complexPoyntingVector hE hH, hermitianDot_conj_symm, hcurlE, hcurlH,
    hermitianDot_smul_right, hermitianDot_add_left, hermitianDot_smul_left]
  have hstar_coeff : star (-Complex.I * (angFreq : ℂ)) = Complex.I * (angFreq : ℂ) := by simp
  rw [hstar_coeff]
  have hμ_im := im_hermitianDot_realToComplexMat_of_isSymm hμ (H x)
  have hε_im : (hermitianDot (realToComplexMat (ε x) *ᵥ E x) (E x)).im = 0 := by
    rw [← hermitianDot_conj_symm, Complex.star_def, Complex.conj_im,
      im_hermitianDot_realToComplexMat_of_isSymm hε (E x), neg_zero]
  have hσ_re : (hermitianDot (realToComplexMat (σ x) *ᵥ E x) (E x)).re =
      quadFormR (σ x) (fun i ↦ (E x i).re) + quadFormR (σ x) (fun i ↦ (E x i).im) := by
    rw [← hermitianDot_conj_symm, Complex.star_def, Complex.conj_re,
      re_hermitianDot_realToComplexMat]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, hμ_im, hε_im, hσ_re]
  ring

/-- Linearity of `SatisfiesMaxwellEquations`: the difference of two $C^1$ solutions with identical
impressed current $J$ solves the source-free ($J = 0$) Maxwell equations. -/
theorem satisfiesMaxwellEquations_sub {Ω : Set Vec3R} {ε μ σ : Vec3R → Mat3R}
    {J : Vec3R → Vec3C} {angFreq : ℝ} {E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hE₁ : ContDiff ℝ 1 E₁) (hH₁ : ContDiff ℝ 1 H₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hH₂ : ContDiff ℝ 1 H₂)
    (hM₁ : SatisfiesMaxwellEquations Ω ε μ σ J angFreq E₁ H₁)
    (hM₂ : SatisfiesMaxwellEquations Ω ε μ σ J angFreq E₂ H₂) :
    SatisfiesMaxwellEquations Ω ε μ σ 0 angFreq (fun y ↦ E₁ y - E₂ y) (fun y ↦ H₁ y - H₂ y) := by
  rw [satisfiesMaxwellEquations_iff]
  intro x hx
  rcases satisfiesMaxwellEquations_iff.mp hM₁ x hx with ⟨hE1x, hH1x⟩
  rcases satisfiesMaxwellEquations_iff.mp hM₂ x hx with ⟨hE2x, hH2x⟩
  exact ⟨by rw [curl3DC_sub (hE₁.differentiable one_ne_zero x) (hE₂.differentiable one_ne_zero x),
      hE1x, hE2x, ← smul_sub, ← Matrix.mulVec_sub],
    by rw [curl3DC_sub (hH₁.differentiable one_ne_zero x) (hH₂.differentiable one_ne_zero x),
      hH1x, hH2x, Pi.zero_apply, add_zero, add_sub_add_right_eq_sub, ← smul_sub,
      ← Matrix.mulVec_sub]⟩

/-- Choice of tangential electric ($\nu \times E$) or tangential magnetic ($\nu \times H$,
equivalently $\nu \times B$ for scalar permeability $\mu_0 \ne 0$) boundary component on a
surface. -/
inductive TangentialComponent : Type
  /-- Tangential electric boundary component $\nu \times E$. -/
  | electric : TangentialComponent
  /-- Tangential magnetic boundary component $\nu \times H$ (or $\nu \times B$). -/
  | magnetic : TangentialComponent
  deriving DecidableEq

/-- Agreement of the chosen tangential trace (`electric` or `magnetic`) of two field pairs
$(E_1, H_1)$ and $(E_2, H_2)$ on a surface $\Gamma \subseteq \mathbb{R}^3$ with normal field
$\nu$. -/
def MatchesTangentialOn (comp : TangentialComponent) (Γ : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (E₁ H₁ E₂ H₂ : Vec3R → Vec3C) : Prop :=
  match comp with
  | .electric => ∀ x ∈ Γ, realToComplexVec (euclid3ToVec3R (ν x)) ⨯₃ E₁ (euclid3ToVec3R x) =
      realToComplexVec (euclid3ToVec3R (ν x)) ⨯₃ E₂ (euclid3ToVec3R x)
  | .magnetic => ∀ x ∈ Γ, realToComplexVec (euclid3ToVec3R (ν x)) ⨯₃ H₁ (euclid3ToVec3R x) =
      realToComplexVec (euclid3ToVec3R (ν x)) ⨯₃ H₂ (euclid3ToVec3R x)

lemma matchesTangentialOn_def (comp : TangentialComponent) (Γ : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (E₁ H₁ E₂ H₂ : Vec3R → Vec3C) :
    MatchesTangentialOn comp Γ ν E₁ H₁ E₂ H₂ =
      match comp with
      | .electric => ∀ x ∈ Γ, realToComplexVec (euclid3ToVec3R (ν x)) ⨯₃ E₁ (euclid3ToVec3R x) =
          realToComplexVec (euclid3ToVec3R (ν x)) ⨯₃ E₂ (euclid3ToVec3R x)
      | .magnetic => ∀ x ∈ Γ, realToComplexVec (euclid3ToVec3R (ν x)) ⨯₃ H₁ (euclid3ToVec3R x) =
          realToComplexVec (euclid3ToVec3R (ν x)) ⨯₃ H₂ (euclid3ToVec3R x) := by rfl

@[simp] lemma matchesTangentialOn_electric_iff {Γ : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {E₁ H₁ E₂ H₂ : Vec3R → Vec3C} :
    MatchesTangentialOn .electric Γ ν E₁ H₁ E₂ H₂ ↔
      ∀ x ∈ Γ, realToComplexVec (euclid3ToVec3R (ν x)) ⨯₃ E₁ (euclid3ToVec3R x) =
        realToComplexVec (euclid3ToVec3R (ν x)) ⨯₃ E₂ (euclid3ToVec3R x) := by rfl

@[simp] lemma matchesTangentialOn_magnetic_iff {Γ : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {E₁ H₁ E₂ H₂ : Vec3R → Vec3C} :
    MatchesTangentialOn .magnetic Γ ν E₁ H₁ E₂ H₂ ↔
      ∀ x ∈ Γ, realToComplexVec (euclid3ToVec3R (ν x)) ⨯₃ H₁ (euclid3ToVec3R x) =
        realToComplexVec (euclid3ToVec3R (ν x)) ⨯₃ H₂ (euclid3ToVec3R x) := by rfl

/-- Symmetry of `MatchesTangentialOn`. -/
theorem MatchesTangentialOn.symm {comp : TangentialComponent} {Γ : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (h : MatchesTangentialOn comp Γ ν E₁ H₁ E₂ H₂) :
    MatchesTangentialOn comp Γ ν E₂ H₂ E₁ H₁ := by
  cases comp <;> intro x hx <;> exact (h x hx).symm

/-- Transitivity of `MatchesTangentialOn`. -/
theorem MatchesTangentialOn.trans {comp : TangentialComponent}
    {Γ : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {E₁ H₁ E₂ H₂ E₃ H₃ : Vec3R → Vec3C}
    (h12 : MatchesTangentialOn comp Γ ν E₁ H₁ E₂ H₂)
    (h23 : MatchesTangentialOn comp Γ ν E₂ H₂ E₃ H₃) :
    MatchesTangentialOn comp Γ ν E₁ H₁ E₃ H₃ := by
  cases comp <;> intro x hx <;> exact (h12 x hx).trans (h23 x hx)

/-- Perfect electric conductor (PEC) boundary condition $\nu \times E = 0$ on $\Gamma$. -/
def IsPECBoundaryOn (Γ : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (E : Vec3R → Vec3C) : Prop :=
  ∀ x ∈ Γ, realToComplexVec (euclid3ToVec3R (ν x)) ⨯₃ E (euclid3ToVec3R x) = 0
lemma isPECBoundaryOn_def (Γ : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (E : Vec3R → Vec3C) :
    IsPECBoundaryOn Γ ν E ↔
      ∀ x ∈ Γ, realToComplexVec (euclid3ToVec3R (ν x)) ⨯₃ E (euclid3ToVec3R x) = 0 := by rfl
@[simp] lemma isPECBoundaryOn_iff {Γ : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {E : Vec3R → Vec3C} :
    IsPECBoundaryOn Γ ν E ↔
      ∀ x ∈ Γ, realToComplexVec (euclid3ToVec3R (ν x)) ⨯₃ E (euclid3ToVec3R x) = 0 := by rfl

/-- Any two fields satisfying the PEC boundary condition $\nu \times E = 0$ on $\Gamma$ have
matching tangential electric traces on $\Gamma$. -/
theorem matchesTangentialOn_of_pec {Γ : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {E₁ E₂ : Vec3R → Vec3C} (H₁ H₂ : Vec3R → Vec3C)
    (h₁ : IsPECBoundaryOn Γ ν E₁) (h₂ : IsPECBoundaryOn Γ ν E₂) :
    MatchesTangentialOn .electric Γ ν E₁ H₁ E₂ H₂ := by
  intro x hx; exact (h₁ x hx).trans (h₂ x hx).symm

/-- Equivalence between `MatchesTangentialOn` on the outer sphere $\partial B(0, r_0)$ ($r_0 > 0$)
and equality of `Electromagnetism.tangentialTrace unitRadialNormal` on
$\{y \in \mathbb{R}^3 : \|y\|_2 = r_0\}$. -/
theorem matchesTangentialOn_outerSphere_iff {r₀ : ℝ} (hr₀ : 0 < r₀)
    {comp : TangentialComponent} {E₁ H₁ E₂ H₂ : Vec3R → Vec3C} :
    MatchesTangentialOn comp (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
      (ballGaussGreenBundle3 0 r₀).outwardNormal E₁ H₁ E₂ H₂ ↔
      match comp with
      | .electric => ∀ y : Vec3R, euclidNormR y = r₀ →
          tangentialTrace unitRadialNormal E₁ y = tangentialTrace unitRadialNormal E₂ y
      | .magnetic => ∀ y : Vec3R, euclidNormR y = r₀ →
          tangentialTrace unitRadialNormal H₁ y = tangentialTrace unitRadialNormal H₂ y := by
  have hfr : frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀) = sphere 0 r₀ :=
    frontier_ball 0 hr₀.ne'
  cases comp <;> simp only [MatchesTangentialOn, hfr, mem_sphere_zero_iff_euclidNormR,
    euclid3ToVec3R_ballGaussGreenBundle3_outwardNormal_zero, tangentialTrace_apply]
  · exact ⟨fun h y hy ↦ h (vec3RToEuclid3 y) (by simpa using hy), fun h x hx ↦ h _ hx⟩
  · exact ⟨fun h y hy ↦ h (vec3RToEuclid3 y) (by simpa using hy), fun h x hx ↦ h _ hx⟩

/-- Pointwise vanishing of the normal Poynting flux $\nu \cdot ((E_1 - E_2) \times
\overline{H_1 - H_2})$ whenever either tangential $E$ or tangential $H$ agrees. -/
theorem normal_dot_complexPoyntingVector_sub_eq_zero {comp : TangentialComponent}
    {Γ : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {E₁ H₁ E₂ H₂ : Vec3R → Vec3C} (hmatch : MatchesTangentialOn comp Γ ν E₁ H₁ E₂ H₂)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Γ) :
    realToComplexVec (euclid3ToVec3R (ν x)) ⬝ᵥ
      complexPoyntingVector (fun y ↦ E₁ y - E₂ y) (fun y ↦ H₁ y - H₂ y)
        (euclid3ToVec3R x) = 0 := by
  set nC : Vec3C := realToComplexVec (euclid3ToVec3R (ν x))
  set dE : Vec3C := E₁ (euclid3ToVec3R x) - E₂ (euclid3ToVec3R x)
  set dH : Vec3C := H₁ (euclid3ToVec3R x) - H₂ (euclid3ToVec3R x)
  rw [complexPoyntingVector_apply]
  cases comp with
  | electric =>
      have h0 : nC ⨯₃ dE = 0 := by simpa [nC, dE, sub_eq_zero] using hmatch x hx
      have htriple : nC ⬝ᵥ (dE ⨯₃ star dH) = (nC ⨯₃ dE) ⬝ᵥ star dH := by
        simp only [dotProduct, cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
      rw [htriple, h0, zero_dotProduct]
  | magnetic =>
      have h0 : nC ⨯₃ dH = 0 := by simpa [nC, dH, sub_eq_zero] using hmatch x hx
      have hconj : nC ⨯₃ star dH = star (nC ⨯₃ dH) := by
        ext i; fin_cases i <;> simp [nC, cross_apply]
      have htriple : nC ⬝ᵥ (dE ⨯₃ star dH) = -(dE ⬝ᵥ (nC ⨯₃ star dH)) := by
        simp only [dotProduct, cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
      rw [htriple, hconj, h0, star_zero, dotProduct_zero, neg_zero]

/-- Net outward complex Poynting flux across the full boundary $\partial V = S_e \cup S_i$ of a
punctured spherical volume. -/
def boundaryPoyntingFlux (r₀ : ℝ) {ι : Type*} (S : Finset ι)
    (holes : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (holeBundles : ι → GaussGreenBundle 3) (E H : Vec3R → Vec3C) : ℂ :=
  (∫ x in frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀),
    realToComplexVec (unitRadialNormal (euclid3ToVec3R x)) ⬝ᵥ
      complexPoyntingVector E H (euclid3ToVec3R x)
        ∂(ballGaussGreenBundle3 0 r₀).boundaryMeasure) -
  ∑ j ∈ S, ∫ x in frontier (holes j),
    realToComplexVec (euclid3ToVec3R ((holeBundles j).outwardNormal x)) ⬝ᵥ
      complexPoyntingVector E H (euclid3ToVec3R x) ∂(holeBundles j).boundaryMeasure

lemma boundaryPoyntingFlux_def (r₀ : ℝ) {ι : Type*} (S : Finset ι)
    (holes : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (holeBundles : ι → GaussGreenBundle 3) (E H : Vec3R → Vec3C) :
    boundaryPoyntingFlux r₀ S holes holeBundles E H =
      (∫ x in frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀),
        realToComplexVec (unitRadialNormal (euclid3ToVec3R x)) ⬝ᵥ
          complexPoyntingVector E H (euclid3ToVec3R x)
            ∂(ballGaussGreenBundle3 0 r₀).boundaryMeasure) -
      ∑ j ∈ S, ∫ x in frontier (holes j),
        realToComplexVec (euclid3ToVec3R ((holeBundles j).outwardNormal x)) ⬝ᵥ
          complexPoyntingVector E H (euclid3ToVec3R x) ∂(holeBundles j).boundaryMeasure := by rfl

/-- Vanishing of `boundaryPoyntingFlux` for the difference field $(E_1 - E_2, H_1 - H_2)$ whenever
each boundary component carries matching tangential electric or magnetic traces. -/
theorem boundaryPoyntingFlux_sub_eq_zero {r₀ : ℝ} {ι : Type*} {S : Finset ι}
    {holes : ι → Set (EuclideanSpace ℝ (Fin 3))} {holeBundles : ι → GaussGreenBundle 3}
    {outerComp : TangentialComponent} {holeComp : ι → TangentialComponent}
    {E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hOuter : MatchesTangentialOn outerComp
      (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
      (ballGaussGreenBundle3 0 r₀).outwardNormal E₁ H₁ E₂ H₂)
    (hHoles : ∀ j ∈ S, MatchesTangentialOn (holeComp j) (frontier (holes j))
      (holeBundles j).outwardNormal E₁ H₁ E₂ H₂) :
    boundaryPoyntingFlux r₀ S holes holeBundles
      (fun y ↦ E₁ y - E₂ y) (fun y ↦ H₁ y - H₂ y) = 0 := by
  rw [boundaryPoyntingFlux_def]
  have h0_out : ∀ x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀),
      realToComplexVec (unitRadialNormal (euclid3ToVec3R x)) ⬝ᵥ
        complexPoyntingVector (fun y ↦ E₁ y - E₂ y) (fun y ↦ H₁ y - H₂ y) (euclid3ToVec3R x) =
        0 := fun x hx ↦ by
    rw [← euclid3ToVec3R_ballGaussGreenBundle3_outwardNormal_zero r₀ x]
    exact normal_dot_complexPoyntingVector_sub_eq_zero hOuter hx
  rw [setIntegral_congr_fun isClosed_frontier.measurableSet h0_out, integral_zero,
    Finset.sum_eq_zero fun j hj ↦ by
      have h0_j := fun x (hx : x ∈ frontier (holes j)) ↦
        normal_dot_complexPoyntingVector_sub_eq_zero (hHoles j hj) hx
      rw [setIntegral_congr_fun isClosed_frontier.measurableSet h0_j, integral_zero], sub_zero]

end Papers.arxiv_2512_18486

end

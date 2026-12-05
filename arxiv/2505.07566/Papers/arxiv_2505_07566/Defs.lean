module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laure Giovangigli,
   Quentin Goepfert, Pierre Millien, "Probing the speckle to estimate the effective speed of
   sound, a first step towards quantitative ultrasound imaging", arXiv:2505.07566,
   https://arxiv.org/abs/2505.07566. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HigherOrderElliptic.ComplexSobolev
public import PaperLib.Analysis.PDE.HelmholtzGreen
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Core Definitions for Speckle-Based Speed of Sound Estimation

Defines the geometric, wave-propagation, imaging, focal-spot, and random-medium objects for
quantitative ultrasound speed-of-sound estimation (`arXiv:2505.07566`, under standard Lean
axioms).

## Main declarations

* `transverseProj`, `axialCoord`, `fromTransverseAxial`, `paraxialPt`, `rescaledTransverse`,
  `focalShift`, `linearProbe`, `probeEmbed`, `probeCube`, `bandwidthInterval`.
* `paraxialMap`, `paraxialEquiv`, `probingCurve`, `piecewiseIndex`,
  `IsHelmholtzScatteringSolution3D`, `contDiff_two_memComplexWkpLoc`, `bornScatteredField3D`.
* `virtualDomain`, `imagingFunctional3D`, `pointSpreadFunction3D`, `fresnelAperture`,
  `paraxialPSF3D`, `paraxialPSF3DBis`, `confocalTrace3D`, `paraxialConfocalTrace3D`.
* `psfLevelSet3D`, `IsFocalSpot3D`, `IsDualFocalSpot3D`, `rescaledDualSpot`,
  `IsStationaryField`, `rescaledField`, `fieldCovariance`, `inclusionUnion`, `inclusionIndex`.

## Source correspondence

Corresponds to `article_amsart.tex` (`arXiv:2505.07566`)
Sections 2.1--2.5, Sections 3.1--3.5, Sections 4.1--4.2, and Appendices A--B.

## Formalization notes

Because $F^c(z, y)$ squares the complex aperture integral rather than its modulus, exchanging $z$
and $y$ conjugates the value (`conj_pointSpreadFunction3D`) and preserves the modulus at
$c = c^\star$ (`norm_pointSpreadFunction3D_comm_self`).
-/

public section
noncomputable section
namespace Papers.arxiv_2505_07566
open Filter Function InnerProductSpace Laplacian MeasureTheory Metric ProbabilityTheory Set
open TopologicalSpace
open scoped ComplexConjugate ENNReal RealInnerProductSpace Topology

/-! ### 1. Paraxial Coordinates and Linear Probe Geometry -/
section Coordinates
variable {d : ℕ}

/-- Projection onto the first $d$ transverse coordinates in $\mathbb{R}^{d+1}$. -/
def transverseProj (y : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ y i.castSucc

/-- Unfolding identity for `transverseProj`. -/
theorem transverseProj_def (y : EuclideanSpace ℝ (Fin (d + 1))) :
    transverseProj y = WithLp.toLp 2 fun i ↦ y i.castSucc := by rw [transverseProj]

/-- Coordinate evaluation of `transverseProj`. -/
@[simp, grind =] theorem transverseProj_apply (y : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    transverseProj y i = y i.castSucc := by rw [transverseProj]

/-- Axial coordinate (final coordinate) of a point in $\mathbb{R}^{d+1}$. -/
def axialCoord (y : EuclideanSpace ℝ (Fin (d + 1))) : ℝ := y (Fin.last d)

/-- Unfolding identity for `axialCoord`. -/
theorem axialCoord_def : (axialCoord (d := d)) = fun y ↦ y (Fin.last d) := by
  ext y; rw [axialCoord]

/-- Pointwise unfolding identity for `axialCoord`. -/
theorem axialCoord_apply (y : EuclideanSpace ℝ (Fin (d + 1))) : axialCoord y = y (Fin.last d) := by
  rw [axialCoord]

/-- Recombine a transverse vector in $\mathbb{R}^d$ and an axial scalar into $\mathbb{R}^{d+1}$.
-/
def fromTransverseAxial (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) s)

/-- Unfolding identity for `fromTransverseAxial`. -/
theorem fromTransverseAxial_def (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    fromTransverseAxial u s = WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) s) := by
  rw [fromTransverseAxial]

/-- Transverse coordinate evaluation of `fromTransverseAxial`. -/
@[simp, grind =] theorem fromTransverseAxial_castSucc (u : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (i : Fin d) : fromTransverseAxial u s i.castSucc = u i := by
  rw [fromTransverseAxial]; simp

/-- Axial coordinate evaluation of `fromTransverseAxial`. -/
@[simp, grind =] theorem fromTransverseAxial_last (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    fromTransverseAxial u s (Fin.last d) = s := by
  rw [fromTransverseAxial]; simp

/-- Left inverse `transverseProj (fromTransverseAxial u s) = u`. -/
@[simp, grind =] theorem transverseProj_fromTransverseAxial (u : EuclideanSpace ℝ (Fin d))
    (s : ℝ) : transverseProj (fromTransverseAxial u s) = u := by ext i; simp

/-- Left inverse `axialCoord (fromTransverseAxial u s) = s`. -/
@[simp, grind =] theorem axialCoord_fromTransverseAxial (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    axialCoord (fromTransverseAxial u s) = s := by rw [axialCoord_apply, fromTransverseAxial_last]

/-- Reconstruction identity for `fromTransverseAxial`. -/
@[simp, grind =] theorem fromTransverseAxial_eta (y : EuclideanSpace ℝ (Fin (d + 1))) :
    fromTransverseAxial (transverseProj y) (axialCoord y) = y :=
  PiLp.ext fun i ↦ Fin.lastCases (by simp [axialCoord_apply]) (fun _ ↦ by simp) i

/-- Zero vector reconstruction for `fromTransverseAxial`. -/
@[simp] theorem fromTransverseAxial_zero :
    fromTransverseAxial (0 : EuclideanSpace ℝ (Fin d)) 0 = 0 :=
  PiLp.ext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- Additivity of `fromTransverseAxial`. -/
theorem fromTransverseAxial_add (u v : EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    fromTransverseAxial (u + v) (s + t) = fromTransverseAxial u s + fromTransverseAxial v t :=
  PiLp.ext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- Subtraction compatibility of `fromTransverseAxial`. -/
theorem fromTransverseAxial_sub (u v : EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    fromTransverseAxial (u - v) (s - t) = fromTransverseAxial u s - fromTransverseAxial v t :=
  PiLp.ext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- Scalar-multiplication compatibility $a \cdot (u, s) = (a u, a s)$. -/
theorem fromTransverseAxial_smul (a : ℝ) (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    fromTransverseAxial (a • u) (a * s) = a • fromTransverseAxial u s :=
  PiLp.ext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- Additivity of `transverseProj`. -/
@[simp] theorem transverseProj_add (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    transverseProj (x + y) = transverseProj x + transverseProj y := by ext i; simp

/-- Subtraction compatibility of `transverseProj`. -/
@[simp] theorem transverseProj_sub (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    transverseProj (x - y) = transverseProj x - transverseProj y := by ext i; simp

/-- Scalar homogeneity of `transverseProj`. -/
@[simp] theorem transverseProj_smul (a : ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    transverseProj (a • x) = a • transverseProj x := by ext i; simp

/-- Zero preservation of `transverseProj`. -/
@[simp] theorem transverseProj_zero :
    transverseProj (0 : EuclideanSpace ℝ (Fin (d + 1))) = 0 := by ext i; simp

/-- Additivity of `axialCoord`. -/
@[simp] theorem axialCoord_add (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    axialCoord (x + y) = axialCoord x + axialCoord y := by
  simp only [axialCoord_apply]; rfl

/-- Subtraction compatibility of `axialCoord`. -/
@[simp] theorem axialCoord_sub (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    axialCoord (x - y) = axialCoord x - axialCoord y := by
  simp only [axialCoord_apply]; rfl

/-- Scalar homogeneity of `axialCoord`. -/
@[simp] theorem axialCoord_smul (a : ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    axialCoord (a • x) = a * axialCoord x := by
  simp only [axialCoord_apply]; rfl

/-- Zero preservation of `axialCoord`. -/
@[simp] theorem axialCoord_zero : axialCoord (0 : EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
  simp only [axialCoord_apply]; rfl

/-- Pythagorean squared-norm identity $\lVert (u, s) \rVert^2 = \lVert u \rVert^2 + s^2$. -/
@[simp] theorem norm_sq_fromTransverseAxial (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    ‖fromTransverseAxial u s‖ ^ 2 = ‖u‖ ^ 2 + s ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]; simp

/-- Inner-product decomposition $\langle (u, s), (v, t) \rangle = \langle u, v \rangle + s t$. -/
@[simp] theorem inner_fromTransverseAxial (u v : EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    ⟪fromTransverseAxial u s, fromTransverseAxial v t⟫_ℝ = ⟪u, v⟫_ℝ + s * t := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]; simp [mul_comm]

/-- Paraxial point $(\eta^{1/2} y^\perp, y^\parallel) \in \mathbb{R}^{d+1}$. -/
def paraxialPt (η : ℝ) (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  fromTransverseAxial (Real.sqrt η • u) s

/-- Unfolding identity for `paraxialPt`. -/
theorem paraxialPt_def (η : ℝ) :
    paraxialPt (d := d) η = fun u s ↦ fromTransverseAxial (Real.sqrt η • u) s := by
  ext u s; rw [paraxialPt]

/-- Pointwise unfolding identity for `paraxialPt`. -/
theorem paraxialPt_apply (η : ℝ) (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    paraxialPt η u s = fromTransverseAxial (Real.sqrt η • u) s := by rw [paraxialPt]

/-- Transverse projection of `paraxialPt`. -/
@[simp, grind =] theorem transverseProj_paraxialPt (η : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (s : ℝ) : transverseProj (paraxialPt η u s) = Real.sqrt η • u := by
  rw [paraxialPt_apply, transverseProj_fromTransverseAxial]

/-- Axial coordinate of `paraxialPt`. -/
@[simp, grind =] theorem axialCoord_paraxialPt (η : ℝ) (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    axialCoord (paraxialPt η u s) = s := by
  rw [paraxialPt_apply, axialCoord_fromTransverseAxial]

/-- Rescaled transverse projection $y \mapsto \eta^{-1/2} \mathbf{P}^\perp y$. -/
def rescaledTransverse (η : ℝ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt η)⁻¹ • transverseProj y

/-- Unfolding identity for `rescaledTransverse`. -/
theorem rescaledTransverse_def (η : ℝ) :
    rescaledTransverse (d := d) η = fun y ↦ (Real.sqrt η)⁻¹ • transverseProj y := by
  ext y; rw [rescaledTransverse]

/-- Pointwise unfolding identity for `rescaledTransverse`. -/
theorem rescaledTransverse_apply (η : ℝ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    rescaledTransverse η y = (Real.sqrt η)⁻¹ • transverseProj y := by rw [rescaledTransverse]

/-- Coordinate evaluation of `rescaledTransverse`. -/
@[simp, grind =] theorem rescaledTransverse_coord (η : ℝ) (y : EuclideanSpace ℝ (Fin (d + 1)))
    (i : Fin d) : rescaledTransverse η y i = (Real.sqrt η)⁻¹ * y i.castSucc := by
  rw [rescaledTransverse_apply]; simp

/-- Left inverse `rescaledTransverse η (paraxialPt η u s) = u` for $\eta > 0$. -/
@[simp] theorem rescaledTransverse_paraxialPt {η : ℝ} (hη : 0 < η)
    (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) : rescaledTransverse η (paraxialPt η u s) = u := by
  rw [rescaledTransverse_apply, transverseProj_paraxialPt,
    inv_smul_smul₀ (Real.sqrt_ne_zero'.mpr hη)]

/-- Anisotropic focal-spot displacement $(\eta^{1/2} \Delta z^\perp, \eta \Delta z^\parallel)$. -/
def focalShift (η : ℝ) (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  fromTransverseAxial (Real.sqrt η • u) (η * s)

/-- Unfolding identity for `focalShift`. -/
theorem focalShift_def (η : ℝ) :
    focalShift (d := d) η = fun u s ↦ fromTransverseAxial (Real.sqrt η • u) (η * s) := by
  ext u s; rw [focalShift]

/-- Pointwise unfolding identity for `focalShift`. -/
@[simp, grind =] theorem focalShift_apply (η : ℝ) (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    focalShift η u s = fromTransverseAxial (Real.sqrt η • u) (η * s) := by rw [focalShift]

/-- Linear array transducer probe $\mathcal{P} = [-\ell, \ell]^d \times \{0\}$. -/
def linearProbe (ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {x | (∀ i : Fin d, x i.castSucc ∈ Icc (-ℓ) ℓ) ∧ x (Fin.last d) = 0}

/-- Unfolding identity for `linearProbe`. -/
theorem linearProbe_def (ℓ : ℝ) : linearProbe (d := d) ℓ =
    {x | (∀ i : Fin d, x i.castSucc ∈ Icc (-ℓ) ℓ) ∧ x (Fin.last d) = 0} := by
  rw [linearProbe]

/-- Membership characterization for `linearProbe`. -/
@[simp, grind =] theorem mem_linearProbe_iff {ℓ : ℝ} {x : EuclideanSpace ℝ (Fin (d + 1))} :
    x ∈ linearProbe ℓ ↔ (∀ i : Fin d, x i.castSucc ∈ Icc (-ℓ) ℓ) ∧ x (Fin.last d) = 0 := by
  rw [linearProbe]; rfl

/-- Isometric hyperplane embedding $u \mapsto (u, 0)$ into $\mathbb{R}^{d+1}$. -/
def probeEmbed (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  fromTransverseAxial u 0

/-- Unfolding identity for `probeEmbed`. -/
theorem probeEmbed_def : (probeEmbed (d := d)) = fun u ↦ fromTransverseAxial u 0 := by
  ext u; rw [probeEmbed]

/-- Pointwise unfolding identity for `probeEmbed`. -/
@[simp, grind =] theorem probeEmbed_apply (u : EuclideanSpace ℝ (Fin d)) :
    probeEmbed u = fromTransverseAxial u 0 := by rw [probeEmbed]

/-- `probeEmbed` is an isometry. -/
theorem isometry_probeEmbed (d : ℕ) :
    Isometry (probeEmbed : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))) := by
  refine Isometry.of_dist_eq fun u v ↦ (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_eq_norm, dist_eq_norm, probeEmbed_apply, probeEmbed_apply, ← fromTransverseAxial_sub,
    sub_zero, norm_sq_fromTransverseAxial, zero_pow two_ne_zero, add_zero]

/-- Transverse probe cube $[-\ell, \ell]^d \subset \mathbb{R}^d$. -/
def probeCube (d : ℕ) (ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∀ i : Fin d, u i ∈ Icc (-ℓ) ℓ}

/-- Unfolding identity for `probeCube`. -/
theorem probeCube_def (d : ℕ) (ℓ : ℝ) :
    probeCube d ℓ = {u | ∀ i, u i ∈ Icc (-ℓ) ℓ} := by rw [probeCube]

/-- Membership characterization for `probeCube`. -/
@[simp, grind =] theorem mem_probeCube_iff {ℓ : ℝ} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ probeCube d ℓ ↔ ∀ i : Fin d, u i ∈ Icc (-ℓ) ℓ := by rw [probeCube]; rfl

/-- Unit transverse cube $[-1, 1]^d \subset \mathbb{R}^d$. -/
def unitCubeTransverse (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∀ i : Fin d, u i ∈ Icc (-1 : ℝ) 1}

/-- Unfolding identity for `unitCubeTransverse`. -/
theorem unitCubeTransverse_def (d : ℕ) :
    unitCubeTransverse d = {u | ∀ i, u i ∈ Icc (-1 : ℝ) 1} := by rw [unitCubeTransverse]

/-- Membership characterization for `unitCubeTransverse`. -/
@[simp, grind =] theorem mem_unitCubeTransverse_iff {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ unitCubeTransverse d ↔ ∀ i : Fin d, u i ∈ Icc (-1 : ℝ) 1 := by
  rw [unitCubeTransverse]; rfl

/-- `linearProbe ℓ` is the image of `probeCube d ℓ` under `probeEmbed`. -/
theorem image_probeEmbed_probeCube (d : ℕ) (ℓ : ℝ) :
    probeEmbed '' probeCube d ℓ = linearProbe (d := d) ℓ := by
  ext x; simp only [mem_image, mem_probeCube_iff, mem_linearProbe_iff]
  refine ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ by simp [hu], fun ⟨hx, h0⟩ ↦ ⟨transverseProj x, hx, ?_⟩⟩
  simpa [probeEmbed_apply, axialCoord_apply, h0] using fromTransverseAxial_eta x

/-- Surface integral identity between `μHE[d]` on `linearProbe ℓ` and `volume` on `probeCube`. -/
theorem setIntegral_linearProbe_eq_probeCube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : ℝ) (g : EuclideanSpace ℝ (Fin (d + 1)) → E) :
    ∫ x in linearProbe (d := d) ℓ, g x ∂μHE[d] = ∫ u in probeCube d ℓ, g (probeEmbed u) := by
  have hiso := isometry_probeEmbed d
  rw [← image_probeEmbed_probeCube, ← Measure.restrict_restrict_of_subset (image_subset_range _ _),
    ← hiso.map_euclideanHausdorffMeasure, EuclideanSpace.euclideanHausdorffMeasure_eq_volume d,
    hiso.isClosedEmbedding.measurableEmbedding.setIntegral_map, preimage_image_eq _ hiso.injective]
end Coordinates

/-- Transducer frequency bandwidth interval $[\omega_c - B, \omega_c + B]$. -/
def bandwidthInterval (ωc B : ℝ) : Set ℝ := Icc (ωc - B) (ωc + B)

/-- Unfolding identity for `bandwidthInterval`. -/
theorem bandwidthInterval_def (ωc B : ℝ) : bandwidthInterval ωc B = Icc (ωc - B) (ωc + B) := by
  rw [bandwidthInterval]

/-- Membership characterization for `bandwidthInterval`. -/
@[simp, grind =] theorem mem_bandwidthInterval_iff {ωc B w : ℝ} :
    w ∈ bandwidthInterval ωc B ↔ ωc - B ≤ w ∧ w ≤ ωc + B := by rw [bandwidthInterval]; rfl

/-! ### 2. Paraxial Diffeomorphism and Travel-Time Probing Curve -/
section ParaxialMap
variable {d : ℕ}

/-- Paraxial map $\varphi_c(y) = ((c / c^\star)^2 \mathbf{P}^\perp y, (c / c^\star) y^\parallel)$.
-/
def paraxialMap (c cStar : ℝ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  fromTransverseAxial ((c / cStar) ^ 2 • transverseProj y) ((c / cStar) * axialCoord y)

/-- Unfolding identity for `paraxialMap`. -/
theorem paraxialMap_def (c cStar : ℝ) : paraxialMap (d := d) c cStar = fun y ↦
    fromTransverseAxial ((c / cStar) ^ 2 • transverseProj y) ((c / cStar) * axialCoord y) := by
  ext y; rw [paraxialMap]

/-- Action of `paraxialMap` on `(u, s)`. -/
@[simp, grind =] theorem paraxialMap_fromTransverseAxial (c cStar : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    paraxialMap c cStar (fromTransverseAxial u s) =
      fromTransverseAxial ((c / cStar) ^ 2 • u) ((c / cStar) * s) := by
  rw [paraxialMap_def]; simp

/-- Transverse projection of `paraxialMap`. -/
@[simp] theorem transverseProj_paraxialMap (c cStar : ℝ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    transverseProj (paraxialMap c cStar y) = (c / cStar) ^ 2 • transverseProj y := by
  rw [paraxialMap_def]; simp

/-- Axial coordinate of `paraxialMap`. -/
@[simp] theorem axialCoord_paraxialMap (c cStar : ℝ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    axialCoord (paraxialMap c cStar y) = (c / cStar) * axialCoord y := by
  rw [paraxialMap_def]; simp

/-- Action of `paraxialMap` on `paraxialPt`. -/
@[simp] theorem paraxialMap_paraxialPt (c cStar η : ℝ) (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    paraxialMap c cStar (paraxialPt η u s) =
      paraxialPt η ((c / cStar) ^ 2 • u) ((c / cStar) * s) := by
  simp [paraxialPt_apply, smul_comm ((c / cStar) ^ 2) (Real.sqrt η)]

/-- Additivity of `paraxialMap`. -/
theorem paraxialMap_add (c cStar : ℝ) (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    paraxialMap c cStar (x + y) = paraxialMap c cStar x + paraxialMap c cStar y := by
  simp [paraxialMap_def, smul_add, mul_add, fromTransverseAxial_add]

/-- Scalar homogeneity of `paraxialMap`. -/
theorem paraxialMap_smul (c cStar a : ℝ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    paraxialMap c cStar (a • y) = a • paraxialMap c cStar y := by
  simp [paraxialMap_def, smul_comm ((c / cStar) ^ 2) a, mul_left_comm (c / cStar) a,
    fromTransverseAxial_smul]

/-- Identity law for `paraxialMap` when $c = c^\star \ne 0$. -/
@[simp] theorem paraxialMap_self {cStar : ℝ} (hc : cStar ≠ 0)
    (y : EuclideanSpace ℝ (Fin (d + 1))) : paraxialMap cStar cStar y = y := by
  simp [paraxialMap_def, hc]

/-- Groupoid composition law for `paraxialMap`. -/
theorem paraxialMap_comp (c' : ℝ) {c cStar : ℝ} (hc : c ≠ 0) (hcStar : cStar ≠ 0)
    (y : EuclideanSpace ℝ (Fin (d + 1))) :
    paraxialMap c' c (paraxialMap c cStar y) = paraxialMap c' cStar y := by
  have hdiv : c' / c * (c / cStar) = c' / cStar := by field_simp
  simp [paraxialMap_def, smul_smul, ← mul_pow, ← mul_assoc, hdiv]

/-- Inverse paraxial map $\varphi_c^{-1} = \varphi_{c^\star, c}$. -/
def paraxialMapInv (c cStar : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  paraxialMap cStar c z

/-- Unfolding identity for `paraxialMapInv`. -/
theorem paraxialMapInv_def (c cStar : ℝ) :
    paraxialMapInv (d := d) c cStar = paraxialMap cStar c := by ext z; rw [paraxialMapInv]

/-- Pointwise unfolding identity for `paraxialMapInv`. -/
theorem paraxialMapInv_apply (c cStar : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    paraxialMapInv c cStar z = paraxialMap cStar c z := by rw [paraxialMapInv]

/-- Action of `paraxialMapInv` on `(u, s)`. -/
@[simp, grind =] theorem paraxialMapInv_fromTransverseAxial (c cStar : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    paraxialMapInv c cStar (fromTransverseAxial u s) =
      fromTransverseAxial ((cStar / c) ^ 2 • u) ((cStar / c) * s) := by
  rw [paraxialMapInv_apply, paraxialMap_fromTransverseAxial]

/-- Left inverse `paraxialMapInv c cStar (paraxialMap c cStar y) = y`. -/
@[simp] theorem paraxialMapInv_paraxialMap {c cStar : ℝ} (hc : c ≠ 0) (hcStar : cStar ≠ 0)
    (y : EuclideanSpace ℝ (Fin (d + 1))) : paraxialMapInv c cStar (paraxialMap c cStar y) = y := by
  rw [paraxialMapInv_apply, paraxialMap_comp cStar hc hcStar, paraxialMap_self hcStar]

/-- Right inverse `paraxialMap c cStar (paraxialMapInv c cStar z) = z`. -/
@[simp] theorem paraxialMap_paraxialMapInv {c cStar : ℝ} (hc : c ≠ 0) (hcStar : cStar ≠ 0)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : paraxialMap c cStar (paraxialMapInv c cStar z) = z := by
  rw [paraxialMapInv_apply, paraxialMap_comp c hcStar hc, paraxialMap_self hc]

/-- Continuous linear equivalence packaging of $\varphi_c$ when $c \ne 0$ and $c^\star \ne 0$. -/
def paraxialEquiv {c cStar : ℝ} (hc : c ≠ 0) (hcStar : cStar ≠ 0) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := paraxialMap c cStar, map_add' := paraxialMap_add c cStar
      map_smul' := paraxialMap_smul c cStar, invFun := paraxialMap cStar c
      left_inv := fun y ↦ by rw [paraxialMap_comp cStar hc hcStar, paraxialMap_self hcStar]
      right_inv := fun z ↦ by rw [paraxialMap_comp c hcStar hc, paraxialMap_self hc] }

/-- Forward evaluation of `paraxialEquiv`. -/
@[simp, grind =] theorem paraxialEquiv_apply {c cStar : ℝ} (hc : c ≠ 0) (hcStar : cStar ≠ 0)
    (y : EuclideanSpace ℝ (Fin (d + 1))) : paraxialEquiv hc hcStar y = paraxialMap c cStar y := by
  rw [paraxialEquiv]; rfl

/-- Inverse evaluation of `paraxialEquiv`. -/
@[simp, grind =] theorem paraxialEquiv_symm_apply {c cStar : ℝ} (hc : c ≠ 0) (hcStar : cStar ≠ 0)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    (paraxialEquiv hc hcStar).symm z = paraxialMapInv c cStar z := by
  rw [paraxialEquiv, paraxialMapInv]; rfl

/-- Determinant of `paraxialEquiv`: $\det \varphi_c = (c / c^\star)^{2 d + 1}$. -/
theorem det_paraxialEquiv {c cStar : ℝ} (hc : c ≠ 0) (hcStar : cStar ≠ 0) :
    LinearMap.det ((paraxialEquiv (d := d) hc hcStar).toLinearMap) =
      (c / cStar) ^ (2 * d + 1) := by
  let b := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b (paraxialEquiv (d := d) hc hcStar).toLinearMap =
      Matrix.diagonal (Fin.snoc (fun _ : Fin d ↦ (c / cStar) ^ 2) (c / cStar)) := by
    ext i j; rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    simp only [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    change paraxialMap c cStar (EuclideanSpace.single j 1) i = _; rw [paraxialMap_def]
    refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;>
      simp [Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last _), axialCoord_apply]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal, Fin.prod_univ_castSucc]
  simp [← pow_mul, ← pow_succ]

/-- Unscaled travel-time probing curve $\psi_c(s_0, t_0) = (c^2 s_0, c t_0)$. -/
def probingCurveUnscaled (s0 : EuclideanSpace ℝ (Fin d)) (t0 c : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  fromTransverseAxial (c ^ 2 • s0) (c * t0)

/-- Unfolding identity for `probingCurveUnscaled`. -/
theorem probingCurveUnscaled_def (s0 : EuclideanSpace ℝ (Fin d)) (t0 : ℝ) :
    probingCurveUnscaled s0 t0 = fun c ↦ fromTransverseAxial (c ^ 2 • s0) (c * t0) := by
  ext c; rw [probingCurveUnscaled]

/-- Pointwise unfolding identity for `probingCurveUnscaled`. -/
@[simp, grind =] theorem probingCurveUnscaled_apply (s0 : EuclideanSpace ℝ (Fin d)) (t0 c : ℝ) :
    probingCurveUnscaled s0 t0 c = fromTransverseAxial (c ^ 2 • s0) (c * t0) := by
  rw [probingCurveUnscaled]

/-- Paraxial travel-time probing curve $z(c) = (\eta^{1/2} c^2 s_0, c t_0)$. -/
def probingCurve (η : ℝ) (s0 : EuclideanSpace ℝ (Fin d)) (t0 c : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  fromTransverseAxial (Real.sqrt η • (c ^ 2 • s0)) (c * t0)

/-- Unfolding identity for `probingCurve`. -/
theorem probingCurve_def (η : ℝ) (s0 : EuclideanSpace ℝ (Fin d)) (t0 : ℝ) :
    probingCurve η s0 t0 = fun c ↦ fromTransverseAxial (Real.sqrt η • (c ^ 2 • s0)) (c * t0) := by
  ext c; rw [probingCurve]

/-- Pointwise unfolding identity for `probingCurve`. -/
theorem probingCurve_apply (η : ℝ) (s0 : EuclideanSpace ℝ (Fin d)) (t0 c : ℝ) :
    probingCurve η s0 t0 c = fromTransverseAxial (Real.sqrt η • (c ^ 2 • s0)) (c * t0) := by
  rw [probingCurve]

/-- Transverse projection of `probingCurve`. -/
@[simp, grind =] theorem transverseProj_probingCurve (η : ℝ) (s0 : EuclideanSpace ℝ (Fin d))
    (t0 c : ℝ) : transverseProj (probingCurve η s0 t0 c) = Real.sqrt η • (c ^ 2 • s0) := by
  rw [probingCurve_apply, transverseProj_fromTransverseAxial]

/-- Axial coordinate of `probingCurve`. -/
@[simp, grind =] theorem axialCoord_probingCurve (η : ℝ) (s0 : EuclideanSpace ℝ (Fin d))
    (t0 c : ℝ) : axialCoord (probingCurve η s0 t0 c) = c * t0 := by
  rw [probingCurve_apply, axialCoord_fromTransverseAxial]

/-- Virtual-guide-star identity $\varphi_c(z(c^\star)) = z(c)$ for $c^\star \ne 0$. -/
@[simp] theorem paraxialMap_probingCurve (η : ℝ) (s0 : EuclideanSpace ℝ (Fin d)) (t0 c : ℝ)
    {cStar : ℝ} (hcStar : cStar ≠ 0) :
    paraxialMap c cStar (probingCurve η s0 t0 cStar) = probingCurve η s0 t0 c := by
  have h1 : (c / cStar) ^ 2 * (Real.sqrt η * cStar ^ 2) = Real.sqrt η * c ^ 2 := by field_simp
  have h2 : c / cStar * (cStar * t0) = c * t0 := by field_simp
  simp [probingCurve_apply, smul_smul, h1, h2]

/-- Symmetric orientation of `paraxialMap_probingCurve`. -/
theorem probingCurve_eq_paraxialMap (η : ℝ) (s0 : EuclideanSpace ℝ (Fin d)) (t0 c : ℝ)
    {cStar : ℝ} (hcStar : cStar ≠ 0) :
    probingCurve η s0 t0 c = paraxialMap c cStar (probingCurve η s0 t0 cStar) :=
  (paraxialMap_probingCurve η s0 t0 c hcStar).symm
end ParaxialMap

/-! ### 3. Governing Helmholtz Equation and Born Scattered Field -/

/-- Piecewise acoustic refractive index equal to $n_D(x)$ on $D$ and $n_m$ outside $\overline{D}$.
-/
def piecewiseIndex {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (nm : ℝ)
    (nD : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  nm * (closure D)ᶜ.indicator 1 x + D.indicator nD x

/-- Unfolding identity for `piecewiseIndex`. -/
theorem piecewiseIndex_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (nm : ℝ)
    (nD : EuclideanSpace ℝ (Fin d) → ℝ) :
    piecewiseIndex D nm nD = fun x ↦ nm * (closure D)ᶜ.indicator 1 x + D.indicator nD x := by
  ext x; rw [piecewiseIndex]

/-- Pointwise unfolding identity for `piecewiseIndex`. -/
@[simp, grind =] theorem piecewiseIndex_apply {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (nm : ℝ) (nD : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    piecewiseIndex D nm nD x = nm * (closure D)ᶜ.indicator 1 x + D.indicator nD x := by
  rw [piecewiseIndex]

/-- Value of `piecewiseIndex` inside $D$. -/
theorem piecewiseIndex_of_mem {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {nm : ℝ}
    {nD : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    piecewiseIndex D nm nD x = nD x := by
  simp [piecewiseIndex_apply, hx, show x ∉ (closure D)ᶜ from fun h ↦ h (subset_closure hx)]

/-- Value of `piecewiseIndex` outside $\overline{D}$. -/
theorem piecewiseIndex_of_not_mem_closure {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {nm : ℝ}
    {nD : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ closure D) :
    piecewiseIndex D nm nD x = nm := by
  simp [piecewiseIndex_apply, show x ∉ D from fun h ↦ hx (subset_closure h),
    show x ∈ (closure D)ᶜ from hx]

/-- Weak (distributional) outgoing 3D Helmholtz scattering solution on $\mathbb{R}^3$ in
$H^2_{\mathrm{loc}}(\mathbb{R}^3)$ for a uniformly positive $L^\infty(\mathbb{R}^3)$ refractive
index $n$, compatible with discontinuous indices (`piecewiseIndex`, `PoissonMedium`) and guarded
against Bochner/derivative totalization. -/
def IsHelmholtzScatteringSolution3D (w km : ℝ) (n : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ui u : EuclideanSpace ℝ (Fin 3) → ℂ) : Prop :=
  @HigherOrderElliptic.MemComplexWkpLoc 3 ⊤ 2 ⟨one_le_two⟩ 2 u ∧
    AEStronglyMeasurable n volume ∧
    (∃ nMin nMax : ℝ, 0 < nMin ∧ ∀ᵐ x ∂volume, n x ∈ Icc nMin nMax) ∧
    LocallyIntegrable u volume ∧
    LocallyIntegrable (fun x ↦ (n x : ℂ) * u x) volume ∧
    (∀ ψ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      Integrable (fun x ↦ u x * (Δ ψ x + ((w ^ 2 * n x : ℝ) : ℂ) * ψ x)) volume ∧
      ∫ x, u x * (Δ ψ x + ((w ^ 2 * n x : ℝ) : ℂ) * ψ x) = 0) ∧
    (∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 3)), DifferentiableAt ℝ (u - ui) x) ∧
    HelmholtzPDE.IsSommerfeldOutgoing3D km (u - ui)

/-- Unfolding identity for `IsHelmholtzScatteringSolution3D`. -/
theorem isHelmholtzScatteringSolution3D_def (w km : ℝ) (n : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ui u : EuclideanSpace ℝ (Fin 3) → ℂ) :
    IsHelmholtzScatteringSolution3D w km n ui u =
      (@HigherOrderElliptic.MemComplexWkpLoc 3 ⊤ 2 ⟨one_le_two⟩ 2 u ∧
        AEStronglyMeasurable n volume ∧
        (∃ nMin nMax : ℝ, 0 < nMin ∧ ∀ᵐ x ∂volume, n x ∈ Icc nMin nMax) ∧
        LocallyIntegrable u volume ∧
        LocallyIntegrable (fun x ↦ (n x : ℂ) * u x) volume ∧
        (∀ ψ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
          Integrable (fun x ↦ u x * (Δ ψ x + ((w ^ 2 * n x : ℝ) : ℂ) * ψ x)) volume ∧
          ∫ x, u x * (Δ ψ x + ((w ^ 2 * n x : ℝ) : ℂ) * ψ x) = 0) ∧
        (∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 3)), DifferentiableAt ℝ (u - ui) x) ∧
        HelmholtzPDE.IsSommerfeldOutgoing3D km (u - ui)) := by
  rw [IsHelmholtzScatteringSolution3D]

/-- Logical equivalence unfolding `IsHelmholtzScatteringSolution3D`. -/
theorem isHelmholtzScatteringSolution3D_iff {w km : ℝ}
    {n : EuclideanSpace ℝ (Fin 3) → ℝ} {ui u : EuclideanSpace ℝ (Fin 3) → ℂ} :
    IsHelmholtzScatteringSolution3D w km n ui u ↔
      @HigherOrderElliptic.MemComplexWkpLoc 3 ⊤ 2 ⟨one_le_two⟩ 2 u ∧
        AEStronglyMeasurable n volume ∧
        (∃ nMin nMax : ℝ, 0 < nMin ∧ ∀ᵐ x ∂volume, n x ∈ Icc nMin nMax) ∧
        LocallyIntegrable u volume ∧
        LocallyIntegrable (fun x ↦ (n x : ℂ) * u x) volume ∧
        (∀ ψ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
          Integrable (fun x ↦ u x * (Δ ψ x + ((w ^ 2 * n x : ℝ) : ℂ) * ψ x)) volume ∧
          ∫ x, u x * (Δ ψ x + ((w ^ 2 * n x : ℝ) : ℂ) * ψ x) = 0) ∧
        (∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 3)), DifferentiableAt ℝ (u - ui) x) ∧
        HelmholtzPDE.IsSommerfeldOutgoing3D km (u - ui) := by
  rw [IsHelmholtzScatteringSolution3D]

/-- Any $C^2(\mathbb{R}^3, \mathbb{C})$ function belongs to the local Sobolev space
$H^2_{\mathrm{loc}}(\mathbb{R}^3; \mathbb{C})$. -/
theorem contDiff_two_memComplexWkpLoc {u : EuclideanSpace ℝ (Fin 3) → ℂ} (hu : ContDiff ℝ 2 u) :
    @HigherOrderElliptic.MemComplexWkpLoc 3 ⊤ 2 ⟨one_le_two⟩ 2 u := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  intro U hU
  have hre : ContDiffOn ℝ 2 (fun x ↦ (u x).re) (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) :=
    (Complex.reCLM.contDiff.comp hu).contDiffOn
  have him : ContDiffOn ℝ 2 (fun x ↦ (u x).im) (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) :=
    (Complex.imCLM.contDiff.comp hu).contDiffOn
  obtain ⟨wre, hwre⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (p := 2) 2 isOpen_univ hre hU.1 subset_closure (by simp)
  obtain ⟨wim, hwim⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (p := 2) 2 isOpen_univ him hU.1 subset_closure (by simp)
  refine ⟨⟨wre, wim⟩, ?_⟩
  filter_upwards [HigherOrderElliptic.ComplexWkp.toLp_ae_eq
      (⟨wre, wim⟩ : HigherOrderElliptic.ComplexWkp volume U 2 2), hwre, hwim] with x h1 h2 h3
  rw [h1, h2, h3, mul_comm Complex.I _, Complex.re_add_im]

/-- Homogenized Born single-scattering field $\mathcal{U}^s(x_e, x_r, \omega)$ in 3D. -/
def bornScatteredField3D (D : Set (EuclideanSpace ℝ (Fin 3))) (cStar : ℝ)
    (nEps : EuclideanSpace ℝ (Fin 3) → ℝ) (nStar : ℝ)
    (xe xr : EuclideanSpace ℝ (Fin 3)) (w : ℝ) : ℂ :=
  ((w ^ 2 : ℝ) : ℂ) * ∫ x in D, ((nEps x - nStar : ℝ) : ℂ) *
    HelmholtzPDE.helmholtzGreen3D (w / cStar) x xe *
    HelmholtzPDE.helmholtzGreen3D (w / cStar) xr x

/-- Unfolding identity for `bornScatteredField3D`. -/
theorem bornScatteredField3D_def (D : Set (EuclideanSpace ℝ (Fin 3))) (cStar : ℝ)
    (nEps : EuclideanSpace ℝ (Fin 3) → ℝ) (nStar : ℝ) :
    bornScatteredField3D D cStar nEps nStar = fun xe xr w ↦ ((w ^ 2 : ℝ) : ℂ) * ∫ x in D,
      ((nEps x - nStar : ℝ) : ℂ) * HelmholtzPDE.helmholtzGreen3D (w / cStar) x xe *
        HelmholtzPDE.helmholtzGreen3D (w / cStar) xr x := by
  ext xe xr w; rw [bornScatteredField3D]

/-- Pointwise unfolding identity for `bornScatteredField3D`. -/
@[simp, grind =] theorem bornScatteredField3D_apply (D : Set (EuclideanSpace ℝ (Fin 3)))
    (cStar : ℝ) (nEps : EuclideanSpace ℝ (Fin 3) → ℝ) (nStar : ℝ)
    (xe xr : EuclideanSpace ℝ (Fin 3)) (w : ℝ) :
    bornScatteredField3D D cStar nEps nStar xe xr w =
      ((w ^ 2 : ℝ) : ℂ) * ∫ x in D, ((nEps x - nStar : ℝ) : ℂ) *
        HelmholtzPDE.helmholtzGreen3D (w / cStar) x xe *
        HelmholtzPDE.helmholtzGreen3D (w / cStar) xr x := by
  rw [bornScatteredField3D]

/-- Source-receiver reciprocity for `bornScatteredField3D`. -/
theorem bornScatteredField3D_comm (D : Set (EuclideanSpace ℝ (Fin 3))) (cStar : ℝ)
    (nEps : EuclideanSpace ℝ (Fin 3) → ℝ) (nStar : ℝ) (xe xr : EuclideanSpace ℝ (Fin 3))
    (w : ℝ) : bornScatteredField3D D cStar nEps nStar xe xr w =
      bornScatteredField3D D cStar nEps nStar xr xe w := by
  simp only [bornScatteredField3D_apply]; congr 1
  refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  rw [HelmholtzPDE.helmholtzGreen3D_comm _ xr x, HelmholtzPDE.helmholtzGreen3D_comm _ xe x]; ring

/-! ### 4. Confocal Imaging Functional, Point Spread Function, Fresnel Kernel, and Trace -/
local notation "hg3" => HelmholtzPDE.helmholtzGreen3D

/-- Virtual imaging domain $D' = \varphi_c(D)$ associated with physical domain $D$. -/
def virtualDomain {d : ℕ} (c cStar : ℝ) (D : Set (EuclideanSpace ℝ (Fin (d + 1)))) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  paraxialMap c cStar '' D

/-- Unfolding identity for `virtualDomain`. -/
theorem virtualDomain_def {d : ℕ} (c cStar : ℝ) (D : Set (EuclideanSpace ℝ (Fin (d + 1)))) :
    virtualDomain c cStar D = paraxialMap c cStar '' D := by rw [virtualDomain]

/-- Membership characterization for `virtualDomain`. -/
@[simp, grind =] theorem mem_virtualDomain_iff {d : ℕ} {c cStar : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin (d + 1)))} {z : EuclideanSpace ℝ (Fin (d + 1))} :
    z ∈ virtualDomain c cStar D ↔ ∃ y ∈ D, paraxialMap c cStar y = z := by
  rw [virtualDomain]; rfl

/-- Confocal backpropagation imaging functional $I^c(z)$ in 3D on $[-\ell, \ell]^2 \times \{0\}$. -/
def imagingFunctional3D (ℓ : ℝ) (Bset : Set ℝ)
    (M : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℂ) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ w in Bset, ∫ xe in probeCube 2 ℓ, ∫ xr in probeCube 2 ℓ,
    starRingEnd ℂ (M (probeEmbed xe) (probeEmbed xr) w) *
      hg3 (w / c) z (probeEmbed xe) * hg3 (w / c) z (probeEmbed xr)

/-- Unfolding identity for `imagingFunctional3D`. -/
theorem imagingFunctional3D_def (ℓ : ℝ) (Bset : Set ℝ)
    (M : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℂ) (c : ℝ) :
    imagingFunctional3D ℓ Bset M c = fun z ↦ ∫ w in Bset, ∫ xe in probeCube 2 ℓ,
      ∫ xr in probeCube 2 ℓ, starRingEnd ℂ (M (probeEmbed xe) (probeEmbed xr) w) *
        hg3 (w / c) z (probeEmbed xe) * hg3 (w / c) z (probeEmbed xr) := by
  ext z; rw [imagingFunctional3D]

/-- Pointwise unfolding identity for `imagingFunctional3D`. -/
@[simp, grind =] theorem imagingFunctional3D_apply (ℓ : ℝ) (Bset : Set ℝ)
    (M : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℂ) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) : imagingFunctional3D ℓ Bset M c z =
      ∫ w in Bset, ∫ xe in probeCube 2 ℓ, ∫ xr in probeCube 2 ℓ,
        starRingEnd ℂ (M (probeEmbed xe) (probeEmbed xr) w) *
          hg3 (w / c) z (probeEmbed xe) * hg3 (w / c) z (probeEmbed xr) := by
  rw [imagingFunctional3D]

/-- Three-dimensional confocal point spread function $F^c(z, y)$. -/
def pointSpreadFunction3D (ℓ : ℝ) (Bset : Set ℝ) (cStar c : ℝ)
    (z y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ w in Bset, ((w ^ 2 : ℝ) : ℂ) * (∫ xr in probeCube 2 ℓ,
    hg3 (w / c) z (probeEmbed xr) * starRingEnd ℂ (hg3 (w / cStar) y (probeEmbed xr))) ^ 2

/-- Unfolding identity for `pointSpreadFunction3D`. -/
theorem pointSpreadFunction3D_def (ℓ : ℝ) (Bset : Set ℝ) (cStar c : ℝ) :
    pointSpreadFunction3D ℓ Bset cStar c = fun z y ↦ ∫ w in Bset, ((w ^ 2 : ℝ) : ℂ) *
      (∫ xr in probeCube 2 ℓ, hg3 (w / c) z (probeEmbed xr) *
        starRingEnd ℂ (hg3 (w / cStar) y (probeEmbed xr))) ^ 2 := by
  ext z y; rw [pointSpreadFunction3D]

/-- Pointwise unfolding identity for `pointSpreadFunction3D`. -/
@[simp, grind =] theorem pointSpreadFunction3D_apply (ℓ : ℝ) (Bset : Set ℝ) (cStar c : ℝ)
    (z y : EuclideanSpace ℝ (Fin 3)) : pointSpreadFunction3D ℓ Bset cStar c z y =
      ∫ w in Bset, ((w ^ 2 : ℝ) : ℂ) * (∫ xr in probeCube 2 ℓ,
        hg3 (w / c) z (probeEmbed xr) * starRingEnd ℂ (hg3 (w / cStar) y (probeEmbed xr))) ^ 2 := by
  rw [pointSpreadFunction3D]

/-- Conjugation-exchange symmetry $\overline{F^c(z, y)} = F^{c^\star}(y, z)$. -/
theorem conj_pointSpreadFunction3D (ℓ : ℝ) (Bset : Set ℝ) (cStar c : ℝ)
    (z y : EuclideanSpace ℝ (Fin 3)) :
    starRingEnd ℂ (pointSpreadFunction3D ℓ Bset cStar c z y) =
      pointSpreadFunction3D ℓ Bset c cStar y z := by
  simp only [pointSpreadFunction3D_apply, ← integral_conj]
  refine MeasureTheory.integral_congr_ae (.of_forall fun w ↦ ?_)
  simp only [map_mul, Complex.conj_ofReal, map_pow, ← integral_conj]; congr 2
  exact MeasureTheory.integral_congr_ae (.of_forall fun xr ↦ by simp [mul_comm])

/-- Matched-speed modulus symmetry
$\lVert F^{c^\star}(z, y) \rVert = \lVert F^{c^\star}(y, z) \rVert$. -/
theorem norm_pointSpreadFunction3D_comm_self (ℓ : ℝ) (Bset : Set ℝ) (cStar : ℝ)
    (z y : EuclideanSpace ℝ (Fin 3)) :
    ‖pointSpreadFunction3D ℓ Bset cStar cStar z y‖ =
      ‖pointSpreadFunction3D ℓ Bset cStar cStar y z‖ := by
  rw [← conj_pointSpreadFunction3D, Complex.norm_conj]

/-- Integral operator representation $I^c(z) = \int_D (n_\varepsilon(y) - n^\star) F^c(z, y)\,dy$
for the homogenized Born measurement matrix under joint product integrability. -/
theorem imagingFunctional3D_born_eq (ℓ : ℝ) (Bset : Set ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (cStar c : ℝ) (nEps : EuclideanSpace ℝ (Fin 3) → ℝ)
    (nStar : ℝ) (z : EuclideanSpace ℝ (Fin 3))
    (hint : IntegrableOn
      (fun q : (ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
          EuclideanSpace ℝ (Fin 3) ↦
        ((q.1.1 ^ 2 : ℝ) : ℂ) * ((nEps q.2 - nStar : ℝ) : ℂ) *
          starRingEnd ℂ (hg3 (q.1.1 / cStar) q.2 (probeEmbed q.1.2.1)) *
          starRingEnd ℂ (hg3 (q.1.1 / cStar) q.2 (probeEmbed q.1.2.2)) *
          hg3 (q.1.1 / c) z (probeEmbed q.1.2.1) * hg3 (q.1.1 / c) z (probeEmbed q.1.2.2))
      ((Bset ×ˢ (probeCube 2 ℓ ×ˢ probeCube 2 ℓ)) ×ˢ D) volume) :
    imagingFunctional3D ℓ Bset (bornScatteredField3D D cStar nEps nStar) c z =
      ∫ y in D, ((nEps y - nStar : ℝ) : ℂ) * pointSpreadFunction3D ℓ Bset cStar c z y := by
  let μB := (volume : Measure ℝ).restrict Bset
  let μP := (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (probeCube 2 ℓ)
  let μD := (volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict D
  let K : (ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 3) → ℂ := fun q ↦
    ((q.1.1 ^ 2 : ℝ) : ℂ) * ((nEps q.2 - nStar : ℝ) : ℂ) *
      starRingEnd ℂ (hg3 (q.1.1 / cStar) q.2 (probeEmbed q.1.2.1)) *
      starRingEnd ℂ (hg3 (q.1.1 / cStar) q.2 (probeEmbed q.1.2.2)) *
      hg3 (q.1.1 / c) z (probeEmbed q.1.2.1) * hg3 (q.1.1 / c) z (probeEmbed q.1.2.2)
  have hint_prod : Integrable K ((μB.prod (μP.prod μP)).prod μD) := by
    rwa [← show ((volume : Measure
          ((ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
            EuclideanSpace ℝ (Fin 3))).restrict
        ((Bset ×ˢ (probeCube 2 ℓ ×ˢ probeCube 2 ℓ)) ×ˢ D)) = (μB.prod (μP.prod μP)).prod μD by
      simp only [μB, μP, μD, Measure.prod_restrict]
      rw [← Measure.volume_eq_prod, ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]]
  have h1 : imagingFunctional3D ℓ Bset (bornScatteredField3D D cStar nEps nStar) c z =
      ∫ w, (∫ xe, (∫ xr, (∫ y, K ((w, xe, xr), y) ∂μD) ∂μP) ∂μP) ∂μB := by
    rw [imagingFunctional3D_apply]
    refine MeasureTheory.integral_congr_ae (.of_forall fun w ↦
      MeasureTheory.integral_congr_ae (.of_forall fun xe ↦
        MeasureTheory.integral_congr_ae (.of_forall fun xr ↦ ?_)))
    dsimp only; rw [bornScatteredField3D_apply, map_mul, Complex.conj_ofReal, ← integral_conj,
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_mul_const,
      ← MeasureTheory.integral_mul_const]
    refine MeasureTheory.integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
    rw [HelmholtzPDE.helmholtzGreen3D_comm (w / cStar) (probeEmbed xr) y]
    simp only [K, map_mul, Complex.conj_ofReal]; ring
  have hL := hint_prod.integral_prod_left
  have hL_eq : ∫ p, (∫ y, K (p, y) ∂μD) ∂(μB.prod (μP.prod μP)) =
      ∫ w, (∫ xe, (∫ xr, (∫ y, K ((w, xe, xr), y) ∂μD) ∂μP) ∂μP) ∂μB := by
    rw [MeasureTheory.integral_prod _ hL]; refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hL.prod_right_ae] with w hw; exact MeasureTheory.integral_prod _ hw
  rw [h1, ← hL_eq, ← MeasureTheory.integral_prod _ hint_prod,
    MeasureTheory.integral_prod_symm _ hint_prod]; refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hint_prod.prod_left_ae] with y hy
  rw [MeasureTheory.integral_prod _ hy, pointSpreadFunction3D_apply,
    ← MeasureTheory.integral_const_mul]; refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hy.prod_right_ae] with w _
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun u ↦ hg3 (w / c) z (probeEmbed u) *
    starRingEnd ℂ (hg3 (w / cStar) y (probeEmbed u))
  simp_rw [show ∀ r : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
    K ((w, r), y) = ((nEps y - nStar : ℝ) : ℂ) * ((w ^ 2 : ℝ) : ℂ) * (g r.1 * g r.2) from
    fun r ↦ by simp only [K, g]; ring]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_prod_mul g g, sq]; ring

local notation "cexp" => Complex.exp
local notation "cI" => Complex.I

/-- Fresnel quadratic-phase aperture integral on $[-1, 1]^d$. -/
def fresnelAperture {d : ℕ} (ξ1 : EuclideanSpace ℝ (Fin d)) (ξ2 : ℝ) : ℂ :=
  ∫ u in unitCubeTransverse d,
    cexp (-cI * ((⟪u, ξ1⟫_ℝ : ℝ) : ℂ) + cI * ((‖u‖ ^ 2 / 2 * ξ2 : ℝ) : ℂ))

/-- Unfolding identity for `fresnelAperture`. -/
theorem fresnelAperture_def {d : ℕ} : (fresnelAperture (d := d)) = fun ξ1 ξ2 ↦
    ∫ u in unitCubeTransverse d,
      cexp (-cI * ((⟪u, ξ1⟫_ℝ : ℝ) : ℂ) + cI * ((‖u‖ ^ 2 / 2 * ξ2 : ℝ) : ℂ)) := by
  ext ξ1 ξ2; rw [fresnelAperture]

/-- Pointwise unfolding identity for `fresnelAperture`. -/
theorem fresnelAperture_apply {d : ℕ} (ξ1 : EuclideanSpace ℝ (Fin d)) (ξ2 : ℝ) :
    fresnelAperture ξ1 ξ2 = ∫ u in unitCubeTransverse d,
      cexp (-cI * ((⟪u, ξ1⟫_ℝ : ℝ) : ℂ) + cI * ((‖u‖ ^ 2 / 2 * ξ2 : ℝ) : ℂ)) := by
  rw [fresnelAperture]

/-- Extended-real volume of `unitCubeTransverse d` equals $2^d$. -/
theorem volume_unitCubeTransverse (d : ℕ) : volume (unitCubeTransverse d) = (2 : ℝ≥0∞) ^ d := by
  rw [show unitCubeTransverse d = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
    Icc (fun _ : Fin d ↦ (-1 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)) by
    ext u; simp only [mem_unitCubeTransverse_iff, mem_preimage, mem_Icc, Pi.le_def]
    exact forall_and,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      isClosed_Icc.nullMeasurableSet, Real.volume_Icc_pi]; norm_num

/-- Real volume of `unitCubeTransverse d` equals $2^d$. -/
@[simp] theorem volume_real_unitCubeTransverse (d : ℕ) :
    volume.real (unitCubeTransverse d) = (2 : ℝ) ^ d := by
  simp [Measure.real, volume_unitCubeTransverse]

/-- Value of `fresnelAperture` at the origin $(0, 0)$. -/
@[simp, grind =] theorem fresnelAperture_zero (d : ℕ) :
    fresnelAperture (0 : EuclideanSpace ℝ (Fin d)) 0 = (2 : ℂ) ^ d := by
  simp [fresnelAperture_apply]

/-- Uniform modulus upper bound $\lVert \mathcal{G}(\xi_1, \xi_2) \rVert \le 2^d$. -/
theorem norm_fresnelAperture_le {d : ℕ} (ξ1 : EuclideanSpace ℝ (Fin d)) (ξ2 : ℝ) :
    ‖fresnelAperture ξ1 ξ2‖ ≤ (2 : ℝ) ^ d := by
  rw [fresnelAperture_apply]
  have hlt := (volume_unitCubeTransverse d).trans_lt (ENNReal.pow_lt_top (by norm_num))
  have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const (C := 1) hlt fun u _ ↦ by
    have hexp : -(cI * ((⟪u, ξ1⟫_ℝ : ℝ) : ℂ)) + cI * ((‖u‖ ^ 2 / 2 * ξ2 : ℝ) : ℂ) =
        ((-(⟪u, ξ1⟫_ℝ) + ‖u‖ ^ 2 / 2 * ξ2 : ℝ) : ℂ) * cI := by push_cast; ring
    exact (congrArg (fun z ↦ ‖cexp z‖) hexp).trans_le
      (Complex.norm_exp_ofReal_mul_I _).le
  simpa [volume_real_unitCubeTransverse] using hle

/-- Strict modulus bound $\lVert \mathcal{G}(\xi_1, \xi_2) \rVert < 2^d$ for $d \ge 1$ whenever
$(\xi_1, \xi_2) \ne (0, 0)$. -/
theorem norm_fresnelAperture_lt {d : ℕ} (hd : 0 < d) {ξ1 : EuclideanSpace ℝ (Fin d)} {ξ2 : ℝ}
    (hne : ξ1 ≠ 0 ∨ ξ2 ≠ 0) : ‖fresnelAperture ξ1 ξ2‖ < (2 : ℝ) ^ d := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ -(⟪u, ξ1⟫_ℝ) + ‖u‖ ^ 2 / 2 * ξ2
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun u ↦ cexp ((ψ u : ℂ) * cI)
  have hf_eq : fresnelAperture ξ1 ξ2 = ∫ u in unitCubeTransverse d, f u := by
    rw [fresnelAperture_apply]; refine MeasureTheory.integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [f, ψ]; congr 1; push_cast; ring
  have hfin := ((volume_unitCubeTransverse d).trans_lt (ENNReal.pow_lt_top (by norm_num))).ne
  rcases ae_eq_const_or_norm_setIntegral_lt_of_norm_le_const hfin
      (.of_forall fun u ↦ (Complex.norm_exp_ofReal_mul_I (ψ u)).le) with hae | hlt
  · exfalso
    let U : Set (EuclideanSpace ℝ (Fin d)) := {u | ∀ i : Fin d, u i ∈ Ioo (-1 : ℝ) 1}
    have hU_open : IsOpen U := by
      rw [show U = ⋂ i : Fin d, (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) ⁻¹' Ioo (-1) 1 by
        ext u; simp [U]]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
    have hf_cont : Continuous f := Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (((continuous_id.inner continuous_const).neg).add
        (((continuous_norm.pow 2).div_const 2).mul continuous_const))).mul continuous_const)
    have heqU : EqOn f (const _ (⨍ u in unitCubeTransverse d, f u)) U :=
      Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset
        (s := U) (t := unitCubeTransverse d) (fun _ hu i ↦ Ioo_subset_Icc_self (hu i)) hae)
        hU_open hf_cont.continuousOn continuousOn_const
    have hf0 : ∀ u ∈ U, f u = 1 := fun u hu ↦ (heqU hu).trans
      ((heqU (show (0 : EuclideanSpace ℝ (Fin d)) ∈ U from
        fun _ ↦ ⟨by norm_num, by norm_num⟩)).symm.trans (by simp [f, ψ]))
    have hray : ∀ (v : EuclideanSpace ℝ (Fin d)), (∀ i, |v i| ≤ 1) → ∀ t ∈ Ioo (-1 : ℝ) 1,
        -(⟪v, ξ1⟫_ℝ) + t * ‖v‖ ^ 2 * ξ2 = 0 := fun v hv t ht ↦ by
      have hmem : ∀ᶠ s in 𝓝 t, s • v ∈ U :=
        (hU_open.preimage (continuous_id.smul continuous_const)).mem_nhds fun i ↦ abs_lt.mp (by
          change |t * v i| < 1; rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg t) (hv i)).trans_lt (abs_lt.mpr ht))
      have hq1 : HasDerivAt (fun s : ℝ ↦ -(s * ⟪v, ξ1⟫_ℝ)) (-(⟪v, ξ1⟫_ℝ)) t :=
        (((hasDerivAt_id t).mul_const (⟪v, ξ1⟫_ℝ)).fun_neg).congr_deriv (by simp)
      have hq2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 * (‖v‖ ^ 2 * ξ2))
          (t * (‖v‖ ^ 2 * ξ2)) t :=
        (((hasDerivAt_pow 2 t).div_const 2).mul_const (‖v‖ ^ 2 * ξ2)).congr_deriv (by
          simp only [Nat.cast_ofNat]; ring)
      have hq : HasDerivAt (fun s : ℝ ↦ -(s * ⟪v, ξ1⟫_ℝ) + s ^ 2 / 2 * (‖v‖ ^ 2 * ξ2))
          (-(⟪v, ξ1⟫_ℝ) + t * ‖v‖ ^ 2 * ξ2) t :=
        (hq1.fun_add hq2).congr_deriv (by ring)
      have hd : HasDerivAt (fun s : ℝ ↦ f (s • v))
          (cexp ((ψ (t • v) : ℂ) * cI) *
            (((-(⟪v, ξ1⟫_ℝ) + t * ‖v‖ ^ 2 * ξ2 : ℝ) : ℂ) * cI)) t := by
        rw [show (fun s : ℝ ↦ f (s • v)) = fun s ↦
          cexp ((((-(s * ⟪v, ξ1⟫_ℝ) + s ^ 2 / 2 * (‖v‖ ^ 2 * ξ2) : ℝ) : ℂ) * cI)) by
          ext s; simp only [f, ψ, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow,
            sq_abs]; congr 1; push_cast; ring,
          ← show (((-(t * ⟪v, ξ1⟫_ℝ) + t ^ 2 / 2 * (‖v‖ ^ 2 * ξ2) : ℝ) : ℂ) * cI) =
            (ψ (t • v) : ℂ) * cI by
          simp only [ψ, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          push_cast; ring]
        exact (Complex.hasDerivAt_exp _).comp t ((hq.ofReal_comp).mul_const cI)
      have hd0 := (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq (hmem.mono fun _ hs ↦ hf0 _ hs)
      rcases mul_eq_zero.mp (hd.unique hd0) with hexp | hmul
      · exact absurd hexp (Complex.exp_ne_zero _)
      · exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right Complex.I_ne_zero)
    rcases hne with hξ1 | hξ2
    · have hv_norm : ‖ξ1‖ ≠ 0 := norm_ne_zero_iff.mpr hξ1
      let v : EuclideanSpace ℝ (Fin d) := ‖ξ1‖⁻¹ • ξ1
      have hv : ∀ i, |v i| ≤ 1 := fun i ↦ (Real.norm_eq_abs _).symm.trans_le
        ((PiLp.norm_apply_le v i).trans_eq (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv_norm]))
      have h0 := hray v hv 0 ⟨by norm_num, by norm_num⟩
      simp only [zero_mul, add_zero, v, real_inner_smul_left, real_inner_self_eq_norm_sq] at h0
      have : ‖ξ1‖⁻¹ * ‖ξ1‖ ^ 2 = ‖ξ1‖ := by field_simp
      exact hv_norm (by linarith)
    · let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
      have he0 : ∀ i, |e0 i| ≤ 1 := fun i ↦ (Real.norm_eq_abs _).symm.trans_le
        ((PiLp.norm_apply_le e0 i).trans_eq (by simp [e0]))
      have h0 := hray e0 he0 0 ⟨by norm_num, by norm_num⟩
      have hhalf := hray e0 he0 (1 / 2) ⟨by norm_num, by norm_num⟩
      rw [show ‖e0‖ = 1 by simp [e0]] at hhalf; exact hξ2 (by linarith)
  · rw [hf_eq]; simpa [volume_real_unitCubeTransverse] using hlt

/-- Evenness of `fresnelAperture` in its first argument. -/
@[simp, grind =] theorem fresnelAperture_neg_fst {d : ℕ} (ξ1 : EuclideanSpace ℝ (Fin d))
    (ξ2 : ℝ) : fresnelAperture (-ξ1) ξ2 = fresnelAperture ξ1 ξ2 := by
  rw [fresnelAperture_apply, fresnelAperture_apply]
  have hset : (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ⁻¹'
      unitCubeTransverse d = unitCubeTransverse d := by
    ext u; simp only [mem_preimage, mem_unitCubeTransverse_iff, mem_Icc]
    exact forall_congr' fun i ↦ by
      change -1 ≤ -u i ∧ -u i ≤ 1 ↔ -1 ≤ u i ∧ u i ≤ 1
      constructor <;> intro h <;> constructor <;> linarith
  rw [← (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (Homeomorph.neg _).measurableEmbedding, hset]
  exact MeasureTheory.integral_congr_ae (.of_forall fun u ↦ by
    simp [inner_neg_left, inner_neg_right, norm_neg])

local notation "pInv" => paraxialMapInv
local notation "pMap" => paraxialMap
local notation "rTr" => rescaledTransverse

/-- Leading-order 3D paraxial PSF in physical coordinates $y$ and $\varphi_c^{-1}(z)$. -/
def paraxialPSF3D (η ℓ0 : ℝ) (B0set : Set ℝ) (cStar c : ℝ)
    (z y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (((η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4 /
      (16 * Real.pi ^ 2 * ‖y‖ * ‖pInv c cStar z‖) ^ 2 : ℝ)) : ℂ) *
    ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) *
      cexp (cI * ((2 * w / (η * cStar) * (‖pInv c cStar z‖ - ‖y‖) : ℝ) : ℂ)) *
      cexp (cI * ((w / cStar * ((c / cStar) ^ 2 - 1) *
        (‖rTr η (pInv c cStar z)‖ ^ 2 / ‖pInv c cStar z‖) : ℝ) : ℂ)) *
      fresnelAperture ((w * ℓ0 / cStar) •
        ((‖pInv c cStar z‖⁻¹ • rTr η (pInv c cStar z)) - (‖y‖⁻¹ • rTr η y)))
        (w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 / ‖pInv c cStar z‖ - 1 / ‖y‖)) ^ 2

/-- Unfolding identity for `paraxialPSF3D`. -/
theorem paraxialPSF3D_def (η ℓ0 : ℝ) (B0set : Set ℝ) (cStar c : ℝ) :
    paraxialPSF3D η ℓ0 B0set cStar c = fun z y ↦
      (((η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4 /
          (16 * Real.pi ^ 2 * ‖y‖ * ‖pInv c cStar z‖) ^ 2 : ℝ)) : ℂ) *
        ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) *
          cexp (cI * ((2 * w / (η * cStar) * (‖pInv c cStar z‖ - ‖y‖) : ℝ) : ℂ)) *
          cexp (cI * ((w / cStar * ((c / cStar) ^ 2 - 1) *
            (‖rTr η (pInv c cStar z)‖ ^ 2 / ‖pInv c cStar z‖) : ℝ) : ℂ)) *
          fresnelAperture ((w * ℓ0 / cStar) •
            ((‖pInv c cStar z‖⁻¹ • rTr η (pInv c cStar z)) - (‖y‖⁻¹ • rTr η y)))
            (w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 / ‖pInv c cStar z‖ - 1 / ‖y‖)) ^ 2 := by
  ext z y; rw [paraxialPSF3D]

/-- Pointwise unfolding identity for `paraxialPSF3D`. -/
@[simp, grind =] theorem paraxialPSF3D_apply (η ℓ0 : ℝ) (B0set : Set ℝ) (cStar c : ℝ)
    (z y : EuclideanSpace ℝ (Fin 3)) : paraxialPSF3D η ℓ0 B0set cStar c z y =
      (((η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4 /
          (16 * Real.pi ^ 2 * ‖y‖ * ‖pInv c cStar z‖) ^ 2 : ℝ)) : ℂ) *
        ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) *
          cexp (cI * ((2 * w / (η * cStar) * (‖pInv c cStar z‖ - ‖y‖) : ℝ) : ℂ)) *
          cexp (cI * ((w / cStar * ((c / cStar) ^ 2 - 1) *
            (‖rTr η (pInv c cStar z)‖ ^ 2 / ‖pInv c cStar z‖) : ℝ) : ℂ)) *
          fresnelAperture ((w * ℓ0 / cStar) •
            ((‖pInv c cStar z‖⁻¹ • rTr η (pInv c cStar z)) - (‖y‖⁻¹ • rTr η y)))
            (w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 / ‖pInv c cStar z‖ - 1 / ‖y‖)) ^ 2 := by
  rw [paraxialPSF3D]

/-- Leading-order 3D paraxial PSF in virtual imaging coordinates $z$ and $\varphi_c(y)$. -/
def paraxialPSF3DBis (η ℓ0 : ℝ) (B0set : Set ℝ) (cStar c : ℝ)
    (z y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (((η⁻¹ * (c / cStar) ^ 2 * ℓ0 ^ 4 /
      (16 * Real.pi ^ 2 * ‖z‖ * ‖pMap c cStar y‖) ^ 2 : ℝ)) : ℂ) *
    ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) *
      cexp (cI * ((2 * w / (η * c) * (‖z‖ - ‖pMap c cStar y‖) : ℝ) : ℂ)) *
      cexp (cI * ((w / c * (1 - (cStar / c) ^ 2) *
        (‖rTr η (pMap c cStar y)‖ ^ 2 / ‖pMap c cStar y‖) : ℝ) : ℂ)) *
      fresnelAperture ((w * ℓ0 / c) •
        ((‖z‖⁻¹ • rTr η z) - (‖pMap c cStar y‖⁻¹ • rTr η (pMap c cStar y))))
        (w * ℓ0 ^ 2 / c * (1 / ‖z‖ - (c / cStar) ^ 2 / ‖pMap c cStar y‖)) ^ 2

/-- Unfolding identity for `paraxialPSF3DBis`. -/
theorem paraxialPSF3DBis_def (η ℓ0 : ℝ) (B0set : Set ℝ) (cStar c : ℝ) :
    paraxialPSF3DBis η ℓ0 B0set cStar c = fun z y ↦
      (((η⁻¹ * (c / cStar) ^ 2 * ℓ0 ^ 4 /
          (16 * Real.pi ^ 2 * ‖z‖ * ‖pMap c cStar y‖) ^ 2 : ℝ)) : ℂ) *
        ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) *
          cexp (cI * ((2 * w / (η * c) * (‖z‖ - ‖pMap c cStar y‖) : ℝ) : ℂ)) *
          cexp (cI * ((w / c * (1 - (cStar / c) ^ 2) *
            (‖rTr η (pMap c cStar y)‖ ^ 2 / ‖pMap c cStar y‖) : ℝ) : ℂ)) *
          fresnelAperture ((w * ℓ0 / c) •
            ((‖z‖⁻¹ • rTr η z) - (‖pMap c cStar y‖⁻¹ • rTr η (pMap c cStar y))))
            (w * ℓ0 ^ 2 / c * (1 / ‖z‖ - (c / cStar) ^ 2 / ‖pMap c cStar y‖)) ^ 2 := by
  ext z y; rw [paraxialPSF3DBis]

/-- Pointwise unfolding identity for `paraxialPSF3DBis`. -/
@[simp, grind =] theorem paraxialPSF3DBis_apply (η ℓ0 : ℝ) (B0set : Set ℝ) (cStar c : ℝ)
    (z y : EuclideanSpace ℝ (Fin 3)) : paraxialPSF3DBis η ℓ0 B0set cStar c z y =
      (((η⁻¹ * (c / cStar) ^ 2 * ℓ0 ^ 4 /
          (16 * Real.pi ^ 2 * ‖z‖ * ‖pMap c cStar y‖) ^ 2 : ℝ)) : ℂ) *
        ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) *
          cexp (cI * ((2 * w / (η * c) * (‖z‖ - ‖pMap c cStar y‖) : ℝ) : ℂ)) *
          cexp (cI * ((w / c * (1 - (cStar / c) ^ 2) *
            (‖rTr η (pMap c cStar y)‖ ^ 2 / ‖pMap c cStar y‖) : ℝ) : ℂ)) *
          fresnelAperture ((w * ℓ0 / c) •
            ((‖z‖⁻¹ • rTr η z) - (‖pMap c cStar y‖⁻¹ • rTr η (pMap c cStar y))))
            (w * ℓ0 ^ 2 / c * (1 / ‖z‖ - (c / cStar) ^ 2 / ‖pMap c cStar y‖)) ^ 2 := by
  rw [paraxialPSF3DBis]

/-- Confocal trace $\mathcal{F}_{y_0}(c) = F^c(\varphi_c(y_0), y_0)$. -/
def confocalTrace3D (ℓ : ℝ) (Bset : Set ℝ) (cStar : ℝ) (y0 : EuclideanSpace ℝ (Fin 3))
    (c : ℝ) : ℂ :=
  pointSpreadFunction3D ℓ Bset cStar c (paraxialMap c cStar y0) y0

/-- Unfolding identity for `confocalTrace3D`. -/
theorem confocalTrace3D_def (ℓ : ℝ) (Bset : Set ℝ) (cStar : ℝ)
    (y0 : EuclideanSpace ℝ (Fin 3)) : confocalTrace3D ℓ Bset cStar y0 =
      fun c ↦ pointSpreadFunction3D ℓ Bset cStar c (paraxialMap c cStar y0) y0 := by
  ext c; rw [confocalTrace3D]

/-- Pointwise unfolding identity for `confocalTrace3D`. -/
@[simp, grind =] theorem confocalTrace3D_apply (ℓ : ℝ) (Bset : Set ℝ) (cStar : ℝ)
    (y0 : EuclideanSpace ℝ (Fin 3)) (c : ℝ) : confocalTrace3D ℓ Bset cStar y0 c =
      pointSpreadFunction3D ℓ Bset cStar c (paraxialMap c cStar y0) y0 := by
  rw [confocalTrace3D]

/-- Leading-order paraxial confocal trace using `paraxialPSF3D`. -/
def paraxialConfocalTrace3D (η ℓ0 : ℝ) (B0set : Set ℝ) (cStar : ℝ)
    (y0 : EuclideanSpace ℝ (Fin 3)) (c : ℝ) : ℂ :=
  paraxialPSF3D η ℓ0 B0set cStar c (paraxialMap c cStar y0) y0

/-- Unfolding identity for `paraxialConfocalTrace3D`. -/
theorem paraxialConfocalTrace3D_def (η ℓ0 : ℝ) (B0set : Set ℝ) (cStar : ℝ)
    (y0 : EuclideanSpace ℝ (Fin 3)) : paraxialConfocalTrace3D η ℓ0 B0set cStar y0 =
      fun c ↦ paraxialPSF3D η ℓ0 B0set cStar c (paraxialMap c cStar y0) y0 := by
  ext c; rw [paraxialConfocalTrace3D]

/-- Pointwise unfolding identity for `paraxialConfocalTrace3D`. -/
@[simp, grind =] theorem paraxialConfocalTrace3D_apply (η ℓ0 : ℝ) (B0set : Set ℝ) (cStar : ℝ)
    (y0 : EuclideanSpace ℝ (Fin 3)) (c : ℝ) : paraxialConfocalTrace3D η ℓ0 B0set cStar y0 c =
      paraxialPSF3D η ℓ0 B0set cStar c (paraxialMap c cStar y0) y0 := by
  rw [paraxialConfocalTrace3D]

/-! ### 5. Focal Spot and Dual Focal Spot Definitions -/
local notation "psf3" => pointSpreadFunction3D

/-- Level set $\{z \in \mathbb{R}^3 \mid \lVert F^c(z, y_0) \rVert = \Theta\}$ of the 3D PSF. -/
def psfLevelSet3D (ℓ : ℝ) (Bset : Set ℝ) (cStar c : ℝ) (y0 : EuclideanSpace ℝ (Fin 3))
    (Θ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {z | ‖psf3 ℓ Bset cStar c z y0‖ = Θ}

/-- Unfolding identity for `psfLevelSet3D`. -/
theorem psfLevelSet3D_def (ℓ : ℝ) (Bset : Set ℝ) (cStar c : ℝ) (y0 : EuclideanSpace ℝ (Fin 3))
    (Θ : ℝ) : psfLevelSet3D ℓ Bset cStar c y0 Θ = {z | ‖psf3 ℓ Bset cStar c z y0‖ = Θ} := by
  rw [psfLevelSet3D]

/-- Membership characterization for `psfLevelSet3D`. -/
@[simp, grind =] theorem mem_psfLevelSet3D_iff {ℓ : ℝ} {Bset : Set ℝ} {cStar c : ℝ}
    {y0 : EuclideanSpace ℝ (Fin 3)} {Θ : ℝ} {z : EuclideanSpace ℝ (Fin 3)} :
    z ∈ psfLevelSet3D ℓ Bset cStar c y0 Θ ↔ ‖psf3 ℓ Bset cStar c z y0‖ = Θ := by
  rw [psfLevelSet3D]; rfl

/-- Focal spot $\Omega' \subseteq D'$ at $L^1$ concentration threshold $\delta$ and speed $c$. -/
def IsFocalSpot3D (D' : Set (EuclideanSpace ℝ (Fin 3))) (ℓ : ℝ) (Bset : Set ℝ) (cStar c δ : ℝ)
    (y0 : EuclideanSpace ℝ (Fin 3)) (Ω' : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  Ω' ⊆ D' ∧ ∫ z in D' \ closure Ω', ‖psf3 ℓ Bset cStar c z y0‖ <
    δ * ∫ z in D', ‖psf3 ℓ Bset cStar c z y0‖

/-- Unfolding identity for `IsFocalSpot3D`. -/
theorem isFocalSpot3D_def (D' : Set (EuclideanSpace ℝ (Fin 3))) (ℓ : ℝ) (Bset : Set ℝ)
    (cStar c δ : ℝ) (y0 : EuclideanSpace ℝ (Fin 3)) (Ω' : Set (EuclideanSpace ℝ (Fin 3))) :
    IsFocalSpot3D D' ℓ Bset cStar c δ y0 Ω' = (Ω' ⊆ D' ∧
      ∫ z in D' \ closure Ω', ‖psf3 ℓ Bset cStar c z y0‖ <
        δ * ∫ z in D', ‖psf3 ℓ Bset cStar c z y0‖) := by
  rw [IsFocalSpot3D]

/-- Logical equivalence unfolding `IsFocalSpot3D`. -/
@[simp, grind =] theorem isFocalSpot3D_iff {D' : Set (EuclideanSpace ℝ (Fin 3))} {ℓ : ℝ}
    {Bset : Set ℝ} {cStar c δ : ℝ} {y0 : EuclideanSpace ℝ (Fin 3)}
    {Ω' : Set (EuclideanSpace ℝ (Fin 3))} : IsFocalSpot3D D' ℓ Bset cStar c δ y0 Ω' ↔
      Ω' ⊆ D' ∧ ∫ z in D' \ closure Ω', ‖psf3 ℓ Bset cStar c z y0‖ <
        δ * ∫ z in D', ‖psf3 ℓ Bset cStar c z y0‖ := by
  rw [IsFocalSpot3D]

/-- Dual focal spot $\Omega \subseteq D$ at $L^1$ concentration threshold $\delta$ and speed $c$.
-/
def IsDualFocalSpot3D (D : Set (EuclideanSpace ℝ (Fin 3))) (ℓ : ℝ) (Bset : Set ℝ) (cStar c δ : ℝ)
    (z0 : EuclideanSpace ℝ (Fin 3)) (Ω : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  Ω ⊆ D ∧ ∫ y in D \ closure Ω, ‖psf3 ℓ Bset cStar c z0 y‖ <
    δ * ∫ y in D, ‖psf3 ℓ Bset cStar c z0 y‖

/-- Unfolding identity for `IsDualFocalSpot3D`. -/
theorem isDualFocalSpot3D_def (D : Set (EuclideanSpace ℝ (Fin 3))) (ℓ : ℝ) (Bset : Set ℝ)
    (cStar c δ : ℝ) (z0 : EuclideanSpace ℝ (Fin 3)) (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    IsDualFocalSpot3D D ℓ Bset cStar c δ z0 Ω = (Ω ⊆ D ∧
      ∫ y in D \ closure Ω, ‖psf3 ℓ Bset cStar c z0 y‖ <
        δ * ∫ y in D, ‖psf3 ℓ Bset cStar c z0 y‖) := by
  rw [IsDualFocalSpot3D]

/-- Logical equivalence unfolding `IsDualFocalSpot3D`. -/
@[simp, grind =] theorem isDualFocalSpot3D_iff {D : Set (EuclideanSpace ℝ (Fin 3))} {ℓ : ℝ}
    {Bset : Set ℝ} {cStar c δ : ℝ} {z0 : EuclideanSpace ℝ (Fin 3)}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} : IsDualFocalSpot3D D ℓ Bset cStar c δ z0 Ω ↔
      Ω ⊆ D ∧ ∫ y in D \ closure Ω, ‖psf3 ℓ Bset cStar c z0 y‖ <
        δ * ∫ y in D, ‖psf3 ℓ Bset cStar c z0 y‖ := by
  rw [IsDualFocalSpot3D]

/-- Anisotropic dual-focal-spot rescaling $\Upsilon(\Omega)$. -/
def rescaledDualSpot {d : ℕ} (η : ℝ) (y0 : EuclideanSpace ℝ (Fin (d + 1)))
    (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {w | y0 + focalShift η (transverseProj w) (axialCoord w) ∈ Ω}

/-- Unfolding identity for `rescaledDualSpot`. -/
theorem rescaledDualSpot_def {d : ℕ} (η : ℝ) (y0 : EuclideanSpace ℝ (Fin (d + 1)))
    (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) :
    rescaledDualSpot η y0 Ω =
      {w | y0 + focalShift η (transverseProj w) (axialCoord w) ∈ Ω} := by
  rw [rescaledDualSpot]

/-- Membership characterization for `rescaledDualSpot`. -/
@[simp, grind =] theorem mem_rescaledDualSpot_iff {d : ℕ} {η : ℝ}
    {y0 : EuclideanSpace ℝ (Fin (d + 1))} {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {w : EuclideanSpace ℝ (Fin (d + 1))} :
    w ∈ rescaledDualSpot η y0 Ω ↔
      y0 + focalShift η (transverseProj w) (axialCoord w) ∈ Ω := by
  rw [rescaledDualSpot]; rfl

/-! ### 6. Stationary Random Medium, Discrete Inclusions, and Covariance Function -/
section RandomMedium
variable {d : ℕ} {Ω : Type*}

/-- Stationary random field condition $f(x + y, \varpi) = f(x, y +ᵥ \varpi)$ almost surely. -/
def IsStationaryField [MeasurableSpace Ω] [AddAction (EuclideanSpace ℝ (Fin d)) Ω] (P : Measure Ω)
    (f : EuclideanSpace ℝ (Fin d) → Ω → ℝ) : Prop :=
  Measurable (uncurry f) ∧ ∀ x y : EuclideanSpace ℝ (Fin d), ∀ᵐ ϖ ∂P, f (x + y) ϖ = f x (y +ᵥ ϖ)

/-- Unfolding identity for `IsStationaryField`. -/
theorem isStationaryField_def [MeasurableSpace Ω] [AddAction (EuclideanSpace ℝ (Fin d)) Ω]
    (P : Measure Ω) (f : EuclideanSpace ℝ (Fin d) → Ω → ℝ) : IsStationaryField P f =
      (Measurable (uncurry f) ∧
        ∀ x y : EuclideanSpace ℝ (Fin d), ∀ᵐ ϖ ∂P, f (x + y) ϖ = f x (y +ᵥ ϖ)) := by
  rw [IsStationaryField]

/-- Logical equivalence unfolding `IsStationaryField`. -/
@[simp, grind =] theorem isStationaryField_iff [MeasurableSpace Ω]
    [AddAction (EuclideanSpace ℝ (Fin d)) Ω] {P : Measure Ω}
    {f : EuclideanSpace ℝ (Fin d) → Ω → ℝ} : IsStationaryField P f ↔
      Measurable (uncurry f) ∧
        ∀ x y : EuclideanSpace ℝ (Fin d), ∀ᵐ ϖ ∂P, f (x + y) ϖ = f x (y +ᵥ ϖ) := by
  rw [IsStationaryField]

/-- Micro-scale rescaled random field $f_\varepsilon(x, \varpi) = f(\varepsilon^{-1} x, \varpi)$.
-/
def rescaledField (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ϖ : Ω) : ℝ :=
  f (ε⁻¹ • x) ϖ

/-- Unfolding identity for `rescaledField`. -/
theorem rescaledField_def (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → Ω → ℝ) :
    rescaledField ε f = fun x ϖ ↦ f (ε⁻¹ • x) ϖ := by ext x ϖ; rw [rescaledField]

/-- Pointwise unfolding identity for `rescaledField`. -/
@[simp, grind =] theorem rescaledField_apply (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ϖ : Ω) : rescaledField ε f x ϖ = f (ε⁻¹ • x) ϖ := by
  rw [rescaledField]

/-- Covariance function $C(x) = \mathrm{Cov}(f(x), f(0))$ of a random field $f$. -/
def fieldCovariance [MeasurableSpace Ω] (P : Measure Ω) (f : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  covariance (f x) (f 0) P

/-- Unfolding identity for `fieldCovariance`. -/
theorem fieldCovariance_def [MeasurableSpace Ω] (P : Measure Ω)
    (f : EuclideanSpace ℝ (Fin d) → Ω → ℝ) :
    fieldCovariance P f = fun x ↦ covariance (f x) (f 0) P := by
  ext x; rw [fieldCovariance]

/-- Pointwise unfolding identity for `fieldCovariance`. -/
@[simp, grind =] theorem fieldCovariance_apply [MeasurableSpace Ω] (P : Measure Ω)
    (f : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fieldCovariance P f x = covariance (f x) (f 0) P := by rw [fieldCovariance]

/-- Union of random scatterer inclusions on $\mathbb{R}^d$. -/
def inclusionUnion (centers : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (Q : Set (EuclideanSpace ℝ (Fin d))) (ϖ : Ω) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ i : ℕ, {y | y - centers i ϖ ∈ Q}

/-- Unfolding identity for `inclusionUnion`. -/
theorem inclusionUnion_def (centers : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (Q : Set (EuclideanSpace ℝ (Fin d))) (ϖ : Ω) :
    inclusionUnion centers Q ϖ = ⋃ i : ℕ, {y | y - centers i ϖ ∈ Q} := by rw [inclusionUnion]

/-- Membership characterization for `inclusionUnion`. -/
@[simp, grind =] theorem mem_inclusionUnion_iff {centers : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {Q : Set (EuclideanSpace ℝ (Fin d))} {ϖ : Ω} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ inclusionUnion centers Q ϖ ↔ ∃ i : ℕ, y - centers i ϖ ∈ Q := by
  rw [inclusionUnion]; exact mem_iUnion

/-- Discrete random scatterer refractive-index field on $\mathbb{R}^d$. -/
def inclusionIndex (n0 : ℝ) (centers : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (Q : Set (EuclideanSpace ℝ (Fin d))) (nGrain : ℕ → Ω → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ϖ : Ω) : ℝ :=
  n0 * (closure (inclusionUnion centers Q ϖ))ᶜ.indicator 1 x +
    ∑' i : ℕ, {y : EuclideanSpace ℝ (Fin d) | y - centers i ϖ ∈ Q}.indicator
      (fun _ ↦ nGrain i ϖ) x

/-- Unfolding identity for `inclusionIndex`. -/
theorem inclusionIndex_def (n0 : ℝ) (centers : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (Q : Set (EuclideanSpace ℝ (Fin d))) (nGrain : ℕ → Ω → ℝ) :
    inclusionIndex n0 centers Q nGrain = fun x ϖ ↦
      n0 * (closure (inclusionUnion centers Q ϖ))ᶜ.indicator 1 x + ∑' i : ℕ,
        {y : EuclideanSpace ℝ (Fin d) | y - centers i ϖ ∈ Q}.indicator
          (fun _ ↦ nGrain i ϖ) x := by
  ext x ϖ; rw [inclusionIndex]

/-- Pointwise unfolding identity for `inclusionIndex`. -/
@[simp, grind =] theorem inclusionIndex_apply (n0 : ℝ) (centers : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (Q : Set (EuclideanSpace ℝ (Fin d))) (nGrain : ℕ → Ω → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ϖ : Ω) : inclusionIndex n0 centers Q nGrain x ϖ =
      n0 * (closure (inclusionUnion centers Q ϖ))ᶜ.indicator 1 x + ∑' i : ℕ,
        {y : EuclideanSpace ℝ (Fin d) | y - centers i ϖ ∈ Q}.indicator
          (fun _ ↦ nGrain i ϖ) x := by
  rw [inclusionIndex]
end RandomMedium

end Papers.arxiv_2505_07566

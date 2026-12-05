module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Visbech, Anders Melander, Allan Peter
   Engsig-Karup, "FNPF-SEM: A parallel spectral element model in Firedrake for fully nonlinear
   water wave simulations", arXiv:2506.09435, https://arxiv.org/abs/2506.09435. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RotationalWaterWaves.DispersionRelation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three-Dimensional Potential Flow, Zakharov Free-Surface Equations, and Linear Wave Dispersion

This module formalizes the three-dimensional potential-flow water-wave model, boundary
decomposition, strong Laplace boundary value problem, Zakharov kinematic and dynamic free-surface
evolution equations, linearized potential-flow (LPF) reduction, and exact three-dimensional Airy
progressive wave dispersion relation under standard Lean axioms.

## Main declarations

* **Euclidean coordinates, fluid domains, and boundary decomposition**:
  `HorizPoint`, `SpacePoint`, `projHorizCLM`, `vertCoordCLM`, `liftPointCLM`, `liftPoint`,
  `timeDomain`, `stdGravity`, `stdGravity_pos`, `fnpfFluidDomain`, `lpfFluidDomain`,
  `fnpfFluidDomain_zero_eq_lpfFluidDomain`, `isOpen_fnpfFluidDomain`, `fnpfFluidDomain_nonempty`,
  `freeSurfaceBoundary`, `lpfFreeSurfaceBoundary`, `bathymetryBoundary`, `lateralBoundary`,
  `disjoint_freeSurfaceBoundary_bathymetryBoundary`, `frontier_fnpfFluidDomain`.
* **Potential-flow differential operators and strong Laplace boundary value problem**:
  `partialX`, `partialY`, `partialZ`, `verticalVel`, `partialHorizX`, `partialHorizY`,
  `spatialGrad`, `horizGrad`, `liftHorizGrad`, `spatialDiv`, `spatialCurl`, `spatialLaplacian`,
  `spatialCurl_spatialGrad_eq_zero`, `spatialDiv_spatialGrad_eq_spatialLaplacian`,
  `bathymetryOutwardNormal`, `inner_spatialGrad_bathymetryOutwardNormal_eq_zero_iff`,
  `IsStrongLaplaceSolution`, `IsStrongLaplaceSolution.sub_of_eq_on_freeSurface`,
  `eq_const_on_vertical_column_of_harmonic`,
  `IsStrongLaplaceSolution.unique_of_spatialGrad_sub_eq_zero`.
* **Zakharov and Eulerian free-surface equations and multivariable chain-rule equivalence**:
  `surfacePotential`, `surfaceVertVel`, `zakharovKinematicRHS`, `zakharovDynamicRHS`,
  `IsZakharovFreeSurfaceAt`, `IsZakharovFreeSurfaceOn`, `IsEulerianFreeSurfaceAt`,
  `IsEulerianFreeSurfaceOn`, `horizGrad_surfacePotential`, `timeDeriv_surfacePotential`,
  `isZakharovFreeSurfaceAt_iff_isEulerianFreeSurfaceAt`,
  `isZakharovFreeSurfaceOn_iff_isEulerianFreeSurfaceOn`.
* **Linearized potential flow (LPF) and exact 3D Airy progressive waves**:
  `lpfKinematicRHS`, `lpfDynamicRHS`, `IsLPFFreeSurfaceAt`, `IsLPFFreeSurfaceOn`,
  `hasDerivAt_scaled_zakharovKinematicRHS_zero`, `hasDerivAt_scaled_zakharovDynamicRHS_zero`,
  `hasDerivAt_scaled_zakharovRHS_zero`, `airyEta`, `airyPotential`,
  `spatialLaplacian_airyPotential_eq_zero`, `partialZ_airyPotential_at_bed`,
  `airyPotential_periodic_of_inner_mem_two_pi_int`, `isLPFFreeSurfaceOn_airyWave_iff`,
  `airy_lpf_nonvacuous_witness`.

## Source correspondence

* `Texts/Mathematical_model.tex`:
  3D fluid domain $\Omega \subset \mathbb{R}^3$, time domain $\mathcal{T} = [0, \infty)$, and
  boundary decomposition $\Gamma = \Gamma^{\eta} \cup \Gamma^{\mathrm{b}} \cup
  \Gamma^{\mathrm{w}} \cup \Gamma^{\mathrm{p}}$ in FNPF ($z = \eta$) and LPF ($z = 0$) settings.
* `Texts/Mathematical_model.tex`:
  potential-flow velocity $\boldsymbol{u} = \nabla \phi$, irrotationality, incompressibility-Laplace
  equivalence, bathymetry normal condition, and strong Laplace boundary value problem.
* `Texts/Mathematical_model.tex`:
  Zakharov free-surface kinematic and dynamic equations with $g = 9.82\,\mathrm{m/s^2}$ and exact
  equivalence with classical Eulerian kinematic and Bernoulli free-surface conditions.
* `Texts/Mathematical_model.tex` (linearized model remark) and
  `Texts/Numerical_discretization.tex` (periodic linear wave initialization):
  first-order amplitude linearization to LPF and 3D Airy progressive wave dispersion bridge to
  `WaterWave.capillaryGravityFreqSq`.

## Formalization Notes

None in Section 2.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2506_09435

/-! ### 1. Euclidean Coordinates, Fluid Domains, and Boundary Decomposition -/

/-- Horizontal point $(x, y)$ in the two-dimensional Euclidean plane $\mathbb{R}^2$. -/
abbrev HorizPoint : Type := EuclideanSpace ℝ (Fin 2)

/-- Spatial point $\boldsymbol{x} = (x, y, z)$ in three-dimensional Euclidean space $\mathbb{R}^3$,
with $(x, y)$ spanning the horizontal plane and $z$ oriented positively upwards. -/
abbrev SpacePoint : Type := EuclideanSpace ℝ (Fin 3)

/-- Continuous linear horizontal projection $(x, y, z) \mapsto (x, y)$ from $\mathbb{R}^3$ onto
$\mathbb{R}^2$. -/
def projHorizCLM : SpacePoint →L[ℝ] HorizPoint :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦ EuclideanSpace.proj (Fin.castSucc i))
/-- Defining formula for `projHorizCLM`. -/
theorem projHorizCLM_def : projHorizCLM =
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ EuclideanSpace.proj (Fin.castSucc i)) := rfl
/-- Coordinate evaluation of `projHorizCLM` on `Fin 2`. -/
@[simp, grind =] theorem projHorizCLM_apply (q : SpacePoint) (i : Fin 2) :
    projHorizCLM q i = q (Fin.castSucc i) := rfl

/-- Continuous linear vertical coordinate functional $(x, y, z) \mapsto z$ on $\mathbb{R}^3$. -/
def vertCoordCLM : SpacePoint →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
/-- Defining formula for `vertCoordCLM`. -/
theorem vertCoordCLM_def : vertCoordCLM = EuclideanSpace.proj (2 : Fin 3) := rfl
/-- Coordinate evaluation of `vertCoordCLM`. -/
@[simp, grind =] theorem vertCoordCLM_apply (q : SpacePoint) : vertCoordCLM q = q 2 := rfl

/-- Continuous linear embedding $((x, y), z) \mapsto (x, y, z)$ from $\mathbb{R}^2 \times
\mathbb{R}$ into $\mathbb{R}^3$. -/
def liftPointCLM : HorizPoint × ℝ →L[ℝ] SpacePoint :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k : Fin 3 ↦
      Fin.lastCases (ContinuousLinearMap.snd ℝ HorizPoint ℝ)
        (fun i : Fin 2 ↦ (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ HorizPoint ℝ)) k)
/-- Defining formula for `liftPointCLM`. -/
theorem liftPointCLM_def : liftPointCLM =
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : Fin 3 ↦
        Fin.lastCases (ContinuousLinearMap.snd ℝ HorizPoint ℝ)
          (fun i : Fin 2 ↦ (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ HorizPoint ℝ))
          k) := rfl

/-- Spatial point constructor lifting $p = (x, y) \in \mathbb{R}^2$ and $z \in \mathbb{R}$ to
$(x, y, z) \in \mathbb{R}^3$. -/
def liftPoint (p : HorizPoint) (z : ℝ) : SpacePoint := liftPointCLM (p, z)
/-- Defining formula for `liftPoint`. -/
theorem liftPoint_def (p : HorizPoint) (z : ℝ) : liftPoint p z = liftPointCLM (p, z) := rfl
/-- Evaluation of `liftPointCLM` on `(p, z)` as `liftPoint p z`. -/
@[simp, grind =] theorem liftPointCLM_apply (pz : HorizPoint × ℝ) :
    liftPointCLM pz = liftPoint pz.1 pz.2 := rfl
/-- First horizontal coordinate of `liftPoint p z`. -/
@[simp, grind =] theorem liftPoint_apply_zero (p : HorizPoint) (z : ℝ) : liftPoint p z 0 = p 0 :=
  rfl
/-- Second horizontal coordinate of `liftPoint p z`. -/
@[simp, grind =] theorem liftPoint_apply_one (p : HorizPoint) (z : ℝ) : liftPoint p z 1 = p 1 :=
  rfl
/-- Vertical coordinate of `liftPoint p z`. -/
@[simp, grind =] theorem liftPoint_apply_two (p : HorizPoint) (z : ℝ) : liftPoint p z 2 = z := rfl
/-- Horizontal coordinate of `liftPoint p z` at `Fin.castSucc i`. -/
@[simp, grind =] theorem liftPoint_apply_castSucc (p : HorizPoint) (z : ℝ) (i : Fin 2) :
    liftPoint p z (Fin.castSucc i) = p i := by fin_cases i <;> rfl
/-- Horizontal projection of `liftPoint p z` recovers `p`. -/
@[simp, grind =] theorem projHorizCLM_liftPoint (p : HorizPoint) (z : ℝ) :
    projHorizCLM (liftPoint p z) = p := by ext i; fin_cases i <;> rfl
/-- Vertical coordinate of `liftPoint p z` recovers `z`. -/
@[grind =] theorem vertCoordCLM_liftPoint (p : HorizPoint) (z : ℝ) :
    vertCoordCLM (liftPoint p z) = z := rfl
/-- Reconstructing `q : SpacePoint` from its horizontal projection and vertical coordinate. -/
@[grind =] theorem liftPoint_projHoriz_vertCoord (q : SpacePoint) :
    liftPoint (projHorizCLM q) (vertCoordCLM q) = q := by ext k; fin_cases k <;> rfl
/-- Additivity of `liftPoint` in both arguments. -/
theorem liftPoint_add (p₁ p₂ : HorizPoint) (z₁ z₂ : ℝ) :
    liftPoint (p₁ + p₂) (z₁ + z₂) = liftPoint p₁ z₁ + liftPoint p₂ z₂ :=
  liftPointCLM.map_add (p₁, z₁) (p₂, z₂)
/-- Scalar multiplication law for `liftPoint`. -/
theorem liftPoint_smul (c : ℝ) (p : HorizPoint) (z : ℝ) :
    liftPoint (c • p) (c * z) = c • liftPoint p z := liftPointCLM.map_smul c (p, z)
/-- Zero vector identity `liftPoint 0 0 = 0`. -/
@[simp, grind =] theorem liftPoint_zero : liftPoint 0 0 = 0 := liftPointCLM.map_zero

/-- Euclidean inner product on `HorizPoint` expanded in coordinates. -/
theorem horizPoint_inner_eq (p₁ p₂ : HorizPoint) : ⟪p₁, p₂⟫ = p₁ 0 * p₂ 0 + p₁ 1 * p₂ 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
/-- Euclidean inner product on `SpacePoint` expanded in coordinates. -/
theorem spacePoint_inner_eq (q₁ q₂ : SpacePoint) :
    ⟪q₁, q₂⟫ = q₁ 0 * q₂ 0 + q₁ 1 * q₂ 1 + q₁ 2 * q₂ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
/-- Inner product of two lifted points decomposes into horizontal and vertical inner products. -/
@[simp, grind =] theorem inner_liftPoint (p₁ p₂ : HorizPoint) (z₁ z₂ : ℝ) :
    ⟪liftPoint p₁ z₁, liftPoint p₂ z₂⟫ = ⟪p₁, p₂⟫ + z₁ * z₂ := by
  rw [spacePoint_inner_eq, horizPoint_inner_eq]; simp
/-- Squared Euclidean norm of `liftPoint p z` equals `‖p‖ ^ 2 + z ^ 2`. -/
@[simp, grind =] theorem norm_sq_liftPoint (p : HorizPoint) (z : ℝ) :
    ‖liftPoint p z‖ ^ 2 = ‖p‖ ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_two]; simp
/-- Fréchet derivative of `projHorizCLM` at any spatial point `q`. -/
theorem hasFDerivAt_projHorizCLM (q : SpacePoint) : HasFDerivAt projHorizCLM projHorizCLM q :=
  projHorizCLM.hasFDerivAt
/-- Fréchet derivative of `vertCoordCLM` at any spatial point `q`. -/
theorem hasFDerivAt_vertCoordCLM (q : SpacePoint) : HasFDerivAt vertCoordCLM vertCoordCLM q :=
  vertCoordCLM.hasFDerivAt
/-- Fréchet derivative of `liftPointCLM` at any pair `pz`. -/
theorem hasFDerivAt_liftPointCLM (pz : HorizPoint × ℝ) :
    HasFDerivAt liftPointCLM liftPointCLM pz := liftPointCLM.hasFDerivAt

/-- Nonnegative simulation time domain $\mathcal{T} = [0, \infty)$. -/
def timeDomain : Set ℝ := Set.Ici 0
/-- Defining formula for `timeDomain`. -/
theorem timeDomain_def : timeDomain = Set.Ici 0 := rfl
/-- Membership characterization of `timeDomain`. -/
@[simp, grind =] theorem mem_timeDomain {t : ℝ} : t ∈ timeDomain ↔ 0 ≤ t := Iff.rfl

/-- Standard gravitational acceleration $g = 9.82\,\mathrm{m/s^2}$. -/
def stdGravity : ℝ := 9.82
/-- Defining value of `stdGravity`. -/
theorem stdGravity_def : stdGravity = 9.82 := rfl
/-- Strict positivity of standard gravitational acceleration `stdGravity`. -/
theorem stdGravity_pos : 0 < stdGravity := by rw [stdGravity_def]; norm_num

/-- Fully nonlinear potential-flow (FNPF) instantaneous fluid domain
$\Omega(t) = \{(x, y, z) \in \mathbb{R}^3 : (x, y) \in D,\; -h(x, y) < z < \eta((x, y), t)\}$. -/
def fnpfFluidDomain (D : Set HorizPoint) (h : HorizPoint → ℝ)
    (η : HorizPoint × ℝ → ℝ) (t : ℝ) : Set SpacePoint :=
  { q | projHorizCLM q ∈ D ∧ -h (projHorizCLM q) < vertCoordCLM q ∧
      vertCoordCLM q < η (projHorizCLM q, t) }
/-- Defining formula for `fnpfFluidDomain`. -/
theorem fnpfFluidDomain_def (D : Set HorizPoint) (h : HorizPoint → ℝ)
    (η : HorizPoint × ℝ → ℝ) (t : ℝ) : fnpfFluidDomain D h η t =
      { q | projHorizCLM q ∈ D ∧ -h (projHorizCLM q) < vertCoordCLM q ∧
          vertCoordCLM q < η (projHorizCLM q, t) } := rfl
/-- Membership characterization of `fnpfFluidDomain`. -/
@[simp, grind =] theorem mem_fnpfFluidDomain {D : Set HorizPoint} {h : HorizPoint → ℝ}
    {η : HorizPoint × ℝ → ℝ} {t : ℝ} {q : SpacePoint} :
    q ∈ fnpfFluidDomain D h η t ↔
      projHorizCLM q ∈ D ∧ -h (projHorizCLM q) < vertCoordCLM q ∧
        vertCoordCLM q < η (projHorizCLM q, t) := Iff.rfl

/-- Linearized potential-flow (LPF) time-independent fluid domain bounded above by $z = 0$. -/
def lpfFluidDomain (D : Set HorizPoint) (h : HorizPoint → ℝ) : Set SpacePoint :=
  { q | projHorizCLM q ∈ D ∧ -h (projHorizCLM q) < vertCoordCLM q ∧ vertCoordCLM q < 0 }
/-- Defining formula for `lpfFluidDomain`. -/
theorem lpfFluidDomain_def (D : Set HorizPoint) (h : HorizPoint → ℝ) : lpfFluidDomain D h =
    { q | projHorizCLM q ∈ D ∧ -h (projHorizCLM q) < vertCoordCLM q ∧ vertCoordCLM q < 0 } := rfl
/-- Membership characterization of `lpfFluidDomain`. -/
@[simp, grind =] theorem mem_lpfFluidDomain {D : Set HorizPoint} {h : HorizPoint → ℝ}
    {q : SpacePoint} : q ∈ lpfFluidDomain D h ↔
      projHorizCLM q ∈ D ∧ -h (projHorizCLM q) < vertCoordCLM q ∧ vertCoordCLM q < 0 := Iff.rfl
/-- At zero free-surface elevation $\eta \equiv 0$, `fnpfFluidDomain` coincides with
`lpfFluidDomain`. -/
@[simp, grind =] theorem fnpfFluidDomain_zero_eq_lpfFluidDomain (D : Set HorizPoint)
    (h : HorizPoint → ℝ) (t : ℝ) : fnpfFluidDomain D h 0 t = lpfFluidDomain D h := rfl

/-- Openness of `fnpfFluidDomain D h η t` when `IsOpen D` and `h`, `p ↦ η (p, t)` are continuous on
`D`. -/
theorem isOpen_fnpfFluidDomain {D : Set HorizPoint} {h : HorizPoint → ℝ}
    {η : HorizPoint × ℝ → ℝ} {t : ℝ} (hD : IsOpen D) (hh : ContinuousOn h D)
    (hη : ContinuousOn (fun p ↦ η (p, t)) D) : IsOpen (fnpfFluidDomain D h η t) := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨hqD, hq_bot, hq_top⟩
  have hD_nhds : D ∈ nhds (projHorizCLM q) := hD.mem_nhds hqD
  have hh_at : ContinuousAt (fun q' : SpacePoint ↦ -h (projHorizCLM q')) q :=
    ((hh.continuousAt hD_nhds).comp projHorizCLM.continuous.continuousAt).neg
  have hη_at : ContinuousAt (fun q' : SpacePoint ↦ η (projHorizCLM q', t)) q :=
    (hη.continuousAt hD_nhds).comp projHorizCLM.continuous.continuousAt
  have hmemD : ∀ᶠ q' in nhds q, projHorizCLM q' ∈ D :=
    projHorizCLM.continuous.continuousAt.preimage_mem_nhds hD_nhds
  have hbot : ∀ᶠ q' in nhds q, -h (projHorizCLM q') < vertCoordCLM q' :=
    (tendsto_order.mp (hh_at.sub vertCoordCLM.continuous.continuousAt)).2 0
      (sub_neg.mpr hq_bot) |>.mono fun _ hlt ↦ sub_neg.mp hlt
  have htop : ∀ᶠ q' in nhds q, vertCoordCLM q' < η (projHorizCLM q', t) :=
    (tendsto_order.mp (vertCoordCLM.continuous.continuousAt.sub hη_at)).2 0
      (sub_neg.mpr hq_top) |>.mono fun _ hlt ↦ sub_neg.mp hlt
  exact hmemD.and (hbot.and htop)

/-- Nonemptiness of `fnpfFluidDomain D h η t` whenever `∃ p ∈ D, -h p < η (p, t)`. -/
theorem fnpfFluidDomain_nonempty {D : Set HorizPoint} {h : HorizPoint → ℝ}
    {η : HorizPoint × ℝ → ℝ} {t : ℝ} (hne : ∃ p ∈ D, -h p < η (p, t)) :
    (fnpfFluidDomain D h η t).Nonempty := by
  rcases hne with ⟨p, hpD, hdepth⟩
  refine ⟨liftPoint p ((-h p + η (p, t)) / 2), ?_⟩
  simp only [mem_fnpfFluidDomain, projHorizCLM_liftPoint, vertCoordCLM_apply, liftPoint_apply_two]
  exact ⟨hpD, by linarith, by linarith⟩

/-- Top FNPF free-surface boundary $\Gamma^{\eta}(t) = \{q : (x, y) \in D,\; z = \eta((x, y), t)\}$.
-/
def freeSurfaceBoundary (D : Set HorizPoint) (η : HorizPoint × ℝ → ℝ) (t : ℝ) : Set SpacePoint :=
  { q | projHorizCLM q ∈ D ∧ vertCoordCLM q = η (projHorizCLM q, t) }
/-- Defining formula for `freeSurfaceBoundary`. -/
theorem freeSurfaceBoundary_def (D : Set HorizPoint) (η : HorizPoint × ℝ → ℝ) (t : ℝ) :
    freeSurfaceBoundary D η t =
      { q | projHorizCLM q ∈ D ∧ vertCoordCLM q = η (projHorizCLM q, t) } := rfl
/-- Membership characterization of `freeSurfaceBoundary`. -/
@[simp, grind =] theorem mem_freeSurfaceBoundary {D : Set HorizPoint} {η : HorizPoint × ℝ → ℝ}
    {t : ℝ} {q : SpacePoint} : q ∈ freeSurfaceBoundary D η t ↔
      projHorizCLM q ∈ D ∧ vertCoordCLM q = η (projHorizCLM q, t) := Iff.rfl

/-- Linearized (LPF) free-surface boundary at $z = 0$. -/
def lpfFreeSurfaceBoundary (D : Set HorizPoint) : Set SpacePoint :=
  { q | projHorizCLM q ∈ D ∧ vertCoordCLM q = 0 }
/-- Defining formula for `lpfFreeSurfaceBoundary`. -/
theorem lpfFreeSurfaceBoundary_def (D : Set HorizPoint) :
    lpfFreeSurfaceBoundary D = { q | projHorizCLM q ∈ D ∧ vertCoordCLM q = 0 } := rfl
/-- Membership characterization of `lpfFreeSurfaceBoundary`. -/
@[simp, grind =] theorem mem_lpfFreeSurfaceBoundary {D : Set HorizPoint} {q : SpacePoint} :
    q ∈ lpfFreeSurfaceBoundary D ↔ projHorizCLM q ∈ D ∧ vertCoordCLM q = 0 := Iff.rfl
/-- At $\eta \equiv 0$, `freeSurfaceBoundary` reduces to `lpfFreeSurfaceBoundary`. -/
@[simp, grind =] theorem freeSurfaceBoundary_zero_eq_lpfFreeSurfaceBoundary (D : Set HorizPoint)
    (t : ℝ) : freeSurfaceBoundary D 0 t = lpfFreeSurfaceBoundary D := rfl

/-- Bottom bathymetry boundary $\Gamma^{\mathrm{b}} = \{q : (x, y) \in D,\; z = -h(x, y)\}$. -/
def bathymetryBoundary (D : Set HorizPoint) (h : HorizPoint → ℝ) : Set SpacePoint :=
  { q | projHorizCLM q ∈ D ∧ vertCoordCLM q = -h (projHorizCLM q) }
/-- Defining formula for `bathymetryBoundary`. -/
theorem bathymetryBoundary_def (D : Set HorizPoint) (h : HorizPoint → ℝ) :
    bathymetryBoundary D h = { q | projHorizCLM q ∈ D ∧ vertCoordCLM q = -h (projHorizCLM q) } :=
  rfl
/-- Membership characterization of `bathymetryBoundary`. -/
@[simp, grind =] theorem mem_bathymetryBoundary {D : Set HorizPoint} {h : HorizPoint → ℝ}
    {q : SpacePoint} : q ∈ bathymetryBoundary D h ↔
      projHorizCLM q ∈ D ∧ vertCoordCLM q = -h (projHorizCLM q) := Iff.rfl

/-- Vertical lateral boundary over $W \subseteq \mathbb{R}^2$ (representing $\Gamma^{\mathrm{w}}$
and $\Gamma^{\mathrm{p}}$ when $\partial D = W_{\mathrm{w}} \cup W_{\mathrm{p}}$). -/
def lateralBoundary (W : Set HorizPoint) (h : HorizPoint → ℝ)
    (η : HorizPoint × ℝ → ℝ) (t : ℝ) : Set SpacePoint :=
  { q | projHorizCLM q ∈ W ∧ -h (projHorizCLM q) ≤ vertCoordCLM q ∧
      vertCoordCLM q ≤ η (projHorizCLM q, t) }
/-- Defining formula for `lateralBoundary`. -/
theorem lateralBoundary_def (W : Set HorizPoint) (h : HorizPoint → ℝ)
    (η : HorizPoint × ℝ → ℝ) (t : ℝ) : lateralBoundary W h η t =
      { q | projHorizCLM q ∈ W ∧ -h (projHorizCLM q) ≤ vertCoordCLM q ∧
          vertCoordCLM q ≤ η (projHorizCLM q, t) } := rfl
/-- Membership characterization of `lateralBoundary`. -/
@[simp, grind =] theorem mem_lateralBoundary {W : Set HorizPoint} {h : HorizPoint → ℝ}
    {η : HorizPoint × ℝ → ℝ} {t : ℝ} {q : SpacePoint} : q ∈ lateralBoundary W h η t ↔
      projHorizCLM q ∈ W ∧ -h (projHorizCLM q) ≤ vertCoordCLM q ∧
        vertCoordCLM q ≤ η (projHorizCLM q, t) := Iff.rfl
/-- Lateral boundary decomposition over a union $W_{\mathrm{w}} \cup W_{\mathrm{p}}$. -/
theorem lateralBoundary_union (Ww Wp : Set HorizPoint) (h : HorizPoint → ℝ)
    (η : HorizPoint × ℝ → ℝ) (t : ℝ) :
    lateralBoundary (Ww ∪ Wp) h η t = lateralBoundary Ww h η t ∪ lateralBoundary Wp h η t := by
  ext q; simp only [mem_lateralBoundary, mem_union]; tauto

/-- Disjointness of free-surface and bathymetry boundaries under positive water depth `-h p < η`. -/
theorem disjoint_freeSurfaceBoundary_bathymetryBoundary {D : Set HorizPoint}
    {h : HorizPoint → ℝ} {η : HorizPoint × ℝ → ℝ} {t : ℝ} (hdepth : ∀ p ∈ D, -h p < η (p, t)) :
    Disjoint (freeSurfaceBoundary D η t) (bathymetryBoundary D h) := by
  rw [Set.disjoint_left]
  rintro q ⟨hqD, hq_eta⟩ ⟨_, hq_bed⟩
  exact (hdepth (projHorizCLM q) hqD).ne (hq_bed.symm.trans hq_eta)

/-- Exact boundary decomposition of `frontier (fnpfFluidDomain D h η t)` under `ContinuousOn`
hypotheses on `closure D`. -/
theorem frontier_fnpfFluidDomain_of_continuousOn {D : Set HorizPoint} {h : HorizPoint → ℝ}
    {η : HorizPoint × ℝ → ℝ} {t : ℝ} (hD : IsOpen D) (hh : ContinuousOn h (closure D))
    (hη : ContinuousOn (fun p ↦ η (p, t)) (closure D))
    (hdepth : ∀ p ∈ closure D, -h p < η (p, t)) :
    frontier (fnpfFluidDomain D h η t) =
      freeSurfaceBoundary (closure D) η t ∪ bathymetryBoundary (closure D) h ∪
        lateralBoundary (frontier D) h η t := by
  let Ω := fnpfFluidDomain D h η t
  let C : Set SpacePoint :=
    { q | projHorizCLM q ∈ closure D ∧ -h (projHorizCLM q) ≤ vertCoordCLM q ∧
        vertCoordCLM q ≤ η (projHorizCLM q, t) }
  have hΩ_open : IsOpen Ω :=
    isOpen_fnpfFluidDomain hD (hh.mono subset_closure) (hη.mono subset_closure)
  have hC_closed : IsClosed C := by
    have hbase : IsClosed (projHorizCLM ⁻¹' closure D) :=
      isClosed_closure.preimage projHorizCLM.continuous
    have hc1 : ContinuousOn (fun q : SpacePoint ↦ -h (projHorizCLM q) - vertCoordCLM q)
        (projHorizCLM ⁻¹' closure D) :=
      (hh.comp projHorizCLM.continuous.continuousOn fun _ hq ↦ hq).neg.sub
        vertCoordCLM.continuous.continuousOn
    have hc2 : ContinuousOn (fun q : SpacePoint ↦ vertCoordCLM q - η (projHorizCLM q, t))
        (projHorizCLM ⁻¹' closure D) :=
      vertCoordCLM.continuous.continuousOn.sub
        (hη.comp projHorizCLM.continuous.continuousOn fun _ hq ↦ hq)
    convert (hc1.preimage_isClosed_of_isClosed hbase (isClosed_Iic (a := (0 : ℝ)))).inter
      (hc2.preimage_isClosed_of_isClosed hbase (isClosed_Iic (a := (0 : ℝ)))) using 1
    ext q; simp only [C, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic, sub_nonpos]; tauto
  have hcl_eq : closure Ω = C := by
    refine Subset.antisymm (hC_closed.closure_subset_iff.mpr fun q ⟨hqD, h1, h2⟩ ↦
      ⟨subset_closure hqD, h1.le, h2.le⟩) ?_
    rintro q ⟨hp_cl, hz1, hz2⟩
    let p := projHorizCLM q
    let z := vertCoordCLM q
    have hz_cl : z ∈ closure (Ioo (-h p) (η (p, t))) := by
      rw [closure_Ioo (hdepth p hp_cl).ne]; exact ⟨hz1, hz2⟩
    rw [mem_closure_iff]
    intro U hU hqU
    have hpzU : (p, z) ∈ liftPointCLM ⁻¹' U := by
      change liftPoint p z ∈ U; rwa [liftPoint_projHoriz_vertCoord]
    rcases mem_nhds_prod_iff.mp ((hU.preimage liftPointCLM.continuous).mem_nhds hpzU) with
      ⟨V, hVp, W, hWz, hVW⟩
    rcases mem_nhds_iff.mp hWz with ⟨W₀, hW₀W, hW₀_open, hzW₀⟩
    obtain ⟨z', hz'W₀, hz'Ioo⟩ := mem_closure_iff.mp hz_cl W₀ hW₀_open hzW₀
    have hVp_w : ∀ᶠ p' in nhdsWithin p (closure D), p' ∈ V := nhdsWithin_le_nhds hVp
    have hev1 : ∀ᶠ p' in nhdsWithin p (closure D), -h p' < z' :=
      (tendsto_order.mp (hh p hp_cl).neg).2 z' hz'Ioo.1
    have hev2 : ∀ᶠ p' in nhdsWithin p (closure D), z' < η (p', t) :=
      (tendsto_order.mp (hη p hp_cl)).1 z' hz'Ioo.2
    rcases mem_nhdsWithin.mp (hVp_w.and (hev1.and hev2)) with ⟨G, hG_open, hpG, hG_sub⟩
    obtain ⟨p', hp'G, hp'D⟩ := mem_closure_iff.mp hp_cl G hG_open hpG
    obtain ⟨hp'V, hp'bot, hp'top⟩ := hG_sub ⟨hp'G, subset_closure hp'D⟩
    refine ⟨liftPoint p' z', hVW ⟨hp'V, hW₀W hz'W₀⟩, ?_⟩
    simp only [Ω, mem_fnpfFluidDomain, projHorizCLM_liftPoint, vertCoordCLM_apply,
      liftPoint_apply_two]
    exact ⟨hp'D, hp'bot, hp'top⟩
  have hfrD : frontier D = closure D \ D := by rw [frontier, hD.interior_eq]
  rw [frontier, hcl_eq, hΩ_open.interior_eq]
  ext q
  simp only [C, Ω, hfrD, Set.mem_sdiff, mem_union, mem_freeSurfaceBoundary,
    mem_bathymetryBoundary, mem_lateralBoundary, mem_fnpfFluidDomain, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hp_cl, hz1, hz2⟩, hnot⟩
    rcases eq_or_lt_of_le hz2 with htop_eq | htop_lt
    · exact Or.inl (Or.inl ⟨hp_cl, htop_eq⟩)
    · rcases eq_or_lt_of_le hz1 with hbot_eq | hbot_lt
      · exact Or.inl (Or.inr ⟨hp_cl, hbot_eq.symm⟩)
      · exact Or.inr ⟨⟨hp_cl, fun hpD ↦ hnot ⟨hpD, hbot_lt, htop_lt⟩⟩, hz1, hz2⟩
  · rintro ((⟨hp_cl, htop_eq⟩ | ⟨hp_cl, hbot_eq⟩) | ⟨⟨hp_cl, hp_notD⟩, hz1, hz2⟩)
    · exact ⟨⟨hp_cl, (hdepth _ hp_cl).le.trans_eq htop_eq.symm, htop_eq.le⟩,
        fun ⟨_, _, hlt⟩ ↦ hlt.ne htop_eq⟩
    · exact ⟨⟨hp_cl, hbot_eq.symm.le, hbot_eq.le.trans (hdepth _ hp_cl).le⟩,
        fun ⟨_, hlt, _⟩ ↦ hlt.ne' hbot_eq⟩
    · exact ⟨⟨hp_cl, hz1, hz2⟩, fun ⟨hpD, _, _⟩ ↦ hp_notD hpD⟩

/-- Exact boundary decomposition of `frontier (fnpfFluidDomain D h η t)` for open `D` and
continuous `h` and `p ↦ η (p, t)` satisfying `∀ p ∈ closure D, -h p < η (p, t)`. -/
theorem frontier_fnpfFluidDomain {D : Set HorizPoint} {h : HorizPoint → ℝ}
    {η : HorizPoint × ℝ → ℝ} {t : ℝ} (hD : IsOpen D) (hh : Continuous h)
    (hη : Continuous (fun p ↦ η (p, t))) (hdepth : ∀ p ∈ closure D, -h p < η (p, t)) :
    frontier (fnpfFluidDomain D h η t) =
      freeSurfaceBoundary (closure D) η t ∪ bathymetryBoundary (closure D) h ∪
        lateralBoundary (frontier D) h η t :=
  frontier_fnpfFluidDomain_of_continuousOn hD hh.continuousOn hη.continuousOn hdepth

/-! ### 2. Potential-Flow Differential Operators and Strong Laplace BVP -/

/-- Spatial partial derivative $\partial_x \phi(q)$ in $\mathbb{R}^3$. -/
def partialX (φ : SpacePoint → ℝ) (q : SpacePoint) : ℝ := fderiv ℝ φ q (EuclideanSpace.single 0 1)
/-- Defining formula for `partialX`. -/
theorem partialX_def (φ : SpacePoint → ℝ) :
    partialX φ = fun q ↦ fderiv ℝ φ q (EuclideanSpace.single 0 1) := rfl
/-- Pointwise evaluation of `partialX`. -/
@[grind =] theorem partialX_apply (φ : SpacePoint → ℝ) (q : SpacePoint) :
    partialX φ q = fderiv ℝ φ q (EuclideanSpace.single 0 1) := rfl

/-- Spatial partial derivative $\partial_y \phi(q)$ in $\mathbb{R}^3$. -/
def partialY (φ : SpacePoint → ℝ) (q : SpacePoint) : ℝ := fderiv ℝ φ q (EuclideanSpace.single 1 1)
/-- Defining formula for `partialY`. -/
theorem partialY_def (φ : SpacePoint → ℝ) :
    partialY φ = fun q ↦ fderiv ℝ φ q (EuclideanSpace.single 1 1) := rfl
/-- Pointwise evaluation of `partialY`. -/
@[grind =] theorem partialY_apply (φ : SpacePoint → ℝ) (q : SpacePoint) :
    partialY φ q = fderiv ℝ φ q (EuclideanSpace.single 1 1) := rfl

/-- Spatial vertical partial derivative $\partial_z \phi(q)$ in $\mathbb{R}^3$. -/
def partialZ (φ : SpacePoint → ℝ) (q : SpacePoint) : ℝ := fderiv ℝ φ q (EuclideanSpace.single 2 1)
/-- Defining formula for `partialZ`. -/
theorem partialZ_def (φ : SpacePoint → ℝ) :
    partialZ φ = fun q ↦ fderiv ℝ φ q (EuclideanSpace.single 2 1) := rfl
/-- Pointwise evaluation of `partialZ`. -/
@[grind =] theorem partialZ_apply (φ : SpacePoint → ℝ) (q : SpacePoint) :
    partialZ φ q = fderiv ℝ φ q (EuclideanSpace.single 2 1) := rfl

/-- Vertical fluid velocity component $w = \partial_z \phi$ of a scalar velocity potential $\phi$.
-/
abbrev verticalVel (φ : SpacePoint → ℝ) (q : SpacePoint) : ℝ := partialZ φ q

/-- Horizontal partial derivative $\partial_x f(p)$ in $\mathbb{R}^2$. -/
def partialHorizX (f : HorizPoint → ℝ) (p : HorizPoint) : ℝ :=
  fderiv ℝ f p (EuclideanSpace.single 0 1)
/-- Defining formula for `partialHorizX`. -/
theorem partialHorizX_def (f : HorizPoint → ℝ) :
    partialHorizX f = fun p ↦ fderiv ℝ f p (EuclideanSpace.single 0 1) := rfl
/-- Pointwise evaluation of `partialHorizX`. -/
@[grind =] theorem partialHorizX_apply (f : HorizPoint → ℝ) (p : HorizPoint) :
    partialHorizX f p = fderiv ℝ f p (EuclideanSpace.single 0 1) := rfl

/-- Horizontal partial derivative $\partial_y f(p)$ in $\mathbb{R}^2$. -/
def partialHorizY (f : HorizPoint → ℝ) (p : HorizPoint) : ℝ :=
  fderiv ℝ f p (EuclideanSpace.single 1 1)
/-- Defining formula for `partialHorizY`. -/
theorem partialHorizY_def (f : HorizPoint → ℝ) :
    partialHorizY f = fun p ↦ fderiv ℝ f p (EuclideanSpace.single 1 1) := rfl
/-- Pointwise evaluation of `partialHorizY`. -/
@[grind =] theorem partialHorizY_apply (f : HorizPoint → ℝ) (p : HorizPoint) :
    partialHorizY f p = fderiv ℝ f p (EuclideanSpace.single 1 1) := rfl

/-- Evaluation of `partialX` from `HasFDerivAt`. -/
theorem partialX_of_hasFDerivAt {φ : SpacePoint → ℝ} {L : SpacePoint →L[ℝ] ℝ} {q : SpacePoint}
    (hφ : HasFDerivAt φ L q) : partialX φ q = L (EuclideanSpace.single 0 1) := by
  rw [partialX_apply, hφ.fderiv]
/-- Evaluation of `partialY` from `HasFDerivAt`. -/
theorem partialY_of_hasFDerivAt {φ : SpacePoint → ℝ} {L : SpacePoint →L[ℝ] ℝ} {q : SpacePoint}
    (hφ : HasFDerivAt φ L q) : partialY φ q = L (EuclideanSpace.single 1 1) := by
  rw [partialY_apply, hφ.fderiv]
/-- Evaluation of `partialZ` from `HasFDerivAt`. -/
theorem partialZ_of_hasFDerivAt {φ : SpacePoint → ℝ} {L : SpacePoint →L[ℝ] ℝ} {q : SpacePoint}
    (hφ : HasFDerivAt φ L q) : partialZ φ q = L (EuclideanSpace.single 2 1) := by
  rw [partialZ_apply, hφ.fderiv]
/-- Evaluation of `partialHorizX` from `HasFDerivAt`. -/
theorem partialHorizX_of_hasFDerivAt {f : HorizPoint → ℝ} {L : HorizPoint →L[ℝ] ℝ}
    {p : HorizPoint} (hf : HasFDerivAt f L p) :
    partialHorizX f p = L (EuclideanSpace.single 0 1) := by rw [partialHorizX_apply, hf.fderiv]
/-- Evaluation of `partialHorizY` from `HasFDerivAt`. -/
theorem partialHorizY_of_hasFDerivAt {f : HorizPoint → ℝ} {L : HorizPoint →L[ℝ] ℝ}
    {p : HorizPoint} (hf : HasFDerivAt f L p) :
    partialHorizY f p = L (EuclideanSpace.single 1 1) := by rw [partialHorizY_apply, hf.fderiv]

/-- Two-dimensional Cartesian horizontal gradient $\widetilde{\nabla} f = (\partial_x f,
\partial_y f)$ on `HorizPoint`. -/
def horizGrad (f : HorizPoint → ℝ) (p : HorizPoint) : HorizPoint :=
  !₂[partialHorizX f p, partialHorizY f p]
/-- Defining formula for `horizGrad`. -/
theorem horizGrad_def (f : HorizPoint → ℝ) :
    horizGrad f = fun p ↦ !₂[partialHorizX f p, partialHorizY f p] := rfl
/-- First coordinate of `horizGrad`. -/
@[simp, grind =] theorem horizGrad_apply_zero (f : HorizPoint → ℝ) (p : HorizPoint) :
    horizGrad f p 0 = partialHorizX f p := rfl
/-- Second coordinate of `horizGrad`. -/
@[simp, grind =] theorem horizGrad_apply_one (f : HorizPoint → ℝ) (p : HorizPoint) :
    horizGrad f p 1 = partialHorizY f p := rfl

/-- Three-dimensional Cartesian spatial gradient $\nabla \phi = (\partial_x \phi, \partial_y \phi,
\partial_z \phi)$ on `SpacePoint`. -/
def spatialGrad (φ : SpacePoint → ℝ) (q : SpacePoint) : SpacePoint :=
  !₂[partialX φ q, partialY φ q, partialZ φ q]
/-- Defining formula for `spatialGrad`. -/
theorem spatialGrad_def (φ : SpacePoint → ℝ) :
    spatialGrad φ = fun q ↦ !₂[partialX φ q, partialY φ q, partialZ φ q] := rfl
/-- First coordinate of `spatialGrad`. -/
@[simp, grind =] theorem spatialGrad_apply_zero (φ : SpacePoint → ℝ) (q : SpacePoint) :
    spatialGrad φ q 0 = partialX φ q := rfl
/-- Second coordinate of `spatialGrad`. -/
@[simp, grind =] theorem spatialGrad_apply_one (φ : SpacePoint → ℝ) (q : SpacePoint) :
    spatialGrad φ q 1 = partialY φ q := rfl
/-- Third coordinate of `spatialGrad`. -/
@[simp, grind =] theorem spatialGrad_apply_two (φ : SpacePoint → ℝ) (q : SpacePoint) :
    spatialGrad φ q 2 = partialZ φ q := rfl

/-- Horizontal component $(\partial_x \phi(q), \partial_y \phi(q))$ of the 3D spatial gradient. -/
def liftHorizGrad (φ : SpacePoint → ℝ) (q : SpacePoint) : HorizPoint :=
  projHorizCLM (spatialGrad φ q)
/-- Defining formula for `liftHorizGrad`. -/
theorem liftHorizGrad_def (φ : SpacePoint → ℝ) :
    liftHorizGrad φ = fun q ↦ projHorizCLM (spatialGrad φ q) := rfl
/-- First coordinate of `liftHorizGrad`. -/
@[simp, grind =] theorem liftHorizGrad_apply_zero (φ : SpacePoint → ℝ) (q : SpacePoint) :
    liftHorizGrad φ q 0 = partialX φ q := rfl
/-- Second coordinate of `liftHorizGrad`. -/
@[simp, grind =] theorem liftHorizGrad_apply_one (φ : SpacePoint → ℝ) (q : SpacePoint) :
    liftHorizGrad φ q 1 = partialY φ q := rfl
/-- Decomposition `spatialGrad φ q = liftPoint (liftHorizGrad φ q) (partialZ φ q)`. -/
theorem spatialGrad_eq_liftPoint (φ : SpacePoint → ℝ) (q : SpacePoint) :
    spatialGrad φ q = liftPoint (liftHorizGrad φ q) (partialZ φ q) := by ext k; fin_cases k <;> rfl

private lemma horizPoint_decomp (v : HorizPoint) :
    v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

private lemma spacePoint_decomp (v : SpacePoint) :
    v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 := by ext k; fin_cases k <;> simp [EuclideanSpace.single]

/-- Riesz representation of `fderiv ℝ f p` via `horizGrad f p` on `HorizPoint`. -/
theorem inner_horizGrad_eq_fderiv (f : HorizPoint → ℝ) (p v : HorizPoint) :
    ⟪horizGrad f p, v⟫ = fderiv ℝ f p v := by
  conv_rhs => rw [horizPoint_decomp v]
  rw [map_add, map_smul, map_smul, horizPoint_inner_eq]
  simp [partialHorizX_apply, partialHorizY_apply, smul_eq_mul, mul_comm]

/-- Riesz representation of `fderiv ℝ φ q` via `spatialGrad φ q` on `SpacePoint`. -/
theorem inner_spatialGrad_eq_fderiv (φ : SpacePoint → ℝ) (q v : SpacePoint) :
    ⟪spatialGrad φ q, v⟫ = fderiv ℝ φ q v := by
  conv_rhs => rw [spacePoint_decomp v]
  rw [map_add, map_add, map_smul, map_smul, map_smul, spacePoint_inner_eq]
  simp [partialX_apply, partialY_apply, partialZ_apply, smul_eq_mul, mul_comm]

/-- Evaluation of `spatialGrad` from `HasFDerivAt`. -/
theorem spatialGrad_of_hasFDerivAt {φ : SpacePoint → ℝ} {L : SpacePoint →L[ℝ] ℝ} {q : SpacePoint}
    (hφ : HasFDerivAt φ L q) :
    spatialGrad φ q = !₂[L (EuclideanSpace.single 0 1), L (EuclideanSpace.single 1 1),
      L (EuclideanSpace.single 2 1)] := by
  ext k; fin_cases k
  · exact partialX_of_hasFDerivAt hφ
  · exact partialY_of_hasFDerivAt hφ
  · exact partialZ_of_hasFDerivAt hφ

/-- Evaluation of `horizGrad` from `HasFDerivAt`. -/
theorem horizGrad_of_hasFDerivAt {f : HorizPoint → ℝ} {L : HorizPoint →L[ℝ] ℝ} {p : HorizPoint}
    (hf : HasFDerivAt f L p) :
    horizGrad f p = !₂[L (EuclideanSpace.single 0 1), L (EuclideanSpace.single 1 1)] := by
  ext i; fin_cases i
  · exact partialHorizX_of_hasFDerivAt hf
  · exact partialHorizY_of_hasFDerivAt hf

/-- Three-dimensional Cartesian divergence $\nabla \cdot \boldsymbol{u} = \partial_x u_1 +
\partial_y u_2 + \partial_z u_3$ on `SpacePoint`. -/
def spatialDiv (u : SpacePoint → SpacePoint) (q : SpacePoint) : ℝ :=
  partialX (fun q' ↦ u q' 0) q + partialY (fun q' ↦ u q' 1) q + partialZ (fun q' ↦ u q' 2) q
/-- Defining formula for `spatialDiv`. -/
theorem spatialDiv_def (u : SpacePoint → SpacePoint) : spatialDiv u = fun q ↦
    partialX (fun q' ↦ u q' 0) q + partialY (fun q' ↦ u q' 1) q +
      partialZ (fun q' ↦ u q' 2) q := rfl
/-- Pointwise evaluation of `spatialDiv`. -/
@[grind =] theorem spatialDiv_apply (u : SpacePoint → SpacePoint) (q : SpacePoint) :
    spatialDiv u q = partialX (fun q' ↦ u q' 0) q + partialY (fun q' ↦ u q' 1) q +
      partialZ (fun q' ↦ u q' 2) q := rfl

/-- Three-dimensional Cartesian curl $\nabla \times \boldsymbol{u}$ on `SpacePoint`. -/
def spatialCurl (u : SpacePoint → SpacePoint) (q : SpacePoint) : SpacePoint :=
  !₂[partialY (fun q' ↦ u q' 2) q - partialZ (fun q' ↦ u q' 1) q,
    partialZ (fun q' ↦ u q' 0) q - partialX (fun q' ↦ u q' 2) q,
    partialX (fun q' ↦ u q' 1) q - partialY (fun q' ↦ u q' 0) q]
/-- Defining formula for `spatialCurl`. -/
theorem spatialCurl_def (u : SpacePoint → SpacePoint) : spatialCurl u = fun q ↦
    !₂[partialY (fun q' ↦ u q' 2) q - partialZ (fun q' ↦ u q' 1) q,
      partialZ (fun q' ↦ u q' 0) q - partialX (fun q' ↦ u q' 2) q,
      partialX (fun q' ↦ u q' 1) q - partialY (fun q' ↦ u q' 0) q] := rfl
/-- Pointwise evaluation of `spatialCurl`. -/
@[grind =] theorem spatialCurl_apply (u : SpacePoint → SpacePoint) (q : SpacePoint) :
    spatialCurl u q = !₂[partialY (fun q' ↦ u q' 2) q - partialZ (fun q' ↦ u q' 1) q,
      partialZ (fun q' ↦ u q' 0) q - partialX (fun q' ↦ u q' 2) q,
      partialX (fun q' ↦ u q' 1) q - partialY (fun q' ↦ u q' 0) q] := rfl

/-- Three-dimensional Cartesian Laplacian $\nabla^2 \phi = \partial_{xx} \phi + \partial_{yy} \phi +
\partial_{zz} \phi$ on `SpacePoint`. -/
def spatialLaplacian (φ : SpacePoint → ℝ) (q : SpacePoint) : ℝ :=
  partialX (partialX φ) q + partialY (partialY φ) q + partialZ (partialZ φ) q
/-- Defining formula for `spatialLaplacian`. -/
theorem spatialLaplacian_def (φ : SpacePoint → ℝ) : spatialLaplacian φ = fun q ↦
    partialX (partialX φ) q + partialY (partialY φ) q + partialZ (partialZ φ) q := rfl
/-- Pointwise evaluation of `spatialLaplacian`. -/
@[grind =] theorem spatialLaplacian_apply (φ : SpacePoint → ℝ) (q : SpacePoint) :
    spatialLaplacian φ q =
      partialX (partialX φ) q + partialY (partialY φ) q + partialZ (partialZ φ) q := rfl

private lemma fderiv_fderiv_apply_eq {φ : SpacePoint → ℝ} {q : SpacePoint}
    (hφ : ContDiffAt ℝ 2 φ q) (v w : SpacePoint) :
    fderiv ℝ (fun q' ↦ fderiv ℝ φ q' w) q v = fderiv ℝ (fderiv ℝ φ) q v w := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ φ) q :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let ev : (SpacePoint →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  exact DFunLike.congr_fun (ev.hasFDerivAt.comp q hf'.hasFDerivAt).fderiv v

/-- **Irrotationality of potential velocity**: if $\phi$ is $C^2$ at $q \in \mathbb{R}^3$, then
$\nabla \times (\nabla \phi)(q) = 0$. -/
theorem spatialCurl_spatialGrad_eq_zero {φ : SpacePoint → ℝ} {q : SpacePoint}
    (hφ : ContDiffAt ℝ 2 φ q) : spatialCurl (spatialGrad φ) q = 0 := by
  have hsymm : IsSymmSndFDerivAt ℝ φ q := hφ.isSymmSndFDerivAt (by simp)
  ext k; fin_cases k
  · change partialY (partialZ φ) q - partialZ (partialY φ) q = 0
    rw [partialY_apply, partialZ_def, fderiv_fderiv_apply_eq hφ, partialZ_apply, partialY_def,
      fderiv_fderiv_apply_eq hφ, hsymm.eq (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1),
      sub_self]
  · change partialZ (partialX φ) q - partialX (partialZ φ) q = 0
    rw [partialZ_apply, partialX_def, fderiv_fderiv_apply_eq hφ, partialX_apply, partialZ_def,
      fderiv_fderiv_apply_eq hφ, hsymm.eq (EuclideanSpace.single 2 1) (EuclideanSpace.single 0 1),
      sub_self]
  · change partialX (partialY φ) q - partialY (partialX φ) q = 0
    rw [partialX_apply, partialY_def, fderiv_fderiv_apply_eq hφ, partialY_apply, partialX_def,
      fderiv_fderiv_apply_eq hφ, hsymm.eq (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1),
      sub_self]

/-- **Incompressibility-Laplace identity**: $\nabla \cdot (\nabla \phi) = \nabla^2 \phi$. -/
@[simp, grind =] theorem spatialDiv_spatialGrad_eq_spatialLaplacian (φ : SpacePoint → ℝ)
    (q : SpacePoint) : spatialDiv (spatialGrad φ) q = spatialLaplacian φ q := rfl

/-- **Incompressibility-Laplace equivalence**: $\nabla \cdot (\nabla \phi)(q) = 0 \iff
\nabla^2 \phi(q) = 0$. -/
theorem spatialDiv_spatialGrad_eq_zero_iff (φ : SpacePoint → ℝ) (q : SpacePoint) :
    spatialDiv (spatialGrad φ) q = 0 ↔ spatialLaplacian φ q = 0 := Iff.rfl

/-- Outward-facing (downward) non-normalized normal vector
$\boldsymbol{n}_{\mathrm{b}}(p) = (-\partial_x h(p), -\partial_y h(p), -1)$ to the bathymetry
boundary $z = -h(x, y)$ (where the fluid occupies $z + h(x, y) > 0$). -/
def bathymetryOutwardNormal (h : HorizPoint → ℝ) (p : HorizPoint) : SpacePoint :=
  liftPoint (-horizGrad h p) (-1)
/-- Defining formula for `bathymetryOutwardNormal`. -/
theorem bathymetryOutwardNormal_def (h : HorizPoint → ℝ) (p : HorizPoint) :
    bathymetryOutwardNormal h p = liftPoint (-horizGrad h p) (-1) := rfl
/-- First horizontal coordinate of `bathymetryOutwardNormal`. -/
@[simp, grind =] theorem bathymetryOutwardNormal_apply_zero (h : HorizPoint → ℝ) (p : HorizPoint) :
    bathymetryOutwardNormal h p 0 = -partialHorizX h p := rfl
/-- Second horizontal coordinate of `bathymetryOutwardNormal`. -/
@[simp, grind =] theorem bathymetryOutwardNormal_apply_one (h : HorizPoint → ℝ) (p : HorizPoint) :
    bathymetryOutwardNormal h p 1 = -partialHorizY h p := rfl
/-- Third (vertical) coordinate of `bathymetryOutwardNormal`. -/
@[simp, grind =] theorem bathymetryOutwardNormal_apply_two (h : HorizPoint → ℝ) (p : HorizPoint) :
    bathymetryOutwardNormal h p 2 = -1 := rfl
/-- Vertical coordinate of `bathymetryOutwardNormal` equals `-1`. -/
@[grind =] theorem vertCoordCLM_bathymetryOutwardNormal (h : HorizPoint → ℝ) (p : HorizPoint) :
    vertCoordCLM (bathymetryOutwardNormal h p) = -1 := rfl
/-- The outward bathymetry normal points strictly downwards (`vertCoordCLM < 0`). -/
theorem vertCoordCLM_bathymetryOutwardNormal_neg (h : HorizPoint → ℝ) (p : HorizPoint) :
    vertCoordCLM (bathymetryOutwardNormal h p) < 0 := by
  rw [vertCoordCLM_bathymetryOutwardNormal]; norm_num

/-- Impermeable bathymetry Neumann condition equivalence:
$\langle \nabla \phi(q), \boldsymbol{n}_{\mathrm{b}}(p) \rangle = 0 \iff
\partial_z \phi(q) + \langle \widetilde{\nabla} h(p), \widetilde{\nabla} \phi(q) \rangle = 0$. -/
theorem inner_spatialGrad_bathymetryOutwardNormal_eq_zero_iff
    (φ : SpacePoint → ℝ) (h : HorizPoint → ℝ) (q : SpacePoint) (p : HorizPoint) :
    ⟪spatialGrad φ q, bathymetryOutwardNormal h p⟫ = 0 ↔
      partialZ φ q + ⟪horizGrad h p, liftHorizGrad φ q⟫ = 0 := by
  rw [spatialGrad_eq_liftPoint, bathymetryOutwardNormal_def, inner_liftPoint, inner_neg_right,
    real_inner_comm (liftHorizGrad φ q) (horizGrad h p)]
  constructor <;> intro h0 <;> linarith

/-- Over a locally flat bed ($\widetilde{\nabla} h(p) = 0$), the bathymetry Neumann condition
reduces to $\partial_z \phi(q) = 0$. -/
theorem inner_spatialGrad_bathymetryOutwardNormal_eq_zero_iff_of_flat
    (φ : SpacePoint → ℝ) {h : HorizPoint → ℝ} (q : SpacePoint) {p : HorizPoint}
    (hflat : horizGrad h p = 0) :
    ⟪spatialGrad φ q, bathymetryOutwardNormal h p⟫ = 0 ↔ partialZ φ q = 0 := by
  rw [inner_spatialGrad_bathymetryOutwardNormal_eq_zero_iff, hflat, inner_zero_left, add_zero]

/-- Strong $C^2(\Omega)$ boundary value problem for the velocity potential $\phi$: interior $C^2$
regularity and $\nabla^2 \phi = 0$ on $\Omega$, Dirichlet condition $\phi = \phi_\eta$ on
$\Gamma^\eta$, homogeneous Neumann condition $\nabla \phi \cdot \boldsymbol{n} = 0$ on
$\Gamma^{\mathrm{b}} \cup \Gamma^{\mathrm{w}}$, and lattice periodicity under `periods`. -/
structure IsStrongLaplaceSolution (Ω Γη Γb Γw : Set SpacePoint)
    (periods : Set SpacePoint) (φ_η : SpacePoint → ℝ) (n : SpacePoint → SpacePoint)
    (φ : SpacePoint → ℝ) : Prop where
  /-- Interior $C^2$ regularity $\phi \in C^2(\Omega)$. -/
  contDiffAt_domain : ∀ q ∈ Ω, ContDiffAt ℝ 2 φ q
  /-- Laplace equation $\nabla^2 \phi = 0$ in $\Omega$. -/
  laplace_eq_zero : ∀ q ∈ Ω, spatialLaplacian φ q = 0
  /-- Free-surface Dirichlet condition $\phi = \phi_\eta$ on $\Gamma^\eta$. -/
  dirichlet_freeSurface : ∀ q ∈ Γη, φ q = φ_η q
  /-- Differentiability of $\phi$ at impermeable bottom and wall boundary points. -/
  differentiableAt_neumann : ∀ q ∈ Γb ∪ Γw, DifferentiableAt ℝ φ q
  /-- Impermeable Neumann condition $\nabla \phi \cdot \boldsymbol{n} = 0$ on
  $\Gamma^{\mathrm{b}} \cup \Gamma^{\mathrm{w}}$. -/
  neumann_eq_zero : ∀ q ∈ Γb ∪ Γw, ⟪spatialGrad φ q, n q⟫ = 0
  /-- Periodicity under spatial shifts $\ell \in \text{periods}$. -/
  periodic : ∀ ℓ ∈ periods, ∀ q, φ (q + ℓ) = φ q

private lemma spatialGrad_sub {φ₁ φ₂ : SpacePoint → ℝ} {q : SpacePoint}
    (h₁ : DifferentiableAt ℝ φ₁ q) (h₂ : DifferentiableAt ℝ φ₂ q) :
    spatialGrad (φ₁ - φ₂) q = spatialGrad φ₁ q - spatialGrad φ₂ q := by
  have hsub : fderiv ℝ (φ₁ - φ₂) q = fderiv ℝ φ₁ q - fderiv ℝ φ₂ q := fderiv_sub h₁ h₂
  ext k; fin_cases k <;> simp [spatialGrad, partialX, partialY, partialZ, hsub]

private lemma spatialLaplacian_sub {φ₁ φ₂ : SpacePoint → ℝ} {q : SpacePoint}
    (h₁ : ContDiffAt ℝ 2 φ₁ q) (h₂ : ContDiffAt ℝ 2 φ₂ q) :
    spatialLaplacian (φ₁ - φ₂) q = spatialLaplacian φ₁ q - spatialLaplacian φ₂ q := by
  obtain ⟨U₁, hU₁, hc₁⟩ := h₁.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨U₂, hU₂, hc₂⟩ := h₂.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂) with ⟨V, hVU, hV_open, hqV⟩
  have hdiff_on : ∀ q' ∈ V, DifferentiableAt ℝ φ₁ q' ∧ DifferentiableAt ℝ φ₂ q' := fun q' hq' ↦
    ⟨((hc₁.mono (fun x hx ↦ (hVU hx).1) q' hq').contDiffAt
        (hV_open.mem_nhds hq')).differentiableAt two_ne_zero,
      ((hc₂.mono (fun x hx ↦ (hVU hx).2) q' hq').contDiffAt
        (hV_open.mem_nhds hq')).differentiableAt two_ne_zero⟩
  have hfderiv_diff : ∀ w : SpacePoint,
      DifferentiableAt ℝ (fun q' ↦ fderiv ℝ φ₁ q' w) q ∧
        DifferentiableAt ℝ (fun q' ↦ fderiv ℝ φ₂ q' w) q := fun w ↦
    let ev : (SpacePoint →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
    ⟨ev.differentiableAt.comp q ((h₁.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero),
      ev.differentiableAt.comp q ((h₂.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)⟩
  have hev_eq : ∀ w : SpacePoint,
      (fun q' ↦ fderiv ℝ (φ₁ - φ₂) q' w) =ᶠ[nhds q]
        (fun q' ↦ fderiv ℝ φ₁ q' w - fderiv ℝ φ₂ q' w) := by
    intro w
    filter_upwards [hV_open.mem_nhds hqV] with q' hq'
    obtain ⟨hd₁, hd₂⟩ := hdiff_on q' hq'
    rw [fderiv_sub hd₁ hd₂]; rfl
  have hpart : ∀ w : SpacePoint,
      fderiv ℝ (fun q' ↦ fderiv ℝ (φ₁ - φ₂) q' w) q w =
        fderiv ℝ (fun q' ↦ fderiv ℝ φ₁ q' w) q w -
          fderiv ℝ (fun q' ↦ fderiv ℝ φ₂ q' w) q w := by
    intro w
    obtain ⟨hd₁, hd₂⟩ := hfderiv_diff w
    rw [(hev_eq w).fderiv_eq]
    change fderiv ℝ ((fun q' ↦ fderiv ℝ φ₁ q' w) - (fun q' ↦ fderiv ℝ φ₂ q' w)) q w = _
    rw [fderiv_sub hd₁ hd₂]; rfl
  rw [spatialLaplacian_apply, spatialLaplacian_apply, spatialLaplacian_apply]
  have hx := hpart (EuclideanSpace.single 0 1)
  have hy := hpart (EuclideanSpace.single 1 1)
  have hz := hpart (EuclideanSpace.single 2 1)
  simp only [partialX_def, partialY_def, partialZ_def, partialX_apply, partialY_apply,
    partialZ_apply] at hx hy hz ⊢; linarith

/-- If $\phi_1, \phi_2$ solve `IsStrongLaplaceSolution` with equal boundary values on $\Gamma^\eta$,
then $\phi_1 - \phi_2$ solves the homogeneous strong Laplace problem ($\phi_\eta = 0$). -/
theorem IsStrongLaplaceSolution.sub_of_eq_on_freeSurface
    {Ω Γη Γb Γw periods : Set SpacePoint} {φ_η₁ φ_η₂ : SpacePoint → ℝ}
    {n : SpacePoint → SpacePoint} {φ₁ φ₂ : SpacePoint → ℝ}
    (h₁ : IsStrongLaplaceSolution Ω Γη Γb Γw periods φ_η₁ n φ₁)
    (h₂ : IsStrongLaplaceSolution Ω Γη Γb Γw periods φ_η₂ n φ₂)
    (hdir : ∀ q ∈ Γη, φ_η₁ q = φ_η₂ q) :
    IsStrongLaplaceSolution Ω Γη Γb Γw periods 0 n (φ₁ - φ₂) where
  contDiffAt_domain q hq := (h₁.contDiffAt_domain q hq).sub (h₂.contDiffAt_domain q hq)
  laplace_eq_zero q hq := by
    rw [spatialLaplacian_sub (h₁.contDiffAt_domain q hq) (h₂.contDiffAt_domain q hq),
      h₁.laplace_eq_zero q hq, h₂.laplace_eq_zero q hq, sub_self]
  dirichlet_freeSurface q hq := by
    simp [h₁.dirichlet_freeSurface q hq, h₂.dirichlet_freeSurface q hq, hdir q hq]
  differentiableAt_neumann q hq :=
    (h₁.differentiableAt_neumann q hq).sub (h₂.differentiableAt_neumann q hq)
  neumann_eq_zero q hq := by
    rw [spatialGrad_sub (h₁.differentiableAt_neumann q hq) (h₂.differentiableAt_neumann q hq),
      inner_sub_left, h₁.neumann_eq_zero q hq, h₂.neumann_eq_zero q hq, sub_self]
  periodic ℓ hℓ q := by simp [h₁.periodic ℓ hℓ q, h₂.periodic ℓ hℓ q]

private lemma hasDerivAt_liftPoint_vert (p : HorizPoint) (z : ℝ) :
    HasDerivAt (fun z' : ℝ ↦ liftPoint p z') (EuclideanSpace.single 2 1) z := by
  have hpz : HasDerivAt (fun z' : ℝ ↦ (p, z')) (0, (1 : ℝ)) z :=
    (hasDerivAt_const z p).prodMk (hasDerivAt_id z)
  refine (liftPointCLM.hasFDerivAt.comp_hasDerivAt z hpz).congr_deriv ?_
  ext k; fin_cases k <;> simp [EuclideanSpace.single]

private lemma eq_of_hasDerivAt_zero_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ z ∈ Icc a b, HasDerivAt f 0 z) {z₁ z₂ : ℝ}
    (hz₁ : z₁ ∈ Icc a b) (hz₂ : z₂ ∈ Icc a b) : f z₁ = f z₂ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [show z₁ = a from le_antisymm hz₁.2 hz₁.1, show z₂ = a from le_antisymm hz₂.2 hz₂.1]
  · refine (convex_Icc a b).is_const_of_fderivWithin_eq_zero
      (fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz ↦ ?_) hz₁ hz₂
    have hw : HasFDerivWithinAt f (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)) (Icc a b) z :=
      ((hd z hz).hasDerivWithinAt (s := Icc a b)).hasFDerivWithinAt
    rw [hw.fderivWithin (uniqueDiffOn_Icc hlt z hz)]; simp

/-- One-dimensional vertical column uniqueness: a $C^2$ harmonic function on $\{p\} \times
[z_{\mathrm{b}}, z_\eta]$ with $\partial_x \phi = \partial_y \phi = 0$, $\partial_z \phi(p,
z_{\mathrm{b}}) = 0$, and $\phi(p, z_\eta) = \phi_\eta$ is identically equal to $\phi_\eta$. -/
theorem eq_const_on_vertical_column_of_harmonic {φ : SpacePoint → ℝ} {p : HorizPoint}
    {zb zη φ_η : ℝ} (hz : zb ≤ zη) (hc2 : ∀ z ∈ Icc zb zη, ContDiffAt ℝ 2 φ (liftPoint p z))
    (hx : partialX φ = 0) (hy : partialY φ = 0)
    (hlap : ∀ z ∈ Icc zb zη, spatialLaplacian φ (liftPoint p z) = 0)
    (hneu : partialZ φ (liftPoint p zb) = 0) (hdir : φ (liftPoint p zη) = φ_η) :
    ∀ z ∈ Icc zb zη, φ (liftPoint p z) = φ_η := by
  have hxx : ∀ q, partialX (partialX φ) q = 0 := fun q ↦ by simp [hx, partialX]
  have hyy : ∀ q, partialY (partialY φ) q = 0 := fun q ↦ by simp [hy, partialY]
  have hzz : ∀ z ∈ Icc zb zη, partialZ (partialZ φ) (liftPoint p z) = 0 := fun z hz_mem ↦ by
    have hl := hlap z hz_mem; rwa [spatialLaplacian_apply, hxx, hyy, zero_add, zero_add] at hl
  have hW_deriv : ∀ z ∈ Icc zb zη, HasDerivAt (fun z ↦ partialZ φ (liftPoint p z)) 0 z :=
    fun z hz_mem ↦ by
      let ev : (SpacePoint →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 2 1)
      have hdiff_pz : DifferentiableAt ℝ (partialZ φ) (liftPoint p z) :=
        ev.differentiableAt.comp (liftPoint p z)
          (((hc2 z hz_mem).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
      exact (hdiff_pz.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_liftPoint_vert p z)).congr_deriv
        (hzz z hz_mem)
  have hW_zero : ∀ z ∈ Icc zb zη, partialZ φ (liftPoint p z) = 0 := fun z hz_mem ↦ by
    simpa [hneu] using eq_of_hasDerivAt_zero_Icc hz hW_deriv hz_mem (left_mem_Icc.mpr hz)
  have hΦ_deriv : ∀ z ∈ Icc zb zη, HasDerivAt (fun z ↦ φ (liftPoint p z)) 0 z := fun z hz_mem ↦
    (((hc2 z hz_mem).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt z
      (hasDerivAt_liftPoint_vert p z)).congr_deriv (hW_zero z hz_mem)
  exact fun z hz_mem ↦ by
    simpa [hdir] using eq_of_hasDerivAt_zero_Icc hz hΦ_deriv hz_mem (right_mem_Icc.mpr hz)

/-- Uniqueness of strong Laplace solutions on a preconnected open fluid domain $\Omega$ whose
closure meets $\Gamma^\eta$, whenever $\nabla(\phi_1 - \phi_2) = 0$ on $\Omega$. -/
theorem IsStrongLaplaceSolution.unique_of_spatialGrad_sub_eq_zero
    {Ω Γη Γb Γw periods : Set SpacePoint} {φ_η : SpacePoint → ℝ}
    {n : SpacePoint → SpacePoint} {φ₁ φ₂ : SpacePoint → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_pre : IsPreconnected Ω) (hmeet : (closure Ω ∩ Γη).Nonempty)
    (h₁ : IsStrongLaplaceSolution Ω Γη Γb Γw periods φ_η n φ₁)
    (h₂ : IsStrongLaplaceSolution Ω Γη Γb Γw periods φ_η n φ₂)
    (hc₁ : ContinuousOn φ₁ (closure Ω)) (hc₂ : ContinuousOn φ₂ (closure Ω))
    (hgrad : ∀ q ∈ Ω, spatialGrad (φ₁ - φ₂) q = 0) :
    ∀ q ∈ closure Ω, φ₁ q = φ₂ q := by
  let ψ : SpacePoint → ℝ := φ₁ - φ₂
  have hψ_diff : DifferentiableOn ℝ ψ Ω := fun q hq ↦
    (((h₁.contDiffAt_domain q hq).sub (h₂.contDiffAt_domain q hq)).differentiableAt
      two_ne_zero).differentiableWithinAt
  have hψ_fderiv : Ω.EqOn (fderiv ℝ ψ) 0 := by
    intro q hq; ext v
    rw [← inner_spatialGrad_eq_fderiv ψ q v]
    change ⟪spatialGrad (φ₁ - φ₂) q, v⟫ = 0
    rw [hgrad q hq, inner_zero_left]
  obtain ⟨c, hc_const⟩ := hΩ_open.exists_is_const_of_fderiv_eq_zero hΩ_pre hψ_diff hψ_fderiv
  have hclosed_eq : IsClosed { q ∈ closure Ω | ψ q - c = 0 } :=
    ((hc₁.sub hc₂).sub continuousOn_const).preimage_isClosed_of_isClosed isClosed_closure
      isClosed_singleton
  have hcl_const : ∀ q ∈ closure Ω, ψ q = c := by
    have hsub : closure Ω ⊆ { q ∈ closure Ω | ψ q - c = 0 } :=
      hclosed_eq.closure_subset_iff.mpr fun q hq ↦
        ⟨subset_closure hq, sub_eq_zero.mpr (hc_const q hq)⟩
    exact fun q hq ↦ sub_eq_zero.mp (hsub hq).2
  rcases hmeet with ⟨q₀, hq₀_cl, hq₀_η⟩
  have hc_zero : c = 0 :=
    (hcl_const q₀ hq₀_cl).symm.trans
      (by simp [ψ, h₁.dirichlet_freeSurface q₀ hq₀_η, h₂.dirichlet_freeSurface q₀ hq₀_η])
  intro q hq
  exact sub_eq_zero.mp ((hcl_const q hq).trans hc_zero)

/-! ### 3. Zakharov and Eulerian Free-Surface Equations -/

/-- Free-surface velocity potential trace $\phi_\eta(p, t) = \phi((p, \eta(p, t)), t)$. -/
def surfacePotential (φ : SpacePoint → ℝ → ℝ) (η : HorizPoint × ℝ → ℝ)
    (pt : HorizPoint × ℝ) : ℝ := φ (liftPoint pt.1 (η pt)) pt.2
/-- Defining formula for `surfacePotential`. -/
theorem surfacePotential_def (φ : SpacePoint → ℝ → ℝ) (η : HorizPoint × ℝ → ℝ) :
    surfacePotential φ η = fun pt ↦ φ (liftPoint pt.1 (η pt)) pt.2 := rfl
/-- Pointwise evaluation of `surfacePotential`. -/
@[simp, grind =] theorem surfacePotential_apply (φ : SpacePoint → ℝ → ℝ) (η : HorizPoint × ℝ → ℝ)
    (pt : HorizPoint × ℝ) : surfacePotential φ η pt = φ (liftPoint pt.1 (η pt)) pt.2 := rfl

/-- Free-surface vertical velocity trace $w_\eta(p, t) = (\partial_z \phi)((p, \eta(p, t)), t)$. -/
def surfaceVertVel (φ : SpacePoint → ℝ → ℝ) (η : HorizPoint × ℝ → ℝ)
    (pt : HorizPoint × ℝ) : ℝ := partialZ (fun q ↦ φ q pt.2) (liftPoint pt.1 (η pt))
/-- Defining formula for `surfaceVertVel`. -/
theorem surfaceVertVel_def (φ : SpacePoint → ℝ → ℝ) (η : HorizPoint × ℝ → ℝ) :
    surfaceVertVel φ η = fun pt ↦ partialZ (fun q ↦ φ q pt.2) (liftPoint pt.1 (η pt)) := rfl
/-- Pointwise evaluation of `surfaceVertVel`. -/
@[simp, grind =] theorem surfaceVertVel_apply (φ : SpacePoint → ℝ → ℝ) (η : HorizPoint × ℝ → ℝ)
    (pt : HorizPoint × ℝ) :
    surfaceVertVel φ η pt = partialZ (fun q ↦ φ q pt.2) (liftPoint pt.1 (η pt)) := rfl

/-- Partial time derivative $\partial_t f(p, t)$ of $f : \mathbb{R}^2 \times \mathbb{R} \to
\mathbb{R}$ at fixed horizontal position $p$. -/
def timeDeriv (f : HorizPoint × ℝ → ℝ) (pt : HorizPoint × ℝ) : ℝ :=
  deriv (fun t' ↦ f (pt.1, t')) pt.2
/-- Defining formula for `timeDeriv`. -/
theorem timeDeriv_def (f : HorizPoint × ℝ → ℝ) :
    timeDeriv f = fun pt ↦ deriv (fun t' ↦ f (pt.1, t')) pt.2 := rfl
/-- Pointwise evaluation of `timeDeriv`. -/
@[grind =] theorem timeDeriv_apply (f : HorizPoint × ℝ → ℝ) (pt : HorizPoint × ℝ) :
    timeDeriv f pt = deriv (fun t' ↦ f (pt.1, t')) pt.2 := rfl

/-- Eulerian partial time derivative $(\partial_t \phi)(q, t)$ at fixed $q \in \mathbb{R}^3$. -/
def spatialTimeDeriv (φ : SpacePoint → ℝ → ℝ) (q : SpacePoint) (t : ℝ) : ℝ :=
  deriv (fun t' ↦ φ q t') t
/-- Defining formula for `spatialTimeDeriv`. -/
theorem spatialTimeDeriv_def (φ : SpacePoint → ℝ → ℝ) :
    spatialTimeDeriv φ = fun q t ↦ deriv (fun t' ↦ φ q t') t := rfl
/-- Pointwise evaluation of `spatialTimeDeriv`. -/
@[grind =] theorem spatialTimeDeriv_apply (φ : SpacePoint → ℝ → ℝ) (q : SpacePoint) (t : ℝ) :
    spatialTimeDeriv φ q t = deriv (fun t' ↦ φ q t') t := rfl

/-- Zakharov kinematic free-surface right-hand side
$-\widetilde{\nabla} \eta \cdot \widetilde{\nabla} \phi_\eta +
w_\eta (1 + \widetilde{\nabla} \eta \cdot \widetilde{\nabla} \eta)$. -/
def zakharovKinematicRHS (gradEta gradPhiEta : HorizPoint) (wEta : ℝ) : ℝ :=
  -⟪gradEta, gradPhiEta⟫ + wEta * (1 + ⟪gradEta, gradEta⟫)
/-- Defining formula for `zakharovKinematicRHS`. -/
theorem zakharovKinematicRHS_def : zakharovKinematicRHS = fun gradEta gradPhiEta wEta ↦
    -⟪gradEta, gradPhiEta⟫ + wEta * (1 + ⟪gradEta, gradEta⟫) := rfl
/-- Pointwise evaluation of `zakharovKinematicRHS`. -/
@[simp, grind =] theorem zakharovKinematicRHS_apply (gradEta gradPhiEta : HorizPoint) (wEta : ℝ) :
    zakharovKinematicRHS gradEta gradPhiEta wEta =
      -⟪gradEta, gradPhiEta⟫ + wEta * (1 + ⟪gradEta, gradEta⟫) := rfl

/-- Zakharov dynamic free-surface right-hand side
$-g \eta - \tfrac{1}{2} \widetilde{\nabla} \phi_\eta \cdot \widetilde{\nabla} \phi_\eta +
\tfrac{1}{2} w_\eta^2 (1 + \widetilde{\nabla} \eta \cdot \widetilde{\nabla} \eta)$. -/
def zakharovDynamicRHS (g eta : ℝ) (gradEta gradPhiEta : HorizPoint) (wEta : ℝ) : ℝ :=
  -g * eta - (1 / 2 : ℝ) * ⟪gradPhiEta, gradPhiEta⟫ +
    (1 / 2 : ℝ) * wEta ^ 2 * (1 + ⟪gradEta, gradEta⟫)
/-- Defining formula for `zakharovDynamicRHS`. -/
theorem zakharovDynamicRHS_def (g : ℝ) : zakharovDynamicRHS g = fun eta gradEta gradPhiEta wEta ↦
    -g * eta - (1 / 2 : ℝ) * ⟪gradPhiEta, gradPhiEta⟫ +
      (1 / 2 : ℝ) * wEta ^ 2 * (1 + ⟪gradEta, gradEta⟫) := rfl
/-- Pointwise evaluation of `zakharovDynamicRHS`. -/
@[simp, grind =] theorem zakharovDynamicRHS_apply (g eta : ℝ) (gradEta gradPhiEta : HorizPoint)
    (wEta : ℝ) : zakharovDynamicRHS g eta gradEta gradPhiEta wEta =
      -g * eta - (1 / 2 : ℝ) * ⟪gradPhiEta, gradPhiEta⟫ +
        (1 / 2 : ℝ) * wEta ^ 2 * (1 + ⟪gradEta, gradEta⟫) := rfl

/-- Pointwise Zakharov kinematic and dynamic free-surface conditions at `pt = (p, t)`. -/
def IsZakharovFreeSurfaceAt (g : ℝ) (φ : SpacePoint → ℝ → ℝ) (η : HorizPoint × ℝ → ℝ)
    (pt : HorizPoint × ℝ) : Prop :=
  timeDeriv η pt = zakharovKinematicRHS (horizGrad (fun p ↦ η (p, pt.2)) pt.1)
      (horizGrad (fun p ↦ surfacePotential φ η (p, pt.2)) pt.1) (surfaceVertVel φ η pt) ∧
    timeDeriv (surfacePotential φ η) pt = zakharovDynamicRHS g (η pt)
      (horizGrad (fun p ↦ η (p, pt.2)) pt.1)
      (horizGrad (fun p ↦ surfacePotential φ η (p, pt.2)) pt.1) (surfaceVertVel φ η pt)

/-- Zakharov free-surface evolution equations on $D \times T$. -/
def IsZakharovFreeSurfaceOn (g : ℝ) (D : Set HorizPoint) (T : Set ℝ)
    (φ : SpacePoint → ℝ → ℝ) (η : HorizPoint × ℝ → ℝ) : Prop :=
  ∀ p ∈ D, ∀ t ∈ T, IsZakharovFreeSurfaceAt g φ η (p, t)

/-- Classical Eulerian kinematic and dynamic Bernoulli free-surface conditions at `pt = (p, t)`. -/
def IsEulerianFreeSurfaceAt (g : ℝ) (φ : SpacePoint → ℝ → ℝ) (η : HorizPoint × ℝ → ℝ)
    (pt : HorizPoint × ℝ) : Prop :=
  let q_η := liftPoint pt.1 (η pt)
  let u_h := liftHorizGrad (fun q ↦ φ q pt.2) q_η
  let w_η := surfaceVertVel φ η pt
  timeDeriv η pt + ⟪u_h, horizGrad (fun p ↦ η (p, pt.2)) pt.1⟫ = w_η ∧
    spatialTimeDeriv φ q_η pt.2 + g * η pt + (1 / 2 : ℝ) * (‖u_h‖ ^ 2 + w_η ^ 2) = 0

/-- Classical Eulerian free-surface evolution equations on $D \times T$. -/
def IsEulerianFreeSurfaceOn (g : ℝ) (D : Set HorizPoint) (T : Set ℝ)
    (φ : SpacePoint → ℝ → ℝ) (η : HorizPoint × ℝ → ℝ) : Prop :=
  ∀ p ∈ D, ∀ t ∈ T, IsEulerianFreeSurfaceAt g φ η (p, t)

/-- **Horizontal surface-potential chain rule**:
$\widetilde{\nabla} \phi_\eta(p, t) = (\widetilde{\nabla} \phi)((p, \eta(p, t)), t) +
w_\eta(p, t)\,\widetilde{\nabla} \eta(p, t)$. -/
theorem horizGrad_surfacePotential {φ : SpacePoint → ℝ → ℝ} {η : HorizPoint × ℝ → ℝ}
    {p : HorizPoint} {t : ℝ}
    (hφ : DifferentiableAt ℝ (fun q ↦ φ q t) (liftPoint p (η (p, t))))
    (hη : DifferentiableAt ℝ (fun p' ↦ η (p', t)) p) :
    horizGrad (fun p' ↦ surfacePotential φ η (p', t)) p =
      liftHorizGrad (fun q ↦ φ q t) (liftPoint p (η (p, t))) +
        surfaceVertVel φ η (p, t) • horizGrad (fun p' ↦ η (p', t)) p := by
  let q_η := liftPoint p (η (p, t))
  let L_η := fderiv ℝ (fun p' ↦ η (p', t)) p
  have hpair : HasFDerivAt (fun p' : HorizPoint ↦ (p', η (p', t)))
      ((ContinuousLinearMap.id ℝ HorizPoint).prod L_η) p :=
    (hasFDerivAt_id p).prodMk hη.hasFDerivAt
  have hlift : HasFDerivAt (fun p' : HorizPoint ↦ liftPoint p' (η (p', t)))
      (liftPointCLM.comp ((ContinuousLinearMap.id ℝ HorizPoint).prod L_η)) p := by
    simpa [Function.comp_def] using liftPointCLM.hasFDerivAt.comp p hpair
  have hsurf : HasFDerivAt (fun p' : HorizPoint ↦ surfacePotential φ η (p', t))
      ((fderiv ℝ (fun q ↦ φ q t) q_η).comp
        (liftPointCLM.comp ((ContinuousLinearMap.id ℝ HorizPoint).prod L_η))) p := by
    simpa [Function.comp_def, surfacePotential] using hφ.hasFDerivAt.comp p hlift
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_horizGrad_eq_fderiv, hsurf.fderiv]
  change fderiv ℝ (fun q ↦ φ q t) q_η (liftPoint v (L_η v)) = _
  rw [← inner_spatialGrad_eq_fderiv, spatialGrad_eq_liftPoint, inner_liftPoint,
    show L_η v = ⟪horizGrad (fun p' ↦ η (p', t)) p, v⟫ from
      (inner_horizGrad_eq_fderiv (fun p' ↦ η (p', t)) p v).symm, inner_add_left, inner_smul_left]
  simp [q_η, surfaceVertVel]

/-- **Temporal surface-potential chain rule**:
$\partial_t \phi_\eta(p, t) = (\partial_t \phi)((p, \eta(p, t)), t) +
w_\eta(p, t)\,\partial_t \eta(p, t)$. -/
theorem timeDeriv_surfacePotential {φ : SpacePoint → ℝ → ℝ} {η : HorizPoint × ℝ → ℝ}
    {p : HorizPoint} {t : ℝ}
    (hφ : DifferentiableAt ℝ (fun qt : SpacePoint × ℝ ↦ φ qt.1 qt.2)
      (liftPoint p (η (p, t)), t))
    (hη : DifferentiableAt ℝ (fun t' ↦ η (p, t')) t) :
    timeDeriv (surfacePotential φ η) (p, t) =
      spatialTimeDeriv φ (liftPoint p (η (p, t))) t +
        surfaceVertVel φ η (p, t) * timeDeriv η (p, t) := by
  let q_η : SpacePoint := liftPoint p (η (p, t))
  let e3 : SpacePoint := EuclideanSpace.single 2 1
  let Φ : SpacePoint × ℝ → ℝ := fun qt ↦ φ qt.1 qt.2
  let L : SpacePoint × ℝ →L[ℝ] ℝ := fderiv ℝ Φ (liftPoint p (η (p, t)), t)
  let γ : ℝ → SpacePoint × ℝ := fun t' ↦ (liftPoint p (η (p, t')), t')
  have hΦ : HasFDerivAt Φ L (γ t) := hφ.hasFDerivAt
  have hlift_t : HasDerivAt (fun t' : ℝ ↦ liftPoint p (η (p, t'))) (timeDeriv η (p, t) • e3) t :=
    (by simpa [Function.comp_def] using
      (hasDerivAt_liftPoint_vert p (η (p, t))).scomp t hη.hasDerivAt :
      HasDerivAt (fun t' : ℝ ↦ liftPoint p (η (p, t'))) _ t).congr_deriv (by rw [timeDeriv_apply])
  have hcurve : HasDerivAt γ (timeDeriv η (p, t) • e3, (1 : ℝ)) t :=
    hlift_t.prodMk (hasDerivAt_id t)
  have hsurf : HasDerivAt (fun t' : ℝ ↦ surfacePotential φ η (p, t'))
      (L (timeDeriv η (p, t) • e3, 1)) t := by
    simpa [Function.comp_def, surfacePotential, Φ, γ] using hΦ.comp_hasDerivAt t hcurve
  have hspace : HasFDerivAt (fun q : SpacePoint ↦ φ q t)
      (L.comp (ContinuousLinearMap.inl ℝ SpacePoint ℝ)) q_η := by
    have hinl : HasFDerivAt (fun q : SpacePoint ↦ (q, t))
        (ContinuousLinearMap.inl ℝ SpacePoint ℝ) q_η :=
      (hasFDerivAt_id q_η).prodMk (hasFDerivAt_const t q_η)
    simpa [Function.comp_def, Φ] using hΦ.comp q_η hinl
  have htime : HasDerivAt (fun t' : ℝ ↦ φ q_η t') (L (0, 1)) t := by
    let γ₀ : ℝ → SpacePoint × ℝ := fun t' ↦ (q_η, t')
    have hΦ₀ : HasFDerivAt Φ L (γ₀ t) := hφ.hasFDerivAt
    have hinr : HasDerivAt γ₀ ((0 : SpacePoint), (1 : ℝ)) t :=
      (hasDerivAt_const t q_η).prodMk (hasDerivAt_id t)
    simpa [Function.comp_def, Φ, γ₀] using hΦ₀.comp_hasDerivAt t hinr
  have hsplit : (timeDeriv η (p, t) • e3, (1 : ℝ)) =
      ((0 : SpacePoint), (1 : ℝ)) + timeDeriv η (p, t) • (e3, (0 : ℝ)) := by ext <;> simp
  rw [timeDeriv_apply, hsurf.deriv, hsplit, map_add, map_smul, smul_eq_mul,
    spatialTimeDeriv_apply, htime.deriv]
  have hw : L (e3, 0) = surfaceVertVel φ η (p, t) := by
    rw [surfaceVertVel_apply, partialZ_of_hasFDerivAt hspace]; rfl
  rw [hw, mul_comm]

/-- **Pointwise Zakharov-Eulerian Free-Surface Equivalence Theorem**: under surface
differentiability of $\phi$ and $\eta$ at $(p, t)$, `IsZakharovFreeSurfaceAt` holds if and only if
`IsEulerianFreeSurfaceAt` holds. -/
theorem isZakharovFreeSurfaceAt_iff_isEulerianFreeSurfaceAt {g : ℝ}
    {φ : SpacePoint → ℝ → ℝ} {η : HorizPoint × ℝ → ℝ} {p : HorizPoint} {t : ℝ}
    (hφ : DifferentiableAt ℝ (fun qt : SpacePoint × ℝ ↦ φ qt.1 qt.2)
      (liftPoint p (η (p, t)), t))
    (hη_x : DifferentiableAt ℝ (fun p' ↦ η (p', t)) p)
    (hη_t : DifferentiableAt ℝ (fun t' ↦ η (p, t')) t) :
    IsZakharovFreeSurfaceAt g φ η (p, t) ↔ IsEulerianFreeSurfaceAt g φ η (p, t) := by
  have hφ_x : DifferentiableAt ℝ (fun q ↦ φ q t) (liftPoint p (η (p, t))) := by
    have hinl : DifferentiableAt ℝ (fun q : SpacePoint ↦ (q, t)) (liftPoint p (η (p, t))) :=
      differentiableAt_id.prodMk (differentiableAt_const t)
    simpa [Function.comp_def] using hφ.comp (liftPoint p (η (p, t))) hinl
  rw [IsZakharovFreeSurfaceAt, IsEulerianFreeSurfaceAt]; dsimp only
  rw [horizGrad_surfacePotential hφ_x hη_x, timeDeriv_surfacePotential hφ hη_t]
  set u_h := liftHorizGrad (fun q ↦ φ q t) (liftPoint p (η (p, t)))
  set grad_η := horizGrad (fun p' ↦ η (p', t)) p
  set w_η := surfaceVertVel φ η (p, t)
  have hkin_rhs : zakharovKinematicRHS grad_η (u_h + w_η • grad_η) w_η = w_η - ⟪u_h, grad_η⟫ := by
    rw [zakharovKinematicRHS_apply, inner_add_right, inner_smul_right, real_inner_comm grad_η u_h]
    ring
  have hdyn_rhs : zakharovDynamicRHS g (η (p, t)) grad_η (u_h + w_η • grad_η) w_η =
      -g * η (p, t) - (1 / 2 : ℝ) * (‖u_h‖ ^ 2 + w_η ^ 2) + w_η * (w_η - ⟪u_h, grad_η⟫) := by
    rw [zakharovDynamicRHS_apply, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_comm grad_η u_h, real_inner_self_eq_norm_sq u_h]
    simp only [conj_trivial]; ring
  rw [hkin_rhs, hdyn_rhs]
  constructor
  · rintro ⟨hkin, hdyn⟩; refine ⟨by linarith, ?_⟩; rw [hkin] at hdyn; linarith
  · rintro ⟨hkin, hdyn⟩
    have hkin' : timeDeriv η (p, t) = w_η - ⟪u_h, grad_η⟫ := by linarith
    exact ⟨hkin', by rw [hkin']; linarith⟩

/-- **Domain-wide Zakharov-Eulerian Free-Surface Equivalence Theorem** on $D \times T$. -/
theorem isZakharovFreeSurfaceOn_iff_isEulerianFreeSurfaceOn {g : ℝ}
    {D : Set HorizPoint} {T : Set ℝ} {φ : SpacePoint → ℝ → ℝ} {η : HorizPoint × ℝ → ℝ}
    (hφ : ∀ p ∈ D, ∀ t ∈ T, DifferentiableAt ℝ (fun qt : SpacePoint × ℝ ↦ φ qt.1 qt.2)
      (liftPoint p (η (p, t)), t))
    (hη_x : ∀ p ∈ D, ∀ t ∈ T, DifferentiableAt ℝ (fun p' ↦ η (p', t)) p)
    (hη_t : ∀ p ∈ D, ∀ t ∈ T, DifferentiableAt ℝ (fun t' ↦ η (p, t')) t) :
    IsZakharovFreeSurfaceOn g D T φ η ↔ IsEulerianFreeSurfaceOn g D T φ η :=
  forall₂_congr fun p hp ↦ forall₂_congr fun t ht ↦
    isZakharovFreeSurfaceAt_iff_isEulerianFreeSurfaceAt (hφ p hp t ht) (hη_x p hp t ht)
      (hη_t p hp t ht)

/-! ### 4. Linearized Potential Flow (LPF) and Exact 3D Airy Progressive Waves -/

/-- Linearized kinematic free-surface right-hand side $w_\eta$. -/
def lpfKinematicRHS (wEta : ℝ) : ℝ := wEta
/-- Defining formula for `lpfKinematicRHS`. -/
theorem lpfKinematicRHS_def : lpfKinematicRHS = fun wEta ↦ wEta := rfl
/-- Pointwise evaluation of `lpfKinematicRHS`. -/
@[simp, grind =] theorem lpfKinematicRHS_apply (wEta : ℝ) : lpfKinematicRHS wEta = wEta := rfl

/-- Linearized dynamic free-surface right-hand side $-g \eta$. -/
def lpfDynamicRHS (g eta : ℝ) : ℝ := -g * eta
/-- Defining formula for `lpfDynamicRHS`. -/
theorem lpfDynamicRHS_def (g : ℝ) : lpfDynamicRHS g = fun eta ↦ -g * eta := rfl
/-- Pointwise evaluation of `lpfDynamicRHS`. -/
@[simp, grind =] theorem lpfDynamicRHS_apply (g eta : ℝ) : lpfDynamicRHS g eta = -g * eta := rfl

/-- Pointwise linearized potential-flow (LPF) kinematic and dynamic free-surface equations at
$z = 0$: $\partial_t \eta = (\partial_z \phi)|_{z=0}$ and $(\partial_t \phi)|_{z=0} = -g \eta$. -/
def IsLPFFreeSurfaceAt (g : ℝ) (φ : SpacePoint → ℝ → ℝ) (η : HorizPoint × ℝ → ℝ)
    (pt : HorizPoint × ℝ) : Prop :=
  timeDeriv η pt = lpfKinematicRHS (surfaceVertVel φ 0 pt) ∧
    timeDeriv (surfacePotential φ 0) pt = lpfDynamicRHS g (η pt)

/-- Linearized potential-flow (LPF) free-surface evolution equations on $D \times T$. -/
def IsLPFFreeSurfaceOn (g : ℝ) (D : Set HorizPoint) (T : Set ℝ)
    (φ : SpacePoint → ℝ → ℝ) (η : HorizPoint × ℝ → ℝ) : Prop :=
  ∀ p ∈ D, ∀ t ∈ T, IsLPFFreeSurfaceAt g φ η (p, t)

/-- First-order amplitude derivative $\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0}$ of the
$\varepsilon$-scaled Zakharov kinematic right-hand side equals `lpfKinematicRHS wEta`. -/
theorem hasDerivAt_scaled_zakharovKinematicRHS_zero
    (gradEta gradPhiEta : HorizPoint) (wEta : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ zakharovKinematicRHS (ε • gradEta) (ε • gradPhiEta) (ε * wEta))
      (lpfKinematicRHS wEta) 0 := by
  have heq : (fun ε : ℝ ↦ zakharovKinematicRHS (ε • gradEta) (ε • gradPhiEta) (ε * wEta)) =
      fun ε : ℝ ↦ -⟪gradEta, gradPhiEta⟫ * ε ^ 2 + wEta * ε +
        wEta * ⟪gradEta, gradEta⟫ * ε ^ 3 := by
    ext ε
    rw [zakharovKinematicRHS_apply, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right]; simp only [conj_trivial]; ring
  rw [heq]
  exact ((((hasDerivAt_pow 2 (0 : ℝ)).const_mul (-⟪gradEta, gradPhiEta⟫)).add
    ((hasDerivAt_id (0 : ℝ)).const_mul wEta)).add
    ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (wEta * ⟪gradEta, gradEta⟫))).congr_deriv
    (by simp [lpfKinematicRHS_apply])

/-- First-order amplitude derivative $\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0}$ of the
$\varepsilon$-scaled Zakharov dynamic right-hand side equals `lpfDynamicRHS g eta`. -/
theorem hasDerivAt_scaled_zakharovDynamicRHS_zero
    (g eta : ℝ) (gradEta gradPhiEta : HorizPoint) (wEta : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦ zakharovDynamicRHS g (ε * eta) (ε • gradEta) (ε • gradPhiEta) (ε * wEta))
      (lpfDynamicRHS g eta) 0 := by
  have heq : (fun ε : ℝ ↦
        zakharovDynamicRHS g (ε * eta) (ε • gradEta) (ε • gradPhiEta) (ε * wEta)) =
      fun ε : ℝ ↦ (-g * eta) * ε +
        (-(1 / 2 : ℝ) * ⟪gradPhiEta, gradPhiEta⟫ + (1 / 2 : ℝ) * wEta ^ 2) * ε ^ 2 +
        ((1 / 2 : ℝ) * wEta ^ 2 * ⟪gradEta, gradEta⟫) * ε ^ 4 := by
    ext ε
    rw [zakharovDynamicRHS_apply, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right]; simp only [conj_trivial]; ring
  rw [heq]
  exact ((((hasDerivAt_id (0 : ℝ)).const_mul (-g * eta)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).const_mul
      (-(1 / 2 : ℝ) * ⟪gradPhiEta, gradPhiEta⟫ + (1 / 2 : ℝ) * wEta ^ 2))).add
    ((hasDerivAt_pow 4 (0 : ℝ)).const_mul
      ((1 / 2 : ℝ) * wEta ^ 2 * ⟪gradEta, gradEta⟫))).congr_deriv (by simp [lpfDynamicRHS_apply])

/-- Combined first-order amplitude derivative of the $\varepsilon$-scaled Zakharov right-hand sides
at $\varepsilon = 0$, recovering `(lpfKinematicRHS wEta, lpfDynamicRHS g eta)`. -/
theorem hasDerivAt_scaled_zakharovRHS_zero
    (g eta : ℝ) (gradEta gradPhiEta : HorizPoint) (wEta : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ (zakharovKinematicRHS (ε • gradEta) (ε • gradPhiEta) (ε * wEta),
        zakharovDynamicRHS g (ε * eta) (ε • gradEta) (ε • gradPhiEta) (ε * wEta)))
      (lpfKinematicRHS wEta, lpfDynamicRHS g eta) 0 :=
  (hasDerivAt_scaled_zakharovKinematicRHS_zero gradEta gradPhiEta wEta).prodMk
    (hasDerivAt_scaled_zakharovDynamicRHS_zero g eta gradEta gradPhiEta wEta)

/-- Three-dimensional Airy progressive wave free-surface elevation
$\eta_{\mathrm{Airy}}(p, t) = A \cos(\langle \boldsymbol{k}, p \rangle - \omega t)$. -/
def airyEta (A : ℝ) (kVec : HorizPoint) (freq : ℝ) (pt : HorizPoint × ℝ) : ℝ :=
  A * Real.cos (⟪kVec, pt.1⟫ - freq * pt.2)
/-- Defining formula for `airyEta`. -/
theorem airyEta_def (A : ℝ) (kVec : HorizPoint) (freq : ℝ) :
    airyEta A kVec freq = fun pt ↦ A * Real.cos (⟪kVec, pt.1⟫ - freq * pt.2) := rfl
/-- Pointwise evaluation of `airyEta`. -/
@[simp, grind =] theorem airyEta_apply (A : ℝ) (kVec : HorizPoint) (freq : ℝ)
    (pt : HorizPoint × ℝ) :
    airyEta A kVec freq pt = A * Real.cos (⟪kVec, pt.1⟫ - freq * pt.2) := rfl

/-- Three-dimensional Airy progressive wave velocity potential over flat depth $h$:
$\phi_{\mathrm{Airy}}(q, t) = \frac{A g}{\omega}
\frac{\cosh(\|\boldsymbol{k}\|(z + h))}{\cosh(\|\boldsymbol{k}\| h)}
\sin(\langle \boldsymbol{k}, (x, y) \rangle - \omega t)$. -/
def airyPotential (A g h : ℝ) (kVec : HorizPoint) (freq : ℝ) (q : SpacePoint) (t : ℝ) : ℝ :=
  (A * g / freq) * (Real.cosh (‖kVec‖ * (vertCoordCLM q + h)) / Real.cosh (‖kVec‖ * h)) *
    Real.sin (⟪kVec, projHorizCLM q⟫ - freq * t)
/-- Defining formula for `airyPotential`. -/
theorem airyPotential_def (A g h : ℝ) (kVec : HorizPoint) (freq : ℝ) :
    airyPotential A g h kVec freq = fun q t ↦
      (A * g / freq) * (Real.cosh (‖kVec‖ * (vertCoordCLM q + h)) / Real.cosh (‖kVec‖ * h)) *
        Real.sin (⟪kVec, projHorizCLM q⟫ - freq * t) := rfl
/-- Pointwise evaluation of `airyPotential`. -/
@[simp, grind =] theorem airyPotential_apply (A g h : ℝ) (kVec : HorizPoint) (freq : ℝ)
    (q : SpacePoint) (t : ℝ) : airyPotential A g h kVec freq q t =
      (A * g / freq) * (Real.cosh (‖kVec‖ * (vertCoordCLM q + h)) / Real.cosh (‖kVec‖ * h)) *
        Real.sin (⟪kVec, projHorizCLM q⟫ - freq * t) := rfl

/-- Smoothness ($C^n$) of `q ↦ airyPotential A g h kVec freq q t` on `SpacePoint`. -/
theorem contDiff_airyPotential (A g h : ℝ) (kVec : HorizPoint) (freq t : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : SpacePoint ↦ airyPotential A g h kVec freq q t) :=
  (contDiff_const.mul ((Real.contDiff_cosh.comp
    (contDiff_const.mul (vertCoordCLM.contDiff.add contDiff_const))).div_const _)).mul
    (Real.contDiff_sin.comp (((innerSL ℝ kVec).comp projHorizCLM).contDiff.sub contDiff_const))

private lemma hasFDerivAt_airyPhase (kVec : HorizPoint) (freq t : ℝ) (q : SpacePoint) :
    HasFDerivAt (fun q' : SpacePoint ↦ ⟪kVec, projHorizCLM q'⟫ - freq * t)
      ((innerSL ℝ kVec).comp projHorizCLM) q :=
  (((innerSL ℝ kVec).comp projHorizCLM).hasFDerivAt.sub
    (hasFDerivAt_const (freq * t) q)).congr_fderiv (sub_zero _)

private lemma hasFDerivAt_airyVertArg (h : ℝ) (kVec : HorizPoint) (q : SpacePoint) :
    HasFDerivAt (fun q' : SpacePoint ↦ ‖kVec‖ * (vertCoordCLM q' + h)) (‖kVec‖ • vertCoordCLM) q :=
  ((vertCoordCLM.hasFDerivAt.add (hasFDerivAt_const h q)).congr_fderiv (add_zero _)).const_mul
    ‖kVec‖

private lemma hasFDerivAt_comp_real {g : ℝ → ℝ} {g' : ℝ} {f : SpacePoint → ℝ}
    {L : SpacePoint →L[ℝ] ℝ} {q : SpacePoint} (hg : HasDerivAt g g' (f q))
    (hf : HasFDerivAt f L q) : HasFDerivAt (fun q' ↦ g (f q')) (g' • L) q :=
  (hg.hasFDerivAt.comp q hf).congr_fderiv (by ext v; simp [mul_comm])

private lemma hasFDerivAt_airyPotential (A g h : ℝ) (kVec : HorizPoint) (freq t : ℝ)
    (q : SpacePoint) :
    HasFDerivAt (fun q' : SpacePoint ↦ airyPotential A g h kVec freq q' t)
      (((A * g / freq / Real.cosh (‖kVec‖ * h)) * Real.sinh (‖kVec‖ * (vertCoordCLM q + h)) *
          Real.sin (⟪kVec, projHorizCLM q⟫ - freq * t)) • (‖kVec‖ • vertCoordCLM) +
        ((A * g / freq / Real.cosh (‖kVec‖ * h)) * Real.cosh (‖kVec‖ * (vertCoordCLM q + h)) *
          Real.cos (⟪kVec, projHorizCLM q⟫ - freq * t)) •
          ((innerSL ℝ kVec).comp projHorizCLM)) q := by
  let c := A * g / freq / Real.cosh (‖kVec‖ * h)
  have heq : (fun q' : SpacePoint ↦ airyPotential A g h kVec freq q' t) = fun q' ↦
      (c * Real.cosh (‖kVec‖ * (vertCoordCLM q' + h))) *
        Real.sin (⟪kVec, projHorizCLM q'⟫ - freq * t) := by
    ext q'; simp only [airyPotential_apply, c]; ring
  rw [heq]
  have hcosh := hasFDerivAt_comp_real (Real.hasDerivAt_cosh _) (hasFDerivAt_airyVertArg h kVec q)
  have hsin := hasFDerivAt_comp_real (Real.hasDerivAt_sin _) (hasFDerivAt_airyPhase kVec freq t q)
  refine ((hcosh.const_mul c).mul hsin).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, smul_eq_mul, c]; ring

private lemma partialX_airyPotential (A g h : ℝ) (kVec : HorizPoint) (freq t : ℝ) (q : SpacePoint) :
    partialX (fun q' ↦ airyPotential A g h kVec freq q' t) q =
      (A * g / freq / Real.cosh (‖kVec‖ * h)) * Real.cosh (‖kVec‖ * (vertCoordCLM q + h)) *
        Real.cos (⟪kVec, projHorizCLM q⟫ - freq * t) * kVec 0 := by
  rw [partialX_of_hasFDerivAt (hasFDerivAt_airyPotential A g h kVec freq t q)]
  have hp : ⟪kVec, projHorizCLM (EuclideanSpace.single 0 1)⟫ = kVec 0 := by
    rw [horizPoint_inner_eq]; simp [EuclideanSpace.single]
  simp [add_apply, smul_apply, hp, vertCoordCLM, EuclideanSpace.single]

private lemma partialY_airyPotential (A g h : ℝ) (kVec : HorizPoint) (freq t : ℝ) (q : SpacePoint) :
    partialY (fun q' ↦ airyPotential A g h kVec freq q' t) q =
      (A * g / freq / Real.cosh (‖kVec‖ * h)) * Real.cosh (‖kVec‖ * (vertCoordCLM q + h)) *
        Real.cos (⟪kVec, projHorizCLM q⟫ - freq * t) * kVec 1 := by
  rw [partialY_of_hasFDerivAt (hasFDerivAt_airyPotential A g h kVec freq t q)]
  have hp : ⟪kVec, projHorizCLM (EuclideanSpace.single 1 1)⟫ = kVec 1 := by
    rw [horizPoint_inner_eq]; simp [EuclideanSpace.single]
  simp [add_apply, smul_apply, hp, vertCoordCLM, EuclideanSpace.single]

/-- Exact vertical velocity of `airyPotential` at any point `(q, t)`. -/
theorem partialZ_airyPotential (A g h : ℝ) (kVec : HorizPoint) (freq t : ℝ) (q : SpacePoint) :
    partialZ (fun q' ↦ airyPotential A g h kVec freq q' t) q =
      (A * g / freq / Real.cosh (‖kVec‖ * h)) * Real.sinh (‖kVec‖ * (vertCoordCLM q + h)) *
        Real.sin (⟪kVec, projHorizCLM q⟫ - freq * t) * ‖kVec‖ := by
  rw [partialZ_of_hasFDerivAt (hasFDerivAt_airyPotential A g h kVec freq t q)]
  have hp : ⟪kVec, projHorizCLM (EuclideanSpace.single 2 1)⟫ = 0 := by
    rw [horizPoint_inner_eq]; simp [EuclideanSpace.single]
  simp [add_apply, smul_apply, hp, vertCoordCLM, EuclideanSpace.single]

/-- **Exact harmonicity of `airyPotential`**: $\nabla^2 \phi_{\mathrm{Airy}}(q, t) = 0$ everywhere
on $\mathbb{R}^3$. -/
theorem spatialLaplacian_airyPotential_eq_zero (A g h : ℝ) (kVec : HorizPoint) (freq : ℝ)
    (q : SpacePoint) (t : ℝ) :
    spatialLaplacian (fun q' ↦ airyPotential A g h kVec freq q' t) q = 0 := by
  let c := A * g / freq / Real.cosh (‖kVec‖ * h)
  have hcosh := hasFDerivAt_comp_real (Real.hasDerivAt_cosh _) (hasFDerivAt_airyVertArg h kVec q)
  have hsinh := hasFDerivAt_comp_real (Real.hasDerivAt_sinh _) (hasFDerivAt_airyVertArg h kVec q)
  have hcos := hasFDerivAt_comp_real (Real.hasDerivAt_cos _) (hasFDerivAt_airyPhase kVec freq t q)
  have hsin := hasFDerivAt_comp_real (Real.hasDerivAt_sin _) (hasFDerivAt_airyPhase kVec freq t q)
  have hp0 : ⟪kVec, projHorizCLM (EuclideanSpace.single 0 1)⟫ = kVec 0 := by
    rw [horizPoint_inner_eq]; simp [EuclideanSpace.single]
  have hp1 : ⟪kVec, projHorizCLM (EuclideanSpace.single 1 1)⟫ = kVec 1 := by
    rw [horizPoint_inner_eq]; simp [EuclideanSpace.single]
  have hp2 : ⟪kVec, projHorizCLM (EuclideanSpace.single 2 1)⟫ = 0 := by
    rw [horizPoint_inner_eq]; simp [EuclideanSpace.single]
  have hv0 : vertCoordCLM (EuclideanSpace.single 0 1) = 0 := by simp [EuclideanSpace.single]
  have hv1 : vertCoordCLM (EuclideanSpace.single 1 1) = 0 := by simp [EuclideanSpace.single]
  have hv2 : vertCoordCLM (EuclideanSpace.single 2 1) = 1 := by simp [EuclideanSpace.single]
  have hxx : partialX (partialX (fun q' ↦ airyPotential A g h kVec freq q' t)) q =
      -(kVec 0 ^ 2) * (c * Real.cosh (‖kVec‖ * (vertCoordCLM q + h)) *
        Real.sin (⟪kVec, projHorizCLM q⟫ - freq * t)) := by
    rw [funext (partialX_airyPotential A g h kVec freq t)]
    have hd : HasFDerivAt (fun q' ↦ c * Real.cosh (‖kVec‖ * (vertCoordCLM q' + h)) *
        Real.cos (⟪kVec, projHorizCLM q'⟫ - freq * t) * kVec 0) _ q :=
      ((hcosh.const_mul c).mul hcos).mul_const (kVec 0)
    rw [partialX_of_hasFDerivAt hd]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hv0, hp0,
      smul_eq_mul]; ring
  have hyy : partialY (partialY (fun q' ↦ airyPotential A g h kVec freq q' t)) q =
      -(kVec 1 ^ 2) * (c * Real.cosh (‖kVec‖ * (vertCoordCLM q + h)) *
        Real.sin (⟪kVec, projHorizCLM q⟫ - freq * t)) := by
    rw [funext (partialY_airyPotential A g h kVec freq t)]
    have hd : HasFDerivAt (fun q' ↦ c * Real.cosh (‖kVec‖ * (vertCoordCLM q' + h)) *
        Real.cos (⟪kVec, projHorizCLM q'⟫ - freq * t) * kVec 1) _ q :=
      ((hcosh.const_mul c).mul hcos).mul_const (kVec 1)
    rw [partialY_of_hasFDerivAt hd]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hv1, hp1,
      smul_eq_mul]; ring
  have hzz : partialZ (partialZ (fun q' ↦ airyPotential A g h kVec freq q' t)) q =
      ‖kVec‖ ^ 2 * (c * Real.cosh (‖kVec‖ * (vertCoordCLM q + h)) *
        Real.sin (⟪kVec, projHorizCLM q⟫ - freq * t)) := by
    rw [funext (partialZ_airyPotential A g h kVec freq t)]
    have hd : HasFDerivAt (fun q' ↦ c * Real.sinh (‖kVec‖ * (vertCoordCLM q' + h)) *
        Real.sin (⟪kVec, projHorizCLM q'⟫ - freq * t) * ‖kVec‖) _ q :=
      ((hsinh.const_mul c).mul hsin).mul_const ‖kVec‖
    rw [partialZ_of_hasFDerivAt hd]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hv2, hp2,
      smul_eq_mul]; ring
  rw [spatialLaplacian_apply, hxx, hyy, hzz, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; ring

/-- **Impermeable flat-bed Neumann condition for `airyPotential`**:
$\partial_z \phi_{\mathrm{Airy}}(q, t) = 0$ at every bottom point $q$ with $z = -h$. -/
theorem partialZ_airyPotential_at_bed (A g h : ℝ) (kVec : HorizPoint) (freq : ℝ)
    {q : SpacePoint} (hq : vertCoordCLM q = -h) (t : ℝ) :
    partialZ (fun q' ↦ airyPotential A g h kVec freq q' t) q = 0 := by
  rw [partialZ_airyPotential, hq, neg_add_cancel, mul_zero, Real.sinh_zero]; ring

/-- **Horizontal spatial periodicity of `airyPotential`**: invariant under
$q \mapsto q + \mathrm{liftPoint}(\ell, 0)$ whenever $\langle \boldsymbol{k}, \ell \rangle = 2\pi m$
($m \in \mathbb{Z}$). -/
theorem airyPotential_periodic_of_inner_mem_two_pi_int (A g h : ℝ) (kVec ℓ : HorizPoint)
    (freq : ℝ) (hper : ∃ m : ℤ, ⟪kVec, ℓ⟫ = 2 * Real.pi * m) (q : SpacePoint) (t : ℝ) :
    airyPotential A g h kVec freq (q + liftPoint ℓ 0) t = airyPotential A g h kVec freq q t := by
  rcases hper with ⟨m, hm⟩
  have hsin : Real.sin (⟪kVec, projHorizCLM q + ℓ⟫ - freq * t) =
      Real.sin (⟪kVec, projHorizCLM q⟫ - freq * t) := by
    rw [inner_add_right, hm, show ⟪kVec, projHorizCLM q⟫ + 2 * Real.pi * m - freq * t =
      (⟪kVec, projHorizCLM q⟫ - freq * t) + m * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]
  simp only [airyPotential_apply, map_add, projHorizCLM_liftPoint, vertCoordCLM_liftPoint,
    add_zero, hsin]

/-- Pure-gravity bridge: `WaterWave.capillaryGravityFreqSq g h 0 ‖kVec‖ = g * ‖kVec‖ *
Real.tanh (‖kVec‖ * h)`. -/
theorem capillaryGravityFreqSq_zero_sigma_eq (g h : ℝ) (kVec : HorizPoint) :
    WaterWave.capillaryGravityFreqSq g h 0 ‖kVec‖ = g * ‖kVec‖ * Real.tanh (‖kVec‖ * h) := by
  simp [WaterWave.capillaryGravityFreqSq_apply]

/-- **3D Airy Linear Dispersion Theorem** on `Set.univ × T` (for any nonempty time set `T`). -/
theorem isLPFFreeSurfaceOn_airyWave_iff_of_nonempty {A g h freq : ℝ} {kVec : HorizPoint}
    {T : Set ℝ} (hT : T.Nonempty) (hA : A ≠ 0) (hk : kVec ≠ 0) (_hh : 0 < h) (hω : 0 < freq) :
    IsLPFFreeSurfaceOn g Set.univ T (airyPotential A g h kVec freq) (airyEta A kVec freq) ↔
      freq ^ 2 = g * ‖kVec‖ * Real.tanh (‖kVec‖ * h) := by
  have hcosh_ne : Real.cosh (‖kVec‖ * h) ≠ 0 := (Real.cosh_pos _).ne'
  have hω_ne : freq ≠ 0 := hω.ne'
  have hph : ∀ p t, HasDerivAt (fun t' : ℝ ↦ ⟪kVec, p⟫ - freq * t') (-freq) t := fun p t ↦
    ((hasDerivAt_const t ⟪kVec, p⟫).sub ((hasDerivAt_id t).const_mul freq)).congr_deriv (by ring)
  have hη_t : ∀ p t, timeDeriv (airyEta A kVec freq) (p, t) =
      A * freq * Real.sin (⟪kVec, p⟫ - freq * t) := fun p t ↦ by
    have hd : HasDerivAt (fun t' : ℝ ↦ A * Real.cos (⟪kVec, p⟫ - freq * t'))
        (A * (-Real.sin (⟪kVec, p⟫ - freq * t) * -freq)) t :=
      ((Real.hasDerivAt_cos _).comp t (hph p t)).const_mul A
    rw [timeDeriv_apply]; exact hd.deriv.trans (by ring)
  have hφ_t : ∀ p t, timeDeriv (surfacePotential (airyPotential A g h kVec freq) 0) (p, t) =
      -g * airyEta A kVec freq (p, t) := fun p t ↦ by
    have hsurf : (fun t' : ℝ ↦ surfacePotential (airyPotential A g h kVec freq) 0 (p, t')) =
        fun t' ↦ (A * g / freq) * Real.sin (⟪kVec, p⟫ - freq * t') := by
      ext t'; simp [surfacePotential_apply, airyPotential_apply, hcosh_ne]
    have hd : HasDerivAt (fun t' : ℝ ↦ (A * g / freq) * Real.sin (⟪kVec, p⟫ - freq * t'))
        ((A * g / freq) * (Real.cos (⟪kVec, p⟫ - freq * t) * -freq)) t :=
      ((Real.hasDerivAt_sin _).comp t (hph p t)).const_mul (A * g / freq)
    rw [timeDeriv_apply, hsurf]
    change deriv (fun t' ↦ (A * g / freq) * Real.sin (⟪kVec, p⟫ - freq * t')) t = _
    rw [hd.deriv, airyEta_apply]; field_simp
  have hw_0 : ∀ p t, surfaceVertVel (airyPotential A g h kVec freq) 0 (p, t) =
      (A * g * ‖kVec‖ * Real.tanh (‖kVec‖ * h) / freq) * Real.sin (⟪kVec, p⟫ - freq * t) :=
    fun p t ↦ by
      rw [surfaceVertVel_apply, Pi.zero_apply, partialZ_airyPotential, projHorizCLM_liftPoint,
        vertCoordCLM_liftPoint, zero_add, Real.tanh_eq_sinh_div_cosh]; field_simp
  constructor
  · intro hlpf
    rcases hT with ⟨t₀, ht₀⟩
    have hknorm2 : ‖kVec‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
    let p₀ : HorizPoint := ((Real.pi / 2 + freq * t₀) / ‖kVec‖ ^ 2) • kVec
    have hp₀_phase : ⟪kVec, p₀⟫ - freq * t₀ = Real.pi / 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp; ring
    have hkin := (hlpf p₀ trivial t₀ ht₀).1
    rw [hη_t, lpfKinematicRHS_apply, hw_0, hp₀_phase, Real.sin_pi_div_two, mul_one, mul_one] at hkin
    exact mul_left_cancel₀ hA (by have hkin' := (eq_div_iff hω_ne).mp hkin; linarith)
  · intro hdisp p _ t _
    refine ⟨?_, by rw [hφ_t, lpfDynamicRHS_apply]⟩
    rw [hη_t, lpfKinematicRHS_apply, hw_0, show A * g * ‖kVec‖ * Real.tanh (‖kVec‖ * h) / freq =
      A * freq from (div_eq_iff hω_ne).mpr (by linear_combination A * hdisp.symm)]

/-- **3D Airy Linear Dispersion Theorem** on `Set.univ × Set.univ`: for $A \neq 0$,
$\boldsymbol{k} \neq 0$, $0 < h$, and $0 < \omega$, $(\eta_{\mathrm{Airy}}, \phi_{\mathrm{Airy}})$
satisfies `IsLPFFreeSurfaceOn` iff $\omega^2 = g \|\boldsymbol{k}\| \tanh(\|\boldsymbol{k}\| h)$. -/
theorem isLPFFreeSurfaceOn_airyWave_iff {A g h freq : ℝ} {kVec : HorizPoint}
    (hA : A ≠ 0) (hk : kVec ≠ 0) (hh : 0 < h) (hω : 0 < freq) :
    IsLPFFreeSurfaceOn g Set.univ Set.univ (airyPotential A g h kVec freq)
      (airyEta A kVec freq) ↔ freq ^ 2 = g * ‖kVec‖ * Real.tanh (‖kVec‖ * h) :=
  isLPFFreeSurfaceOn_airyWave_iff_of_nonempty Set.univ_nonempty hA hk hh hω

/-- Concrete physical non-vacuity theorem at $g = 9.82\,\mathrm{m/s^2}$, unit depth $h = 1$,
wavenumber $\boldsymbol{k} = (2\pi, 0)$ ($kh = 2\pi$), amplitude $A = 0.01$, and exact dispersion
frequency $\omega = \sqrt{\omega_{\mathrm{cg}}^2(g, 1, 0, 2\pi)}$, simultaneously instantiating
`IsLPFFreeSurfaceOn` and `IsStrongLaplaceSolution` on `lpfFluidDomain`. -/
theorem airy_lpf_nonvacuous_witness :
    let kVec : HorizPoint := EuclideanSpace.single 0 (2 * Real.pi)
    let freq : ℝ := Real.sqrt (WaterWave.capillaryGravityFreqSq stdGravity 1 0 (2 * Real.pi))
    let hBed : HorizPoint → ℝ := fun _ ↦ 1
    let Ω : Set SpacePoint := lpfFluidDomain Set.univ hBed
    let Γη : Set SpacePoint := lpfFreeSurfaceBoundary Set.univ
    let Γb : Set SpacePoint := bathymetryBoundary Set.univ hBed
    let periods : Set SpacePoint := { q | ∃ m : ℤ, q = liftPoint (EuclideanSpace.single 0 m) 0 }
    0 < freq ∧ Ω.Nonempty ∧ IsOpen Ω ∧
      IsLPFFreeSurfaceOn stdGravity Set.univ timeDomain
        (airyPotential 0.01 stdGravity 1 kVec freq) (airyEta 0.01 kVec freq) ∧
      ∀ t ∈ timeDomain,
        IsStrongLaplaceSolution Ω Γη Γb ∅ periods
          (fun q ↦
            surfacePotential (airyPotential 0.01 stdGravity 1 kVec freq) 0 (projHorizCLM q, t))
          (fun q ↦ bathymetryOutwardNormal hBed (projHorizCLM q))
          (fun q ↦ airyPotential 0.01 stdGravity 1 kVec freq q t) := by
  dsimp only
  set kVec : HorizPoint := EuclideanSpace.single 0 (2 * Real.pi)
  set freq : ℝ := Real.sqrt (WaterWave.capillaryGravityFreqSq stdGravity 1 0 (2 * Real.pi))
  set hBed : HorizPoint → ℝ := fun _ ↦ 1
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hk_norm : ‖kVec‖ = 2 * Real.pi := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [kVec, EuclideanSpace.single, Real.sqrt_sq h2pi_pos.le]
  have hk_ne : kVec ≠ 0 := norm_ne_zero_iff.mp (hk_norm.symm ▸ h2pi_pos.ne')
  have hfreq_pos : 0 < WaterWave.capillaryGravityFreqSq stdGravity 1 0 (2 * Real.pi) :=
    WaterWave.capillaryGravityFreqSq_pos_of_ne_zero stdGravity_pos zero_lt_one le_rfl h2pi_pos.ne'
  have hω_pos : 0 < freq := Real.sqrt_pos.mpr hfreq_pos
  have hdisp : freq ^ 2 = stdGravity * ‖kVec‖ * Real.tanh (‖kVec‖ * 1) := by
    rw [Real.sq_sqrt hfreq_pos.le, ← hk_norm]; exact capillaryGravityFreqSq_zero_sigma_eq _ 1 kVec
  refine ⟨hω_pos, fnpfFluidDomain_zero_eq_lpfFluidDomain _ hBed 0 ▸
    fnpfFluidDomain_nonempty ⟨0, trivial, by simp [hBed]⟩,
    fnpfFluidDomain_zero_eq_lpfFluidDomain _ hBed 0 ▸
      isOpen_fnpfFluidDomain isOpen_univ continuousOn_const continuousOn_const,
    (isLPFFreeSurfaceOn_airyWave_iff_of_nonempty ⟨0, le_rfl⟩ (by norm_num) hk_ne zero_lt_one
      hω_pos).mpr hdisp, fun t _ ↦ ?_⟩
  have hBed_grad : ∀ p, horizGrad hBed p = 0 := fun p ↦
    horizGrad_of_hasFDerivAt (hasFDerivAt_const (1 : ℝ) p) |>.trans (by ext i; fin_cases i <;> rfl)
  refine
    { contDiffAt_domain := fun q _ ↦ (contDiff_airyPotential _ _ _ _ _ t (n := 2)).contDiffAt
      laplace_eq_zero := fun q _ ↦ spatialLaplacian_airyPotential_eq_zero _ _ _ _ _ q t
      dirichlet_freeSurface := fun q ⟨_, hqz⟩ ↦ by
        rw [surfacePotential_apply, Pi.zero_apply, ← hqz, liftPoint_projHoriz_vertCoord]
      differentiableAt_neumann := fun q _ ↦
        (contDiff_airyPotential _ _ _ _ _ t (n := 1)).contDiffAt.differentiableAt one_ne_zero
      neumann_eq_zero := by
        rintro q (⟨_, hqz⟩ | hfalse); swap; · exact False.elim hfalse
        rw [inner_spatialGrad_bathymetryOutwardNormal_eq_zero_iff_of_flat _ q (hBed_grad _)]
        exact partialZ_airyPotential_at_bed _ _ _ _ _ hqz t
      periodic := by
        rintro _ ⟨m, rfl⟩ q
        exact airyPotential_periodic_of_inner_mem_two_pi_int _ _ _ _ _ _
          ⟨m, by rw [horizPoint_inner_eq]; simp [kVec, EuclideanSpace.single]⟩ q t }

end Papers.arxiv_2506_09435

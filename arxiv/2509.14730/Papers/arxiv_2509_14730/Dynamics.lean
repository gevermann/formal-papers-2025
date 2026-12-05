module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Shimane, Purnanand Elango, Avishai
   Weiss, "Multi-Vehicle Guidance for Formation Flight on Libration Point Orbits",
   arXiv:2509.14730, https://arxiv.org/abs/2509.14730v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# N-Body Ephemeris Dynamics, Impulsive Propagation, and Multi-Vehicle Linearization

This module formalizes the single-spacecraft and multi-spacecraft high-fidelity ephemeris model
(HFEM) translational dynamics, impulsive velocity-change propagation, variational gravity-gradient
and block-Jacobian operators, canonical distance/velocity/time rescaling, and concrete
Earth–Moon–Sun ephemeris instantiations.

## Main declarations

- `Papers.arxiv_2509_14730.Dynamics.SpacecraftState`,
  `Papers.arxiv_2509_14730.Dynamics.spacecraftStateLpEquiv`,
  `Papers.arxiv_2509_14730.Dynamics.spacecraftStateEquiv`: six-dimensional position-velocity
  state space on `EuclideanSpace ℝ (Fin 3)` and its coordinate equivalences with
  `EuclideanSpace ℝ (Fin 6)`.
- `Papers.arxiv_2509_14730.Dynamics.invCubeVec`,
  `Papers.arxiv_2509_14730.Dynamics.dipoleGradientCLM`,
  `Papers.arxiv_2509_14730.Dynamics.dipoleGradientMatrix`,
  `Papers.arxiv_2509_14730.Dynamics.hasFDerivAt_invCubeVec`,
  `Papers.arxiv_2509_14730.Dynamics.trace_dipoleGradientMatrix`: inverse-cube dipole vector
  field, its Fréchet derivative away from the origin, symmetry, radial/orthogonal action, and
  unconditional zero trace.
- `Papers.arxiv_2509_14730.Dynamics.centralGravityAccel`,
  `Papers.arxiv_2509_14730.Dynamics.thirdBodyAccel`,
  `Papers.arxiv_2509_14730.Dynamics.cannonballSRPAccel`,
  `Papers.arxiv_2509_14730.Dynamics.HfemParams`,
  `Papers.arxiv_2509_14730.Dynamics.HfemParams.hfemAccel`,
  `Papers.arxiv_2509_14730.Dynamics.HfemParams.hfemField`: central-body gravity, third-body
  tidal perturbation, cannonball solar radiation pressure, and natural HFEM state vector field.
- `Papers.arxiv_2509_14730.Dynamics.impulseEmbed`,
  `Papers.arxiv_2509_14730.Dynamics.impulseEmbedMatrix`,
  `Papers.arxiv_2509_14730.Dynamics.impulsivePropagate`,
  `Papers.arxiv_2509_14730.Dynamics.impulsivePropagate_eq_iff_hasDerivWithinAt_Icc`,
  `Papers.arxiv_2509_14730.Dynamics.eq_impulsivePropagate_of_hasDerivAt_Icc`: impulsive velocity
  embedding and Fundamental Theorem of Calculus equivalence for post-impulse state propagation.
- `Papers.arxiv_2509_14730.Dynamics.HfemParams.IsCollisionFreeAt`,
  `Papers.arxiv_2509_14730.Dynamics.HfemParams.hfemGravityGradientCLM`,
  `Papers.arxiv_2509_14730.Dynamics.HfemParams.hfemGravityGradientMatrix`,
  `Papers.arxiv_2509_14730.Dynamics.HfemParams.hfemJacobianCLM`,
  `Papers.arxiv_2509_14730.Dynamics.HfemParams.hfemJacobianMatrix`,
  `Papers.arxiv_2509_14730.Dynamics.HfemParams.hasFDerivAt_hfemField`,
  `Papers.arxiv_2509_14730.Dynamics.HfemParams.trace_hfemJacobianMatrix`: collision-free locus,
  symmetric trace-free gravity-gradient operator, block Jacobian, Fréchet differentiability, and
  Liouville zero trace.
- `Papers.arxiv_2509_14730.Dynamics.canonicalVelUnit`,
  `Papers.arxiv_2509_14730.Dynamics.canonicalTimeUnit`,
  `Papers.arxiv_2509_14730.Dynamics.hasDerivAt_canonicalRescale`: canonical length/velocity/time
  nondimensionalization rescaling central-body gravity to unit parameter.
- `Papers.arxiv_2509_14730.Dynamics.MultiVehicleState`,
  `Papers.arxiv_2509_14730.Dynamics.MultiVehicleControl`,
  `Papers.arxiv_2509_14730.Dynamics.multiImpulseEmbed`,
  `Papers.arxiv_2509_14730.Dynamics.multiHfemField`,
  `Papers.arxiv_2509_14730.Dynamics.multiHfemJacobianCLM`,
  `Papers.arxiv_2509_14730.Dynamics.multiHfemJacobianMatrix`,
  `Papers.arxiv_2509_14730.Dynamics.hasFDerivAt_multiHfemField`,
  `Papers.arxiv_2509_14730.Dynamics.trace_multiHfemJacobianMatrix`: `M`-vehicle concatenated
  state/control spaces, decoupled HFEM dynamics, and block-diagonal Jacobian.
- `Papers.arxiv_2509_14730.Dynamics.earthMoonSunParams`,
  `Papers.arxiv_2509_14730.Dynamics.lunarFormationInitialState`,
  `Papers.arxiv_2509_14730.Dynamics.isCollisionFreeAt_lunarFormationInitialState`,
  `Papers.arxiv_2509_14730.Dynamics.hfemAccel_lunarFormationInitialState_ne_zero`:
  non-degenerate Earth–Moon–Sun ephemeris and two-spacecraft lunar orbit instantiation.

## Source correspondence

- `main.tex`, Section 2.1 (`\label{eq:dynamics}`, lines 179–214):
  `SpacecraftState`, `spacecraftStateLpEquiv`, `spacecraftStateEquiv`, `invCubeVec`,
  `centralGravityAccel`, `thirdBodyAccel`, `cannonballSRPAccel`, `cannonballSRPAccel_eq_invCubeVec`,
  `HfemParams`, `HfemParams.hfemAccel`, `HfemParams.hfemField`.
- `main.tex`, Section 2.1 (`\label{eq:IVP}`, lines 215–226):
  `impulseEmbed`, `impulseEmbedMatrix`, `equiv_spacecraftStateEquiv_impulseEmbed`,
  `impulsivePropagate`, `impulsivePropagate_eq_iff_hasDerivWithinAt_Icc`,
  `eq_impulsivePropagate_of_hasDerivAt_Icc`, `impulsivePropagate_eq_iff_hasDerivAt`.
- `main.tex`, Section 2.1 (`\label{eq:Jacobian}`, lines 227–236):
  `dipoleGradientCLM`, `dipoleGradientMatrix`, `hasFDerivAt_invCubeVec`,
  `trace_dipoleGradientMatrix`, `HfemParams.IsCollisionFreeAt`,
  `HfemParams.hfemGravityGradientCLM`, `HfemParams.hfemGravityGradientMatrix`,
  `HfemParams.hfemJacobianCLM`, `HfemParams.hfemJacobianMatrix`, `HfemParams.hasFDerivAt_hfemAccel`,
  `HfemParams.hasFDerivAt_hfemField`, `HfemParams.isSymm_hfemGravityGradientMatrix`,
  `HfemParams.trace_hfemJacobianMatrix`.
- `main.tex`, Section 2.1.1 (lines 239–242):
  `canonicalVelUnit`, `canonicalTimeUnit`, `canonicalVelUnit_sq_mul`,
  `canonicalTimeUnit_div_canonicalVelUnit`, `hasDerivAt_canonicalRescale`.
- `main.tex`, Section 2.1.2 (`\label{eq:augmented_state_control}`,
  lines 244–278, 404): `MultiVehicleState`, `MultiVehicleControl`, `multiVehicleStateEquiv`,
  `multiImpulseEmbed`, `multiImpulseEmbedMatrix`, `multiHfemField`, `multiHfemJacobianCLM`,
  `multiHfemJacobianMatrix`, `hasFDerivAt_multiHfemField`, `trace_multiHfemJacobianMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set Topology

namespace Papers.arxiv_2509_14730

namespace Dynamics

/-! ### Single-Spacecraft State Space and Six-Vector Coordinate Equivalence -/

/-- Translational state $(\boldsymbol{r}, \boldsymbol{v})$ of a single spacecraft in a
three-dimensional inertial Euclidean frame, with first component position and second component
velocity in `EuclideanSpace ℝ (Fin 3)`. -/
abbrev SpacecraftState : Type :=
  EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)

/-- Continuous linear equivalence between `SpacecraftState` and `EuclideanSpace ℝ (Fin 6)` placing
position coordinates at indices `0, 1, 2` (`Fin.castAdd 3`) and velocity coordinates at indices
`3, 4, 5` (`Fin.natAdd 3`), constructed from `EuclideanSpace.finAddEquivProd`. -/
def spacecraftStateEquiv : SpacecraftState ≃L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 3)).symm

@[simp, grind =]
theorem spacecraftStateEquiv_apply_castAdd (x : SpacecraftState) (i : Fin 3) :
    spacecraftStateEquiv x (Fin.castAdd 3 i) = x.1 i := by
  simp [spacecraftStateEquiv, EuclideanSpace.finAddEquivProd, ← finSumFinEquiv_apply_left]

@[simp, grind =]
theorem spacecraftStateEquiv_apply_addNat (x : SpacecraftState) (i : Fin 3) :
    spacecraftStateEquiv x (i.addNat 3) = x.2 i := by
  simp [spacecraftStateEquiv, EuclideanSpace.finAddEquivProd, ← Fin.natAdd_eq_addNat,
    ← finSumFinEquiv_apply_right]

/-- Velocity coordinate projection of `spacecraftStateEquiv` in `Fin.natAdd` form. -/
theorem spacecraftStateEquiv_apply_natAdd (x : SpacecraftState) (i : Fin 3) :
    spacecraftStateEquiv x (Fin.natAdd 3 i) = x.2 i := by
  simp

@[simp, grind =]
theorem spacecraftStateEquiv_apply_zero (x : SpacecraftState) :
    spacecraftStateEquiv x 0 = x.1 0 := spacecraftStateEquiv_apply_castAdd x 0

@[simp, grind =]
theorem spacecraftStateEquiv_apply_one (x : SpacecraftState) :
    spacecraftStateEquiv x 1 = x.1 1 := spacecraftStateEquiv_apply_castAdd x 1

@[simp, grind =]
theorem spacecraftStateEquiv_apply_two (x : SpacecraftState) :
    spacecraftStateEquiv x 2 = x.1 2 := spacecraftStateEquiv_apply_castAdd x 2

@[simp, grind =]
theorem spacecraftStateEquiv_apply_three (x : SpacecraftState) :
    spacecraftStateEquiv x 3 = x.2 0 := spacecraftStateEquiv_apply_natAdd x 0

@[simp, grind =]
theorem spacecraftStateEquiv_apply_four (x : SpacecraftState) :
    spacecraftStateEquiv x 4 = x.2 1 := spacecraftStateEquiv_apply_natAdd x 1

@[simp, grind =]
theorem spacecraftStateEquiv_apply_five (x : SpacecraftState) :
    spacecraftStateEquiv x 5 = x.2 2 := spacecraftStateEquiv_apply_natAdd x 2

@[simp, grind =]
theorem spacecraftStateEquiv_symm_fst_apply (y : EuclideanSpace ℝ (Fin 6)) (i : Fin 3) :
    (spacecraftStateEquiv.symm y).1 i = y (Fin.castAdd 3 i) := rfl

@[simp, grind =]
theorem spacecraftStateEquiv_symm_snd_apply (y : EuclideanSpace ℝ (Fin 6)) (i : Fin 3) :
    (spacecraftStateEquiv.symm y).2 i = y (i.addNat 3) :=
  congrArg y.ofLp (Fin.ext (Nat.add_comm 3 i.1))

/-- Linear isometry equivalence concatenating the $L^2$-product state `WithLp 2 SpacecraftState`
into a six-dimensional Euclidean vector $[\boldsymbol{r}^\top, \boldsymbol{v}^\top]^\top \in
\mathbb{R}^6$. -/
def spacecraftStateLpEquiv : WithLp 2 SpacecraftState ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6) where
  toLinearEquiv :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).toLinearEquiv.trans
      spacecraftStateEquiv.toLinearEquiv
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_six, Fin.sum_univ_three, Fin.sum_univ_three]
    change (spacecraftStateEquiv x.ofLp) 0 ^ 2 + (spacecraftStateEquiv x.ofLp) 1 ^ 2 +
      (spacecraftStateEquiv x.ofLp) 2 ^ 2 + (spacecraftStateEquiv x.ofLp) 3 ^ 2 +
      (spacecraftStateEquiv x.ofLp) 4 ^ 2 + (spacecraftStateEquiv x.ofLp) 5 ^ 2 = _
    simp only [spacecraftStateEquiv_apply_zero, spacecraftStateEquiv_apply_one,
      spacecraftStateEquiv_apply_two, spacecraftStateEquiv_apply_three,
      spacecraftStateEquiv_apply_four, spacecraftStateEquiv_apply_five]
    simp only [add_assoc]
    rfl

@[simp, grind =]
theorem spacecraftStateLpEquiv_toLp (x : SpacecraftState) :
    spacecraftStateLpEquiv (WithLp.toLp 2 x) = spacecraftStateEquiv x := rfl

/-- Squared Euclidean norm of the concatenated six-vector equals the sum of squared position and
velocity Euclidean norms. -/
theorem norm_sq_spacecraftStateEquiv (x : SpacecraftState) :
    ‖spacecraftStateEquiv x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  rw [← spacecraftStateLpEquiv_toLp, spacecraftStateLpEquiv.norm_map,
    WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-! ### Inverse-Cube Vector Map and Symmetric Trace-Free Dipole Gradient -/

/-- Inverse-cube vector map $\boldsymbol{r} \mapsto \|\boldsymbol{r}\|_2^{-3} \boldsymbol{r}$ on
three-dimensional Euclidean space, taking value $0$ at the origin. -/
def invCubeVec (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (‖r‖ ^ 3)⁻¹ • r

/-- Explicit formula for `invCubeVec`. -/
theorem invCubeVec_def (r : EuclideanSpace ℝ (Fin 3)) :
    invCubeVec r = (‖r‖ ^ 3)⁻¹ • r := rfl

@[simp, grind =]
theorem invCubeVec_zero : invCubeVec 0 = 0 := by simp [invCubeVec]

@[simp, grind =]
theorem invCubeVec_neg (r : EuclideanSpace ℝ (Fin 3)) :
    invCubeVec (-r) = -invCubeVec r := by simp [invCubeVec]

/-- Away from the origin, the Euclidean norm of `invCubeVec r` equals
$\|\boldsymbol{r}\|_2^{-2}$. -/
theorem norm_invCubeVec {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    ‖invCubeVec r‖ = (‖r‖ ^ 2)⁻¹ := by
  have hnorm : 0 < ‖r‖ := norm_pos_iff.2 hr
  rw [invCubeVec, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp [hnorm.ne']

/-- Positive scalar homogeneity $\mathrm{invCubeVec}(c \boldsymbol{r}) = c^{-2}
\mathrm{invCubeVec}(\boldsymbol{r})$ for $c > 0$. -/
theorem invCubeVec_smul_pos {c : ℝ} (hc : 0 < c) (r : EuclideanSpace ℝ (Fin 3)) :
    invCubeVec (c • r) = (c ^ 2)⁻¹ • invCubeVec r := by
  by_cases hr : r = 0
  · simp [hr]
  · have hnorm : ‖r‖ ≠ 0 := norm_ne_zero_iff.2 hr
    rw [invCubeVec, invCubeVec, norm_smul, Real.norm_of_nonneg hc.le, smul_smul, smul_smul]
    congr 1
    field_simp [hc.ne', hnorm]

/-- Continuous linear dipole-gradient operator
$\boldsymbol{h} \mapsto \|\boldsymbol{r}\|_2^{-3}\boldsymbol{h} -
\frac{3\langle \boldsymbol{r}, \boldsymbol{h}\rangle}{\|\boldsymbol{r}\|_2^5}\boldsymbol{r}$
representing the Fréchet derivative of `invCubeVec` away from the origin. -/
def dipoleGradientCLM (r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (‖r‖ ^ 3)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
    ((3 / ‖r‖ ^ 5) • innerSL ℝ r).smulRight r

/-- Explicit operator formula for `dipoleGradientCLM`. -/
theorem dipoleGradientCLM_def (r : EuclideanSpace ℝ (Fin 3)) :
    dipoleGradientCLM r =
      (‖r‖ ^ 3)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
        ((3 / ‖r‖ ^ 5) • innerSL ℝ r).smulRight r := rfl

@[simp, grind =]
theorem dipoleGradientCLM_apply (r h : EuclideanSpace ℝ (Fin 3)) :
    dipoleGradientCLM r h = (‖r‖ ^ 3)⁻¹ • h - (3 * inner ℝ r h / ‖r‖ ^ 5) • r := by
  simp only [dipoleGradientCLM, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div]

@[simp, grind =]
theorem dipoleGradientCLM_zero : dipoleGradientCLM 0 = 0 := by
  ext h i
  simp

/-- Standard $3 \times 3$ coordinate matrix of `dipoleGradientCLM r` under
`EuclideanSpace.equiv (Fin 3) ℝ`. -/
def dipoleGradientMatrix (r : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix'
    ((EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap ∘ₗ
      (dipoleGradientCLM r).toLinearMap ∘ₗ
        (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearMap)

/-- Explicit definition of `dipoleGradientMatrix`. -/
theorem dipoleGradientMatrix_def (r : EuclideanSpace ℝ (Fin 3)) :
    dipoleGradientMatrix r =
      LinearMap.toMatrix'
        ((EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap ∘ₗ
          (dipoleGradientCLM r).toLinearMap ∘ₗ
            (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearMap) := rfl

/-- Matrix-vector compatibility between `dipoleGradientMatrix` and `dipoleGradientCLM` under
`EuclideanSpace.equiv (Fin 3) ℝ`. -/
theorem equiv_dipoleGradientCLM (r h : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace.equiv (Fin 3) ℝ (dipoleGradientCLM r h) =
      dipoleGradientMatrix r *ᵥ EuclideanSpace.equiv (Fin 3) ℝ h := by
  rw [dipoleGradientMatrix, LinearMap.toMatrix'_mulVec]
  simp

@[simp, grind =]
theorem dipoleGradientMatrix_apply (r : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    dipoleGradientMatrix r i j = (if i = j then (‖r‖ ^ 3)⁻¹ else 0) - 3 * r i * r j / ‖r‖ ^ 5 := by
  rw [dipoleGradientMatrix, LinearMap.toMatrix'_apply]
  change dipoleGradientCLM r ((EuclideanSpace.equiv (Fin 3) ℝ).symm (Pi.single j 1)) i = _
  have hsingle : (EuclideanSpace.equiv (Fin 3) ℝ).symm (Pi.single j 1) =
      EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [PiLp.single_apply]
  rw [hsingle, dipoleGradientCLM_apply]
  have hinner : inner ℝ r (EuclideanSpace.single j (1 : ℝ)) = r j := by
    rw [← EuclideanSpace.basisFun_apply, EuclideanSpace.inner_basisFun_real]
  rw [hinner, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
    smul_eq_mul]
  split_ifs with hij
  · subst hij; ring
  · ring

/-- Fréchet derivative of `invCubeVec` at any nonzero position $\boldsymbol{r} \neq 0$ is
`dipoleGradientCLM r`. -/
theorem hasFDerivAt_invCubeVec {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    HasFDerivAt invCubeVec (dipoleGradientCLM r) r := by
  have hnorm_pos : 0 < ‖r‖ := norm_pos_iff.2 hr
  have hnorm_ne : ‖r‖ ≠ 0 := hnorm_pos.ne'
  have hsq_ne : ‖r‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_ne
  have hcube_ne : ‖r‖ ^ 3 ≠ 0 := pow_ne_zero 3 hnorm_ne
  have h_norm_sq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2)
      (2 • innerSL ℝ r) r :=
    (hasStrictFDerivAt_norm_sq r).hasFDerivAt
  have h_norm := h_norm_sq.sqrt hsq_ne
  have h_sqrt_eq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (‖x‖ ^ 2)) =
      fun x ↦ ‖x‖ := funext fun x ↦ Real.sqrt_sq (norm_nonneg x)
  rw [h_sqrt_eq] at h_norm
  have h_cube := (hasDerivAt_pow 3 ‖r‖).comp_hasFDerivAt r h_norm
  have h_inv_cube := (hasDerivAt_inv hcube_ne).comp_hasFDerivAt r h_cube
  have h_smul := h_inv_cube.smul (hasFDerivAt_id r)
  refine h_smul.congr_fderiv ?_
  ext h i
  rw [Real.sqrt_sq (norm_nonneg r)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, dipoleGradientCLM_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Function.comp_apply, id_eq]
  field_simp [hnorm_ne]
  ring

/-- Self-adjointness (symmetry) of `dipoleGradientCLM r` with respect to the Euclidean inner
product. -/
theorem inner_dipoleGradientCLM_symm (r u w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u (dipoleGradientCLM r w) = inner ℝ (dipoleGradientCLM r u) w := by
  simp only [dipoleGradientCLM_apply, inner_sub_right, inner_sub_left, inner_smul_right,
    inner_smul_left, RCLike.conj_to_real]
  rw [real_inner_comm u r]
  ring

/-- Symmetry of the $3 \times 3$ dipole-gradient matrix for every $\boldsymbol{r}$. -/
theorem isSymm_dipoleGradientMatrix (r : EuclideanSpace ℝ (Fin 3)) :
    (dipoleGradientMatrix r).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [Matrix.transpose_apply, dipoleGradientMatrix_apply, hij, hji, ↓reduceIte]
    ring

/-- Radial eigenvector action of `dipoleGradientCLM r`: along a nonzero position vector
$\boldsymbol{r} \neq 0$, the dipole gradient scales $\boldsymbol{r}$ by
$-2\|\boldsymbol{r}\|_2^{-3}$. -/
theorem dipoleGradientCLM_apply_self {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    dipoleGradientCLM r r = -(2 * (‖r‖ ^ 3)⁻¹) • r := by
  have hnorm : ‖r‖ ≠ 0 := norm_ne_zero_iff.2 hr
  rw [dipoleGradientCLM_apply, real_inner_self_eq_norm_sq, ← sub_smul, neg_smul, ← neg_smul]
  congr 1
  field_simp [hnorm]
  ring

/-- Orthogonal eigenspace action of `dipoleGradientCLM r`: any vector $\boldsymbol{w}$ orthogonal to
$\boldsymbol{r}$ is scaled by $\|\boldsymbol{r}\|_2^{-3}$. -/
theorem dipoleGradientCLM_apply_of_inner_eq_zero {r w : EuclideanSpace ℝ (Fin 3)}
    (horth : inner ℝ r w = 0) :
    dipoleGradientCLM r w = (‖r‖ ^ 3)⁻¹ • w := by
  simp [dipoleGradientCLM_apply, horth]

/-- Unconditional trace-freeness of the $3 \times 3$ dipole-gradient matrix (harmonicity of the
Newtonian $1/\|\boldsymbol{r}\|_2$ potential away from the origin, and zero at the origin). -/
@[simp, grind =]
theorem trace_dipoleGradientMatrix (r : EuclideanSpace ℝ (Fin 3)) :
    Matrix.trace (dipoleGradientMatrix r) = 0 := by
  change (∑ i : Fin 3, dipoleGradientMatrix r i i) = 0
  have hsum : (∑ i : Fin 3, dipoleGradientMatrix r i i) =
      3 * (‖r‖ ^ 3)⁻¹ - 3 * (∑ i : Fin 3, r i ^ 2) / ‖r‖ ^ 5 := by
    simp only [dipoleGradientMatrix_apply, ↓reduceIte, Fin.sum_univ_three]
    ring
  rw [hsum, ← EuclideanSpace.real_norm_sq_eq]
  by_cases hr : r = 0
  · simp [hr]
  · have hnorm : ‖r‖ ≠ 0 := norm_ne_zero_iff.2 hr
    field_simp [hnorm]
    ring

/-! ### N-Body High-Fidelity Ephemeris Model (HFEM) Accelerations and Natural Dynamics -/

/-- Central-body Newtonian point-mass gravitational acceleration
$-\mu \|\boldsymbol{r}\|_2^{-3}\boldsymbol{r}$. -/
def centralGravityAccel (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -μ • invCubeVec r

/-- Explicit formula for `centralGravityAccel`. -/
theorem centralGravityAccel_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    centralGravityAccel μ r = -μ • invCubeVec r := rfl

@[simp, grind =]
theorem centralGravityAccel_zero_right (μ : ℝ) : centralGravityAccel μ 0 = 0 := by
  simp [centralGravityAccel]

/-- Third-body tidal perturbation acceleration
$-\mu_b \left(\frac{\boldsymbol{r} - \boldsymbol{r}_b}{\|\boldsymbol{r} - \boldsymbol{r}_b\|_2^3}
+ \frac{\boldsymbol{r}_b}{\|\boldsymbol{r}_b\|_2^3}\right)$ relative to the central body. -/
def thirdBodyAccel (μBody : ℝ) (rBody r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  -μBody • (invCubeVec (r - rBody) + invCubeVec rBody)

/-- Explicit formula for `thirdBodyAccel`. -/
theorem thirdBodyAccel_def (μBody : ℝ) (rBody r : EuclideanSpace ℝ (Fin 3)) :
    thirdBodyAccel μBody rBody r = -μBody • (invCubeVec (r - rBody) + invCubeVec rBody) := rfl

/-- At the central body's origin $\boldsymbol{r} = 0$, the direct and indirect third-body terms
cancel identically. -/
@[simp, grind =]
theorem thirdBodyAccel_at_origin (μBody : ℝ) (rBody : EuclideanSpace ℝ (Fin 3)) :
    thirdBodyAccel μBody rBody 0 = 0 := by simp [thirdBodyAccel]

/-- Cannonball solar radiation pressure (SRP) acceleration
$P_{\odot} \left(\frac{\mathrm{AU}}{\|\boldsymbol{r} - \boldsymbol{r}_{\odot}\|_2}\right)^2
\frac{C_r A}{m} \frac{\boldsymbol{r} - \boldsymbol{r}_{\odot}}{\|\boldsymbol{r} -
\boldsymbol{r}_{\odot}\|_2}$. -/
def cannonballSRPAccel (pSun au cr areaOverMass : ℝ) (rSun r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (pSun * (au / ‖r - rSun‖) ^ 2 * cr * areaOverMass) • (‖r - rSun‖⁻¹ • (r - rSun))

/-- Explicit formula for `cannonballSRPAccel`. -/
theorem cannonballSRPAccel_def (pSun au cr areaOverMass : ℝ)
    (rSun r : EuclideanSpace ℝ (Fin 3)) :
    cannonballSRPAccel pSun au cr areaOverMass rSun r =
      (pSun * (au / ‖r - rSun‖) ^ 2 * cr * areaOverMass) • (‖r - rSun‖⁻¹ • (r - rSun)) := rfl

/-- Exact inverse-cube dipole representation of the cannonball solar radiation pressure
acceleration, holding unconditionally for all positions $\boldsymbol{r}, \boldsymbol{r}_{\odot}$. -/
theorem cannonballSRPAccel_eq_invCubeVec (pSun au cr areaOverMass : ℝ)
    (rSun r : EuclideanSpace ℝ (Fin 3)) :
    cannonballSRPAccel pSun au cr areaOverMass rSun r =
      (pSun * au ^ 2 * cr * areaOverMass) • invCubeVec (r - rSun) := by
  rw [cannonballSRPAccel, invCubeVec, smul_smul, smul_smul]
  congr 1
  rw [div_pow, div_eq_mul_inv, ← inv_pow, ← inv_pow]
  ring

/-- Physical gravitational, ephemeris, and spacecraft solar-radiation-pressure parameters for the
$N$-body high-fidelity ephemeris model indexed by perturbing bodies `ι`. -/
@[ext]
structure HfemParams (ι : Type*) where
  /-- Gravitational parameter $\mu$ of the central body. -/
  mu : ℝ
  /-- Gravitational parameter $\mu_b$ of each perturbing third body $b \in \iota$. -/
  muBody : ι → ℝ
  /-- Time-dependent position ephemeris $\boldsymbol{r}_b(t)$ of body $b$ relative to the central
  body. -/
  rBody : ι → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- Solar radiation pressure $P_{\odot}$ at one astronomical unit. -/
  pSun : ℝ
  /-- Astronomical unit length $\mathrm{AU}$. -/
  au : ℝ
  /-- Spacecraft radiation pressure reflectivity coefficient $C_r$. -/
  cr : ℝ
  /-- Spacecraft effective SRP cross-sectional area-to-mass ratio $A / m$. -/
  areaOverMass : ℝ
  /-- Time-dependent position ephemeris $\boldsymbol{r}_{\odot}(t)$ of the Sun relative to the
  central body. -/
  rSun : ℝ → EuclideanSpace ℝ (Fin 3)

namespace HfemParams

section NaturalDynamics

variable {ι : Type*} [Fintype ι]

/-- Total translational HFEM acceleration combining central-body gravity, finite third-body
perturbations, and cannonball solar radiation pressure. -/
def hfemAccel (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  centralGravityAccel P.mu r +
    (∑ b, thirdBodyAccel (P.muBody b) (P.rBody b t) r) +
      cannonballSRPAccel P.pSun P.au P.cr P.areaOverMass (P.rSun t) r

/-- Explicit formula for `HfemParams.hfemAccel`. -/
theorem hfemAccel_def (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    P.hfemAccel r t =
      centralGravityAccel P.mu r +
        (∑ b, thirdBodyAccel (P.muBody b) (P.rBody b t) r) +
          cannonballSRPAccel P.pSun P.au P.cr P.areaOverMass (P.rSun t) r := rfl

/-- Natural first-order HFEM state vector field
$\boldsymbol{f}(\boldsymbol{x}, t) = (\boldsymbol{v}, \boldsymbol{a}_{\mathrm{HFEM}}(\boldsymbol{r},
t))$ on `SpacecraftState`. -/
def hfemField (P : HfemParams ι) (x : SpacecraftState) (t : ℝ) : SpacecraftState :=
  (x.2, P.hfemAccel x.1 t)

/-- Explicit formula for `HfemParams.hfemField`. -/
theorem hfemField_def (P : HfemParams ι) (x : SpacecraftState) (t : ℝ) :
    P.hfemField x t = (x.2, P.hfemAccel x.1 t) := rfl

@[simp, grind =]
theorem hfemField_fst (P : HfemParams ι) (x : SpacecraftState) (t : ℝ) :
    (P.hfemField x t).1 = x.2 := rfl

@[simp, grind =]
theorem hfemField_snd (P : HfemParams ι) (x : SpacecraftState) (t : ℝ) :
    (P.hfemField x t).2 = P.hfemAccel x.1 t := rfl

end NaturalDynamics

end HfemParams

export HfemParams (hfemAccel hfemAccel_def hfemField hfemField_def hfemField_fst hfemField_snd)

/-! ### Impulsive Control Embedding and Integral Initial-Value Propagation -/

/-- Continuous linear embedding $\boldsymbol{u} \mapsto (0, \boldsymbol{u})$ imparting an
instantaneous velocity impulse while leaving position unchanged. -/
def impulseEmbed : EuclideanSpace ℝ (Fin 3) →L[ℝ] SpacecraftState :=
  ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))

/-- Explicit definition of `impulseEmbed`. -/
theorem impulseEmbed_def :
    impulseEmbed =
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) := rfl

@[simp, grind =]
theorem impulseEmbed_apply (u : EuclideanSpace ℝ (Fin 3)) :
    impulseEmbed u = (0, u) := rfl

/-- The product norm of the impulsive velocity embedding `impulseEmbed u` equals `‖u‖`. -/
@[grind =]
theorem norm_impulseEmbed (u : EuclideanSpace ℝ (Fin 3)) :
    ‖impulseEmbed u‖ = ‖u‖ := by simp [Prod.norm_def]

/-- The Euclidean six-state norm of `impulseEmbed u` equals `‖u‖`. -/
@[grind =]
theorem norm_spacecraftStateEquiv_impulseEmbed (u : EuclideanSpace ℝ (Fin 3)) :
    ‖spacecraftStateEquiv (impulseEmbed u)‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_spacecraftStateEquiv]
  simp

/-- The $6 \times 3$ block matrix $[\boldsymbol{0}_{3 \times 3}; \boldsymbol{I}_3]$ representing
`impulseEmbed` in standard six-state coordinates. -/
def impulseEmbedMatrix : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.reindex (@finSumFinEquiv 3 3) (Equiv.refl (Fin 3))
    (Matrix.of fun (s : Fin 3 ⊕ Fin 3) (j : Fin 3) ↦
      Sum.elim (fun _ ↦ (0 : ℝ)) (fun i ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) s)

/-- Explicit definition of `impulseEmbedMatrix`. -/
theorem impulseEmbedMatrix_def :
    impulseEmbedMatrix =
      Matrix.reindex (@finSumFinEquiv 3 3) (Equiv.refl (Fin 3))
        (Matrix.of fun (s : Fin 3 ⊕ Fin 3) (j : Fin 3) ↦
          Sum.elim (fun _ ↦ (0 : ℝ)) (fun i ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) s) := rfl

@[simp, grind =]
theorem impulseEmbedMatrix_castAdd (i j : Fin 3) :
    impulseEmbedMatrix (Fin.castAdd 3 i) j = 0 := by
  rw [← finSumFinEquiv_apply_left]
  simp [impulseEmbedMatrix]

@[simp, grind =]
theorem impulseEmbedMatrix_addNat (i j : Fin 3) :
    impulseEmbedMatrix (i.addNat 3) j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  rw [← Fin.natAdd_eq_addNat, ← finSumFinEquiv_apply_right]
  simp [impulseEmbedMatrix]

/-- Lower $3 \times 3$ identity block of `impulseEmbedMatrix` in `Fin.natAdd` form. -/
theorem impulseEmbedMatrix_natAdd (i j : Fin 3) :
    impulseEmbedMatrix (Fin.natAdd 3 i) j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  simp

/-- Coordinate compatibility of `impulseEmbed` and `impulseEmbedMatrix` under
`spacecraftStateEquiv`. -/
theorem equiv_spacecraftStateEquiv_impulseEmbed (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace.equiv (Fin 6) ℝ (spacecraftStateEquiv (impulseEmbed u)) =
      impulseEmbedMatrix *ᵥ EuclideanSpace.equiv (Fin 3) ℝ u := by
  ext k
  rcases (@finSumFinEquiv 3 3).surjective k with ⟨i | i, rfl⟩
  · change spacecraftStateEquiv (impulseEmbed u) (Fin.castAdd 3 i) =
      (impulseEmbedMatrix *ᵥ EuclideanSpace.equiv (Fin 3) ℝ u) (Fin.castAdd 3 i)
    simp [Matrix.mulVec, dotProduct]
  · change spacecraftStateEquiv (impulseEmbed u) (Fin.natAdd 3 i) =
      (impulseEmbedMatrix *ᵥ EuclideanSpace.equiv (Fin 3) ℝ u) (Fin.natAdd 3 i)
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- Explicit action of `spacecraftStateEquiv` on `impulseEmbed u` via `impulseEmbedMatrix`. -/
theorem spacecraftStateEquiv_impulseEmbed (u : EuclideanSpace ℝ (Fin 3)) :
    spacecraftStateEquiv (impulseEmbed u) =
      (EuclideanSpace.equiv (Fin 6) ℝ).symm
        (impulseEmbedMatrix *ᵥ EuclideanSpace.equiv (Fin 3) ℝ u) := by
  rw [← equiv_spacecraftStateEquiv_impulseEmbed, ContinuousLinearEquiv.symm_apply_apply]

/-- Right-hand side of the impulsive state integral equation
$\boldsymbol{x}_0 + [\boldsymbol{0}_{3\times 3}; \boldsymbol{I}_3]\boldsymbol{u} +
\int_{t_0}^t \boldsymbol{f}(\boldsymbol{x}(\tau), \tau)\,\mathrm{d}\tau$. -/
def impulsivePropagate (f : SpacecraftState → ℝ → SpacecraftState) (x₀ : SpacecraftState)
    (u : EuclideanSpace ℝ (Fin 3)) (x : ℝ → SpacecraftState) (t₀ t : ℝ) : SpacecraftState :=
  x₀ + impulseEmbed u + ∫ τ in t₀..t, f (x τ) τ

/-- Explicit formula for `impulsivePropagate`. -/
theorem impulsivePropagate_def (f : SpacecraftState → ℝ → SpacecraftState) (x₀ : SpacecraftState)
    (u : EuclideanSpace ℝ (Fin 3)) (x : ℝ → SpacecraftState) (t₀ t : ℝ) :
    impulsivePropagate f x₀ u x t₀ t = x₀ + impulseEmbed u + ∫ τ in t₀..t, f (x τ) τ := rfl

@[simp, grind =]
theorem impulsivePropagate_self (f : SpacecraftState → ℝ → SpacecraftState) (x₀ : SpacecraftState)
    (u : EuclideanSpace ℝ (Fin 3)) (x : ℝ → SpacecraftState) (t₀ : ℝ) :
    impulsivePropagate f x₀ u x t₀ t₀ = x₀ + impulseEmbed u := by simp [impulsivePropagate]

/-- Fundamental Theorem of Calculus equivalence on a compact horizon $[t_0, t_1]$ between the
integral propagation equation `x t = impulsivePropagate f x₀ u x t₀ t` and the post-impulse initial
value problem on $[t_0, t_1]$. -/
theorem impulsivePropagate_eq_iff_hasDerivWithinAt_Icc
    {f : SpacecraftState → ℝ → SpacecraftState} {x₀ : SpacecraftState}
    {u : EuclideanSpace ℝ (Fin 3)} {x : ℝ → SpacecraftState} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hcont : ContinuousOn (fun τ ↦ f (x τ) τ) (Icc t₀ t₁)) :
    (∀ t ∈ Icc t₀ t₁, x t = impulsivePropagate f x₀ u x t₀ t) ↔
      x t₀ = x₀ + impulseEmbed u ∧
        ∀ τ ∈ Icc t₀ t₁, HasDerivWithinAt x (f (x τ) τ) (Icc t₀ t₁) τ := by
  constructor
  · intro hint
    refine ⟨by simpa using hint t₀ (left_mem_Icc.2 ht), fun τ hτ ↦ ?_⟩
    have hfact : Fact (τ ∈ Icc t₀ t₁) := ⟨hτ⟩
    have hsub : Icc t₀ τ ⊆ Icc t₀ t₁ := Icc_subset_Icc_right hτ.2
    have hf_int : IntervalIntegrable (fun s ↦ f (x s) s) volume t₀ τ :=
      (hcont.mono hsub).intervalIntegrable_of_Icc hτ.1
    have hmeas : StronglyMeasurableAtFilter (fun s ↦ f (x s) s) (𝓝[Icc t₀ t₁] τ) :=
      ⟨Icc t₀ t₁, self_mem_nhdsWithin, hcont.integrableOn_Icc.aestronglyMeasurable⟩
    have hderiv_int : HasDerivWithinAt (fun t ↦ ∫ s in t₀..t, f (x s) s) (f (x τ) τ)
        (Icc t₀ t₁) τ :=
      intervalIntegral.integral_hasDerivWithinAt_right hf_int hmeas (hcont τ hτ)
    have hderiv_prop : HasDerivWithinAt (fun t ↦ impulsivePropagate f x₀ u x t₀ t)
        (f (x τ) τ) (Icc t₀ t₁) τ := by
      simpa [impulsivePropagate] using hderiv_int.const_add (x₀ + impulseEmbed u)
    exact hderiv_prop.congr (fun t ht' ↦ hint t ht') (hint τ hτ)
  · rintro ⟨hx₀, hderiv⟩ t ht_mem
    have hsub : Icc t₀ t ⊆ Icc t₀ t₁ := Icc_subset_Icc_right ht_mem.2
    have hx_cont_all : ContinuousOn x (Icc t₀ t₁) := fun τ hτ ↦ (hderiv τ hτ).continuousWithinAt
    have hx_cont : ContinuousOn x (Icc t₀ t) := hx_cont_all.mono hsub
    have hx_right : ∀ τ ∈ Ioo t₀ t, HasDerivWithinAt x (f (x τ) τ) (Ioi τ) τ := by
      intro τ hτ
      have hmem : Icc t₀ t₁ ∈ 𝓝 τ := Icc_mem_nhds hτ.1 (hτ.2.trans_le ht_mem.2)
      exact ((hderiv τ (hsub (mem_Icc_of_Ioo hτ))).hasDerivAt hmem).hasDerivWithinAt
    have hf_int : IntervalIntegrable (fun τ ↦ f (x τ) τ) volume t₀ t :=
      (hcont.mono hsub).intervalIntegrable_of_Icc ht_mem.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht_mem.1 hx_cont
      hx_right hf_int
    rw [impulsivePropagate, hftc, hx₀, add_sub_cancel]

/-- Any trajectory satisfying the post-impulse initial condition `x t₀ = x₀ + impulseEmbed u` and
two-sided ODE `HasDerivAt x (f (x τ) τ) τ` on $[t_0, t_1]$ satisfies the integral equation
`x t = impulsivePropagate f x₀ u x t₀ t` for all $t \in [t_0, t_1]$. -/
theorem eq_impulsivePropagate_of_hasDerivAt_Icc
    {f : SpacecraftState → ℝ → SpacecraftState} {x₀ : SpacecraftState}
    {u : EuclideanSpace ℝ (Fin 3)} {x : ℝ → SpacecraftState} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hcont : ContinuousOn (fun τ ↦ f (x τ) τ) (Icc t₀ t₁))
    (hx₀ : x t₀ = x₀ + impulseEmbed u)
    (hderiv : ∀ τ ∈ Icc t₀ t₁, HasDerivAt x (f (x τ) τ) τ) :
    ∀ t ∈ Icc t₀ t₁, x t = impulsivePropagate f x₀ u x t₀ t :=
  (impulsivePropagate_eq_iff_hasDerivWithinAt_Icc ht hcont).2
    ⟨hx₀, fun τ hτ ↦ (hderiv τ hτ).hasDerivWithinAt⟩

/-- Any trajectory satisfying the integral equation `x t = impulsivePropagate f x₀ u x t₀ t` on
$[t_0, t_1]$ has two-sided derivative `f (x τ) τ` at every interior instant
$\tau \in (t_0, t_1)$. -/
theorem hasDerivAt_Ioo_of_eq_impulsivePropagate
    {f : SpacecraftState → ℝ → SpacecraftState} {x₀ : SpacecraftState}
    {u : EuclideanSpace ℝ (Fin 3)} {x : ℝ → SpacecraftState} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hcont : ContinuousOn (fun τ ↦ f (x τ) τ) (Icc t₀ t₁))
    (hint : ∀ t ∈ Icc t₀ t₁, x t = impulsivePropagate f x₀ u x t₀ t) :
    ∀ τ ∈ Ioo t₀ t₁, HasDerivAt x (f (x τ) τ) τ := by
  have hwithin := ((impulsivePropagate_eq_iff_hasDerivWithinAt_Icc ht hcont).1 hint).2
  exact fun τ hτ ↦ (hwithin τ (mem_Icc_of_Ioo hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)

/-- Global Fundamental Theorem of Calculus equivalence between post-impulse ODE trajectories on
`ℝ` and the integral equation `x t = impulsivePropagate f x₀ u x t₀ t`. -/
theorem impulsivePropagate_eq_iff_hasDerivAt
    {f : SpacecraftState → ℝ → SpacecraftState} {x₀ : SpacecraftState}
    {u : EuclideanSpace ℝ (Fin 3)} {x : ℝ → SpacecraftState} {t₀ : ℝ}
    (hcont : Continuous fun τ ↦ f (x τ) τ) :
    (∀ t, x t = impulsivePropagate f x₀ u x t₀ t) ↔
      x t₀ = x₀ + impulseEmbed u ∧ ∀ τ, HasDerivAt x (f (x τ) τ) τ := by
  constructor
  · intro hint
    refine ⟨by simpa using hint t₀, fun τ ↦ ?_⟩
    have hderiv_int : HasDerivAt (fun t ↦ ∫ s in t₀..t, f (x s) s) (f (x τ) τ) τ :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable t₀ τ)
        hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
    have hderiv_prop : HasDerivAt (fun t ↦ impulsivePropagate f x₀ u x t₀ t) (f (x τ) τ) τ := by
      simpa [impulsivePropagate] using hderiv_int.const_add (x₀ + impulseEmbed u)
    exact hderiv_prop.congr_of_eventuallyEq (Filter.Eventually.of_forall hint)
  · rintro ⟨hx₀, hderiv⟩ t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hderiv τ) (hcont.intervalIntegrable t₀ t)
    rw [impulsivePropagate, hftc, hx₀, add_sub_cancel]

/-! ### HFEM Collision-Free Locus, Gravity-Gradient Operator, and Block Jacobian -/

namespace HfemParams

/-- Predicate asserting that spacecraft position $\boldsymbol{r}$ avoids collisions with the
central body at the origin, every perturbing third body $\boldsymbol{r}_b(t)$, and the Sun
$\boldsymbol{r}_{\odot}(t)$ at epoch $t$. -/
def IsCollisionFreeAt {ι : Type*} (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Prop :=
  r ≠ 0 ∧ (∀ b, r ≠ P.rBody b t) ∧ r ≠ P.rSun t

/-- Explicit definition of `HfemParams.IsCollisionFreeAt`. -/
theorem isCollisionFreeAt_def {ι : Type*} (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) :
    P.IsCollisionFreeAt r t = (r ≠ 0 ∧ (∀ b, r ≠ P.rBody b t) ∧ r ≠ P.rSun t) := rfl

@[simp, grind =]
theorem isCollisionFreeAt_iff {ι : Type*} (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) :
    P.IsCollisionFreeAt r t ↔ r ≠ 0 ∧ (∀ b, r ≠ P.rBody b t) ∧ r ≠ P.rSun t := Iff.rfl

section Jacobian

variable {ι : Type*} [Fintype ι]

/-- Continuous linear HFEM gravity-gradient and SRP partial-derivative operator $\boldsymbol{G}$ at
position $\boldsymbol{r}$ and epoch $t$. -/
def hfemGravityGradientCLM (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  -P.mu • dipoleGradientCLM r +
    (∑ b, -P.muBody b • dipoleGradientCLM (r - P.rBody b t)) +
      (P.pSun * P.au ^ 2 * P.cr * P.areaOverMass) • dipoleGradientCLM (r - P.rSun t)

/-- Explicit formula for `HfemParams.hfemGravityGradientCLM`. -/
theorem hfemGravityGradientCLM_def (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    P.hfemGravityGradientCLM r t =
      -P.mu • dipoleGradientCLM r +
        (∑ b, -P.muBody b • dipoleGradientCLM (r - P.rBody b t)) +
          (P.pSun * P.au ^ 2 * P.cr * P.areaOverMass) • dipoleGradientCLM (r - P.rSun t) := rfl

/-- Standard $3 \times 3$ matrix representation $\boldsymbol{G}$ of `hfemGravityGradientCLM` under
`EuclideanSpace.equiv (Fin 3) ℝ`. -/
def hfemGravityGradientMatrix (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix'
    ((EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap ∘ₗ
      (P.hfemGravityGradientCLM r t).toLinearMap ∘ₗ
        (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearMap)

/-- Explicit formula expanding `hfemGravityGradientMatrix` as a linear combination of
`dipoleGradientMatrix` blocks. -/
theorem hfemGravityGradientMatrix_eq_sum (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) :
    P.hfemGravityGradientMatrix r t =
      -P.mu • dipoleGradientMatrix r +
        (∑ b, -P.muBody b • dipoleGradientMatrix (r - P.rBody b t)) +
          (P.pSun * P.au ^ 2 * P.cr * P.areaOverMass) • dipoleGradientMatrix (r - P.rSun t) := by
  ext i j
  simp only [hfemGravityGradientMatrix, hfemGravityGradientCLM, dipoleGradientMatrix,
    LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearMap.coe_coe, add_apply, smul_apply,
    FunLike.coe_sum, Finset.sum_apply, map_add, map_smul, map_sum,
    Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply]

/-- Coordinate multiplication compatibility between `hfemGravityGradientMatrix` and
`hfemGravityGradientCLM`. -/
theorem equiv_hfemGravityGradientCLM (P : HfemParams ι) (r dr : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) :
    EuclideanSpace.equiv (Fin 3) ℝ (P.hfemGravityGradientCLM r t dr) =
      P.hfemGravityGradientMatrix r t *ᵥ EuclideanSpace.equiv (Fin 3) ℝ dr := by
  rw [hfemGravityGradientMatrix, LinearMap.toMatrix'_mulVec]
  simp

/-- Symmetry of the $3 \times 3$ HFEM gravity-gradient and SRP partial matrix $\boldsymbol{G}$. -/
theorem isSymm_hfemGravityGradientMatrix (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) :
    (P.hfemGravityGradientMatrix r t).IsSymm := by
  rw [hfemGravityGradientMatrix_eq_sum]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul]
  rw [(isSymm_dipoleGradientMatrix r).apply i j,
    (isSymm_dipoleGradientMatrix (r - P.rSun t)).apply i j]
  congr 2
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [(isSymm_dipoleGradientMatrix (r - P.rBody b t)).apply i j]

/-- Unconditional trace-freeness of the $3 \times 3$ HFEM gravity-gradient matrix
$\boldsymbol{G}$. -/
@[simp, grind =]
theorem trace_hfemGravityGradientMatrix (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) :
    Matrix.trace (P.hfemGravityGradientMatrix r t) = 0 := by
  rw [hfemGravityGradientMatrix_eq_sum]
  simp [Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_sum]

/-- Continuous linear state Jacobian operator
$(\delta\boldsymbol{r}, \delta\boldsymbol{v}) \mapsto (\delta\boldsymbol{v},
\boldsymbol{G}(\boldsymbol{r}, t)\,\delta\boldsymbol{r})$ of `hfemField` on `SpacecraftState`. -/
def hfemJacobianCLM (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    SpacecraftState →L[ℝ] SpacecraftState :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).prod
    ((P.hfemGravityGradientCLM r t).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))))

/-- Explicit definition of `HfemParams.hfemJacobianCLM`. -/
theorem hfemJacobianCLM_def (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    P.hfemJacobianCLM r t =
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).prod
        ((P.hfemGravityGradientCLM r t).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))) := rfl

@[simp, grind =]
theorem hfemJacobianCLM_apply (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (dx : SpacecraftState) :
    P.hfemJacobianCLM r t dx = (dx.2, P.hfemGravityGradientCLM r t dx.1) := rfl

/-- Block $6 \times 6$ Jacobian matrix
$\begin{bmatrix} \boldsymbol{0}_{3\times 3} & \boldsymbol{I}_3 \\
\boldsymbol{G} & \boldsymbol{0}_{3\times 3} \end{bmatrix}$ of the HFEM state dynamics. -/
def hfemJacobianMatrix (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.reindex (@finSumFinEquiv 3 3) (@finSumFinEquiv 3 3)
    (Matrix.fromBlocks 0 1 (P.hfemGravityGradientMatrix r t) 0)

/-- Explicit definition of `HfemParams.hfemJacobianMatrix`. -/
theorem hfemJacobianMatrix_def (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    P.hfemJacobianMatrix r t =
      Matrix.reindex (@finSumFinEquiv 3 3) (@finSumFinEquiv 3 3)
        (Matrix.fromBlocks 0 1 (P.hfemGravityGradientMatrix r t) 0) := rfl

@[simp, grind =]
theorem hfemJacobianMatrix_castAdd_castAdd (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (i j : Fin 3) :
    P.hfemJacobianMatrix r t (Fin.castAdd 3 i) (Fin.castAdd 3 j) = 0 := by
  rw [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_left]
  simp [hfemJacobianMatrix]

@[simp, grind =]
theorem hfemJacobianMatrix_castAdd_addNat (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (i j : Fin 3) :
    P.hfemJacobianMatrix r t (Fin.castAdd 3 i) (j.addNat 3) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  rw [← Fin.natAdd_eq_addNat, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]
  simp [hfemJacobianMatrix]

/-- Upper-right $3 \times 3$ identity block of `hfemJacobianMatrix` in `Fin.natAdd` form. -/
theorem hfemJacobianMatrix_castAdd_natAdd (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (i j : Fin 3) :
    P.hfemJacobianMatrix r t (Fin.castAdd 3 i) (Fin.natAdd 3 j) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  simp

@[simp, grind =]
theorem hfemJacobianMatrix_addNat_castAdd (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (i j : Fin 3) :
    P.hfemJacobianMatrix r t (i.addNat 3) (Fin.castAdd 3 j) =
      P.hfemGravityGradientMatrix r t i j := by
  rw [← Fin.natAdd_eq_addNat, ← finSumFinEquiv_apply_right, ← finSumFinEquiv_apply_left]
  simp [hfemJacobianMatrix]

/-- Lower-left $3 \times 3$ gravity-gradient block of `hfemJacobianMatrix` in `Fin.natAdd` form. -/
theorem hfemJacobianMatrix_natAdd_castAdd (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (i j : Fin 3) :
    P.hfemJacobianMatrix r t (Fin.natAdd 3 i) (Fin.castAdd 3 j) =
      P.hfemGravityGradientMatrix r t i j := by
  simp

@[simp, grind =]
theorem hfemJacobianMatrix_addNat_addNat (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (i j : Fin 3) :
    P.hfemJacobianMatrix r t (i.addNat 3) (j.addNat 3) = 0 := by
  rw [← Fin.natAdd_eq_addNat, ← Fin.natAdd_eq_addNat, ← finSumFinEquiv_apply_right,
    ← finSumFinEquiv_apply_right]
  simp [hfemJacobianMatrix]

/-- Lower-right $3 \times 3$ zero block of `hfemJacobianMatrix` in `Fin.natAdd` form. -/
theorem hfemJacobianMatrix_natAdd_natAdd (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (i j : Fin 3) :
    P.hfemJacobianMatrix r t (Fin.natAdd 3 i) (Fin.natAdd 3 j) = 0 := by
  simp

/-- Block-matrix coordinate compatibility between `hfemJacobianCLM` and `hfemJacobianMatrix` under
`spacecraftStateEquiv`. -/
theorem equiv_spacecraftStateEquiv_hfemJacobianCLM (P : HfemParams ι)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (dx : SpacecraftState) :
    EuclideanSpace.equiv (Fin 6) ℝ (spacecraftStateEquiv (P.hfemJacobianCLM r t dx)) =
      P.hfemJacobianMatrix r t *ᵥ EuclideanSpace.equiv (Fin 6) ℝ (spacecraftStateEquiv dx) := by
  ext k
  rcases (@finSumFinEquiv 3 3).surjective k with ⟨i | i, rfl⟩
  · change spacecraftStateEquiv (P.hfemJacobianCLM r t dx) (Fin.castAdd 3 i) =
      (P.hfemJacobianMatrix r t *ᵥ
        EuclideanSpace.equiv (Fin 6) ℝ (spacecraftStateEquiv dx)) (Fin.castAdd 3 i)
    rw [spacecraftStateEquiv_apply_castAdd, hfemJacobianCLM_apply, Matrix.mulVec, dotProduct,
      ← (@finSumFinEquiv 3 3).sum_comp, Fintype.sum_sum_type]
    simp_rw [@finSumFinEquiv_apply_left 3 3, @finSumFinEquiv_apply_right 3 3]
    simp [Matrix.one_apply]
  · change spacecraftStateEquiv (P.hfemJacobianCLM r t dx) (Fin.natAdd 3 i) =
      (P.hfemJacobianMatrix r t *ᵥ
        EuclideanSpace.equiv (Fin 6) ℝ (spacecraftStateEquiv dx)) (Fin.natAdd 3 i)
    have hG := congr_fun (P.equiv_hfemGravityGradientCLM r dx.1 t) i
    rw [spacecraftStateEquiv_apply_natAdd, hfemJacobianCLM_apply]
    change EuclideanSpace.equiv (Fin 3) ℝ (P.hfemGravityGradientCLM r t dx.1) i = _
    rw [hG, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
      ← (@finSumFinEquiv 3 3).sum_comp, Fintype.sum_sum_type]
    simp_rw [@finSumFinEquiv_apply_left 3 3, @finSumFinEquiv_apply_right 3 3]
    simp

/-- Liouville phase-space incompressibility: the $6 \times 6$ HFEM Jacobian matrix has identically
zero trace. -/
@[simp, grind =]
theorem trace_hfemJacobianMatrix (P : HfemParams ι) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Matrix.trace (P.hfemJacobianMatrix r t) = 0 := by
  rw [hfemJacobianMatrix, Matrix.trace, ← (@finSumFinEquiv 3 3).sum_comp]
  simp [Fintype.sum_sum_type]

/-- At any collision-free position $\boldsymbol{r}$, the spatial Fréchet derivative of `hfemAccel`
is `hfemGravityGradientCLM`. -/
theorem hasFDerivAt_hfemAccel {P : HfemParams ι} {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hfree : P.IsCollisionFreeAt r t) :
    HasFDerivAt (fun y ↦ P.hfemAccel y t) (P.hfemGravityGradientCLM r t) r := by
  rcases hfree with ⟨hr0, hrB, hrS⟩
  have hcentral : HasFDerivAt (centralGravityAccel P.mu) (-P.mu • dipoleGradientCLM r) r :=
    (hasFDerivAt_invCubeVec hr0).const_smul (-P.mu)
  have hthird : ∀ b ∈ Finset.univ, HasFDerivAt (thirdBodyAccel (P.muBody b) (P.rBody b t))
      (-P.muBody b • dipoleGradientCLM (r - P.rBody b t)) r := by
    intro b _
    have hsub : HasFDerivAt (fun y ↦ y - P.rBody b t)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) r :=
      (hasFDerivAt_id r).sub_const (P.rBody b t)
    have hg : HasFDerivAt invCubeVec (dipoleGradientCLM (r - P.rBody b t)) (r - P.rBody b t) :=
      hasFDerivAt_invCubeVec (sub_ne_zero.2 (hrB b))
    have hinv : HasFDerivAt (fun y ↦ invCubeVec (y - P.rBody b t))
        (dipoleGradientCLM (r - P.rBody b t)) r :=
      (HasFDerivAt.comp (f := fun y ↦ y - P.rBody b t) r hg hsub).congr_fderiv
        (ContinuousLinearMap.comp_id _)
    exact (hinv.add_const (invCubeVec (P.rBody b t))).const_smul (-P.muBody b)
  have hsum : HasFDerivAt (fun y ↦ ∑ b, thirdBodyAccel (P.muBody b) (P.rBody b t) y)
      (∑ b, -P.muBody b • dipoleGradientCLM (r - P.rBody b t)) r :=
    HasFDerivAt.fun_sum hthird
  have hsrp : HasFDerivAt (cannonballSRPAccel P.pSun P.au P.cr P.areaOverMass (P.rSun t))
      ((P.pSun * P.au ^ 2 * P.cr * P.areaOverMass) • dipoleGradientCLM (r - P.rSun t)) r := by
    have hsub : HasFDerivAt (fun y ↦ y - P.rSun t)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) r :=
      (hasFDerivAt_id r).sub_const (P.rSun t)
    have hg : HasFDerivAt invCubeVec (dipoleGradientCLM (r - P.rSun t)) (r - P.rSun t) :=
      hasFDerivAt_invCubeVec (sub_ne_zero.2 hrS)
    have hinv : HasFDerivAt (fun y ↦ invCubeVec (y - P.rSun t))
        (dipoleGradientCLM (r - P.rSun t)) r :=
      (HasFDerivAt.comp (f := fun y ↦ y - P.rSun t) r hg hsub).congr_fderiv
        (ContinuousLinearMap.comp_id _)
    have hfun : cannonballSRPAccel P.pSun P.au P.cr P.areaOverMass (P.rSun t) =
        fun y ↦ (P.pSun * P.au ^ 2 * P.cr * P.areaOverMass) • invCubeVec (y - P.rSun t) :=
      funext fun y ↦ cannonballSRPAccel_eq_invCubeVec _ _ _ _ _ y
    rw [hfun]
    exact hinv.const_smul (P.pSun * P.au ^ 2 * P.cr * P.areaOverMass)
  exact (hcentral.add hsum).add hsrp

/-- At any state $\boldsymbol{x}$ whose position component $\boldsymbol{x}_1$ is collision-free at
epoch $t$, the state Fréchet derivative of `hfemField` is `hfemJacobianCLM`. -/
theorem hasFDerivAt_hfemField {P : HfemParams ι} {x : SpacecraftState} {t : ℝ}
    (hfree : P.IsCollisionFreeAt x.1 t) :
    HasFDerivAt (fun y ↦ P.hfemField y t) (P.hfemJacobianCLM x.1 t) x :=
  (hasFDerivAt_snd (𝕜 := ℝ)).prodMk ((P.hasFDerivAt_hfemAccel hfree).comp x hasFDerivAt_fst)

end Jacobian

end HfemParams

export HfemParams (IsCollisionFreeAt isCollisionFreeAt_def isCollisionFreeAt_iff
  hfemGravityGradientCLM hfemGravityGradientCLM_def hfemGravityGradientMatrix
  hfemGravityGradientMatrix_eq_sum equiv_hfemGravityGradientCLM isSymm_hfemGravityGradientMatrix
  trace_hfemGravityGradientMatrix hfemJacobianCLM hfemJacobianCLM_def hfemJacobianCLM_apply
  hfemJacobianMatrix hfemJacobianMatrix_def hfemJacobianMatrix_castAdd_castAdd
  hfemJacobianMatrix_castAdd_addNat hfemJacobianMatrix_castAdd_natAdd
  hfemJacobianMatrix_addNat_castAdd hfemJacobianMatrix_natAdd_castAdd
  hfemJacobianMatrix_addNat_addNat hfemJacobianMatrix_natAdd_natAdd
  equiv_spacecraftStateEquiv_hfemJacobianCLM trace_hfemJacobianMatrix
  hasFDerivAt_hfemAccel hasFDerivAt_hfemField)

/-! ### Canonical Length, Velocity, and Time Nondimensionalization -/

/-- Canonical velocity unit $\mathrm{VU} = \sqrt{\mu / \mathrm{DU}}$ associated with central-body
gravitational parameter $\mu$ and user-chosen distance unit $\mathrm{DU}$. -/
def canonicalVelUnit (μ du : ℝ) : ℝ :=
  Real.sqrt (μ / du)

/-- Explicit formula for `canonicalVelUnit`. -/
theorem canonicalVelUnit_def (μ du : ℝ) :
    canonicalVelUnit μ du = Real.sqrt (μ / du) := rfl

/-- Canonical time unit $\mathrm{TU} = \mathrm{DU} / \mathrm{VU}$ associated with central-body
gravitational parameter $\mu$ and distance unit $\mathrm{DU}$. -/
def canonicalTimeUnit (μ du : ℝ) : ℝ :=
  du / canonicalVelUnit μ du

/-- Explicit formula for `canonicalTimeUnit`. -/
theorem canonicalTimeUnit_def (μ du : ℝ) :
    canonicalTimeUnit μ du = du / canonicalVelUnit μ du := rfl

/-- Strict positivity of `canonicalVelUnit` for $\mu > 0$ and $\mathrm{DU} > 0$. -/
theorem canonicalVelUnit_pos {μ du : ℝ} (hμ : 0 < μ) (hdu : 0 < du) :
    0 < canonicalVelUnit μ du :=
  Real.sqrt_pos.2 (div_pos hμ hdu)

/-- Strict positivity of `canonicalTimeUnit` for $\mu > 0$ and $\mathrm{DU} > 0$. -/
theorem canonicalTimeUnit_pos {μ du : ℝ} (hμ : 0 < μ) (hdu : 0 < du) :
    0 < canonicalTimeUnit μ du :=
  div_pos hdu (canonicalVelUnit_pos hμ hdu)

/-- Fundamental Kepler scaling identity $\mathrm{VU}^2 \cdot \mathrm{DU} = \mu$ for $\mu > 0$ and
$\mathrm{DU} > 0$. -/
theorem canonicalVelUnit_sq_mul {μ du : ℝ} (hμ : 0 < μ) (hdu : 0 < du) :
    canonicalVelUnit μ du ^ 2 * du = μ := by
  rw [canonicalVelUnit, Real.sq_sqrt (div_nonneg hμ.le hdu.le), div_mul_cancel₀ _ hdu.ne']

/-- Acceleration conversion ratio $\mathrm{TU} / \mathrm{VU} = \mathrm{DU}^2 / \mu$ for $\mu > 0$
and $\mathrm{DU} > 0$. -/
theorem canonicalTimeUnit_div_canonicalVelUnit {μ du : ℝ} (hμ : 0 < μ) (hdu : 0 < du) :
    canonicalTimeUnit μ du / canonicalVelUnit μ du = du ^ 2 / μ := by
  have hsq : canonicalVelUnit μ du ^ 2 = μ / du :=
    Real.sq_sqrt (div_nonneg hμ.le hdu.le)
  rw [canonicalTimeUnit, div_div, ← sq, hsq]
  field_simp [hμ.ne', hdu.ne']

/-- Exact trajectory rescaling theorem: under $\boldsymbol{r}_{\mathrm{canon}}(\tau) =
\mathrm{DU}^{-1}\boldsymbol{r}(\mathrm{TU}\cdot \tau)$ and $\boldsymbol{v}_{\mathrm{canon}}(\tau) =
\mathrm{VU}^{-1}\boldsymbol{v}(\mathrm{TU}\cdot \tau)$, central-body gravitational acceleration
with parameter $\mu > 0$ rescales to central-body acceleration with unit parameter $1$, while any
additive perturbation acceleration $\boldsymbol{a}_{\mathrm{pert}}$ rescales by
$\mathrm{DU}^2 / \mu$. -/
theorem hasDerivAt_canonicalRescale {μ du τ : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {aPert : EuclideanSpace ℝ (Fin 3)}
    (hμ : 0 < μ) (hdu : 0 < du)
    (hr : HasDerivAt r (v (canonicalTimeUnit μ du * τ)) (canonicalTimeUnit μ du * τ))
    (hv : HasDerivAt v (centralGravityAccel μ (r (canonicalTimeUnit μ du * τ)) + aPert)
      (canonicalTimeUnit μ du * τ)) :
    HasDerivAt (fun s ↦ du⁻¹ • r (canonicalTimeUnit μ du * s))
        ((canonicalVelUnit μ du)⁻¹ • v (canonicalTimeUnit μ du * τ)) τ ∧
      HasDerivAt (fun s ↦ (canonicalVelUnit μ du)⁻¹ • v (canonicalTimeUnit μ du * s))
        (centralGravityAccel 1 (du⁻¹ • r (canonicalTimeUnit μ du * τ)) +
          (du ^ 2 / μ) • aPert) τ := by
  have hvu : canonicalVelUnit μ du ≠ 0 := (canonicalVelUnit_pos hμ hdu).ne'
  have ht_inner : HasDerivAt (fun s ↦ canonicalTimeUnit μ du * s) (canonicalTimeUnit μ du) τ := by
    have ht_raw : HasDerivAt (fun s ↦ canonicalTimeUnit μ du * s)
        (canonicalTimeUnit μ du * 1) τ :=
      (ContinuousLinearMap.lsmul ℝ ℝ (canonicalTimeUnit μ du) : ℝ →L[ℝ] ℝ).hasFDerivAt
        |>.comp_hasDerivAt τ (hasDerivAt_id τ)
    rwa [mul_one] at ht_raw
  constructor
  · have hr_comp : HasDerivAt (fun s ↦ du⁻¹ • r (canonicalTimeUnit μ du * s))
        (du⁻¹ • (canonicalTimeUnit μ du • v (canonicalTimeUnit μ du * τ))) τ :=
      (ContinuousLinearMap.lsmul ℝ ℝ du⁻¹ :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt
        |>.comp_hasDerivAt τ (hr.scomp τ ht_inner)
    have hcoeff : du⁻¹ • (canonicalTimeUnit μ du • v (canonicalTimeUnit μ du * τ)) =
        (canonicalVelUnit μ du)⁻¹ • v (canonicalTimeUnit μ du * τ) := by
      rw [smul_smul, canonicalTimeUnit]
      congr 1
      field_simp [hdu.ne', hvu]
    rwa [hcoeff] at hr_comp
  · have hv_comp : HasDerivAt (fun s ↦ (canonicalVelUnit μ du)⁻¹ • v (canonicalTimeUnit μ du * s))
        ((canonicalVelUnit μ du)⁻¹ •
          (canonicalTimeUnit μ du •
            (centralGravityAccel μ (r (canonicalTimeUnit μ du * τ)) + aPert))) τ :=
      (ContinuousLinearMap.lsmul ℝ ℝ (canonicalVelUnit μ du)⁻¹ :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt
        |>.comp_hasDerivAt τ (hv.scomp τ ht_inner)
    have hcoeff : (canonicalVelUnit μ du)⁻¹ •
        (canonicalTimeUnit μ du •
          (centralGravityAccel μ (r (canonicalTimeUnit μ du * τ)) + aPert)) =
        centralGravityAccel 1 (du⁻¹ • r (canonicalTimeUnit μ du * τ)) +
          (du ^ 2 / μ) • aPert := by
      rw [smul_smul, inv_mul_eq_div, canonicalTimeUnit_div_canonicalVelUnit hμ hdu, smul_add,
        centralGravityAccel, centralGravityAccel, invCubeVec_smul_pos (inv_pos.2 hdu),
        smul_smul, smul_smul]
      congr 2
      field_simp [hμ.ne', hdu.ne']
    rwa [hcoeff] at hv_comp

/-- Pure central-body specialization of `hasDerivAt_canonicalRescale`: unperturbed Kepler motion
with gravitational parameter $\mu > 0$ rescales into canonical Kepler motion with unit parameter
$\mu_{\mathrm{canon}} = 1$. -/
theorem hasDerivAt_canonicalRescale_central {μ du τ : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hμ : 0 < μ) (hdu : 0 < du)
    (hr : HasDerivAt r (v (canonicalTimeUnit μ du * τ)) (canonicalTimeUnit μ du * τ))
    (hv : HasDerivAt v (centralGravityAccel μ (r (canonicalTimeUnit μ du * τ)))
      (canonicalTimeUnit μ du * τ)) :
    HasDerivAt (fun s ↦ du⁻¹ • r (canonicalTimeUnit μ du * s))
        ((canonicalVelUnit μ du)⁻¹ • v (canonicalTimeUnit μ du * τ)) τ ∧
      HasDerivAt (fun s ↦ (canonicalVelUnit μ du)⁻¹ • v (canonicalTimeUnit μ du * s))
        (centralGravityAccel 1 (du⁻¹ • r (canonicalTimeUnit μ du * τ))) τ := by
  have h := hasDerivAt_canonicalRescale hμ hdu hr (aPert := 0) (by rwa [add_zero])
  simpa using h

/-! ### Multi-Vehicle Augmented State, Control, and Block-Diagonal Linearization -/

/-- Concatenated translational states $\boldsymbol{X} = (\boldsymbol{x}_0, \ldots,
\boldsymbol{x}_{M-1})$ of $M$ spacecraft. -/
abbrev MultiVehicleState (M : ℕ) : Type :=
  Fin M → SpacecraftState

/-- Concatenated impulsive velocity controls $\boldsymbol{U} = (\boldsymbol{u}_0, \ldots,
\boldsymbol{u}_{M-1})$ of $M$ spacecraft. -/
abbrev MultiVehicleControl (M : ℕ) : Type :=
  Fin M → EuclideanSpace ℝ (Fin 3)

/-- Continuous linear equivalence identifying `MultiVehicleState M` with the Euclidean coordinate
space `EuclideanSpace ℝ (Fin M × Fin 6)` indexed by vehicle $i \in \mathrm{Fin}\,M$ and single-state
component $a \in \mathrm{Fin}\,6$. -/
def multiVehicleStateEquiv (M : ℕ) :
    MultiVehicleState M ≃L[ℝ] EuclideanSpace ℝ (Fin M × Fin 6) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun X ↦ WithLp.toLp 2 fun p ↦ spacecraftStateEquiv (X p.1) p.2
      invFun := fun Y i ↦ spacecraftStateEquiv.symm (WithLp.toLp 2 fun a ↦ Y (i, a))
      map_add' := fun _ _ ↦ by ext ⟨i, a⟩; simp
      map_smul' := fun _ _ ↦ by ext ⟨i, a⟩; simp
      left_inv := fun X ↦ by
        ext i : 1
        apply spacecraftStateEquiv.injective
        ext a
        simp
      right_inv := fun _ ↦ by ext ⟨i, a⟩; simp }

@[simp, grind =]
theorem multiVehicleStateEquiv_apply (M : ℕ) (X : MultiVehicleState M) (i : Fin M) (a : Fin 6) :
    multiVehicleStateEquiv M X (i, a) = spacecraftStateEquiv (X i) a := rfl

@[simp, grind =]
theorem multiVehicleStateEquiv_symm_apply (M : ℕ)
    (Y : EuclideanSpace ℝ (Fin M × Fin 6)) (i : Fin M) :
    (multiVehicleStateEquiv M).symm Y i =
      spacecraftStateEquiv.symm (WithLp.toLp 2 fun a ↦ Y (i, a)) := rfl

/-- Continuous linear equivalence identifying `MultiVehicleControl M` with the Euclidean coordinate
space `EuclideanSpace ℝ (Fin M × Fin 3)`. -/
def multiVehicleControlEquiv (M : ℕ) :
    MultiVehicleControl M ≃L[ℝ] EuclideanSpace ℝ (Fin M × Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun U ↦ WithLp.toLp 2 fun p ↦ U p.1 p.2
      invFun := fun V i ↦ WithLp.toLp 2 fun a ↦ V (i, a)
      map_add' := fun _ _ ↦ by ext ⟨i, a⟩; simp
      map_smul' := fun _ _ ↦ by ext ⟨i, a⟩; simp
      left_inv := fun _ ↦ by ext i a; simp
      right_inv := fun _ ↦ by ext ⟨i, a⟩; simp }

@[simp, grind =]
theorem multiVehicleControlEquiv_apply (M : ℕ) (U : MultiVehicleControl M)
    (i : Fin M) (a : Fin 3) :
    multiVehicleControlEquiv M U (i, a) = U i a := rfl

/-- Multi-vehicle impulsive velocity embedding $\boldsymbol{E} : \boldsymbol{U} \mapsto
(\mathrm{impulseEmbed}(\boldsymbol{u}_0), \ldots, \mathrm{impulseEmbed}(\boldsymbol{u}_{M-1}))$. -/
def multiImpulseEmbed (M : ℕ) : MultiVehicleControl M →L[ℝ] MultiVehicleState M :=
  ContinuousLinearMap.pi fun i ↦ impulseEmbed.comp (ContinuousLinearMap.proj i)

/-- Explicit definition of `multiImpulseEmbed`. -/
theorem multiImpulseEmbed_def (M : ℕ) :
    multiImpulseEmbed M =
      ContinuousLinearMap.pi fun i ↦ impulseEmbed.comp (ContinuousLinearMap.proj i) := rfl

@[simp, grind =]
theorem multiImpulseEmbed_apply {M : ℕ} (U : MultiVehicleControl M) (i : Fin M) :
    multiImpulseEmbed M U i = impulseEmbed (U i) := rfl

/-- Block-diagonal $(6M) \times (3M)$ impulse embedding matrix $\boldsymbol{E} =
\mathrm{block\text{-}diag}([\boldsymbol{0}_{3\times 3}; \boldsymbol{I}_3], \ldots,
[\boldsymbol{0}_{3\times 3}; \boldsymbol{I}_3])$ on `Fin M × Fin 6` by `Fin M × Fin 3`. -/
def multiImpulseEmbedMatrix (M : ℕ) : Matrix (Fin M × Fin 6) (Fin M × Fin 3) ℝ :=
  Matrix.reindex (Equiv.prodComm (Fin 6) (Fin M)) (Equiv.prodComm (Fin 3) (Fin M))
    (Matrix.blockDiagonal fun _ : Fin M ↦ impulseEmbedMatrix)

@[simp, grind =]
theorem multiImpulseEmbedMatrix_apply_eq {M : ℕ} (i : Fin M) (a : Fin 6) (b : Fin 3) :
    multiImpulseEmbedMatrix M (i, a) (i, b) = impulseEmbedMatrix a b := by
  simp [multiImpulseEmbedMatrix]

@[simp, grind =]
theorem multiImpulseEmbedMatrix_apply_ne {M : ℕ} {i j : Fin M} (hij : i ≠ j)
    (a : Fin 6) (b : Fin 3) :
    multiImpulseEmbedMatrix M (i, a) (j, b) = 0 := by
  simp [multiImpulseEmbedMatrix, Matrix.blockDiagonal_apply_ne _ _ _ hij]

/-- Coordinate matrix-vector compatibility between `multiImpulseEmbed` and
`multiImpulseEmbedMatrix`. -/
theorem equiv_multiVehicleStateEquiv_multiImpulseEmbed {M : ℕ} (U : MultiVehicleControl M) :
    EuclideanSpace.equiv (Fin M × Fin 6) ℝ
        (multiVehicleStateEquiv M (multiImpulseEmbed M U)) =
      multiImpulseEmbedMatrix M *ᵥ
        EuclideanSpace.equiv (Fin M × Fin 3) ℝ (multiVehicleControlEquiv M U) := by
  ext ⟨i, a⟩
  have hsingle := congr_fun (equiv_spacecraftStateEquiv_impulseEmbed (U i)) a
  change spacecraftStateEquiv (impulseEmbed (U i)) a = _
  change spacecraftStateEquiv (impulseEmbed (U i)) a = _ at hsingle
  rw [hsingle]
  symm
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [Matrix.mulVec, dotProduct]
  · intro j _ hji
    simp [multiImpulseEmbedMatrix_apply_ne hji.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

section MultiHfem

variable {ι : Type*} [Fintype ι] {M : ℕ}

/-- Decoupled $M$-vehicle natural HFEM state vector field
$\boldsymbol{F}(\boldsymbol{X}, t)_i = \boldsymbol{f}_i(\boldsymbol{x}_i, t)$. -/
def multiHfemField (P : Fin M → HfemParams ι) (X : MultiVehicleState M) (t : ℝ) :
    MultiVehicleState M :=
  fun i ↦ (P i).hfemField (X i) t

/-- Explicit formula for `multiHfemField`. -/
theorem multiHfemField_def (P : Fin M → HfemParams ι) (X : MultiVehicleState M) (t : ℝ) :
    multiHfemField P X t = fun i ↦ (P i).hfemField (X i) t := rfl

@[simp, grind =]
theorem multiHfemField_apply (P : Fin M → HfemParams ι) (X : MultiVehicleState M) (t : ℝ)
    (i : Fin M) :
    multiHfemField P X t i = (P i).hfemField (X i) t := rfl

/-- Block-diagonal continuous linear Jacobian operator $\frac{\partial \boldsymbol{F}}{\partial
\boldsymbol{X}}$ of `multiHfemField` acting componentwise on each vehicle's state variation. -/
def multiHfemJacobianCLM (P : Fin M → HfemParams ι) (X : MultiVehicleState M) (t : ℝ) :
    MultiVehicleState M →L[ℝ] MultiVehicleState M :=
  ContinuousLinearMap.pi fun i ↦
    ((P i).hfemJacobianCLM (X i).1 t).comp (ContinuousLinearMap.proj i)

/-- Explicit definition of `multiHfemJacobianCLM`. -/
theorem multiHfemJacobianCLM_def (P : Fin M → HfemParams ι) (X : MultiVehicleState M) (t : ℝ) :
    multiHfemJacobianCLM P X t =
      ContinuousLinearMap.pi fun i ↦
        ((P i).hfemJacobianCLM (X i).1 t).comp (ContinuousLinearMap.proj i) := rfl

@[simp, grind =]
theorem multiHfemJacobianCLM_apply (P : Fin M → HfemParams ι) (X : MultiVehicleState M) (t : ℝ)
    (dX : MultiVehicleState M) (i : Fin M) :
    multiHfemJacobianCLM P X t dX i = (P i).hfemJacobianCLM (X i).1 t (dX i) := rfl

/-- When every vehicle $i \in \mathrm{Fin}\,M$ is at a collision-free position at epoch $t$, the
Fréchet derivative of `multiHfemField` at `X` is the block-diagonal operator
`multiHfemJacobianCLM`. -/
theorem hasFDerivAt_multiHfemField {P : Fin M → HfemParams ι} {X : MultiVehicleState M} {t : ℝ}
    (hfree : ∀ i, (P i).IsCollisionFreeAt (X i).1 t) :
    HasFDerivAt (fun Y ↦ multiHfemField P Y t) (multiHfemJacobianCLM P X t) X := by
  rw [multiHfemJacobianCLM_def]
  refine hasFDerivAt_pi.2 fun i ↦ ?_
  have hf_i : HasFDerivAt (fun y ↦ (P i).hfemField y t)
      ((P i).hfemJacobianCLM (X i).1 t) (X i) :=
    (P i).hasFDerivAt_hfemField (hfree i)
  have hproj_i : HasFDerivAt (fun Y : MultiVehicleState M ↦ Y i)
      (ContinuousLinearMap.proj i) X :=
    hasFDerivAt_apply (𝕜 := ℝ) i X
  exact HasFDerivAt.comp (f := fun Y : MultiVehicleState M ↦ Y i) X hf_i hproj_i

/-- Block-diagonal $(6M) \times (6M)$ Jacobian matrix
$\mathrm{block\text{-}diag}\left(\frac{\partial \boldsymbol{f}_0}{\partial \boldsymbol{x}_0},
\ldots, \frac{\partial \boldsymbol{f}_{M-1}}{\partial \boldsymbol{x}_{M-1}}\right)$ indexed by
`Fin M × Fin 6`. -/
def multiHfemJacobianMatrix (P : Fin M → HfemParams ι) (X : MultiVehicleState M) (t : ℝ) :
    Matrix (Fin M × Fin 6) (Fin M × Fin 6) ℝ :=
  Matrix.reindex (Equiv.prodComm (Fin 6) (Fin M)) (Equiv.prodComm (Fin 6) (Fin M))
    (Matrix.blockDiagonal fun i ↦ (P i).hfemJacobianMatrix (X i).1 t)

/-- Explicit definition of `multiHfemJacobianMatrix`. -/
theorem multiHfemJacobianMatrix_def (P : Fin M → HfemParams ι) (X : MultiVehicleState M) (t : ℝ) :
    multiHfemJacobianMatrix P X t =
      Matrix.reindex (Equiv.prodComm (Fin 6) (Fin M)) (Equiv.prodComm (Fin 6) (Fin M))
        (Matrix.blockDiagonal fun i ↦ (P i).hfemJacobianMatrix (X i).1 t) := rfl

@[simp, grind =]
theorem multiHfemJacobianMatrix_apply_eq (P : Fin M → HfemParams ι) (X : MultiVehicleState M)
    (t : ℝ) (i : Fin M) (a b : Fin 6) :
    multiHfemJacobianMatrix P X t (i, a) (i, b) = (P i).hfemJacobianMatrix (X i).1 t a b := by
  simp [multiHfemJacobianMatrix]

@[simp, grind =]
theorem multiHfemJacobianMatrix_apply_ne (P : Fin M → HfemParams ι) (X : MultiVehicleState M)
    (t : ℝ) {i j : Fin M} (hij : i ≠ j) (a b : Fin 6) :
    multiHfemJacobianMatrix P X t (i, a) (j, b) = 0 := by
  simp [multiHfemJacobianMatrix, Matrix.blockDiagonal_apply_ne _ _ _ hij]

/-- Block-diagonal matrix-vector compatibility between `multiHfemJacobianCLM` and
`multiHfemJacobianMatrix` on `Fin M × Fin 6` coordinates. -/
theorem equiv_multiVehicleStateEquiv_multiHfemJacobianCLM (P : Fin M → HfemParams ι)
    (X dX : MultiVehicleState M) (t : ℝ) :
    EuclideanSpace.equiv (Fin M × Fin 6) ℝ
        (multiVehicleStateEquiv M (multiHfemJacobianCLM P X t dX)) =
      multiHfemJacobianMatrix P X t *ᵥ
        EuclideanSpace.equiv (Fin M × Fin 6) ℝ (multiVehicleStateEquiv M dX) := by
  ext ⟨i, a⟩
  have hsingle := congr_fun ((P i).equiv_spacecraftStateEquiv_hfemJacobianCLM (X i).1 t (dX i)) a
  change spacecraftStateEquiv ((P i).hfemJacobianCLM (X i).1 t (dX i)) a = _
  change spacecraftStateEquiv ((P i).hfemJacobianCLM (X i).1 t (dX i)) a = _ at hsingle
  rw [hsingle]
  symm
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [Matrix.mulVec, dotProduct]
  · intro j _ hji
    simp [multiHfemJacobianMatrix_apply_ne _ _ _ hji.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Zero trace of the full $(6M) \times (6M)$ multi-vehicle HFEM Jacobian matrix. -/
@[simp, grind =]
theorem trace_multiHfemJacobianMatrix (P : Fin M → HfemParams ι) (X : MultiVehicleState M)
    (t : ℝ) :
    Matrix.trace (multiHfemJacobianMatrix P X t) = 0 := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simpa [Matrix.trace] using (P i).trace_hfemJacobianMatrix (X i).1 t

end MultiHfem

/-! ### Concrete Non-Degenerate Earth–Moon–Sun Ephemeris and Two-Spacecraft Instantiation -/

/-- Concrete Moon-centered Earth–Moon–Sun high-fidelity ephemeris parameters (in km and s units)
with central Moon $\mu = 4902.8$, third bodies Earth ($b = 0$) and Sun ($b = 1$) on non-collinear
time-varying ephemerides, $\mathrm{AU} = 149.6 \times 10^6\text{ km}$, and positive cannonball SRP
coefficients. -/
def earthMoonSunParams : HfemParams (Fin 2) where
  mu := 49028 / 10
  muBody := ![3986004 / 10, 132712440018]
  rBody b t := Fin.cases !₂[384400, 0, 1000 * t] (fun _ ↦ !₂[0, 149600000, 30 * t]) b
  pSun := 456 / 100000000000
  au := 149600000
  cr := 6 / 5
  areaOverMass := 1 / 100000000
  rSun t := !₂[0, 149600000, 30 * t]

/-- Strict positivity of the physical gravitational, astronomical-unit, and solar-radiation-pressure
constants in `earthMoonSunParams`. -/
theorem earthMoonSunParams_constants_pos :
    0 < earthMoonSunParams.mu ∧
      0 < earthMoonSunParams.pSun ∧
      0 < earthMoonSunParams.au ∧
      0 < earthMoonSunParams.cr ∧
      0 < earthMoonSunParams.areaOverMass := by
  simp only [earthMoonSunParams]
  norm_num

/-- Non-collinearity (linear independence) of the Earth and Sun third-body position vectors
relative to the Moon at initial epoch $t = 0$ in `earthMoonSunParams`. -/
theorem linearIndependent_earthMoonSunParams_rBody_zero :
    LinearIndependent ℝ (fun b : Fin 2 ↦ earthMoonSunParams.rBody b 0) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg b
  have hg0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
  have hg1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
  simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
    earthMoonSunParams, Fin.cases_zero, smul_eq_mul] at hg0 hg1
  change g 0 * 384400 + g 1 * 0 = 0 at hg0
  change g 0 * 0 + g 1 * 149600000 = 0 at hg1
  fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

/-- Concrete two-spacecraft initial state pair `lunarFormationInitialState` in Southern NRHO
apolune geometry ($z = -67500\text{ km}$ and $z = -67515\text{ km}$, separated by
$15\text{ km}$). -/
def lunarFormationInitialState : MultiVehicleState 2 :=
  ![(!₂[0, 0, -67500], !₂[-6 / 100, -4 / 100, 0]),
    (!₂[0, 0, -67515], !₂[-6 / 100, -4 / 100, 0])]

/-- The two spacecraft in `lunarFormationInitialState` occupy distinct positions. -/
theorem lunarFormationInitialState_pos_ne :
    (lunarFormationInitialState 0).1 ≠ (lunarFormationInitialState 1).1 := by
  intro h
  have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  change (-67500 : ℝ) = -67515 at h2
  norm_num at h2

private theorem ne_of_coord_two_ne {u v : EuclideanSpace ℝ (Fin 3)} (h : u 2 ≠ v 2) : u ≠ v :=
  fun huv ↦ h (congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) huv)

/-- Both spacecraft in `lunarFormationInitialState` lie strictly in the collision-free domain of
`earthMoonSunParams` at $t = 0$. -/
theorem isCollisionFreeAt_lunarFormationInitialState (i : Fin 2) :
    earthMoonSunParams.IsCollisionFreeAt (lunarFormationInitialState i).1 0 := by
  rw [isCollisionFreeAt_iff]
  fin_cases i <;> refine ⟨ne_of_coord_two_ne ?_, fun b ↦ ?_, ne_of_coord_two_ne ?_⟩
  · change (-67500 : ℝ) ≠ 0; norm_num
  · fin_cases b <;> refine ne_of_coord_two_ne ?_
    · change (-67500 : ℝ) ≠ 1000 * 0; norm_num
    · change (-67500 : ℝ) ≠ 30 * 0; norm_num
  · change (-67500 : ℝ) ≠ 30 * 0; norm_num
  · change (-67515 : ℝ) ≠ 0; norm_num
  · fin_cases b <;> refine ne_of_coord_two_ne ?_
    · change (-67515 : ℝ) ≠ 1000 * 0; norm_num
    · change (-67515 : ℝ) ≠ 30 * 0; norm_num
  · change (-67515 : ℝ) ≠ 30 * 0; norm_num

/-- Fréchet differentiability of the two-vehicle Earth–Moon–Sun HFEM dynamics at
`lunarFormationInitialState` and $t = 0$. -/
theorem hasFDerivAt_multiHfemField_lunarFormationInitialState :
    HasFDerivAt (fun Y ↦ multiHfemField (fun _ : Fin 2 ↦ earthMoonSunParams) Y 0)
      (multiHfemJacobianCLM (fun _ : Fin 2 ↦ earthMoonSunParams) lunarFormationInitialState 0)
      lunarFormationInitialState :=
  hasFDerivAt_multiHfemField isCollisionFreeAt_lunarFormationInitialState

/-- Non-vanishing of the total Earth–Moon–Sun HFEM acceleration acting on spacecraft `0` of
`lunarFormationInitialState` at $t = 0$. -/
theorem hfemAccel_lunarFormationInitialState_ne_zero :
    earthMoonSunParams.hfemAccel (lunarFormationInitialState 0).1 0 ≠ 0 := by
  intro hzero
  have hz : earthMoonSunParams.hfemAccel (lunarFormationInitialState 0).1 0 2 = 0 := by
    rw [hzero]; rfl
  set r₀ : EuclideanSpace ℝ (Fin 3) := (lunarFormationInitialState 0).1
  set rE : EuclideanSpace ℝ (Fin 3) := earthMoonSunParams.rBody 0 0
  set rS : EuclideanSpace ℝ (Fin 3) := earthMoonSunParams.rBody 1 0
  have hfree := isCollisionFreeAt_lunarFormationInitialState 0
  rw [isCollisionFreeAt_iff] at hfree
  rcases hfree with ⟨hr0, hrB, _⟩
  have hn0 : 0 < ‖r₀‖ := norm_pos_iff.2 hr0
  have hnE : 0 < ‖r₀ - rE‖ := norm_pos_iff.2 (sub_ne_zero.2 (hrB 0))
  have hnS : 0 < ‖r₀ - rS‖ := norm_pos_iff.2 (sub_ne_zero.2 (hrB 1))
  have hrSun : earthMoonSunParams.rSun 0 = rS := rfl
  have hr₀_z : r₀ 2 = -67500 := rfl
  have hrE_z : rE 2 = 0 := by change (1000 : ℝ) * 0 = 0; norm_num
  have hrS_z : rS 2 = 0 := by change (30 : ℝ) * 0 = 0; norm_num
  have hexpand : earthMoonSunParams.hfemAccel r₀ 0 2 =
      49028 / 10 * 67500 * (‖r₀‖ ^ 3)⁻¹ +
        3986004 / 10 * 67500 * (‖r₀ - rE‖ ^ 3)⁻¹ +
          (132712440018 -
            456 / 100000000000 * 149600000 ^ 2 * (6 / 5) * (1 / 100000000)) *
              67500 * (‖r₀ - rS‖ ^ 3)⁻¹ := by
    have hmu : earthMoonSunParams.mu = 49028 / 10 := rfl
    have hmu0 : earthMoonSunParams.muBody 0 = 3986004 / 10 := rfl
    have hmu1 : earthMoonSunParams.muBody 1 = 132712440018 := rfl
    have hsrp_c : earthMoonSunParams.pSun * earthMoonSunParams.au ^ 2 *
        earthMoonSunParams.cr * earthMoonSunParams.areaOverMass =
        456 / 100000000000 * 149600000 ^ 2 * (6 / 5) * (1 / 100000000) := rfl
    have hrB0 : earthMoonSunParams.rBody 0 0 = rE := rfl
    have hrB1 : earthMoonSunParams.rBody 1 0 = rS := rfl
    rw [hfemAccel_def, hrSun, cannonballSRPAccel_eq_invCubeVec, Fin.sum_univ_two,
      hmu, hmu0, hmu1, hsrp_c, hrB0, hrB1]
    simp only [centralGravityAccel, thirdBodyAccel, invCubeVec, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, hr₀_z, hrE_z, hrS_z]
    ring
  have hcoeff : (0 : ℝ) <
      132712440018 - 456 / 100000000000 * 149600000 ^ 2 * (6 / 5) * (1 / 100000000) := by
    norm_num
  have hpos : 0 < earthMoonSunParams.hfemAccel r₀ 0 2 := by
    rw [hexpand]
    positivity
  linarith

end Dynamics

end Papers.arxiv_2509_14730

end

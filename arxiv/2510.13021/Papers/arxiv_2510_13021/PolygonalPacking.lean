module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Marazzato, Shankar Venkataramani,
   "Computation of stresses in jammed packings modeled with Tresca friction", arXiv:2510.13021,
   https://arxiv.org/abs/2510.13021. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.Convex.FanDissection
public import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Sets.Opens

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Continuum Tresca Friction Kinematics and Conforming Polygonal Packing Meshes

This module formalizes in Lean with standard axioms the continuum Tresca contact kinematics,
convex polygonal outward normal geometry, conforming polygonal packing meshes, central-normal
torque cancellation versus frictional moment imbalance, Maxwell hyperstaticity counting and states
of self-stress, and explicit multi-cell geometric realizations on the open unit square
$\Omega = (0, 1)^2$ for `arXiv:2510.13021`.

## Main declarations

* `Papers.arxiv_2510_13021.quarterTurn`, `Papers.arxiv_2510_13021.normalComp`,
  `Papers.arxiv_2510_13021.tangentialVec`, `Papers.arxiv_2510_13021.stressTraction`,
  `Papers.arxiv_2510_13021.normalStressComp`, `Papers.arxiv_2510_13021.tangentialStressVec`:
  planar quarter-turn rotation $R(\pi/2)$ and orthogonal normal/tangential decomposition of
  boundary displacements and Cauchy stress tractions.
* `Papers.arxiv_2510_13021.IsKinematicContact`,
  `Papers.arxiv_2510_13021.isKinematicContact_stick_witness`,
  `Papers.arxiv_2510_13021.isKinematicContact_detached_witness`,
  `Papers.arxiv_2510_13021.not_isKinematicContact_penetration_witness`,
  `Papers.arxiv_2510_13021.SatisfiesTrescaCriterion`,
  `Papers.arxiv_2510_13021.satisfiesTrescaCriterion_iff_subdiff`,
  `Papers.arxiv_2510_13021.satisfiesTrescaCriterion_iff_variational`,
  `Papers.arxiv_2510_13021.trescaDissipation`: unilateral complementarity conditions, Tresca
  friction law with convex subdifferential and variational-inequality equivalences, and boundary
  Hausdorff dissipation functional.
* `Papers.arxiv_2510_13021.polygonOutwardNormal`,
  `Papers.arxiv_2510_13021.PolygonalPackingMesh`,
  `Papers.arxiv_2510_13021.PolygonalPackingMesh.CellDisp`,
  `Papers.arxiv_2510_13021.PolygonalPackingMesh.bdryReconstruct`,
  `Papers.arxiv_2510_13021.PolygonalPackingMesh.edgeJump`: outward unit normals on strictly
  positively convex polygons with closed-loop divergence identity, conforming polygonal packing
  meshes, piecewise-constant cell displacements, boundary facet traces, and internal jumps.
* `Papers.arxiv_2510_13021.planarTorque`, `Papers.arxiv_2510_13021.packingDoF`,
  `Papers.arxiv_2510_13021.packingDoF_def`, `Papers.arxiv_2510_13021.packingConstraints`,
  `Papers.arxiv_2510_13021.packingConstraints_def`,
  `Papers.arxiv_2510_13021.hyperstaticityIndex`,
  `Papers.arxiv_2510_13021.hyperstaticityIndex_def`,
  `Papers.arxiv_2510_13021.hyperstaticity_frictionlessVoronoi`,
  `Papers.arxiv_2510_13021.hyperstaticity_frictionalFull`,
  `Papers.arxiv_2510_13021.hyperstaticity_frictionalSimplified`,
  `Papers.arxiv_2510_13021.internalEquilibriumMap`: planar torque balance for central-normal
  contacts versus tangential friction, degree-of-freedom counting, discrete internal force
  equilibrium operator, and dimension bounds on states of self-stress.
* `Papers.arxiv_2510_13021.rectPolygon`, `Papers.arxiv_2510_13021.unitSquareDomain`,
  `Papers.arxiv_2510_13021.twoCellSquareMesh`, `Papers.arxiv_2510_13021.fourCellSquareMesh`,
  `Papers.arxiv_2510_13021.hyperstaticityIndex_fourCellSquareMesh_pos`,
  `Papers.arxiv_2510_13021.two_le_finrank_ker_internalEquilibriumMap_fourCellSquareMesh`:
  concrete $2$-cell and $4$-cell conforming polygonal packing meshes on $\Omega = (0, 1)^2$
  witnessing positive hyperstaticity and a nontrivial subspace of states of self-stress.

## Source correspondence

* Section 1.1: `quarterTurn`, `normalComp`, `tangentialVec`, `stressTraction`,
  `IsKinematicContact`, `SatisfiesTrescaCriterion`, `satisfiesTrescaCriterion_iff_subdiff`,
  `satisfiesTrescaCriterion_iff_variational`, `trescaDissipation`.
* Section 2.1 and Remark 1: `polygonOutwardNormal`,
  `PolygonalPackingMesh`, `planarTorque`, `sum_planarTorque_normal_eq_zero`,
  `sum_planarTorque_tangential_unitSquare_ne_zero`.
* Section 2.2 and Table 1: `packingDoF`,
  `packingConstraints`, `hyperstaticityIndex`, `internalEquilibriumMap`,
  `finrank_range_internalEquilibriumMap_le`, `finrank_ker_internalEquilibriumMap_pos`.
* Section 2.3: `PolygonalPackingMesh.CellDisp`,
  `PolygonalPackingMesh.bdryReconstruct`, `PolygonalPackingMesh.edgeJump`, `twoCellSquareMesh`,
  `fourCellSquareMesh`.

## Formalization Notes

None.
-/

@[expose] public section

open EuclideanGeometry MeasureTheory Module Set TopologicalSpace
open scoped EuclideanGeometry InnerProductSpace

namespace Papers.arxiv_2510_13021

/-! ### Planar Quarter-Turn Rotation and Continuum Tresca Contact Law -/

noncomputable section

/-- Counterclockwise quarter-turn isometry $R(\pi/2)$ on `EuclideanSpace ℝ (Fin 2)` induced by
`EuclideanGeometry.stdPlaneOrientation`. -/
def quarterTurn : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  stdPlaneOrientation.rightAngleRotation

/-- Definitional unfolding of `quarterTurn`. -/
theorem quarterTurn_def : quarterTurn = stdPlaneOrientation.rightAngleRotation := rfl

/-- First coordinate of `quarterTurn v`: $(R(\pi/2)v)_0 = -v_1$. -/
@[simp, grind =] theorem quarterTurn_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    quarterTurn v 0 = -v 1 := by
  have h := stdPlaneOrientation.inner_rightAngleRotation_left v !₂[1, 0]
  rw [stdPlaneOrientation_areaForm_apply] at h
  change ⟪quarterTurn v, !₂[1, 0]⟫_ℝ = v 0 * (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 1 -
    v 1 * (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 0 at h
  simp [PiLp.inner_apply, Fin.sum_univ_two] at h; linarith

/-- Second coordinate of `quarterTurn v`: $(R(\pi/2)v)_1 = v_0$. -/
@[simp, grind =] theorem quarterTurn_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    quarterTurn v 1 = v 0 := by
  have h := stdPlaneOrientation.inner_rightAngleRotation_left v !₂[0, 1]
  rw [stdPlaneOrientation_areaForm_apply] at h
  change ⟪quarterTurn v, !₂[0, 1]⟫_ℝ = v 0 * (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 1 -
    v 1 * (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 0 at h
  simp [PiLp.inner_apply, Fin.sum_univ_two] at h; linarith

/-- Explicit two-vector representation `quarterTurn v = !₂[-v 1, v 0]`. -/
theorem quarterTurn_eq (v : EuclideanSpace ℝ (Fin 2)) : quarterTurn v = !₂[-v 1, v 0] := by
  ext i; fin_cases i <;> simp

/-- Every planar vector is orthogonal to its quarter-turn image: $\langle R(\pi/2)v, v\rangle = 0$.
-/
@[simp, grind =] theorem inner_quarterTurn_self (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪quarterTurn v, v⟫_ℝ = 0 := stdPlaneOrientation.inner_rightAngleRotation_self v

/-- Symmetric orthogonality identity $\langle v, R(\pi/2)v\rangle = 0$. -/
@[simp, grind =] theorem inner_self_quarterTurn (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, quarterTurn v⟫_ℝ = 0 := by rw [real_inner_comm, inner_quarterTurn_self]

/-- Applying `quarterTurn` twice negates any planar vector: $R(\pi/2)^2 v = -v$. -/
@[simp, grind =] theorem quarterTurn_quarterTurn (v : EuclideanSpace ℝ (Fin 2)) :
    quarterTurn (quarterTurn v) = -v :=
  stdPlaneOrientation.rightAngleRotation_rightAngleRotation v

/-- `quarterTurn` preserves the Euclidean norm: $\|R(\pi/2)v\| = \|v\|$. -/
theorem norm_quarterTurn (v : EuclideanSpace ℝ (Fin 2)) : ‖quarterTurn v‖ = ‖v‖ :=
  quarterTurn.norm_map v

/-- The standard planar area form satisfies $\omega(u, v) = \langle R(\pi/2)u, v\rangle$. -/
theorem areaForm_eq_inner_quarterTurn (u v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm u v = ⟪quarterTurn u, v⟫_ℝ :=
  (stdPlaneOrientation.inner_rightAngleRotation_left u v).symm

/-- Dual area-form identity $\omega(u, v) = -\langle u, R(\pi/2)v\rangle$. -/
theorem areaForm_eq_neg_inner_quarterTurn_right (u v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm u v = -⟪u, quarterTurn v⟫_ℝ := by
  rw [← neg_eq_iff_eq_neg, ← stdPlaneOrientation.inner_rightAngleRotation_right]; rfl

/-- Scalar normal component $u_{\mathbf{n}} = \langle \mathbf{u}, \mathbf{n}\rangle$ of `u`. -/
def normalComp (n u : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪u, n⟫_ℝ

/-- Definitional unfolding of `normalComp`. -/
theorem normalComp_def (n u : EuclideanSpace ℝ (Fin 2)) : normalComp n u = ⟪u, n⟫_ℝ := rfl

/-- Tangential projection $\mathbf{u}_{\mathbf{t}} = \mathbf{u} - u_{\mathbf{n}}\mathbf{n}$. -/
def tangentialVec (n u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  u - normalComp n u • n

/-- Definitional unfolding of `tangentialVec`. -/
theorem tangentialVec_def (n u : EuclideanSpace ℝ (Fin 2)) :
    tangentialVec n u = u - normalComp n u • n := rfl

/-- Normal-tangential vector decomposition $\mathbf{u} = u_{\mathbf{n}}\mathbf{n} +
\mathbf{u}_{\mathbf{t}}$. -/
theorem eq_normalComp_add_tangentialVec (n u : EuclideanSpace ℝ (Fin 2)) :
    u = normalComp n u • n + tangentialVec n u := by rw [tangentialVec_def, add_sub_cancel]

/-- For a unit normal `n`, `tangentialVec n u` is orthogonal to `n`. -/
theorem inner_tangentialVec_normal {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (u : EuclideanSpace ℝ (Fin 2)) : ⟪tangentialVec n u, n⟫_ℝ = 0 := by
  rw [tangentialVec_def, inner_sub_left, real_inner_smul_left, normalComp_def,
    real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self]

/-- For a unit normal `n` and unit tangent `t = quarterTurn n`, the tangential vector equals
$\langle \mathbf{u}, \mathbf{t}\rangle \mathbf{t}$. -/
theorem tangentialVec_eq_inner_quarterTurn_smul {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (u : EuclideanSpace ℝ (Fin 2)) :
    tangentialVec n u = ⟪u, quarterTurn n⟫_ℝ • quarterTurn n := by
  apply ext_inner_right ℝ; intro y
  have horth := stdPlaneOrientation.inner_mul_inner_add_areaForm_mul_areaForm n u y
  rw [hn, one_pow, one_mul, areaForm_eq_inner_quarterTurn n u, areaForm_eq_inner_quarterTurn n y,
    real_inner_comm u n, real_inner_comm u (quarterTurn n)] at horth
  rw [tangentialVec_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left, normalComp_def]
  linarith

/-- For a unit normal `n`, `‖tangentialVec n u‖ = |⟪u, quarterTurn n⟫_ℝ|`. -/
theorem norm_tangentialVec {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (u : EuclideanSpace ℝ (Fin 2)) : ‖tangentialVec n u‖ = |⟪u, quarterTurn n⟫_ℝ| := by
  rw [tangentialVec_eq_inner_quarterTurn_smul hn u, norm_smul, Real.norm_eq_abs,
    norm_quarterTurn, hn, mul_one]

/-- Cauchy traction vector $\sigma\mathbf{n}$ of a $2 \times 2$ stress matrix `σ` on normal `n`. -/
def stressTraction (σ : Matrix (Fin 2) (Fin 2) ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (σ.mulVec n.ofLp)

/-- Definitional unfolding of `stressTraction`. -/
theorem stressTraction_def (σ : Matrix (Fin 2) (Fin 2) ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    stressTraction σ n = WithLp.toLp 2 (σ.mulVec n.ofLp) := rfl

/-- Normal stress scalar $\sigma_{\mathbf{n}} = \langle \sigma\mathbf{n}, \mathbf{n}\rangle$. -/
def normalStressComp (σ : Matrix (Fin 2) (Fin 2) ℝ) (n : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  normalComp n (stressTraction σ n)

/-- Definitional unfolding of `normalStressComp`. -/
theorem normalStressComp_def (σ : Matrix (Fin 2) (Fin 2) ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    normalStressComp σ n = normalComp n (stressTraction σ n) := rfl

/-- Tangential stress vector $\boldsymbol{\sigma}_{\mathbf{t}} = \sigma\mathbf{n} -
\sigma_{\mathbf{n}}\mathbf{n}$. -/
def tangentialStressVec (σ : Matrix (Fin 2) (Fin 2) ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := tangentialVec n (stressTraction σ n)

/-- Definitional unfolding of `tangentialStressVec`. -/
theorem tangentialStressVec_def (σ : Matrix (Fin 2) (Fin 2) ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    tangentialStressVec σ n = tangentialVec n (stressTraction σ n) := rfl

/-- Normal-tangential traction decomposition $\sigma\mathbf{n} = \sigma_{\mathbf{n}}\mathbf{n} +
\boldsymbol{\sigma}_{\mathbf{t}}$. -/
theorem stressTraction_eq_normal_add_tangential (σ : Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    stressTraction σ n = normalStressComp σ n • n + tangentialStressVec σ n :=
  eq_normalComp_add_tangentialVec n (stressTraction σ n)

/-- A symmetric stress tensor defines a self-adjoint traction operator on $\mathbb{R}^2$. -/
theorem inner_stressTraction_symm {σ : Matrix (Fin 2) (Fin 2) ℝ} (hσ : σ.IsSymm)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪stressTraction σ u, v⟫_ℝ = ⟪u, stressTraction σ v⟫_ℝ := by
  have h10 : σ 1 0 = σ 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hσ 0) 1
  simp only [stressTraction_def, PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, RCLike.conj_to_real, h10]; ring

/-- Unilateral Signorini-type kinematic contact complementarity conditions
$u_{\mathbf{n}} \le 0$, $\sigma_{\mathbf{n}} \le 0$, and $\sigma_{\mathbf{n}} u_{\mathbf{n}} = 0$.
-/
def IsKinematicContact (u_n σ_n : ℝ) : Prop := u_n ≤ 0 ∧ σ_n ≤ 0 ∧ σ_n * u_n = 0

/-- Definitional unfolding of `IsKinematicContact`. -/
theorem isKinematicContact_def (u_n σ_n : ℝ) :
    IsKinematicContact u_n σ_n = (u_n ≤ 0 ∧ σ_n ≤ 0 ∧ σ_n * u_n = 0) := rfl

/-- Equivalence characterization of `IsKinematicContact`. -/
@[simp, grind =] theorem isKinematicContact_iff {u_n σ_n : ℝ} :
    IsKinematicContact u_n σ_n ↔ u_n ≤ 0 ∧ σ_n ≤ 0 ∧ σ_n * u_n = 0 := Iff.rfl

/-- Strict detachment ($u_{\mathbf{n}} < 0$) forces zero normal contact stress. -/
theorem IsKinematicContact.sigma_eq_zero_of_neg {u_n σ_n : ℝ} (h : IsKinematicContact u_n σ_n)
    (hu : u_n < 0) : σ_n = 0 := (mul_eq_zero.mp h.2.2).resolve_right hu.ne

/-- Strictly compressive contact force ($\sigma_{\mathbf{n}} < 0$) forces persistent contact. -/
theorem IsKinematicContact.disp_eq_zero_of_neg {u_n σ_n : ℝ} (h : IsKinematicContact u_n σ_n)
    (hσ : σ_n < 0) : u_n = 0 := (mul_eq_zero.mp h.2.2).resolve_left hσ.ne

/-- Dichotomy of unilateral contact into persistent contact or force-free detachment. -/
theorem IsKinematicContact.stick_or_detached {u_n σ_n : ℝ} (h : IsKinematicContact u_n σ_n) :
    (u_n = 0 ∧ σ_n ≤ 0) ∨ (u_n < 0 ∧ σ_n = 0) :=
  (eq_or_lt_of_le h.1).imp (fun h0 ↦ ⟨h0, h.2.1⟩) (fun hu ↦ ⟨hu, h.sigma_eq_zero_of_neg hu⟩)

/-- Concrete compressive sticking contact witness $(u_{\mathbf{n}}, \sigma_{\mathbf{n}}) = (0, -1)$.
-/
theorem isKinematicContact_stick_witness : IsKinematicContact 0 (-1) := by simp

/-- Concrete detached force-free contact witness $(u_{\mathbf{n}}, \sigma_{\mathbf{n}}) = (-1, 0)$.
-/
theorem isKinematicContact_detached_witness : IsKinematicContact (-1) 0 := by simp

/-- Non-contact witness: interpenetration $u_{\mathbf{n}} = 1 > 0$ violates `IsKinematicContact`.
-/
theorem not_isKinematicContact_penetration_witness : ¬ IsKinematicContact 1 0 := by simp

/-- Tresca friction law with threshold $s_T$: $\|\boldsymbol{\sigma}_{\mathbf{t}}\| \le s_T$ when
$\mathbf{u}_{\mathbf{t}} = 0$, and $\boldsymbol{\sigma}_{\mathbf{t}} =
-(s_T / \|\mathbf{u}_{\mathbf{t}}\|)\mathbf{u}_{\mathbf{t}}$ when $\mathbf{u}_{\mathbf{t}} \neq 0$.
-/
def SatisfiesTrescaCriterion (s_T : ℝ) (u_t σ_t : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (u_t = 0 → ‖σ_t‖ ≤ s_T) ∧ (u_t ≠ 0 → σ_t = -(s_T / ‖u_t‖) • u_t)

/-- Definitional unfolding of `SatisfiesTrescaCriterion`. -/
theorem satisfiesTrescaCriterion_def (s_T : ℝ) (u_t σ_t : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesTrescaCriterion s_T u_t σ_t =
      ((u_t = 0 → ‖σ_t‖ ≤ s_T) ∧ (u_t ≠ 0 → σ_t = -(s_T / ‖u_t‖) • u_t)) := rfl

/-- Equivalence characterization of `SatisfiesTrescaCriterion`. -/
@[grind =] theorem satisfiesTrescaCriterion_iff {s_T : ℝ} {u_t σ_t : EuclideanSpace ℝ (Fin 2)} :
    SatisfiesTrescaCriterion s_T u_t σ_t ↔
      (u_t = 0 → ‖σ_t‖ ≤ s_T) ∧ (u_t ≠ 0 → σ_t = -(s_T / ‖u_t‖) • u_t) := Iff.rfl

/-- For $0 \le s_T$, the Tresca friction criterion is equivalent to the dual-ball and alignment
conditions $\|\boldsymbol{\sigma}_{\mathbf{t}}\| \le s_T$ and
$\langle \boldsymbol{\sigma}_{\mathbf{t}}, \mathbf{u}_{\mathbf{t}}\rangle =
-s_T \|\mathbf{u}_{\mathbf{t}}\|$. -/
theorem satisfiesTrescaCriterion_iff_subdiff {s_T : ℝ} (hs : 0 ≤ s_T)
    (u_t σ_t : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesTrescaCriterion s_T u_t σ_t ↔ ‖σ_t‖ ≤ s_T ∧ ⟪σ_t, u_t⟫_ℝ = -s_T * ‖u_t‖ := by
  refine ⟨fun h ↦ ?_, fun ⟨hnorm, hinner⟩ ↦ ⟨fun _ ↦ hnorm, fun hu ↦ ?_⟩⟩
  · by_cases hu : u_t = 0
    · subst hu; exact ⟨h.1 rfl, by simp⟩
    · have hσ := h.2 hu; have hpos : 0 < ‖u_t‖ := norm_pos_iff.mpr hu
      refine ⟨?_, ?_⟩
      · rw [hσ, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (div_nonneg hs hpos.le), div_mul_cancel₀ _ hpos.ne']
      · rw [hσ, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hpos.ne']
  · have hpos : 0 < ‖u_t‖ := norm_pos_iff.mpr hu
    have hsq : ‖σ_t + (s_T / ‖u_t‖) • u_t‖ ^ 2 = 0 := by
      have hexp := norm_add_sq_real σ_t ((s_T / ‖u_t‖) • u_t)
      rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hs hpos.le), div_mul_cancel₀ _ hpos.ne', hinner] at hexp
      have hring : 2 * (s_T / ‖u_t‖ * (-s_T * ‖u_t‖)) = -(2 * s_T ^ 2) := by field_simp [hpos.ne']
      rw [hring] at hexp
      nlinarith [pow_le_pow_left₀ (norm_nonneg σ_t) hnorm 2, sq_nonneg ‖σ_t + (s_T / ‖u_t‖) • u_t‖]
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Strict-threshold specialization ($0 < s_T$) of `satisfiesTrescaCriterion_iff_subdiff`. -/
theorem satisfiesTrescaCriterion_iff_subdiff_of_pos {s_T : ℝ} (hs : 0 < s_T)
    (u_t σ_t : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesTrescaCriterion s_T u_t σ_t ↔ ‖σ_t‖ ≤ s_T ∧ ⟪σ_t, u_t⟫_ℝ = -s_T * ‖u_t‖ :=
  satisfiesTrescaCriterion_iff_subdiff hs.le u_t σ_t

/-- For $0 \le s_T$, the Tresca friction criterion is equivalent to the convex subdifferential
variational inequality $-\boldsymbol{\sigma}_{\mathbf{t}} \in \partial (s_T \|\cdot\|)
(\mathbf{u}_{\mathbf{t}})$. -/
theorem satisfiesTrescaCriterion_iff_variational {s_T : ℝ} (hs : 0 ≤ s_T)
    (u_t σ_t : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesTrescaCriterion s_T u_t σ_t ↔
      ∀ w_t : EuclideanSpace ℝ (Fin 2), ⟪-σ_t, w_t - u_t⟫_ℝ ≤ s_T * ‖w_t‖ - s_T * ‖u_t‖ := by
  rw [satisfiesTrescaCriterion_iff_subdiff hs]
  refine ⟨fun ⟨hnorm, hinner⟩ w_t ↦ ?_, fun hvi ↦ ?_⟩
  · have hcs : ⟪-σ_t, w_t⟫_ℝ ≤ s_T * ‖w_t‖ :=
      (real_inner_le_norm (-σ_t) w_t).trans
        (by rw [norm_neg]; exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg w_t))
    have hexp : ⟪-σ_t, w_t - u_t⟫_ℝ = ⟪-σ_t, w_t⟫_ℝ + ⟪σ_t, u_t⟫_ℝ := by
      rw [inner_sub_right, inner_neg_left, inner_neg_left, sub_neg_eq_add]
    linarith
  · have h0 := hvi 0
    simp only [zero_sub, inner_neg_left, inner_neg_right, neg_neg, norm_zero, mul_zero] at h0
    have h2 := hvi ((2 : ℝ) • u_t)
    rw [show (2 : ℝ) • u_t - u_t = u_t by rw [two_smul, add_sub_cancel_right],
      inner_neg_left, norm_smul, Real.norm_ofNat] at h2
    have hinner : ⟪σ_t, u_t⟫_ℝ = -s_T * ‖u_t‖ := by linarith
    refine ⟨?_, hinner⟩
    have htest := hvi (-σ_t)
    rw [inner_sub_right, inner_neg_left, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_self_eq_norm_sq, norm_neg, hinner] at htest
    rcases eq_or_lt_of_le (norm_nonneg σ_t) with hn0 | hnpos
    · linarith
    · exact le_of_mul_le_mul_right (by nlinarith : ‖σ_t‖ * ‖σ_t‖ ≤ s_T * ‖σ_t‖) hnpos

/-- Strict-threshold specialization ($0 < s_T$) of `satisfiesTrescaCriterion_iff_variational`. -/
theorem satisfiesTrescaCriterion_iff_variational_of_pos {s_T : ℝ} (hs : 0 < s_T)
    (u_t σ_t : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesTrescaCriterion s_T u_t σ_t ↔
      ∀ w_t : EuclideanSpace ℝ (Fin 2), ⟪-σ_t, w_t - u_t⟫_ℝ ≤ s_T * ‖w_t‖ - s_T * ‖u_t‖ :=
  satisfiesTrescaCriterion_iff_variational hs.le u_t σ_t

/-- Continuum Tresca frictional dissipation $\int_{\Gamma_c} s_T \|\mathbf{u}_{\mathbf{t}}\|\,
d\mathcal{H}^1$ over a contact boundary subset $\Gamma_c \subset \mathbb{R}^2$. -/
def trescaDissipation (Γ_c : Set (EuclideanSpace ℝ (Fin 2))) (s_T : ℝ)
    (n u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ x in Γ_c, s_T * ‖tangentialVec (n x) (u x)‖ ∂μHE[1]

/-- Definitional unfolding of `trescaDissipation`. -/
theorem trescaDissipation_def (Γ_c : Set (EuclideanSpace ℝ (Fin 2))) (s_T : ℝ)
    (n u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    trescaDissipation Γ_c s_T n u =
      ∫ x in Γ_c, s_T * ‖tangentialVec (n x) (u x)‖ ∂μHE[1] := rfl

/-- Continuum Tresca dissipation is nonnegative whenever $0 \le s_T$. -/
theorem trescaDissipation_nonneg (Γ_c : Set (EuclideanSpace ℝ (Fin 2))) {s_T : ℝ} (hs : 0 ≤ s_T)
    (n u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ trescaDissipation Γ_c s_T n u :=
  integral_nonneg fun x ↦ mul_nonneg hs (norm_nonneg (tangentialVec (n x) (u x)))

/-- Zero displacement produces zero continuum Tresca dissipation. -/
@[simp] theorem trescaDissipation_zero_disp (Γ_c : Set (EuclideanSpace ℝ (Fin 2))) (s_T : ℝ)
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    trescaDissipation Γ_c s_T n 0 = 0 := by
  simp [trescaDissipation_def, tangentialVec_def, normalComp_def]

/-! ### Convex Polygonal Outward Unit Normals and Conforming Packing Meshes -/

/-- Outward unit normal vector $\mathbf{n}_i = -|\mathbf{e}_i|^{-1} R(\pi/2)\mathbf{e}_i$ to side
`i` of a positively oriented planar polygon `poly`. -/
def polygonOutwardNormal {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (i : Fin n) :
    EuclideanSpace ℝ (Fin 2) := -(poly.edgeLength i)⁻¹ • quarterTurn (poly.edgeVec i)

/-- Definitional unfolding of `polygonOutwardNormal`. -/
theorem polygonOutwardNormal_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (i : Fin n) :
    polygonOutwardNormal poly i = -(poly.edgeLength i)⁻¹ • quarterTurn (poly.edgeVec i) := rfl

/-- Every side of a strictly positively convex planar polygon has strictly positive length. -/
theorem edgeLength_pos_of_isStrictlyPosConvex {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (i : Fin n) :
    0 < poly.edgeLength i :=
  (poly.hasNondegenerateEdges_iff_edgeLength_pos).mp
    hpoly.isWeaklyPosConvex.hasNondegenerateEdges i

/-- Every outward normal of a strictly positively convex planar polygon has unit Euclidean norm. -/
theorem norm_polygonOutwardNormal {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (i : Fin n) :
    ‖polygonOutwardNormal poly i‖ = 1 := by
  have hlen : 0 < poly.edgeLength i := edgeLength_pos_of_isStrictlyPosConvex hpoly i
  rw [polygonOutwardNormal_def, norm_smul, norm_neg, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hlen), norm_quarterTurn, ← poly.edgeLength_eq_norm_edgeVec,
    inv_mul_cancel₀ hlen.ne']

/-- Every directed edge displacement of a planar polygon is orthogonal to its outward normal. -/
@[simp, grind =] theorem inner_edgeVec_polygonOutwardNormal {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (i : Fin n) :
    ⟪poly.edgeVec i, polygonOutwardNormal poly i⟫_ℝ = 0 := by
  rw [polygonOutwardNormal_def, real_inner_smul_right, inner_self_quarterTurn, mul_zero]

/-- For any strictly positively convex polygon `poly` and `x ∈ interior (poly.hull ℝ)`,
$\langle x - p_i, \mathbf{n}_i\rangle < 0$. -/
theorem inner_sub_polygonOutwardNormal_neg_of_mem_interior {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior (poly.hull ℝ)) (i : Fin n) :
    ⟪x - poly i, polygonOutwardNormal poly i⟫_ℝ < 0 := by
  rw [hpoly.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter] at hx
  have harea : 0 < stdPlaneOrientation.areaForm (poly.edgeVec i) (x - poly i) :=
    Polygon.mem_openEdgeHalfPlane_iff.mp (hx i)
  rw [areaForm_eq_inner_quarterTurn, real_inner_comm] at harea
  have hlen : 0 < poly.edgeLength i := edgeLength_pos_of_isStrictlyPosConvex hpoly i
  rw [polygonOutwardNormal_def, real_inner_smul_right, neg_mul]
  exact neg_lt_zero.mpr (mul_pos (inv_pos.mpr hlen) harea)

/-- Closed half-plane support inequality $\langle x - p_i, \mathbf{n}_i\rangle \le 0$ for every
point `x ∈ poly.hull ℝ` of a strictly positively convex polygon. -/
theorem inner_sub_polygonOutwardNormal_nonpos_of_mem_hull {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ poly.hull ℝ) (i : Fin n) :
    ⟪x - poly i, polygonOutwardNormal poly i⟫_ℝ ≤ 0 := by
  rw [hpoly.hull_eq_iInter_closedEdgeHalfPlane, mem_iInter] at hx
  have harea : 0 ≤ stdPlaneOrientation.areaForm (poly.edgeVec i) (x - poly i) :=
    Polygon.mem_closedEdgeHalfPlane_iff.mp (hx i)
  rw [areaForm_eq_inner_quarterTurn, real_inner_comm] at harea
  have hlen : 0 < poly.edgeLength i := edgeLength_pos_of_isStrictlyPosConvex hpoly i
  rw [polygonOutwardNormal_def, real_inner_smul_right, neg_mul]
  exact neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hlen.le) harea)

/-- Length-weighted outward normal identity $|e_i|\mathbf{n}_i = -R(\pi/2)\mathbf{e}_i$. -/
theorem edgeLength_smul_polygonOutwardNormal {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (i : Fin n) :
    poly.edgeLength i • polygonOutwardNormal poly i = -quarterTurn (poly.edgeVec i) := by
  rw [polygonOutwardNormal_def, smul_smul, mul_neg]
  by_cases h0 : poly.edgeLength i = 0
  · have hv0 : poly.edgeVec i = 0 :=
      norm_eq_zero.mp ((poly.edgeLength_eq_norm_edgeVec i).symm.trans h0)
    simp [h0, hv0]
  · rw [mul_inv_cancel₀ h0, neg_one_smul]

/-- Discrete divergence theorem for constant vector fields on a polygon: the length-weighted sum
of outward unit normals around all sides vanishes identically. -/
theorem sum_edgeLength_smul_polygonOutwardNormal {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    ∑ i : Fin n, poly.edgeLength i • polygonOutwardNormal poly i = 0 := by
  simp_rw [edgeLength_smul_polygonOutwardNormal, Finset.sum_neg_distrib, ← map_sum,
    poly.sum_edgeVec, map_zero, neg_zero]

private lemma isCompact_segment_euclid (a b : EuclideanSpace ℝ (Fin 2)) :
    IsCompact (segment ℝ a b) := by
  rw [← affineSegment_eq_segment, affineSegment]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

private lemma diam_segment_eq_dist (a b : EuclideanSpace ℝ (Fin 2)) :
    Metric.diam (segment ℝ a b) = dist a b := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy ↦ ?_)
    (Metric.dist_le_diam_of_mem (isCompact_segment_euclid a b).isBounded
      (left_mem_segment ℝ a b) (right_mem_segment ℝ a b))
  rw [segment_eq_image] at hx hy
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hx; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hy
  have hdiff : ((1 - s) • a + s • b) - ((1 - t) • a + t • b) = (t - s) • (a - b) := by
    ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
  exact mul_le_of_le_one_left dist_nonneg (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Conforming decomposition $\mathcal{M}$ of a bounded open planar polygonal domain
$\Omega \subset \mathbb{R}^2$ into finitely many strictly positively convex polygonal cells with
oriented interior and boundary edges. -/
structure PolygonalPackingMesh (Cell Edge : Type*) [Fintype Cell] [Fintype Edge] where
  /-- Underlying open planar domain $\Omega \subset \mathbb{R}^2$. -/
  domain : Opens (EuclideanSpace ℝ (Fin 2))
  /-- Boundedness of the domain $\Omega$. -/
  domain_bounded : Bornology.IsBounded (domain : Set (EuclideanSpace ℝ (Fin 2)))
  /-- Number of vertices (and sides) of each polygonal cell. -/
  numVertices : Cell → ℕ
  /-- Positively oriented vertex polygon representing each cell $c \in \mathcal{M}$. -/
  cellPolygon : ∀ c : Cell, Polygon (EuclideanSpace ℝ (Fin 2)) (numVertices c)
  /-- Strict positive convexity of every cell polygon. -/
  cell_strictlyPosConvex : ∀ c : Cell, (cellPolygon c).IsStrictlyPosConvex stdPlaneOrientation
  /-- Distinguished reference center $\mathbf{x}_c$ inside each cell $c$. -/
  cellCenter : Cell → EuclideanSpace ℝ (Fin 2)
  /-- Every cell center lies strictly in the interior of its cell hull. -/
  cellCenter_mem_interior : ∀ c : Cell, cellCenter c ∈ interior ((cellPolygon c).hull ℝ)
  /-- The closure $\overline{\Omega}$ is covered by the union of the closed cell hulls. -/
  closure_domain_eq_iUnion :
    closure (domain : Set (EuclideanSpace ℝ (Fin 2))) = ⋃ c : Cell, (cellPolygon c).hull ℝ
  /-- Distinct cells have pairwise disjoint open interiors. -/
  disjoint_interior_cells : Pairwise fun c₁ c₂ ↦
    Disjoint (interior ((cellPolygon c₁).hull ℝ)) (interior ((cellPolygon c₂).hull ℝ))
  /-- First endpoint of each mesh edge $e \in \mathcal{E}$. -/
  edgeStart : Edge → EuclideanSpace ℝ (Fin 2)
  /-- Second endpoint of each mesh edge $e \in \mathcal{E}$. -/
  edgeEnd : Edge → EuclideanSpace ℝ (Fin 2)
  /-- Every mesh edge is nondegenerate. -/
  edge_ne : ∀ e : Edge, edgeStart e ≠ edgeEnd e
  /-- Subset $\mathcal{E}^i \subset \mathcal{E}$ of internal cell-interface edges. -/
  interiorEdges : Finset Edge
  /-- Injection assigning each side of cell `c` to its global mesh edge in $\mathcal{E}$. -/
  cellEdge : ∀ c : Cell, Fin (numVertices c) → Edge
  /-- Distinct sides of a single cell map to distinct mesh edges. -/
  cellEdge_injective : ∀ c : Cell, Function.Injective (cellEdge c)
  /-- Geometric conformity between local polygon sides and global mesh edge segments. -/
  edgeSegment_cellEdge : ∀ (c : Cell) (i : Fin (numVertices c)),
    segment ℝ (edgeStart (cellEdge c i)) (edgeEnd (cellEdge c i)) = (cellPolygon c).edgeSet ℝ i
  /-- Reference unit normal vector $\mathbf{n}_e$ attached to each mesh edge $e \in \mathcal{E}$. -/
  edgeNormal : Edge → EuclideanSpace ℝ (Fin 2)
  /-- Every reference edge normal has unit Euclidean norm. -/
  norm_edgeNormal : ∀ e : Edge, ‖edgeNormal e‖ = 1
  /-- Cell $c_-$ on the negative side of an internal edge ($\mathbf{n}_{c_-} = \mathbf{n}_e$). -/
  minusCell : Edge → Cell
  /-- Cell $c_+$ on the positive side of an internal edge ($\mathbf{n}_{c_+} = -\mathbf{n}_e$). -/
  plusCell : Edge → Cell
  /-- Unique cell adjacent to an external boundary edge $e \in \mathcal{E}^\partial$. -/
  bdryCell : Edge → Cell
  /-- Every internal edge separates two distinct cells $c_- \neq c_+$. -/
  minusCell_ne_plusCell : ∀ e ∈ interiorEdges, minusCell e ≠ plusCell e
  /-- An internal edge $e \in \mathcal{E}^i$ belongs exclusively to `minusCell e` and `plusCell e`.
  -/
  mem_cellEdge_interior_iff : ∀ {e : Edge}, e ∈ interiorEdges → ∀ c : Cell,
    (∃ i, cellEdge c i = e) ↔ (c = minusCell e ∨ c = plusCell e)
  /-- A boundary edge $e \notin \mathcal{E}^i$ belongs exclusively to `bdryCell e`. -/
  mem_cellEdge_bdry_iff : ∀ {e : Edge}, e ∉ interiorEdges → ∀ c : Cell,
    (∃ i, cellEdge c i = e) ↔ c = bdryCell e
  /-- On `minusCell e`, the outward cell normal along $e \in \mathcal{E}^i$ agrees with
  `edgeNormal e`. -/
  outwardNormal_minusCell : ∀ {e : Edge}, e ∈ interiorEdges →
    ∀ i : Fin (numVertices (minusCell e)), cellEdge (minusCell e) i = e →
      polygonOutwardNormal (cellPolygon (minusCell e)) i = edgeNormal e
  /-- Outward normal of `plusCell e` along $e \in \mathcal{E}^i$ equals `-edgeNormal e`. -/
  outwardNormal_plusCell : ∀ {e : Edge}, e ∈ interiorEdges →
    ∀ i : Fin (numVertices (plusCell e)), cellEdge (plusCell e) i = e →
      polygonOutwardNormal (cellPolygon (plusCell e)) i = -edgeNormal e
  /-- On `bdryCell e`, the outward cell normal along $e \notin \mathcal{E}^i$ agrees with
  `edgeNormal e`. -/
  outwardNormal_bdryCell : ∀ {e : Edge}, e ∉ interiorEdges →
    ∀ i : Fin (numVertices (bdryCell e)), cellEdge (bdryCell e) i = e →
      polygonOutwardNormal (cellPolygon (bdryCell e)) i = edgeNormal e
  /-- The topological boundary $\partial\Omega$ is covered by external boundary edge segments. -/
  frontier_domain_eq_biUnion :
    frontier (domain : Set (EuclideanSpace ℝ (Fin 2))) =
      ⋃ (e : Edge) (_ : e ∉ interiorEdges), segment ℝ (edgeStart e) (edgeEnd e)

namespace PolygonalPackingMesh

variable {Cell Edge : Type*} [Fintype Cell] [Fintype Edge]
variable (M : PolygonalPackingMesh Cell Edge)

/-- Closed geometric segment `[edgeStart e, edgeEnd e]` of mesh edge `e`. -/
def edgeSegment (e : Edge) : Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (M.edgeStart e) (M.edgeEnd e)

/-- Definitional unfolding of `edgeSegment`. -/
theorem edgeSegment_def (e : Edge) :
    M.edgeSegment e = segment ℝ (M.edgeStart e) (M.edgeEnd e) := rfl

/-- Euclidean length $|e|$ of mesh edge `e`. -/
def edgeLen (e : Edge) : ℝ := dist (M.edgeStart e) (M.edgeEnd e)

/-- Definitional unfolding of `edgeLen`. -/
theorem edgeLen_def (e : Edge) : M.edgeLen e = dist (M.edgeStart e) (M.edgeEnd e) := rfl

/-- Every mesh edge has strictly positive length $|e| > 0$. -/
theorem edgeLen_pos (e : Edge) : 0 < M.edgeLen e := dist_pos.mpr (M.edge_ne e)

/-- The length of global edge `M.cellEdge c i` equals `(M.cellPolygon c).edgeLength i`. -/
@[simp, grind =] theorem edgeLen_cellEdge (c : Cell) (i : Fin (M.numVertices c)) :
    M.edgeLen (M.cellEdge c i) = (M.cellPolygon c).edgeLength i := by
  have hseg := M.edgeSegment_cellEdge c i
  rw [Polygon.edgeSet, affineSegment_eq_segment] at hseg
  have hdiam := congrArg Metric.diam hseg
  rwa [diam_segment_eq_dist, diam_segment_eq_dist, ← Polygon.edgeLength_def, ← edgeLen_def] at hdiam

/-- Barycenter (midpoint) $\mathbf{x}_e$ of mesh edge `e`. -/
def edgeMidpoint (e : Edge) : EuclideanSpace ℝ (Fin 2) := midpoint ℝ (M.edgeStart e) (M.edgeEnd e)

/-- Definitional unfolding of `edgeMidpoint`. -/
theorem edgeMidpoint_def (e : Edge) :
    M.edgeMidpoint e = midpoint ℝ (M.edgeStart e) (M.edgeEnd e) := rfl

/-- The midpoint $\mathbf{x}_e$ belongs to `M.edgeSegment e`. -/
theorem edgeMidpoint_mem_edgeSegment (e : Edge) : M.edgeMidpoint e ∈ M.edgeSegment e :=
  midpoint_mem_segment (M.edgeStart e) (M.edgeEnd e)

/-- Unit tangent vector $\mathbf{t}_e = R(\pi/2)\mathbf{n}_e$ along mesh edge `e`. -/
def edgeTangent (e : Edge) : EuclideanSpace ℝ (Fin 2) := quarterTurn (M.edgeNormal e)

/-- Definitional unfolding of `edgeTangent`. -/
theorem edgeTangent_def (e : Edge) : M.edgeTangent e = quarterTurn (M.edgeNormal e) := rfl

/-- Every edge tangent vector $\mathbf{t}_e$ has unit Euclidean norm. -/
@[simp, grind =] theorem norm_edgeTangent (e : Edge) : ‖M.edgeTangent e‖ = 1 := by
  rw [edgeTangent_def, norm_quarterTurn, M.norm_edgeNormal e]

/-- Every edge normal $\mathbf{n}_e$ is orthogonal to its edge tangent $\mathbf{t}_e$. -/
@[simp, grind =] theorem inner_edgeNormal_edgeTangent (e : Edge) :
    ⟪M.edgeNormal e, M.edgeTangent e⟫_ℝ = 0 := inner_self_quarterTurn (M.edgeNormal e)

/-- Finset $\mathcal{E}^\partial = \mathcal{E} \setminus \mathcal{E}^i$ of external boundary edges.
-/
def boundaryEdges [DecidableEq Edge] : Finset Edge := Finset.univ \ M.interiorEdges

/-- Definitional unfolding of `boundaryEdges`. -/
theorem boundaryEdges_def [DecidableEq Edge] :
    M.boundaryEdges = Finset.univ \ M.interiorEdges := rfl

/-- Membership criterion for `boundaryEdges`: `e ∈ M.boundaryEdges ↔ e ∉ M.interiorEdges`. -/
@[simp, grind =] theorem mem_boundaryEdges_iff [DecidableEq Edge] {e : Edge} :
    e ∈ M.boundaryEdges ↔ e ∉ M.interiorEdges := by simp [boundaryEdges_def]

/-- Partition $\mathcal{E} = \mathcal{E}^i \cup \mathcal{E}^\partial$ of all mesh edges. -/
theorem interiorEdges_union_boundaryEdges [DecidableEq Edge] :
    M.interiorEdges ∪ M.boundaryEdges = Finset.univ :=
  Finset.union_sdiff_of_subset (Finset.subset_univ _)

/-- Disjointness of internal edges $\mathcal{E}^i$ and external boundary edges. -/
theorem disjoint_interiorEdges_boundaryEdges [DecidableEq Edge] :
    Disjoint M.interiorEdges M.boundaryEdges := disjoint_sdiff_self_right

/-- Finset $\mathcal{E}_c \subset \mathcal{E}$ of mesh edges bounding cell `c`. -/
def cellEdges [DecidableEq Edge] (c : Cell) : Finset Edge := Finset.univ.image (M.cellEdge c)

/-- Definitional unfolding of `cellEdges`. -/
theorem cellEdges_def [DecidableEq Edge] (c : Cell) :
    M.cellEdges c = Finset.univ.image (M.cellEdge c) := rfl

/-- Membership criterion for `cellEdges`: `e ∈ M.cellEdges c ↔ ∃ i, M.cellEdge c i = e`. -/
@[simp, grind =] theorem mem_cellEdges_iff [DecidableEq Edge] {c : Cell} {e : Edge} :
    e ∈ M.cellEdges c ↔ ∃ i : Fin (M.numVertices c), M.cellEdge c i = e := by simp [cellEdges_def]

/-- Cell `c` has exactly `M.numVertices c` distinct bounding mesh edges. -/
@[simp, grind =] theorem card_cellEdges [DecidableEq Edge] (c : Cell) :
    (M.cellEdges c).card = M.numVertices c := by
  rw [cellEdges_def, Finset.card_image_of_injective _ (M.cellEdge_injective c), Finset.card_fin]

/-- Outward unit normal $\mathbf{n}_{c,e}$ to cell `c` along mesh edge `e` (zero if $e \notin
\mathcal{E}_c$). -/
def cellOutwardNormal [DecidableEq Edge] (c : Cell) (e : Edge) : EuclideanSpace ℝ (Fin 2) :=
  if h : ∃ i : Fin (M.numVertices c), M.cellEdge c i = e then
    polygonOutwardNormal (M.cellPolygon c) h.choose
  else 0

/-- Definitional unfolding of `cellOutwardNormal`. -/
theorem cellOutwardNormal_def [DecidableEq Edge] (c : Cell) (e : Edge) :
    M.cellOutwardNormal c e =
      if h : ∃ i : Fin (M.numVertices c), M.cellEdge c i = e then
        polygonOutwardNormal (M.cellPolygon c) h.choose
      else 0 := rfl

/-- Evaluating `cellOutwardNormal` on side `M.cellEdge c i` recovers `polygonOutwardNormal`. -/
@[simp, grind =] theorem cellOutwardNormal_cellEdge [DecidableEq Edge] (c : Cell)
    (i : Fin (M.numVertices c)) :
    M.cellOutwardNormal c (M.cellEdge c i) = polygonOutwardNormal (M.cellPolygon c) i := by
  rw [cellOutwardNormal_def]; split_ifs with hex
  · exact congrArg (polygonOutwardNormal (M.cellPolygon c)) (M.cellEdge_injective c hex.choose_spec)
  · exact (hex ⟨i, rfl⟩).elim

/-- On an internal edge $e \in \mathcal{E}^i$, the outward normal of `minusCell e` equals
`M.edgeNormal e`. -/
@[simp, grind =] theorem cellOutwardNormal_minusCell [DecidableEq Edge] {e : Edge}
    (he : e ∈ M.interiorEdges) : M.cellOutwardNormal (M.minusCell e) e = M.edgeNormal e := by
  obtain ⟨i, hi⟩ := (M.mem_cellEdge_interior_iff he (M.minusCell e)).mpr (Or.inl rfl)
  calc M.cellOutwardNormal (M.minusCell e) e
      = M.cellOutwardNormal (M.minusCell e) (M.cellEdge (M.minusCell e) i) := by nth_rw 2 [← hi]
    _ = polygonOutwardNormal (M.cellPolygon (M.minusCell e)) i :=
          M.cellOutwardNormal_cellEdge (M.minusCell e) i
    _ = M.edgeNormal e := M.outwardNormal_minusCell he i hi

/-- On an internal edge $e \in \mathcal{E}^i$, the outward normal of `plusCell e` equals
`-M.edgeNormal e`. -/
@[simp, grind =] theorem cellOutwardNormal_plusCell [DecidableEq Edge] {e : Edge}
    (he : e ∈ M.interiorEdges) : M.cellOutwardNormal (M.plusCell e) e = -M.edgeNormal e := by
  obtain ⟨i, hi⟩ := (M.mem_cellEdge_interior_iff he (M.plusCell e)).mpr (Or.inr rfl)
  calc M.cellOutwardNormal (M.plusCell e) e
      = M.cellOutwardNormal (M.plusCell e) (M.cellEdge (M.plusCell e) i) := by nth_rw 2 [← hi]
    _ = polygonOutwardNormal (M.cellPolygon (M.plusCell e)) i :=
          M.cellOutwardNormal_cellEdge (M.plusCell e) i
    _ = -M.edgeNormal e := M.outwardNormal_plusCell he i hi

/-- Action-reaction opposition of outward normals across any internal edge $e \in \mathcal{E}^i$.
-/
theorem cellOutwardNormal_plusCell_eq_neg_minusCell [DecidableEq Edge] {e : Edge}
    (he : e ∈ M.interiorEdges) :
    M.cellOutwardNormal (M.plusCell e) e = -M.cellOutwardNormal (M.minusCell e) e := by
  rw [M.cellOutwardNormal_plusCell he, M.cellOutwardNormal_minusCell he]

/-- On an external boundary edge $e \in \mathcal{E}^\partial$, the outward normal of `bdryCell e`
equals `M.edgeNormal e`. -/
@[simp, grind =] theorem cellOutwardNormal_bdryCell [DecidableEq Edge] {e : Edge}
    (he : e ∈ M.boundaryEdges) : M.cellOutwardNormal (M.bdryCell e) e = M.edgeNormal e := by
  have hnot : e ∉ M.interiorEdges := (M.mem_boundaryEdges_iff).mp he
  obtain ⟨i, hi⟩ := (M.mem_cellEdge_bdry_iff hnot (M.bdryCell e)).mpr rfl
  calc M.cellOutwardNormal (M.bdryCell e) e
      = M.cellOutwardNormal (M.bdryCell e) (M.cellEdge (M.bdryCell e) i) := by nth_rw 2 [← hi]
    _ = polygonOutwardNormal (M.cellPolygon (M.bdryCell e)) i :=
          M.cellOutwardNormal_cellEdge (M.bdryCell e) i
    _ = M.edgeNormal e := M.outwardNormal_bdryCell hnot i hi

/-- Closed-loop outward-normal sum over $\mathcal{E}_c$: $\sum_{e \in \mathcal{E}_c} |e|\,
\mathbf{n}_{c,e} = 0$. -/
@[simp, grind =] theorem sum_edgeLen_smul_cellOutwardNormal [DecidableEq Edge] (c : Cell) :
    ∑ e ∈ M.cellEdges c, M.edgeLen e • M.cellOutwardNormal c e = 0 := by
  rw [cellEdges_def, Finset.sum_image fun i _ j _ hij ↦ M.cellEdge_injective c hij]
  simp_rw [edgeLen_cellEdge, cellOutwardNormal_cellEdge]
  exact sum_edgeLength_smul_polygonOutwardNormal (M.cellPolygon c)

/-- Discrete piecewise-constant cell displacement space $V = \mathbb{P}^0(\mathcal{M})^2$ endowed
with the $\ell^2$ Euclidean product norm. -/
abbrev CellDisp (_ : PolygonalPackingMesh Cell Edge) : Type _ :=
  PiLp 2 (fun _ : Cell ↦ EuclideanSpace ℝ (Fin 2))

/-- Boundary facet reconstruction operator $\mathbf{R}_e(\mathbf{u}) = \mathbf{u}_{c_\partial(e)}$
assigning to a boundary edge $e \in \mathcal{E}^\partial$ the displacement of its adjacent cell. -/
def bdryReconstruct (e : Edge) (u : M.CellDisp) : EuclideanSpace ℝ (Fin 2) := u (M.bdryCell e)

/-- Definitional unfolding of `bdryReconstruct`. -/
@[simp, grind =] theorem bdryReconstruct_apply (e : Edge) (u : M.CellDisp) :
    M.bdryReconstruct e u = u (M.bdryCell e) := rfl

/-- Internal interface displacement jump $[\mathbf{u}]_e = \mathbf{u}_{c_+} - \mathbf{u}_{c_-}$
across an internal edge $e \in \mathcal{E}^i$. -/
def edgeJump (e : Edge) (u : M.CellDisp) : EuclideanSpace ℝ (Fin 2) :=
  u (M.plusCell e) - u (M.minusCell e)

/-- Definitional unfolding of `edgeJump`. -/
@[simp, grind =] theorem edgeJump_apply (e : Edge) (u : M.CellDisp) :
    M.edgeJump e u = u (M.plusCell e) - u (M.minusCell e) := rfl

end PolygonalPackingMesh

/-! ### Central-Normal Torque Cancellation, Hyperstaticity, and States of Self-Stress -/

/-- Planar two-dimensional scalar torque (moment) $\mathrm{arm}_0\,\mathrm{force}_1 -
\mathrm{arm}_1\,\mathrm{force}_0 = \omega(\mathrm{arm}, \mathrm{force})$. -/
def planarTorque (arm force : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  stdPlaneOrientation.areaForm arm force

/-- Definitional unfolding of `planarTorque`. -/
theorem planarTorque_def (arm force : EuclideanSpace ℝ (Fin 2)) :
    planarTorque arm force = stdPlaneOrientation.areaForm arm force := rfl

/-- Coordinate formula for `planarTorque`. -/
@[simp, grind =] theorem planarTorque_apply (arm force : EuclideanSpace ℝ (Fin 2)) :
    planarTorque arm force = arm 0 * force 1 - arm 1 * force 0 :=
  stdPlaneOrientation_areaForm_apply arm force

/-- Inner-product representation $\mathrm{planarTorque}(\mathbf{r}, \mathbf{F}) =
\langle R(\pi/2)\mathbf{r}, \mathbf{F}\rangle$. -/
theorem planarTorque_eq_inner_quarterTurn (arm force : EuclideanSpace ℝ (Fin 2)) :
    planarTorque arm force = ⟪quarterTurn arm, force⟫_ℝ :=
  areaForm_eq_inner_quarterTurn arm force

/-- If every contact point $\mathbf{p}_i$ lies on the normal line through cell center
$\mathbf{x}_c$ ($\mathbf{p}_i - \mathbf{x}_c = \alpha_i \mathbf{n}_i$, as holds on Voronoi
perpendicular bisectors), then purely normal edge forces $\mathbf{F}_i = f_{n,i}\mathbf{n}_i$
automatically exert zero net moment around $\mathbf{x}_c$. -/
theorem sum_planarTorque_normal_eq_zero {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (xc : EuclideanSpace ℝ (Fin 2)) (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (hp : ∀ i : Fin n, ∃ α : ℝ, p i - xc = α • polygonOutwardNormal poly i) (f_n : Fin n → ℝ) :
    ∑ i : Fin n, planarTorque (p i - xc) (f_n i • polygonOutwardNormal poly i) = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨α, hα⟩ := hp i
  rw [planarTorque_def, hα, map_smul, map_smul, LinearMap.smul_apply,
    stdPlaneOrientation.areaForm_apply_self, smul_zero, smul_zero]

/-- Along a central-normal contact arm $\alpha \mathbf{n}$ with $\|\mathbf{n}\| = 1$, a tangential
friction force $f_t R(\pi/2)\mathbf{n}$ generates scalar torque $\alpha f_t$. -/
theorem planarTorque_tangential_of_norm_one {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (α f_t : ℝ) : planarTorque (α • n) (f_t • quarterTurn n) = α * f_t := by
  rw [planarTorque_def, map_smul, map_smul, LinearMap.smul_apply, quarterTurn_def,
    stdPlaneOrientation.areaForm_rightAngleRotation_right, real_inner_self_eq_norm_sq, hn,
    one_pow, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

/-- Even on the Voronoi-symmetric unit square centered at $(1/2, 1/2)$ where every edge midpoint
lies on the normal ray ($\alpha = 1/2$), unit tangential friction forces produce a nonzero net
torque ($2 \neq 0$). -/
theorem sum_planarTorque_tangential_unitSquare_ne_zero :
    (∑ i : Fin 4,
      planarTorque
        (midpoint ℝ (Polygon.unitSquarePolygon i) (Polygon.unitSquarePolygon (finRotate 4 i)) -
          !₂[(2 : ℝ)⁻¹, (2 : ℝ)⁻¹])
        (quarterTurn (polygonOutwardNormal Polygon.unitSquarePolygon i))) ≠ 0 := by
  have hsum : (∑ i : Fin 4,
      planarTorque
        (midpoint ℝ (Polygon.unitSquarePolygon i) (Polygon.unitSquarePolygon (finRotate 4 i)) -
          !₂[(2 : ℝ)⁻¹, (2 : ℝ)⁻¹])
        (quarterTurn (polygonOutwardNormal Polygon.unitSquarePolygon i))) = 2 := by
    rw [Fin.sum_univ_four]
    simp [polygonOutwardNormal_def, Polygon.edgeLength_def, Polygon.edgeVec_def, finRotate_apply,
      midpoint_eq_smul_add, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    norm_num
  rw [hsum]; norm_num

end

/-- Total number of edge-force degrees of freedom $n J$ for $n$ force components per internal edge
across $J$ internal edges. -/
def packingDoF (n J : ℕ) : ℕ := n * J

/-- Definitional unfolding of `packingDoF`. -/
theorem packingDoF_def (n J : ℕ) : packingDoF n J = n * J := rfl

/-- Planar rigid-packing equilibrium constraint count $(2 + m)F - 3$ for $F$ cells with $m$ moment
balance equations per cell, modulo $3$ global planar rigid-body modes. -/
def packingConstraints (m F : ℕ) : ℤ := (2 + (m : ℤ)) * (F : ℤ) - 3

/-- Definitional unfolding of `packingConstraints`. -/
theorem packingConstraints_def (m F : ℕ) :
    packingConstraints m F = (2 + (m : ℤ)) * (F : ℤ) - 3 := rfl

/-- Maxwell static indeterminacy (hyperstaticity) index $s = nJ - ((2 + m)F - 3)$. -/
def hyperstaticityIndex (n m F J : ℕ) : ℤ := (packingDoF n J : ℤ) - packingConstraints m F

/-- Definitional unfolding of `hyperstaticityIndex`. -/
theorem hyperstaticityIndex_def (n m F J : ℕ) :
    hyperstaticityIndex n m F J = (packingDoF n J : ℤ) - packingConstraints m F := rfl

/-- Frictionless Voronoi model ($n = 1, m = 0$): $J$ degrees of freedom and $2F - 3$ constraints.
-/
theorem hyperstaticity_frictionlessVoronoi (F J : ℕ) :
    packingDoF 1 J = J ∧ packingConstraints 0 F = 2 * (F : ℤ) - 3 ∧
      hyperstaticityIndex 1 0 F J = (J : ℤ) - (2 * (F : ℤ) - 3) := by
  simp [packingDoF_def, packingConstraints_def, hyperstaticityIndex_def]

/-- Full frictional equilibrium model ($n = 2, m = 1$): $2J$ degrees of freedom and $3F - 3$
constraints. -/
theorem hyperstaticity_frictionalFull (F J : ℕ) :
    packingDoF 2 J = 2 * J ∧ packingConstraints 1 F = 3 * (F : ℤ) - 3 ∧
      hyperstaticityIndex 2 1 F J = 2 * (J : ℤ) - (3 * (F : ℤ) - 3) := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [packingConstraints_def]; ring
  · rw [hyperstaticityIndex_def, packingDoF_def, packingConstraints_def]; push_cast; ring

/-- Simplified frictional translation-only model ($n = 2, m = 0$): $2J$ degrees of freedom,
$2F - 3$ constraints, and hyperstaticity index $2J - (2F - 3)$. -/
theorem hyperstaticity_frictionalSimplified (F J : ℕ) :
    packingDoF 2 J = 2 * J ∧ packingConstraints 0 F = 2 * (F : ℤ) - 3 ∧
      hyperstaticityIndex 2 0 F J = 2 * (J : ℤ) - (2 * (F : ℤ) - 3) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [packingConstraints_def]
  · simp [packingDoF_def, packingConstraints_def, hyperstaticityIndex_def]

noncomputable section

/-- Discrete internal force-balance linear operator mapping internal edge force pairs
$(f_e^n, f_e^t)_{e \in \mathcal{E}^i}$ to the net internal force vector on each cell $c \in
\mathcal{M}$; its kernel is the subspace of states of self-stress under zero external load. -/
def internalEquilibriumMap {Cell Edge : Type*} [Fintype Cell] [Fintype Edge]
    [DecidableEq Cell] (M : PolygonalPackingMesh Cell Edge) :
    (M.interiorEdges → ℝ × ℝ) →ₗ[ℝ] (Cell → EuclideanSpace ℝ (Fin 2)) where
  toFun f c :=
    ∑ e ∈ M.interiorEdges.attach,
      if c = M.minusCell e.1 then (f e).1 • M.edgeNormal e.1 + (f e).2 • M.edgeTangent e.1
      else if c = M.plusCell e.1 then -((f e).1 • M.edgeNormal e.1 + (f e).2 • M.edgeTangent e.1)
      else 0
  map_add' f g := by
    funext c
    rw [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp [add_smul] <;> abel
  map_smul' r f := by
    funext c
    rw [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp [smul_add, mul_smul]

/-- Pointwise evaluation of `internalEquilibriumMap`. -/
theorem internalEquilibriumMap_apply {Cell Edge : Type*} [Fintype Cell] [Fintype Edge]
    [DecidableEq Cell] (M : PolygonalPackingMesh Cell Edge)
    (f : M.interiorEdges → ℝ × ℝ) (c : Cell) :
    internalEquilibriumMap M f c =
      ∑ e ∈ M.interiorEdges.attach,
        if c = M.minusCell e.1 then (f e).1 • M.edgeNormal e.1 + (f e).2 • M.edgeTangent e.1
        else if c = M.plusCell e.1 then
          -((f e).1 • M.edgeNormal e.1 + (f e).2 • M.edgeTangent e.1)
        else 0 := rfl

/-- By action-reaction cancellation across $c_- \neq c_+$, the sum of internal cell forces vanishes
identically for every edge force assignment. -/
theorem sum_internalEquilibriumMap_eq_zero {Cell Edge : Type*} [Fintype Cell] [Fintype Edge]
    [DecidableEq Cell] (M : PolygonalPackingMesh Cell Edge)
    (f : M.interiorEdges → ℝ × ℝ) :
    ∑ c : Cell, internalEquilibriumMap M f c = 0 := by
  simp_rw [internalEquilibriumMap_apply]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have hne : M.minusCell e.1 ≠ M.plusCell e.1 := M.minusCell_ne_plusCell e.1 e.2
  set v : EuclideanSpace ℝ (Fin 2) := (f e).1 • M.edgeNormal e.1 + (f e).2 • M.edgeTangent e.1
  have hsplit : ∀ c : Cell,
      (if c = M.minusCell e.1 then v else if c = M.plusCell e.1 then -v else 0) =
        (if c = M.minusCell e.1 then v else 0) + (if c = M.plusCell e.1 then -v else 0) := by
    intro c; by_cases hm : c = M.minusCell e.1
    · subst hm; simp [hne]
    · simp [hm]
  simp_rw [hsplit, Finset.sum_add_distrib]; simp

private def totalCellForceMap (Cell : Type*) [Fintype Cell] :
    (Cell → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun F := ∑ c : Cell, F c
  map_add' F G := Finset.sum_add_distrib
  map_smul' r F := by simp [Finset.smul_sum]

/-- Global translational invariance restricts `range (internalEquilibriumMap M)` to a subspace of
dimension at most $2|\mathcal{M}| - 2$ whenever $\mathcal{M}$ is nonempty. -/
theorem finrank_range_internalEquilibriumMap_le {Cell Edge : Type*} [Fintype Cell] [Fintype Edge]
    [DecidableEq Cell] [Nonempty Cell] (M : PolygonalPackingMesh Cell Edge) :
    finrank ℝ (LinearMap.range (internalEquilibriumMap M)) ≤ 2 * Fintype.card Cell - 2 := by
  let S := totalCellForceMap Cell
  have hsub : LinearMap.range (internalEquilibriumMap M) ≤ LinearMap.ker S := by
    rintro _ ⟨f, rfl⟩; exact sum_internalEquilibriumMap_eq_zero M f
  have hsurj : Function.Surjective S := by
    obtain ⟨c₀⟩ := ‹Nonempty Cell›
    intro w; refine ⟨fun c ↦ if c = c₀ then w else 0, ?_⟩
    change ∑ c : Cell, (if c = c₀ then w else 0) = w; simp
  have hrn := LinearMap.finrank_range_add_finrank_ker S
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace_fin,
    Module.finrank_pi_fintype] at hrn
  simp only [finrank_euclideanSpace_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hrn
  have hker : finrank ℝ (LinearMap.ker S) = 2 * Fintype.card Cell - 2 := by omega
  exact hker ▸ Submodule.finrank_mono hsub

/-- Rank-nullity lower bound on the dimension of the space of states of self-stress:
$2|\mathcal{E}^i| - (2|\mathcal{M}| - 2) \le \dim \ker(\mathrm{internalEquilibriumMap}\,M)$. -/
theorem le_finrank_ker_internalEquilibriumMap {Cell Edge : Type*} [Fintype Cell] [Fintype Edge]
    [DecidableEq Cell] [Nonempty Cell] (M : PolygonalPackingMesh Cell Edge) :
    2 * M.interiorEdges.card - (2 * Fintype.card Cell - 2) ≤
      finrank ℝ (LinearMap.ker (internalEquilibriumMap M)) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (internalEquilibriumMap M)
  rw [Module.finrank_pi_fintype] at hrn
  simp only [Module.finrank_prod, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul] at hrn
  have hle := finrank_range_internalEquilibriumMap_le M
  omega

/-- Whenever $2|\mathcal{M}| - 2 < 2|\mathcal{E}^i|$ (equivalently $|\mathcal{M}| \le
|\mathcal{E}^i|$ on a nonempty mesh), the packing admits a nontrivial subspace of states of
self-stress. -/
theorem finrank_ker_internalEquilibriumMap_pos {Cell Edge : Type*} [Fintype Cell] [Fintype Edge]
    [DecidableEq Cell] [Nonempty Cell] (M : PolygonalPackingMesh Cell Edge)
    (hcard : 2 * Fintype.card Cell - 2 < 2 * M.interiorEdges.card) :
    0 < finrank ℝ (LinearMap.ker (internalEquilibriumMap M)) := by
  have h := le_finrank_ker_internalEquilibriumMap M; omega

/-! ### Multi-Cell Geometric Realizations on $\Omega = (0, 1)^2$ -/

/-- Counterclockwise axis-aligned rectangle $[x_0, x_1] \times [y_0, y_1]$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def rectPolygon (x₀ x₁ y₀ y₁ : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[x₀, y₀], !₂[x₁, y₀], !₂[x₁, y₁], !₂[x₀, y₁]]⟩

/-- Definitional unfolding of `rectPolygon`. -/
theorem rectPolygon_def (x₀ x₁ y₀ y₁ : ℝ) :
    rectPolygon x₀ x₁ y₀ y₁ = ⟨![!₂[x₀, y₀], !₂[x₁, y₀], !₂[x₁, y₁], !₂[x₀, y₁]]⟩ := rfl

@[simp] private lemma rectPolygon_zero (x₀ x₁ y₀ y₁ : ℝ) :
    rectPolygon x₀ x₁ y₀ y₁ 0 = !₂[x₀, y₀] := rfl
@[simp] private lemma rectPolygon_one (x₀ x₁ y₀ y₁ : ℝ) :
    rectPolygon x₀ x₁ y₀ y₁ 1 = !₂[x₁, y₀] := rfl
@[simp] private lemma rectPolygon_two (x₀ x₁ y₀ y₁ : ℝ) :
    rectPolygon x₀ x₁ y₀ y₁ 2 = !₂[x₁, y₁] := rfl
@[simp] private lemma rectPolygon_three (x₀ x₁ y₀ y₁ : ℝ) :
    rectPolygon x₀ x₁ y₀ y₁ 3 = !₂[x₀, y₁] := rfl

private lemma isStrictlyPosConvex_rectPolygon {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    (rectPolygon x₀ x₁ y₀ y₁).IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  fin_cases i <;> fin_cases k
  all_goals first
    | exact (hki rfl).elim
    | exact (hkr (by decide)).elim
    | { simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
          Fin.reduceAdd, rectPolygon_zero, rectPolygon_one, rectPolygon_two, rectPolygon_three,
          PiLp.sub_apply, stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        nlinarith }

private lemma hull_rectPolygon {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    (rectPolygon x₀ x₁ y₀ y₁).hull ℝ =
      {p : EuclideanSpace ℝ (Fin 2) | x₀ ≤ p 0 ∧ p 0 ≤ x₁ ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₁} := by
  rw [(isStrictlyPosConvex_rectPolygon hx hy).hull_eq_iInter_closedEdgeHalfPlane]
  ext p; rw [mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h0 := Polygon.mem_closedEdgeHalfPlane_iff.mp (h 0)
    have h1 := Polygon.mem_closedEdgeHalfPlane_iff.mp (h 1)
    have h2 := Polygon.mem_closedEdgeHalfPlane_iff.mp (h 2)
    have h3 := Polygon.mem_closedEdgeHalfPlane_iff.mp (h 3)
    simp only [Polygon.edgeVec_def, vsub_eq_sub, finRotate_apply, Fin.reduceAdd,
      rectPolygon_zero, rectPolygon_one, rectPolygon_two, rectPolygon_three, PiLp.sub_apply,
      stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2 h3
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨hx0, hx1, hy0, hy1⟩ i; rw [Polygon.mem_closedEdgeHalfPlane_iff]; fin_cases i <;>
      { simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Polygon.edgeVec_def,
          vsub_eq_sub, finRotate_apply, Fin.reduceAdd, rectPolygon_zero, rectPolygon_one,
          rectPolygon_two, rectPolygon_three, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith }

private lemma interior_hull_rectPolygon {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    interior ((rectPolygon x₀ x₁ y₀ y₁).hull ℝ) =
      {p : EuclideanSpace ℝ (Fin 2) | x₀ < p 0 ∧ p 0 < x₁ ∧ y₀ < p 1 ∧ p 1 < y₁} := by
  rw [(isStrictlyPosConvex_rectPolygon hx hy).interior_hull_eq_iInter_openEdgeHalfPlane]
  ext p; rw [mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h0 := Polygon.mem_openEdgeHalfPlane_iff.mp (h 0)
    have h1 := Polygon.mem_openEdgeHalfPlane_iff.mp (h 1)
    have h2 := Polygon.mem_openEdgeHalfPlane_iff.mp (h 2)
    have h3 := Polygon.mem_openEdgeHalfPlane_iff.mp (h 3)
    simp only [Polygon.edgeVec_def, vsub_eq_sub, finRotate_apply, Fin.reduceAdd,
      rectPolygon_zero, rectPolygon_one, rectPolygon_two, rectPolygon_three, PiLp.sub_apply,
      stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2 h3
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨hx0, hx1, hy0, hy1⟩ i; rw [Polygon.mem_openEdgeHalfPlane_iff]; fin_cases i <;>
      { simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Polygon.edgeVec_def,
          vsub_eq_sub, finRotate_apply, Fin.reduceAdd, rectPolygon_zero, rectPolygon_one,
          rectPolygon_two, rectPolygon_three, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith }

private lemma rectPolygon_outwardNormal {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    polygonOutwardNormal (rectPolygon x₀ x₁ y₀ y₁) 0 = !₂[0, -1] ∧
    polygonOutwardNormal (rectPolygon x₀ x₁ y₀ y₁) 1 = !₂[1, 0] ∧
    polygonOutwardNormal (rectPolygon x₀ x₁ y₀ y₁) 2 = !₂[0, 1] ∧
    polygonOutwardNormal (rectPolygon x₀ x₁ y₀ y₁) 3 = !₂[-1, 0] := by
  have hdx : 0 < x₁ - x₀ := sub_pos.mpr hx
  have hdy : 0 < y₁ - y₀ := sub_pos.mpr hy
  have hsq_x : (x₀ - x₁) ^ 2 = (x₁ - x₀) ^ 2 := by ring
  have hsq_y : (y₀ - y₁) ^ 2 = (y₁ - y₀) ^ 2 := by ring
  have hl0 : (rectPolygon x₀ x₁ y₀ y₁).edgeLength 0 = x₁ - x₀ := by
    rw [Polygon.edgeLength_eq_norm_edgeVec, Polygon.edgeVec_def, EuclideanSpace.norm_eq]
    simp [finRotate_apply, Fin.sum_univ_two, Real.sqrt_sq hdx.le]
  have hl1 : (rectPolygon x₀ x₁ y₀ y₁).edgeLength 1 = y₁ - y₀ := by
    rw [Polygon.edgeLength_eq_norm_edgeVec, Polygon.edgeVec_def, EuclideanSpace.norm_eq]
    simp [finRotate_apply, Fin.sum_univ_two, Real.sqrt_sq hdy.le]
  have hl2 : (rectPolygon x₀ x₁ y₀ y₁).edgeLength 2 = x₁ - x₀ := by
    rw [Polygon.edgeLength_eq_norm_edgeVec, Polygon.edgeVec_def, EuclideanSpace.norm_eq]
    simp [finRotate_apply, Fin.sum_univ_two, hsq_x, Real.sqrt_sq hdx.le]
  have hl3 : (rectPolygon x₀ x₁ y₀ y₁).edgeLength 3 = y₁ - y₀ := by
    rw [Polygon.edgeLength_eq_norm_edgeVec, Polygon.edgeVec_def, EuclideanSpace.norm_eq]
    simp [finRotate_apply, Fin.sum_univ_two, hsq_y, Real.sqrt_sq hdy.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext k; fin_cases k
    · simp [polygonOutwardNormal_def, Polygon.edgeVec_def, finRotate_apply]
    · simp only [Fin.mk_one, Fin.isValue, polygonOutwardNormal_def, Polygon.edgeVec_def,
        finRotate_apply, Fin.reduceAdd, rectPolygon_zero, rectPolygon_one, vsub_eq_sub,
        PiLp.smul_apply, quarterTurn_apply_one, PiLp.sub_apply, Matrix.cons_val_zero, smul_eq_mul,
        neg_mul, Matrix.cons_val_one, hl0]
      field_simp [hdx.ne']
  · ext k; fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, polygonOutwardNormal_def, Polygon.edgeVec_def,
        finRotate_apply, Fin.reduceAdd, rectPolygon_one, rectPolygon_two, vsub_eq_sub,
        PiLp.smul_apply, quarterTurn_apply_zero, PiLp.sub_apply, Matrix.cons_val_one, smul_eq_mul,
        neg_mul, Matrix.cons_val_zero, hl1]
      field_simp [hdy.ne']
    · simp [polygonOutwardNormal_def, Polygon.edgeVec_def, finRotate_apply]
  · ext k; fin_cases k
    · simp [polygonOutwardNormal_def, Polygon.edgeVec_def, finRotate_apply]
    · simp only [Fin.mk_one, Fin.isValue, polygonOutwardNormal_def, Polygon.edgeVec_def,
        finRotate_apply, Fin.reduceAdd, rectPolygon_two, rectPolygon_three, vsub_eq_sub,
        PiLp.smul_apply, quarterTurn_apply_one, PiLp.sub_apply, Matrix.cons_val_zero, smul_eq_mul,
        neg_mul, Matrix.cons_val_one, hl2]
      field_simp [hdx.ne']; ring
  · ext k; fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, polygonOutwardNormal_def, Polygon.edgeVec_def,
        finRotate_apply, Fin.reduceAdd, rectPolygon_three, rectPolygon_zero, vsub_eq_sub,
        PiLp.smul_apply, quarterTurn_apply_zero, PiLp.sub_apply, Matrix.cons_val_one, smul_eq_mul,
        neg_mul, Matrix.cons_val_zero, hl3]
      field_simp [hdy.ne']; ring
    · simp [polygonOutwardNormal_def, Polygon.edgeVec_def, finRotate_apply]

private lemma horiz_segment_eq {a b y : ℝ} (hab : a < b) :
    segment ℝ (!₂[a, y] : EuclideanSpace ℝ (Fin 2)) !₂[b, y] =
      {p : EuclideanSpace ℝ (Fin 2) | a ≤ p 0 ∧ p 0 ≤ b ∧ p 1 = y} := by
  ext p; rw [segment_eq_image]; simp only [mem_image, mem_Icc, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨ha, hb, hy⟩ ↦ ?_⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨by nlinarith, by nlinarith, by ring⟩
  · refine ⟨(p 0 - a) / (b - a), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    ext k; fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
        smul_eq_mul]; field_simp [hne]; ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, hy]; ring

private lemma vert_segment_eq {x₀ a b : ℝ} (hab : a < b) :
    segment ℝ (!₂[x₀, a] : EuclideanSpace ℝ (Fin 2)) !₂[x₀, b] =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 = x₀ ∧ a ≤ p 1 ∧ p 1 ≤ b} := by
  ext p; rw [segment_eq_image]; simp only [mem_image, mem_Icc, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨hx, ha, hb⟩ ↦ ?_⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨by ring, by nlinarith, by nlinarith⟩
  · refine ⟨(p 1 - a) / (b - a), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    ext k; fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
        smul_eq_mul, hx]; ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul]; field_simp [hne]; ring

private lemma split_horiz_unit_segment (y : ℝ) :
    segment ℝ (!₂[0, y] : EuclideanSpace ℝ (Fin 2)) !₂[1, y] =
      segment ℝ !₂[0, y] !₂[2⁻¹, y] ∪ segment ℝ !₂[2⁻¹, y] !₂[1, y] := by
  rw [horiz_segment_eq zero_lt_one, horiz_segment_eq (by norm_num), horiz_segment_eq (by norm_num)]
  ext q; simp only [mem_union, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h0, h1, hy⟩ ↦ (le_total (q 0) 2⁻¹).imp (fun h ↦ ⟨h0, h, hy⟩) (fun h ↦ ⟨h, h1, hy⟩),
    fun h ↦ h.elim (fun ⟨h0, h, hy⟩ ↦ ⟨h0, by linarith, hy⟩)
      (fun ⟨h, h1, hy⟩ ↦ ⟨by linarith, h1, hy⟩)⟩

private lemma split_vert_unit_segment (x₀ : ℝ) :
    segment ℝ (!₂[x₀, 0] : EuclideanSpace ℝ (Fin 2)) !₂[x₀, 1] =
      segment ℝ !₂[x₀, 0] !₂[x₀, 2⁻¹] ∪ segment ℝ !₂[x₀, 2⁻¹] !₂[x₀, 1] := by
  rw [vert_segment_eq zero_lt_one, vert_segment_eq (by norm_num), vert_segment_eq (by norm_num)]
  ext q; simp only [mem_union, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hx, h0, h1⟩ ↦ (le_total (q 1) 2⁻¹).imp (fun h ↦ ⟨hx, h0, h⟩) (fun h ↦ ⟨hx, h, h1⟩),
    fun h ↦ h.elim (fun ⟨hx, h0, h⟩ ↦ ⟨hx, h0, by linarith⟩)
      (fun ⟨hx, h, h1⟩ ↦ ⟨hx, by linarith, h1⟩)⟩

/-- Open planar unit square domain $\Omega = (0, 1)^2 \subset \mathbb{R}^2$. -/
def unitSquareDomain : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}
  is_open' := by rw [← interior_hull_rectPolygon zero_lt_one zero_lt_one]; exact isOpen_interior

/-- Definitional carrier of `unitSquareDomain`. -/
@[simp, grind =] theorem coe_unitSquareDomain :
    (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) =
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1} := rfl

private lemma closure_unitSquareDomain :
    closure (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := by
  let sq := rectPolygon 0 1 0 1
  have hint_eq : (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) = interior (sq.hull ℝ) :=
    (interior_hull_rectPolygon zero_lt_one zero_lt_one).symm
  have hconv := isStrictlyPosConvex_rectPolygon (x₀ := 0) (x₁ := 1) (y₀ := 0) (y₁ := 1)
    zero_lt_one zero_lt_one
  rw [hint_eq, (sq.convex_hull ℝ).closure_interior_eq_closure_of_nonempty_interior
    ⟨_, hconv.centroid_mem_interior_hull⟩, sq.isCompact_hull.isClosed.closure_eq]
  exact hull_rectPolygon zero_lt_one zero_lt_one

private lemma frontier_unitSquareDomain :
    frontier (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) =
      (rectPolygon 0 1 0 1).boundary ℝ := by
  have hint_eq : (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) =
      interior ((rectPolygon 0 1 0 1).hull ℝ) :=
    (interior_hull_rectPolygon zero_lt_one zero_lt_one).symm
  have hconv := isStrictlyPosConvex_rectPolygon (x₀ := 0) (x₁ := 1) (y₀ := 0) (y₁ := 1)
    zero_lt_one zero_lt_one
  rw [← hconv.frontier_hull_eq_boundary, frontier, frontier, closure_unitSquareDomain,
    (rectPolygon 0 1 0 1).isCompact_hull.isClosed.closure_eq,
    unitSquareDomain.isOpen.interior_eq, hint_eq, hull_rectPolygon zero_lt_one zero_lt_one]

private lemma boundary_rectPolygon_unitSquare :
    (rectPolygon 0 1 0 1).boundary ℝ =
      segment ℝ !₂[0, 0] !₂[1, 0] ∪ segment ℝ !₂[1, 0] !₂[1, 1] ∪
        segment ℝ !₂[0, 1] !₂[1, 1] ∪ segment ℝ !₂[0, 0] !₂[0, 1] := by
  ext p; rw [Polygon.boundary, mem_iUnion]; simp only [mem_union]; constructor
  · rintro ⟨i, hi⟩; fin_cases i
    · simpa [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply] using
        Or.inl (Or.inl (Or.inl hi))
    · simpa [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply] using
        Or.inl (Or.inl (Or.inr hi))
    · exact Or.inl (Or.inr (by
        simpa [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply, segment_symm ℝ]
          using hi))
    · exact Or.inr (by
        simpa [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply, segment_symm ℝ]
          using hi)
  · rintro (((h0 | h1) | h2) | h3)
    · exact ⟨0, by simpa [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply] using h0⟩
    · exact ⟨1, by simpa [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply] using h1⟩
    · exact ⟨2, by
        simpa [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply, segment_symm ℝ] using h2⟩
    · exact ⟨3, by
        simpa [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply, segment_symm ℝ] using h3⟩

private lemma half_pos_real : (0 : ℝ) < 2⁻¹ := by norm_num
private lemma half_lt_one_real : (2⁻¹ : ℝ) < 1 := by norm_num

/-- Conforming $2$-cell polygonal packing mesh on $\Omega = (0, 1)^2$ splitting the unit square
into $[0, 1/2] \times [0, 1]$ and $[1/2, 1] \times [0, 1]$ across one vertical internal edge
$\{1/2\} \times [0, 1]$ and six boundary edges. -/
def twoCellSquareMesh : PolygonalPackingMesh (Fin 2) (Fin 7) where
  domain := unitSquareDomain
  domain_bounded := by
    rw [coe_unitSquareDomain, ← interior_hull_rectPolygon zero_lt_one zero_lt_one]
    exact (rectPolygon 0 1 0 1).isBounded_hull.subset interior_subset
  numVertices := fun _ ↦ 4
  cellPolygon := ![rectPolygon 0 2⁻¹ 0 1, rectPolygon 2⁻¹ 1 0 1]
  cell_strictlyPosConvex := by
    intro c; fin_cases c
    exacts [isStrictlyPosConvex_rectPolygon half_pos_real zero_lt_one,
      isStrictlyPosConvex_rectPolygon half_lt_one_real zero_lt_one]
  cellCenter := ![!₂[4⁻¹, 2⁻¹], !₂[3 / 4, 2⁻¹]]
  cellCenter_mem_interior := by
    intro c; fin_cases c
    · dsimp; rw [interior_hull_rectPolygon half_pos_real zero_lt_one]; simp; norm_num
    · dsimp; rw [interior_hull_rectPolygon half_lt_one_real zero_lt_one]; simp; norm_num
  closure_domain_eq_iUnion := by
    rw [closure_unitSquareDomain]; ext p; rw [mem_iUnion, Fin.exists_fin_two]; dsimp
    rw [hull_rectPolygon half_pos_real zero_lt_one, hull_rectPolygon half_lt_one_real zero_lt_one]
    simp only [Set.mem_ofPred_eq]; refine ⟨fun ⟨hx0, hx1, hy0, hy1⟩ ↦ ?_, ?_⟩
    · exact (le_total (p 0) 2⁻¹).imp (fun hle ↦ ⟨hx0, hle, hy0, hy1⟩)
        (fun hge ↦ ⟨hge, hx1, hy0, hy1⟩)
    · rintro (⟨hx0, hle, hy0, hy1⟩ | ⟨hge, hx1, hy0, hy1⟩) <;>
        exact ⟨by linarith, by linarith, hy0, hy1⟩
  disjoint_interior_cells := by
    intro c₁ c₂ hne; rw [Set.disjoint_left]; intro p hp1 hp2
    fin_cases c₁ <;> fin_cases c₂ <;> try exact hne rfl
    · dsimp at hp1 hp2; rw [interior_hull_rectPolygon half_pos_real zero_lt_one] at hp1
      rw [interior_hull_rectPolygon half_lt_one_real zero_lt_one] at hp2; linarith [hp1.2.1, hp2.1]
    · dsimp at hp1 hp2; rw [interior_hull_rectPolygon half_lt_one_real zero_lt_one] at hp1
      rw [interior_hull_rectPolygon half_pos_real zero_lt_one] at hp2; linarith [hp1.1, hp2.2.1]
  edgeStart := ![!₂[2⁻¹, 0], !₂[0, 0], !₂[2⁻¹, 1], !₂[0, 1], !₂[2⁻¹, 0], !₂[1, 0], !₂[1, 1]]
  edgeEnd := ![!₂[2⁻¹, 1], !₂[2⁻¹, 0], !₂[0, 1], !₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[2⁻¹, 1]]
  edge_ne := by
    intro e; fin_cases e <;>
      { intro heq; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq; simp at h0 h1 }
  interiorEdges := {0}
  cellEdge := ![![1, 0, 2, 3], ![4, 5, 6, 0]]
  cellEdge_injective := by decide
  edgeSegment_cellEdge := by
    intro c i; fin_cases c <;> fin_cases i <;>
      { dsimp [Polygon.edgeSet, finRotate_apply, rectPolygon]
        rw [affineSegment_eq_segment]
        first | rfl | exact segment_symm ℝ _ _ }
  edgeNormal := ![!₂[1, 0], !₂[0, -1], !₂[0, 1], !₂[-1, 0], !₂[0, -1], !₂[1, 0], !₂[0, 1]]
  norm_edgeNormal := by intro e; fin_cases e <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  minusCell := fun _ ↦ 0
  plusCell := fun _ ↦ 1
  bdryCell := ![0, 0, 0, 0, 1, 1, 1]
  minusCell_ne_plusCell := by decide
  mem_cellEdge_interior_iff := by decide
  mem_cellEdge_bdry_iff := by decide
  outwardNormal_minusCell := by
    intro e he i hi; have he0 : e = 0 := Finset.mem_singleton.mp he; subst he0
    fin_cases i <;> try exact (by revert hi; decide : False).elim
    exact (rectPolygon_outwardNormal half_pos_real zero_lt_one).2.1
  outwardNormal_plusCell := by
    intro e he i hi; have he0 : e = 0 := Finset.mem_singleton.mp he; subst he0
    fin_cases i <;> try exact (by revert hi; decide : False).elim
    dsimp; rw [(rectPolygon_outwardNormal half_lt_one_real zero_lt_one).2.2.2]
    ext k; fin_cases k <;> simp
  outwardNormal_bdryCell := by
    intro e he i hi
    have h0 := rectPolygon_outwardNormal half_pos_real zero_lt_one
    have h1 := rectPolygon_outwardNormal half_lt_one_real zero_lt_one
    fin_cases e
    · exact (he (by decide)).elim
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim | exact h0.1
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim | exact h0.2.2.1
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim | exact h0.2.2.2
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim | exact h1.1
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim | exact h1.2.1
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim | exact h1.2.2.1
  frontier_domain_eq_biUnion := by
    rw [frontier_unitSquareDomain, boundary_rectPolygon_unitSquare, split_horiz_unit_segment 0,
      split_horiz_unit_segment 1]
    ext p; simp only [mem_union, mem_iUnion]; constructor
    · rintro ((((h1 | h4) | h5) | (h2 | h6)) | h3)
      · exact ⟨1, by decide, h1⟩
      · exact ⟨4, by decide, h4⟩
      · exact ⟨5, by decide, h5⟩
      · exact ⟨2, by decide, by dsimp; rwa [segment_symm ℝ]⟩
      · exact ⟨6, by decide, by dsimp; rwa [segment_symm ℝ]⟩
      · exact ⟨3, by decide, by dsimp; rwa [segment_symm ℝ]⟩
    · rintro ⟨e, he, hp⟩; fin_cases e
      · exact (he (by decide)).elim
      · exact Or.inl (Or.inl (Or.inl (Or.inl hp)))
      · dsimp at hp; rw [segment_symm ℝ] at hp; exact Or.inl (Or.inr (Or.inl hp))
      · dsimp at hp; rw [segment_symm ℝ] at hp; exact Or.inr hp
      · exact Or.inl (Or.inl (Or.inl (Or.inr hp)))
      · exact Or.inl (Or.inl (Or.inr hp))
      · dsimp at hp; rw [segment_symm ℝ] at hp; exact Or.inl (Or.inr (Or.inr hp))

/-- Conforming $2 \times 2$ square grid packing mesh on $\Omega = (0, 1)^2$ with $F = 4$ convex
square cells, $J = 4$ internal edges, and $8$ external boundary edges. -/
def fourCellSquareMesh : PolygonalPackingMesh (Fin 4) (Fin 12) where
  domain := unitSquareDomain
  domain_bounded := twoCellSquareMesh.domain_bounded
  numVertices := fun _ ↦ 4
  cellPolygon :=
    ![rectPolygon 0 2⁻¹ 0 2⁻¹, rectPolygon 2⁻¹ 1 0 2⁻¹,
      rectPolygon 0 2⁻¹ 2⁻¹ 1, rectPolygon 2⁻¹ 1 2⁻¹ 1]
  cell_strictlyPosConvex := by
    intro c; fin_cases c
    exacts [isStrictlyPosConvex_rectPolygon half_pos_real half_pos_real,
      isStrictlyPosConvex_rectPolygon half_lt_one_real half_pos_real,
      isStrictlyPosConvex_rectPolygon half_pos_real half_lt_one_real,
      isStrictlyPosConvex_rectPolygon half_lt_one_real half_lt_one_real]
  cellCenter := ![!₂[4⁻¹, 4⁻¹], !₂[3 / 4, 4⁻¹], !₂[4⁻¹, 3 / 4], !₂[3 / 4, 3 / 4]]
  cellCenter_mem_interior := by
    intro c; fin_cases c
    · dsimp; rw [interior_hull_rectPolygon half_pos_real half_pos_real]; simp; norm_num
    · dsimp; rw [interior_hull_rectPolygon half_lt_one_real half_pos_real]; simp; norm_num
    · dsimp; rw [interior_hull_rectPolygon half_pos_real half_lt_one_real]; simp; norm_num
    · dsimp; rw [interior_hull_rectPolygon half_lt_one_real half_lt_one_real]; simp; norm_num
  closure_domain_eq_iUnion := by
    rw [closure_unitSquareDomain]; ext p; rw [mem_iUnion, Set.mem_ofPred_eq]; constructor
    · rintro ⟨hx0, hx1, hy0, hy1⟩
      rcases le_total (p 0) 2⁻¹ with hx | hx <;> rcases le_total (p 1) 2⁻¹ with hy | hy
      · refine ⟨0, ?_⟩; dsimp; rw [hull_rectPolygon half_pos_real half_pos_real]
        exact ⟨hx0, hx, hy0, hy⟩
      · refine ⟨2, ?_⟩; dsimp; rw [hull_rectPolygon half_pos_real half_lt_one_real]
        exact ⟨hx0, hx, hy, hy1⟩
      · refine ⟨1, ?_⟩; dsimp; rw [hull_rectPolygon half_lt_one_real half_pos_real]
        exact ⟨hx, hx1, hy0, hy⟩
      · refine ⟨3, ?_⟩; dsimp; rw [hull_rectPolygon half_lt_one_real half_lt_one_real]
        exact ⟨hx, hx1, hy, hy1⟩
    · rintro ⟨c, hc⟩; fin_cases c
      · dsimp at hc; rw [hull_rectPolygon half_pos_real half_pos_real, Set.mem_ofPred_eq] at hc
        exact ⟨hc.1, by linarith [hc.2.1], hc.2.2.1, by linarith [hc.2.2.2]⟩
      · dsimp at hc; rw [hull_rectPolygon half_lt_one_real half_pos_real, Set.mem_ofPred_eq] at hc
        exact ⟨by linarith [hc.1], hc.2.1, hc.2.2.1, by linarith [hc.2.2.2]⟩
      · dsimp at hc; rw [hull_rectPolygon half_pos_real half_lt_one_real, Set.mem_ofPred_eq] at hc
        exact ⟨hc.1, by linarith [hc.2.1], by linarith [hc.2.2.1], hc.2.2.2⟩
      · dsimp at hc
        rw [hull_rectPolygon half_lt_one_real half_lt_one_real, Set.mem_ofPred_eq] at hc
        exact ⟨by linarith [hc.1], hc.2.1, by linarith [hc.2.2.1], hc.2.2.2⟩
  disjoint_interior_cells := by
    have hint : ∀ c : Fin 4, interior ((![rectPolygon 0 2⁻¹ 0 2⁻¹, rectPolygon 2⁻¹ 1 0 2⁻¹,
        rectPolygon 0 2⁻¹ 2⁻¹ 1, rectPolygon 2⁻¹ 1 2⁻¹ 1] c).hull ℝ) =
        match c with
        | 0 => {p | 0 < p 0 ∧ p 0 < 2⁻¹ ∧ 0 < p 1 ∧ p 1 < 2⁻¹}
        | 1 => {p | 2⁻¹ < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 2⁻¹}
        | 2 => {p | 0 < p 0 ∧ p 0 < 2⁻¹ ∧ 2⁻¹ < p 1 ∧ p 1 < 1}
        | 3 => {p | 2⁻¹ < p 0 ∧ p 0 < 1 ∧ 2⁻¹ < p 1 ∧ p 1 < 1} := by
      intro c; fin_cases c
      exacts [interior_hull_rectPolygon half_pos_real half_pos_real,
        interior_hull_rectPolygon half_lt_one_real half_pos_real,
        interior_hull_rectPolygon half_pos_real half_lt_one_real,
        interior_hull_rectPolygon half_lt_one_real half_lt_one_real]
    intro c₁ c₂ hne; rw [Set.disjoint_left]; intro p hp1 hp2
    rw [hint c₁] at hp1; rw [hint c₂] at hp2
    fin_cases c₁ <;> fin_cases c₂ <;> try exact hne rfl
    all_goals dsimp at hp1 hp2; linarith [hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2, hp2.1, hp2.2.1,
      hp2.2.2.1, hp2.2.2.2]
  edgeStart :=
    ![!₂[2⁻¹, 0], !₂[2⁻¹, 2⁻¹], !₂[0, 2⁻¹], !₂[2⁻¹, 2⁻¹],
      !₂[0, 0], !₂[0, 2⁻¹], !₂[2⁻¹, 0], !₂[1, 0], !₂[2⁻¹, 1], !₂[0, 1], !₂[1, 2⁻¹], !₂[1, 1]]
  edgeEnd :=
    ![!₂[2⁻¹, 2⁻¹], !₂[2⁻¹, 1], !₂[2⁻¹, 2⁻¹], !₂[1, 2⁻¹],
      !₂[2⁻¹, 0], !₂[0, 0], !₂[1, 0], !₂[1, 2⁻¹], !₂[0, 1], !₂[0, 2⁻¹], !₂[1, 1], !₂[2⁻¹, 1]]
  edge_ne := by
    intro e; fin_cases e <;>
      { intro heq; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq; simp at h0 h1 }
  interiorEdges := {0, 1, 2, 3}
  cellEdge := ![![4, 0, 2, 5], ![6, 7, 3, 0], ![2, 1, 8, 9], ![3, 10, 11, 1]]
  cellEdge_injective := by decide
  edgeSegment_cellEdge := by
    intro c i; fin_cases c <;> fin_cases i <;>
      { dsimp [Polygon.edgeSet, finRotate_apply, rectPolygon]
        rw [affineSegment_eq_segment]
        first | rfl | exact segment_symm ℝ _ _ }
  edgeNormal :=
    ![!₂[1, 0], !₂[1, 0], !₂[0, 1], !₂[0, 1],
      !₂[0, -1], !₂[-1, 0], !₂[0, -1], !₂[1, 0], !₂[0, 1], !₂[-1, 0], !₂[1, 0], !₂[0, 1]]
  norm_edgeNormal := by intro e; fin_cases e <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  minusCell := ![0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  plusCell := ![1, 3, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0]
  bdryCell := ![0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3]
  minusCell_ne_plusCell := by decide
  mem_cellEdge_interior_iff := by decide
  mem_cellEdge_bdry_iff := by decide
  outwardNormal_minusCell := by
    intro e he i hi
    have h00 := rectPolygon_outwardNormal half_pos_real half_pos_real
    have h10 := rectPolygon_outwardNormal half_lt_one_real half_pos_real
    have h01 := rectPolygon_outwardNormal half_pos_real half_lt_one_real
    fin_cases e
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim | exact h00.2.1
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim | exact h01.2.1
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim | exact h00.2.2.1
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim | exact h10.2.2.1
    all_goals exact (by revert he; decide : False).elim
  outwardNormal_plusCell := by
    intro e he i hi
    have h10 := rectPolygon_outwardNormal half_lt_one_real half_pos_real
    have h01 := rectPolygon_outwardNormal half_pos_real half_lt_one_real
    have h11 := rectPolygon_outwardNormal half_lt_one_real half_lt_one_real
    fin_cases e
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim |
        { dsimp; rw [h10.2.2.2]; ext k; fin_cases k <;> simp }
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim |
        { dsimp; rw [h11.2.2.2]; ext k; fin_cases k <;> simp }
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim |
        { dsimp; rw [h01.1]; ext k; fin_cases k <;> simp }
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim |
        { dsimp; rw [h11.1]; ext k; fin_cases k <;> simp }
    all_goals exact (by revert he; decide : False).elim
  outwardNormal_bdryCell := by
    intro e he i hi
    have h00 := rectPolygon_outwardNormal half_pos_real half_pos_real
    have h10 := rectPolygon_outwardNormal half_lt_one_real half_pos_real
    have h01 := rectPolygon_outwardNormal half_pos_real half_lt_one_real
    have h11 := rectPolygon_outwardNormal half_lt_one_real half_lt_one_real
    fin_cases e <;> try exact (he (by decide)).elim
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim | exact h00.1
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim | exact h00.2.2.2
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim | exact h10.1
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim | exact h10.2.1
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim | exact h01.2.2.1
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim | exact h01.2.2.2
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim | exact h11.2.1
    · fin_cases i <;> first | exact (by revert hi; decide : False).elim | exact h11.2.2.1
  frontier_domain_eq_biUnion := by
    rw [frontier_unitSquareDomain, boundary_rectPolygon_unitSquare, split_horiz_unit_segment 0,
      split_horiz_unit_segment 1, split_vert_unit_segment 1, split_vert_unit_segment 0]
    ext p; simp only [mem_union, mem_iUnion]; constructor
    · rintro ((((h4 | h6) | (h7 | h10)) | (h8 | h11)) | (h5 | h9))
      · exact ⟨4, by decide, h4⟩
      · exact ⟨6, by decide, h6⟩
      · exact ⟨7, by decide, h7⟩
      · exact ⟨10, by decide, h10⟩
      · exact ⟨8, by decide, by dsimp; rwa [segment_symm ℝ]⟩
      · exact ⟨11, by decide, by dsimp; rwa [segment_symm ℝ]⟩
      · exact ⟨5, by decide, by dsimp; rwa [segment_symm ℝ]⟩
      · exact ⟨9, by decide, by dsimp; rwa [segment_symm ℝ]⟩
    · rintro ⟨e, he, hp⟩; fin_cases e <;> try exact (he (by decide)).elim
      · exact Or.inl (Or.inl (Or.inl (Or.inl hp)))
      · dsimp at hp; rw [segment_symm ℝ] at hp; exact Or.inr (Or.inl hp)
      · exact Or.inl (Or.inl (Or.inl (Or.inr hp)))
      · exact Or.inl (Or.inl (Or.inr (Or.inl hp)))
      · dsimp at hp; rw [segment_symm ℝ] at hp; exact Or.inl (Or.inr (Or.inl hp))
      · dsimp at hp; rw [segment_symm ℝ] at hp; exact Or.inr (Or.inr hp)
      · exact Or.inl (Or.inl (Or.inr (Or.inr hp)))
      · dsimp at hp; rw [segment_symm ℝ] at hp; exact Or.inl (Or.inr (Or.inr hp))

/-- `fourCellSquareMesh` has $4$ internal edges. -/
@[simp, grind =] theorem card_interiorEdges_fourCellSquareMesh :
    fourCellSquareMesh.interiorEdges.card = 4 := by decide

/-- On the $2 \times 2$ four-cell square mesh ($F = 4$, $J = 4$), the simplified frictional
hyperstaticity index equals $3 > 0$. -/
@[simp, grind =] theorem hyperstaticityIndex_fourCellSquareMesh :
    hyperstaticityIndex 2 0 4 4 = 3 := by decide

/-- Positivity of the simplified frictional hyperstaticity index on the $4$-cell square mesh. -/
theorem hyperstaticityIndex_fourCellSquareMesh_pos : 0 < hyperstaticityIndex 2 0 4 4 := by decide

/-- On `fourCellSquareMesh`, the space of states of self-stress has dimension at least $2$. -/
theorem two_le_finrank_ker_internalEquilibriumMap_fourCellSquareMesh :
    2 ≤ finrank ℝ (LinearMap.ker (internalEquilibriumMap fourCellSquareMesh)) := by
  have h := le_finrank_ker_internalEquilibriumMap fourCellSquareMesh
  rw [card_interiorEdges_fourCellSquareMesh, Fintype.card_fin] at h; omega

end

end Papers.arxiv_2510_13021

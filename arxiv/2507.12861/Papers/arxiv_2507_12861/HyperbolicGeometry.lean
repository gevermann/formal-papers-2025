module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A note on helices in the
   Euclidean space and in the hyperbolic space", arXiv:2507.12861 (v1),
   https://arxiv.org/abs/2507.12861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Connection
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Hyperbolic Upper Half-Space Geometry, Frenet Apparatus, and Killing Vector Fields

This module sets up the Riemannian geometry of the upper half-space model `ℍ³` used in Section 3
of Rafael López, "A note on helices in the Euclidean space and in the hyperbolic space"
(`arXiv:2507.12861v1`), built directly on `TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`.

## Main declarations

* `Papers.arxiv_2507_12861.H3` and `Papers.arxiv_2507_12861.ModelH3`: the upper half-space
  manifold `ℍ³` and its Euclidean coordinate space `WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)`.
* `Papers.arxiv_2507_12861.coordX`, `coordY`, `coordZ`, `mkH3`, `mkModel`, `e1Model`,
  `e2Model`, `e3Model`: coordinate projections, constructors, and standard basis vectors.
* `Papers.arxiv_2507_12861.hypInner` and `hypNorm`: the hyperbolic inner product and norm in
  model coordinates, proved equal to the bundled Riemannian metric on `H3`.
* `Papers.arxiv_2507_12861.hypCovDerivAlong` and `hypAccel`: the Levi-Civita covariant
  derivative along a curve (`\eqref{r}`) and covariant acceleration, linked to
  `CovariantDerivative.alongCurve`, `CovariantDerivative.acceleration`,
  `TauCeti.Manifold.IsGeodesicCurveOn`, `TauCeti.Manifold.IsGeodesicCurve`, and metric
  compatibility (`hasDerivAt_hypInner_along`).
* `Papers.arxiv_2507_12861.hypCross`, `hypCurvature`, `hypNormal`, `hypBinormal`, `hypTorsion`:
  the hyperbolic cross product and Frenet–Serret apparatus along unit-speed curves.
* `Papers.arxiv_2507_12861.hypFieldV`, `hypFieldW`, `hypFieldP`, `hypFieldQ`: the Killing vector
  fields `x ∂_x + y ∂_y + z ∂_z`, `-y ∂_x + x ∂_y`, `∂_x`, and `∂_y`, together with proofs of
  `TauCeti.Manifold.IsKillingField`.
* `Papers.arxiv_2507_12861.IsHypGeneralHelixOn`, `IsGeodesicInImplicitSurfaceOn`, and
  `isGeodesicInImplicitSurfaceOn_iff_orthogonal`: predicates for general helices with a given
  axis field and geodesics in implicitly defined surfaces.

## Source correspondence

* Section 3, metric and Levi-Civita connection formula (`\eqref{r}`), Killing
  vector fields, Frenet–Serret equations, and normal-gradient criterion for geodesics in
  implicit surfaces of `helix-space-for-arxiv.tex`
  (`arXiv:2507.12861v1`).

## Formalization notes

* On line 208 of `helix-space-for-arxiv.tex` (`arXiv:2507.12861v1`), the third Frenet–Serret
  equation is printed as `∇_T B = -τ B`; `hypCovDerivAlong_binormal_eq` establishes the true
  identity `∇_T B = -τ N` (separated along `hypRotHelix 1 1 (π / 4)` in `HyperbolicBoyadzhiev`).
-/

public section

open Bundle CovariantDerivative Manifold Set VectorField
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2507_12861

/-! ### Upper half-space coordinates and constructors -/

/-- The upper half-space model `ℍ³ = {(x, y, z) ∈ ℝ³ : z > 0}` with its hyperbolic metric. -/
abbrev H3 := TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))

/-- The Euclidean coordinate model `ℝ² × ℝ` of `H3`. -/
abbrev ModelH3 := WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)

/-- First Cartesian coordinate `x` of a point in `H3`. -/
def coordX (p : H3) : ℝ := (p : ModelH3).fst 0

/-- Second Cartesian coordinate `y` of a point in `H3`. -/
def coordY (p : H3) : ℝ := (p : ModelH3).fst 1

/-- Vertical height coordinate `z > 0` of a point in `H3`. -/
def coordZ (p : H3) : ℝ := TauCeti.UpperHalfSpace.height p

/-- The height coordinate `coordZ p` is strictly positive for every `p : H3`. -/
theorem coordZ_pos (p : H3) : 0 < coordZ p := TauCeti.UpperHalfSpace.height_pos p

/-- The height coordinate `coordZ p` is nonzero for every `p : H3`. -/
theorem coordZ_ne_zero (p : H3) : coordZ p ≠ 0 := (coordZ_pos p).ne'

/-- Construct a point of `H3` from coordinates `(x, y, z)` with `0 < z`. -/
def mkH3 (x y z : ℝ) (hz : 0 < z) : H3 :=
  TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (WithLp.toLp 2 ![x, y], z)) hz

/-- Construct a vector `(vx, vy, vz)` in the Euclidean coordinate model `ModelH3`. -/
def mkModel (vx vy vz : ℝ) : ModelH3 :=
  WithLp.toLp 2 (WithLp.toLp 2 ![vx, vy], vz)

/-- First standard basis vector `e₁ = (1, 0, 0)` of `ModelH3`. -/
def e1Model : ModelH3 := mkModel 1 0 0

/-- Second standard basis vector `e₂ = (0, 1, 0)` of `ModelH3`. -/
def e2Model : ModelH3 := mkModel 0 1 0

/-- Third standard basis vector `e₃ = (0, 0, 1)` of `ModelH3`. -/
def e3Model : ModelH3 := mkModel 0 0 1

@[simp] theorem fst_mkModel_zero (vx vy vz : ℝ) : (mkModel vx vy vz).fst 0 = vx := (rfl)
@[simp] theorem fst_mkModel_one (vx vy vz : ℝ) : (mkModel vx vy vz).fst 1 = vy := (rfl)
@[simp] theorem snd_mkModel (vx vy vz : ℝ) : (mkModel vx vy vz).snd = vz := (rfl)

@[simp] theorem coe_mkH3 (x y z : ℝ) (hz : 0 < z) : (mkH3 x y z hz : ModelH3) = mkModel x y z :=
  TauCeti.UpperHalfSpace.coe_mk (mkModel x y z) hz

@[simp] theorem coordX_mkH3 (x y z : ℝ) (hz : 0 < z) : coordX (mkH3 x y z hz) = x := by
  simp [coordX]

@[simp] theorem coordY_mkH3 (x y z : ℝ) (hz : 0 < z) : coordY (mkH3 x y z hz) = y := by
  simp [coordY]

@[simp] theorem coordZ_mkH3 (x y z : ℝ) (hz : 0 < z) : coordZ (mkH3 x y z hz) = z := by
  rw [coordZ, ← TauCeti.UpperHalfSpace.snd_coe, coe_mkH3, snd_mkModel]

theorem snd_coe_eq_coordZ (p : H3) : (p : ModelH3).snd = coordZ p :=
  TauCeti.UpperHalfSpace.snd_coe p

@[simp] theorem fst_e1Model_zero : e1Model.fst 0 = 1 := (rfl)
@[simp] theorem fst_e1Model_one : e1Model.fst 1 = 0 := (rfl)
@[simp] theorem snd_e1Model : e1Model.snd = 0 := (rfl)
@[simp] theorem fst_e2Model_zero : e2Model.fst 0 = 0 := (rfl)
@[simp] theorem fst_e2Model_one : e2Model.fst 1 = 1 := (rfl)
@[simp] theorem snd_e2Model : e2Model.snd = 0 := (rfl)
@[simp] theorem fst_e3Model_zero : e3Model.fst 0 = 0 := (rfl)
@[simp] theorem fst_e3Model_one : e3Model.fst 1 = 0 := (rfl)
@[simp] theorem snd_e3Model : e3Model.snd = 1 := (rfl)

/-- Extensionality for vectors in `ModelH3` via their three Cartesian coordinates. -/
theorem ext_model {u v : ModelH3} (hx : u.fst 0 = v.fst 0) (hy : u.fst 1 = v.fst 1)
    (hz : u.snd = v.snd) : u = v := by
  apply (WithLp.ext_iff 2).2
  refine Prod.ext ?_ hz
  ext i
  fin_cases i
  · exact hx
  · exact hy

/-- Extensionality for points in `H3` via `coordX`, `coordY`, and `coordZ`. -/
theorem ext_h3 {p q : H3} (hx : coordX p = coordX q) (hy : coordY p = coordY q)
    (hz : coordZ p = coordZ q) : p = q :=
  TauCeti.UpperHalfSpace.ext (ext_model hx hy (by simp only [snd_coe_eq_coordZ, hz]))

@[simp]
theorem mkModel_self (v : ModelH3) : mkModel (v.fst 0) (v.fst 1) v.snd = v :=
  ext_model rfl rfl rfl

@[simp]
theorem mkModel_coord (p : H3) : mkModel (coordX p) (coordY p) (coordZ p) = (p : ModelH3) :=
  ext_model rfl rfl (by simp only [snd_mkModel, snd_coe_eq_coordZ])

theorem e3Model_eq_toLp : e3Model = WithLp.toLp 2 (0, 1) :=
  ext_model (by simp) (by simp) (by simp)

@[simp]
theorem mkModel_zero : mkModel 0 0 0 = 0 :=
  ext_model (by simp) (by simp) (by simp)

@[simp]
theorem mkModel_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    mkModel x₁ y₁ z₁ + mkModel x₂ y₂ z₂ = mkModel (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) :=
  ext_model (by simp) (by simp) (by simp)

@[simp]
theorem mkModel_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    mkModel x₁ y₁ z₁ - mkModel x₂ y₂ z₂ = mkModel (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) :=
  ext_model (by simp) (by simp) (by simp)

@[simp]
theorem mkModel_neg (x y z : ℝ) : -mkModel x y z = mkModel (-x) (-y) (-z) :=
  ext_model (by simp) (by simp) (by simp)

@[simp]
theorem mkModel_smul (c x y z : ℝ) : c • mkModel x y z = mkModel (c * x) (c * y) (c * z) :=
  ext_model (by simp) (by simp) (by simp)

/-- Euclidean inner product in `ModelH3` expanded in Cartesian coordinates. -/
theorem inner_model_eq (u v : ModelH3) :
    ⟪u, v⟫ = u.fst 0 * v.fst 0 + u.fst 1 * v.fst 1 + u.snd * v.snd := by
  rw [WithLp.prod_inner_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp
  ring

theorem inner_mkModel (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪mkModel x₁ y₁ z₁, mkModel x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [inner_model_eq]
  simp

theorem inner_e1Model_right (u : ModelH3) : ⟪u, e1Model⟫ = u.fst 0 := by
  rw [inner_model_eq]
  simp

theorem inner_e1Model_left (u : ModelH3) : ⟪e1Model, u⟫ = u.fst 0 := by
  rw [inner_model_eq]
  simp

theorem inner_e2Model_right (u : ModelH3) : ⟪u, e2Model⟫ = u.fst 1 := by
  rw [inner_model_eq]
  simp

theorem inner_e2Model_left (u : ModelH3) : ⟪e2Model, u⟫ = u.fst 1 := by
  rw [inner_model_eq]
  simp

theorem inner_e3Model_right (u : ModelH3) : ⟪u, e3Model⟫ = u.snd := by
  rw [inner_model_eq]
  simp

theorem inner_e3Model_left (u : ModelH3) : ⟪e3Model, u⟫ = u.snd := by
  rw [inner_model_eq]
  simp

/-! ### Hyperbolic metric in model coordinates -/

/-- The hyperbolic inner product `⟪u, v⟫ / z(p)²` on `ModelH3` at `p : H3`. -/
def hypInner (p : H3) (u v : ModelH3) : ℝ := ⟪u, v⟫ / coordZ p ^ 2

/-- The hyperbolic norm `‖u‖ / z(p)` on `ModelH3` at `p : H3`. -/
def hypNorm (p : H3) (u : ModelH3) : ℝ := ‖u‖ / coordZ p

theorem hypInner_def (p : H3) (u v : ModelH3) : hypInner p u v = ⟪u, v⟫ / coordZ p ^ 2 := (rfl)

theorem hypNorm_def (p : H3) (u : ModelH3) : hypNorm p u = ‖u‖ / coordZ p := (rfl)

/-- `hypInner` agrees with the bundled Riemannian inner product on `TangentSpace` of `H3`. -/
theorem hypInner_eq_inner (p : H3) (u v : TangentSpace 𝓘(ℝ, ModelH3) p) :
    hypInner p (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p u)
      (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p v) = inner ℝ u v := by
  rw [hypInner_def, coordZ, TauCeti.UpperHalfSpace.inner_def]

/-- `hypNorm` agrees with the bundled Riemannian norm on `TangentSpace` of `H3`. -/
theorem hypNorm_eq_norm (p : H3) (u : TangentSpace 𝓘(ℝ, ModelH3) p) :
    hypNorm p (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p u) = ‖u‖ := by
  rw [hypNorm_def, coordZ, TauCeti.UpperHalfSpace.norm_def]

@[simp]
theorem hypInner_self (p : H3) (u : ModelH3) : hypInner p u u = hypNorm p u ^ 2 := by
  rw [hypInner_def, hypNorm_def, real_inner_self_eq_norm_sq, div_pow]

theorem hypNorm_nonneg (p : H3) (u : ModelH3) : 0 ≤ hypNorm p u :=
  div_nonneg (norm_nonneg u) (coordZ_pos p).le

@[simp]
theorem hypNorm_eq_zero (p : H3) (u : ModelH3) : hypNorm p u = 0 ↔ u = 0 := by
  rw [hypNorm_def, div_eq_zero_iff, norm_eq_zero]
  exact or_iff_left (coordZ_ne_zero p)

theorem hypNorm_pos_iff (p : H3) (u : ModelH3) : 0 < hypNorm p u ↔ u ≠ 0 := by
  rw [hypNorm_def, div_pos_iff_of_pos_right (coordZ_pos p), norm_pos_iff]

@[simp]
theorem hypNorm_smul (p : H3) (c : ℝ) (u : ModelH3) : hypNorm p (c • u) = |c| * hypNorm p u := by
  rw [hypNorm_def, hypNorm_def, norm_smul, Real.norm_eq_abs, mul_div_assoc]

theorem hypInner_comm (p : H3) (u v : ModelH3) : hypInner p u v = hypInner p v u := by
  rw [hypInner_def, hypInner_def, real_inner_comm]

@[simp]
theorem hypInner_zero_left (p : H3) (u : ModelH3) : hypInner p 0 u = 0 := by
  simp [hypInner_def]

@[simp]
theorem hypInner_zero_right (p : H3) (u : ModelH3) : hypInner p u 0 = 0 := by
  simp [hypInner_def]

theorem hypInner_add_left (p : H3) (u v w : ModelH3) :
    hypInner p (u + v) w = hypInner p u w + hypInner p v w := by
  rw [hypInner_def, hypInner_def, hypInner_def, inner_add_left, add_div]

theorem hypInner_add_right (p : H3) (u v w : ModelH3) :
    hypInner p u (v + w) = hypInner p u v + hypInner p u w := by
  rw [hypInner_def, hypInner_def, hypInner_def, inner_add_right, add_div]

theorem hypInner_sub_left (p : H3) (u v w : ModelH3) :
    hypInner p (u - v) w = hypInner p u w - hypInner p v w := by
  rw [hypInner_def, hypInner_def, hypInner_def, inner_sub_left, sub_div]

theorem hypInner_sub_right (p : H3) (u v w : ModelH3) :
    hypInner p u (v - w) = hypInner p u v - hypInner p u w := by
  rw [hypInner_def, hypInner_def, hypInner_def, inner_sub_right, sub_div]

theorem hypInner_neg_left (p : H3) (u v : ModelH3) : hypInner p (-u) v = -hypInner p u v := by
  rw [hypInner_def, hypInner_def, inner_neg_left, neg_div]

theorem hypInner_neg_right (p : H3) (u v : ModelH3) : hypInner p u (-v) = -hypInner p u v := by
  rw [hypInner_def, hypInner_def, inner_neg_right, neg_div]

theorem hypInner_smul_left (p : H3) (c : ℝ) (u v : ModelH3) :
    hypInner p (c • u) v = c * hypInner p u v := by
  rw [hypInner_def, hypInner_def, real_inner_smul_left, mul_div_assoc]

theorem hypInner_smul_right (p : H3) (c : ℝ) (u v : ModelH3) :
    hypInner p u (c • v) = c * hypInner p u v := by
  rw [hypInner_def, hypInner_def, real_inner_smul_right, mul_div_assoc]

/-! ### Levi-Civita covariant derivative along a curve and acceleration -/

/-- The Levi-Civita covariant derivative `∇_{γ'} Y` along a curve `γ : ℝ → H3` in upper
half-space coordinates (`\eqref{r}`). -/
def hypCovDerivAlong (γ : ℝ → H3) (Y : ℝ → ModelH3) (s : ℝ) : ModelH3 :=
  deriv Y s - (deriv (coordZ ∘ γ) s / coordZ (γ s)) • Y s -
    ((Y s).snd / coordZ (γ s)) • deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s +
    (⟪deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s, Y s⟫ / coordZ (γ s)) • e3Model

/-- The hyperbolic covariant acceleration `∇_{γ'} γ'` of a curve `γ : ℝ → H3`. -/
def hypAccel (γ : ℝ → H3) (s : ℝ) : ModelH3 :=
  hypCovDerivAlong γ (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) s

theorem hypCovDerivAlong_def (γ : ℝ → H3) (Y : ℝ → ModelH3) (s : ℝ) :
    hypCovDerivAlong γ Y s =
      deriv Y s - (deriv (coordZ ∘ γ) s / coordZ (γ s)) • Y s -
        ((Y s).snd / coordZ (γ s)) • deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s +
        (⟪deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s, Y s⟫ / coordZ (γ s)) • e3Model :=
  (rfl)

theorem hypAccel_def (γ : ℝ → H3) (s : ℝ) :
    hypAccel γ s = hypCovDerivAlong γ (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) s :=
  (rfl)

private theorem coordZ_comp_eq (γ : ℝ → H3) :
    coordZ ∘ γ =
      (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) ∘ (TauCeti.UpperHalfSpace.coe ∘ γ) := by
  ext t
  simp [coordZ]

private theorem tangentSpaceCastModel_symmL_self (x : H3) (w : ModelH3) :
    tangentSpaceCastModel 𝓘(ℝ, ModelH3) x
      ((trivializationAt ModelH3 (TangentSpace 𝓘(ℝ, ModelH3)) x).symmL ℝ x w) = w := by
  have hx : x ∈ (trivializationAt ModelH3 (TangentSpace 𝓘(ℝ, ModelH3)) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt ModelH3 (TangentSpace 𝓘(ℝ, ModelH3)) x
  rw [← TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self x
    ((trivializationAt ModelH3 (TangentSpace 𝓘(ℝ, ModelH3)) x).symmL ℝ x w)]
  exact (trivializationAt ModelH3 (TangentSpace 𝓘(ℝ, ModelH3)) x).continuousLinearMapAt_symmL
    hx w

/-- `hypCovDerivAlong` agrees with the bundled Riemannian covariant derivative along a curve
`CovariantDerivative.alongCurve` of the Levi-Civita connection on `H3`. -/
theorem hypCovDerivAlong_eq_tangentSpaceCastModel_alongCurve {γ : ℝ → H3} {Y : ℝ → ModelH3}
    {s : ℝ} (hγ : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s) :
    hypCovDerivAlong γ Y s =
      tangentSpaceCastModel 𝓘(ℝ, ModelH3) (γ s)
        (CovariantDerivative.alongCurve
          (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ModelH3) H3) γ
          (fun t ↦ (tangentSpaceCastModel 𝓘(ℝ, ModelH3) (γ t)).symm (Y t)) s) := by
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ModelH3) H3
  let V : ∀ t, TangentSpace 𝓘(ℝ, ModelH3) (γ t) :=
    fun t ↦ (tangentSpaceCastModel 𝓘(ℝ, ModelH3) (γ t)).symm (Y t)
  let e := trivializationAt ModelH3 (TangentSpace 𝓘(ℝ, ModelH3)) (γ s)
  have hx : γ s ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt ModelH3 (TangentSpace 𝓘(ℝ, ModelH3)) (γ s)
  have hchart : extChartAt 𝓘(ℝ, ModelH3) (γ s) ∘ γ = TauCeti.UpperHalfSpace.coe ∘ γ := by
    ext t
    exact TauCeti.UpperHalfSpace.chartAt_apply (γ s) (γ t)
  have hγ_cont : ContinuousAt γ s := by
    let φ := chartAt ModelH3 (γ s)
    have hφ_eq : φ ∘ γ = TauCeti.UpperHalfSpace.coe ∘ γ := hchart
    have hφγ : ContinuousAt (φ ∘ γ) s := by
      rw [hφ_eq]
      exact hγ.continuousAt
    have hsymm : ContinuousAt (φ.symm ∘ (φ ∘ γ)) s :=
      ContinuousAt.comp (g := φ.symm) (f := φ ∘ γ)
        (φ.continuousAt_symm (φ.map_source (mem_chart_source ModelH3 (γ s)))) hφγ
    refine hsymm.congr ?_
    filter_upwards [hφγ.eventually
      (φ.open_target.mem_nhds (φ.map_source (mem_chart_source ModelH3 (γ s))))] with t ht
    have h1 : φ (φ.symm (φ (γ t))) = φ (γ t) := φ.right_inv ht
    exact TauCeti.UpperHalfSpace.coe_injective
      (by simpa only [Function.comp_apply, φ, TauCeti.UpperHalfSpace.chartAt_apply] using h1)
  have hread_id {y : H3} (hy : y ∈ e.baseSet) (u : ModelH3) :
      e.continuousLinearMapAt ℝ y ((tangentSpaceCastModel 𝓘(ℝ, ModelH3) y).symm u) = u := by
    let ey := trivializationAt ModelH3 (TangentSpace 𝓘(ℝ, ModelH3)) y
    have hy_self : y ∈ ey.baseSet :=
      FiberBundle.mem_baseSet_trivializationAt ModelH3 (TangentSpace 𝓘(ℝ, ModelH3)) y
    have hsymm_y : (tangentSpaceCastModel 𝓘(ℝ, ModelH3) y).symm u = ey.symmL ℝ y u := by
      apply (tangentSpaceCastModel 𝓘(ℝ, ModelH3) y).injective
      rw [(tangentSpaceCastModel 𝓘(ℝ, ModelH3) y).apply_symm_apply,
        tangentSpaceCastModel_symmL_self]
    rw [hsymm_y,
      TauCeti.Manifold.continuousLinearMapAt_symmL_coordChange (I := 𝓘(ℝ, ModelH3))
        (H := ModelH3) (M := H3) (x := y) (x₀ := γ s) (y := y) hy_self hy u]
    have hy_src : y ∈ (extChartAt 𝓘(ℝ, ModelH3) y).source :=
      mem_extChartAt_source (I := 𝓘(ℝ, ModelH3)) y
    have hy_tgt : extChartAt 𝓘(ℝ, ModelH3) y y ∈ (extChartAt 𝓘(ℝ, ModelH3) y).target :=
      (extChartAt 𝓘(ℝ, ModelH3) y).map_source hy_src
    have hev_id : extChartAt 𝓘(ℝ, ModelH3) (γ s) ∘ (extChartAt 𝓘(ℝ, ModelH3) y).symm =ᶠ[
        𝓝 (extChartAt 𝓘(ℝ, ModelH3) y y)] id := by
      filter_upwards [(isOpen_extChartAt_target y).mem_nhds hy_tgt] with z hz
      simp only [Function.comp_apply, id_eq]
      have h1 : extChartAt 𝓘(ℝ, ModelH3) (γ s) ((extChartAt 𝓘(ℝ, ModelH3) y).symm z) =
          extChartAt 𝓘(ℝ, ModelH3) y ((extChartAt 𝓘(ℝ, ModelH3) y).symm z) :=
        (TauCeti.UpperHalfSpace.chartAt_apply (γ s) _).trans
          (TauCeti.UpperHalfSpace.chartAt_apply y _).symm
      rw [h1, (extChartAt 𝓘(ℝ, ModelH3) y).right_inv hz]
    rw [tangentCoordChange_def, ContinuousLinearMap.coe_mk', ModelWithCorners.range_eq_univ,
      fderivWithin_univ, hev_id.fderiv_eq, fderiv_id]
    simp
  have hcoord_s : TauCeti.Manifold.sectionCoord ℝ (F := ModelH3) γ V (γ s) s = Y s := by
    rw [TauCeti.Manifold.sectionCoord_apply]
    exact hread_id hx (Y s)
  have hcoord_ev : TauCeti.Manifold.sectionCoord ℝ (F := ModelH3) γ V (γ s) =ᶠ[𝓝 s] Y := by
    filter_upwards [hγ_cont.eventually (e.open_baseSet.mem_nhds hx)] with t ht
    rw [TauCeti.Manifold.sectionCoord_apply]
    exact hread_id ht (Y t)
  have halong : CovariantDerivative.alongCurve cov γ V s =
      e.symmL ℝ (γ s)
        (deriv Y s +
          TauCeti.Manifold.christoffelMap (Module.finBasis ℝ ModelH3)
            (cov.isCovariantDerivativeOn (s := e.baseSet)) (γ s) (Y s)
            (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s)) := by
    rw [CovariantDerivative.alongCurve_apply, CovariantDerivative.alongCurveInChartWithin_apply,
      derivWithin_univ, derivWithin_univ, hcoord_ev.deriv_eq, hcoord_s, hchart]
  rw [halong, tangentSpaceCastModel_symmL_self,
    TauCeti.UpperHalfSpace.christoffelMap_leviCivitaConnection_apply]
  have hz_deriv : deriv (coordZ ∘ γ) s = (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s).snd := by
    rw [coordZ_comp_eq]
    exact ((WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.comp_hasDerivAt s
      hγ.hasDerivAt).deriv
  set u := deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s
  set z := coordZ (γ s)
  have hz_eq' : TauCeti.UpperHalfSpace.height (γ s) = z := rfl
  rw [hypCovDerivAlong_def, hz_deriv, hz_eq', ← e3Model_eq_toLp]
  simp only [div_eq_inv_mul, smul_sub, smul_smul]
  abel

private theorem hypAccel_eq_tangentSpaceCastModel_acceleration_of_isOpen {γ : ℝ → H3}
    {I : Set ℝ} (hI : IsOpen I) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) 2 γ I)
    {s : ℝ} (hs : s ∈ I) :
    hypAccel γ s =
      tangentSpaceCastModel 𝓘(ℝ, ModelH3) (γ s)
        (CovariantDerivative.acceleration
          (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ModelH3) H3) γ s) := by
  have hcoe_md : ContMDiff 𝓘(ℝ, ModelH3) 𝓘(ℝ, ModelH3) 2 TauCeti.UpperHalfSpace.coe :=
    TauCeti.UpperHalfSpace.contMDiff_coe.of_le (show (2 : ℕ∞ω) ≤ ω from le_top)
  have hcd : ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) I :=
    contMDiffOn_iff_contDiffOn.1 (hcoe_md.comp_contMDiffOn hγ)
  have hcoe_diff : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s :=
    (hcd.differentiableOn (by norm_num) s hs).differentiableAt (hI.mem_nhds hs)
  rw [hypAccel_def, hypCovDerivAlong_eq_tangentSpaceCastModel_alongCurve hcoe_diff,
    CovariantDerivative.acceleration_def]
  congr 1
  refine CovariantDerivative.alongCurve_congr
    (cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ModelH3) H3) (γ := γ)
    (V := fun t ↦ (tangentSpaceCastModel 𝓘(ℝ, ModelH3) (γ t)).symm
      (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t))
    (W := TauCeti.Manifold.curveVelocity 𝓘(ℝ, ModelH3) γ) (t := s) ?_
  filter_upwards [hI.mem_nhds hs] with t ht
  apply (tangentSpaceCastModel 𝓘(ℝ, ModelH3) (γ t)).injective
  have hchart_t : extChartAt 𝓘(ℝ, ModelH3) (γ t) ∘ γ = TauCeti.UpperHalfSpace.coe ∘ γ := by
    ext r
    exact TauCeti.UpperHalfSpace.chartAt_apply (γ t) (γ r)
  have hmd_t : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) γ t :=
    ((hγ t ht).mdifferentiableWithinAt (by simp)).mdifferentiableAt (hI.mem_nhds ht)
  have hvel := (TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd_t)).deriv
  rw [hchart_t] at hvel
  rw [(tangentSpaceCastModel 𝓘(ℝ, ModelH3) (γ t)).apply_symm_apply, hvel,
    ← TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self (γ t)
      (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ModelH3) γ t),
    TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source ModelH3 (γ t)),
    mfderiv_extChartAt_self]
  rfl

/-- `hypAccel` agrees with the bundled Riemannian covariant acceleration
`CovariantDerivative.acceleration` of the Levi-Civita connection on `H3`. -/
theorem hypAccel_eq_tangentSpaceCastModel_acceleration {γ : ℝ → H3}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) 2 γ) (s : ℝ) :
    hypAccel γ s =
      tangentSpaceCastModel 𝓘(ℝ, ModelH3) (γ s)
        (CovariantDerivative.acceleration
          (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ModelH3) H3) γ s) :=
  hypAccel_eq_tangentSpaceCastModel_acceleration_of_isOpen isOpen_univ hγ.contMDiffOn (mem_univ s)

/-- On an open interval `I`, a curve `γ : ℝ → H3` is a Riemannian geodesic
(`TauCeti.Manifold.IsGeodesicCurveOn`) if and only if it is `C²` on `I` and has zero hyperbolic
covariant acceleration `hypAccel γ s = 0` on `I`. -/
theorem isGeodesicCurveOn_iff_hypAccel_eq_zero {γ : ℝ → H3} {I : Set ℝ} (hI : IsOpen I) :
    TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, ModelH3) γ I ↔
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) 2 γ I ∧ ∀ s ∈ I, hypAccel γ s = 0 := by
  rw [TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen hI]
  refine and_congr_right fun hγ ↦ ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · rw [hypAccel_eq_tangentSpaceCastModel_acceleration_of_isOpen hI hγ hs, h s hs, map_zero]
  · have h0 := h s hs
    rw [hypAccel_eq_tangentSpaceCastModel_acceleration_of_isOpen hI hγ hs,
      map_eq_zero_iff _ (tangentSpaceCastModel 𝓘(ℝ, ModelH3) (γ s)).injective] at h0
    exact h0

/-- A global curve `γ : ℝ → H3` is a Riemannian geodesic (`TauCeti.Manifold.IsGeodesicCurve`) if
and only if it is `C²` and has zero hyperbolic covariant acceleration `hypAccel γ s = 0`
everywhere. -/
theorem isGeodesicCurve_iff_hypAccel_eq_zero {γ : ℝ → H3} :
    TauCeti.Manifold.IsGeodesicCurve 𝓘(ℝ, ModelH3) γ ↔
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) 2 γ ∧ ∀ s : ℝ, hypAccel γ s = 0 := by
  rw [← TauCeti.Manifold.isGeodesicCurveOn_univ,
    isGeodesicCurveOn_iff_hypAccel_eq_zero isOpen_univ, contMDiffOn_univ]
  simp

/-- Metric compatibility of `hypCovDerivAlong` along any differentiable curve:
`(d/dt) hypInner (γ t) (X t) (Y t) =
  hypInner (γ s) (∇_{γ'} X) (Y s) + hypInner (γ s) (X s) (∇_{γ'} Y)`. -/
theorem hasDerivAt_hypInner_along {γ : ℝ → H3} {X Y : ℝ → ModelH3} {s : ℝ}
    (hγ : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s)
    (hX : DifferentiableAt ℝ X s) (hY : DifferentiableAt ℝ Y s) :
    HasDerivAt (fun t ↦ hypInner (γ t) (X t) (Y t))
      (hypInner (γ s) (hypCovDerivAlong γ X s) (Y s) +
        hypInner (γ s) (X s) (hypCovDerivAlong γ Y s)) s := by
  have hz_has : HasDerivAt (coordZ ∘ γ) (deriv (coordZ ∘ γ) s) s := by
    have hd : DifferentiableAt ℝ (coordZ ∘ γ) s := by
      rw [coordZ_comp_eq]
      exact (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).differentiableAt.comp s hγ
    exact hd.hasDerivAt
  have hinner := hX.hasDerivAt.inner ℝ hY.hasDerivAt
  have hz2 := hz_has.mul hz_has
  have hquot := hinner.div hz2 (mul_ne_zero (coordZ_ne_zero (γ s)) (coordZ_ne_zero (γ s)))
  have hquot' : HasDerivAt (fun t ↦ hypInner (γ t) (X t) (Y t))
      (((⟪X s, deriv Y s⟫ + ⟪deriv X s, Y s⟫) * (coordZ (γ s) * coordZ (γ s)) -
          ⟪X s, Y s⟫ * (deriv (coordZ ∘ γ) s * coordZ (γ s) +
            coordZ (γ s) * deriv (coordZ ∘ γ) s)) /
        (coordZ (γ s) * coordZ (γ s)) ^ 2) s := by
    refine (hquot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp only [hypInner_def, pow_two, Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    · simp only [Pi.mul_apply, Function.comp_apply, pow_two]
  refine hquot'.congr_deriv ?_
  have hz_ne : coordZ (γ s) ≠ 0 := coordZ_ne_zero (γ s)
  simp only [hypInner_def, hypCovDerivAlong_def, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_e3Model_left, inner_e3Model_right]
  rw [real_inner_comm (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) (X s)]
  field_simp [hz_ne]
  ring

/-! ### Hyperbolic cross product and Frenet–Serret apparatus -/

/-- The hyperbolic cross product `(u ×ₑ v) / z(p)` on `ModelH3` at `p : H3`, preserving
`hypInner p`-orthonormality. -/
def hypCross (p : H3) (u v : ModelH3) : ModelH3 :=
  (coordZ p)⁻¹ •
    mkModel (u.fst 1 * v.snd - u.snd * v.fst 1)
      (u.snd * v.fst 0 - u.fst 0 * v.snd)
      (u.fst 0 * v.fst 1 - u.fst 1 * v.fst 0)

theorem hypCross_def (p : H3) (u v : ModelH3) :
    hypCross p u v =
      (coordZ p)⁻¹ •
        mkModel (u.fst 1 * v.snd - u.snd * v.fst 1)
          (u.snd * v.fst 0 - u.fst 0 * v.snd)
          (u.fst 0 * v.fst 1 - u.fst 1 * v.fst 0) :=
  (rfl)

@[simp]
theorem hypCross_self (p : H3) (u : ModelH3) : hypCross p u u = 0 := by
  apply ext_model <;>
    simp only [hypCross_def, fst_mkModel_zero, fst_mkModel_one, snd_mkModel,
      WithLp.zero_fst, WithLp.zero_snd, PiLp.zero_apply, WithLp.smul_fst, WithLp.smul_snd,
      PiLp.smul_apply, smul_eq_mul] <;>
    ring

theorem hypCross_antisymm (p : H3) (u v : ModelH3) : hypCross p v u = -hypCross p u v := by
  apply ext_model <;> simp [hypCross_def] <;> ring

theorem hypCross_add_left (p : H3) (u v w : ModelH3) :
    hypCross p (u + v) w = hypCross p u w + hypCross p v w := by
  apply ext_model <;> simp [hypCross_def] <;> ring

theorem hypCross_add_right (p : H3) (u v w : ModelH3) :
    hypCross p u (v + w) = hypCross p u v + hypCross p u w := by
  apply ext_model <;> simp [hypCross_def] <;> ring

theorem hypCross_smul_left (p : H3) (c : ℝ) (u v : ModelH3) :
    hypCross p (c • u) v = c • hypCross p u v := by
  apply ext_model <;> simp [hypCross_def] <;> ring

theorem hypCross_smul_right (p : H3) (c : ℝ) (u v : ModelH3) :
    hypCross p u (c • v) = c • hypCross p u v := by
  apply ext_model <;> simp [hypCross_def] <;> ring

theorem hypInner_hypCross_left (p : H3) (u v : ModelH3) :
    hypInner p (hypCross p u v) u = 0 := by
  simp only [hypInner_def, hypCross_def, inner_model_eq, real_inner_smul_left,
    fst_mkModel_zero, fst_mkModel_one, snd_mkModel, div_eq_zero_iff]
  left
  ring

theorem hypInner_hypCross_right (p : H3) (u v : ModelH3) :
    hypInner p (hypCross p u v) v = 0 := by
  simp only [hypInner_def, hypCross_def, inner_model_eq, real_inner_smul_left,
    fst_mkModel_zero, fst_mkModel_one, snd_mkModel, div_eq_zero_iff]
  left
  ring

/-- Lagrange's identity for the hyperbolic cross product:
`hypInner p (u ×_H v) (u ×_H v) = hypInner p u u * hypInner p v v - hypInner p u v ^ 2`. -/
theorem hypInner_hypCross_self (p : H3) (u v : ModelH3) :
    hypInner p (hypCross p u v) (hypCross p u v) =
      hypInner p u u * hypInner p v v - hypInner p u v ^ 2 := by
  have hz : coordZ p ≠ 0 := coordZ_ne_zero p
  simp only [hypInner_def, hypCross_def, real_inner_smul_left, real_inner_smul_right,
    inner_model_eq, fst_mkModel_zero, fst_mkModel_one, snd_mkModel]
  field_simp [hz]
  ring

/-- Vector triple product identity for `hypCross`. -/
theorem hypCross_hypCross_left (p : H3) (u v w : ModelH3) :
    hypCross p u (hypCross p v w) = hypInner p u w • v - hypInner p u v • w := by
  have hz : coordZ p ≠ 0 := coordZ_ne_zero p
  apply ext_model <;>
    simp only [hypCross_def, hypInner_def, inner_model_eq, fst_mkModel_zero, fst_mkModel_one,
      snd_mkModel, mkModel_smul, WithLp.sub_fst, WithLp.sub_snd, PiLp.sub_apply,
      WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply, smul_eq_mul] <;>
    field_simp [hz] <;>
    ring

private def projXModel : ModelH3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)

private def projYModel : ModelH3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (1 : Fin 2)).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)

private def projZModel : ModelH3 →L[ℝ] ℝ :=
  WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ

private theorem mkModel_decomp (a b c : ℝ) :
    mkModel a b c = a • e1Model + b • e2Model + c • e3Model :=
  ext_model (by simp) (by simp) (by simp)

private theorem hasDerivAt_projX {Z : ℝ → ModelH3} {s : ℝ} (hZ : DifferentiableAt ℝ Z s) :
    HasDerivAt (fun t ↦ (Z t).fst 0) ((deriv Z s).fst 0) s :=
  (projXModel.hasFDerivAt.comp_hasDerivAt s hZ.hasDerivAt)

private theorem hasDerivAt_projY {Z : ℝ → ModelH3} {s : ℝ} (hZ : DifferentiableAt ℝ Z s) :
    HasDerivAt (fun t ↦ (Z t).fst 1) ((deriv Z s).fst 1) s :=
  (projYModel.hasFDerivAt.comp_hasDerivAt s hZ.hasDerivAt)

private theorem hasDerivAt_projZ {Z : ℝ → ModelH3} {s : ℝ} (hZ : DifferentiableAt ℝ Z s) :
    HasDerivAt (fun t ↦ (Z t).snd) ((deriv Z s).snd) s :=
  (projZModel.hasFDerivAt.comp_hasDerivAt s hZ.hasDerivAt)

/-- Leibniz rule for `hypCross` under the Levi-Civita covariant derivative along a curve. -/
theorem hypCovDerivAlong_hypCross {γ : ℝ → H3} {X Y : ℝ → ModelH3} {s : ℝ}
    (hγ : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s)
    (hX : DifferentiableAt ℝ X s) (hY : DifferentiableAt ℝ Y s) :
    hypCovDerivAlong γ (fun t ↦ hypCross (γ t) (X t) (Y t)) s =
      hypCross (γ s) (hypCovDerivAlong γ X s) (Y s) +
        hypCross (γ s) (X s) (hypCovDerivAlong γ Y s) := by
  have hz_has : HasDerivAt (coordZ ∘ γ) (deriv (coordZ ∘ γ) s) s := by
    have hd : DifferentiableAt ℝ (coordZ ∘ γ) s := by
      rw [coordZ_comp_eq]
      exact projZModel.differentiableAt.comp s hγ
    exact hd.hasDerivAt
  have h1 := ((hasDerivAt_projY hX).mul (hasDerivAt_projZ hY)).sub
    ((hasDerivAt_projZ hX).mul (hasDerivAt_projY hY))
  have h2 := ((hasDerivAt_projZ hX).mul (hasDerivAt_projX hY)).sub
    ((hasDerivAt_projX hX).mul (hasDerivAt_projZ hY))
  have h3 := ((hasDerivAt_projX hX).mul (hasDerivAt_projY hY)).sub
    ((hasDerivAt_projY hX).mul (hasDerivAt_projX hY))
  have heucl : HasDerivAt
      (fun t ↦ mkModel ((X t).fst 1 * (Y t).snd - (X t).snd * (Y t).fst 1)
        ((X t).snd * (Y t).fst 0 - (X t).fst 0 * (Y t).snd)
        ((X t).fst 0 * (Y t).fst 1 - (X t).fst 1 * (Y t).fst 0))
      (mkModel ((deriv X s).fst 1 * (Y s).snd + (X s).fst 1 * (deriv Y s).snd -
          ((deriv X s).snd * (Y s).fst 1 + (X s).snd * (deriv Y s).fst 1))
        ((deriv X s).snd * (Y s).fst 0 + (X s).snd * (deriv Y s).fst 0 -
          ((deriv X s).fst 0 * (Y s).snd + (X s).fst 0 * (deriv Y s).snd))
        ((deriv X s).fst 0 * (Y s).fst 1 + (X s).fst 0 * (deriv Y s).fst 1 -
          ((deriv X s).fst 1 * (Y s).fst 0 + (X s).fst 1 * (deriv Y s).fst 0))) s := by
    rw [mkModel_decomp]
    refine (((h1.smul_const e1Model).add (h2.smul_const e2Model)).add
      (h3.smul_const e3Model)).congr_of_eventuallyEq ?_
    filter_upwards with t
    simp [mkModel_decomp]
  have hcross_deriv : deriv (fun t ↦ hypCross (γ t) (X t) (Y t)) s =
      (coordZ (γ s))⁻¹ •
        mkModel ((deriv X s).fst 1 * (Y s).snd + (X s).fst 1 * (deriv Y s).snd -
            ((deriv X s).snd * (Y s).fst 1 + (X s).snd * (deriv Y s).fst 1))
          ((deriv X s).snd * (Y s).fst 0 + (X s).snd * (deriv Y s).fst 0 -
            ((deriv X s).fst 0 * (Y s).snd + (X s).fst 0 * (deriv Y s).snd))
          ((deriv X s).fst 0 * (Y s).fst 1 + (X s).fst 0 * (deriv Y s).fst 1 -
            ((deriv X s).fst 1 * (Y s).fst 0 + (X s).fst 1 * (deriv Y s).fst 0)) +
      (-(deriv (coordZ ∘ γ) s / coordZ (γ s) ^ 2)) •
        mkModel ((X s).fst 1 * (Y s).snd - (X s).snd * (Y s).fst 1)
          ((X s).snd * (Y s).fst 0 - (X s).fst 0 * (Y s).snd)
          ((X s).fst 0 * (Y s).fst 1 - (X s).fst 1 * (Y s).fst 0) := by
    have h := ((hz_has.inv (coordZ_ne_zero (γ s))).smul heucl).deriv
    rw [neg_div] at h
    exact h
  have hz : coordZ (γ s) ≠ 0 := coordZ_ne_zero (γ s)
  rw [hypCovDerivAlong_def, hcross_deriv]
  apply ext_model <;>
    simp [hypCovDerivAlong_def, hypCross_def, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two] <;>
    field_simp [hz] <;>
    ring

/-- Hyperbolic curvature `κ(s) = ‖∇_{γ'} γ'(s)‖_H` of a curve `γ : ℝ → H3`. -/
def hypCurvature (γ : ℝ → H3) (s : ℝ) : ℝ := hypNorm (γ s) (hypAccel γ s)

/-- Hyperbolic principal unit normal `N(s) = κ(s)⁻¹ • ∇_{γ'} γ'(s)` of `γ : ℝ → H3`. -/
def hypNormal (γ : ℝ → H3) (s : ℝ) : ModelH3 := (hypCurvature γ s)⁻¹ • hypAccel γ s

/-- Hyperbolic binormal vector `B(s) = T(s) ×_H N(s)` of `γ : ℝ → H3`. -/
def hypBinormal (γ : ℝ → H3) (s : ℝ) : ModelH3 :=
  hypCross (γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) (hypNormal γ s)

/-- Hyperbolic torsion `τ(s) = ⟨∇_{γ'} N(s), B(s)⟩_H` of `γ : ℝ → H3`. -/
def hypTorsion (γ : ℝ → H3) (s : ℝ) : ℝ :=
  hypInner (γ s) (hypCovDerivAlong γ (hypNormal γ) s) (hypBinormal γ s)

/-- Definitional unfolding of `hypCurvature`. -/
theorem hypCurvature_def (γ : ℝ → H3) (s : ℝ) : hypCurvature γ s = hypNorm (γ s) (hypAccel γ s) :=
  (rfl)

/-- Definitional unfolding of `hypNormal`. -/
theorem hypNormal_def (γ : ℝ → H3) (s : ℝ) : hypNormal γ s = (hypCurvature γ s)⁻¹ • hypAccel γ s :=
  (rfl)

/-- Definitional unfolding of `hypBinormal`. -/
theorem hypBinormal_def (γ : ℝ → H3) (s : ℝ) :
    hypBinormal γ s = hypCross (γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) (hypNormal γ s) :=
  (rfl)

/-- Definitional unfolding of `hypTorsion`. -/
theorem hypTorsion_def (γ : ℝ → H3) (s : ℝ) :
    hypTorsion γ s = hypInner (γ s) (hypCovDerivAlong γ (hypNormal γ) s) (hypBinormal γ s) :=
  (rfl)

theorem hypCurvature_nonneg (γ : ℝ → H3) (s : ℝ) : 0 ≤ hypCurvature γ s :=
  hypNorm_nonneg (γ s) (hypAccel γ s)

/-- First Frenet–Serret equation: `∇_T T = κ N` whenever `0 < κ(s)`. -/
theorem hypCovDerivAlong_tangent_eq {γ : ℝ → H3} {s : ℝ} (hκ : 0 < hypCurvature γ s) :
    hypCovDerivAlong γ (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) s =
      hypCurvature γ s • hypNormal γ s := by
  rw [hypNormal, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul, ← hypAccel_def]

/-- Principal normal `N(s)` has unit hyperbolic length whenever `0 < κ(s)`. -/
theorem hypNorm_normal_eq_one {γ : ℝ → H3} {s : ℝ} (hκ : 0 < hypCurvature γ s) :
    hypNorm (γ s) (hypNormal γ s) = 1 := by
  rw [hypNormal, hypNorm_smul, abs_of_pos (inv_pos.mpr hκ)]
  exact inv_mul_cancel₀ hκ.ne'

theorem hypInner_normal_self_eq_one {γ : ℝ → H3} {s : ℝ} (hκ : 0 < hypCurvature γ s) :
    hypInner (γ s) (hypNormal γ s) (hypNormal γ s) = 1 := by
  rw [hypInner_self, hypNorm_normal_eq_one hκ, one_pow]

/-- Orthogonality `⟨T(s), N(s)⟩_H = 0` for a unit-speed `C²` curve. -/
theorem hypInner_tangent_normal_eq_zero {γ : ℝ → H3} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hs : s ∈ I) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) 2 γ)
    (hunit : ∀ t ∈ I, hypNorm (γ t) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t) = 1) :
    hypInner (γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) (hypNormal γ s) = 0 := by
  have hcd : ContDiff ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) :=
    contMDiff_iff_contDiff.1 (TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff.2 hγ)
  have hT_cd : ContDiff ℝ 1 (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) :=
    (contDiff_succ_iff_deriv.1 (show ContDiff ℝ ((1 : ℕ∞ω) + 1) _ from hcd)).2.2
  have hT_diff : Differentiable ℝ (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) :=
    hT_cd.differentiable (by norm_num)
  have hcoe_diff : Differentiable ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) :=
    hcd.differentiable (by norm_num)
  have hd := hasDerivAt_hypInner_along (hcoe_diff s) (hT_diff s) (hT_diff s)
  have hev : (fun t ↦ hypInner (γ t) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t)
      (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t)) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hI.mem_nhds hs] with t ht
    rw [hypInner_self, hunit t ht, one_pow]
  have hzero : hypInner (γ s) (hypAccel γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) +
      hypInner (γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) (hypAccel γ s) = 0 :=
    (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s (1 : ℝ))
  rw [hypInner_comm (γ s) (hypAccel γ s)] at hzero
  have hT_acc : hypInner (γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) (hypAccel γ s) = 0 := by
    linarith
  rw [hypNormal, hypInner_smul_right, hT_acc, mul_zero]

theorem hypInner_binormal_tangent_eq_zero (γ : ℝ → H3) (s : ℝ) :
    hypInner (γ s) (hypBinormal γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) = 0 :=
  hypInner_hypCross_left (γ s) _ _

theorem hypInner_binormal_normal_eq_zero (γ : ℝ → H3) (s : ℝ) :
    hypInner (γ s) (hypBinormal γ s) (hypNormal γ s) = 0 :=
  hypInner_hypCross_right (γ s) _ _

/-- Binormal `B(s)` has unit hyperbolic length for a unit-speed curve with `0 < κ(s)`. -/
theorem hypNorm_binormal_eq_one {γ : ℝ → H3} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hs : s ∈ I) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) 2 γ)
    (hunit : ∀ t ∈ I, hypNorm (γ t) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t) = 1)
    (hκ : 0 < hypCurvature γ s) :
    hypNorm (γ s) (hypBinormal γ s) = 1 := by
  have hsq : hypNorm (γ s) (hypBinormal γ s) ^ 2 = 1 := by
    rw [← hypInner_self, hypBinormal, hypInner_hypCross_self, hypInner_self, hunit s hs,
      hypInner_normal_self_eq_one hκ, hypInner_tangent_normal_eq_zero hI hs hγ hunit]
    ring
  nlinarith [hypNorm_nonneg (γ s) (hypBinormal γ s)]

theorem hypInner_binormal_self_eq_one {γ : ℝ → H3} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hs : s ∈ I) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) 2 γ)
    (hunit : ∀ t ∈ I, hypNorm (γ t) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t) = 1)
    (hκ : 0 < hypCurvature γ s) :
    hypInner (γ s) (hypBinormal γ s) (hypBinormal γ s) = 1 := by
  rw [hypInner_self, hypNorm_binormal_eq_one hI hs hγ hunit hκ, one_pow]

/-- Orthonormal basis expansion in `(ModelH3, hypInner p)`. -/
theorem eq_orthonormal_expansion {p : H3} {e₁ e₂ e₃ w : ModelH3}
    (h₁ : hypInner p e₁ e₁ = 1) (h₂ : hypInner p e₂ e₂ = 1) (h₃ : hypInner p e₃ e₃ = 1)
    (h₁₂ : hypInner p e₁ e₂ = 0) (h₁₃ : hypInner p e₁ e₃ = 0) (h₂₃ : hypInner p e₂ e₃ = 0) :
    w = hypInner p w e₁ • e₁ + hypInner p w e₂ • e₂ + hypInner p w e₃ • e₃ := by
  let r := w - (hypInner p w e₁ • e₁ + hypInner p w e₂ • e₂ + hypInner p w e₃ • e₃)
  have hr₁ : hypInner p r e₁ = 0 := by
    simp only [r, hypInner_sub_left, hypInner_add_left, hypInner_smul_left, h₁,
      hypInner_comm p e₂ e₁, h₁₂, hypInner_comm p e₃ e₁, h₁₃]
    ring
  have hr₂ : hypInner p r e₂ = 0 := by
    simp only [r, hypInner_sub_left, hypInner_add_left, hypInner_smul_left, h₁₂, h₂,
      hypInner_comm p e₃ e₂, h₂₃]
    ring
  have hr₃ : hypInner p r e₃ = 0 := by
    simp only [r, hypInner_sub_left, hypInner_add_left, hypInner_smul_left, h₁₃, h₂₃, h₃]
    ring
  -- Show `r = 0` via linear independence of `(e₁, e₂, e₃)` in the 3-dimensional space `ModelH3`.
  let v : Fin 3 → ModelH3 := ![e₁, e₂, e₃]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrArg (fun x ↦ hypInner p x e₁) hc
    have h1 := congrArg (fun x ↦ hypInner p x e₂) hc
    have h2 := congrArg (fun x ↦ hypInner p x e₃) hc
    simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hypInner_add_left, hypInner_smul_left,
      hypInner_zero_left, h₁, h₂, h₁₂, h₁₃, h₂₃,
      hypInner_comm p e₂ e₁, hypInner_comm p e₃ e₁, hypInner_comm p e₃ e₂] at h0 h1 h2
    rw [h₃] at h2
    intro i
    match i with
    | 0 => linarith
    | 1 => linarith
    | 2 => linarith
  have hfin : Module.finrank ℝ ModelH3 = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin]
    norm_num
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp [hfin])
  have hmem : r ∈ Submodule.span ℝ (Set.range v) := by
    rw [hspan]
    trivial
  rcases (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem with ⟨c, hc⟩
  have hnorm_r : hypInner p r r = 0 := by
    conv_lhs => arg 2; rw [← hc]
    simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hypInner_add_left, hypInner_smul_left,
      hypInner_comm p e₁ r, hypInner_comm p e₂ r, hypInner_comm p e₃ r,
      hr₁, hr₂, hr₃, mul_zero, add_zero]
  have hr_zero : r = 0 := by
    rw [hypInner_self, sq_eq_zero_iff, hypNorm_eq_zero] at hnorm_r
    exact hnorm_r
  exact sub_eq_zero.1 hr_zero

private theorem contDiff_hypAccel {γ : ℝ → H3}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) 3 γ) :
    ContDiff ℝ 1 (hypAccel γ) := by
  have hcd : ContDiff ℝ 3 (TauCeti.UpperHalfSpace.coe ∘ γ) :=
    contMDiff_iff_contDiff.1 (TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff.2 hγ)
  have hT : ContDiff ℝ 2 (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) :=
    (contDiff_succ_iff_deriv.1 (show ContDiff ℝ ((2 : ℕ∞ω) + 1) _ from hcd)).2.2
  have hT1 : ContDiff ℝ 1 (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) :=
    hT.of_le (by norm_num)
  have hT' : ContDiff ℝ 1 (deriv (deriv (TauCeti.UpperHalfSpace.coe ∘ γ))) :=
    (contDiff_succ_iff_deriv.1 (show ContDiff ℝ ((1 : ℕ∞ω) + 1) _ from hT)).2.2
  have hz : ContDiff ℝ 3 (coordZ ∘ γ) := by
    rw [coordZ_comp_eq]
    exact projZModel.contDiff.comp hcd
  have hz_inv : ContDiff ℝ 1 (fun t ↦ (coordZ (γ t))⁻¹) :=
    (hz.of_le (by norm_num)).inv fun t ↦ coordZ_ne_zero (γ t)
  have hz' : ContDiff ℝ 1 (deriv (coordZ ∘ γ)) :=
    ((contDiff_succ_iff_deriv.1 (show ContDiff ℝ ((2 : ℕ∞ω) + 1) _ from hz)).2.2).of_le
      (by norm_num)
  have hT_snd : ContDiff ℝ 1 (fun t ↦ (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t).snd) :=
    projZModel.contDiff.comp hT1
  have hinner : ContDiff ℝ 1 (fun t ↦
      ⟪deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t, deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t⟫) :=
    hT1.inner ℝ hT1
  have h_eq : hypAccel γ = fun t ↦
      deriv (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) t -
        (deriv (coordZ ∘ γ) t * (coordZ (γ t))⁻¹) • deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t -
        ((deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t).snd * (coordZ (γ t))⁻¹) •
          deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t +
        (⟪deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t, deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t⟫ *
          (coordZ (γ t))⁻¹) • e3Model := by
    ext t
    simp [hypAccel_def, hypCovDerivAlong_def, div_eq_mul_inv]
  rw [h_eq]
  exact ((hT'.sub ((hz'.mul hz_inv).smul hT1)).sub
    ((hT_snd.mul hz_inv).smul hT1)).add
    ((hinner.mul hz_inv).smul contDiff_const)

private theorem differentiableAt_hypNormal {γ : ℝ → H3} {s : ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) 3 γ) (hκ : 0 < hypCurvature γ s) :
    DifferentiableAt ℝ (hypNormal γ) s := by
  have hd_acc : Differentiable ℝ (hypAccel γ) :=
    (contDiff_hypAccel hγ).differentiable (by norm_num)
  have hacc_ne : hypAccel γ s ≠ 0 := by
    intro hzero
    rw [hypCurvature, hzero, (hypNorm_eq_zero (γ s) 0).2 rfl] at hκ
    exact lt_irrefl 0 hκ
  have hcd : ContDiff ℝ 3 (TauCeti.UpperHalfSpace.coe ∘ γ) :=
    contMDiff_iff_contDiff.1 (TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff.2 hγ)
  have hz : Differentiable ℝ (coordZ ∘ γ) := by
    rw [coordZ_comp_eq]
    exact projZModel.differentiable.comp (hcd.differentiable (by norm_num))
  have hsum_pos : 0 < (hypAccel γ s).fst 0 ^ 2 + (hypAccel γ s).fst 1 ^ 2 +
      (hypAccel γ s).snd ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : (hypAccel γ s).fst 0 = 0 := by
      nlinarith [sq_nonneg ((hypAccel γ s).fst 0), sq_nonneg ((hypAccel γ s).fst 1),
        sq_nonneg ((hypAccel γ s).snd)]
    have h1 : (hypAccel γ s).fst 1 = 0 := by
      nlinarith [sq_nonneg ((hypAccel γ s).fst 0), sq_nonneg ((hypAccel γ s).fst 1),
        sq_nonneg ((hypAccel γ s).snd)]
    have h2 : (hypAccel γ s).snd = 0 := by
      nlinarith [sq_nonneg ((hypAccel γ s).fst 0), sq_nonneg ((hypAccel γ s).fst 1),
        sq_nonneg ((hypAccel γ s).snd)]
    exact hacc_ne (ext_model h0 h1 h2)
  have hκ_eq : hypCurvature γ = fun t ↦
      Real.sqrt ((hypAccel γ t).fst 0 ^ 2 + (hypAccel γ t).fst 1 ^ 2 +
        (hypAccel γ t).snd ^ 2) / coordZ (γ t) := by
    ext t
    rw [hypCurvature, hypNorm_def, norm_eq_sqrt_real_inner, inner_model_eq]
    ring_nf
  have hκ_diff : DifferentiableAt ℝ (hypCurvature γ) s := by
    rw [hκ_eq]
    have hx := (hasDerivAt_projX (hd_acc s)).differentiableAt.pow 2
    have hy := (hasDerivAt_projY (hd_acc s)).differentiableAt.pow 2
    have hz' := (hasDerivAt_projZ (hd_acc s)).differentiableAt.pow 2
    exact (((hx.add hy).add hz').sqrt hsum_pos.ne').div (hz s) (coordZ_ne_zero (γ s))
  exact (hκ_diff.inv hκ.ne').smul (hd_acc s)

/-- Second Frenet–Serret equation: `∇_T N = -κ T + τ B` for a unit-speed `C³` curve with
`0 < κ(s)`. -/
theorem hypCovDerivAlong_normal_eq {γ : ℝ → H3} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hs : s ∈ I) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) 3 γ)
    (hunit : ∀ t ∈ I, hypNorm (γ t) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t) = 1)
    (hκ : 0 < hypCurvature γ s) :
    hypCovDerivAlong γ (hypNormal γ) s =
      -hypCurvature γ s • deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s +
        hypTorsion γ s • hypBinormal γ s := by
  have hγ2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) 2 γ := hγ.of_le (by norm_num)
  have hcd : ContDiff ℝ 3 (TauCeti.UpperHalfSpace.coe ∘ γ) :=
    contMDiff_iff_contDiff.1 (TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff.2 hγ)
  have hcoe_diff : Differentiable ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) :=
    hcd.differentiable (by norm_num)
  have hT_cd : ContDiff ℝ 2 (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) :=
    (contDiff_succ_iff_deriv.1 (show ContDiff ℝ ((2 : ℕ∞ω) + 1) _ from hcd)).2.2
  have hT_diff : Differentiable ℝ (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) :=
    hT_cd.differentiable (by norm_num)
  have hN_diff : DifferentiableAt ℝ (hypNormal γ) s := differentiableAt_hypNormal hγ hκ
  have hκ_cont : ContinuousAt (hypCurvature γ) s := by
    have hd_acc : Differentiable ℝ (hypAccel γ) :=
      (contDiff_hypAccel hγ).differentiable (by norm_num)
    have hz : Differentiable ℝ (coordZ ∘ γ) := by
      rw [coordZ_comp_eq]
      exact projZModel.differentiable.comp hcoe_diff
    exact (hd_acc.continuous.norm.div hz.continuous fun t ↦ coordZ_ne_zero (γ t)).continuousAt
  have hκ_ev : ∀ᶠ t in 𝓝 s, 0 < hypCurvature γ t :=
    hκ_cont.eventually (Ioi_mem_nhds hκ)
  -- Differentiate `⟨N(t), T(t)⟩_H = 0` at `s`.
  have hNT_ev : (fun t ↦ hypInner (γ t) (hypNormal γ t)
      (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hI.mem_nhds hs] with t ht
    rw [hypInner_comm]
    exact hypInner_tangent_normal_eq_zero hI ht hγ2 hunit
  have hNT_deriv :=
    (hasDerivAt_hypInner_along (hcoe_diff s) hN_diff (hT_diff s)).congr_of_eventuallyEq hNT_ev.symm
  have hNT_sum : hypInner (γ s) (hypCovDerivAlong γ (hypNormal γ) s)
      (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) +
      hypInner (γ s) (hypNormal γ s)
        (hypCovDerivAlong γ (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) s) = 0 :=
    hNT_deriv.unique (hasDerivAt_const s (0 : ℝ))
  rw [hypCovDerivAlong_tangent_eq hκ, hypInner_smul_right,
    hypInner_normal_self_eq_one hκ, mul_one] at hNT_sum
  have hcT : hypInner (γ s) (hypCovDerivAlong γ (hypNormal γ) s)
      (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) = -hypCurvature γ s := by linarith
  -- Differentiate `⟨N(t), N(t)⟩_H = 1` at `s`.
  have hNN_ev : (fun t ↦ hypInner (γ t) (hypNormal γ t) (hypNormal γ t)) =ᶠ[𝓝 s]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [hκ_ev] with t hκt
    exact hypInner_normal_self_eq_one hκt
  have hNN_deriv :=
    (hasDerivAt_hypInner_along (hcoe_diff s) hN_diff hN_diff).congr_of_eventuallyEq hNN_ev.symm
  have hNN_sum : hypInner (γ s) (hypCovDerivAlong γ (hypNormal γ) s) (hypNormal γ s) +
      hypInner (γ s) (hypNormal γ s) (hypCovDerivAlong γ (hypNormal γ) s) = 0 :=
    hNN_deriv.unique (hasDerivAt_const s (1 : ℝ))
  rw [hypInner_comm (γ s) (hypNormal γ s)] at hNN_sum
  have hcN : hypInner (γ s) (hypCovDerivAlong γ (hypNormal γ) s) (hypNormal γ s) = 0 := by linarith
  -- Expand `∇_T N` in the orthonormal frame `(T, N, B)`.
  have hexp := eq_orthonormal_expansion (p := γ s)
    (e₁ := deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s)
    (e₂ := hypNormal γ s)
    (e₃ := hypBinormal γ s)
    (w := hypCovDerivAlong γ (hypNormal γ) s)
    (by rw [hypInner_self, hunit s hs, one_pow])
    (hypInner_normal_self_eq_one hκ)
    (hypInner_binormal_self_eq_one hI hs hγ2 hunit hκ)
    (hypInner_tangent_normal_eq_zero hI hs hγ2 hunit)
    (by rw [hypInner_comm]; exact hypInner_binormal_tangent_eq_zero γ s)
    (by rw [hypInner_comm]; exact hypInner_binormal_normal_eq_zero γ s)
  rw [hexp, hcT, hcN, ← hypTorsion, zero_smul, add_zero, neg_smul]

/-- Third Frenet–Serret equation: `∇_T B = -τ N` for a unit-speed `C³` curve with `0 < κ(s)`. -/
theorem hypCovDerivAlong_binormal_eq {γ : ℝ → H3} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hs : s ∈ I) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) 3 γ)
    (hunit : ∀ t ∈ I, hypNorm (γ t) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t) = 1)
    (hκ : 0 < hypCurvature γ s) :
    hypCovDerivAlong γ (hypBinormal γ) s = -hypTorsion γ s • hypNormal γ s := by
  have hγ2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) 2 γ := hγ.of_le (by norm_num)
  have hcd : ContDiff ℝ 3 (TauCeti.UpperHalfSpace.coe ∘ γ) :=
    contMDiff_iff_contDiff.1 (TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff.2 hγ)
  have hcoe_diff : Differentiable ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) :=
    hcd.differentiable (by norm_num)
  have hT_cd : ContDiff ℝ 2 (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) :=
    (contDiff_succ_iff_deriv.1 (show ContDiff ℝ ((2 : ℕ∞ω) + 1) _ from hcd)).2.2
  have hT_diff : Differentiable ℝ (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) :=
    hT_cd.differentiable (by norm_num)
  have hN_diff : DifferentiableAt ℝ (hypNormal γ) s := differentiableAt_hypNormal hγ hκ
  have hB : hypBinormal γ = fun t ↦
      hypCross (γ t) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t) (hypNormal γ t) := rfl
  rw [hB, hypCovDerivAlong_hypCross (hcoe_diff s) (hT_diff s) hN_diff,
    hypCovDerivAlong_tangent_eq hκ, hypCovDerivAlong_normal_eq hI hs hγ hunit hκ,
    hypCross_smul_left, hypCross_self, smul_zero, zero_add,
    hypCross_add_right, hypCross_smul_right, hypCross_smul_right, hypCross_self, smul_zero,
    zero_add, hypBinormal, hypCross_hypCross_left,
    hypInner_tangent_normal_eq_zero hI hs hγ2 hunit, zero_smul, zero_sub,
    hypInner_self, hunit s hs, one_pow, one_smul, smul_neg, neg_smul]

/-! ### Killing vector fields of `H3` -/

/-- Model-space expression `(x, y, z)` for the dilation Killing vector field
`V = x ∂_x + y ∂_y + z ∂_z`. -/
def hypFieldVModel (p : H3) : ModelH3 := (p : ModelH3)

/-- Model-space expression `(-y, x, 0)` for the elliptic rotation Killing vector field
`W = -y ∂_x + x ∂_y`. -/
def hypFieldWModel (p : H3) : ModelH3 := mkModel (-coordY p) (coordX p) 0

/-- Model-space expression `(1, 0, 0)` for the parabolic translation Killing vector field
`P = ∂_x`. -/
def hypFieldPModel (_p : H3) : ModelH3 := e1Model

/-- Model-space expression `(0, 1, 0)` for the parabolic translation Killing vector field
`Q = ∂_y`. -/
def hypFieldQModel (_p : H3) : ModelH3 := e2Model

/-- Definitional unfolding of `hypFieldVModel`. -/
theorem hypFieldVModel_def (p : H3) : hypFieldVModel p = (p : ModelH3) := (rfl)

/-- Definitional unfolding of `hypFieldWModel`. -/
theorem hypFieldWModel_def (p : H3) : hypFieldWModel p = mkModel (-coordY p) (coordX p) 0 := (rfl)

/-- Definitional unfolding of `hypFieldPModel`. -/
theorem hypFieldPModel_def (p : H3) : hypFieldPModel p = e1Model := (rfl)

/-- Definitional unfolding of `hypFieldQModel`. -/
theorem hypFieldQModel_def (p : H3) : hypFieldQModel p = e2Model := (rfl)

/-- The Killing vector field `V = x ∂_x + y ∂_y + z ∂_z` tangent to hyperbolic dilations. -/
def hypFieldV (p : H3) : TangentSpace 𝓘(ℝ, ModelH3) p :=
  (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).symm (hypFieldVModel p)

/-- The Killing vector field `W = -y ∂_x + x ∂_y` tangent to elliptic rotations about the
`z`-axis. -/
def hypFieldW (p : H3) : TangentSpace 𝓘(ℝ, ModelH3) p :=
  (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).symm (hypFieldWModel p)

/-- The Killing vector field `P = ∂_x` tangent to horizontal parabolic translations along the
`x`-axis. -/
def hypFieldP (p : H3) : TangentSpace 𝓘(ℝ, ModelH3) p :=
  (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).symm (hypFieldPModel p)

/-- The Killing vector field `Q = ∂_y` tangent to horizontal parabolic translations along the
`y`-axis. -/
def hypFieldQ (p : H3) : TangentSpace 𝓘(ℝ, ModelH3) p :=
  (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).symm (hypFieldQModel p)

@[simp]
theorem tangentSpaceCastModel_hypFieldV (p : H3) :
    tangentSpaceCastModel 𝓘(ℝ, ModelH3) p (hypFieldV p) = hypFieldVModel p :=
  ContinuousLinearEquiv.apply_symm_apply _ _

@[simp]
theorem tangentSpaceCastModel_hypFieldW (p : H3) :
    tangentSpaceCastModel 𝓘(ℝ, ModelH3) p (hypFieldW p) = hypFieldWModel p :=
  ContinuousLinearEquiv.apply_symm_apply _ _

@[simp]
theorem tangentSpaceCastModel_hypFieldP (p : H3) :
    tangentSpaceCastModel 𝓘(ℝ, ModelH3) p (hypFieldP p) = hypFieldPModel p :=
  ContinuousLinearEquiv.apply_symm_apply _ _

@[simp]
theorem tangentSpaceCastModel_hypFieldQ (p : H3) :
    tangentSpaceCastModel 𝓘(ℝ, ModelH3) p (hypFieldQ p) = hypFieldQModel p :=
  ContinuousLinearEquiv.apply_symm_apply _ _

theorem hypInner_hypFieldVModel_self (p : H3) :
    hypInner p (hypFieldVModel p) (hypFieldVModel p) =
      (coordX p ^ 2 + coordY p ^ 2 + coordZ p ^ 2) / coordZ p ^ 2 := by
  simp only [hypInner_def, hypFieldVModel, inner_model_eq, coordX, coordY, snd_coe_eq_coordZ]
  ring

theorem hypInner_hypFieldWModel_self (p : H3) :
    hypInner p (hypFieldWModel p) (hypFieldWModel p) =
      (coordX p ^ 2 + coordY p ^ 2) / coordZ p ^ 2 := by
  simp only [hypInner_def, hypFieldWModel, inner_mkModel]
  ring

theorem hypInner_hypFieldPModel_self (p : H3) :
    hypInner p (hypFieldPModel p) (hypFieldPModel p) = 1 / coordZ p ^ 2 := by
  simp only [hypInner_def, hypFieldPModel, inner_e1Model_left, fst_e1Model_zero]

private def affineField (L : ModelH3 →L[ℝ] ModelH3) (c : ModelH3) (p : H3) :
    TangentSpace 𝓘(ℝ, ModelH3) p :=
  (tangentSpaceCastModel 𝓘(ℝ, ModelH3) p).symm (L (p : ModelH3) + c)

private theorem affineField_eq_sum (L : ModelH3 →L[ℝ] ModelH3) (c : ModelH3) :
    affineField L c =
      ∑ i, (fun y : H3 ↦ (Module.finBasis ℝ ModelH3).coord i (L (y : ModelH3) + c)) •
        TauCeti.UpperHalfSpace.constantField (Module.finBasis ℝ ModelH3 i) := by
  ext y
  rw [affineField, Finset.sum_apply]
  simp only [Pi.smul_apply', TauCeti.UpperHalfSpace.constantField_apply, ← map_smul, ← map_sum,
    Module.Basis.coord_apply, (Module.finBasis ℝ ModelH3).sum_repr]

private theorem contMDiff_affineCoeff (L : ModelH3 →L[ℝ] ModelH3) (c : ModelH3)
    (i : Fin (Module.finrank ℝ ModelH3)) :
    ContMDiff 𝓘(ℝ, ModelH3) 𝓘(ℝ) ∞
      (fun y : H3 ↦ (Module.finBasis ℝ ModelH3).coord i (L (y : ModelH3) + c)) := by
  let b := Module.finBasis ℝ ModelH3
  let ψ : ModelH3 → ℝ := fun p ↦ b.coord i (L p + c)
  have hψ : ContDiff ℝ ∞ ψ :=
    ((LinearMap.toContinuousLinearMap (b.coord i)).contDiff.comp
      (L.contDiff.add contDiff_const)).of_le (show (∞ : ℕ∞ω) ≤ ω from le_top)
  exact (contMDiff_iff_contDiff.2 hψ).comp
    (TauCeti.UpperHalfSpace.contMDiff_coe.of_le (show (∞ : ℕ∞ω) ≤ ω from le_top))

private theorem contMDiff_sum_sections {ι : Type*} (s : Finset ι)
    (term : ι → Π y : H3, TangentSpace 𝓘(ℝ, ModelH3) y)
    (hterm : ∀ i ∈ s, ContMDiff 𝓘(ℝ, ModelH3) (𝓘(ℝ, ModelH3).prod 𝓘(ℝ, ModelH3)) ∞
      (fun y : H3 ↦ (⟨y, term i y⟩ : TangentBundle 𝓘(ℝ, ModelH3) H3))) :
    ContMDiff 𝓘(ℝ, ModelH3) (𝓘(ℝ, ModelH3).prod 𝓘(ℝ, ModelH3)) ∞
      (fun y : H3 ↦ (⟨y, (∑ i ∈ s, term i) y⟩ : TangentBundle 𝓘(ℝ, ModelH3) H3)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ModelH3))).congr fun _ ↦ rfl
  | @insert a s ha ih =>
    have h1 :
        (fun y : H3 ↦ (⟨y, (∑ i ∈ insert a s, term i) y⟩ : TangentBundle 𝓘(ℝ, ModelH3) H3)) =
        (fun y : H3 ↦ (⟨y, (term a + ∑ i ∈ s, term i) y⟩ : TangentBundle 𝓘(ℝ, ModelH3) H3)) := by
      ext y <;> simp [Finset.sum_insert ha]
    rw [h1]
    exact (hterm a (Finset.mem_insert_self a s)).add_section
      (ih fun i hi ↦ hterm i (Finset.mem_insert_of_mem hi))

private theorem contMDiff_affineField (L : ModelH3 →L[ℝ] ModelH3) (c : ModelH3) :
    ContMDiff 𝓘(ℝ, ModelH3) (𝓘(ℝ, ModelH3).prod 𝓘(ℝ, ModelH3)) ∞
      (fun y : H3 ↦ (⟨y, affineField L c y⟩ : TangentBundle 𝓘(ℝ, ModelH3) H3)) := by
  rw [affineField_eq_sum]
  let b := Module.finBasis ℝ ModelH3
  exact contMDiff_sum_sections Finset.univ
    (fun i ↦ (fun y : H3 ↦ b.coord i (L (y : ModelH3) + c)) •
      TauCeti.UpperHalfSpace.constantField (b i))
    fun i _ ↦ (contMDiff_affineCoeff L c i).smul_section
      (TauCeti.UpperHalfSpace.contMDiff_constantField (b i))

private theorem isKillingField_affineField (L : ModelH3 →L[ℝ] ModelH3) (c : ModelH3)
    (hskew : ∀ (x : H3) (u : ModelH3),
      coordZ x * ⟪L u, u⟫ - (L (x : ModelH3) + c).snd * ⟪u, u⟫ = 0) :
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, ModelH3) (affineField L c) := by
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ModelH3) H3
  have hcov : CovariantDerivative.IsMetricCompatible
      (V := fun y : H3 ↦ TangentSpace 𝓘(ℝ, ModelH3) y) cov :=
    CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ModelH3) (M := H3)
  have ht : cov.torsion = 0 :=
    CovariantDerivative.torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, ModelH3) (M := H3)
  rw [hcov.isKillingField_iff_inner_self ht]
  refine ⟨contMDiff_affineField L c, fun x u ↦ ?_⟩
  let b := Module.finBasis ℝ ModelH3
  let g : H3 → ModelH3 := fun y ↦ L (y : ModelH3) + c
  let f : Fin (Module.finrank ℝ ModelH3) → H3 → ℝ := fun i y ↦ b.coord i (g y)
  have hf_mdiff : ∀ i, MDifferentiableAt 𝓘(ℝ, ModelH3) 𝓘(ℝ) (f i) x := fun i ↦
    (contMDiff_affineCoeff L c i x).mdifferentiableAt (by simp)
  have hc_mdiff : ∀ i, MDifferentiableAt 𝓘(ℝ, ModelH3)
      ((𝓘(ℝ, ModelH3)).prod 𝓘(ℝ, ModelH3))
      (fun y : H3 ↦ (⟨y, TauCeti.UpperHalfSpace.constantField (b i) y⟩ :
        TangentBundle 𝓘(ℝ, ModelH3) H3)) x := fun i ↦
    (TauCeti.UpperHalfSpace.contMDiff_constantField (b i) x).mdifferentiableAt (by simp)
  have hsum_cov : cov (affineField L c) x u =
      ∑ i, (f i x • cov (TauCeti.UpperHalfSpace.constantField (b i)) x u +
        mvfderiv 𝓘(ℝ, ModelH3) (f i) x u • TauCeti.UpperHalfSpace.constantField (b i) x) := by
    let term : Fin (Module.finrank ℝ ModelH3) → Π y : H3, TangentSpace 𝓘(ℝ, ModelH3) y :=
      fun i ↦ f i • TauCeti.UpperHalfSpace.constantField (b i)
    have hsum : ∀ s : Finset (Fin (Module.finrank ℝ ModelH3)),
        cov (∑ i ∈ s, term i) x u =
          ∑ i ∈ s, (f i x • cov (TauCeti.UpperHalfSpace.constantField (b i)) x u +
            mvfderiv 𝓘(ℝ, ModelH3) (f i) x u •
              TauCeti.UpperHalfSpace.constantField (b i) x) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        simp [cov.zero]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hs_mdiff : MDifferentiableAt 𝓘(ℝ, ModelH3)
            ((𝓘(ℝ, ModelH3)).prod 𝓘(ℝ, ModelH3))
            (fun y : H3 ↦ (⟨y, (∑ i ∈ s, term i) y⟩ : TangentBundle 𝓘(ℝ, ModelH3) H3)) x :=
          (contMDiff_sum_sections s term (fun i _ ↦
            (contMDiff_affineCoeff L c i).smul_section
              (TauCeti.UpperHalfSpace.contMDiff_constantField (b i))) x).mdifferentiableAt
            (by simp)
        have hadd := cov.isCovariantDerivativeOnUniv.add
          ((hf_mdiff a).smul_section (hc_mdiff a)) hs_mdiff (mem_univ x)
        have hadd_u := congrArg (fun φ ↦ φ u) hadd
        dsimp only [term]
        rw [hadd_u, add_apply, ih]
        congr 1
        have hleib := cov.isCovariantDerivativeOnUniv.leibniz
          (hc_mdiff a) (hf_mdiff a) (mem_univ x)
        have hleib_u := congrArg (fun φ ↦ φ u) hleib
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hleib_u
        exact hleib_u
    rw [affineField_eq_sum]
    exact hsum Finset.univ
  set u_m : ModelH3 := tangentSpaceCastModel 𝓘(ℝ, ModelH3) x u
  have hcoe_u : mfderiv 𝓘(ℝ, ModelH3) 𝓘(ℝ, ModelH3) TauCeti.UpperHalfSpace.coe x u = u_m := by
    have hchart : (TauCeti.UpperHalfSpace.coe : H3 → ModelH3) = extChartAt 𝓘(ℝ, ModelH3) x := by
      ext y
      exact (TauCeti.UpperHalfSpace.chartAt_apply x y).symm
    rw [hchart,
      ← TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source ModelH3 x)]
    exact TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self x u
  have hmvf : ∀ i, mvfderiv 𝓘(ℝ, ModelH3) (f i) x u = b.coord i (L u_m) := fun i ↦ by
    let ψ : ModelH3 → ℝ := fun p ↦ b.coord i (L p + c)
    let φ : ModelH3 →L[ℝ] ℝ := (LinearMap.toContinuousLinearMap (b.coord i)).comp L
    have hψ : HasFDerivAt ψ φ (x : ModelH3) :=
      (LinearMap.toContinuousLinearMap (b.coord i)).hasFDerivAt.comp (x : ModelH3)
        (L.hasFDerivAt.add_const c)
    have hfi : f i = ψ ∘ TauCeti.UpperHalfSpace.coe := rfl
    rw [hfi, mvfderiv_comp_apply x hψ.differentiableAt.mdifferentiableAt
      (TauCeti.UpperHalfSpace.contMDiff_coe.mdifferentiable (by simp) x),
      hcoe_u, mvfderiv_eq_fderiv]
    change fderiv ℝ ψ (x : ModelH3) u_m = b.coord i (L u_m)
    rw [hψ.fderiv]
    exact (rfl)
  have hu_symm : u = (tangentSpaceCastModel 𝓘(ℝ, ModelH3) x).symm u_m :=
    ((tangentSpaceCastModel 𝓘(ℝ, ModelH3) x).symm_apply_apply u).symm
  have hcast_cov : tangentSpaceCastModel 𝓘(ℝ, ModelH3) x (cov (affineField L c) x u) =
      L u_m + (coordZ x)⁻¹ •
        (⟪u_m, g x⟫ • WithLp.toLp 2 (0, 1) - u_m.snd • g x - (g x).snd • u_m) := by
    rw [hsum_cov, map_sum]
    simp only [map_add, map_smul, hmvf, TauCeti.UpperHalfSpace.constantField_apply,
      (tangentSpaceCastModel 𝓘(ℝ, ModelH3) x).apply_symm_apply, Finset.sum_add_distrib]
    have hpart2 : ∑ i, b.coord i (L u_m) • b i = L u_m := by
      simp only [Module.Basis.coord_apply, Module.Basis.sum_repr]
    have hconst_cov (i : Fin (Module.finrank ℝ ModelH3)) :
        tangentSpaceCastModel 𝓘(ℝ, ModelH3) x
          (cov (TauCeti.UpperHalfSpace.constantField (b i)) x u) =
          (coordZ x)⁻¹ • (⟪u_m, b i⟫ • WithLp.toLp 2 (0, 1) - u_m.snd • b i - (b i).snd • u_m) := by
      rw [hu_symm]
      exact TauCeti.UpperHalfSpace.leviCivitaConnection_const_apply x u_m (b i)
    have hpart1 : ∑ i, f i x • tangentSpaceCastModel 𝓘(ℝ, ModelH3) x
        (cov (TauCeti.UpperHalfSpace.constantField (b i)) x u) =
        (coordZ x)⁻¹ • (⟪u_m, g x⟫ • WithLp.toLp 2 (0, 1) - u_m.snd • g x - (g x).snd • u_m) := by
      have hg_repr : ∑ i, f i x • b i = g x := by
        simp only [f, Module.Basis.coord_apply, Module.Basis.sum_repr]
      simp only [hconst_cov, smul_sub, Finset.sum_sub_distrib, smul_smul]
      have hs1 : ∑ i, (f i x * ((coordZ x)⁻¹ * ⟪u_m, b i⟫)) •
          (WithLp.toLp 2 (0, 1) : ModelH3) =
          (coordZ x)⁻¹ • (⟪u_m, g x⟫ • WithLp.toLp 2 (0, 1)) := by
        have hinner_sum : ∑ i, f i x * ⟪u_m, b i⟫ = ⟪u_m, g x⟫ := by
          rw [← hg_repr, inner_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_smul_right]
        calc
          ∑ i, (f i x * ((coordZ x)⁻¹ * ⟪u_m, b i⟫)) • (WithLp.toLp 2 (0, 1) : ModelH3)
              = ((coordZ x)⁻¹ * ∑ i, f i x * ⟪u_m, b i⟫) • (WithLp.toLp 2 (0, 1) : ModelH3) := by
                rw [← Finset.sum_smul, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                ring
          _ = (coordZ x)⁻¹ • (⟪u_m, g x⟫ • WithLp.toLp 2 (0, 1)) := by
                rw [hinner_sum, smul_smul]
      have hs2 : ∑ i, (f i x * ((coordZ x)⁻¹ * u_m.snd)) • b i =
          (coordZ x)⁻¹ • (u_m.snd • g x) := by
        calc
          ∑ i, (f i x * ((coordZ x)⁻¹ * u_m.snd)) • b i
              = ((coordZ x)⁻¹ * u_m.snd) • ∑ i, f i x • b i := by
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [smul_smul]
                ring_nf
          _ = (coordZ x)⁻¹ • (u_m.snd • g x) := by
                rw [hg_repr, smul_smul]
      have hs3 : ∑ i, (f i x * ((coordZ x)⁻¹ * (b i).snd)) • u_m =
          (coordZ x)⁻¹ • ((g x).snd • u_m) := by
        have hsnd_sum : ∑ i, f i x * (b i).snd = (g x).snd := by
          have h := congrArg (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) hg_repr
          simpa [map_sum, map_smul, smul_eq_mul] using h
        calc
          ∑ i, (f i x * ((coordZ x)⁻¹ * (b i).snd)) • u_m
              = ((coordZ x)⁻¹ * ∑ i, f i x * (b i).snd) • u_m := by
                rw [← Finset.sum_smul, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                ring
          _ = (coordZ x)⁻¹ • ((g x).snd • u_m) := by
                rw [hsnd_sum, smul_smul]
      rw [hs1, hs2, hs3]
      simp only [smul_smul]
    rw [hpart1, hpart2, add_comm]
  rw [← hypInner_eq_inner, hcast_cov]
  dsimp only [u_m]
  have hz_ne : coordZ x ≠ 0 := coordZ_ne_zero x
  have h0 := hskew x (tangentSpaceCastModel 𝓘(ℝ, ModelH3) x u)
  simp only [hypInner_def, inner_add_left, inner_sub_left, real_inner_smul_left, ← e3Model_eq_toLp,
    inner_e3Model_left]
  rw [real_inner_comm (L (x : ModelH3) + c) _]
  field_simp [hz_ne]
  linarith

private def rotZLinear : ModelH3 →L[ℝ] ModelH3 :=
  (-projYModel).smulRight e1Model + projXModel.smulRight e2Model

private theorem rotZLinear_apply (u : ModelH3) :
    rotZLinear u = mkModel (-u.fst 1) (u.fst 0) 0 :=
  ext_model (by simp [rotZLinear, projXModel, projYModel])
    (by simp [rotZLinear, projXModel, projYModel])
    (by simp [rotZLinear])

/-- The dilation field `V = x ∂_x + y ∂_y + z ∂_z` is a Killing vector field on `H3`. -/
theorem isKillingField_hypFieldV :
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, ModelH3) hypFieldV := by
  have heq : hypFieldV = affineField (ContinuousLinearMap.id ℝ ModelH3) 0 := by
    ext p
    simp [hypFieldV, affineField, hypFieldVModel]
  rw [heq]
  refine isKillingField_affineField _ _ fun x u ↦ ?_
  simp only [ContinuousLinearMap.id_apply, add_zero, snd_coe_eq_coordZ]
  ring

/-- The elliptic rotation field `W = -y ∂_x + x ∂_y` is a Killing vector field on `H3`. -/
theorem isKillingField_hypFieldW :
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, ModelH3) hypFieldW := by
  have heq : hypFieldW = affineField rotZLinear 0 := by
    ext p
    simp [hypFieldW, affineField, hypFieldWModel, rotZLinear_apply, coordX, coordY]
  rw [heq]
  refine isKillingField_affineField _ _ fun x u ↦ ?_
  simp only [rotZLinear_apply, add_zero, snd_mkModel, zero_mul, sub_zero, inner_model_eq,
    fst_mkModel_zero, fst_mkModel_one]
  ring

/-- The horizontal translation field `P = ∂_x` is a Killing vector field on `H3`. -/
theorem isKillingField_hypFieldP :
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, ModelH3) hypFieldP := by
  have heq : hypFieldP = affineField 0 e1Model := by
    ext p
    simp [hypFieldP, affineField, hypFieldPModel]
  rw [heq]
  refine isKillingField_affineField _ _ fun x u ↦ ?_
  simp

/-- The horizontal translation field `Q = ∂_y` is a Killing vector field on `H3`. -/
theorem isKillingField_hypFieldQ :
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, ModelH3) hypFieldQ := by
  have heq : hypFieldQ = affineField 0 e2Model := by
    ext p
    simp [hypFieldQ, affineField, hypFieldQModel]
  rw [heq]
  refine isKillingField_affineField _ _ fun x u ↦ ?_
  simp

/-! ### General helices and geodesics in implicit surfaces -/

/-- A `C²` unit-speed curve `γ : ℝ → H3` on `I` is a general helix with axis field
`X : H3 → ModelH3` and angle `θ` if `‖γ'(s)‖_H = 1` on `I`, `X ∘ γ` has constant hyperbolic
length on `I`, and `⟨X(γ(s)), γ'(s)⟩_H = ‖X(γ(s))‖_H cos θ` for all `s ∈ I`. -/
def IsHypGeneralHelixOn (γ : ℝ → H3) (X : H3 → ModelH3) (I : Set ℝ) (θ : ℝ) : Prop :=
  ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) I ∧
    (∀ s ∈ I, hypNorm (γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) = 1) ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ s ∈ I, hypNorm (γ s) (X (γ s)) = c) ∧
    ∀ s ∈ I,
      hypInner (γ s) (X (γ s)) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) =
        hypNorm (γ s) (X (γ s)) * Real.cos θ

theorem isHypGeneralHelixOn_iff (γ : ℝ → H3) (X : H3 → ModelH3) (I : Set ℝ) (θ : ℝ) :
    IsHypGeneralHelixOn γ X I θ ↔
      ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) I ∧
        (∀ s ∈ I, hypNorm (γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) = 1) ∧
        (∃ c : ℝ, 0 ≤ c ∧ ∀ s ∈ I, hypNorm (γ s) (X (γ s)) = c) ∧
        ∀ s ∈ I,
          hypInner (γ s) (X (γ s)) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) =
            hypNorm (γ s) (X (γ s)) * Real.cos θ :=
  (Iff.rfl)

/-- A `C²` curve `γ : ℝ → H3` on `I` is a geodesic in the implicit surface `{p : H3 | f p = 0}` if
`f (γ s) = 0` for all `s ∈ I` and its hyperbolic covariant acceleration `hypAccel γ s` is
proportional to the Euclidean gradient `gradient f (γ s)` (hence normal to the surface in the
conformal upper half-space metric) for all `s ∈ I`. -/
def IsGeodesicInImplicitSurfaceOn (γ : ℝ → H3) (f : ModelH3 → ℝ) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) I ∧
    (∀ s ∈ I, f (γ s) = 0) ∧
    ∀ s ∈ I, ∃ c : ℝ, hypAccel γ s = c • gradient f (γ s)

theorem isGeodesicInImplicitSurfaceOn_iff (γ : ℝ → H3) (f : ModelH3 → ℝ) (I : Set ℝ) :
    IsGeodesicInImplicitSurfaceOn γ f I ↔
      ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) I ∧
        (∀ s ∈ I, f (γ s) = 0) ∧
        ∀ s ∈ I, ∃ c : ℝ, hypAccel γ s = c • gradient f (γ s) :=
  (Iff.rfl)

/-- At a point `p : H3` with `g ≠ 0`, a model vector `w` is a scalar multiple of `g` if and only
if `w` is `hypInner p`-orthogonal to every vector Euclidean-orthogonal to `g`. -/
theorem exists_smul_gradient_iff_hypInner_eq_zero {p : H3} {w g : ModelH3} (hg : g ≠ 0) :
    (∃ c : ℝ, w = c • g) ↔ ∀ v : ModelH3, ⟪g, v⟫ = 0 → hypInner p w v = 0 := by
  constructor
  · rintro ⟨c, rfl⟩ v hv
    rw [hypInner_def, real_inner_smul_left, hv, mul_zero, zero_div]
  · intro horth
    have hgg : ⟪g, g⟫ ≠ 0 := inner_self_ne_zero.2 hg
    let c : ℝ := ⟪w, g⟫ / ⟪g, g⟫
    refine ⟨c, sub_eq_zero.1 ?_⟩
    have hgv : ⟪g, w - c • g⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_comm w g]
      simp only [c]
      field_simp [hgg]
      ring
    have hhyp := horth (w - c • g) hgv
    have hhyp2 : hypInner p (c • g) (w - c • g) = 0 := by
      rw [hypInner_smul_left, hypInner_def, hgv, zero_div, mul_zero]
    have hself : hypInner p (w - c • g) (w - c • g) = 0 := by
      rw [hypInner_sub_left, hhyp, hhyp2, sub_zero]
    rwa [hypInner_self, sq_eq_zero_iff, hypNorm_eq_zero] at hself

/-- A curve `γ` on `I` lying in `{p : H3 | f p = 0}` with nonvanishing gradient along `γ` is a
geodesic in the implicit surface (`IsGeodesicInImplicitSurfaceOn`) if and only if it is `C²` on
`I` and its hyperbolic covariant acceleration `hypAccel γ s` is `hypInner`-orthogonal to every
vector `v` orthogonal to `gradient f (γ s)` (i.e., tangent to the level surface `{f = 0}`). -/
theorem isGeodesicInImplicitSurfaceOn_iff_orthogonal {γ : ℝ → H3} {f : ModelH3 → ℝ} {I : Set ℝ}
    (hgrad : ∀ s ∈ I, gradient f (γ s) ≠ 0) :
    IsGeodesicInImplicitSurfaceOn γ f I ↔
      ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) I ∧
        (∀ s ∈ I, f (γ s) = 0) ∧
        ∀ s ∈ I, ∀ v : ModelH3, ⟪gradient f (γ s), v⟫ = 0 →
          hypInner (γ s) (hypAccel γ s) v = 0 := by
  rw [isGeodesicInImplicitSurfaceOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · exact (exists_smul_gradient_iff_hypInner_eq_zero (hgrad s hs)).1 (h s hs)
  · exact (exists_smul_gradient_iff_hypInner_eq_zero (hgrad s hs)).2 (h s hs)

/-- Evaluate `gradient f x` on `ModelH3` from the directional derivative formula. -/
theorem gradient_eq_mkModel {f : ModelH3 → ℝ} {x : ModelH3} {gx gy gz : ℝ}
    (hderiv : ∀ v : ModelH3, fderiv ℝ f x v = gx * v.fst 0 + gy * v.fst 1 + gz * v.snd) :
    gradient f x = mkModel gx gy gz := by
  apply (InnerProductSpace.toDual ℝ ModelH3).injective
  ext v
  rw [toDual_gradient, hderiv v, InnerProductSpace.toDual_apply_apply, inner_model_eq]
  simp

end Papers.arxiv_2507_12861
end
end

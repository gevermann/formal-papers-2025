module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Deng, Hanwen Zhang, Jin Lu, Haijian Sun,
   "HoP: Homeomorphic Polar Learning for Hard Constrained Optimization", arXiv:2502.00304 (v1),
   https://arxiv.org/abs/2502.00304v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00304.StarConvexGeometry
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Geometry.Sphere.Circle

/-!
# Homeomorphic Polar and Spherical Mappings for Hard-Constrained Optimization

This module formalizes the homeomorphic mapping characterization, the one-dimensional interval
homeomorphism, the two-dimensional polar HoP mapping and slit star-body homeomorphism, geometric
reconnection transformations, and the semi-unbounded spherical HoP mapping under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2502_00304.isHomeomorph_iff_bijective_continuous_inv`: characterization of
  `IsHomeomorph` as bijectivity and continuity together with a continuous two-sided inverse.
- `Papers.arxiv_2502_00304.hopMap1D`, `Papers.arxiv_2502_00304.hopScaleHomeomorph`,
  `Papers.arxiv_2502_00304.sigmoidHomeomorphIoo`, and
  `Papers.arxiv_2502_00304.hopHomeomorph1D`: the 1-D HoP mapping $\hat{y} = a + \mathcal{B}(z)
  (b - a)$ and bundled homeomorphism $\mathbb{R} \simeq_t (a, b)$.
- `Papers.arxiv_2502_00304.unitDir2D`, `Papers.arxiv_2502_00304.hopPolarParams2D`,
  `Papers.arxiv_2502_00304.hopMap2D`,
  `Papers.arxiv_2502_00304.puncturedStarInteriorHomeomorph`,
  `Papers.arxiv_2502_00304.slitCircleAngleHomeomorph`, and
  `Papers.arxiv_2502_00304.hopSlitHomeomorph2D`: the 2-D polar HoP mapping, strict interior
  feasibility, omission of $\mathbf{y}_0$ and the $\theta = 0$ ray on $(0, 1) \times (0, 2\pi)$,
  the general punctured star-body interior homeomorphism, and the 2-D slit homeomorphism.
- `Papers.arxiv_2502_00304.polarCoord2D`, `Papers.arxiv_2502_00304.reconnectDir`, and
  `Papers.arxiv_2502_00304.reconnectScale`: 2-D polar reconnection $(r, \theta) \mapsto
  (|r|, \theta + \pi)$ and raw neural-network directional and radial reconnection maps.
- `Papers.arxiv_2502_00304.sphericalHopChart`,
  `Papers.arxiv_2502_00304.puncturedSpaceHomeomorphSpherical`,
  `Papers.arxiv_2502_00304.forall_nonneg_ray_mem_interior_of_not_bddAbove`,
  `Papers.arxiv_2502_00304.boundaryAngle`,
  `Papers.arxiv_2502_00304.boundaryAngle_eq_pi_div_two_sub_arctan_gauge`,
  `Papers.arxiv_2502_00304.continuous_boundaryAngle_of_convex`,
  `Papers.arxiv_2502_00304.sphericalHopMap`,
  `Papers.arxiv_2502_00304.sphericalHopHomeomorph`, and
  `Papers.arxiv_2502_00304.sphericalHopHomeomorphOfConvex`: the higher-dimensional spherical
  tangent chart, extended boundary angle $\phi \in (0, \pi/2]$, Minkowski-gauge continuity across
  bounded and unbounded rays for convex regions, unconditional interior feasibility, and spherical
  homeomorphisms onto punctured feasible interiors.
- `Papers.arxiv_2502_00304.not_continuous_rayExitDist_and_boundaryAngle_starConvex`: compact
  star-convex counterexample in $\mathbb{R}^2$ showing `rayExitDist` and `boundaryAngle` can jump
  on $S^1$ without radial continuity.

## Source correspondence

- `main.tex` (`arXiv:2502.00304v1`):
  - Section 3.2, Definition `\label{Homeomorphism_def}`:
    `isHomeomorph_iff_bijective_continuous_inv`.
  - Section 3.2, 1-D case, Eq. (3): `hopMap1D`, `hopScaleHomeomorph`,
    `sigmoidHomeomorphIoo`, `hopHomeomorph1D`, `hopMap1D_sigmoid_mem_Ioo`.
  - Section 3.2, 2-D case, Eqs. (4)–(5): `unitDir2D`, `hopPolarParams2D`,
    `hopMap2D`, `hopMap2D_mem_interior`, `hopMap2D_omits_center_and_positiveRay`,
    `puncturedStarInteriorHomeomorph`, `slitCircleAngleHomeomorph`, `hopSlitHomeomorph2D`.
  - Section 3.2, Eqs. (6)–(7) and
    Section 3.3, Eq. (10): `polarCoord2D`,
    `polarCoord2D_abs_add_pi_of_neg`, `reconnectDir`, `reconnectScale`,
    `reconnectScale_sigmoid_mem_Ico`.
  - Section 3.2, Eqs. (8)–(9) and Appendix B: `sphericalHopChart`,
    `puncturedSpaceHomeomorphSpherical`,
    `forall_nonneg_ray_mem_interior_of_not_bddAbove`, `boundaryAngle`,
    `boundaryAngle_eq_pi_div_two_sub_arctan_gauge`, `continuous_boundaryAngle_of_convex`,
    `sphericalHopMap`, `sphericalHopMap_mem_interior`, `sphericalHopHomeomorph`,
    `sphericalHopHomeomorphOfConvex`.

## Formalization Notes

- In Section 3.2, Eq. (4), for $r \in (0, 1)$ and $\theta \in (0, 2\pi)$, the
  polar HoP map $\hat{\mathbf{y}} = \mathbf{y}_0 + r \mathcal{R}(\mathbf{v}_\theta, C)
  \mathbf{v}_\theta$ omits the center $\mathbf{y}_0$ (since $r > 0$) and the open ray $\theta = 0$
  (since $\mathbf{v}_\theta \ne (1, 0)$ on $(0, 2\pi)$), as proved in
  `hopMap2D_omits_center_and_positiveRay`. Furthermore, a compact star-convex set $C \subset
  \mathbb{R}^2$ with $0 \in \mathrm{int}(C)$ can have discontinuous `rayExitDist` and
  `boundaryAngle` on $S^1$ (`not_continuous_rayExitDist_and_boundaryAngle_starConvex`). Under
  radial continuity (`Convex.IsStarBody` or `Convex ℝ C`), `hopSlitHomeomorph2D`,
  `sphericalHopHomeomorph`, and `sphericalHopHomeomorphOfConvex` establish the exact
  homeomorphisms.
-/

public section

open Filter Metric Set Topology
open scoped EuclideanSpace Pointwise

namespace Papers.arxiv_2502_00304

/-! ### Homeomorphism Characterization -/

section HomeomorphismCharacterization

/-- A map between topological spaces satisfies `IsHomeomorph` if and only if it is bijective and
continuous and admits a continuous two-sided inverse. -/
theorem isHomeomorph_iff_bijective_continuous_inv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (H : X → Y) :
    IsHomeomorph H ↔
      Function.Bijective H ∧ Continuous H ∧
        ∃ H_inv : Y → X,
          Function.LeftInverse H_inv H ∧ Function.RightInverse H_inv H ∧ Continuous H_inv := by
  refine ⟨fun hH ↦ ⟨hH.bijective, hH.continuous, hH.homeomorph.symm,
      hH.homeomorph.left_inv, hH.homeomorph.right_inv, hH.homeomorph.continuous_symm⟩, ?_⟩
  rintro ⟨_, hcont, H_inv, hleft, hright, hcont_inv⟩
  let e : X ≃ₜ Y :=
    { toFun := H
      invFun := H_inv
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hcont
      continuous_invFun := hcont_inv }
  exact e.isHomeomorph

end HomeomorphismCharacterization

/-! ### One-Dimensional HoP Mapping -/

section OneDimensionalHoP

/-- The one-dimensional HoP mapping `z ↦ a + B z * (b - a)` scaling an activation output `B z`
from `(0, 1)` into `(a, b)`. -/
def hopMap1D (a b : ℝ) (B : ℝ → ℝ) (z : ℝ) : ℝ := a + B z * (b - a)

/-- Unapplied definitional unfolding of `hopMap1D`. -/
theorem hopMap1D_def (a b : ℝ) (B : ℝ → ℝ) : hopMap1D a b B = fun z ↦ a + B z * (b - a) := (rfl)

@[simp, grind =]
theorem hopMap1D_apply (a b : ℝ) (B : ℝ → ℝ) (z : ℝ) :
    hopMap1D a b B z = a + B z * (b - a) := (rfl)

/-- If `a < b` and `B z ∈ Ioo 0 1`, then `hopMap1D a b B z ∈ Ioo a b`. -/
theorem hopMap1D_mem_Ioo {a b : ℝ} (hab : a < b) {B : ℝ → ℝ} {z : ℝ}
    (hBz : B z ∈ Ioo (0 : ℝ) 1) : hopMap1D a b B z ∈ Ioo a b := by
  have hsub : 0 < b - a := sub_pos.mpr hab
  exact ⟨by rw [hopMap1D_apply]; linarith [mul_pos hBz.1 hsub],
    by rw [hopMap1D_apply]; nlinarith [hBz.2]⟩

/-- Affine scaling homeomorphism `t ↦ a + t * (b - a)` from `Ioo 0 1` onto `Ioo a b`
for `a < b`. -/
noncomputable def hopScaleHomeomorph {a b : ℝ} (hab : a < b) : Ioo (0 : ℝ) 1 ≃ₜ Ioo a b where
  toFun t := ⟨a + (t : ℝ) * (b - a), hopMap1D_mem_Ioo (B := id) hab t.2⟩
  invFun y := ⟨((y : ℝ) - a) / (b - a), ⟨div_pos (sub_pos.mpr y.2.1) (sub_pos.mpr hab),
    (div_lt_one (sub_pos.mpr hab)).mpr (sub_lt_sub_right y.2.2 a)⟩⟩
  left_inv t := by ext; have := (sub_pos.mpr hab).ne'; dsimp only; field_simp; ring
  right_inv y := by ext; have := (sub_pos.mpr hab).ne'; dsimp only; field_simp; ring
  continuous_toFun :=
    (continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.sub continuous_const).div_const (b - a)).subtype_mk _

@[simp, grind =]
theorem coe_hopScaleHomeomorph_apply {a b : ℝ} (hab : a < b) (t : Ioo (0 : ℝ) 1) :
    (hopScaleHomeomorph hab t : ℝ) = a + (t : ℝ) * (b - a) := (rfl)

@[simp, grind =]
theorem coe_hopScaleHomeomorph_symm_apply {a b : ℝ} (hab : a < b) (y : Ioo a b) :
    ((hopScaleHomeomorph hab).symm y : ℝ) = ((y : ℝ) - a) / (b - a) := (rfl)

/-- Homeomorphism between `ℝ` and `Ioo 0 1` given by `Real.sigmoid` and `t ↦ -log (t⁻¹ - 1)`. -/
noncomputable def sigmoidHomeomorphIoo : ℝ ≃ₜ Ioo (0 : ℝ) 1 where
  toFun z := ⟨Real.sigmoid z, Real.sigmoid_pos z, Real.sigmoid_lt_one z⟩
  invFun t := -Real.log ((t : ℝ)⁻¹ - 1)
  left_inv z := by
    dsimp only; rw [Real.sigmoid_def, inv_inv, add_sub_cancel_left, Real.log_exp, neg_neg]
  right_inv t := by
    ext; dsimp only
    have hpos : 0 < (t : ℝ)⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ t.2.1).mpr t.2.2)
    rw [Real.sigmoid_def, neg_neg, Real.exp_log hpos, add_sub_cancel, inv_inv]
  continuous_toFun := continuous_sigmoid.subtype_mk _
  continuous_invFun :=
    (Continuous.log ((continuous_subtype_val.inv₀ fun t ↦ t.2.1.ne').sub continuous_const)
      fun t ↦ (sub_pos.mpr ((one_lt_inv₀ t.2.1).mpr t.2.2)).ne').neg

@[simp, grind =]
theorem coe_sigmoidHomeomorphIoo_apply (z : ℝ) :
    (sigmoidHomeomorphIoo z : ℝ) = Real.sigmoid z := (rfl)

@[simp, grind =]
theorem sigmoidHomeomorphIoo_symm_apply (t : Ioo (0 : ℝ) 1) :
    sigmoidHomeomorphIoo.symm t = -Real.log ((t : ℝ)⁻¹ - 1) := (rfl)

/-- Bundled one-dimensional HoP homeomorphism `ℝ ≃ₜ Ioo a b` for `a < b` via `Real.sigmoid`. -/
noncomputable def hopHomeomorph1D {a b : ℝ} (hab : a < b) : ℝ ≃ₜ Ioo a b :=
  sigmoidHomeomorphIoo.trans (hopScaleHomeomorph hab)

/-- Definitional unfolding of `hopHomeomorph1D`. -/
theorem hopHomeomorph1D_def {a b : ℝ} (hab : a < b) :
    hopHomeomorph1D hab = sigmoidHomeomorphIoo.trans (hopScaleHomeomorph hab) := (rfl)

@[simp, grind =]
theorem coe_hopHomeomorph1D_apply {a b : ℝ} (hab : a < b) (z : ℝ) :
    (hopHomeomorph1D hab z : ℝ) = hopMap1D a b Real.sigmoid z := (rfl)

@[simp, grind =]
theorem hopHomeomorph1D_symm_apply {a b : ℝ} (hab : a < b) (y : Ioo a b) :
    (hopHomeomorph1D hab).symm y = -Real.log ((((y : ℝ) - a) / (b - a))⁻¹ - 1) := (rfl)

/-- Every real input `z` maps strictly inside `Ioo a b` under `hopMap1D a b Real.sigmoid`. -/
theorem hopMap1D_sigmoid_mem_Ioo {a b : ℝ} (hab : a < b) (z : ℝ) :
    hopMap1D a b Real.sigmoid z ∈ Ioo a b := (hopHomeomorph1D hab z).2

end OneDimensionalHoP

/-! ### Private Normed-Space and Sphere Helpers -/

section PrivateHelpers

private lemma sphere_coe_ne_zero {E : Type*} [NormedAddCommGroup E]
    (u : sphere (0 : E) 1) : u.1 ≠ 0 := by
  intro h0
  have h1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  simp [h0] at h1

private noncomputable def unitSphereDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (hx : x ≠ 0) : sphere (0 : E) 1 :=
  ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private lemma continuous_unitSphereDir {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (hf : Continuous f) (hne : ∀ x, f x ≠ 0) :
    Continuous (fun x ↦ unitSphereDir (f x) (hne x)) :=
  (((continuous_norm.comp hf).inv₀ fun x ↦ norm_ne_zero_iff.mpr (hne x)).smul hf).subtype_mk _

private lemma norm_pos_smul_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 < s) (u : sphere (0 : E) 1) :
    ‖s • u.1‖ = s ∧ ‖s • u.1‖⁻¹ • (s • u.1) = u.1 := by
  have hnorm : ‖s • u.1‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, mem_sphere_zero_iff_norm.mp u.2, mul_one]
  exact ⟨hnorm, by rw [hnorm, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]⟩

private lemma mem_interior_neg_vadd_iff {E : Type*} [NormedAddCommGroup E]
    {C : Set E} {y₀ z : E} :
    z ∈ interior ((-y₀) +ᵥ C) ↔ y₀ + z ∈ interior C := by
  have himg : ((Homeomorph.vadd y₀) : E → E) '' ((-y₀) +ᵥ C) = C := Set.ext fun w ↦
    ⟨fun ⟨_, ⟨u, hu, heq₁⟩, heq₂⟩ ↦ by
      have hwu : w = u := by
        change y₀ + _ = w at heq₂
        change -y₀ + u = _ at heq₁
        rw [← heq₂, ← heq₁, add_neg_cancel_left]
      rwa [hwu],
     fun hw ↦ ⟨-y₀ + w, ⟨w, hw, rfl⟩, add_neg_cancel_left y₀ w⟩⟩
  have hint := (Homeomorph.vadd y₀).image_interior ((-y₀) +ᵥ C)
  rw [himg] at hint
  rw [← hint]
  exact ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨w, hw, heq⟩ ↦ add_left_cancel heq ▸ hw⟩

private lemma isStarBody_mem_interior_iff_norm_lt_radialFun {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Set E}
    (hL : Convex.IsStarBody L) {x : E} (hx : x ≠ 0) :
    x ∈ interior L ↔ ‖x‖ < Convex.radialFun L (‖x‖⁻¹ • x) := by
  let e : E ≃ₜ E :=
    { toFun := Convex.radialScaleFromBall L
      invFun := Convex.radialScaleToBall L
      left_inv := hL.radialScaleToBall_radialScaleFromBall
      right_inv := hL.radialScaleFromBall_radialScaleToBall
      continuous_toFun := hL.continuous_radialScaleFromBall
      continuous_invFun := hL.continuous_radialScaleToBall }
  have himg : e '' closedBall (0 : E) 1 = L := Set.ext fun z ↦
    ⟨fun ⟨_, hw, heq⟩ ↦ heq ▸ hL.mapsTo_radialScaleFromBall hw,
     fun hz ↦ ⟨e.symm z, hL.mapsTo_radialScaleToBall hz, e.apply_symm_apply z⟩⟩
  have hball : interior (closedBall (0 : E) 1) = ball (0 : E) 1 := by
    rcases subsingleton_or_nontrivial E with hsub | _
    · have hcb : closedBall (0 : E) 1 = univ := eq_univ_of_forall fun y ↦ by
        rw [Subsingleton.elim y 0]; exact mem_closedBall_self zero_le_one
      have hb : ball (0 : E) 1 = univ := eq_univ_of_forall fun y ↦ by
        rw [Subsingleton.elim y 0]; exact mem_ball_self zero_lt_one
      rw [hcb, hb, interior_univ]
    · exact interior_closedBall (0 : E) one_ne_zero
  have hint : interior L = e '' ball (0 : E) 1 := by
    rw [← himg, ← e.image_interior, hball]
  have hrad_pos : 0 < Convex.radialFun L (‖x‖⁻¹ • x) :=
    hL.radialFun_pos (sphere_coe_ne_zero (unitSphereDir x hx))
  have hnorm_iff : Convex.radialScaleToBall L x ∈ ball (0 : E) 1 ↔
      ‖x‖ < Convex.radialFun L (‖x‖⁻¹ • x) := by
    rw [mem_ball_zero_iff, Convex.radialScaleToBall_of_ne_zero L hx, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hrad_pos.le), inv_mul_lt_iff₀ hrad_pos, mul_one]
  rw [hint, ← hnorm_iff]
  refine ⟨?_, fun hmem ↦ ⟨e.symm x, hmem, e.apply_symm_apply x⟩⟩
  rintro ⟨w, hw, hw_eq⟩
  have hwe : w = Convex.radialScaleToBall L x := (e.symm_apply_eq.mpr hw_eq.symm).symm
  exact hwe ▸ hw

private lemma isStarBody_neg_vadd_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {y₀ : E} (hC : Convex.IsStarBody ((-y₀) +ᵥ C)) :
    IsCompact C ∧ StarConvex ℝ y₀ C ∧ y₀ ∈ interior C ∧
      ∀ v ≠ 0, BddAbove {t : ℝ | 0 ≤ t ∧ y₀ + t • v ∈ interior C} := by
  have hC_eq : y₀ +ᵥ ((-y₀) +ᵥ C) = C := vadd_neg_vadd y₀ C
  have hcpt : IsCompact C := hC_eq ▸ hC.isCompact.vadd y₀
  refine ⟨hcpt, ?_, ?_, fun v hv ↦ ?_⟩
  · rw [← hC_eq]
    rintro _ ⟨z, hz, rfl⟩ a b _ hb hab
    refine ⟨b • z, hC.starConvex.smul_mem hz hb (by linarith), ?_⟩
    simp only [vadd_eq_add]
    rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul]
  · simpa using mem_interior_neg_vadd_iff.mp hC.zero_mem_interior
  · obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall y₀
    refine ⟨R / ‖v‖, fun t ht ↦ (le_div_iff₀ (norm_pos_iff.mpr hv)).mpr ?_⟩
    have hnorm := mem_closedBall_iff_norm.mp (hR (interior_subset ht.2))
    rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at hnorm

end PrivateHelpers

/-! ### Two-Dimensional Polar HoP Mapping and Star-Body Homeomorphisms -/

section TwoDimensionalHoP

/-- The planar unit direction vector `(cos θ, sin θ) ∈ ℝ²` at polar angle `θ`. -/
noncomputable def unitDir2D (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos θ, Real.sin θ]

/-- Unapplied definitional unfolding of `unitDir2D`. -/
theorem unitDir2D_def :
    unitDir2D = fun θ : ℝ ↦ (!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2)) := (rfl)

@[simp, grind =]
theorem unitDir2D_apply_zero (θ : ℝ) : unitDir2D θ 0 = Real.cos θ := (rfl)

@[simp, grind =]
theorem unitDir2D_apply_one (θ : ℝ) : unitDir2D θ 1 = Real.sin θ := (rfl)

@[simp, grind =]
theorem unitDir2D_zero : unitDir2D 0 = EuclideanSpace.single 0 (1 : ℝ) := by
  ext i; fin_cases i <;> simp [unitDir2D_def]

@[simp, grind =]
theorem norm_unitDir2D (θ : ℝ) : ‖unitDir2D θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

/-- Every `unitDir2D θ` lies on the Euclidean unit circle `sphere 0 1`. -/
theorem unitDir2D_mem_sphere (θ : ℝ) :
    unitDir2D θ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  mem_sphere_zero_iff_norm.mpr (norm_unitDir2D θ)

/-- Every `unitDir2D θ` is nonzero. -/
theorem unitDir2D_ne_zero (θ : ℝ) : unitDir2D θ ≠ 0 :=
  sphere_coe_ne_zero ⟨unitDir2D θ, unitDir2D_mem_sphere θ⟩

@[simp, grind =]
theorem unitDir2D_add_two_pi (θ : ℝ) : unitDir2D (θ + 2 * Real.pi) = unitDir2D θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

@[simp, grind =]
theorem unitDir2D_add_pi (θ : ℝ) : unitDir2D (θ + Real.pi) = -unitDir2D θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- `unitDir2D` is continuous on `ℝ`. -/
theorem continuous_unitDir2D : Continuous unitDir2D := by
  have hfun : unitDir2D = fun θ ↦
      (TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm (Circle.exp θ)).1 :=
    funext fun θ ↦ (TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_symm_exp θ).symm
  rw [hfun]
  exact continuous_subtype_val.comp
    (TauCeti.EuclideanSpace.sphereHomeomorphCircle.continuous_symm.comp Circle.exp.continuous)

/-- On `(0, 2π)`, `unitDir2D θ` never equals `(1, 0) = unitDir2D 0`. -/
theorem unitDir2D_ne_unitDir2D_zero {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    unitDir2D θ ≠ unitDir2D 0 := by
  intro heq
  have hcos : Real.cos θ = 1 := by simpa using congrArg (fun x ↦ x 0) heq
  have hneg : -(2 * Real.pi) < θ := by linarith [hθ.1, Real.pi_pos]
  exact hθ.1.ne' ((Real.cos_eq_one_iff_of_lt_of_lt hneg hθ.2).mp hcos)

/-- Polar parameter scaling `(zθ, zr) ↦ (2π B(zθ), B(zr))` for the 2-D HoP mapping. -/
noncomputable def hopPolarParams2D (B : ℝ → ℝ) (zθ zr : ℝ) : ℝ × ℝ :=
  (2 * Real.pi * B zθ, B zr)

/-- Unapplied definitional unfolding of `hopPolarParams2D`. -/
theorem hopPolarParams2D_def (B : ℝ → ℝ) :
    hopPolarParams2D B = fun zθ zr ↦ (2 * Real.pi * B zθ, B zr) := (rfl)

@[simp, grind =]
theorem hopPolarParams2D_apply (B : ℝ → ℝ) (zθ zr : ℝ) :
    hopPolarParams2D B zθ zr = (2 * Real.pi * B zθ, B zr) := (rfl)

/-- If `B` maps into `Ioo 0 1`, then `hopPolarParams2D B zθ zr` lies in
`Ioo 0 (2π) × Ioo 0 1`. -/
theorem hopPolarParams2D_mem_Ioo {B : ℝ → ℝ} {zθ zr : ℝ}
    (hzθ : B zθ ∈ Ioo (0 : ℝ) 1) (hzr : B zr ∈ Ioo (0 : ℝ) 1) :
    (hopPolarParams2D B zθ zr).1 ∈ Ioo (0 : ℝ) (2 * Real.pi) ∧
      (hopPolarParams2D B zθ zr).2 ∈ Ioo (0 : ℝ) 1 :=
  ⟨⟨mul_pos Real.two_pi_pos hzθ.1, mul_lt_of_lt_one_right Real.two_pi_pos hzθ.2⟩, hzr⟩

/-- Two-dimensional polar HoP map `y₀ + (r * rayExitDist C y₀ (unitDir2D θ)) • unitDir2D θ`. -/
noncomputable def hopMap2D (C : Set (EuclideanSpace ℝ (Fin 2)))
    (y₀ : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  y₀ + (r * rayExitDist C y₀ (unitDir2D θ)) • unitDir2D θ

/-- Unapplied definitional unfolding of `hopMap2D`. -/
theorem hopMap2D_def (C : Set (EuclideanSpace ℝ (Fin 2))) (y₀ : EuclideanSpace ℝ (Fin 2)) :
    hopMap2D C y₀ = fun r θ ↦ y₀ + (r * rayExitDist C y₀ (unitDir2D θ)) • unitDir2D θ := (rfl)

@[simp, grind =]
theorem hopMap2D_apply (C : Set (EuclideanSpace ℝ (Fin 2)))
    (y₀ : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ) :
    hopMap2D C y₀ r θ = y₀ + (r * rayExitDist C y₀ (unitDir2D θ)) • unitDir2D θ := (rfl)

/-- Strict interior feasibility of `hopMap2D` for `r ∈ Ioo 0 1` along bounded rays. -/
theorem hopMap2D_mem_interior {C : Set (EuclideanSpace ℝ (Fin 2))}
    {y₀ : EuclideanSpace ℝ (Fin 2)} {r θ : ℝ}
    (hstar : StarConvex ℝ y₀ C) (hy₀ : y₀ ∈ interior C)
    (hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ y₀ + t • unitDir2D θ ∈ interior C})
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    hopMap2D C y₀ r θ ∈ interior C := by
  have htStar := rayExitDist_pos_of_mem_interior hy₀ (unitDir2D_ne_zero θ) hbdd
  exact ray_mem_interior_of_lt_rayExitDist hstar hy₀ (mul_nonneg hr.1.le htStar.le)
    (mul_lt_of_lt_one_left htStar hr.2)

/-- Feasibility of `hopMap2D` in `C` under the hypotheses of `hopMap2D_mem_interior`. -/
theorem hopMap2D_mem {C : Set (EuclideanSpace ℝ (Fin 2))}
    {y₀ : EuclideanSpace ℝ (Fin 2)} {r θ : ℝ}
    (hstar : StarConvex ℝ y₀ C) (hy₀ : y₀ ∈ interior C)
    (hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ y₀ + t • unitDir2D θ ∈ interior C})
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    hopMap2D C y₀ r θ ∈ C :=
  interior_subset (hopMap2D_mem_interior hstar hy₀ hbdd hr)

/-- On `(r, θ) ∈ Ioo 0 1 × Ioo 0 (2π)`, `hopMap2D C y₀ r θ` omits both the center `y₀` and the
nonnegative ray `{y₀ + t • unitDir2D 0 | 0 ≤ t}`. -/
theorem hopMap2D_omits_center_and_positiveRay {C : Set (EuclideanSpace ℝ (Fin 2))}
    {y₀ : EuclideanSpace ℝ (Fin 2)} {r θ : ℝ} (hy₀ : y₀ ∈ interior C)
    (hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ y₀ + t • unitDir2D θ ∈ interior C})
    (hr : r ∈ Ioo (0 : ℝ) 1) (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    hopMap2D C y₀ r θ ≠ y₀ ∧
      ¬ ∃ t : ℝ, 0 ≤ t ∧ hopMap2D C y₀ r θ = y₀ + t • unitDir2D 0 := by
  set s : ℝ := r * rayExitDist C y₀ (unitDir2D θ)
  have hs_pos : 0 < s :=
    mul_pos hr.1 (rayExitDist_pos_of_mem_interior hy₀ (unitDir2D_ne_zero θ) hbdd)
  refine ⟨fun heq ↦ smul_ne_zero hs_pos.ne' (unitDir2D_ne_zero θ)
      (by simpa [hopMap2D_apply, s] using heq), ?_⟩
  rintro ⟨t, ht, heq⟩
  have hsmul : s • unitDir2D θ = t • unitDir2D 0 := add_left_cancel heq
  have hst : s = t := by
    simpa [norm_smul, Real.norm_of_nonneg hs_pos.le, Real.norm_of_nonneg ht] using
      congrArg norm hsmul
  subst hst
  exact unitDir2D_ne_unitDir2D_zero hθ (smul_right_injective _ hs_pos.ne' hsmul)

/-- If `(-y₀) +ᵥ C` is a star body, then `rayExitDist C y₀ v = Convex.radialFun ((-y₀) +ᵥ C) v`
for every nonzero vector `v`. -/
theorem rayExitDist_eq_radialFun_of_isStarBody {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {y₀ v : E}
    (hC : Convex.IsStarBody ((-y₀) +ᵥ C)) (hv : v ≠ 0) :
    rayExitDist C y₀ v = Convex.radialFun ((-y₀) +ᵥ C) v := by
  obtain ⟨hcpt, _, hy₀_int, _⟩ := isStarBody_neg_vadd_props hC
  refine rayExitDist_eq_radialFun_of_openSegment_subset_interior hcpt hy₀_int ?_ hv
  intro y hy z hz
  rw [openSegment_eq_image'] at hz
  rcases hz with ⟨t, ht, rfl⟩
  rw [← mem_interior_neg_vadd_iff]
  by_cases hsub0 : y - y₀ = 0
  · simpa [hsub0] using hC.zero_mem_interior
  · have htz_ne : t • (y - y₀) ≠ 0 := smul_ne_zero ht.1.ne' hsub0
    rw [isStarBody_mem_interior_iff_norm_lt_radialFun hC htz_ne]
    have hunit : ‖t • (y - y₀)‖⁻¹ • (t • (y - y₀)) = ‖y - y₀‖⁻¹ • (y - y₀) := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le, mul_inv, smul_smul,
        mul_comm t⁻¹ ‖y - y₀‖⁻¹, mul_assoc, inv_mul_cancel₀ ht.1.ne', mul_one]
    have hy_sub : y - y₀ ∈ (-y₀) +ᵥ C := ⟨y, hy, by simp [sub_eq_add_neg, add_comm]⟩
    have hle := (Convex.mem_iff_norm_le_radialFun hC.isCompact hC.starConvex hsub0).mp hy_sub
    rw [hunit, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hsub0) ht.2).trans_le hle

/-- General punctured star-body interior homeomorphism: for any star body `L ⊆ E`, radial polar
scaling `(r, u) ↦ (r * radialFun L u) • u` is a homeomorphism from `Ioo 0 1 × sphere 0 1` onto
`{x : E // x ∈ interior L ∧ x ≠ 0}`. -/
noncomputable def puncturedStarInteriorHomeomorph {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Set E} (hL : Convex.IsStarBody L) :
    Ioo (0 : ℝ) 1 × sphere (0 : E) 1 ≃ₜ {x : E // x ∈ interior L ∧ x ≠ 0} where
  toFun p := ⟨(p.1.1 * Convex.radialFun L p.2.1) • p.2.1, by
    have hrad := hL.radialFun_pos (sphere_coe_ne_zero p.2)
    have hs := mul_pos p.1.2.1 hrad
    have hx_ne := smul_ne_zero hs.ne' (sphere_coe_ne_zero p.2)
    obtain ⟨hnorm, hunit⟩ := norm_pos_smul_unit hs p.2
    refine ⟨(isStarBody_mem_interior_iff_norm_lt_radialFun hL hx_ne).mpr ?_, hx_ne⟩
    rw [hunit, hnorm]
    exact mul_lt_of_lt_one_left hrad p.1.2.2⟩
  invFun x :=
    let u := unitSphereDir x.1 x.2.2
    (⟨‖x.1‖ / Convex.radialFun L u.1, by
      have hrad := hL.radialFun_pos (sphere_coe_ne_zero u)
      exact ⟨div_pos (norm_pos_iff.mpr x.2.2) hrad,
        (div_lt_one hrad).mpr
          ((isStarBody_mem_interior_iff_norm_lt_radialFun hL x.2.2).mp x.2.1)⟩⟩, u)
  left_inv p := by
    have hrad := hL.radialFun_pos (sphere_coe_ne_zero p.2)
    obtain ⟨hnorm, hunit⟩ := norm_pos_smul_unit (mul_pos p.1.2.1 hrad) p.2
    ext <;> dsimp only [unitSphereDir]
    · rw [hunit, hnorm, mul_div_cancel_right₀ _ hrad.ne']
    · exact hunit
  right_inv x := by
    have hrad := hL.radialFun_pos (sphere_coe_ne_zero (unitSphereDir x.1 x.2.2))
    dsimp only [unitSphereDir] at hrad
    ext; dsimp only [unitSphereDir]
    rw [div_mul_cancel₀ _ hrad.ne', smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr x.2.2), one_smul]
  continuous_toFun :=
    (((continuous_subtype_val.comp continuous_fst).mul
      (hL.continuous_radialFun.comp continuous_snd)).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := by
    have hsph := continuous_unitSphereDir
      (f := fun x : {x : E // x ∈ interior L ∧ x ≠ 0} ↦ x.1)
      continuous_subtype_val fun x ↦ x.2.2
    refine Continuous.prodMk ?_ hsph
    exact ((continuous_norm.comp continuous_subtype_val).div
      (hL.continuous_radialFun.comp hsph) fun _ ↦
        (hL.radialFun_pos (sphere_coe_ne_zero _)).ne').subtype_mk _

@[simp, grind =]
theorem coe_puncturedStarInteriorHomeomorph_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Set E} (hL : Convex.IsStarBody L)
    (p : Ioo (0 : ℝ) 1 × sphere (0 : E) 1) :
    (puncturedStarInteriorHomeomorph hL p : E) = (p.1.1 * Convex.radialFun L p.2.1) • p.2.1 :=
  (rfl)

private lemma circle_exp_sub_pi (θ : ℝ) : Circle.exp (θ - Real.pi) = -Circle.exp θ := by
  ext
  rw [Circle.coe_exp, Circle.coe_neg, Circle.coe_exp, Complex.ofReal_sub, sub_mul,
    Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

private lemma circle_exp_add_pi (θ : ℝ) : Circle.exp (θ + Real.pi) = -Circle.exp θ := by
  ext
  rw [Circle.coe_exp, Circle.coe_neg, Circle.coe_exp, Complex.ofReal_add, add_mul,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma arg_neg_ne_pi_of_ne_one {z : Circle} (hz : z ≠ 1) :
    Complex.arg ((-z : Circle) : ℂ) ≠ Real.pi := by
  intro hpi
  have hexp := congrArg Circle.exp hpi
  have hpi_neg : Circle.exp Real.pi = -1 := by simpa using circle_exp_add_pi 0
  rw [Circle.exp_arg, hpi_neg, neg_inj] at hexp
  exact hz hexp

private lemma sphereHomeomorphCircle_ne_one_of_ne_unitDir2D_zero
    {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1} (hu : u.1 ≠ unitDir2D 0) :
    TauCeti.EuclideanSpace.sphereHomeomorphCircle u ≠ 1 := by
  intro h1
  apply hu
  have hsymm := congrArg TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm h1
  rw [Homeomorph.symm_apply_apply] at hsymm
  have h0 := TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_symm_exp 0
  rw [Circle.exp_zero] at h0
  exact (congrArg Subtype.val hsymm).trans h0

/-- Homeomorphism `θ ↦ unitDir2D θ` between `Ioo 0 (2π)` and the slit unit circle
`{u : sphere 0 1 // u.1 ≠ unitDir2D 0}` in `ℝ²`. -/
noncomputable def slitCircleAngleHomeomorph :
    Ioo (0 : ℝ) (2 * Real.pi) ≃ₜ
      {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 // u.1 ≠ unitDir2D 0} where
  toFun θ := ⟨⟨unitDir2D θ.1, unitDir2D_mem_sphere θ.1⟩, unitDir2D_ne_unitDir2D_zero θ.2⟩
  invFun u :=
    ⟨Complex.arg ((-(TauCeti.EuclideanSpace.sphereHomeomorphCircle u.1) : Circle) : ℂ) +
        Real.pi, by
      have hlt := lt_of_le_of_ne (Complex.arg_le_pi _)
        (arg_neg_ne_pi_of_ne_one (sphereHomeomorphCircle_ne_one_of_ne_unitDir2D_zero u.2))
      have hgt := Complex.neg_pi_lt_arg
        ((-(TauCeti.EuclideanSpace.sphereHomeomorphCircle u.1) : Circle) : ℂ)
      exact ⟨by linarith, by linarith⟩⟩
  left_inv θ := by
    ext; dsimp only
    have hφ : TauCeti.EuclideanSpace.sphereHomeomorphCircle
        ⟨unitDir2D θ.1, unitDir2D_mem_sphere θ.1⟩ = Circle.exp θ.1 := by
      apply TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm.injective
      rw [Homeomorph.symm_apply_apply]
      ext i
      exact (congrArg (fun x ↦ x i)
        (TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_symm_exp θ.1)).symm
    rw [hφ, ← circle_exp_sub_pi θ.1,
      Circle.arg_exp (by linarith [θ.2.1]) (by linarith [θ.2.2]), sub_add_cancel]
  right_inv u := by
    refine Subtype.ext (Subtype.ext ?_)
    set z : Circle := TauCeti.EuclideanSpace.sphereHomeomorphCircle u.1
    set φ : ℝ := Complex.arg ((-z : Circle) : ℂ) + Real.pi
    change unitDir2D φ = u.1.1
    have hexp : Circle.exp φ = z := by
      dsimp only [φ]; rw [circle_exp_add_pi, Circle.exp_arg, neg_neg]
    have hcoe := TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_symm_exp φ
    change (TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm (Circle.exp φ)).1 = unitDir2D φ
      at hcoe
    rw [← hcoe, hexp]
    simp [z]
  continuous_toFun :=
    (continuous_unitDir2D.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _
  continuous_invFun := by
    refine (Continuous.add ?_ continuous_const).subtype_mk _
    rw [continuous_iff_continuousAt]
    intro u
    let f : {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 // u.1 ≠ unitDir2D 0} → ℂ :=
      fun v ↦ ((-TauCeti.EuclideanSpace.sphereHomeomorphCircle v.1 : Circle) : ℂ)
    have hf : Continuous f := continuous_subtype_val.comp
      ((TauCeti.EuclideanSpace.sphereHomeomorphCircle.continuous.comp continuous_subtype_val).neg)
    have hslit : f u ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.mpr
      ⟨arg_neg_ne_pi_of_ne_one (sphereHomeomorphCircle_ne_one_of_ne_unitDir2D_zero u.2),
        Circle.coe_ne_zero _⟩
    exact (Complex.continuousAt_arg hslit).comp hf.continuousAt

@[simp, grind =]
theorem coe_slitCircleAngleHomeomorph_apply (θ : Ioo (0 : ℝ) (2 * Real.pi)) :
    ((slitCircleAngleHomeomorph θ).1 : EuclideanSpace ℝ (Fin 2)) = unitDir2D θ.1 := (rfl)

/-- **Two-dimensional slit star-body HoP homeomorphism**: when `(-y₀) +ᵥ C` is a star body in
`ℝ²`, `(r, θ) ↦ hopMap2D C y₀ r θ` is a homeomorphism from `Ioo 0 1 × Ioo 0 (2π)` onto the slit
open feasible region `{y ∈ interior C | ¬ ∃ t ≥ 0, y = y₀ + t • unitDir2D 0}`. -/
noncomputable def hopSlitHomeomorph2D {C : Set (EuclideanSpace ℝ (Fin 2))}
    {y₀ : EuclideanSpace ℝ (Fin 2)} (hC : Convex.IsStarBody ((-y₀) +ᵥ C)) :
    Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) (2 * Real.pi) ≃ₜ
      {y : EuclideanSpace ℝ (Fin 2) //
        y ∈ interior C ∧ ¬ ∃ t : ℝ, 0 ≤ t ∧ y = y₀ + t • unitDir2D 0} where
  toFun p :=
    let hp := isStarBody_neg_vadd_props hC
    ⟨hopMap2D C y₀ p.1.1 p.2.1,
      hopMap2D_mem_interior hp.2.1 hp.2.2.1 (hp.2.2.2 _ (unitDir2D_ne_zero p.2.1)) p.1.2,
      (hopMap2D_omits_center_and_positiveRay hp.2.2.1
        (hp.2.2.2 _ (unitDir2D_ne_zero p.2.1)) p.1.2 p.2.2).2⟩
  invFun y :=
    have hne : y.1 - y₀ ≠ 0 := fun h0 ↦ y.2.2 ⟨0, le_rfl, by simp [sub_eq_zero.mp h0]⟩
    let u := unitSphereDir (y.1 - y₀) hne
    have hu0 : u.1 ≠ unitDir2D 0 := fun hdir ↦ y.2.2 ⟨‖y.1 - y₀‖, norm_nonneg _, by
      have hmul : ‖y.1 - y₀‖ • u.1 = y.1 - y₀ := by
        dsimp only [u, unitSphereDir]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]
      exact (add_sub_cancel y₀ y.1).symm.trans
        (congrArg (y₀ + ·) (hmul.symm.trans (congrArg (‖y.1 - y₀‖ • ·) hdir)))⟩
    (⟨‖y.1 - y₀‖ / Convex.radialFun ((-y₀) +ᵥ C) u.1, by
      have hrad := hC.radialFun_pos (sphere_coe_ne_zero u)
      have hint : y.1 - y₀ ∈ interior ((-y₀) +ᵥ C) :=
        mem_interior_neg_vadd_iff.mpr (by simpa using y.2.1)
      exact ⟨div_pos (norm_pos_iff.mpr hne) hrad,
        (div_lt_one hrad).mpr
          ((isStarBody_mem_interior_iff_norm_lt_radialFun hC hne).mp hint)⟩⟩,
     slitCircleAngleHomeomorph.symm ⟨u, hu0⟩)
  left_inv p := by
    have hrad_eq := rayExitDist_eq_radialFun_of_isStarBody hC (unitDir2D_ne_zero p.2.1)
    have hrad_pos := hC.radialFun_pos (unitDir2D_ne_zero p.2.1)
    have hs_pos : 0 < p.1.1 * rayExitDist C y₀ (unitDir2D p.2.1) :=
      hrad_eq ▸ mul_pos p.1.2.1 hrad_pos
    obtain ⟨hnorm, hunit⟩ := norm_pos_smul_unit hs_pos
      ⟨unitDir2D p.2.1, unitDir2D_mem_sphere p.2.1⟩
    dsimp only at hnorm hunit
    have hsub : hopMap2D C y₀ p.1.1 p.2.1 - y₀ =
        (p.1.1 * rayExitDist C y₀ (unitDir2D p.2.1)) • unitDir2D p.2.1 := by
      simp [hopMap2D_apply]
    refine Prod.ext (Subtype.ext ?_) ?_
    · dsimp only [unitSphereDir]
      rw [hsub, hunit, hnorm, hrad_eq, mul_div_cancel_right₀ _ hrad_pos.ne']
    · have hu_eq : (⟨unitSphereDir (hopMap2D C y₀ p.1.1 p.2.1 - y₀)
          (by rw [hsub]; exact smul_ne_zero hs_pos.ne' (unitDir2D_ne_zero p.2.1)),
          by dsimp only [unitSphereDir]; rw [hsub, hunit]; exact
            unitDir2D_ne_unitDir2D_zero p.2.2⟩ :
          {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 // u.1 ≠ unitDir2D 0}) =
          slitCircleAngleHomeomorph p.2 := by
        ext1; ext1; dsimp only [unitSphereDir]; rw [hsub, hunit]; rfl
      dsimp only
      rw [hu_eq, Homeomorph.symm_apply_apply]
  right_inv y := by
    have hne : y.1 - y₀ ≠ 0 := fun h0 ↦ y.2.2 ⟨0, le_rfl, by simp [sub_eq_zero.mp h0]⟩
    set u := unitSphereDir (y.1 - y₀) hne
    have hu0 : u.1 ≠ unitDir2D 0 := fun hdir ↦ y.2.2 ⟨‖y.1 - y₀‖, norm_nonneg _, by
      have hmul : ‖y.1 - y₀‖ • u.1 = y.1 - y₀ := by
        dsimp only [u, unitSphereDir]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]
      exact (add_sub_cancel y₀ y.1).symm.trans
        (congrArg (y₀ + ·) (hmul.symm.trans (congrArg (‖y.1 - y₀‖ • ·) hdir)))⟩
    have hθ_dir : unitDir2D (slitCircleAngleHomeomorph.symm ⟨u, hu0⟩).1 = u.1 := by
      have h := congrArg (fun v ↦ v.1.1) (slitCircleAngleHomeomorph.right_inv ⟨u, hu0⟩)
      exact h
    have hrad_pos := hC.radialFun_pos (sphere_coe_ne_zero u)
    ext; dsimp only [hopMap2D]
    rw [hθ_dir, rayExitDist_eq_radialFun_of_isStarBody hC (sphere_coe_ne_zero u),
      div_mul_cancel₀ _ hrad_pos.ne']
    dsimp only [u, unitSphereDir]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul, add_sub_cancel]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hfun : (fun p : Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) (2 * Real.pi) ↦
        hopMap2D C y₀ p.1.1 p.2.1) = fun p ↦ y₀ +
        (p.1.1 * Convex.radialFun ((-y₀) +ᵥ C) (unitDir2D p.2.1)) • unitDir2D p.2.1 :=
      funext fun p ↦ by
        rw [hopMap2D_apply, rayExitDist_eq_radialFun_of_isStarBody hC (unitDir2D_ne_zero p.2.1)]
    rw [hfun]
    have hdir : Continuous (fun p : Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) (2 * Real.pi) ↦
        (⟨unitDir2D p.2.1, unitDir2D_mem_sphere p.2.1⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
      (continuous_unitDir2D.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _
    exact continuous_const.add (((continuous_subtype_val.comp continuous_fst).mul
      (hC.continuous_radialFun.comp hdir)).smul (continuous_subtype_val.comp hdir))
  continuous_invFun := by
    have hsub : Continuous (fun y : {y : EuclideanSpace ℝ (Fin 2) //
        y ∈ interior C ∧ ¬ ∃ t : ℝ, 0 ≤ t ∧ y = y₀ + t • unitDir2D 0} ↦ y.1 - y₀) :=
      continuous_subtype_val.sub continuous_const
    have hsph := continuous_unitSphereDir hsub fun y ↦
      fun h0 ↦ y.2.2 ⟨0, le_rfl, by simp [sub_eq_zero.mp h0]⟩
    refine Continuous.prodMk ?_
      (slitCircleAngleHomeomorph.continuous_symm.comp (hsph.subtype_mk _))
    exact ((continuous_norm.comp hsub).div (hC.continuous_radialFun.comp hsph) fun _ ↦
      (hC.radialFun_pos (sphere_coe_ne_zero _)).ne').subtype_mk _

@[simp, grind =]
theorem coe_hopSlitHomeomorph2D_apply {C : Set (EuclideanSpace ℝ (Fin 2))}
    {y₀ : EuclideanSpace ℝ (Fin 2)} (hC : Convex.IsStarBody ((-y₀) +ᵥ C))
    (p : Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) (2 * Real.pi)) :
    (hopSlitHomeomorph2D hC p : EuclideanSpace ℝ (Fin 2)) = hopMap2D C y₀ p.1.1 p.2.1 := (rfl)

end TwoDimensionalHoP

/-! ### Geometric Reconnection -/

section GeometricReconnection

/-- Two-dimensional polar coordinate evaluation `(r, θ) ↦ r • unitDir2D θ`. -/
noncomputable def polarCoord2D (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) := r • unitDir2D θ

/-- Unapplied definitional unfolding of `polarCoord2D`. -/
theorem polarCoord2D_def : polarCoord2D = fun r θ : ℝ ↦ r • unitDir2D θ := (rfl)

@[simp, grind =]
theorem polarCoord2D_apply (r θ : ℝ) : polarCoord2D r θ = r • unitDir2D θ := (rfl)

/-- First Cartesian coordinate of `polarCoord2D r θ`. -/
@[grind =]
theorem polarCoord2D_apply_zero (r θ : ℝ) : polarCoord2D r θ 0 = r * Real.cos θ := by
  simp [polarCoord2D_def]

/-- Second Cartesian coordinate of `polarCoord2D r θ`. -/
@[grind =]
theorem polarCoord2D_apply_one (r θ : ℝ) : polarCoord2D r θ 1 = r * Real.sin θ := by
  simp [polarCoord2D_def]

/-- At zero radius, `polarCoord2D 0 θ` collapses to the origin for every angle `θ`. -/
@[grind =]
theorem polarCoord2D_zero_left (θ : ℝ) : polarCoord2D 0 θ = 0 := by
  simp [polarCoord2D_def]

/-- At unit radius, `polarCoord2D 1 θ` equals `unitDir2D θ`. -/
@[grind =]
theorem polarCoord2D_one_left (θ : ℝ) : polarCoord2D 1 θ = unitDir2D θ := by
  simp [polarCoord2D_def]

/-- Euclidean norm of `polarCoord2D r θ` equals `|r|`. -/
@[grind =]
theorem norm_polarCoord2D (r θ : ℝ) : ‖polarCoord2D r θ‖ = |r| := by
  rw [polarCoord2D_def, norm_smul, norm_unitDir2D, Real.norm_eq_abs, mul_one]

/-- Negating `r` and shifting `θ` by `π` leaves `polarCoord2D` invariant. -/
@[grind =]
theorem polarCoord2D_neg_add_pi (r θ : ℝ) :
    polarCoord2D (-r) (θ + Real.pi) = polarCoord2D r θ := by
  rw [polarCoord2D_apply, polarCoord2D_apply, unitDir2D_add_pi, smul_neg, neg_smul, neg_neg]

/-- Polar reconnection identity: for `r < 0`, replacing `(r, θ)` by `(|r|, θ + π)` preserves the
point represented in `ℝ²`. -/
theorem polarCoord2D_abs_add_pi_of_neg {r : ℝ} (hr : r < 0) (θ : ℝ) :
    polarCoord2D |r| (θ + Real.pi) = polarCoord2D r θ := by
  rw [abs_of_neg hr, polarCoord2D_neg_add_pi]

/-- Periodicity of `polarCoord2D` in `θ` with period `2 * π`. -/
@[grind =]
theorem polarCoord2D_add_two_pi (r θ : ℝ) :
    polarCoord2D r (θ + 2 * Real.pi) = polarCoord2D r θ := by
  rw [polarCoord2D_apply, polarCoord2D_apply, unitDir2D_add_two_pi]

/-- Directional reconnection sending `(zθ, zr)` to `‖zθ‖⁻¹ • zθ` for `0 ≤ zr` and to
`-(‖zθ‖⁻¹ • zθ)` for `zr < 0`. -/
noncomputable def reconnectDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (zθ : E) (zr : ℝ) : E :=
  if 0 ≤ zr then ‖zθ‖⁻¹ • zθ else -(‖zθ‖⁻¹ • zθ)

/-- Unapplied definitional unfolding of `reconnectDir`. -/
theorem reconnectDir_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    reconnectDir (E := E) = fun zθ zr ↦ if 0 ≤ zr then ‖zθ‖⁻¹ • zθ else -(‖zθ‖⁻¹ • zθ) := (rfl)

/-- Evaluation of `reconnectDir` when `0 ≤ zr`. -/
theorem reconnectDir_of_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (zθ : E) {zr : ℝ} (hzr : 0 ≤ zr) : reconnectDir zθ zr = ‖zθ‖⁻¹ • zθ :=
  ite_eq_left_iff.mpr fun h ↦ (h hzr).elim

/-- Evaluation of `reconnectDir` when `zr < 0`. -/
theorem reconnectDir_of_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (zθ : E) {zr : ℝ} (hzr : zr < 0) : reconnectDir zθ zr = -(‖zθ‖⁻¹ • zθ) :=
  ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hzr h).elim

@[simp, grind =]
theorem norm_reconnectDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {zθ : E} (hzθ : zθ ≠ 0) (zr : ℝ) : ‖reconnectDir zθ zr‖ = 1 := by
  dsimp only [reconnectDir]
  split_ifs <;> simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzθ)]

/-- For `zθ ≠ 0`, `reconnectDir zθ zr` lies on the unit sphere `sphere 0 1`. -/
theorem reconnectDir_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {zθ : E} (hzθ : zθ ≠ 0) (zr : ℝ) : reconnectDir zθ zr ∈ sphere (0 : E) 1 :=
  mem_sphere_zero_iff_norm.mpr (norm_reconnectDir hzθ zr)

/-- Antipodal invariance of `reconnectDir` for `zr ≠ 0`. -/
theorem reconnectDir_neg_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (zθ : E) {zr : ℝ} (hzr : zr ≠ 0) : reconnectDir (-zθ) (-zr) = reconnectDir zθ zr := by
  rcases lt_or_gt_of_ne hzr with hlt | hgt
  · rw [reconnectDir_of_neg zθ hlt, reconnectDir_of_nonneg (-zθ) (by linarith),
      norm_neg, smul_neg]
  · rw [reconnectDir_of_nonneg zθ hgt.le, reconnectDir_of_neg (-zθ) (by linarith),
      norm_neg, smul_neg, neg_neg]

/-- Radial angle-scale reconnection `zr ↦ B |zr|`. -/
def reconnectScale (B : ℝ → ℝ) (zr : ℝ) : ℝ := B |zr|

/-- Unapplied definitional unfolding of `reconnectScale`. -/
theorem reconnectScale_def (B : ℝ → ℝ) : reconnectScale B = fun zr ↦ B |zr| := (rfl)

@[simp, grind =]
theorem reconnectScale_apply (B : ℝ → ℝ) (zr : ℝ) : reconnectScale B zr = B |zr| := (rfl)

/-- Even symmetry of `reconnectScale B` in `zr`. -/
@[grind =]
theorem reconnectScale_neg (B : ℝ → ℝ) (zr : ℝ) :
    reconnectScale B (-zr) = reconnectScale B zr := by simp [reconnectScale_apply]

/-- Under `Real.sigmoid`, `reconnectScale Real.sigmoid zr` takes values in `Ico (1 / 2) 1`. -/
theorem reconnectScale_sigmoid_mem_Ico (zr : ℝ) :
    reconnectScale Real.sigmoid zr ∈ Ico (1 / 2 : ℝ) 1 := by
  have h0 : Real.sigmoid 0 ≤ Real.sigmoid |zr| := Real.sigmoid_le (abs_nonneg zr)
  rw [Real.sigmoid_zero] at h0
  exact ⟨by rw [reconnectScale_apply]; linarith, Real.sigmoid_lt_one |zr|⟩

/-- In particular, `reconnectScale Real.sigmoid zr` lies in `Ioo 0 1`. -/
theorem reconnectScale_sigmoid_mem_Ioo (zr : ℝ) :
    reconnectScale Real.sigmoid zr ∈ Ioo (0 : ℝ) 1 := by
  have h := reconnectScale_sigmoid_mem_Ico zr
  exact ⟨by linarith [h.1], h.2⟩

end GeometricReconnection

/-! ### Semi-Unbounded Spherical HoP Mapping -/

section SphericalHoP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spherical tangent chart `(ψ, v) ↦ y₀ + tan ψ • v` centered at `y₀`. -/
noncomputable def sphericalHopChart (y₀ : E) (ψ : ℝ) (v : E) : E := y₀ + Real.tan ψ • v

/-- Unapplied definitional unfolding of `sphericalHopChart`. -/
theorem sphericalHopChart_def (y₀ : E) :
    sphericalHopChart y₀ = fun ψ v ↦ y₀ + Real.tan ψ • v := (rfl)

@[simp, grind =]
theorem sphericalHopChart_apply (y₀ : E) (ψ : ℝ) (v : E) :
    sphericalHopChart y₀ ψ v = y₀ + Real.tan ψ • v := (rfl)

/-- At `ψ = 0`, `sphericalHopChart y₀ 0 v` evaluates to the center `y₀`. -/
@[grind =]
theorem sphericalHopChart_zero_angle (y₀ v : E) : sphericalHopChart y₀ 0 v = y₀ := by
  simp [sphericalHopChart_apply]

private lemma tan_pos_of_mem_Ioo_pi_div_two {ψ : ℝ} (hψ : ψ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    0 < Real.tan ψ := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hψ.1 (by linarith [hψ.2, Real.pi_pos]))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hψ.1, Real.pi_pos], hψ.2⟩)

/-- Global spherical tangent homeomorphism between `Ioo 0 (π / 2) × sphere 0 1` and
`{y // y ≠ y₀}` via `(ψ, v) ↦ y₀ + tan ψ • v`. -/
noncomputable def puncturedSpaceHomeomorphSpherical (y₀ : E) :
    Ioo (0 : ℝ) (Real.pi / 2) × sphere (0 : E) 1 ≃ₜ {y : E // y ≠ y₀} where
  toFun p := ⟨sphericalHopChart y₀ p.1.1 p.2.1, fun heq ↦
    smul_ne_zero (tan_pos_of_mem_Ioo_pi_div_two p.1.2).ne' (sphere_coe_ne_zero p.2)
      (by simpa [sphericalHopChart_apply] using heq)⟩
  invFun y :=
    (⟨Real.arctan ‖y.1 - y₀‖,
      Real.arctan_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr y.2)),
      Real.arctan_lt_pi_div_two _⟩,
     unitSphereDir (y.1 - y₀) (sub_ne_zero.mpr y.2))
  left_inv p := by
    obtain ⟨hnorm, hunit⟩ := norm_pos_smul_unit (tan_pos_of_mem_Ioo_pi_div_two p.1.2) p.2
    ext <;> dsimp only [sphericalHopChart, unitSphereDir]
    · rw [add_sub_cancel_left, hnorm]
      exact Real.arctan_tan (by linarith [p.1.2.1, Real.pi_pos]) p.1.2.2
    · rw [add_sub_cancel_left, hunit]
  right_inv y := by
    ext; dsimp only [sphericalHopChart, unitSphereDir]
    rw [Real.tan_arctan, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr y.2)), one_smul, add_sub_cancel]
  continuous_toFun := by
    have htan : Continuous (fun p : Ioo (0 : ℝ) (Real.pi / 2) × sphere (0 : E) 1 ↦
        Real.tan p.1.1) :=
      Real.continuousOn_tan.comp_continuous (continuous_subtype_val.comp continuous_fst) fun p ↦
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [p.1.2.1, Real.pi_pos], p.1.2.2⟩).ne'
    exact (continuous_const.add
      (htan.smul (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  continuous_invFun := by
    have hsub : Continuous (fun y : {y : E // y ≠ y₀} ↦ y.1 - y₀) :=
      continuous_subtype_val.sub continuous_const
    exact ((Real.continuous_arctan.comp (continuous_norm.comp hsub)).subtype_mk _).prodMk
      (continuous_unitSphereDir hsub fun y ↦ sub_ne_zero.mpr y.2)

@[simp, grind =]
theorem coe_puncturedSpaceHomeomorphSpherical_apply (y₀ : E)
    (p : Ioo (0 : ℝ) (Real.pi / 2) × sphere (0 : E) 1) :
    (puncturedSpaceHomeomorphSpherical y₀ p : E) = sphericalHopChart y₀ p.1.1 p.2.1 := (rfl)

@[simp, grind =]
theorem coe_puncturedSpaceHomeomorphSpherical_symm_fst (y₀ : E) (y : {y : E // y ≠ y₀}) :
    ((puncturedSpaceHomeomorphSpherical y₀).symm y).1.1 = Real.arctan ‖y.1 - y₀‖ := (rfl)

@[simp, grind =]
theorem coe_puncturedSpaceHomeomorphSpherical_symm_snd (y₀ : E) (y : {y : E // y ≠ y₀}) :
    (((puncturedSpaceHomeomorphSpherical y₀).symm y).2 : E) = ‖y.1 - y₀‖⁻¹ • (y.1 - y₀) := (rfl)

/-- **Unbounded-ray dichotomy for star-convex sets**: if `C` is star-convex at `y₀ ∈ interior C`
and `{t ≥ 0 | y₀ + t • v ∈ interior C}` is not bounded above, then the entire ray
`{y₀ + t • v | 0 ≤ t}` lies inside `interior C`. -/
theorem forall_nonneg_ray_mem_interior_of_not_bddAbove {C : Set E} {y₀ v : E}
    (hstar : StarConvex ℝ y₀ C) (hy₀ : y₀ ∈ interior C)
    (hbdd : ¬ BddAbove {t : ℝ | 0 ≤ t ∧ y₀ + t • v ∈ interior C}) :
    ∀ t : ℝ, 0 ≤ t → y₀ + t • v ∈ interior C := by
  intro t ht
  obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hbdd t
  exact ray_mem_interior_of_le hstar hy₀ ht hts.le hs.2

/-- For `C` star-convex at `y₀ ∈ interior C`, the ray-interior parameter set is unbounded above if
and only if the entire nonnegative ray lies in `interior C`. -/
theorem not_bddAbove_ray_interior_iff {C : Set E} {y₀ v : E}
    (hstar : StarConvex ℝ y₀ C) (hy₀ : y₀ ∈ interior C) :
    ¬ BddAbove {t : ℝ | 0 ≤ t ∧ y₀ + t • v ∈ interior C} ↔
      ∀ t : ℝ, 0 ≤ t → y₀ + t • v ∈ interior C := by
  refine ⟨forall_nonneg_ray_mem_interior_of_not_bddAbove hstar hy₀, fun hall ⟨M, hM⟩ ↦ ?_⟩
  have hle : max 0 M + 1 ≤ M := hM ⟨by positivity, hall (max 0 M + 1) (by positivity)⟩
  linarith [le_max_right 0 M]

/-- Extended spherical boundary angle `φ ∈ (0, π / 2]` in direction `v`: equal to
`arctan (rayExitDist C y₀ v)` when the ray in `interior C` is bounded above, and `π / 2` along
unbounded asymptotic directions. -/
noncomputable def boundaryAngle (C : Set E) (y₀ v : E) : ℝ := by
  classical
  exact if BddAbove {t : ℝ | 0 ≤ t ∧ y₀ + t • v ∈ interior C} then
    Real.arctan (rayExitDist C y₀ v)
  else
    Real.pi / 2

/-- Evaluation of `boundaryAngle` along a ray bounded above in `interior C`. -/
theorem boundaryAngle_of_bddAbove {C : Set E} {y₀ v : E}
    (hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ y₀ + t • v ∈ interior C}) :
    boundaryAngle C y₀ v = Real.arctan (rayExitDist C y₀ v) := by
  classical
  dsimp only [boundaryAngle]
  exact ite_eq_left_iff.mpr fun h ↦ (h hbdd).elim

/-- Evaluation of `boundaryAngle` along an unbounded ray in `interior C`. -/
theorem boundaryAngle_of_not_bddAbove {C : Set E} {y₀ v : E}
    (hbdd : ¬ BddAbove {t : ℝ | 0 ≤ t ∧ y₀ + t • v ∈ interior C}) :
    boundaryAngle C y₀ v = Real.pi / 2 := by
  classical
  dsimp only [boundaryAngle]
  exact ite_eq_right_iff.mpr fun h ↦ (hbdd h).elim

/-- When the entire ray `{y₀ + t • v | 0 ≤ t}` lies in `interior C`,
`boundaryAngle C y₀ v = π / 2`. -/
theorem boundaryAngle_eq_pi_div_two_of_forall_ray_mem_interior {C : Set E} {y₀ v : E}
    (hall : ∀ t : ℝ, 0 ≤ t → y₀ + t • v ∈ interior C) :
    boundaryAngle C y₀ v = Real.pi / 2 := by
  refine boundaryAngle_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
  have hle : max 0 M + 1 ≤ M := hM ⟨by positivity, hall (max 0 M + 1) (by positivity)⟩
  linarith [le_max_right 0 M]

/-- If `y₀ ∈ interior C` and `v ≠ 0`, then `0 < boundaryAngle C y₀ v`. -/
theorem boundaryAngle_pos {C : Set E} {y₀ v : E} (hy₀ : y₀ ∈ interior C) (hv : v ≠ 0) :
    0 < boundaryAngle C y₀ v := by
  by_cases hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ y₀ + t • v ∈ interior C}
  · rw [boundaryAngle_of_bddAbove hbdd, Real.arctan_pos]
    exact rayExitDist_pos_of_mem_interior hy₀ hv hbdd
  · rw [boundaryAngle_of_not_bddAbove hbdd]; positivity

/-- The extended boundary angle is always at most `π / 2`. -/
theorem boundaryAngle_le_pi_div_two (C : Set E) (y₀ v : E) :
    boundaryAngle C y₀ v ≤ Real.pi / 2 := by
  by_cases hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ y₀ + t • v ∈ interior C}
  · rw [boundaryAngle_of_bddAbove hbdd]; exact (Real.arctan_lt_pi_div_two _).le
  · rw [boundaryAngle_of_not_bddAbove hbdd]

@[simp, grind =]
theorem boundaryAngle_lt_pi_div_two_iff_bddAbove {C : Set E} {y₀ v : E} :
    boundaryAngle C y₀ v < Real.pi / 2 ↔
      BddAbove {t : ℝ | 0 ≤ t ∧ y₀ + t • v ∈ interior C} := by
  by_cases hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ y₀ + t • v ∈ interior C}
  · simp [boundaryAngle_of_bddAbove hbdd, Real.arctan_lt_pi_div_two, hbdd]
  · simp [boundaryAngle_of_not_bddAbove hbdd, hbdd]

/-- Unified bounded/unbounded ray-interior characterization: for `C` star-convex at
`y₀ ∈ interior C`, `v ≠ 0`, and `0 ≤ t`, `y₀ + t • v ∈ interior C` iff
`arctan t < boundaryAngle C y₀ v`. -/
theorem ray_mem_interior_iff_arctan_lt_boundaryAngle {C : Set E} {y₀ v : E}
    (hstar : StarConvex ℝ y₀ C) (hy₀ : y₀ ∈ interior C) (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    y₀ + t • v ∈ interior C ↔ Real.arctan t < boundaryAngle C y₀ v := by
  by_cases hbdd : BddAbove {s : ℝ | 0 ≤ s ∧ y₀ + s • v ∈ interior C}
  · rw [boundaryAngle_of_bddAbove hbdd, Real.arctan_lt_arctan_iff]
    refine ⟨fun hmem ↦ lt_of_le_of_ne ?_ ?_, ray_mem_interior_of_lt_rayExitDist hstar hy₀ ht⟩
    · rw [rayExitDist_def]; exact le_csSup hbdd ⟨ht, hmem⟩
    · rintro rfl; exact (rayExitPoint_mem_frontier hstar hy₀ hv hbdd).2 hmem
  · rw [boundaryAngle_of_not_bddAbove hbdd]
    exact ⟨fun _ ↦ Real.arctan_lt_pi_div_two t,
      fun _ ↦ forall_nonneg_ray_mem_interior_of_not_bddAbove hstar hy₀ hbdd t ht⟩

/-- Semi-unbounded spherical HoP mapping `y₀ + tan (zrBar * boundaryAngle C y₀ v) • v`. -/
noncomputable def sphericalHopMap (C : Set E) (y₀ v : E) (zrBar : ℝ) : E :=
  sphericalHopChart y₀ (zrBar * boundaryAngle C y₀ v) v

/-- Unapplied definitional unfolding of `sphericalHopMap`. -/
theorem sphericalHopMap_def (C : Set E) (y₀ : E) :
    sphericalHopMap C y₀ =
      fun v zrBar ↦ sphericalHopChart y₀ (zrBar * boundaryAngle C y₀ v) v :=
  (rfl)

@[simp, grind =]
theorem sphericalHopMap_apply (C : Set E) (y₀ v : E) (zrBar : ℝ) :
    sphericalHopMap C y₀ v zrBar = y₀ + Real.tan (zrBar * boundaryAngle C y₀ v) • v := (rfl)

/-- For `y₀ ∈ interior C`, `v ≠ 0`, and `zrBar ∈ Ioo 0 1`, `zrBar * boundaryAngle C y₀ v` lies
strictly in `Ioo 0 (π / 2)`. -/
theorem mul_boundaryAngle_mem_Ioo {C : Set E} {y₀ v : E} {zrBar : ℝ}
    (hy₀ : y₀ ∈ interior C) (hv : v ≠ 0) (hzr : zrBar ∈ Ioo (0 : ℝ) 1) :
    zrBar * boundaryAngle C y₀ v ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  have hpos := boundaryAngle_pos hy₀ hv
  exact ⟨mul_pos hzr.1 hpos,
    (mul_lt_of_lt_one_left hpos hzr.2).trans_le (boundaryAngle_le_pi_div_two C y₀ v)⟩

/-- **Unconditional semi-unbounded interior feasibility of `sphericalHopMap`**: for any `C`
star-convex at `y₀ ∈ interior C`, `v ≠ 0`, and `zrBar ∈ Ico 0 1`,
`sphericalHopMap C y₀ v zrBar ∈ interior C`. -/
theorem sphericalHopMap_mem_interior {C : Set E} {y₀ v : E} {zrBar : ℝ}
    (hstar : StarConvex ℝ y₀ C) (hy₀ : y₀ ∈ interior C) (hv : v ≠ 0)
    (hzr : zrBar ∈ Ico (0 : ℝ) 1) :
    sphericalHopMap C y₀ v zrBar ∈ interior C := by
  rcases eq_or_lt_of_le hzr.1 with rfl | hzr_pos
  · simpa [sphericalHopMap_apply] using hy₀
  · have hψ := mul_boundaryAngle_mem_Ioo hy₀ hv ⟨hzr_pos, hzr.2⟩
    rw [sphericalHopMap_apply,
      ray_mem_interior_iff_arctan_lt_boundaryAngle hstar hy₀ hv
        (tan_pos_of_mem_Ioo_pi_div_two hψ).le,
      Real.arctan_tan (by linarith [hψ.1, Real.pi_pos]) hψ.2]
    exact mul_lt_of_lt_one_left (boundaryAngle_pos hy₀ hv) hzr.2

/-- Feasibility of `sphericalHopMap` in `C` across bounded and unbounded rays. -/
theorem sphericalHopMap_mem {C : Set E} {y₀ v : E} {zrBar : ℝ}
    (hstar : StarConvex ℝ y₀ C) (hy₀ : y₀ ∈ interior C) (hv : v ≠ 0)
    (hzr : zrBar ∈ Ico (0 : ℝ) 1) :
    sphericalHopMap C y₀ v zrBar ∈ C :=
  interior_subset (sphericalHopMap_mem_interior hstar hy₀ hv hzr)

/-- End-to-end feasibility of raw neural-network outputs `(zθ, zr)` under geometric reconnection
and `sphericalHopMap` with `Real.sigmoid`. -/
theorem sphericalHopMap_reconnect_sigmoid_mem_interior {C : Set E} {y₀ zθ : E}
    (hstar : StarConvex ℝ y₀ C) (hy₀ : y₀ ∈ interior C) (hzθ : zθ ≠ 0) (zr : ℝ) :
    sphericalHopMap C y₀ (reconnectDir zθ zr) (reconnectScale Real.sigmoid zr) ∈ interior C :=
  sphericalHopMap_mem_interior hstar hy₀
    (sphere_coe_ne_zero ⟨_, reconnectDir_mem_sphere hzθ zr⟩)
    ⟨(reconnectScale_sigmoid_mem_Ioo zr).1.le, (reconnectScale_sigmoid_mem_Ioo zr).2⟩

/-- **Spherical HoP homeomorphism**: when `C` is star-convex at `y₀ ∈ interior C` and
`u ↦ boundaryAngle C y₀ u.1` is continuous on the unit sphere, `(zrBar, u) ↦ sphericalHopMap` is
a homeomorphism from `Ioo 0 1 × sphere 0 1` onto `{y : E // y ∈ interior C ∧ y ≠ y₀}`. -/
noncomputable def sphericalHopHomeomorph {C : Set E} {y₀ : E}
    (hstar : StarConvex ℝ y₀ C) (hy₀ : y₀ ∈ interior C)
    (hcont : Continuous (fun u : sphere (0 : E) 1 ↦ boundaryAngle C y₀ u.1)) :
    Ioo (0 : ℝ) 1 × sphere (0 : E) 1 ≃ₜ {y : E // y ∈ interior C ∧ y ≠ y₀} where
  toFun p := ⟨sphericalHopMap C y₀ p.2.1 p.1.1,
    sphericalHopMap_mem_interior hstar hy₀ (sphere_coe_ne_zero p.2) ⟨p.1.2.1.le, p.1.2.2⟩,
    fun heq ↦ smul_ne_zero
      (tan_pos_of_mem_Ioo_pi_div_two
        (mul_boundaryAngle_mem_Ioo hy₀ (sphere_coe_ne_zero p.2) p.1.2)).ne'
      (sphere_coe_ne_zero p.2) (by simpa [sphericalHopMap_apply] using heq)⟩
  invFun y :=
    let u := unitSphereDir (y.1 - y₀) (sub_ne_zero.mpr y.2.2)
    (⟨Real.arctan ‖y.1 - y₀‖ / boundaryAngle C y₀ u.1, by
      have hφ := boundaryAngle_pos hy₀ (sphere_coe_ne_zero u)
      have hy_eq : y₀ + ‖y.1 - y₀‖ • u.1 = y.1 := by
        dsimp only [u, unitSphereDir]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr y.2.2)),
          one_smul, add_sub_cancel]
      exact ⟨div_pos (Real.arctan_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr y.2.2))) hφ,
        (div_lt_one hφ).mpr
          ((ray_mem_interior_iff_arctan_lt_boundaryAngle hstar hy₀ (sphere_coe_ne_zero u)
            (norm_nonneg _)).mp (hy_eq.symm ▸ y.2.1))⟩⟩, u)
  left_inv p := by
    have hφ := boundaryAngle_pos hy₀ (sphere_coe_ne_zero p.2)
    have hψ := mul_boundaryAngle_mem_Ioo hy₀ (sphere_coe_ne_zero p.2) p.1.2
    obtain ⟨hnorm, hunit⟩ := norm_pos_smul_unit (tan_pos_of_mem_Ioo_pi_div_two hψ) p.2
    ext <;> dsimp only [sphericalHopMap, sphericalHopChart, unitSphereDir]
    · rw [add_sub_cancel_left, hunit, hnorm,
        Real.arctan_tan (by linarith [hψ.1, Real.pi_pos]) hψ.2,
        mul_div_cancel_right₀ _ hφ.ne']
    · rw [add_sub_cancel_left, hunit]
  right_inv y := by
    have hφ := boundaryAngle_pos hy₀
      (sphere_coe_ne_zero (unitSphereDir (y.1 - y₀) (sub_ne_zero.mpr y.2.2)))
    dsimp only [unitSphereDir] at hφ
    ext; dsimp only [sphericalHopMap, sphericalHopChart, unitSphereDir]
    rw [div_mul_cancel₀ _ hφ.ne', Real.tan_arctan, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr y.2.2)), one_smul, add_sub_cancel]
  continuous_toFun := by
    have hψ : Continuous (fun p : Ioo (0 : ℝ) 1 × sphere (0 : E) 1 ↦
        p.1.1 * boundaryAngle C y₀ p.2.1) :=
      (continuous_subtype_val.comp continuous_fst).mul (hcont.comp continuous_snd)
    have htan : Continuous (fun p : Ioo (0 : ℝ) 1 × sphere (0 : E) 1 ↦
        Real.tan (p.1.1 * boundaryAngle C y₀ p.2.1)) :=
      Real.continuousOn_tan.comp_continuous hψ fun p ↦ by
        have h := mul_boundaryAngle_mem_Ioo hy₀ (sphere_coe_ne_zero p.2) p.1.2
        exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1, Real.pi_pos], h.2⟩).ne'
    exact (continuous_const.add
      (htan.smul (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  continuous_invFun := by
    have hsub : Continuous (fun y : {y : E // y ∈ interior C ∧ y ≠ y₀} ↦ y.1 - y₀) :=
      continuous_subtype_val.sub continuous_const
    have hsph := continuous_unitSphereDir hsub fun y ↦ sub_ne_zero.mpr y.2.2
    exact (((Real.continuous_arctan.comp (continuous_norm.comp hsub)).div
      (hcont.comp hsph) fun _ ↦
        (boundaryAngle_pos hy₀ (sphere_coe_ne_zero _)).ne').subtype_mk _).prodMk hsph

@[simp, grind =]
theorem coe_sphericalHopHomeomorph_apply {C : Set E} {y₀ : E}
    (hstar : StarConvex ℝ y₀ C) (hy₀ : y₀ ∈ interior C)
    (hcont : Continuous (fun u : sphere (0 : E) 1 ↦ boundaryAngle C y₀ u.1))
    (p : Ioo (0 : ℝ) 1 × sphere (0 : E) 1) :
    (sphericalHopHomeomorph hstar hy₀ hcont p : E) = sphericalHopMap C y₀ p.2.1 p.1.1 := (rfl)

/-- For any translated star body `(-y₀) +ᵥ C`, `u ↦ boundaryAngle C y₀ u.1` is continuous on the
unit sphere `sphere 0 1`, instantiating `sphericalHopHomeomorph` on compact star bodies. -/
theorem continuous_boundaryAngle_of_isStarBody {C : Set E} {y₀ : E}
    (hC : Convex.IsStarBody ((-y₀) +ᵥ C)) :
    Continuous (fun u : sphere (0 : E) 1 ↦ boundaryAngle C y₀ u.1) := by
  have hp := isStarBody_neg_vadd_props hC
  have hfun : (fun u : sphere (0 : E) 1 ↦ boundaryAngle C y₀ u.1) =
      fun u : sphere (0 : E) 1 ↦ Real.arctan (Convex.radialFun ((-y₀) +ᵥ C) u.1) :=
    funext fun u ↦ by
      rw [boundaryAngle_of_bddAbove (hp.2.2.2 u.1 (sphere_coe_ne_zero u)),
        rayExitDist_eq_radialFun_of_isStarBody hC (sphere_coe_ne_zero u)]
  rw [hfun]
  exact Real.continuous_arctan.comp hC.continuous_radialFun

/-- **Minkowski-gauge formula for `boundaryAngle` on convex regions**: for any convex set `C ⊆ E`
with `y₀ ∈ interior C` and any direction `u : E`,
`boundaryAngle C y₀ u = π / 2 - arctan (gauge ((-y₀) +ᵥ interior C) u)`, seamlessly unifying
bounded and asymptotic unbounded rays. -/
theorem boundaryAngle_eq_pi_div_two_sub_arctan_gauge {C : Set E} {y₀ : E}
    (hconv : Convex ℝ C) (hy₀ : y₀ ∈ interior C) (u : E) :
    boundaryAngle C y₀ u = Real.pi / 2 - Real.arctan (gauge ((-y₀) +ᵥ interior C) u) := by
  set U : Set E := (-y₀) +ᵥ interior C
  have hU_open : IsOpen U := isOpen_interior.vadd (-y₀)
  have hU_conv : Convex ℝ U := (convex_vadd (-y₀)).mpr hconv.interior
  have h0_mem : (0 : E) ∈ U := ⟨y₀, hy₀, by simp⟩
  have hmem_U : ∀ x : E, x ∈ U ↔ y₀ + x ∈ interior C := fun x ↦ by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨y₀ + x, hx, by simp⟩
  have hgauge_lt : ∀ x : E, gauge U x < 1 ↔ x ∈ U := fun x ↦ by
    have hset := setOfPred_gauge_lt_one_eq_self_of_isOpen hU_conv h0_mem hU_open
    have hm := Set.ext_iff.mp hset x
    simpa only [mem_ofPred_eq] using hm
  rcases eq_or_lt_of_le (gauge_nonneg (s := U) u) with hg0 | hg_pos
  · have hall : ∀ t : ℝ, 0 ≤ t → y₀ + t • u ∈ interior C := fun t ht ↦ by
      rw [← hmem_U, ← hgauge_lt, gauge_smul_of_nonneg ht u, smul_eq_mul, ← hg0, mul_zero]
      exact zero_lt_one
    rw [boundaryAngle_eq_pi_div_two_of_forall_ray_mem_interior hall, ← hg0, Real.arctan_zero,
      sub_zero]
  · have hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ y₀ + t • u ∈ interior C} := by
      refine ⟨1 / gauge U u, fun t ht ↦ ?_⟩
      have hlt : t * gauge U u < 1 := by
        have hmem : t • u ∈ U := (hmem_U (t • u)).mpr ht.2
        have hlt' : gauge U (t • u) < 1 := (hgauge_lt (t • u)).mpr hmem
        rwa [gauge_smul_of_nonneg ht.1 u, smul_eq_mul] at hlt'
      exact (le_div_iff₀ hg_pos).mpr hlt.le
    have hray_eq : rayExitDist C y₀ u = (gauge U u)⁻¹ := by
      rw [← one_div]
      refine le_antisymm ?_ ?_
      · rw [rayExitDist_def]
        refine csSup_le ⟨0, le_rfl, by simpa using hy₀⟩ fun t ht ↦ ?_
        have hmem : t • u ∈ U := (hmem_U (t • u)).mpr ht.2
        have hlt : gauge U (t • u) < 1 := (hgauge_lt (t • u)).mpr hmem
        rw [gauge_smul_of_nonneg ht.1 u, smul_eq_mul] at hlt
        exact (le_div_iff₀ hg_pos).mpr hlt.le
      · refine le_of_forall_pos_le_add fun δ hδ_pos ↦ ?_
        by_cases hle : 1 / gauge U u ≤ δ
        · linarith [rayExitDist_nonneg C y₀ u]
        · push Not at hle
          let t : ℝ := 1 / gauge U u - δ / 2
          have ht_pos : 0 < t := by dsimp [t]; linarith
          have ht_lt : t < 1 / gauge U u := by dsimp [t]; linarith
          have hmul_lt : t * gauge U u < 1 := (lt_div_iff₀ hg_pos).mp ht_lt
          have ht_mem : y₀ + t • u ∈ interior C := by
            rw [← hmem_U, ← hgauge_lt, gauge_smul_of_nonneg ht_pos.le u, smul_eq_mul]
            exact hmul_lt
          have hcs : t ≤ rayExitDist C y₀ u := by
            rw [rayExitDist_def]
            exact le_csSup hbdd ⟨ht_pos.le, ht_mem⟩
          dsimp [t] at hcs
          linarith
    rw [boundaryAngle_of_bddAbove hbdd, hray_eq, Real.arctan_inv_of_pos hg_pos]

/-- **Unconditional continuity of `boundaryAngle` on convex regions (bounded or semi-unbounded)**:
whenever `C ⊆ E` is convex with `y₀ ∈ interior C`, `u ↦ boundaryAngle C y₀ u.1` is continuous on
the unit sphere `sphere 0 1`. -/
theorem continuous_boundaryAngle_of_convex {C : Set E} {y₀ : E}
    (hconv : Convex ℝ C) (hy₀ : y₀ ∈ interior C) :
    Continuous (fun u : sphere (0 : E) 1 ↦ boundaryAngle C y₀ u.1) := by
  set U : Set E := (-y₀) +ᵥ interior C
  have hU_open : IsOpen U := isOpen_interior.vadd (-y₀)
  have hU_conv : Convex ℝ U := (convex_vadd (-y₀)).mpr hconv.interior
  have h0_nhds : U ∈ 𝓝 (0 : E) := hU_open.mem_nhds ⟨y₀, hy₀, by simp⟩
  have hfun : (fun u : sphere (0 : E) 1 ↦ boundaryAngle C y₀ u.1) =
      fun u : sphere (0 : E) 1 ↦ Real.pi / 2 - Real.arctan (gauge U u.1) :=
    funext fun u ↦ boundaryAngle_eq_pi_div_two_sub_arctan_gauge hconv hy₀ u.1
  rw [hfun]
  exact continuous_const.sub
    (Real.continuous_arctan.comp ((continuous_gauge hU_conv h0_nhds).comp continuous_subtype_val))

/-- **Callback-free spherical HoP homeomorphism for convex regions**: for any convex set `C ⊆ E`
(bounded, semi-unbounded, or `univ`) with `y₀ ∈ interior C`, `(zrBar, u) ↦ sphericalHopMap` is a
homeomorphism from `Ioo 0 1 × sphere 0 1` onto `{y : E // y ∈ interior C ∧ y ≠ y₀}`. -/
noncomputable def sphericalHopHomeomorphOfConvex {C : Set E} {y₀ : E}
    (hconv : Convex ℝ C) (hy₀ : y₀ ∈ interior C) :
    Ioo (0 : ℝ) 1 × sphere (0 : E) 1 ≃ₜ {y : E // y ∈ interior C ∧ y ≠ y₀} :=
  sphericalHopHomeomorph (hconv.starConvex (interior_subset hy₀)) hy₀
    (continuous_boundaryAngle_of_convex hconv hy₀)

@[simp, grind =]
theorem coe_sphericalHopHomeomorphOfConvex_apply {C : Set E} {y₀ : E}
    (hconv : Convex ℝ C) (hy₀ : y₀ ∈ interior C)
    (p : Ioo (0 : ℝ) 1 × sphere (0 : E) 1) :
    (sphericalHopHomeomorphOfConvex hconv hy₀ p : E) = sphericalHopMap C y₀ p.2.1 p.1.1 := (rfl)

end SphericalHoP

/-! ### Star-Convex Radial Discontinuity Counterexample on `ℝ²` -/

section RadialDiscontinuityCounterexample

private noncomputable def steppedStarDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 ∩
      {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ 0})

private lemma steppedStarDisk_isCompact : IsCompact steppedStarDisk :=
  (isCompact_closedBall 0 1).union <|
    (isCompact_closedBall 0 2).inter_right (isClosed_le (PiLp.continuous_apply 2 _ 1)
      continuous_const)

private lemma steppedStarDisk_starConvex :
    StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 2)) steppedStarDisk := by
  rw [starConvex_zero_iff]
  rintro x (hx₁ | ⟨hx₂, hx_neg⟩) a ha₀ ha₁
  · exact Or.inl (((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).starConvex
      (mem_closedBall_self zero_le_one)).smul_mem hx₁ ha₀ ha₁)
  · refine Or.inr ⟨((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).starConvex
      (mem_closedBall_self (by norm_num))).smul_mem hx₂ ha₀ ha₁, ?_⟩
    change a * x 1 ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos ha₀ hx_neg

private lemma zero_mem_interior_steppedStarDisk :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior steppedStarDisk :=
  interior_maximal (subset_union_of_subset_left ball_subset_closedBall _) isOpen_ball
    (mem_ball_self zero_lt_one)

private lemma rayExitDist_steppedStarDisk_e0 :
    rayExitDist steppedStarDisk 0 (unitDir2D 0) = 1 := by
  have hball_int : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ interior steppedStarDisk :=
    interior_maximal (subset_union_of_subset_left ball_subset_closedBall _) isOpen_ball
  have hle_one : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ (0 : EuclideanSpace ℝ (Fin 2)) +
      t • unitDir2D 0 ∈ interior steppedStarDisk}, t ≤ 1 := by
    intro t ht
    by_contra! ht_gt
    dsimp only [mem_ofPred_eq] at ht
    rw [zero_add] at ht
    obtain ⟨ε, hε_pos, hball⟩ :=
      Metric.isOpen_iff.mp isOpen_interior (t • unitDir2D 0) ht.2
    let y : EuclideanSpace ℝ (Fin 2) :=
      t • unitDir2D 0 + EuclideanSpace.single 1 (ε / 2)
    have hy_ball : y ∈ ball (t • unitDir2D 0) ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
        Real.norm_of_nonneg (half_pos hε_pos).le]
      exact half_lt_self hε_pos
    have hy_mem : y ∈ steppedStarDisk := interior_subset (hball hy_ball)
    rcases hy_mem with hy_b1 | ⟨_, hy_neg⟩
    · rw [mem_closedBall_zero_iff] at hy_b1
      have hcomp : |y 0| ≤ ‖y‖ := PiLp.norm_apply_le y 0
      have hy0 : y 0 = t := by simp [y]
      rw [hy0, abs_of_pos (by linarith)] at hcomp
      linarith
    · have hy1 : y 1 = ε / 2 := by simp [y]
      change y 1 ≤ 0 at hy_neg
      linarith
  have hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ (0 : EuclideanSpace ℝ (Fin 2)) +
      t • unitDir2D 0 ∈ interior steppedStarDisk} := ⟨1, hle_one⟩
  rw [rayExitDist_def]
  refine le_antisymm (csSup_le ⟨0, le_rfl, hball_int (by simp)⟩ hle_one) ?_
  refine le_of_forall_pos_le_add fun δ hδ_pos ↦ ?_
  by_cases hδ : 1 ≤ δ
  · have hnn : 0 ≤ sSup {t : ℝ | 0 ≤ t ∧ (0 : EuclideanSpace ℝ (Fin 2)) +
        t • unitDir2D 0 ∈ interior steppedStarDisk} :=
      Real.sSup_nonneg fun _ ht ↦ ht.1
    linarith
  · push Not at hδ
    let t : ℝ := 1 - δ / 2
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have hmem : (0 : EuclideanSpace ℝ (Fin 2)) + t • unitDir2D 0 ∈ interior steppedStarDisk := by
      refine hball_int ?_
      rw [zero_add, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
        norm_unitDir2D, mul_one]
      dsimp [t]
      linarith
    have hle := le_csSup hbdd ⟨ht_pos.le, hmem⟩
    dsimp [t] at hle
    linarith

private lemma rayExitDist_steppedStarDisk_neg_angle {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) 0) :
    rayExitDist steppedStarDisk 0 (unitDir2D θ) = 2 := by
  have hsin_neg : Real.sin θ < 0 := by
    have hpos : 0 < Real.sin (-θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1])
    rwa [Real.sin_neg, Left.neg_pos_iff] at hpos
  have hopen_sub : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 ∩
      {x : EuclideanSpace ℝ (Fin 2) | x 1 < 0} ⊆ interior steppedStarDisk := by
    refine interior_maximal (fun x hx ↦ Or.inr ⟨ball_subset_closedBall hx.1, ?_⟩) ?_
    · have hx1 : x 1 < 0 := hx.2
      exact hx1.le
    · exact isOpen_ball.inter (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const)
  have hle_two : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ (0 : EuclideanSpace ℝ (Fin 2)) +
      t • unitDir2D θ ∈ interior steppedStarDisk}, t ≤ 2 := by
    intro t ht
    dsimp only [mem_ofPred_eq] at ht
    have hmem : t • unitDir2D θ ∈ steppedStarDisk :=
      interior_subset (by simpa using ht.2)
    have hnorm_le : ‖t • unitDir2D θ‖ ≤ 2 := by
      rcases hmem with hb1 | ⟨hb2, _⟩
      · exact (mem_closedBall_zero_iff.mp hb1).trans (by norm_num)
      · exact mem_closedBall_zero_iff.mp hb2
    rwa [norm_smul, Real.norm_of_nonneg ht.1, norm_unitDir2D, mul_one] at hnorm_le
  have hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ (0 : EuclideanSpace ℝ (Fin 2)) +
      t • unitDir2D θ ∈ interior steppedStarDisk} := ⟨2, hle_two⟩
  rw [rayExitDist_def]
  refine le_antisymm
    (csSup_le ⟨0, le_rfl, by simpa using zero_mem_interior_steppedStarDisk⟩ hle_two) ?_
  refine le_of_forall_pos_le_add fun δ hδ_pos ↦ ?_
  by_cases hδ : 2 ≤ δ
  · have hnn : 0 ≤ sSup {t : ℝ | 0 ≤ t ∧ (0 : EuclideanSpace ℝ (Fin 2)) +
        t • unitDir2D θ ∈ interior steppedStarDisk} :=
      Real.sSup_nonneg fun _ ht ↦ ht.1
    linarith
  · push Not at hδ
    let t : ℝ := 2 - δ / 2
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have ht_lt : t < 2 := by dsimp [t]; linarith
    have hmem : (0 : EuclideanSpace ℝ (Fin 2)) + t • unitDir2D θ ∈ interior steppedStarDisk := by
      rw [zero_add]
      refine hopen_sub ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
          norm_unitDir2D, mul_one]
        exact ht_lt
      · change (t • unitDir2D θ) 1 < 0
        rw [PiLp.smul_apply, unitDir2D_apply_one, smul_eq_mul]
        exact mul_neg_of_pos_of_neg ht_pos hsin_neg
    have hle := le_csSup hbdd ⟨ht_pos.le, hmem⟩
    dsimp [t] at hle
    linarith

/-- **Counterexample justifying radial/boundary-angle continuity hypotheses in HoP homeomorphisms**:
there exists a compact closed star-convex set `C ⊂ ℝ²` with `0 ∈ interior C` on which neither
`u ↦ rayExitDist C 0 u.1` nor `u ↦ boundaryAngle C 0 u.1` is continuous on the unit circle
`sphere 0 1` (consequently, for fixed `r ∈ Ioo 0 1`, `u ↦ sphericalHopMap C 0 u.1 r` is also
discontinuous at `(1, 0)`). -/
theorem not_continuous_rayExitDist_and_boundaryAngle_starConvex :
    ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact C ∧ IsClosed C ∧ StarConvex ℝ 0 C ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior C ∧
        ¬ Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ rayExitDist C 0 u.1) ∧
        ¬ Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ boundaryAngle C 0 u.1) := by
  have hnot_ray :
      ¬ Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        rayExitDist steppedStarDisk 0 u.1) := by
    intro hcont
    let uMap : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      fun θ ↦ ⟨unitDir2D θ, unitDir2D_mem_sphere θ⟩
    have hu_cont : Continuous uMap := continuous_unitDir2D.subtype_mk unitDir2D_mem_sphere
    have hθ_cont : Continuous (fun θ : ℝ ↦ rayExitDist steppedStarDisk 0 (unitDir2D θ)) :=
      hcont.comp hu_cont
    have hAt : ContinuousAt (fun θ : ℝ ↦ rayExitDist steppedStarDisk 0 (unitDir2D θ)) 0 :=
      hθ_cont.continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuousAt_iff.mp hAt) (1 / 2) (by norm_num)
    let θ : ℝ := -(min (δ / 2) (Real.pi / 2))
    have hθ_mem : θ ∈ Ioo (-Real.pi) 0 := by
      have hmin_pos : 0 < min (δ / 2) (Real.pi / 2) :=
        lt_min (half_pos hδ_pos) (div_pos Real.pi_pos zero_lt_two)
      have hmin_le : min (δ / 2) (Real.pi / 2) ≤ Real.pi / 2 := min_le_right _ _
      dsimp [θ]
      exact ⟨by linarith [Real.pi_pos], by linarith⟩
    have hdist : dist θ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hθ_mem.2]
      dsimp [θ]
      rw [neg_neg]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hlt := hδ hdist
    rw [rayExitDist_steppedStarDisk_neg_angle hθ_mem, rayExitDist_steppedStarDisk_e0,
      Real.dist_eq] at hlt
    norm_num at hlt
  refine ⟨steppedStarDisk, steppedStarDisk_isCompact, steppedStarDisk_isCompact.isClosed,
    steppedStarDisk_starConvex, zero_mem_interior_steppedStarDisk, hnot_ray, fun hcont_ang ↦ ?_⟩
  apply hnot_ray
  have hbdd : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      BddAbove {t : ℝ | 0 ≤ t ∧ (0 : EuclideanSpace ℝ (Fin 2)) +
        t • u.1 ∈ interior steppedStarDisk} := by
    intro u
    obtain ⟨R, hR⟩ := steppedStarDisk_isCompact.isBounded.subset_closedBall 0
    refine ⟨R / ‖u.1‖, fun t ht ↦ (le_div_iff₀ (norm_pos_iff.mpr (sphere_coe_ne_zero u))).mpr ?_⟩
    have hnorm := mem_closedBall_zero_iff.mp (hR (interior_subset (by simpa using ht.2)))
    rwa [norm_smul, Real.norm_of_nonneg ht.1] at hnorm
  have htan_cont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      Real.tan (boundaryAngle steppedStarDisk 0 u.1)) :=
    Real.continuousOn_tan.comp_continuous hcont_ang fun u ↦ by
      rw [boundaryAngle_of_bddAbove (hbdd u)]
      exact (Real.cos_arctan_pos _).ne'
  refine htan_cont.congr fun u ↦ ?_
  rw [boundaryAngle_of_bddAbove (hbdd u), Real.tan_arctan]

end RadialDiscontinuityCounterexample

end Papers.arxiv_2502_00304

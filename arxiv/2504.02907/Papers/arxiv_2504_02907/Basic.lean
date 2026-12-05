module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Thomas, "Circular Isoptics in
   Flatland", arXiv:2504.02907, https://arxiv.org/abs/2504.02907. Original paper copyright (c)
   2025 Alexander Thomas, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PlanarSupport
public import PaperLib.Geometry.Convex.PolarSection
public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Planar Angle of Sight, Isoptics, and Circular Isoptics of Disks

Foundational Euclidean geometry for Alexander Thomas, *Circular isoptics in Flatland*
(`arXiv:2504.02907v1`), Section 1 and Section 4:

- **Planar rotations and canonical translations**: `Plane`, `planarRotation`, tangent-vector
  identities (`planarTangentVec_eq_planarUnitVec`, `neg_planarTangentVec_eq_planarUnitVec`), and
  translation invariance of sight angles under `v +ᵥ S` on
  `ConvexBody (EuclideanSpace ℝ (Fin 2))`.
- **Angle of sight and isoptic foliation**: `angleOfSight S P` defines the angle of the cone of
  rays from `P` to a compact convex planar body `S`, together with nonnegativity, upper bound `π`,
  monotonicity, translation and rotation invariance, compactness attainment, strict `< π` bound
  outside `S`, strict positivity when `interior S` is nonempty, and the partition of `Sᶜ` into
  disjoint `α`-isoptics `isoptic S α` for `α ∈ (0, π)`.
- **Boundedness of isoptics and absence of straight-line isoptics**: for any compact convex body
  `S` and `α > 0`, `isoptic S α` is bounded (`isBounded_isoptic`), so no straight line is contained
  in `isoptic S α` (`not_line_subset_isoptic`), confirming that straight-line isoptics require
  unbounded convex sets.
- **Circular isoptics and disks**: `IsCircularIsoptic S O r α` and `IsDisk S`, proving that a
  closed disk `ConvexBody.closedBall O ρ` of radius `ρ = r * Real.sin (α / 2)` has circular isoptic
  `Metric.sphere O r` of angle `α ∈ (0, π)`, that conversely any disk with circular isoptic
  `Metric.sphere O r` of angle `α ∈ (0, π)` has center `O` and radius `r * Real.sin (α / 2)`, and
  that from any exterior point `P` a disk of radius `ρ > 0` centered at `O` subtends
  `2 * Real.arcsin (ρ / dist P O)` (specializing to `2 * Real.arcsin (‖P‖⁻¹)` on the unit disk).

## Main declarations

- `Papers.arxiv_2504_02907.Plane`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2504_02907.planarRotation`: counterclockwise planar rotation isometry on `Plane`.
- `Papers.arxiv_2504_02907.angleOfSight`: angle of sight of a convex body from a point.
- `Papers.arxiv_2504_02907.isoptic`, `Papers.arxiv_2504_02907.compl_eq_biUnion_isoptic`,
  `Papers.arxiv_2504_02907.isBounded_isoptic`,
  `Papers.arxiv_2504_02907.not_line_subset_isoptic`,
  `Papers.arxiv_2504_02907.IsCircularIsoptic`: the `α`-isoptic locus, foliation of `Sᶜ`,
  boundedness of isoptics of compact convex bodies, and the circular-isoptic predicate.
- `Papers.arxiv_2504_02907.IsDisk`, `Papers.arxiv_2504_02907.isCircularIsoptic_closedBall`,
  `Papers.arxiv_2504_02907.angleOfSight_closedBall_of_lt_dist`,
  `Papers.arxiv_2504_02907.angleOfSight_unitBall_of_one_lt_norm`,
  `Papers.arxiv_2504_02907.eq_closedBall_of_isCircularIsoptic_of_isDisk`: closed planar disks,
  their circular isoptics, explicit disk sight-angle formulas, and uniqueness of the disk realizing
  a circular isoptic.

## Source correspondence

Source: `Circular-isoptics-final.tex` (`arXiv:2504.02907v1`).

- Section 1 (`\section{Flatland}`, lines 148–216): `angleOfSight`, `isoptic`,
  `compl_eq_biUnion_isoptic`, `IsCircularIsoptic`, `IsDisk`, `isCircularIsoptic_closedBall`,
  `angleOfSight_closedBall_of_lt_dist`, `eq_closedBall_of_isCircularIsoptic_of_isDisk`.
- Section 4 (`\section{Opening}`, lines 529–533, 585, 621): `isBounded_isoptic`,
  `not_line_subset_isoptic`, `angleOfSight_unitBall_of_one_lt_norm`.
-/

public section

open Set Real
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2504_02907

/-- The Euclidean plane $\mathbb{R}^2$. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-! ### Planar coordinates and rotations -/

/-- Standard coordinate inner product on `Plane`. -/
theorem inner_plane_eq (x y : Plane) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Squared Euclidean norm on `Plane` in coordinates. -/
theorem norm_sq_plane_eq (x : Plane) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_plane_eq]
  ring

/-- Extensionality on `Plane` via coordinates `0` and `1`. -/
theorem plane_eq_of_coords {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i <;> assumption

/-- Orthogonal decomposition of any vector in `Plane` along `planarUnitVec ψ` and
`planarTangentVec ψ`. -/
theorem plane_decomp_unitVec (ψ : ℝ) (x : Plane) :
    x = inner ℝ x (ConvexBody.planarUnitVec ψ) • ConvexBody.planarUnitVec ψ +
      inner ℝ x (ConvexBody.planarTangentVec ψ) • ConvexBody.planarTangentVec ψ := by
  have hsc := Real.sin_sq_add_cos_sq ψ
  apply plane_eq_of_coords <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_plane_eq,
      ConvexBody.planarUnitVec_zero_coord, ConvexBody.planarUnitVec_one_coord,
      ConvexBody.planarTangentVec_zero_coord, ConvexBody.planarTangentVec_one_coord]
  · linear_combination -x 0 * hsc
  · linear_combination -x 1 * hsc

/-- Every unit vector in `Plane` equals `ConvexBody.planarUnitVec θ` for some `θ : ℝ`. -/
theorem exists_angle_unitVec {v : Plane} (hv : ‖v‖ = 1) :
    ∃ θ : ℝ, ConvexBody.planarUnitVec θ = v := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← norm_sq_plane_eq, hv, one_pow]
  set z : ℂ := ⟨v 0, v 1⟩
  have hznorm : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    change √(v 0 ^ 2 + v 1 ^ 2) = 1
    rw [hsq, Real.sqrt_one]
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hznorm; norm_num at hznorm
  refine ⟨z.arg, plane_eq_of_coords ?_ ?_⟩
  · rw [ConvexBody.planarUnitVec_zero_coord, Complex.cos_arg hz_ne, hznorm, div_one]
  · rw [ConvexBody.planarUnitVec_one_coord, Complex.sin_arg, hznorm, div_one]

/-- Polar representation `v = ‖v‖ • ConvexBody.planarUnitVec θ` for any `v : Plane`. -/
theorem exists_polar_coords (v : Plane) :
    ∃ θ : ℝ, v = ‖v‖ • ConvexBody.planarUnitVec θ := by
  by_cases hv : v = 0
  · subst hv; exact ⟨0, by simp⟩
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hun : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    obtain ⟨θ, hθ⟩ := exists_angle_unitVec hun
    exact ⟨θ, by rw [hθ, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]⟩

/-- Polar representation with angle chosen in `Icc a (a + 2 * Real.pi)`. -/
theorem exists_polar_coords_in_Icc (v : Plane) (a : ℝ) :
    ∃ θ ∈ Icc a (a + 2 * Real.pi), v = ‖v‖ • ConvexBody.planarUnitVec θ := by
  obtain ⟨θ₀, hθ₀⟩ := exists_polar_coords v
  set k : ℤ := ⌊(θ₀ - a) / (2 * Real.pi)⌋
  refine ⟨θ₀ - k * (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · linarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((θ₀ - a) / (2 * Real.pi)))]
  · linarith [(div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((θ₀ - a) / (2 * Real.pi)))]
  · conv_lhs => rw [hθ₀]
    have hper := ConvexBody.planarUnitVec_periodic.int_mul k (θ₀ - k * (2 * Real.pi))
    rw [sub_add_cancel] at hper
    exact congrArg (fun u : Plane ↦ ‖v‖ • u) hper

/-- Negation of `planarUnitVec θ` shifts the angle by `π`. -/
@[scoped simp]
theorem planarUnitVec_neg (θ : ℝ) :
    -ConvexBody.planarUnitVec θ = ConvexBody.planarUnitVec (θ + Real.pi) := by
  apply plane_eq_of_coords <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- `planarTangentVec θ` equals `planarUnitVec (θ + π / 2)`. -/
theorem planarTangentVec_eq_planarUnitVec (θ : ℝ) :
    ConvexBody.planarTangentVec θ = ConvexBody.planarUnitVec (θ + Real.pi / 2) := by
  apply plane_eq_of_coords <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- Negation of `planarTangentVec θ` equals `planarUnitVec (θ - π / 2)`. -/
theorem neg_planarTangentVec_eq_planarUnitVec (θ : ℝ) :
    -ConvexBody.planarTangentVec θ = ConvexBody.planarUnitVec (θ - Real.pi / 2) := by
  apply plane_eq_of_coords <;> simp [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]

/-- Unoriented angle between two planar unit vectors. -/
theorem inner_planarUnitVec_cos_angle (θ₁ θ₂ : ℝ) :
    InnerProductGeometry.angle (ConvexBody.planarUnitVec θ₁) (ConvexBody.planarUnitVec θ₂) =
      Real.arccos (Real.cos (θ₁ - θ₂)) := by
  rw [InnerProductGeometry.angle, ConvexBody.inner_planarUnitVec_planarUnitVec,
    ConvexBody.norm_planarUnitVec, ConvexBody.norm_planarUnitVec, mul_one, div_one]

/-- When `|θ₁ - θ₂| ≤ π`, the angle between `planarUnitVec θ₁` and `planarUnitVec θ₂` is
`|θ₁ - θ₂|`. -/
theorem angle_planarUnitVec_eq_abs_sub {θ₁ θ₂ : ℝ} (hdiff : |θ₁ - θ₂| ≤ Real.pi) :
    InnerProductGeometry.angle (ConvexBody.planarUnitVec θ₁) (ConvexBody.planarUnitVec θ₂) =
      |θ₁ - θ₂| := by
  rw [inner_planarUnitVec_cos_angle, ← Real.cos_abs (θ₁ - θ₂),
    Real.arccos_cos (abs_nonneg _) hdiff]

private noncomputable def planarRotLinearEquiv (θ : ℝ) : Plane ≃ₗ[ℝ] Plane where
  toFun x :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]
  map_add' x y := by apply plane_eq_of_coords <;> · simp; ring
  map_smul' r x := by apply plane_eq_of_coords <;> · simp; ring
  invFun x :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![Real.cos θ * x 0 + Real.sin θ * x 1, -Real.sin θ * x 0 + Real.cos θ * x 1]
  left_inv x := by
    apply plane_eq_of_coords
    · simp; linear_combination x 0 * Real.sin_sq_add_cos_sq θ
    · simp; linear_combination x 1 * Real.sin_sq_add_cos_sq θ
  right_inv x := by
    apply plane_eq_of_coords
    · simp; linear_combination x 0 * Real.sin_sq_add_cos_sq θ
    · simp; linear_combination x 1 * Real.sin_sq_add_cos_sq θ

/-- Counterclockwise rotation of `Plane` around the origin by angle `θ : ℝ`. -/
noncomputable def planarRotation (θ : ℝ) : Plane ≃ₗᵢ[ℝ] Plane :=
  { planarRotLinearEquiv θ with
    norm_map' x := by
      have hsq : ‖planarRotLinearEquiv θ x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_plane_eq, norm_sq_plane_eq]
        change (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
            (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
        linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ
      nlinarith [norm_nonneg (planarRotLinearEquiv θ x), norm_nonneg x] }

/-- First coordinate of `planarRotation θ x`. -/
@[simp, grind =]
theorem planarRotation_zero_coord (θ : ℝ) (x : Plane) :
    planarRotation θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := (rfl)

/-- Second coordinate of `planarRotation θ x`. -/
@[simp, grind =]
theorem planarRotation_one_coord (θ : ℝ) (x : Plane) :
    planarRotation θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := (rfl)

/-- Rotating `planarUnitVec ψ` by `θ` yields `planarUnitVec (ψ + θ)`. -/
@[simp, grind =]
theorem planarRotation_planarUnitVec (θ ψ : ℝ) :
    planarRotation θ (ConvexBody.planarUnitVec ψ) = ConvexBody.planarUnitVec (ψ + θ) := by
  apply plane_eq_of_coords
  · simp [Real.cos_add]; ring
  · simp [Real.sin_add]; ring

/-- Rotating `planarTangentVec ψ` by `θ` yields `planarTangentVec (ψ + θ)`. -/
@[simp, grind =]
theorem planarRotation_planarTangentVec (θ ψ : ℝ) :
    planarRotation θ (ConvexBody.planarTangentVec ψ) = ConvexBody.planarTangentVec (ψ + θ) := by
  rw [planarTangentVec_eq_planarUnitVec, planarRotation_planarUnitVec,
    planarTangentVec_eq_planarUnitVec]
  ring_nf

/-- Composition of two planar rotations adds their angles. -/
@[simp]
theorem planarRotation_add (θ₁ θ₂ : ℝ) (x : Plane) :
    planarRotation θ₁ (planarRotation θ₂ x) = planarRotation (θ₁ + θ₂) x := by
  apply plane_eq_of_coords
  · simp [Real.cos_add, Real.sin_add]; ring
  · simp [Real.cos_add, Real.sin_add]; ring

/-- Rotation by `0` is the identity. -/
@[simp]
theorem planarRotation_zero (x : Plane) : planarRotation 0 x = x := by
  apply plane_eq_of_coords <;> simp

/-! ### Angle of sight and isoptics -/

/-- The angle of sight of a compact convex planar body `S` from a point `P`: the supremum of the
angles `∠ Q₁ P Q₂` over all pairs `Q₁, Q₂ ∈ S`. -/
noncomputable def angleOfSight (S : ConvexBody Plane) (P : Plane) : ℝ :=
  sSup { InnerProductGeometry.angle (Q₁ - P) (Q₂ - P) |
    (Q₁ ∈ (S : Set Plane)) (Q₂ ∈ (S : Set Plane)) }

/-- Definitional unfolding of `angleOfSight`. -/
theorem angleOfSight_def (S : ConvexBody Plane) (P : Plane) :
    angleOfSight S P = sSup { InnerProductGeometry.angle (Q₁ - P) (Q₂ - P) |
      (Q₁ ∈ (S : Set Plane)) (Q₂ ∈ (S : Set Plane)) } := (rfl)

private noncomputable def sightAngleSet (S : ConvexBody Plane) (P : Plane) : Set ℝ :=
  (fun q : Plane × Plane ↦ InnerProductGeometry.angle (q.1 - P) (q.2 - P)) ''
    ((S : Set Plane) ×ˢ (S : Set Plane))

private lemma sightAngleSet_eq (S : ConvexBody Plane) (P : Plane) :
    sightAngleSet S P = { InnerProductGeometry.angle (Q₁ - P) (Q₂ - P) |
      (Q₁ ∈ (S : Set Plane)) (Q₂ ∈ (S : Set Plane)) } := by
  ext r
  simp only [sightAngleSet, mem_image, mem_prod, Prod.exists, mem_ofPred_eq]
  tauto

private lemma sightAngleSet_nonempty (S : ConvexBody Plane) (P : Plane) :
    (sightAngleSet S P).Nonempty := by
  obtain ⟨Q, hQ⟩ := S.nonempty
  exact ⟨InnerProductGeometry.angle (Q - P) (Q - P), (Q, Q), ⟨hQ, hQ⟩, rfl⟩

private lemma sightAngleSet_bddAbove (S : ConvexBody Plane) (P : Plane) :
    BddAbove (sightAngleSet S P) := by
  refine ⟨Real.pi, ?_⟩
  rintro _ ⟨q, -, rfl⟩
  exact InnerProductGeometry.angle_le_pi _ _

/-- The angle of sight is always nonnegative. -/
theorem angleOfSight_nonneg (S : ConvexBody Plane) (P : Plane) :
    0 ≤ angleOfSight S P := by
  obtain ⟨Q, hQ⟩ := S.nonempty
  rw [angleOfSight_def, ← sightAngleSet_eq]
  exact (InnerProductGeometry.angle_nonneg (Q - P) (Q - P)).trans
    (le_csSup (sightAngleSet_bddAbove S P) ⟨(Q, Q), ⟨hQ, hQ⟩, rfl⟩)

/-- The angle of sight never exceeds `π`. -/
theorem angleOfSight_le_pi (S : ConvexBody Plane) (P : Plane) :
    angleOfSight S P ≤ Real.pi := by
  rw [angleOfSight_def, ← sightAngleSet_eq]
  exact csSup_le (sightAngleSet_nonempty S P) fun _ ⟨_, _, hr⟩ ↦
    hr ▸ InnerProductGeometry.angle_le_pi _ _

/-- Every pair of points `Q₁, Q₂ ∈ S` subtends at most `angleOfSight S P` from `P`. -/
theorem angle_sub_le_angleOfSight {S : ConvexBody Plane} {P Q₁ Q₂ : Plane}
    (hQ₁ : Q₁ ∈ S) (hQ₂ : Q₂ ∈ S) :
    InnerProductGeometry.angle (Q₁ - P) (Q₂ - P) ≤ angleOfSight S P := by
  rw [angleOfSight_def, ← sightAngleSet_eq]
  exact le_csSup (sightAngleSet_bddAbove S P) ⟨(Q₁, Q₂), ⟨hQ₁, hQ₂⟩, rfl⟩

/-- Upper bound criterion for `angleOfSight S P`. -/
theorem angleOfSight_le_iff {S : ConvexBody Plane} {P : Plane} {c : ℝ} :
    angleOfSight S P ≤ c ↔
      ∀ Q₁ ∈ S, ∀ Q₂ ∈ S, InnerProductGeometry.angle (Q₁ - P) (Q₂ - P) ≤ c := by
  rw [angleOfSight_def, ← sightAngleSet_eq]
  refine ⟨fun hc Q₁ hQ₁ Q₂ hQ₂ ↦
      (le_csSup (sightAngleSet_bddAbove S P) ⟨(Q₁, Q₂), ⟨hQ₁, hQ₂⟩, rfl⟩).trans hc,
    fun hall ↦ csSup_le (sightAngleSet_nonempty S P) ?_⟩
  rintro _ ⟨⟨Q₁, Q₂⟩, ⟨hQ₁, hQ₂⟩, rfl⟩
  exact hall Q₁ hQ₁ Q₂ hQ₂

/-- Monotonicity of `angleOfSight` with respect to inclusion of convex bodies. -/
theorem angleOfSight_mono {S₁ S₂ : ConvexBody Plane} (hsub : (S₁ : Set Plane) ⊆ (S₂ : Set Plane))
    (P : Plane) :
    angleOfSight S₁ P ≤ angleOfSight S₂ P :=
  angleOfSight_le_iff.mpr fun _ hQ₁ _ hQ₂ ↦ angle_sub_le_angleOfSight (hsub hQ₁) (hsub hQ₂)

/-- Translation invariance of `angleOfSight` under `v +ᵥ S`. -/
@[simp]
theorem angleOfSight_vadd (S : ConvexBody Plane) (v P : Plane) :
    angleOfSight (v +ᵥ S) (v + P) = angleOfSight S P := by
  refine le_antisymm (angleOfSight_le_iff.mpr fun Q₁ hQ₁ Q₂ hQ₂ ↦ ?_)
    (angleOfSight_le_iff.mpr fun Q₁ hQ₁ Q₂ hQ₂ ↦ ?_)
  · rw [ConvexBody.mem_vadd] at hQ₁ hQ₂
    rw [show Q₁ - (v + P) = (-v + Q₁) - P by abel, show Q₂ - (v + P) = (-v + Q₂) - P by abel]
    exact angle_sub_le_angleOfSight hQ₁ hQ₂
  · have hQ₁' : v + Q₁ ∈ v +ᵥ S := by rw [ConvexBody.mem_vadd, neg_add_cancel_left]; exact hQ₁
    have hQ₂' : v + Q₂ ∈ v +ᵥ S := by rw [ConvexBody.mem_vadd, neg_add_cancel_left]; exact hQ₂
    have h := angle_sub_le_angleOfSight (P := v + P) hQ₁' hQ₂'
    rwa [show (v + Q₁) - (v + P) = Q₁ - P by abel,
      show (v + Q₂) - (v + P) = Q₂ - P by abel] at h

private lemma angle_linearIsometryEquiv (f : Plane ≃ₗᵢ[ℝ] Plane) (x y : Plane) :
    InnerProductGeometry.angle (f x) (f y) = InnerProductGeometry.angle x y := by
  rw [InnerProductGeometry.angle, InnerProductGeometry.angle, f.inner_map_map,
    f.norm_map, f.norm_map]

/-- Rotation invariance of `angleOfSight` for any linear isometry `f : Plane ≃ₗᵢ[ℝ] Plane`. -/
theorem angleOfSight_map_linearIsometryEquiv (S : ConvexBody Plane)
    (f : Plane ≃ₗᵢ[ℝ] Plane) (P : Plane) :
    angleOfSight (S.map f.toContinuousLinearMap) (f P) = angleOfSight S P := by
  refine le_antisymm (angleOfSight_le_iff.mpr fun Q₁ hQ₁ Q₂ hQ₂ ↦ ?_)
    (angleOfSight_le_iff.mpr fun Q₁ hQ₁ Q₂ hQ₂ ↦ ?_)
  · obtain ⟨x₁, hx₁, rfl⟩ := ConvexBody.mem_map.mp hQ₁
    obtain ⟨x₂, hx₂, rfl⟩ := ConvexBody.mem_map.mp hQ₂
    change InnerProductGeometry.angle (f x₁ - f P) (f x₂ - f P) ≤ angleOfSight S P
    rw [← map_sub, ← map_sub, angle_linearIsometryEquiv]
    exact angle_sub_le_angleOfSight hx₁ hx₂
  · have h := angle_sub_le_angleOfSight (S := S.map f.toContinuousLinearMap) (P := f P)
        (ConvexBody.mem_map.mpr ⟨Q₁, hQ₁, rfl⟩) (ConvexBody.mem_map.mpr ⟨Q₂, hQ₂, rfl⟩)
    change InnerProductGeometry.angle (f Q₁ - f P) (f Q₂ - f P) ≤ _ at h
    rwa [← map_sub, ← map_sub, angle_linearIsometryEquiv] at h

/-- When `P ∉ S`, compactness of `S` guarantees that `angleOfSight S P` is attained by two points
`Q₁, Q₂ ∈ S`. -/
theorem exists_mem_angleOfSight_eq (S : ConvexBody Plane) {P : Plane}
    (hP : P ∉ (S : Set Plane)) :
    ∃ Q₁ ∈ (S : Set Plane), ∃ Q₂ ∈ (S : Set Plane),
      InnerProductGeometry.angle (Q₁ - P) (Q₂ - P) = angleOfSight S P := by
  have hcomp : IsCompact ((S : Set Plane) ×ˢ (S : Set Plane)) := S.isCompact.prod S.isCompact
  have hne : ((S : Set Plane) ×ˢ (S : Set Plane)).Nonempty := S.nonempty.prod S.nonempty
  have hcont : ContinuousOn
      (fun q : Plane × Plane ↦ InnerProductGeometry.angle (q.1 - P) (q.2 - P))
      ((S : Set Plane) ×ˢ (S : Set Plane)) := by
    intro q hq
    have hq1 : q.1 - P ≠ 0 := sub_ne_zero.mpr fun h ↦ hP (h ▸ hq.1)
    have hq2 : q.2 - P ≠ 0 := sub_ne_zero.mpr fun h ↦ hP (h ▸ hq.2)
    exact (InnerProductGeometry.continuousAt_angle hq1 hq2).comp
      ((continuous_fst.sub continuous_const).prodMk
        (continuous_snd.sub continuous_const)).continuousAt |>.continuousWithinAt
  obtain ⟨⟨Q₁, Q₂⟩, hQ, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨Q₁, hQ.1, Q₂, hQ.2, le_antisymm (angle_sub_le_angleOfSight hQ.1 hQ.2) ?_⟩
  rw [angleOfSight_def, ← sightAngleSet_eq]
  refine csSup_le (sightAngleSet_nonempty S P) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact hmax hq

/-- For `P ∉ S`, the angle of sight of a convex body `S` is strictly less than `π`. -/
theorem angleOfSight_lt_pi_of_not_mem (S : ConvexBody Plane) {P : Plane}
    (hP : P ∉ (S : Set Plane)) :
    angleOfSight S P < Real.pi := by
  obtain ⟨Q₁, hQ₁, Q₂, hQ₂, heq⟩ := exists_mem_angleOfSight_eq S hP
  rw [← heq]
  refine lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) fun hpi ↦ ?_
  obtain ⟨_, r, hr_neg, hr_eq⟩ := InnerProductGeometry.angle_eq_pi_iff.mp hpi
  have h1r : 0 < 1 - r := by linarith
  have hsum : (-r) / (1 - r) + 1 / (1 - r) = 1 := by field_simp [h1r.ne']; ring
  have hcomb : ((-r) / (1 - r)) • Q₁ + (1 / (1 - r)) • Q₂ ∈ S :=
    S.convex hQ₁ hQ₂ (div_nonneg (by linarith) h1r.le) (div_nonneg zero_le_one h1r.le) hsum
  have h2 : (-r) • Q₁ + Q₂ = (1 - r) • P :=
    calc (-r) • Q₁ + Q₂ = (Q₂ - P) - r • (Q₁ - P) + (1 - r) • P := by module
      _ = (1 - r) • P := by rw [hr_eq, sub_self, zero_add]
  have hP_eq : ((-r) / (1 - r)) • Q₁ + (1 / (1 - r)) • Q₂ = P := by
    rw [show (-r) / (1 - r) = (1 - r)⁻¹ * (-r) by ring, one_div, ← smul_smul, ← smul_add,
      h2, smul_smul, inv_mul_cancel₀ h1r.ne', one_smul]
  exact hP (hP_eq ▸ hcomb)

/-- The `α`-isoptic of a convex planar body `S`: the locus of exterior points `P` from which
`S` has angle of sight `α`. -/
def isoptic (S : ConvexBody Plane) (α : ℝ) : Set Plane :=
  { P | P ∉ (S : Set Plane) ∧ angleOfSight S P = α }

/-- Definitional unfolding of `isoptic`. -/
theorem isoptic_def (S : ConvexBody Plane) (α : ℝ) :
    isoptic S α = { P | P ∉ (S : Set Plane) ∧ angleOfSight S P = α } := (rfl)

/-- Membership in `isoptic S α`. -/
@[simp, grind =]
theorem mem_isoptic_iff {S : ConvexBody Plane} {α : ℝ} {P : Plane} :
    P ∈ isoptic S α ↔ P ∉ (S : Set Plane) ∧ angleOfSight S P = α := Iff.rfl

/-- Distinct angles `α₁ ≠ α₂` determine disjoint isoptics `isoptic S α₁` and `isoptic S α₂`. -/
theorem disjoint_isoptic (S : ConvexBody Plane) {α₁ α₂ : ℝ} (hne : α₁ ≠ α₂) :
    Disjoint (isoptic S α₁) (isoptic S α₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)

/-- Predicate expressing that the circle `Metric.sphere O r` (`r > 0`) is an `α`-isoptic of a
compact convex body `S` contained in the open disk `Metric.ball O r`. -/
def IsCircularIsoptic (S : ConvexBody Plane) (O : Plane) (r α : ℝ) : Prop :=
  0 < r ∧ (S : Set Plane) ⊆ Metric.ball O r ∧ ∀ P ∈ Metric.sphere O r, angleOfSight S P = α

/-- Definitional unfolding of `IsCircularIsoptic`. -/
theorem isCircularIsoptic_def (S : ConvexBody Plane) (O : Plane) (r α : ℝ) :
    IsCircularIsoptic S O r α =
      (0 < r ∧ (S : Set Plane) ⊆ Metric.ball O r ∧ ∀ P ∈ Metric.sphere O r, angleOfSight S P = α) :=
  (rfl)

/-- Every point on `Metric.sphere O r` belongs to `isoptic S α` when `IsCircularIsoptic S O r α`. -/
theorem IsCircularIsoptic.mem_isoptic {S : ConvexBody Plane} {O : Plane} {r α : ℝ}
    (h : IsCircularIsoptic S O r α) {P : Plane} (hP : P ∈ Metric.sphere O r) :
    P ∈ isoptic S α :=
  ⟨fun hPS ↦ by linarith [Metric.mem_ball.mp (h.2.1 hPS), Metric.mem_sphere.mp hP], h.2.2 P hP⟩

/-- Translating `S` by `-O` centers a circular isoptic at the origin `0`. -/
theorem IsCircularIsoptic.translate_origin {S : ConvexBody Plane} {O : Plane} {r α : ℝ}
    (h : IsCircularIsoptic S O r α) :
    IsCircularIsoptic ((-O) +ᵥ S) 0 r α := by
  rcases h with ⟨hr, hsub, hang⟩
  refine ⟨hr, fun x hx ↦ ?_, fun P hP ↦ ?_⟩
  · have hx' : O + x ∈ S := by simpa using ConvexBody.mem_vadd.mp hx
    have hb := hsub hx'
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] at hb
    rwa [Metric.mem_ball, dist_zero_right]
  · have hOP : O + P ∈ Metric.sphere O r := by
      rw [Metric.mem_sphere, dist_self_add_left]
      simpa [Metric.mem_sphere, dist_zero_right] using hP
    have h2 := angleOfSight_vadd ((-O) +ᵥ S) O P
    rw [vadd_neg_vadd] at h2
    linarith [hang (O + P) hOP]

/-! ### Planar disks and their circular isoptics -/

/-- Predicate expressing that a compact convex body `S` is a closed Euclidean disk. -/
def IsDisk (S : ConvexBody Plane) : Prop :=
  ∃ (c : Plane) (ρ : ℝ), 0 ≤ ρ ∧ (S : Set Plane) = Metric.closedBall c ρ

/-- Definitional unfolding of `IsDisk`. -/
theorem isDisk_def (S : ConvexBody Plane) :
    IsDisk S = ∃ (c : Plane) (ρ : ℝ), 0 ≤ ρ ∧ (S : Set Plane) = Metric.closedBall c ρ := (rfl)

/-- Every canonical closed ball `ConvexBody.closedBall c hρ` satisfies `IsDisk`. -/
theorem isDisk_closedBall (c : Plane) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsDisk (ConvexBody.closedBall c _ hρ) :=
  ⟨c, ρ, hρ, ConvexBody.coe_closedBall c _ hρ⟩

/-- Inner support function of `ConvexBody.closedBall c hρ` in a unit direction `u`. -/
theorem innerSupportFun_closedBall (c : Plane) {ρ : ℝ} (hρ : 0 ≤ ρ) {u : Plane} (hu : ‖u‖ = 1) :
    (ConvexBody.closedBall c _ hρ).innerSupportFun u = inner ℝ c u + ρ := by
  rw [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_closedBall,
    InnerProductSpace.toDual_apply_apply, real_inner_comm,
    LinearIsometryEquiv.norm_map, hu, mul_one]

/-- If the inner support function of `S` in every unit direction matches `inner ℝ c u + ρ`, then
`S` is the closed disk `Metric.closedBall c ρ`. -/
theorem eq_closedBall_of_innerSupportFun_eq {S : ConvexBody Plane} {c : Plane} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (h : ∀ ψ : ℝ,
      S.innerSupportFun (ConvexBody.planarUnitVec ψ) =
        inner ℝ c (ConvexBody.planarUnitVec ψ) + ρ) :
    (S : Set Plane) = Metric.closedBall c ρ := by
  have hbody : S = ConvexBody.closedBall c _ hρ := ConvexBody.eq_iff_innerSupportFun_eq.mpr <|
    funext fun v ↦ by
      obtain ⟨θ, hv⟩ := exists_polar_coords v
      rw [hv, S.innerSupportFun_smul_of_nonneg _ (norm_nonneg v),
        (ConvexBody.closedBall c _ hρ).innerSupportFun_smul_of_nonneg _ (norm_nonneg v), h θ,
        innerSupportFun_closedBall c hρ (ConvexBody.norm_planarUnitVec θ)]
  exact (congrArg SetLike.coe hbody).trans (ConvexBody.coe_closedBall c _ hρ)

private lemma angleOfSight_closedBall_origin {r α : ℝ} (hr : 0 < r)
    (hα0 : 0 < α) (hαpi : α < Real.pi)
    {hρ_nn : 0 ≤ r * Real.sin (α / 2)} {P₀ : Plane} (hP₀_norm : ‖P₀‖ = r) :
    angleOfSight (ConvexBody.closedBall (0 : Plane) _ hρ_nn) P₀ = α := by
  set ρ := r * Real.sin (α / 2)
  have hρ_def : ρ = r * Real.sin (α / 2) := rfl
  have hρ_pos : 0 < ρ := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hsin_lt : Real.sin (α / 2) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hρ_lt : ρ < r := mul_lt_of_lt_one_right hr hsin_lt
  obtain ⟨φ, hφ⟩ := exists_polar_coords P₀
  rw [hP₀_norm] at hφ
  have hcos_half_pos : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hhalf_sector : ∀ Q ∈ ConvexBody.closedBall (0 : Plane) _ hρ_nn,
      0 < ‖Q - P₀‖ ∧ ∃ θ ∈ Icc (φ + Real.pi - α / 2) (φ + Real.pi + α / 2),
        Q - P₀ = ‖Q - P₀‖ • ConvexBody.planarUnitVec θ := by
    intro Q hQ
    rw [ConvexBody.mem_closedBall, dist_zero_right] at hQ
    have hQP_pos : 0 < ‖Q - P₀‖ := norm_pos_iff.mpr fun h0 ↦ by
      have : ‖Q‖ = r := by rw [sub_eq_zero.mp h0, hP₀_norm]
      linarith
    obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_polar_coords_in_Icc (Q - P₀) φ
    have hden_pos : 0 < ‖Q - P₀‖ * r := mul_pos hQP_pos hr
    have hcos_eq : Real.cos (θ - (φ + Real.pi)) =
        (r ^ 2 - inner ℝ P₀ Q) / (‖Q - P₀‖ * r) := by
      have hdot : inner ℝ (Q - P₀) (-P₀) = ‖Q - P₀‖ * r * Real.cos (θ - (φ + Real.pi)) :=
        calc inner ℝ (Q - P₀) (-P₀)
            = inner ℝ (‖Q - P₀‖ • ConvexBody.planarUnitVec θ)
                (-(r • ConvexBody.planarUnitVec φ)) := by rw [← hθ_eq, ← hφ]
          _ = ‖Q - P₀‖ * r * Real.cos (θ - (φ + Real.pi)) := by
              rw [← smul_neg, planarUnitVec_neg, real_inner_smul_left,
                real_inner_smul_right, ConvexBody.inner_planarUnitVec_planarUnitVec]; ring
      have hdot2 : inner ℝ (Q - P₀) (-P₀) = r ^ 2 - inner ℝ P₀ Q := by
        rw [inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq, hP₀_norm,
          real_inner_comm]
        ring
      rw [← hdot2, hdot]; field_simp [hden_pos.ne']
    have hnum_nonneg : 0 ≤ r ^ 2 - inner ℝ P₀ Q := by
      have hcs : inner ℝ P₀ Q ≤ r * ρ := (real_inner_le_norm P₀ Q).trans
        (by rw [hP₀_norm]; exact mul_le_mul_of_nonneg_left hQ hr.le)
      nlinarith [mul_pos hr hρ_pos]
    have hcos_ge : Real.cos (α / 2) ≤ Real.cos (θ - (φ + Real.pi)) := by
      rw [hcos_eq, le_div_iff₀ hden_pos]
      have hsq_norm : ‖Q - P₀‖ ^ 2 = ‖Q‖ ^ 2 - 2 * inner ℝ P₀ Q + r ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hP₀_norm, real_inner_comm]
        ring
      have hsc := Real.sin_sq_add_cos_sq (α / 2)
      have hid : (r ^ 2 - inner ℝ P₀ Q) ^ 2 - (Real.cos (α / 2) * (‖Q - P₀‖ * r)) ^ 2 =
          (inner ℝ P₀ Q - r ^ 2 * Real.sin (α / 2) ^ 2) ^ 2 +
            r ^ 2 * Real.cos (α / 2) ^ 2 * (ρ ^ 2 - ‖Q‖ ^ 2) := by
        rw [mul_pow, mul_pow, hsq_norm, hρ_def,
          show Real.cos (α / 2) ^ 2 = 1 - Real.sin (α / 2) ^ 2 by linarith]; ring
      have hdiff_nonneg : 0 ≤ (r ^ 2 - inner ℝ P₀ Q) ^ 2 -
          (Real.cos (α / 2) * (‖Q - P₀‖ * r)) ^ 2 := by
        rw [hid]; have : 0 ≤ ρ ^ 2 - ‖Q‖ ^ 2 := by nlinarith [norm_nonneg Q]
        positivity
      nlinarith [mul_nonneg hcos_half_pos.le hden_pos.le]
    have habs_le : |θ - (φ + Real.pi)| ≤ Real.pi :=
      abs_le.mpr ⟨by linarith [hθ_mem.1], by linarith [hθ_mem.2]⟩
    have harc : |θ - (φ + Real.pi)| ≤ α / 2 := by
      rw [← Real.arccos_cos (abs_nonneg _) habs_le, Real.cos_abs,
        ← Real.arccos_cos (by linarith) (by linarith : α / 2 ≤ Real.pi)]
      exact Real.arccos_le_arccos hcos_ge
    rw [abs_le] at harc
    exact ⟨hQP_pos, θ, ⟨by linarith [harc.1], by linarith [harc.2]⟩, hθ_eq⟩
  refine le_antisymm (angleOfSight_le_iff.mpr fun Q₁ hQ₁ Q₂ hQ₂ ↦ ?_) ?_
  · obtain ⟨hQ₁_pos, θ₁, hθ₁_mem, hθ₁_eq⟩ := hhalf_sector Q₁ hQ₁
    obtain ⟨hQ₂_pos, θ₂, hθ₂_mem, hθ₂_eq⟩ := hhalf_sector Q₂ hQ₂
    have hdiff : |θ₁ - θ₂| ≤ α :=
      abs_le.mpr ⟨by linarith [hθ₁_mem.1, hθ₂_mem.2], by linarith [hθ₁_mem.2, hθ₂_mem.1]⟩
    rw [hθ₁_eq, hθ₂_eq, InnerProductGeometry.angle_smul_left_of_pos _ _ hQ₁_pos,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hQ₂_pos,
      angle_planarUnitVec_eq_abs_sub (hdiff.trans hαpi.le)]
    exact hdiff
  · let Qsgn (ε : ℝ) : Plane := (ρ * Real.sin (α / 2)) • ConvexBody.planarUnitVec φ +
      (ε * (ρ * Real.cos (α / 2))) • ConvexBody.planarTangentVec φ
    have hQ_mem : ∀ ε : ℝ, ε ^ 2 = 1 →
        Qsgn ε ∈ ConvexBody.closedBall (0 : Plane) _ hρ_nn := by
      intro ε hε
      rw [ConvexBody.mem_closedBall, dist_zero_right]
      have hsq : ‖Qsgn ε‖ ^ 2 = ρ ^ 2 := by
        rw [norm_sq_plane_eq]
        simp only [Qsgn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          ConvexBody.planarUnitVec_zero_coord, ConvexBody.planarUnitVec_one_coord,
          ConvexBody.planarTangentVec_zero_coord, ConvexBody.planarTangentVec_one_coord]
        linear_combination
          (ρ ^ 2 * (Real.sin (α / 2) ^ 2 + ε ^ 2 * Real.cos (α / 2) ^ 2)) *
            Real.sin_sq_add_cos_sq φ +
          (ρ ^ 2 * Real.cos (α / 2) ^ 2) * hε + ρ ^ 2 * Real.sin_sq_add_cos_sq (α / 2)
      nlinarith [norm_nonneg (Qsgn ε)]
    have hQ_sub : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
        Qsgn (-ε) - P₀ = (r * Real.cos (α / 2)) •
          ConvexBody.planarUnitVec (φ + Real.pi + ε * (α / 2)) := by
      intro ε hε
      have hcos_ε : Real.cos (ε * (α / 2)) = Real.cos (α / 2) := by
        rcases hε with rfl | rfl <;> simp
      have hsin_ε : Real.sin (ε * (α / 2)) = ε * Real.sin (α / 2) := by
        rcases hε with rfl | rfl <;> simp
      rw [hφ]
      apply plane_eq_of_coords
      · simp only [Qsgn, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          ConvexBody.planarUnitVec_zero_coord, ConvexBody.planarTangentVec_zero_coord,
          show φ + Real.pi + ε * (α / 2) = (φ + ε * (α / 2)) + Real.pi by ring,
          Real.cos_add, Real.cos_pi, Real.sin_pi, hcos_ε, hsin_ε, hρ_def]
        linear_combination (r * Real.cos φ) * Real.sin_sq_add_cos_sq (α / 2)
      · simp only [Qsgn, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          ConvexBody.planarUnitVec_one_coord, ConvexBody.planarTangentVec_one_coord,
          show φ + Real.pi + ε * (α / 2) = (φ + ε * (α / 2)) + Real.pi by ring,
          Real.sin_add, Real.cos_pi, Real.sin_pi, hcos_ε, hsin_ε, hρ_def]
        linear_combination (r * Real.sin φ) * Real.sin_sq_add_cos_sq (α / 2)
    have hrcos : 0 < r * Real.cos (α / 2) := mul_pos hr hcos_half_pos
    have hQ₁_sub := hQ_sub (-1) (Or.inr rfl)
    rw [neg_neg] at hQ₁_sub
    have hQ₂_sub := hQ_sub 1 (Or.inl rfl)
    have hang_eq : InnerProductGeometry.angle (Qsgn 1 - P₀) (Qsgn (-1) - P₀) = α := by
      rw [hQ₁_sub, hQ₂_sub, InnerProductGeometry.angle_smul_left_of_pos _ _ hrcos,
        InnerProductGeometry.angle_smul_right_of_pos _ _ hrcos, inner_planarUnitVec_cos_angle,
        show (φ + Real.pi + -1 * (α / 2)) - (φ + Real.pi + 1 * (α / 2)) = -α by ring,
        Real.cos_neg, Real.arccos_cos hα0.le hαpi.le]
    calc α = InnerProductGeometry.angle (Qsgn 1 - P₀) (Qsgn (-1) - P₀) := hang_eq.symm
      _ ≤ angleOfSight (ConvexBody.closedBall (0 : Plane) _ hρ_nn) P₀ :=
          angle_sub_le_angleOfSight (hQ_mem 1 (by norm_num)) (hQ_mem (-1) (by norm_num))

/-- A disk centered at `O` of radius `r * Real.sin (α / 2)` (`0 < α < π`, `0 < r`) has circular
isoptic `Metric.sphere O r` of angle `α`. -/
theorem isCircularIsoptic_closedBall (O : Plane) {r α : ℝ} (hr : 0 < r)
    (hα0 : 0 < α) (hαpi : α < Real.pi) :
    IsCircularIsoptic
      (ConvexBody.closedBall O
        _ (mul_nonneg hr.le
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith : α / 2 ≤ Real.pi))))
      O r α := by
  have hρ_nn : 0 ≤ r * Real.sin (α / 2) :=
    mul_nonneg hr.le
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith : α / 2 ≤ Real.pi))
  have hsin_lt : Real.sin (α / 2) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hρ_lt : r * Real.sin (α / 2) < r := mul_lt_of_lt_one_right hr hsin_lt
  refine ⟨hr, fun x hx ↦ ?_, fun P hP ↦ ?_⟩
  · rw [ConvexBody.coe_closedBall, Metric.mem_closedBall] at hx
    exact Metric.mem_ball.mpr (hx.trans_lt hρ_lt)
  · have htr : O +ᵥ ConvexBody.closedBall (0 : Plane) _ hρ_nn =
    ConvexBody.closedBall O _ hρ_nn := by
      ext x
      simp [Metric.mem_closedBall, dist_eq_norm, sub_eq_neg_add]
    have hshift := angleOfSight_vadd (ConvexBody.closedBall (0 : Plane) _ hρ_nn) O (P - O)
    rw [htr, add_sub_cancel] at hshift
    rw [hshift]
    exact angleOfSight_closedBall_origin hr hα0 hαpi
      (by simpa [Metric.mem_sphere, dist_eq_norm] using hP)

/-- Explicit angle of sight of a closed disk `ConvexBody.closedBall O hρ.le` of radius `ρ > 0`
from any exterior point `P` with `ρ < dist P O`. -/
theorem angleOfSight_closedBall_of_lt_dist (O : Plane) {ρ : ℝ} (hρ : 0 < ρ) {P : Plane}
    (hP : ρ < dist P O) :
    angleOfSight (ConvexBody.closedBall O _ hρ.le) P = 2 * Real.arcsin (ρ / dist P O) := by
  set r := dist P O
  have hr : 0 < r := hρ.trans hP
  have hdiv_pos : 0 < ρ / r := div_pos hρ hr
  have hdiv_lt : ρ / r < 1 := (div_lt_one hr).mpr hP
  set α := 2 * Real.arcsin (ρ / r)
  have hα0 : 0 < α := by dsimp [α]; linarith [Real.arcsin_pos.mpr hdiv_pos]
  have hαpi : α < Real.pi := by dsimp [α]; linarith [Real.arcsin_lt_pi_div_two.mpr hdiv_lt]
  have hsin : r * Real.sin (α / 2) = ρ := by
    rw [show α / 2 = Real.arcsin (ρ / r) by dsimp [α]; ring,
      Real.sin_arcsin (by linarith) hdiv_lt.le, mul_div_cancel₀ _ hr.ne']
  have hball_eq :
      ConvexBody.closedBall O
        _ (mul_nonneg hr.le
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith : α / 2 ≤ Real.pi))) =
      ConvexBody.closedBall O _ hρ.le := by
    ext x; simp [Metric.mem_closedBall, hsin]
  have hiso := isCircularIsoptic_closedBall O hr hα0 hαpi
  rw [hball_eq] at hiso
  exact hiso.2.2 P (Metric.mem_sphere.mpr rfl)

/-- Explicit angle of sight of the closed unit disk `ConvexBody.closedBall 0 zero_le_one` from any
exterior point `P` with `1 < ‖P‖`: `angleOfSight = 2 * Real.arcsin (‖P‖⁻¹)`. -/
theorem angleOfSight_unitBall_of_one_lt_norm {P : Plane} (hP : 1 < ‖P‖) :
    angleOfSight (ConvexBody.closedBall (0 : Plane) 1 zero_le_one) P =
      2 * Real.arcsin (‖P‖⁻¹) := by
  have hP' : (1 : ℝ) < dist P 0 := by simpa [dist_zero_right] using hP
  simpa [dist_zero_right, one_div] using
    angleOfSight_closedBall_of_lt_dist (0 : Plane) zero_lt_one hP'

/-- When `S` has nonempty interior, every exterior point `P ∉ S` sees `S` under a strictly positive
angle of sight. -/
theorem angleOfSight_pos_of_interior_nonempty {S : ConvexBody Plane}
    (hint : (interior (S : Set Plane)).Nonempty) {P : Plane} (hP : P ∉ (S : Set Plane)) :
    0 < angleOfSight S P := by
  obtain ⟨c, hc⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  set ρ := ε / 2
  have hρ : 0 < ρ := half_pos hε
  have hsub : (ConvexBody.closedBall c _ hρ.le : Set Plane) ⊆ (S : Set Plane) := fun x hx ↦
    hball (Metric.closedBall_subset_ball (half_lt_self hε)
      (by rwa [ConvexBody.coe_closedBall] at hx))
  have hlt : ρ < dist P c := lt_of_not_ge fun hle ↦
    hP (hsub (by rw [ConvexBody.coe_closedBall, Metric.mem_closedBall]; exact hle))
  have hpos : 0 < 2 * Real.arcsin (ρ / dist P c) :=
    mul_pos zero_lt_two (Real.arcsin_pos.mpr (div_pos hρ (hρ.trans hlt)))
  exact hpos.trans_le ((angleOfSight_closedBall_of_lt_dist c hρ hlt).symm.trans_le
    (angleOfSight_mono hsub P))

/-- When `S` has nonempty interior, the exterior `Sᶜ` is partitioned by the `α`-isoptics
`isoptic S α` as `α` ranges over `(0, π)`. -/
theorem compl_eq_biUnion_isoptic {S : ConvexBody Plane}
    (hint : (interior (S : Set Plane)).Nonempty) :
    (S : Set Plane)ᶜ = ⋃ α ∈ Ioo 0 Real.pi, isoptic S α := by
  ext P
  simp only [mem_compl_iff, mem_iUnion, exists_prop, mem_Ioo, mem_isoptic_iff]
  exact ⟨fun hP ↦ ⟨angleOfSight S P,
    ⟨angleOfSight_pos_of_interior_nonempty hint hP, angleOfSight_lt_pi_of_not_mem S hP⟩,
    hP, rfl⟩, fun ⟨_, _, hP, _⟩ ↦ hP⟩

/-- Every `α`-isoptic (`α > 0`) of a compact convex body `S` is a bounded subset of `Plane`. -/
theorem isBounded_isoptic (S : ConvexBody Plane) {α : ℝ} (hα : 0 < α) :
    Bornology.IsBounded (isoptic S α) := by
  obtain ⟨R₀, hR₀⟩ := S.isCompact.isBounded.subset_closedBall (0 : Plane)
  set R := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsub : (S : Set Plane) ⊆ (ConvexBody.closedBall (0 : Plane) _ hR_pos.le : Set Plane) :=
    fun x hx ↦ by
      rw [ConvexBody.coe_closedBall]
      exact Metric.closedBall_subset_closedBall (le_max_left _ _) (hR₀ hx)
  set δ := min (α / 4) (Real.pi / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_le_pi4 : δ ≤ Real.pi / 4 := min_le_right _ _
  have hsin_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ_pos (lt_of_le_of_lt hδ_le_pi4 (by linarith [Real.pi_pos]))
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := R / Real.sin δ)).subset fun P hP ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  have hP_pos : 0 < ‖P‖ := (div_pos hR_pos hsin_pos).trans hgt
  have hmul_lt : R < ‖P‖ * Real.sin δ := (div_lt_iff₀ hsin_pos).mp hgt
  have hRP : R < dist P 0 := by
    rw [dist_zero_right]
    exact hmul_lt.trans_le (mul_le_of_le_one_right hP_pos.le (Real.sin_le_one δ))
  have hang_le :=
    (angleOfSight_mono hsub P).trans_eq (angleOfSight_closedBall_of_lt_dist 0 hR_pos hRP)
  have hdiv_lt : R / dist P 0 < Real.sin δ := by
    rw [dist_zero_right, div_lt_iff₀ hP_pos]
    linarith
  have hδ_arc : δ = Real.arcsin (Real.sin δ) :=
    (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).symm
  have harc_lt : Real.arcsin (R / dist P 0) < δ := by
    rw [hδ_arc]
    have hnn : 0 ≤ R / dist P 0 := div_nonneg hR_pos.le dist_nonneg
    exact Real.arcsin_lt_arcsin (by linarith) hdiv_lt (Real.sin_le_one δ)
  linarith [hP.2, min_le_left (α / 4) (Real.pi / 4)]

/-- No compact convex body `S` admits a straight line contained in `isoptic S α` for `α > 0`. -/
theorem not_line_subset_isoptic (S : ConvexBody Plane) {α : ℝ} (hα : 0 < α) :
    ¬ ∃ (P v : Plane), v ≠ 0 ∧ ∀ t : ℝ, P + t • v ∈ isoptic S α := by
  rintro ⟨P, v, hv, hline⟩
  obtain ⟨M, hM⟩ := (isBounded_isoptic S hα).subset_closedBall P
  set t := (|M| + 1) / ‖v‖
  have hmem := hM (hline t)
  rw [Metric.mem_closedBall, dist_self_add_left, norm_smul,
    Real.norm_of_nonneg (div_nonneg (by positivity) (norm_nonneg v)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)] at hmem
  linarith [le_abs_self M]

/-- Any closed Euclidean disk `S` having circular isoptic `Metric.sphere O r` of angle
`α ∈ (0, π)` is uniquely the disk centered at `O` of radius `r * Real.sin (α / 2)`. -/
theorem eq_closedBall_of_isCircularIsoptic_of_isDisk {S : ConvexBody Plane} {O : Plane}
    {r α : ℝ} (hiso : IsCircularIsoptic S O r α) (hα0 : 0 < α) (hαpi : α < Real.pi)
    (hdisk : IsDisk S) :
    (S : Set Plane) = Metric.closedBall O (r * Real.sin (α / 2)) := by
  rcases hiso with ⟨hr, hsub, hang⟩
  rcases hdisk with ⟨c, ρ, hρ_nn, hS_set⟩
  have hS_eq : S = ConvexBody.closedBall c _ hρ_nn :=
    SetLike.ext' (hS_set.trans (ConvexBody.coe_closedBall c _ hρ_nn).symm)
  have hlt_dist : ∀ P ∈ Metric.sphere O r, ρ < dist P c := by
    intro P hP
    by_contra hle
    have hPS : P ∈ (S : Set Plane) := by rw [hS_set, Metric.mem_closedBall]; linarith
    linarith [Metric.mem_sphere.mp hP, Metric.mem_ball.mp (hsub hPS)]
  have hsphere_vec : ∀ u : Plane, ‖u‖ = 1 → O + r • u ∈ Metric.sphere O r := fun u hu ↦ by
    rw [Metric.mem_sphere, dist_self_add_left, norm_smul,
      Real.norm_of_nonneg hr.le, hu, mul_one]
  set P₀ := O + r • ConvexBody.planarUnitVec 0
  have hP₀ : P₀ ∈ Metric.sphere O r := hsphere_vec _ (ConvexBody.norm_planarUnitVec 0)
  have hρ : 0 < ρ := by
    rcases eq_or_lt_of_le hρ_nn with rfl | hρ
    · have h0 : angleOfSight S P₀ ≤ 0 := angleOfSight_le_iff.mpr fun Q₁ hQ₁ Q₂ hQ₂ ↦ by
        have hmem_c : ∀ Q ∈ S, Q = c := fun Q hQ ↦ by
          rw [hS_eq, ConvexBody.mem_closedBall] at hQ
          exact dist_le_zero.mp hQ
        have hcP₀ : c - P₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
          have := hlt_dist P₀ hP₀; rw [← h, dist_self] at this; linarith
        rw [hmem_c Q₁ hQ₁, hmem_c Q₂ hQ₂, InnerProductGeometry.angle_self hcP₀]
      linarith [hang P₀ hP₀]
    · exact hρ
  have hc : c = O := by
    by_contra hc_ne
    set d := ‖c - O‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hc_ne)
    have hc_mem : c ∈ (S : Set Plane) := hS_set.symm ▸ Metric.mem_closedBall_self hρ_nn
    have hd_lt : d < r := by simpa [Metric.mem_ball, dist_eq_norm, d] using hsub hc_mem
    set u := d⁻¹ • (c - O)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
    have hc_sub : c - O = d • u := by
      dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
    set P₁ := O + r • u
    set P₂ := O + r • (-u)
    have hP₁ : P₁ ∈ Metric.sphere O r := hsphere_vec u hu
    have hP₂ : P₂ ∈ Metric.sphere O r := hsphere_vec (-u) (by rw [norm_neg, hu])
    have hdist₁ : dist P₁ c = r - d := by
      have hsub₁ : P₁ - c = (r - d) • u :=
        calc P₁ - c = r • u - (c - O) := by dsimp [P₁]; abel
          _ = (r - d) • u := by rw [hc_sub]; module
      rw [dist_eq_norm, hsub₁, norm_smul, Real.norm_of_nonneg (by linarith), hu, mul_one]
    have hdist₂ : dist P₂ c = r + d := by
      have hsub₂ : P₂ - c = (-(r + d)) • u :=
        calc P₂ - c = r • (-u) - (c - O) := by dsimp [P₂]; abel
          _ = (-(r + d)) • u := by rw [hc_sub]; module
      rw [dist_eq_norm, hsub₂, norm_smul, Real.norm_eq_abs,
        abs_of_neg (by linarith), neg_neg, hu, mul_one]
    have h1 := hang P₁ hP₁
    have h2 := hang P₂ hP₂
    rw [hS_eq, angleOfSight_closedBall_of_lt_dist c hρ (hlt_dist P₁ hP₁), hdist₁] at h1
    rw [hS_eq, angleOfSight_closedBall_of_lt_dist c hρ (hlt_dist P₂ hP₂), hdist₂] at h2
    have harc : Real.arcsin (ρ / (r - d)) = Real.arcsin (ρ / (r + d)) := by linarith
    have hlt₁ : ρ < r - d := hdist₁ ▸ hlt_dist P₁ hP₁
    have hlt₂ : ρ < r + d := hdist₂ ▸ hlt_dist P₂ hP₂
    have hnn₁ : 0 ≤ ρ / (r - d) := div_nonneg hρ.le (by linarith)
    have hnn₂ : 0 ≤ ρ / (r + d) := div_nonneg hρ.le (by linarith)
    have hdiv_eq := (Real.arcsin_inj (by linarith) ((div_le_one (by linarith)).mpr hlt₁.le)
      (by linarith) ((div_le_one (by linarith)).mpr hlt₂.le)).mp harc
    have hmul :=
      (div_eq_div_iff (by linarith : r - d ≠ 0) (by linarith : r + d ≠ 0)).mp hdiv_eq
    nlinarith
  subst hc
  have h0_ang := hang P₀ hP₀
  have hdist₀ : dist P₀ c = r := Metric.mem_sphere.mp hP₀
  rw [hS_eq, angleOfSight_closedBall_of_lt_dist c hρ (hlt_dist P₀ hP₀), hdist₀] at h0_ang
  have harc₀ : Real.arcsin (ρ / r) = Real.arcsin (Real.sin (α / 2)) := by
    rw [Real.arcsin_sin (by linarith [hα0, Real.pi_pos]) (by linarith [hαpi])]
    linarith
  have hρ_lt_r : ρ < r := hdist₀ ▸ hlt_dist P₀ hP₀
  have hnn₀ : 0 ≤ ρ / r := div_nonneg hρ.le hr.le
  have hdiv₀ := (Real.arcsin_inj (by linarith) ((div_le_one hr).mpr hρ_lt_r.le)
    (Real.neg_one_le_sin _) (Real.sin_le_one _)).mp harc₀
  have hρ_eq : ρ = r * Real.sin (α / 2) := by rw [← hdiv₀, mul_div_cancel₀ _ hr.ne']
  rw [hS_set, hρ_eq]

end Papers.arxiv_2504_02907

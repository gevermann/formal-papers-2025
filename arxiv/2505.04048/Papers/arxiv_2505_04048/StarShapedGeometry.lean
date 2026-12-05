module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Munch, Elena Xinyi Wang, Carola
   Wenk, "The Kinetic Hourglass Data Structure for Computing the Bottleneck Distance of Dynamic
   Data", arXiv:2505.04048, https://arxiv.org/abs/2505.04048. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2505_04048.PHT

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Planar Star-Shaped Geometry for Trivial Geometric Monodromy (Section 4.2)

This module develops the elementary planar star-shaped geometry needed for the unconditional
proof of **Theorem 4.4** (`[Arya2024]`, `main.tex` L833–L836) in `StarShapedMonodromy.lean`:

- **Definitions**: `IsStarShaped`, `InGeneralPosition`, `perpVec`, `radialSlope`,
  `unwrappedAngle`, and the strict linear component order `CompSlopeLt`.
- **Angular invariance**: `unwrappedAngle_const_on_Icc` (exact derivative cancellation).
- **Sublevel connectivity** (Lemma 1): `starShaped_sublevelGraph_connected_of_ge`,
  `starShaped_sublevelGraph_subsingleton_of_not_mem_vertices` (when `center ∉ K.vertices`,
  the sublevel set below `h_θ(center)` is already connected), and
  `starShaped_exists_lower_neighbor` (no vertex strictly above `h_θ(center)` is a local minimum).
- **Radial-slope geometry** (Lemmas 2–6b): `starShaped_same_slope_joined`,
  `compSlopeLt_trichotomous`, `starShaped_adj_no_jump`, `starShaped_separator_between`,
  `starShaped_crossing_same_comp`, and `starShaped_Su_le_Sv`.
- **Center-boundary control** (Lemmas 8–8c): `starShaped_center_boundary_deg_le_one`,
  `starShaped_center_boundary_extreme_pos`, `starShaped_center_boundary_extreme_neg`, and
  `starShaped_center_adj_all_comps`.
-/

public section

namespace Papers.arxiv_2505_04048

open SimpleGraph

/-! ## Star-Shaped Complexes and General Position -/

/-- A geometric simplicial complex `K` in `ℝ²` is **star-shaped** if there exists a center
`center ∈ |K|` such that `[center, x] ⊆ |K|` for every `x ∈ |K|` (`main.tex` L825–L826). -/
def IsStarShaped (K : Geometry.SimplicialComplex ℝ Plane) : Prop :=
  ∃ center ∈ K.space, StarConvex ℝ center K.space

theorem isStarShaped_iff {K : Geometry.SimplicialComplex ℝ Plane} :
    IsStarShaped K ↔ ∃ center ∈ K.space, StarConvex ℝ center K.space := by
  exact Iff.rfl

/-- Vertices of `K` are in **general position** in `ℝ²` if no two distinct unordered pairs of
vertices determine parallel lines (`main.tex` L835). In particular, no three vertices are
collinear and at every direction `θ` at most one unordered pair of vertices attains equal height. -/
def InGeneralPosition (K : Geometry.SimplicialComplex ℝ Plane) : Prop :=
  ∀ u₁ ∈ K.vertices, ∀ v₁ ∈ K.vertices, ∀ u₂ ∈ K.vertices, ∀ v₂ ∈ K.vertices,
    u₁ ≠ v₁ → u₂ ≠ v₂ → ({u₁, v₁} : Finset Plane) ≠ {u₂, v₂} →
    (u₁ 0 - v₁ 0) * (u₂ 1 - v₂ 1) ≠ (u₁ 1 - v₁ 1) * (u₂ 0 - v₂ 0)

theorem inGeneralPosition_iff {K : Geometry.SimplicialComplex ℝ Plane} :
    InGeneralPosition K ↔
      ∀ u₁ ∈ K.vertices, ∀ v₁ ∈ K.vertices, ∀ u₂ ∈ K.vertices, ∀ v₂ ∈ K.vertices,
        u₁ ≠ v₁ → u₂ ≠ v₂ → ({u₁, v₁} : Finset Plane) ≠ {u₂, v₂} →
        (u₁ 0 - v₁ 0) * (u₂ 1 - v₂ 1) ≠ (u₁ 1 - v₁ 1) * (u₂ 0 - v₂ 0) := by
  exact Iff.rfl

/-- Under `InGeneralPosition`, at most one unordered pair of vertices shares the same height in
any direction `unitVec θ`. -/
theorem InGeneralPosition.eq_pair_of_height_eq {K : Geometry.SimplicialComplex ℝ Plane}
    (hgp : InGeneralPosition K) {θ : ℝ} {u₁ v₁ u₂ v₂ : Plane}
    (hu₁ : u₁ ∈ K.vertices) (hv₁ : v₁ ∈ K.vertices)
    (hu₂ : u₂ ∈ K.vertices) (hv₂ : v₂ ∈ K.vertices)
    (hne₁ : u₁ ≠ v₁) (hne₂ : u₂ ≠ v₂)
    (h₁ : heightFn (unitVec θ) u₁ = heightFn (unitVec θ) v₁)
    (h₂ : heightFn (unitVec θ) u₂ = heightFn (unitVec θ) v₂) :
    ({u₁, v₁} : Finset Plane) = {u₂, v₂} := by
  by_contra hneq
  have hdet := hgp u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ hne₁ hne₂ hneq
  rw [heightFn_unitVec, heightFn_unitVec] at h₁ h₂
  have heq₁ : (u₁ 0 - v₁ 0) * Real.cos θ + (u₁ 1 - v₁ 1) * Real.sin θ = 0 := by linarith
  have heq₂ : (u₂ 0 - v₂ 0) * Real.cos θ + (u₂ 1 - v₂ 1) * Real.sin θ = 0 := by linarith
  have hcos : ((u₁ 0 - v₁ 0) * (u₂ 1 - v₂ 1) - (u₁ 1 - v₁ 1) * (u₂ 0 - v₂ 0)) *
      Real.cos θ = 0 := by
    linear_combination (u₂ 1 - v₂ 1) * heq₁ - (u₁ 1 - v₁ 1) * heq₂
  have hsin : ((u₁ 0 - v₁ 0) * (u₂ 1 - v₂ 1) - (u₁ 1 - v₁ 1) * (u₂ 0 - v₂ 0)) *
      Real.sin θ = 0 := by
    linear_combination -(u₂ 0 - v₂ 0) * heq₁ + (u₁ 0 - v₁ 0) * heq₂
  have hzero : (u₁ 0 - v₁ 0) * (u₂ 1 - v₂ 1) - (u₁ 1 - v₁ 1) * (u₂ 0 - v₂ 0) = 0 := by
    by_cases hc : Real.cos θ = 0
    · have hs : Real.sin θ ≠ 0 := by
        intro hs0
        have := Real.cos_sq_add_sin_sq θ
        rw [hc, hs0] at this; norm_num at this
      exact (mul_eq_zero.mp hsin).resolve_right hs
    · exact (mul_eq_zero.mp hcos).resolve_right hc
  exact hdet (sub_eq_zero.mp hzero)

/-! ## Orthogonal Frame, Radial Slope, and Unwrapped Polar Angle -/

/-- Unit vector orthogonal to `unitVec θ`: `perpVec θ = (-sin θ, cos θ) = d/dθ (unitVec θ)`. -/
noncomputable def perpVec (θ : ℝ) : Plane :=
  mkPlane (-Real.sin θ) (Real.cos θ)

theorem perpVec_apply_zero (θ : ℝ) : (perpVec θ) 0 = -Real.sin θ := by
  simp [perpVec, mkPlane_apply_zero]

theorem perpVec_apply_one (θ : ℝ) : (perpVec θ) 1 = Real.cos θ := by
  simp [perpVec, mkPlane_apply_one]

/-- Explicit coordinate formula for `heightFn (perpVec θ) x`. -/
theorem heightFn_perpVec (θ : ℝ) (x : Plane) :
    heightFn (perpVec θ) x = -x 0 * Real.sin θ + x 1 * Real.cos θ := by
  have heq : perpVec θ = unitVec (θ + Real.pi / 2) := by
    ext i
    fin_cases i
    · change (perpVec θ) 0 = (unitVec (θ + Real.pi / 2)) 0
      rw [perpVec_apply_zero, unitVec_apply_zero, Real.cos_add_pi_div_two]
    · change (perpVec θ) 1 = (unitVec (θ + Real.pi / 2)) 1
      rw [perpVec_apply_one, unitVec_apply_one, Real.sin_add_pi_div_two]
  rw [heq, heightFn_unitVec, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

/-- `heightFn` subtraction identity. -/
theorem heightFn_sub (ω x y : Plane) : heightFn ω (x - y) = heightFn ω x - heightFn ω y := by
  rw [sub_eq_add_neg, heightFn_add, ← neg_one_smul ℝ y, heightFn_smul]
  ring

/-- Orthonormal decomposition of any planar vector in `{unitVec θ, perpVec θ}`. -/
theorem plane_decomp_unitVec_perpVec (θ : ℝ) (z : Plane) :
    z = heightFn (unitVec θ) z • unitVec θ + heightFn (perpVec θ) z • perpVec θ := by
  ext i
  fin_cases i
  · change z 0 = (heightFn (unitVec θ) z • unitVec θ + heightFn (perpVec θ) z • perpVec θ) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heightFn_unitVec, heightFn_perpVec,
      unitVec_apply_zero, perpVec_apply_zero]
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination -z 0 * hcs
  · change z 1 = (heightFn (unitVec θ) z • unitVec θ + heightFn (perpVec θ) z • perpVec θ) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heightFn_unitVec, heightFn_perpVec,
      unitVec_apply_one, perpVec_apply_one]
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination -z 1 * hcs

/-- Exact angle-addition identity for `heightFn (unitVec (θ + δ))`. -/
theorem heightFn_unitVec_add (θ δ : ℝ) (z : Plane) :
    heightFn (unitVec (θ + δ)) z =
      Real.cos δ * heightFn (unitVec θ) z + Real.sin δ * heightFn (perpVec θ) z := by
  rw [heightFn_unitVec, heightFn_unitVec, heightFn_perpVec, Real.cos_add, Real.sin_add]
  ring

/-- Radial slope `σ_θ(x) = ⟪x - center, perpVec θ⟫ / ⟪x - center, unitVec θ⟫` on the open
lower half-plane `{x | h_θ(x) < h_θ(center)}`. Equal to `tan(α - (θ + π))` where `α` is the
polar angle of `x - center`. -/
noncomputable def radialSlope (center : Plane) (θ : ℝ) (x : Plane) : ℝ :=
  heightFn (perpVec θ) (x - center) / heightFn (unitVec θ) (x - center)

theorem radialSlope_eq (center : Plane) (θ : ℝ) (x : Plane) :
    radialSlope center θ x =
      heightFn (perpVec θ) (x - center) / heightFn (unitVec θ) (x - center) := by
  rfl

/-- Unwrapped polar angle `α(θ, x) = θ + π + arctan(σ_θ(x)) ∈ (θ + π/2, θ + 3π/2)`. -/
noncomputable def unwrappedAngle (center : Plane) (θ : ℝ) (x : Plane) : ℝ :=
  θ + Real.pi + Real.arctan (radialSlope center θ x)

theorem unwrappedAngle_eq (center : Plane) (θ : ℝ) (x : Plane) :
    unwrappedAngle center θ x = θ + Real.pi + Real.arctan (radialSlope center θ x) := by rfl

/-- `unwrappedAngle center θ x` always lies in the sliding open interval `(θ + π/2, θ + 3π/2)`. -/
theorem unwrappedAngle_mem_Ioo (center : Plane) (θ : ℝ) (x : Plane) :
    θ + Real.pi / 2 < unwrappedAngle center θ x ∧
      unwrappedAngle center θ x < θ + 3 * Real.pi / 2 := by
  unfold unwrappedAngle
  have h1 := Real.neg_pi_div_two_lt_arctan (radialSlope center θ x)
  have h2 := Real.arctan_lt_pi_div_two (radialSlope center θ x)
  constructor <;> linarith

/-- `unwrappedAngle` preserves strict order of `radialSlope`. -/
theorem unwrappedAngle_lt_iff (center : Plane) (θ : ℝ) (x y : Plane) :
    unwrappedAngle center θ x < unwrappedAngle center θ y ↔
      radialSlope center θ x < radialSlope center θ y := by
  unfold unwrappedAngle
  constructor
  · intro h
    exact Real.arctan_strictMono.lt_iff_lt.mp (by linarith)
  · intro h
    linarith [Real.arctan_strictMono h]

/-- `unwrappedAngle` preserves non-strict order of `radialSlope`. -/
theorem unwrappedAngle_le_iff (center : Plane) (θ : ℝ) (x y : Plane) :
    unwrappedAngle center θ x ≤ unwrappedAngle center θ y ↔
      radialSlope center θ x ≤ radialSlope center θ y := by
  unfold unwrappedAngle
  constructor
  · intro h
    exact Real.arctan_strictMono.le_iff_le.mp (by linarith)
  · intro h
    linarith [Real.arctan_strictMono.monotone h]

/-- Derivative of `θ ↦ unwrappedAngle center θ x` vanishes whenever `h_θ(x) < h_θ(center)`. -/
private theorem hasDerivAt_unwrappedAngle (center x : Plane) {θ : ℝ}
    (hneg : heightFn (unitVec θ) x < heightFn (unitVec θ) center) :
    HasDerivAt (fun t => unwrappedAngle center t x) 0 θ := by
  let dx := x - center
  have hu_ne : heightFn (unitVec θ) dx ≠ 0 := by
    rw [heightFn_sub]; linarith
  have h_u : HasDerivAt (fun t => heightFn (unitVec t) dx) (heightFn (perpVec θ) dx) θ := by
    have hfun : (fun t => heightFn (unitVec t) dx) =
        fun t => dx 0 * Real.cos t + dx 1 * Real.sin t := by
      ext t; exact heightFn_unitVec t dx
    rw [hfun, heightFn_perpVec]
    have h1 := ((Real.hasDerivAt_cos θ).const_mul (dx 0)).add
      ((Real.hasDerivAt_sin θ).const_mul (dx 1))
    convert h1 using 1; ring
  have h_p : HasDerivAt (fun t => heightFn (perpVec t) dx) (-heightFn (unitVec θ) dx) θ := by
    have hfun : (fun t => heightFn (perpVec t) dx) =
        fun t => -dx 0 * Real.sin t + dx 1 * Real.cos t := by
      ext t; exact heightFn_perpVec t dx
    rw [hfun, heightFn_unitVec]
    have h1 := ((Real.hasDerivAt_sin θ).const_mul (-dx 0)).add
      ((Real.hasDerivAt_cos θ).const_mul (dx 1))
    convert h1 using 1; ring
  have h_q : HasDerivAt (fun t => radialSlope center t x)
      (-(1 + (radialSlope center θ x) ^ 2)) θ := by
    have hdiv := h_p.div h_u hu_ne
    have hval : (-heightFn (unitVec θ) dx * heightFn (unitVec θ) dx -
        heightFn (perpVec θ) dx * heightFn (perpVec θ) dx) /
        heightFn (unitVec θ) dx ^ 2 =
        -(1 + (radialSlope center θ x) ^ 2) := by
      simp only [radialSlope, dx]
      have hu' : heightFn (unitVec θ) (x - center) ≠ 0 := hu_ne
      field_simp [hu']
      ring
    rwa [hval] at hdiv
  have h_at := (Real.hasDerivAt_arctan (radialSlope center θ x)).comp θ h_q
  have h_at_val : 1 / (1 + radialSlope center θ x ^ 2) *
      -(1 + radialSlope center θ x ^ 2) = -1 := by
    have hpos : 0 < 1 + radialSlope center θ x ^ 2 := by positivity
    field_simp [ne_of_gt hpos]
  rw [h_at_val] at h_at
  have hlin : HasDerivAt (fun t => t + Real.pi) 1 θ := (hasDerivAt_id θ).add_const Real.pi
  have hsum : HasDerivAt (fun t => unwrappedAngle center t x) (1 + -1) θ := hlin.add h_at
  simpa using hsum

/-- `unwrappedAngle center θ x` is constant in `θ` on any closed interval `[θ₁, θ₂]` where
`h_θ(x) < h_θ(center)`. -/
theorem unwrappedAngle_const_on_Icc (center x : Plane) {θ₁ θ₂ : ℝ} (hle : θ₁ ≤ θ₂)
    (hneg : ∀ θ ∈ Set.Icc θ₁ θ₂, heightFn (unitVec θ) x < heightFn (unitVec θ) center) :
    unwrappedAngle center θ₁ x = unwrappedAngle center θ₂ x := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · have hcont : ContinuousOn (fun t => unwrappedAngle center t x) (Set.Icc θ₁ θ₂) :=
      fun t ht => (hasDerivAt_unwrappedAngle center x (hneg t ht)).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo θ₁ θ₂,
        HasDerivAt (fun s => unwrappedAngle center s x) 0 t :=
      fun t ht => hasDerivAt_unwrappedAngle center x (hneg t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
    obtain ⟨_, _, heq⟩ := exists_hasDerivAt_eq_slope (fun t => unwrappedAngle center t x)
      (fun _ => 0) hlt hcont hderiv
    have hne : θ₂ - θ₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    have hsub : unwrappedAngle center θ₂ x - unwrappedAngle center θ₁ x = 0 := by
      have := (div_eq_zero_iff.mp heq.symm).resolve_right hne
      exact this
    linarith

/-- **Lemma 7 (`starShaped_crossing_monotone`)**: At an interior tie
`h_{θ₀}(u) = h_{θ₀}(v) < h_{θ₀}(center)`, `radialSlope center θ₀ u < radialSlope center θ₀ v`
holds iff `0 < heightFn (perpVec θ₀) (u - v)`. -/
theorem radialSlope_lt_iff_height_swap {center : Plane} {θ₀ : ℝ} {u v : Plane}
    (heq : heightFn (unitVec θ₀) u = heightFn (unitVec θ₀) v)
    (hlt : heightFn (unitVec θ₀) u < heightFn (unitVec θ₀) center) :
    radialSlope center θ₀ u < radialSlope center θ₀ v ↔
      0 < heightFn (perpVec θ₀) (u - v) := by
  unfold radialSlope
  have hden_u : heightFn (unitVec θ₀) (u - center) < 0 := by rw [heightFn_sub]; linarith
  have hden_eq : heightFn (unitVec θ₀) (v - center) = heightFn (unitVec θ₀) (u - center) := by
    rw [heightFn_sub, heightFn_sub, heq]
  have hr : 0 < -heightFn (unitVec θ₀) (u - center) := by linarith
  rw [hden_eq]
  have hrew : ∀ a : ℝ, a / heightFn (unitVec θ₀) (u - center) =
      (-a) / (-heightFn (unitVec θ₀) (u - center)) := fun a => by rw [neg_div_neg_eq]
  rw [hrew, hrew, div_lt_div_iff_of_pos_right hr]
  have hsub : heightFn (perpVec θ₀) (u - v) =
      heightFn (perpVec θ₀) (u - center) - heightFn (perpVec θ₀) (v - center) := by
    rw [heightFn_sub, heightFn_sub, heightFn_sub]; ring
  rw [hsub]
  constructor <;> intro h <;> linarith

/-- Just before an interior tie with `radialSlope u < radialSlope v`, `h_θ(u) < h_θ(v)` on
`(θ₀ - π, θ₀)`. -/
theorem heightFn_lt_of_radialSlope_lt_neg {center : Plane} {θ₀ δ : ℝ} {u v : Plane}
    (heq : heightFn (unitVec θ₀) u = heightFn (unitVec θ₀) v)
    (hlt : heightFn (unitVec θ₀) u < heightFn (unitVec θ₀) center)
    (hσ : radialSlope center θ₀ u < radialSlope center θ₀ v)
    (hδ1 : -Real.pi < δ) (hδ2 : δ < 0) :
    heightFn (unitVec (θ₀ + δ)) u < heightFn (unitVec (θ₀ + δ)) v := by
  have hp : 0 < heightFn (perpVec θ₀) (u - v) :=
    (radialSlope_lt_iff_height_swap heq hlt).mp hσ
  have hsin : Real.sin δ < 0 := by
    have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -δ) (by linarith)
    rw [Real.sin_neg] at hpos; linarith
  have hdiff : heightFn (unitVec (θ₀ + δ)) (u - v) =
      Real.sin δ * heightFn (perpVec θ₀) (u - v) := by
    rw [heightFn_unitVec_add, heightFn_sub, heq, sub_self, mul_zero, zero_add]
  rw [heightFn_sub] at hdiff
  nlinarith

/-- Just after an interior tie with `radialSlope u < radialSlope v`, `h_θ(v) < h_θ(u)` on
`(θ₀, θ₀ + π)`. -/
theorem heightFn_gt_of_radialSlope_lt_pos {center : Plane} {θ₀ δ : ℝ} {u v : Plane}
    (heq : heightFn (unitVec θ₀) u = heightFn (unitVec θ₀) v)
    (hlt : heightFn (unitVec θ₀) u < heightFn (unitVec θ₀) center)
    (hσ : radialSlope center θ₀ u < radialSlope center θ₀ v)
    (hδ1 : 0 < δ) (hδ2 : δ < Real.pi) :
    heightFn (unitVec (θ₀ + δ)) v < heightFn (unitVec (θ₀ + δ)) u := by
  have hp : 0 < heightFn (perpVec θ₀) (u - v) :=
    (radialSlope_lt_iff_height_swap heq hlt).mp hσ
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ1 hδ2
  have hdiff : heightFn (unitVec (θ₀ + δ)) (u - v) =
      Real.sin δ * heightFn (perpVec θ₀) (u - v) := by
    rw [heightFn_unitVec_add, heightFn_sub, heq, sub_self, mul_zero, zero_add]
  rw [heightFn_sub] at hdiff
  nlinarith

/-! ## Segment Paths and Sublevel Connectivity (Lemma 1) -/

/-- Helper: straight-line segment in `geomSublevel K (heightFn ω) a` yields a `Joined` witness. -/
private theorem joined_geomSublevel_of_segment {K : Geometry.SimplicialComplex ℝ Plane}
    {ω x y : Plane} {a : ℝ} (hxa : heightFn ω x ≤ a) (hya : heightFn ω y ≤ a)
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • x + t • y ∈ K.space) :
    Joined (⟨x, mem_geomSublevel_iff.mpr ⟨hseg 0 le_rfl zero_le_one |> fun h => by simpa using h,
        hxa⟩⟩ : geomSublevel K (heightFn ω) a)
      ⟨y, mem_geomSublevel_iff.mpr ⟨hseg 1 zero_le_one le_rfl |> fun h => by simpa using h,
        hya⟩⟩ := by
  let γ : unitInterval → geomSublevel K (heightFn ω) a := fun t =>
    ⟨(1 - (t : ℝ)) • x + (t : ℝ) • y, mem_geomSublevel_iff.mpr ⟨hseg t.1 t.2.1 t.2.2, by
      rw [heightFn_add, heightFn_smul, heightFn_smul]
      nlinarith [t.2.1, t.2.2]⟩⟩
  have hcont : Continuous γ :=
    Continuous.subtype_mk
      (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)) _
  exact ⟨⟨⟨γ, hcont⟩, by ext; simp [γ], by ext; simp [γ]⟩⟩

/-- **Lemma 1 (geometric)**: For `h_θ(center) ≤ a`, `geomSublevel K (heightFn (unitVec θ)) a` is
path-connected (every point joins to `center` along a straight segment). -/
theorem starShaped_geomSublevel_joined_of_ge {K : Geometry.SimplicialComplex ℝ Plane}
    {center : Plane} (hcenter : center ∈ K.space) (hstar : StarConvex ℝ center K.space)
    (θ a : ℝ) (ha : heightFn (unitVec θ) center ≤ a)
    (x y : geomSublevel K (heightFn (unitVec θ)) a) : Joined x y := by
  let cPt : geomSublevel K (heightFn (unitVec θ)) a :=
    ⟨center, mem_geomSublevel_iff.mpr ⟨hcenter, ha⟩⟩
  have hjoin : ∀ z : geomSublevel K (heightFn (unitVec θ)) a, Joined cPt z := fun z => by
    have hz := mem_geomSublevel_iff.mp z.2
    have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • center + t • z.1 ∈ K.space :=
      fun t ht0 ht1 => hstar hz.1 (sub_nonneg.mpr ht1) ht0 (by ring)
    exact joined_geomSublevel_of_segment ha hz.2 hseg
  exact (hjoin x).symm.trans (hjoin y)

/-- **Lemma 1 (combinatorial)**: For `h_θ(center) ≤ a`, the sublevel 1-skeleton graph is
connected (and its `ConnectedComponent` type is a `Subsingleton`). -/
theorem starShaped_sublevelGraph_connected_of_ge {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} (hcenter : center ∈ K.space)
    (hstar : StarConvex ℝ center K.space) (θ a : ℝ) (ha : heightFn (unitVec θ) center ≤ a) :
    (sublevelGraph (oneSkeleton K)
      (fun v : K.vertices => heightFn (unitVec θ) v.1) a).Connected := by
  let G := sublevelGraph (oneSkeleton K) (fun v : K.vertices => heightFn (unitVec θ) v.1) a
  let e := geomSublevelPi0Equiv K hfin (unitVec θ) a
  have hsub : Subsingleton G.ConnectedComponent := ⟨fun c₁ c₂ => by
    apply e.injective
    induction h1 : e c₁ using ZerothHomotopy.rec with
    | mk x =>
      induction h2 : e c₂ using ZerothHomotopy.rec with
      | mk y =>
        exact ZerothHomotopy.sound
          (starShaped_geomSublevel_joined_of_ge hcenter hstar θ a ha x y).somePath⟩
  have hne : Nonempty {v : K.vertices // heightFn (unitVec θ) v.1 ≤ a} := by
    let cPt : geomSublevel K (heightFn (unitVec θ)) a :=
      ⟨center, mem_geomSublevel_iff.mpr ⟨hcenter, ha⟩⟩
    obtain ⟨c, _⟩ := e.surjective (ZerothHomotopy.mk cPt)
    induction c using SimpleGraph.ConnectedComponent.ind with | _ v => exact ⟨v⟩
  refine ⟨fun u v => ?_⟩
  exact SimpleGraph.ConnectedComponent.exact (hsub.elim _ _)

/-- Helper: finite-sum additivity of `heightFn`. -/
private theorem heightFn_sum {ι : Type*} (ω : Plane) (s : Finset ι) (f : ι → Plane) :
    heightFn ω (∑ i ∈ s, f i) = ∑ i ∈ s, heightFn ω (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [heightFn_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, heightFn_add, ih, Finset.sum_insert ha]

/-- Helper: every point `x ∈ convexHull ℝ s` with `heightFn ω x ≤ a` has some vertex `v ∈ s`
with `heightFn ω v ≤ a`. -/
private theorem exists_vertex_height_le_of_convexHull {s : Finset Plane} {ω x : Plane} {a : ℝ}
    (hx : x ∈ convexHull ℝ (s : Set Plane)) (hxa : heightFn ω x ≤ a) :
    ∃ v ∈ s, heightFn ω v ≤ a := by
  rw [Finset.convexHull_eq] at hx
  rcases hx with ⟨w, hw0, hw1, rfl⟩
  by_contra hgt
  push Not at hgt
  have hsum : a < heightFn ω (s.centerMass w id) := by
    rw [s.centerMass_eq_of_sum_1 id hw1]
    have hlin : heightFn ω (∑ v ∈ s, w v • id v) = ∑ v ∈ s, w v * heightFn ω v := by
      rw [heightFn_sum]
      refine Finset.sum_congr rfl fun v _ => heightFn_smul ω (w v) v
    rw [hlin]
    have hex : ∃ v ∈ s, 0 < w v := by
      by_contra hall; push Not at hall
      have h0 : ∑ v ∈ s, w v = 0 :=
        Finset.sum_eq_zero fun v hv => le_antisymm (hall v hv) (hw0 v hv)
      linarith
    have hlt : ∑ v ∈ s, w v * a < ∑ v ∈ s, w v * heightFn ω v := by
      refine Finset.sum_lt_sum (fun v hv => mul_le_mul_of_nonneg_left (le_of_lt (hgt v hv))
        (hw0 v hv)) ?_
      obtain ⟨v, hv, hwp⟩ := hex
      exact ⟨v, hv, mul_lt_mul_of_pos_left (hgt v hv) hwp⟩
    rw [← Finset.sum_mul, hw1, one_mul] at hlt; exact hlt
  linarith

/-- Helper: near any point `p ∈ K.space`, the closed union of faces not containing `p` stays at
positive distance from `p`, so any segment `[p, x] ⊆ K.space` initially enters a simplex
containing `p`. -/
private theorem exists_small_mem_face_containing {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {p x : Plane}
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • p + t • x ∈ K.space) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ s ∈ K.faces,
      p ∈ convexHull ℝ (s : Set Plane) ∧ (1 - t) • p + t • x ∈ convexHull ℝ (s : Set Plane) := by
  let bad : Set Plane := ⋃ (s ∈ K.faces) (_ : p ∉ convexHull ℝ (s : Set Plane)),
    convexHull ℝ (s : Set Plane)
  have hbad_closed : IsClosed bad :=
    hfin.isClosed_biUnion fun s _ => isClosed_iUnion_of_finite fun _ =>
      (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hp_nbad : p ∉ bad := by
    simp only [bad, Set.mem_iUnion, not_exists]
    intro s _ hnp hp_in; exact hnp hp_in
  have hopen : IsOpen badᶜ := hbad_closed.isOpen_compl
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hopen p hp_nbad
  let t : ℝ := min 1 (δ / (2 * (‖x - p‖ + 1)))
  have htpos : 0 < t := lt_min zero_lt_one (div_pos hδpos (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  let q := (1 - t) • p + t • x
  have hq_dist : dist q p < δ := by
    rw [dist_eq_norm]
    have hsub : q - p = t • (x - p) := by simp only [q]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt htpos)]
    have ht_le : t ≤ δ / (2 * (‖x - p‖ + 1)) := min_le_right _ _
    have hpos1 : (0 : ℝ) < ‖x - p‖ + 1 := by positivity
    calc t * ‖x - p‖ ≤ (δ / (2 * (‖x - p‖ + 1))) * ‖x - p‖ :=
          mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
      _ < (δ / (2 * (‖x - p‖ + 1))) * (2 * (‖x - p‖ + 1)) :=
          mul_lt_mul_of_pos_left (by linarith [norm_nonneg (x - p)])
            (div_pos hδpos (by positivity))
      _ = δ := by field_simp [ne_of_gt hpos1]
  have hq_nbad : q ∉ bad := hball hq_dist
  obtain ⟨s, hs, hqs⟩ := K.mem_space_iff.mp (hseg t (le_of_lt htpos) ht1)
  have hps : p ∈ convexHull ℝ (s : Set Plane) := by
    by_contra hnp
    exact hq_nbad (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs,
      Set.mem_iUnion.mpr ⟨hnp, hqs⟩⟩⟩)
  exact ⟨t, htpos, ht1, s, hs, hps, hqs⟩

/-- **Vertex-free gap invariance**: If `a ≤ b`, no vertex of `K` has `h_θ ∈ (a, b]`, and two
vertices `u₁, u₂` (`h_θ ≤ a`) are `Joined` in `geomSublevel K (h_θ) b`, then they lie in the same
connected component of `sublevelGraph (oneSkeleton K) (fun v => h_θ v.1) a`. -/
theorem sublevelGraph_connectedComponent_eq_of_joined_higher
    {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {θ a b : ℝ} (hab : a ≤ b)
    (hgap : ∀ v : K.vertices, heightFn (unitVec θ) v.1 ≤ b → heightFn (unitVec θ) v.1 ≤ a)
    {u₁ u₂ : {v : K.vertices // heightFn (unitVec θ) v.1 ≤ a}}
    (hjoin : Joined (⟨u₁.1.1, mem_geomSublevel_iff.mpr
        ⟨K.vertices_subset_space u₁.1.2, u₁.2.trans hab⟩⟩ :
          geomSublevel K (heightFn (unitVec θ)) b)
      ⟨u₂.1.1, mem_geomSublevel_iff.mpr
        ⟨K.vertices_subset_space u₂.1.2, u₂.2.trans hab⟩⟩) :
    (sublevelGraph (oneSkeleton K)
      (fun v : K.vertices => heightFn (unitVec θ) v.1) a).connectedComponentMk u₁ =
    (sublevelGraph (oneSkeleton K)
      (fun v : K.vertices => heightFn (unitVec θ) v.1) a).connectedComponentMk u₂ := by
  let h : K.vertices → ℝ := fun v => heightFn (unitVec θ) v.1
  let u₁' : {v : K.vertices // h v ≤ b} := ⟨u₁.1, u₁.2.trans hab⟩
  let u₂' : {v : K.vertices // h v ≤ b} := ⟨u₂.1, u₂.2.trans hab⟩
  have heq_b : (sublevelGraph (oneSkeleton K) h b).connectedComponentMk u₁' =
      (sublevelGraph (oneSkeleton K) h b).connectedComponentMk u₂' := by
    apply (geomSublevelPi0Equiv K hfin (unitVec θ) b).injective
    rw [geomSublevelPi0Equiv_mk, geomSublevelPi0Equiv_mk]
    exact ZerothHomotopy.sound hjoin.somePath
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact heq_b
  let iso : sublevelGraph (oneSkeleton K) h b ≃g sublevelGraph (oneSkeleton K) h a :=
    { toFun := fun v => ⟨v.1, hgap v.1 v.2⟩
      invFun := fun v => ⟨v.1, v.2.trans hab⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by intro x y; simp [sublevelGraph_adj_iff] }
  have hw := w.map iso.toHom
  exact SimpleGraph.ConnectedComponent.sound ⟨hw⟩

/-- **Center-nonvertex sublevel connectivity**: When `center ∉ K.vertices` and no vertex attains
height `h_θ(center)`, the sublevel graph strictly below `h_θ(center)` has at most one connected
component. Consequently, when `center ∉ K.vertices`, there are zero Type II pairs. -/
theorem starShaped_sublevelGraph_subsingleton_of_not_mem_vertices
    {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} (hstar : StarConvex ℝ center K.space)
    {θ a : ℝ} (ha : a < heightFn (unitVec θ) center)
    (hno_eq : ∀ v : K.vertices, heightFn (unitVec θ) v.1 ≠ heightFn (unitVec θ) center)
    (hgap : ∀ v : K.vertices, heightFn (unitVec θ) v.1 < heightFn (unitVec θ) center →
      heightFn (unitVec θ) v.1 ≤ a) :
    Subsingleton (sublevelGraph (oneSkeleton K)
      (fun v : K.vertices => heightFn (unitVec θ) v.1) a).ConnectedComponent := by
  refine ⟨fun c₁ c₂ => ?_⟩
  induction c₁ using SimpleGraph.ConnectedComponent.ind with
  | _ u₁ =>
    induction c₂ using SimpleGraph.ConnectedComponent.ind with
    | _ u₂ =>
      have hseg₁ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • center + t • u₁.1.1 ∈ K.space :=
        fun t ht0 ht1 => hstar (K.vertices_subset_space u₁.1.2) (sub_nonneg.mpr ht1) ht0 (by ring)
      have hseg₂ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • center + t • u₂.1.1 ∈ K.space :=
        fun t ht0 ht1 => hstar (K.vertices_subset_space u₂.1.2) (sub_nonneg.mpr ht1) ht0 (by ring)
      obtain ⟨t₁, ht₁pos, ht₁1, s₁, hs₁, hc_s₁, hp_s₁⟩ :=
        exists_small_mem_face_containing hfin hseg₁
      obtain ⟨t₂, ht₂pos, ht₂1, s₂, hs₂, hc_s₂, hq_s₂⟩ :=
        exists_small_mem_face_containing hfin hseg₂
      let p := (1 - t₁) • center + t₁ • u₁.1.1
      let q := (1 - t₂) • center + t₂ • u₂.1.1
      have hp_lt : heightFn (unitVec θ) p < heightFn (unitVec θ) center := by
        simp only [p, heightFn_add, heightFn_smul]
        nlinarith [u₁.2]
      have hq_lt : heightFn (unitVec θ) q < heightFn (unitVec θ) center := by
        simp only [q, heightFn_add, heightFn_smul]
        nlinarith [u₂.2]
      have hc_inter : center ∈ convexHull ℝ ((s₁ ∩ s₂ : Finset Plane) : Set Plane) := by
        rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hs₁ hs₂]
        exact ⟨hc_s₁, hc_s₂⟩
      obtain ⟨v₀, hv₀_inter, hv₀_le⟩ :=
        exists_vertex_height_le_of_convexHull hc_inter le_rfl
      have hv₀_s₁ : v₀ ∈ s₁ := (Finset.mem_inter.mp hv₀_inter).1
      have hv₀_s₂ : v₀ ∈ s₂ := (Finset.mem_inter.mp hv₀_inter).2
      have hv₀_vert : v₀ ∈ K.vertices := K.mem_vertices.mpr (K.down_closed hs₁
        (Finset.singleton_subset_iff.mpr hv₀_s₁) (Finset.singleton_nonempty v₀))
      have hv₀_lt : heightFn (unitVec θ) v₀ < heightFn (unitVec θ) center :=
        lt_of_le_of_ne hv₀_le (hno_eq ⟨v₀, hv₀_vert⟩)
      let b := max a (max (heightFn (unitVec θ) p) (heightFn (unitVec θ) q))
      have hab : a ≤ b := le_max_left _ _
      have hb_lt : b < heightFn (unitVec θ) center := max_lt ha (max_lt hp_lt hq_lt)
      have hv₀_b : heightFn (unitVec θ) v₀ ≤ b := (hgap ⟨v₀, hv₀_vert⟩ hv₀_lt).trans hab
      have hp_b : heightFn (unitVec θ) p ≤ b := (le_max_left _ _).trans (le_max_right _ _)
      have hq_b : heightFn (unitVec θ) q ≤ b := (le_max_right _ _).trans (le_max_right _ _)
      have hseg_u₁p : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • u₁.1.1 + t • p ∈ K.space := by
        intro t ht0 ht1
        have heq : (1 - t) • u₁.1.1 + t • p =
            (t * (1 - t₁)) • center + (1 - t + t * t₁) • u₁.1.1 := by
          simp only [p]; module
        rw [heq]
        exact hstar (K.vertices_subset_space u₁.1.2)
          (mul_nonneg ht0 (sub_nonneg.mpr ht₁1)) (by nlinarith) (by ring)
      have hseg_pv₀ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • p + t • v₀ ∈ K.space := fun t ht0 ht1 =>
        K.convexHull_subset_space hs₁ ((convex_convexHull ℝ (s₁ : Set Plane))
          hp_s₁ (subset_convexHull ℝ _ hv₀_s₁) (sub_nonneg.mpr ht1) ht0 (by ring))
      have hseg_v₀q : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • v₀ + t • q ∈ K.space := fun t ht0 ht1 =>
        K.convexHull_subset_space hs₂ ((convex_convexHull ℝ (s₂ : Set Plane))
          (subset_convexHull ℝ _ hv₀_s₂) hq_s₂ (sub_nonneg.mpr ht1) ht0 (by ring))
      have hseg_qu₂ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • q + t • u₂.1.1 ∈ K.space := by
        intro t ht0 ht1
        have heq : (1 - t) • q + t • u₂.1.1 =
            ((1 - t) * (1 - t₂)) • center + ((1 - t) * t₂ + t) • u₂.1.1 := by
          simp only [q]; module
        rw [heq]
        exact hstar (K.vertices_subset_space u₂.1.2)
          (mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr ht₂1)) (by nlinarith) (by ring)
      have hj1 := joined_geomSublevel_of_segment (u₁.2.trans hab) hp_b hseg_u₁p
      have hj2 := joined_geomSublevel_of_segment hp_b hv₀_b hseg_pv₀
      have hj3 := joined_geomSublevel_of_segment hv₀_b hq_b hseg_v₀q
      have hj4 := joined_geomSublevel_of_segment hq_b (u₂.2.trans hab) hseg_qu₂
      exact sublevelGraph_connectedComponent_eq_of_joined_higher hfin hab
        (fun v hv => hgap v (lt_of_le_of_lt hv hb_lt))
        (((hj1.trans hj2).trans hj3).trans hj4)

/-- **No local minima above `h_θ(center)`**: Every vertex `w` with `h_θ(center) < h_θ(w)` has a
neighbor `v` in `oneSkeleton K` with `h_θ(v) < h_θ(w)`. -/
theorem starShaped_exists_lower_neighbor {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} (hstar : StarConvex ℝ center K.space)
    {θ : ℝ} {w : K.vertices} (hgt : heightFn (unitVec θ) center < heightFn (unitVec θ) w.1) :
    ∃ v : K.vertices, (oneSkeleton K).Adj v w ∧
      heightFn (unitVec θ) v.1 < heightFn (unitVec θ) w.1 := by
  have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • w.1 + t • center ∈ K.space := fun t ht0 ht1 => by
    rw [add_comm]
    exact hstar (K.vertices_subset_space w.2) ht0 (sub_nonneg.mpr ht1) (by ring)
  obtain ⟨t, htpos, _, s, hs, hws, hqs⟩ := exists_small_mem_face_containing hfin hseg
  have hw_mem_s : w.1 ∈ s := by
    have hinter : w.1 ∈ convexHull ℝ ((s ∩ {w.1} : Finset Plane) : Set Plane) := by
      rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hs (K.mem_vertices.mp w.2)]
      exact ⟨hws, subset_convexHull ℝ _ (by simp)⟩
    by_contra hnw
    have hempty : s ∩ {w.1} = ∅ := by
      ext z; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨hzs, rfl⟩; exact hnw hzs
    rw [hempty, Finset.coe_empty, convexHull_empty] at hinter
    exact hinter
  let q := (1 - t) • w.1 + t • center
  have hq_lt : heightFn (unitVec θ) q < heightFn (unitVec θ) w.1 := by
    simp only [q, heightFn_add, heightFn_smul]; nlinarith
  obtain ⟨v, hvs, hvq⟩ := exists_vertex_height_le_of_convexHull hqs le_rfl
  have hv_lt : heightFn (unitVec θ) v < heightFn (unitVec θ) w.1 := lt_of_le_of_lt hvq hq_lt
  have hne : v ≠ w.1 := fun h => by rw [h] at hv_lt; exact lt_irrefl _ hv_lt
  have hv_vert : v ∈ K.vertices := K.mem_vertices.mpr (K.down_closed hs
    (Finset.singleton_subset_iff.mpr hvs) (Finset.singleton_nonempty v))
  refine ⟨⟨v, hv_vert⟩, (oneSkeleton_adj_iff K _ _).mpr ⟨fun h => hne (congrArg Subtype.val h),
    K.down_closed hs ?_ (by simp)⟩, hv_lt⟩
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

/-! ## Radial-Slope Geometry (Lemmas 2–6b) -/

/-- **Lemma 2 (`starShaped_same_slope_joined`)**: Two points in `geomSublevel K (h_θ) a`
(`a < h_θ(center)`) with the same `radialSlope` lie on the same open ray from `center`, so the
straight segment between them stays in `geomSublevel K (h_θ) a`. -/
theorem starShaped_same_slope_joined {K : Geometry.SimplicialComplex ℝ Plane}
    {center : Plane} (hstar : StarConvex ℝ center K.space)
    {θ a : ℝ} (ha : a < heightFn (unitVec θ) center)
    {x y : geomSublevel K (heightFn (unitVec θ)) a}
    (hslope : radialSlope center θ x.1 = radialSlope center θ y.1) : Joined x y := by
  have haux : ∀ u v : geomSublevel K (heightFn (unitVec θ)) a,
      radialSlope center θ u.1 = radialSlope center θ v.1 →
      heightFn (unitVec θ) v.1 ≤ heightFn (unitVec θ) u.1 → Joined u v := by
    intro u v hsl huv
    have hu_mem := mem_geomSublevel_iff.mp u.2
    have hv_mem := mem_geomSublevel_iff.mp v.2
    let ru := heightFn (unitVec θ) center - heightFn (unitVec θ) u.1
    let rv := heightFn (unitVec θ) center - heightFn (unitVec θ) v.1
    have hru : 0 < ru := by linarith [hu_mem.2]
    have hrv : 0 < rv := by linarith [hv_mem.2]
    have hle : ru ≤ rv := by linarith
    let lam := ru / rv
    have hlam0 : 0 ≤ lam := le_of_lt (div_pos hru hrv)
    have hlam1 : lam ≤ 1 := (div_le_one hrv).mpr hle
    have h_u_eq : u.1 - center = lam • (v.1 - center) := by
      have hu_u : heightFn (unitVec θ) (u.1 - center) = -ru := by rw [heightFn_sub]; ring
      have hv_u : heightFn (unitVec θ) (v.1 - center) = -rv := by rw [heightFn_sub]; ring
      have hp_eq : heightFn (perpVec θ) (u.1 - center) =
          lam * heightFn (perpVec θ) (v.1 - center) := by
        unfold radialSlope at hsl
        rw [hu_u, hv_u] at hsl
        have h1 : heightFn (perpVec θ) (u.1 - center) / (-ru) =
            heightFn (perpVec θ) (v.1 - center) / (-rv) := hsl
        have hru' : ru ≠ 0 := ne_of_gt hru
        have hrv' : rv ≠ 0 := ne_of_gt hrv
        have hcross : heightFn (perpVec θ) (u.1 - center) * rv =
            heightFn (perpVec θ) (v.1 - center) * ru := by
          field_simp [hru', hrv'] at h1; linarith
        simp only [lam]
        field_simp [hrv']; linarith
      have hu_eq : heightFn (unitVec θ) (u.1 - center) =
          lam * heightFn (unitVec θ) (v.1 - center) := by
        rw [hu_u, hv_u]; simp only [lam]; field_simp [ne_of_gt hrv]
      conv_lhs => rw [plane_decomp_unitVec_perpVec θ (u.1 - center)]
      conv_rhs => rw [plane_decomp_unitVec_perpVec θ (v.1 - center)]
      rw [hu_eq, hp_eq, smul_add, smul_smul, smul_smul]
    have hu_comb : u.1 = (1 - lam) • center + lam • v.1 := by
      have h1 := congrArg (· + center) h_u_eq
      rw [sub_add_cancel] at h1
      rw [h1]; module
    have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • u.1 + t • v.1 ∈ K.space := by
      intro t ht0 ht1
      have heq : (1 - t) • u.1 + t • v.1 =
          ((1 - t) * (1 - lam)) • center + ((1 - t) * lam + t) • v.1 := by
        rw [hu_comb]; module
      rw [heq]
      exact hstar hv_mem.1 (mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hlam1))
        (by nlinarith) (by ring)
    exact joined_geomSublevel_of_segment hu_mem.2 hv_mem.2 hseg
  rcases le_total (heightFn (unitVec θ) y.1) (heightFn (unitVec θ) x.1) with hxy | hyx
  · exact haux x y hslope hxy
  · exact (haux y x hslope.symm hyx).symm

/-- Continuity of `radialSlope center θ` along any path inside `geomSublevel K (h_θ) a`
(`a < h_θ(center)`). -/
private theorem continuous_radialSlope_comp_path {K : Geometry.SimplicialComplex ℝ Plane}
    {center : Plane} {θ a : ℝ} (ha : a < heightFn (unitVec θ) center)
    {x y : geomSublevel K (heightFn (unitVec θ)) a} (γ : Path x y) :
    Continuous (fun t : unitInterval => radialSlope center θ (γ t).1) := by
  have h1 : Continuous (fun t : unitInterval => (γ t).1 - center) :=
    (continuous_subtype_val.comp γ.continuous).sub continuous_const
  have hnum : Continuous (fun t : unitInterval => heightFn (perpVec θ) ((γ t).1 - center)) :=
    (continuous_heightFn (perpVec θ)).comp h1
  have hden : Continuous (fun t : unitInterval => heightFn (unitVec θ) ((γ t).1 - center)) :=
    (continuous_heightFn (unitVec θ)).comp h1
  exact hnum.div hden fun t => by
    rw [heightFn_sub]; linarith [(mem_geomSublevel_iff.mp (γ t).2).2]

/-- Strict linear order on connected components of `sublevelGraph` below `h_θ(center)` induced
by `radialSlope`. -/
def CompSlopeLt (K : Geometry.SimplicialComplex ℝ Plane) (center : Plane) (θ a : ℝ)
    (c₁ c₂ : (sublevelGraph (oneSkeleton K)
      (fun v : K.vertices => heightFn (unitVec θ) v.1) a).ConnectedComponent) : Prop :=
  ∀ u₁ u₂ : {v : K.vertices // heightFn (unitVec θ) v.1 ≤ a},
    (sublevelGraph (oneSkeleton K)
      (fun v : K.vertices => heightFn (unitVec θ) v.1) a).connectedComponentMk u₁ = c₁ →
    (sublevelGraph (oneSkeleton K)
      (fun v : K.vertices => heightFn (unitVec θ) v.1) a).connectedComponentMk u₂ = c₂ →
    radialSlope center θ u₁.1.1 < radialSlope center θ u₂.1.1

theorem compSlopeLt_iff {K : Geometry.SimplicialComplex ℝ Plane} {center : Plane} {θ a : ℝ}
    {c₁ c₂ : (sublevelGraph (oneSkeleton K)
      (fun v : K.vertices => heightFn (unitVec θ) v.1) a).ConnectedComponent} :
    CompSlopeLt K center θ a c₁ c₂ ↔
      ∀ u₁ u₂ : {v : K.vertices // heightFn (unitVec θ) v.1 ≤ a},
        (sublevelGraph (oneSkeleton K)
          (fun v : K.vertices => heightFn (unitVec θ) v.1) a).connectedComponentMk u₁ = c₁ →
        (sublevelGraph (oneSkeleton K)
          (fun v : K.vertices => heightFn (unitVec θ) v.1) a).connectedComponentMk u₂ = c₂ →
        radialSlope center θ u₁.1.1 < radialSlope center θ u₂.1.1 := by exact Iff.rfl

/-- `CompSlopeLt` is irreflexive. -/
theorem compSlopeLt_irrefl {K : Geometry.SimplicialComplex ℝ Plane} {center : Plane} {θ a : ℝ}
    (c : (sublevelGraph (oneSkeleton K)
      (fun v : K.vertices => heightFn (unitVec θ) v.1) a).ConnectedComponent) :
    ¬CompSlopeLt K center θ a c c := by
  intro h
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ u => exact lt_irrefl _ (h u u rfl rfl)

/-- `CompSlopeLt` is transitive. -/
theorem compSlopeLt_trans {K : Geometry.SimplicialComplex ℝ Plane} {center : Plane} {θ a : ℝ}
    {c₁ c₂ c₃ : (sublevelGraph (oneSkeleton K)
      (fun v : K.vertices => heightFn (unitVec θ) v.1) a).ConnectedComponent}
    (h12 : CompSlopeLt K center θ a c₁ c₂) (h23 : CompSlopeLt K center θ a c₂ c₃) :
    CompSlopeLt K center θ a c₁ c₃ := by
  intro u₁ u₃ hu₁ hu₃
  induction c₂ using SimpleGraph.ConnectedComponent.ind with
  | _ u₂ => exact (h12 u₁ u₂ hu₁ rfl).trans (h23 u₂ u₃ rfl hu₃)

/-- **Lemma 3 (`starShaped_comp_linear_order`)**: For `a < h_θ(center)`, distinct connected
components of `sublevelGraph` are strictly separated in `radialSlope`. -/
theorem compSlopeLt_trichotomous {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} (hstar : StarConvex ℝ center K.space)
    {θ a : ℝ} (ha : a < heightFn (unitVec θ) center)
    (c₁ c₂ : (sublevelGraph (oneSkeleton K)
      (fun v : K.vertices => heightFn (unitVec θ) v.1) a).ConnectedComponent) :
    CompSlopeLt K center θ a c₁ c₂ ∨ c₁ = c₂ ∨ CompSlopeLt K center θ a c₂ c₁ := by
  by_cases heq : c₁ = c₂
  · exact Or.inr (Or.inl heq)
  let G := sublevelGraph (oneSkeleton K) (fun v : K.vertices => heightFn (unitVec θ) v.1) a
  let e := geomSublevelPi0Equiv K hfin (unitVec θ) a
  have hnot_join : ∀ (u₁ u₂ : {v : K.vertices // heightFn (unitVec θ) v.1 ≤ a}),
      G.connectedComponentMk u₁ = c₁ → G.connectedComponentMk u₂ = c₂ →
      ¬Joined (⟨u₁.1.1, mem_geomSublevel_iff.mpr ⟨K.vertices_subset_space u₁.1.2, u₁.2⟩⟩ :
          geomSublevel K (heightFn (unitVec θ)) a)
        ⟨u₂.1.1, mem_geomSublevel_iff.mpr ⟨K.vertices_subset_space u₂.1.2, u₂.2⟩⟩ := by
    intro u₁ u₂ hu₁ hu₂ hj
    apply heq
    rw [← hu₁, ← hu₂]
    apply e.injective
    rw [geomSublevelPi0Equiv_mk, geomSublevelPi0Equiv_mk]
    exact ZerothHomotopy.sound hj.somePath
  have hsep : ∀ (u₁ u₂ : {v : K.vertices // heightFn (unitVec θ) v.1 ≤ a}),
      G.connectedComponentMk u₁ = c₁ → G.connectedComponentMk u₂ = c₂ →
      radialSlope center θ u₁.1.1 < radialSlope center θ u₂.1.1 →
      CompSlopeLt K center θ a c₁ c₂ := by
    intro u₁₀ u₂₀ hu₁₀ hu₂₀ hlt₀ u₁ u₂ hu₁ hu₂
    let p₁₀ : geomSublevel K (heightFn (unitVec θ)) a :=
      ⟨u₁₀.1.1, mem_geomSublevel_iff.mpr ⟨K.vertices_subset_space u₁₀.1.2, u₁₀.2⟩⟩
    let p₂₀ : geomSublevel K (heightFn (unitVec θ)) a :=
      ⟨u₂₀.1.1, mem_geomSublevel_iff.mpr ⟨K.vertices_subset_space u₂₀.1.2, u₂₀.2⟩⟩
    let p₁ : geomSublevel K (heightFn (unitVec θ)) a :=
      ⟨u₁.1.1, mem_geomSublevel_iff.mpr ⟨K.vertices_subset_space u₁.1.2, u₁.2⟩⟩
    let p₂ : geomSublevel K (heightFn (unitVec θ)) a :=
      ⟨u₂.1.1, mem_geomSublevel_iff.mpr ⟨K.vertices_subset_space u₂.1.2, u₂.2⟩⟩
    have hj₁ : Joined p₁₀ p₁ := by
      have : e (G.connectedComponentMk u₁₀) = e (G.connectedComponentMk u₁) := by rw [hu₁₀, hu₁]
      rw [geomSublevelPi0Equiv_mk, geomSublevelPi0Equiv_mk] at this
      exact Quotient.exact this
    have hj₂ : Joined p₂₀ p₂ := by
      have : e (G.connectedComponentMk u₂₀) = e (G.connectedComponentMk u₂) := by rw [hu₂₀, hu₂]
      rw [geomSublevelPi0Equiv_mk, geomSublevelPi0Equiv_mk] at this
      exact Quotient.exact this
    have h1_lt : radialSlope center θ u₁.1.1 < radialSlope center θ u₂₀.1.1 := by
      by_contra hge; push Not at hge
      let γ := hj₁.somePath
      let f : ℝ → ℝ := fun t => radialSlope center θ (γ (Set.projIcc 0 1 zero_le_one t)).1
      have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
        ((continuous_radialSlope_comp_path ha γ).comp continuous_projIcc).continuousOn
      have hf0 : f 0 = radialSlope center θ u₁₀.1.1 := by
        simp [f, γ, p₁₀, Set.projIcc_left]
      have hf1 : f 1 = radialSlope center θ u₁.1.1 := by
        simp [f, γ, p₁, Set.projIcc_right]
      have hmem : radialSlope center θ u₂₀.1.1 ∈ Set.Icc (f 0) (f 1) := by
        rw [hf0, hf1]; exact ⟨le_of_lt hlt₀, hge⟩
      obtain ⟨t, _, hft⟩ := intermediate_value_Icc zero_le_one hf_cont hmem
      let tI : unitInterval := Set.projIcc 0 1 zero_le_one t
      have hj_mid : Joined p₁₀ (γ tI) := by
        let η : Path p₁₀ (γ tI) :=
          ⟨⟨fun s => γ ⟨s.1 * tI.1, mul_nonneg s.2.1 tI.2.1,
            by nlinarith [s.2.1, s.2.2, tI.2.1, tI.2.2]⟩,
            γ.continuous.comp (Continuous.subtype_mk
              (continuous_subtype_val.mul continuous_const) _)⟩,
            by simp, by simp⟩
        exact ⟨η⟩
      have hj_ray : Joined (γ tI) p₂₀ := starShaped_same_slope_joined hstar ha hft
      exact hnot_join u₁₀ u₂₀ hu₁₀ hu₂₀ (hj_mid.trans hj_ray)
    by_contra hge; push Not at hge
    let γ := hj₂.somePath
    let f : ℝ → ℝ := fun t => radialSlope center θ (γ (Set.projIcc 0 1 zero_le_one t)).1
    have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
      ((continuous_radialSlope_comp_path ha γ).comp continuous_projIcc).continuousOn
    have hf0 : f 0 = radialSlope center θ u₂₀.1.1 := by simp [f, γ, p₂₀, Set.projIcc_left]
    have hf1 : f 1 = radialSlope center θ u₂.1.1 := by simp [f, γ, p₂, Set.projIcc_right]
    have hmem : radialSlope center θ u₁.1.1 ∈ Set.Icc (f 1) (f 0) := by
      rw [hf0, hf1]; exact ⟨hge, le_of_lt h1_lt⟩
    obtain ⟨t, _, hft⟩ := intermediate_value_Icc' zero_le_one hf_cont hmem
    let tI : unitInterval := Set.projIcc 0 1 zero_le_one t
    have hj_mid : Joined p₂₀ (γ tI) := by
      let η : Path p₂₀ (γ tI) :=
        ⟨⟨fun s => γ ⟨s.1 * tI.1, mul_nonneg s.2.1 tI.2.1,
          by nlinarith [s.2.1, s.2.2, tI.2.1, tI.2.2]⟩,
          γ.continuous.comp (Continuous.subtype_mk
            (continuous_subtype_val.mul continuous_const) _)⟩,
          by simp, by simp⟩
      exact ⟨η⟩
    have hj_ray : Joined p₁ (γ tI) := starShaped_same_slope_joined hstar ha hft.symm
    exact hnot_join u₁ u₂₀ hu₁ hu₂₀ (hj_ray.trans hj_mid.symm)
  induction c₁ using SimpleGraph.ConnectedComponent.ind with
  | _ u₁ =>
    induction c₂ using SimpleGraph.ConnectedComponent.ind with
    | _ u₂ =>
      rcases lt_trichotomy (radialSlope center θ u₁.1.1) (radialSlope center θ u₂.1.1) with
        hlt | heq_s | hgt
      · exact Or.inl (hsep u₁ u₂ rfl rfl hlt)
      · exact absurd (starShaped_same_slope_joined hstar ha heq_s) (hnot_join u₁ u₂ rfl rfl)
      · right; right
        have hnot_join' : ∀ (v₁ v₂ : {v : K.vertices // heightFn (unitVec θ) v.1 ≤ a}),
            G.connectedComponentMk v₁ = G.connectedComponentMk u₂ →
            G.connectedComponentMk v₂ = G.connectedComponentMk u₁ →
            ¬Joined (⟨v₁.1.1, mem_geomSublevel_iff.mpr ⟨K.vertices_subset_space v₁.1.2, v₁.2⟩⟩ :
                geomSublevel K (heightFn (unitVec θ)) a)
              ⟨v₂.1.1, mem_geomSublevel_iff.mpr ⟨K.vertices_subset_space v₂.1.2, v₂.2⟩⟩ :=
          fun v₁ v₂ hv₁ hv₂ hj => hnot_join v₂ v₁ hv₂ hv₁ hj.symm
        intro v₁ v₂ hv₁ hv₂
        by_contra hle; push Not at hle
        -- By swapping the argument symmetrically:
        have hlt_opp : radialSlope center θ v₂.1.1 < radialSlope center θ v₁.1.1 := by
          rcases eq_or_lt_of_le hle with hEq | hLt
          · exact absurd (starShaped_same_slope_joined hstar ha hEq.symm)
              (hnot_join' v₁ v₂ hv₁ hv₂)
          · exact hLt
        have hcontra := hsep v₂ v₁ hv₂ hv₁ hlt_opp u₁ u₂ rfl rfl
        linarith

/-- Witness characterization of `CompSlopeLt` for distinct components. -/
theorem compSlopeLt_iff_exists {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} (hstar : StarConvex ℝ center K.space)
    {θ a : ℝ} (ha : a < heightFn (unitVec θ) center)
    {c₁ c₂ : (sublevelGraph (oneSkeleton K)
      (fun v : K.vertices => heightFn (unitVec θ) v.1) a).ConnectedComponent}
    (hne : c₁ ≠ c₂) :
    CompSlopeLt K center θ a c₁ c₂ ↔
      ∃ u₁ u₂ : {v : K.vertices // heightFn (unitVec θ) v.1 ≤ a},
        (sublevelGraph (oneSkeleton K)
          (fun v : K.vertices => heightFn (unitVec θ) v.1) a).connectedComponentMk u₁ = c₁ ∧
        (sublevelGraph (oneSkeleton K)
          (fun v : K.vertices => heightFn (unitVec θ) v.1) a).connectedComponentMk u₂ = c₂ ∧
        radialSlope center θ u₁.1.1 < radialSlope center θ u₂.1.1 := by
  constructor
  · intro h
    induction c₁ using SimpleGraph.ConnectedComponent.ind with
    | _ u₁ =>
      induction c₂ using SimpleGraph.ConnectedComponent.ind with
      | _ u₂ => exact ⟨u₁, u₂, rfl, rfl, h u₁ u₂ rfl rfl⟩
  · rintro ⟨u₁, u₂, hu₁, hu₂, hlt⟩
    rcases compSlopeLt_trichotomous hfin hstar ha c₁ c₂ with h12 | rfl | h21
    · exact h12
    · exact absurd rfl hne
    · linarith [h21 u₂ u₁ hu₂ hu₁]

/-- Continuity of `t ↦ radialSlope center θ ((1 - t) • x + t • w)` on `[0, 1]` when both endpoints
lie strictly below `h_θ(center)`. -/
private theorem continuousOn_radialSlope_segment {center x w : Plane} {θ : ℝ}
    (hx : heightFn (unitVec θ) x < heightFn (unitVec θ) center)
    (hw : heightFn (unitVec θ) w < heightFn (unitVec θ) center) :
    ContinuousOn (fun t : ℝ => radialSlope center θ ((1 - t) • x + t • w)) (Set.Icc 0 1) := by
  have h1 : Continuous (fun t : ℝ => (1 - t) • x + t • w - center) :=
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).sub continuous_const
  refine ((continuous_heightFn (perpVec θ)).comp h1).continuousOn.div
    ((continuous_heightFn (unitVec θ)).comp h1).continuousOn fun t ht => ?_
  rw [heightFn_sub, heightFn_add, heightFn_smul, heightFn_smul]
  have hlt : (1 - t) * heightFn (unitVec θ) x + t * heightFn (unitVec θ) w <
      heightFn (unitVec θ) center := by
    by_cases ht0 : t = 0
    · subst ht0; linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      nlinarith [ht.2]
  linarith

/-- Helper: if `(oneSkeleton K).Adj x w`, then `[x, w] ⊆ K.space`. -/
private theorem segment_subset_space_of_adj {K : Geometry.SimplicialComplex ℝ Plane}
    {x w : K.vertices} (hadj : (oneSkeleton K).Adj x w) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • x.1 + t • w.1 ∈ K.space := by
  intro t ht0 ht1
  have hface : ({x.1, w.1} : Finset Plane) ∈ K.faces := ((oneSkeleton_adj_iff K x w).mp hadj).2
  exact K.convexHull_subset_space hface ((convex_convexHull ℝ _)
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    (sub_nonneg.mpr ht1) ht0 (by ring))

/-- **Lemma 4 (`starShaped_adj_no_jump`)**: An edge `[u₁, w]` (`h_θ(u₁) ≤ a < h_θ(w) < h_θ(center)`,
no vertices in `(a, h_θ(w))`) cannot jump strictly over the `radialSlope` of a vertex `u₂` in a
different connected component of `sublevelGraph` at `a`. -/
theorem starShaped_adj_no_jump {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} (hstar : StarConvex ℝ center K.space)
    {θ a : ℝ} {w : K.vertices}
    (haw : a < heightFn (unitVec θ) w.1)
    (hwc : heightFn (unitVec θ) w.1 < heightFn (unitVec θ) center)
    (hgap : ∀ v : K.vertices, heightFn (unitVec θ) v.1 < heightFn (unitVec θ) w.1 →
      heightFn (unitVec θ) v.1 ≤ a)
    {u₁ u₂ : {v : K.vertices // heightFn (unitVec θ) v.1 ≤ a}}
    (hne : (sublevelGraph (oneSkeleton K)
        (fun v : K.vertices => heightFn (unitVec θ) v.1) a).connectedComponentMk u₁ ≠
      (sublevelGraph (oneSkeleton K)
        (fun v : K.vertices => heightFn (unitVec θ) v.1) a).connectedComponentMk u₂)
    (hadj : (oneSkeleton K).Adj u₁.1 w) :
    ¬(radialSlope center θ u₁.1.1 < radialSlope center θ u₂.1.1 ∧
      radialSlope center θ u₂.1.1 < radialSlope center θ w.1) ∧
    ¬(radialSlope center θ w.1 < radialSlope center θ u₂.1.1 ∧
      radialSlope center θ u₂.1.1 < radialSlope center θ u₁.1.1) := by
  have haux : ∀ (t : ℝ), 0 ≤ t → t < 1 →
      radialSlope center θ ((1 - t) • u₁.1.1 + t • w.1) = radialSlope center θ u₂.1.1 → False := by
    intro t ht0 ht1 hteq
    let p := (1 - t) • u₁.1.1 + t • w.1
    have hp_lt : heightFn (unitVec θ) p < heightFn (unitVec θ) w.1 := by
      simp only [p, heightFn_add, heightFn_smul]; nlinarith [u₁.2]
    let b := max a (heightFn (unitVec θ) p)
    have hab : a ≤ b := le_max_left _ _
    have hb_lt_w : b < heightFn (unitVec θ) w.1 := max_lt haw hp_lt
    have hb_lt_c : b < heightFn (unitVec θ) center := hb_lt_w.trans hwc
    have hp_b : heightFn (unitVec θ) p ≤ b := le_max_right _ _
    have hseg : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (1 - s) • u₁.1.1 + s • p ∈ K.space := by
      intro s hs0 hs1
      have heq : (1 - s) • u₁.1.1 + s • p = (1 - s * t) • u₁.1.1 + (s * t) • w.1 := by
        simp only [p]; module
      rw [heq]
      exact segment_subset_space_of_adj hadj (s * t) (mul_nonneg hs0 ht0)
        (by nlinarith)
    have hj1 := joined_geomSublevel_of_segment (u₁.2.trans hab) hp_b hseg
    have hj2 : Joined (⟨p, mem_geomSublevel_iff.mpr
          ⟨hseg 1 zero_le_one le_rfl |> fun h => by simpa using h, hp_b⟩⟩ :
          geomSublevel K (heightFn (unitVec θ)) b)
        ⟨u₂.1.1, mem_geomSublevel_iff.mpr
          ⟨K.vertices_subset_space u₂.1.2, u₂.2.trans hab⟩⟩ :=
      starShaped_same_slope_joined hstar hb_lt_c hteq
    exact hne (sublevelGraph_connectedComponent_eq_of_joined_higher hfin hab
      (fun v hv => hgap v (lt_of_le_of_lt hv hb_lt_w)) (hj1.trans hj2))
  let f : ℝ → ℝ := fun t => radialSlope center θ ((1 - t) • u₁.1.1 + t • w.1)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    continuousOn_radialSlope_segment (lt_of_le_of_lt u₁.2 (haw.trans hwc)) hwc
  have hf0 : f 0 = radialSlope center θ u₁.1.1 := by simp [f]
  have hf1 : f 1 = radialSlope center θ w.1 := by simp [f]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf_cont
      (by rw [hf0, hf1]; exact ⟨le_of_lt h1, le_of_lt h2⟩)
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 (fun hEq => by subst hEq; linarith)
    exact haux t ht.1 ht1 hft
  · rintro ⟨h1, h2⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf_cont
      (by rw [hf0, hf1]; exact ⟨le_of_lt h1, le_of_lt h2⟩)
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 (fun hEq => by subst hEq; linarith)
    exact haux t ht.1 ht1 hft

/-- **Lemma 5 (`starShaped_separator_between`)**: If `w` (`a < h_θ(w) < h_θ(center)`) is adjacent
to two distinct components `c₁ < c₂` of `sublevelGraph` at `a`, then `radialSlope w` lies between
`c₁` and `c₂`. -/
theorem starShaped_separator_between {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} (hstar : StarConvex ℝ center K.space)
    {θ a : ℝ} {w : K.vertices}
    (haw : a < heightFn (unitVec θ) w.1)
    (hwc : heightFn (unitVec θ) w.1 < heightFn (unitVec θ) center)
    (hgap : ∀ v : K.vertices, heightFn (unitVec θ) v.1 < heightFn (unitVec θ) w.1 →
      heightFn (unitVec θ) v.1 ≤ a)
    {c₁ c₂ : (sublevelGraph (oneSkeleton K)
      (fun v : K.vertices => heightFn (unitVec θ) v.1) a).ConnectedComponent}
    (hlt : CompSlopeLt K center θ a c₁ c₂)
    {u₁ u₂ : {v : K.vertices // heightFn (unitVec θ) v.1 ≤ a}}
    (hu₁ : (sublevelGraph (oneSkeleton K)
      (fun v : K.vertices => heightFn (unitVec θ) v.1) a).connectedComponentMk u₁ = c₁)
    (hu₂ : (sublevelGraph (oneSkeleton K)
      (fun v : K.vertices => heightFn (unitVec θ) v.1) a).connectedComponentMk u₂ = c₂)
    (hadj₁ : (oneSkeleton K).Adj u₁.1 w) (hadj₂ : (oneSkeleton K).Adj u₂.1 w) :
    (∀ x : {v : K.vertices // heightFn (unitVec θ) v.1 ≤ a},
      (sublevelGraph (oneSkeleton K)
        (fun v : K.vertices => heightFn (unitVec θ) v.1) a).connectedComponentMk x = c₁ →
      radialSlope center θ x.1.1 ≤ radialSlope center θ w.1) ∧
    (∀ y : {v : K.vertices // heightFn (unitVec θ) v.1 ≤ a},
      (sublevelGraph (oneSkeleton K)
        (fun v : K.vertices => heightFn (unitVec θ) v.1) a).connectedComponentMk y = c₂ →
      radialSlope center θ w.1 ≤ radialSlope center θ y.1.1) := by
  have hne : c₁ ≠ c₂ := fun h => by subst h; exact compSlopeLt_irrefl c₁ hlt
  constructor
  · intro x hx
    by_contra hgt; push Not at hgt
    have hlt_xy : radialSlope center θ x.1.1 < radialSlope center θ u₂.1.1 := hlt x u₂ hx hu₂
    exact (starShaped_adj_no_jump hfin hstar haw hwc hgap
      (by rw [hu₂, hx]; exact hne.symm) hadj₂).2 ⟨hgt, hlt_xy⟩
  · intro y hy
    by_contra hlt_y; push Not at hlt_y
    have hlt_xy : radialSlope center θ u₁.1.1 < radialSlope center θ y.1.1 := hlt u₁ y hu₁ hy
    exact (starShaped_adj_no_jump hfin hstar haw hwc hgap
      (by rw [hu₁, hy]; exact hne) hadj₁).1 ⟨hlt_xy, hlt_y⟩

/-- **Lemma 6 (`starShaped_crossing_same_comp`)**: At an interior tie
`a < h_θ(u) = h_θ(v) < h_θ(center)` with `σ(u) < σ(v)`, edges `[x, v]` and `[u, y]` with
`σ(x) ≤ σ(u) < σ(v) ≤ σ(y)` force `x` and `y` into the same component of `sublevelGraph` at `a`. -/
theorem starShaped_crossing_same_comp {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} (hstar : StarConvex ℝ center K.space)
    {θ a : ℝ} {u v : K.vertices}
    (hau : a < heightFn (unitVec θ) u.1)
    (heq : heightFn (unitVec θ) u.1 = heightFn (unitVec θ) v.1)
    (huc : heightFn (unitVec θ) u.1 < heightFn (unitVec θ) center)
    (hgap : ∀ z : K.vertices, heightFn (unitVec θ) z.1 < heightFn (unitVec θ) u.1 →
      heightFn (unitVec θ) z.1 ≤ a)
    {x y : {z : K.vertices // heightFn (unitVec θ) z.1 ≤ a}}
    (hxv : (oneSkeleton K).Adj x.1 v) (huy : (oneSkeleton K).Adj u y.1)
    (hx_le : radialSlope center θ x.1.1 ≤ radialSlope center θ u.1)
    (huv_lt : radialSlope center θ u.1 < radialSlope center θ v.1)
    (hv_le : radialSlope center θ v.1 ≤ radialSlope center θ y.1.1) :
    (sublevelGraph (oneSkeleton K)
      (fun z : K.vertices => heightFn (unitVec θ) z.1) a).connectedComponentMk x =
    (sublevelGraph (oneSkeleton K)
      (fun z : K.vertices => heightFn (unitVec θ) z.1) a).connectedComponentMk y := by
  let s₀ := (radialSlope center θ u.1 + radialSlope center θ v.1) / 2
  have hs₀_1 : radialSlope center θ u.1 < s₀ := by simp only [s₀]; linarith
  have hs₀_2 : s₀ < radialSlope center θ v.1 := by simp only [s₀]; linarith
  have hvc : heightFn (unitVec θ) v.1 < heightFn (unitVec θ) center := heq ▸ huc
  let f : ℝ → ℝ := fun t => radialSlope center θ ((1 - t) • x.1.1 + t • v.1)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    continuousOn_radialSlope_segment (lt_of_le_of_lt x.2 (hau.trans huc)) hvc
  obtain ⟨t₁, ht₁, hft₁⟩ := intermediate_value_Icc zero_le_one hf_cont
    (by simp only [f, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]
        exact ⟨le_of_lt (lt_of_le_of_lt hx_le hs₀_1), le_of_lt hs₀_2⟩)
  have ht₁_lt1 : t₁ < 1 := lt_of_le_of_ne ht₁.2 (fun hEq => by
    subst hEq; simp only [f, sub_self, zero_smul, one_smul, zero_add] at hft₁; linarith)
  let g : ℝ → ℝ := fun t => radialSlope center θ ((1 - t) • u.1 + t • y.1.1)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    continuousOn_radialSlope_segment huc (lt_of_le_of_lt y.2 (hau.trans huc))
  obtain ⟨t₂, ht₂, hgt₂⟩ := intermediate_value_Icc zero_le_one hg_cont
    (by simp only [g, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]
        exact ⟨le_of_lt hs₀_1, le_of_lt (lt_of_lt_of_le hs₀_2 hv_le)⟩)
  have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂.1 (fun hEq => by
    subst hEq; simp only [g, sub_zero, one_smul, zero_smul, add_zero] at hgt₂; linarith)
  let p := (1 - t₁) • x.1.1 + t₁ • v.1
  let q := (1 - t₂) • u.1 + t₂ • y.1.1
  have hp_lt : heightFn (unitVec θ) p < heightFn (unitVec θ) u.1 := by
    simp only [p, heightFn_add, heightFn_smul]; nlinarith [x.2, heq]
  have hq_lt : heightFn (unitVec θ) q < heightFn (unitVec θ) u.1 := by
    simp only [q, heightFn_add, heightFn_smul]; nlinarith [y.2]
  let b := max a (max (heightFn (unitVec θ) p) (heightFn (unitVec θ) q))
  have hab : a ≤ b := le_max_left _ _
  have hb_lt_u : b < heightFn (unitVec θ) u.1 := max_lt hau (max_lt hp_lt hq_lt)
  have hb_lt_c : b < heightFn (unitVec θ) center := hb_lt_u.trans huc
  have hp_b : heightFn (unitVec θ) p ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hq_b : heightFn (unitVec θ) q ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  have hseg_xp : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (1 - s) • x.1.1 + s • p ∈ K.space := by
    intro s hs0 hs1
    have hEq : (1 - s) • x.1.1 + s • p = (1 - s * t₁) • x.1.1 + (s * t₁) • v.1 := by
      simp only [p]; module
    rw [hEq]
    exact segment_subset_space_of_adj hxv (s * t₁) (mul_nonneg hs0 ht₁.1)
      (by nlinarith [ht₁.1, ht₁.2])
  have hseg_qy : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (1 - s) • q + s • y.1.1 ∈ K.space := by
    intro s hs0 hs1
    have hEq : (1 - s) • q + s • y.1.1 =
        (1 - ((1 - s) * t₂ + s)) • u.1 + ((1 - s) * t₂ + s) • y.1.1 := by
      simp only [q]; module
    rw [hEq]
    exact segment_subset_space_of_adj huy ((1 - s) * t₂ + s)
      (by nlinarith [ht₂.1]) (by nlinarith [ht₂.2])
  have hj1 := joined_geomSublevel_of_segment (x.2.trans hab) hp_b hseg_xp
  have hj2 : Joined (⟨p, mem_geomSublevel_iff.mpr
        ⟨hseg_xp 1 zero_le_one le_rfl |> fun h => by simpa using h, hp_b⟩⟩ :
        geomSublevel K (heightFn (unitVec θ)) b)
      ⟨q, mem_geomSublevel_iff.mpr
        ⟨hseg_qy 0 le_rfl zero_le_one |> fun h => by simpa using h, hq_b⟩⟩ :=
    starShaped_same_slope_joined hstar hb_lt_c (hft₁.trans hgt₂.symm)
  have hj3 := joined_geomSublevel_of_segment hq_b (y.2.trans hab) hseg_qy
  exact sublevelGraph_connectedComponent_eq_of_joined_higher hfin hab
    (fun z hz => hgap z (lt_of_le_of_lt hz hb_lt_u)) ((hj1.trans hj2).trans hj3)

/-- **Lemma 6b (`starShaped_Su_le_Sv`)**: At an interior tie `a < h_θ(u) = h_θ(v) < h_θ(center)`
with `σ(u) < σ(v)`, every component adjacent to `u` lies weakly left of every component adjacent
to `v`: `c₁ = c₂ ∨ CompSlopeLt c₁ c₂`. -/
theorem starShaped_Su_le_Sv {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} (hstar : StarConvex ℝ center K.space)
    {θ a : ℝ} {u v : K.vertices}
    (hau : a < heightFn (unitVec θ) u.1)
    (heq : heightFn (unitVec θ) u.1 = heightFn (unitVec θ) v.1)
    (huc : heightFn (unitVec θ) u.1 < heightFn (unitVec θ) center)
    (hgap : ∀ z : K.vertices, heightFn (unitVec θ) z.1 < heightFn (unitVec θ) u.1 →
      heightFn (unitVec θ) z.1 ≤ a)
    (huv_lt : radialSlope center θ u.1 < radialSlope center θ v.1)
    {c₁ c₂ : (sublevelGraph (oneSkeleton K)
      (fun z : K.vertices => heightFn (unitVec θ) z.1) a).ConnectedComponent}
    {y x : {z : K.vertices // heightFn (unitVec θ) z.1 ≤ a}}
    (hy : (sublevelGraph (oneSkeleton K)
      (fun z : K.vertices => heightFn (unitVec θ) z.1) a).connectedComponentMk y = c₁)
    (hx : (sublevelGraph (oneSkeleton K)
      (fun z : K.vertices => heightFn (unitVec θ) z.1) a).connectedComponentMk x = c₂)
    (huy : (oneSkeleton K).Adj y.1 u) (hxv : (oneSkeleton K).Adj x.1 v) :
    c₁ = c₂ ∨ CompSlopeLt K center θ a c₁ c₂ := by
  have ha_c : a < heightFn (unitVec θ) center := hau.trans huc
  rcases compSlopeLt_trichotomous hfin hstar ha_c c₁ c₂ with h12 | rfl | h21
  · exact Or.inr h12
  · exact Or.inl rfl
  · exfalso
    have hxy : radialSlope center θ x.1.1 < radialSlope center θ y.1.1 := h21 x y hx hy
    have hne : c₁ ≠ c₂ := fun h => by subst h; exact compSlopeLt_irrefl c₁ h21
    by_cases h1 : radialSlope center θ u.1 < radialSlope center θ x.1.1
    · exact (starShaped_adj_no_jump hfin hstar hau huc hgap
        (by rw [hy, hx]; exact hne) huy).2 ⟨h1, hxy⟩
    · by_cases h2 : radialSlope center θ y.1.1 < radialSlope center θ v.1
      · exact (starShaped_adj_no_jump hfin hstar (heq ▸ hau) (heq ▸ huc)
          (fun z hz => hgap z (heq ▸ hz)) (by rw [hx, hy]; exact hne.symm) hxv).1 ⟨hxy, h2⟩
      · push Not at h1 h2
        have hsame := starShaped_crossing_same_comp hfin hstar hau heq huc hgap
          hxv huy.symm h1 huv_lt h2
        exact hne (hy.symm.trans (hsame.symm.trans hx))

/-! ## Center-Boundary Control (Lemmas 8–8c) -/

/-- Along `[u, w)` approaching a center-boundary vertex `w` (`h_θ(w) = h_θ(center)`, `w ≠ center`),
`radialSlope` attains every value below `σ(u)` when `heightFn (perpVec θ) (w - center) > 0`, and
every value above `σ(u)` when `heightFn (perpVec θ) (w - center) < 0`. -/
private theorem exists_slope_on_boundary_segment {center u w : Plane} {θ : ℝ}
    (hu : heightFn (unitVec θ) u < heightFn (unitVec θ) center)
    (hw : heightFn (unitVec θ) w = heightFn (unitVec θ) center) :
    (0 < heightFn (perpVec θ) (w - center) → ∀ M < radialSlope center θ u,
      ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ radialSlope center θ ((1 - t) • u + t • w) = M) ∧
    (heightFn (perpVec θ) (w - center) < 0 → ∀ M > radialSlope center θ u,
      ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ radialSlope center θ ((1 - t) • u + t • w) = M) := by
  let ru := heightFn (unitVec θ) center - heightFn (unitVec θ) u
  have hru : 0 < ru := by linarith
  let pu := heightFn (perpVec θ) (u - center)
  let pw := heightFn (perpVec θ) (w - center)
  have hslope_t : ∀ t : ℝ, t < 1 →
      radialSlope center θ ((1 - t) • u + t • w) =
        -((1 - t) * pu + t * pw) / ((1 - t) * ru) := by
    intro t ht1
    unfold radialSlope
    have hden : heightFn (unitVec θ) ((1 - t) • u + t • w - center) = -((1 - t) * ru) := by
      rw [heightFn_sub, heightFn_add, heightFn_smul, heightFn_smul, hw]
      simp only [ru]; ring
    have hnum : heightFn (perpVec θ) ((1 - t) • u + t • w - center) = (1 - t) * pu + t * pw := by
      have hsub : (1 - t) • u + t • w - center = (1 - t) • (u - center) + t • (w - center) := by
        module
      rw [hsub, heightFn_add, heightFn_smul, heightFn_smul]
    rw [hnum, hden, div_neg, neg_div]
  have hsu : radialSlope center θ u = -pu / ru := by
    unfold radialSlope
    have hden : heightFn (unitVec θ) (u - center) = -ru := by
      rw [heightFn_sub]; simp only [ru]; ring
    rw [hden, div_neg, neg_div]
  constructor
  · intro hpw M hM
    -- Solve -((1-t)*pu + t*pw) / ((1-t)*ru) = M  <=>  t * pw = (1 - t) * (-M * ru - pu)
    let A := -M * ru - pu
    have hA : 0 < A := by
      rw [hsu] at hM
      have h1 : M * ru < -pu := (lt_div_iff₀ hru).mp hM
      simp only [A]; linarith
    let t := A / (A + pw)
    have hden : 0 < A + pw := by linarith
    refine ⟨t, le_of_lt (div_pos hA hden), (div_lt_one hden).mpr (by linarith), ?_⟩
    rw [hslope_t t ((div_lt_one hden).mpr (by linarith))]
    have h1t : 1 - t = pw / (A + pw) := by simp only [t]; field_simp [ne_of_gt hden]; ring
    have h1t_pos : 0 < 1 - t := by rw [h1t]; exact div_pos hpw hden
    rw [div_eq_iff (ne_of_gt (mul_pos h1t_pos hru))]
    rw [h1t]
    have hden' : A + pw ≠ 0 := ne_of_gt hden
    simp only [t]; field_simp [hden']; simp only [A]; ring
  · intro hpw M hM
    let A := M * ru + pu
    have hA : 0 < A := by
      rw [hsu] at hM
      have h1 : -pu < M * ru := (div_lt_iff₀ hru).mp hM
      simp only [A]; linarith
    let t := A / (A - pw)
    have hden : 0 < A - pw := by linarith
    refine ⟨t, le_of_lt (div_pos hA hden), (div_lt_one hden).mpr (by linarith), ?_⟩
    rw [hslope_t t ((div_lt_one hden).mpr (by linarith))]
    have h1t : 1 - t = (-pw) / (A - pw) := by simp only [t]; field_simp [ne_of_gt hden]; ring
    have h1t_pos : 0 < 1 - t := by rw [h1t]; exact div_pos (by linarith) hden
    rw [div_eq_iff (ne_of_gt (mul_pos h1t_pos hru))]
    rw [h1t]
    have hden' : A - pw ≠ 0 := ne_of_gt hden
    simp only [t]; field_simp [hden']; simp only [A]; ring

/-- Helper: join `u` to any point of slope `M` attained on `[u, w)` (`h_θ(w) = h_θ(center)`),
showing `u₁` and `u₂` lie in the same sublevel component. -/
private theorem boundary_slope_join {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} (hstar : StarConvex ℝ center K.space)
    {θ a : ℝ} {w : K.vertices}
    (ha : a < heightFn (unitVec θ) center)
    (hw : heightFn (unitVec θ) w.1 = heightFn (unitVec θ) center)
    (hgap : ∀ z : K.vertices, heightFn (unitVec θ) z.1 < heightFn (unitVec θ) center →
      heightFn (unitVec θ) z.1 ≤ a)
    {u₁ u₂ : {z : K.vertices // heightFn (unitVec θ) z.1 ≤ a}}
    (hadj : (oneSkeleton K).Adj u₁.1 w) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hslope : radialSlope center θ ((1 - t) • u₁.1.1 + t • w.1) =
      radialSlope center θ u₂.1.1) :
    (sublevelGraph (oneSkeleton K)
      (fun z : K.vertices => heightFn (unitVec θ) z.1) a).connectedComponentMk u₁ =
    (sublevelGraph (oneSkeleton K)
      (fun z : K.vertices => heightFn (unitVec θ) z.1) a).connectedComponentMk u₂ := by
  let p := (1 - t) • u₁.1.1 + t • w.1
  have hp_lt : heightFn (unitVec θ) p < heightFn (unitVec θ) center := by
    simp only [p, heightFn_add, heightFn_smul, hw]; nlinarith [u₁.2]
  let b := max a (heightFn (unitVec θ) p)
  have hab : a ≤ b := le_max_left _ _
  have hb_lt : b < heightFn (unitVec θ) center := max_lt ha hp_lt
  have hp_b : heightFn (unitVec θ) p ≤ b := le_max_right _ _
  have hseg : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (1 - s) • u₁.1.1 + s • p ∈ K.space := by
    intro s hs0 hs1
    have hEq : (1 - s) • u₁.1.1 + s • p = (1 - s * t) • u₁.1.1 + (s * t) • w.1 := by
      simp only [p]; module
    rw [hEq]
    exact segment_subset_space_of_adj hadj (s * t) (mul_nonneg hs0 ht0) (by nlinarith)
  have hj1 := joined_geomSublevel_of_segment (u₁.2.trans hab) hp_b hseg
  have hj2 : Joined (⟨p, mem_geomSublevel_iff.mpr
        ⟨hseg 1 zero_le_one le_rfl |> fun h => by simpa using h, hp_b⟩⟩ :
        geomSublevel K (heightFn (unitVec θ)) b)
      ⟨u₂.1.1, mem_geomSublevel_iff.mpr
        ⟨K.vertices_subset_space u₂.1.2, u₂.2.trans hab⟩⟩ :=
    starShaped_same_slope_joined hstar hb_lt hslope
  exact sublevelGraph_connectedComponent_eq_of_joined_higher hfin hab
    (fun z hz => hgap z (lt_of_le_of_lt hz hb_lt)) (hj1.trans hj2)

/-- **Lemma 8 (`starShaped_center_boundary_deg_le_one`)**: A vertex `w ≠ center` with
`h_θ(w) = h_θ(center)` is adjacent to at most one connected component of `sublevelGraph` strictly
below `h_θ(center)`. -/
theorem starShaped_center_boundary_deg_le_one {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} (hstar : StarConvex ℝ center K.space)
    {θ a : ℝ} {w : K.vertices}
    (ha : a < heightFn (unitVec θ) center)
    (hw_ne : w.1 ≠ center)
    (hw : heightFn (unitVec θ) w.1 = heightFn (unitVec θ) center)
    (hgap : ∀ z : K.vertices, heightFn (unitVec θ) z.1 < heightFn (unitVec θ) center →
      heightFn (unitVec θ) z.1 ≤ a)
    {u₁ u₂ : {z : K.vertices // heightFn (unitVec θ) z.1 ≤ a}}
    (hadj₁ : (oneSkeleton K).Adj u₁.1 w) (hadj₂ : (oneSkeleton K).Adj u₂.1 w) :
    (sublevelGraph (oneSkeleton K)
      (fun z : K.vertices => heightFn (unitVec θ) z.1) a).connectedComponentMk u₁ =
    (sublevelGraph (oneSkeleton K)
      (fun z : K.vertices => heightFn (unitVec θ) z.1) a).connectedComponentMk u₂ := by
  have hpw_ne : heightFn (perpVec θ) (w.1 - center) ≠ 0 := by
    intro h0
    apply hw_ne
    have hsub : w.1 - center = 0 := by
      rw [plane_decomp_unitVec_perpVec θ (w.1 - center), heightFn_sub, hw, sub_self, h0]
      simp
    exact sub_eq_zero.mp hsub
  have hjoin_M : ∀ M : ℝ,
      (∃ t₁ : ℝ, 0 ≤ t₁ ∧ t₁ < 1 ∧ radialSlope center θ ((1 - t₁) • u₁.1.1 + t₁ • w.1) = M) →
      (∃ t₂ : ℝ, 0 ≤ t₂ ∧ t₂ < 1 ∧ radialSlope center θ ((1 - t₂) • u₂.1.1 + t₂ • w.1) = M) →
      (sublevelGraph (oneSkeleton K)
        (fun z : K.vertices => heightFn (unitVec θ) z.1) a).connectedComponentMk u₁ =
      (sublevelGraph (oneSkeleton K)
        (fun z : K.vertices => heightFn (unitVec θ) z.1) a).connectedComponentMk u₂ := by
    rintro M ⟨t₁, ht₁0, ht₁1, hM₁⟩ ⟨t₂, ht₂0, ht₂1, hM₂⟩
    let p₁ := (1 - t₁) • u₁.1.1 + t₁ • w.1
    let p₂ := (1 - t₂) • u₂.1.1 + t₂ • w.1
    have hp₁_lt : heightFn (unitVec θ) p₁ < heightFn (unitVec θ) center := by
      simp only [p₁, heightFn_add, heightFn_smul, hw]; nlinarith [u₁.2]
    have hp₂_lt : heightFn (unitVec θ) p₂ < heightFn (unitVec θ) center := by
      simp only [p₂, heightFn_add, heightFn_smul, hw]; nlinarith [u₂.2]
    let b := max a (max (heightFn (unitVec θ) p₁) (heightFn (unitVec θ) p₂))
    have hab : a ≤ b := le_max_left _ _
    have hb_lt : b < heightFn (unitVec θ) center := max_lt ha (max_lt hp₁_lt hp₂_lt)
    have hp₁_b : heightFn (unitVec θ) p₁ ≤ b := (le_max_left _ _).trans (le_max_right _ _)
    have hp₂_b : heightFn (unitVec θ) p₂ ≤ b := (le_max_right _ _).trans (le_max_right _ _)
    have hseg₁ : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (1 - s) • u₁.1.1 + s • p₁ ∈ K.space := by
      intro s hs0 hs1
      have hEq : (1 - s) • u₁.1.1 + s • p₁ = (1 - s * t₁) • u₁.1.1 + (s * t₁) • w.1 := by
        simp only [p₁]; module
      rw [hEq]
      exact segment_subset_space_of_adj hadj₁ (s * t₁) (mul_nonneg hs0 ht₁0) (by nlinarith)
    have hseg₂ : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (1 - s) • u₂.1.1 + s • p₂ ∈ K.space := by
      intro s hs0 hs1
      have hEq : (1 - s) • u₂.1.1 + s • p₂ = (1 - s * t₂) • u₂.1.1 + (s * t₂) • w.1 := by
        simp only [p₂]; module
      rw [hEq]
      exact segment_subset_space_of_adj hadj₂ (s * t₂) (mul_nonneg hs0 ht₂0) (by nlinarith)
    have hj1 := joined_geomSublevel_of_segment (u₁.2.trans hab) hp₁_b hseg₁
    have hj2 : Joined (⟨p₁, mem_geomSublevel_iff.mpr
          ⟨hseg₁ 1 zero_le_one le_rfl |> fun h => by simpa using h, hp₁_b⟩⟩ :
          geomSublevel K (heightFn (unitVec θ)) b)
        ⟨p₂, mem_geomSublevel_iff.mpr
          ⟨hseg₂ 1 zero_le_one le_rfl |> fun h => by simpa using h, hp₂_b⟩⟩ :=
      starShaped_same_slope_joined hstar hb_lt (hM₁.trans hM₂.symm)
    have hj3 := (joined_geomSublevel_of_segment (u₂.2.trans hab) hp₂_b hseg₂).symm
    exact sublevelGraph_connectedComponent_eq_of_joined_higher hfin hab
      (fun z hz => hgap z (lt_of_le_of_lt hz hb_lt)) ((hj1.trans hj2).trans hj3)
  rcases lt_or_gt_of_ne hpw_ne with hneg | hpos
  · let M := max (radialSlope center θ u₁.1.1) (radialSlope center θ u₂.1.1) + 1
    have hM1 : radialSlope center θ u₁.1.1 < M :=
      lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have hM2 : radialSlope center θ u₂.1.1 < M :=
      lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    exact hjoin_M M
      ((exists_slope_on_boundary_segment (lt_of_le_of_lt u₁.2 ha) hw).2 hneg M hM1)
      ((exists_slope_on_boundary_segment (lt_of_le_of_lt u₂.2 ha) hw).2 hneg M hM2)
  · let M := min (radialSlope center θ u₁.1.1) (radialSlope center θ u₂.1.1) - 1
    have hM1 : M < radialSlope center θ u₁.1.1 :=
      lt_of_lt_of_le (sub_one_lt _) (min_le_left _ _)
    have hM2 : M < radialSlope center θ u₂.1.1 :=
      lt_of_lt_of_le (sub_one_lt _) (min_le_right _ _)
    exact hjoin_M M
      ((exists_slope_on_boundary_segment (lt_of_le_of_lt u₁.2 ha) hw).1 hpos M hM1)
      ((exists_slope_on_boundary_segment (lt_of_le_of_lt u₂.2 ha) hw).1 hpos M hM2)

/-- **Lemma 8b (upward boundary crossing)**: If `h_θ(w) = h_θ(center)` and
`0 < heightFn (perpVec θ) (w - center)` (upward crossing), then any component adjacent to `w` is
strictly the leftmost component of `sublevelGraph` strictly below `h_θ(center)`. -/
theorem starShaped_center_boundary_extreme_pos {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} (hstar : StarConvex ℝ center K.space)
    {θ a : ℝ} {w : K.vertices}
    (ha : a < heightFn (unitVec θ) center)
    (hw : heightFn (unitVec θ) w.1 = heightFn (unitVec θ) center)
    (hpw : 0 < heightFn (perpVec θ) (w.1 - center))
    (hgap : ∀ z : K.vertices, heightFn (unitVec θ) z.1 < heightFn (unitVec θ) center →
      heightFn (unitVec θ) z.1 ≤ a)
    {u₁ u₂ : {z : K.vertices // heightFn (unitVec θ) z.1 ≤ a}}
    (hadj : (oneSkeleton K).Adj u₁.1 w)
    (hne : (sublevelGraph (oneSkeleton K)
        (fun z : K.vertices => heightFn (unitVec θ) z.1) a).connectedComponentMk u₁ ≠
      (sublevelGraph (oneSkeleton K)
        (fun z : K.vertices => heightFn (unitVec θ) z.1) a).connectedComponentMk u₂) :
    CompSlopeLt K center θ a
      ((sublevelGraph (oneSkeleton K)
        (fun z : K.vertices => heightFn (unitVec θ) z.1) a).connectedComponentMk u₁)
      ((sublevelGraph (oneSkeleton K)
        (fun z : K.vertices => heightFn (unitVec θ) z.1) a).connectedComponentMk u₂) := by
  rcases compSlopeLt_trichotomous hfin hstar ha _ _ with h12 | hEq | h21
  · exact h12
  · exact absurd hEq hne
  · exfalso
    have hlt : radialSlope center θ u₂.1.1 < radialSlope center θ u₁.1.1 := h21 u₂ u₁ rfl rfl
    obtain ⟨t, ht0, ht1, hteq⟩ :=
      (exists_slope_on_boundary_segment (lt_of_le_of_lt u₁.2 ha) hw).1 hpw _ hlt
    exact hne (boundary_slope_join hfin hstar ha hw hgap hadj ht0 ht1 hteq)

/-- **Lemma 8b (downward boundary crossing)**: If `h_θ(w) = h_θ(center)` and
`heightFn (perpVec θ) (w - center) < 0` (downward crossing), then any component adjacent to `w` is
strictly the rightmost component of `sublevelGraph` strictly below `h_θ(center)`. -/
theorem starShaped_center_boundary_extreme_neg {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} (hstar : StarConvex ℝ center K.space)
    {θ a : ℝ} {w : K.vertices}
    (ha : a < heightFn (unitVec θ) center)
    (hw : heightFn (unitVec θ) w.1 = heightFn (unitVec θ) center)
    (hpw : heightFn (perpVec θ) (w.1 - center) < 0)
    (hgap : ∀ z : K.vertices, heightFn (unitVec θ) z.1 < heightFn (unitVec θ) center →
      heightFn (unitVec θ) z.1 ≤ a)
    {u₁ u₂ : {z : K.vertices // heightFn (unitVec θ) z.1 ≤ a}}
    (hadj : (oneSkeleton K).Adj u₁.1 w)
    (hne : (sublevelGraph (oneSkeleton K)
        (fun z : K.vertices => heightFn (unitVec θ) z.1) a).connectedComponentMk u₁ ≠
      (sublevelGraph (oneSkeleton K)
        (fun z : K.vertices => heightFn (unitVec θ) z.1) a).connectedComponentMk u₂) :
    CompSlopeLt K center θ a
      ((sublevelGraph (oneSkeleton K)
        (fun z : K.vertices => heightFn (unitVec θ) z.1) a).connectedComponentMk u₂)
      ((sublevelGraph (oneSkeleton K)
        (fun z : K.vertices => heightFn (unitVec θ) z.1) a).connectedComponentMk u₁) := by
  rcases compSlopeLt_trichotomous hfin hstar ha _ _ with h12 | hEq | h21
  · exfalso
    have hlt : radialSlope center θ u₁.1.1 < radialSlope center θ u₂.1.1 := h12 u₁ u₂ rfl rfl
    obtain ⟨t, ht0, ht1, hteq⟩ :=
      (exists_slope_on_boundary_segment (lt_of_le_of_lt u₁.2 ha) hw).2 hpw _ hlt
    exact hne (boundary_slope_join hfin hstar ha hw hgap hadj ht0 ht1 hteq)
  · exact absurd hEq hne
  · exact h21

/-- **Lemma 8c (`starShaped_center_adj_all_comps`)**: When `center ∈ K.vertices` is the unique
vertex with height in `(a, h_θ(center)]`, `center` is adjacent in `oneSkeleton K` to every
connected component of `sublevelGraph` at `a`. -/
theorem starShaped_center_adj_all_comps {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} (hcenter_vert : center ∈ K.vertices)
    (hstar : StarConvex ℝ center K.space)
    {θ a : ℝ} (ha : a < heightFn (unitVec θ) center)
    (hunique : ∀ v : K.vertices, heightFn (unitVec θ) v.1 ≤ heightFn (unitVec θ) center →
      v.1 ≠ center → heightFn (unitVec θ) v.1 ≤ a)
    (u : {z : K.vertices // heightFn (unitVec θ) z.1 ≤ a}) :
    ∃ x : {z : K.vertices // heightFn (unitVec θ) z.1 ≤ a},
      (sublevelGraph (oneSkeleton K)
        (fun z : K.vertices => heightFn (unitVec θ) z.1) a).connectedComponentMk x =
      (sublevelGraph (oneSkeleton K)
        (fun z : K.vertices => heightFn (unitVec θ) z.1) a).connectedComponentMk u ∧
      (oneSkeleton K).Adj x.1 ⟨center, hcenter_vert⟩ := by
  let h : K.vertices → ℝ := fun z => heightFn (unitVec θ) z.1
  let G_c := sublevelGraph (oneSkeleton K) h (heightFn (unitVec θ) center)
  let G_a := sublevelGraph (oneSkeleton K) h a
  have hconn := starShaped_sublevelGraph_connected_of_ge hfin (K.vertices_subset_space hcenter_vert)
    hstar θ (heightFn (unitVec θ) center) le_rfl
  let u' : {z : K.vertices // h z ≤ heightFn (unitVec θ) center} := ⟨u.1, u.2.trans (le_of_lt ha)⟩
  let c' : {z : K.vertices // h z ≤ heightFn (unitVec θ) center} := ⟨⟨center, hcenter_vert⟩, le_rfl⟩
  obtain ⟨w⟩ := hconn u' c'
  -- Walk from u' to c' in G_c; the vertex just before first hitting c' is in G_a and adj to center.
  have hrec : ∀ {x' y' : {z : K.vertices // h z ≤ heightFn (unitVec θ) center}}
      (p : G_c.Walk x' y'), y' = c' → ∀ (hx' : x'.1.1 ≠ center),
      ∃ y : {z : K.vertices // h z ≤ a},
        G_a.Reachable ⟨x'.1, hunique x'.1 x'.2 hx'⟩ y ∧
        (oneSkeleton K).Adj y.1 ⟨center, hcenter_vert⟩ := by
    intro x' y' p
    induction p with
    | nil =>
      intro hy' hx'
      exact absurd (by rw [hy']) hx'
    | @cons y₁ y₂ y₃ hadj rest ih =>
      intro hy₃ hy₁
      have hadj' : (oneSkeleton K).Adj y₁.1 y₂.1 := (sublevelGraph_adj_iff _ _ _ _ _).mp hadj
      by_cases hy₂ : y₂.1.1 = center
      · refine ⟨⟨y₁.1, hunique y₁.1 y₁.2 hy₁⟩, SimpleGraph.Reachable.refl _, ?_⟩
        have hEq : y₂.1 = ⟨center, hcenter_vert⟩ := Subtype.ext hy₂
        exact hEq ▸ hadj'
      · obtain ⟨y, hreach, hadj_c⟩ := ih hy₃ hy₂
        have hadj_a : G_a.Adj ⟨y₁.1, hunique y₁.1 y₁.2 hy₁⟩ ⟨y₂.1, hunique y₂.1 y₂.2 hy₂⟩ :=
          (sublevelGraph_adj_iff _ _ _ _ _).mpr hadj'
        exact ⟨y, hadj_a.reachable.trans hreach, hadj_c⟩
  have hu_ne : u'.1.1 ≠ center := fun hEq => by
    have := u.2; rw [show u.1.1 = center from hEq] at this; linarith
  obtain ⟨x, hreach, hadj_c⟩ := hrec w rfl hu_ne
  exact ⟨x, (SimpleGraph.ConnectedComponent.sound hreach).symm, hadj_c⟩

end Papers.arxiv_2505_04048

end

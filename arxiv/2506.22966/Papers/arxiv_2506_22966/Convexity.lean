module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Jamróz and Rafał Kucharski,
   "Detection of coordinated fleet vehicles in route choice urban games. Part I. Inverse fleet
   assignment theory", arXiv:2506.22966 (v1), https://arxiv.org/abs/2506.22966. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2506_22966.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Independent-Link Fleet Convexity, Linearly Dependent Routes, and Switching Discontinuities

This module establishes derivative-free convexity, strict convexity, concavity, and link-flow
uniqueness for the myopic fleet objective under separable link delays, together with kernel
perturbation results and counterexamples for linearly dependent routes and forward switching
discontinuities under the malicious strategy.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2506.22966»`:

* `Papers.«arxiv-2506.22966».vec2`, `vec3`, `isIncidenceMatrix_one`: explicit two- and
  three-coordinate Euclidean flow vectors and identity route-link incidence matrix APIs.
* `Papers.«arxiv-2506.22966».singleLinkObj`, `fleetObj_indepLinkDelayVec_eq_sum`,
  `strictConvexOn_fleetObj_indepLinkDelayVec_of_single`: scalar single-link fleet objective and
  separable link-sum decomposition.
* `Papers.«arxiv-2506.22966».convexOn_mul_comp_add_left`, `strictConvexOn_mul_comp_add_left`,
  `convexOn_fleetObj_indepLinkDelayVec`, `strictConvexOn_fleetObj_indepLinkDelayVec`,
  `concaveOn_fleetObj_indepLinkDelayVec`, `strictConcaveOn_fleetObj_indepLinkDelayVec`:
  derivative-free convexity, strict convexity, concavity, and strict concavity on the nonnegative
  orthant.
* `Papers.«arxiv-2506.22966».existsUnique_mem_linkFleetAssign_indepLinkDelayVec`,
  `existsUnique_mem_linkFleetAssign_altruistic`, `altruistic_linkFleetAssign_nonunique_zero_hdv`,
  `altruistic_linkFleetAssign_nonunique_affine`: uniqueness of optimal fleet link flows and
  altruistic boundary counterexamples at `(1, 0)`.
* `Papers.«arxiv-2506.22966».flowSum_eq_zero_of_routeToLink_eq_zero`,
  `exists_ne_mem_routeFleetAssign_of_routeToLink_eq_zero`, `triangleIncidence`,
  `triangle_dependent_routes_singleton_assign`: zero-sum kernel perturbations under linearly
  dependent routes and a three-route two-link counterexample with single-valued assignment.
* `Papers.«arxiv-2506.22966».pair_subset_routeFleetAssign_malicious_symm`,
  `routeFleetAssign_malicious_symm`, `routeFleetAssign_malicious_add_sub`,
  `routeFleetAssign_malicious_sub_add`, `routeFleetAssign_malicious_tendsto_split`,
  `not_continuousWithinAt_malicious_selection`: boundary switching and forward discontinuity under
  the malicious strategy `(-1, 0)` on two symmetric independent routes.

## Source correspondence

Formalizes Section 2.2 (`\label{Prop_foil}`(i, ii), Proposition 12, `\label{Ex_switching}`) of
`arXiv:2506.22966v1` under standard Lean axioms (`BPRConvexity.lean` formalizes
`\label{Prop_foil}`(iii) and Appendix B `\label{Sec_convconc}`):

* Proposition 11(i, ii) (`\label{Prop_foil}`): `convexOn_fleetObj_indepLinkDelayVec`,
  `strictConvexOn_fleetObj_indepLinkDelayVec`,
  `existsUnique_mem_linkFleetAssign_indepLinkDelayVec`,
  `existsUnique_mem_linkFleetAssign_altruistic`, `concaveOn_fleetObj_indepLinkDelayVec`,
  `strictConcaveOn_fleetObj_indepLinkDelayVec`.
* Proposition 12: `flowSum_eq_zero_of_routeToLink_eq_zero`,
  `exists_ne_mem_routeFleetAssign_of_routeToLink_eq_zero`, `triangleIncidence`,
  `triangle_dependent_routes_singleton_assign`.
* Example 13 (`\label{Ex_switching}`): `pair_subset_routeFleetAssign_malicious_symm`,
  `routeFleetAssign_malicious_symm`, `routeFleetAssign_malicious_add_sub`,
  `routeFleetAssign_malicious_sub_add`, `routeFleetAssign_malicious_tendsto_split`,
  `not_continuousWithinAt_malicious_selection`.
-/

@[expose] public section

namespace Papers.arxiv_2506_22966

open Filter Set WithLp
open scoped Topology

/-! ### 1. Low-dimensional Euclidean flow vectors and identity incidence APIs -/

section CoordinateVectors

/-- Two-coordinate Euclidean flow vector `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

/-- Unfolding equation for `vec2`. -/
theorem vec2_def (x y : ℝ) : vec2 x y = !₂[x, y] := rfl

/-- First coordinate of `vec2 x y`. -/
@[simp, grind =] theorem vec2_ofLp_zero (x y : ℝ) : (vec2 x y).ofLp 0 = x := rfl

/-- Second coordinate of `vec2 x y`. -/
@[simp, grind =] theorem vec2_ofLp_one (x y : ℝ) : (vec2 x y).ofLp 1 = y := rfl

/-- Equality of two-coordinate flow vectors `vec2` reduces to equality of both coordinates. -/
@[simp, grind =]
theorem vec2_eq_iff {x₁ y₁ x₂ y₂ : ℝ} : vec2 x₁ y₁ = vec2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨congrArg (fun v ↦ v.ofLp 0) h, congrArg (fun v ↦ v.ofLp 1) h⟩,
    by rintro ⟨rfl, rfl⟩; rfl⟩

/-- Total flow `flowSum (vec2 x y)` equals `x + y`. -/
@[simp, grind =]
theorem flowSum_vec2 (x y : ℝ) : flowSum (vec2 x y) = x + y := by
  rw [flowSum_def, Fin.sum_univ_two, vec2_ofLp_zero, vec2_ofLp_one]

/-- Componentwise nonnegativity of `vec2 x y` holds iff `0 ≤ x` and `0 ≤ y`. -/
@[grind =]
theorem isNonnegFlow_vec2_iff {x y : ℝ} : IsNonnegFlow (vec2 x y) ↔ 0 ≤ x ∧ 0 ≤ y := by
  rw [isNonnegFlow_iff, Fin.forall_fin_two, vec2_ofLp_zero, vec2_ofLp_one]

/-- Membership of `vec2 x y` in `feasibleFlows (Fin 2) qCRV`. -/
@[grind =]
theorem mem_feasibleFlows_vec2_iff {qCRV x y : ℝ} :
    vec2 x y ∈ feasibleFlows (Fin 2) qCRV ↔ (0 ≤ x ∧ 0 ≤ y) ∧ x + y = qCRV := by
  rw [mem_feasibleFlows_iff, isNonnegFlow_vec2_iff, flowSum_vec2]

/-- Three-coordinate Euclidean flow vector `(x, y, z)` in `EuclideanSpace ℝ (Fin 3)`. -/
def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[x, y, z]

/-- Unfolding equation for `vec3`. -/
theorem vec3_def (x y z : ℝ) : vec3 x y z = !₂[x, y, z] := rfl

/-- First coordinate of `vec3 x y z`. -/
@[simp, grind =] theorem vec3_ofLp_zero (x y z : ℝ) : (vec3 x y z).ofLp 0 = x := rfl

/-- Second coordinate of `vec3 x y z`. -/
@[simp, grind =] theorem vec3_ofLp_one (x y z : ℝ) : (vec3 x y z).ofLp 1 = y := rfl

/-- Third coordinate of `vec3 x y z`. -/
@[simp, grind =] theorem vec3_ofLp_two (x y z : ℝ) : (vec3 x y z).ofLp 2 = z := rfl

/-- Equality of three-coordinate flow vectors `vec3` reduces to coordinatewise equality. -/
@[simp, grind =]
theorem vec3_eq_iff {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} :
    vec3 x₁ y₁ z₁ = vec3 x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  ⟨fun h ↦ ⟨congrArg (fun v ↦ v.ofLp 0) h, congrArg (fun v ↦ v.ofLp 1) h,
    congrArg (fun v ↦ v.ofLp 2) h⟩, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩

/-- Total flow `flowSum (vec3 x y z)` equals `x + y + z`. -/
@[simp, grind =]
theorem flowSum_vec3 (x y z : ℝ) : flowSum (vec3 x y z) = x + y + z := by
  rw [flowSum_def, Fin.sum_univ_three, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]

/-- Componentwise nonnegativity of `vec3 x y z` holds iff `0 ≤ x`, `0 ≤ y`, and `0 ≤ z`. -/
@[grind =]
theorem isNonnegFlow_vec3_iff {x y z : ℝ} :
    IsNonnegFlow (vec3 x y z) ↔ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by
  rw [isNonnegFlow_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp

/-- Membership of `vec3 x y z` in `feasibleFlows (Fin 3) qCRV`. -/
@[grind =]
theorem mem_feasibleFlows_vec3_iff {qCRV x y z : ℝ} :
    vec3 x y z ∈ feasibleFlows (Fin 3) qCRV ↔ (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∧ x + y + z = qCRV := by
  rw [mem_feasibleFlows_iff, isNonnegFlow_vec3_iff, flowSum_vec3]

/-- The identity matrix `1 : Matrix ι ι ℝ` is a `{0, 1}` route-link incidence matrix. -/
theorem isIncidenceMatrix_one {ι : Type*} [DecidableEq ι] :
    IsIncidenceMatrix (1 : Matrix ι ι ℝ) := by
  rw [isIncidenceMatrix_iff]
  intro r α
  by_cases h : r = α <;> simp [Matrix.one_apply, h]

/-- Under the identity incidence matrix, `routeToLink` is the identity map on flows. -/
@[simp, grind =]
theorem routeToLink_one {ι : Type*} [Fintype ι] [DecidableEq ι] (q : EuclideanSpace ℝ ι) :
    routeToLink (1 : Matrix ι ι ℝ) q = q := by ext α; simp [Matrix.one_apply]

/-- Under the identity incidence matrix, `feasibleLinkFlows` coincides with `feasibleFlows`. -/
@[simp, grind =]
theorem feasibleLinkFlows_one {ι : Type*} [Fintype ι] [DecidableEq ι] (qCRV : ℝ) :
    feasibleLinkFlows (1 : Matrix ι ι ℝ) qCRV = feasibleFlows ι qCRV := by
  rw [feasibleLinkFlows_def]
  ext φ
  simp only [Set.mem_image, mem_feasibleFlows_iff, routeToLink_one]
  exact ⟨by rintro ⟨f, hf, rfl⟩; exact hf, fun h ↦ ⟨φ, h, rfl⟩⟩

/-- Under the identity incidence matrix, `linkFleetAssign` coincides with `routeFleetAssign`. -/
@[simp, grind =]
theorem linkFleetAssign_one {ι : Type*} [Fintype ι] [DecidableEq ι] (lamHDV lamCRV qCRV : ℝ)
    (τ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (η : EuclideanSpace ℝ ι) :
    linkFleetAssign (1 : Matrix ι ι ℝ) lamHDV lamCRV qCRV τ η =
      routeFleetAssign lamHDV lamCRV qCRV τ η := by
  rw [linkFleetAssign_def, routeFleetAssign_def, feasibleLinkFlows_one]

/-- The nonnegative orthant `{φ | IsNonnegFlow φ}` in `EuclideanSpace ℝ ι` is convex. -/
theorem convex_setOf_isNonnegFlow (ι : Type*) :
    Convex ℝ {φ : EuclideanSpace ℝ ι | IsNonnegFlow φ} :=
  fun _ h₁ _ h₂ _ _ ha hb _ ↦ (h₁.smul ha).add (h₂.smul hb)

/-- Negating both behavioral weights `(lamHDV, lamCRV)` negates `fleetObj`. -/
@[simp, grind =]
theorem fleetObj_neg_weights {ι : Type*} [Fintype ι] (lamHDV lamCRV : ℝ)
    (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h f : EuclideanSpace ℝ ι) :
    fleetObj (-lamHDV) (-lamCRV) t h f = -fleetObj lamHDV lamCRV t h f := by
  rw [fleetObj_eq_totalTravelTime, fleetObj_eq_totalTravelTime]; ring

/-- `indepLinkDelayVec τ` is continuous on `{a | IsNonnegFlow a}` when each `τ α` is continuous on
`Set.Ici 0`. -/
theorem continuousOn_indepLinkDelayVec {A : Type*} {τ : A → ℝ → ℝ}
    (hτ : ∀ α, ContinuousOn (τ α) (Set.Ici 0)) :
    ContinuousOn (indepLinkDelayVec τ) {a : EuclideanSpace ℝ A | IsNonnegFlow a} := by
  have heq : indepLinkDelayVec τ =
      (toLp 2 : (A → ℝ) → EuclideanSpace ℝ A) ∘ fun a α ↦ τ α (a.ofLp α) :=
    funext (indepLinkDelayVec_def τ)
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : A ↦ ℝ)).comp_continuousOn <|
    continuousOn_pi.mpr fun α ↦ (hτ α).comp
      (PiLp.continuous_apply 2 (fun _ : A ↦ ℝ) α).continuousOn
      fun a ha ↦ isNonnegFlow_iff.mp ha α

/-- For `IsNonnegFlow η` and delays `τ α` continuous on `Set.Ici 0`, the link-space objective
`fleetObj lamHDV lamCRV (indepLinkDelayVec τ) η` is continuous on `{φ | IsNonnegFlow φ}`. -/
theorem continuousOn_fleetObj_indepLinkDelayVec {A : Type*} [Fintype A] (lamHDV lamCRV : ℝ)
    {τ : A → ℝ → ℝ} (hτ : ∀ α, ContinuousOn (τ α) (Set.Ici 0))
    {η : EuclideanSpace ℝ A} (hη : IsNonnegFlow η) :
    ContinuousOn (fleetObj lamHDV lamCRV (indepLinkDelayVec τ) η)
      {φ : EuclideanSpace ℝ A | IsNonnegFlow φ} :=
  continuousOn_fleetObj lamHDV lamCRV
    ((continuousOn_indepLinkDelayVec hτ).mono fun _ ⟨_, hφ, hfl⟩ ↦ hfl ▸ hη.add hφ)

end CoordinateVectors

/-! ### 2. Single-link and independent-link convexity, concavity, and uniqueness -/

section IndependentLinkConvexity

private lemma strictConvexOn_const_mul {s : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : StrictConvexOn ℝ s f) : StrictConvexOn ℝ s (fun x ↦ c * f x) := by
  refine ⟨hf.1, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  calc c * f (a * x + b * y) < c * (a * f x + b * f y) :=
        mul_lt_mul_of_pos_left (by simpa [smul_eq_mul] using hf.2 hx hy hne ha hb hab) hc
    _ = a * (c * f x) + b * (c * f y) := by ring

/-- Single-link fleet objective `(lamHDV * η + lamCRV * φ) * τ (η + φ)`. -/
def singleLinkObj (lamHDV lamCRV : ℝ) (τ : ℝ → ℝ) (η φ : ℝ) : ℝ :=
  (lamHDV * η + lamCRV * φ) * τ (η + φ)

/-- Defining formula for `singleLinkObj`. -/
theorem singleLinkObj_def (lamHDV lamCRV : ℝ) (τ : ℝ → ℝ) (η φ : ℝ) :
    singleLinkObj lamHDV lamCRV τ η φ = (lamHDV * η + lamCRV * φ) * τ (η + φ) := rfl

/-- At zero behavioral weights `(0, 0)`, `singleLinkObj` vanishes identically. -/
@[simp, grind =]
theorem singleLinkObj_zero_zero (τ : ℝ → ℝ) (η φ : ℝ) : singleLinkObj 0 0 τ η φ = 0 := by
  simp [singleLinkObj_def]

/-- Negating both behavioral weights `(lamHDV, lamCRV)` negates `singleLinkObj`. -/
@[simp, grind =]
theorem singleLinkObj_neg_weights (lamHDV lamCRV : ℝ) (τ : ℝ → ℝ) (η φ : ℝ) :
    singleLinkObj (-lamHDV) (-lamCRV) τ η φ = -singleLinkObj lamHDV lamCRV τ η φ := by
  rw [singleLinkObj_def, singleLinkObj_def]; ring

/-- Separable link-sum decomposition of `fleetObj` under `indepLinkDelayVec τ`. -/
theorem fleetObj_indepLinkDelayVec_eq_sum {A : Type*} [Fintype A] (lamHDV lamCRV : ℝ)
    (τ : A → ℝ → ℝ) (η φ : EuclideanSpace ℝ A) :
    fleetObj lamHDV lamCRV (indepLinkDelayVec τ) η φ =
      ∑ α, singleLinkObj lamHDV lamCRV (τ α) (η.ofLp α) (φ.ofLp α) := by
  rw [fleetObj_eq_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp [singleLinkObj_def]

/-- Separable link-sum decomposition of route-space `fleetObj` under `indepLinkRouteDelay I τ`. -/
theorem fleetObj_indepLinkRouteDelay_eq_sum {R A : Type*} [Fintype R] [Fintype A]
    (I : Matrix R A ℝ) (lamHDV lamCRV : ℝ) (τ : A → ℝ → ℝ) (h f : EuclideanSpace ℝ R) :
    fleetObj lamHDV lamCRV (indepLinkRouteDelay I τ) h f =
      ∑ α, singleLinkObj lamHDV lamCRV (τ α) ((routeToLink I h).ofLp α)
        ((routeToLink I f).ofLp α) := by
  rw [indepLinkRouteDelay_def, fleetObj_depLinkRouteDelay_eq, fleetObj_indepLinkDelayVec_eq_sum]

/-- Linkwise strict convexity of `singleLinkObj` on `Set.Ici 0` implies strict convexity of the
separable link-space fleet objective on `{φ | IsNonnegFlow φ}`. -/
theorem strictConvexOn_fleetObj_indepLinkDelayVec_of_single {A : Type*} [Fintype A]
    (lamHDV lamCRV : ℝ) (τ : A → ℝ → ℝ) (η : EuclideanSpace ℝ A)
    (hsc : ∀ α, StrictConvexOn ℝ (Set.Ici 0) (singleLinkObj lamHDV lamCRV (τ α) (η.ofLp α))) :
    StrictConvexOn ℝ {φ : EuclideanSpace ℝ A | IsNonnegFlow φ}
      (fleetObj lamHDV lamCRV (indepLinkDelayVec τ) η) := by
  refine ⟨convex_setOf_isNonnegFlow A, fun φ₁ hφ₁ φ₂ hφ₂ hne a b ha hb hab ↦ ?_⟩
  have hex : ∃ α : A, φ₁.ofLp α ≠ φ₂.ofLp α := by by_contra! hall; exact hne (PiLp.ext hall)
  rcases hex with ⟨α₀, hα₀⟩
  simp only [fleetObj_indepLinkDelayVec_eq_sum, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun α _ ↦ ?_) ⟨α₀, Finset.mem_univ α₀, ?_⟩
  · simpa [smul_eq_mul] using (hsc α).convexOn.2 (hφ₁ α) (hφ₂ α) ha.le hb.le hab
  · simpa [smul_eq_mul] using (hsc α₀).2 (hφ₁ α₀) (hφ₂ α₀) hα₀ ha hb hab

/-- Translating a function convex on `Set.Ici 0` by `η ≥ 0` preserves convexity on `Set.Ici 0`. -/
theorem convexOn_comp_add_left {τ : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 0) τ) {η : ℝ}
    (hη : 0 ≤ η) : ConvexOn ℝ (Set.Ici 0) (fun φ ↦ τ (η + φ)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [show η + (a * x + b * y) = a * (η + x) + b * (η + y) by
    calc η + (a * x + b * y) = (a + b) * η + (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (η + x) + b * (η + y) := by ring]
  exact hconv.2 (add_nonneg hη hx) (add_nonneg hη hy) ha hb hab

/-- Translating a function strictly convex on `Set.Ici 0` by `η ≥ 0` preserves strict convexity on
`Set.Ici 0`. -/
theorem strictConvexOn_comp_add_left {τ : ℝ → ℝ} (hconv : StrictConvexOn ℝ (Set.Ici 0) τ)
    {η : ℝ} (hη : 0 ≤ η) : StrictConvexOn ℝ (Set.Ici 0) (fun φ ↦ τ (η + φ)) := by
  refine ⟨convex_Ici 0, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [show η + (a * x + b * y) = a * (η + x) + b * (η + y) by
    calc η + (a * x + b * y) = (a + b) * η + (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (η + x) + b * (η + y) := by ring]
  exact hconv.2 (add_nonneg hη hx) (add_nonneg hη hy) (fun h ↦ hne (add_left_cancel h)) ha hb hab

private theorem mul_diff_identity {a b x y tx ty : ℝ} (hab : a + b = 1) :
    a * (x * tx) + b * (y * ty) - (a * x + b * y) * (a * tx + b * ty) =
      a * b * (y - x) * (ty - tx) := by
  calc a * (x * tx) + b * (y * ty) - (a * x + b * y) * (a * tx + b * ty) =
        a * (a + b) * (x * tx) + b * (a + b) * (y * ty) - (a * x + b * y) * (a * tx + b * ty) := by
          rw [hab, mul_one, mul_one]
    _ = a * b * (y - x) * (ty - tx) := by ring

/-- Derivative-free algebraic convexity: if `τ` is monotone and convex on `Set.Ici 0` and
`0 ≤ η`, then `φ ↦ φ * τ (η + φ)` is convex on `Set.Ici 0`. -/
theorem convexOn_mul_comp_add_left {τ : ℝ → ℝ} (hmono : MonotoneOn τ (Set.Ici 0))
    (hconv : ConvexOn ℝ (Set.Ici 0) τ) {η : ℝ} (hη : 0 ≤ η) :
    ConvexOn ℝ (Set.Ici 0) (fun φ ↦ φ * τ (η + φ)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hτ_le : τ (η + (a * x + b * y)) ≤ a * τ (η + x) + b * τ (η + y) := by
    simpa [smul_eq_mul] using (convexOn_comp_add_left hconv hη).2 hx hy ha hb hab
  have h1 := mul_le_mul_of_nonneg_left hτ_le (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))
  have hord : 0 ≤ (y - x) * (τ (η + y) - τ (η + x)) := by
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg (sub_nonneg.mpr hxy)
        (sub_nonneg.mpr (hmono (add_nonneg hη hx) (add_nonneg hη hy) (by linarith)))
    · rw [show (y - x) * (τ (η + y) - τ (η + x)) = (x - y) * (τ (η + x) - τ (η + y)) by ring]
      exact mul_nonneg (sub_nonneg.mpr hyx)
        (sub_nonneg.mpr (hmono (add_nonneg hη hy) (add_nonneg hη hx) (by linarith)))
  have h2 : 0 ≤ a * (x * τ (η + x)) + b * (y * τ (η + y)) -
      (a * x + b * y) * (a * τ (η + x) + b * τ (η + y)) := by
    rw [mul_diff_identity hab, mul_assoc]; exact mul_nonneg (mul_nonneg ha hb) hord
  linarith

/-- Derivative-free algebraic strict convexity: if `τ` is strictly monotone and convex on
`Set.Ici 0` and `0 ≤ η`, then `φ ↦ φ * τ (η + φ)` is strictly convex on `Set.Ici 0`. -/
theorem strictConvexOn_mul_comp_add_left {τ : ℝ → ℝ} (hmono : StrictMonoOn τ (Set.Ici 0))
    (hconv : ConvexOn ℝ (Set.Ici 0) τ) {η : ℝ} (hη : 0 ≤ η) :
    StrictConvexOn ℝ (Set.Ici 0) (fun φ ↦ φ * τ (η + φ)) := by
  refine ⟨convex_Ici 0, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hτ_le : τ (η + (a * x + b * y)) ≤ a * τ (η + x) + b * τ (η + y) := by
    simpa [smul_eq_mul] using (convexOn_comp_add_left hconv hη).2 hx hy ha.le hb.le hab
  have h1 :=
    mul_le_mul_of_nonneg_left hτ_le (add_nonneg (mul_nonneg ha.le hx) (mul_nonneg hb.le hy))
  have hord : 0 < (y - x) * (τ (η + y) - τ (η + x)) := by
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · exact mul_pos (sub_pos.mpr hxy)
        (sub_pos.mpr (hmono (add_nonneg hη hx) (add_nonneg hη hy) (by linarith)))
    · rw [show (y - x) * (τ (η + y) - τ (η + x)) = (x - y) * (τ (η + x) - τ (η + y)) by ring]
      exact mul_pos (sub_pos.mpr hyx)
        (sub_pos.mpr (hmono (add_nonneg hη hy) (add_nonneg hη hx) (by linarith)))
  have h2 : 0 < a * (x * τ (η + x)) + b * (y * τ (η + y)) -
      (a * x + b * y) * (a * τ (η + x) + b * τ (η + y)) := by
    rw [mul_diff_identity hab, mul_assoc]; exact mul_pos (mul_pos ha hb) hord
  linarith

/-- Convexity of `singleLinkObj lamHDV lamCRV τ η` on `Set.Ici 0` for `0 ≤ lamHDV`,
`0 ≤ lamCRV`, `0 ≤ η`, and monotone convex `τ` on `Set.Ici 0`. -/
theorem convexOn_singleLinkObj {lamHDV lamCRV η : ℝ} (hHDV : 0 ≤ lamHDV) (hCRV : 0 ≤ lamCRV)
    (hη : 0 ≤ η) {τ : ℝ → ℝ} (hmono : MonotoneOn τ (Set.Ici 0))
    (hconv : ConvexOn ℝ (Set.Ici 0) τ) :
    ConvexOn ℝ (Set.Ici 0) (singleLinkObj lamHDV lamCRV τ η) := by
  rw [show singleLinkObj lamHDV lamCRV τ η =
      fun φ ↦ (lamHDV * η) * τ (η + φ) + lamCRV * (φ * τ (η + φ)) by
    ext φ; rw [singleLinkObj_def]; ring]
  exact ((convexOn_comp_add_left hconv hη).smul (mul_nonneg hHDV hη)).add
    ((convexOn_mul_comp_add_left hmono hconv hη).smul hCRV)

/-- Strict convexity of `singleLinkObj lamHDV lamCRV τ η` on `Set.Ici 0` for `0 ≤ lamHDV`,
`0 < lamCRV`, `0 ≤ η`, and strictly monotone convex `τ` on `Set.Ici 0`. -/
theorem strictConvexOn_singleLinkObj_of_lamCRV_pos {lamHDV lamCRV η : ℝ} (hHDV : 0 ≤ lamHDV)
    (hCRV : 0 < lamCRV) (hη : 0 ≤ η) {τ : ℝ → ℝ} (hmono : StrictMonoOn τ (Set.Ici 0))
    (hconv : ConvexOn ℝ (Set.Ici 0) τ) :
    StrictConvexOn ℝ (Set.Ici 0) (singleLinkObj lamHDV lamCRV τ η) := by
  rw [show singleLinkObj lamHDV lamCRV τ η =
      fun φ ↦ (lamHDV * η) * τ (η + φ) + lamCRV * (φ * τ (η + φ)) by
    ext φ; rw [singleLinkObj_def]; ring]
  exact ((convexOn_comp_add_left hconv hη).smul (mul_nonneg hHDV hη)).add_strictConvexOn
    (strictConvexOn_const_mul hCRV (strictConvexOn_mul_comp_add_left hmono hconv hη))

/-- Strict convexity of `singleLinkObj lamHDV 0 τ η` on `Set.Ici 0` when `0 < lamHDV`, `0 < η`,
and `τ` is strictly convex on `Set.Ici 0`. -/
theorem strictConvexOn_singleLinkObj_altruistic {lamHDV η : ℝ} (hHDV : 0 < lamHDV) (hη : 0 < η)
    {τ : ℝ → ℝ} (hconv : StrictConvexOn ℝ (Set.Ici 0) τ) :
    StrictConvexOn ℝ (Set.Ici 0) (singleLinkObj lamHDV 0 τ η) := by
  rw [show singleLinkObj lamHDV 0 τ η = fun φ ↦ (lamHDV * η) * τ (η + φ) by
    ext φ; simp [singleLinkObj_def]]
  exact strictConvexOn_const_mul (mul_pos hHDV hη) (strictConvexOn_comp_add_left hconv hη.le)

/-- Concavity of `singleLinkObj lamHDV lamCRV τ η` on `Set.Ici 0` for `lamHDV ≤ 0`, `lamCRV ≤ 0`,
`0 ≤ η`, and monotone convex `τ` on `Set.Ici 0`. -/
theorem concaveOn_singleLinkObj {lamHDV lamCRV η : ℝ} (hHDV : lamHDV ≤ 0) (hCRV : lamCRV ≤ 0)
    (hη : 0 ≤ η) {τ : ℝ → ℝ} (hmono : MonotoneOn τ (Set.Ici 0))
    (hconv : ConvexOn ℝ (Set.Ici 0) τ) :
    ConcaveOn ℝ (Set.Ici 0) (singleLinkObj lamHDV lamCRV τ η) := by
  rw [← neg_convexOn_iff,
    show -singleLinkObj lamHDV lamCRV τ η = singleLinkObj (-lamHDV) (-lamCRV) τ η by ext φ; simp]
  exact convexOn_singleLinkObj (neg_nonneg.mpr hHDV) (neg_nonneg.mpr hCRV) hη hmono hconv

/-- Convexity of the separable link-space fleet objective on `{φ | IsNonnegFlow φ}` when
`IsNonnegFlow η`, `0 ≤ lamHDV`, `0 ≤ lamCRV`, and each `τ α` is monotone and convex on
`Set.Ici 0`. -/
theorem convexOn_fleetObj_indepLinkDelayVec {A : Type*} [Fintype A]
    {lamHDV lamCRV : ℝ} (hHDV : 0 ≤ lamHDV) (hCRV : 0 ≤ lamCRV)
    {τ : A → ℝ → ℝ} (hmono : ∀ α, MonotoneOn (τ α) (Set.Ici 0))
    (hconv : ∀ α, ConvexOn ℝ (Set.Ici 0) (τ α))
    {η : EuclideanSpace ℝ A} (hη : IsNonnegFlow η) :
    ConvexOn ℝ {φ : EuclideanSpace ℝ A | IsNonnegFlow φ}
      (fleetObj lamHDV lamCRV (indepLinkDelayVec τ) η) := by
  refine ⟨convex_setOf_isNonnegFlow A, fun φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab ↦ ?_⟩
  simp only [fleetObj_indepLinkDelayVec_eq_sum, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun α _ ↦ by
    simpa [smul_eq_mul] using
      (convexOn_singleLinkObj hHDV hCRV (hη α) (hmono α) (hconv α)).2 (hφ₁ α) (hφ₂ α) ha hb hab

/-- Strict convexity of the separable link-space fleet objective on `{φ | IsNonnegFlow φ}` when
`IsNonnegFlow η`, `0 ≤ lamHDV`, `0 < lamCRV`, and each `τ α` is strictly monotone and convex on
`Set.Ici 0`. -/
theorem strictConvexOn_fleetObj_indepLinkDelayVec {A : Type*} [Fintype A]
    {lamHDV lamCRV : ℝ} (hHDV : 0 ≤ lamHDV) (hCRV : 0 < lamCRV)
    {τ : A → ℝ → ℝ} (hmono : ∀ α, StrictMonoOn (τ α) (Set.Ici 0))
    (hconv : ∀ α, ConvexOn ℝ (Set.Ici 0) (τ α))
    {η : EuclideanSpace ℝ A} (hη : IsNonnegFlow η) :
    StrictConvexOn ℝ {φ : EuclideanSpace ℝ A | IsNonnegFlow φ}
      (fleetObj lamHDV lamCRV (indepLinkDelayVec τ) η) :=
  strictConvexOn_fleetObj_indepLinkDelayVec_of_single lamHDV lamCRV τ η fun α ↦
    strictConvexOn_singleLinkObj_of_lamCRV_pos hHDV hCRV (hη α) (hmono α) (hconv α)

/-- Strict convexity of the altruistic link-space fleet objective (`lamCRV = 0`, `0 < lamHDV`) on
`{φ | IsNonnegFlow φ}` when every link has `0 < η.ofLp α` and strictly convex `τ α`. -/
theorem strictConvexOn_fleetObj_altruistic_of_pos {A : Type*} [Fintype A]
    {lamHDV : ℝ} (hHDV : 0 < lamHDV)
    {τ : A → ℝ → ℝ} (hconv : ∀ α, StrictConvexOn ℝ (Set.Ici 0) (τ α))
    {η : EuclideanSpace ℝ A} (hη : ∀ α, 0 < η.ofLp α) :
    StrictConvexOn ℝ {φ : EuclideanSpace ℝ A | IsNonnegFlow φ}
      (fleetObj lamHDV 0 (indepLinkDelayVec τ) η) :=
  strictConvexOn_fleetObj_indepLinkDelayVec_of_single lamHDV 0 τ η fun α ↦
    strictConvexOn_singleLinkObj_altruistic hHDV (hη α) (hconv α)

/-- Uniqueness of optimal fleet link flow from strict convexity and continuity on
`feasibleLinkFlows I qCRV` when `[Nonempty R]` and `0 ≤ qCRV`. -/
theorem existsUnique_mem_linkFleetAssign_of_strictConvexOn {R A : Type*} [Fintype R] [Fintype A]
    [Nonempty R] (I : Matrix R A ℝ) {lamHDV lamCRV qCRV : ℝ} (hq : 0 ≤ qCRV)
    {τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A} {η : EuclideanSpace ℝ A}
    (hcont : ContinuousOn (fleetObj lamHDV lamCRV τ η) (feasibleLinkFlows I qCRV))
    (hconv : StrictConvexOn ℝ (feasibleLinkFlows I qCRV) (fleetObj lamHDV lamCRV τ η)) :
    ∃! φ, φ ∈ linkFleetAssign I lamHDV lamCRV qCRV τ η := by
  obtain ⟨φ, hφ, hmin⟩ := (isCompact_feasibleLinkFlows I qCRV).exists_isMinOn
    ((feasibleLinkFlows_nonempty_iff I qCRV).mpr hq) hcont
  refine ⟨φ, ⟨hφ, hmin⟩, fun φ' hφ' ↦ ?_⟩
  by_contra hne
  let m : EuclideanSpace ℝ A := (1 / 2 : ℝ) • φ + (1 / 2 : ℝ) • φ'
  have hm : m ∈ feasibleLinkFlows I qCRV :=
    convex_feasibleLinkFlows I qCRV hφ hφ'.1 (by positivity) (by positivity) (by norm_num)
  have hlt := hconv.2 hφ hφ'.1 (Ne.symm hne)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hlt
  linarith [isMinOn_iff.mp hmin m hm, isMinOn_iff.mp hφ'.2 m hm]

/-- Repaired uniqueness for independent links when `0 ≤ lamHDV` and `0 < lamCRV`. -/
theorem existsUnique_mem_linkFleetAssign_indepLinkDelayVec {R A : Type*} [Fintype R] [Fintype A]
    [Nonempty R] {I : Matrix R A ℝ} (hI : IsIncidenceMatrix I)
    {lamHDV lamCRV qCRV : ℝ} (hHDV : 0 ≤ lamHDV) (hCRV : 0 < lamCRV) (hq : 0 ≤ qCRV)
    {τ : A → ℝ → ℝ}
    (hτ : ∀ α, ContinuousOn (τ α) (Set.Ici 0) ∧
      StrictMonoOn (τ α) (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) (τ α))
    {η : EuclideanSpace ℝ A} (hη : IsNonnegFlow η) :
    ∃! φ, φ ∈ linkFleetAssign I lamHDV lamCRV qCRV (indepLinkDelayVec τ) η := by
  have hsub : feasibleLinkFlows I qCRV ⊆ {φ : EuclideanSpace ℝ A | IsNonnegFlow φ} :=
    fun _ hφ ↦ hI.isNonnegFlow_of_mem_feasibleLinkFlows hφ
  exact existsUnique_mem_linkFleetAssign_of_strictConvexOn I hq
    ((continuousOn_fleetObj_indepLinkDelayVec lamHDV lamCRV (fun α ↦ (hτ α).1) hη).mono hsub)
    ((strictConvexOn_fleetObj_indepLinkDelayVec hHDV hCRV
      (fun α ↦ (hτ α).2.1) (fun α ↦ (hτ α).2.2) hη).subset hsub (convex_feasibleLinkFlows I qCRV))

/-- Singleton formulation of optimal link-flow uniqueness when `0 ≤ lamHDV` and `0 < lamCRV`. -/
theorem exists_linkFleetAssign_indepLinkDelayVec_eq_singleton {R A : Type*} [Fintype R] [Fintype A]
    [Nonempty R] {I : Matrix R A ℝ} (hI : IsIncidenceMatrix I)
    {lamHDV lamCRV qCRV : ℝ} (hHDV : 0 ≤ lamHDV) (hCRV : 0 < lamCRV) (hq : 0 ≤ qCRV)
    {τ : A → ℝ → ℝ}
    (hτ : ∀ α, ContinuousOn (τ α) (Set.Ici 0) ∧
      StrictMonoOn (τ α) (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) (τ α))
    {η : EuclideanSpace ℝ A} (hη : IsNonnegFlow η) :
    ∃ φ, linkFleetAssign I lamHDV lamCRV qCRV (indepLinkDelayVec τ) η = {φ} := by
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_mem_linkFleetAssign_indepLinkDelayVec hI hHDV hCRV hq hτ hη
  exact ⟨φ, Set.eq_singleton_iff_unique_mem.mpr ⟨hφ, huniq⟩⟩

/-- Repaired uniqueness in the altruistic case (`lamCRV = 0`, `0 < lamHDV`) under strictly positive
HDV link flows `0 < η.ofLp α` and strictly convex link delays `τ α`. -/
theorem existsUnique_mem_linkFleetAssign_altruistic {R A : Type*} [Fintype R] [Fintype A]
    [Nonempty R] {I : Matrix R A ℝ} (hI : IsIncidenceMatrix I)
    {lamHDV qCRV : ℝ} (hHDV : 0 < lamHDV) (hq : 0 ≤ qCRV)
    {τ : A → ℝ → ℝ}
    (hτ : ∀ α, ContinuousOn (τ α) (Set.Ici 0) ∧ StrictConvexOn ℝ (Set.Ici 0) (τ α))
    {η : EuclideanSpace ℝ A} (hη : ∀ α, 0 < η.ofLp α) :
    ∃! φ, φ ∈ linkFleetAssign I lamHDV 0 qCRV (indepLinkDelayVec τ) η := by
  have hsub : feasibleLinkFlows I qCRV ⊆ {φ : EuclideanSpace ℝ A | IsNonnegFlow φ} :=
    fun _ hφ ↦ hI.isNonnegFlow_of_mem_feasibleLinkFlows hφ
  exact existsUnique_mem_linkFleetAssign_of_strictConvexOn I hq
    ((continuousOn_fleetObj_indepLinkDelayVec lamHDV 0 (fun α ↦ (hτ α).1)
      (isNonnegFlow_iff.mpr fun α ↦ (hη α).le)).mono hsub)
    ((strictConvexOn_fleetObj_altruistic_of_pos hHDV (fun α ↦ (hτ α).2) hη).subset
      hsub (convex_feasibleLinkFlows I qCRV))

/-- Singleton formulation of altruistic link-flow uniqueness under strictly positive HDV link flows
and strictly convex link delays. -/
theorem exists_linkFleetAssign_altruistic_eq_singleton {R A : Type*} [Fintype R] [Fintype A]
    [Nonempty R] {I : Matrix R A ℝ} (hI : IsIncidenceMatrix I)
    {lamHDV qCRV : ℝ} (hHDV : 0 < lamHDV) (hq : 0 ≤ qCRV)
    {τ : A → ℝ → ℝ}
    (hτ : ∀ α, ContinuousOn (τ α) (Set.Ici 0) ∧ StrictConvexOn ℝ (Set.Ici 0) (τ α))
    {η : EuclideanSpace ℝ A} (hη : ∀ α, 0 < η.ofLp α) :
    ∃ φ, linkFleetAssign I lamHDV 0 qCRV (indepLinkDelayVec τ) η = {φ} := by
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_mem_linkFleetAssign_altruistic hI hHDV hq hτ hη
  exact ⟨φ, Set.eq_singleton_iff_unique_mem.mpr ⟨hφ, huniq⟩⟩

/-- Concavity of the separable link-space fleet objective on `{φ | IsNonnegFlow φ}` when
`IsNonnegFlow η`, `lamHDV ≤ 0`, `lamCRV ≤ 0`, and each `τ α` is monotone and convex on
`Set.Ici 0`. -/
theorem concaveOn_fleetObj_indepLinkDelayVec {A : Type*} [Fintype A]
    {lamHDV lamCRV : ℝ} (hHDV : lamHDV ≤ 0) (hCRV : lamCRV ≤ 0)
    {τ : A → ℝ → ℝ} (hmono : ∀ α, MonotoneOn (τ α) (Set.Ici 0))
    (hconv : ∀ α, ConvexOn ℝ (Set.Ici 0) (τ α))
    {η : EuclideanSpace ℝ A} (hη : IsNonnegFlow η) :
    ConcaveOn ℝ {φ : EuclideanSpace ℝ A | IsNonnegFlow φ}
      (fleetObj lamHDV lamCRV (indepLinkDelayVec τ) η) := by
  rw [← neg_convexOn_iff, show -fleetObj lamHDV lamCRV (indepLinkDelayVec τ) η =
      fleetObj (-lamHDV) (-lamCRV) (indepLinkDelayVec τ) η by ext φ; simp]
  exact convexOn_fleetObj_indepLinkDelayVec (neg_nonneg.mpr hHDV) (neg_nonneg.mpr hCRV)
    hmono hconv hη

/-- Strict concavity of the separable link-space fleet objective on `{φ | IsNonnegFlow φ}` when
`IsNonnegFlow η`, `lamHDV ≤ 0`, `lamCRV < 0`, and each `τ α` is strictly monotone and convex on
`Set.Ici 0`. -/
theorem strictConcaveOn_fleetObj_indepLinkDelayVec {A : Type*} [Fintype A]
    {lamHDV lamCRV : ℝ} (hHDV : lamHDV ≤ 0) (hCRV : lamCRV < 0)
    {τ : A → ℝ → ℝ} (hmono : ∀ α, StrictMonoOn (τ α) (Set.Ici 0))
    (hconv : ∀ α, ConvexOn ℝ (Set.Ici 0) (τ α))
    {η : EuclideanSpace ℝ A} (hη : IsNonnegFlow η) :
    StrictConcaveOn ℝ {φ : EuclideanSpace ℝ A | IsNonnegFlow φ}
      (fleetObj lamHDV lamCRV (indepLinkDelayVec τ) η) := by
  rw [show fleetObj lamHDV lamCRV (indepLinkDelayVec τ) η =
      -fleetObj (-lamHDV) (-lamCRV) (indepLinkDelayVec τ) η by ext φ; simp]
  exact (strictConvexOn_fleetObj_indepLinkDelayVec (neg_nonneg.mpr hHDV) (neg_pos.mpr hCRV)
    hmono hconv hη).neg

/-- Boundary counterexample at `(lamHDV, lamCRV) = (1, 0)` with two zero-HDV links on `Fin 3` and
smooth, strictly increasing, strictly convex polynomial delays `τ α x = 1 + x + x ^ 2`. -/
theorem altruistic_linkFleetAssign_nonunique_zero_hdv :
    let I : Matrix (Fin 3) (Fin 3) ℝ := 1
    let τ : Fin 3 → ℝ → ℝ := fun _ x ↦ 1 + x + x ^ 2
    let h : EuclideanSpace ℝ (Fin 3) := vec3 0 0 40
    let η : EuclideanSpace ℝ (Fin 3) := routeToLink I h
    IsIncidenceMatrix I ∧ h ∈ feasibleFlows (Fin 3) 40 ∧
      (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 + 0 ∧
      (∀ α, ContDiff ℝ 1 (τ α) ∧
        StrictMonoOn (τ α) (Set.Ici 0) ∧ StrictConvexOn ℝ (Set.Ici 0) (τ α)) ∧
      vec3 30 0 0 ∈ linkFleetAssign I 1 0 30 (indepLinkDelayVec τ) η ∧
      vec3 0 30 0 ∈ linkFleetAssign I 1 0 30 (indepLinkDelayVec τ) η ∧
      vec3 30 0 0 ≠ vec3 0 30 0 := by
  intro I τ h η
  have hτ_reg : ∀ α, ContDiff ℝ 1 (τ α) ∧
      StrictMonoOn (τ α) (Set.Ici 0) ∧ StrictConvexOn ℝ (Set.Ici 0) (τ α) := fun α ↦ by
    refine ⟨(contDiff_const.add contDiff_id).add (contDiff_id.pow 2),
      fun x hx y hy hxy ↦ by simp only [mem_Ici] at hx hy; dsimp [τ]; nlinarith,
      strictConvexOn_of_deriv2_pos' (convex_Ici 0)
        ((continuous_const.add continuous_id).add (continuous_pow 2)).continuousOn fun x _ ↦ ?_⟩
    have hd1 : deriv (τ α) = fun z : ℝ ↦ 1 + 2 * z := funext fun z ↦
      (((hasDerivAt_id z).const_add 1).add (by simpa [pow_one] using hasDerivAt_pow 2 z)).deriv
    have hd2 : HasDerivAt (deriv (τ α)) 2 x := by
      rw [hd1]; simpa using ((hasDerivAt_id x).const_mul 2).const_add 1
    change 0 < deriv (deriv (τ α)) x; rw [hd2.deriv]; norm_num
  have hmin_val : ∀ φ ∈ feasibleFlows (Fin 3) 30,
      40 * (1 + 40 + 40 ^ 2) ≤ fleetObj 1 0 (indepLinkDelayVec τ) η φ := fun φ hφ ↦ by
    have hφ2 : 0 ≤ φ.ofLp 2 := hφ.1 2
    simp only [fleetObj_indepLinkDelayVec_eq_sum, Fin.sum_univ_three, singleLinkObj_def, η, I,
      routeToLink_one, h, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two, τ]
    nlinarith
  refine ⟨isIncidenceMatrix_one, by rw [mem_feasibleFlows_vec3_iff]; norm_num,
    by norm_num, by norm_num, by norm_num, hτ_reg, ?_, ?_, by simp⟩
  · rw [linkFleetAssign_one, mem_routeFleetAssign_iff_forall]
    refine ⟨by rw [mem_feasibleFlows_vec3_iff]; norm_num, fun φ hφ ↦ ?_⟩
    simpa [fleetObj_indepLinkDelayVec_eq_sum, Fin.sum_univ_three, singleLinkObj_def, η, I, h, τ]
      using hmin_val φ hφ
  · rw [linkFleetAssign_one, mem_routeFleetAssign_iff_forall]
    refine ⟨by rw [mem_feasibleFlows_vec3_iff]; norm_num, fun φ hφ ↦ ?_⟩
    simpa [fleetObj_indepLinkDelayVec_eq_sum, Fin.sum_univ_three, singleLinkObj_def, η, I, h, τ]
      using hmin_val φ hφ

/-- Boundary counterexample at `(lamHDV, lamCRV) = (1, 0)` on `Fin 2` with strictly positive HDV
link flows `η = (20, 20)` and smooth, strictly increasing, convex affine delays `τ α x = 1 + x`. -/
theorem altruistic_linkFleetAssign_nonunique_affine :
    let I : Matrix (Fin 2) (Fin 2) ℝ := 1
    let τ : Fin 2 → ℝ → ℝ := fun _ x ↦ 1 + x
    let h : EuclideanSpace ℝ (Fin 2) := vec2 20 20
    let η : EuclideanSpace ℝ (Fin 2) := routeToLink I h
    IsIncidenceMatrix I ∧ h ∈ feasibleFlows (Fin 2) 40 ∧ (∀ α, 0 < η.ofLp α) ∧
      (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 + 0 ∧
      (∀ α, ContDiff ℝ 1 (τ α) ∧ StrictMono (τ α) ∧ ConvexOn ℝ (Set.Ici 0) (τ α)) ∧
      vec2 10 0 ∈ linkFleetAssign I 1 0 10 (indepLinkDelayVec τ) η ∧
      vec2 0 10 ∈ linkFleetAssign I 1 0 10 (indepLinkDelayVec τ) η ∧
      vec2 10 0 ≠ vec2 0 10 := by
  intro I τ h η
  have hpos : ∀ α, 0 < η.ofLp α := by rw [Fin.forall_fin_two]; simp [η, I, h]
  have hτ_reg : ∀ α, ContDiff ℝ 1 (τ α) ∧ StrictMono (τ α) ∧ ConvexOn ℝ (Set.Ici 0) (τ α) :=
    fun _ ↦ ⟨contDiff_const.add contDiff_id, fun x y hxy ↦ by dsimp [τ]; linarith,
      ⟨convex_Ici 0, fun x _ y _ a b _ _ hab ↦ by
        dsimp [τ]; change 1 + (a * x + b * y) ≤ a * (1 + x) + b * (1 + y); linarith⟩⟩
  have hconst : ∀ φ ∈ feasibleFlows (Fin 2) 10,
      fleetObj 1 0 (indepLinkDelayVec τ) η φ = 1040 := fun φ hφ ↦ by
    have hsum : φ.ofLp 0 + φ.ofLp 1 = 10 := by simpa [flowSum_def, Fin.sum_univ_two] using hφ.2
    simp only [fleetObj_indepLinkDelayVec_eq_sum, Fin.sum_univ_two, singleLinkObj_def, η, I,
      routeToLink_one, h, vec2_ofLp_zero, vec2_ofLp_one, τ]
    linarith
  refine ⟨isIncidenceMatrix_one, by rw [mem_feasibleFlows_vec2_iff]; norm_num, hpos,
    by norm_num, by norm_num, by norm_num, hτ_reg, ?_, ?_, by simp⟩
  · rw [linkFleetAssign_one, mem_routeFleetAssign_iff_forall]
    have hf₁ : vec2 10 0 ∈ feasibleFlows (Fin 2) 10 := by rw [mem_feasibleFlows_vec2_iff]; norm_num
    exact ⟨hf₁, fun φ hφ ↦ by rw [hconst _ hf₁, hconst _ hφ]⟩
  · rw [linkFleetAssign_one, mem_routeFleetAssign_iff_forall]
    have hf₂ : vec2 0 10 ∈ feasibleFlows (Fin 2) 10 := by rw [mem_feasibleFlows_vec2_iff]; norm_num
    exact ⟨hf₂, fun φ hφ ↦ by rw [hconst _ hf₂, hconst _ hφ]⟩

end IndependentLinkConvexity

/-! ### 3. Linearly dependent perturbations and switching discontinuity -/

section LinearDependenceAndSwitching

/-- If `I` admits a link cut `w : A → ℝ` with `∀ r, ∑ α, w α * I r α = 1`, then any kernel
direction `a` of `routeToLink I` satisfies `flowSum a = 0`. -/
theorem flowSum_eq_zero_of_routeToLink_eq_zero {R A : Type*} [Fintype R] [Fintype A]
    {I : Matrix R A ℝ} {w : A → ℝ} (hw : ∀ r, ∑ α, w α * I r α = 1)
    {a : EuclideanSpace ℝ R} (ha : routeToLink I a = 0) : flowSum a = 0 := by
  calc flowSum a = ∑ r, a.ofLp r := flowSum_def a
    _ = ∑ r, (∑ α, w α * I r α) * a.ofLp r :=
          Finset.sum_congr rfl fun r _ ↦ by rw [hw r, one_mul]
    _ = ∑ r, ∑ α, w α * (I r α * a.ofLp r) := Finset.sum_congr rfl fun r _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ ↦ by ring
    _ = ∑ α, ∑ r, w α * (I r α * a.ofLp r) := Finset.sum_comm
    _ = ∑ α, w α * (routeToLink I a).ofLp α := Finset.sum_congr rfl fun α _ ↦ by
          rw [← Finset.mul_sum, routeToLink_ofLp_apply]
    _ = 0 := by simp [ha]

/-- Perturbation under linear dependence of routes: an interior optimal route flow `f` with a
nonzero zero-sum kernel direction `a` of `routeToLink I` admits a distinct optimal route flow
`f + ε • a` with strictly positive entries for some `ε > 0`. -/
theorem exists_ne_mem_routeFleetAssign_of_routeToLink_eq_zero {R A : Type*} [Fintype R] [Fintype A]
    {I : Matrix R A ℝ} {lamHDV lamCRV qCRV : ℝ}
    {τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A} {h f a : EuclideanSpace ℝ R}
    (hf : f ∈ routeFleetAssign lamHDV lamCRV qCRV (depLinkRouteDelay I τ) h)
    (hf_pos : ∀ r, 0 < f.ofLp r) (ha_ne : a ≠ 0) (ha_ker : routeToLink I a = 0)
    (ha_sum : flowSum a = 0) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ r, 0 < (f + ε • a).ofLp r) ∧ f + ε • a ≠ f ∧
      f + ε • a ∈ routeFleetAssign lamHDV lamCRV qCRV (depLinkRouteDelay I τ) h := by
  obtain ⟨r₀, _⟩ : ∃ r₀ : R, a.ofLp r₀ ≠ 0 := by by_contra! hall; exact ha_ne (PiLp.ext hall)
  let m : ℝ := Finset.univ.inf' ⟨r₀, Finset.mem_univ r₀⟩ (fun r ↦ f.ofLp r)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff _).mpr fun r _ ↦ hf_pos r
  have ha_norm : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  let ε : ℝ := m / (2 * ‖a‖)
  have hε : 0 < ε := div_pos hm_pos (by positivity)
  have hpos_pert : ∀ r, 0 < (f + ε • a).ofLp r := fun r ↦ by
    have hfr : m ≤ f.ofLp r := Finset.inf'_le (fun r ↦ f.ofLp r) (Finset.mem_univ r)
    have har : |a.ofLp r| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a r
    have hbound : -(ε * |a.ofLp r|) ≤ ε * a.ofLp r := by nlinarith [neg_abs_le (a.ofLp r)]
    have hsmall : ε * |a.ofLp r| ≤ m / 2 :=
      (mul_le_mul_of_nonneg_left har hε.le).trans_eq (by dsimp [ε]; field_simp)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
  have hne : f + ε • a ≠ f := fun heq ↦
    ha_ne ((smul_eq_zero.mp (add_eq_left.mp heq)).resolve_left hε.ne')
  have hfeas : f + ε • a ∈ feasibleFlows R qCRV :=
    ⟨isNonnegFlow_iff.mpr fun r ↦ (hpos_pert r).le,
      by rw [flowSum_add, flowSum_smul, hf.1.2, ha_sum, mul_zero, add_zero]⟩
  have hlink : routeToLink I (f + ε • a) = routeToLink I f := by
    rw [map_add, map_smul, ha_ker, smul_zero, add_zero]
  have hmin : IsMinOn (fleetObj lamHDV lamCRV (depLinkRouteDelay I τ) h)
      (feasibleFlows R qCRV) (f + ε • a) := by
    rw [isMinOn_iff]; intro f' hf'
    rw [fleetObj_depLinkRouteDelay_eq, hlink, ← fleetObj_depLinkRouteDelay_eq]
    exact isMinOn_iff.mp hf.2 f' hf'
  exact ⟨ε, hε, hpos_pert, hne, mem_routeFleetAssign_iff.mpr ⟨hfeas, hmin⟩⟩

/-- Three-route, two-link `{0, 1}` incidence matrix where routes `0` and `1` traverse single links
`0` and `1`, and route `2` traverses both links `{0, 1}`. -/
def triangleIncidence : Matrix (Fin 3) (Fin 2) ℝ := ![![1, 0], ![0, 1], ![1, 1]]

/-- Defining formula for `triangleIncidence`. -/
theorem triangleIncidence_def :
    triangleIncidence = ![![(1 : ℝ), 0], ![0, 1], ![1, 1]] := rfl

/-- Three-route, two-link counterexample (`triangleIncidence`) with nonempty linearly dependent
routes in which no nonzero kernel direction of `routeToLink triangleIncidence` has zero coordinate
sum and the selfish route fleet assignment at zero HDV flow under smooth strictly increasing
strictly convex delays `1 + x ^ 2` is the singleton `{vec3 5 5 0}`. -/
theorem triangle_dependent_routes_singleton_assign :
    IsIncidenceMatrix triangleIncidence ∧
      (∀ r : Fin 3, ∃ α : Fin 2, triangleIncidence r α = 1) ∧
      (∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧ routeToLink triangleIncidence v = 0) ∧
      (∀ a : EuclideanSpace ℝ (Fin 3),
        routeToLink triangleIncidence a = 0 → flowSum a = 0 → a = 0) ∧
      routeFleetAssign 0 1 10
          (indepLinkRouteDelay triangleIncidence (fun _ x ↦ 1 + x ^ 2)) 0 =
        {vec3 5 5 0} := by
  have hI : IsIncidenceMatrix triangleIncidence := by
    rw [isIncidenceMatrix_iff]
    intro r α; fin_cases r <;> fin_cases α <;> simp [triangleIncidence_def]
  have hnonempty : ∀ r : Fin 3, ∃ α : Fin 2, triangleIncidence r α = 1 := fun r ↦ by
    fin_cases r
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  have hdep : ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧ routeToLink triangleIncidence v = 0 := by
    refine ⟨vec3 1 1 (-1), fun hv ↦ ?_, ?_⟩
    · have h0 := congrArg (fun u ↦ u.ofLp 0) hv; simp at h0
    · ext α
      rw [routeToLink_ofLp_apply, Fin.sum_univ_three]
      fin_cases α <;> simp [triangleIncidence_def]
  have hker : ∀ a : EuclideanSpace ℝ (Fin 3),
      routeToLink triangleIncidence a = 0 → flowSum a = 0 → a = 0 := fun a ha hsum ↦ by
    have h0 : a.ofLp 0 + a.ofLp 2 = 0 := by
      have hα := congrArg (fun u ↦ u.ofLp 0) ha
      rw [routeToLink_ofLp_apply, Fin.sum_univ_three] at hα
      simpa [triangleIncidence_def] using hα
    have h1 : a.ofLp 1 + a.ofLp 2 = 0 := by
      have hα := congrArg (fun u ↦ u.ofLp 1) ha
      rw [routeToLink_ofLp_apply, Fin.sum_univ_three] at hα
      simpa [triangleIncidence_def] using hα
    have hs : a.ofLp 0 + a.ofLp 1 + a.ofLp 2 = 0 := by
      simpa [flowSum_def, Fin.sum_univ_three] using hsum
    ext r; fin_cases r <;> simp <;> linarith
  have hsing : routeFleetAssign 0 1 10
      (indepLinkRouteDelay triangleIncidence (fun _ x ↦ 1 + x ^ 2)) 0 = {vec3 5 5 0} := by
    rw [← restrictedRouteFleetAssign_feasibleFlows]
    refine restrictedRouteFleetAssign_eq_singleton_of_strict
      (by rw [mem_feasibleFlows_vec3_iff]; norm_num) fun f hf hne ↦ ?_
    have hf0 : 0 ≤ f.ofLp 0 := hf.1 0
    have hf1 : 0 ≤ f.ofLp 1 := hf.1 1
    have hf2 : 0 ≤ f.ofLp 2 := hf.1 2
    have hsum : f.ofLp 0 + f.ofLp 1 + f.ofLp 2 = 10 := by
      simpa [flowSum_def, Fin.sum_univ_three] using hf.2
    have hobj : ∀ g : EuclideanSpace ℝ (Fin 3),
        fleetObj 0 1 (indepLinkRouteDelay triangleIncidence (fun _ x ↦ 1 + x ^ 2)) 0 g =
          (g.ofLp 0 + g.ofLp 2) * (1 + (g.ofLp 0 + g.ofLp 2) ^ 2) +
            (g.ofLp 1 + g.ofLp 2) * (1 + (g.ofLp 1 + g.ofLp 2) ^ 2) := fun g ↦ by
      rw [fleetObj_indepLinkRouteDelay_eq_sum, Fin.sum_univ_two]
      simp only [singleLinkObj_def]
      simp only [routeToLink_ofLp_apply, Fin.sum_univ_three]
      simp [triangleIncidence_def]
    rw [hobj (vec3 5 5 0), hobj f]
    simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]
    have hf1_eq : f.ofLp 1 = 10 - f.ofLp 0 - f.ofLp 2 := by linarith
    have hid : (f.ofLp 0 + f.ofLp 2) * (1 + (f.ofLp 0 + f.ofLp 2) ^ 2) +
        (f.ofLp 1 + f.ofLp 2) * (1 + (f.ofLp 1 + f.ofLp 2) ^ 2) -
          ((5 + 0) * (1 + (5 + 0) ^ 2) + (5 + 0) * (1 + (5 + 0) ^ 2)) =
        76 * f.ofLp 2 + (15 / 2 : ℝ) * f.ofLp 2 ^ 2 + (1 / 4 : ℝ) * f.ofLp 2 ^ 3 +
          ((15 / 2 : ℝ) + (3 / 4 : ℝ) * f.ofLp 2) * (f.ofLp 0 - f.ofLp 1) ^ 2 := by
      rw [hf1_eq]; ring
    have hpos : 0 < 76 * f.ofLp 2 + (15 / 2 : ℝ) * f.ofLp 2 ^ 2 + (1 / 4 : ℝ) * f.ofLp 2 ^ 3 +
        ((15 / 2 : ℝ) + (3 / 4 : ℝ) * f.ofLp 2) * (f.ofLp 0 - f.ofLp 1) ^ 2 := by
      rcases eq_or_lt_of_le hf2 with hf2_zero | hf2_pos
      · have hdiff_ne : f.ofLp 0 - f.ofLp 1 ≠ 0 := fun hd ↦ hne <| by
          ext r; fin_cases r <;> simp <;> linarith
        have hsq_pos : 0 < (f.ofLp 0 - f.ofLp 1) ^ 2 := sq_pos_of_ne_zero hdiff_ne
        rw [← hf2_zero]; linarith
      · have hnonneg : 0 ≤ (15 / 2 : ℝ) * f.ofLp 2 ^ 2 + (1 / 4 : ℝ) * f.ofLp 2 ^ 3 +
            ((15 / 2 : ℝ) + (3 / 4 : ℝ) * f.ofLp 2) * (f.ofLp 0 - f.ofLp 1) ^ 2 := by positivity
        linarith
    linarith
  exact ⟨hI, hnonempty, hdep, hker, hsing⟩

private lemma convex_shift_diff_le {t : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 0) t)
    {a b x : ℝ} (hb : 0 ≤ b) (hba : b < a) (hx0 : 0 ≤ x) (hx50 : x < 50) :
    t (b + (50 - x)) - t b ≤ t (a + 50) - t (a + x) := by
  set L : ℝ := a + 50 - b
  have hL : 0 < L := by dsimp [L]; linarith
  have hw1 : 0 ≤ (50 - x) / L := div_nonneg (by linarith) hL.le
  have hw2 : 0 ≤ (a + x - b) / L := div_nonneg (by linarith) hL.le
  have hsum : (50 - x) / L + (a + x - b) / L = 1 := by
    rw [← add_div, div_eq_one_iff_eq hL.ne']; dsimp [L]; ring
  have hsum' : (a + x - b) / L + (50 - x) / L = 1 := by linarith
  have hne : L ≠ 0 := hL.ne'
  have hb_comb : ((a + x - b) / L) * b + ((50 - x) / L) * (a + 50) = b + (50 - x) := by
    field_simp [hne]; dsimp [L]; ring
  have ha_comb : ((50 - x) / L) * b + ((a + x - b) / L) * (a + 50) = a + x := by
    field_simp [hne]; dsimp [L]; ring
  have hc1 := hconv.2 (mem_Ici.mpr hb) (mem_Ici.mpr (by linarith : 0 ≤ a + 50)) hw2 hw1 hsum'
  have hc2 := hconv.2 (mem_Ici.mpr hb) (mem_Ici.mpr (by linarith : 0 ≤ a + 50)) hw1 hw2 hsum
  simp only [smul_eq_mul] at hc1 hc2
  rw [hb_comb] at hc1; rw [ha_comb] at hc2
  have hadd : t (b + (50 - x)) + t (a + x) ≤
      ((a + x - b) / L + (50 - x) / L) * t b +
        ((50 - x) / L + (a + x - b) / L) * t (a + 50) := by linarith
  rw [hsum, hsum', one_mul, one_mul] at hadd
  linarith

private lemma malicious_strict_lt_of_lt {t : ℝ → ℝ}
    (hmono : StrictMonoOn t (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) t)
    {a b x : ℝ} (hb : 0 ≤ b) (hba : b < a) (hx0 : 0 ≤ x) (hx50 : x < 50) :
    fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 a b) (vec2 50 0) <
      fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 a b) (vec2 x (50 - x)) := by
  simp only [fleetObj_indepLinkDelayVec_eq_sum, Fin.sum_univ_two, singleLinkObj_def,
    vec2_ofLp_zero, vec2_ofLp_one, mul_zero, add_zero, neg_mul, one_mul]
  have hdiff := convex_shift_diff_le hconv hb hba hx0 hx50
  have hmono_b : 0 < t (b + (50 - x)) - t b :=
    sub_pos.mpr (hmono (mem_Ici.mpr hb) (mem_Ici.mpr (by linarith)) (by linarith))
  have h1 := mul_lt_mul_of_pos_right hba hmono_b
  have h2 : a * (t (b + (50 - x)) - t b) ≤ a * (t (a + 50) - t (a + x)) :=
    mul_le_mul_of_nonneg_left hdiff (by linarith)
  have hlt : b * (t (b + (50 - x)) - t b) < a * (t (a + 50) - t (a + x)) := h1.trans_le h2
  rw [mul_sub, mul_sub] at hlt
  linarith

private lemma malicious_obj_strict_interior {t : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Set.Ici 0) t) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) {x : ℝ} (hx0 : 0 < x) (hx50 : x < 50) :
    min (fleetObj (-1) 0 (indepLinkDelayVec fun _ ↦ t) (vec2 a b) (vec2 50 0))
        (fleetObj (-1) 0 (indepLinkDelayVec fun _ ↦ t) (vec2 a b) (vec2 0 50)) <
      fleetObj (-1) 0 (indepLinkDelayVec fun _ ↦ t) (vec2 a b) (vec2 x (50 - x)) := by
  let g : ℝ → ℝ := fun u ↦ a * t (a + u) + b * t (b + (50 - u))
  have hg_eq : ∀ u : ℝ,
      fleetObj (-1) 0 (indepLinkDelayVec fun _ ↦ t) (vec2 a b) (vec2 u (50 - u)) = -g u :=
    fun u ↦ by simp [g, fleetObj_indepLinkDelayVec_eq_sum, Fin.sum_univ_two, singleLinkObj_def]
  have g_sc : StrictConvexOn ℝ (Set.Icc 0 50) g := by
    refine ⟨convex_Icc 0 50, fun u hu v hv huv α β hα hβ hαβ ↦ ?_⟩
    simp only [smul_eq_mul, g]
    have ht1 : t (a + (α * u + β * v)) < α * t (a + u) + β * t (a + v) := by
      rw [show a + (α * u + β * v) = α * (a + u) + β * (a + v) by
        calc a + (α * u + β * v) = (α + β) * a + (α * u + β * v) := by rw [hαβ, one_mul]
          _ = α * (a + u) + β * (a + v) := by ring]
      simpa [smul_eq_mul] using hconv.2 (mem_Ici.mpr (add_nonneg ha hu.1))
        (mem_Ici.mpr (add_nonneg ha hv.1)) (fun h ↦ huv (add_left_cancel h)) hα hβ hαβ
    have ht2 : t (b + (50 - (α * u + β * v))) < α * t (b + (50 - u)) + β * t (b + (50 - v)) := by
      rw [show b + (50 - (α * u + β * v)) = α * (b + (50 - u)) + β * (b + (50 - v)) by
        calc b + (50 - (α * u + β * v)) = (α + β) * (b + 50) - (α * u + β * v) := by
              rw [hαβ, one_mul]; ring
          _ = α * (b + (50 - u)) + β * (b + (50 - v)) := by ring]
      simpa [smul_eq_mul] using hconv.2 (mem_Ici.mpr (by linarith [hb, hu.2]))
        (mem_Ici.mpr (by linarith [hb, hv.2])) (fun h ↦ huv (by linarith)) hα hβ hαβ
    rcases lt_or_eq_of_le ha with ha_pos | rfl
    · linarith [mul_lt_mul_of_pos_left ht1 ha_pos, mul_le_mul_of_nonneg_left ht2.le hb]
    · linarith [mul_lt_mul_of_pos_left ht2 (by linarith : 0 < b)]
  have hlt := g_sc.2 (show (0 : ℝ) ∈ Icc 0 50 by norm_num) (show (50 : ℝ) ∈ Icc 0 50 by norm_num)
    (by norm_num) (show 0 < 1 - x / 50 by linarith) (show 0 < x / 50 by linarith) (by ring)
  simp only [smul_eq_mul] at hlt
  rw [show (1 - x / 50) * 0 + (x / 50) * 50 = x by ring] at hlt
  have hmax : (1 - x / 50) * g 0 + (x / 50) * g 50 ≤ max (g 0) (g 50) := by
    have h0le := le_max_left (g 0) (g 50); have h50le := le_max_right (g 0) (g 50)
    nlinarith [show 0 < 1 - x / 50 by linarith, show 0 < x / 50 by linarith]
  have hg_lt := hlt.trans_le hmax
  have hg50 := hg_eq 50; have hg0 := hg_eq 0; have hgx := hg_eq x
  simp only [sub_self, sub_zero] at hg50 hg0
  rw [hg50, hg0, hgx]
  rcases le_total (g 0) (g 50) with h050 | h500
  · rw [max_eq_right h050] at hg_lt; rw [min_eq_left (neg_le_neg h050)]; linarith
  · rw [max_eq_left h500] at hg_lt; rw [min_eq_right (neg_le_neg h500)]; linarith

private lemma feasible_fin2_50_eq {f : EuclideanSpace ℝ (Fin 2)}
    (hf : f ∈ feasibleFlows (Fin 2) 50) :
    (0 ≤ f.ofLp 0 ∧ 0 ≤ f.ofLp 1) ∧ f.ofLp 0 + f.ofLp 1 = 50 ∧
      f = vec2 (f.ofLp 0) (50 - f.ofLp 0) := by
  rw [mem_feasibleFlows_iff, isNonnegFlow_iff, Fin.forall_fin_two, flowSum_def,
    Fin.sum_univ_two] at hf
  refine ⟨hf.1, hf.2, ?_⟩
  ext i; fin_cases i
  · simp
  · simp; linarith [hf.2]

/-- Under convex delay `t` on `Set.Ici 0`, both boundary flows `vec2 50 0` and `vec2 0 50` belong
to `routeFleetAssign (-1) 0 50` at the symmetric HDV flow `vec2 25 25`. -/
theorem pair_subset_routeFleetAssign_malicious_symm {t : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) t) :
    {vec2 50 0, vec2 0 50} ⊆
      routeFleetAssign (-1) 0 50 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 25 25) := by
  have heq : fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 25 25) (vec2 50 0) =
      fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 25 25) (vec2 0 50) := by
    simp only [fleetObj_indepLinkDelayVec_eq_sum, Fin.sum_univ_two, singleLinkObj_def,
      vec2_ofLp_zero, vec2_ofLp_one]; ring
  have hle : ∀ f ∈ feasibleFlows (Fin 2) 50,
      fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 25 25) (vec2 50 0) ≤
        fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 25 25) f := by
    intro f hf
    obtain ⟨⟨hx0_ge, hx1_ge⟩, hsum, hf_eq⟩ := feasible_fin2_50_eq hf
    set x : ℝ := f.ofLp 0
    have hx50 : x ≤ 50 := by linarith
    have hw1 : 0 ≤ x / 50 := div_nonneg hx0_ge (by norm_num)
    have hw2 : 0 ≤ (50 - x) / 50 := div_nonneg (by linarith) (by norm_num)
    have hcomb1 : ((50 - x) / 50) * 25 + (x / 50) * 75 = 25 + x := by ring
    have hcomb2 : (x / 50) * 25 + ((50 - x) / 50) * 75 = 25 + (50 - x) := by ring
    have hc1 := hconv.2 (show (25 : ℝ) ∈ Ici 0 by norm_num) (show (75 : ℝ) ∈ Ici 0 by norm_num)
      hw2 hw1 (by ring)
    have hc2 := hconv.2 (show (25 : ℝ) ∈ Ici 0 by norm_num) (show (75 : ℝ) ∈ Ici 0 by norm_num)
      hw1 hw2 (by ring)
    simp only [smul_eq_mul] at hc1 hc2
    rw [hcomb1] at hc1; rw [hcomb2] at hc2
    rw [hf_eq]
    simp only [fleetObj_indepLinkDelayVec_eq_sum, Fin.sum_univ_two, singleLinkObj_def,
      vec2_ofLp_zero, vec2_ofLp_one, add_zero, zero_mul, neg_mul, one_mul]
    norm_num at hc1 hc2 ⊢
    linarith
  intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rw [mem_routeFleetAssign_iff_forall]
  rcases hf with rfl | rfl
  · exact ⟨by rw [mem_feasibleFlows_vec2_iff]; norm_num, hle⟩
  · exact ⟨by rw [mem_feasibleFlows_vec2_iff]; norm_num, fun f' hf' ↦ heq ▸ hle f' hf'⟩

/-- Symmetric boundary switching example under the malicious strategy `(-1, 0)` on two equivalent
independent routes: for strictly convex `t` on `Set.Ici 0`, at `h = (25, 25)` with `qCRV = 50`,
`routeFleetAssign` equals `{(50, 0), (0, 50)}`. -/
theorem routeFleetAssign_malicious_symm {t : ℝ → ℝ} (hconv : StrictConvexOn ℝ (Set.Ici 0) t) :
    routeFleetAssign (-1) 0 50 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 25 25) =
      {vec2 50 0, vec2 0 50} := by
  refine Set.Subset.antisymm (fun f hf ↦ ?_)
    (pair_subset_routeFleetAssign_malicious_symm hconv.convexOn)
  rw [mem_routeFleetAssign_iff_forall] at hf
  rcases hf with ⟨hf_feas, hmin⟩
  obtain ⟨⟨hx0_ge, _⟩, hsum, hf_eq⟩ := feasible_fin2_50_eq hf_feas
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases eq_or_lt_of_le hx0_ge with hx0 | hx0
  · right; rw [hf_eq, ← hx0]; simp
  · rcases eq_or_lt_of_le (show f.ofLp 0 ≤ 50 by linarith) with hx50 | hx50
    · left; rw [hf_eq, hx50]; simp
    · exfalso
      have heq : fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 25 25) (vec2 50 0) =
          fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 25 25) (vec2 0 50) := by
        simp only [fleetObj_indepLinkDelayVec_eq_sum, Fin.sum_univ_two, singleLinkObj_def,
          vec2_ofLp_zero, vec2_ofLp_one]; ring
      have hlt := malicious_obj_strict_interior hconv (by norm_num : (0 : ℝ) ≤ 25)
        (by norm_num : (0 : ℝ) ≤ 25) (by norm_num) hx0 hx50
      rw [← heq, min_self] at hlt
      have hle' := hmin (vec2 50 0) (by rw [mem_feasibleFlows_vec2_iff]; norm_num)
      rw [hf_eq] at hle'; linarith

/-- Malicious strategy `(-1, 0)` on two equivalent independent routes with positive perturbation
`ε ∈ Set.Ioc 0 25` selects `{(50, 0)}` at `(25 + ε, 25 - ε)` for any strictly monotone convex delay
`t` on `Set.Ici 0`. -/
theorem routeFleetAssign_malicious_add_sub {t : ℝ → ℝ}
    (hmono : StrictMonoOn t (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) t)
    {ε : ℝ} (hε : ε ∈ Set.Ioc 0 25) :
    routeFleetAssign (-1) 0 50 (indepLinkDelayVec fun _ : Fin 2 ↦ t)
        (vec2 (25 + ε) (25 - ε)) = {vec2 50 0} := by
  have hb : 0 ≤ 25 - ε := by linarith [hε.2]
  have hstrict : ∀ f ∈ feasibleFlows (Fin 2) 50, f ≠ vec2 50 0 →
      fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 (25 + ε) (25 - ε)) (vec2 50 0) <
        fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 (25 + ε) (25 - ε)) f := by
    intro f hf hne
    obtain ⟨⟨hx0_ge, _⟩, hsum, hf_eq⟩ := feasible_fin2_50_eq hf
    have hx50_lt : f.ofLp 0 < 50 := lt_of_le_of_ne (by linarith) fun hx50 ↦
      hne (by rw [hf_eq, hx50]; simp)
    rw [hf_eq]
    exact malicious_strict_lt_of_lt hmono hconv hb (by linarith [hε.1]) hx0_ge hx50_lt
  rw [← restrictedRouteFleetAssign_feasibleFlows]
  exact restrictedRouteFleetAssign_eq_singleton_of_strict
    (by rw [mem_feasibleFlows_vec2_iff]; norm_num) hstrict

/-- Malicious strategy `(-1, 0)` on two equivalent independent routes with negative perturbation
`-ε` (`ε ∈ Set.Ioc 0 25`) selects `{(0, 50)}` at `(25 - ε, 25 + ε)` for any strictly monotone
convex delay `t` on `Set.Ici 0`. -/
theorem routeFleetAssign_malicious_sub_add {t : ℝ → ℝ}
    (hmono : StrictMonoOn t (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) t)
    {ε : ℝ} (hε : ε ∈ Set.Ioc 0 25) :
    routeFleetAssign (-1) 0 50 (indepLinkDelayVec fun _ : Fin 2 ↦ t)
        (vec2 (25 - ε) (25 + ε)) = {vec2 0 50} := by
  have hb : 0 ≤ 25 - ε := by linarith [hε.2]
  have hstrict : ∀ f ∈ feasibleFlows (Fin 2) 50, f ≠ vec2 0 50 →
      fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t)
          (vec2 (25 - ε) (25 + ε)) (vec2 0 50) <
        fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t)
          (vec2 (25 - ε) (25 + ε)) f := by
    intro f hf hne
    obtain ⟨⟨hx0_ge, hx1_ge⟩, hsum, hf_eq⟩ := feasible_fin2_50_eq hf
    have hx1_lt : f.ofLp 1 < 50 := lt_of_le_of_ne (by linarith) fun hx1 ↦
      hne (by rw [hf_eq, show f.ofLp 0 = 0 by linarith]; simp)
    have hlt := malicious_strict_lt_of_lt hmono hconv hb
      (by linarith [hε.1] : 25 - ε < 25 + ε) hx1_ge hx1_lt
    have hswap0 : fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t)
          (vec2 (25 - ε) (25 + ε)) (vec2 0 50) =
        fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t)
          (vec2 (25 + ε) (25 - ε)) (vec2 50 0) := by
      simp only [fleetObj_indepLinkDelayVec_eq_sum, Fin.sum_univ_two, singleLinkObj_def,
        vec2_ofLp_zero, vec2_ofLp_one]; ring
    have hswapf : fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t)
          (vec2 (25 - ε) (25 + ε)) f =
        fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t)
          (vec2 (25 + ε) (25 - ε)) (vec2 (f.ofLp 1) (50 - f.ofLp 1)) := by
      simp only [fleetObj_indepLinkDelayVec_eq_sum, Fin.sum_univ_two, singleLinkObj_def,
        vec2_ofLp_zero, vec2_ofLp_one]
      rw [show 50 - f.ofLp 1 = f.ofLp 0 by linarith]; ring
    rwa [hswap0, hswapf]
  rw [← restrictedRouteFleetAssign_feasibleFlows]
  exact restrictedRouteFleetAssign_eq_singleton_of_strict
    (by rw [mem_feasibleFlows_vec2_iff]; norm_num) hstrict

private lemma tendsto_vec2_shift (a b s : ℝ) :
    Tendsto (fun n : ℕ ↦ vec2 (a + s / ((n : ℝ) + 1)) (b - s / ((n : ℝ) + 1)))
      atTop (𝓝 (vec2 a b)) := by
  have heq : (fun n : ℕ ↦ vec2 (a + s / ((n : ℝ) + 1)) (b - s / ((n : ℝ) + 1))) =
      fun n : ℕ ↦ toLp 2 ![a + s / ((n : ℝ) + 1), b - s / ((n : ℝ) + 1)] := rfl
  have hvec : vec2 a b = toLp 2 ![a, b] := rfl
  rw [heq, hvec]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun i ↦ ?_)
  have h0 : Tendsto (fun n : ℕ ↦ s / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := s)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  fin_cases i
  · simpa using (tendsto_const_nhds (x := a)).add h0
  · simpa using (tendsto_const_nhds (x := b)).sub h0

/-- Switching sequences at `vec2 25 25` along `ε_n = 1 / (n + 1)` vs `-1 / (n + 1)`: for any
strictly monotone convex delay `t` on `Set.Ici 0`, both sequences lie in `feasibleFlows (Fin 2) 50`
and converge to `vec2 25 25`, yet yield disjoint singleton fleet assignment sets `{vec2 50 0}` and
`{vec2 0 50}`. -/
theorem routeFleetAssign_malicious_tendsto_split {t : ℝ → ℝ}
    (hmono : StrictMonoOn t (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) t) :
    let hPlus : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun n ↦ vec2 (25 + 1 / ((n : ℝ) + 1)) (25 - 1 / ((n : ℝ) + 1))
    let hMinus : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun n ↦ vec2 (25 - 1 / ((n : ℝ) + 1)) (25 + 1 / ((n : ℝ) + 1))
    (∀ n, hPlus n ∈ feasibleFlows (Fin 2) 50 ∧ hMinus n ∈ feasibleFlows (Fin 2) 50) ∧
      Tendsto hPlus atTop (𝓝 (vec2 25 25)) ∧ Tendsto hMinus atTop (𝓝 (vec2 25 25)) ∧
      (∀ n, routeFleetAssign (-1) 0 50 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (hPlus n) =
        {vec2 50 0}) ∧
      (∀ n, routeFleetAssign (-1) 0 50 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (hMinus n) =
        {vec2 0 50}) := by
  intro hPlus hMinus
  have hε : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ∈ Set.Ioc 0 25 := fun n ↦ ⟨by positivity, by
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    linarith⟩
  have hm_eq : hMinus = fun n : ℕ ↦ vec2 (25 + (-1 : ℝ) / ((n : ℝ) + 1))
      (25 - (-1 : ℝ) / ((n : ℝ) + 1)) := funext fun n ↦ by simp [hMinus, sub_eq_add_neg, neg_div]
  refine ⟨fun n ↦ ?_, tendsto_vec2_shift 25 25 1,
    by rw [hm_eq]; exact tendsto_vec2_shift 25 25 (-1),
    fun n ↦ routeFleetAssign_malicious_add_sub hmono hconv (hε n),
    fun n ↦ routeFleetAssign_malicious_sub_add hmono hconv (hε n)⟩
  rcases hε n with ⟨hpos, hle⟩
  rw [mem_feasibleFlows_vec2_iff, mem_feasibleFlows_vec2_iff]
  exact ⟨⟨⟨by linarith, by linarith⟩, by ring⟩, ⟨⟨by linarith, by linarith⟩, by ring⟩⟩

/-- Discontinuity of every feasible selection of `routeFleetAssign (-1) 0 50` at `vec2 25 25`
along `feasibleFlows (Fin 2) 50` for any strictly monotone convex delay `t` on `Set.Ici 0`. -/
theorem not_continuousWithinAt_malicious_selection {t : ℝ → ℝ}
    (hmono : StrictMonoOn t (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) t)
    (sel : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hsel : ∀ h ∈ feasibleFlows (Fin 2) 50,
      sel h ∈ routeFleetAssign (-1) 0 50 (indepLinkDelayVec fun _ : Fin 2 ↦ t) h) :
    ¬ ContinuousWithinAt sel (feasibleFlows (Fin 2) 50) (vec2 25 25) := by
  intro hcont
  obtain ⟨hfeas, hlimPlus, hlimMinus, hassignPlus, hassignMinus⟩ :=
    routeFleetAssign_malicious_tendsto_split hmono hconv
  have htendPlus := hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    hlimPlus (Filter.Eventually.of_forall fun n ↦ (hfeas n).1))
  have htendMinus := hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    hlimMinus (Filter.Eventually.of_forall fun n ↦ (hfeas n).2))
  have hconstPlus : sel ∘ (fun n : ℕ ↦ vec2 (25 + 1 / ((n : ℝ) + 1)) (25 - 1 / ((n : ℝ) + 1))) =
      fun _ ↦ vec2 50 0 := funext fun n ↦ by
    have hm := hsel _ (hfeas n).1; rw [hassignPlus n, Set.mem_singleton_iff] at hm; exact hm
  have hconstMinus : sel ∘ (fun n : ℕ ↦ vec2 (25 - 1 / ((n : ℝ) + 1)) (25 + 1 / ((n : ℝ) + 1))) =
      fun _ ↦ vec2 0 50 := funext fun n ↦ by
    have hm := hsel _ (hfeas n).2; rw [hassignMinus n, Set.mem_singleton_iff] at hm; exact hm
  rw [hconstPlus] at htendPlus; rw [hconstMinus] at htendMinus
  have hcontra := (tendsto_nhds_unique tendsto_const_nhds htendPlus).trans
    (tendsto_nhds_unique tendsto_const_nhds htendMinus).symm
  simp only [vec2_eq_iff] at hcontra; norm_num at hcontra

end LinearDependenceAndSwitching

end Papers.arxiv_2506_22966

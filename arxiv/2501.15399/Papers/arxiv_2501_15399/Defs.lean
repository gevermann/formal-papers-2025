module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van-Bong Nguyen, Huu-Quang Nguyen, "A new
   separable property of the joint numerical range of quadratic functions and its applications
   to the Smallest Enclosing Ball Problem", arXiv:2501.15399, https://arxiv.org/abs/2501.15399.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Optimization.Conic.YakubovichSLemma

import PaperLib.Optimization.Conic.SProcedure
import Mathlib.Analysis.Convex.Hull

/-!
# Joint Numerical Range, Secant Hull, and Smallest Enclosing Ball Definitions

Foundational definitions and basic structural lemmas for `arXiv:2501.15399` (Van-Bong Nguyen and
Huu-Quang Nguyen, *A new separable property of the joint numerical range of quadratic functions
and its applications to the Smallest Enclosing Ball Problem*):

1. **Prepending coordinates in Euclidean space**: `consEuclidean` maps `(z₀, z) : ℝ × (Fin m → ℝ)`
   to `EuclideanSpace ℝ (Fin (m + 1))`, with coordinate evaluation, eta expansion, linearity, and
   inner-product formulas.
2. **Monic strictly convex quadratics and joint numerical range**: `unitQuad a θ x` models
   `‖x‖ ^ 2 - 2 * ⟪a, x⟫_ℝ + θ`, `negLeadOrthant m` models
   `{z | z 0 < 0 ∧ ∀ i, z i.succ ≤ 0}`, and `jointQuadMap` / `jointQuadRange` package
   `x ↦ (-unitQuad a θ x, unitQuad (aᵢ i) (θᵢ i) x)`.
3. **Secant hull**: `secantHull D := convexJoin ℝ D D` models the union of all closed segments
   with endpoints in `D`, together with its characterization of convexity and invariance under
   affine maps and affine equivalences.
4. **Smallest Enclosing Ball problem and SDP/dual primitives**: `IsSmallestEnclosingBall`, the
   standard unit simplex `unitSimplex`, the dual objective `sebDualObj`, and the block LMI
   matrices `sebLMI_eta` and `sebLMI` with their quadratic-form positive-semidefiniteness
   characterization.

## Main declarations

- `Papers.arxiv_2501_15399.consEuclidean`, `consEuclidean_def`, `consEuclidean_zero`,
  `consEuclidean_succ`, `consEuclidean_eta`, `consEuclidean_add`, `consEuclidean_smul`,
  `inner_consEuclidean`.
- `Papers.arxiv_2501_15399.unitQuad`, `unitQuad_def`, `unitQuad_apply`,
  `unitQuad_eq_norm_sub_sq`.
- `Papers.arxiv_2501_15399.negLeadOrthant`, `negLeadOrthant_def`, `mem_negLeadOrthant_iff`,
  `convex_negLeadOrthant`, `nonempty_negLeadOrthant`, `smul_mem_negLeadOrthant`.
- `Papers.arxiv_2501_15399.jointQuadMap`, `jointQuadMap_def`, `jointQuadMap_apply`,
  `Papers.arxiv_2501_15399.jointQuadRange`, `jointQuadRange_def`, `mem_jointQuadRange_iff`,
  `disjoint_jointQuadRange_negLeadOrthant_iff`.
- `Papers.arxiv_2501_15399.secantHull`, `secantHull_def`, `mem_secantHull_iff`,
  `subset_secantHull`, `secantHull_subset_convexHull`, `secantHull_nonempty_iff`,
  `secantHull_eq_self_and_convexHull_iff`, `secantHull_eq_self_iff`,
  `image_secantHull_of_affineMap`, `image_secantHull_of_affineEquiv`.
- `Papers.arxiv_2501_15399.IsSmallestEnclosingBall`, `isSmallestEnclosingBall_def`,
  `isSmallestEnclosingBall_iff`.
- `Papers.arxiv_2501_15399.unitSimplex`, `unitSimplex_def`, `mem_unitSimplex_iff`,
  `convex_unitSimplex`, `isCompact_unitSimplex`, `nonempty_unitSimplex`.
- `Papers.arxiv_2501_15399.sebDualObj`, `sebDualObj_def`, `sebDualObj_apply`.
- `Papers.arxiv_2501_15399.sebLMI_eta`, `sebLMI_eta_def`, `Papers.arxiv_2501_15399.sebLMI`,
  `sebLMI_def`, `sebLMI_eta_posSemidef_iff`.

## Source correspondence

Definitions and preliminary lemmas from `arXiv:2501.15399`:
- Section 1: `unitQuad`, `negLeadOrthant`, `jointQuadMap`, `jointQuadRange`,
  `disjoint_jointQuadRange_negLeadOrthant_iff`.
- Section 3: `secantHull`, `mem_secantHull_iff`,
  `subset_secantHull`, `secantHull_subset_convexHull`, `secantHull_eq_self_and_convexHull_iff`,
  `secantHull_eq_self_iff`, `image_secantHull_of_affineMap`, `image_secantHull_of_affineEquiv`.
- Section 4:
  `IsSmallestEnclosingBall`, `unitSimplex`, `sebDualObj`, `sebLMI_eta`, `sebLMI`,
  `sebLMI_eta_posSemidef_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set
open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2501_15399

/-! ### Prepending Coordinates in Euclidean Space -/

section ConsEuclidean

/-- Prepends a scalar `z₀ : ℝ` to a coordinate tuple `z : Fin m → ℝ` to produce a vector in
`EuclideanSpace ℝ (Fin (m + 1))`. -/
def consEuclidean {m : ℕ} (z₀ : ℝ) (z : Fin m → ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (Fin.cons z₀ z)

/-- Definitional expansion of `consEuclidean`. -/
lemma consEuclidean_def {m : ℕ} (z₀ : ℝ) (z : Fin m → ℝ) :
    consEuclidean z₀ z = (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (Fin.cons z₀ z) := by
  rfl

/-- Zeroth coordinate of `consEuclidean z₀ z`. -/
@[simp, grind =]
lemma consEuclidean_zero {m : ℕ} (z₀ : ℝ) (z : Fin m → ℝ) :
    consEuclidean z₀ z 0 = z₀ := by
  rfl

/-- Successor coordinates of `consEuclidean z₀ z`. -/
@[simp, grind =]
lemma consEuclidean_succ {m : ℕ} (z₀ : ℝ) (z : Fin m → ℝ) (i : Fin m) :
    consEuclidean z₀ z i.succ = z i := by
  rfl

/-- Reconstructing a vector in `EuclideanSpace ℝ (Fin (m + 1))` from its zeroth and successor
coordinates via `consEuclidean`. -/
lemma consEuclidean_eta {m : ℕ} (z : EuclideanSpace ℝ (Fin (m + 1))) :
    consEuclidean (z 0) (fun i : Fin m ↦ z i.succ) = z := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    simp

/-- Additivity of `consEuclidean`. -/
lemma consEuclidean_add {m : ℕ} (x₀ y₀ : ℝ) (x y : Fin m → ℝ) :
    consEuclidean (x₀ + y₀) (x + y) = consEuclidean x₀ x + consEuclidean y₀ y := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    simp

/-- Scalar multiplication compatibility for `consEuclidean`. -/
lemma consEuclidean_smul {m : ℕ} (c z₀ : ℝ) (z : Fin m → ℝ) :
    consEuclidean (c * z₀) (c • z) = c • consEuclidean z₀ z := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    simp

/-- Inner product of two vectors built via `consEuclidean`. -/
lemma inner_consEuclidean {m : ℕ} (x₀ y₀ : ℝ) (x y : Fin m → ℝ) :
    ⟪consEuclidean x₀ x, consEuclidean y₀ y⟫_ℝ = x₀ * y₀ + ∑ i : Fin m, x i * y i := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp [mul_comm]

end ConsEuclidean

/-! ### Monic Quadratic Functions, Negative Leading Orthant, and Joint Numerical Range -/

section JointNumericalRange

/-- The monic strictly convex quadratic function `x ↦ ‖x‖ ^ 2 - 2 * ⟪a, x⟫_ℝ + θ` on
`EuclideanSpace ℝ (Fin n)`. -/
def unitQuad {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ 2 - 2 * ⟪a, x⟫_ℝ + θ

/-- Definitional expansion of `unitQuad`. -/
lemma unitQuad_def {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    unitQuad a θ = fun x ↦ ‖x‖ ^ 2 - 2 * ⟪a, x⟫_ℝ + θ := by
  rfl

/-- Evaluation formula for `unitQuad`. -/
@[simp, grind =]
lemma unitQuad_apply {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    unitQuad a θ x = ‖x‖ ^ 2 - 2 * ⟪a, x⟫_ℝ + θ := by
  rfl

/-- Completing the square for `unitQuad`: `unitQuad a θ x = ‖x - a‖ ^ 2 - ‖a‖ ^ 2 + θ`. -/
lemma unitQuad_eq_norm_sub_sq {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    unitQuad a θ x = ‖x - a‖ ^ 2 - ‖a‖ ^ 2 + θ := by
  rw [unitQuad_apply, norm_sub_sq_real, real_inner_comm]
  ring

/-- Specialization of `unitQuad` to a ball constraint parameter `θ = ‖a‖ ^ 2 - r ^ 2`. -/
lemma unitQuad_sub_norm_sq {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    unitQuad a (‖a‖ ^ 2 - r ^ 2) x = ‖x - a‖ ^ 2 - r ^ 2 := by
  rw [unitQuad_eq_norm_sub_sq]
  ring

/-- The negative leading orthant in `EuclideanSpace ℝ (Fin (m + 1))`, consisting of vectors `z`
with `z 0 < 0` and `z i.succ ≤ 0` for all `i : Fin m`. -/
def negLeadOrthant (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {z | z 0 < 0 ∧ ∀ i : Fin m, z i.succ ≤ 0}

/-- Definitional expansion of `negLeadOrthant`. -/
lemma negLeadOrthant_def (m : ℕ) :
    negLeadOrthant m = {z | z 0 < 0 ∧ ∀ i : Fin m, z i.succ ≤ 0} := by
  rfl

/-- Membership characterization for `negLeadOrthant`. -/
@[simp, grind =]
lemma mem_negLeadOrthant_iff {m : ℕ} {z : EuclideanSpace ℝ (Fin (m + 1))} :
    z ∈ negLeadOrthant m ↔ z 0 < 0 ∧ ∀ i : Fin m, z i.succ ≤ 0 := by
  rfl

/-- The negative leading orthant `negLeadOrthant m` is convex. -/
theorem convex_negLeadOrthant (m : ℕ) : Convex ℝ (negLeadOrthant m) := by
  rintro x ⟨hx₀, hx⟩ y ⟨hy₀, hy⟩ a b ha hb hab
  rw [mem_negLeadOrthant_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith
    · have ha_x : a * x 0 < 0 := mul_neg_of_pos_of_neg ha_pos hx₀
      have hb_y : b * y 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt hy₀)
      linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx i))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy i))

/-- The negative leading orthant `negLeadOrthant m` is nonempty for every `m : ℕ`. -/
theorem nonempty_negLeadOrthant (m : ℕ) : (negLeadOrthant m).Nonempty := by
  refine ⟨consEuclidean (-1) 0, ?_⟩
  simp

/-- Closure of `negLeadOrthant m` under multiplication by positive scalars. -/
theorem smul_mem_negLeadOrthant {m : ℕ} {c : ℝ} (hc : 0 < c)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : z ∈ negLeadOrthant m) :
    c • z ∈ negLeadOrthant m := by
  rw [mem_negLeadOrthant_iff] at hz ⊢
  refine ⟨?_, fun i ↦ ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hc hz.1
  · simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) (hz.2 i)

/-- The joint quadratic mapping `G(x) = (-unitQuad a θ x, unitQuad (aᵢ 0) (θᵢ 0) x, ...)` from
`EuclideanSpace ℝ (Fin n)` into `EuclideanSpace ℝ (Fin (m + 1))`. -/
def jointQuadMap {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (θᵢ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  consEuclidean (-unitQuad a θ x) (fun i ↦ unitQuad (aᵢ i) (θᵢ i) x)

/-- Definitional expansion of `jointQuadMap`. -/
lemma jointQuadMap_def {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (θᵢ : Fin m → ℝ) :
    jointQuadMap a θ aᵢ θᵢ =
      fun x ↦ consEuclidean (-unitQuad a θ x) (fun i ↦ unitQuad (aᵢ i) (θᵢ i) x) := by
  rfl

/-- Evaluation formula for `jointQuadMap`. -/
@[simp, grind =]
lemma jointQuadMap_apply {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (θᵢ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    jointQuadMap a θ aᵢ θᵢ x =
      consEuclidean (-unitQuad a θ x) (fun i ↦ unitQuad (aᵢ i) (θᵢ i) x) := by
  rfl

/-- The joint numerical range `Set.range (jointQuadMap a θ aᵢ θᵢ)` in
`EuclideanSpace ℝ (Fin (m + 1))`. -/
def jointQuadRange {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (θᵢ : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  Set.range (jointQuadMap a θ aᵢ θᵢ)

/-- Definitional expansion of `jointQuadRange`. -/
lemma jointQuadRange_def {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (θᵢ : Fin m → ℝ) :
    jointQuadRange a θ aᵢ θᵢ = Set.range (jointQuadMap a θ aᵢ θᵢ) := by
  rfl

/-- Membership characterization for `jointQuadRange`. -/
lemma mem_jointQuadRange_iff {n m : ℕ} {a : EuclideanSpace ℝ (Fin n)} {θ : ℝ}
    {aᵢ : Fin m → EuclideanSpace ℝ (Fin n)} {θᵢ : Fin m → ℝ}
    {z : EuclideanSpace ℝ (Fin (m + 1))} :
    z ∈ jointQuadRange a θ aᵢ θᵢ ↔
      ∃ x : EuclideanSpace ℝ (Fin n), jointQuadMap a θ aᵢ θᵢ x = z := by
  rfl

/-- Disjointness of `jointQuadRange a θ aᵢ θᵢ` and `negLeadOrthant m` is equivalent to
unsolvability of the strict-and-nonpositive quadratic system
`0 < unitQuad a θ x ∧ ∀ i, unitQuad (aᵢ i) (θᵢ i) x ≤ 0`. -/
theorem disjoint_jointQuadRange_negLeadOrthant_iff {n m : ℕ}
    (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (θᵢ : Fin m → ℝ) :
    Disjoint (jointQuadRange a θ aᵢ θᵢ) (negLeadOrthant m) ↔
      ¬ ∃ x : EuclideanSpace ℝ (Fin n),
        0 < unitQuad a θ x ∧ ∀ i : Fin m, unitQuad (aᵢ i) (θᵢ i) x ≤ 0 := by
  rw [Set.disjoint_left]
  constructor
  · rintro h ⟨x, hx0, hxi⟩
    exact h ⟨x, rfl⟩ (mem_negLeadOrthant_iff.mpr ⟨by simpa using neg_lt_zero.mpr hx0,
      fun i ↦ by simpa using hxi i⟩)
  · rintro h z ⟨x, rfl⟩ hz
    rw [mem_negLeadOrthant_iff, jointQuadMap_apply, consEuclidean_zero] at hz
    refine h ⟨x, neg_lt_zero.mp hz.1, fun i ↦ ?_⟩
    simpa using hz.2 i

/-- Implication form of disjointness between `jointQuadRange a θ aᵢ θᵢ` and `negLeadOrthant m`. -/
theorem disjoint_jointQuadRange_negLeadOrthant_iff_forall {n m : ℕ}
    (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (θᵢ : Fin m → ℝ) :
    Disjoint (jointQuadRange a θ aᵢ θᵢ) (negLeadOrthant m) ↔
      ∀ x : EuclideanSpace ℝ (Fin n),
        (∀ i : Fin m, unitQuad (aᵢ i) (θᵢ i) x ≤ 0) → unitQuad a θ x ≤ 0 := by
  rw [disjoint_jointQuadRange_negLeadOrthant_iff]
  push Not
  refine forall_congr' fun x ↦ ?_
  constructor
  · intro h hx
    by_contra! hgt
    obtain ⟨i, hi⟩ := h hgt
    exact not_le_of_gt hi (hx i)
  · intro h hgt
    by_contra! hx
    exact not_le_of_gt hgt (h hx)

end JointNumericalRange

/-! ### Secant Hull and Its Convexity and Affine Invariance Properties -/

section SecantHull

/-- The secant hull of a subset `D` of a real vector space, defined as the union of all closed
line segments with both endpoints in `D`. -/
def secantHull {E : Type*} [AddCommGroup E] [Module ℝ E] (D : Set E) : Set E :=
  convexJoin ℝ D D

/-- Definitional expansion of `secantHull`. -/
lemma secantHull_def {E : Type*} [AddCommGroup E] [Module ℝ E] (D : Set E) :
    secantHull D = convexJoin ℝ D D := by
  rfl

/-- Membership characterization for `secantHull`. -/
@[simp, grind =]
lemma mem_secantHull_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {D : Set E} {x : E} :
    x ∈ secantHull D ↔
      ∃ u ∈ D, ∃ v ∈ D, ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ lam • u + (1 - lam) • v = x := by
  rw [secantHull_def, mem_convexJoin]
  constructor
  · rintro ⟨u, hu, v, hv, a, b, ha, hb, hab, rfl⟩
    refine ⟨u, hu, v, hv, a, ha, by linarith, ?_⟩
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
  · rintro ⟨u, hu, v, hv, lam, h0, h1, rfl⟩
    exact ⟨u, hu, v, hv, lam, 1 - lam, h0, sub_nonneg.mpr h1, add_sub_cancel _ _, rfl⟩

/-- Every set `D` is contained in its secant hull `secantHull D`. -/
theorem subset_secantHull {E : Type*} [AddCommGroup E] [Module ℝ E] (D : Set E) :
    D ⊆ secantHull D := by
  intro x hx
  exact mem_secantHull_iff.mpr ⟨x, hx, x, hx, 1, zero_le_one, le_rfl, by simp⟩

/-- The secant hull `secantHull D` is contained in the convex hull `convexHull ℝ D`. -/
theorem secantHull_subset_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] (D : Set E) :
    secantHull D ⊆ convexHull ℝ D := by
  rw [secantHull_def]
  simpa only [Set.union_self] using convexJoin_subset_convexHull (𝕜 := ℝ) D D

/-- The secant hull `secantHull D` is nonempty if and only if `D` is nonempty. -/
theorem secantHull_nonempty_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (D : Set E) :
    (secantHull D).Nonempty ↔ D.Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨u, hu, -⟩ := mem_secantHull_iff.mp hx
    exact ⟨u, hu⟩
  · exact fun h ↦ h.mono (subset_secantHull D)

/-- A set `D` equals its secant hull if and only if `D` is convex. -/
theorem secantHull_eq_self_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (D : Set E) :
    secantHull D = D ↔ Convex ℝ D := by
  constructor
  · intro h x hx y hy a b ha hb hab
    rw [← h, mem_secantHull_iff]
    refine ⟨x, hx, y, hy, a, ha, by linarith, ?_⟩
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
  · intro hD
    exact Subset.antisymm ((secantHull_subset_convexHull D).trans hD.convexHull_eq.subset)
      (subset_secantHull D)

/-- A set `D` satisfies `D = secantHull D` and `secantHull D = convexHull ℝ D` if and only if `D`
is convex. -/
theorem secantHull_eq_self_and_convexHull_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Set E) :
    (D = secantHull D ∧ secantHull D = convexHull ℝ D) ↔ Convex ℝ D := by
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]
    exact convex_convexHull ℝ D
  · intro hD
    have hsec : secantHull D = D := (secantHull_eq_self_iff D).mpr hD
    exact ⟨hsec.symm, hsec.trans hD.convexHull_eq.symm⟩

/-- Commutation of the secant hull with an affine map `L : E →ᵃ[ℝ] F`. -/
theorem image_secantHull_of_affineMap {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ᵃ[ℝ] F) (D : Set E) :
    L '' secantHull D = secantHull (L '' D) := by
  ext y
  simp only [Set.mem_image, mem_secantHull_iff]
  constructor
  · rintro ⟨x, ⟨u, hu, v, hv, lam, h0, h1, rfl⟩, rfl⟩
    refine ⟨L u, ⟨u, hu, rfl⟩, L v, ⟨v, hv, rfl⟩, lam, h0, h1, ?_⟩
    rw [add_comm (lam • u), ← AffineMap.lineMap_apply_module, L.apply_lineMap,
      AffineMap.lineMap_apply_module, add_comm]
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, lam, h0, h1, rfl⟩
    refine ⟨lam • u + (1 - lam) • v, ⟨u, hu, v, hv, lam, h0, h1, rfl⟩, ?_⟩
    rw [add_comm (lam • u), ← AffineMap.lineMap_apply_module, L.apply_lineMap,
      AffineMap.lineMap_apply_module, add_comm]

/-- Commutation of the secant hull with an affine equivalence `L : E ≃ᵃ[ℝ] E`. -/
theorem image_secantHull_of_affineEquiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E ≃ᵃ[ℝ] E) (D : Set E) :
    L '' secantHull D = secantHull (L '' D) :=
  image_secantHull_of_affineMap L.toAffineMap D

end SecantHull

/-! ### Smallest Enclosing Ball Problem, Unit Simplex, and Block LMI Formulation -/

section SmallestEnclosingBall

/-- `IsSmallestEnclosingBall S a r` states that `Metric.closedBall a r` has positive radius
`0 < r`, encloses `S`, and has minimal radius among all positive-radius closed balls enclosing `S`.
-/
def IsSmallestEnclosingBall {E : Type*} [PseudoMetricSpace E] (S : Set E) (a : E) (r : ℝ) :
    Prop :=
  0 < r ∧ S ⊆ Metric.closedBall a r ∧
    ∀ a' : E, ∀ r' : ℝ, 0 < r' → S ⊆ Metric.closedBall a' r' → r ≤ r'

/-- Definitional expansion of `IsSmallestEnclosingBall`. -/
lemma isSmallestEnclosingBall_def {E : Type*} [PseudoMetricSpace E] (S : Set E) (a : E) (r : ℝ) :
    IsSmallestEnclosingBall S a r ↔
      0 < r ∧ S ⊆ Metric.closedBall a r ∧
        ∀ a' : E, ∀ r' : ℝ, 0 < r' → S ⊆ Metric.closedBall a' r' → r ≤ r' := by
  rfl

/-- Characterization of `IsSmallestEnclosingBall`. -/
@[simp, grind =]
lemma isSmallestEnclosingBall_iff {E : Type*} [PseudoMetricSpace E] (S : Set E) (a : E) (r : ℝ) :
    IsSmallestEnclosingBall S a r ↔
      0 < r ∧ S ⊆ Metric.closedBall a r ∧
        ∀ a' : E, ∀ r' : ℝ, 0 < r' → S ⊆ Metric.closedBall a' r' → r ≤ r' := by
  rfl

/-- The standard unit simplex `{μ : Fin m → ℝ | (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1}`. -/
def unitSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  {μ | (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1}

/-- Definitional expansion of `unitSimplex`. -/
lemma unitSimplex_def (m : ℕ) :
    unitSimplex m = {μ | (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1} := by
  rfl

/-- Membership characterization for `unitSimplex`. -/
@[simp, grind =]
lemma mem_unitSimplex_iff {m : ℕ} {μ : Fin m → ℝ} :
    μ ∈ unitSimplex m ↔ (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 := by
  rfl

/-- The unit simplex `unitSimplex m` is convex. -/
theorem convex_unitSimplex (m : ℕ) : Convex ℝ (unitSimplex m) := by
  rintro μ ⟨hμ0, hμ1⟩ ν ⟨hν0, hν1⟩ a b ha hb hab
  rw [mem_unitSimplex_iff]
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hμ0 i)) (mul_nonneg hb (hν0 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hμ1, hν1, mul_one]
  exact hab

/-- The unit simplex `unitSimplex m` is compact. -/
theorem isCompact_unitSimplex (m : ℕ) : IsCompact (unitSimplex m) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed (unitSimplex m) := by
    have heq : unitSimplex m =
        (⋂ i : Fin m, {μ : Fin m → ℝ | 0 ≤ μ i}) ∩
          {μ : Fin m → ℝ | ∑ i : Fin m, μ i = 1} := by
      ext μ
      simp [unitSimplex_def]
    rw [heq]
    refine IsClosed.inter
      (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq (by fun_prop) continuous_const)
  refine IsCompact.of_isClosed_subset hbox hclosed fun μ hμ i _ ↦ ?_
  rw [mem_unitSimplex_iff] at hμ
  exact ⟨hμ.1 i, hμ.2 ▸ Finset.single_le_sum (fun j _ ↦ hμ.1 j) (Finset.mem_univ i)⟩

/-- For `m ≠ 0`, the unit simplex `unitSimplex m` is nonempty. -/
theorem nonempty_unitSimplex (m : ℕ) [NeZero m] : (unitSimplex m).Nonempty := by
  refine ⟨Pi.single 0 1, mem_unitSimplex_iff.mpr ⟨fun i ↦ ?_, by simp⟩⟩
  by_cases hi : i = 0
  · subst hi
    simp
  · simp [Pi.single_eq_of_ne hi]

/-- The dual quadratic objective function for the Smallest Enclosing Ball problem:
`μ ↦ ‖∑ i, μ i • aᵢ i‖ ^ 2 - ∑ i, μ i * (‖aᵢ i‖ ^ 2 - rᵢ i ^ 2)`. -/
def sebDualObj {n m : ℕ} (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ)
    (μ : Fin m → ℝ) : ℝ :=
  ‖∑ i, μ i • aᵢ i‖ ^ 2 - ∑ i, μ i * (‖aᵢ i‖ ^ 2 - rᵢ i ^ 2)

/-- Definitional expansion of `sebDualObj`. -/
lemma sebDualObj_def {n m : ℕ} (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ) :
    sebDualObj aᵢ rᵢ = fun μ ↦ ‖∑ i, μ i • aᵢ i‖ ^ 2 - ∑ i, μ i * (‖aᵢ i‖ ^ 2 - rᵢ i ^ 2) := by
  rfl

/-- Evaluation formula for `sebDualObj`. -/
@[simp, grind =]
lemma sebDualObj_apply {n m : ℕ} (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ)
    (μ : Fin m → ℝ) :
    sebDualObj aᵢ rᵢ μ = ‖∑ i, μ i • aᵢ i‖ ^ 2 - ∑ i, μ i * (‖aᵢ i‖ ^ 2 - rᵢ i ^ 2) := by
  rfl

/-- Homogenized `(Fin n ⊕ Unit) × (Fin n ⊕ Unit)` block LMI matrix for the Smallest Enclosing
Ball SDP formulation with squared-radius variable `η`. -/
def sebLMI_eta {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ) (μ : Fin m → ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.homogQuadMatrix
    ((∑ i, μ i - 1) • (1 : Matrix (Fin n) (Fin n) ℝ))
    (fun j ↦ (a - ∑ i, μ i • aᵢ i) j)
    (η - ‖a‖ ^ 2 + ∑ i, μ i * (‖aᵢ i‖ ^ 2 - rᵢ i ^ 2))

/-- Definitional expansion of `sebLMI_eta`. -/
lemma sebLMI_eta_def {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ) (μ : Fin m → ℝ) :
    sebLMI_eta a η aᵢ rᵢ μ =
      Matrix.homogQuadMatrix
        ((∑ i, μ i - 1) • (1 : Matrix (Fin n) (Fin n) ℝ))
        (fun j ↦ (a - ∑ i, μ i • aᵢ i) j)
        (η - ‖a‖ ^ 2 + ∑ i, μ i * (‖aᵢ i‖ ^ 2 - rᵢ i ^ 2)) := by
  rfl

/-- Homogenized `(Fin n ⊕ Unit) × (Fin n ⊕ Unit)` block LMI matrix for the Smallest Enclosing
Ball problem with radius `r` (`η = r ^ 2`). -/
def sebLMI {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ) (μ : Fin m → ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  sebLMI_eta a (r ^ 2) aᵢ rᵢ μ

/-- Definitional expansion of `sebLMI`. -/
lemma sebLMI_def {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ) (μ : Fin m → ℝ) :
    sebLMI a r aᵢ rᵢ μ = sebLMI_eta a (r ^ 2) aᵢ rᵢ μ := by
  rfl

private lemma inhomogQuad_sebLMI_eta_eq {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ) (μ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.inhomogQuad
        ((∑ i, μ i - 1) • (1 : Matrix (Fin n) (Fin n) ℝ))
        (fun j ↦ (a - ∑ i, μ i • aᵢ i) j)
        (η - ‖a‖ ^ 2 + ∑ i, μ i * (‖aᵢ i‖ ^ 2 - rᵢ i ^ 2))
        x.ofLp =
      -‖x - a‖ ^ 2 + η + ∑ i, μ i * (‖x - aᵢ i‖ ^ 2 - rᵢ i ^ 2) := by
  rw [Matrix.inhomogQuad_apply]
  have hquad :
      x.ofLp ⬝ᵥ ((∑ i, μ i - 1) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x.ofLp =
        (∑ i, μ i - 1) * ‖x‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hdot : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
      have hin := EuclideanSpace.inner_eq_star_dotProduct x x
      rw [star_trivial, real_inner_self_eq_norm_sq] at hin
      exact hin.symm
    rw [hdot]
  have hlin :
      (fun j ↦ (a - ∑ i, μ i • aᵢ i) j) ⬝ᵥ x.ofLp =
        ⟪a, x⟫_ℝ - ∑ i, μ i * ⟪aᵢ i, x⟫_ℝ := by
    change (a - ∑ i, μ i • aᵢ i).ofLp ⬝ᵥ x.ofLp = _
    rw [← star_trivial (a - ∑ i, μ i • aᵢ i).ofLp, dotProduct_comm,
      ← EuclideanSpace.inner_eq_star_dotProduct]
    simp only [inner_sub_left, sum_inner, real_inner_smul_left]
  rw [hquad, hlin]
  have hxa : ‖x - a‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪a, x⟫_ℝ + ‖a‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hxai : ∀ i : Fin m, ‖x - aᵢ i‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪aᵢ i, x⟫_ℝ + ‖aᵢ i‖ ^ 2 := fun i ↦ by
    rw [norm_sub_sq_real, real_inner_comm]
  simp_rw [hxai]
  have hsum_split :
      ∑ i : Fin m, μ i * (‖x‖ ^ 2 - 2 * ⟪aᵢ i, x⟫_ℝ + ‖aᵢ i‖ ^ 2 - rᵢ i ^ 2) =
        (∑ i : Fin m, μ i) * ‖x‖ ^ 2 - 2 * (∑ i : Fin m, μ i * ⟪aᵢ i, x⟫_ℝ) +
          ∑ i : Fin m, μ i * (‖aᵢ i‖ ^ 2 - rᵢ i ^ 2) := by
    have hterm : ∀ i : Fin m,
        μ i * (‖x‖ ^ 2 - 2 * ⟪aᵢ i, x⟫_ℝ + ‖aᵢ i‖ ^ 2 - rᵢ i ^ 2) =
          μ i * ‖x‖ ^ 2 - 2 * (μ i * ⟪aᵢ i, x⟫_ℝ) + μ i * (‖aᵢ i‖ ^ 2 - rᵢ i ^ 2) := fun i ↦ by
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
  rw [hxa, hsum_split]
  ring

/-- Positive-semidefiniteness of the block matrix `sebLMI_eta a η aᵢ rᵢ μ` is equivalent to
nonnegativity of the quadratic Lagrangian
`-‖x - a‖ ^ 2 + η + ∑ i, μ i * (‖x - aᵢ i‖ ^ 2 - rᵢ i ^ 2)`
for all `x : EuclideanSpace ℝ (Fin n)`. -/
theorem sebLMI_eta_posSemidef_iff {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ) (μ : Fin m → ℝ) :
    (sebLMI_eta a η aᵢ rᵢ μ).PosSemidef ↔
      ∀ x : EuclideanSpace ℝ (Fin n),
        0 ≤ -‖x - a‖ ^ 2 + η + ∑ i, μ i * (‖x - aᵢ i‖ ^ 2 - rᵢ i ^ 2) := by
  let Q : Matrix (Fin n) (Fin n) ℝ := (∑ i, μ i - 1) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let b : Fin n → ℝ := fun j ↦ (a - ∑ i, μ i • aᵢ i) j
  let c : ℝ := η - ‖a‖ ^ 2 + ∑ i, μ i * (‖aᵢ i‖ ^ 2 - rᵢ i ^ 2)
  have hneg : -Matrix.homogQuadMatrix Q b c = Matrix.homogQuadMatrix (-Q) (-b) (-c) := by
    have hsmul := Matrix.homogQuadMatrix_smul (-1 : ℝ) Q b c
    simpa only [neg_one_smul, neg_one_mul] using hsmul.symm
  have hle : (sebLMI_eta a η aᵢ rᵢ μ).PosSemidef ↔
      Matrix.homogQuadMatrix (-Q) (-b) (-c) ≤ 0 := by
    rw [sebLMI_eta_def]
    change (Matrix.homogQuadMatrix Q b c).PosSemidef ↔ _
    rw [Matrix.le_iff, zero_sub, ← hneg, neg_neg]
  rw [hle, Matrix.homogQuadMatrix_le_zero_iff]
  have hQ : (-Q).IsSymm := (Matrix.isSymm_one.smul _).neg
  rw [and_iff_right hQ]
  constructor
  · intro h x
    have hx := h x.ofLp
    rw [Matrix.inhomogQuad_neg, neg_nonpos] at hx
    rwa [← inhomogQuad_sebLMI_eta_eq a η aᵢ rᵢ μ x]
  · intro h y
    rw [Matrix.inhomogQuad_neg, neg_nonpos]
    have hy := h ((WithLp.equiv 2 (Fin n → ℝ)).symm y)
    rwa [← inhomogQuad_sebLMI_eta_eq a η aᵢ rᵢ μ ((WithLp.equiv 2 (Fin n → ℝ)).symm y)] at hy

/-- Positive-semidefiniteness of the block matrix `sebLMI a r aᵢ rᵢ μ` is equivalent to
nonnegativity of the quadratic Lagrangian
`-‖x - a‖ ^ 2 + r ^ 2 + ∑ i, μ i * (‖x - aᵢ i‖ ^ 2 - rᵢ i ^ 2)`
for all `x : EuclideanSpace ℝ (Fin n)`. -/
theorem sebLMI_posSemidef_iff {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ) (μ : Fin m → ℝ) :
    (sebLMI a r aᵢ rᵢ μ).PosSemidef ↔
      ∀ x : EuclideanSpace ℝ (Fin n),
        0 ≤ -‖x - a‖ ^ 2 + r ^ 2 + ∑ i, μ i * (‖x - aᵢ i‖ ^ 2 - rᵢ i ^ 2) :=
  sebLMI_eta_posSemidef_iff a (r ^ 2) aᵢ rᵢ μ

end SmallestEnclosingBall

end Papers.arxiv_2501_15399

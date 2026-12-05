module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Leblé,
"The hexagonal lattice is universally locally optimal", arXiv:2511.03353 (v1),
https://arxiv.org/abs/2511.03353. Original paper copyright (c) 2025 Thomas Leblé,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Geometry.SpherePacking.ClosePackingLattice
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Regular Hexagon Designs, Periodic Cosine Weights, and Analytic Inequalities

Spherical `2`-design and `5`-design identities for regular hexagons in `ℝ²`, the periodic `2`-design
cosine-weight quadratic inequality for hexagonal shells, constrained unit-vector inner-product
minimization, and universal real-analytic bounds (cubic exponential Taylor lower bound and the sharp
Voronoi triple cosine-sum inequality).

## Main declarations

- **Spherical `2`-designs and regular hexagon moments**: `IsSphericalTwoDesign`,
  `IsSphericalTwoDesign.pos`, `IsSphericalTwoDesign.norm_eq`, `IsSphericalTwoDesign.neg_mem`,
  `IsSphericalTwoDesign.nonempty`, `IsSphericalTwoDesign.sum_div_card`,
  `IsSphericalTwoDesign.sum_inner_sq`, `IsSphericalTwoDesign.sum_div_card_eq_circleAverage`,
  `regularHexagon`, `self_mem_regularHexagon`, `regularHexagon_nonempty`, `card_regularHexagon`,
  `sum_regularHexagon`, `norm_of_mem_regularHexagon`, `neg_mem_regularHexagon`,
  `isSphericalTwoDesign_regularHexagon`, `sum_regularHexagon_inner_sq`,
  `sum_regularHexagon_inner_mul_inner`, `sum_regularHexagon_inner_sq_mul_inner_sq`,
  `sum_regularHexagon_inner_mul_inner_cube`, `sum_regularHexagon_inner_pow_four`,
  `sum_regularHexagon_mvPolynomial_div_six_eq_circleAverage`.
- **Periodic `2`-design cosine weights**: `shellCosWeight`, `shellCosWeight_nonneg`,
  `shellCosWeight_comm`, `shellCosWeight_eq_norm_cexp_sub_one_sq`,
  `shellCosWeight_cyclic_sym_ge`, `sum_regularHexagon_shellCosWeight_inner_sq_ge`.
- **Constrained unit-vector minimization and universal analytic bounds**: `perpUnitVec`,
  `norm_perpUnitVec`, `abs_inner_unit_ge_of_abs_inner_le`, `exists_unit_abs_inner_eq`,
  `cubic_taylor_le_exp`, `sum_one_sub_cos_two_pi_triple_ge`.

## Source correspondence

Corresponds to `localopt_with_CM_all.tex` (`arXiv:2511.03353v1`):
- `sec:a_random_2_design_property`, `eq:2design`, `2designaverage`: `IsSphericalTwoDesign`,
  `IsSphericalTwoDesign.sum_div_card_eq_circleAverage`, `regularHexagon`,
  `isSphericalTwoDesign_regularHexagon`.
- `rem:5design` and `FDLT` moment identities:
  `sum_regularHexagon_mvPolynomial_div_six_eq_circleAverage`, `sum_regularHexagon_inner_sq`,
  `sum_regularHexagon_inner_mul_inner`, `sum_regularHexagon_inner_sq_mul_inner_sq`,
  `sum_regularHexagon_inner_mul_inner_cube`, `sum_regularHexagon_inner_pow_four`.
- `def:wsu`, `lem:geomwk`, `sec:proof_of_lemma_ref_lem_geomwk`, `eq:w12314`:
  `shellCosWeight`, `shellCosWeight_eq_norm_cexp_sub_one_sq`, `shellCosWeight_cyclic_sym_ge`,
  `sum_regularHexagon_shellCosWeight_inner_sq_ge`.
- `claim:muak`, `def:muak`: `perpUnitVec`, `norm_perpUnitVec`, `abs_inner_unit_ge_of_abs_inner_le`,
  `exists_unit_abs_inner_eq`.
- `FDLT` cubic exponential bound and `wsufirstshell` Voronoi cosine-sum lower bound:
  `cubic_taylor_le_exp`, `sum_one_sub_cos_two_pi_triple_ge`.
-/

@[expose] public section

namespace Papers.arxiv_2511_03353

open scoped InnerProductSpace

/-! ### Planar `60°` rotation iterates and coordinate helpers -/

section PlanarHelpers

private lemma inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma planarRot60_iter_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.planarRot60^[0]) x = x := rfl

private lemma planarRot60_iter_one (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.planarRot60^[1]) x =
      WithLp.toLp 2 ![x 0 / 2 - (Real.sqrt 3 / 2) * x 1,
        (Real.sqrt 3 / 2) * x 0 + x 1 / 2] := by
  ext i; fin_cases i <;> simp

private lemma planarRot60_iter_two (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.planarRot60^[2]) x =
      WithLp.toLp 2 ![-x 0 / 2 - (Real.sqrt 3 / 2) * x 1,
        (Real.sqrt 3 / 2) * x 0 - x 1 / 2] := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i <;> simp [Function.iterate_succ_apply'] <;> ring_nf <;> rw [h3] <;> ring

private lemma planarRot60_iter_three (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.planarRot60^[3]) x = -x := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  change EuclideanGeometry.planarRot60 ((EuclideanGeometry.planarRot60^[2]) x) = -x
  rw [planarRot60_iter_two]
  ext i; fin_cases i <;> simp <;> ring_nf <;> rw [h3] <;> ring

private lemma planarRot60_iter_four (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.planarRot60^[4]) x = -(EuclideanGeometry.planarRot60^[1]) x := by
  change (EuclideanGeometry.planarRot60^[3 + 1]) x = _
  rw [Function.iterate_add_apply, planarRot60_iter_three]

private lemma planarRot60_iter_five (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.planarRot60^[5]) x = -(EuclideanGeometry.planarRot60^[2]) x := by
  change (EuclideanGeometry.planarRot60^[3 + 2]) x = _
  rw [Function.iterate_add_apply, planarRot60_iter_three]

private lemma planarRot60_iter_norm (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(EuclideanGeometry.planarRot60^[n]) x‖ = ‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', LinearIsometryEquiv.norm_map, ih]

private lemma planarRot60_iter_eq_self_imp_zero {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : (EuclideanGeometry.planarRot60^[n]) x = x) :
    x = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdiff : (((EuclideanGeometry.planarRot60^[n]) x) 0 - x 0) ^ 2 +
      (((EuclideanGeometry.planarRot60^[n]) x) 1 - x 1) ^ 2 = 0 := by
    rw [hx]; ring
  have hpos : 0 < (x 0 ^ 2 + x 1 ^ 2) → False := by
    intro hp
    interval_cases n
    · rw [planarRot60_iter_one] at hdiff
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdiff
      have hid : (x 0 / 2 - Real.sqrt 3 / 2 * x 1 - x 0) ^ 2 +
          (Real.sqrt 3 / 2 * x 0 + x 1 / 2 - x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        ring_nf; rw [h3]; ring
      linarith
    · rw [planarRot60_iter_two] at hdiff
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdiff
      have hid : (-x 0 / 2 - Real.sqrt 3 / 2 * x 1 - x 0) ^ 2 +
          (Real.sqrt 3 / 2 * x 0 - x 1 / 2 - x 1) ^ 2 = 3 * (x 0 ^ 2 + x 1 ^ 2) := by
        ring_nf; rw [h3]; ring
      linarith
    · rw [planarRot60_iter_three] at hdiff
      simp only [PiLp.neg_apply] at hdiff
      linarith [show (-x 0 - x 0) ^ 2 + (-x 1 - x 1) ^ 2 = 4 * (x 0 ^ 2 + x 1 ^ 2) by ring]
    · rw [planarRot60_iter_four, planarRot60_iter_one] at hdiff
      simp only [PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdiff
      have hid : (-(x 0 / 2 - Real.sqrt 3 / 2 * x 1) - x 0) ^ 2 +
          (-(Real.sqrt 3 / 2 * x 0 + x 1 / 2) - x 1) ^ 2 = 3 * (x 0 ^ 2 + x 1 ^ 2) := by
        ring_nf; rw [h3]; ring
      linarith
    · rw [planarRot60_iter_five, planarRot60_iter_two] at hdiff
      simp only [PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdiff
      have hid : (-(-x 0 / 2 - Real.sqrt 3 / 2 * x 1) - x 0) ^ 2 +
          (-(Real.sqrt 3 / 2 * x 0 - x 1 / 2) - x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        ring_nf; rw [h3]; ring
      linarith
  have hsq0 : x 0 ^ 2 + x 1 ^ 2 = 0 :=
    le_antisymm (not_lt.mp hpos) (by positivity)
  ext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma injective_planarRot60_orbit {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ≠ 0) :
    Function.Injective (fun k : Fin 6 ↦ (EuclideanGeometry.planarRot60^[k.val]) x₀) := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · have hstep : (EuclideanGeometry.planarRot60^[i.val])
        ((EuclideanGeometry.planarRot60^[j.val - i.val]) x₀) =
        (EuclideanGeometry.planarRot60^[i.val]) x₀ := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le h.le, hij.symm]
    have hfix := EuclideanGeometry.planarRot60.injective.iterate i.val hstep
    exact hx₀ (planarRot60_iter_eq_self_imp_zero (by omega) (by omega) hfix)
  · have hstep : (EuclideanGeometry.planarRot60^[j.val])
        ((EuclideanGeometry.planarRot60^[i.val - j.val]) x₀) =
        (EuclideanGeometry.planarRot60^[j.val]) x₀ := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le h.le, hij]
    have hfix := EuclideanGeometry.planarRot60.injective.iterate j.val hstep
    exact hx₀ (planarRot60_iter_eq_self_imp_zero (by omega) (by omega) hfix)

end PlanarHelpers

/-! ### Spherical `2`-designs and circle averages -/

section SphericalTwoDesign

/-- A finite nonempty origin-symmetric subset `S` of the circle of radius `r > 0` in `ℝ²` is a
spherical `2`-design when the average of `s ↦ ⟪s, u⟫_ℝ ^ 2` over `S` equals
`(1 / 2) * r ^ 2 * ‖u‖ ^ 2` for every `u ∈ ℝ²`. -/
def IsSphericalTwoDesign (r : ℝ) (S : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  0 < r ∧ (∀ s ∈ S, ‖s‖ = r) ∧ (∀ s ∈ S, -s ∈ S) ∧ S.Nonempty ∧
    ∀ u : EuclideanSpace ℝ (Fin 2),
      (∑ s ∈ S, ⟪s, u⟫_ℝ ^ 2) / (S.card : ℝ) = (1 / 2) * r ^ 2 * ‖u‖ ^ 2

theorem isSphericalTwoDesign_def (r : ℝ) (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsSphericalTwoDesign r S = (0 < r ∧ (∀ s ∈ S, ‖s‖ = r) ∧ (∀ s ∈ S, -s ∈ S) ∧ S.Nonempty ∧
      ∀ u : EuclideanSpace ℝ (Fin 2),
        (∑ s ∈ S, ⟪s, u⟫_ℝ ^ 2) / (S.card : ℝ) = (1 / 2) * r ^ 2 * ‖u‖ ^ 2) := rfl

@[simp, grind =]
theorem isSphericalTwoDesign_iff {r : ℝ} {S : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsSphericalTwoDesign r S ↔ 0 < r ∧ (∀ s ∈ S, ‖s‖ = r) ∧ (∀ s ∈ S, -s ∈ S) ∧ S.Nonempty ∧
      ∀ u : EuclideanSpace ℝ (Fin 2),
        (∑ s ∈ S, ⟪s, u⟫_ℝ ^ 2) / (S.card : ℝ) = (1 / 2) * r ^ 2 * ‖u‖ ^ 2 := Iff.rfl

/-- The radius `r` of a spherical `2`-design is strictly positive. -/
theorem IsSphericalTwoDesign.pos {r : ℝ} {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsSphericalTwoDesign r S) : 0 < r := h.1

/-- Every element of a spherical `2`-design of radius `r` has Euclidean norm `r`. -/
theorem IsSphericalTwoDesign.norm_eq {r : ℝ} {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsSphericalTwoDesign r S) {s : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ S) : ‖s‖ = r :=
  h.2.1 s hs

/-- Every spherical `2`-design is closed under negation. -/
theorem IsSphericalTwoDesign.neg_mem {r : ℝ} {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsSphericalTwoDesign r S) {s : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ S) : -s ∈ S :=
  h.2.2.1 s hs

/-- Every spherical `2`-design is nonempty. -/
theorem IsSphericalTwoDesign.nonempty {r : ℝ} {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsSphericalTwoDesign r S) : S.Nonempty := h.2.2.2.1

/-- Normalized quadratic inner-product moment identity for a spherical `2`-design. -/
theorem IsSphericalTwoDesign.sum_div_card {r : ℝ} {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsSphericalTwoDesign r S) (u : EuclideanSpace ℝ (Fin 2)) :
    (∑ s ∈ S, ⟪s, u⟫_ℝ ^ 2) / (S.card : ℝ) = (1 / 2) * r ^ 2 * ‖u‖ ^ 2 :=
  h.2.2.2.2 u

/-- Unnormalized quadratic inner-product sum for a spherical `2`-design. -/
theorem IsSphericalTwoDesign.sum_inner_sq {r : ℝ} {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsSphericalTwoDesign r S) (u : EuclideanSpace ℝ (Fin 2)) :
    ∑ s ∈ S, ⟪s, u⟫_ℝ ^ 2 = (1 / 2) * (S.card : ℝ) * r ^ 2 * ‖u‖ ^ 2 := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.nonempty.card_pos.ne'
  have hdiv := h.sum_div_card u
  field_simp [hcard] at hdiv
  linarith

/-- For any spherical `2`-design `S` of radius `r`, the average of `s ↦ ⟪s, u⟫_ℝ ^ 2` over `S`
coincides with its uniform angular average around the circle of radius `r`. -/
theorem IsSphericalTwoDesign.sum_div_card_eq_circleAverage {r : ℝ}
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (h : IsSphericalTwoDesign r S)
    (u : EuclideanSpace ℝ (Fin 2)) :
    (∑ s ∈ S, ⟪s, u⟫_ℝ ^ 2) / (S.card : ℝ) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ], u⟫_ℝ ^ 2 := by
  rw [h.sum_div_card u, norm_sq_fin_two u]
  let F : ℝ → ℝ := fun θ ↦
    (1 / 2) * r ^ 2 * (u 0 ^ 2 + u 1 ^ 2) * θ +
      (1 / 4) * r ^ 2 * (u 0 ^ 2 - u 1 ^ 2) * Real.sin (2 * θ) -
      (1 / 2) * r ^ 2 * u 0 * u 1 * Real.cos (2 * θ)
  let g : ℝ → ℝ := fun θ ↦ ⟪WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ], u⟫_ℝ ^ 2
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (g θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t ↦ (1 / 2) * r ^ 2 * (u 0 ^ 2 + u 1 ^ 2) * t)
        ((1 / 2) * r ^ 2 * (u 0 ^ 2 + u 1 ^ 2) * 1) θ :=
      (hasDerivAt_id θ).const_mul _
    have h2 : HasDerivAt (fun t ↦ (1 / 4) * r ^ 2 * (u 0 ^ 2 - u 1 ^ 2) * Real.sin (2 * t))
        ((1 / 4) * r ^ 2 * (u 0 ^ 2 - u 1 ^ 2) * (Real.cos (2 * θ) * (2 * 1))) θ :=
      ((Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)).const_mul _
    have h3 : HasDerivAt (fun t ↦ (1 / 2) * r ^ 2 * u 0 * u 1 * Real.cos (2 * t))
        ((1 / 2) * r ^ 2 * u 0 * u 1 * (-Real.sin (2 * θ) * (2 * 1))) θ :=
      ((Real.hasDerivAt_cos (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)).const_mul _
    refine ((h1.add h2).sub h3).congr_deriv ?_
    simp only [g, inner_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.cos_two_mul, Real.sin_two_mul]
    linear_combination -r ^ 2 * u 1 ^ 2 * Real.cos_sq_add_sin_sq θ
  have hg_cont : Continuous g := by
    have h_eq : g = fun θ ↦ (r * Real.cos θ * u 0 + r * Real.sin θ * u 1) ^ 2 := by
      ext θ; simp [g, inner_fin_two]
    rw [h_eq]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable _ _)]
  have hsin : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = 0 + (2 : ℕ) * (2 * Real.pi) by push_cast; ring]
    simpa using Real.sin_add_nat_mul_two_pi 0 2
  have hcos : Real.cos (2 * (2 * Real.pi)) = 1 := by
    rw [show 2 * (2 * Real.pi) = 0 + (2 : ℕ) * (2 * Real.pi) by push_cast; ring]
    simpa using Real.cos_add_nat_mul_two_pi 0 2
  simp only [F, hsin, hcos, mul_zero, Real.sin_zero, Real.cos_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

end SphericalTwoDesign

/-! ### Regular hexagons and their `2`-, `4`-, and `5`-design identities -/

section RegularHexagon

/-- The regular hexagon generated by rotating `x₀ ∈ ℝ²` through multiples of `π / 3`. -/
noncomputable def regularHexagon (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.univ : Finset (Fin 6)).image fun k : Fin 6 ↦ (EuclideanGeometry.planarRot60^[k.val]) x₀

theorem regularHexagon_def (x₀ : EuclideanSpace ℝ (Fin 2)) :
    regularHexagon x₀ = (Finset.univ : Finset (Fin 6)).image
      fun k : Fin 6 ↦ (EuclideanGeometry.planarRot60^[k.val]) x₀ := rfl

@[simp, grind =]
theorem mem_regularHexagon_iff {x₀ s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ regularHexagon x₀ ↔ ∃ k : Fin 6, (EuclideanGeometry.planarRot60^[k.val]) x₀ = s := by
  simp [regularHexagon_def]

/-- Every generating vector `x₀` belongs to `regularHexagon x₀`. -/
theorem self_mem_regularHexagon (x₀ : EuclideanSpace ℝ (Fin 2)) : x₀ ∈ regularHexagon x₀ :=
  mem_regularHexagon_iff.mpr ⟨0, rfl⟩

/-- Every regular-hexagon orbit `regularHexagon x₀` is nonempty. -/
theorem regularHexagon_nonempty (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (regularHexagon x₀).Nonempty :=
  ⟨x₀, self_mem_regularHexagon x₀⟩

@[simp]
private lemma regularHexagon_zero :
    regularHexagon (0 : EuclideanSpace ℝ (Fin 2)) = {0} := by
  ext s
  rw [mem_regularHexagon_iff, Finset.mem_singleton]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hs ↦ ⟨0, hs.symm⟩⟩
  have hn := planarRot60_iter_norm k.val (0 : EuclideanSpace ℝ (Fin 2))
  rw [hk, norm_zero, norm_eq_zero] at hn
  exact hn

/-- For any nonzero `x₀ ∈ ℝ²`, `regularHexagon x₀` has cardinality `6`. -/
theorem card_regularHexagon {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ≠ 0) :
    (regularHexagon x₀).card = 6 := by
  rw [regularHexagon_def, Finset.card_image_of_injective _ (injective_planarRot60_orbit hx₀)]
  simp

/-- For any nonzero `x₀ ∈ ℝ²`, summing over `regularHexagon x₀` unfolds bijectively to `Fin 6`. -/
theorem sum_regularHexagon {β : Type*} [AddCommMonoid β] {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ≠ 0) (f : EuclideanSpace ℝ (Fin 2) → β) :
    ∑ s ∈ regularHexagon x₀, f s =
      ∑ k : Fin 6, f ((EuclideanGeometry.planarRot60^[k.val]) x₀) := by
  rw [regularHexagon_def,
    Finset.sum_image fun _ _ _ _ h ↦ injective_planarRot60_orbit hx₀ h]

/-- Every vertex of `regularHexagon x₀` has the same Euclidean norm as `x₀`. -/
theorem norm_of_mem_regularHexagon {x₀ s : EuclideanSpace ℝ (Fin 2)}
    (hs : s ∈ regularHexagon x₀) : ‖s‖ = ‖x₀‖ := by
  rcases mem_regularHexagon_iff.mp hs with ⟨k, rfl⟩
  exact planarRot60_iter_norm k.val x₀

/-- Every regular-hexagon orbit `regularHexagon x₀` is symmetric with respect to the origin. -/
theorem neg_mem_regularHexagon {x₀ s : EuclideanSpace ℝ (Fin 2)}
    (hs : s ∈ regularHexagon x₀) : -s ∈ regularHexagon x₀ := by
  rcases mem_regularHexagon_iff.mp hs with ⟨k, rfl⟩
  rw [mem_regularHexagon_iff]
  fin_cases k
  · exact ⟨3, planarRot60_iter_three x₀⟩
  · exact ⟨4, planarRot60_iter_four x₀⟩
  · exact ⟨5, planarRot60_iter_five x₀⟩
  · exact ⟨0, by simp [planarRot60_iter_three]⟩
  · exact ⟨1, by simp [planarRot60_iter_four]⟩
  · exact ⟨2, by simp [planarRot60_iter_five]⟩

private lemma sum_fin_six {β : Type*} [AddCommMonoid β] (f : Fin 6 → β) :
    ∑ k : Fin 6, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  abel

private lemma sum_orbit_even (x₀ : EuclideanSpace ℝ (Fin 2))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ∀ s, f (-s) = f s) :
    ∑ k : Fin 6, f ((EuclideanGeometry.planarRot60^[k.val]) x₀) =
      2 * (f x₀ + f ((EuclideanGeometry.planarRot60^[1]) x₀) +
        f ((EuclideanGeometry.planarRot60^[2]) x₀)) := by
  rw [sum_fin_six]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
    show (5 : Fin 6).val = 5 from rfl, planarRot60_iter_zero, planarRot60_iter_three,
    planarRot60_iter_four, planarRot60_iter_five, hf]
  ring

private lemma sum_orbit_odd (x₀ : EuclideanSpace ℝ (Fin 2))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ∀ s, f (-s) = -f s) :
    ∑ k : Fin 6, f ((EuclideanGeometry.planarRot60^[k.val]) x₀) = 0 := by
  rw [sum_fin_six]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
    show (5 : Fin 6).val = 5 from rfl, planarRot60_iter_zero, planarRot60_iter_three,
    planarRot60_iter_four, planarRot60_iter_five, hf]
  ring

/-- Quadratic inner-product sum over `regularHexagon x₀`:
`∑ s ∈ regularHexagon x₀, ⟪s, v⟫_ℝ ^ 2 = 3 * ‖x₀‖ ^ 2 * ‖v‖ ^ 2`. -/
theorem sum_regularHexagon_inner_sq (x₀ v : EuclideanSpace ℝ (Fin 2)) :
    ∑ s ∈ regularHexagon x₀, ⟪s, v⟫_ℝ ^ 2 = 3 * ‖x₀‖ ^ 2 * ‖v‖ ^ 2 := by
  by_cases hx₀ : x₀ = 0
  · simp [hx₀]
  · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [sum_regularHexagon hx₀,
      sum_orbit_even x₀ (f := fun s ↦ ⟪s, v⟫_ℝ ^ 2) (fun s ↦ by simp),
      norm_sq_fin_two x₀, norm_sq_fin_two v]
    simp only [planarRot60_iter_one, planarRot60_iter_two, inner_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf; rw [h3]; ring

/-- Bilinear inner-product sum over `regularHexagon x₀`:
`∑ s ∈ regularHexagon x₀, ⟪s, v⟫_ℝ * ⟪s, u⟫_ℝ = 3 * ‖x₀‖ ^ 2 * ⟪u, v⟫_ℝ`. -/
theorem sum_regularHexagon_inner_mul_inner (x₀ v u : EuclideanSpace ℝ (Fin 2)) :
    ∑ s ∈ regularHexagon x₀, ⟪s, v⟫_ℝ * ⟪s, u⟫_ℝ = 3 * ‖x₀‖ ^ 2 * ⟪u, v⟫_ℝ := by
  by_cases hx₀ : x₀ = 0
  · simp [hx₀]
  · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [sum_regularHexagon hx₀,
      sum_orbit_even x₀ (f := fun s ↦ ⟪s, v⟫_ℝ * ⟪s, u⟫_ℝ) (fun s ↦ by simp),
      norm_sq_fin_two x₀, inner_fin_two u v]
    simp only [planarRot60_iter_one, planarRot60_iter_two, inner_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf; rw [h3]; ring

/-- Quartic mixed inner-product sum over `regularHexagon x₀`:
`∑ s ∈ regularHexagon x₀, ⟪s, v⟫_ℝ ^ 2 * ⟪s, u⟫_ℝ ^ 2 =
  (3 / 4) * ‖x₀‖ ^ 4 * ‖v‖ ^ 2 * ‖u‖ ^ 2 + (3 / 2) * ‖x₀‖ ^ 4 * ⟪u, v⟫_ℝ ^ 2`. -/
theorem sum_regularHexagon_inner_sq_mul_inner_sq (x₀ v u : EuclideanSpace ℝ (Fin 2)) :
    ∑ s ∈ regularHexagon x₀, ⟪s, v⟫_ℝ ^ 2 * ⟪s, u⟫_ℝ ^ 2 =
      (3 / 4) * ‖x₀‖ ^ 4 * ‖v‖ ^ 2 * ‖u‖ ^ 2 + (3 / 2) * ‖x₀‖ ^ 4 * ⟪u, v⟫_ℝ ^ 2 := by
  by_cases hx₀ : x₀ = 0
  · simp [hx₀]
  · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3_4 : Real.sqrt 3 ^ 4 = 9 := by rw [show 4 = 2 * 2 by rfl, pow_mul, h3]; norm_num
    have hx4 : ‖x₀‖ ^ 4 = (x₀ 0 ^ 2 + x₀ 1 ^ 2) ^ 2 := by
      rw [show 4 = 2 * 2 by rfl, pow_mul, norm_sq_fin_two]
    rw [sum_regularHexagon hx₀,
      sum_orbit_even x₀ (f := fun s ↦ ⟪s, v⟫_ℝ ^ 2 * ⟪s, u⟫_ℝ ^ 2) (fun s ↦ by simp), hx4,
      norm_sq_fin_two v, norm_sq_fin_two u, inner_fin_two u v]
    simp only [planarRot60_iter_one, planarRot60_iter_two, inner_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf; rw [h3_4, h3]; ring

/-- Quartic inner-product sum `∑ s ∈ regularHexagon x₀, ⟪s, v⟫_ℝ * ⟪s, u⟫_ℝ ^ 3 =
(9 / 4) * ‖x₀‖ ^ 4 * ⟪u, v⟫_ℝ * ‖u‖ ^ 2`. -/
theorem sum_regularHexagon_inner_mul_inner_cube (x₀ v u : EuclideanSpace ℝ (Fin 2)) :
    ∑ s ∈ regularHexagon x₀, ⟪s, v⟫_ℝ * ⟪s, u⟫_ℝ ^ 3 =
      (9 / 4) * ‖x₀‖ ^ 4 * ⟪u, v⟫_ℝ * ‖u‖ ^ 2 := by
  by_cases hx₀ : x₀ = 0
  · simp [hx₀]
  · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3_4 : Real.sqrt 3 ^ 4 = 9 := by rw [show 4 = 2 * 2 by rfl, pow_mul, h3]; norm_num
    have hx4 : ‖x₀‖ ^ 4 = (x₀ 0 ^ 2 + x₀ 1 ^ 2) ^ 2 := by
      rw [show 4 = 2 * 2 by rfl, pow_mul, norm_sq_fin_two]
    rw [sum_regularHexagon hx₀,
      sum_orbit_even x₀ (f := fun s ↦ ⟪s, v⟫_ℝ * ⟪s, u⟫_ℝ ^ 3) (fun s ↦ by simp; ring), hx4,
      norm_sq_fin_two u, inner_fin_two u v]
    simp only [planarRot60_iter_one, planarRot60_iter_two, inner_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf; rw [h3_4, h3]; ring

/-- Fourth-moment identity `∑ s ∈ regularHexagon x₀, ⟪s, u⟫_ℝ ^ 4 =
(9 / 4) * ‖x₀‖ ^ 4 * ‖u‖ ^ 4`. -/
theorem sum_regularHexagon_inner_pow_four (x₀ u : EuclideanSpace ℝ (Fin 2)) :
    ∑ s ∈ regularHexagon x₀, ⟪s, u⟫_ℝ ^ 4 = (9 / 4) * ‖x₀‖ ^ 4 * ‖u‖ ^ 4 := by
  have h := sum_regularHexagon_inner_mul_inner_cube x₀ u u
  simp_rw [show ∀ s : EuclideanSpace ℝ (Fin 2), ⟪s, u⟫_ℝ ^ 4 = ⟪s, u⟫_ℝ * ⟪s, u⟫_ℝ ^ 3
    from fun _ ↦ by ring]
  rw [h, real_inner_self_eq_norm_sq]; ring

/-- For every nonzero `x₀ ∈ ℝ²`, `regularHexagon x₀` is a spherical `2`-design of radius `‖x₀‖`. -/
theorem isSphericalTwoDesign_regularHexagon {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ≠ 0) :
    IsSphericalTwoDesign ‖x₀‖ (regularHexagon x₀) := by
  refine ⟨norm_pos_iff.mpr hx₀, fun _ hs ↦ norm_of_mem_regularHexagon hs,
    fun _ hs ↦ neg_mem_regularHexagon hs, regularHexagon_nonempty x₀, fun u ↦ ?_⟩
  rw [card_regularHexagon hx₀, sum_regularHexagon_inner_sq]
  norm_num; ring

private lemma sum_orbit_monomial_eq_of_norm_eq {a b : ℕ} (hab : a + b ≤ 5)
    {v w : EuclideanSpace ℝ (Fin 2)} (hvw : ‖v‖ = ‖w‖) :
    ∑ k : Fin 6, (((EuclideanGeometry.planarRot60^[k.val]) v) 0) ^ a *
        (((EuclideanGeometry.planarRot60^[k.val]) v) 1) ^ b =
      ∑ k : Fin 6, (((EuclideanGeometry.planarRot60^[k.val]) w) 0) ^ a *
        (((EuclideanGeometry.planarRot60^[k.val]) w) 1) ^ b := by
  rcases Nat.even_or_odd (a + b) with heven | hodd
  · have hsq : v 0 ^ 2 + v 1 ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
      rw [← norm_sq_fin_two v, ← norm_sq_fin_two w, hvw]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3_4 : Real.sqrt 3 ^ 4 = 9 := by rw [show 4 = 2 * 2 by rfl, pow_mul, h3]; norm_num
    have hpar : (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = 1 := by
      rw [← pow_add]; exact heven.neg_one_pow
    have hev : ∀ s : EuclideanSpace ℝ (Fin 2), (-s) 0 ^ a * (-s) 1 ^ b = s 0 ^ a * s 1 ^ b := by
      intro s
      simp only [PiLp.neg_apply]
      calc (-s 0) ^ a * (-s 1) ^ b
          = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ b) * (s 0 ^ a * s 1 ^ b) := by
              rw [neg_eq_neg_one_mul (s 0), neg_eq_neg_one_mul (s 1), mul_pow, mul_pow]; ring
        _ = s 0 ^ a * s 1 ^ b := by rw [hpar, one_mul]
    rw [sum_orbit_even v (f := fun s ↦ s 0 ^ a * s 1 ^ b) hev,
      sum_orbit_even w (f := fun s ↦ s 0 ^ a * s 1 ^ b) hev]
    simp only [planarRot60_iter_one, planarRot60_iter_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rcases heven with ⟨m, hm⟩
    have hm2 : m ≤ 2 := by omega
    interval_cases m
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0 hb0; norm_num
    · have ha2 : a ≤ 2 := by omega
      interval_cases a
      · have hb2 : b = 2 := by omega
        subst hb2; ring_nf; rw [h3]; nlinarith [hsq]
      · have hb1 : b = 1 := by omega
        subst hb1; ring_nf; rw [h3]; ring
      · have hb0 : b = 0 := by omega
        subst hb0; ring_nf; rw [h3]; nlinarith [hsq]
    · have ha4' : a ≤ 4 := by omega
      interval_cases a
      · have hb4' : b = 4 := by omega
        subst hb4'; ring_nf; rw [h3_4, h3]; nlinarith [hsq]
      · have hb3' : b = 3 := by omega
        subst hb3'; ring_nf; rw [h3_4, h3]; ring
      · have hb2' : b = 2 := by omega
        subst hb2'; ring_nf; rw [h3_4, h3]; nlinarith [hsq]
      · have hb1' : b = 1 := by omega
        subst hb1'; ring_nf; rw [h3_4, h3]; ring
      · have hb0' : b = 0 := by omega
        subst hb0'; ring_nf; rw [h3_4, h3]; nlinarith [hsq]
  · have hpar : (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = -1 := by
      rw [← pow_add]; exact hodd.neg_one_pow
    have hod : ∀ s : EuclideanSpace ℝ (Fin 2),
        (-s) 0 ^ a * (-s) 1 ^ b = -(s 0 ^ a * s 1 ^ b) := by
      intro s
      simp only [PiLp.neg_apply]
      calc (-s 0) ^ a * (-s 1) ^ b
          = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ b) * (s 0 ^ a * s 1 ^ b) := by
              rw [neg_eq_neg_one_mul (s 0), neg_eq_neg_one_mul (s 1), mul_pow, mul_pow]; ring
        _ = -(s 0 ^ a * s 1 ^ b) := by rw [hpar, neg_one_mul]
    rw [sum_orbit_odd v (f := fun s ↦ s 0 ^ a * s 1 ^ b) hod,
      sum_orbit_odd w (f := fun s ↦ s 0 ^ a * s 1 ^ b) hod]

private lemma sum_orbit_mvPolynomial_eq_of_norm_eq {P : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ 5) {v w : EuclideanSpace ℝ (Fin 2)} (hvw : ‖v‖ = ‖w‖) :
    ∑ k : Fin 6, MvPolynomial.eval (fun i ↦ ((EuclideanGeometry.planarRot60^[k.val]) v) i) P =
      ∑ k : Fin 6, MvPolynomial.eval (fun i ↦ ((EuclideanGeometry.planarRot60^[k.val]) w) i) P := by
  simp_rw [MvPolynomial.eval_eq', Fin.prod_univ_two]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  have hdeg : d 0 + d 1 ≤ 5 := by
    have hle := (MvPolynomial.le_totalDegree hd).trans hP
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle
  exact sum_orbit_monomial_eq_of_norm_eq hdeg hvw

private noncomputable def circlePoint (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

private lemma norm_circlePoint {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖circlePoint r θ‖ = r := by
  have hsq : ‖circlePoint r θ‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_fin_two]
    simp only [circlePoint, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (circlePoint r θ)]

private lemma planarRot60_iter_circlePoint (r : ℝ) (n : ℕ) (θ : ℝ) :
    (EuclideanGeometry.planarRot60^[n]) (circlePoint r θ) =
      circlePoint r (θ + n * (Real.pi / 3)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    let α : ℝ := θ + ↑n * (Real.pi / 3)
    have hangle : θ + ↑(n + 1) * (Real.pi / 3) = α + Real.pi / 3 := by
      dsimp [α]; push_cast; ring
    rw [hangle]
    ext i
    fin_cases i
    · simp only [EuclideanGeometry.planarRot60_apply, circlePoint, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [Real.cos_add α (Real.pi / 3), Real.cos_pi_div_three, Real.sin_pi_div_three]
      dsimp [α]; ring
    · simp only [EuclideanGeometry.planarRot60_apply, circlePoint, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [Real.sin_add α (Real.pi / 3), Real.cos_pi_div_three, Real.sin_pi_div_three]
      dsimp [α]; ring

/-- Regular hexagons are spherical `5`-designs: for any nonzero `x₀ ∈ ℝ²` and any bivariate real
polynomial `P` of total degree at most `5`, the average of `P` over `regularHexagon x₀` equals its
uniform circle average at radius `‖x₀‖`. -/
theorem sum_regularHexagon_mvPolynomial_div_six_eq_circleAverage
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ≠ 0)
    {P : MvPolynomial (Fin 2) ℝ} (hP : P.totalDegree ≤ 5) :
    (∑ s ∈ regularHexagon x₀, MvPolynomial.eval (fun i ↦ s i) P) / 6 =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        MvPolynomial.eval ![‖x₀‖ * Real.cos θ, ‖x₀‖ * Real.sin θ] P := by
  let g : ℝ → ℝ := fun θ ↦ MvPolynomial.eval ![‖x₀‖ * Real.cos θ, ‖x₀‖ * Real.sin θ] P
  have hg_eq : ∀ θ : ℝ, g θ = MvPolynomial.eval (fun i ↦ circlePoint ‖x₀‖ θ i) P := fun θ ↦
    congrArg (fun v ↦ MvPolynomial.eval v P) (funext fun i ↦ by fin_cases i <;> rfl)
  have hg_cont : Continuous g := by
    have h_exp : g = fun θ ↦ ∑ d ∈ P.support,
        P.coeff d * ((‖x₀‖ * Real.cos θ) ^ d 0 * (‖x₀‖ * Real.sin θ) ^ d 1) := by
      ext θ
      dsimp only [g]
      rw [MvPolynomial.eval_eq']
      exact Finset.sum_congr rfl fun d _ ↦ by rw [Fin.prod_univ_two]; rfl
    rw [h_exp]; fun_prop
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    simp only [g, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hshift : ∀ c : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + c) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := fun c ↦ by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) c,
      hg_per.intervalIntegral_add_eq c 0, zero_add]
  have hsum_int : 6 * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      (2 * Real.pi) * ∑ s ∈ regularHexagon x₀, MvPolynomial.eval (fun i ↦ s i) P := by
    have h6 : 6 * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
        ∑ k : Fin 6, ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + k.val * (Real.pi / 3)) := by
      simp_rw [hshift]; simp [Finset.sum_const]
    rw [h6, ← intervalIntegral.integral_finsetSum
      (f := fun (k : Fin 6) (θ : ℝ) ↦ g (θ + k.val * (Real.pi / 3)))
      fun k _ ↦ (hg_cont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _]
    have hpoint : ∀ θ : ℝ, ∑ k : Fin 6, g (θ + k.val * (Real.pi / 3)) =
        ∑ s ∈ regularHexagon x₀, MvPolynomial.eval (fun i ↦ s i) P := by
      intro θ
      rw [sum_regularHexagon hx₀]
      simp_rw [show ∀ k : Fin 6, g (θ + k.val * (Real.pi / 3)) =
          MvPolynomial.eval
            (fun i ↦ ((EuclideanGeometry.planarRot60^[k.val]) (circlePoint ‖x₀‖ θ)) i) P
        from fun k ↦ by rw [hg_eq, planarRot60_iter_circlePoint]]
      exact sum_orbit_mvPolynomial_eq_of_norm_eq hP (norm_circlePoint (norm_nonneg x₀) θ)
    simp_rw [hpoint, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  change (∑ s ∈ regularHexagon x₀, MvPolynomial.eval (fun i ↦ s i) P) / 6 =
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ
  field_simp [hpi]; linarith

end RegularHexagon

/-! ### Periodic `2`-design cosine weights and quadratic hexagon lower bound -/

section ShellCosWeight

/-- Nonnegative Fourier cosine weight `w_s(k) = 2 * (1 - cos (2 * π * ⟪k, s⟫_ℝ))` associated to a
shell vector `s` and frequency `k` in `ℝ²`. -/
noncomputable def shellCosWeight (s k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * (1 - Real.cos (2 * Real.pi * ⟪k, s⟫_ℝ))

theorem shellCosWeight_def (s k : EuclideanSpace ℝ (Fin 2)) :
    shellCosWeight s k = 2 * (1 - Real.cos (2 * Real.pi * ⟪k, s⟫_ℝ)) := rfl

/-- The Fourier cosine weight `shellCosWeight s k` is always nonnegative. -/
theorem shellCosWeight_nonneg (s k : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ shellCosWeight s k := by
  rw [shellCosWeight_def]
  linarith [Real.cos_le_one (2 * Real.pi * ⟪k, s⟫_ℝ)]

@[simp, grind =]
theorem shellCosWeight_neg_left (s k : EuclideanSpace ℝ (Fin 2)) :
    shellCosWeight (-s) k = shellCosWeight s k := by
  simp [shellCosWeight_def, Real.cos_neg]

@[simp, grind =]
theorem shellCosWeight_neg_right (s k : EuclideanSpace ℝ (Fin 2)) :
    shellCosWeight s (-k) = shellCosWeight s k := by
  simp [shellCosWeight_def, Real.cos_neg]

@[simp, grind =]
theorem shellCosWeight_zero_left (k : EuclideanSpace ℝ (Fin 2)) :
    shellCosWeight 0 k = 0 := by
  simp [shellCosWeight_def]

@[simp, grind =]
theorem shellCosWeight_zero_right (s : EuclideanSpace ℝ (Fin 2)) :
    shellCosWeight s 0 = 0 := by
  simp [shellCosWeight_def]

/-- Symmetry of `shellCosWeight` with respect to its two vector arguments. -/
theorem shellCosWeight_comm (s k : EuclideanSpace ℝ (Fin 2)) :
    shellCosWeight s k = shellCosWeight k s := by
  rw [shellCosWeight_def, shellCosWeight_def, real_inner_comm]

/-- Representation of `shellCosWeight s k` as the squared complex norm
`‖exp (-2 * π * i * ⟪k, s⟫_ℝ) - 1‖ ^ 2`. -/
theorem shellCosWeight_eq_norm_cexp_sub_one_sq (s k : EuclideanSpace ℝ (Fin 2)) :
    shellCosWeight s k = ‖Complex.exp (-2 * Real.pi * Complex.I * ⟪k, s⟫_ℝ) - 1‖ ^ 2 := by
  let θ : ℝ := 2 * Real.pi * ⟪k, s⟫_ℝ
  have hexp : Complex.exp (-2 * Real.pi * Complex.I * ⟪k, s⟫_ℝ) =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    congr 1; simp [θ]; ring
  rw [hexp, Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
  rw [(Complex.ofReal_cos (-θ)).symm, (Complex.ofReal_sin (-θ)).symm, Real.cos_neg, Real.sin_neg]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.one_re,
    Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add, Complex.one_im]
  rw [shellCosWeight_def]
  linear_combination -(Real.cos_sq_add_sin_sq θ)

/-- Elementary symmetric quadratic inequality for the three cosine weights along a triangular
relation `s₃ = s₂ - s₁`. -/
theorem shellCosWeight_cyclic_sym_ge (s₁ s₂ k : EuclideanSpace ℝ (Fin 2)) :
    (1 / 4) * (shellCosWeight s₁ k + shellCosWeight s₂ k + shellCosWeight (s₂ - s₁) k) ^ 2 ≤
      shellCosWeight s₁ k * shellCosWeight s₂ k +
        shellCosWeight s₂ k * shellCosWeight (s₂ - s₁) k +
        shellCosWeight s₁ k * shellCosWeight (s₂ - s₁) k := by
  let θ₁ : ℝ := 2 * Real.pi * ⟪k, s₁⟫_ℝ
  let θ₂ : ℝ := 2 * Real.pi * ⟪k, s₂⟫_ℝ
  have hθ₃ : 2 * Real.pi * ⟪k, s₂ - s₁⟫_ℝ = θ₂ - θ₁ := by
    rw [inner_sub_right]; dsimp [θ₁, θ₂]; ring
  rw [shellCosWeight_def s₁ k, shellCosWeight_def s₂ k, shellCosWeight_def (s₂ - s₁) k, hθ₃]
  change (1 / 4) * (2 * (1 - Real.cos θ₁) + 2 * (1 - Real.cos θ₂) +
      2 * (1 - Real.cos (θ₂ - θ₁))) ^ 2 ≤ _
  rw [Real.cos_sub]
  let c₃ : ℝ := Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁
  have hid : (2 * (1 - Real.cos θ₁) * (2 * (1 - Real.cos θ₂)) +
        2 * (1 - Real.cos θ₂) * (2 * (1 - c₃)) + 2 * (1 - Real.cos θ₁) * (2 * (1 - c₃))) -
      (1 / 4) * (2 * (1 - Real.cos θ₁) + 2 * (1 - Real.cos θ₂) + 2 * (1 - c₃)) ^ 2 =
      (Real.sin θ₁ * (1 - Real.cos θ₂) - Real.sin θ₂ * (1 - Real.cos θ₁)) ^ 2 := by
    dsimp [c₃]
    linear_combination
      -(Real.sin θ₂ ^ 2 + (1 - Real.cos θ₂) ^ 2) * Real.cos_sq_add_sin_sq θ₁ -
        (2 - 2 * Real.cos θ₁) * Real.cos_sq_add_sin_sq θ₂
  linarith [sq_nonneg (Real.sin θ₁ * (1 - Real.cos θ₂) - Real.sin θ₂ * (1 - Real.cos θ₁))]

/-- Weighted quadratic `2`-design lower bound for regular hexagons: for every `x₀, k, v ∈ ℝ²`,
`(1 / 4) * (∑ s ∈ regularHexagon x₀, shellCosWeight s k) * ‖x₀‖ ^ 2 * ‖v‖ ^ 2 ≤
  ∑ s ∈ regularHexagon x₀, shellCosWeight s k * ⟪s, v⟫_ℝ ^ 2`. -/
theorem sum_regularHexagon_shellCosWeight_inner_sq_ge
    (x₀ k v : EuclideanSpace ℝ (Fin 2)) :
    (1 / 4) * (∑ s ∈ regularHexagon x₀, shellCosWeight s k) * ‖x₀‖ ^ 2 * ‖v‖ ^ 2 ≤
      ∑ s ∈ regularHexagon x₀, shellCosWeight s k * ⟪s, v⟫_ℝ ^ 2 := by
  by_cases hx₀ : x₀ = 0
  · simp [hx₀]
  · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    let s₁ : EuclideanSpace ℝ (Fin 2) := x₀
    let s₂ : EuclideanSpace ℝ (Fin 2) := (EuclideanGeometry.planarRot60^[1]) x₀
    have hs₃ : (EuclideanGeometry.planarRot60^[2]) x₀ = s₂ - s₁ := by
      rw [planarRot60_iter_two]; ext i; fin_cases i <;> simp [s₁, s₂] <;> ring
    let w₁ : ℝ := shellCosWeight s₁ k
    let w₂ : ℝ := shellCosWeight s₂ k
    let w₃ : ℝ := shellCosWeight (s₂ - s₁) k
    have hw_sum_eq : ∑ s ∈ regularHexagon x₀, shellCosWeight s k = 2 * (w₁ + w₂ + w₃) := by
      rw [sum_regularHexagon hx₀,
        sum_orbit_even x₀ (f := fun s ↦ shellCosWeight s k) (fun s ↦ shellCosWeight_neg_left s k),
        hs₃]
    let y₁ : ℝ := x₀ 0 * v 0 + x₀ 1 * v 1
    let y₂ : ℝ := -x₀ 1 * v 0 + x₀ 0 * v 1
    let A' : ℝ := (3 / 4) * w₁
    let B : ℝ := (Real.sqrt 3 / 4) * (w₂ - w₃)
    let C' : ℝ := (1 / 2) * (w₂ + w₃) - (1 / 4) * w₁
    have hquad_eq : ∑ s ∈ regularHexagon x₀, shellCosWeight s k * ⟪s, v⟫_ℝ ^ 2 -
        (1 / 4) * (∑ s ∈ regularHexagon x₀, shellCosWeight s k) * ‖x₀‖ ^ 2 * ‖v‖ ^ 2 =
        2 * (A' * y₁ ^ 2 + 2 * B * y₁ * y₂ + C' * y₂ ^ 2) := by
      have hy_norm : (1 / 4) * (2 * (w₁ + w₂ + w₃)) * ‖x₀‖ ^ 2 * ‖v‖ ^ 2 =
          (1 / 4) * (2 * (w₁ + w₂ + w₃)) * (y₁ ^ 2 + y₂ ^ 2) := by
        rw [norm_sq_fin_two x₀, norm_sq_fin_two v]; dsimp [y₁, y₂]; ring
      rw [hw_sum_eq, hy_norm, sum_regularHexagon hx₀,
        sum_orbit_even x₀ (f := fun s ↦ shellCosWeight s k * ⟪s, v⟫_ℝ ^ 2) (fun s ↦ by simp), hs₃]
      have hin1 : ⟪s₁, v⟫_ℝ = y₁ := inner_fin_two x₀ v
      have hin2 : ⟪s₂, v⟫_ℝ = y₁ / 2 + (Real.sqrt 3 / 2) * y₂ := by
        rw [inner_fin_two]
        simp only [s₂, planarRot60_iter_one, Matrix.cons_val_zero, Matrix.cons_val_one, y₁, y₂]
        ring
      have hin3 : ⟪s₂ - s₁, v⟫_ℝ = -y₁ / 2 + (Real.sqrt 3 / 2) * y₂ := by
        rw [inner_sub_left, hin2, hin1]; ring
      change 2 * (w₁ * ⟪s₁, v⟫_ℝ ^ 2 + w₂ * ⟪s₂, v⟫_ℝ ^ 2 + w₃ * ⟪s₂ - s₁, v⟫_ℝ ^ 2) -
        (1 / 4) * (2 * (w₁ + w₂ + w₃)) * (y₁ ^ 2 + y₂ ^ 2) = _
      rw [hin1, hin2, hin3]; dsimp [A', B, C']; ring_nf; rw [h3]; ring
    have hw₁ : 0 ≤ w₁ := shellCosWeight_nonneg _ _
    have hw₂ : 0 ≤ w₂ := shellCosWeight_nonneg _ _
    have hw₃ : 0 ≤ w₃ := shellCosWeight_nonneg _ _
    rcases (by linarith : 0 ≤ w₁ + w₂ + w₃).eq_or_lt with hzero | hpos
    · have hw10 : w₁ = 0 := by linarith
      have hw20 : w₂ = 0 := by linarith
      have hw30 : w₃ = 0 := by linarith
      have hq0 : A' * y₁ ^ 2 + 2 * B * y₁ * y₂ + C' * y₂ ^ 2 = 0 := by
        simp [A', B, C', hw10, hw20, hw30]
      linarith [hquad_eq, hq0]
    · have hcyc := shellCosWeight_cyclic_sym_ge s₁ s₂ k
      have hdet : 0 ≤ A' * C' - B ^ 2 := by
        have hdet_eq : A' * C' - B ^ 2 =
            (3 / 4) * ((w₁ * w₂ + w₂ * w₃ + w₁ * w₃) - (1 / 4) * (w₁ + w₂ + w₃) ^ 2) := by
          dsimp [A', B, C']; ring_nf; rw [h3]; ring
        rw [hdet_eq]; dsimp [w₁, w₂, w₃] at *; linarith
      have hid : (A' + C') * (A' * y₁ ^ 2 + 2 * B * y₁ * y₂ + C' * y₂ ^ 2) =
          (A' * y₁ + B * y₂) ^ 2 + (B * y₁ + C' * y₂) ^ 2 +
            (A' * C' - B ^ 2) * (y₁ ^ 2 + y₂ ^ 2) := by ring
      have hAC : A' + C' = (1 / 2) * (w₁ + w₂ + w₃) := by dsimp [A', C']; ring
      have hprod_nonneg : 0 ≤ (A' + C') * (A' * y₁ ^ 2 + 2 * B * y₁ * y₂ + C' * y₂ ^ 2) := by
        rw [hid]
        positivity
      have hAC_pos : 0 < A' + C' := by linarith
      have hq_nonneg : 0 ≤ A' * y₁ ^ 2 + 2 * B * y₁ * y₂ + C' * y₂ ^ 2 :=
        nonneg_of_mul_nonneg_right hprod_nonneg hAC_pos
      linarith [hquad_eq]

end ShellCosWeight

/-! ### Constrained unit-vector inner-product minimization -/

section UnitVectorMinimization

/-- Counterclockwise unit normal `(-u 1 / ‖u‖, u 0 / ‖u‖)` to `u ∈ ℝ²` (zero at `u = 0`). -/
noncomputable def perpUnitVec (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-u 1 / ‖u‖, u 0 / ‖u‖]

theorem perpUnitVec_def (u : EuclideanSpace ℝ (Fin 2)) :
    perpUnitVec u = WithLp.toLp 2 ![-u 1 / ‖u‖, u 0 / ‖u‖] := rfl

@[simp, grind =]
theorem perpUnitVec_apply (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    perpUnitVec u i = ![-u 1 / ‖u‖, u 0 / ‖u‖] i := rfl

@[simp, grind =]
theorem perpUnitVec_zero : perpUnitVec 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- For every nonzero `u ∈ ℝ²`, `perpUnitVec u` is a unit vector. -/
theorem norm_perpUnitVec {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    ‖perpUnitVec u‖ = 1 := by
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hsq : ‖perpUnitVec u‖ ^ 2 = 1 := by
    rw [norm_sq_fin_two]
    simp only [perpUnitVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hu2 := norm_sq_fin_two u
    field_simp [hnu]; linarith
  nlinarith [norm_nonneg (perpUnitVec u)]

@[simp, grind =]
theorem inner_perpUnitVec_right (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, perpUnitVec u⟫_ℝ = 0 := by
  rw [inner_fin_two]
  simp only [perpUnitVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

@[simp, grind =]
theorem inner_perpUnitVec_left (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪perpUnitVec u, u⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_perpUnitVec_right]

private lemma orthonormal_decomp_inner {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = ⟪x, ‖u‖⁻¹ • u⟫_ℝ * ⟪y, ‖u‖⁻¹ • u⟫_ℝ +
      ⟪x, perpUnitVec u⟫_ℝ * ⟪y, perpUnitVec u⟫_ℝ := by
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hu2 := norm_sq_fin_two u
  simp only [inner_fin_two, PiLp.smul_apply, smul_eq_mul, perpUnitVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hnu]
  linear_combination (x 0 * y 0 + x 1 * y 1) * hu2

/-- Constrained minimization lower bound for `|⟪a, v⟫_ℝ|` over unit vectors `v ∈ ℝ²` satisfying
`|⟪u, v⟫_ℝ| ≤ κ * ‖u‖` for `u ≠ 0` and `κ ∈ [0, 1]`. -/
theorem abs_inner_unit_ge_of_abs_inner_le {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (a : EuclideanSpace ℝ (Fin 2)) {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) (huv : |⟪u, v⟫_ℝ| ≤ κ * ‖u‖) :
    max 0 (|⟪a, perpUnitVec u⟫_ℝ| * Real.sqrt (1 - κ ^ 2) - |⟪a, ‖u‖⁻¹ • u⟫_ℝ| * κ) ≤
      |⟪a, v⟫_ℝ| := by
  refine max_le (abs_nonneg _) ?_
  have hnu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let e₁ : EuclideanSpace ℝ (Fin 2) := ‖u‖⁻¹ • u
  let e₂ : EuclideanSpace ℝ (Fin 2) := perpUnitVec u
  let c : ℝ := ⟪v, e₁⟫_ℝ
  let s : ℝ := ⟪v, e₂⟫_ℝ
  have hc_abs : |c| ≤ κ := by
    have huv' : ⟪u, v⟫_ℝ = ‖u‖ * c := by
      dsimp [c, e₁]
      rw [real_inner_smul_right, real_inner_comm v u, ← mul_assoc,
        mul_inv_cancel₀ hnu_pos.ne', one_mul]
    rw [huv', abs_mul, abs_of_pos hnu_pos] at huv
    exact le_of_mul_le_mul_left (by linarith) hnu_pos
  have hv_sq : c ^ 2 + s ^ 2 = 1 := by
    have hvv := orthonormal_decomp_inner hu v v
    rw [real_inner_self_eq_norm_sq, hv, one_pow] at hvv
    simpa [c, s, e₁, e₂, sq] using hvv.symm
  have hs_abs : Real.sqrt (1 - κ ^ 2) ≤ |s| := by
    have hc2 : c ^ 2 ≤ κ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hκ.1])
    rw [← Real.sqrt_sq_eq_abs, show s ^ 2 = 1 - c ^ 2 by linarith]
    exact Real.sqrt_le_sqrt (by linarith)
  have hav : ⟪a, v⟫_ℝ = ⟪a, e₁⟫_ℝ * c + ⟪a, e₂⟫_ℝ * s := orthonormal_decomp_inner hu a v
  have htri : |⟪a, e₂⟫_ℝ| * |s| - |⟪a, e₁⟫_ℝ| * |c| ≤ |⟪a, v⟫_ℝ| := by
    rw [hav, ← abs_mul, ← abs_mul]
    simpa [sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub (⟪a, e₂⟫_ℝ * s) (-(⟪a, e₁⟫_ℝ * c))
  linarith [mul_le_mul_of_nonneg_left hs_abs (abs_nonneg ⟪a, e₂⟫_ℝ),
    mul_le_mul_of_nonneg_left hc_abs (abs_nonneg ⟪a, e₁⟫_ℝ)]

private lemma construct_unit_in_frame {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    let v := c • (‖u‖⁻¹ • u) + s • perpUnitVec u
    ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = c * ‖u‖ ∧
      ∀ a : EuclideanSpace ℝ (Fin 2),
        ⟪a, v⟫_ℝ = ⟪a, ‖u‖⁻¹ • u⟫_ℝ * c + ⟪a, perpUnitVec u⟫_ℝ * s := by
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  let e₁ : EuclideanSpace ℝ (Fin 2) := ‖u‖⁻¹ • u
  let e₂ : EuclideanSpace ℝ (Fin 2) := perpUnitVec u
  let v : EuclideanSpace ℝ (Fin 2) := c • e₁ + s • e₂
  have he₁₁ : ⟪e₁, e₁⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hnu, one_pow]
  have he₂₂ : ⟪e₂, e₂⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_perpUnitVec hu, one_pow]
  have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := by simp [e₁, e₂, real_inner_smul_left]
  have he₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, he₁₂]
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [v, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        he₁₁, he₂₂, he₁₂, he₂₁, mul_one, mul_zero, add_zero, zero_add]
      linarith
    nlinarith [norm_nonneg v]
  have huv : ⟪u, v⟫_ℝ = c * ‖u‖ := by
    simp only [v, e₁, e₂, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      inner_perpUnitVec_right, mul_zero, add_zero]
    field_simp [hnu]
  refine ⟨hv_norm, huv, fun a ↦ ?_⟩
  simp only [inner_add_right, real_inner_smul_right]
  ring

/-- Attainment of the constrained unit-vector inner-product minimum: for `u ≠ 0`, `a ∈ ℝ²`, and
`κ ∈ [0, 1]`, there exists a unit vector `v` with `|⟪u, v⟫_ℝ| ≤ κ * ‖u‖` achieving
`|⟪a, v⟫_ℝ| = max 0 (|⟪a, perpUnitVec u⟫_ℝ| * √(1 - κ ^ 2) - |⟪a, ‖u‖⁻¹ • u⟫_ℝ| * κ)`. -/
theorem exists_unit_abs_inner_eq {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (a : EuclideanSpace ℝ (Fin 2)) {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 ∧ |⟪u, v⟫_ℝ| ≤ κ * ‖u‖ ∧
      |⟪a, v⟫_ℝ| =
        max 0 (|⟪a, perpUnitVec u⟫_ℝ| * Real.sqrt (1 - κ ^ 2) - |⟪a, ‖u‖⁻¹ • u⟫_ℝ| * κ) := by
  let a₁ : ℝ := ⟪a, ‖u‖⁻¹ • u⟫_ℝ
  let a₂ : ℝ := ⟪a, perpUnitVec u⟫_ℝ
  let σ₁ : ℝ := if 0 ≤ a₁ then -1 else 1
  let σ₂ : ℝ := if 0 ≤ a₂ then 1 else -1
  have hσ₁_sq : σ₁ ^ 2 = 1 := by dsimp [σ₁]; split_ifs <;> norm_num
  have hσ₂_sq : σ₂ ^ 2 = 1 := by dsimp [σ₂]; split_ifs <;> norm_num
  have hσ₁_abs : |σ₁| = 1 := by dsimp [σ₁]; split_ifs <;> norm_num
  have ha₁_mul : a₁ * σ₁ = -|a₁| := by
    dsimp [σ₁]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring
  have ha₂_mul : a₂ * σ₂ = |a₂| := by
    dsimp [σ₂]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hbuild : ∀ t : ℝ, 0 ≤ t → t ≤ κ →
      ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 ∧ |⟪u, v⟫_ℝ| ≤ κ * ‖u‖ ∧
        |⟪a, v⟫_ℝ| = |(|a₂| * Real.sqrt (1 - t ^ 2) - |a₁| * t)| := by
    intro t ht0 htκ
    have ht1 : 0 ≤ 1 - t ^ 2 := by nlinarith [hκ.2]
    let c : ℝ := σ₁ * t
    let s : ℝ := σ₂ * Real.sqrt (1 - t ^ 2)
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      calc c ^ 2 + s ^ 2
          = σ₁ ^ 2 * t ^ 2 + σ₂ ^ 2 * Real.sqrt (1 - t ^ 2) ^ 2 := by ring
        _ = 1 * t ^ 2 + 1 * (1 - t ^ 2) := by rw [hσ₁_sq, hσ₂_sq, Real.sq_sqrt ht1]
        _ = 1 := by ring
    obtain ⟨hv, huv, hav⟩ := construct_unit_in_frame hu hcs
    refine ⟨c • (‖u‖⁻¹ • u) + s • perpUnitVec u, hv, ?_, ?_⟩
    · rw [huv, abs_mul, abs_of_nonneg (norm_nonneg u)]
      have hc_abs : |c| = t := by rw [abs_mul, hσ₁_abs, one_mul, abs_of_nonneg ht0]
      rw [hc_abs]
      exact mul_le_mul_of_nonneg_right htκ (norm_nonneg u)
    · rw [hav a]
      change |a₁ * (σ₁ * t) + a₂ * (σ₂ * Real.sqrt (1 - t ^ 2))| = _
      have hlin : a₁ * (σ₁ * t) + a₂ * (σ₂ * Real.sqrt (1 - t ^ 2)) =
          |a₂| * Real.sqrt (1 - t ^ 2) - |a₁| * t := by
        calc a₁ * (σ₁ * t) + a₂ * (σ₂ * Real.sqrt (1 - t ^ 2))
            = (a₁ * σ₁) * t + (a₂ * σ₂) * Real.sqrt (1 - t ^ 2) := by ring
          _ = |a₂| * Real.sqrt (1 - t ^ 2) - |a₁| * t := by rw [ha₁_mul, ha₂_mul]; ring
      rw [hlin]
  rcases le_or_gt 0 (|a₂| * Real.sqrt (1 - κ ^ 2) - |a₁| * κ) with hnonneg | hneg
  · obtain ⟨v, hv1, hv2, hv3⟩ := hbuild κ hκ.1 le_rfl
    exact ⟨v, hv1, hv2, by rw [hv3, abs_of_nonneg hnonneg, max_eq_right hnonneg]⟩
  · have hmax : max 0 (|a₂| * Real.sqrt (1 - κ ^ 2) - |a₁| * κ) = 0 := max_eq_left hneg.le
    have hsum_pos : 0 < a₁ ^ 2 + a₂ ^ 2 := by
      have ha₁_pos : 0 < |a₁| * κ := by
        have h0 : 0 ≤ |a₂| * Real.sqrt (1 - κ ^ 2) := by positivity
        linarith
      have ha₁_ne : a₁ ≠ 0 := fun h0 ↦ by simp [h0] at ha₁_pos
      positivity
    let D : ℝ := Real.sqrt (a₁ ^ 2 + a₂ ^ 2)
    have hD_pos : 0 < D := Real.sqrt_pos.mpr hsum_pos
    have hD_sq : D ^ 2 = a₁ ^ 2 + a₂ ^ 2 := Real.sq_sqrt hsum_pos.le
    let t : ℝ := |a₂| / D
    have ht0 : 0 ≤ t := by positivity
    have htκ : t ≤ κ := by
      have hsq_lt : (|a₂| * Real.sqrt (1 - κ ^ 2)) ^ 2 < (|a₁| * κ) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
      have h1k : 0 ≤ 1 - κ ^ 2 := by nlinarith [hκ.1, hκ.2]
      rw [mul_pow, sq_abs, Real.sq_sqrt h1k, mul_pow, sq_abs] at hsq_lt
      have ht2 : t ^ 2 < κ ^ 2 := by
        rw [show t ^ 2 = a₂ ^ 2 / D ^ 2 by simp [t, div_pow], hD_sq, div_lt_iff₀ hsum_pos]
        linarith
      nlinarith [hκ.1]
    obtain ⟨v, hv1, hv2, hv3⟩ := hbuild t ht0 htκ
    refine ⟨v, hv1, hv2, ?_⟩
    rw [hv3, hmax]
    have h1t : 1 - t ^ 2 = (|a₁| / D) ^ 2 := by
      simp only [t, div_pow, sq_abs]; field_simp [hD_pos.ne']; linarith [hD_sq]
    rw [h1t, Real.sqrt_sq (by positivity)]
    dsimp [t]
    rw [show |a₂| * (|a₁| / D) - |a₁| * (|a₂| / D) = 0 by ring, abs_zero]

end UnitVectorMinimization

/-! ### Cubic exponential Taylor bound and sharp Voronoi cosine-sum inequality -/

section AnalyticInequalities

/-- Global third-order Taylor lower bound `1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ exp t`
for all `t ∈ ℝ`. -/
theorem cubic_taylor_le_exp (t : ℝ) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
  let g₂ : ℝ → ℝ := fun x ↦ Real.exp x - (1 + x + x ^ 2 / 2)
  let g₃ : ℝ → ℝ := fun x ↦ Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)
  have hg₂_deriv : ∀ x : ℝ, HasDerivAt g₂ (Real.exp x - (1 + x)) x := by
    intro x
    have hp : HasDerivAt (fun y : ℝ ↦ 1 + y + y ^ 2 / 2) (1 + x) x :=
      ((((hasDerivAt_id x).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv
        (by ring)
    exact (Real.hasDerivAt_exp x).sub hp
  have hg₂_mono : Monotone g₂ := by
    refine monotone_of_deriv_nonneg (fun x ↦ (hg₂_deriv x).differentiableAt) fun x ↦ ?_
    rw [(hg₂_deriv x).deriv]; linarith [Real.add_one_le_exp x]
  have hg₂_zero : g₂ 0 = 0 := by simp [g₂]
  have hg₃_deriv : ∀ x : ℝ, HasDerivAt g₃ (g₂ x) x := by
    intro x
    have hp : HasDerivAt (fun y : ℝ ↦ 1 + y + y ^ 2 / 2 + y ^ 3 / 6)
        (1 + x + x ^ 2 / 2) x :=
      (((((hasDerivAt_id x).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv (by ring)
    exact (Real.hasDerivAt_exp x).sub hp
  have hg₃_diff : Differentiable ℝ g₃ := fun x ↦ (hg₃_deriv x).differentiableAt
  have hg₃_zero : g₃ 0 = 0 := by simp [g₃]
  suffices 0 ≤ g₃ t by dsimp [g₃] at this; linarith
  rcases le_total 0 t with ht | ht
  · have hmono : MonotoneOn g₃ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hg₃_diff.continuous.continuousOn
        hg₃_diff.differentiableOn fun x hx ↦ ?_
      rw [interior_Ici] at hx
      rw [(hg₃_deriv x).deriv, ← hg₂_zero]
      exact hg₂_mono hx.le
    exact hg₃_zero ▸ hmono (Set.mem_Ici.mpr le_rfl) ht ht
  · have hanti : AntitoneOn g₃ (Set.Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hg₃_diff.continuous.continuousOn
        hg₃_diff.differentiableOn fun x hx ↦ ?_
      rw [interior_Iic] at hx
      rw [(hg₃_deriv x).deriv, ← hg₂_zero]
      exact hg₂_mono hx.le
    exact hg₃_zero ▸ hanti ht (Set.mem_Iic.mpr le_rfl) ht

private lemma mul_cos_sub_sin_neg {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 4 * Real.pi / 3) :
    x * Real.cos x - Real.sin x < 0 := by
  rcases le_or_gt x Real.pi with hpi | hpi
  · let f : ℝ → ℝ := fun u ↦ u * Real.cos u - Real.sin u
    have hf_deriv : ∀ u : ℝ, HasDerivAt f (-u * Real.sin u) u := fun u ↦
      (((hasDerivAt_id u).mul (Real.hasDerivAt_cos u)).sub (Real.hasDerivAt_sin u)).congr_deriv
        (by dsimp only [id]; ring)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun u ↦ -u * Real.sin u) hx0
      (fun u _ ↦ (hf_deriv u).continuousAt.continuousWithinAt) (fun u _ ↦ hf_deriv u)
    have hsin_pos : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc.1 (hc.2.trans_le hpi)
    have hc_neg : -c * Real.sin c < 0 := by nlinarith [hc.1]
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, sub_zero, sub_zero, eq_div_iff hx0.ne'] at hslope
    change f x < 0
    nlinarith
  · have hcos_le : Real.cos x ≤ -1 / 2 := by
      rw [show x = (x - Real.pi) + Real.pi by ring, Real.cos_add_pi]
      have hle : Real.cos (Real.pi / 3) ≤ Real.cos (x - Real.pi) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
      rw [Real.cos_pi_div_three] at hle; linarith
    have hgt3 : 3 < x := lt_trans Real.pi_gt_three hpi
    have hsin_ge : -1 ≤ Real.sin x := Real.neg_one_le_sin x
    nlinarith

private lemma sin_div_strictAnti {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx : x₁ < x₂)
    (hx₂ : x₂ ≤ 4 * Real.pi / 3) :
    Real.sin x₂ / x₂ < Real.sin x₁ / x₁ := by
  let q : ℝ → ℝ := fun u ↦ Real.sin u / u
  have hq_deriv : ∀ u ∈ Set.Icc x₁ x₂,
      HasDerivAt q ((u * Real.cos u - Real.sin u) / u ^ 2) u := by
    intro u hu
    have hu_ne : u ≠ 0 := (lt_of_lt_of_le hx₁ hu.1).ne'
    exact ((Real.hasDerivAt_sin u).div (hasDerivAt_id u) hu_ne).congr_deriv
      (by dsimp only [id]; ring)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope q
    (fun u ↦ (u * Real.cos u - Real.sin u) / u ^ 2) hx
    (fun u hu ↦ (hq_deriv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ hq_deriv u (Set.Ioo_subset_Icc_self hu))
  have hc0 : 0 < c := lt_trans hx₁ hc.1
  have hc_neg : (c * Real.cos c - Real.sin c) / c ^ 2 < 0 :=
    div_neg_of_neg_of_pos (mul_cos_sub_sin_neg hc0 (hc.2.le.trans hx₂)) (sq_pos_of_pos hc0)
  have hdx : 0 < x₂ - x₁ := sub_pos.mpr hx
  rw [eq_div_iff hdx.ne'] at hslope
  change q x₂ < q x₁
  nlinarith

private lemma one_sub_cos_two_pi_ge_quad_of_endpoints {t₀ t₁ a b : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁ : t₁ ≤ 2 / 3)
    (he₀ : 1 - Real.cos (2 * Real.pi * t₀) = a + b * t₀ ^ 2)
    (he₁ : 1 - Real.cos (2 * Real.pi * t₁) = a + b * t₁ ^ 2)
    {t : ℝ} (ht_lo : t₀ ≤ t) (ht_hi : t ≤ t₁) :
    a + b * t ^ 2 ≤ 1 - Real.cos (2 * Real.pi * t) := by
  let g : ℝ → ℝ := fun u ↦ 1 - Real.cos (2 * Real.pi * u) - (a + b * u ^ 2)
  have hg_deriv : ∀ u : ℝ,
      HasDerivAt g (2 * Real.pi * Real.sin (2 * Real.pi * u) - 2 * b * u) u := by
    intro u
    have hcos : HasDerivAt (fun y ↦ 1 - Real.cos (2 * Real.pi * y))
        (2 * Real.pi * Real.sin (2 * Real.pi * u)) u :=
      (((Real.hasDerivAt_cos (2 * Real.pi * u)).comp u
        ((hasDerivAt_id u).const_mul (2 * Real.pi))).const_sub 1).congr_deriv (by ring)
    have hquad : HasDerivAt (fun y ↦ a + b * y ^ 2) (2 * b * u) u :=
      (((hasDerivAt_pow 2 u).const_mul b).const_add a).congr_deriv (by ring)
    exact hcos.sub hquad
  have hg_cont : Continuous g := Differentiable.continuous fun u ↦ (hg_deriv u).differentiableAt
  obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr ht₀₁.le) hg_cont.continuousOn
  have hg₀ : g t₀ = 0 := by simp [g, he₀]
  have hg₁ : g t₁ = 0 := by simp [g, he₁]
  suffices 0 ≤ g t_min by
    have hle := ht_min ⟨ht_lo, ht_hi⟩
    dsimp [g] at this hle; linarith
  rcases eq_or_lt_of_le ht_min_mem.1 with rfl | hgt₀
  · rw [hg₀]
  · rcases eq_or_lt_of_le ht_min_mem.2 with rfl | hlt₁
    · rw [hg₁]
    · exfalso
      have hloc : IsLocalMin g t_min := ht_min.isLocalMin (Icc_mem_nhds hgt₀ hlt₁)
      have hcrit : 2 * Real.pi * Real.sin (2 * Real.pi * t_min) - 2 * b * t_min = 0 :=
        hloc.hasDerivAt_eq_zero (hg_deriv t_min)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun u ↦ 2 * Real.pi * Real.sin (2 * Real.pi * u) - 2 * b * u) hgt₀
        (fun u _ ↦ (hg_deriv u).continuousAt.continuousWithinAt) (fun u _ ↦ hg_deriv u)
      have hmin_le : g t_min ≤ 0 := hg₀ ▸ ht_min (Set.left_mem_Icc.mpr ht₀₁.le)
      have hslope_le : 2 * Real.pi * Real.sin (2 * Real.pi * ξ) - 2 * b * ξ ≤ 0 := by
        rw [hslope, hg₀, sub_zero]
        exact div_nonpos_of_nonpos_of_nonneg hmin_le (sub_pos.mpr hgt₀).le
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have hξ_pos : 0 < ξ := lt_of_le_of_lt ht₀ hξ.1
      have ht_min_pos : 0 < t_min := lt_trans hξ_pos hξ.2
      have h2pi_le : 2 * Real.pi * t_min ≤ 4 * Real.pi / 3 := by
        have ht_le : t_min ≤ 2 / 3 := hlt₁.le.trans ht₁
        linarith [mul_le_mul_of_nonneg_left ht_le h2pi_pos.le]
      have hanti := sin_div_strictAnti (mul_pos h2pi_pos hξ_pos)
        (mul_lt_mul_of_pos_left hξ.2 h2pi_pos) h2pi_le
      have hq1 : Real.sin (2 * Real.pi * t_min) / (2 * Real.pi * t_min) =
          b / (2 * Real.pi ^ 2) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        linear_combination Real.pi * hcrit
      rw [hq1, div_lt_div_iff₀ (by positivity) (by positivity)] at hanti
      have hpos_prod : 0 < Real.pi * (2 * Real.pi * Real.sin (2 * Real.pi * ξ) - 2 * b * ξ) := by
        linarith
      have hpos_deriv : 0 < 2 * Real.pi * Real.sin (2 * Real.pi * ξ) - 2 * b * ξ :=
        pos_of_mul_pos_right hpos_prod hpi_pos.le
      linarith

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  ring

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]
  ring

private lemma one_sub_cos_two_pi_piece1 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    (27 / 2) * t ^ 2 ≤ 1 - Real.cos (2 * Real.pi * t) := by
  linarith [one_sub_cos_two_pi_ge_quad_of_endpoints (t₀ := 0) (t₁ := 1 / 3)
    (a := 0) (b := 27 / 2) le_rfl (by norm_num) (by norm_num) (by simp)
    (by rw [show 2 * Real.pi * (1 / 3) = 2 * Real.pi / 3 by ring, cos_two_pi_div_three]; norm_num)
    ht0 ht1]

private lemma one_sub_cos_two_pi_piece2 {t : ℝ} (ht0 : 1 / 3 ≤ t) (ht1 : t ≤ 1 / 2) :
    11 / 10 + (18 / 5) * t ^ 2 ≤ 1 - Real.cos (2 * Real.pi * t) :=
  one_sub_cos_two_pi_ge_quad_of_endpoints (t₀ := 1 / 3) (t₁ := 1 / 2)
    (a := 11 / 10) (b := 18 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by rw [show 2 * Real.pi * (1 / 3) = 2 * Real.pi / 3 by ring, cos_two_pi_div_three]; norm_num)
    (by rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]; norm_num)
    ht0 ht1

private lemma one_sub_cos_two_pi_piece3 {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 2 / 3) :
    37 / 14 - (18 / 7) * t ^ 2 ≤ 1 - Real.cos (2 * Real.pi * t) := by
  linarith [one_sub_cos_two_pi_ge_quad_of_endpoints (t₀ := 1 / 2) (t₁ := 2 / 3)
    (a := 37 / 14) (b := -18 / 7) (by norm_num) (by norm_num) le_rfl
    (by rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]; norm_num)
    (by rw [show 2 * Real.pi * (2 / 3) = 4 * Real.pi / 3 by ring, cos_four_pi_div_three]; norm_num)
    ht0 ht1]

private lemma voronoi_cos_sector {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hbound : u + 2 * v ≤ 1) :
    (27 / 4) * (u ^ 2 + v ^ 2 + (u + v) ^ 2) ≤
      (1 - Real.cos (2 * Real.pi * u)) + (1 - Real.cos (2 * Real.pi * v)) +
        (1 - Real.cos (2 * Real.pi * (u + v))) := by
  have hu_le : u ≤ 1 / 3 := by linarith
  have hv_le : v ≤ 1 / 2 := by linarith
  have huv_le : u + v ≤ 2 / 3 := by linarith
  have hcu := one_sub_cos_two_pi_piece1 hu hu_le
  rcases le_total v (1 / 3) with hv1 | hv2
  · have hcv := one_sub_cos_two_pi_piece1 (hu.trans huv) hv1
    rcases le_total (u + v) (1 / 3) with hw1 | hw2
    · have hcw := one_sub_cos_two_pi_piece1 (by linarith) hw1
      have hsq : 0 ≤ u ^ 2 + v ^ 2 + (u + v) ^ 2 := by positivity
      linarith
    · rcases le_total (u + v) (1 / 2) with hw2' | hw3
      · have hcw := one_sub_cos_two_pi_piece2 hw2 hw2'
        have hw_sq : (u + v) ^ 2 ≤ 1 / 4 := by nlinarith [hu, huv]
        have hsq : 0 ≤ u ^ 2 + v ^ 2 := by positivity
        linarith
      · have hcw := one_sub_cos_two_pi_piece3 hw3 huv_le
        let x : ℝ := 1 / 3 - u
        let y : ℝ := 1 / 3 - v
        have hxy_lo : 0 ≤ x + y := by dsimp [x, y]; linarith
        have hxy_hi : x + y ≤ 1 / 6 := by dsimp [x, y]; linarith
        have hpos_xy : 0 ≤ (x + y) * (111 / 14 - (261 / 28) * (x + y)) :=
          mul_nonneg hxy_lo (by linarith)
        have hpos_sq : 0 ≤ (27 / 4) * (x ^ 2 + y ^ 2) := by positivity
        have hid : (27 / 2) * u ^ 2 + (27 / 2) * v ^ 2 + (37 / 14 - (18 / 7) * (u + v) ^ 2) -
            (27 / 4) * (u ^ 2 + v ^ 2 + (u + v) ^ 2) =
            (x + y) * (111 / 14 - (261 / 28) * (x + y)) + (27 / 4) * (x ^ 2 + y ^ 2) := by
          dsimp [x, y]; ring
        linarith
  · have hcv := one_sub_cos_two_pi_piece2 hv2 hv_le
    rcases le_total (u + v) (1 / 2) with hw2 | hw3
    · have hcw := one_sub_cos_two_pi_piece2 (by linarith) hw2
      have hv_sq : v ^ 2 ≤ 1 / 4 := by nlinarith
      have hw_sq : (u + v) ^ 2 ≤ 1 / 4 := by nlinarith
      have hu_sq : 0 ≤ u ^ 2 := sq_nonneg u
      linarith
    · have hcw := one_sub_cos_two_pi_piece3 hw3 huv_le
      let z : ℝ := v - 1 / 3
      let w : ℝ := 1 - u - 2 * v
      have hz0 : 0 ≤ z := by dsimp [z]; linarith
      have hw0 : 0 ≤ w := by dsimp [w]; linarith
      have hw_hi : w ≤ 1 / 3 := by dsimp [w]; linarith
      have hpos_z : 0 ≤ (93 / 70) * z + (1017 / 70) * z ^ 2 + (117 / 14) * z * w := by positivity
      have hpos_w : 0 ≤ w * (111 / 14 - (18 / 7) * w) := mul_nonneg hw0 (by linarith)
      have hid : (27 / 2) * u ^ 2 + (11 / 10 + (18 / 5) * v ^ 2) +
          (37 / 14 - (18 / 7) * (u + v) ^ 2) -
          (27 / 4) * (u ^ 2 + v ^ 2 + (u + v) ^ 2) =
          ((93 / 70) * z + (1017 / 70) * z ^ 2 + (117 / 14) * z * w) +
            w * (111 / 14 - (18 / 7) * w) := by
        dsimp [z, w]; ring
      linarith

private lemma voronoi_cos_nonneg_pair {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd₂ : 2 * u + v ≤ 1) (hd₃ : u + 2 * v ≤ 1) :
    (27 / 4) * (u ^ 2 + v ^ 2 + (u + v) ^ 2) ≤
      (1 - Real.cos (2 * Real.pi * u)) + (1 - Real.cos (2 * Real.pi * v)) +
        (1 - Real.cos (2 * Real.pi * (u + v))) := by
  rcases le_total u v with huv | hvu
  · exact voronoi_cos_sector hu huv hd₃
  · have h := voronoi_cos_sector hv hvu (by linarith)
    rw [add_comm v u] at h
    linarith

private lemma voronoi_cos_two_nonneg {a b c : ℝ} (habc : a + b + c = 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbc : |b - c| ≤ 1) (hca : |c - a| ≤ 1) :
    (27 / 4) * (a ^ 2 + b ^ 2 + c ^ 2) ≤
      (1 - Real.cos (2 * Real.pi * a)) + (1 - Real.cos (2 * Real.pi * b)) +
        (1 - Real.cos (2 * Real.pi * c)) := by
  have hc : c = -(a + b) := by linarith
  have h := voronoi_cos_nonneg_pair ha hb (by linarith [(abs_le.mp hca).1])
    (by linarith [(abs_le.mp hbc).2])
  rw [hc, mul_neg, Real.cos_neg, show (-(a + b)) ^ 2 = (a + b) ^ 2 by ring]
  exact h

private lemma voronoi_cos_zero_sum {a b c : ℝ} (habc : a + b + c = 0)
    (hab : |a - b| ≤ 1) (hbc : |b - c| ≤ 1) (hca : |c - a| ≤ 1) :
    (27 / 4) * (a ^ 2 + b ^ 2 + c ^ 2) ≤
      (1 - Real.cos (2 * Real.pi * a)) + (1 - Real.cos (2 * Real.pi * b)) +
        (1 - Real.cos (2 * Real.pi * c)) := by
  have hneg : ∀ {x y z : ℝ}, (-x) + (-y) + (-z) = 0 →
      (27 / 4) * ((-x) ^ 2 + (-y) ^ 2 + (-z) ^ 2) ≤
        (1 - Real.cos (2 * Real.pi * (-x))) + (1 - Real.cos (2 * Real.pi * (-y))) +
          (1 - Real.cos (2 * Real.pi * (-z))) →
      (27 / 4) * (x ^ 2 + y ^ 2 + z ^ 2) ≤
        (1 - Real.cos (2 * Real.pi * x)) + (1 - Real.cos (2 * Real.pi * y)) +
          (1 - Real.cos (2 * Real.pi * z)) := by
    intro x y z _ h
    simpa only [neg_sq, mul_neg, Real.cos_neg] using h
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    rcases le_total 0 c with hc | hc
  · exact voronoi_cos_two_nonneg habc ha hb hbc hca
  · exact voronoi_cos_two_nonneg habc ha hb hbc hca
  · have h := voronoi_cos_two_nonneg (a := c) (b := a) (c := b) (by linarith) hc ha hab hbc
    linarith
  · refine hneg (by linarith) ?_
    have h := voronoi_cos_two_nonneg (a := -b) (b := -c) (c := -a) (by linarith)
      (neg_nonneg.mpr hb) (neg_nonneg.mpr hc)
      (by rw [abs_le] at hca ⊢; constructor <;> linarith)
      (by rw [abs_le] at hab ⊢; constructor <;> linarith)
    linarith
  · have h := voronoi_cos_two_nonneg (a := b) (b := c) (c := a) (by linarith) hb hc hca hab
    linarith
  · refine hneg (by linarith) ?_
    have h := voronoi_cos_two_nonneg (a := -c) (b := -a) (c := -b) (by linarith)
      (neg_nonneg.mpr hc) (neg_nonneg.mpr ha)
      (by rw [abs_le] at hab ⊢; constructor <;> linarith)
      (by rw [abs_le] at hbc ⊢; constructor <;> linarith)
    linarith
  · exact hneg (by linarith) (voronoi_cos_two_nonneg (by linarith)
      (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)
      (by rw [abs_le] at hbc ⊢; constructor <;> linarith)
      (by rw [abs_le] at hca ⊢; constructor <;> linarith))
  · exact hneg (by linarith) (voronoi_cos_two_nonneg (by linarith)
      (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)
      (by rw [abs_le] at hbc ⊢; constructor <;> linarith)
      (by rw [abs_le] at hca ⊢; constructor <;> linarith))

/-- Sharp Voronoi cosine-sum lower bound: for all `t₁, t₂ ∈ ℝ` satisfying the hexagonal Voronoi
constraints `|t₁ + t₂| ≤ 1`, `|2 * t₂ - t₁| ≤ 1`, and `|2 * t₁ - t₂| ≤ 1`,
`(27 / 4) * (t₁ ^ 2 + t₂ ^ 2 + (t₂ - t₁) ^ 2) ≤
  (1 - cos (2 * π * t₁)) + (1 - cos (2 * π * t₂)) + (1 - cos (2 * π * (t₂ - t₁)))`. -/
theorem sum_one_sub_cos_two_pi_triple_ge {t₁ t₂ : ℝ}
    (h₁ : |t₁ + t₂| ≤ 1) (h₂ : |2 * t₂ - t₁| ≤ 1) (h₃ : |2 * t₁ - t₂| ≤ 1) :
    (27 / 4) * (t₁ ^ 2 + t₂ ^ 2 + (t₂ - t₁) ^ 2) ≤
      (1 - Real.cos (2 * Real.pi * t₁)) + (1 - Real.cos (2 * Real.pi * t₂)) +
        (1 - Real.cos (2 * Real.pi * (t₂ - t₁))) := by
  have h := voronoi_cos_zero_sum (a := t₁) (b := -t₂) (c := t₂ - t₁) (by ring)
    (by simpa [sub_neg_eq_add] using h₁)
    (by rw [abs_le] at h₂ ⊢; constructor <;> linarith)
    (by rw [abs_le] at h₃ ⊢; constructor <;> linarith)
  rw [mul_neg, Real.cos_neg] at h
  linarith [show t₁ ^ 2 + (-t₂) ^ 2 + (t₂ - t₁) ^ 2 = t₁ ^ 2 + t₂ ^ 2 + (t₂ - t₁) ^ 2 by ring]

end AnalyticInequalities

end Papers.arxiv_2511_03353

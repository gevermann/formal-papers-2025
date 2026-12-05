module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linda Green, Yadunand Sreelesh, Saanvi
   Arora, "Enumeration formulas for (3, 6)-fullerenes", arXiv:2501.09170 (v3),
   https://arxiv.org/abs/2501.09170, DOI: https://doi.org/10.61091/ars167-01. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Determinant
public import Papers.arxiv_2501_09170.SphereHomeo
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equivariant Spherical Realizations for 120-Degree Rotations and Reflections

This module constructs equivariant homeomorphisms `OrbifoldQuotient sig ≃ₜ UnitSphere2`
intertwining `120°` rotations and mirror reflections of the hexagonal tiling with orthogonal
transformations of `UnitSphere2` (Propositions 3.2 and 6.1 of `arXiv:2501.09170v3`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2501_09170

open scoped Papers.arxiv_2501_09170

/-! ### Equivariant Spherical Realizations for `120°` Rotations and Reflections -/

/-- Predicate expressing that `r : Plane ≃ᵢ Plane` is a `120°` rotation (clockwise or
counterclockwise) around some center `p : Plane`. -/
@[expose] def IsRotation120 (r : Plane ≃ᵢ Plane) : Prop := ∃ p : Plane,
    (∀ x : Plane, r x = p + hexRot120 (x - p)) ∨
    (∀ x : Plane, r x = p + hexRot120.symm (x - p))

/-- Predicate expressing that `m : Plane ≃ᵢ Plane` is a reflection across a line through `p`
with unit direction vector `u`. -/
@[expose] def IsReflectionPlane (m : Plane ≃ᵢ Plane) : Prop := ∃ p u : Plane, ‖u‖ = 1 ∧
    ∀ x : Plane, m x = p + ((2 * inner ℝ (x - p) u) • u - (x - p))

private lemma hexRot120_add (u v : Plane) : hexRot120 (u + v) = hexRot120 u + hexRot120 v := by
  ext i; change hexRot60 (hexRot60 (u + v)) i = (hexRot60 (hexRot60 u) + hexRot60 (hexRot60 v)) i
  fin_cases i <;> simp <;> ring

private lemma hexRot120_linear (a b : ℝ) (u v : Plane) :
    hexRot120 (a • u + b • v) = a • hexRot120 u + b • hexRot120 v := by
  ext i; change hexRot60 (hexRot60 (a • u + b • v)) i =
    (a • hexRot60 (hexRot60 u) + b • hexRot60 (hexRot60 v)) i
  fin_cases i <;> simp <;> ring

/-- Affine-linear decomposition of the `120°` rotation centered at `p` into translation
`p + hexRot120 (-p)` and linear part `hexRot120 x`. -/
lemma hexRot120_linear_decomp (p x : Plane) :
    p + hexRot120 (x - p) = (p + hexRot120 (-p)) + hexRot120 x := by
  ext i; change (p + hexRot60 (hexRot60 (x - p))) i =
    ((p + hexRot60 (hexRot60 (-p))) + hexRot60 (hexRot60 x)) i
  fin_cases i <;> simp <;> ring

/-- Affine-linear decomposition of the inverse `120°` rotation centered at `p` into translation
`p + hexRot120.symm (-p)` and linear part `hexRot120.symm x`. -/
lemma hexRot120_symm_linear_decomp (p x : Plane) :
    p + hexRot120.symm (x - p) = (p + hexRot120.symm (-p)) + hexRot120.symm x := by
  apply hexRot120.injective; simp only [hexRot120_add, hexRot120.apply_symm_apply]; abel

/-- Trigonometric map `ℝ × ℝ → ℝ³` with three-fold cyclic symmetry on `(2ℤ)²` coordinates. -/
noncomputable def threeFoldVec (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mkVec3 (Real.cos (Real.pi * p.1)) (Real.cos (Real.pi * p.2)) (Real.cos (Real.pi * (p.1 + p.2)))

private lemma cos_three_sum_id (α β : ℝ) : Real.cos α ^ 2 + Real.cos β ^ 2 +
    Real.cos (α + β) ^ 2 - 2 * Real.cos α * Real.cos β * Real.cos (α + β) = 1 := by
  rw [Real.cos_add]
  linear_combination (1 - Real.cos α ^ 2) * (Real.cos_sq_add_sin_sq β) +
    (Real.sin β ^ 2) * (Real.cos_sq_add_sin_sq α)

private lemma quarter_le_norm_sq_threeFoldVec (p : ℝ × ℝ) : 1 / 4 ≤ ‖threeFoldVec p‖ ^ 2 := by
  rw [threeFoldVec, norm_sq_mkVec3]
  by_cases h1 : Real.cos (Real.pi * p.1) ^ 2 + Real.cos (Real.pi * p.2) ^ 2 ≥ 1 / 4
  · linarith [sq_nonneg (Real.cos (Real.pi * (p.1 + p.2)))]
  · push Not at h1
    have ha : Real.cos (Real.pi * p.1) ^ 2 < 1 / 4 := by
      linarith [sq_nonneg (Real.cos (Real.pi * p.2))]
    have hb : Real.cos (Real.pi * p.2) ^ 2 < 1 / 4 := by
      linarith [sq_nonneg (Real.cos (Real.pi * p.1))]
    have hsa : Real.sin (Real.pi * p.1) ^ 2 > 3 / 4 := by
      linarith [Real.cos_sq_add_sin_sq (Real.pi * p.1)]
    have hsb : Real.sin (Real.pi * p.2) ^ 2 > 3 / 4 := by
      linarith [Real.cos_sq_add_sin_sq (Real.pi * p.2)]
    have hprod_cos : (Real.cos (Real.pi * p.1) * Real.cos (Real.pi * p.2)) ^ 2 < 1 / 16 := by
      rw [mul_pow]
      nlinarith [sq_nonneg (Real.cos (Real.pi * p.1)), sq_nonneg (Real.cos (Real.pi * p.2))]
    have hprod_sin : (Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2)) ^ 2 > 9 / 16 := by
      rw [mul_pow]; nlinarith
    have hcos_ab : Real.cos (Real.pi * (p.1 + p.2)) ^ 2 > 1 / 4 := by
      rw [show Real.pi * (p.1 + p.2) = Real.pi * p.1 + Real.pi * p.2 by ring, Real.cos_add]
      set u := Real.cos (Real.pi * p.1) * Real.cos (Real.pi * p.2)
      set v := Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2)
      have hu : -1 / 4 < u ∧ u < 1 / 4 := ⟨by nlinarith, by nlinarith⟩
      rcases mul_pos_iff.mp (by nlinarith : (v - 3 / 4) * (v + 3 / 4) > 0) with
        ⟨hpos, _⟩ | ⟨_, hneg⟩ <;> nlinarith
    linarith [sq_nonneg (Real.cos (Real.pi * p.1)), sq_nonneg (Real.cos (Real.pi * p.2))]

/-- The three-fold vector `threeFoldVec p` has strictly positive norm for every `p : ℝ × ℝ`. -/
theorem norm_threeFoldVec_pos (p : ℝ × ℝ) : 0 < ‖threeFoldVec p‖ :=
  norm_mkVec3_pos_of_norm_sq_pos (by linarith [quarter_le_norm_sq_threeFoldVec p])

/-- Radial projection of `threeFoldVec` onto `UnitSphere2`. -/
noncomputable def threeFoldSphere (p : ℝ × ℝ) : UnitSphere2 :=
  normalizeToSphere (norm_threeFoldVec_pos p)

private lemma threeFoldVec_invariant {p₁ p₂ : ℝ × ℝ} (h : PillowcaseRel p₁ p₂) :
    threeFoldVec p₁ = threeFoldVec p₂ := by
  rcases h with ⟨m₁, m₂, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ <;> dsimp [threeFoldVec]
  · have hab : p₁.1 + p₁.2 = (p₂.1 + p₂.2) + 2 * ((m₁ + m₂ : ℤ) : ℝ) := by push_cast; linarith
    rw [hab, ha, hb, cos_pi_add_two_mul_int, cos_pi_add_two_mul_int, cos_pi_add_two_mul_int]
  · have hab : p₁.1 + p₁.2 = -(p₂.1 + p₂.2) + 2 * ((m₁ + m₂ : ℤ) : ℝ) := by push_cast; linarith
    rw [hab, ha, hb, cos_pi_add_two_mul_int, cos_pi_add_two_mul_int, cos_pi_add_two_mul_int,
      mul_neg, mul_neg, mul_neg, Real.cos_neg, Real.cos_neg, Real.cos_neg]

private lemma threeFoldSphere_invariant {p₁ p₂ : ℝ × ℝ} (h : PillowcaseRel p₁ p₂) :
    threeFoldSphere p₁ = threeFoldSphere p₂ := by
  ext i; simp [threeFoldSphere, normalizeToSphere_coe, threeFoldVec_invariant h]

private lemma norm_eq_of_norm_sq_eq {u v : EuclideanSpace ℝ (Fin 3)}
    (h : ‖u‖ ^ 2 = ‖v‖ ^ 2) : ‖u‖ = ‖v‖ := by
  have h1 : (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) = 0 := by
    linarith [show (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) = ‖u‖ ^ 2 - ‖v‖ ^ 2 by ring]
  rcases mul_eq_zero.mp h1 with h2 | h2 <;> linarith [norm_nonneg u, norm_nonneg v]

private lemma threeFold_cubic_strictAnti {c : ℝ} (hc : c ^ 2 ≤ 1 / 27) :
    StrictAntiOn (fun r : ℝ => 2 * c * r ^ 3 - r ^ 2 + 1) (Set.Icc 0 (Real.sqrt 3)) := by
  intro r₁ hr₁ r₂ hr₂ hlt; have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := by positivity
  have hc_bound : 2 * c * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) < r₁ + r₂ := by
    have hquad_bound : 2 * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) < (r₁ + r₂) * (3 * Real.sqrt 3) := by
      rcases eq_or_lt_of_le hr₁.1 with rfl | hr₁_pos
      · have hr₂_pos : 0 < r₂ := hlt; nlinarith [hr₂.2, hsq3]
      · have h1 : r₁ ^ 2 < r₁ * Real.sqrt 3 := by
          rw [sq]; exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt hr₂.2) hr₁_pos
        have h2 : r₁ * r₂ + r₂ ^ 2 ≤ (r₁ + r₂) * Real.sqrt 3 := by
          have := mul_le_mul_of_nonneg_right hr₂.2 (by linarith : 0 ≤ r₁ + r₂); linarith
        nlinarith [hlt, hsqrt3_pos]
    have hprod_sq : (2 * c * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2)) ^ 2 < (r₁ + r₂) ^ 2 := by
      have hpos1 : 0 ≤ 2 * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) := by nlinarith [hr₁.1, hr₂.1]
      have hpos2 : 0 < r₁ + r₂ := by linarith [hr₁.1]
      calc (2 * c * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2)) ^ 2
          = c ^ 2 * (2 * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2)) ^ 2 := by ring
        _ ≤ (1 / 27) * (2 * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2)) ^ 2 :=
            mul_le_mul_of_nonneg_right hc (sq_nonneg _)
        _ < (1 / 27) * ((r₁ + r₂) * (3 * Real.sqrt 3)) ^ 2 :=
            mul_lt_mul_of_pos_left (sq_lt_sq.mpr (by
              rw [abs_of_nonneg hpos1, abs_of_nonneg (by positivity)]; exact hquad_bound))
              (by positivity)
        _ = (r₁ + r₂) ^ 2 := by linear_combination ((1 / 27 : ℝ) * (r₁ + r₂) ^ 2 * 9) * hsq3
    nlinarith [hr₁.1]
  have hdiff : (2 * c * r₁ ^ 3 - r₁ ^ 2 + 1) - (2 * c * r₂ ^ 3 - r₂ ^ 2 + 1) =
      (r₂ - r₁) * (r₁ + r₂ - 2 * c * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2)) := by ring
  have hpos := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hc_bound); linarith

private lemma threeFold_exists_unique_root {x y z : ℝ} (hsph : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ∃! r : ℝ, r ∈ Set.Ioc (0 : ℝ) (Real.sqrt 3) ∧ 2 * x * y * z * r ^ 3 - r ^ 2 + 1 = 0 := by
  set c := x * y * z; have hc_sq : c ^ 2 ≤ 1 / 27 := by
    have ham1 : 3 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) ≤ (x ^ 2 + y ^ 2 + z ^ 2) ^ 2
      := by
      nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (y ^ 2 - z ^ 2), sq_nonneg (z ^ 2 - x ^ 2)]
    have h9 : 9 * c ^ 2 ≤ (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2)
      := by
      have hc2 : c ^ 2 = x ^ 2 * y ^ 2 * z ^ 2 := by dsimp [c]; ring
      have hd : (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) -
          9 * (x ^ 2 * y ^ 2 * z ^ 2) =
          x ^ 2 * (y ^ 2 - z ^ 2) ^ 2 + y ^ 2 * (z ^ 2 - x ^ 2) ^ 2 + z ^ 2 * (x ^ 2 - y ^ 2) ^ 2
            := by ring
      have hnn : 0 ≤ x ^ 2 * (y ^ 2 - z ^ 2) ^ 2 + y ^ 2 * (z ^ 2 - x ^ 2) ^ 2 +
          z ^ 2 * (x ^ 2 - y ^ 2) ^ 2 := by positivity
      linarith
    rw [hsph, mul_one] at h9; rw [hsph, one_pow] at ham1; linarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := by positivity
  let P : ℝ → ℝ := fun r => 2 * c * r ^ 3 - r ^ 2 + 1; have hP0 : P 0 = 1 := by simp [P]
  have hP3 : P (Real.sqrt 3) ≤ 0 := by
    have hcube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by linear_combination Real.sqrt 3 * hsq3
    have hP3_eq : P (Real.sqrt 3) = 6 * c * Real.sqrt 3 - 2 := by dsimp [P]; rw [hcube, hsq3]; ring
    have h6c : (6 * c * Real.sqrt 3) ^ 2 ≤ 4 := by
      calc (6 * c * Real.sqrt 3) ^ 2 = 36 * c ^ 2 * Real.sqrt 3 ^ 2 := by ring
        _ ≤ 4 := by rw [hsq3]; linarith
    rw [hP3_eq]; nlinarith
  obtain ⟨r, hr_mem, hr_root⟩ := intermediate_value_Icc' (le_of_lt hsqrt3_pos)
    (by unfold P; fun_prop) ⟨hP3, by linarith [hP0]⟩
  have hr_pos : 0 < r := by
    by_contra hle; have hr0 : r = 0 := le_antisymm (not_lt.mp hle) hr_mem.1
    rw [hr0, hP0] at hr_root; norm_num at hr_root
  refine ⟨r, ⟨⟨hr_pos, hr_mem.2⟩, by simpa [P, c, mul_assoc] using hr_root⟩, ?_⟩
  rintro r' ⟨⟨hr'_pos, hr'_le⟩, hr'_root⟩; have hanti := threeFold_cubic_strictAnti hc_sq
  have hr'_eq : P r' = P r := by rw [hr_root]; simpa [P, c, mul_assoc] using hr'_root
  rcases lt_trichotomy r' r with hlt | rfl | hgt
  · exact absurd hr'_eq (ne_of_gt (hanti ⟨le_of_lt hr'_pos, hr'_le⟩ hr_mem hlt))
  · rfl
  · exact absurd hr'_eq (ne_of_lt (hanti hr_mem ⟨le_of_lt hr'_pos, hr'_le⟩ hgt))

private lemma threeFoldSphere_injective {p₁ p₂ : ℝ × ℝ}
    (h : threeFoldSphere p₁ = threeFoldSphere p₂) : PillowcaseRel p₁ p₂ := by
  have hu := sphere_coords_sq_sum (threeFoldSphere p₁)
  set u := (threeFoldSphere p₁ : EuclideanSpace ℝ (Fin 3))
  have hroot : ∀ p : ℝ × ℝ, threeFoldSphere p = threeFoldSphere p₁ →
      ‖threeFoldVec p‖ ∈ Set.Ioc (0 : ℝ) (Real.sqrt 3) ∧
        2 * u 0 * u 1 * u 2 * ‖threeFoldVec p‖ ^ 3 - ‖threeFoldVec p‖ ^ 2 + 1 = 0 := by
    intro p hp; have hvec := normalized_vec_eq_smul (norm_threeFoldVec_pos p) hp
    have hc0 : Real.cos (Real.pi * p.1) = ‖threeFoldVec p‖ * u 0 := by
      simpa [threeFoldVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hvec
    have hc1 : Real.cos (Real.pi * p.2) = ‖threeFoldVec p‖ * u 1 := by
      simpa [threeFoldVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hvec
    have hc2 : Real.cos (Real.pi * (p.1 + p.2)) = ‖threeFoldVec p‖ * u 2 := by
      simpa [threeFoldVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hvec
    have hnorm_le3 : ‖threeFoldVec p‖ ^ 2 ≤ 3 := by
      rw [threeFoldVec, norm_sq_mkVec3]
      nlinarith [Real.cos_sq_le_one (Real.pi * p.1), Real.cos_sq_le_one (Real.pi * p.2),
        Real.cos_sq_le_one (Real.pi * (p.1 + p.2))]
    have hnorm_le_sqrt3 : ‖threeFoldVec p‖ ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_sq (le_of_lt (norm_threeFoldVec_pos p))]; exact Real.sqrt_le_sqrt hnorm_le3
    refine ⟨⟨norm_threeFoldVec_pos p, hnorm_le_sqrt3⟩, ?_⟩
    have hid := cos_three_sum_id (Real.pi * p.1) (Real.pi * p.2)
    rw [show Real.pi * p.1 + Real.pi * p.2 = Real.pi * (p.1 + p.2) by ring, hc0, hc1, hc2] at hid
    linear_combination -hid + ‖threeFoldVec p‖ ^ 2 * hu
  obtain ⟨_, _, huniq⟩ := threeFold_exists_unique_root hu
  have hnorm_eq : ‖threeFoldVec p₁‖ = ‖threeFoldVec p₂‖ :=
    (huniq _ (hroot p₁ rfl)).trans (huniq _ (hroot p₂ h.symm)).symm
  have hvec_eq :=
    normalize_eq_imp_vec_eq (norm_threeFoldVec_pos p₁) (norm_threeFoldVec_pos p₂) h hnorm_eq
  have hcos1 : Real.cos (Real.pi * p₁.1) = Real.cos (Real.pi * p₂.1) := by
    simpa [threeFoldVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hvec_eq
  have hcos2 : Real.cos (Real.pi * p₁.2) = Real.cos (Real.pi * p₂.2) := by
    simpa [threeFoldVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hvec_eq
  have hcos12 : Real.cos (Real.pi * (p₁.1 + p₁.2)) = Real.cos (Real.pi * (p₂.1 + p₂.2)) := by
    simpa [threeFoldVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hvec_eq
  have hsin : Real.sin (Real.pi * p₁.1) * Real.sin (Real.pi * p₁.2) =
      Real.sin (Real.pi * p₂.1) * Real.sin (Real.pi * p₂.2) := by
    have e1 := Real.cos_add (Real.pi * p₁.1) (Real.pi * p₁.2)
    have e2 := Real.cos_add (Real.pi * p₂.1) (Real.pi * p₂.2)
    rw [show Real.pi * p₁.1 + Real.pi * p₁.2 = Real.pi * (p₁.1 + p₁.2) by ring] at e1
    rw [show Real.pi * p₂.1 + Real.pi * p₂.2 = Real.pi * (p₂.1 + p₂.2) by ring] at e2
    linarith [show Real.cos (Real.pi * p₁.1) * Real.cos (Real.pi * p₁.2) =
      Real.cos (Real.pi * p₂.1) * Real.cos (Real.pi * p₂.2) by rw [hcos1, hcos2]]
  exact trig_fiber_eq_of_cos_sin hcos1 hcos2 hsin

private lemma threeFoldSphere_surjective : Function.Surjective threeFoldSphere := by
  rintro ⟨u, hu0⟩; have hu := sphere_coords_sq_sum ⟨u, hu0⟩; dsimp at hu
  rw [mem_sphere_zero_iff_norm] at hu0
  obtain ⟨r, ⟨⟨hr_pos, hr_le3⟩, hroot⟩, _⟩ := threeFold_exists_unique_root hu
  have hr_sq_le3 : r ^ 2 ≤ 3 := by calc r ^ 2 ≤ Real.sqrt 3 ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_pos hr_pos, abs_of_pos (by positivity)]; exact hr_le3)
      _ = 3 := Real.sq_sqrt (by norm_num)
  have hid_xy : (1 - r ^ 2 * u 0 ^ 2) * (1 - r ^ 2 * u 1 ^ 2) =
      (r * u 2 - r ^ 2 * u 0 * u 1) ^ 2 := by linear_combination hroot - r ^ 2 * hu
  have hid_yz : (1 - r ^ 2 * u 1 ^ 2) * (1 - r ^ 2 * u 2 ^ 2) =
      (r * u 0 - r ^ 2 * u 1 * u 2) ^ 2 := by linear_combination hroot - r ^ 2 * hu
  have hid_zx : (1 - r ^ 2 * u 2 ^ 2) * (1 - r ^ 2 * u 0 ^ 2) =
      (r * u 1 - r ^ 2 * u 2 * u 0) ^ 2 := by linear_combination hroot - r ^ 2 * hu
  have hbounds : 0 ≤ 1 - r ^ 2 * u 0 ^ 2 ∧ 0 ≤ 1 - r ^ 2 * u 1 ^ 2 ∧ 0 ≤ 1 - r ^ 2 * u 2 ^ 2 := by
    by_contra hneg
    have hsum : r ^ 2 * u 0 ^ 2 + r ^ 2 * u 1 ^ 2 + r ^ 2 * u 2 ^ 2 ≤ 3 := by
      dsimp; calc r ^ 2 * u.ofLp 0 ^ 2 + r ^ 2 * u.ofLp 1 ^ 2 + r ^ 2 * u.ofLp 2 ^ 2
          = r ^ 2 * (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2) := by ring
        _ = r ^ 2 := by rw [hu, mul_one]
        _ ≤ 3 := hr_sq_le3
    have hcontr : ∀ x y z : ℝ, x + y + z ≤ 3 → 0 ≤ (1 - x) * (1 - y) →
        0 ≤ (1 - z) * (1 - x) → 1 - x < 0 → False := fun x y z hs p1 p3 hx => by
      have hy : 1 - y ≤ 0 := by nlinarith
      have hz : 1 - z ≤ 0 := by nlinarith
      linarith
    rcases not_and_or.mp hneg with h0 | h12
    · exact hcontr (r ^ 2 * u 0 ^ 2) (r ^ 2 * u 1 ^ 2) (r ^ 2 * u 2 ^ 2) hsum
        (by rw [hid_xy]; positivity) (by rw [hid_zx]; positivity) (not_le.mp h0)
    · rcases not_and_or.mp h12 with h1 | h2
      · exact hcontr (r ^ 2 * u 1 ^ 2) (r ^ 2 * u 2 ^ 2) (r ^ 2 * u 0 ^ 2) (by linarith)
          (by rw [hid_yz]; positivity) (by rw [hid_xy]; positivity) (not_le.mp h1)
      · exact hcontr (r ^ 2 * u 2 ^ 2) (r ^ 2 * u 0 ^ 2) (r ^ 2 * u 1 ^ 2) (by linarith)
          (by rw [hid_zx]; positivity) (by rw [hid_yz]; positivity) (not_le.mp h2)
  obtain ⟨a, b, hcos_a, hcos_b, hsin_prod⟩ := arccos_pair_cos_sin
    (by rw [mul_pow r (u 0)]; linarith [hbounds.1])
    (by rw [mul_pow r (u 1)]; linarith [hbounds.2.1])
    (by calc (1 - (r * u 0) ^ 2) * (1 - (r * u 1) ^ 2) =
          (1 - r ^ 2 * u 0 ^ 2) * (1 - r ^ 2 * u 1 ^ 2) := by ring
      _ = (r ^ 2 * u 0 * u 1 - r * u 2) ^ 2 := by rw [hid_xy]; ring)
  refine ⟨(a, b), ?_⟩; have hcos_ab : Real.cos (Real.pi * (a + b)) = r * u 2 := by
    rw [show Real.pi * (a + b) = Real.pi * a + Real.pi * b by ring, Real.cos_add,
      hcos_a, hcos_b, hsin_prod]; ring
  have hvec_eq : threeFoldVec (a, b) = r • u := by
    ext i; fin_cases i <;> simp [threeFoldVec, hcos_a, hcos_b, hcos_ab]
  have hnorm_eq : ‖threeFoldVec (a, b)‖ = r := by
    rw [hvec_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hr_pos), hu0, mul_one]
  ext i
  change ‖threeFoldVec (a, b)‖⁻¹ * threeFoldVec (a, b) i = u i
  rw [hnorm_eq, hvec_eq, PiLp.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (ne_of_gt hr_pos)]

/-- Construct a linear isometry equivalence on `EuclideanSpace ℝ (Fin 3)` from mutually inverse
norm-preserving linear maps. -/
noncomputable def orthoLie3 (f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hadd : ∀ u v, f (u + v) = f u + f v) (hsmul : ∀ (c : ℝ) v, f (c • v) = c • f v)
    (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f)
    (hnorm : ∀ v, ‖f v‖ ^ 2 = ‖v‖ ^ 2) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := f; invFun := g; map_add' := hadd; map_smul' := hsmul; left_inv := hl; right_inv := hr
  norm_map' v := norm_eq_of_norm_sq_eq (hnorm v)

/-- Cyclic coordinate permutation `(v₀, v₁, v₂) ↦ (v₁, v₂, v₀)` as a linear isometry of `ℝ³`. -/
noncomputable def cyclicRotR3 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  orthoLie3 (fun v => mkVec3 (v 1) (v 2) (v 0)) (fun v => mkVec3 (v 2) (v 0) (v 1))
    (fun _ _ => by ext i; fin_cases i <;> simp) (fun _ _ => by ext i; fin_cases i <;> simp)
    (fun _ => by ext i; fin_cases i <;> simp) (fun _ => by ext i; fin_cases i <;> simp)
    (fun v => by rw [norm_sq_mkVec3, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; ring)

private lemma det_cyclicRotR3 : LinearMap.det cyclicRotR3.toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix (PiLp.basisFun 2 ℝ (Fin 3)), Matrix.det_fin_three]
  simp [cyclicRotR3, orthoLie3, mkVec3_apply, LinearMap.toMatrix_apply, PiLp.basisFun_apply,
    PiLp.basisFun_repr]
private lemma cyclicRotR3_pow_three : cyclicRotR3 ^ 3 = 1 := by
  ext v i; change cyclicRotR3 (cyclicRotR3 (cyclicRotR3 v)) i = v i
  fin_cases i <;> simp [cyclicRotR3, orthoLie3]
private lemma cyclicRotR3_ne_one : cyclicRotR3 ≠ 1 := by
  intro h; have h0 := congrArg (fun f => f (mkVec3 1 0 0) 2) h; simp [cyclicRotR3, orthoLie3] at h0

/-- Diagonal sign transformation `diag(s₀, s₁, s₂)` (`sᵢ² = 1`) as a linear isometry of `ℝ³`. -/
noncomputable def diagSignR3 (s₀ s₁ s₂ : ℝ) (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1)
    (hs₂ : s₂ ^ 2 = 1) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  orthoLie3 (fun v => mkVec3 (s₀ * v 0) (s₁ * v 1) (s₂ * v 2))
    (fun v => mkVec3 (s₀ * v 0) (s₁ * v 1) (s₂ * v 2))
    (fun _ _ => by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ => by ext i; fin_cases i <;> simp <;> ring)
    (fun _ => by ext i; fin_cases i <;> simp [← mul_assoc, ← sq, hs₀, hs₁, hs₂])
    (fun _ => by ext i; fin_cases i <;> simp [← mul_assoc, ← sq, hs₀, hs₁, hs₂])
    (fun v => by
      rw [norm_sq_mkVec3, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      linear_combination (v 0 ^ 2) * hs₀ + (v 1 ^ 2) * hs₁ + (v 2 ^ 2) * hs₂)
private lemma det_diagSignR3 (s₀ s₁ s₂ : ℝ) (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1)
    (hs₂ : s₂ ^ 2 = 1) :
    LinearMap.det (diagSignR3 s₀ s₁ s₂ hs₀ hs₁ hs₂).toLinearMap = s₀ * s₁ * s₂ := by
  rw [← LinearMap.det_toMatrix (PiLp.basisFun 2 ℝ (Fin 3)), Matrix.det_fin_three]
  simp [diagSignR3, orthoLie3, LinearMap.toMatrix_apply, PiLp.basisFun_apply, PiLp.basisFun_repr]
private lemma diagSignR3_sq (s₀ s₁ s₂ : ℝ) (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1)
    (hs₂ : s₂ ^ 2 = 1) : diagSignR3 s₀ s₁ s₂ hs₀ hs₁ hs₂ ^ 2 = 1 := by
  ext v i; change diagSignR3 s₀ s₁ s₂ hs₀ hs₁ hs₂ (diagSignR3 s₀ s₁ s₂ hs₀ hs₁ hs₂ v) i = v i
  fin_cases i <;> simp [diagSignR3, orthoLie3, ← mul_assoc, ← sq, hs₀, hs₁, hs₂]

/-- Anti-diagonal signed swap `(v₀, v₁, v₂) ↦ (s₀ v₂, s₁ v₁, s₂ v₀)` as a linear isometry of
`ℝ³`. -/
noncomputable def swapSignR3 (s₀ s₁ s₂ : ℝ) (hs₀₂ : s₀ * s₂ = 1) (hs₀ : s₀ ^ 2 = 1)
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  orthoLie3 (fun v => mkVec3 (s₀ * v 2) (s₁ * v 1) (s₂ * v 0))
    (fun v => mkVec3 (s₀ * v 2) (s₁ * v 1) (s₂ * v 0))
    (fun _ _ => by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ => by ext i; fin_cases i <;> simp <;> ring)
    (fun _ => by ext i; fin_cases i <;> simp [← mul_assoc, ← sq, mul_comm s₂ s₀, hs₀₂, hs₁])
    (fun _ => by ext i; fin_cases i <;> simp [← mul_assoc, ← sq, mul_comm s₂ s₀, hs₀₂, hs₁])
    (fun v => by
      rw [norm_sq_mkVec3, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      linear_combination (v 2 ^ 2) * hs₀ + (v 1 ^ 2) * hs₁ + (v 0 ^ 2) * hs₂)
private lemma det_swapSignR3 (s₀ s₁ s₂ : ℝ) (hs₀₂ : s₀ * s₂ = 1) (hs₀ : s₀ ^ 2 = 1)
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) :
    LinearMap.det (swapSignR3 s₀ s₁ s₂ hs₀₂ hs₀ hs₁ hs₂).toLinearMap = -(s₀ * s₁ * s₂) := by
  rw [← LinearMap.det_toMatrix (PiLp.basisFun 2 ℝ (Fin 3)), Matrix.det_fin_three]
  simp [swapSignR3, orthoLie3, LinearMap.toMatrix_apply, PiLp.basisFun_apply, PiLp.basisFun_repr]
private lemma swapSignR3_sq (s₀ s₁ s₂ : ℝ) (hs₀₂ : s₀ * s₂ = 1) (hs₀ : s₀ ^ 2 = 1)
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) : swapSignR3 s₀ s₁ s₂ hs₀₂ hs₀ hs₁ hs₂ ^ 2 = 1 := by
  ext v i
  change swapSignR3 s₀ s₁ s₂ hs₀₂ hs₀ hs₁ hs₂ (swapSignR3 s₀ s₁ s₂ hs₀₂ hs₀ hs₁ hs₂ v) i = v i
  fin_cases i <;> simp [swapSignR3, orthoLie3, ← mul_assoc, ← sq, mul_comm s₂ s₀, hs₀₂, hs₁]

/-- Unimodular integer change of basis `GL₂(ℤ)` acting linearly on `ℝ × ℝ` as a homeomorphism. -/
noncomputable def unimodularCoordHomeo (a₁₁ a₁₂ a₂₁ a₂₂ : ℤ)
    (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ = 1 ∨ a₁₁ * a₂₂ - a₁₂ * a₂₁ = -1) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := ((a₁₁ : ℝ) * p.1 + (a₁₂ : ℝ) * p.2, (a₂₁ : ℝ) * p.1 + (a₂₂ : ℝ) * p.2)
  invFun q := (((a₁₁ * a₂₂ - a₁₂ * a₂₁ : ℤ) : ℝ) * ((a₂₂ : ℝ) * q.1 - (a₁₂ : ℝ) * q.2),
      ((a₁₁ * a₂₂ - a₁₂ * a₂₁ : ℤ) : ℝ) * (-(a₂₁ : ℝ) * q.1 + (a₁₁ : ℝ) * q.2))
  left_inv p := by
    have hd : ((a₁₁ * a₂₂ - a₁₂ * a₂₁ : ℤ) : ℝ) ^ 2 = 1 := by
      rcases hdet with hd | hd <;> rw [hd] <;> norm_num
    push_cast at hd
    ext <;> { dsimp; push_cast; first | linear_combination p.1 * hd | linear_combination p.2 * hd }
  right_inv q := by
    have hd : ((a₁₁ * a₂₂ - a₁₂ * a₂₁ : ℤ) : ℝ) ^ 2 = 1 := by
      rcases hdet with hd | hd <;> rw [hd] <;> norm_num
    push_cast at hd
    ext <;> { dsimp; push_cast; first | linear_combination q.1 * hd | linear_combination q.2 * hd }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma unimodularCoordHomeo_pillowcaseRel {a₁₁ a₁₂ a₂₁ a₂₂ : ℤ}
    (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ = 1 ∨ a₁₁ * a₂₂ - a₁₂ * a₂₁ = -1) (p₁ p₂ : ℝ × ℝ) :
    PillowcaseRel (unimodularCoordHomeo a₁₁ a₁₂ a₂₁ a₂₂ hdet p₁)
      (unimodularCoordHomeo a₁₁ a₁₂ a₂₁ a₂₂ hdet p₂) ↔ PillowcaseRel p₁ p₂ := by
  let U := unimodularCoordHomeo a₁₁ a₁₂ a₂₁ a₂₂ hdet; constructor
  · intro ⟨n₁, n₂, h⟩; let d : ℤ := a₁₁ * a₂₂ - a₁₂ * a₂₁
    have hL1 : ∀ p : ℝ × ℝ, (U.symm (U p)).1 = p.1 := fun p => congrArg Prod.fst (U.left_inv p)
    have hL2 : ∀ p : ℝ × ℝ, (U.symm (U p)).2 = p.2 := fun p => congrArg Prod.snd (U.left_inv p)
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine ⟨d * (a₂₂ * n₁ - a₁₂ * n₂), d * (-a₂₁ * n₁ + a₁₁ * n₂), Or.inl ?_⟩
      have h1 := hL1 p₁; have h2 := hL1 p₂; have h3 := hL2 p₁; have h4 := hL2 p₂
      dsimp [U, unimodularCoordHomeo] at ha hb h1 h2 h3 h4; rw [ha, hb] at h1 h3; push_cast
      exact ⟨by linear_combination -h1 + h2, by linear_combination -h3 + h4⟩
    · refine ⟨d * (a₂₂ * n₁ - a₁₂ * n₂), d * (-a₂₁ * n₁ + a₁₁ * n₂), Or.inr ?_⟩
      have h1 := hL1 p₁; have h2 := hL1 p₂; have h3 := hL2 p₁; have h4 := hL2 p₂
      dsimp [U, unimodularCoordHomeo] at ha hb h1 h2 h3 h4; rw [ha, hb] at h1 h3; push_cast
      exact ⟨by linear_combination -h1 - h2, by linear_combination -h3 - h4⟩
  · rintro ⟨m₁, m₂, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · refine ⟨a₁₁ * m₁ + a₁₂ * m₂, a₂₁ * m₁ + a₂₂ * m₂, Or.inl ?_⟩
      dsimp [U, unimodularCoordHomeo]; rw [ha, hb]; push_cast; exact ⟨by ring, by ring⟩
    · refine ⟨a₁₁ * m₁ + a₁₂ * m₂, a₂₁ * m₁ + a₂₂ * m₂, Or.inr ?_⟩
      dsimp [U, unimodularCoordHomeo]; rw [ha, hb]; push_cast; exact ⟨by ring, by ring⟩

private lemma int_quad_lt_of_rem_bound {p q d : ℤ} (hd : 0 < d.natAbs)
    (hp : 2 * p.natAbs ≤ d.natAbs) (hq : 2 * q.natAbs ≤ d.natAbs) :
    (p ^ 2 - p * q + q ^ 2).natAbs < d.natAbs ^ 2 := by
  zify [hd] at hp hq ⊢
  have hsq : ∀ r : ℤ, 2 * |r| ≤ |d| → 4 * r ^ 2 ≤ |d| ^ 2 := fun r hr => by
    have h1 : (2 * |r|) ^ 2 ≤ |d| ^ 2 := by gcongr
    linarith [show (2 * |r|) ^ 2 = 4 * r ^ 2 by rw [mul_pow, sq_abs]; ring]
  have hp_sq := hsq p hp; have hq_sq := hsq q hq
  have hnn4 : 0 ≤ p ^ 2 - p * q + q ^ 2 := by
    nlinarith [sq_nonneg (2 * p - q), sq_nonneg q,
      show 4 * (p ^ 2 - p * q + q ^ 2) = (2 * p - q) ^ 2 + 3 * q ^ 2 by ring]
  rw [abs_of_nonneg hnn4]
  nlinarith [sq_nonneg (p + q),
    show 2 * (4 * (p ^ 2 - p * q + q ^ 2)) + 4 * (p + q) ^ 2 = 3 * (4 * p ^ 2 + 4 * q ^ 2) by ring]

private lemma exists_orderThree_unimodular_basis (t₁₁ t₁₂ t₂₁ t₂₂ : ℤ)
    (htr : t₁₁ + t₂₂ = -1) (hdet : t₁₁ * t₂₂ - t₁₂ * t₂₁ = 1) : ∃ a₁₁ a₁₂ a₂₁ a₂₂ : ℤ,
      (a₁₁ * a₂₂ - a₁₂ * a₂₁ = 1 ∨ a₁₁ * a₂₂ - a₁₂ * a₂₁ = -1) ∧
      a₁₁ * t₁₁ + a₁₂ * t₂₁ = a₂₁ ∧ a₁₁ * t₁₂ + a₁₂ * t₂₂ = a₂₂ ∧
      a₂₁ * t₁₁ + a₂₂ * t₂₁ = -a₁₁ - a₂₁ ∧ a₂₁ * t₁₂ + a₂₂ * t₂₂ = -a₁₂ - a₂₂ := by
  let Q : ℤ × ℤ → ℕ := fun v => (t₂₁ * v.1 ^ 2 + (t₂₂ - t₁₁) * v.1 * v.2 - t₁₂ * v.2 ^ 2).natAbs
  have hQ_pos : ∀ v : ℤ × ℤ, v ≠ (0, 0) → 0 < Q v := by
    intro ⟨x, y⟩ hne; have hdisc : 4 * (t₂₁ * x ^ 2 + (t₂₂ - t₁₁) * x * y - t₁₂ * y ^ 2) * t₂₁ =
        (2 * t₂₁ * x + (t₂₂ - t₁₁) * y) ^ 2 + 3 * y ^ 2 := by
      have : (t₂₂ - t₁₁) ^ 2 + 4 * t₁₂ * t₂₁ + 3 = 0 := by
        linear_combination (t₁₁ + t₂₂ - 1) * htr - 4 * hdet
      linear_combination -y ^ 2 * this
    have hnz : t₂₁ * x ^ 2 + (t₂₂ - t₁₁) * x * y - t₁₂ * y ^ 2 ≠ 0 := by
      intro hz; rw [hz, mul_zero, zero_mul] at hdisc; have hy0 : y = 0 := by nlinarith
      have hx0 : x = 0 := by
        have ht21 : t₂₁ ≠ 0 := by
          intro h0; rw [h0, mul_zero, sub_zero] at hdet
          have : (t₁₁ - t₂₂) ^ 2 = (t₁₁ + t₂₂) ^ 2 - 4 * (t₁₁ * t₂₂) := by ring
          rw [htr, hdet] at this; nlinarith
        rw [hy0] at hdisc
        have h2x : 2 * t₂₁ * x = 0 := sq_eq_zero_iff.mp (by linarith : (2 * t₂₁ * x) ^ 2 = 0)
        exact (mul_eq_zero.mp h2x).resolve_left (by omega)
      exact hne (Prod.ext hx0 hy0)
    exact Int.natAbs_pos.mpr hnz
  classical
  have hex_min : ∃ n : ℕ, ∃ v : ℤ × ℤ, v ≠ (0, 0) ∧ Q v = n := ⟨Q (1, 0), (1, 0), by decide, rfl⟩
  obtain ⟨v₁, hv₁_ne, hv₁_min⟩ := Nat.find_spec hex_min
  have hmin : ∀ w : ℤ × ℤ, w ≠ (0, 0) → Q v₁ ≤ Q w := fun w hw => by
    rw [hv₁_min]; exact Nat.find_min' hex_min ⟨w, hw, rfl⟩
  let v₂ : ℤ × ℤ := (t₁₁ * v₁.1 + t₁₂ * v₁.2, t₂₁ * v₁.1 + t₂₂ * v₁.2)
  have hQv₁_eq : Q v₁ = (v₁.1 * v₂.2 - v₁.2 * v₂.1).natAbs := by dsimp [Q, v₂]; congr 1; ring
  set d := v₁.1 * v₂.2 - v₁.2 * v₂.1
  have hd_pos : 0 < d.natAbs := by rw [← hQv₁_eq]; exact hQ_pos v₁ hv₁_ne
  have hQ_lin : ∀ p q : ℤ, Q (p * v₁.1 + q * v₂.1, p * v₁.2 + q * v₂.2) =
      (p ^ 2 - p * q + q ^ 2).natAbs * Q v₁ := by
    intro p q; dsimp [Q]; set q0 := t₂₁ * v₁.1 ^ 2 + (t₂₂ - t₁₁) * v₁.1 * v₁.2 - t₁₂ * v₁.2 ^ 2
    have hid : t₂₁ * (p * v₁.1 + q * v₂.1) ^ 2 +
          (t₂₂ - t₁₁) * (p * v₁.1 + q * v₂.1) * (p * v₁.2 + q * v₂.2) -
          t₁₂ * (p * v₁.2 + q * v₂.2) ^ 2 = (p ^ 2 - p * q + q ^ 2) * q0 := by
      dsimp [v₂, q0]; linear_combination (q ^ 2 * q0) * hdet + (p * q * q0) * htr
    rw [hid, Int.natAbs_mul]
  have hd_le1 : d.natAbs ≤ 1 := by
    by_contra hgt; have hd2 : 2 ≤ d.natAbs := by omega
    have hcop_or : ¬ (d ∣ v₁.1 ∧ d ∣ v₁.2) := by
      rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
      have hk_ne : (k₁, k₂) ≠ (0, 0) := fun hk0 => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk0
        rw [mul_zero] at hk₁ hk₂; exact hv₁_ne (Prod.ext hk₁ hk₂)
      have hQv : Q v₁ = d.natAbs ^ 2 * Q (k₁, k₂) := by
        dsimp [Q]; have hpoly : t₂₁ * v₁.1 ^ 2 + (t₂₂ - t₁₁) * v₁.1 * v₁.2 - t₁₂ * v₁.2 ^ 2 =
            d ^ 2 * (t₂₁ * k₁ ^ 2 + (t₂₂ - t₁₁) * k₁ * k₂ - t₁₂ * k₂ ^ 2) := by
          rw [hk₁, hk₂]; ring
        rw [hpoly, Int.natAbs_mul, Int.natAbs_pow]
      have hQk_pos : 0 < Q (k₁, k₂) := hQ_pos (k₁, k₂) hk_ne
      have hQk_le : Q v₁ ≤ Q (k₁, k₂) := hmin (k₁, k₂) hk_ne
      nlinarith
    have hex_w₀ : ∃ w₀ : ℤ × ℤ,
        ¬ (d ∣ w₀.1 * v₂.2 - w₀.2 * v₂.1 ∧ d ∣ -w₀.1 * v₁.2 + w₀.2 * v₁.1) := by
      by_cases h1 : d ∣ v₁.1
      · exact ⟨(1, 0), fun ⟨_, h2⟩ => hcop_or ⟨h1, dvd_neg.mp (by simpa using h2)⟩⟩
      · exact ⟨(0, 1), fun ⟨_, h2⟩ => h1 (by simpa using h2)⟩
    obtain ⟨w₀, hw₀_ndiv⟩ := hex_w₀
    let P₀ := w₀.1 * v₂.2 - w₀.2 * v₂.1; let Q₀ := -w₀.1 * v₁.2 + w₀.2 * v₁.1
    let kp : ℤ := round ((P₀ : ℝ) / d); let kq : ℤ := round ((Q₀ : ℝ) / d)
    let p : ℤ := P₀ - d * kp; let q : ℤ := Q₀ - d * kq
    let w : ℤ × ℤ := (w₀.1 - kp * v₁.1 - kq * v₂.1, w₀.2 - kp * v₁.2 - kq * v₂.2)
    have hdw1 : d * w.1 = p * v₁.1 + q * v₂.1 := by dsimp [d, P₀, Q₀, p, q, w]; ring
    have hdw2 : d * w.2 = p * v₁.2 + q * v₂.2 := by dsimp [d, P₀, Q₀, p, q, w]; ring
    have hd_ne : d ≠ 0 := Int.natAbs_pos.mp hd_pos
    have hw_ne : w ≠ (0, 0) := by
      intro hw0; rw [hw0] at hdw1 hdw2; simp only [mul_zero] at hdw1 hdw2
      have hp0 : p = 0 := (mul_eq_zero.mp (by
        have h : d * p = v₂.2 * (p * v₁.1 + q * v₂.1) - v₂.1 * (p * v₁.2 + q * v₂.2) := by
          dsimp [d]; ring
        rw [← hdw1, ← hdw2, mul_zero, mul_zero, sub_zero] at h; exact h)).resolve_left hd_ne
      have hq0 : q = 0 := (mul_eq_zero.mp (by
        have h : d * q = -v₁.2 * (p * v₁.1 + q * v₂.1) + v₁.1 * (p * v₁.2 + q * v₂.2) := by
          dsimp [d]; ring
        rw [← hdw1, ← hdw2, mul_zero, mul_zero, add_zero] at h; exact h)).resolve_left hd_ne
      exact hw₀_ndiv ⟨⟨kp, by linarith [show p = P₀ - d * kp from rfl]⟩,
        ⟨kq, by linarith [show q = Q₀ - d * kq from rfl]⟩⟩
    have hdR_ne : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd_ne
    have hrem_b : ∀ A : ℤ, 2 * (A - d * round ((A : ℝ) / d)).natAbs ≤ d.natAbs := fun A => by
      have hab := abs_sub_round ((A : ℝ) / d)
      have hab2 : |((A - d * round ((A : ℝ) / d) : ℤ) : ℝ)| * 2 ≤ |(d : ℝ)| := by
        have hR : ((A - d * round ((A : ℝ) / d) : ℤ) : ℝ) =
            ((A : ℝ) / (d : ℝ) - (round ((A : ℝ) / d) : ℝ)) * (d : ℝ) := by
          rw [Int.cast_sub, Int.cast_mul, sub_mul, div_mul_cancel₀ _ hdR_ne]; ring
        rw [hR, abs_mul]; nlinarith [abs_nonneg (d : ℝ)]
      have hab3 : ((2 * (A - d * round ((A : ℝ) / d)).natAbs : ℕ) : ℝ) ≤ (d.natAbs : ℕ) := by
        have h1 : (((A - d * round ((A : ℝ) / d)).natAbs : ℕ) : ℝ) =
            |((A - d * round ((A : ℝ) / d) : ℤ) : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        have h2 : ((d.natAbs : ℕ) : ℝ) = |(d : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [Nat.cast_mul, Nat.cast_ofNat, h1, h2]; linarith
      exact Int.ofNat_le.mp (Int.cast_le.mp hab3)
    have hQw_scale : d.natAbs ^ 2 * Q w = (p ^ 2 - p * q + q ^ 2).natAbs * Q v₁ := by
      have h1 : Q (d * w.1, d * w.2) = d.natAbs ^ 2 * Q w := by
        dsimp [Q]; have : t₂₁ * (d * w.1) ^ 2 + (t₂₂ - t₁₁) * (d * w.1) * (d * w.2) -
            t₁₂ * (d * w.2) ^ 2 = d ^ 2 * (t₂₁ * w.1 ^ 2 + (t₂₂ - t₁₁) * w.1 * w.2 -
            t₁₂ * w.2 ^ 2) := by ring
        rw [this, Int.natAbs_mul, Int.natAbs_pow]
      rw [← h1, hdw1, hdw2, hQ_lin]
    have hpq_lt : (p ^ 2 - p * q + q ^ 2).natAbs < d.natAbs ^ 2 :=
      int_quad_lt_of_rem_bound hd_pos (hrem_b P₀) (hrem_b Q₀)
    have hQv₁_pos : 0 < Q v₁ := hQ_pos v₁ hv₁_ne; have hQw_le := hmin w hw_ne; nlinarith
  have hdet_neg_d :
      v₁.2 * (v₁.2 * t₁₂ - v₁.1 * t₂₂) - (-v₁.1) * (v₁.2 * t₁₁ - v₁.1 * t₂₁) = -d := by
    dsimp [d, v₂]; ring
  refine ⟨v₁.2, -v₁.1, v₁.2 * t₁₁ - v₁.1 * t₂₁, v₁.2 * t₁₂ - v₁.1 * t₂₂, ?_, by ring, by ring,
    ?_, ?_⟩
  · rcases Int.natAbs_eq d with h | h <;> rw [hdet_neg_d] <;> [right; left] <;> omega
  · linear_combination (v₁.2 * t₁₁ - v₁.1 * t₂₁) * htr - v₁.2 * hdet
  · linear_combination (v₁.2 * t₁₂ - v₁.1 * t₂₂) * htr + v₁.1 * hdet

/-- An isometry `f : Plane ≃ᵢ Plane` satisfying `PreservesSpecial sig f` maps `0` to
`hexCenter w₀` for some `w₀ ∈ specialLattice sig`. -/
lemma exists_hexCenter_of_image_zero (sig : Signature) (f : Plane ≃ᵢ Plane)
    (hspec : PreservesSpecial sig f) : ∃ w₀ ∈ specialLattice sig, hexCenter w₀ = f 0 := by
  have hmem : f 0 ∈ hexCenter '' (specialLattice sig : Set HexCoord) := by
    rw [← hspec]; exact ⟨0, ⟨(0, 0), zero_mem _, hexCenter_zero⟩, rfl⟩
  rcases hmem with ⟨w₀, hw₀, heq⟩; exact ⟨w₀, hw₀, heq⟩

private lemma latticeMatrixOfSpecPreserving (sig : Signature) (f : Plane ≃ᵢ Plane)
    (σ : Plane → Plane) (hspec : PreservesSpecial sig f) (hf_lin : ∀ x : Plane, f x - f 0 = σ x)
    (hσ_lin : ∀ a b : ℝ, σ (a • latticeVec1 sig + b • latticeVec2 sig) =
      a • σ (latticeVec1 sig) + b • σ (latticeVec2 sig)) :
    ∃ (m₁₀ m₂₀ t₁₁ t₁₂ t₂₁ t₂₂ : ℤ),
      f 0 = hexCenter (m₂₀ * ((sig.b : ℤ) + 1), m₁₀ * ((sig.s : ℤ) + 1) + m₂₀ * (sig.f : ℤ)) ∧
      σ (latticeVec1 sig) = (t₁₁ : ℝ) • latticeVec1 sig + (t₂₁ : ℝ) • latticeVec2 sig ∧
      σ (latticeVec2 sig) = (t₁₂ : ℝ) • latticeVec1 sig + (t₂₂ : ℝ) • latticeVec2 sig ∧
      ∀ y : Plane, coordHomeo sig (f y) =
        ((t₁₁ : ℝ) * (coordHomeo sig y).1 + (t₁₂ : ℝ) * (coordHomeo sig y).2 + (m₁₀ : ℝ),
          (t₂₁ : ℝ) * (coordHomeo sig y).1 + (t₂₂ : ℝ) * (coordHomeo sig y).2 + (m₂₀ : ℝ)) := by
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := exists_hexCenter_of_image_zero sig f hspec
  rcases (mem_specialLattice_iff sig w₀).mp hw₀_mem with ⟨m₁₀, m₂₀, rfl⟩
  set c₀ := (m₂₀ * ((sig.b : ℤ) + 1), m₁₀ * ((sig.s : ℤ) + 1) + m₂₀ * (sig.f : ℤ))
  have hσ_spec : ∀ w ∈ specialLattice sig,
      ∃ w' ∈ specialLattice sig, σ (hexCenter w) = hexCenter w' := fun w hw => by
    obtain ⟨w₁, hw₁, hw₁_eq⟩ :
        f (hexCenter w) ∈ hexCenter '' (specialLattice sig : Set HexCoord) := by
      rw [← hspec]; exact ⟨hexCenter w, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨(w₁.1 - c₀.1, w₁.2 - c₀.2), sub_mem hw₁ hw₀_mem, ?_⟩
    rw [← hf_lin, ← hw₁_eq, ← hw₀_eq, ← hexCenter_sub]
  have hs1 := hσ_spec (0, (sig.s : ℤ) + 1) (AddSubgroup.subset_closure (by simp))
  have hs2 := hσ_spec ((sig.b : ℤ) + 1, (sig.f : ℤ)) (AddSubgroup.subset_closure (by simp))
  obtain ⟨t₁₁, t₂₁, ht1⟩ := (mem_specialLattice_iff sig _).mp hs1.choose_spec.1
  obtain ⟨t₁₂, t₂₂, ht2⟩ := (mem_specialLattice_iff sig _).mp hs2.choose_spec.1
  have ht1_vec : σ (latticeVec1 sig) =
      (t₁₁ : ℝ) • latticeVec1 sig + (t₂₁ : ℝ) • latticeVec2 sig := by
    have h := hs1.choose_spec.2; change σ (latticeVec1 sig) = hexCenter _ at h
    rw [h, ht1, ← latticeToPlane_int_shift]
  have ht2_vec : σ (latticeVec2 sig) =
      (t₁₂ : ℝ) • latticeVec1 sig + (t₂₂ : ℝ) • latticeVec2 sig := by
    have h := hs2.choose_spec.2; change σ (latticeVec2 sig) = hexCenter _ at h
    rw [h, ht2, ← latticeToPlane_int_shift]
  refine ⟨m₁₀, m₂₀, t₁₁, t₁₂, t₂₁, t₂₂, hw₀_eq.symm, ht1_vec, ht2_vec, fun y => ?_⟩
  have hy_eq : f y = latticeToPlane sig
      ((t₁₁ : ℝ) * (coordHomeo sig y).1 + (t₁₂ : ℝ) * (coordHomeo sig y).2 + (m₁₀ : ℝ),
        (t₂₁ : ℝ) * (coordHomeo sig y).1 + (t₂₂ : ℝ) * (coordHomeo sig y).2 + (m₂₀ : ℝ)) := by
    rw [eq_add_of_sub_eq' (hf_lin y), ← hw₀_eq, ← latticeToPlane_int_shift,
      ← (coordHomeo sig).symm_apply_apply y]
    change (m₁₀ : ℝ) • latticeVec1 sig + (m₂₀ : ℝ) • latticeVec2 sig +
      σ ((coordHomeo sig y).1 • latticeVec1 sig + (coordHomeo sig y).2 • latticeVec2 sig) = _
    rw [hσ_lin, ht1_vec, ht2_vec]
    simp only [latticeToPlane_apply, (coordHomeo sig).apply_symm_apply, smul_add, add_smul,
      mul_smul]
    module
  rw [hy_eq]; exact planeToLattice_comp_latticeToPlane sig _
private noncomputable def sphereHomeoOfUnimodular (sig : Signature)
    (a₁₁ a₁₂ a₂₁ a₂₂ : ℤ) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ = 1 ∨ a₁₁ * a₂₂ - a₁₂ * a₂₁ = -1)
    (proj : ℝ × ℝ → UnitSphere2)
    (hinv : ∀ {p₁ p₂ : ℝ × ℝ}, PillowcaseRel p₁ p₂ → proj p₁ = proj p₂)
    (hinj : ∀ {p₁ p₂ : ℝ × ℝ}, proj p₁ = proj p₂ → PillowcaseRel p₁ p₂)
    (hsurj : Function.Surjective proj)
    (hcont : Continuous fun y : Plane => proj ((coordHomeo sig).trans
      (unimodularCoordHomeo a₁₁ a₁₂ a₂₁ a₂₂ hdet) y)) : OrbifoldQuotient sig ≃ₜ UnitSphere2 :=
  sphereHomeoOfProj sig ((coordHomeo sig).trans (unimodularCoordHomeo a₁₁ a₁₂ a₂₁ a₂₂ hdet))
    (fun y₁ y₂ => by
      rw [orbitRel_iff_pillowcaseRel, ← unimodularCoordHomeo_pillowcaseRel hdet]; rfl)
    proj hinv hinj hsurj hcont
private lemma unimodular_coord_lin (sig : Signature) (f : Plane ≃ᵢ Plane)
    {m₁₀ m₂₀ t₁₁ t₁₂ t₂₁ t₂₂ a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : ℤ}
    (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ = 1 ∨ a₁₁ * a₂₂ - a₁₂ * a₂₁ = -1)
    (hy_coord : ∀ y : Plane, coordHomeo sig (f y) =
      ((t₁₁ : ℝ) * (coordHomeo sig y).1 + (t₁₂ : ℝ) * (coordHomeo sig y).2 + (m₁₀ : ℝ),
        (t₂₁ : ℝ) * (coordHomeo sig y).1 + (t₂₂ : ℝ) * (coordHomeo sig y).2 + (m₂₀ : ℝ)))
    (h1 : a₁₁ * t₁₁ + a₁₂ * t₂₁ = b₁₁) (h2 : a₁₁ * t₁₂ + a₁₂ * t₂₂ = b₁₂)
    (h3 : a₂₁ * t₁₁ + a₂₂ * t₂₁ = b₂₁) (h4 : a₂₁ * t₁₂ + a₂₂ * t₂₂ = b₂₂) (y : Plane) :
    ((coordHomeo sig).trans (unimodularCoordHomeo a₁₁ a₁₂ a₂₁ a₂₂ hdet)) (f y) =
      ((b₁₁ : ℝ) * (coordHomeo sig y).1 + (b₁₂ : ℝ) * (coordHomeo sig y).2 +
          ((a₁₁ * m₁₀ + a₁₂ * m₂₀ : ℤ) : ℝ),
        (b₂₁ : ℝ) * (coordHomeo sig y).1 + (b₂₂ : ℝ) * (coordHomeo sig y).2 +
          ((a₂₁ * m₁₀ + a₂₂ * m₂₀ : ℤ) : ℝ)) := by
  rw [Homeomorph.trans_apply]; dsimp only [unimodularCoordHomeo]; rw [hy_coord y]
  have h1R : (a₁₁ : ℝ) * t₁₁ + (a₁₂ : ℝ) * t₂₁ = b₁₁ := by exact_mod_cast h1
  have h2R : (a₁₁ : ℝ) * t₁₂ + (a₁₂ : ℝ) * t₂₂ = b₁₂ := by exact_mod_cast h2
  have h3R : (a₂₁ : ℝ) * t₁₁ + (a₂₂ : ℝ) * t₂₁ = b₂₁ := by exact_mod_cast h3
  have h4R : (a₂₁ : ℝ) * t₁₂ + (a₂₂ : ℝ) * t₂₂ = b₂₂ := by exact_mod_cast h4
  push_cast; ext
  · change (a₁₁ : ℝ) * ((t₁₁ : ℝ) * (coordHomeo sig y).1 + (t₁₂ : ℝ) * (coordHomeo sig y).2 +
        (m₁₀ : ℝ)) + (a₁₂ : ℝ) * ((t₂₁ : ℝ) * (coordHomeo sig y).1 +
        (t₂₂ : ℝ) * (coordHomeo sig y).2 + (m₂₀ : ℝ)) =
      (b₁₁ : ℝ) * (coordHomeo sig y).1 + (b₁₂ : ℝ) * (coordHomeo sig y).2 +
        ((a₁₁ : ℝ) * m₁₀ + (a₁₂ : ℝ) * m₂₀)
    linear_combination (coordHomeo sig y).1 * h1R + (coordHomeo sig y).2 * h2R
  · change (a₂₁ : ℝ) * ((t₁₁ : ℝ) * (coordHomeo sig y).1 + (t₁₂ : ℝ) * (coordHomeo sig y).2 +
        (m₁₀ : ℝ)) + (a₂₂ : ℝ) * ((t₂₁ : ℝ) * (coordHomeo sig y).1 +
        (t₂₂ : ℝ) * (coordHomeo sig y).2 + (m₂₀ : ℝ)) =
      (b₂₁ : ℝ) * (coordHomeo sig y).1 + (b₂₂ : ℝ) * (coordHomeo sig y).2 +
        ((a₂₁ : ℝ) * m₁₀ + (a₂₂ : ℝ) * m₂₀)
    linear_combination (coordHomeo sig y).1 * h3R + (coordHomeo sig y).2 * h4R
private lemma sphere_equiv_of_vec (vec : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ p, 0 < ‖vec p‖) (M : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {p₁ p₂ : ℝ × ℝ} (hvec : vec p₁ = M (vec p₂)) :
    (normalizeToSphere (hpos p₁) : EuclideanSpace ℝ (Fin 3)) = M (normalizeToSphere (hpos p₂)) := by
  change ‖vec p₁‖⁻¹ • vec p₁ = M (‖vec p₂‖⁻¹ • vec p₂)
  rw [show ‖vec p₁‖ = ‖vec p₂‖ by rw [hvec, M.norm_map], hvec, map_smul]
private lemma equivariant_sphere_threeFold_of_linear (sig : Signature) (r : Plane ≃ᵢ Plane)
    (ρ : Plane ≃ᵢ Plane) (hspec : PreservesSpecial sig r) (hr_lin : ∀ x : Plane, r x - r 0 = ρ x)
    (hρ_lin : ∀ a b : ℝ, ρ (a • latticeVec1 sig + b • latticeVec2 sig) =
      a • ρ (latticeVec1 sig) + b • ρ (latticeVec2 sig))
    (hρ_poly : ∀ x : Plane, ρ (ρ x) + ρ x + x = 0) :
    ∃ (ψ : OrbifoldQuotient sig ≃ₜ UnitSphere2)
      (R' : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)),
      LinearMap.det R'.toLinearMap = 1 ∧ R' ^ 3 = 1 ∧ R' ≠ 1 ∧
        ∀ y : Plane, (ψ (quotientMap sig (r y)) : EuclideanSpace ℝ (Fin 3)) =
          R' (ψ (quotientMap sig y) : EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨m₁₀, m₂₀, t₁₁, t₁₂, t₂₁, t₂₂, _, ht1_vec, ht2_vec, hy_coord⟩ :=
    latticeMatrixOfSpecPreserving sig r ρ hspec hr_lin hρ_lin
  have hp1 := hρ_poly (latticeVec1 sig); have hp2 := hρ_poly (latticeVec2 sig)
  rw [ht1_vec, hρ_lin, ht1_vec, ht2_vec] at hp1; rw [ht2_vec, hρ_lin, ht1_vec, ht2_vec] at hp2
  have hc1 := congrArg (planeToLattice sig) (by
    simp only [latticeToPlane_apply, zero_smul, add_zero]; rw [← hp1]; module :
    latticeToPlane sig ((t₁₁ : ℝ) * t₁₁ + t₂₁ * t₁₂ + t₁₁ + 1, (t₁₁ : ℝ) * t₂₁ + t₂₁ * t₂₂ + t₂₁) =
      latticeToPlane sig (0, 0))
  have hc2 := congrArg (planeToLattice sig) (by
    simp only [latticeToPlane_apply, zero_smul, add_zero]; rw [← hp2]; module :
    latticeToPlane sig ((t₁₂ : ℝ) * t₁₁ + t₂₂ * t₁₂ + t₁₂, (t₁₂ : ℝ) * t₂₁ + t₂₂ * t₂₂ + t₂₂ + 1) =
      latticeToPlane sig (0, 0))
  rw [planeToLattice_comp_latticeToPlane, planeToLattice_comp_latticeToPlane] at hc1 hc2
  have hq11 : (t₁₁ ^ 2 + t₁₂ * t₂₁ + t₁₁ + 1 : ℤ) = 0 := by
    exact_mod_cast (by linear_combination congrArg Prod.fst hc1 :
      ((t₁₁ : ℝ) ^ 2 + (t₁₂ : ℝ) * (t₂₁ : ℝ) + (t₁₁ : ℝ) + 1) = 0)
  have hq21 : (t₂₁ * (t₁₁ + t₂₂ + 1) : ℤ) = 0 := by
    exact_mod_cast (by linear_combination congrArg Prod.snd hc1 :
      ((t₂₁ : ℝ) * ((t₁₁ : ℝ) + (t₂₂ : ℝ) + 1)) = 0)
  have hq22 : (t₁₂ * t₂₁ + t₂₂ ^ 2 + t₂₂ + 1 : ℤ) = 0 := by
    exact_mod_cast (by linear_combination congrArg Prod.snd hc2 :
      ((t₁₂ : ℝ) * (t₂₁ : ℝ) + (t₂₂ : ℝ) ^ 2 + (t₂₂ : ℝ) + 1) = 0)
  have htr : t₁₁ + t₂₂ = -1 := by
    by_cases h21 : t₂₁ = 0
    · rw [h21] at hq11 hq22; nlinarith
    · have := (mul_eq_zero.mp hq21).resolve_left h21; omega
  have h2det : 2 * (t₁₁ * t₂₂ - t₁₂ * t₂₁) = 2 := by
    linear_combination (t₁₁ + t₂₂) * htr - hq11 - hq22
  have hdet : t₁₁ * t₂₂ - t₁₂ * t₂₁ = 1 := by omega
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, ha_det, ha1, ha2, ha3, ha4⟩ :=
    exists_orderThree_unimodular_basis t₁₁ t₁₂ t₂₁ t₂₂ htr hdet
  obtain ⟨Φ, hΦ_eq⟩ :
      ∃ Φ, Φ = (coordHomeo sig).trans (unimodularCoordHomeo a₁₁ a₁₂ a₂₁ a₂₂ ha_det) := ⟨_, rfl⟩
  let n₁ : ℤ := a₁₁ * m₁₀ + a₁₂ * m₂₀; let n₂ : ℤ := a₂₁ * m₁₀ + a₂₂ * m₂₀
  let s₀ : ℝ := (-1 : ℝ) ^ n₁; let s₁ : ℝ := (-1 : ℝ) ^ n₂; let s₂ : ℝ := (-1 : ℝ) ^ (n₁ + n₂)
  have hs_prod : s₀ * s₁ * s₂ = 1 := by
    dsimp [s₀, s₁, s₂]
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      show n₁ + n₂ + (n₁ + n₂) = ((2 : ℕ) : ℤ) * (n₁ + n₂) by push_cast; ring,
      zpow_mul, zpow_natCast]
    norm_num
  let S := diagSignR3 s₀ s₁ s₂ (neg_one_zpow_sq n₁)
    (neg_one_zpow_sq n₂) (neg_one_zpow_sq (n₁ + n₂))
  let R' := cyclicRotR3.trans S
  have hR'_det : LinearMap.det R'.toLinearMap = 1 := by
    change LinearMap.det (S.toLinearMap.comp cyclicRotR3.toLinearMap) = 1
    rw [LinearMap.det_comp, det_diagSignR3, det_cyclicRotR3, hs_prod, mul_one]
  have hR'_pow : R' ^ 3 = 1 := by
    ext v i; change S (cyclicRotR3 (S (cyclicRotR3 (S (cyclicRotR3 v))))) i = v i
    dsimp [R', S]; fin_cases i <;> simp [cyclicRotR3, diagSignR3, orthoLie3]
    · linear_combination (v 0) * hs_prod
    · linear_combination (v 1) * hs_prod
    · linear_combination (v 2) * hs_prod
  have hR'_ne : R' ≠ 1 := by
    intro h; have h0 := congrArg (fun f => f (mkVec3 1 0 0) 0) h
    dsimp [R', S] at h0; simp [cyclicRotR3, diagSignR3, orthoLie3] at h0
  have hcont_ψ : Continuous fun y : Plane => threeFoldSphere
      (((coordHomeo sig).trans (unimodularCoordHomeo a₁₁ a₁₂ a₂₁ a₂₂ ha_det)) y) := by
    rw [← hΦ_eq]; exact continuous_normalize_vec (fun y => threeFoldVec (Φ y))
      (fun y => norm_threeFoldVec_pos (Φ y)) (by dsimp [threeFoldVec]; fun_prop)
      (by dsimp [threeFoldVec]; fun_prop) (by dsimp [threeFoldVec]; fun_prop)
  refine ⟨sphereHomeoOfUnimodular sig a₁₁ a₁₂ a₂₁ a₂₂ ha_det threeFoldSphere
    threeFoldSphere_invariant threeFoldSphere_injective threeFoldSphere_surjective hcont_ψ,
    R', hR'_det, hR'_pow, hR'_ne, fun y => ?_⟩
  have hΦ_r : Φ (r y) = ((Φ y).2 + (n₁ : ℝ), -(Φ y).1 - (Φ y).2 + (n₂ : ℝ)) := by
    rw [hΦ_eq, unimodular_coord_lin sig r ha_det hy_coord ha1 ha2 ha3 ha4 y]
    dsimp [unimodularCoordHomeo, n₁, n₂]; push_cast; ext <;> dsimp; ring
  refine sphere_equiv_of_vec threeFoldVec norm_threeFoldVec_pos R' ?_
  rw [← hΦ_eq, hΦ_r]; ext i; dsimp [R', S]; fin_cases i
  · simp [threeFoldVec, cyclicRotR3, diagSignR3, orthoLie3, mkVec3_apply, s₀, s₁, s₂,
      cos_pi_add_int]
  · change Real.cos (Real.pi * (-(Φ y).1 - (Φ y).2 + (n₂ : ℝ))) =
      s₁ * Real.cos (Real.pi * ((Φ y).1 + (Φ y).2))
    have harg : Real.pi * (-(Φ y).1 - (Φ y).2 + (n₂ : ℝ)) =
        Real.pi * (-((Φ y).1 + (Φ y).2) + (n₂ : ℝ)) := by ring
    rw [harg, cos_pi_add_int, mul_neg, Real.cos_neg]
  · change Real.cos (Real.pi * ((Φ y).2 + (n₁ : ℝ) + (-(Φ y).1 - (Φ y).2 + (n₂ : ℝ)))) =
      s₂ * Real.cos (Real.pi * (Φ y).1)
    have harg : Real.pi * ((Φ y).2 + (n₁ : ℝ) + (-(Φ y).1 - (Φ y).2 + (n₂ : ℝ))) =
        Real.pi * (-(Φ y).1 + ((n₁ + n₂ : ℤ) : ℝ)) := by push_cast; ring
    rw [harg, cos_pi_add_int, mul_neg, Real.cos_neg]

private lemma equivariant_sphere_threeFold_cw (sig : Signature) (r : Plane ≃ᵢ Plane)
    (p : Plane) (hcw : ∀ x : Plane, r x = p + hexRot120 (x - p)) (hspec : PreservesSpecial sig r) :
    ∃ (ψ : OrbifoldQuotient sig ≃ₜ UnitSphere2)
      (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)),
      LinearMap.det R.toLinearMap = 1 ∧ R ^ 3 = 1 ∧ R ≠ 1 ∧
        ∀ y : Plane, (ψ (quotientMap sig (r y)) : EuclideanSpace ℝ (Fin 3)) =
          R (ψ (quotientMap sig y) : EuclideanSpace ℝ (Fin 3)) :=
  equivariant_sphere_threeFold_of_linear sig r hexRot120 hspec
    (fun x => by
      rw [hcw x, hcw 0, hexRot120_linear_decomp p x, hexRot120_linear_decomp p 0]
      have h0 : hexRot120 0 = 0 := by
        ext i; change hexRot60 (hexRot60 0) i = (0 : Plane) i; fin_cases i <;> simp
      rw [h0]; abel)
    (fun a b => hexRot120_linear a b _ _)
    (fun x => by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by linear_combination Real.sqrt 3 * hsq
      have h4 : Real.sqrt 3 ^ 4 = 9 := by linear_combination (Real.sqrt 3 ^ 2 + 3) * hsq
      ext i
      change (hexRot60 (hexRot60 (hexRot60 (hexRot60 x))) + hexRot60 (hexRot60 x) + x) i =
        (0 : Plane) i
      fin_cases i <;> (simp; ring_nf; simp only [hsq, h3, h4]; ring))

/-- Equivariant spherical realization: any `120°` rotation `r` of `Plane` preserving the special
hexagon center lattice (`PreservesSpecial sig r`) is intertwined via a homeomorphism
`OrbifoldQuotient sig ≃ₜ UnitSphere2` with an orthogonal `120°` rotation (`det = 1`, `R ^ 3 = 1`,
`R ≠ 1`) of `UnitSphere2`. -/
theorem equivariant_sphere_threeFold (sig : Signature) (r : Plane ≃ᵢ Plane)
    (hr : IsRotation120 r) (hspec : PreservesSpecial sig r) :
    ∃ (ψ : OrbifoldQuotient sig ≃ₜ UnitSphere2)
      (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)),
      LinearMap.det R.toLinearMap = 1 ∧ R ^ 3 = 1 ∧ R ≠ 1 ∧
        ∀ y : Plane, (ψ (quotientMap sig (r y)) : EuclideanSpace ℝ (Fin 3)) =
          R (ψ (quotientMap sig y) : EuclideanSpace ℝ (Fin 3)) := by
  rcases hr with ⟨p, hcw | hccw⟩
  · exact equivariant_sphere_threeFold_cw sig r p hcw hspec
  · have hcw_symm : ∀ x : Plane, r.symm x = p + hexRot120 (x - p) := fun x => by
      apply r.injective; rw [r.apply_symm_apply, hccw, add_sub_cancel_left,
        hexRot120.symm_apply_apply, add_sub_cancel]
    obtain ⟨ψ, R, hdet, hR3, hR1, heq⟩ := equivariant_sphere_threeFold_cw sig r.symm p
      hcw_symm (isometry_symm_image_eq r _ _ hspec)
    refine ⟨ψ, R.symm, ?_, ?_, fun h => hR1 (by
      ext v : 1
      simpa using (congrArg (fun f : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] _ => R (f v)) h).symm),
      fun y => ?_⟩
    · have hmul := LinearMap.det_comp R.toLinearMap R.symm.toLinearMap
      have hid : R.toLinearMap.comp R.symm.toLinearMap = LinearMap.id := by ext v i; simp
      rw [hid, LinearMap.det_id, hdet, one_mul] at hmul; exact hmul.symm
    · ext v : 1; have hv : (R ^ 3) ((R.symm ^ 3) v) = v := by simp [pow_three]
      rw [hR3] at hv; simpa using hv
    · have h := congrArg R.symm (heq (r y)); simpa [r.symm_apply_apply] using h.symm

private lemma exists_reflection_unimodular_basis (s₁₁ s₁₂ s₂₁ s₂₂ : ℤ)
    (htr : s₁₁ + s₂₂ = 0) (hdet : s₁₁ * s₂₂ - s₁₂ * s₂₁ = -1) : ∃ a₁₁ a₁₂ a₂₁ a₂₂ : ℤ,
      (a₁₁ * a₂₂ - a₁₂ * a₂₁ = 1 ∨ a₁₁ * a₂₂ - a₁₂ * a₂₁ = -1) ∧
      ((a₁₁ * s₁₁ + a₁₂ * s₂₁ = a₁₁ ∧ a₁₁ * s₁₂ + a₁₂ * s₂₂ = a₁₂ ∧
        a₂₁ * s₁₁ + a₂₂ * s₂₁ = -a₂₁ ∧ a₂₁ * s₁₂ + a₂₂ * s₂₂ = -a₂₂) ∨
       (a₁₁ * s₁₁ + a₁₂ * s₂₁ = a₂₁ ∧ a₁₁ * s₁₂ + a₁₂ * s₂₂ = a₂₂ ∧
        a₂₁ * s₁₁ + a₂₂ * s₂₁ = a₁₁ ∧ a₂₁ * s₁₂ + a₂₂ * s₂₂ = a₁₂)) := by
  have hs₂₂ : s₂₂ = -s₁₁ := by omega
  have hsq_rel : s₁₁ ^ 2 + s₁₂ * s₂₁ = 1 := by rw [hs₂₂] at hdet; linear_combination -hdet
  by_cases h21 : s₂₁ = 0
  · subst h21; simp only [mul_zero, add_zero] at hsq_rel
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (by simpa using hsq_rel : s₁₁ ^ 2 = (1 : ℤ) ^ 2) with hs1 | hs1
    · subst hs1; have hs2 : s₂₂ = -1 := by omega
      subst hs2; rcases Int.even_or_odd s₁₂ with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact ⟨1, c, 0, 1, Or.inl (by ring), Or.inl ⟨by ring, by ring, by ring, by ring⟩⟩
      · exact ⟨1, c, 1, c + 1, Or.inl (by ring), Or.inr ⟨by ring, by ring, by ring, by ring⟩⟩
    · subst hs1; have hs2 : s₂₂ = 1 := by omega
      subst hs2; rcases Int.even_or_odd s₁₂ with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact ⟨0, 1, 1, -c, Or.inr (by ring), Or.inl ⟨by ring, by ring, by ring, by ring⟩⟩
      · exact ⟨1, -c - 1, -1, c, Or.inr (by ring), Or.inr ⟨by ring, by ring, by ring, by ring⟩⟩
  · let g : ℤ := Int.gcd (s₁₁ - 1) s₂₁
    have hg_pos : (0 : ℤ) < g :=
      Int.natCast_pos.mpr (Nat.pos_of_ne_zero (mt Int.gcd_eq_zero_iff.mp (by omega)))
    let x := -(s₂₁ / g); let y := (s₁₁ - 1) / g
    have hx_mul : g * x = -s₂₁ := by
      dsimp [x]; linear_combination -(Int.mul_ediv_cancel' (Int.gcd_dvd_right (s₁₁ - 1) s₂₁))
    have hy_mul : g * y = s₁₁ - 1 := Int.mul_ediv_cancel' (Int.gcd_dvd_left (s₁₁ - 1) s₂₁)
    have hcop : Int.gcd x y = 1 := by
      have hbez := Int.gcd_eq_gcd_ab (s₁₁ - 1) s₂₁; have hdvd : (Int.gcd x y : ℤ) ∣ 1 := by
        apply Int.dvd_of_mul_dvd_mul_left (ne_of_gt hg_pos)
        have hgx : g * (Int.gcd x y : ℤ) ∣ s₂₁ := by
          have h0 : g * (Int.gcd x y : ℤ) ∣ g * x := mul_dvd_mul_left g (Int.gcd_dvd_left x y)
          rw [hx_mul] at h0; exact dvd_neg.mp h0
        have hgy : g * (Int.gcd x y : ℤ) ∣ s₁₁ - 1 := by
          have h0 : g * (Int.gcd x y : ℤ) ∣ g * y := mul_dvd_mul_left g (Int.gcd_dvd_right x y)
          rwa [hy_mul] at h0
        have hsum : g = (s₁₁ - 1) * Int.gcdA (s₁₁ - 1) s₂₁ + s₂₁ * Int.gcdB (s₁₁ - 1) s₂₁ := by
          dsimp [g]; exact hbez
        have hdvd2 : g * (Int.gcd x y : ℤ) ∣ (s₁₁ - 1) * Int.gcdA (s₁₁ - 1) s₂₁ +
            s₂₁ * Int.gcdB (s₁₁ - 1) s₂₁ :=
          dvd_add (dvd_mul_of_dvd_left hgy _) (dvd_mul_of_dvd_left hgx _)
        rw [← hsum] at hdvd2; simpa using hdvd2
      exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hdvd)
    have hev1 : s₁₁ * x + s₂₁ * y = x := Int.eq_of_mul_eq_mul_left (ne_of_gt hg_pos)
      (by linear_combination s₁₁ * hx_mul + s₂₁ * hy_mul - hx_mul)
    have hev2 : s₁₂ * x + s₂₂ * y = y := Int.eq_of_mul_eq_mul_left (ne_of_gt hg_pos)
      (by linear_combination (s₂₂ - 1) * hy_mul + s₁₂ * hx_mul + hdet - hs₂₂)
    have hbez := Int.gcd_eq_gcd_ab x y; rw [hcop] at hbez
    let u := -Int.gcdB x y; let v := Int.gcdA x y
    have huv_det : x * v - y * u = 1 := by dsimp [u, v]; linear_combination -hbez
    let k := v * (s₁₁ * u + s₂₁ * v + u) - u * (s₁₂ * u + s₂₂ * v + v)
    have hsu : s₁₁ * u + s₂₁ * v = k * x - u := by
      dsimp [k]; linear_combination -(s₁₁ * u + s₂₁ * v + u) * huv_det - u * v * hev1 +
        u ^ 2 * hev2 + (u * v * x - u ^ 2 * y) * hs₂₂
    have hsv : s₁₂ * u + s₂₂ * v = k * y - v := by
      dsimp [k]; linear_combination -(s₁₂ * u + s₂₂ * v + v) * huv_det - v ^ 2 * hev1 +
        u * v * hev2 + (v ^ 2 * x - u * v * y) * hs₂₂
    rcases Int.even_or_odd k with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hsu2 : s₁₁ * u + s₂₁ * v = 2 * c * x - u := by rw [hc] at hsu; linear_combination hsu
      have hsv2 : s₁₂ * u + s₂₂ * v = 2 * c * y - v := by rw [hc] at hsv; linear_combination hsv
      refine ⟨x, y, u - c * x, v - c * y, Or.inl (by linear_combination huv_det),
        Or.inl ⟨by linear_combination hev1, by linear_combination hev2,
          by linear_combination hsu2 - c * hev1, by linear_combination hsv2 - c * hev2⟩⟩
    · have hsu2 : s₁₁ * u + s₂₁ * v = (2 * c + 1) * x - u := by rwa [hc] at hsu
      have hsv2 : s₁₂ * u + s₂₂ * v = (2 * c + 1) * y - v := by rwa [hc] at hsv
      let u' := u - c * x; let v' := v - c * y
      refine ⟨x - u', y - v', u', v', Or.inl (by dsimp [u', v']; linear_combination huv_det),
        Or.inr ⟨by dsimp [u', v']; linear_combination hev1 - hsu2 + c * hev1,
          by dsimp [u', v']; linear_combination hev2 - hsv2 + c * hev2,
          by dsimp [u', v']; linear_combination hsu2 - c * hev1,
          by dsimp [u', v']; linear_combination hsv2 - c * hev2⟩⟩

private lemma sin_pi_add_int (a : ℝ) (m : ℤ) :
    Real.sin (Real.pi * (a + (m : ℝ))) = (-1 : ℝ) ^ m * Real.sin (Real.pi * a) := by
  rw [show Real.pi * (a + (m : ℝ)) = Real.pi * a + m * Real.pi by ring,
    Real.sin_add_int_mul_pi, mul_comm]

/-- Extract the linear part `(2 * inner ℝ x u) • u - x` of `m x - m 0` from the affine formula
`m x = p + ((2 * inner ℝ (x - p) u) • u - (x - p))`. -/
lemma reflection_linear_part {m : Plane ≃ᵢ Plane} {p u : Plane}
    (hmeq : ∀ x : Plane, m x = p + ((2 * inner ℝ (x - p) u) • u - (x - p))) (x : Plane) :
    m x - m 0 = (2 * inner ℝ x u) • u - x := by
  rw [hmeq x, hmeq 0]
  have h1 : (2 * inner ℝ (x - p) u) • u - (2 * inner ℝ ((0 : Plane) - p) u) • u =
      (2 * inner ℝ x u) • u := by
    rw [← sub_smul, ← mul_sub, ← inner_sub_left, sub_sub_sub_cancel_right, sub_zero]
  calc p + ((2 * inner ℝ (x - p) u) • u - (x - p)) -
        (p + ((2 * inner ℝ ((0 : Plane) - p) u) • u - ((0 : Plane) - p)))
      = ((2 * inner ℝ (x - p) u) • u - (2 * inner ℝ ((0 : Plane) - p) u) • u) - x := by module
    _ = _ := by rw [h1]

private lemma isReflectionPlane_involutive {m : Plane ≃ᵢ Plane} (hm : IsReflectionPlane m)
    (x : Plane) : m (m x) = x := by
  obtain ⟨p, u, hu, hmeq⟩ := hm
  rw [hmeq (m x), hmeq x, add_sub_cancel_left, inner_sub_left, inner_smul_left,
    real_inner_self_eq_norm_sq, hu]
  simp only [RCLike.conj_to_real, one_pow, mul_one]; module

/-- Equivariant spherical realization: any reflection of `Plane` preserving
special hexagons is intertwined via a homeomorphism `OrbifoldQuotient sig ≃ₜ UnitSphere2` with an
orthogonal reflection (`det = -1, M ^ 2 = 1`, fixing a point on `UnitSphere2`, ruling out `-I`) of
`UnitSphere2`. -/
theorem equivariant_sphere_mirror (sig : Signature) (m : Plane ≃ᵢ Plane)
    (hm : IsReflectionPlane m) (hspec : PreservesSpecial sig m) :
    ∃ (ψ : OrbifoldQuotient sig ≃ₜ UnitSphere2)
      (M : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)),
      LinearMap.det M.toLinearMap = -1 ∧ M ^ 2 = 1 ∧
        (∃ u : UnitSphere2, M (u : EuclideanSpace ℝ (Fin 3)) = u) ∧
        ∀ y : Plane, (ψ (quotientMap sig (m y)) : EuclideanSpace ℝ (Fin 3)) =
          M (ψ (quotientMap sig y) : EuclideanSpace ℝ (Fin 3)) := by
  have hm_inv : ∀ x : Plane, m (m x) = x := isReflectionPlane_involutive hm
  obtain ⟨p, u, hu_norm, hm_eq⟩ := hm; let σ : Plane → Plane := fun x => (2 * inner ℝ x u) • u - x
  have hmp : m p = p := by rw [hm_eq p]; simp
  have hσ_lin : ∀ a b : ℝ, σ (a • latticeVec1 sig + b • latticeVec2 sig) =
      a • σ (latticeVec1 sig) + b • σ (latticeVec2 sig) := fun a b => by
    dsimp [σ]; rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]; module
  obtain ⟨m₁₀, m₂₀, s₁₁, s₁₂, s₂₁, s₂₂, _, hs1_vec, hs2_vec, hy_coord⟩ :=
    latticeMatrixOfSpecPreserving sig m σ hspec (reflection_linear_part hm_eq) hσ_lin
  have hσ_sq : ∀ x : Plane, σ (σ x) = x := fun x => by
    dsimp [σ]; rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]
    simp only [RCLike.conj_to_real, one_pow, mul_one]; module
  have hsq1 := hσ_sq (latticeVec1 sig); have hsq2 := hσ_sq (latticeVec2 sig)
  rw [hs1_vec, hσ_lin, hs1_vec, hs2_vec] at hsq1; rw [hs2_vec, hσ_lin, hs1_vec, hs2_vec] at hsq2
  have hc1 := congrArg (planeToLattice sig) (by
    have h0 : latticeToPlane sig ((s₁₁ : ℝ) * s₁₁ + s₂₁ * s₁₂, (s₁₁ : ℝ) * s₂₁ + s₂₁ * s₂₂) =
        latticeVec1 sig := by refine Eq.trans ?_ hsq1; simp only [latticeToPlane_apply]; module
    simp only [latticeToPlane_apply] at h0 ⊢
    have h1 : (((s₁₁ : ℝ) * s₁₁ + s₂₁ * s₁₂ - 1) • latticeVec1 sig +
        ((s₁₁ : ℝ) * s₂₁ + s₂₁ * s₂₂) • latticeVec2 sig) =
        (((s₁₁ : ℝ) * s₁₁ + s₂₁ * s₁₂) • latticeVec1 sig +
        ((s₁₁ : ℝ) * s₂₁ + s₂₁ * s₂₂) • latticeVec2 sig) - latticeVec1 sig := by module
    rw [h1, h0]; module :
    latticeToPlane sig ((s₁₁ : ℝ) * s₁₁ + s₂₁ * s₁₂ - 1, (s₁₁ : ℝ) * s₂₁ + s₂₁ * s₂₂) =
      latticeToPlane sig (0, 0))
  have hc2 := congrArg (planeToLattice sig) (by
    have h0 : latticeToPlane sig ((s₁₂ : ℝ) * s₁₁ + s₂₂ * s₁₂, (s₁₂ : ℝ) * s₂₁ + s₂₂ * s₂₂) =
        latticeVec2 sig := by refine Eq.trans ?_ hsq2; simp only [latticeToPlane_apply]; module
    simp only [latticeToPlane_apply] at h0 ⊢
    have h1 : (((s₁₂ : ℝ) * s₁₁ + s₂₂ * s₁₂) • latticeVec1 sig +
        ((s₁₂ : ℝ) * s₂₁ + s₂₂ * s₂₂ - 1) • latticeVec2 sig) =
        (((s₁₂ : ℝ) * s₁₁ + s₂₂ * s₁₂) • latticeVec1 sig +
        ((s₁₂ : ℝ) * s₂₁ + s₂₂ * s₂₂) • latticeVec2 sig) - latticeVec2 sig := by module
    rw [h1, h0]; module :
    latticeToPlane sig ((s₁₂ : ℝ) * s₁₁ + s₂₂ * s₁₂, (s₁₂ : ℝ) * s₂₁ + s₂₂ * s₂₂ - 1) =
      latticeToPlane sig (0, 0))
  rw [planeToLattice_comp_latticeToPlane, planeToLattice_comp_latticeToPlane] at hc1 hc2
  have h11 : (s₁₁ ^ 2 + s₁₂ * s₂₁ : ℤ) = 1 := by
    exact_mod_cast (by linear_combination congrArg Prod.fst hc1 :
      ((s₁₁ : ℝ) ^ 2 + (s₁₂ : ℝ) * (s₂₁ : ℝ)) = 1)
  have h21 : (s₂₁ * (s₁₁ + s₂₂) : ℤ) = 0 := by
    exact_mod_cast (by linear_combination congrArg Prod.snd hc1 :
      ((s₂₁ : ℝ) * ((s₁₁ : ℝ) + (s₂₂ : ℝ))) = 0)
  have htr : s₁₁ + s₂₂ = 0 := by
    by_cases h21_0 : s₂₁ = 0
    · by_cases hsum0 : s₁₁ + s₂₂ = 0
      · exact hsum0
      · exfalso
        have hs12_0 : s₁₂ = 0 := by
          have hfst : (s₁₂ * (s₁₁ + s₂₂) : ℤ) = 0 := by
            exact_mod_cast (by linear_combination congrArg Prod.fst hc2 :
              ((s₁₂ : ℝ) * ((s₁₁ : ℝ) + (s₂₂ : ℝ))) = 0)
          exact (mul_eq_zero.mp hfst).resolve_right hsum0
        have hs11_sq : s₁₁ ^ 2 = 1 := by rw [h21_0, mul_zero, add_zero] at h11; exact h11
        have hs22_sq : s₂₂ ^ 2 = 1 := by
          exact_mod_cast (by
            have := congrArg Prod.snd hc2; dsimp at this; rw [h21_0, hs12_0] at this
            linear_combination this : ((s₂₂ : ℝ) ^ 2 = 1))
        have hσ_diag : ∀ c : ℤ, s₁₁ = c → s₂₂ = c → ∀ v : Plane, σ v = (c : ℝ) • v :=
          fun c h1 h2 v => by
            have hv : v = (coordHomeo sig v).1 • latticeVec1 sig +
                (coordHomeo sig v).2 • latticeVec2 sig := ((coordHomeo sig).symm_apply_apply v).symm
            conv_lhs => rw [hv]
            conv_rhs => rw [hv]
            rw [hσ_lin, hs1_vec, hs2_vec, h1, h2, h21_0, hs12_0]
            simp only [Int.cast_zero, zero_smul, add_zero]; module
        have h2ne : ∀ v : Plane, v ≠ 0 → (2 : ℝ) • v ≠ 0 := fun v hv h2 =>
          hv ((smul_eq_zero.mp h2).resolve_left (by norm_num))
        let w : Plane := mkPlane (-u 1) (u 0)
        have hw_orth : inner ℝ w u = 0 := by
          simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
        have hw_ne : w ≠ 0 := fun hw0 => by
          have h0 := congrArg (fun z : Plane => z 0) hw0
          have h1 := congrArg (fun z : Plane => z 1) hw0
          simp [w] at h0 h1; have hu2 : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hu2; simp [h0, h1] at hu2
        have hu_ne : u ≠ 0 := fun hu0 => by rw [hu0, norm_zero] at hu_norm; norm_num at hu_norm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp
            (by simpa using hs11_sq : s₁₁ ^ 2 = (1 : ℤ) ^ 2) with rfl | rfl <;>
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp
            (by simpa using hs22_sq : s₂₂ ^ 2 = (1 : ℤ) ^ 2) with rfl | rfl
        · have h1 := hσ_diag 1 rfl rfl w; have h2 : σ w = -w := by dsimp [σ]; rw [hw_orth]; module
          exact h2ne w hw_ne (by ext i; have := congrArg (fun z : Plane => z i) (h1.symm.trans h2)
                                 simp at this ⊢; linarith)
        · exact absurd rfl hsum0
        · exact absurd rfl hsum0
        · have h1 := hσ_diag (-1) rfl rfl u
          have h2 : σ u = u := by dsimp [σ]; rw [real_inner_self_eq_norm_sq, hu_norm]; simp; module
          exact h2ne u hu_ne (by ext i; have := congrArg (fun z : Plane => z i) (h1.symm.trans h2)
                                 simp at this ⊢; linarith)
    · exact (mul_eq_zero.mp h21).resolve_left h21_0
  have hdet : s₁₁ * s₂₂ - s₁₂ * s₂₁ = -1 := by
    have hs22 : s₂₂ = -s₁₁ := by omega
    rw [hs22]; linear_combination -h11
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, ha_det, htype⟩ :=
    exists_reflection_unimodular_basis s₁₁ s₁₂ s₂₁ s₂₂ htr hdet
  obtain ⟨Φ, hΦ_eq⟩ :
      ∃ Φ, Φ = (coordHomeo sig).trans (unimodularCoordHomeo a₁₁ a₁₂ a₂₁ a₂₂ ha_det) := ⟨_, rfl⟩
  have hcont_ψ : Continuous fun y : Plane => pillowcaseSphere
      (((coordHomeo sig).trans (unimodularCoordHomeo a₁₁ a₁₂ a₂₁ a₂₂ ha_det)) y) := by
    rw [← hΦ_eq]; exact continuous_normalize_vec (fun y => pillowcaseVec (Φ y))
      (fun y => norm_pillowcaseVec_pos (Φ y))
      (by simp only [pillowcaseVec_apply, mkVec3_apply]; fun_prop)
      (by simp only [pillowcaseVec_apply, mkVec3_apply]; fun_prop)
      (by simp only [pillowcaseVec_apply, mkVec3_apply]; fun_prop)
  let ψ := sphereHomeoOfUnimodular sig a₁₁ a₁₂ a₂₁ a₂₂ ha_det pillowcaseSphere
    pillowcaseSphere_invariant pillowcaseSphere_injective pillowcaseSphere_surjective hcont_ψ
  let n₁ : ℤ := a₁₁ * m₁₀ + a₁₂ * m₂₀; let n₂ : ℤ := a₂₁ * m₁₀ + a₂₂ * m₂₀
  rcases htype with ⟨ha1, ha2, ha3, ha4⟩ | ⟨ha1, ha2, ha3, ha4⟩
  · let s₀ : ℝ := (-1 : ℝ) ^ n₁; let s₁ : ℝ := -((-1 : ℝ) ^ (n₁ + n₂)); let s₂ : ℝ := (-1 : ℝ) ^ n₂
    have hs₁ : s₁ ^ 2 = 1 := by dsimp [s₁]; rw [neg_sq]; exact neg_one_zpow_sq (n₁ + n₂)
    let M := diagSignR3 s₀ s₁ s₂ (neg_one_zpow_sq n₁) hs₁ (neg_one_zpow_sq n₂)
    have hdetM : LinearMap.det M.toLinearMap = -1 := by
      rw [det_diagSignR3]; dsimp [s₀, s₁, s₂]
      rw [mul_right_comm, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), mul_neg, ← sq, neg_one_zpow_sq]
    have hequiv : ∀ y : Plane, (ψ (quotientMap sig (m y)) : EuclideanSpace ℝ (Fin 3)) =
        M (ψ (quotientMap sig y) : EuclideanSpace ℝ (Fin 3)) := fun y => by
      have hΦ_m : Φ (m y) = ((Φ y).1 + (n₁ : ℝ), -(Φ y).2 + (n₂ : ℝ)) := by
        rw [hΦ_eq, unimodular_coord_lin sig m ha_det hy_coord ha1 ha2 ha3 ha4 y]
        dsimp [unimodularCoordHomeo, n₁, n₂]; push_cast; ext <;> dsimp; ring
      refine sphere_equiv_of_vec pillowcaseVec norm_pillowcaseVec_pos M ?_
      rw [← hΦ_eq, hΦ_m]; ext i; dsimp [M]; fin_cases i
      · simp [diagSignR3, orthoLie3, mkVec3_apply, s₀, s₁, s₂, cos_pi_add_int]
      · simp [diagSignR3, orthoLie3, mkVec3_apply, s₀, s₁, s₂, sin_pi_add_int,
          zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring
      · simp [diagSignR3, orthoLie3, mkVec3_apply, s₀, s₁, s₂, cos_pi_add_int]
    exact ⟨ψ, M, hdetM, diagSignR3_sq _ _ _ _ _ _,
      ⟨ψ (quotientMap sig p), by rw [← hequiv p, hmp]⟩, hequiv⟩
  · have hΦ_m : ∀ y : Plane, Φ (m y) = ((Φ y).2 + (n₁ : ℝ), (Φ y).1 + (n₂ : ℝ)) := fun y => by
      rw [hΦ_eq, unimodular_coord_lin sig m ha_det hy_coord ha1 ha2 ha3 ha4 y]
      dsimp [unimodularCoordHomeo, n₁, n₂]
    have hn_sum : n₁ + n₂ = 0 := by
      have hΦ0 : Φ 0 = (0, 0) := by
        rw [hΦ_eq]; simp [unimodularCoordHomeo, coordHomeo_apply, planeToLattice_apply]
      have hΦmm := congrArg Φ (hm_inv 0); rw [hΦ_m (m 0), hΦ_m 0, hΦ0] at hΦmm
      exact_mod_cast (by linarith [congrArg Prod.fst hΦmm] : ((n₁ : ℝ) + (n₂ : ℝ)) = 0)
    let s₀ : ℝ := (-1 : ℝ) ^ n₁; let s₁ : ℝ := (-1 : ℝ) ^ (n₁ + n₂); let s₂ : ℝ := (-1 : ℝ) ^ n₂
    have hs₀₂ : s₀ * s₂ = 1 := by
      dsimp [s₀, s₂]; rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), hn_sum, zpow_zero]
    let M := swapSignR3 s₀ s₁ s₂ hs₀₂ (neg_one_zpow_sq n₁) (neg_one_zpow_sq _) (neg_one_zpow_sq n₂)
    have hdetM : LinearMap.det M.toLinearMap = -1 := by
      rw [det_swapSignR3]; dsimp [s₀, s₁, s₂]
      rw [mul_right_comm, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
        ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), hn_sum]; norm_num
    have hequiv : ∀ y : Plane, (ψ (quotientMap sig (m y)) : EuclideanSpace ℝ (Fin 3)) =
        M (ψ (quotientMap sig y) : EuclideanSpace ℝ (Fin 3)) := fun y => by
      refine sphere_equiv_of_vec pillowcaseVec norm_pillowcaseVec_pos M ?_
      rw [← hΦ_eq, hΦ_m y]; ext i; dsimp [M]; fin_cases i
      · simp [swapSignR3, orthoLie3, mkVec3_apply, s₀, s₁, s₂, cos_pi_add_int]
      · simp [swapSignR3, orthoLie3, mkVec3_apply, s₀, s₁, s₂, sin_pi_add_int,
          zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring
      · simp [swapSignR3, orthoLie3, mkVec3_apply, s₀, s₁, s₂, cos_pi_add_int]
    exact ⟨ψ, M, hdetM, swapSignR3_sq _ _ _ _ _ _ _,
      ⟨ψ (quotientMap sig p), by rw [← hequiv p, hmp]⟩, hequiv⟩
end Papers.arxiv_2501_09170
end

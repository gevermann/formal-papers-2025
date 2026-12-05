module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
   "p-adic Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound",
   arXiv:2503.05654 (v1), https://arxiv.org/abs/2503.05654. Original paper copyright (c) 2025
   K. Mahesh Krishna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.SphericalCode

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Euclidean Spherical Codes, Gegenbauer Linear Programming, and Pfender's Bound

This module formalizes Section 1 of K. Mahesh Krishna,
*"p-adic Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound"* (`arXiv:2503.05654v1`),
covering `(d, n, θ)`-spherical codes in `EuclideanSpace ℝ (Fin d)`, unit-sphere polarization and
chordal-distance reformulation, extremal spherical code cardinalities and Euclidean kissing numbers
(including exact values in dimensions `1` and `2`), the normalized Gegenbauer polynomial family on
`[-1, 1]` with its three-term recurrence and weight orthogonality, the
Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein linear programming bound (both at ambient
dimension `d ≥ 2` and at code-cardinality index `n ≥ 2`), and Pfender's upper bound.

## Main declarations

* `Papers.arxiv_2503_05654.euclidean_inner_eq_two_sub_norm_sub_sq_div_two`,
  `Papers.arxiv_2503_05654.not_forall_euclidean_inner_eq_two_sub_norm_sub_sq_div_two`,
  `Papers.arxiv_2503_05654.isSphericalCode_euclidean_iff_norm_sub`:
  unit-sphere polarization in `EuclideanSpace ℝ (Fin d)`, unconstrained-vector counterexample at
  the origin, and chordal-distance characterization of `(d, n, θ)`-spherical codes.
* `Papers.arxiv_2503_05654.exists_isSphericalCode_sphericalCodeMax_and_forall_le`,
  `Papers.arxiv_2503_05654.bddAbove_admitsSphericalCode_iff_ne_zero`,
  `Papers.arxiv_2503_05654.exists_injective_isSphericalCode_zero`:
  attainment and maximality of `sphericalCodeMax d θ` for `θ ∈ Set.Ioo 0 (2 * Real.pi)` together
  with boundary unboundedness at `θ = 0` inside `Set.Ico 0 (2 * Real.pi)`.
* `Papers.arxiv_2503_05654.kissingNumber_eq_sphericalCodeMax`,
  `Papers.arxiv_2503_05654.exists_isSphericalCode_kissingNumber_and_forall_le`,
  `Papers.arxiv_2503_05654.kissingNumber_dim_one`,
  `Papers.arxiv_2503_05654.hexagonCode` (`hexagonCode_def`, `hexagonCode_apply`,
  `isSphericalCode_hexagonCode`),
  `Papers.arxiv_2503_05654.six_le_kissingNumber_two`,
  `Papers.arxiv_2503_05654.kissingNumber_two`:
  specialization to the Newton–Gregory kissing number at `θ = π / 3` and exact evaluations
  `kissingNumber 1 = 2` and `kissingNumber 2 = 6`.
* `Papers.arxiv_2503_05654.eval_sphericalGegenbauerPoly_zero_on_Icc`,
  `Papers.arxiv_2503_05654.eval_sphericalGegenbauerPoly_one_on_Icc`,
  `Papers.arxiv_2503_05654.eval_sphericalGegenbauerPoly_rec_on_Icc`,
  `Papers.arxiv_2503_05654.eval_sphericalGegenbauerPoly_rec_on_Icc_of_two_le`,
  `Papers.arxiv_2503_05654.not_exists_recurrence_solution_sphericalGegenbauerPoly_dim_one_two`,
  `Papers.arxiv_2503_05654.intervalIntegrable_sphericalGegenbauerPoly_mul`,
  `Papers.arxiv_2503_05654.integral_Icc_sphericalGegenbauerPoly_mul_eq_zero`,
  `Papers.arxiv_2503_05654.not_intervalIntegrable_sphericalGegenbauerPoly_zero_one_dim_one`:
  evaluation of `Polynomial.sphericalGegenbauerPoly` on `[-1, 1]`, three-term recurrence when
  `n + k ≠ 3`, weight orthogonality for `2 ≤ n`, and `n = 1` boundary witnesses.
* `Papers.arxiv_2503_05654.delsarte_goethals_seidel_bound_ambient`,
  `Papers.arxiv_2503_05654.delsarte_goethals_seidel_bound`,
  `Papers.arxiv_2503_05654.sphericalCodeMax_le_of_delsarte_ambient`:
  Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein linear programming bounds at ambient dimension
  `2 ≤ d` and at literal superscript index `2 ≤ n`.
* `Papers.arxiv_2503_05654.pfender_spherical_code_bound`,
  `Papers.arxiv_2503_05654.pfender_spherical_code_bound_inv`,
  `Papers.arxiv_2503_05654.pfender_spherical_code_bound_real`,
  `Papers.arxiv_2503_05654.pfender_spherical_code_bound_inv_real`,
  `Papers.arxiv_2503_05654.not_pfender_spherical_code_bound_zero`:
  Pfender's spherical code upper bounds for `φ : Set.Icc (-1 : ℝ) 1 → ℝ` and `φ : ℝ → ℝ`, plus
  the `n = 0` boundary witness for `(φ 1 + c) / c`.

## Source correspondence

* `CODES.tex` (`arXiv:2503.05654v1`, Section 1, lines 93–159):
  - Lines 94–105 (Eq. (1), polarization on line 100, and chordal-distance display on line 104):
    `Papers.arxiv_2503_05654.euclidean_inner_eq_two_sub_norm_sub_sq_div_two`,
    `Papers.arxiv_2503_05654.not_forall_euclidean_inner_eq_two_sub_norm_sub_sq_div_two`,
    `Papers.arxiv_2503_05654.isSphericalCode_euclidean_iff_norm_sub`.
  - Lines 107–111 (Problem 1.1 and Newton–Gregory kissing number at `θ = π / 3`):
    `Papers.arxiv_2503_05654.exists_isSphericalCode_sphericalCodeMax_and_forall_le`,
    `Papers.arxiv_2503_05654.bddAbove_admitsSphericalCode_iff_ne_zero`,
    `Papers.arxiv_2503_05654.exists_injective_isSphericalCode_zero`,
    `Papers.arxiv_2503_05654.kissingNumber_eq_sphericalCodeMax`,
    `Papers.arxiv_2503_05654.exists_isSphericalCode_kissingNumber_and_forall_le`,
    `Papers.arxiv_2503_05654.kissingNumber_dim_one`,
    `Papers.arxiv_2503_05654.hexagonCode`,
    `Papers.arxiv_2503_05654.isSphericalCode_hexagonCode`,
    `Papers.arxiv_2503_05654.six_le_kissingNumber_two`,
    `Papers.arxiv_2503_05654.kissingNumber_two`.
  - Lines 113–123 (Gegenbauer polynomials `G_k^{(n)}` and weight `ρ(r) = (1 - r^2)^{(n-3)/2}`):
    `Papers.arxiv_2503_05654.eval_sphericalGegenbauerPoly_zero_on_Icc`,
    `Papers.arxiv_2503_05654.eval_sphericalGegenbauerPoly_one_on_Icc`,
    `Papers.arxiv_2503_05654.eval_sphericalGegenbauerPoly_rec_on_Icc`,
    `Papers.arxiv_2503_05654.eval_sphericalGegenbauerPoly_rec_on_Icc_of_two_le`,
    `Papers.arxiv_2503_05654.not_exists_recurrence_solution_sphericalGegenbauerPoly_dim_one_two`,
    `Papers.arxiv_2503_05654.intervalIntegrable_sphericalGegenbauerPoly_mul`,
    `Papers.arxiv_2503_05654.integral_Icc_sphericalGegenbauerPoly_mul_eq_zero`,
    `Papers.arxiv_2503_05654.not_intervalIntegrable_sphericalGegenbauerPoly_zero_one_dim_one`.
  - Lines 124–142 (Theorem 1.2):
    `Papers.arxiv_2503_05654.delsarte_goethals_seidel_bound_ambient`,
    `Papers.arxiv_2503_05654.delsarte_goethals_seidel_bound`,
    `Papers.arxiv_2503_05654.sphericalCodeMax_le_of_delsarte_ambient`.
  - Lines 144–158 (Theorem 1.3):
    `Papers.arxiv_2503_05654.pfender_spherical_code_bound`,
    `Papers.arxiv_2503_05654.pfender_spherical_code_bound_inv`,
    `Papers.arxiv_2503_05654.pfender_spherical_code_bound_real`,
    `Papers.arxiv_2503_05654.pfender_spherical_code_bound_inv_real`,
    `Papers.arxiv_2503_05654.not_pfender_spherical_code_bound_zero`.
-/

@[expose] public section

open Finset InnerProductGeometry MeasureTheory Polynomial
open scoped RealInnerProductSpace

namespace Papers.arxiv_2503_05654

/-! ### 1. Euclidean Spherical Codes and Chordal-Distance Reformulation -/

section EuclideanSphericalCode

/-- Unit-sphere polarization identity in `EuclideanSpace ℝ (Fin d)`: for unit vectors `τ` and `ω`,
`⟪τ, ω⟫ = (2 - ‖τ - ω‖ ^ 2) / 2`. -/
theorem euclidean_inner_eq_two_sub_norm_sub_sq_div_two {d : ℕ}
    {τ ω : EuclideanSpace ℝ (Fin d)} (hτ : ‖τ‖ = 1) (hω : ‖ω‖ = 1) :
    ⟪τ, ω⟫ = (2 - ‖τ - ω‖ ^ 2) / 2 :=
  inner_eq_two_sub_norm_sub_sq_div_two hτ hω

/-- On unconstrained vectors in `EuclideanSpace ℝ (Fin 1)`, the identity
`⟪τ, ω⟫ = (2 - ‖τ - ω‖ ^ 2) / 2` does not hold universally: at `τ = ω = 0`, the left-hand side is
`0` while the right-hand side is `1`. -/
theorem not_forall_euclidean_inner_eq_two_sub_norm_sub_sq_div_two :
    ¬ ∀ τ ω : EuclideanSpace ℝ (Fin 1), ⟪τ, ω⟫ = (2 - ‖τ - ω‖ ^ 2) / 2 := by
  intro h
  have h0 := h 0 0
  simp only [inner_zero_left, sub_zero, norm_zero] at h0
  norm_num at h0

/-- Chordal-distance characterization of `(d, n, θ)`-spherical codes in `EuclideanSpace ℝ (Fin d)`:
an `n`-tuple `τ` is an `(n, θ)`-spherical code if and only if every `τ j` has unit norm and
distinct entries satisfy `Real.sqrt (2 * (1 - Real.cos θ)) ≤ ‖τ j - τ k‖`. -/
theorem isSphericalCode_euclidean_iff_norm_sub {d n : ℕ} (θ : ℝ)
    (τ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsSphericalCode θ τ ↔
      (∀ j : Fin n, ‖τ j‖ = 1) ∧
        ∀ j k : Fin n, j ≠ k → Real.sqrt (2 * (1 - Real.cos θ)) ≤ ‖τ j - τ k‖ :=
  isSphericalCode_iff_norm_sub θ τ

end EuclideanSphericalCode

/-! ### 2. Extremal Spherical Code Size and Euclidean Kissing Numbers -/

section ExtremalAndKissing

private lemma cos_lt_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Real.cos θ < 1 := by
  rcases le_or_gt θ Real.pi with hle | hgt
  · simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ.1.le, hle⟩ hθ.1
  · have hsub : 2 * Real.pi - θ ∈ Set.Icc 0 Real.pi := ⟨by linarith [hθ.2], by linarith⟩
    have hlt : 0 < 2 * Real.pi - θ := by linarith [hθ.2]
    have hcos : Real.cos (2 * Real.pi - θ) < 1 := by
      simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) hsub hlt
    rwa [Real.cos_two_pi_sub] at hcos

/-- Attainment and maximality of `sphericalCodeMax d θ` in `EuclideanSpace ℝ (Fin d)`: for every
angle `θ ∈ Set.Ioo 0 (2 * Real.pi)`, there exists a `(d, sphericalCodeMax d θ, θ)`-spherical code
and every `(d, n, θ)`-spherical code satisfies `n ≤ sphericalCodeMax d θ`. -/
theorem exists_isSphericalCode_sphericalCodeMax_and_forall_le (d : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    (∃ τ : Fin (sphericalCodeMax d θ) → EuclideanSpace ℝ (Fin d), IsSphericalCode θ τ) ∧
      ∀ (n : ℕ) (τ : Fin n → EuclideanSpace ℝ (Fin d)),
        IsSphericalCode θ τ → n ≤ sphericalCodeMax d θ := by
  have hcos : Real.cos θ < 1 := cos_lt_one_of_mem_Ioo hθ
  refine ⟨(admitsSphericalCode_iff d (sphericalCodeMax d θ) θ).mp
      (admitsSphericalCode_sphericalCodeMax_of_cos_lt_one d hcos), ?_⟩
  intro n τ hcode
  exact le_sphericalCodeMax_of_cos_lt_one hcos ((admitsSphericalCode_iff d n θ).mpr ⟨τ, hcode⟩)

/-- For `1 ≤ d` and `θ ∈ Set.Ico 0 (2 * Real.pi)`, the set of admissible spherical code sizes
`{n : ℕ | AdmitsSphericalCode d n θ}` in `EuclideanSpace ℝ (Fin d)` is bounded above if and only if
`θ ≠ 0`. -/
theorem bddAbove_admitsSphericalCode_iff_ne_zero {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    BddAbove {n : ℕ | AdmitsSphericalCode d n θ} ↔ θ ≠ 0 := by
  refine ⟨fun ⟨B, hB⟩ h0 ↦ ?_, fun hne ↦ bddAbove_admitsSphericalCode_of_cos_lt_one
      (cos_lt_one_of_mem_Ioo ⟨lt_of_le_of_ne hθ.1 hne.symm, hθ.2⟩)⟩
  subst h0
  have hadm : AdmitsSphericalCode d (B + 1) 0 := by
    rw [admitsSphericalCode_iff]
    refine ⟨fun _ ↦ EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
    rw [isSphericalCode_iff]
    refine ⟨fun _ ↦ by simp, fun _ _ _ ↦ ?_⟩
    rw [EuclideanSpace.inner_single_left, Real.cos_zero]
    simp
  exact Nat.not_succ_le_self B (hB hadm)

/-- In dimension `2 ≤ d` at angle `θ = 0`, for every `n : ℕ` there exists an injective
`(d, n, 0)`-spherical code of `n` pairwise distinct unit vectors in `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_injective_isSphericalCode_zero {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ∃ τ : Fin n → EuclideanSpace ℝ (Fin d), Function.Injective τ ∧ IsSphericalCode 0 τ := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ 1
  let angle : Fin n → ℝ := fun j ↦ (j : ℝ) / ((n : ℝ) + 1)
  let τ : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ Real.cos (angle j) • e₀ + Real.sin (angle j) • e₁
  have hnorm (j : Fin n) : ‖τ j‖ = 1 := by
    have hsq : ‖τ j‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
      have he0 : ‖e₀‖ = 1 := by simp [e₀]
      have he1 : ‖e₁‖ = 1 := by simp [e₁]
      have horth : ⟪e₀, e₁⟫ = 0 := by
        simp [e₀, e₁, EuclideanSpace.inner_single_left]
      rw [he0, he1, horth]
      simp only [Real.norm_eq_abs, mul_one, mul_zero, RCLike.conj_to_real]
      nlinarith [sq_abs (Real.cos (angle j)), sq_abs (Real.sin (angle j)),
        Real.cos_sq_add_sin_sq (angle j)]
    nlinarith [norm_nonneg (τ j)]
  refine ⟨τ, ?_, ?_⟩
  · intro j k hjk
    have hcoord : ⟪e₀, τ j⟫ = ⟪e₀, τ k⟫ := congrArg (inner ℝ e₀) hjk
    have heval (i : Fin n) : ⟪e₀, τ i⟫ = Real.cos (angle i) := by
      simp [τ, e₀, e₁, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_left]
    rw [heval, heval] at hcoord
    have hmem (i : Fin n) : angle i ∈ Set.Icc 0 Real.pi := by
      refine ⟨div_nonneg (Nat.cast_nonneg i) (by positivity), ?_⟩
      have hle1 : angle i ≤ 1 := div_le_one_of_le₀
        (by exact_mod_cast (by omega : (i : ℕ) ≤ n + 1)) (by positivity)
      linarith [Real.two_le_pi]
    have hang_eq : angle j = angle k :=
      Real.strictAntiOn_cos.injOn (hmem j) (hmem k) hcoord
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hcast : ((j : ℕ) : ℝ) = ((k : ℕ) : ℝ) := by
      dsimp only [angle] at hang_eq
      rwa [div_left_inj₀ hpos] at hang_eq
    exact Fin.ext (Nat.cast_inj.mp hcast)
  · rw [isSphericalCode_iff]
    refine ⟨hnorm, fun j k _ ↦ ?_⟩
    rw [Real.cos_zero]
    have habs := abs_real_inner_le_norm (τ j) (τ k)
    rw [hnorm j, hnorm k, mul_one] at habs
    exact (le_abs_self _).trans habs

/-- The Euclidean kissing number in dimension `d` equals `sphericalCodeMax d (Real.pi / 3)`. -/
theorem kissingNumber_eq_sphericalCodeMax (d : ℕ) :
    kissingNumber d = sphericalCodeMax d (Real.pi / 3) :=
  kissingNumber_def d

/-- Attainment and maximality of the Euclidean kissing number `kissingNumber d`: in every dimension
`d`, there exists a `(d, kissingNumber d, π / 3)`-spherical code and every `(d, n, π / 3)`-spherical
code satisfies `n ≤ kissingNumber d`. -/
theorem exists_isSphericalCode_kissingNumber_and_forall_le (d : ℕ) :
    (∃ τ : Fin (kissingNumber d) → EuclideanSpace ℝ (Fin d),
        IsSphericalCode (Real.pi / 3) τ) ∧
      ∀ (n : ℕ) (τ : Fin n → EuclideanSpace ℝ (Fin d)),
        IsSphericalCode (Real.pi / 3) τ → n ≤ kissingNumber d := by
  rw [kissingNumber_def]
  exact exists_isSphericalCode_sphericalCodeMax_and_forall_le d
    ⟨by positivity, by linarith [Real.pi_pos]⟩

/-- In dimension `1`, the Euclidean kissing number is `2`. -/
theorem kissingNumber_dim_one : kissingNumber 1 = 2 :=
  kissingNumber_one

/-- Regular planar hexagon configuration of `6` unit vectors
`(cos (k * π / 3), sin (k * π / 3))` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def hexagonCode (k : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos ((k : ℝ) * (Real.pi / 3)), Real.sin ((k : ℝ) * (Real.pi / 3))]

/-- Definitional formula for `Papers.arxiv_2503_05654.hexagonCode`. -/
theorem hexagonCode_def (k : Fin 6) :
    hexagonCode k =
      WithLp.toLp 2 ![Real.cos ((k : ℝ) * (Real.pi / 3)), Real.sin ((k : ℝ) * (Real.pi / 3))] :=
  rfl

@[simp, grind =]
theorem hexagonCode_apply (k : Fin 6) (i : Fin 2) :
    (hexagonCode k).ofLp i =
      (![Real.cos ((k : ℝ) * (Real.pi / 3)), Real.sin ((k : ℝ) * (Real.pi / 3))] : Fin 2 → ℝ) i :=
  rfl

/-- The regular hexagon configuration `hexagonCode` is a `(2, 6, π / 3)`-spherical code in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isSphericalCode_hexagonCode : IsSphericalCode (Real.pi / 3) hexagonCode := by
  rw [isSphericalCode_iff]
  refine ⟨fun k ↦ ?_, fun j k hjk ↦ ?_⟩
  · have hsq : ‖hexagonCode k‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [hexagonCode_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact Real.cos_sq_add_sin_sq _
    nlinarith [norm_nonneg (hexagonCode k)]
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [hexagonCode_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
    have hcos_diff :
        Real.cos ((k : ℝ) * (Real.pi / 3)) * Real.cos ((j : ℝ) * (Real.pi / 3)) +
          Real.sin ((k : ℝ) * (Real.pi / 3)) * Real.sin ((j : ℝ) * (Real.pi / 3)) =
        Real.cos (|((k : ℤ) - (j : ℤ) : ℝ)| * (Real.pi / 3)) := by
      rw [← Real.cos_sub, ← Real.cos_abs, ← sub_mul, abs_mul,
        abs_of_pos (by positivity : 0 < Real.pi / 3)]
      push_cast
      rfl
    rw [hcos_diff, Real.cos_pi_div_three]
    set m : ℕ := ((k : ℤ) - (j : ℤ)).natAbs
    have hm_cast : |((k : ℤ) - (j : ℤ) : ℝ)| = (m : ℝ) := by
      rw [show ((k : ℤ) - (j : ℤ) : ℝ) = (((k : ℤ) - (j : ℤ) : ℤ) : ℝ) by push_cast; rfl,
        ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hm_pos : 1 ≤ m := by
      have hne : (k : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.mpr (by
        intro h; exact hjk (Fin.ext (Int.ofNat.inj h)).symm)
      exact Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hne)
    have hm_le : m ≤ 5 := by omega
    rw [hm_cast]
    interval_cases m
    · rw [Nat.cast_one, one_mul, Real.cos_pi_div_three]
    · rw [show ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by push_cast; ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    · rw [show ((3 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi by push_cast; ring, Real.cos_pi]
      norm_num
    · rw [show ((4 : ℕ) : ℝ) * (Real.pi / 3) =
          2 * Real.pi - (Real.pi - Real.pi / 3) by push_cast; ring,
        Real.cos_two_pi_sub, Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    · rw [show ((5 : ℕ) : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by push_cast; ring,
        Real.cos_two_pi_sub, Real.cos_pi_div_three]

/-- Planar kissing-number lower bound `6 ≤ kissingNumber 2`, witnessed by `hexagonCode`. -/
theorem six_le_kissingNumber_two : 6 ≤ kissingNumber 2 :=
  (exists_isSphericalCode_kissingNumber_and_forall_le 2).2 6 hexagonCode
    isSphericalCode_hexagonCode

/-- Exact planar kissing number `kissingNumber 2 = 6`: at least `6` unit vectors at angular
separation `π / 3` are realized by `hexagonCode`, and pigeonhole on six sectors of `(-π, π]`
via `Complex.arg` excludes `7` or more. -/
theorem kissingNumber_two : kissingNumber 2 = 6 := by
  refine le_antisymm ?_ six_le_kissingNumber_two
  rw [kissingNumber_def]
  refine sphericalCodeMax_le fun n hadm ↦ ?_
  obtain ⟨τ, hcode⟩ := (admitsSphericalCode_iff 2 n (Real.pi / 3)).mp hadm
  let z : Fin n → ℂ := fun j ↦ ⟨(τ j).ofLp 0, (τ j).ofLp 1⟩
  have hz_norm (j : Fin n) : ‖z j‖ = 1 := by
    have hsq : (τ j).ofLp 0 ^ 2 + (τ j).ofLp 1 ^ 2 = 1 := by
      have hn1 := hcode.norm_eq_one j
      have hnsq : ‖τ j‖ ^ 2 = 1 := by rw [hn1, one_pow]
      rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hnsq
    rw [Complex.norm_def, Complex.normSq_mk]
    have hmul : (τ j).ofLp 0 * (τ j).ofLp 0 + (τ j).ofLp 1 * (τ j).ofLp 1 = 1 := by
      linarith [hsq]
    rw [hmul, Real.sqrt_one]
  have hz_ne (j : Fin n) : z j ≠ 0 := fun h0 ↦ by
    have hn := hz_norm j
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  let θ : Fin n → ℝ := fun j ↦ Complex.arg (z j)
  let t : Fin n → ℝ := fun j ↦ (Real.pi - θ j) / (Real.pi / 3)
  have ht_nonneg (j : Fin n) : 0 ≤ t j :=
    div_nonneg (sub_nonneg.mpr (Complex.arg_mem_Ioc (z j)).2) (by positivity)
  have ht_lt_six (j : Fin n) : t j < 6 := by
    have hgt : -Real.pi < θ j := (Complex.arg_mem_Ioc (z j)).1
    rw [div_lt_iff₀ (by positivity)]
    linarith
  let sector : Fin n → Fin 6 := fun j ↦
    ⟨⌊t j⌋₊, (Nat.floor_lt (ht_nonneg j)).mpr (by exact_mod_cast ht_lt_six j)⟩
  have hinj : Function.Injective sector := by
    intro j k hjk
    by_contra hne
    have hfl : ⌊t j⌋₊ = ⌊t k⌋₊ := Fin.mk.inj hjk
    have hj_lo : (⌊t j⌋₊ : ℝ) ≤ t j := Nat.floor_le (ht_nonneg j)
    have hj_hi : t j < (⌊t j⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (t j)
    have hk_lo : (⌊t j⌋₊ : ℝ) ≤ t k := hfl ▸ Nat.floor_le (ht_nonneg k)
    have hk_hi : t k < (⌊t j⌋₊ : ℝ) + 1 := hfl ▸ Nat.lt_floor_add_one (t k)
    have habs_t : |t j - t k| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have habs_θ : |θ j - θ k| < Real.pi / 3 := by
      have hdiff : θ k - θ j = (t j - t k) * (Real.pi / 3) := by
        dsimp only [t]
        field_simp [Real.pi_ne_zero]
        ring
      rw [abs_sub_comm, hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 3)]
      nlinarith [Real.pi_pos]
    have hinner : ⟪τ j, τ k⟫ = Real.cos |θ j - θ k| := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      have hcos (i : Fin n) : (τ i).ofLp 0 = Real.cos (θ i) := by
        have hc := Complex.cos_arg (hz_ne i)
        rw [hz_norm i, div_one] at hc
        exact hc.symm
      have hsin (i : Fin n) : (τ i).ofLp 1 = Real.sin (θ i) := by
        have hs := Complex.sin_arg (z i)
        rw [hz_norm i, div_one] at hs
        exact hs.symm
      rw [hcos j, hcos k, hsin j, hsin k, mul_comm (Real.cos (θ k)),
        mul_comm (Real.sin (θ k)), ← Real.cos_sub, Real.cos_abs]
    have hcos_gt : Real.cos (Real.pi / 3) < Real.cos |θ j - θ k| :=
      Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ habs_θ
    linarith [hcode.inner_le_cos hne, hinner]
  simpa using Fintype.card_le_of_injective sector hinj

end ExtremalAndKissing

/-! ### 3. Gegenbauer Polynomials on `[-1, 1]` and Weight Orthogonality -/

section GegenbauerOrthogonality

/-- Base case `G_0^{(n)}(r) = 1` for all `r ∈ Set.Icc (-1 : ℝ) 1`. -/
theorem eval_sphericalGegenbauerPoly_zero_on_Icc (n : ℕ) :
    ∀ r ∈ Set.Icc (-1 : ℝ) 1, (Polynomial.sphericalGegenbauerPoly ℝ n 0).eval r = 1 :=
  fun _ _ ↦ by simp

/-- Degree-one case `G_1^{(n)}(r) = r` for all `r ∈ Set.Icc (-1 : ℝ) 1`. -/
theorem eval_sphericalGegenbauerPoly_one_on_Icc (n : ℕ) :
    ∀ r ∈ Set.Icc (-1 : ℝ) 1, (Polynomial.sphericalGegenbauerPoly ℝ n 1).eval r = r :=
  fun _ _ ↦ by simp

/-- Three-term recurrence for `Polynomial.sphericalGegenbauerPoly ℝ n k` evaluated on
`Set.Icc (-1 : ℝ) 1` when `2 ≤ k` and `n + k ≠ 3` (ensuring a nonvanishing denominator
`(k : ℝ) + (n : ℝ) - 3 ≠ 0`). -/
theorem eval_sphericalGegenbauerPoly_rec_on_Icc {n k : ℕ} (hk : 2 ≤ k) (hnk : n + k ≠ 3) :
    ∀ r ∈ Set.Icc (-1 : ℝ) 1,
      (Polynomial.sphericalGegenbauerPoly ℝ n k).eval r =
        ((2 * (k : ℝ) + (n : ℝ) - 4) * r *
            (Polynomial.sphericalGegenbauerPoly ℝ n (k - 1)).eval r -
          ((k : ℝ) - 1) *
            (Polynomial.sphericalGegenbauerPoly ℝ n (k - 2)).eval r) /
          ((k : ℝ) + (n : ℝ) - 3) := by
  intro r _
  have hden : (k : ℝ) + (n : ℝ) - 3 ≠ 0 := by
    intro h0
    apply hnk
    have hcast : ((n + k : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_inj.mp hcast
  rw [eq_div_iff hden, Polynomial.sphericalGegenbauerPoly_rec_ge_two hk]
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  calc
    (((2 * (k : ℝ) + (n : ℝ) - 4) / ((k : ℝ) + (n : ℝ) - 3)) * r *
          (Polynomial.sphericalGegenbauerPoly ℝ n (k - 1)).eval r -
        (((k : ℝ) - 1) / ((k : ℝ) + (n : ℝ) - 3)) *
          (Polynomial.sphericalGegenbauerPoly ℝ n (k - 2)).eval r) *
        ((k : ℝ) + (n : ℝ) - 3)
      = ((2 * (k : ℝ) + (n : ℝ) - 4) / ((k : ℝ) + (n : ℝ) - 3) * ((k : ℝ) + (n : ℝ) - 3)) *
          r * (Polynomial.sphericalGegenbauerPoly ℝ n (k - 1)).eval r -
        (((k : ℝ) - 1) / ((k : ℝ) + (n : ℝ) - 3) * ((k : ℝ) + (n : ℝ) - 3)) *
          (Polynomial.sphericalGegenbauerPoly ℝ n (k - 2)).eval r := by ring
    _ = (2 * (k : ℝ) + (n : ℝ) - 4) * r *
          (Polynomial.sphericalGegenbauerPoly ℝ n (k - 1)).eval r -
        ((k : ℝ) - 1) *
          (Polynomial.sphericalGegenbauerPoly ℝ n (k - 2)).eval r := by
          rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]

/-- Three-term recurrence for `Polynomial.sphericalGegenbauerPoly ℝ n k` on `Set.Icc (-1 : ℝ) 1`
in the nonsingular spherical regime `2 ≤ n` and `2 ≤ k`. -/
theorem eval_sphericalGegenbauerPoly_rec_on_Icc_of_two_le {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ∀ r ∈ Set.Icc (-1 : ℝ) 1,
      (Polynomial.sphericalGegenbauerPoly ℝ n k).eval r =
        ((2 * (k : ℝ) + (n : ℝ) - 4) * r *
            (Polynomial.sphericalGegenbauerPoly ℝ n (k - 1)).eval r -
          ((k : ℝ) - 1) *
            (Polynomial.sphericalGegenbauerPoly ℝ n (k - 2)).eval r) /
          ((k : ℝ) + (n : ℝ) - 3) :=
  eval_sphericalGegenbauerPoly_rec_on_Icc hk (by omega)

/-- At `n = 1` and `k = 2`, the denominator `k + n - 3` vanishes while the recurrence right-hand
side evaluates to `-1` at `r = 0`, so no function `g : ℝ → ℝ` satisfies the cleared three-term
recurrence on `Set.Icc (-1 : ℝ) 1`. -/
theorem not_exists_recurrence_solution_sphericalGegenbauerPoly_dim_one_two :
    ¬ ∃ g : ℝ → ℝ, ∀ r ∈ Set.Icc (-1 : ℝ) 1,
      ((2 : ℝ) + (1 : ℝ) - 3) * g r =
        (2 * (2 : ℝ) + (1 : ℝ) - 4) * r *
            (Polynomial.sphericalGegenbauerPoly ℝ 1 1).eval r -
          ((2 : ℝ) - 1) * (Polynomial.sphericalGegenbauerPoly ℝ 1 0).eval r := by
  rintro ⟨g, hg⟩
  have h0 := hg 0 ⟨by norm_num, by norm_num⟩
  simp only [Polynomial.sphericalGegenbauerPoly_one, Polynomial.sphericalGegenbauerPoly_zero,
    eval_X, eval_one] at h0
  norm_num at h0

/-- Interval integrability on `(-1)..1` of the Gegenbauer product against the weight
`(1 - r ^ 2) ^ ((n - 3) / 2)` for every `2 ≤ n` and all degrees `j, k : ℕ`. -/
theorem intervalIntegrable_sphericalGegenbauerPoly_mul {n : ℕ} (hn : 2 ≤ n) (j k : ℕ) :
    IntervalIntegrable
      (fun r : ℝ ↦ (1 - r ^ 2) ^ (((n : ℝ) - 3) / 2) *
        (Polynomial.sphericalGegenbauerPoly ℝ n j).eval r *
        (Polynomial.sphericalGegenbauerPoly ℝ n k).eval r)
      MeasureTheory.volume (-1) 1 := by
  refine (Polynomial.intervalIntegrable_sphericalGegenbauerWeight_mul hn
    (Polynomial.sphericalGegenbauerPoly ℝ n j *
      Polynomial.sphericalGegenbauerPoly ℝ n k)).congr fun r _ ↦ ?_
  rw [eval_mul, mul_assoc]

/-- Weight orthogonality on `[-1, 1]` of `Polynomial.sphericalGegenbauerPoly ℝ n j` and
`Polynomial.sphericalGegenbauerPoly ℝ n k` against `(1 - r ^ 2) ^ ((n - 3) / 2)` for `2 ≤ n` and
distinct degrees `j ≠ k`. -/
theorem integral_Icc_sphericalGegenbauerPoly_mul_eq_zero {n j k : ℕ} (hn : 2 ≤ n) (hjk : j ≠ k) :
    ∫ r in (-1 : ℝ)..1, (1 - r ^ 2) ^ (((n : ℝ) - 3) / 2) *
      (Polynomial.sphericalGegenbauerPoly ℝ n j).eval r *
      (Polynomial.sphericalGegenbauerPoly ℝ n k).eval r = 0 :=
  Polynomial.integral_sphericalGegenbauerPoly_mul_eq_zero hn hjk

/-- At `n = 1`, the Gegenbauer orthogonality integrand for the distinct degrees `j = 0` and `k = 1`
fails `IntervalIntegrable` on `(-1)..1`, showing that `2 ≤ n` is needed for weight integrability. -/
theorem not_intervalIntegrable_sphericalGegenbauerPoly_zero_one_dim_one :
    ¬ IntervalIntegrable
      (fun r : ℝ ↦ (1 - r ^ 2) ^ (((1 : ℝ) - 3) / 2) *
        (Polynomial.sphericalGegenbauerPoly ℝ 1 0).eval r *
        (Polynomial.sphericalGegenbauerPoly ℝ 1 1).eval r)
      MeasureTheory.volume (-1) 1 := by
  intro hint
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hint
  have hsub : IntegrableOn
      (fun r : ℝ ↦ (1 - r ^ 2) ^ (((1 : ℝ) - 3) / 2) *
        (Polynomial.sphericalGegenbauerPoly ℝ 1 0).eval r *
        (Polynomial.sphericalGegenbauerPoly ℝ 1 1).eval r)
      (Set.Ioo (1 / 2 : ℝ) 1) MeasureTheory.volume :=
    hint.mono_set (Set.Ioo_subset_Ioo (by norm_num) le_rfl)
  have hdom := hsub.const_mul (4 : ℝ)
  have hinv_sub : IntegrableOn (fun r : ℝ ↦ (1 - r)⁻¹) (Set.Ioo (1 / 2 : ℝ) 1)
      MeasureTheory.volume := by
    refine hdom.mono' ((measurable_const.sub measurable_id).inv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simp only [Polynomial.sphericalGegenbauerPoly_zero, Polynomial.sphericalGegenbauerPoly_one,
      eval_one, eval_X, mul_one, Real.norm_eq_abs]
    have hexp : ((1 : ℝ) - 3) / 2 = -1 := by norm_num
    have h1mr : 0 < 1 - r := by linarith [hr.2]
    have h1pr : 0 < 1 + r := by linarith [hr.1]
    rw [hexp, Real.rpow_neg_one, abs_of_pos (inv_pos.mpr h1mr),
      show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, mul_inv]
    rw [← mul_le_mul_iff_right₀ h1mr, ← mul_le_mul_iff_right₀ h1pr]
    have h1mr_ne : 1 - r ≠ 0 := h1mr.ne'
    have h1pr_ne : 1 + r ≠ 0 := h1pr.ne'
    have hlhs : (1 - r)⁻¹ * (1 - r) * (1 + r) = 1 + r := by
      rw [inv_mul_cancel₀ h1mr_ne, one_mul]
    have hrhs : 4 * ((1 - r)⁻¹ * (1 + r)⁻¹ * r) * (1 - r) * (1 + r) = 4 * r := by
      field_simp [h1mr_ne, h1pr_ne]
    linarith [hr.1, hr.2, hlhs, hrhs]
  have hint_sub : IntervalIntegrable (fun r : ℝ ↦ (1 - r)⁻¹) MeasureTheory.volume (1 / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)).mpr hinv_sub
  have hint_inv := hint_sub.comp_sub_left 1
  simp only [sub_sub_cancel, sub_self, intervalIntegrable_inv_iff, Set.mem_uIcc] at hint_inv
  norm_num at hint_inv

end GegenbauerOrthogonality

/-! ### 4. Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein Linear Programming Bound -/

section DelsarteBound

/-- **Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein linear programming bound** in ambient
dimension `2 ≤ d`: for any `(d, n, θ)`-spherical code `τ : Fin n → EuclideanSpace ℝ (Fin d)` and
any real polynomial `P = ∑ k ∈ range (m + 1), C (a k) * sphericalGegenbauerPoly ℝ d k` satisfying
`P.eval r ≤ 0` on `[-1, Real.cos θ]`, `0 < a 0`, and `0 ≤ a k` for `1 ≤ k ≤ m`, one has
`(n : ℝ) ≤ P.eval 1 / a 0`. -/
theorem delsarte_goethals_seidel_bound_ambient {d n m : ℕ} (hd : 2 ≤ d) {θ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hcode : IsSphericalCode θ τ)
    {P : ℝ[X]} {a : ℕ → ℝ}
    (hP_neg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), P.eval r ≤ 0)
    (hP_eq : P = ∑ k ∈ Finset.range (m + 1),
      Polynomial.C (a k) * Polynomial.sphericalGegenbauerPoly ℝ d k)
    (ha0 : 0 < a 0) (hak : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ a k) :
    (n : ℝ) ≤ P.eval 1 / a 0 :=
  hcode.euclidean_delsarte_lp_bound hd hP_neg hP_eq ha0 hak

/-- **Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein linear programming bound** at code-size
Gegenbauer index `2 ≤ n`: for any ambient dimension `d : ℕ`, any `(d, n, θ)`-spherical code
`τ : Fin n → EuclideanSpace ℝ (Fin d)` with `2 ≤ n`, and any real polynomial
`P = ∑ k ∈ range (m + 1), C (a k) * sphericalGegenbauerPoly ℝ n k` satisfying `P.eval r ≤ 0` on
`[-1, Real.cos θ]`, `0 < a 0`, and `0 ≤ a k` for `1 ≤ k ≤ m`, one has `(n : ℝ) ≤ P.eval 1 / a 0`. -/
theorem delsarte_goethals_seidel_bound {d n m : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hcode : IsSphericalCode θ τ)
    {P : ℝ[X]} {a : ℕ → ℝ}
    (hP_neg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), P.eval r ≤ 0)
    (hP_eq : P = ∑ k ∈ Finset.range (m + 1),
      Polynomial.C (a k) * Polynomial.sphericalGegenbauerPoly ℝ n k)
    (ha0 : 0 < a 0) (hak : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ a k) :
    (n : ℝ) ≤ P.eval 1 / a 0 :=
  hcode.delsarte_lp_bound_card_index hn hP_neg hP_eq ha0 hak

/-- Extremal Delsarte upper bound on `sphericalCodeMax d θ` in `EuclideanSpace ℝ (Fin d)` for
`2 ≤ d` and `θ ∈ Set.Ioo 0 (2 * Real.pi)`. -/
theorem sphericalCodeMax_le_of_delsarte_ambient {d m : ℕ} (hd : 2 ≤ d) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) {P : ℝ[X]} {a : ℕ → ℝ}
    (hP_neg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), P.eval r ≤ 0)
    (hP_eq : P = ∑ k ∈ Finset.range (m + 1),
      Polynomial.C (a k) * Polynomial.sphericalGegenbauerPoly ℝ d k)
    (ha0 : 0 < a 0) (hak : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ a k) :
    (sphericalCodeMax d θ : ℝ) ≤ P.eval 1 / a 0 := by
  obtain ⟨τ, hcode⟩ := (exists_isSphericalCode_sphericalCodeMax_and_forall_le d hθ).1
  exact delsarte_goethals_seidel_bound_ambient hd hcode hP_neg hP_eq ha0 hak

end DelsarteBound

/-! ### 5. Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein–Pfender Bound -/

section PfenderBound

/-- **Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein–Pfender bound** in
`EuclideanSpace ℝ (Fin d)` (subtype domain `φ : Set.Icc (-1 : ℝ) 1 → ℝ`): for `1 ≤ n`, `0 < c`,
and a `(d, n, θ)`-spherical code `τ`, if `0 ≤ ∑ j, ∑ k, φ ⟨⟪τ j, τ k⟫, _⟩` and `φ r + c ≤ 0` for
all `r : Set.Icc (-1 : ℝ) 1` with `(r : ℝ) ≤ Real.cos θ`, then `(n : ℝ) ≤ (φ 1 + c) / c`. -/
theorem pfender_spherical_code_bound {d n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hcode : IsSphericalCode θ τ)
    {φ : Set.Icc (-1 : ℝ) 1 → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨⟪τ j, τ k⟫, hcode.inner_mem_Icc j k⟩)
    (hneg : ∀ r : Set.Icc (-1 : ℝ) 1, (r : ℝ) ≤ Real.cos θ → φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ ⟨1, by norm_num⟩ + c) / c :=
  hcode.pfender_bound hn hc hsum hneg

/-- **Normalized Pfender reciprocal bound** in `EuclideanSpace ℝ (Fin d)` (subtype domain
`φ : Set.Icc (-1 : ℝ) 1 → ℝ`): for all `n : ℕ`, `0 < c`, and any `(d, n, θ)`-spherical code `τ`,
if `0 ≤ ∑ j, ∑ k, φ ⟨⟪τ j, τ k⟫, _⟩`, `φ r + c ≤ 0` for all `r : Set.Icc (-1 : ℝ) 1` with
`(r : ℝ) ≤ Real.cos θ`, and `φ 1 + c ≤ 1`, then `(n : ℝ) ≤ 1 / c`. -/
theorem pfender_spherical_code_bound_inv {d n : ℕ} {θ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hcode : IsSphericalCode θ τ)
    {φ : Set.Icc (-1 : ℝ) 1 → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨⟪τ j, τ k⟫, hcode.inner_mem_Icc j k⟩)
    (hneg : ∀ r : Set.Icc (-1 : ℝ) 1, (r : ℝ) ≤ Real.cos θ → φ r + c ≤ 0)
    (hle : φ ⟨1, by norm_num⟩ + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.pfender_bound_inv hc hsum hneg hle

/-- **Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein–Pfender bound** in
`EuclideanSpace ℝ (Fin d)` (`φ : ℝ → ℝ` form): for `1 ≤ n`, `0 < c`, and a `(d, n, θ)`-spherical
code `τ`, if `0 ≤ ∑ j, ∑ k, φ ⟪τ j, τ k⟫` and `φ r + c ≤ 0` for all
`r ∈ Set.Icc (-1 : ℝ) (Real.cos θ)`, then `(n : ℝ) ≤ (φ 1 + c) / c`. -/
theorem pfender_spherical_code_bound_real {d n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hcode : IsSphericalCode θ τ)
    {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟪τ j, τ k⟫)
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ 1 + c) / c :=
  hcode.pfender_bound_real hn hc hsum hneg

/-- **Normalized Pfender reciprocal bound** in `EuclideanSpace ℝ (Fin d)` (`φ : ℝ → ℝ` form): for
all `n : ℕ`, `0 < c`, and any `(d, n, θ)`-spherical code `τ`, if `0 ≤ ∑ j, ∑ k, φ ⟪τ j, τ k⟫`,
`φ r + c ≤ 0` on `Set.Icc (-1 : ℝ) (Real.cos θ)`, and `φ 1 + c ≤ 1`, then `(n : ℝ) ≤ 1 / c`. -/
theorem pfender_spherical_code_bound_inv_real {d n : ℕ} {θ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hcode : IsSphericalCode θ τ)
    {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟪τ j, τ k⟫)
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), φ r + c ≤ 0)
    (hle : φ 1 + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.pfender_bound_inv_real hc hsum hneg hle

/-- At `n = 0`, the unnormalized Pfender quotient `(φ 1 + c) / c` can be negative (`-1` for
`φ ≡ -2` and `c = 1`), showing that `1 ≤ n` is needed in `pfender_spherical_code_bound`. -/
theorem not_pfender_spherical_code_bound_zero (d : ℕ) :
    ∃ (θ : ℝ) (τ : Fin 0 → EuclideanSpace ℝ (Fin d)) (hcode : IsSphericalCode θ τ)
      (φ : Set.Icc (-1 : ℝ) 1 → ℝ) (c : ℝ),
      0 < c ∧
      (0 ≤ ∑ j : Fin 0, ∑ k : Fin 0, φ ⟨⟪τ j, τ k⟫, hcode.inner_mem_Icc j k⟩) ∧
      (∀ r : Set.Icc (-1 : ℝ) 1, (r : ℝ) ≤ Real.cos θ → φ r + c ≤ 0) ∧
      ¬ ((0 : ℝ) ≤ (φ ⟨1, by norm_num⟩ + c) / c) := by
  have hcode : IsSphericalCode (Real.pi / 2) (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin d)) := by
    rw [isSphericalCode_iff]
    exact ⟨fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  refine ⟨Real.pi / 2, Fin.elim0, hcode, fun _ ↦ -2, 1, zero_lt_one, by simp, ?_, by norm_num⟩
  intro _ _
  norm_num

end PfenderBound

end Papers.arxiv_2503_05654

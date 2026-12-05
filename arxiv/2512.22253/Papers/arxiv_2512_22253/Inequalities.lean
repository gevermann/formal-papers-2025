module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bayaz Daraby, Asghar Rahimi, Hasan
   Haddadzadeh, "A New Class of Fuzzy Inner Products and Fuzzy Norms over Ordered Intervals",
   arXiv:2512.22253 (v1), https://arxiv.org/abs/2512.22253. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2512_22253.FuzzyStructures
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fundamental Inequalities for Fuzzy Inner Products over Ordered Intervals

This module establishes the fundamental geometric and algebraic inequalities for fuzzy inner
products in the simplified two-sided boundedness regime
(`A_α |⟪x, y⟫'| ≤ |⟪x, y⟫_α| ≤ B_α |⟪x, y⟫'|`):
the two-sided induced fuzzy norm bounds, the Fuzzy Cauchy--Schwarz Inequality (together with its
squared form), the Fuzzy Parallelogram Inequality, the Real Fuzzy Polarization Inequality, the
Fuzzy Bessel Inequality (together with a counterexample showing why orthonormality rather than mere
orthogonality is required), all twelve zero-product, quasi-linearity, and quasi-symmetry properties,
and their uniform-in-`α` corollaries.

## Main declarations

- `Papers.«arxiv-2512.22253».SimpleFuzzyInnerProduct.induced_norm_sq_bounds`: two-sided bounds
  `|‖x‖_α²| / B_α ≤ ‖x‖'² ≤ |‖x‖_α²| / A_α`.
- `Papers.«arxiv-2512.22253».SimpleFuzzyInnerProduct.fuzzy_cauchy_schwarz`,
  `fuzzy_cauchy_schwarz_sq`: Fuzzy Cauchy--Schwarz inequality
  `|⟪x, y⟫_α| ≤ (B_α / A_α) |‖x‖_α ‖y‖_α|` and its squared form.
- `Papers.«arxiv-2512.22253».SimpleFuzzyInnerProduct.fuzzy_parallelogram`: Fuzzy Parallelogram
  two-sided inequality.
- `Papers.«arxiv-2512.22253».SimpleFuzzyInnerProduct.fuzzy_polarization_real`: Real Fuzzy
  Polarization inequality on real inner product spaces (and `fuzzy_polarization_euclidean` on `ℝⁿ`).
- `Papers.«arxiv-2512.22253».SimpleFuzzyInnerProduct.fuzzy_bessel`: Fuzzy Bessel inequality for
  orthonormal sequences.
- `Papers.«arxiv-2512.22253».SimpleFuzzyInnerProduct.fuzzy_inner_self_eq_zero_iff`,
  `fuzzy_inner_zero_left`, `fuzzy_inner_smul_left_bounds`, `fuzzy_inner_smul_right_bounds`,
  `fuzzy_inner_smul_left_swap_bounds`, `fuzzy_inner_norm_smul_right_swap_bounds`,
  `fuzzy_inner_smul_right_swap_bounds`: zero-product and quasi-homogeneity bounds (Prop. 5.2).
- `Papers.«arxiv-2512.22253».SimpleFuzzyInnerProduct.exists_uniform_fuzzy_inner_bound`: uniform
  bounds with `M = sup_α (B_α / A_α) ≥ 1`.
- `Papers.«arxiv-2512.22253».fuzzy_bessel_not_orthogonal_counterexample`: counterexample on
  `ℓ²(ℕ, ℂ)` showing that nonzero pairwise orthogonality does not suffice for Fuzzy Bessel.
- `Papers.«arxiv-2512.22253».section_1_fuzzy_bessel_exponent_counterexample`: counterexample on
  `ℓ²(ℕ, ℂ)` refuting the Section 1 preview bound `(B_α / A_α)² |‖x‖_α|²` (`ASLY.tex`, lines
  171--175) when `A_α > 1`.

## Source correspondence

- Section 1 (`ASLY.tex`, lines 168--175): squared Fuzzy Cauchy--Schwarz inequality
  (`fuzzy_cauchy_schwarz_sq`) and Fuzzy Bessel preview
  (`section_1_fuzzy_bessel_exponent_counterexample`).
- Section 5 (`ASLY.tex`, lines 522--898): `\label{lemma:fuzzy-norm-bounds}`,
  `\label{prop:fuzzy-inequalities}` (parts `(i)`--`(iv)`), `\label{prop:fuzzy-inner-properties}`
  (parts `1`--`12`), and Corollary 5.1 (parts `1`--`10`).

## Formalization notes

- Section 1 (`ASLY.tex`, lines 171--175) writes `\sum_{i=1}^∞ |⟪x, eᵢ⟫_α|² ≤ (B_α / A_α)² |‖x‖_α|²`
  with `(B_α / A_α)²` instead of Proposition 5.1(iv)'s `B_α² / A_α`; when `A_α > 1`, this fails
  (see `section_1_fuzzy_bessel_exponent_counterexample`), whereas
  `SimpleFuzzyInnerProduct.fuzzy_bessel` establishes the valid `B_α² / A_α` bound.
- Proposition 5.1(iv) (`ASLY.tex`, line 596) states Fuzzy Bessel's Inequality for an "orthogonal
  sequence" `{e_i}`, omitting the unit-norm normalization from Lemma 2.1 (`Orthonormal`). For a
  merely nonzero pairwise orthogonal sequence with `‖e₀‖' > 1`, the inequality fails (see
  `fuzzy_bessel_not_orthogonal_counterexample`); under `Orthonormal`, it holds unconditionally.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_22253

open scoped InnerProductSpace lp

private lemma norm_inner_self_sq {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] (x : X) :
    ‖⟪x, x⟫_𝕜‖ = ‖x‖ ^ 2 := by
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq]

namespace SimpleFuzzyInnerProduct

/-- Two-sided induced fuzzy norm bounds:
`|‖x‖_α²| / B_α ≤ ‖x‖'² ≤ |‖x‖_α²| / A_α` for every `x ∈ X` and `α ∈ (0, 1]`. -/
theorem induced_norm_sq_bounds {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (x : X) :
    ‖(inducedFuzzyNorm F.fip α x) ^ 2‖ / F.upperBound α ≤ ‖x‖ ^ 2 ∧
      ‖x‖ ^ 2 ≤ ‖(inducedFuzzyNorm F.fip α x) ^ 2‖ / F.lowerBound α := by
  rw [inducedFuzzyNorm_sq]
  have hA : 0 < F.lowerBound α := F.lowerBound_pos α
  have hB : 0 < F.upperBound α := F.upperBound_pos α
  have hlow := F.lower_le α x x
  have hupp := F.upper_le α x x
  rw [norm_inner_self_sq] at hlow hupp
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hB]
    linarith
  · rw [le_div_iff₀ hA]
    linarith

/-- Fuzzy Cauchy--Schwarz Inequality:
`|⟪x, y⟫_α| ≤ (B_α / A_α) |‖x‖_α ‖y‖_α|` for all `x, y ∈ X` and `α ∈ (0, 1]`. -/
theorem fuzzy_cauchy_schwarz {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (x y : X) :
    ‖F.fip α x y‖ ≤
      (F.upperBound α / F.lowerBound α) *
        ‖inducedFuzzyNorm F.fip α x * inducedFuzzyNorm F.fip α y‖ := by
  have hA : 0 < F.lowerBound α := F.lowerBound_pos α
  have hB : 0 < F.upperBound α := F.upperBound_pos α
  have hx : F.lowerBound α * ‖x‖ ^ 2 ≤ ‖(inducedFuzzyNorm F.fip α x) ^ 2‖ := by
    rw [inducedFuzzyNorm_sq]
    have h := F.lower_le α x x
    rwa [norm_inner_self_sq] at h
  have hy : F.lowerBound α * ‖y‖ ^ 2 ≤ ‖(inducedFuzzyNorm F.fip α y) ^ 2‖ := by
    rw [inducedFuzzyNorm_sq]
    have h := F.lower_le α y y
    rwa [norm_inner_self_sq] at h
  have hxy : ‖F.fip α x y‖ ≤ F.upperBound α * (‖x‖ * ‖y‖) :=
    le_trans (F.upper_le α x y) (mul_le_mul_of_nonneg_left (norm_inner_le_norm x y) (le_of_lt hB))
  have hsq : ‖F.fip α x y‖ ^ 2 ≤
      ((F.upperBound α / F.lowerBound α) *
        ‖inducedFuzzyNorm F.fip α x * inducedFuzzyNorm F.fip α y‖) ^ 2 := by
    calc ‖F.fip α x y‖ ^ 2
        ≤ (F.upperBound α * (‖x‖ * ‖y‖)) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
            exact hxy)
      _ = (F.upperBound α / F.lowerBound α) ^ 2 *
            ((F.lowerBound α * ‖x‖ ^ 2) * (F.lowerBound α * ‖y‖ ^ 2)) := by
          field_simp [ne_of_gt hA]
      _ ≤ (F.upperBound α / F.lowerBound α) ^ 2 *
            (‖(inducedFuzzyNorm F.fip α x) ^ 2‖ * ‖(inducedFuzzyNorm F.fip α y) ^ 2‖) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact mul_le_mul hx hy (by positivity) (norm_nonneg _)
      _ = ((F.upperBound α / F.lowerBound α) *
            ‖inducedFuzzyNorm F.fip α x * inducedFuzzyNorm F.fip α y‖) ^ 2 := by
          rw [norm_mul, norm_pow, norm_pow]
          ring
  have hrhs : 0 ≤ (F.upperBound α / F.lowerBound α) *
      ‖inducedFuzzyNorm F.fip α x * inducedFuzzyNorm F.fip α y‖ := by
    positivity
  nlinarith [norm_nonneg (F.fip α x y)]

/-- Squared Fuzzy Cauchy--Schwarz Inequality:
`|⟪x, y⟫_α|² ≤ (B_α / A_α)² |‖x‖_α ‖y‖_α|²` for all `x, y ∈ X` and `α ∈ (0, 1]`. -/
theorem fuzzy_cauchy_schwarz_sq {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (x y : X) :
    ‖F.fip α x y‖ ^ 2 ≤
      (F.upperBound α / F.lowerBound α) ^ 2 *
        ‖inducedFuzzyNorm F.fip α x * inducedFuzzyNorm F.fip α y‖ ^ 2 := by
  have hcs := F.fuzzy_cauchy_schwarz α x y
  have hrhs : 0 ≤ (F.upperBound α / F.lowerBound α) *
      ‖inducedFuzzyNorm F.fip α x * inducedFuzzyNorm F.fip α y‖ := by
    have hA : 0 < F.lowerBound α := F.lowerBound_pos α
    have hB : 0 < F.upperBound α := F.upperBound_pos α
    positivity
  calc ‖F.fip α x y‖ ^ 2
      ≤ ((F.upperBound α / F.lowerBound α) *
          ‖inducedFuzzyNorm F.fip α x * inducedFuzzyNorm F.fip α y‖) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hrhs]
          exact hcs)
    _ = (F.upperBound α / F.lowerBound α) ^ 2 *
          ‖inducedFuzzyNorm F.fip α x * inducedFuzzyNorm F.fip α y‖ ^ 2 := by
        ring

/-- Fuzzy Parallelogram Inequality:
`(2 A_α / B_α) (|‖x‖_α²| + |‖y‖_α²|) ≤ |‖x + y‖_α²| + |‖x - y‖_α²|` and
`|‖x + y‖_α²| + |‖x - y‖_α²| ≤ (2 B_α / A_α) (|‖x‖_α²| + |‖y‖_α²|)`. -/
theorem fuzzy_parallelogram {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (x y : X) :
    (2 * F.lowerBound α / F.upperBound α) *
        (‖(inducedFuzzyNorm F.fip α x) ^ 2‖ + ‖(inducedFuzzyNorm F.fip α y) ^ 2‖) ≤
      ‖(inducedFuzzyNorm F.fip α (x + y)) ^ 2‖ + ‖(inducedFuzzyNorm F.fip α (x - y)) ^ 2‖ ∧
    ‖(inducedFuzzyNorm F.fip α (x + y)) ^ 2‖ + ‖(inducedFuzzyNorm F.fip α (x - y)) ^ 2‖ ≤
      (2 * F.upperBound α / F.lowerBound α) *
        (‖(inducedFuzzyNorm F.fip α x) ^ 2‖ + ‖(inducedFuzzyNorm F.fip α y) ^ 2‖) := by
  have hA : 0 < F.lowerBound α := F.lowerBound_pos α
  have hB : 0 < F.upperBound α := F.upperBound_pos α
  have hx := F.induced_norm_sq_bounds α x
  have hy := F.induced_norm_sq_bounds α y
  have hadd := F.induced_norm_sq_bounds α (x + y)
  have hsub := F.induced_norm_sq_bounds α (x - y)
  have hpar := parallelogram_law_with_norm 𝕜 x y
  have hadd_lo : F.lowerBound α * ‖x + y‖ ^ 2 ≤ ‖(inducedFuzzyNorm F.fip α (x + y)) ^ 2‖ := by
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp hadd.2
  have hsub_lo : F.lowerBound α * ‖x - y‖ ^ 2 ≤ ‖(inducedFuzzyNorm F.fip α (x - y)) ^ 2‖ := by
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp hsub.2
  have hadd_hi : ‖(inducedFuzzyNorm F.fip α (x + y)) ^ 2‖ ≤ F.upperBound α * ‖x + y‖ ^ 2 := by
    rw [mul_comm]
    exact (div_le_iff₀ hB).mp hadd.1
  have hsub_hi : ‖(inducedFuzzyNorm F.fip α (x - y)) ^ 2‖ ≤ F.upperBound α * ‖x - y‖ ^ 2 := by
    rw [mul_comm]
    exact (div_le_iff₀ hB).mp hsub.1
  refine ⟨?_, ?_⟩
  · calc (2 * F.lowerBound α / F.upperBound α) *
          (‖(inducedFuzzyNorm F.fip α x) ^ 2‖ + ‖(inducedFuzzyNorm F.fip α y) ^ 2‖)
        = 2 * F.lowerBound α *
            (‖(inducedFuzzyNorm F.fip α x) ^ 2‖ / F.upperBound α +
              ‖(inducedFuzzyNorm F.fip α y) ^ 2‖ / F.upperBound α) := by ring
      _ ≤ 2 * F.lowerBound α * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left (add_le_add hx.1 hy.1) (by positivity)
      _ = F.lowerBound α * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by rw [hpar]; ring
      _ ≤ ‖(inducedFuzzyNorm F.fip α (x + y)) ^ 2‖ +
            ‖(inducedFuzzyNorm F.fip α (x - y)) ^ 2‖ := by linarith
  · calc ‖(inducedFuzzyNorm F.fip α (x + y)) ^ 2‖ +
          ‖(inducedFuzzyNorm F.fip α (x - y)) ^ 2‖
        ≤ F.upperBound α * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by linarith
      _ = 2 * F.upperBound α * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by rw [hpar]; ring
      _ ≤ 2 * F.upperBound α *
            (‖(inducedFuzzyNorm F.fip α x) ^ 2‖ / F.lowerBound α +
              ‖(inducedFuzzyNorm F.fip α y) ^ 2‖ / F.lowerBound α) := by
          apply mul_le_mul_of_nonneg_left (add_le_add hx.2 hy.2) (by positivity)
      _ = (2 * F.upperBound α / F.lowerBound α) *
            (‖(inducedFuzzyNorm F.fip α x) ^ 2‖ + ‖(inducedFuzzyNorm F.fip α y) ^ 2‖) := by ring

/-- Real Fuzzy Polarization Inequality:
`|‖x + y‖_α²| ≤ (B_α / A_α) (4 |⟪x, y⟫_α| + |‖x - y‖_α²|)` on any real inner product space `X`. -/
theorem fuzzy_polarization_real {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (F : SimpleFuzzyInnerProduct ℝ X) (α : Set.Ioc (0 : ℝ) 1) (x y : X) :
    ‖(inducedFuzzyNorm F.fip α (x + y)) ^ 2‖ ≤
      (F.upperBound α / F.lowerBound α) *
        (4 * ‖F.fip α x y‖ + ‖(inducedFuzzyNorm F.fip α (x - y)) ^ 2‖) := by
  have hA : 0 < F.lowerBound α := F.lowerBound_pos α
  have hB : 0 < F.upperBound α := F.upperBound_pos α
  have hadd_id : ‖x + y‖ ^ 2 = ⟪x, x⟫_ℝ + 2 * ⟪x, y⟫_ℝ + ⟪y, y⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    exact real_inner_add_add_self x y
  have hsub_id : ‖x - y‖ ^ 2 = ⟪x, x⟫_ℝ - 2 * ⟪x, y⟫_ℝ + ⟪y, y⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    exact real_inner_sub_sub_self x y
  have hclass : ‖x + y‖ ^ 2 ≤ 4 * ‖⟪x, y⟫_ℝ‖ + ‖x - y‖ ^ 2 := by
    have habs : ⟪x, y⟫_ℝ ≤ ‖⟪x, y⟫_ℝ‖ := Real.le_norm_self _
    linarith
  have hxy : ‖⟪x, y⟫_ℝ‖ ≤ ‖F.fip α x y‖ / F.lowerBound α :=
    (le_div_iff₀ hA).mpr (by rw [mul_comm]; exact F.lower_le α x y)
  have hsub : ‖x - y‖ ^ 2 ≤ ‖(inducedFuzzyNorm F.fip α (x - y)) ^ 2‖ / F.lowerBound α :=
    (F.induced_norm_sq_bounds α (x - y)).2
  have hadd : ‖(inducedFuzzyNorm F.fip α (x + y)) ^ 2‖ ≤ F.upperBound α * ‖x + y‖ ^ 2 := by
    rw [mul_comm]
    exact (div_le_iff₀ hB).mp (F.induced_norm_sq_bounds α (x + y)).1
  calc ‖(inducedFuzzyNorm F.fip α (x + y)) ^ 2‖
      ≤ F.upperBound α * ‖x + y‖ ^ 2 := hadd
    _ ≤ F.upperBound α * (4 * ‖⟪x, y⟫_ℝ‖ + ‖x - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hclass (le_of_lt hB)
    _ ≤ F.upperBound α *
          (4 * (‖F.fip α x y‖ / F.lowerBound α) +
            ‖(inducedFuzzyNorm F.fip α (x - y)) ^ 2‖ / F.lowerBound α) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hB)
        linarith
    _ = (F.upperBound α / F.lowerBound α) *
          (4 * ‖F.fip α x y‖ + ‖(inducedFuzzyNorm F.fip α (x - y)) ^ 2‖) := by ring

/-- Specialization of the Real Fuzzy Polarization Inequality to `ℝⁿ`
(`EuclideanSpace ℝ (Fin n)`). -/
theorem fuzzy_polarization_euclidean {n : ℕ}
    (F : SimpleFuzzyInnerProduct ℝ (EuclideanSpace ℝ (Fin n)))
    (α : Set.Ioc (0 : ℝ) 1) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖(inducedFuzzyNorm F.fip α (x + y)) ^ 2‖ ≤
      (F.upperBound α / F.lowerBound α) *
        (4 * ‖F.fip α x y‖ + ‖(inducedFuzzyNorm F.fip α (x - y)) ^ 2‖) :=
  F.fuzzy_polarization_real α x y

/-- Fuzzy Bessel Inequality: for an orthonormal sequence `(eᵢ)` in `X`,
`∑' i, |⟪x, eᵢ⟫_α|² ≤ (B_α² / A_α) |‖x‖_α²|`. -/
theorem fuzzy_bessel {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1)
    {e : ℕ → X} (he : Orthonormal 𝕜 e) (x : X) :
    Summable (fun i : ℕ ↦ ‖F.fip α x (e i)‖ ^ 2) ∧
      ∑' i : ℕ, ‖F.fip α x (e i)‖ ^ 2 ≤
        (F.upperBound α ^ 2 / F.lowerBound α) * ‖(inducedFuzzyNorm F.fip α x) ^ 2‖ := by
  have hA : 0 < F.lowerBound α := F.lowerBound_pos α
  have hB : 0 < F.upperBound α := F.upperBound_pos α
  have hsum_class : Summable (fun i : ℕ ↦ ‖⟪x, e i⟫_𝕜‖ ^ 2) := by
    have h := he.inner_products_summable (x := x)
    convert h using 1
    ext i
    rw [norm_inner_symm]
  have hterm : ∀ i : ℕ, ‖F.fip α x (e i)‖ ^ 2 ≤ F.upperBound α ^ 2 * ‖⟪x, e i⟫_𝕜‖ ^ 2 := by
    intro i
    have hi := F.upper_le α x (e i)
    calc ‖F.fip α x (e i)‖ ^ 2
        ≤ (F.upperBound α * ‖⟪x, e i⟫_𝕜‖) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
            exact hi)
      _ = F.upperBound α ^ 2 * ‖⟪x, e i⟫_𝕜‖ ^ 2 := by ring
  have hsum_fuzzy : Summable (fun i : ℕ ↦ ‖F.fip α x (e i)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm (hsum_class.mul_left _)
  refine ⟨hsum_fuzzy, ?_⟩
  have hbessel : ∑' i : ℕ, ‖⟪x, e i⟫_𝕜‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := he.tsum_inner_products_le x
    have heq : (fun i : ℕ ↦ ‖⟪x, e i⟫_𝕜‖ ^ 2) = fun i : ℕ ↦ ‖⟪e i, x⟫_𝕜‖ ^ 2 := by
      ext i
      rw [norm_inner_symm]
    rwa [heq]
  have hx := (F.induced_norm_sq_bounds α x).2
  calc ∑' i : ℕ, ‖F.fip α x (e i)‖ ^ 2
      ≤ ∑' i : ℕ, F.upperBound α ^ 2 * ‖⟪x, e i⟫_𝕜‖ ^ 2 :=
        hsum_fuzzy.tsum_le_tsum hterm (hsum_class.mul_left _)
    _ = F.upperBound α ^ 2 * ∑' i : ℕ, ‖⟪x, e i⟫_𝕜‖ ^ 2 := tsum_mul_left
    _ ≤ F.upperBound α ^ 2 * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hbessel (sq_nonneg _)
    _ ≤ F.upperBound α ^ 2 * (‖(inducedFuzzyNorm F.fip α x) ^ 2‖ / F.lowerBound α) :=
        mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    _ = (F.upperBound α ^ 2 / F.lowerBound α) * ‖(inducedFuzzyNorm F.fip α x) ^ 2‖ := by ring

/-- Proposition 5.2(1): `⟪x, x⟫_α = 0 ↔ x = 0`. -/
theorem fuzzy_inner_self_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (x : X) :
    F.fip α x x = 0 ↔ x = 0 := by
  rw [F.inner_eq_zero_iff α x x, inner_self_eq_zero]

/-- Proposition 5.2(2): `⟪0, y⟫_α = 0` for all `y ∈ X`. -/
theorem fuzzy_inner_zero_left {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (y : X) :
    F.fip α 0 y = 0 := by
  rw [F.inner_eq_zero_iff α 0 y, inner_zero_left]

private lemma two_sided_of_classical_norm_eq {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1)
    {u₁ v₁ u₂ v₂ : X} {c : ℝ} (hc : 0 ≤ c)
    (heq : ‖⟪u₁, v₁⟫_𝕜‖ = c * ‖⟪u₂, v₂⟫_𝕜‖) :
    (c * F.lowerBound α / F.upperBound α) * ‖F.fip α u₂ v₂‖ ≤ ‖F.fip α u₁ v₁‖ ∧
      ‖F.fip α u₁ v₁‖ ≤ (c * F.upperBound α / F.lowerBound α) * ‖F.fip α u₂ v₂‖ := by
  have hA : 0 < F.lowerBound α := F.lowerBound_pos α
  have hB : 0 < F.upperBound α := F.upperBound_pos α
  have hlo2 := F.lower_le α u₂ v₂
  have hhi2 := F.upper_le α u₂ v₂
  refine ⟨?_, ?_⟩
  · calc (c * F.lowerBound α / F.upperBound α) * ‖F.fip α u₂ v₂‖
        ≤ (c * F.lowerBound α / F.upperBound α) * (F.upperBound α * ‖⟪u₂, v₂⟫_𝕜‖) :=
          mul_le_mul_of_nonneg_left hhi2 (by positivity)
      _ = F.lowerBound α * (c * ‖⟪u₂, v₂⟫_𝕜‖) := by
          field_simp [ne_of_gt hB]
      _ = F.lowerBound α * ‖⟪u₁, v₁⟫_𝕜‖ := by rw [heq]
      _ ≤ ‖F.fip α u₁ v₁‖ := F.lower_le α u₁ v₁
  · calc ‖F.fip α u₁ v₁‖
        ≤ F.upperBound α * ‖⟪u₁, v₁⟫_𝕜‖ := F.upper_le α u₁ v₁
      _ = F.upperBound α * (c * ‖⟪u₂, v₂⟫_𝕜‖) := by rw [heq]
      _ = (c * F.upperBound α / F.lowerBound α) * (F.lowerBound α * ‖⟪u₂, v₂⟫_𝕜‖) := by
          field_simp [ne_of_gt hA]
      _ ≤ (c * F.upperBound α / F.lowerBound α) * ‖F.fip α u₂ v₂‖ :=
          mul_le_mul_of_nonneg_left hlo2 (by positivity)

/-- Proposition 5.2(3): `(|k| A_α / B_α) |⟪x, y⟫_α| ≤ |⟪k x, y⟫_α| ≤ (|k| B_α / A_α) |⟪x, y⟫_α|`. -/
theorem fuzzy_inner_smul_left_bounds {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (k : 𝕜) (x y : X) :
    (‖k‖ * F.lowerBound α / F.upperBound α) * ‖F.fip α x y‖ ≤ ‖F.fip α (k • x) y‖ ∧
      ‖F.fip α (k • x) y‖ ≤ (‖k‖ * F.upperBound α / F.lowerBound α) * ‖F.fip α x y‖ :=
  F.two_sided_of_classical_norm_eq α (norm_nonneg k) (by
    rw [inner_smul_left, norm_mul, RCLike.norm_conj])

/-- Proposition 5.2(4): `(|k| A_α / B_α) |⟪x, y⟫_α| ≤ |⟪x, k y⟫_α| ≤ (|k| B_α / A_α) |⟪x, y⟫_α|`. -/
theorem fuzzy_inner_smul_right_bounds {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (k : 𝕜) (x y : X) :
    (‖k‖ * F.lowerBound α / F.upperBound α) * ‖F.fip α x y‖ ≤ ‖F.fip α x (k • y)‖ ∧
      ‖F.fip α x (k • y)‖ ≤ (‖k‖ * F.upperBound α / F.lowerBound α) * ‖F.fip α x y‖ :=
  F.two_sided_of_classical_norm_eq α (norm_nonneg k) (by
    rw [inner_smul_right, norm_mul])

/-- Proposition 5.2(5): `(|k| A_α / B_α) |⟪y, x⟫_α| ≤ |⟪k x, y⟫_α| ≤ (|k| B_α / A_α) |⟪y, x⟫_α|`. -/
theorem fuzzy_inner_smul_left_swap_bounds {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (k : 𝕜) (x y : X) :
    (‖k‖ * F.lowerBound α / F.upperBound α) * ‖F.fip α y x‖ ≤ ‖F.fip α (k • x) y‖ ∧
      ‖F.fip α (k • x) y‖ ≤ (‖k‖ * F.upperBound α / F.lowerBound α) * ‖F.fip α y x‖ :=
  F.two_sided_of_classical_norm_eq α (norm_nonneg k) (by
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, norm_inner_symm])

/-- Proposition 5.2(6) (literal `|k| y` form):
`(|k| A_α / B_α) |⟪y, x⟫_α| ≤ |⟪x, |k| y⟫_α| ≤ (|k| B_α / A_α) |⟪y, x⟫_α|`. -/
theorem fuzzy_inner_norm_smul_right_swap_bounds {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (k : 𝕜) (x y : X) :
    (‖k‖ * F.lowerBound α / F.upperBound α) * ‖F.fip α y x‖ ≤
        ‖F.fip α x ((RCLike.ofReal ‖k‖ : 𝕜) • y)‖ ∧
      ‖F.fip α x ((RCLike.ofReal ‖k‖ : 𝕜) • y)‖ ≤
        (‖k‖ * F.upperBound α / F.lowerBound α) * ‖F.fip α y x‖ :=
  F.two_sided_of_classical_norm_eq α (norm_nonneg k) (by
    rw [inner_smul_right, norm_mul, RCLike.norm_ofReal, abs_norm, norm_inner_symm])

/-- Proposition 5.2(6) (`k y` variant used in Corollary 5.1(4)):
`(|k| A_α / B_α) |⟪y, x⟫_α| ≤ |⟪x, k y⟫_α| ≤ (|k| B_α / A_α) |⟪y, x⟫_α|`. -/
theorem fuzzy_inner_smul_right_swap_bounds {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (k : 𝕜) (x y : X) :
    (‖k‖ * F.lowerBound α / F.upperBound α) * ‖F.fip α y x‖ ≤ ‖F.fip α x (k • y)‖ ∧
      ‖F.fip α x (k • y)‖ ≤ (‖k‖ * F.upperBound α / F.lowerBound α) * ‖F.fip α y x‖ :=
  F.two_sided_of_classical_norm_eq α (norm_nonneg k) (by
    rw [inner_smul_right, norm_mul, norm_inner_symm])

/-- Proposition 5.2(7):
`(A_α / B_α) |⟪x, k y⟫_α| ≤ |⟪k x, y⟫_α| ≤ (B_α / A_α) |⟪x, k y⟫_α|`. -/
theorem fuzzy_inner_smul_left_vs_right {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (k : 𝕜) (x y : X) :
    (F.lowerBound α / F.upperBound α) * ‖F.fip α x (k • y)‖ ≤ ‖F.fip α (k • x) y‖ ∧
      ‖F.fip α (k • x) y‖ ≤ (F.upperBound α / F.lowerBound α) * ‖F.fip α x (k • y)‖ := by
  simpa using F.two_sided_of_classical_norm_eq α zero_le_one (by
    rw [one_mul, inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj])

/-- Proposition 5.2(8):
`(A_α / B_α) |⟪k x, y⟫_α| ≤ |⟪x, k y⟫_α| ≤ (B_α / A_α) |⟪k x, y⟫_α|`. -/
theorem fuzzy_inner_smul_right_vs_left {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (k : 𝕜) (x y : X) :
    (F.lowerBound α / F.upperBound α) * ‖F.fip α (k • x) y‖ ≤ ‖F.fip α x (k • y)‖ ∧
      ‖F.fip α x (k • y)‖ ≤ (F.upperBound α / F.lowerBound α) * ‖F.fip α (k • x) y‖ := by
  simpa using F.two_sided_of_classical_norm_eq α zero_le_one (by
    rw [one_mul, inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj])

/-- Proposition 5.2(9):
`(A_α / B_α) |⟪k y, x⟫_α| ≤ |⟪k x, y⟫_α| ≤ (B_α / A_α) |⟪k y, x⟫_α|`. -/
theorem fuzzy_inner_smul_left_vs_smul_swap_left {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (k : 𝕜) (x y : X) :
    (F.lowerBound α / F.upperBound α) * ‖F.fip α (k • y) x‖ ≤ ‖F.fip α (k • x) y‖ ∧
      ‖F.fip α (k • x) y‖ ≤ (F.upperBound α / F.lowerBound α) * ‖F.fip α (k • y) x‖ := by
  simpa using F.two_sided_of_classical_norm_eq α zero_le_one (by
    rw [one_mul, inner_smul_left, inner_smul_left, norm_mul, norm_mul, RCLike.norm_conj,
      norm_inner_symm])

/-- Proposition 5.2(10):
`(A_α / B_α) |⟪k y, x⟫_α| ≤ |⟪x, k y⟫_α| ≤ (B_α / A_α) |⟪k y, x⟫_α|`. -/
theorem fuzzy_inner_smul_right_vs_smul_swap_left {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (k : 𝕜) (x y : X) :
    (F.lowerBound α / F.upperBound α) * ‖F.fip α (k • y) x‖ ≤ ‖F.fip α x (k • y)‖ ∧
      ‖F.fip α x (k • y)‖ ≤ (F.upperBound α / F.lowerBound α) * ‖F.fip α (k • y) x‖ := by
  simpa using F.two_sided_of_classical_norm_eq α zero_le_one (by
    rw [one_mul, inner_smul_right, inner_smul_left, norm_mul, norm_mul, RCLike.norm_conj,
      norm_inner_symm])

/-- Proposition 5.2(11):
`|⟪k x + z, y⟫_α| ≤ (B_α / A_α) (|k| |⟪x, y⟫_α| + |⟪z, y⟫_α|)`. -/
theorem fuzzy_inner_smul_add_left_le {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (k : 𝕜) (x y z : X) :
    ‖F.fip α (k • x + z) y‖ ≤
      (F.upperBound α / F.lowerBound α) * (‖k‖ * ‖F.fip α x y‖ + ‖F.fip α z y‖) := by
  have hA : 0 < F.lowerBound α := F.lowerBound_pos α
  have hB : 0 < F.upperBound α := F.upperBound_pos α
  have hlin : ‖⟪k • x + z, y⟫_𝕜‖ ≤ ‖k‖ * ‖⟪x, y⟫_𝕜‖ + ‖⟪z, y⟫_𝕜‖ := by
    rw [inner_add_left, inner_smul_left]
    calc ‖starRingEnd 𝕜 k * ⟪x, y⟫_𝕜 + ⟪z, y⟫_𝕜‖
        ≤ ‖starRingEnd 𝕜 k * ⟪x, y⟫_𝕜‖ + ‖⟪z, y⟫_𝕜‖ := norm_add_le _ _
      _ = ‖k‖ * ‖⟪x, y⟫_𝕜‖ + ‖⟪z, y⟫_𝕜‖ := by rw [norm_mul, RCLike.norm_conj]
  calc ‖F.fip α (k • x + z) y‖
      ≤ F.upperBound α * ‖⟪k • x + z, y⟫_𝕜‖ := F.upper_le α (k • x + z) y
    _ ≤ F.upperBound α * (‖k‖ * ‖⟪x, y⟫_𝕜‖ + ‖⟪z, y⟫_𝕜‖) :=
        mul_le_mul_of_nonneg_left hlin (le_of_lt hB)
    _ = (F.upperBound α / F.lowerBound α) *
          (‖k‖ * (F.lowerBound α * ‖⟪x, y⟫_𝕜‖) + F.lowerBound α * ‖⟪z, y⟫_𝕜‖) := by
        field_simp [ne_of_gt hA]
    _ ≤ (F.upperBound α / F.lowerBound α) * (‖k‖ * ‖F.fip α x y‖ + ‖F.fip α z y‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add
          (mul_le_mul_of_nonneg_left (F.lower_le α x y) (norm_nonneg k))
          (F.lower_le α z y)

/-- Proposition 5.2(12):
`|⟪x, k y + z⟫_α| ≤ (B_α / A_α) (|k| |⟪x, y⟫_α| + |⟪x, z⟫_α|)`. -/
theorem fuzzy_inner_smul_add_right_le {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (k : 𝕜) (x y z : X) :
    ‖F.fip α x (k • y + z)‖ ≤
      (F.upperBound α / F.lowerBound α) * (‖k‖ * ‖F.fip α x y‖ + ‖F.fip α x z‖) := by
  have hA : 0 < F.lowerBound α := F.lowerBound_pos α
  have hB : 0 < F.upperBound α := F.upperBound_pos α
  have hlin : ‖⟪x, k • y + z⟫_𝕜‖ ≤ ‖k‖ * ‖⟪x, y⟫_𝕜‖ + ‖⟪x, z⟫_𝕜‖ := by
    rw [inner_add_right, inner_smul_right]
    calc ‖k * ⟪x, y⟫_𝕜 + ⟪x, z⟫_𝕜‖
        ≤ ‖k * ⟪x, y⟫_𝕜‖ + ‖⟪x, z⟫_𝕜‖ := norm_add_le _ _
      _ = ‖k‖ * ‖⟪x, y⟫_𝕜‖ + ‖⟪x, z⟫_𝕜‖ := by rw [norm_mul]
  calc ‖F.fip α x (k • y + z)‖
      ≤ F.upperBound α * ‖⟪x, k • y + z⟫_𝕜‖ := F.upper_le α x (k • y + z)
    _ ≤ F.upperBound α * (‖k‖ * ‖⟪x, y⟫_𝕜‖ + ‖⟪x, z⟫_𝕜‖) :=
        mul_le_mul_of_nonneg_left hlin (le_of_lt hB)
    _ = (F.upperBound α / F.lowerBound α) *
          (‖k‖ * (F.lowerBound α * ‖⟪x, y⟫_𝕜‖) + F.lowerBound α * ‖⟪x, z⟫_𝕜‖) := by
        field_simp [ne_of_gt hA]
    _ ≤ (F.upperBound α / F.lowerBound α) * (‖k‖ * ‖F.fip α x y‖ + ‖F.fip α x z‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add
          (mul_le_mul_of_nonneg_left (F.lower_le α x y) (norm_nonneg k))
          (F.lower_le α x z)

/-- Corollary 5.1: when `sup_{α ∈ (0, 1]} (B_α / A_α) < ∞`, there exists `M ≥ 1` such that all ten
uniform quasi-linearity and quasi-symmetry inequalities `(1)`--`(10)` hold for every `α ∈ (0, 1]`
and all `x, y, z ∈ X`, `k ∈ 𝕜`. -/
theorem exists_uniform_fuzzy_inner_bound {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X)
    (hbdd : BddAbove (Set.range (fun α : Set.Ioc (0 : ℝ) 1 ↦ F.upperBound α / F.lowerBound α))) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (α : Set.Ioc (0 : ℝ) 1) (k : 𝕜) (x y z : X),
        ((‖k‖ / M) * ‖F.fip α x y‖ ≤ ‖F.fip α (k • x) y‖ ∧
          ‖F.fip α (k • x) y‖ ≤ ‖k‖ * M * ‖F.fip α x y‖) ∧
        ((‖k‖ / M) * ‖F.fip α x y‖ ≤ ‖F.fip α x (k • y)‖ ∧
          ‖F.fip α x (k • y)‖ ≤ ‖k‖ * M * ‖F.fip α x y‖) ∧
        ((‖k‖ / M) * ‖F.fip α y x‖ ≤ ‖F.fip α (k • x) y‖ ∧
          ‖F.fip α (k • x) y‖ ≤ ‖k‖ * M * ‖F.fip α y x‖) ∧
        ((‖k‖ / M) * ‖F.fip α y x‖ ≤ ‖F.fip α x (k • y)‖ ∧
          ‖F.fip α x (k • y)‖ ≤ ‖k‖ * M * ‖F.fip α y x‖) ∧
        ((1 / M) * ‖F.fip α x (k • y)‖ ≤ ‖F.fip α (k • x) y‖ ∧
          ‖F.fip α (k • x) y‖ ≤ M * ‖F.fip α x (k • y)‖) ∧
        ((1 / M) * ‖F.fip α (k • x) y‖ ≤ ‖F.fip α x (k • y)‖ ∧
          ‖F.fip α x (k • y)‖ ≤ M * ‖F.fip α (k • x) y‖) ∧
        ((1 / M) * ‖F.fip α (k • y) x‖ ≤ ‖F.fip α (k • x) y‖ ∧
          ‖F.fip α (k • x) y‖ ≤ M * ‖F.fip α (k • y) x‖) ∧
        ((1 / M) * ‖F.fip α (k • y) x‖ ≤ ‖F.fip α x (k • y)‖ ∧
          ‖F.fip α x (k • y)‖ ≤ M * ‖F.fip α (k • y) x‖) ∧
        (‖F.fip α (k • x + z) y‖ ≤ M * (‖k‖ * ‖F.fip α x y‖ + ‖F.fip α z y‖)) ∧
        (‖F.fip α x (k • y + z)‖ ≤ M * (‖k‖ * ‖F.fip α x y‖ + ‖F.fip α x z‖)) := by
  let M : ℝ := ⨆ α : Set.Ioc (0 : ℝ) 1, F.upperBound α / F.lowerBound α
  have hα₁ : Set.Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
  have hle_M : ∀ α : Set.Ioc (0 : ℝ) 1, F.upperBound α / F.lowerBound α ≤ M :=
    fun α ↦ le_ciSup hbdd α
  have hM1 : 1 ≤ M := by
    have h1 : 1 ≤ F.upperBound hα₁ / F.lowerBound hα₁ :=
      (one_le_div (F.lowerBound_pos hα₁)).mpr (F.lower_le_upper hα₁)
    exact le_trans h1 (hle_M hα₁)
  refine ⟨M, hM1, fun α k x y z ↦ ?_⟩
  have hA : 0 < F.lowerBound α := F.lowerBound_pos α
  have hB : 0 < F.upperBound α := F.upperBound_pos α
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hratio : F.upperBound α / F.lowerBound α ≤ M := hle_M α
  have hinv : 1 / M ≤ F.lowerBound α / F.upperBound α := by
    rw [div_le_div_iff₀ hMpos hB]
    have hmul : F.upperBound α ≤ M * F.lowerBound α := (div_le_iff₀ hA).mp hratio
    linarith
  have hkinv : ‖k‖ / M ≤ ‖k‖ * F.lowerBound α / F.upperBound α := by
    calc ‖k‖ / M = ‖k‖ * (1 / M) := by ring
      _ ≤ ‖k‖ * (F.lowerBound α / F.upperBound α) :=
          mul_le_mul_of_nonneg_left hinv (norm_nonneg k)
      _ = ‖k‖ * F.lowerBound α / F.upperBound α := by ring
  have hkratio : ‖k‖ * F.upperBound α / F.lowerBound α ≤ ‖k‖ * M := by
    calc ‖k‖ * F.upperBound α / F.lowerBound α
        = ‖k‖ * (F.upperBound α / F.lowerBound α) := by ring
      _ ≤ ‖k‖ * M := mul_le_mul_of_nonneg_left hratio (norm_nonneg k)
  have p3 := F.fuzzy_inner_smul_left_bounds α k x y
  have p4 := F.fuzzy_inner_smul_right_bounds α k x y
  have p5 := F.fuzzy_inner_smul_left_swap_bounds α k x y
  have p6 := F.fuzzy_inner_smul_right_swap_bounds α k x y
  have p7 := F.fuzzy_inner_smul_left_vs_right α k x y
  have p8 := F.fuzzy_inner_smul_right_vs_left α k x y
  have p9 := F.fuzzy_inner_smul_left_vs_smul_swap_left α k x y
  have p10 := F.fuzzy_inner_smul_right_vs_smul_swap_left α k x y
  have p11 := F.fuzzy_inner_smul_add_left_le α k x y z
  have p12 := F.fuzzy_inner_smul_add_right_le α k x y z
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right hkinv (norm_nonneg _)) p3.1
  · exact le_trans p3.2 (mul_le_mul_of_nonneg_right hkratio (norm_nonneg _))
  · exact le_trans (mul_le_mul_of_nonneg_right hkinv (norm_nonneg _)) p4.1
  · exact le_trans p4.2 (mul_le_mul_of_nonneg_right hkratio (norm_nonneg _))
  · exact le_trans (mul_le_mul_of_nonneg_right hkinv (norm_nonneg _)) p5.1
  · exact le_trans p5.2 (mul_le_mul_of_nonneg_right hkratio (norm_nonneg _))
  · exact le_trans (mul_le_mul_of_nonneg_right hkinv (norm_nonneg _)) p6.1
  · exact le_trans p6.2 (mul_le_mul_of_nonneg_right hkratio (norm_nonneg _))
  · exact le_trans (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)) p7.1
  · exact le_trans p7.2 (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))
  · exact le_trans (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)) p8.1
  · exact le_trans p8.2 (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))
  · exact le_trans (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)) p9.1
  · exact le_trans p9.2 (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))
  · exact le_trans (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)) p10.1
  · exact le_trans p10.2 (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))
  · exact le_trans p11 (mul_le_mul_of_nonneg_right hratio (by positivity))
  · exact le_trans p12 (mul_le_mul_of_nonneg_right hratio (by positivity))

end SimpleFuzzyInnerProduct

/-- Counterexample in `ℓ²(ℕ, ℂ)` showing that Proposition 5.1(iv) (Fuzzy Bessel Inequality) fails
if `(eᵢ)` is assumed only nonzero and pairwise orthogonal (`eᵢ ≠ 0` and `⟪eᵢ, eⱼ⟫ = 0` for
`i ≠ j`) rather than orthonormal: taking `e₀ = 2 • b₀` and `e_{n+1} = b_{n+1}` for the canonical
Hilbert basis `b` of `ℓ²(ℕ, ℂ)`, `x = b₀`, and `A_α = B_α = 1`, we have
`∑' i, |⟪x, eᵢ⟫_α|² = 4 > 1 = (B_α² / A_α) |‖x‖_α²|`. -/
theorem fuzzy_bessel_not_orthogonal_counterexample :
    let b : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ) := default
    let e : ℕ → ℓ²(ℕ, ℂ)
      | 0 => (2 : ℂ) • b 0
      | n + 1 => b (n + 1)
    let x : ℓ²(ℕ, ℂ) := b 0
    let F : SimpleFuzzyInnerProduct ℂ ℓ²(ℕ, ℂ) := {
      fip := fun _ u v ↦ ⟪u, v⟫_ℂ
      lowerBound := fun _ ↦ 1
      upperBound := fun _ ↦ 1
      lowerBound_pos := fun _ ↦ zero_lt_one
      lower_le_upper := fun _ ↦ le_rfl
      lower_le := fun _ u v ↦ by simp
      upper_le := fun _ u v ↦ by simp
    }
    let α : Set.Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
    (∀ i : ℕ, e i ≠ 0) ∧ (∀ i j : ℕ, i ≠ j → ⟪e i, e j⟫_ℂ = 0) ∧
      (F.upperBound α ^ 2 / F.lowerBound α) * ‖(inducedFuzzyNorm F.fip α x) ^ 2‖ <
        ∑' i : ℕ, ‖F.fip α x (e i)‖ ^ 2 := by
  intro b e x F α
  have hb_norm : ∀ i : ℕ, ‖b i‖ = 1 := b.orthonormal.1
  have hb_ne : ∀ i : ℕ, b i ≠ 0 := by
    intro i hi
    have h1 := hb_norm i
    rw [hi, norm_zero] at h1
    norm_num at h1
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i with
    | zero =>
      dsimp only [e]
      intro h0
      have hnorm : ‖(2 : ℂ) • b 0‖ = 0 := by rw [h0, norm_zero]
      rw [norm_smul, Complex.norm_ofNat, hb_norm 0] at hnorm
      norm_num at hnorm
    | succ n =>
      dsimp only [e]
      exact hb_ne (n + 1)
  · intro i j hij
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ n =>
        dsimp only [e]
        rw [inner_smul_left, b.orthonormal.2 (Nat.zero_ne_add_one n), mul_zero]
    | succ m =>
      cases j with
      | zero =>
        dsimp only [e]
        rw [inner_smul_right, b.orthonormal.2 (Nat.succ_ne_zero m), mul_zero]
      | succ n =>
        dsimp only [e]
        exact b.orthonormal.2 hij
  · have hrhs : ∑' i : ℕ, ‖F.fip α x (e i)‖ ^ 2 = 4 := by
      have h0 : (fun i : ℕ ↦ ‖F.fip α x (e i)‖ ^ 2) =
          fun i : ℕ ↦ if i = 0 then (4 : ℝ) else 0 := by
        ext i
        cases i with
        | zero =>
          dsimp only [F, e, x]
          simp only [↓reduceIte, inner_smul_right, norm_mul, Complex.norm_ofNat,
            norm_inner_self_sq, hb_norm 0]
          norm_num
        | succ n =>
          dsimp only [F, e, x]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
            b.orthonormal.2 (Nat.zero_ne_add_one n), norm_zero]
          norm_num
      rw [h0, tsum_ite_eq 0 (fun _ ↦ (4 : ℝ))]
    have hlhs :
        (F.upperBound α ^ 2 / F.lowerBound α) * ‖(inducedFuzzyNorm F.fip α x) ^ 2‖ = 1 := by
      rw [inducedFuzzyNorm_sq]
      dsimp only [F, x]
      rw [norm_inner_self_sq, hb_norm 0]
      norm_num
    linarith

/-- Counterexample showing that the Section 1 Fuzzy Bessel preview (`ASLY.tex`, lines 171--175),
which writes `(B_α / A_α)² |‖x‖_α|²` instead of Proposition 5.1(iv)'s `(B_α² / A_α) |‖x‖_α²|`,
fails whenever `A_α > 1`: taking `F.fip α u v = 2 ⟪u, v⟫_ℂ` (`A_α = B_α = 2`), the canonical
Hilbert basis `b` of `ℓ²(ℕ, ℂ)` (`Orthonormal ℂ b`), `x = b 0`, and `α = 1`, we have
`(B_α / A_α)² |‖x‖_α|² = 2 < 4 = ∑' i, |⟪x, bᵢ⟫_α|²`. -/
theorem section_1_fuzzy_bessel_exponent_counterexample :
    let b : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ) := default
    let x : ℓ²(ℕ, ℂ) := b 0
    let F : SimpleFuzzyInnerProduct ℂ ℓ²(ℕ, ℂ) := {
      fip := fun _ u v ↦ (2 : ℂ) * ⟪u, v⟫_ℂ
      lowerBound := fun _ ↦ 2
      upperBound := fun _ ↦ 2
      lowerBound_pos := fun _ ↦ by norm_num
      lower_le_upper := fun _ ↦ le_rfl
      lower_le := fun _ u v ↦ by rw [norm_mul, Complex.norm_ofNat]
      upper_le := fun _ u v ↦ by rw [norm_mul, Complex.norm_ofNat]
    }
    let α : Set.Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
    Orthonormal ℂ b ∧
      (F.upperBound α / F.lowerBound α) ^ 2 * ‖inducedFuzzyNorm F.fip α x‖ ^ 2 <
        ∑' i : ℕ, ‖F.fip α x (b i)‖ ^ 2 := by
  intro b x F α
  have hb_norm : ‖b 0‖ = 1 := b.orthonormal.1 0
  refine ⟨b.orthonormal, ?_⟩
  have hlhs : (F.upperBound α / F.lowerBound α) ^ 2 * ‖inducedFuzzyNorm F.fip α x‖ ^ 2 = 2 := by
    rw [← norm_pow, inducedFuzzyNorm_sq]
    dsimp only [F, x]
    rw [norm_mul, Complex.norm_ofNat, norm_inner_self_sq, hb_norm]
    norm_num
  have hrhs : ∑' i : ℕ, ‖F.fip α x (b i)‖ ^ 2 = 4 := by
    have h0 : (fun i : ℕ ↦ ‖F.fip α x (b i)‖ ^ 2) =
        fun i : ℕ ↦ if i = 0 then (4 : ℝ) else 0 := by
      ext i
      cases i with
      | zero =>
        dsimp only [F, x]
        simp only [↓reduceIte, norm_mul, Complex.norm_ofNat, norm_inner_self_sq, hb_norm]
        norm_num
      | succ n =>
        dsimp only [F, x]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), norm_mul,
          Complex.norm_ofNat, b.orthonormal.2 (Nat.zero_ne_add_one n), norm_zero]
        norm_num
    rw [h0, tsum_ite_eq 0 (fun _ ↦ (4 : ℝ))]
  linarith

end Papers.arxiv_2512_22253

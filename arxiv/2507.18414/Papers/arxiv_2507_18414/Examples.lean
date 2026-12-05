module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohd Vaseem, "Real non-attractive fixed
   point conjecture for complex harmonic functions", arXiv:2507.18414 (v1),
   https://arxiv.org/abs/2507.18414. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RationalParameterTeichmuller.ResidueIndex
public import Papers.arxiv_2507_18414.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Explicit Polynomial and Rational Harmonic Examples and Section 1 Counterexamples

This module formalizes Examples 2, 3, and 5 from Section 1 of Mohd. Vaseem,
*Real non-attractive fixed point conjecture for complex harmonic functions* (`arXiv:2507.18414v1`),
together with the compiling Section 1 statement-discrepancy counterexamples documented in
`README.md#formalization-notes`, under standard Lean axioms.

## Main declarations

- **Example 2 ($f(z) = z^2 + \overline{z^2}$)**:
  `Papers.arxiv_2507_18414.isPolyHarmonicPair_X_sq`,
  `Papers.arxiv_2507_18414.isInducedHFixedPair_X_sq_one_one`,
  `Papers.arxiv_2507_18414.isInducedHFixedPt_X_sq_two`,
  `Papers.arxiv_2507_18414.isFiniteHFixedPt_X_sq_two`,
  `Papers.arxiv_2507_18414.hMultiplierLeft_X_sq_one`,
  `Papers.arxiv_2507_18414.hMultiplierRight_X_sq_one`,
  `Papers.arxiv_2507_18414.isRepellingFixedPt_X_sq_one`.
- **Example 3 (`\label{cubic}`, $f(z) = z^3 + \overline{z^3}$)**:
  `Papers.arxiv_2507_18414.isPolyHarmonicPair_X_cube`,
  `Papers.arxiv_2507_18414.setOf_isFixedPt_X_cube_eval`,
  `Papers.arxiv_2507_18414.setOf_isInducedHFixedPt_X_cube_eval`,
  `Papers.arxiv_2507_18414.cubicHarmonic_pair_one_one`,
  `Papers.arxiv_2507_18414.cubicHarmonic_pair_neg_one_neg_one`,
  `Papers.arxiv_2507_18414.cubicHarmonic_pair_one_neg_one`,
  `Papers.arxiv_2507_18414.cubicHarmonic_pair_zero_zero`,
  `Papers.arxiv_2507_18414.cubicHarmonic_pair_zero_one`,
  `Papers.arxiv_2507_18414.cubicHarmonic_pair_zero_neg_one`.
- **Example 5 ($f(z) = \frac{cz}{z^2 + z + 1} + \overline{\frac{cz}{z^2 + z + 1}}$)**:
  `Papers.arxiv_2507_18414.isRationalMapPair_vaseemCubicDen`,
  `Papers.arxiv_2507_18414.vaseemCubicDenRat`,
  `Papers.arxiv_2507_18414.vaseemRatFun`,
  `Papers.arxiv_2507_18414.ratHarmonicEval_vaseemRatFun`,
  `Papers.arxiv_2507_18414.hasDerivAt_vaseemRatFun`,
  `Papers.arxiv_2507_18414.projMultiplier_vaseemCubicDenRat_zero`,
  `Papers.arxiv_2507_18414.one_le_re_hMultiplier_vaseemRatFun_zero_iff`.
- **Section 1 statement counterexamples (`README.md#formalization-notes` support)**:
  `Papers.arxiv_2507_18414.not_exists_isInducedHFixedPair_same_point_hMultiplierRight`,
  `Papers.arxiv_2507_18414.isRationalMapPair_allAffineSuperattracting`,
  `Papers.arxiv_2507_18414.allAffineSuperattractingRat`,
  `Papers.arxiv_2507_18414.allAffineSuperattractingRat_counterexample`,
  `Papers.arxiv_2507_18414.mobiusConjugate_residueFixedPtIndex_same_point_counterexample`,
  `Papers.arxiv_2507_18414.not_isInducedHFixedPt_self_of_map_zero_counterexample`.

## Source correspondence

Corresponds to `RNFP.tex` (`arXiv:2507.18414v1`, Section 1):

- Section 1, Lemma 4 Möbius conjugacy evaluation-point check (`RNFP.tex`, line 139):
  `mobiusConjugate_residueFixedPtIndex_same_point_counterexample`.
- Section 1, induced $\mathfrak{h}$-fixed point conjugation check (`RNFP.tex`, line 176):
  `not_isInducedHFixedPt_self_of_map_zero_counterexample`.
- Section 1, Example 2 on $f(z) = z^2 + \overline{z^2}$ (`RNFP.tex`, lines 194–210):
  `isPolyHarmonicPair_X_sq`, `isInducedHFixedPair_X_sq_one_one`, `isInducedHFixedPt_X_sq_two`,
  `isFiniteHFixedPt_X_sq_two`, `hMultiplierLeft_X_sq_one`, `hMultiplierRight_X_sq_one`,
  `isRepellingFixedPt_X_sq_one`.
- Section 1, Theorems 3 & 4 counterexamples (`\label{T1}` & `\label{T2}`, `RNFP.tex`, lines 225,
  261, 265, 291): `not_exists_isInducedHFixedPair_same_point_hMultiplierRight`,
  `allAffineSuperattractingRat`, `allAffineSuperattractingRat_counterexample`.
- Section 1, Example 3 on $f(z) = z^3 + \overline{z^3}$ (`RNFP.tex`,
  lines 300–321): `isPolyHarmonicPair_X_cube`, `setOf_isFixedPt_X_cube_eval`,
  `setOf_isInducedHFixedPt_X_cube_eval`, `cubicHarmonic_pair_one_one`,
  `cubicHarmonic_pair_neg_one_neg_one`, `cubicHarmonic_pair_one_neg_one`,
  `cubicHarmonic_pair_zero_zero`, `cubicHarmonic_pair_zero_one`,
  `cubicHarmonic_pair_zero_neg_one`.
- Section 1, Example 5 on $f(z) = \frac{cz}{z^2 + z + 1} + \overline{\frac{cz}{z^2 + z + 1}}$
  (`RNFP.tex`, lines 335–340): `isRationalMapPair_vaseemCubicDen`, `vaseemCubicDenRat`,
  `vaseemRatFun`, `isInducedHFixedPair_vaseemRatFun_zero`, `isInducedHFixedPt_vaseemRatFun_zero`,
  `isFiniteHFixedPt_vaseemRatFun_zero`, `hasDerivAt_vaseemRatFun`,
  `hMultiplierLeft_vaseemRatFun_zero`, `hMultiplierRight_vaseemRatFun_zero`,
  `finite_zero_mem_fixedPoints_vaseemCubicDenRat`, `infty_notMem_fixedPoints_vaseemCubicDenRat`,
  `projMultiplier_vaseemCubicDenRat_zero`, `one_le_re_hMultiplier_vaseemRatFun_zero_iff`.

## Formalization Notes

See `README.md#formalization-notes` (Items 1–3) for the detailed mathematical analysis of the
Section 1 statement discrepancies witnessed in Section 4 below.
-/

public section

namespace Papers.arxiv_2507_18414

open Complex Dynamics Dynamics.RatMap Polynomial
open scoped ComplexConjugate MatrixGroups Pointwise Polynomial

/-! ### 1. Example 2: Quadratic Harmonic Mapping $f(z) = z^2 + \overline{z^2}$ -/

section QuadraticExample

/-- The quadratic monomial pair `(X ^ 2, X ^ 2)` is a polynomial harmonic pair. -/
theorem isPolyHarmonicPair_X_sq : IsPolyHarmonicPair (X ^ 2) (X ^ 2) := by
  rw [isPolyHarmonicPair_iff, natDegree_X_pow]; exact ⟨le_rfl, le_rfl⟩

/-- For $f(z) = z^2 + \overline{z^2}$, `(1, 1)` is an induced $\mathfrak{h}$-fixed pair. -/
theorem isInducedHFixedPair_X_sq_one_one :
    IsInducedHFixedPair (X ^ 2 : ℂ[X]).eval (X ^ 2 : ℂ[X]).eval 1 1 := by
  rw [isInducedHFixedPair_iff]; simp [Function.IsFixedPt]

/-- For $f(z) = z^2 + \overline{z^2}$, $\zeta = 2 = 1 + \overline{1}$ is an induced
$\mathfrak{h}$-fixed point. -/
theorem isInducedHFixedPt_X_sq_two :
    IsInducedHFixedPt (X ^ 2 : ℂ[X]).eval (X ^ 2 : ℂ[X]).eval 2 :=
  isInducedHFixedPt_iff.mpr ⟨1, 1, by norm_num, isInducedHFixedPair_X_sq_one_one⟩

/-- For $f(z) = z^2 + \overline{z^2}$, $\zeta = 2$ is a finite $\mathfrak{h}$-fixed point. -/
theorem isFiniteHFixedPt_X_sq_two :
    IsFiniteHFixedPt (X ^ 2 : ℂ[X]).eval (X ^ 2 : ℂ[X]).eval 2 :=
  isInducedHFixedPt_X_sq_two.isFiniteHFixedPt

/-- Analytic multiplier of $z \mapsto z^2$ at $\mu = 1$ equals $2$. -/
theorem hMultiplierLeft_X_sq_one : hMultiplierLeft (X ^ 2 : ℂ[X]).eval 1 = 2 := by
  rw [hMultiplierLeft_poly_eval, derivative_X_pow]; norm_num

/-- Co-analytic multiplier of $z \mapsto z^2$ at $\omega = 1$ equals $2$. -/
theorem hMultiplierRight_X_sq_one : hMultiplierRight (X ^ 2 : ℂ[X]).eval 1 = 2 := by
  rw [hMultiplierRight_poly_eval, derivative_X_pow]; norm_num

/-- The fixed point $1$ of $z \mapsto z^2$ is repelling ($\|h'(1)\| = 2 > 1$). -/
theorem isRepellingFixedPt_X_sq_one : IsRepellingFixedPt (X ^ 2 : ℂ[X]).eval 1 := by
  rw [isRepellingFixedPt_iff]
  refine ⟨by simp [Function.IsFixedPt], (X ^ 2 : ℂ[X]).differentiableAt, ?_⟩
  rw [(X ^ 2 : ℂ[X]).deriv]
  simp only [derivative_X_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, eval_mul, eval_X,
    mul_one]
  norm_num

end QuadraticExample

/-! ### 2. Example 3: Cubic Harmonic Mapping $f(z) = z^3 + \overline{z^3}$ -/

section CubicExample

/-- The cubic monomial pair `(X ^ 3, X ^ 3)` is a polynomial harmonic pair. -/
theorem isPolyHarmonicPair_X_cube : IsPolyHarmonicPair (X ^ 3) (X ^ 3) := by
  rw [isPolyHarmonicPair_iff, natDegree_X_pow]; norm_num

/-- Exact fixed-point set of $z \mapsto z^3$ over $\mathbb{C}$:
$\{z \in \mathbb{C} \mid z^3 = z\} = \{0, 1, -1\}$. -/
theorem setOf_isFixedPt_X_cube_eval :
    {z : ℂ | Function.IsFixedPt (X ^ 3 : ℂ[X]).eval z} = {0, 1, -1} := by
  ext z
  simp only [Set.mem_ofPred_eq, Function.IsFixedPt, eval_pow, eval_X,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    have hfac : z * (z - 1) * (z + 1) = 0 := by linear_combination hz
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with rfl | h1'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (sub_eq_zero.mp h1'))
    · exact Or.inr (Or.inr (add_eq_zero_iff_eq_neg.mp h2))
  · rintro (rfl | rfl | rfl) <;> norm_num

private lemma mem_cubic_fixed_iff {z : ℂ} :
    Function.IsFixedPt (X ^ 3 : ℂ[X]).eval z ↔ z = 0 ∨ z = 1 ∨ z = -1 := by
  change z ∈ {w : ℂ | Function.IsFixedPt (X ^ 3 : ℂ[X]).eval w} ↔ _
  rw [setOf_isFixedPt_X_cube_eval]; simp

private lemma hMultiplierLeft_X_cube (z : ℂ) :
    hMultiplierLeft (X ^ 3 : ℂ[X]).eval z = 3 * z ^ 2 := by
  rw [hMultiplierLeft_poly_eval, derivative_X_pow]; simp

private lemma hMultiplierRight_X_cube (z : ℂ) :
    hMultiplierRight (X ^ 3 : ℂ[X]).eval z = 3 * z ^ 2 := by
  rw [hMultiplierRight_poly_eval, derivative_X_pow]; simp

/-- Exact induced $\mathfrak{h}$-fixed point set of the cubic harmonic mapping
$f(z) = z^3 + \overline{z^3}$: $\{-2, -1, 0, 1, 2\}$. -/
theorem setOf_isInducedHFixedPt_X_cube_eval :
    {ζ : ℂ | IsInducedHFixedPt (X ^ 3 : ℂ[X]).eval (X ^ 3 : ℂ[X]).eval ζ} =
      {-2, -1, 0, 1, 2} := by
  ext ζ
  simp only [Set.mem_ofPred_eq, isInducedHFixedPt_iff, isInducedHFixedPair_iff,
    mem_cubic_fixed_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨μ, ω, rfl, rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨-1, -1, by norm_num, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
    · exact ⟨0, -1, by norm_num, Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · exact ⟨0, 0, by norm_num, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨0, 1, by norm_num, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨1, 1, by norm_num, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩

/-- Cubic harmonic pair `(μ, ω) = (1, 1)` giving $\zeta = 2$ with multipliers `(3, 3)` and
$\mathrm{Re}(\lambda) = \mathrm{Re}(\theta) = 3 \ge 1$. -/
theorem cubicHarmonic_pair_one_one :
    IsInducedHFixedPair (X ^ 3 : ℂ[X]).eval (X ^ 3 : ℂ[X]).eval 1 1 ∧
      (1 : ℂ) + conj (1 : ℂ) = 2 ∧
      IsInducedHFixedPt (X ^ 3 : ℂ[X]).eval (X ^ 3 : ℂ[X]).eval 2 ∧
      hMultiplierLeft (X ^ 3 : ℂ[X]).eval 1 = 3 ∧
      hMultiplierRight (X ^ 3 : ℂ[X]).eval 1 = 3 ∧
      1 ≤ (hMultiplierLeft (X ^ 3 : ℂ[X]).eval 1).re ∧
      1 ≤ (hMultiplierRight (X ^ 3 : ℂ[X]).eval 1).re := by
  have hp : IsInducedHFixedPair (X ^ 3 : ℂ[X]).eval (X ^ 3 : ℂ[X]).eval 1 1 := by
    rw [isInducedHFixedPair_iff]; simp [Function.IsFixedPt]
  rw [hMultiplierLeft_X_cube, hMultiplierRight_X_cube]
  refine ⟨hp, by norm_num, isInducedHFixedPt_iff.mpr ⟨1, 1, by norm_num, hp⟩, ?_⟩; norm_num

/-- Cubic harmonic pair `(μ, ω) = (-1, -1)` giving $\zeta = -2$ with multipliers `(3, 3)` and
$\mathrm{Re}(\lambda) = \mathrm{Re}(\theta) = 3 \ge 1$. -/
theorem cubicHarmonic_pair_neg_one_neg_one :
    IsInducedHFixedPair (X ^ 3 : ℂ[X]).eval (X ^ 3 : ℂ[X]).eval (-1) (-1) ∧
      (-1 : ℂ) + conj (-1 : ℂ) = -2 ∧
      IsInducedHFixedPt (X ^ 3 : ℂ[X]).eval (X ^ 3 : ℂ[X]).eval (-2) ∧
      hMultiplierLeft (X ^ 3 : ℂ[X]).eval (-1) = 3 ∧
      hMultiplierRight (X ^ 3 : ℂ[X]).eval (-1) = 3 ∧
      1 ≤ (hMultiplierLeft (X ^ 3 : ℂ[X]).eval (-1)).re ∧
      1 ≤ (hMultiplierRight (X ^ 3 : ℂ[X]).eval (-1)).re := by
  have hp : IsInducedHFixedPair (X ^ 3 : ℂ[X]).eval (X ^ 3 : ℂ[X]).eval (-1) (-1) := by
    rw [isInducedHFixedPair_iff, mem_cubic_fixed_iff]; simp
  rw [hMultiplierLeft_X_cube, hMultiplierRight_X_cube]
  refine ⟨hp, by norm_num, isInducedHFixedPt_iff.mpr ⟨-1, -1, by norm_num, hp⟩, ?_⟩; norm_num

/-- Cubic harmonic pair `(μ, ω) = (1, -1)` giving $\zeta = 0$ with multipliers `(3, 3)`. -/
theorem cubicHarmonic_pair_one_neg_one :
    IsInducedHFixedPair (X ^ 3 : ℂ[X]).eval (X ^ 3 : ℂ[X]).eval 1 (-1) ∧
      (1 : ℂ) + conj (-1 : ℂ) = 0 ∧
      IsInducedHFixedPt (X ^ 3 : ℂ[X]).eval (X ^ 3 : ℂ[X]).eval 0 ∧
      hMultiplierLeft (X ^ 3 : ℂ[X]).eval 1 = 3 ∧
      hMultiplierRight (X ^ 3 : ℂ[X]).eval (-1) = 3 := by
  have hp : IsInducedHFixedPair (X ^ 3 : ℂ[X]).eval (X ^ 3 : ℂ[X]).eval 1 (-1) := by
    rw [isInducedHFixedPair_iff, mem_cubic_fixed_iff, mem_cubic_fixed_iff]; simp
  rw [hMultiplierLeft_X_cube, hMultiplierRight_X_cube]
  exact ⟨hp, by norm_num, isInducedHFixedPt_iff.mpr ⟨1, -1, by norm_num, hp⟩,
    by norm_num, by norm_num⟩

/-- Cubic harmonic pair `(μ, ω) = (0, 0)` giving $\zeta = 0$ with vanishing multipliers `(0, 0)`
and a superattracting fixed point at `0`. -/
theorem cubicHarmonic_pair_zero_zero :
    IsInducedHFixedPair (X ^ 3 : ℂ[X]).eval (X ^ 3 : ℂ[X]).eval 0 0 ∧
      (0 : ℂ) + conj (0 : ℂ) = 0 ∧
      hMultiplierLeft (X ^ 3 : ℂ[X]).eval 0 = 0 ∧
      hMultiplierRight (X ^ 3 : ℂ[X]).eval 0 = 0 ∧
      Dynamics.IsSuperattractingFixedPt (X ^ 3 : ℂ[X]).eval 0 := by
  have hp : IsInducedHFixedPair (X ^ 3 : ℂ[X]).eval (X ^ 3 : ℂ[X]).eval 0 0 := by
    rw [isInducedHFixedPair_iff]; simp [Function.IsFixedPt]
  rw [hMultiplierLeft_X_cube, hMultiplierRight_X_cube, Dynamics.isSuperattractingFixedPt_iff]
  refine ⟨hp, by norm_num, by norm_num, by norm_num, hp.isFixedPt_left,
    (X ^ 3 : ℂ[X]).differentiableAt, ?_⟩
  rw [(X ^ 3 : ℂ[X]).deriv, derivative_X_pow]; simp

/-- Cubic harmonic pair `(μ, ω) = (0, 1)` giving $\zeta = 1$ with mixed multipliers `(0, 3)`. -/
theorem cubicHarmonic_pair_zero_one :
    IsInducedHFixedPair (X ^ 3 : ℂ[X]).eval (X ^ 3 : ℂ[X]).eval 0 1 ∧
      (0 : ℂ) + conj (1 : ℂ) = 1 ∧
      IsInducedHFixedPt (X ^ 3 : ℂ[X]).eval (X ^ 3 : ℂ[X]).eval 1 ∧
      hMultiplierLeft (X ^ 3 : ℂ[X]).eval 0 = 0 ∧
      hMultiplierRight (X ^ 3 : ℂ[X]).eval 1 = 3 := by
  have hp : IsInducedHFixedPair (X ^ 3 : ℂ[X]).eval (X ^ 3 : ℂ[X]).eval 0 1 := by
    rw [isInducedHFixedPair_iff]; simp [Function.IsFixedPt]
  rw [hMultiplierLeft_X_cube, hMultiplierRight_X_cube]
  exact ⟨hp, by norm_num, isInducedHFixedPt_iff.mpr ⟨0, 1, by norm_num, hp⟩,
    by norm_num, by norm_num⟩

/-- Cubic harmonic pair `(μ, ω) = (0, -1)` giving $\zeta = -1$ with mixed multipliers `(0, 3)`. -/
theorem cubicHarmonic_pair_zero_neg_one :
    IsInducedHFixedPair (X ^ 3 : ℂ[X]).eval (X ^ 3 : ℂ[X]).eval 0 (-1) ∧
      (0 : ℂ) + conj (-1 : ℂ) = -1 ∧
      IsInducedHFixedPt (X ^ 3 : ℂ[X]).eval (X ^ 3 : ℂ[X]).eval (-1) ∧
      hMultiplierLeft (X ^ 3 : ℂ[X]).eval 0 = 0 ∧
      hMultiplierRight (X ^ 3 : ℂ[X]).eval (-1) = 3 := by
  have hp : IsInducedHFixedPair (X ^ 3 : ℂ[X]).eval (X ^ 3 : ℂ[X]).eval 0 (-1) := by
    rw [isInducedHFixedPair_iff, mem_cubic_fixed_iff, mem_cubic_fixed_iff]; simp
  rw [hMultiplierLeft_X_cube, hMultiplierRight_X_cube]
  exact ⟨hp, by norm_num, isInducedHFixedPt_iff.mpr ⟨0, -1, by norm_num, hp⟩,
    by norm_num, by norm_num⟩

end CubicExample

/-! ### 3. Example 5: Parametric Rational Harmonic Mapping
$f(z) = \frac{cz}{z^2 + z + 1} + \overline{\frac{cz}{z^2 + z + 1}}$ -/

section ParametricRationalExample

/-- For every nonzero complex parameter `c ≠ 0`, `(C c * X, X ^ 2 + X + 1)` is a coprime rational
map pair of formal degree `2`. -/
theorem isRationalMapPair_vaseemCubicDen {c : ℂ} (hc : c ≠ 0) :
    IsRationalMapPair 2 (C c * X) (X ^ 2 + X + 1) := by
  rw [isRationalMapPair_iff]
  have hdeg_num : (C c * X : ℂ[X]).natDegree = 1 := by rw [natDegree_C_mul hc, natDegree_X]
  have hdeg_x2x : (X ^ 2 + X : ℂ[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hdeg_den : (X ^ 2 + X + 1 : ℂ[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp [hdeg_x2x]
  refine ⟨Or.inl (mul_ne_zero (C_ne_zero.mpr hc) X_ne_zero), by omega,
    C (-c⁻¹) * (X + 1), 1, ?_⟩
  have hcc : C (-c⁻¹) * C c = (-1 : ℂ[X]) := by
    rw [← C_mul, neg_mul, inv_mul_cancel₀ hc, map_neg, map_one]
  calc
    C (-c⁻¹) * (X + 1) * (C c * X) + 1 * (X ^ 2 + X + 1)
        = (C (-c⁻¹) * C c) * ((X + 1) * X) + (X ^ 2 + X + 1) := by ring
    _ = (-1 : ℂ[X]) * ((X + 1) * X) + (X ^ 2 + X + 1) := by rw [hcc]
    _ = 1 := by ring

/-- Parametric affine rational component $z \mapsto \frac{c z}{z^2 + z + 1}$ on `ℂ`. -/
noncomputable def vaseemRatFun (c : ℂ) (z : ℂ) : ℂ := c * z / (z ^ 2 + z + 1)
/-- Function-level unfolding of `vaseemRatFun`. -/
lemma vaseemRatFun_def (c : ℂ) : vaseemRatFun c = fun z ↦ c * z / (z ^ 2 + z + 1) := by
  rfl
/-- Pointwise evaluation of `vaseemRatFun`. -/
@[simp, grind =] lemma vaseemRatFun_apply (c : ℂ) (z : ℂ) :
    vaseemRatFun c z = c * z / (z ^ 2 + z + 1) := by
  rfl

/-- Bridge identifying `ratHarmonicEval` of `(C c * X, X ^ 2 + X + 1)` with
`harmonicDecomp (vaseemRatFun c) (vaseemRatFun c)`. -/
theorem ratHarmonicEval_vaseemRatFun (c : ℂ) :
    ratHarmonicEval (C c * X) (X ^ 2 + X + 1) (C c * X) (X ^ 2 + X + 1) =
      harmonicDecomp (vaseemRatFun c) (vaseemRatFun c) := by
  ext z; simp

/-- Derivative formula $\frac{d}{dz}\left(\frac{c z}{z^2 + z + 1}\right) =
\frac{c(1 - z^2)}{(z^2 + z + 1)^2}$ at every `z : ℂ` with `z ^ 2 + z + 1 ≠ 0`. -/
theorem hasDerivAt_vaseemRatFun (c : ℂ) {z : ℂ} (hz : z ^ 2 + z + 1 ≠ 0) :
    HasDerivAt (vaseemRatFun c) (c * (1 - z ^ 2) / (z ^ 2 + z + 1) ^ 2) z := by
  let p : ℂ[X] := C c * X
  let q : ℂ[X] := X ^ 2 + X + 1
  have hqz : q.eval z ≠ 0 := by simpa [q] using hz
  have hdiv : HasDerivAt (fun w : ℂ ↦ p.eval w / q.eval w)
      ((p.derivative.eval z * q.eval z - p.eval z * q.derivative.eval z) /
        (q.eval z) ^ 2) z := (p.hasDerivAt z).div (q.hasDerivAt z) hqz
  have hfun : (fun w : ℂ ↦ p.eval w / q.eval w) = vaseemRatFun c := by ext w; simp [p, q]
  have hval : (p.derivative.eval z * q.eval z - p.eval z * q.derivative.eval z) /
      (q.eval z) ^ 2 = c * (1 - z ^ 2) / (z ^ 2 + z + 1) ^ 2 := by
    simp only [p, q, derivative_add, derivative_pow, derivative_X, derivative_one,
      derivative_C_mul, mul_one, add_zero, eval_add, eval_pow, eval_X, eval_one, eval_mul, eval_C]
    ring
  rwa [hfun, hval] at hdiv

/-- Projective degree-`2` rational map $[c X : X^2 + X + 1]_2 \in \mathrm{Rat}_2(\mathbb{C})$ for
`c ≠ 0`. -/
noncomputable def vaseemCubicDenRat (c : ℂ) (hc : c ≠ 0) : RatMap 2 ℂ :=
  mkPair (C c * X) (X ^ 2 + X + 1) (isRationalMapPair_vaseemCubicDen hc)
/-- Definitional unfolding of `vaseemCubicDenRat`. -/
lemma vaseemCubicDenRat_def (c : ℂ) (hc : c ≠ 0) :
    vaseemCubicDenRat c hc =
      mkPair (C c * X) (X ^ 2 + X + 1) (isRationalMapPair_vaseemCubicDen hc) := by
  rfl

/-- The origin `P1.finite 0` is a fixed point of `vaseemCubicDenRat c hc`. -/
theorem finite_zero_mem_fixedPoints_vaseemCubicDenRat (c : ℂ) (hc : c ≠ 0) :
    P1.finite 0 ∈ (vaseemCubicDenRat c hc).fixedPoints := by
  rw [vaseemCubicDenRat_def, finite_mem_fixedPoints_mkPair_iff, eval_fixedPtPoly]; simp

/-- The point at infinity `P1.infty` is not a fixed point of `vaseemCubicDenRat c hc` (it maps to
`P1.finite 0`). -/
theorem infty_notMem_fixedPoints_vaseemCubicDenRat (c : ℂ) (hc : c ≠ 0) :
    P1.infty ∉ (vaseemCubicDenRat c hc).fixedPoints := by
  rw [vaseemCubicDenRat_def, infty_mem_fixedPoints_mkPair_iff]; simp [coeff_one, coeff_X]

/-- The projective fixed-point multiplier of `vaseemCubicDenRat c hc` at `P1.finite 0` equals
`c`. -/
@[simp, grind =] theorem projMultiplier_vaseemCubicDenRat_zero (c : ℂ) (hc : c ≠ 0) :
    (vaseemCubicDenRat c hc).projMultiplier (P1.finite 0) = c := by
  have h0 := finite_zero_mem_fixedPoints_vaseemCubicDenRat c hc
  rw [vaseemCubicDenRat_def] at h0 ⊢
  rw [projMultiplier_mkPair_finite_of_mem h0]; simp

/-- For every `c : ℂ`, `(0, 0)` is an induced $\mathfrak{h}$-fixed pair for `(vaseemRatFun c,
vaseemRatFun c)`. -/
theorem isInducedHFixedPair_vaseemRatFun_zero (c : ℂ) :
    IsInducedHFixedPair (vaseemRatFun c) (vaseemRatFun c) 0 0 := by
  rw [isInducedHFixedPair_iff]; simp [Function.IsFixedPt]

/-- For every `c : ℂ`, `0` is an induced $\mathfrak{h}$-fixed point of `(vaseemRatFun c,
vaseemRatFun c)`. -/
theorem isInducedHFixedPt_vaseemRatFun_zero (c : ℂ) :
    IsInducedHFixedPt (vaseemRatFun c) (vaseemRatFun c) 0 :=
  isInducedHFixedPt_iff.mpr ⟨0, 0, by simp, isInducedHFixedPair_vaseemRatFun_zero c⟩

/-- For every `c : ℂ`, `0` is a finite $\mathfrak{h}$-fixed point of `(vaseemRatFun c,
vaseemRatFun c)`. -/
theorem isFiniteHFixedPt_vaseemRatFun_zero (c : ℂ) :
    IsFiniteHFixedPt (vaseemRatFun c) (vaseemRatFun c) 0 :=
  (isInducedHFixedPt_vaseemRatFun_zero c).isFiniteHFixedPt

/-- Analytic multiplier of `vaseemRatFun c` at `0` equals `c`. -/
@[grind =] theorem hMultiplierLeft_vaseemRatFun_zero (c : ℂ) :
    hMultiplierLeft (vaseemRatFun c) 0 = c := by
  have hd : HasDerivAt (vaseemRatFun c) c 0 := by
    simpa using hasDerivAt_vaseemRatFun c (z := 0) (by norm_num)
  exact hMultiplierLeft_of_hasDerivAt hd

/-- Co-analytic multiplier of `vaseemRatFun c` at `0` equals `c`. -/
@[grind =] theorem hMultiplierRight_vaseemRatFun_zero (c : ℂ) :
    hMultiplierRight (vaseemRatFun c) 0 = c := by
  have hd : HasDerivAt (vaseemRatFun c) c 0 := by
    simpa using hasDerivAt_vaseemRatFun c (z := 0) (by norm_num)
  exact hMultiplierRight_of_hasDerivAt hd

/-- At the induced $\mathfrak{h}$-fixed point `0` of $f(z) = \frac{cz}{z^2 + z + 1} +
\overline{\frac{cz}{z^2 + z + 1}}$, both multipliers have real part at least `1` if and only if
`1 ≤ c.re`. -/
theorem one_le_re_hMultiplier_vaseemRatFun_zero_iff (c : ℂ) :
    (1 ≤ (hMultiplierLeft (vaseemRatFun c) 0).re ∧
      1 ≤ (hMultiplierRight (vaseemRatFun c) 0).re) ↔ 1 ≤ c.re := by
  rw [hMultiplierLeft_vaseemRatFun_zero, hMultiplierRight_vaseemRatFun_zero, and_self]

end ParametricRationalExample

/-! ### 4. Section 1 Statement Counterexamples (`README.md#formalization-notes` Support) -/

section SectionOneCounterexamples

/-- Counterexample refuting the literal $\partial_z g(\mu)$ typo (evaluating `g'` at `μ` instead of
`ω`): for the polynomial harmonic pair `h = X ^ 2` and `g = X ^ 2 - 4 * X + 6`, no induced
$\mathfrak{h}$-fixed pair `(μ, ω)` satisfies both `1 ≤ (hMultiplierLeft h.eval μ).re` and
`1 ≤ (hMultiplierRight g.eval μ).re`, whereas `(μ, ω) = (1, 3)` satisfies the repaired statement
with `hMultiplierLeft h.eval 1 = 2` and `hMultiplierRight g.eval 3 = 2`. -/
theorem not_exists_isInducedHFixedPair_same_point_hMultiplierRight :
    let h : ℂ[X] := X ^ 2
    let g : ℂ[X] := X ^ 2 - C 4 * X + C 6
    IsPolyHarmonicPair h g ∧
      (¬ ∃ μ ω : ℂ,
        IsInducedHFixedPair h.eval g.eval μ ω ∧
          1 ≤ (hMultiplierLeft h.eval μ).re ∧
          1 ≤ (hMultiplierRight g.eval μ).re) ∧
      IsInducedHFixedPair h.eval g.eval 1 3 ∧
      hMultiplierLeft h.eval 1 = 2 ∧
      hMultiplierRight g.eval 3 = 2 := by
  dsimp only
  have hdeg_g : (X ^ 2 - C 4 * X + C 6 : ℂ[X]).natDegree = 2 := by
    have hd1 : (X ^ 2 - C 4 * X : ℂ[X]).natDegree = 2 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow 2
      · rw [natDegree_X_pow]
        exact ((natDegree_C_mul_le _ _).trans natDegree_X_le).trans_lt (by decide)
    rw [natDegree_add_C, hd1]
  have hp : IsPolyHarmonicPair (X ^ 2) (X ^ 2 - C 4 * X + C 6) := by
    rw [isPolyHarmonicPair_iff, hdeg_g, natDegree_X_pow]
    exact ⟨le_rfl, le_rfl⟩
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · rintro ⟨μ, ω, hp_μ, hre₁, hre₂⟩
    have hμ := (isInducedHFixedPair_iff.mp hp_μ).1
    have hμ_cases : μ = 0 ∨ μ = 1 := by
      simp only [Function.IsFixedPt, eval_pow, eval_X] at hμ
      have hfac : μ * (μ - 1) = 0 := by linear_combination hμ
      rcases mul_eq_zero.mp hfac with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (sub_eq_zero.mp h1)
    rw [hMultiplierLeft_poly_eval] at hre₁
    rw [hMultiplierRight_poly_eval] at hre₂
    rcases hμ_cases with rfl | rfl
    · simp only [derivative_X_pow, eval_mul, eval_pow, eval_X] at hre₁
      norm_num at hre₁
    · simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_C_mul,
        derivative_X, derivative_C, eval_add, eval_sub, eval_mul, eval_C] at hre₂
      norm_num at hre₂
  · rw [isInducedHFixedPair_iff]
    simp only [Function.IsFixedPt, eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X]
    norm_num
  · rw [hMultiplierLeft_poly_eval, derivative_X_pow]; norm_num
  · rw [hMultiplierRight_poly_eval]
    simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_C_mul,
      derivative_X, derivative_C, eval_add, eval_sub, eval_mul, eval_C]
    norm_num

/-- Coprime degree-`2` rational map pair `(X ^ 2, 2 * X + 1)` over `ℂ`. -/
lemma isRationalMapPair_allAffineSuperattracting :
    IsRationalMapPair 2 (X ^ 2 : ℂ[X]) (C 2 * X + 1) := by
  rw [isRationalMapPair_iff]
  have hd₂ : (C 2 * X + 1 : ℂ[X]).natDegree = 1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul (by norm_num), natDegree_X]
    · rw [natDegree_one, natDegree_C_mul (by norm_num), natDegree_X]; decide
  refine ⟨Or.inl (pow_ne_zero 2 X_ne_zero), by simp [hd₂], C 4, 1 - C 2 * X, ?_⟩
  calc
    C (4 : ℂ) * X ^ 2 + (1 - C 2 * X) * (C 2 * X + 1)
        = (C (4 : ℂ) - C 2 * C 2) * X ^ 2 + 1 := by ring
    _ = 1 := by rw [← C_mul]; norm_num

/-- Degree-`2` rational map $h(z) = \frac{z^2}{2 z + 1}$ whose affine fixed points $0$ and $-1$ are
both superattracting, while $\infty$ is a repelling fixed point of multiplier $2$. -/
noncomputable def allAffineSuperattractingRat : RatMap 2 ℂ :=
  mkPair (X ^ 2) (C 2 * X + 1) isRationalMapPair_allAffineSuperattracting
/-- Definitional unfolding of `allAffineSuperattractingRat`. -/
lemma allAffineSuperattractingRat_def :
    allAffineSuperattractingRat =
      mkPair (X ^ 2) (C 2 * X + 1) isRationalMapPair_allAffineSuperattracting := by
  rfl

/-- Counterexample showing that in the rational harmonic fixed-point theorem, the induced
$\mathfrak{h}$-fixed point with multiplier real parts at least `1` can be forced to lie at
infinity (`IsBothInftyHFixed`) rather than in `ℂ`: on `allAffineSuperattractingRat`
($z \mapsto z^2 / (2z + 1)$), both `0` and `-1` are superattracting fixed points and every affine
fixed point has multiplier `0` (`Re = 0 < 1`), whereas `(P1.infty, P1.infty)` is an infinite
$\mathfrak{h}$-fixed point with projective multiplier `2`. -/
theorem allAffineSuperattractingRat_counterexample :
    allAffineSuperattractingRat.IsSuperattractingFixedPt (P1.finite 0) ∧
      allAffineSuperattractingRat.IsSuperattractingFixedPt (P1.finite (-1)) ∧
      (∀ x : ℂ, P1.finite x ∈ allAffineSuperattractingRat.fixedPoints →
        allAffineSuperattractingRat.projMultiplier (P1.finite x) = 0) ∧
      (¬ ∃ μ ω : ℂ,
        P1.finite μ ∈ allAffineSuperattractingRat.fixedPoints ∧
          P1.finite ω ∈ allAffineSuperattractingRat.fixedPoints ∧
          1 ≤ (allAffineSuperattractingRat.projMultiplier (P1.finite μ)).re) ∧
      IsBothInftyHFixed allAffineSuperattractingRat allAffineSuperattractingRat ∧
      allAffineSuperattractingRat.projMultiplier P1.infty = 2 := by
  have hmem_iff : ∀ x : ℂ,
      P1.finite x ∈ allAffineSuperattractingRat.fixedPoints ↔ x = 0 ∨ x = -1 := fun x ↦ by
    rw [allAffineSuperattractingRat_def, finite_mem_fixedPoints_mkPair_iff, eval_fixedPtPoly]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow]
    constructor
    · intro hx
      have hfac : x * (x + 1) = 0 := by linear_combination hx
      rcases mul_eq_zero.mp hfac with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (add_eq_zero_iff_eq_neg.mp h1)
    · rintro (rfl | rfl) <;> norm_num
  have h0_mem : P1.finite (0 : ℂ) ∈ allAffineSuperattractingRat.fixedPoints :=
    (hmem_iff 0).mpr (Or.inl rfl)
  have hm1_mem : P1.finite (-1 : ℂ) ∈ allAffineSuperattractingRat.fixedPoints :=
    (hmem_iff (-1)).mpr (Or.inr rfl)
  have h0_mul : allAffineSuperattractingRat.projMultiplier (P1.finite 0) = 0 := by
    have hm := h0_mem
    rw [allAffineSuperattractingRat_def] at hm ⊢
    rw [projMultiplier_mkPair_finite_of_mem hm, derivative_X_pow]; simp
  have hm1_mul : allAffineSuperattractingRat.projMultiplier (P1.finite (-1)) = 0 := by
    have hm := hm1_mem
    rw [allAffineSuperattractingRat_def] at hm ⊢
    rw [projMultiplier_mkPair_finite_of_mem hm]
    simp only [derivative_X_pow, derivative_add, derivative_C_mul, derivative_X, derivative_one]
    norm_num
  have hall_aff : ∀ x : ℂ, P1.finite x ∈ allAffineSuperattractingRat.fixedPoints →
      allAffineSuperattractingRat.projMultiplier (P1.finite x) = 0 := fun x hx ↦ by
    rcases (hmem_iff x).mp hx with rfl | rfl
    · exact h0_mul
    · exact hm1_mul
  have hinf_mem : P1.infty ∈ allAffineSuperattractingRat.fixedPoints := by
    rw [allAffineSuperattractingRat_def, infty_mem_fixedPoints_mkPair_iff]
    simp [coeff_one]
  have hinf_mul : allAffineSuperattractingRat.projMultiplier P1.infty = 2 := by
    have hm := hinf_mem
    rw [allAffineSuperattractingRat_def] at hm ⊢
    rw [projMultiplier_mkPair_infty_of_mem hm]
    simp [coeff_one, coeff_X_pow]
  refine ⟨⟨h0_mem, h0_mul⟩, ⟨hm1_mem, hm1_mul⟩, hall_aff, ?_,
    isBothInftyHFixed_iff.mpr ⟨hinf_mem, hinf_mem⟩, hinf_mul⟩
  rintro ⟨μ, -, hμ, -, hre⟩
  rw [hall_aff μ hμ, Complex.zero_re] at hre
  linarith

/-- Counterexample refuting the unshifted-point typo $\imath(R, \hat{z}) = \imath(S, \hat{z})$ in
Möbius conjugacy of the residue fixed-point index: for $R(z) = z^2$, $g(z) = z + 1$
(`trans2 1`), and $S = g \bullet R$, `R` and `S` are Möbius conjugate and `0` is a fixed point of
`R` with `R.residueFixedPtIndex (P1.finite 0) = 1`, whereas
`S.residueFixedPtIndex (P1.finite 0) = 0 ≠ 1` and
`S.residueFixedPtIndex (g • P1.finite 0) = 1 = R.residueFixedPtIndex (P1.finite 0)`. -/
theorem mobiusConjugate_residueFixedPtIndex_same_point_counterexample :
    ∃ (hX2 : (X ^ 2 : ℂ[X]) ≠ 0),
      let R := (X ^ 2 : ℂ[X]).toRatMap hX2
      let g := Matrix.GeneralLinearGroup.trans2 (1 : ℂ)
      let S := g • R
      Dynamics.IsMobiusConjugate R S ∧
        P1.finite 0 ∈ R.fixedPoints ∧
        R.residueFixedPtIndex (P1.finite 0) = 1 ∧
        S.residueFixedPtIndex (P1.finite 0) = 0 ∧
        R.residueFixedPtIndex (P1.finite 0) ≠ S.residueFixedPtIndex (P1.finite 0) ∧
        S.residueFixedPtIndex (g • P1.finite 0) = R.residueFixedPtIndex (P1.finite 0) := by
  have hX2 : (X ^ 2 : ℂ[X]) ≠ 0 := pow_ne_zero 2 X_ne_zero
  refine ⟨hX2, ?_⟩
  dsimp only
  let R := (X ^ 2 : ℂ[X]).toRatMap hX2
  let g := Matrix.GeneralLinearGroup.trans2 (1 : ℂ)
  let S := g • R
  have hdeg : 1 ≤ (X ^ 2 : ℂ[X]).natDegree := by rw [natDegree_X_pow]; decide
  have hconj : Dynamics.IsMobiusConjugate R S :=
    (Dynamics.isMobiusConjugate_iff_exists_gl R S).mpr ⟨g, rfl⟩
  have hfp0 : Function.IsFixedPt (X ^ 2 : ℂ[X]).eval 0 := by simp [Function.IsFixedPt]
  have hmem0 : P1.finite (0 : ℂ) ∈ R.fixedPoints :=
    (finite_mem_fixedPoints_toRatMap_iff (X ^ 2 : ℂ[X]) hX2 0).mpr hfp0
  have hsup0 : R.IsSuperattractingFixedPt (P1.finite 0) := by
    refine ⟨hmem0, ?_⟩
    rw [projMultiplier_toRatMap_finite hX2 hfp0, derivative_X_pow]; simp
  have hidx_R0 : R.residueFixedPtIndex (P1.finite 0) = 1 :=
    hsup0.residueFixedPtIndex_eq_one hdeg
  have hnotMem_S0 : P1.finite (0 : ℂ) ∉ S.fixedPoints := by
    dsimp only [S]
    rw [fixedPoints_gl_smul, Set.mem_smul_set_iff_inv_smul_mem,
      Matrix.GeneralLinearGroup.trans2_inv, P1.trans2_smul_finite, zero_add,
      finite_mem_fixedPoints_toRatMap_iff]
    simp [Function.IsFixedPt]; norm_num
  have hidx_S0 : S.residueFixedPtIndex (P1.finite 0) = 0 :=
    residueFixedPtIndex_of_notMem_fixedPoints hnotMem_S0
  refine ⟨hconj, hmem0, hidx_R0, hidx_S0, by rw [hidx_R0, hidx_S0]; exact one_ne_zero, ?_⟩
  exact residueFixedPtIndex_gl_smul hdeg g R (P1.finite 0)

/-- Counterexample on genuine degree-`2` polynomials $h(z) = z^2$ and $g(z) = i z + z^2$ showing
that when $h(0) = 0$ and $g(\omega) = \omega$ ($\omega = 1 - i$), the induced $\mathfrak{h}$-fixed
point is $\overline{\omega} = 1 + i$ rather than $\omega = 1 - i$. -/
theorem not_isInducedHFixedPt_self_of_map_zero_counterexample :
    let h : ℂ[X] := X ^ 2
    let g : ℂ[X] := C Complex.I * X + X ^ 2
    let ω : ℂ := 1 - Complex.I
    IsPolyHarmonicPair h g ∧
      h.eval 0 = 0 ∧
      Function.IsFixedPt g.eval ω ∧
      IsInducedHFixedPt h.eval g.eval (conj ω) ∧
      ¬ IsInducedHFixedPt h.eval g.eval ω := by
  dsimp only
  set h : ℂ[X] := X ^ 2
  set g : ℂ[X] := C Complex.I * X + X ^ 2
  set ω : ℂ := 1 - Complex.I
  have hdeg_h : 2 ≤ h.natDegree := by simp [h]
  have hdeg_g : 2 ≤ g.natDegree := by
    have hlt : (C Complex.I * X : ℂ[X]).natDegree < (X ^ 2 : ℂ[X]).natDegree := by
      rw [natDegree_C_mul Complex.I_ne_zero, natDegree_X, natDegree_X_pow]; decide
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_X_pow]
  have hh0 : h.eval 0 = 0 := by simp [h]
  have hgω : Function.IsFixedPt g.eval ω := by
    change (C Complex.I * X + X ^ 2 : ℂ[X]).eval (1 - Complex.I) = 1 - Complex.I
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  refine ⟨isPolyHarmonicPair_iff.mpr ⟨hdeg_h, hdeg_g⟩, hh0, hgω,
    isInducedHFixedPt_conj_of_isFixedPt_right_of_map_zero hh0 hgω, fun h_ind ↦ ?_⟩
  rcases isInducedHFixedPt_iff.mp h_ind with ⟨μ, ω₀, heq, hp_μω⟩
  rcases isInducedHFixedPair_iff.mp hp_μω with ⟨hμ, hω₀⟩
  have hμ_cases : μ = 0 ∨ μ = 1 := by
    have hsub : μ * (μ - 1) = 0 := by
      have h1 : μ ^ 2 = μ := by simpa [Function.IsFixedPt, h] using hμ
      linear_combination h1
    rcases mul_eq_zero.mp hsub with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp h1)
  have hω₀_cases : ω₀ = 0 ∨ ω₀ = 1 - Complex.I := by
    have hsub : ω₀ * (ω₀ - (1 - Complex.I)) = 0 := by
      have h1 : Complex.I * ω₀ + ω₀ ^ 2 = ω₀ := by simpa [Function.IsFixedPt, g] using hω₀
      linear_combination h1
    rcases mul_eq_zero.mp hsub with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp h1)
  have him := congrArg Complex.im heq
  rcases hμ_cases with rfl | rfl <;> rcases hω₀_cases with rfl | rfl <;>
    simp only [ω, Complex.add_im, Complex.sub_im, Complex.zero_im, Complex.one_im,
      Complex.I_im, map_zero, map_sub, map_one, Complex.conj_I] at him <;>
    norm_num at him

end SectionOneCounterexamples

end Papers.arxiv_2507_18414
end

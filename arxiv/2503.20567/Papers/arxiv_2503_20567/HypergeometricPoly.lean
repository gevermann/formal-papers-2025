module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Nicola Mastronardi, Marc Van Barel, Raf Vandebril, and Paul Van Dooren,
   "On computing the zeros of a class of Sobolev orthogonal polynomials",
   arXiv:2503.20567v1 (2025-03-26), https://arxiv.org/abs/2503.20567v1.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical definitions, theorems, and proofs formalized in Lean 4 with
   documented statement repairs; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.SpecialFunctions.Racah

/-!
# Sobolev Hypergeometric Polynomials and Four-Term Recurrence

This module formalizes the terminating Sobolev hypergeometric polynomials
`sobolevHypergeometricPoly K α κ n` over any field `K`, establishes in characteristic
zero their exact bridges to `Hypergeometric.generalized` (${}_2F_2(-n, 1; \alpha + 1, \kappa + 1;
x)$) and to the generalized Laguerre polynomials `Polynomial.genLaguerre` (including real
splitting, simplicity, and strict positivity of all `n` roots at $\kappa = 0$ and $\alpha = 0$),
and proves the four-term recurrence relation together with parameter-scaled sequence uniqueness.

## Main declarations

* `sobolevHypergeometricPoly`, `sobolevHypergeometricPoly_def`,
  `coeff_sobolevHypergeometricPoly`,
  `coeff_sobolevHypergeometricPoly_of_lt`,
  `coeff_sobolevHypergeometricPoly_eq`,
  `coeff_sobolevHypergeometricPoly_eq_generalizedCoeff`,
  `eval_sobolevHypergeometricPoly_eq_terminatingGeneralized`,
  `eval_sobolevHypergeometricPoly_eq_generalized`: polynomial definition, coefficient
  formulas, and evaluations as terminating and general ${}_2F_2$ hypergeometric series.
* `sobolevHypergeometricPoly_zero`, `sobolevHypergeometricPoly_one`,
  `eval_zero_sobolevHypergeometricPoly`, `sobolevHypergeometricPoly_swap`,
  `map_sobolevHypergeometricPoly`,
  `ascPochhammer_eval_add_one_ne_zero_of_neg_one_lt`,
  `ascPochhammer_eval_add_one_ne_zero`, `degree_sobolevHypergeometricPoly_le`,
  `degree_sobolevHypergeometricPoly`, `natDegree_sobolevHypergeometricPoly`,
  `leadingCoeff_sobolevHypergeometricPoly`,
  `sobolevHypergeometricPoly_ne_zero`: low-degree forms, symmetry, functoriality,
  denominator non-vanishing, exact degree, and leading coefficient.
* `sobolevHypergeometricPoly_zero_right`,
  `sobolevHypergeometricPoly_zero_left`,
  `roots_sobolevHypergeometricPoly_zero_right`,
  `roots_sobolevHypergeometricPoly_zero_left`,
  `splits_sobolevHypergeometricPoly_zero_right`,
  `splits_sobolevHypergeometricPoly_zero_left`,
  `nodup_roots_sobolevHypergeometricPoly_zero_right`,
  `nodup_roots_sobolevHypergeometricPoly_zero_left`,
  `pos_of_mem_roots_sobolevHypergeometricPoly_zero_right`,
  `pos_of_mem_roots_sobolevHypergeometricPoly_zero_left`,
  `card_roots_sobolevHypergeometricPoly_zero_right`,
  `card_roots_sobolevHypergeometricPoly_zero_left`: Laguerre bridges at `κ = 0` and
  `α = 0` and real root splitting, simplicity, positivity, and cardinality.
* `sobolevRecA` through `sobolevRecF`,
  `sobolevRecA_neg_of_neg_one_lt`, `sobolevRecA_ne_zero_of_neg_one_lt`,
  `sobolevRecA_ne_zero_iff`,
  `sobolevRecA_add_sobolevRecB_add_sobolevRecC_add_sobolevRecD`: four-term recurrence
  coefficients and structural identities.
* `sobolevHypergeometricPoly_fourTerm`,
  `C_mul_sobolevHypergeometricPoly_fourTerm`, `sobolevRecSeq`,
  `sobolevRecSeq_neg_two`, `sobolevRecSeq_neg_one`,
  `sobolevRecSeq_zero`, `sobolevRecSeq_fourTerm`,
  `sobolevRecSeq_eq_C_mul_sobolevHypergeometricPoly`,
  `eq_of_fourTerm_recurrence`, `sobolevRecSeq_eq_C_mul`,
  `roots_sobolevRecSeq_eq`,
  `roots_sobolevRecSeq_eq_sobolevHypergeometricPoly`,
  `sobolevHypergeometricPoly_witness_two`: four-term recurrence theorem, recurrence
  sequence, uniqueness, scaling root invariance, and concrete `ℚ`/`ℝ` witness.

## Source correspondence

* `Sobolev_hypergeometric_A.tex` (`arXiv:2503.20567v1`, lines
  246–314):
  - Lines 246–260 (${}_2F_2(-n, 1; \alpha + 1, \kappa + 1; x)$): `sobolevHypergeometricPoly`
    through `map_sobolevHypergeometricPoly`, `degree_sobolevHypergeometricPoly` through
    `sobolevHypergeometricPoly_ne_zero`.
  - Line 282 (Laguerre generalization): `sobolevHypergeometricPoly_zero_right` through
    `card_roots_sobolevHypergeometricPoly_zero_left`.
  - Eq. (2) (lines 298–311): `sobolevRecA` through
    `sobolevRecA_add_sobolevRecB_add_sobolevRecC_add_sobolevRecD`.
  - Eq. (1) (lines 284–297) and Section 1, Remark 1 (lines 312–314):
    `sobolevHypergeometricPoly_fourTerm` through `roots_sobolevRecSeq_eq`.
-/

@[expose] public section

open Finset Polynomial
open scoped Nat

namespace Papers.«arxiv_2503_20567»

/-! ### Section 1: Sobolev Hypergeometric Polynomials and ${}_2F_2$ Bridges -/

section Definition

/-- The `n`-th Sobolev hypergeometric polynomial $\mathfrak{L}_n(X) \in K[X]$ over a field `K`,
with `i`-th coefficient $(-n)_i / ((\alpha + 1)_i (\kappa + 1)_i)$ (matching
${}_2F_2(-n, 1; \alpha + 1, \kappa + 1; X)$ when `[CharZero K]`, since $(1)_i / i! = 1$). -/
noncomputable def sobolevHypergeometricPoly (K : Type*) [Field K]
    (α κ : K) (n : ℕ) : K[X] :=
  ∑ i ∈ range (n + 1),
    C ((ascPochhammer K i).eval (-(n : K)) /
      ((ascPochhammer K i).eval (α + 1) * (ascPochhammer K i).eval (κ + 1))) * X ^ i

/-- Definitional expansion of `sobolevHypergeometricPoly`. -/
theorem sobolevHypergeometricPoly_def (K : Type*) [Field K]
    (α κ : K) (n : ℕ) :
    sobolevHypergeometricPoly K α κ n =
      ∑ i ∈ range (n + 1),
        C ((ascPochhammer K i).eval (-(n : K)) /
          ((ascPochhammer K i).eval (α + 1) * (ascPochhammer K i).eval (κ + 1))) * X ^ i :=
  rfl

end Definition

section BasicProperties

variable {K : Type*} [Field K]

/-- Closed-form `i`-th coefficient of `sobolevHypergeometricPoly K α κ n`. -/
@[simp, grind =]
theorem coeff_sobolevHypergeometricPoly (α κ : K) (n i : ℕ) :
    (sobolevHypergeometricPoly K α κ n).coeff i =
      if i ≤ n then
        (ascPochhammer K i).eval (-(n : K)) /
          ((ascPochhammer K i).eval (α + 1) * (ascPochhammer K i).eval (κ + 1))
      else 0 := by
  rw [sobolevHypergeometricPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hi : i ≤ n
  · rw [ite_eq_left hi, sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hi)) hnot
  · rw [ite_eq_right hi]
    refine sum_eq_zero fun j hj ↦ ?_
    have hij : i ≠ j := by have := mem_range.mp hj; omega
    simp [hij]

/-- Coefficients of `sobolevHypergeometricPoly K α κ n` above degree `n` vanish. -/
theorem coeff_sobolevHypergeometricPoly_of_lt (α κ : K) {n i : ℕ} (hi : n < i) :
    (sobolevHypergeometricPoly K α κ n).coeff i = 0 := by
  rw [coeff_sobolevHypergeometricPoly, ite_eq_right (not_le.mpr hi)]

/-- Branch-free coefficient formula for `sobolevHypergeometricPoly K α κ n`, valid for all `i : ℕ`
since `(-n)_i = 0` for `n < i`. -/
theorem coeff_sobolevHypergeometricPoly_eq (α κ : K) (n i : ℕ) :
    (sobolevHypergeometricPoly K α κ n).coeff i =
      (ascPochhammer K i).eval (-(n : K)) /
        ((ascPochhammer K i).eval (α + 1) * (ascPochhammer K i).eval (κ + 1)) := by
  rw [coeff_sobolevHypergeometricPoly]
  split_ifs with hi
  · rfl
  · rw [ascPochhammer_eval_neg_natCast_of_lt (not_le.mp hi), zero_div]

/-- Identification of `(sobolevHypergeometricPoly K α κ n).coeff i` with the `i`-th unit-argument
coefficient `Hypergeometric.generalizedCoeff ![-(n : K), 1] ![α + 1, κ + 1] 1 i`. -/
theorem coeff_sobolevHypergeometricPoly_eq_generalizedCoeff [CharZero K] (α κ : K) (n i : ℕ) :
    (sobolevHypergeometricPoly K α κ n).coeff i =
      Hypergeometric.generalizedCoeff ![-(n : K), 1] ![α + 1, κ + 1] 1 i := by
  by_cases hi : i ≤ n
  · rw [coeff_sobolevHypergeometricPoly, ite_eq_left hi, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
      ascPochhammer_eval_one]
    have hfac : (i ! : K) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    rw [mul_comm ((ascPochhammer K i).eval (-(n : K))) (i ! : K),
      mul_div_mul_left _ _ hfac]
  · rw [coeff_sobolevHypergeometricPoly_of_lt α κ (not_le.mp hi), eq_comm]
    exact Hypergeometric.generalizedCoeff_neg_natCast_eq_zero_of_lt (i₀ := 0)
      ![α + 1, κ + 1] 1 rfl (not_le.mp hi)

/-- Pointwise evaluation of `sobolevHypergeometricPoly K α κ n` equals the terminating ${}_2F_2$
sum `Hypergeometric.terminatingGeneralized n ![-(n : K), 1] ![α + 1, κ + 1] x`. -/
theorem eval_sobolevHypergeometricPoly_eq_terminatingGeneralized [CharZero K]
    (α κ : K) (n : ℕ) (x : K) :
    (sobolevHypergeometricPoly K α κ n).eval x =
      Hypergeometric.terminatingGeneralized n ![-(n : K), 1] ![α + 1, κ + 1] x := by
  rw [sobolevHypergeometricPoly_def, Hypergeometric.terminatingGeneralized_def, eval_finsetSum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ascPochhammer_eval_one]
  have hfac : (i ! : K) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  field_simp [hfac]

/-- Over a topological field `K` of characteristic zero, pointwise evaluation of
`sobolevHypergeometricPoly K α κ n` equals `Hypergeometric.generalized`. -/
theorem eval_sobolevHypergeometricPoly_eq_generalized [CharZero K] [TopologicalSpace K]
    (α κ : K) (n : ℕ) (x : K) :
    (sobolevHypergeometricPoly K α κ n).eval x =
      Hypergeometric.generalized ![-(n : K), 1] ![α + 1, κ + 1] x := by
  rw [eval_sobolevHypergeometricPoly_eq_terminatingGeneralized,
    Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) ![α + 1, κ + 1] x rfl]

/-- The degree-`0` Sobolev hypergeometric polynomial is `1`. -/
@[simp, grind =]
theorem sobolevHypergeometricPoly_zero (α κ : K) : sobolevHypergeometricPoly K α κ 0 = 1 := by
  rw [sobolevHypergeometricPoly_def, range_one, sum_singleton]; simp

/-- Closed form of the degree-`1` Sobolev hypergeometric polynomial:
`1 - C (((α + 1) * (κ + 1))⁻¹) * X`. -/
theorem sobolevHypergeometricPoly_one (α κ : K) :
    sobolevHypergeometricPoly K α κ 1 = 1 - C (((α + 1) * (κ + 1))⁻¹) * X := by
  rw [sobolevHypergeometricPoly_def, sum_range_succ, sum_range_one]
  simp only [Nat.cast_one, ascPochhammer_zero, eval_one, mul_one, div_one, pow_zero, map_one,
    ascPochhammer_one, eval_X, pow_one, neg_div, one_div, map_neg, neg_mul]
  ring

/-- Constant-term normalization: `(sobolevHypergeometricPoly K α κ n).eval 0 = 1`. -/
@[simp]
theorem eval_zero_sobolevHypergeometricPoly (α κ : K) (n : ℕ) :
    (sobolevHypergeometricPoly K α κ n).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_sobolevHypergeometricPoly]; simp

/-- Symmetry of `sobolevHypergeometricPoly K α κ n` in the parameters `α` and `κ`. -/
theorem sobolevHypergeometricPoly_swap (α κ : K) (n : ℕ) :
    sobolevHypergeometricPoly K α κ n = sobolevHypergeometricPoly K κ α n := by
  rw [sobolevHypergeometricPoly_def, sobolevHypergeometricPoly_def]
  exact sum_congr rfl fun i _ ↦ by rw [mul_comm ((ascPochhammer K i).eval (α + 1))]

end BasicProperties

/-- Functoriality of `sobolevHypergeometricPoly` under ring homomorphisms between fields. -/
@[simp]
theorem map_sobolevHypergeometricPoly {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (α κ : K) (n : ℕ) :
    (sobolevHypergeometricPoly K α κ n).map f = sobolevHypergeometricPoly L (f α) (f κ) n := by
  ext i
  rw [coeff_map, coeff_sobolevHypergeometricPoly, coeff_sobolevHypergeometricPoly]
  by_cases hi : i ≤ n
  · rw [ite_eq_left hi, ite_eq_left hi, map_div₀, map_mul]
    simp only [← eval_map_apply, ascPochhammer_map, map_neg, map_natCast, map_add, map_one]
  · rw [ite_eq_right hi, ite_eq_right hi, map_zero]

/-! ### Section 2: Denominator Non-Vanishing, Exact Degree, and Leading Coefficient -/

/-- Over `ℝ`, if `-1 < α`, then `(ascPochhammer ℝ i).eval (α + 1) ≠ 0` for every `i : ℕ`. -/
theorem ascPochhammer_eval_add_one_ne_zero_of_neg_one_lt {α : ℝ} (hα : -1 < α) (i : ℕ) :
    (ascPochhammer ℝ i).eval (α + 1) ≠ 0 :=
  (ascPochhammer_pos i (α + 1) (by linarith)).ne'

section Degree

variable {K : Type*} [Field K]

/-- Over a field `K`, if `α + 1 + k ≠ 0` for all `k < i`, then
`(ascPochhammer K i).eval (α + 1) ≠ 0`. -/
theorem ascPochhammer_eval_add_one_ne_zero {α : K} {i : ℕ}
    (hα : ∀ k < i, α + 1 + (k : K) ≠ 0) : (ascPochhammer K i).eval (α + 1) ≠ 0 := by
  intro hz
  rw [ascPochhammer_eval_eq_zero_iff] at hz
  obtain ⟨k, hki, hkeq⟩ := hz
  exact hα k hki (by rw [hkeq]; ring)

private lemma ascPochhammer_eval_neg_natCast_self (n : ℕ) :
    (ascPochhammer K n).eval (-(n : K)) = (-1 : K) ^ n * (n ! : K) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_self]

/-- Upper degree bound `(sobolevHypergeometricPoly K α κ n).degree ≤ n`. -/
theorem degree_sobolevHypergeometricPoly_le (α κ : K) (n : ℕ) :
    (sobolevHypergeometricPoly K α κ n).degree ≤ n := by
  rw [degree_le_iff_coeff_zero]
  intro k hk; norm_cast at hk
  exact coeff_sobolevHypergeometricPoly_of_lt α κ hk

/-- Under denominator non-vanishing for all `k < n`, the degree of
`sobolevHypergeometricPoly K α κ n` in `WithBot ℕ` is `n`. -/
theorem degree_sobolevHypergeometricPoly [CharZero K] {α κ : K} {n : ℕ}
    (hα : ∀ k < n, α + 1 + (k : K) ≠ 0) (hκ : ∀ k < n, κ + 1 + (k : K) ≠ 0) :
    (sobolevHypergeometricPoly K α κ n).degree = n := by
  refine le_antisymm (degree_sobolevHypergeometricPoly_le α κ n) (le_degree_of_ne_zero ?_)
  rw [coeff_sobolevHypergeometricPoly, ite_eq_left le_rfl, ascPochhammer_eval_neg_natCast_self]
  have hnum : (-1 : K) ^ n * (n ! : K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  have hden : (ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (κ + 1) ≠ 0 :=
    mul_ne_zero (ascPochhammer_eval_add_one_ne_zero hα) (ascPochhammer_eval_add_one_ne_zero hκ)
  exact div_ne_zero hnum hden

/-- Under denominator non-vanishing for all `k < n`, the natural degree of
`sobolevHypergeometricPoly K α κ n` is `n`. -/
@[simp]
theorem natDegree_sobolevHypergeometricPoly [CharZero K] {α κ : K} {n : ℕ}
    (hα : ∀ k < n, α + 1 + (k : K) ≠ 0) (hκ : ∀ k < n, κ + 1 + (k : K) ≠ 0) :
    (sobolevHypergeometricPoly K α κ n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_sobolevHypergeometricPoly hα hκ)

/-- Leading coefficient of `sobolevHypergeometricPoly K α κ n` when `α + 1 + k ≠ 0` and
`κ + 1 + k ≠ 0` for all `k < n`. -/
theorem leadingCoeff_sobolevHypergeometricPoly [CharZero K] {α κ : K} {n : ℕ}
    (hα : ∀ k < n, α + 1 + (k : K) ≠ 0) (hκ : ∀ k < n, κ + 1 + (k : K) ≠ 0) :
    (sobolevHypergeometricPoly K α κ n).leadingCoeff =
      (-1 : K) ^ n * (n ! : K) /
        ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (κ + 1)) := by
  rw [leadingCoeff, natDegree_sobolevHypergeometricPoly hα hκ,
    coeff_sobolevHypergeometricPoly, ite_eq_left le_rfl, ascPochhammer_eval_neg_natCast_self]

/-- Every Sobolev hypergeometric polynomial is nonzero (its constant term is `1`). -/
theorem sobolevHypergeometricPoly_ne_zero (α κ : K) (n : ℕ) :
    sobolevHypergeometricPoly K α κ n ≠ 0 := by
  intro h0
  have hev := eval_zero_sobolevHypergeometricPoly α κ n
  rw [h0, eval_zero] at hev
  exact zero_ne_one hev

end Degree

/-! ### Section 3: Laguerre Bridges and Real Root Properties at `κ = 0` and `α = 0` -/

section LaguerreBridge

variable {K : Type*} [Field K] [CharZero K]

private lemma factorial_mul_ringChoose_eq_ascPochhammer (r : K) (m : ℕ) :
    (m ! : K) * Ring.choose (r + m - 1) m = (ascPochhammer K m).eval r := by
  have h1 : (m ! : K) * Ring.multichoose r m = (ascPochhammer ℕ m).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r m
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma sobolev_laguerre_coeff_ratio {α : K} {n i : ℕ}
    (hα : ∀ k < n, α + 1 + (k : K) ≠ 0) (hi : i ≤ n) :
    Ring.choose (α + n) (n - i) / ((i ! : K) * Ring.choose (α + n) n) =
      (n.choose i : K) / (ascPochhammer K i).eval (α + 1) := by
  have hpoch_n : (ascPochhammer K n).eval (α + 1) ≠ 0 :=
    ascPochhammer_eval_add_one_ne_zero hα
  have hpoch_i : (ascPochhammer K i).eval (α + 1) ≠ 0 :=
    ascPochhammer_eval_add_one_ne_zero fun k hk ↦ hα k (lt_of_lt_of_le hk hi)
  have hsplit : (ascPochhammer K i).eval (α + 1) *
      (((n - i)! : K) * Ring.choose (α + n) (n - i)) = (n ! : K) * Ring.choose (α + n) n := by
    rw [show α + (n : K) = (α + 1) + n - 1 by ring,
      factorial_mul_ringChoose_eq_ascPochhammer (α + 1) n,
      show (α + 1) + n - 1 = (α + 1 + i) + ((n - i : ℕ) : K) - 1 by
        rw [Nat.cast_sub hi]; ring,
      factorial_mul_ringChoose_eq_ascPochhammer (α + 1 + i) (n - i)]
    have hmul := congrArg (eval (α + 1)) (ascPochhammer_mul K i (n - i))
    rwa [eval_mul, show (X + (i : K[X])) = (X + (i : ℕ[X])).map (algebraMap ℕ K) by simp,
      ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_natCast, Nat.add_sub_of_le hi] at hmul
  have hchoose_ne : Ring.choose (α + n) n ≠ 0 := by
    intro hz
    have h1 := factorial_mul_ringChoose_eq_ascPochhammer (α + 1) n
    rw [show α + 1 + n - 1 = α + n by ring, hz, mul_zero] at h1
    exact hpoch_n h1.symm
  have hbin : (n.choose i : K) * (i ! : K) * ((n - i)! : K) = (n ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hi_ne : (i ! : K) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hni_ne : ((n - i)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - i).factorial_ne_zero
  have hcross : Ring.choose (α + n) (n - i) * (ascPochhammer K i).eval (α + 1) =
      (i ! : K) * Ring.choose (α + n) n * (n.choose i : K) := by
    refine mul_right_cancel₀ hni_ne ?_
    calc Ring.choose (α + n) (n - i) * (ascPochhammer K i).eval (α + 1) * ((n - i)! : K)
        = (ascPochhammer K i).eval (α + 1) *
            (((n - i)! : K) * Ring.choose (α + n) (n - i)) := by ring
      _ = (n ! : K) * Ring.choose (α + n) n := hsplit
      _ = ((n.choose i : K) * (i ! : K) * ((n - i)! : K)) * Ring.choose (α + n) n := by
          rw [← hbin]
      _ = (i ! : K) * Ring.choose (α + n) n * (n.choose i : K) * ((n - i)! : K) := by ring
  rw [div_eq_div_iff (mul_ne_zero hi_ne hchoose_ne) hpoch_i]
  linear_combination hcross

/-- Laguerre bridge at `κ = 0`: when `α + 1 + k ≠ 0` for all `k < n`,
`sobolevHypergeometricPoly K α 0 n = C (Ring.choose (α + n) n)⁻¹ * genLaguerre K α n`. -/
theorem sobolevHypergeometricPoly_zero_right {α : K} {n : ℕ}
    (hα : ∀ k < n, α + 1 + (k : K) ≠ 0) :
    sobolevHypergeometricPoly K α 0 n = C (Ring.choose (α + n) n)⁻¹ * genLaguerre K α n := by
  ext i
  rw [coeff_sobolevHypergeometricPoly, coeff_C_mul, coeff_genLaguerre]
  by_cases hi : i ≤ n
  · rw [ite_eq_left hi, ite_eq_left hi, zero_add, ascPochhammer_eval_one,
      ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose]
    have hi_ne : (i ! : K) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    have hnum : (-1 : K) ^ i * ((i ! * n.choose i : ℕ) : K) /
        ((ascPochhammer K i).eval (α + 1) * (i ! : K)) =
        (-1 : K) ^ i * ((n.choose i : K) / (ascPochhammer K i).eval (α + 1)) := by
      push_cast
      rw [mul_comm (i ! : K) (n.choose i : K), ← mul_assoc,
        mul_div_mul_right _ _ hi_ne, mul_div_assoc']
    rw [hnum, ← sobolev_laguerre_coeff_ratio hα hi]
    ring
  · rw [ite_eq_right hi, ite_eq_right hi, mul_zero]

/-- Symmetric Laguerre bridge at `α = 0`: when `κ + 1 + k ≠ 0` for all `k < n`,
`sobolevHypergeometricPoly K 0 κ n = C (Ring.choose (κ + n) n)⁻¹ * genLaguerre K κ n`. -/
theorem sobolevHypergeometricPoly_zero_left {κ : K} {n : ℕ}
    (hκ : ∀ k < n, κ + 1 + (k : K) ≠ 0) :
    sobolevHypergeometricPoly K 0 κ n = C (Ring.choose (κ + n) n)⁻¹ * genLaguerre K κ n := by
  rw [sobolevHypergeometricPoly_swap]
  exact sobolevHypergeometricPoly_zero_right hκ

end LaguerreBridge

section RealLaguerreRoots

private lemma neg_one_lt_imp_add_one_add_nat_ne_zero {α : ℝ} (hα : -1 < α) (k : ℕ) :
    α + 1 + (k : ℝ) ≠ 0 := by have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith

private lemma ringChoose_add_nat_ne_zero_of_neg_one_lt {α : ℝ} (hα : -1 < α) (n : ℕ) :
    Ring.choose (α + n) n ≠ 0 := by
  intro hz
  have h1 : (n ! : ℝ) * Ring.choose (α + 1 + n - 1) n = (ascPochhammer ℝ n).eval (α + 1) := by
    have hsm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (α + 1) n
    simpa [nsmul_eq_mul, Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] using hsm
  rw [show α + 1 + n - 1 = α + n by ring, hz, mul_zero] at h1
  exact (ascPochhammer_pos n (α + 1) (by linarith)).ne' h1.symm

/-- For `-1 < α`, the roots multiset of `sobolevHypergeometricPoly ℝ α 0 n` equals that of
`genLaguerre ℝ α n`. -/
theorem roots_sobolevHypergeometricPoly_zero_right {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (sobolevHypergeometricPoly ℝ α 0 n).roots = (genLaguerre ℝ α n).roots := by
  rw [sobolevHypergeometricPoly_zero_right fun k _ ↦ neg_one_lt_imp_add_one_add_nat_ne_zero hα k]
  exact roots_C_mul _ (inv_ne_zero (ringChoose_add_nat_ne_zero_of_neg_one_lt hα n))

/-- For `-1 < κ`, the roots multiset of `sobolevHypergeometricPoly ℝ 0 κ n` equals that of
`genLaguerre ℝ κ n`. -/
theorem roots_sobolevHypergeometricPoly_zero_left {κ : ℝ} (hκ : -1 < κ) (n : ℕ) :
    (sobolevHypergeometricPoly ℝ 0 κ n).roots = (genLaguerre ℝ κ n).roots := by
  rw [sobolevHypergeometricPoly_swap]; exact roots_sobolevHypergeometricPoly_zero_right hκ n

/-- For `-1 < α`, `sobolevHypergeometricPoly ℝ α 0 n` splits over `ℝ`. -/
theorem splits_sobolevHypergeometricPoly_zero_right {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (sobolevHypergeometricPoly ℝ α 0 n).Splits := by
  rw [sobolevHypergeometricPoly_zero_right fun k _ ↦ neg_one_lt_imp_add_one_add_nat_ne_zero hα k]
  exact (splits_genLaguerre hα n).C_mul _

/-- For `-1 < κ`, `sobolevHypergeometricPoly ℝ 0 κ n` splits over `ℝ`. -/
theorem splits_sobolevHypergeometricPoly_zero_left {κ : ℝ} (hκ : -1 < κ) (n : ℕ) :
    (sobolevHypergeometricPoly ℝ 0 κ n).Splits := by
  rw [sobolevHypergeometricPoly_swap]; exact splits_sobolevHypergeometricPoly_zero_right hκ n

/-- For `-1 < α`, all roots of `sobolevHypergeometricPoly ℝ α 0 n` are simple. -/
theorem nodup_roots_sobolevHypergeometricPoly_zero_right {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (sobolevHypergeometricPoly ℝ α 0 n).roots.Nodup := by
  rw [roots_sobolevHypergeometricPoly_zero_right hα n]; exact nodup_roots_genLaguerre hα n

/-- For `-1 < κ`, all roots of `sobolevHypergeometricPoly ℝ 0 κ n` are simple. -/
theorem nodup_roots_sobolevHypergeometricPoly_zero_left {κ : ℝ} (hκ : -1 < κ) (n : ℕ) :
    (sobolevHypergeometricPoly ℝ 0 κ n).roots.Nodup := by
  rw [roots_sobolevHypergeometricPoly_zero_left hκ n]; exact nodup_roots_genLaguerre hκ n

/-- For `-1 < α`, every root of `sobolevHypergeometricPoly ℝ α 0 n` is strictly positive. -/
theorem pos_of_mem_roots_sobolevHypergeometricPoly_zero_right {α : ℝ} (hα : -1 < α) (n : ℕ)
    {x : ℝ} (hx : x ∈ (sobolevHypergeometricPoly ℝ α 0 n).roots) : 0 < x := by
  rw [roots_sobolevHypergeometricPoly_zero_right hα n] at hx
  exact pos_of_mem_roots_genLaguerre hα n hx

/-- For `-1 < κ`, every root of `sobolevHypergeometricPoly ℝ 0 κ n` is strictly positive. -/
theorem pos_of_mem_roots_sobolevHypergeometricPoly_zero_left {κ : ℝ} (hκ : -1 < κ) (n : ℕ)
    {x : ℝ} (hx : x ∈ (sobolevHypergeometricPoly ℝ 0 κ n).roots) : 0 < x := by
  rw [roots_sobolevHypergeometricPoly_zero_left hκ n] at hx
  exact pos_of_mem_roots_genLaguerre hκ n hx

/-- For `-1 < α`, `sobolevHypergeometricPoly ℝ α 0 n` has `n` real roots counted with
multiplicity. -/
theorem card_roots_sobolevHypergeometricPoly_zero_right {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (sobolevHypergeometricPoly ℝ α 0 n).roots.card = n := by
  rw [roots_sobolevHypergeometricPoly_zero_right hα n]; exact card_roots_genLaguerre hα n

/-- For `-1 < κ`, `sobolevHypergeometricPoly ℝ 0 κ n` has `n` real roots counted with
multiplicity. -/
theorem card_roots_sobolevHypergeometricPoly_zero_left {κ : ℝ} (hκ : -1 < κ) (n : ℕ) :
    (sobolevHypergeometricPoly ℝ 0 κ n).roots.card = n := by
  rw [roots_sobolevHypergeometricPoly_zero_left hκ n]; exact card_roots_genLaguerre hκ n

end RealLaguerreRoots

/-! ### Section 4: Four-Term Recurrence Coefficients -/

section RecurrenceCoefficients

variable {R : Type*} [Ring R]

/-- Recurrence coefficient `a_i = -(i + α + 1)(i + κ + 1)` multiplying `L_{i+1}`. -/
def sobolevRecA (α κ : R) (i : ℕ) : R := -(((i : R) + α + 1) * ((i : R) + κ + 1))

/-- Definitional expansion of `sobolevRecA`. -/
theorem sobolevRecA_def (α κ : R) (i : ℕ) :
    sobolevRecA α κ i = -(((i : R) + α + 1) * ((i : R) + κ + 1)) := rfl

/-- Recurrence coefficient `b_i = i(2i + α + κ + 1) + (i + α + 1)(i + κ + 1)` multiplying
`L_i`. -/
def sobolevRecB (α κ : R) (i : ℕ) : R :=
  (i : R) * (2 * (i : R) + α + κ + 1) + ((i : R) + α + 1) * ((i : R) + κ + 1)

/-- Definitional expansion of `sobolevRecB`. -/
theorem sobolevRecB_def (α κ : R) (i : ℕ) :
    sobolevRecB α κ i =
      (i : R) * (2 * (i : R) + α + κ + 1) + ((i : R) + α + 1) * ((i : R) + κ + 1) := rfl

/-- Recurrence coefficient `c_i = -i(3i + α + κ)` multiplying `L_{i-1}`. -/
def sobolevRecC (α κ : R) (i : ℕ) : R := -((i : R) * (3 * (i : R) + α + κ))

/-- Definitional expansion of `sobolevRecC`. -/
theorem sobolevRecC_def (α κ : R) (i : ℕ) :
    sobolevRecC α κ i = -((i : R) * (3 * (i : R) + α + κ)) := rfl

/-- Recurrence coefficient `d_i = (i - 1)i` multiplying `L_{i-2}`. -/
def sobolevRecD (i : ℕ) : R := ((i : R) - 1) * (i : R)

/-- Definitional expansion of `sobolevRecD`. -/
theorem sobolevRecD_def (i : ℕ) : (sobolevRecD i : R) = ((i : R) - 1) * (i : R) := rfl

/-- Recurrence coefficient `e_i = i + 1` multiplying `x * L_i`. -/
def sobolevRecE (i : ℕ) : R := (i : R) + 1

/-- Definitional expansion of `sobolevRecE`. -/
theorem sobolevRecE_def (i : ℕ) : (sobolevRecE i : R) = (i : R) + 1 := rfl

/-- Recurrence coefficient `f_i = -i` multiplying `x * L_{i-1}`. -/
def sobolevRecF (i : ℕ) : R := -(i : R)

/-- Definitional expansion of `sobolevRecF`. -/
theorem sobolevRecF_def (i : ℕ) : (sobolevRecF i : R) = -(i : R) := rfl

@[simp] theorem sobolevRecD_zero : (sobolevRecD 0 : R) = 0 := by simp [sobolevRecD_def]

@[simp] theorem sobolevRecD_one : (sobolevRecD 1 : R) = 0 := by simp [sobolevRecD_def]

@[simp] theorem sobolevRecC_zero (α κ : R) : sobolevRecC α κ 0 = 0 := by simp [sobolevRecC_def]

@[simp] theorem sobolevRecF_zero : (sobolevRecF 0 : R) = 0 := by simp [sobolevRecF_def]

/-- Constant-term balance identity `a_i + b_i + c_i + d_i = 0` over any ring `R`. -/
theorem sobolevRecA_add_sobolevRecB_add_sobolevRecC_add_sobolevRecD (α κ : R) (i : ℕ) :
    sobolevRecA α κ i + sobolevRecB α κ i + sobolevRecC α κ i + sobolevRecD i = 0 := by
  rw [sobolevRecA_def, sobolevRecB_def, sobolevRecC_def, sobolevRecD_def]
  have h1 : -(((i : R) + α + 1) * ((i : R) + κ + 1)) +
      ((i : R) * (2 * (i : R) + α + κ + 1) + ((i : R) + α + 1) * ((i : R) + κ + 1)) =
      (i : R) * (2 * (i : R) + α + κ + 1) := by
    abel
  rw [h1]
  have h2 : (i : R) * (2 * (i : R) + α + κ + 1) + -((i : R) * (3 * (i : R) + α + κ)) =
      (i : R) * (1 - (i : R)) := by
    rw [show (2 : R) * (i : R) = (i : R) + (i : R) from two_mul (i : R),
      show (3 : R) * (i : R) = (i : R) + (i : R) + (i : R) from by
        rw [show (3 : R) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]]
    simp only [mul_add, mul_sub, mul_one]
    abel
  rw [h2, sub_mul, mul_sub, mul_one, one_mul]
  abel

end RecurrenceCoefficients

/-- Over `ℝ`, if `-1 < α` and `-1 < κ`, then `sobolevRecA α κ i < 0` for all `i : ℕ`. -/
theorem sobolevRecA_neg_of_neg_one_lt {α κ : ℝ} (hα : -1 < α) (hκ : -1 < κ) (i : ℕ) :
    sobolevRecA α κ i < 0 := by
  rw [sobolevRecA_def, neg_lt_zero]
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  exact mul_pos (by linarith) (by linarith)

/-- Over `ℝ`, if `-1 < α` and `-1 < κ`, then `sobolevRecA α κ i ≠ 0` for all `i : ℕ`. -/
theorem sobolevRecA_ne_zero_of_neg_one_lt {α κ : ℝ} (hα : -1 < α) (hκ : -1 < κ) (i : ℕ) :
    sobolevRecA α κ i ≠ 0 :=
  (sobolevRecA_neg_of_neg_one_lt hα hκ i).ne

/-- Over any field `K`, `sobolevRecA α κ i ≠ 0` iff `α + 1 + i ≠ 0` and `κ + 1 + i ≠ 0`. -/
theorem sobolevRecA_ne_zero_iff {K : Type*} [Field K] (α κ : K) (i : ℕ) :
    sobolevRecA α κ i ≠ 0 ↔ α + 1 + (i : K) ≠ 0 ∧ κ + 1 + (i : K) ≠ 0 := by
  rw [sobolevRecA_def, ne_eq, neg_eq_zero, mul_eq_zero, not_or]
  simp only [show (i : K) + α + 1 = α + 1 + (i : K) by ring,
    show (i : K) + κ + 1 = κ + 1 + (i : K) by ring]

/-! ### Section 5: Four-Term Recurrence Relation and Uniqueness -/

section FourTermRecurrence

private lemma ascPochhammer_succ_eval_left {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    (ascPochhammer R (n + 1)).eval t = t * (ascPochhammer R n).eval (t + 1) := by
  rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]

private lemma sobolev_fourTerm_pochhammer_id {K : Type*} [Field K] (α κ : K) (i m : ℕ) :
    (sobolevRecE i * (ascPochhammer K m).eval (-(i : K)) +
        sobolevRecF i * (ascPochhammer K m).eval (-(i : K) + 1)) *
      ((α + 1 + (m : K)) * (κ + 1 + (m : K))) =
      sobolevRecA α κ i * (ascPochhammer K (m + 1)).eval (-(i : K) - 1) +
        sobolevRecB α κ i * (ascPochhammer K (m + 1)).eval (-(i : K)) +
        sobolevRecC α κ i * (ascPochhammer K (m + 1)).eval (-(i : K) + 1) +
        sobolevRecD i * (ascPochhammer K (m + 1)).eval (-(i : K) + 2) := by
  rw [sobolevRecA_def, sobolevRecB_def, sobolevRecC_def, sobolevRecD_def,
    sobolevRecE_def, sobolevRecF_def]
  cases m with
  | zero =>
    simp only [ascPochhammer_zero, eval_one, Nat.cast_zero, add_zero, zero_add,
      ascPochhammer_one, eval_X]
    ring
  | succ r =>
    set t : K := -(i : K)
    set H : K := (ascPochhammer K r).eval (t + 1)
    have hp1 : (ascPochhammer K (r + 1)).eval t = t * H := ascPochhammer_succ_eval_left r t
    have hp2 : (ascPochhammer K (r + 1)).eval (t + 1) = H * (t + 1 + (r : K)) :=
      ascPochhammer_succ_eval r (t + 1)
    have hp3 : (ascPochhammer K (r + 2)).eval (t - 1) = (t - 1) * t * H := by
      rw [ascPochhammer_succ_eval_left, sub_add_cancel, hp1]; ring
    have hp4 : (ascPochhammer K (r + 2)).eval t = t * H * (t + 1 + (r : K)) := by
      rw [ascPochhammer_succ_eval_left, hp2]; ring
    have hp5 : (ascPochhammer K (r + 2)).eval (t + 1) =
        H * (t + 1 + (r : K)) * (t + 1 + ((r + 1 : ℕ) : K)) := by
      rw [ascPochhammer_succ_eval, hp2]
    have hp6 : ((i : K) - 1) * (i : K) * (ascPochhammer K (r + 1 + 1)).eval (t + 2) =
        t * H * (t + 1 + (r : K)) * (t + 1 + ((r + 1 : ℕ) : K)) *
          (t + 1 + ((r + 2 : ℕ) : K)) := by
      have hfac : ((i : K) - 1) * (i : K) = t * (t + 1) := by dsimp only [t]; ring
      have hstep : (t + 1) * (ascPochhammer K (r + 1 + 1)).eval (t + 2) =
          (ascPochhammer K (r + 3)).eval (t + 1) := by
        rw [ascPochhammer_succ_eval_left (r + 2) (t + 1), show t + 1 + 1 = t + 2 by ring]
      rw [hfac, mul_assoc t (t + 1) _, hstep, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
        hp2]
      ring
    rw [hp1, hp2, hp3, hp4, hp5, hp6]; dsimp only [t]; push_cast; ring

private lemma ascPochhammer_eval_den_ne_zero {K : Type*} [Field K] {α κ : K} {m i : ℕ}
    (hm : m ≤ i) (h : ∀ k ≤ i, α + 1 + (k : K) ≠ 0 ∧ κ + 1 + (k : K) ≠ 0) :
    (ascPochhammer K m).eval (α + 1) * (ascPochhammer K m).eval (κ + 1) ≠ 0 :=
  mul_ne_zero
    (ascPochhammer_eval_add_one_ne_zero fun k hk ↦ (h k (le_trans hk.le hm)).1)
    (ascPochhammer_eval_add_one_ne_zero fun k hk ↦ (h k (le_trans hk.le hm)).2)

private lemma sobolevHypergeometricPoly_fourTerm_coeff_zero {K : Type*} [Field K]
    (α κ : K) (i : ℕ) :
    let L : ℤ → K[X] := fun k ↦ if 0 ≤ k then sobolevHypergeometricPoly K α κ k.toNat else 0
    (X * (C (sobolevRecE i) * L i + C (sobolevRecF i) * L ((i : ℤ) - 1))).coeff 0 =
      (C (sobolevRecA α κ i) * L ((i : ℤ) + 1) + C (sobolevRecB α κ i) * L i +
        C (sobolevRecC α κ i) * L ((i : ℤ) - 1) + C (sobolevRecD i) * L ((i : ℤ) - 2)).coeff 0 := by
  intro L
  rw [coeff_X_mul_zero]
  simp only [coeff_add, coeff_C_mul]
  have hc0 : ∀ k : ℕ, (sobolevHypergeometricPoly K α κ k).coeff 0 = 1 := fun k ↦ by
    rw [coeff_zero_eq_eval_zero, eval_zero_sobolevHypergeometricPoly]
  rcases i with _ | _ | k
  · dsimp only [L]
    rw [Nat.cast_zero, zero_add, ite_eq_left (by decide), ite_eq_left (by decide),
      zero_sub, ite_eq_right (by decide), ite_eq_right (by decide), hc0, hc0]
    simp [sobolevRecA_def, sobolevRecB_def]
  · dsimp only [L]
    rw [Nat.cast_one, ite_eq_left (by decide), ite_eq_left (by decide),
      sub_self, ite_eq_left (by decide), ite_eq_right (by decide),
      hc0, hc0, hc0, coeff_zero]
    simp only [mul_zero, add_zero, mul_one]
    have hsum := sobolevRecA_add_sobolevRecB_add_sobolevRecC_add_sobolevRecD α κ 1
    rw [sobolevRecD_one, add_zero] at hsum
    exact hsum.symm
  · have hk1 : (0 : ℤ) ≤ (k + 2 : ℕ) + 1 := by omega
    have hk0 : (0 : ℤ) ≤ (k + 2 : ℕ) := by omega
    have hkm1 : (0 : ℤ) ≤ ((k + 2 : ℕ) : ℤ) - 1 := by omega
    have hkm2 : (0 : ℤ) ≤ ((k + 2 : ℕ) : ℤ) - 2 := by omega
    dsimp only [L]
    rw [ite_eq_left hk1, ite_eq_left hk0, ite_eq_left hkm1, ite_eq_left hkm2,
      hc0, hc0, hc0, hc0, mul_one, mul_one, mul_one, mul_one]
    exact (sobolevRecA_add_sobolevRecB_add_sobolevRecC_add_sobolevRecD α κ (k + 2)).symm

/-- **Four-term recurrence relation** for `sobolevHypergeometricPoly K α κ`:
for `i : ℕ`, letting `L k := sobolevHypergeometricPoly K α κ k.toNat` for `0 ≤ k` and `0` for
`k < 0`, under denominator non-vanishing `α + 1 + k ≠ 0` and `κ + 1 + k ≠ 0` for all `k ≤ i`,
`X * (e_i L_i + f_i L_{i-1}) = a_i L_{i+1} + b_i L_i + c_i L_{i-1} + d_i L_{i-2}`. -/
theorem sobolevHypergeometricPoly_fourTerm {K : Type*} [Field K]
    {α κ : K} {i : ℕ} (h : ∀ k ≤ i, α + 1 + (k : K) ≠ 0 ∧ κ + 1 + (k : K) ≠ 0) :
    let L : ℤ → K[X] := fun k ↦ if 0 ≤ k then sobolevHypergeometricPoly K α κ k.toNat else 0
    X * (C (sobolevRecE i) * L i + C (sobolevRecF i) * L ((i : ℤ) - 1)) =
      C (sobolevRecA α κ i) * L ((i : ℤ) + 1) + C (sobolevRecB α κ i) * L i +
        C (sobolevRecC α κ i) * L ((i : ℤ) - 1) + C (sobolevRecD i) * L ((i : ℤ) - 2) := by
  intro L
  ext j
  cases j with
  | zero => exact sobolevHypergeometricPoly_fourTerm_coeff_zero α κ i
  | succ m =>
    rw [coeff_X_mul]
    simp only [coeff_add, coeff_C_mul]
    by_cases hm : i < m
    · have hcL : ∀ (k : ℤ) (r : ℕ), k < (r : ℤ) → (L k).coeff r = 0 := fun k r hkr ↦ by
        dsimp only [L]
        split_ifs with hk0
        · exact coeff_sobolevHypergeometricPoly_of_lt α κ (by omega)
        · simp
      rw [hcL i m (by omega), hcL ((i : ℤ) - 1) m (by omega),
        hcL ((i : ℤ) + 1) (m + 1) (by omega), hcL i (m + 1) (by omega),
        hcL ((i : ℤ) - 1) (m + 1) (by omega), hcL ((i : ℤ) - 2) (m + 1) (by omega)]
      simp
    · have hmi : m ≤ i := Nat.le_of_not_lt hm
      set Dm : K := (ascPochhammer K m).eval (α + 1) * (ascPochhammer K m).eval (κ + 1)
      set Pm : K := (α + 1 + (m : K)) * (κ + 1 + (m : K))
      have hden_m : Dm ≠ 0 := ascPochhammer_eval_den_ne_zero hmi h
      have hPm : Pm ≠ 0 := mul_ne_zero (h m hmi).1 (h m hmi).2
      have hden_m1 :
          (ascPochhammer K (m + 1)).eval (α + 1) * (ascPochhammer K (m + 1)).eval (κ + 1) =
          Dm * Pm := by
        dsimp only [Dm, Pm]; rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]; ring
      have hL_nonneg : ∀ (k : ℕ) (r : ℕ), (L k).coeff r =
          (ascPochhammer K r).eval (-(k : K)) /
            ((ascPochhammer K r).eval (α + 1) * (ascPochhammer K r).eval (κ + 1)) := by
        intro k r; dsimp only [L]
        rw [ite_eq_left (Int.natCast_nonneg k), Int.toNat_natCast,
          coeff_sobolevHypergeometricPoly_eq]
      have hLi_m : (L i).coeff m = (ascPochhammer K m).eval (-(i : K)) / Dm := hL_nonneg i m
      have hLi1_m1 : (L ((i : ℤ) + 1)).coeff (m + 1) =
          (ascPochhammer K (m + 1)).eval (-(i : K) - 1) / (Dm * Pm) := by
        rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by push_cast; rfl, hL_nonneg (i + 1) (m + 1),
          hden_m1]
        congr 2; push_cast; ring
      have hLi_m1 : (L i).coeff (m + 1) =
          (ascPochhammer K (m + 1)).eval (-(i : K)) / (Dm * Pm) := by
        rw [hL_nonneg i (m + 1), hden_m1]
      have hLim1_m : sobolevRecF i * (L ((i : ℤ) - 1)).coeff m =
          sobolevRecF i * ((ascPochhammer K m).eval (-(i : K) + 1) / Dm) := by
        rcases i with _ | k
        · simp [sobolevRecF_zero]
        · rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring, hL_nonneg k m]
          congr 3; push_cast; ring
      have hLim1_m1 : sobolevRecC α κ i * (L ((i : ℤ) - 1)).coeff (m + 1) =
          sobolevRecC α κ i * ((ascPochhammer K (m + 1)).eval (-(i : K) + 1) / (Dm * Pm)) := by
        rcases i with _ | k
        · simp [sobolevRecC_zero]
        · rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring,
            hL_nonneg k (m + 1), hden_m1]
          congr 3; push_cast; ring
      have hLim2_m1 : sobolevRecD i * (L ((i : ℤ) - 2)).coeff (m + 1) =
          sobolevRecD i * ((ascPochhammer K (m + 1)).eval (-(i : K) + 2) / (Dm * Pm)) := by
        rcases i with _ | _ | k
        · simp [sobolevRecD_zero]
        · simp [sobolevRecD_one]
        · rw [show ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) by push_cast; ring,
            hL_nonneg k (m + 1), hden_m1]
          congr 3; push_cast; ring
      rw [hLi_m, hLim1_m, hLi1_m1, hLi_m1, hLim1_m1, hLim2_m1]
      have hid := sobolev_fourTerm_pochhammer_id α κ i m
      field_simp [hden_m, hPm]
      linear_combination hid

/-- Scaled four-term recurrence relation for `k ↦ C η * sobolevHypergeometricPoly K α κ k`. -/
theorem C_mul_sobolevHypergeometricPoly_fourTerm {K : Type*} [Field K]
    {α κ : K} (η : K) {i : ℕ}
    (h : ∀ k ≤ i, α + 1 + (k : K) ≠ 0 ∧ κ + 1 + (k : K) ≠ 0) :
    let L : ℤ → K[X] := fun k ↦
      if 0 ≤ k then C η * sobolevHypergeometricPoly K α κ k.toNat else 0
    X * (C (sobolevRecE i) * L i + C (sobolevRecF i) * L ((i : ℤ) - 1)) =
      C (sobolevRecA α κ i) * L ((i : ℤ) + 1) + C (sobolevRecB α κ i) * L i +
        C (sobolevRecC α κ i) * L ((i : ℤ) - 1) + C (sobolevRecD i) * L ((i : ℤ) - 2) := by
  intro L
  have hrec := sobolevHypergeometricPoly_fourTerm h
  dsimp only at hrec
  have hL : ∀ k : ℤ, L k =
      C η * (if 0 ≤ k then sobolevHypergeometricPoly K α κ k.toNat else 0) := fun k ↦ by
    dsimp only [L]; split_ifs <;> simp
  simp_rw [hL]
  linear_combination C η * hrec

private noncomputable def sobolevRecTriple {K : Type*} [Field K] (α κ η : K) :
    ℕ → K[X] × K[X] × K[X] :=
  Nat.rec (0, 0, C η) fun n t ↦
    let pNext := C (sobolevRecA α κ n)⁻¹ *
      (X * (C (sobolevRecE n) * t.2.2 + C (sobolevRecF n) * t.2.1) -
        C (sobolevRecB α κ n) * t.2.2 - C (sobolevRecC α κ n) * t.2.1 -
        C (sobolevRecD n) * t.1)
    (t.2.1, t.2.2, pNext)

/-- Canonical sequence `ℤ → K[X]` generated by the four-term recurrence with initial values
`u(-2) = 0`, `u(-1) = 0`, and `u(0) = C η`. -/
noncomputable def sobolevRecSeq (K : Type*) [Field K]
    (α κ η : K) (k : ℤ) : K[X] :=
  if 0 ≤ k then
    (Nat.rec (motive := fun _ ↦ K[X] × K[X] × K[X]) (0, 0, C η)
      (fun n t ↦
        let pNext := C (sobolevRecA α κ n)⁻¹ *
          (X * (C (sobolevRecE n) * t.2.2 + C (sobolevRecF n) * t.2.1) -
            C (sobolevRecB α κ n) * t.2.2 - C (sobolevRecC α κ n) * t.2.1 -
            C (sobolevRecD n) * t.1)
        (t.2.1, t.2.2, pNext)) k.toNat).2.2
  else 0

private lemma sobolevRecSeq_eq_triple {K : Type*} [Field K]
    (α κ η : K) (n : ℕ) :
    sobolevRecSeq K α κ η n = (sobolevRecTriple α κ η n).2.2 := by
  dsimp only [sobolevRecSeq, sobolevRecTriple]
  rw [ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]

/-- At `k = -2`, `sobolevRecSeq K α κ η (-2) = 0`. -/
@[simp] theorem sobolevRecSeq_neg_two {K : Type*} [Field K] (α κ η : K) :
    sobolevRecSeq K α κ η (-2) = 0 := by simp [sobolevRecSeq]

/-- At `k = -1`, `sobolevRecSeq K α κ η (-1) = 0`. -/
@[simp] theorem sobolevRecSeq_neg_one {K : Type*} [Field K] (α κ η : K) :
    sobolevRecSeq K α κ η (-1) = 0 := by simp [sobolevRecSeq]

/-- At `k = 0`, `sobolevRecSeq K α κ η 0 = C η`. -/
@[simp] theorem sobolevRecSeq_zero {K : Type*} [Field K] (α κ η : K) :
    sobolevRecSeq K α κ η 0 = C η := by simp [sobolevRecSeq]

private lemma sobolevRecTriple_succ {K : Type*} [Field K] (α κ η : K) (n : ℕ) :
    sobolevRecTriple α κ η (n + 1) =
      let t := sobolevRecTriple α κ η n
      let pNext := C (sobolevRecA α κ n)⁻¹ *
        (X * (C (sobolevRecE n) * t.2.2 + C (sobolevRecF n) * t.2.1) -
          C (sobolevRecB α κ n) * t.2.2 - C (sobolevRecC α κ n) * t.2.1 -
          C (sobolevRecD n) * t.1)
      (t.2.1, t.2.2, pNext) :=
  rfl

private lemma sobolevRecTriple_fst_snd {K : Type*} [Field K]
    (α κ η : K) (i : ℕ) :
    (sobolevRecTriple α κ η i).1 = sobolevRecSeq K α κ η ((i : ℤ) - 2) ∧
      (sobolevRecTriple α κ η i).2.1 = sobolevRecSeq K α κ η ((i : ℤ) - 1) ∧
      (sobolevRecTriple α κ η i).2.2 = sobolevRecSeq K α κ η i := by
  induction i with
  | zero =>
    simp [sobolevRecTriple, sobolevRecSeq]
  | succ n ih =>
    have h1 : (sobolevRecTriple α κ η (n + 1)).1 = sobolevRecSeq K α κ η ((n : ℤ) - 1) := by
      simpa [sobolevRecTriple_succ] using ih.2.1
    have h2 : (sobolevRecTriple α κ η (n + 1)).2.1 = sobolevRecSeq K α κ η n := by
      simpa [sobolevRecTriple_succ] using ih.2.2
    have h3 : (sobolevRecTriple α κ η (n + 1)).2.2 = sobolevRecSeq K α κ η (n + 1) :=
      (sobolevRecSeq_eq_triple α κ η (n + 1)).symm
    refine ⟨?_, ?_, ?_⟩
    · convert h1 using 2; push_cast; ring
    · convert h2 using 2; push_cast; ring
    · convert h3 using 2; push_cast; rfl

/-- Four-term recurrence satisfied by `sobolevRecSeq K α κ η` at every `i : ℕ` for which
`sobolevRecA α κ i ≠ 0`. -/
theorem sobolevRecSeq_fourTerm {K : Type*} [Field K]
    (α κ η : K) {i : ℕ} (ha : sobolevRecA α κ i ≠ 0) :
    X * (C (sobolevRecE i) * sobolevRecSeq K α κ η i +
        C (sobolevRecF i) * sobolevRecSeq K α κ η ((i : ℤ) - 1)) =
      C (sobolevRecA α κ i) * sobolevRecSeq K α κ η ((i : ℤ) + 1) +
        C (sobolevRecB α κ i) * sobolevRecSeq K α κ η i +
        C (sobolevRecC α κ i) * sobolevRecSeq K α κ η ((i : ℤ) - 1) +
        C (sobolevRecD i) * sobolevRecSeq K α κ η ((i : ℤ) - 2) := by
  have htrip := sobolevRecTriple_fst_snd (K := K) α κ η i
  have hnext : sobolevRecSeq K α κ η ((i : ℤ) + 1) =
      (sobolevRecTriple α κ η (i + 1)).2.2 := by
    rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by push_cast; rfl]
    exact sobolevRecSeq_eq_triple α κ η (i + 1)
  rw [hnext, sobolevRecTriple_succ, ← htrip.1, ← htrip.2.1, ← htrip.2.2]
  dsimp only
  have hinv : C (sobolevRecA α κ i) * C (sobolevRecA α κ i)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  rw [← mul_assoc, hinv, one_mul]
  ring

/-- Any sequence `u : ℤ → K[X]` matching the initial values `u(-2) = 0`, `u(-1) = 0`,
`u(0) = C η` and satisfying the four-term recurrence for all `i < n` (where
`sobolevRecA α κ i ≠ 0`) agrees with `sobolevRecSeq K α κ η` at `n`. -/
theorem eq_of_fourTerm_recurrence {K : Type*} [Field K]
    {α κ η : K} {u : ℤ → K[X]} {n : ℕ}
    (hA : ∀ i < n, sobolevRecA α κ i ≠ 0)
    (hneg2 : u (-2) = 0) (hneg1 : u (-1) = 0) (hzero : u 0 = C η)
    (hrec : ∀ i < n,
      X * (C (sobolevRecE i) * u i + C (sobolevRecF i) * u ((i : ℤ) - 1)) =
        C (sobolevRecA α κ i) * u ((i : ℤ) + 1) + C (sobolevRecB α κ i) * u i +
          C (sobolevRecC α κ i) * u ((i : ℤ) - 1) + C (sobolevRecD i) * u ((i : ℤ) - 2)) :
    u (n : ℤ) = sobolevRecSeq K α κ η (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · simpa [sobolevRecSeq_zero] using hzero
    · have hum : u (m : ℤ) = sobolevRecSeq K α κ η (m : ℤ) :=
        ih m (Nat.lt_succ_self m) (fun i hi ↦ hA i (lt_trans hi (Nat.lt_succ_self m)))
          (fun i hi ↦ hrec i (lt_trans hi (Nat.lt_succ_self m)))
      have hum1 : u ((m : ℤ) - 1) = sobolevRecSeq K α κ η ((m : ℤ) - 1) := by
        rcases m with _ | k
        · simpa [sobolevRecSeq_neg_one] using hneg1
        · have heq : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
          rw [heq]
          exact ih k (by omega) (fun i hi ↦ hA i (by omega)) (fun i hi ↦ hrec i (by omega))
      have hum2 : u ((m : ℤ) - 2) = sobolevRecSeq K α κ η ((m : ℤ) - 2) := by
        rcases m with _ | _ | k
        · simpa [sobolevRecSeq_neg_two] using hneg2
        · have heq : ((1 : ℕ) : ℤ) - 2 = -1 := by decide
          rw [heq]
          simpa [sobolevRecSeq_neg_one] using hneg1
        · have heq : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by push_cast; ring
          rw [heq]
          exact ih k (by omega) (fun i hi ↦ hA i (by omega)) (fun i hi ↦ hrec i (by omega))
      have hAm : sobolevRecA α κ m ≠ 0 := hA m (Nat.lt_succ_self m)
      have hu_m := hrec m (Nat.lt_succ_self m)
      have hs_m := sobolevRecSeq_fourTerm (K := K) α κ η hAm
      have hmul : C (sobolevRecA α κ m) *
          (u ((m : ℤ) + 1) - sobolevRecSeq K α κ η ((m : ℤ) + 1)) = 0 := by
        rw [hum, hum1, hum2] at hu_m
        linear_combination -hu_m + hs_m
      have hC_ne : C (sobolevRecA α κ m) ≠ 0 := C_ne_zero.mpr hAm
      have hnext : u ((m : ℤ) + 1) = sobolevRecSeq K α κ η ((m : ℤ) + 1) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hC_ne)
      simpa [Nat.cast_add, Nat.cast_one] using hnext

/-- Identification of the recurrence sequence with the scaled Sobolev hypergeometric polynomial:
when `α + 1 + k ≠ 0` and `κ + 1 + k ≠ 0` for all `k < n`,
`sobolevRecSeq K α κ η n = C η * sobolevHypergeometricPoly K α κ n`. -/
theorem sobolevRecSeq_eq_C_mul_sobolevHypergeometricPoly {K : Type*} [Field K]
    (α κ η : K) {n : ℕ}
    (h : ∀ k < n, α + 1 + (k : K) ≠ 0 ∧ κ + 1 + (k : K) ≠ 0) :
    sobolevRecSeq K α κ η n = C η * sobolevHypergeometricPoly K α κ n := by
  let L : ℤ → K[X] := fun k ↦
    if 0 ≤ k then C η * sobolevHypergeometricPoly K α κ k.toNat else 0
  have heq : L (n : ℤ) = sobolevRecSeq K α κ η (n : ℤ) := by
    refine eq_of_fourTerm_recurrence (u := L) (n := n) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      exact (sobolevRecA_ne_zero_iff α κ i).mpr (h i hi)
    · simp [L]
    · simp [L]
    · simp [L]
    · intro i hi
      exact C_mul_sobolevHypergeometricPoly_fourTerm η fun k hk ↦ h k (lt_of_le_of_lt hk hi)
  have hn : L (n : ℤ) = C η * sobolevHypergeometricPoly K α κ n := by simp [L]
  exact heq.symm.trans hn

private lemma sobolevRecTriple_eq_C_mul {K : Type*} [Field K] (α κ η : K) (n : ℕ) :
    sobolevRecTriple α κ η n =
      (C η * (sobolevRecTriple α κ 1 n).1,
       C η * (sobolevRecTriple α κ 1 n).2.1,
       C η * (sobolevRecTriple α κ 1 n).2.2) := by
  induction n with
  | zero => simp [sobolevRecTriple]
  | succ m ih =>
    rw [sobolevRecTriple_succ, sobolevRecTriple_succ α κ 1 m, ih]
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    dsimp only; ring

/-- Unconditional scaling property of `sobolevRecSeq`:
`sobolevRecSeq K α κ η k = C η * sobolevRecSeq K α κ 1 k`. -/
theorem sobolevRecSeq_eq_C_mul {K : Type*} [Field K] (α κ η : K) (k : ℤ) :
    sobolevRecSeq K α κ η k = C η * sobolevRecSeq K α κ 1 k := by
  dsimp only [sobolevRecSeq]
  split_ifs with hk
  · exact congrArg (fun t ↦ t.2.2) (sobolevRecTriple_eq_C_mul α κ η k.toNat)
  · simp

/-- Scaling root invariance: for any nonzero scalings `η₁ ≠ 0` and `η₂ ≠ 0`, the polynomials
`sobolevRecSeq K α κ η₁ k` and `sobolevRecSeq K α κ η₂ k` have identical root multisets. -/
theorem roots_sobolevRecSeq_eq {K : Type*} [Field K]
    (α κ : K) {η₁ η₂ : K} (hη₁ : η₁ ≠ 0) (hη₂ : η₂ ≠ 0) (k : ℤ) :
    (sobolevRecSeq K α κ η₁ k).roots = (sobolevRecSeq K α κ η₂ k).roots := by
  rw [sobolevRecSeq_eq_C_mul α κ η₁ k, sobolevRecSeq_eq_C_mul α κ η₂ k,
    roots_C_mul _ hη₁, roots_C_mul _ hη₂]

/-- Under nonzero `η` and non-vanishing denominators for `k < n`, the roots of
`sobolevRecSeq K α κ η n` coincide with those of `sobolevHypergeometricPoly K α κ n`. -/
theorem roots_sobolevRecSeq_eq_sobolevHypergeometricPoly {K : Type*} [Field K]
    {α κ η : K} (hη : η ≠ 0) {n : ℕ}
    (h : ∀ k < n, α + 1 + (k : K) ≠ 0 ∧ κ + 1 + (k : K) ≠ 0) :
    (sobolevRecSeq K α κ η n).roots = (sobolevHypergeometricPoly K α κ n).roots := by
  rw [sobolevRecSeq_eq_C_mul_sobolevHypergeometricPoly α κ η h, roots_C_mul _ hη]

/-! ### Section 6: Non-Vacuity Witnesses -/

/-- Non-vacuity witness at `n = 2`, `α = 1`, `κ = 1` over `ℚ` and `ℝ`:
explicit quadratic polynomial `1 - (1 / 2) * X + (1 / 18) * X ^ 2`, exact `natDegree = 2`,
strictly negative leading recurrence coefficient `a₁ = -9`, and agreement with the scaled
recurrence sequence at `η = 3`. -/
theorem sobolevHypergeometricPoly_witness_two :
    sobolevHypergeometricPoly ℚ 1 1 2 =
        1 - C (1 / 2 : ℚ) * X + C (1 / 18 : ℚ) * X ^ 2 ∧
      (sobolevHypergeometricPoly ℝ 1 1 2).natDegree = 2 ∧
      sobolevRecA (1 : ℝ) 1 1 < 0 ∧
      sobolevRecSeq ℝ 1 1 3 2 = C 3 * sobolevHypergeometricPoly ℝ 1 1 2 := by
  have hrat : sobolevHypergeometricPoly ℚ 1 1 2 =
      1 - C (1 / 2 : ℚ) * X + C (1 / 18 : ℚ) * X ^ 2 := by
    rw [sobolevHypergeometricPoly_def, sum_range_succ, sum_range_succ, sum_range_one]
    simp only [Nat.cast_ofNat, ascPochhammer_zero, eval_one, mul_one, div_one, pow_zero, map_one,
      ascPochhammer_one, eval_X, pow_one, ascPochhammer_succ_eval, Nat.cast_one]
    norm_num; ring
  have hreal_nonvan : ∀ k : ℕ, k < 2 → (1 : ℝ) + 1 + (k : ℝ) ≠ 0 := fun k hk ↦ by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  refine ⟨hrat, natDegree_sobolevHypergeometricPoly hreal_nonvan hreal_nonvan,
    sobolevRecA_neg_of_neg_one_lt (by norm_num) (by norm_num) 1,
    sobolevRecSeq_eq_C_mul_sobolevHypergeometricPoly 1 1 3 fun k hk ↦
      ⟨hreal_nonvan k hk, hreal_nonvan k hk⟩⟩

end FourTermRecurrence

end Papers.«arxiv_2503_20567»

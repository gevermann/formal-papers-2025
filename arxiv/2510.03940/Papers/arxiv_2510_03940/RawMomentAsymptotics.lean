module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doron Zeilberger, "Every Fifth Real Number
   is Evil", arXiv:2510.03940, https://arxiv.org/abs/2510.03940. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2510_03940.EvilLocation

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Raw Moment Generating Functions and Asymptotics

This module establishes the rational generating series for `rawMomentSum b hb i n`, proves
exponential coefficient decay of `Ring.inverse (quotDenomPoly b : ℝ⟦X⟧)` on an open disc `R > 1`
under standard Lean axioms, and derives explicit asymptotic polynomials `rawMomentPoly b i n`
with `O(α^n)` error (`0 < α < 1`) for `evilProb b hb n` and conditional moments (`i = 0..5`).

## Main declarations

* `Papers.«arxiv-2510.03940».quotDenomPoly`,
  `Papers.«arxiv-2510.03940».one_sub_X_mul_quotDenomPoly`,
  `Papers.«arxiv-2510.03940».norm_gt_one_of_mem_roots_quotDenomPoly`,
  `Papers.«arxiv-2510.03940».exists_onOpenDisc_inverse_quotDenomPoly`: factorization of
  `reducedDenomPoly b = (1 - X) * quotDenomPoly b` and disc of convergence `R > 1` for `W_b(X)⁻¹`.
* `Papers.«arxiv-2510.03940».eulerNumerPoly`, `Papers.«arxiv-2510.03940».rawMomentNumerPoly`,
  `Papers.«arxiv-2510.03940».one_sub_X_pow_mul_quotDenomPoly_pow_mul_rawMomentSeries`,
  `Papers.«arxiv-2510.03940».rawMomentSeries_eq_binom_mul`: rational generating series
  `(1 - X)^(i + 1) W_b(X)^(i + 1) M_{b,i}(X) = rawMomentNumerPoly b i`.
* `Papers.«arxiv-2510.03940».exists_coeff_binom_mul_poly_div_quotDenomPoly_pow_asymptotic`,
  `Papers.«arxiv-2510.03940».evilProb_asymptotic`: polynomial-part extraction and exponential
  convergence `a_b(n) = 2 / b + O(α^n)`.
* `Papers.«arxiv-2510.03940».rawMomentPoly`, `Papers.«arxiv-2510.03940».rawMomentSum_asymptotic`,
  `Papers.«arxiv-2510.03940».moment_seqEvilLocReal_asymptotic`,
  `Papers.«arxiv-2510.03940».moment_evilLocReal_ico1_asymptotic`,
  `Papers.«arxiv-2510.03940».moment_evilLocReal_ico01_asymptotic`: asymptotic formulas up to
  `O(α^n)` for conditional raw moments of orders `i = 0, 1, 2, 3, 4, 5`.

## Source correspondence

* `hodes.tex` (`arXiv:2510.03940v1`):
  - Denominator factorization `(1 - x)^(i+1) Q(x)` with roots `|ζ| > 1` and partial-fraction
    asymptotic extraction (lines 163-166):
    `one_sub_X_pow_mul_quotDenomPoly_pow_mul_rawMomentSeries`,
    `norm_gt_one_of_mem_roots_quotDenomPoly`, `exists_onOpenDisc_inverse_quotDenomPoly`,
    `exists_coeff_binom_mul_poly_div_quotDenomPoly_pow_asymptotic`.
  - Raw moment asymptotics underlying Theorem 3 (lines 166-220): `evilProb_asymptotic`,
    `rawMomentPoly`, `moment_evilLocReal_ico1_asymptotic`, `moment_evilLocReal_ico01_asymptotic`.

## Formalization notes

None in the sections formalized in this module.
-/

public section

namespace Papers.arxiv_2510_03940

open MeasureTheory ProbabilityTheory Filter Polynomial
open scoped BigOperators ENNReal NNReal PowerSeries ProbabilityTheory Topology

private lemma ringInverse_eq_of_mul_eq_one {R : Type*} [CommRing R] {u v : R} (h : u * v = 1) :
    IsUnit u ∧ Ring.inverse u = v := by
  have hu : IsUnit u := isUnit_iff_exists_inv.mpr ⟨v, h⟩
  refine ⟨hu, ?_⟩
  calc
    Ring.inverse u = v * (u * Ring.inverse u) := by rw [← mul_assoc, mul_comm v u, h, one_mul]
    _ = v := by rw [Ring.mul_inverse_cancel _ hu, mul_one]

private lemma coe_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    ((∑ x ∈ s, f x : ℝ[X]) : ℝ⟦X⟧) = ∑ x ∈ s, (f x : ℝ⟦X⟧) := by
  ext k; simp [Polynomial.coeff_coe]

private lemma cast_sub_one_ne_zero {b : ℕ} (hb : 1 < b) : (b : ℝ) - 1 ≠ 0 := by
  have h : ((b - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rwa [Nat.cast_sub hb.le, Nat.cast_one] at h

/-! ### 1. Quotient denominator polynomial `quotDenomPoly` (`W_b(X)`) -/

/-- Quotient denominator polynomial `W_b(X) := ∑_{j=0}^{b-2} (b - 1 - j) X^j` obtained by
factoring `1 - X` out of `reducedDenomPoly b`. -/
noncomputable def quotDenomPoly (b : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (b - 1), C ((b - 1 - j : ℕ) : ℝ) * X ^ j

/-- Definitional expansion of `quotDenomPoly`. -/
theorem quotDenomPoly_def (b : ℕ) :
    quotDenomPoly b = ∑ j ∈ Finset.range (b - 1), C ((b - 1 - j : ℕ) : ℝ) * X ^ j := (rfl)

private noncomputable def quotAux (m : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range m, C ((m - j : ℕ) : ℝ) * X ^ j

private lemma quotAux_succ (m : ℕ) :
    quotAux (m + 1) = quotAux m + ∑ j ∈ Finset.range (m + 1), X ^ j := by
  simp only [quotAux, Finset.sum_range_succ _ m, show m + 1 - m = 1 by omega, Nat.cast_one,
    map_one, one_mul]
  rw [← add_assoc, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have : j < m := Finset.mem_range.mp hj
  rw [show m + 1 - j = (m - j) + 1 by omega, Nat.cast_add, Nat.cast_one, map_add, map_one,
    add_mul, one_mul]

/-- Polynomial factorization `(1 - X) * quotDenomPoly b = reducedDenomPoly b` for `1 ≤ b`. -/
theorem one_sub_X_mul_quotDenomPoly {b : ℕ} (hb : 1 ≤ b) :
    (1 - X) * quotDenomPoly b = reducedDenomPoly b := by
  have haux : ∀ m, (1 - X) * quotAux m = C (m : ℝ) - ∑ d ∈ Finset.Ico 1 (m + 1), X ^ d := by
    intro m
    induction m with
    | zero => simp [quotAux]
    | succ m ih =>
      rw [quotAux_succ, mul_add, ih, one_sub_X_mul_sum_range (m + 1),
        Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), Nat.cast_add, Nat.cast_one, map_add,
        map_one]
      ring
  change (1 - X) * quotAux (b - 1) = reducedDenomPoly b
  rw [haux, Nat.sub_add_cancel hb, reducedDenomPoly_def]

/-- Evaluation of `quotDenomPoly b` at `1 : ℝ` equals `b * (b - 1) / 2`. -/
theorem aeval_one_quotDenomPoly_real (b : ℕ) :
    aeval (1 : ℝ) (quotDenomPoly b) = (b * (b - 1) : ℝ) / 2 := by
  have haux : ∀ m, aeval (1 : ℝ) (quotAux m) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    intro m
    induction m with
    | zero => simp [quotAux]
    | succ m ih =>
      rw [quotAux_succ, map_add, ih, map_sum]
      simp only [map_pow, aeval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, Nat.cast_add, Nat.cast_one]
      ring
  rcases eq_or_ne b 0 with rfl | hb0
  · simp [quotDenomPoly_def]
  · change aeval (1 : ℝ) (quotAux (b - 1)) = _
    rw [haux, Nat.cast_sub (Nat.pos_of_ne_zero hb0), Nat.cast_one]; ring

/-- Evaluation of `quotDenomPoly b` at `1 : ℂ` equals `b * (b - 1) / 2`. -/
theorem aeval_one_quotDenomPoly_complex (b : ℕ) :
    aeval (1 : ℂ) (quotDenomPoly b) = (b * (b - 1) : ℂ) / 2 := by
  rw [show (1 : ℂ) = algebraMap ℝ ℂ 1 by simp, aeval_algebraMap_apply,
    aeval_one_quotDenomPoly_real]; push_cast; ring

/-- Constant coefficient `(quotDenomPoly b).coeff 0 = b - 1`. -/
theorem coeff_zero_quotDenomPoly (b : ℕ) : (quotDenomPoly b).coeff 0 = ((b - 1 : ℕ) : ℝ) := by
  rcases le_or_gt b 1 with hb1 | hb
  · simp [quotDenomPoly_def, show b - 1 = 0 by omega]
  · rw [quotDenomPoly_def, finsetSum_coeff, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < b - 1)]
    simp only [Nat.sub_zero, pow_zero, mul_one, coeff_C_zero]
    rw [Finset.sum_eq_zero (fun j hj ↦ by
      have : (0 : ℕ) ≠ j := by have := (Finset.mem_Ico.mp hj).1; omega
      simp [coeff_X_pow, this]), add_zero]

/-- For `1 < b`, `quotDenomPoly b` is a unit in `ℝ⟦X⟧`. -/
theorem isUnit_quotDenomPoly {b : ℕ} (hb : 1 < b) : IsUnit (quotDenomPoly b : ℝ⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_coe, coeff_zero_quotDenomPoly]
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))

/-- For `1 < b`, `quotDenomPoly b` has no zeros in the closed complex unit disc `‖z‖ ≤ 1`. -/
theorem quotDenomPoly_aeval_complex_ne_zero {b : ℕ} (hb : 1 < b) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    aeval z (quotDenomPoly b) ≠ 0 := by
  by_cases hz1 : z = 1
  · subst hz1; rw [aeval_one_quotDenomPoly_complex]
    have hbm1 : (b : ℂ) - 1 ≠ 0 := by
      have h : ((b - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rwa [Nat.cast_sub hb.le, Nat.cast_one] at h
    exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hbm1) two_ne_zero
  · intro h0
    have hfact := congrArg (aeval z) (one_sub_X_mul_quotDenomPoly hb.le)
    simp only [map_mul, map_sub, map_one, aeval_X, h0, mul_zero] at hfact
    exact reducedDenomPoly_aeval_complex_ne_zero hb hz hz1 hfact.symm

/-! ### 2. Geometric coefficient decay of `Ring.inverse (quotDenomPoly b : ℝ⟦X⟧)` -/

/-- Every complex root `ζ` of `quotDenomPoly b` (`1 < b`) lies strictly outside `‖ζ‖ ≤ 1`. -/
theorem norm_gt_one_of_mem_roots_quotDenomPoly {b : ℕ} (hb : 1 < b) {ζ : ℂ}
    (hζ : ζ ∈ ((quotDenomPoly b).map (algebraMap ℝ ℂ)).roots) : 1 < ‖ζ‖ := by
  by_contra hle; push Not at hle
  have hroot := isRoot_of_mem_roots hζ
  rw [IsRoot.def, eval_map_algebraMap] at hroot
  exact quotDenomPoly_aeval_complex_ne_zero hb hle hroot

/-- Linear factorization of `(quotDenomPoly b).map (algebraMap ℝ ℂ)` over its complex roots. -/
theorem map_quotDenomPoly_eq_C_mul_prod_roots {b : ℕ} (hb : 1 < b) :
    (quotDenomPoly b).map (algebraMap ℝ ℂ) = C (((quotDenomPoly b).coeff 0 : ℂ)) *
      (((quotDenomPoly b).map (algebraMap ℝ ℂ)).roots.map fun ζ ↦ 1 - C ζ⁻¹ * X).prod := by
  let WC : ℂ[X] := (quotDenomPoly b).map (algebraMap ℝ ℂ)
  have hc0 : WC.coeff 0 = ((quotDenomPoly b).coeff 0 : ℂ) := by simp [WC]
  have hc0_ne : WC.coeff 0 ≠ 0 := by
    rw [hc0, coeff_zero_quotDenomPoly]; exact_mod_cast (by omega : b - 1 ≠ 0)
  simpa [WC, hc0] using (IsAlgClosed.splits WC).eq_C_mul_prod_roots_of_coeff_zero_ne_zero hc0_ne

private lemma exists_onOpenDisc_inverse_multiset_prod (M : Multiset ℂ)
    (hM : ∀ ζ ∈ M, 1 < ‖ζ‖) :
    ∃ R : ℝ, 1 < R ∧ IsUnit (((M.map fun ζ : ℂ ↦ 1 - C ζ⁻¹ * X).prod : ℂ[X]) : ℂ⟦X⟧) ∧
      (Ring.inverse (((M.map fun ζ : ℂ ↦ 1 - C ζ⁻¹ * X).prod : ℂ[X]) : ℂ⟦X⟧)).OnOpenDisc R := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨2, by norm_num, by simp, by simp [PowerSeries.onOpenDisc_one]⟩
  | cons ζ M' ih =>
    obtain ⟨R', hR'1, hu', hdisc'⟩ := ih (fun ξ hξ ↦ hM ξ (Multiset.mem_cons_of_mem hξ))
    obtain ⟨hu_q, hinv_q⟩ := ringInverse_eq_of_mul_eq_one
      (show ((1 - C ζ⁻¹ * X : ℂ[X]) : ℂ⟦X⟧) * PowerSeries.mk (fun n ↦ (ζ⁻¹) ^ n) = 1 by
        rw [mul_comm]; simp only [coe_sub, coe_one, coe_mul, coe_C, coe_X]
        exact TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (ζ⁻¹))
    have hg : (PowerSeries.mk fun n ↦ (ζ⁻¹) ^ n).OnOpenDisc ‖ζ‖ := by
      have h1 := PowerSeries.onOpenDisc_mk_pow (ζ⁻¹); rwa [norm_inv, inv_inv] at h1
    refine ⟨min ‖ζ‖ R', lt_min (hM ζ (Multiset.mem_cons_self ζ M')) hR'1, ?_, ?_⟩
    · rw [Multiset.map_cons, Multiset.prod_cons, coe_mul]; exact hu_q.mul hu'
    · rw [Multiset.map_cons, Multiset.prod_cons, coe_mul, Ring.inverse_mul (Or.inl hu_q), hinv_q]
      exact (hdisc'.mono (min_le_right _ _)).mul (hg.mono (min_le_left _ _))

/-- For `1 < b`, `Ring.inverse (quotDenomPoly b : ℝ⟦X⟧)` converges on an open disc `R > 1`. -/
theorem exists_onOpenDisc_inverse_quotDenomPoly {b : ℕ} (hb : 1 < b) :
    ∃ R : ℝ, 1 < R ∧ (Ring.inverse (quotDenomPoly b : ℝ⟦X⟧)).OnOpenDisc R := by
  let W : ℝ[X] := quotDenomPoly b; let WC : ℂ[X] := W.map (algebraMap ℝ ℂ)
  obtain ⟨R, hR1, _, hdisc_prod⟩ := exists_onOpenDisc_inverse_multiset_prod WC.roots
    (fun ζ hζ ↦ norm_gt_one_of_mem_roots_quotDenomPoly hb hζ)
  refine ⟨R, hR1, PowerSeries.onOpenDisc_map_ofReal_iff.mp ?_⟩
  have hmap_inv : (Ring.inverse (W : ℝ⟦X⟧)).map (algebraMap ℝ ℂ) = Ring.inverse (WC : ℂ⟦X⟧) :=
    (ringInverse_eq_of_mul_eq_one (by
      rw [show (WC : ℂ⟦X⟧) = (W : ℝ⟦X⟧).map (algebraMap ℝ ℂ) by ext n; simp [WC],
        ← map_mul, Ring.mul_inverse_cancel _ (isUnit_quotDenomPoly hb), map_one])).2.symm
  rw [hmap_inv, show WC = _ from map_quotDenomPoly_eq_C_mul_prod_roots hb, coe_mul, coe_C]
  let c : ℂ := (W.coeff 0 : ℂ)
  have hc_ne : c ≠ 0 := by
    dsimp only [c, W]; rw [coeff_zero_quotDenomPoly]; exact_mod_cast (by omega : b - 1 ≠ 0)
  obtain ⟨hu_c, hinv_c⟩ := ringInverse_eq_of_mul_eq_one (show (PowerSeries.C c : ℂ⟦X⟧) *
    PowerSeries.C c⁻¹ = 1 by rw [← map_mul, mul_inv_cancel₀ hc_ne, map_one])
  rw [Ring.inverse_mul (Or.inl hu_c), hinv_c]
  exact hdisc_prod.mul (PowerSeries.onOpenDisc_C c⁻¹)

private lemma exists_coeff_le_of_onOpenDisc {F : ℝ⟦X⟧} {R : ℝ} (hR : 1 < R)
    (hF : F.OnOpenDisc R) :
    ∃ r : ℝ, 1 < r ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |PowerSeries.coeff n F| ≤ C * (r⁻¹) ^ n := by
  let r : ℝ := (1 + R) / 2; have hr1 : 1 < r := by dsimp only [r]; linarith
  have hs := hF.summable_norm_coeff_mul_pow
    (by rw [abs_of_pos (zero_lt_one.trans hr1)]; dsimp only [r]; linarith)
  refine ⟨r, hr1, max 1 (∑' n : ℕ, ‖PowerSeries.coeff n F‖ * r ^ n),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n ↦ ?_⟩
  rw [← Real.norm_eq_abs, inv_pow, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (zero_lt_one.trans hr1) n)]
  exact (hs.le_tsum n fun k _ ↦ by positivity).trans (le_max_right _ _)

/-- Geometric coefficient decay for `Ring.inverse (quotDenomPoly b : ℝ⟦X⟧)` (`1 < b`). -/
theorem exists_coeff_inverse_quotDenomPoly_le {b : ℕ} (hb : 1 < b) :
    ∃ r : ℝ, 1 < r ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, |PowerSeries.coeff n (Ring.inverse (quotDenomPoly b : ℝ⟦X⟧))| ≤ C * (r⁻¹) ^ n := by
  obtain ⟨R, hR1, hdisc⟩ := exists_onOpenDisc_inverse_quotDenomPoly hb
  exact exists_coeff_le_of_onOpenDisc hR1 hdisc

/-- Geometric coefficient decay for `(f : ℝ⟦X⟧) * Ring.inverse (quotDenomPoly b : ℝ⟦X⟧) ^ m` for
any polynomial `f : ℝ[X]` and exponent `m : ℕ` (`1 < b`). -/
theorem exists_coeff_poly_mul_inverse_quotDenomPoly_pow_le {b : ℕ} (hb : 1 < b)
    (f : ℝ[X]) (m : ℕ) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |PowerSeries.coeff n ((f : ℝ⟦X⟧) * Ring.inverse (quotDenomPoly b : ℝ⟦X⟧) ^ m)| ≤
        C * α ^ n := by
  obtain ⟨R, hR1, hdisc⟩ := exists_onOpenDisc_inverse_quotDenomPoly hb
  obtain ⟨r, hr1, C, hC, hbound⟩ :=
    exists_coeff_le_of_onOpenDisc hR1 ((PowerSeries.onOpenDisc_coe f).mul (hdisc.pow m))
  exact ⟨r⁻¹, inv_pos.mpr (zero_lt_one.trans hr1), inv_lt_one_of_one_lt₀ hr1, C, hC, hbound⟩

/-! ### 3. Algebraic generating series identity for raw moments -/

/-- Euler numerator polynomials with `(1 - X)^(i + 1) * ∑_{m=0}^∞ (m + 2)^i X^m = P_i(X)`. -/
noncomputable def eulerNumerPoly : ℕ → ℝ[X]
  | 0 => 1
  | i + 1 => X * (1 - X) * derivative (eulerNumerPoly i) +
      (C ((i + 1 : ℕ) : ℝ) * X + 2 * (1 - X)) * eulerNumerPoly i

/-- Value of `eulerNumerPoly` at `0`. -/
@[simp] theorem eulerNumerPoly_zero : eulerNumerPoly 0 = 1 := (rfl)

/-- Recurrence for `eulerNumerPoly (i + 1)`. -/
theorem eulerNumerPoly_succ (i : ℕ) :
    eulerNumerPoly (i + 1) = X * (1 - X) * derivative (eulerNumerPoly i) +
      (C ((i + 1 : ℕ) : ℝ) * X + 2 * (1 - X)) * eulerNumerPoly i := (rfl)

/-- Explicit numerator polynomial for `(1 - X)^(i + 1) * W_b(X)^(i + 1) * rawMomentSeries b hb i`
when `1 ≤ i`. -/
noncomputable def rawMomentNumerPoly (b : ℕ) (i : ℕ) : ℝ[X] :=
  C ((b : ℝ) ^ (i + 1)) * ((1 - tailPoly b) ^ (i + 1) * leadPoly b +
    leadPoly b * hitTailPoly b * (eulerNumerPoly i).comp (tailPoly b))

/-- Definitional expansion of `rawMomentNumerPoly`. -/
theorem rawMomentNumerPoly_def (b : ℕ) (i : ℕ) :
    rawMomentNumerPoly b i = C ((b : ℝ) ^ (i + 1)) * ((1 - tailPoly b) ^ (i + 1) * leadPoly b +
      leadPoly b * hitTailPoly b * (eulerNumerPoly i).comp (tailPoly b)) := (rfl)

private noncomputable def sumPowPoly (i M : ℕ) : ℝ[X] :=
  ∑ m ∈ Finset.range M, C (((m + 2 : ℕ) : ℝ) ^ i) * X ^ m

private lemma exists_one_sub_X_pow_mul_sumPowPoly (i : ℕ) :
    ∃ Q : ℕ → ℝ[X], ∀ M : ℕ, 1 ≤ M → (1 - X) ^ (i + 1) * sumPowPoly i M =
      eulerNumerPoly i - X ^ M * ∑ r ∈ Finset.range (i + 1), C ((M : ℝ) ^ r) * Q r := by
  induction i with
  | zero => exact ⟨fun _ ↦ 1, fun M _ ↦ by
      simpa [sumPowPoly, eulerNumerPoly_zero] using one_sub_X_mul_sum_range (R := ℝ) M⟩
  | succ i ih =>
    obtain ⟨Q, hQ⟩ := ih
    let A : ℕ → ℝ[X] := fun r ↦ (1 - X) * Q r
    let B : ℕ → ℝ[X] := fun r ↦ X * (1 - X) * derivative (Q r) +
      (C ((i + 1 : ℕ) : ℝ) * X + 2 * (1 - X)) * Q r
    refine ⟨fun s ↦ (if 1 ≤ s then A (s - 1) else 0) + (if s ≤ i then B s else 0),
      fun M hM ↦ ?_⟩
    have hsp : X * derivative (sumPowPoly i M) + 2 * sumPowPoly i M = sumPowPoly (i + 1) M := by
      simp only [sumPowPoly, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rcases m with _ | k
      · rw [zero_add, Nat.cast_ofNat, pow_zero, mul_one, mul_one, derivative_C, mul_zero,
          zero_add, pow_succ, map_mul, map_ofNat]; ring
      · rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel,
          show (((k + 1 + 2 : ℕ) : ℝ) ^ (i + 1)) =
            (((k + 1 + 2 : ℕ) : ℝ) ^ i) * (((k + 1 : ℕ) : ℝ) + 2) by
              rw [pow_succ]; push_cast; ring, map_mul, map_add]
        simp only [map_natCast, map_ofNat]
        linear_combination (C (((k + 1 + 2 : ℕ) : ℝ) ^ i) * C ((k + 1 : ℕ) : ℝ)) *
          (pow_succ' (X : ℝ[X]) k).symm
    have hd1 : derivative ((1 - X : ℝ[X]) ^ (i + 1)) = -C ((i + 1 : ℕ) : ℝ) * (1 - X) ^ i := by
      rw [derivative_pow, map_sub, derivative_one, derivative_X]; simp; ring
    have hdX : X * derivative (X ^ M : ℝ[X]) = C (M : ℝ) * X ^ M := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
      rw [derivative_X_pow, Nat.add_sub_cancel]
      linear_combination C ((k + 1 : ℕ) : ℝ) * (pow_succ' (X : ℝ[X]) k).symm
    have hderiv := congrArg derivative (hQ M hM)
    rw [derivative_mul, hd1, derivative_sub, derivative_mul, map_sum,
      Finset.sum_congr rfl fun r _ ↦ derivative_C_mul _ _] at hderiv
    have hA : ∑ s ∈ Finset.range (i + 2), C ((M : ℝ) ^ s) * (if 1 ≤ s then A (s - 1) else 0) =
        C (M : ℝ) * (1 - X) * ∑ r ∈ Finset.range (i + 1), C ((M : ℝ) ^ r) * Q r := by
      rw [Finset.sum_range_succ' _ (i + 1), Finset.mul_sum]
      simp only [Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim), Nat.add_sub_cancel, pow_succ,
        map_mul]; dsimp only [A]; ring
    have hB : ∑ s ∈ Finset.range (i + 2), C ((M : ℝ) ^ s) * (if s ≤ i then B s else 0) =
        X * (1 - X) * (∑ r ∈ Finset.range (i + 1), C ((M : ℝ) ^ r) * derivative (Q r)) +
          (C ((i + 1 : ℕ) : ℝ) * X + 2 * (1 - X)) *
            ∑ r ∈ Finset.range (i + 1), C ((M : ℝ) ^ r) * Q r := by
      rw [Finset.sum_range_succ _ (i + 1),
        ite_eq_right_iff.mpr (fun h : i + 1 ≤ i ↦ False.elim (by omega)), mul_zero, add_zero]
      simp only [B, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).elim)]
      ring
    simp only [mul_add, Finset.sum_add_distrib, hA, hB, eulerNumerPoly_succ]
    have h0 : (1 - X) ^ (i + 2) * sumPowPoly (i + 1) M =
        X * (1 - X) * ((1 - X) ^ (i + 1) * derivative (sumPowPoly i M)) +
          2 * (1 - X) * ((1 - X) ^ (i + 1) * sumPowPoly i M) := by
      rw [← hsp]; ring
    linear_combination h0 +
      congrArg (X * (1 - X) * ·) hderiv +
      (C ((i + 1 : ℕ) : ℝ) * X + 2 * (1 - X)) * (hQ M hM) -
      ((1 - X) * ∑ r ∈ Finset.range (i + 1), C ((M : ℝ) ^ r) * Q r) * hdX

private lemma one_sub_tailPoly_pow_mul_rawMomentSeries (b : ℕ) [NeZero b] (hb : 1 < b)
    {i : ℕ} (hi : 1 ≤ i) :
    (1 - (tailPoly b : ℝ⟦X⟧)) ^ (i + 1) * rawMomentSeries b hb i =
      (((1 - tailPoly b) ^ (i + 1) * leadPoly b +
        leadPoly b * hitTailPoly b * (eulerNumerPoly i).comp (tailPoly b) : ℝ[X]) : ℝ⟦X⟧) := by
  ext n; let p : ℝ⟦X⟧ := (1 - (tailPoly b : ℝ⟦X⟧)) ^ (i + 1)
  let S : ℕ → ℝ⟦X⟧ := fun K ↦
    ∑ k ∈ Finset.range K, PowerSeries.C ((k : ℝ) ^ i) * (slicePoly b k : ℝ⟦X⟧)
  have hLHS : Tendsto (fun K : ℕ ↦ PowerSeries.coeff n (p * S K)) atTop
      (𝓝 (PowerSeries.coeff n (p * rawMomentSeries b hb i))) := by
    simp_rw [PowerSeries.coeff_mul n p]
    refine tendsto_finsetSum _ fun uv _ ↦ tendsto_const_nhds.mul ?_
    have hc : ∀ K, PowerSeries.coeff uv.2 (S K) =
        ∑ k ∈ Finset.range K, (k : ℝ) ^ i * evilHitProb b hb uv.2 k := fun K ↦ by
      simp only [S, map_sum, PowerSeries.coeff_C_mul, coeff_coe]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_slicePoly_eq_evilHitProb b hb uv.2 k]
    simp_rw [hc, coeff_rawMomentSeries, rawMomentSum_def]
    exact (summable_pow_mul_evilHitProb b hb uv.2 i).hasSum.tendsto_sum_nat
  obtain ⟨Q, hQ⟩ := exists_one_sub_X_pow_mul_sumPowPoly i
  let P_rhs : ℝ[X] := (1 - tailPoly b) ^ (i + 1) * leadPoly b +
    leadPoly b * hitTailPoly b * (eulerNumerPoly i).comp (tailPoly b)
  let Q_comp : ℕ → ℝ[X] := fun r ↦ (Q r).comp (tailPoly b)
  let rem : ℕ → ℝ⟦X⟧ := fun M ↦ ∑ r ∈ Finset.range (i + 1), PowerSeries.C ((M : ℝ) ^ r) *
      ((Q_comp r * (leadPoly b * tailPoly b ^ M * hitTailPoly b) : ℝ[X]) : ℝ⟦X⟧)
  have hS_id : ∀ M : ℕ, 1 ≤ M → p * S (M + 2) = (P_rhs : ℝ⟦X⟧) - rem M := fun M hM ↦ by
    have hS_poly : S (M + 2) = ((leadPoly b + leadPoly b * hitTailPoly b *
        (sumPowPoly i M).comp (tailPoly b) : ℝ[X]) : ℝ⟦X⟧) := by
      simp only [S, Finset.sum_range_succ' _ (M + 1), Finset.sum_range_succ' _ M, Nat.cast_zero,
        zero_pow (by omega : i ≠ 0), map_zero, zero_mul, add_zero, zero_add, Nat.cast_one,
        one_pow, map_one, one_mul, slicePoly_one, sumPowPoly, sum_comp, mul_comp, C_comp,
        pow_comp, X_comp, Finset.mul_sum, coe_finset_sum_poly, coe_add]
      rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show m + 1 + 1 = m + 2 from rfl, slicePoly_add_two]
      simp only [coe_mul, coe_C, coe_pow]; ring
    have hcomp := congrArg (fun q : ℝ[X] ↦ q.comp (tailPoly b)) (hQ M hM)
    simp only [mul_comp, pow_comp, sub_comp, one_comp, X_comp, sum_comp, C_comp] at hcomp
    have hpoly_id : (1 - tailPoly b) ^ (i + 1) *
          (leadPoly b + leadPoly b * hitTailPoly b * (sumPowPoly i M).comp (tailPoly b)) =
        P_rhs - ∑ r ∈ Finset.range (i + 1), C ((M : ℝ) ^ r) *
          (Q_comp r * (leadPoly b * tailPoly b ^ M * hitTailPoly b)) := by
      dsimp only [P_rhs, Q_comp]
      rw [mul_add, show (1 - tailPoly b) ^ (i + 1) *
          (leadPoly b * hitTailPoly b * (sumPowPoly i M).comp (tailPoly b)) =
          leadPoly b * hitTailPoly b *
            ((1 - tailPoly b) ^ (i + 1) * (sumPowPoly i M).comp (tailPoly b)) by ring,
        hcomp, mul_sub, ← add_sub_assoc]
      congr 1; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [show p = (((1 - tailPoly b) ^ (i + 1) : ℝ[X]) : ℝ⟦X⟧) by simp [p], hS_poly, ← coe_mul,
      hpoly_id, coe_sub, coe_finset_sum_poly]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [coe_mul, coe_C]
  have hrem_lim : Tendsto (fun k : ℕ ↦ PowerSeries.coeff n (rem (k + 1))) atTop (𝓝 0) := by
    have hcr : ∀ k : ℕ, PowerSeries.coeff n (rem (k + 1)) =
        ∑ r ∈ Finset.range (i + 1), ∑ uv ∈ Finset.antidiagonal n, (Q_comp r).coeff uv.1 *
          ((((k + 1 : ℕ) : ℝ) ^ r) * evilHitProb b hb uv.2 (k + 3)) := fun k ↦ by
      rw [map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [PowerSeries.coeff_C_mul, coeff_coe, coeff_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun uv _ ↦ ?_
      rw [← slicePoly_add_two b (k + 1), coeff_slicePoly_eq_evilHitProb b hb uv.2 (k + 3)]; ring
    simp_rw [hcr]; rw [show (0 : ℝ) = ∑ _r ∈ Finset.range (i + 1), (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun r _ ↦ ?_
    rw [show (0 : ℝ) = ∑ _uv ∈ Finset.antidiagonal n, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun uv _ ↦ ?_
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((summable_pow_mul_evilHitProb b hb uv.2 r).tendsto_atTop_zero.comp
          (tendsto_add_atTop_nat 3))
        (fun k ↦ mul_nonneg (by positivity) (evilHitProb_nonneg b hb uv.2 (k + 3)))
        (fun k ↦ mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ k + 3)) r)
          (evilHitProb_nonneg b hb uv.2 (k + 3))))
  have hRHS : Tendsto (fun k : ℕ ↦ PowerSeries.coeff n (p * S (k + 3))) atTop
      (𝓝 (PowerSeries.coeff n (P_rhs : ℝ⟦X⟧))) := by
    have hsub : ∀ k, PowerSeries.coeff n (p * S (k + 3)) =
        PowerSeries.coeff n (P_rhs : ℝ⟦X⟧) - PowerSeries.coeff n (rem (k + 1)) := fun k ↦ by
      rw [show k + 3 = (k + 1) + 2 by omega, hS_id (k + 1) (by omega), map_sub]
    simp_rw [hsub]; simpa only [sub_zero] using tendsto_const_nhds.sub hrem_lim
  exact tendsto_nhds_unique (hLHS.comp (tendsto_add_atTop_nat 3)) hRHS

private lemma C_mul_one_sub_tailPoly {b : ℕ} [NeZero b] (hb : 1 ≤ b) :
    C (b : ℝ) * (1 - tailPoly b) = (1 - X) * quotDenomPoly b := by
  rw [one_sub_X_mul_quotDenomPoly hb, reducedDenomPoly_def, tailPoly_def, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (NeZero.pos b), zero_add, pow_zero, mul_one, mul_sub, mul_one,
    mul_add]
  have hcb : C (b : ℝ) * C ((b : ℝ)⁻¹) = 1 := by
    rw [← C_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne b)), C_1]
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun d _ ↦ by rw [← mul_assoc, hcb, one_mul]), hcb,
    Nat.cast_sub hb, Nat.cast_one, map_sub, map_one]; ring

/-- Cleared-denominator formal power series identity for the `i`-th raw moment generating series
(`1 ≤ i`, `1 < b`). -/
theorem one_sub_X_pow_mul_quotDenomPoly_pow_mul_rawMomentSeries (b : ℕ) [NeZero b] (hb : 1 < b)
    {i : ℕ} (hi : 1 ≤ i) :
    (1 - PowerSeries.X) ^ (i + 1) * (quotDenomPoly b : ℝ⟦X⟧) ^ (i + 1) * rawMomentSeries b hb i =
      (rawMomentNumerPoly b i : ℝ⟦X⟧) := by
  have hpow : ((1 - X) * quotDenomPoly b) ^ (i + 1) =
      C ((b : ℝ) ^ (i + 1)) * (1 - tailPoly b) ^ (i + 1) := by
    rw [← C_mul_one_sub_tailPoly hb.le, mul_pow, ← map_pow]
  have hLHS : (1 - PowerSeries.X) ^ (i + 1) * (quotDenomPoly b : ℝ⟦X⟧) ^ (i + 1) =
      PowerSeries.C ((b : ℝ) ^ (i + 1)) * (1 - (tailPoly b : ℝ⟦X⟧)) ^ (i + 1) := by
    rw [← mul_pow]
    simpa only [coe_pow, coe_mul, coe_sub, coe_one, coe_X, coe_C] using
      congrArg (fun q : ℝ[X] ↦ (q : ℝ⟦X⟧)) hpow
  rw [hLHS, mul_assoc, one_sub_tailPoly_pow_mul_rawMomentSeries b hb hi, rawMomentNumerPoly_def,
    coe_mul, coe_C]

private lemma one_sub_X_pow_mul_binomSeries (i : ℕ) :
    (1 - (PowerSeries.X : ℝ⟦X⟧)) ^ (i + 1) *
      PowerSeries.mk (fun n ↦ ((n + i).choose i : ℝ)) = 1 := by
  induction i with
  | zero =>
    simpa only [zero_add, pow_one, add_zero, Nat.choose_zero_right, Nat.cast_one, one_pow,
      map_one, one_mul, mul_comm] using
      TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (1 : ℝ)
  | succ i ih =>
    have hstep : (1 - (PowerSeries.X : ℝ⟦X⟧)) *
        PowerSeries.mk (fun n ↦ ((n + (i + 1)).choose (i + 1) : ℝ)) =
        PowerSeries.mk (fun n ↦ ((n + i).choose i : ℝ)) := by
      ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      rcases n with _ | k
      · simp
      · rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul',
          ite_eq_left_iff.mpr (fun h : ¬ 1 ≤ k + 1 ↦ False.elim (by omega)),
          Nat.add_sub_cancel, PowerSeries.coeff_mk,
          show (k + 1 + (i + 1)).choose (i + 1) =
            (k + 1 + i).choose i + (k + (i + 1)).choose (i + 1) by
              rw [show k + 1 + (i + 1) = (k + 1 + i) + 1 by omega,
                show k + (i + 1) = k + 1 + i by omega, Nat.choose_succ_succ], Nat.cast_add]; ring
    rw [pow_succ _ (i + 1), mul_assoc, hstep, ih]

private lemma series_eq_binom_mul {b : ℕ} (hb : 1 < b) (i : ℕ) {S : ℝ⟦X⟧} {P : ℝ[X]}
    (h : (1 - PowerSeries.X) ^ (i + 1) * (quotDenomPoly b : ℝ⟦X⟧) ^ (i + 1) * S = (P : ℝ⟦X⟧)) :
    S = PowerSeries.mk (fun n ↦ ((n + i).choose i : ℝ)) *
      ((P : ℝ⟦X⟧) * Ring.inverse (quotDenomPoly b : ℝ⟦X⟧) ^ (i + 1)) := by
  let B : ℝ⟦X⟧ := PowerSeries.mk fun n ↦ ((n + i).choose i : ℝ)
  let W : ℝ⟦X⟧ := (quotDenomPoly b : ℝ⟦X⟧)
  have hmulW : W ^ (i + 1) * Ring.inverse W ^ (i + 1) = 1 := by
    rw [← mul_pow, Ring.mul_inverse_cancel _ (isUnit_quotDenomPoly hb), one_pow]
  calc
    S = (B * (1 - PowerSeries.X) ^ (i + 1)) * (W ^ (i + 1) * Ring.inverse W ^ (i + 1)) * S := by
        rw [mul_comm B, one_sub_X_pow_mul_binomSeries i, hmulW, one_mul, one_mul]
    _ = B * (((1 - PowerSeries.X) ^ (i + 1) * W ^ (i + 1) * S) * Ring.inverse W ^ (i + 1)) := by
        ring
    _ = B * ((P : ℝ⟦X⟧) * Ring.inverse W ^ (i + 1)) := by rw [h]

/-- Explicit factorization of `rawMomentSeries b hb i` (`1 ≤ i`) into the binomial series
`(1 - X)^{-(i + 1)}` and a power series with exponentially decaying coefficients. -/
theorem rawMomentSeries_eq_binom_mul (b : ℕ) [NeZero b] (hb : 1 < b) {i : ℕ} (hi : 1 ≤ i) :
    rawMomentSeries b hb i =
      PowerSeries.mk (fun n ↦ ((n + i).choose i : ℝ)) *
        ((rawMomentNumerPoly b i : ℝ⟦X⟧) * Ring.inverse (quotDenomPoly b : ℝ⟦X⟧) ^ (i + 1)) :=
  series_eq_binom_mul hb i (one_sub_X_pow_mul_quotDenomPoly_pow_mul_rawMomentSeries b hb hi)

/-! ### 4. Polynomial-part extraction and raw moment asymptotics (`i = 0, 1, 2, 3, 4, 5`) -/

private lemma exists_poly_decomp_at_one (m : ℕ) (P : ℝ[X]) :
    ∃ R : ℝ[X], P = (∑ k ∈ Finset.range m, C ((taylor 1 P).coeff k) * (X - 1) ^ k) +
      (X - 1) ^ m * R := by
  let Q : ℝ[X] := taylor 1 P
  let R₀ : ℝ[X] := ∑ j ∈ Finset.range (Q.natDegree + 1 - m), C (Q.coeff (j + m)) * X ^ j
  have hQ : Q = (∑ k ∈ Finset.range m, C (Q.coeff k) * X ^ k) + X ^ m * R₀ := by
    ext d; rw [coeff_add, finsetSum_coeff, coeff_X_pow_mul']
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_range]
    split_ifs with h1 h2
    · omega
    · simp
    · simp only [R₀, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_range, zero_add]
      split_ifs with h3
      · rw [Nat.sub_add_cancel (by omega)]
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · omega
  refine ⟨R₀.comp (X - 1), ?_⟩
  have hcomp := congrArg (fun p : ℝ[X] ↦ p.comp (X - 1)) hQ
  have hLHS : Q.comp (X - 1) = P := by
    have h1 := taylor_taylor P (-1) 1; rw [neg_add_cancel, taylor_zero] at h1
    simpa only [Q, taylor_apply, map_neg, map_one, sub_eq_add_neg] using h1
  rw [hLHS, add_comp, sum_comp, mul_comp, pow_comp, X_comp] at hcomp
  refine hcomp.trans ?_; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comp, C_comp, pow_comp, X_comp]

/-- General polynomial-part extraction: if `c` matches the Taylor jet of `P / W_b^(i + 1)` at
`X = 1` to order `i + 1`, then `[X^n] (B_i * P * W_b^{-(i+1)})` equals
`∑_{k=0}^i (-1)^k * c_k * ((n + i - k).choose (i - k))` up to `O(α^n)` (`0 < α < 1`). -/
theorem exists_coeff_binom_mul_poly_div_quotDenomPoly_pow_asymptotic {b : ℕ} (hb : 1 < b)
    (i : ℕ) (P : ℝ[X]) (c : ℕ → ℝ)
    (hjet : ∀ k < i + 1, (taylor 1 (P - (∑ j ∈ Finset.range (i + 1), C (c j) * (X - 1) ^ j) *
        quotDenomPoly b ^ (i + 1))).coeff k = 0) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |PowerSeries.coeff n (PowerSeries.mk (fun k ↦ ((k + i).choose i : ℝ)) *
          ((P : ℝ⟦X⟧) * Ring.inverse (quotDenomPoly b : ℝ⟦X⟧) ^ (i + 1))) -
        ∑ k ∈ Finset.range (i + 1),
          (-1 : ℝ) ^ k * c k * (((n + (i - k)).choose (i - k) : ℕ) : ℝ)| ≤ C * α ^ n := by
  let D : ℝ[X] := P - (∑ j ∈ Finset.range (i + 1), C (c j) * (X - 1) ^ j) *
    quotDenomPoly b ^ (i + 1)
  obtain ⟨R, hR⟩ := exists_poly_decomp_at_one (i + 1) D
  have hP_eq : P = (∑ k ∈ Finset.range (i + 1), C (c k) * (X - 1) ^ k) *
      quotDenomPoly b ^ (i + 1) + (X - 1) ^ (i + 1) * R := by
    rw [Finset.sum_eq_zero (fun k hk ↦ by
      rw [hjet k (Finset.mem_range.mp hk), map_zero, zero_mul]), zero_add] at hR
    linear_combination hR
  let B : ℝ⟦X⟧ := PowerSeries.mk fun k ↦ ((k + i).choose i : ℝ)
  let W : ℝ⟦X⟧ := (quotDenomPoly b : ℝ⟦X⟧)
  have hmulW : W ^ (i + 1) * Ring.inverse W ^ (i + 1) = 1 := by
    rw [← mul_pow, Ring.mul_inverse_cancel _ (isUnit_quotDenomPoly hb), one_pow]
  have hsign : ∀ m : ℕ, (PowerSeries.X - 1 : ℝ⟦X⟧) ^ m =
      PowerSeries.C ((-1 : ℝ) ^ m) * (1 - PowerSeries.X) ^ m := fun m ↦ by
    rw [show (PowerSeries.X - 1 : ℝ⟦X⟧) = PowerSeries.C (-1 : ℝ) * (1 - PowerSeries.X) by
      simp [map_neg, map_one], mul_pow, ← map_pow]
  have hbk : ∀ k ≤ i, (1 - (PowerSeries.X : ℝ⟦X⟧)) ^ k * B =
      PowerSeries.mk (fun n ↦ ((n + (i - k)).choose (i - k) : ℝ)) := fun k hk ↦ by
    let Bik : ℝ⟦X⟧ := PowerSeries.mk fun n ↦ ((n + (i - k)).choose (i - k) : ℝ)
    calc (1 - (PowerSeries.X : ℝ⟦X⟧)) ^ k * B
        = (Bik * (1 - PowerSeries.X) ^ (i - k + 1)) * ((1 - PowerSeries.X) ^ k * B) := by
            rw [mul_comm Bik, one_sub_X_pow_mul_binomSeries (i - k), one_mul]
      _ = Bik * ((1 - PowerSeries.X) ^ (i + 1) * B) := by
            rw [show i + 1 = (i - k + 1) + k by omega, pow_add]; ring
      _ = Bik := by rw [one_sub_X_pow_mul_binomSeries i, mul_one]
  have hser : B * ((P : ℝ⟦X⟧) * Ring.inverse W ^ (i + 1)) =
      (∑ k ∈ Finset.range (i + 1), PowerSeries.C ((-1 : ℝ) ^ k * c k) *
        PowerSeries.mk (fun n ↦ ((n + (i - k)).choose (i - k) : ℝ))) +
      PowerSeries.C ((-1 : ℝ) ^ (i + 1)) * ((R : ℝ⟦X⟧) * Ring.inverse W ^ (i + 1)) := by
    have hP_coe : (P : ℝ⟦X⟧) =
        (∑ k ∈ Finset.range (i + 1), PowerSeries.C (c k) * (PowerSeries.X - 1) ^ k) *
          W ^ (i + 1) + (PowerSeries.X - 1) ^ (i + 1) * (R : ℝ⟦X⟧) := by
      rw [hP_eq, coe_add, coe_mul, coe_mul, coe_pow, coe_pow, coe_sub, coe_X, coe_one,
        coe_finset_sum_poly]
      congr 2; exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [coe_mul, coe_C, coe_pow, coe_sub, coe_X, coe_one]
    rw [hP_coe, add_mul, mul_assoc _ (W ^ (i + 1)), hmulW, mul_one, mul_add]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [show B * (PowerSeries.C (c k) * (PowerSeries.X - 1) ^ k) =
          PowerSeries.C ((-1 : ℝ) ^ k * c k) * ((1 - PowerSeries.X) ^ k * B) by
            rw [hsign k, map_mul]; ring, hbk k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    · rw [show B * ((PowerSeries.X - 1) ^ (i + 1) * (R : ℝ⟦X⟧) * Ring.inverse W ^ (i + 1)) =
          PowerSeries.C ((-1 : ℝ) ^ (i + 1)) * ((1 - PowerSeries.X) ^ (i + 1) * B) *
            ((R : ℝ⟦X⟧) * Ring.inverse W ^ (i + 1)) by rw [hsign (i + 1)]; ring,
        one_sub_X_pow_mul_binomSeries i, mul_one]
  obtain ⟨α, hα0, hα1, C, hC, hbound⟩ :=
    exists_coeff_poly_mul_inverse_quotDenomPoly_pow_le hb R (i + 1)
  refine ⟨α, hα0, hα1, C, hC, fun n ↦ ?_⟩
  have hdiff : PowerSeries.coeff n (B * ((P : ℝ⟦X⟧) * Ring.inverse W ^ (i + 1))) -
      ∑ k ∈ Finset.range (i + 1),
        (-1 : ℝ) ^ k * c k * (((n + (i - k)).choose (i - k) : ℕ) : ℝ) =
      (-1 : ℝ) ^ (i + 1) * PowerSeries.coeff n ((R : ℝ⟦X⟧) * Ring.inverse W ^ (i + 1)) := by
    rw [hser, map_add, map_sum]; simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]; ring
  rw [hdiff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hbound n

/-- Asymptotic formula for `evilProb b hb n` (`i = 0`): `a_b(n) = 2 / b + O(α^n)`. -/
theorem evilProb_asymptotic (b : ℕ) [NeZero b] (hb : 1 < b) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, |evilProb b hb n - 2 / (b : ℝ)| ≤ C * α ^ n := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfact : evilSeries b hb = PowerSeries.mk (fun k ↦ ((k + 0).choose 0 : ℝ)) *
      ((C ((b - 1 : ℕ) : ℝ) : ℝ⟦X⟧) * Ring.inverse (quotDenomPoly b : ℝ⟦X⟧) ^ (0 + 1)) := by
    refine series_eq_binom_mul hb 0 ?_; simp only [zero_add, pow_one]
    have hcoe := congrArg (fun q : ℝ[X] ↦ (q : ℝ⟦X⟧)) (one_sub_X_mul_quotDenomPoly hb.le)
    simp only [coe_mul, coe_sub, coe_one, coe_X] at hcoe
    rw [hcoe, reducedDenomPoly_mul_evilSeries b hb, coe_C]
  have hjet : ∀ k < 0 + 1, (taylor 1 (C ((b - 1 : ℕ) : ℝ) -
        (∑ j ∈ Finset.range (0 + 1), C (2 / (b : ℝ)) * (X - 1) ^ j) *
          quotDenomPoly b ^ (0 + 1))).coeff k = 0 := by
    intro k hk; obtain rfl : k = 0 := by omega
    have hev : (quotDenomPoly b).eval (1 : ℝ) = (b * (b - 1) : ℝ) / 2 := by
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using
        aeval_one_quotDenomPoly_real b
    rw [taylor_coeff_zero, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one,
      eval_sub, eval_mul, eval_C, eval_C, hev, Nat.cast_sub hb.le, Nat.cast_one]
    field_simp [hb_ne]; ring
  obtain ⟨α, hα0, hα1, C, hC, hbound⟩ :=
    exists_coeff_binom_mul_poly_div_quotDenomPoly_pow_asymptotic hb 0
      (C ((b - 1 : ℕ) : ℝ)) (fun _ ↦ 2 / (b : ℝ)) hjet
  refine ⟨α, hα0, hα1, C, hC, fun n ↦ ?_⟩
  have hcn := hbound n; rw [← hfact, coeff_evilSeries] at hcn; simpa using hcn

private lemma taylor_coeff_sum_range_X_pow (b k : ℕ) :
    (taylor (1 : ℝ) (∑ d ∈ Finset.range b, X ^ d)).coeff k = ((b.choose (k + 1) : ℕ) : ℝ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, map_add, coeff_add, ih, taylor_X_pow, map_one, coeff_X_add_one_pow,
      Nat.choose_succ_succ, Nat.cast_add]; ring

private lemma natChoose_cast_real (b m : ℕ) :
    ((b.choose m : ℕ) : ℝ) = (∏ j ∈ Finset.range m, ((b : ℝ) - (j : ℝ))) / (m.factorial : ℝ) := by
  have hprod : ∀ k, ((b.descFactorial k : ℕ) : ℝ) = ∏ j ∈ Finset.range k, ((b : ℝ) - (j : ℝ)) :=
    fun k ↦ Nat.rec (by simp) (fun k ih ↦ by
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
      by_cases hk : k ≤ b
      · rw [Nat.cast_sub hk]; ring
      · rw [Finset.prod_eq_zero_iff.mpr ⟨b, Finset.mem_range.mpr (by omega), sub_self _⟩,
          mul_zero, zero_mul]) k
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), ← hprod m,
    Nat.descFactorial_eq_factorial_mul_choose b m, Nat.cast_mul, mul_comm]

/-- Explicit asymptotic raw moment polynomials `rawMomentPoly b i n` (`i = 0, 1, 2, 3, 4, 5`) for
the conditional `i`-th raw moment `E[evilLocation^i | n-evil]` in base `b > 1`. -/
noncomputable def rawMomentPoly (b : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, n => (2 * n + (b - 5) / 3) / (b - 1)
  | 2, n => (4 * n ^ 2 + (2 * b - 6) * n + (b ^ 2 - 8 * b + 9) / 3) / (b - 1) ^ 2
  | 3, n => (8 * n ^ 3 + (8 * b - 16) * n ^ 2 + (10 * b ^ 2 - 52 * b + 46) / 3 * n +
      (19 * b ^ 3 - 201 * b ^ 2 + 429 * b - 251) / 45) / (b - 1) ^ 3
  | 4, n => (16 * n ^ 4 + (80 * b - 112) / 3 * n ^ 3 + (20 * b ^ 2 - 72 * b + 52) * n ^ 2 +
      (58 * b ^ 3 - 402 * b ^ 2 + 654 * b - 326) / 9 * n +
      (85 * b ^ 4 - 1106 * b ^ 3 + 3354 * b ^ 2 - 3746 * b + 1429) / 135) / (b - 1) ^ 4
  | 5, n => (32 * n ^ 5 + (80 * b - 80) * n ^ 4 + (280 * b ^ 2 - 720 * b + 440) / 3 * n ^ 3 +
      (488 * b ^ 3 - 2352 * b ^ 2 + 3048 * b - 1312) / 9 * n ^ 2 +
      (126 * b ^ 4 - 1048 * b ^ 3 + 2352 * b ^ 2 - 2208 * b + 746) / 9 * n +
      (195 * b ^ 5 - 3095 * b ^ 4 + 11794 * b ^ 3 - 18726 * b ^ 2 + 13747 * b - 3851) / 189) /
      (b - 1) ^ 5
  | _ + 6, _ => 0

/-- Evaluates `rawMomentPoly` at `i = 0`. -/
@[simp] theorem rawMomentPoly_zero (b n : ℝ) : rawMomentPoly b 0 n = 1 := (rfl)
/-- Evaluates `rawMomentPoly` at `i = 1`. -/
@[simp] theorem rawMomentPoly_one (b n : ℝ) :
    rawMomentPoly b 1 n = (2 * n + (b - 5) / 3) / (b - 1) := (rfl)
/-- Evaluates `rawMomentPoly` at `i = 2`. -/
@[simp] theorem rawMomentPoly_two (b n : ℝ) :
    rawMomentPoly b 2 n =
      (4 * n ^ 2 + (2 * b - 6) * n + (b ^ 2 - 8 * b + 9) / 3) / (b - 1) ^ 2 := (rfl)
/-- Evaluates `rawMomentPoly` at `i = 3`. -/
@[simp] theorem rawMomentPoly_three (b n : ℝ) :
    rawMomentPoly b 3 n = (8 * n ^ 3 + (8 * b - 16) * n ^ 2 + (10 * b ^ 2 - 52 * b + 46) / 3 * n +
      (19 * b ^ 3 - 201 * b ^ 2 + 429 * b - 251) / 45) / (b - 1) ^ 3 := (rfl)
/-- Evaluates `rawMomentPoly` at `i = 4`. -/
@[simp] theorem rawMomentPoly_four (b n : ℝ) :
    rawMomentPoly b 4 n =
      (16 * n ^ 4 + (80 * b - 112) / 3 * n ^ 3 + (20 * b ^ 2 - 72 * b + 52) * n ^ 2 +
        (58 * b ^ 3 - 402 * b ^ 2 + 654 * b - 326) / 9 * n +
        (85 * b ^ 4 - 1106 * b ^ 3 + 3354 * b ^ 2 - 3746 * b + 1429) / 135) / (b - 1) ^ 4 := (rfl)
/-- Evaluates `rawMomentPoly` at `i = 5`. -/
@[simp] theorem rawMomentPoly_five (b n : ℝ) :
    rawMomentPoly b 5 n =
      (32 * n ^ 5 + (80 * b - 80) * n ^ 4 + (280 * b ^ 2 - 720 * b + 440) / 3 * n ^ 3 +
        (488 * b ^ 3 - 2352 * b ^ 2 + 3048 * b - 1312) / 9 * n ^ 2 +
        (126 * b ^ 4 - 1048 * b ^ 3 + 2352 * b ^ 2 - 2208 * b + 746) / 9 * n +
        (195 * b ^ 5 - 3095 * b ^ 4 + 11794 * b ^ 3 - 18726 * b ^ 2 + 13747 * b - 3851) / 189) /
        (b - 1) ^ 5 := (rfl)

/- Computable integer-scaled truncated polynomial arithmetic (`6`-tuples over `ℤ`) for `decide`. -/
private abbrev Q6 := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
private def q6Zero : Q6 := (0, 0, 0, 0, 0, 0)
private def q6OfFn (f : ℕ → ℤ) : Q6 := (f 0, f 1, f 2, f 3, f 4, f 5)
private def q6Coeff : Q6 → ℕ → ℤ
  | (a0, _, _, _, _, _), 0 => a0 | (_, a1, _, _, _, _), 1 => a1
  | (_, _, a2, _, _, _), 2 => a2 | (_, _, _, a3, _, _), 3 => a3
  | (_, _, _, _, a4, _), 4 => a4 | (_, _, _, _, _, a5), 5 => a5
  | _, _ + 6 => 0
private def q6C (c : ℤ) : Q6 := (c, 0, 0, 0, 0, 0)
private def q6X : Q6 := (0, 1, 0, 0, 0, 0)
private def q6Add (a b : Q6) : Q6 := q6OfFn fun d ↦ q6Coeff a d + q6Coeff b d
private def q6Sub (a b : Q6) : Q6 := q6OfFn fun d ↦ q6Coeff a d - q6Coeff b d
private def q6Smul (c : ℤ) (a : Q6) : Q6 := q6OfFn fun d ↦ c * q6Coeff a d
private def q6SumRange (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => q6SumRange f k + f k
private def q6Mul (a b : Q6) : Q6 :=
  q6OfFn fun d ↦ q6SumRange (fun j ↦ q6Coeff a j * q6Coeff b (d - j)) (d + 1)
private def q6SumQ6 (f : ℕ → Q6) : ℕ → Q6
  | 0 => q6Zero
  | k + 1 => q6Add (q6SumQ6 f k) (f k)
private def q6Eval (x : ℝ) (a : Q6) : ℝ := ∑ d ∈ Finset.range 6, (q6Coeff a d : ℝ) * x ^ d
private def q6Fall (s : ℕ) : ℕ → Q6
  | 0 => q6C 1 | k + 1 => q6Mul (q6Fall s k) (q6Sub q6X (q6C ((s + k : ℕ) : ℤ)))
private def zWScale : ℕ → ℤ
  | 0 => 2520 | 1 => 840 | 2 => 210 | 3 => 42 | 4 => 7 | 5 => 1 | _ => 0
private def zTScale : ℕ → ℤ
  | 0 => 5040 | 1 => 2520 | 2 => 840 | 3 => 210 | 4 => 42 | 5 => 7 | _ => 0
private def zPow5040 : ℕ → ℤ
  | 0 => 1 | e + 1 => 5040 * zPow5040 e
private def q6W0 (k : ℕ) : Q6 := q6Smul (zWScale k) (q6Fall 2 k)
private def q6T0 (k : ℕ) : Q6 := q6Smul (zTScale k) (q6Fall 1 k)
private def q6L0 : ℕ → Q6
  | 0 => q6C 5040 | k + 1 => q6Smul (zWScale k) (q6Mul q6X (q6Fall 2 k))
private def q6Jmul (u v : ℕ → Q6) (k : ℕ) : Q6 :=
  q6SumQ6 (fun j ↦ q6Mul (u j) (v (k - j))) (k + 1)
private def q6Jpow (u : ℕ → Q6) : ℕ → ℕ → Q6
  | 0, k => if k = 0 then q6C 1 else q6Zero | e + 1, k => q6Jmul (q6Jpow u e) u k
private def q6Euler : ℕ → ℕ → Q6
  | 1, k => q6Sub (if k = 0 then q6C (2 * 5040) else q6Zero) (q6T0 k)
  | 2, k => q6Add (q6Sub (if k = 0 then q6C (4 * zPow5040 2) else q6Zero)
      (q6Smul (3 * 5040) (q6T0 k))) (q6Jpow q6T0 2 k)
  | 3, k => q6Sub (q6Add (q6Sub (if k = 0 then q6C (8 * zPow5040 3) else q6Zero)
      (q6Smul (5 * zPow5040 2) (q6T0 k)))
      (q6Smul (4 * 5040) (q6Jpow q6T0 2 k))) (q6Jpow q6T0 3 k)
  | 4, k => q6Add (q6Sub (q6Add (q6Add (if k = 0 then q6C (16 * zPow5040 4) else q6Zero)
      (q6Smul (zPow5040 3) (q6T0 k)))
      (q6Smul (11 * zPow5040 2) (q6Jpow q6T0 2 k)))
      (q6Smul (5 * 5040) (q6Jpow q6T0 3 k))) (q6Jpow q6T0 4 k)
  | 5, k => q6Sub (q6Add (q6Sub (q6Add (q6Add (if k = 0 then q6C (32 * zPow5040 5) else q6Zero)
      (q6Smul (51 * zPow5040 4) (q6T0 k)))
      (q6Smul (46 * zPow5040 3) (q6Jpow q6T0 2 k)))
      (q6Smul (14 * zPow5040 2) (q6Jpow q6T0 3 k)))
      (q6Smul (6 * 5040) (q6Jpow q6T0 4 k))) (q6Jpow q6T0 5 k)
  | _, _ => q6Zero

private def jetZ6 : ℕ → ℕ → Q6
  | 1, 0 => (3780, 0, 0, 0, 0, 0) | 1, 1 => (6930, -630, 0, 0, 0, 0)
  | 2, 0 => (15120, 0, 0, 0, 0, 0) | 2, 1 => (34020, -3780, 0, 0, 0, 0)
  | 2, 2 => (24570, -8820, 630, 0, 0, 0)
  | 3, 0 => (90720, 0, 0, 0, 0, 0) | 3, 1 => (241920, -30240, 0, 0, 0, 0)
  | 3, 2 => (225540, -78120, 6300, 0, 0, 0)
  | 3, 3 => (84882, -65898, 14742, -798, 0, 0)
  | 4, 0 => (725760, 0, 0, 0, 0, 0) | 4, 1 => (2237760, -302400, 0, 0, 0, 0)
  | 4, 2 => (2555280, -876960, 75600, 0, 0, 0)
  | 4, 3 => (1310820, -898380, 197820, -12180, 0, 0)
  | 4, 4 => (287546, -376264, 169176, -27664, 1190, 0)
  | 5, 0 => (7257600, 0, 0, 0, 0, 0) | 5, 1 => (25401600, -3628800, 0, 0, 0, 0)
  | 5, 2 => (34322400, -11793600, 1058400, 0, 0, 0)
  | 5, 3 => (22323840, -14283360, 3104640, -204960, 0, 0)
  | 5, 4 => (7066500, -7827120, 3210480, -527520, 26460, 0)
  | 5, 5 => (959570, -1846030, 1351500, -440500, 57410, -1950)
  | _, _ => q6Zero

private def q6DegLe (a : Q6) (m : ℕ) : Prop := ∀ d : ℕ, m < d → q6Coeff a d = 0
private def jmul (u v : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), u j * v (k - j)
private def jpow (u : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0 | e + 1, k => jmul (jpow u e) u k

private lemma q6Coeff_ofFn (f : ℕ → ℤ) {d : ℕ} (hd : d < 6) : q6Coeff (q6OfFn f) d = f d := by
  rcases d with _ | _ | _ | _ | _ | _ | d <;> solve | rfl | omega

private lemma q6Coeff_eq_zero_of_ge (a : Q6) {d : ℕ} (hd : 6 ≤ d) : q6Coeff a d = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm 6 t]; rcases a with ⟨_, _, _, _, _, _⟩; rfl

private lemma q6Coeff_zero (d : ℕ) : q6Coeff q6Zero d = 0 := by
  rcases d with _ | _ | _ | _ | _ | _ | d <;> rfl

private lemma q6Coeff_C (c : ℤ) (d : ℕ) : q6Coeff (q6C c) d = if d = 0 then c else 0 := by
  rcases d with _ | _ | _ | _ | _ | _ | d <;> rfl

private lemma q6Coeff_X (d : ℕ) : q6Coeff q6X d = if d = 1 then 1 else 0 := by
  rcases d with _ | _ | _ | _ | _ | _ | d <;> rfl

private lemma q6Coeff_add (a b : Q6) (d : ℕ) :
    q6Coeff (q6Add a b) d = q6Coeff a d + q6Coeff b d := by
  rcases lt_or_ge d 6 with hd | hd
  · exact q6Coeff_ofFn _ hd
  · rw [q6Coeff_eq_zero_of_ge _ hd, q6Coeff_eq_zero_of_ge _ hd, q6Coeff_eq_zero_of_ge _ hd,
      add_zero]

private lemma q6Coeff_sub (a b : Q6) (d : ℕ) :
    q6Coeff (q6Sub a b) d = q6Coeff a d - q6Coeff b d := by
  rcases lt_or_ge d 6 with hd | hd
  · exact q6Coeff_ofFn _ hd
  · rw [q6Coeff_eq_zero_of_ge _ hd, q6Coeff_eq_zero_of_ge _ hd, q6Coeff_eq_zero_of_ge _ hd,
      sub_zero]

private lemma q6Coeff_smul (c : ℤ) (a : Q6) (d : ℕ) :
    q6Coeff (q6Smul c a) d = c * q6Coeff a d := by
  rcases lt_or_ge d 6 with hd | hd
  · exact q6Coeff_ofFn _ hd
  · rw [q6Coeff_eq_zero_of_ge _ hd, q6Coeff_eq_zero_of_ge _ hd, mul_zero]

private lemma q6SumRange_eq_sum (f : ℕ → ℤ) (n : ℕ) :
    q6SumRange f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [q6SumRange]
  | succ n ih => rw [q6SumRange, ih, Finset.sum_range_succ]

private lemma q6Coeff_sumQ6 (f : ℕ → Q6) (n d : ℕ) :
    q6Coeff (q6SumQ6 f n) d = ∑ j ∈ Finset.range n, q6Coeff (f j) d := by
  induction n with
  | zero => simp [q6SumQ6, q6Coeff_zero]
  | succ n ih => rw [q6SumQ6, q6Coeff_add, ih, Finset.sum_range_succ]

private lemma q6Eval_tuple (x : ℝ) (a0 a1 a2 a3 a4 a5 : ℤ) :
    q6Eval x (a0, a1, a2, a3, a4, a5) =
      (a0 : ℝ) + (a1 : ℝ) * x + (a2 : ℝ) * x ^ 2 + (a3 : ℝ) * x ^ 3 +
        (a4 : ℝ) * x ^ 4 + (a5 : ℝ) * x ^ 5 := by
  simp only [q6Eval, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, mul_one, q6Coeff]

private lemma q6Eval_zero (x : ℝ) : q6Eval x q6Zero = 0 := by
  rw [q6Zero, q6Eval_tuple]; norm_num

private lemma q6Eval_add (x : ℝ) (a b : Q6) : q6Eval x (q6Add a b) = q6Eval x a + q6Eval x b := by
  simp only [q6Eval, q6Coeff_add, Int.cast_add, add_mul, Finset.sum_add_distrib]

private lemma q6Eval_sub (x : ℝ) (a b : Q6) : q6Eval x (q6Sub a b) = q6Eval x a - q6Eval x b := by
  simp only [q6Eval, q6Coeff_sub, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

private lemma q6Eval_smul (x : ℝ) (c : ℤ) (a : Q6) :
    q6Eval x (q6Smul c a) = (c : ℝ) * q6Eval x a := by
  simp only [q6Eval, q6Coeff_smul, Int.cast_mul, Finset.mul_sum, mul_assoc]

private lemma q6Eval_C (x : ℝ) (c : ℤ) : q6Eval x (q6C c) = (c : ℝ) := by
  rw [q6C, q6Eval_tuple]; norm_num

private lemma q6Eval_X (x : ℝ) : q6Eval x q6X = x := by
  rw [q6X, q6Eval_tuple]; norm_num

private lemma q6Eval_sumQ6 (x : ℝ) (f : ℕ → Q6) (n : ℕ) :
    q6Eval x (q6SumQ6 f n) = ∑ j ∈ Finset.range n, q6Eval x (f j) := by
  induction n with
  | zero => simp [q6SumQ6, q6Eval_zero]
  | succ n ih => rw [q6SumQ6, q6Eval_add, ih, Finset.sum_range_succ]

private noncomputable def q6ToPoly (a : Q6) : ℝ[X] :=
  ∑ d ∈ Finset.range 6, C (q6Coeff a d : ℝ) * X ^ d

private lemma coeff_q6ToPoly (a : Q6) (d : ℕ) : (q6ToPoly a).coeff d = (q6Coeff a d : ℝ) := by
  rw [q6ToPoly, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hd
  · rfl
  · rw [q6Coeff_eq_zero_of_ge a (by omega), Int.cast_zero]

private lemma eval_q6ToPoly (x : ℝ) (a : Q6) : (q6ToPoly a).eval x = q6Eval x a := by
  rw [q6ToPoly, ← coe_evalRingHom, map_sum, q6Eval]
  exact Finset.sum_congr rfl fun d _ ↦ by simp

private lemma q6Eval_mul (x : ℝ) {a b : Q6} {da db : ℕ} (ha : q6DegLe a da) (hb : q6DegLe b db)
    (hd : da + db ≤ 5) : q6Eval x (q6Mul a b) = q6Eval x a * q6Eval x b := by
  rw [← eval_q6ToPoly, ← eval_q6ToPoly, ← eval_q6ToPoly, ← eval_mul]
  refine congrArg (eval x) ?_
  ext d
  rw [coeff_q6ToPoly, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ (q6ToPoly a).coeff i *
      (q6ToPoly b).coeff j)]
  simp_rw [coeff_q6ToPoly]
  rcases lt_or_ge d 6 with hd6 | hd6
  · rw [q6Mul, q6Coeff_ofFn _ hd6, q6SumRange_eq_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Int.cast_mul _ _
  · rw [q6Coeff_eq_zero_of_ge _ hd6, Int.cast_zero]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases h : da < j
    · rw [ha j h, Int.cast_zero, zero_mul]
    · rw [hb (d - j) (by omega), Int.cast_zero, mul_zero]

private lemma q6DegLe_mul {a b : Q6} {da db : ℕ} (ha : q6DegLe a da) (hb : q6DegLe b db) :
    q6DegLe (q6Mul a b) (da + db) := fun d hd ↦ by
  rcases lt_or_ge d 6 with hd6 | hd6
  · rw [q6Mul, q6Coeff_ofFn _ hd6, q6SumRange_eq_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases h : da < j
    · rw [ha j h, zero_mul]
    · rw [hb (d - j) (by omega), mul_zero]
  · exact q6Coeff_eq_zero_of_ge _ hd6

private lemma q6DegLe_jmul {u v : ℕ → Q6} (hu : ∀ k, q6DegLe (u k) k) (hv : ∀ k, q6DegLe (v k) k)
    (k : ℕ) : q6DegLe (q6Jmul u v k) k := fun d hd ↦ by
  rw [q6Jmul, q6Coeff_sumQ6]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact q6DegLe_mul (hu j) (hv (k - j)) d (by omega)

private lemma q6Eval_jmul (x : ℝ) {u v : ℕ → Q6} (hu : ∀ k, q6DegLe (u k) k)
    (hv : ∀ k, q6DegLe (v k) k) {k : ℕ} (hk : k ≤ 5) :
    q6Eval x (q6Jmul u v k) = jmul (fun j ↦ q6Eval x (u j)) (fun j ↦ q6Eval x (v j)) k := by
  rw [q6Jmul, q6Eval_sumQ6, jmul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact q6Eval_mul x (hu j) (hv (k - j)) (by omega)

private lemma q6DegLe_jpow {u : ℕ → Q6} (hu : ∀ k, q6DegLe (u k) k) (e k : ℕ) :
    q6DegLe (q6Jpow u e k) k := by
  induction e generalizing k with
  | zero =>
    intro d hd; simp only [q6Jpow]
    split_ifs <;> simp [q6Coeff_C, q6Coeff_zero, show d ≠ 0 by omega]
  | succ e ih => exact q6DegLe_jmul ih hu k

private lemma q6Eval_jpow (x : ℝ) {u : ℕ → Q6} (hu : ∀ k, q6DegLe (u k) k) (e : ℕ) {k : ℕ}
    (hk : k ≤ 5) : q6Eval x (q6Jpow u e k) = jpow (fun j ↦ q6Eval x (u j)) e k := by
  induction e generalizing k with
  | zero => by_cases h : k = 0 <;> simp [q6Jpow, jpow, h, q6Eval_C, q6Eval_zero]
  | succ e ih =>
    rw [q6Jpow, jpow, q6Eval_jmul x (q6DegLe_jpow hu e) hu hk]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    dsimp only; rw [ih (by have := Finset.mem_range.mp hj; omega)]

private lemma q6DegLe_fall (s k : ℕ) : q6DegLe (q6Fall s k) k := by
  induction k with
  | zero => intro d hd; simp [q6Fall, q6Coeff_C, show d ≠ 0 by omega]
  | succ k ih =>
    exact q6DegLe_mul ih (fun d hd ↦ by
      simp [q6Coeff_sub, q6Coeff_X, q6Coeff_C, show d ≠ 1 by omega, show d ≠ 0 by omega])

private lemma q6Eval_fall (x : ℝ) (s : ℕ) {k : ℕ} (hk : k ≤ 5) :
    q6Eval x (q6Fall s k) = ∏ j ∈ Finset.range k, (x - ((s + j : ℕ) : ℝ)) := by
  induction k with
  | zero => simp [q6Fall, q6Eval_C]
  | succ k ih =>
    have hlin : q6DegLe (q6Sub q6X (q6C ((s + k : ℕ) : ℤ))) 1 := fun d hd ↦ by
      simp [q6Coeff_sub, q6Coeff_X, q6Coeff_C, show d ≠ 1 by omega, show d ≠ 0 by omega]
    rw [q6Fall, q6Eval_mul x (q6DegLe_fall s k) hlin hk, ih (by omega), Finset.prod_range_succ,
      q6Eval_sub, q6Eval_X, q6Eval_C]; simp

private lemma q6_jet_deg :
    ∀ i : Fin 6, ∀ m : Fin 6, ∀ d : Fin 6, m.1 < d.1 → q6Coeff (jetZ6 i.1 m.1) d.1 = 0 := by
  decide

private lemma q6_jet_eq :
    ∀ i : Fin 6, 1 ≤ i.1 → ∀ k : Fin 6, k.1 < i.1 + 1 →
      q6Smul 3 (q6Jmul (q6Jpow q6L0 2) (q6Euler i.1) k.1) =
        q6Smul 16 (q6Jmul (jetZ6 i.1) (q6Jpow q6W0 (i.1 + 1)) k.1) := by
  decide

private lemma coeff_mul_eq_jmul {p q : ℝ[X]} {u v : ℕ → ℝ} {m : ℕ}
    (hp : ∀ k ≤ m, p.coeff k = u k) (hq : ∀ k ≤ m, q.coeff k = v k) {k : ℕ} (hk : k ≤ m) :
    (p * q).coeff k = jmul u v k := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ p.coeff a * q.coeff b),
    jmul]
  exact Finset.sum_congr rfl fun j hj ↦ by
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hp j (hjle.trans hk), hq (k - j) ((Nat.sub_le k j).trans hk)]

private lemma coeff_pow_eq_jpow {p : ℝ[X]} {u : ℕ → ℝ} {m : ℕ}
    (hp : ∀ k ≤ m, p.coeff k = u k) (e : ℕ) {k : ℕ} (hk : k ≤ m) :
    (p ^ e).coeff k = jpow u e k := by
  induction e generalizing k with
  | zero => simp [jpow, coeff_one]
  | succ e ih => rw [pow_succ, jpow]; exact coeff_mul_eq_jmul (fun j hj ↦ ih hj) hp hk

private lemma jpow_scale {u : ℕ → ℝ} (c : ℝ) (e n : ℕ) :
    jpow (fun r ↦ c * u r) e n = c ^ e * jpow u e n := by
  induction e generalizing n with
  | zero => simp [jpow]
  | succ e ih =>
    simp only [jpow, jmul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [ih r, pow_succ]; ring

private lemma zWScale_div {m : ℕ} (hm : m ≤ 5) :
    1 / ((m + 2).factorial : ℝ) = (zWScale m : ℝ) / 5040 := by
  interval_cases m <;> norm_num [zWScale, Nat.factorial]

private lemma zTScale_div {m : ℕ} (hm : m ≤ 5) :
    1 / ((m + 1).factorial : ℝ) = (zTScale m : ℝ) / 5040 := by
  interval_cases m <;> norm_num [zTScale, Nat.factorial]

private lemma zPow5040_cast (e : ℕ) : (zPow5040 e : ℝ) = (5040 : ℝ) ^ e := by
  induction e with
  | zero => simp [zPow5040]
  | succ e ih => rw [zPow5040, Int.cast_mul, ih, pow_succ']; norm_num

private lemma taylor_jet_match {b : ℕ} [NeZero b] (hb : 1 < b) {i : ℕ} (hi1 : 1 ≤ i)
    (hi5 : i ≤ 5) (k : ℕ) (hk : k < i + 1) :
    (taylor 1 (rawMomentNumerPoly b i - (∑ j ∈ Finset.range (i + 1),
        C (q6Eval (b : ℝ) (jetZ6 i j) / (945 * (b : ℝ) * ((b : ℝ) - 1) ^ i)) * (X - 1) ^ j) *
        quotDenomPoly b ^ (i + 1))).coeff k = 0 := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub_cast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub hb.le, Nat.cast_one]
  have hbm1_ne : (b : ℝ) - 1 ≠ 0 := cast_sub_one_ne_zero hb
  have hk5 : k ≤ 5 := by omega
  let x : ℝ := (b : ℝ)
  let W := taylor (1 : ℝ) (quotDenomPoly b); let T := taylor (1 : ℝ) (tailPoly b)
  let L := taylor (1 : ℝ) (leadPoly b); let H := taylor (1 : ℝ) (hitTailPoly b)
  have hXdeg : q6DegLe q6X 1 := fun d hd ↦ by simp [q6Coeff_X, show d ≠ 1 by omega]
  have hWdeg : ∀ m, q6DegLe (q6W0 m) m := fun m d hd ↦ by
    simp [q6W0, q6Coeff_smul, q6DegLe_fall 2 m d hd]
  have hTdeg : ∀ m, q6DegLe (q6T0 m) m := fun m d hd ↦ by
    simp [q6T0, q6Coeff_smul, q6DegLe_fall 1 m d hd]
  have hLdeg : ∀ m, q6DegLe (q6L0 m) m := fun m d hd ↦ by
    cases m with
    | zero => simp [q6L0, q6Coeff_C, show d ≠ 0 by omega]
    | succ m =>
      simp only [q6L0, q6Coeff_smul]
      rw [q6DegLe_mul hXdeg (q6DegLe_fall 2 m) d (by omega), mul_zero]
  have hEdeg : ∀ m, q6DegLe (q6Euler i m) m := fun m d hd ↦ by
    have hC : ∀ c : ℤ, q6Coeff (if m = 0 then q6C c else q6Zero) d = 0 := fun c ↦ by
      split_ifs <;> simp [q6Coeff_C, q6Coeff_zero, show d ≠ 0 by omega]
    interval_cases i <;>
      simp [q6Euler, q6Coeff_add, q6Coeff_sub, q6Coeff_smul, hC, hTdeg m d hd,
        q6DegLe_jpow hTdeg _ m d hd]
  have hJdeg : ∀ m, q6DegLe (jetZ6 i m) m := fun m d hd ↦ by
    rcases lt_or_ge d 6 with hd6 | hd6
    · exact q6_jet_deg ⟨i, by omega⟩ ⟨m, by omega⟩ ⟨d, hd6⟩ hd
    · exact q6Coeff_eq_zero_of_ge _ hd6
  have hps : ∀ s m : ℕ, ∏ j ∈ Finset.range (m + s), (x - (j : ℝ)) =
      (∏ j ∈ Finset.range s, (x - (j : ℝ))) * ∏ j ∈ Finset.range m, (x - ((s + j : ℕ) : ℝ)) :=
    fun s m ↦ by rw [add_comm m s, Finset.prod_range_add]
  have hW_eq : ∀ m ≤ 5, W.coeff m = (x * (x - 1) / 5040) * q6Eval x (q6W0 m) := fun m hm ↦ by
    have haux : ∀ n, (taylor (1 : ℝ) (quotAux n)).coeff m =
        (((n + 1).choose (m + 2) : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp [quotAux, Nat.choose_eq_zero_of_lt (by omega : 1 < m + 2)]
      | succ n ih =>
        rw [quotAux_succ, map_add, coeff_add, ih, taylor_coeff_sum_range_X_pow,
          Nat.choose_succ_succ (n + 1) (m + 1), Nat.cast_add]
        ring
    have hW : W.coeff m = ((b.choose (m + 2) : ℕ) : ℝ) := by
      change (taylor (1 : ℝ) (quotAux (b - 1))).coeff m = _; rw [haux, Nat.sub_add_cancel hb.le]
    rw [hW, natChoose_cast_real, div_eq_mul_one_div, zWScale_div hm, q6W0, q6Eval_smul,
      q6Eval_fall x 2 hm]
    dsimp only [x] at hps ⊢
    rw [hps 2 m]
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
      Nat.cast_zero, sub_zero, Nat.cast_one]
    ring
  have hT_eq : ∀ m ≤ 5, T.coeff m = (1 / 5040) * q6Eval x (q6T0 m) := fun m hm ↦ by
    dsimp only [T]
    rw [tailPoly_def, ← Finset.mul_sum, taylor_mul, taylor_C, coeff_C_mul,
      taylor_coeff_sum_range_X_pow, natChoose_cast_real, div_eq_mul_one_div, zTScale_div hm,
      q6T0, q6Eval_smul, q6Eval_fall x 1 hm]
    dsimp only [x] at hps ⊢
    rw [hps 1 m]
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
      Nat.cast_zero, sub_zero]
    field_simp [hb_ne]
  have hIco : ∑ d ∈ Finset.Ico 1 b, (X : ℝ[X]) ^ d = (∑ d ∈ Finset.range b, X ^ d) - 1 := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hb.le, zero_add, pow_zero]; ring
  have hL_eq : ∀ m ≤ 5, L.coeff m = (1 / 5040) * q6Eval x (q6L0 m) := fun m hm ↦ by
    dsimp only [L]
    rw [leadPoly_def, ← Finset.mul_sum, hIco, taylor_mul, taylor_C, coeff_C_mul, map_sub,
      taylor_one, coeff_sub, taylor_coeff_sum_range_X_pow, coeff_C, hsub_cast,
      natChoose_cast_real]
    rcases m with _ | m
    · simp [q6L0, q6Eval_C, x]; field_simp [hbm1_ne]
    · have hm5 : m ≤ 5 := by omega
      rw [div_eq_mul_one_div, zWScale_div hm5, q6L0, q6Eval_smul,
        q6Eval_mul x hXdeg (q6DegLe_fall 2 m) (by omega), q6Eval_X, q6Eval_fall x 2 hm5]
      dsimp only [x] at hps ⊢
      rw [hps 2 m]
      simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
        Nat.cast_zero, sub_zero, Nat.cast_one, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]
      field_simp [hbm1_ne]
  have hH_eq : ∀ m ≤ 5, H.coeff m = ((x - 1) / (5040 * x)) * q6Eval x (q6L0 m) := fun m hm ↦ by
    have hL := hL_eq m hm; dsimp only [H, L, x] at hL ⊢
    rw [hitTailPoly_def, ← Finset.mul_sum, taylor_mul, taylor_C, coeff_C_mul]
    rw [leadPoly_def, ← Finset.mul_sum, taylor_mul, taylor_C, coeff_C_mul, hsub_cast] at hL
    have hsum : (taylor 1 (∑ d ∈ Finset.Ico 1 b, X ^ d)).coeff m =
        ((b : ℝ) - 1) * ((1 / 5040) * q6Eval (b : ℝ) (q6L0 m)) := by
      rw [← hL, ← mul_assoc, mul_inv_cancel₀ hbm1_ne, one_mul]
    rw [hsum]; field_simp [hb_ne]
  have hP_eq : ∀ m ≤ k, ((eulerNumerPoly i).comp T).coeff m =
      (1 / (5040 : ℝ) ^ i) * q6Eval x (q6Euler i m) := by
    intro m hm; have hm5 : m ≤ 5 := hm.trans hk5
    have hp : ∀ e, (T ^ e).coeff m = (1 / (5040 : ℝ) ^ e) * q6Eval x (q6Jpow q6T0 e m) :=
      fun e ↦ by
        rw [coeff_pow_eq_jpow hT_eq e hm5, jpow_scale (1 / 5040) e m,
          q6Eval_jpow x hTdeg e hm5, one_div_pow]
    have h1 : eulerNumerPoly 1 = C 2 - X := by simp [eulerNumerPoly_succ, C_ofNat]; ring
    have h2 : eulerNumerPoly 2 = C 4 - C 3 * X + X ^ 2 := by
      rw [eulerNumerPoly_succ 1, h1]; simp [C_ofNat]; ring
    have h3 : eulerNumerPoly 3 = C 8 - C 5 * X + C 4 * X ^ 2 - X ^ 3 := by
      rw [eulerNumerPoly_succ 2, h2]; simp [derivative_mul, C_ofNat]; ring
    have h4 : eulerNumerPoly 4 = C 16 + X + C 11 * X ^ 2 - C 5 * X ^ 3 + X ^ 4 := by
      rw [eulerNumerPoly_succ 3, h3]; simp [derivative_mul, C_ofNat]; ring
    have h5 : eulerNumerPoly 5 =
        C 32 + C 51 * X + C 46 * X ^ 2 - C 14 * X ^ 3 + C 6 * X ^ 4 - X ^ 5 := by
      rw [eulerNumerPoly_succ 4, h4]; simp [derivative_mul, C_ofNat]; ring
    have hT0 : T.coeff m = (1 / 5040) * q6Eval x (q6T0 m) := hT_eq m hm5
    interval_cases i
    · rw [h1]; simp only [sub_comp, C_comp, X_comp, coeff_sub, coeff_C, hT0, q6Euler, q6Eval_sub]
      split_ifs <;> simp [q6Eval_C, q6Eval_zero]; ring
    · rw [h2]; simp only [add_comp, sub_comp, mul_comp, C_comp, pow_comp, X_comp, coeff_add,
        coeff_sub, coeff_C_mul, coeff_C, hT0, hp 2, q6Euler, q6Eval_add, q6Eval_sub, q6Eval_smul]
      split_ifs <;> simp [q6Eval_C, q6Eval_zero, zPow5040_cast] <;> ring
    · rw [h3]; simp only [add_comp, sub_comp, mul_comp, C_comp, pow_comp, X_comp, coeff_add,
        coeff_sub, coeff_C_mul, coeff_C, hT0, hp 2, hp 3, q6Euler, q6Eval_add, q6Eval_sub,
        q6Eval_smul]
      split_ifs <;> simp [q6Eval_C, q6Eval_zero, zPow5040_cast] <;> ring
    · rw [h4]; simp only [add_comp, sub_comp, mul_comp, C_comp, pow_comp, X_comp, coeff_add,
        coeff_sub, coeff_C_mul, coeff_C, hT0, hp 2, hp 3, hp 4, q6Euler, q6Eval_add, q6Eval_sub,
        q6Eval_smul]
      split_ifs <;> simp [q6Eval_C, q6Eval_zero, zPow5040_cast] <;> ring
    · rw [h5]; simp only [add_comp, sub_comp, mul_comp, C_comp, pow_comp, X_comp, coeff_add,
        coeff_sub, coeff_C_mul, coeff_C, hT0, hp 2, hp 3, hp 4, hp 5, q6Euler, q6Eval_add,
        q6Eval_sub, q6Eval_smul]
      split_ifs <;> simp [q6Eval_C, q6Eval_zero, zPow5040_cast] <;> ring
  have hLH : ∀ m ≤ k, (L * H).coeff m =
      ((x - 1) / (5040 ^ 2 * x)) * q6Eval x (q6Jpow q6L0 2 m) := fun m hm ↦ by
    rw [q6Eval_jpow x hLdeg 2 (hm.trans hk5), coeff_mul_eq_jmul hL_eq hH_eq (hm.trans hk5)]
    simp only [jpow, jmul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : ∑ r ∈ Finset.range (j + 1), (if r = 0 then (1 : ℝ) else 0) *
        q6Eval x (q6L0 (j - r)) = q6Eval x (q6L0 j) := by
      rw [Finset.sum_eq_single 0 (fun r _ hr ↦ by simp [hr]) (by simp)]; simp
    rw [hj]; field_simp [hb_ne]
  have hvan : ∀ m < i + 1, (taylor (1 : ℝ) ((1 - tailPoly b) ^ (i + 1))).coeff m = 0 := by
    intro m hm
    have h1 : C ((b : ℝ) ^ (i + 1)) * (1 - tailPoly b) ^ (i + 1) =
        (1 - X) ^ (i + 1) * quotDenomPoly b ^ (i + 1) := by
      rw [← mul_pow, ← C_mul_one_sub_tailPoly hb.le, mul_pow, ← map_pow]
    have h2 := congrArg (fun p : ℝ[X] ↦ (taylor (1 : ℝ) p).coeff m) h1
    have h1m : taylor (1 : ℝ) ((1 - X : ℝ[X]) ^ (i + 1)) =
        C ((-1 : ℝ) ^ (i + 1)) * X ^ (i + 1) := by
      rw [taylor_pow, map_sub, taylor_one, taylor_X,
        show C (1 : ℝ) - (X + C 1) = C (-1 : ℝ) * X by simp, mul_pow, ← map_pow]
    rw [taylor_mul, taylor_C, coeff_C_mul, taylor_mul, h1m, coeff_mul,
      Finset.sum_eq_zero (fun uv huv ↦ by
        have : uv.1 < i + 1 := by have := Finset.mem_antidiagonal.mp huv; omega
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero,
          zero_mul])] at h2
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hb_ne)
  have hLHS : (taylor 1 (rawMomentNumerPoly b i)).coeff k =
      (x ^ i * (x - 1) / (5040 : ℝ) ^ (i + 2)) *
        q6Eval x (q6Jmul (q6Jpow q6L0 2) (q6Euler i) k) := by
    rw [rawMomentNumerPoly_def, taylor_mul, taylor_C, coeff_C_mul, map_add, coeff_add, taylor_mul,
      coeff_mul, Finset.sum_eq_zero (fun uv huv ↦ by
        rw [hvan uv.1 (by have := Finset.mem_antidiagonal.mp huv; omega), zero_mul]),
      zero_add, taylor_mul, taylor_mul,
      show taylor (1 : ℝ) ((eulerNumerPoly i).comp (tailPoly b)) = (eulerNumerPoly i).comp T by
        rw [taylor_apply, comp_assoc]; rfl,
      coeff_mul_eq_jmul hLH hP_eq le_rfl, q6Eval_jmul x (q6DegLe_jpow hLdeg 2) hEdeg hk5,
      jmul, jmul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [x]; rw [pow_add (5040 : ℝ) i 2, pow_succ x i]; field_simp [hb_ne]; ring
  have hJc : ∀ j ≤ k, (taylor 1 (∑ r ∈ Finset.range (i + 1),
      C (q6Eval x (jetZ6 i r) / (945 * x * (x - 1) ^ i)) * (X - 1) ^ r)).coeff j =
      q6Eval x (jetZ6 i j) / (945 * x * (x - 1) ^ i) := fun j hj ↦ by
    simp only [map_sum, finsetSum_coeff, taylor_mul, taylor_C, taylor_pow, map_sub, taylor_X,
      taylor_one, add_sub_cancel_right, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]; simp [lt_of_le_of_lt hj hk]
  have hWpow : ∀ m ≤ k, (W ^ (i + 1)).coeff m =
      (x * (x - 1) / 5040) ^ (i + 1) * q6Eval x (q6Jpow q6W0 (i + 1) m) := fun m hm ↦ by
    rw [coeff_pow_eq_jpow hW_eq (i + 1) (hm.trans hk5), jpow_scale _ (i + 1) m,
      q6Eval_jpow x hWdeg (i + 1) (hm.trans hk5)]
  have hRHS : (taylor 1 ((∑ j ∈ Finset.range (i + 1),
        C (q6Eval x (jetZ6 i j) / (945 * x * (x - 1) ^ i)) * (X - 1) ^ j) *
        quotDenomPoly b ^ (i + 1))).coeff k =
      (x ^ i * (x - 1) / (945 * (5040 : ℝ) ^ (i + 1))) *
        q6Eval x (q6Jmul (jetZ6 i) (q6Jpow q6W0 (i + 1)) k) := by
    rw [taylor_mul, taylor_pow, coeff_mul_eq_jmul hJc hWpow le_rfl,
      q6Eval_jmul x hJdeg (q6DegLe_jpow hWdeg (i + 1)) hk5, jmul, jmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_pow, mul_pow]; dsimp only [x]; field_simp [hb_ne, hbm1_ne]; ring
  have hjet := congrArg (q6Eval x) (q6_jet_eq ⟨i, by omega⟩ hi1 ⟨k, by omega⟩ hk)
  dsimp only at hjet
  rw [q6Eval_smul, q6Eval_smul] at hjet
  push_cast at hjet
  have hjet' : q6Eval x (q6Jmul (q6Jpow q6L0 2) (q6Euler i) k) =
      (16 / 3 : ℝ) * q6Eval x (q6Jmul (jetZ6 i) (q6Jpow q6W0 (i + 1)) k) := by linarith
  rw [map_sub, coeff_sub, sub_eq_zero, hLHS, hRHS, hjet', pow_succ (5040 : ℝ) (i + 1)]
  ring

private def chooseZ6 : ℕ → Q6
  | 0 => (120, 0, 0, 0, 0, 0) | 1 => (120, 120, 0, 0, 0, 0)
  | 2 => (120, 180, 60, 0, 0, 0) | 3 => (120, 220, 120, 20, 0, 0)
  | 4 => (120, 250, 175, 50, 5, 0) | 5 => (120, 274, 225, 85, 15, 1)
  | _ => q6Zero

private def rawPolyZ6 : ℕ → ℕ → Q6
  | 1, 0 => (-1575, 315, 0, 0, 0, 0) | 1, 1 => (1890, 0, 0, 0, 0, 0)
  | 2, 0 => (2835, -2520, 315, 0, 0, 0) | 2, 1 => (-5670, 1890, 0, 0, 0, 0)
  | 2, 2 => (3780, 0, 0, 0, 0, 0)
  | 3, 0 => (-5271, 9009, -4221, 399, 0, 0)
  | 3, 1 => (14490, -16380, 3150, 0, 0, 0) | 3, 2 => (-15120, 7560, 0, 0, 0, 0)
  | 3, 3 => (7560, 0, 0, 0, 0, 0)
  | 4, 0 => (10003, -26222, 23478, -7742, 595, 0)
  | 4, 1 => (-34230, 68670, -42210, 6090, 0, 0)
  | 4, 2 => (49140, -68040, 18900, 0, 0, 0) | 4, 3 => (-35280, 25200, 0, 0, 0, 0)
  | 4, 4 => (15120, 0, 0, 0, 0, 0)
  | 5, 0 => (-19255, 68735, -93630, 58970, -15475, 975)
  | 5, 1 => (78330, -231840, 246960, -110040, 13230, 0)
  | 5, 2 => (-137760, 320040, -246960, 51240, 0, 0)
  | 5, 3 => (138600, -226800, 88200, 0, 0, 0) | 5, 4 => (-75600, 75600, 0, 0, 0, 0)
  | 5, 5 => (30240, 0, 0, 0, 0, 0) | _, _ => q6Zero

private def zAltSign : ℕ → ℤ
  | 0 => 1 | k + 1 => -zAltSign k

private lemma zAltSign_cast (k : ℕ) : (zAltSign k : ℝ) = (-1 : ℝ) ^ k := by
  induction k with
  | zero => simp [zAltSign]
  | succ k ih => rw [zAltSign, Int.cast_neg, ih, pow_succ']; ring

private lemma q6_sum_jet_eq :
    ∀ i : Fin 6, 1 ≤ i.1 → ∀ r : Fin 6, ∀ d : Fin 6,
      q6SumRange (fun k ↦ zAltSign k * q6Coeff (jetZ6 i.1 k) d.1 *
        q6Coeff (chooseZ6 (i.1 - k)) r.1) (i.1 + 1) =
        240 * q6Coeff (rawPolyZ6 i.1 r.1) d.1 := by
  decide

private lemma sum_jetCoeff_eq_rawMomentPoly {b : ℝ} (hb0 : b ≠ 0) (hb1 : b - 1 ≠ 0)
    {i : ℕ} (hi1 : 1 ≤ i) (hi5 : i ≤ 5) (n : ℕ) :
    ∑ k ∈ Finset.range (i + 1),
        (-1 : ℝ) ^ k * (q6Eval b (jetZ6 i k) / (945 * b * (b - 1) ^ i)) *
          (((n + (i - k)).choose (i - k) : ℕ) : ℝ) =
      (2 / b) * rawMomentPoly b i (n : ℝ) := by
  have hch : ∀ m ≤ 5, (((n + m).choose m : ℕ) : ℝ) =
      (1 / 120) * q6Eval (n : ℝ) (chooseZ6 m) := fun m hm ↦ by
    rw [natChoose_cast_real]
    interval_cases m <;>
      simp only [chooseZ6, q6Eval_tuple, Finset.prod_range_succ, Finset.range_zero,
        Finset.prod_empty, Nat.factorial] <;> norm_num <;> ring
  have hraw : rawMomentPoly b i (n : ℝ) =
      (∑ r ∈ Finset.range 6, q6Eval b (rawPolyZ6 i r) * (n : ℝ) ^ r) /
        (945 * (b - 1) ^ i) := by
    interval_cases i <;>
      simp only [rawMomentPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, pow_zero, pow_one, mul_one, rawPolyZ6, q6Zero, q6Eval_tuple] <;>
      field_simp [hb1] <;> ring
  rw [hraw]
  have hsum : ∑ k ∈ Finset.range (i + 1), (-1 : ℝ) ^ k * q6Eval b (jetZ6 i k) *
      (((n + (i - k)).choose (i - k) : ℕ) : ℝ) =
      2 * ∑ r ∈ Finset.range 6, q6Eval b (rawPolyZ6 i r) * (n : ℝ) ^ r := by
    calc ∑ k ∈ Finset.range (i + 1), (-1 : ℝ) ^ k * q6Eval b (jetZ6 i k) *
            (((n + (i - k)).choose (i - k) : ℕ) : ℝ)
        = ∑ k ∈ Finset.range (i + 1), ∑ d ∈ Finset.range 6, ∑ r ∈ Finset.range 6,
            ((1 / 120 : ℝ) * ((-1 : ℝ) ^ k * (q6Coeff (jetZ6 i k) d : ℝ) *
              (q6Coeff (chooseZ6 (i - k)) r : ℝ))) * (b ^ d * (n : ℝ) ^ r) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [hch (i - k) (by omega), q6Eval, q6Eval]
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ r ∈ Finset.range 6, ∑ d ∈ Finset.range 6,
            ((1 / 120 : ℝ) * ∑ k ∈ Finset.range (i + 1),
              (-1 : ℝ) ^ k * (q6Coeff (jetZ6 i k) d : ℝ) *
                (q6Coeff (chooseZ6 (i - k)) r : ℝ)) * (b ^ d * (n : ℝ) ^ r) := by
          rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.range (i + 1))]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun d _ ↦ by
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = 2 * ∑ r ∈ Finset.range 6, q6Eval b (rawPolyZ6 i r) * (n : ℝ) ^ r := by
          simp_rw [q6Eval, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun d hd ↦ ?_
          have hr6 : r < 6 := Finset.mem_range.mp hr
          have hd6 : d < 6 := Finset.mem_range.mp hd
          have hq := congrArg (fun z : ℤ ↦ (z : ℝ))
            (q6_sum_jet_eq ⟨i, by omega⟩ hi1 ⟨r, hr6⟩ ⟨d, hd6⟩)
          dsimp only at hq
          rw [q6SumRange_eq_sum, Int.cast_sum, Int.cast_mul, Int.cast_ofNat] at hq
          have hq' : (∑ k ∈ Finset.range (i + 1),
              (-1 : ℝ) ^ k * (q6Coeff (jetZ6 i k) d : ℝ) *
                (q6Coeff (chooseZ6 (i - k)) r : ℝ)) =
              240 * (q6Coeff (rawPolyZ6 i r) d : ℝ) := by
            rw [← hq]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            push_cast; rw [zAltSign_cast]
          rw [← Finset.mul_sum, hq']; ring
  calc ∑ k ∈ Finset.range (i + 1),
          (-1 : ℝ) ^ k * (q6Eval b (jetZ6 i k) / (945 * b * (b - 1) ^ i)) *
            (((n + (i - k)).choose (i - k) : ℕ) : ℝ)
      = (∑ k ∈ Finset.range (i + 1), (-1 : ℝ) ^ k * q6Eval b (jetZ6 i k) *
          (((n + (i - k)).choose (i - k) : ℕ) : ℝ)) / (945 * b * (b - 1) ^ i) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (2 * ∑ r ∈ Finset.range 6, q6Eval b (rawPolyZ6 i r) * (n : ℝ) ^ r) /
          (945 * b * (b - 1) ^ i) := by rw [hsum]
    _ = 2 / b * ((∑ r ∈ Finset.range 6, q6Eval b (rawPolyZ6 i r) * (n : ℝ) ^ r) /
          (945 * (b - 1) ^ i)) := by field_simp [hb0, hb1]

/-- Exponential asymptotic expansion of `rawMomentSum b hb i n` for `1 ≤ i ≤ 5`:
`rawMomentSum b hb i n = (2 / b) * rawMomentPoly b i n + O(α^n)`. -/
theorem rawMomentSum_asymptotic (b : ℕ) [NeZero b] (hb : 1 < b) {i : ℕ} (hi1 : 1 ≤ i)
    (hi5 : i ≤ 5) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, |rawMomentSum b hb i n - (2 / (b : ℝ)) * rawMomentPoly (b : ℝ) i (n : ℝ)| ≤
        C * α ^ n := by
  obtain ⟨α, hα0, hα1, C, hC, hbound⟩ :=
    exists_coeff_binom_mul_poly_div_quotDenomPoly_pow_asymptotic hb i (rawMomentNumerPoly b i)
      (fun j ↦ q6Eval (b : ℝ) (jetZ6 i j) / (945 * (b : ℝ) * ((b : ℝ) - 1) ^ i))
      (fun k hk ↦ taylor_jet_match hb hi1 hi5 k hk)
  refine ⟨α, hα0, hα1, C, hC, fun n ↦ ?_⟩
  have hn := hbound n
  rwa [← rawMomentSeries_eq_binom_mul b hb hi1, coeff_rawMomentSeries,
    sum_jetCoeff_eq_rawMomentPoly (Nat.cast_ne_zero.mpr (by omega)) (cast_sub_one_ne_zero hb)
      hi1 hi5 n] at hn

private lemma exists_poly_mul_geom_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (d : ℕ) :
    ∃ α : ℝ, ρ < α ∧ α < 1 ∧ ∃ K : ℝ, 0 < K ∧
      ∀ n : ℕ, ((n : ℝ) + 1) ^ d * ρ ^ n ≤ K * α ^ n := by
  let α : ℝ := (ρ + 1) / 2; have hρα : ρ < α := by dsimp only [α]; linarith
  have hα0 : 0 < α := hρ0.trans hρα
  have hs : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ d * (ρ / α) ^ n := by
    have hratio : ‖ρ / α‖ < 1 := by
      rw [Real.norm_of_nonneg (div_nonneg hρ0.le hα0.le), div_lt_one hα0]; exact hρα
    refine (((summable_nat_add_iff (k := 1) (f := fun n ↦ (n : ℝ) ^ d * (ρ / α) ^ n)).mpr
      (summable_pow_mul_geometric_of_norm_lt_one d hratio)).mul_left (ρ / α)⁻¹).congr fun n ↦ ?_
    rw [pow_succ]; field_simp [div_ne_zero hρ0.ne' hα0.ne']
  refine ⟨α, hρα, by dsimp only [α]; linarith,
    max 1 (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ d * (ρ / α) ^ n),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n ↦ ?_⟩
  have hle : ((n : ℝ) + 1) ^ d * (ρ / α) ^ n ≤
      max 1 (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ d * (ρ / α) ^ n) := by
    rw [show ((n : ℝ) + 1) ^ d = ((n + 1 : ℕ) : ℝ) ^ d by push_cast; rfl]
    exact (hs.le_tsum n fun m _ ↦ by positivity).trans (le_max_right _ _)
  have hmul := mul_le_mul_of_nonneg_right hle (pow_pos hα0 n).le
  rwa [mul_assoc, div_pow, div_mul_cancel₀ _ (pow_pos hα0 n).ne'] at hmul

private lemma rawMomentPoly_abs_le {b : ℝ} (hb0 : b ≠ 0) (hb1 : b - 1 ≠ 0)
    {i : ℕ} (hi1 : 1 ≤ i) (hi5 : i ≤ 5) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, |rawMomentPoly b i (n : ℝ)| ≤ M * ((n : ℝ) + 1) ^ 5 := by
  let S : ℝ := ∑ k ∈ Finset.range (i + 1), |q6Eval b (jetZ6 i k) / (945 * b * (b - 1) ^ i)|
  refine ⟨1 + (|b| / 2) * S * 5 ^ 5, by positivity, fun n ↦ ?_⟩
  have hrep : rawMomentPoly b i (n : ℝ) = (b / 2) * ∑ k ∈ Finset.range (i + 1),
      (-1 : ℝ) ^ k * (q6Eval b (jetZ6 i k) / (945 * b * (b - 1) ^ i)) *
        (((n + (i - k)).choose (i - k) : ℕ) : ℝ) := by
    rw [sum_jetCoeff_eq_rawMomentPoly hb0 hb1 hi1 hi5 n]; field_simp [hb0]
  have hch : ∀ m ≤ 5, (((n + m).choose m : ℕ) : ℝ) ≤ 5 ^ 5 * ((n : ℝ) + 1) ^ 5 := fun m hm ↦ by
    have h1 : (n + m).choose m ≤ (n + m) ^ m := by
      calc (n + m).choose m ≤ m.factorial * (n + m).choose m :=
            Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)
        _ = (n + m).descFactorial m := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
        _ ≤ (n + m) ^ m := Nat.descFactorial_le_pow _ _
    calc (((n + m).choose m : ℕ) : ℝ) ≤ ((n + m : ℕ) : ℝ) ^ m := by exact_mod_cast h1
      _ ≤ (5 * ((n : ℝ) + 1)) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by push_cast; linarith [show (m : ℝ) ≤ 5 by exact_mod_cast hm]) m
      _ ≤ (5 * ((n : ℝ) + 1)) ^ 5 :=
          pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hm
      _ = 5 ^ 5 * ((n : ℝ) + 1) ^ 5 := mul_pow _ _ _
  rw [hrep, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc |b| / 2 * |∑ k ∈ Finset.range (i + 1), (-1 : ℝ) ^ k *
          (q6Eval b (jetZ6 i k) / (945 * b * (b - 1) ^ i)) *
            (((n + (i - k)).choose (i - k) : ℕ) : ℝ)|
      ≤ |b| / 2 * ∑ k ∈ Finset.range (i + 1),
          |q6Eval b (jetZ6 i k) / (945 * b * (b - 1) ^ i)| * (5 ^ 5 * ((n : ℝ) + 1) ^ 5) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((n + (i - k)).choose (i - k)))]
            exact mul_le_mul_of_nonneg_left (hch (i - k) (by omega)) (abs_nonneg _)))
          (by positivity)
    _ ≤ (1 + (|b| / 2) * S * 5 ^ 5) * ((n : ℝ) + 1) ^ 5 := by
          rw [← Finset.sum_mul]; dsimp only [S]
          have : 0 ≤ ((n : ℝ) + 1) ^ 5 := by positivity
          nlinarith

/-- Exponential asymptotic formula for the conditional `i`-th raw moment
`moment (seqEvilLocReal b n) i (condEvilDigitMeasure b hb n)` (`i = 0, 1, 2, 3, 4, 5`). -/
theorem moment_seqEvilLocReal_asymptotic (b : ℕ) [NeZero b] (hb : 1 < b) {i : ℕ} (hi : i ≤ 5) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |moment (seqEvilLocReal b n) i (condEvilDigitMeasure b hb n) -
        rawMomentPoly (b : ℝ) i (n : ℝ)| ≤ C * α ^ n := by
  rcases eq_or_ne i 0 with rfl | hi0
  · refine ⟨1 / 2, by norm_num, by norm_num, 1, zero_lt_one, fun n ↦ ?_⟩
    rw [moment_seqEvilLocReal, rawMomentSum_zero, div_self (evilProb_pos b hb n).ne',
      rawMomentPoly_zero, sub_self, abs_zero]; positivity
  · obtain ⟨α₀, hα₀0, hα₀1, C₀, hC₀, hprob⟩ := evilProb_asymptotic b hb
    obtain ⟨α₁, hα₁0, hα₁1, C₁, hC₁, hraw⟩ :=
      rawMomentSum_asymptotic b hb (Nat.pos_of_ne_zero hi0) hi
    let ρ : ℝ := max α₀ α₁; have hρ0 : 0 < ρ := lt_of_lt_of_le hα₀0 (le_max_left _ _)
    obtain ⟨α, hρα, hα1, K, hK, hpoly⟩ := exists_poly_mul_geom_le hρ0 (max_lt hα₀1 hα₁1) 5
    have hα0 : 0 < α := hρ0.trans hρα
    obtain ⟨M, hM, hMbound⟩ := rawMomentPoly_abs_le (Nat.cast_ne_zero.mpr (by omega))
      (cast_sub_one_ne_zero hb) (Nat.pos_of_ne_zero hi0) hi
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (show Tendsto (fun n : ℕ ↦ C₀ * α₀ ^ n) atTop (𝓝 0)
      by simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hα₀0.le hα₀1))
      (1 / (b : ℝ)) (by positivity)
    have htail : ∀ n ≥ N, 1 / (b : ℝ) ≤ evilProb b hb n := fun n hn ↦ by
      have hd := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hd
      have hp := (abs_sub_le_iff.mp (hprob n)).2
      have : 2 / (b : ℝ) = 1 / (b : ℝ) + 1 / (b : ℝ) := by ring
      linarith
    obtain ⟨d, hd_pos, hd_le⟩ : ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, d ≤ evilProb b hb n := by
      by_cases hN0 : N = 0
      · exact ⟨1 / (b : ℝ), by positivity, fun n ↦ htail n (by omega)⟩
      · refine ⟨min (1 / (b : ℝ))
          ((Finset.range N).inf' (Finset.nonempty_range_iff.mpr hN0) (evilProb b hb)),
          lt_min (by positivity) ((Finset.lt_inf'_iff _).mpr fun n _ ↦ evilProb_pos b hb n),
          fun n ↦ ?_⟩
        by_cases hn : n < N
        · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr hn))
        · exact (min_le_left _ _).trans (htail n (by omega))
    refine ⟨α, hα0, hα1, (C₁ + C₀ * M * K) / d, div_pos (by positivity) hd_pos, fun n ↦ ?_⟩
    rw [moment_seqEvilLocReal]
    have ha_pos : 0 < evilProb b hb n := evilProb_pos b hb n
    rw [show rawMomentSum b hb i n / evilProb b hb n - rawMomentPoly (b : ℝ) i (n : ℝ) =
        ((rawMomentSum b hb i n - (2 / (b : ℝ)) * rawMomentPoly (b : ℝ) i (n : ℝ)) -
          (evilProb b hb n - 2 / (b : ℝ)) * rawMomentPoly (b : ℝ) i (n : ℝ)) /
          evilProb b hb n by field_simp [ha_pos.ne']; ring, abs_div, abs_of_pos ha_pos]
    have h1 : |rawMomentSum b hb i n - (2 / (b : ℝ)) * rawMomentPoly (b : ℝ) i (n : ℝ)| ≤
        C₁ * α ^ n := (hraw n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hα₁0.le ((le_max_right α₀ α₁).trans hρα.le) n) hC₁.le)
    have h2 : |(evilProb b hb n - 2 / (b : ℝ)) * rawMomentPoly (b : ℝ) i (n : ℝ)| ≤
        C₀ * M * K * α ^ n := by
      rw [abs_mul]
      calc |evilProb b hb n - 2 / (b : ℝ)| * |rawMomentPoly (b : ℝ) i (n : ℝ)|
          ≤ (C₀ * α₀ ^ n) * (M * ((n : ℝ) + 1) ^ 5) :=
            mul_le_mul (hprob n) (hMbound n) (abs_nonneg _) (by positivity)
        _ ≤ (C₀ * ρ ^ n) * (M * ((n : ℝ) + 1) ^ 5) := by gcongr; exact le_max_left α₀ α₁
        _ = C₀ * M * (((n : ℝ) + 1) ^ 5 * ρ ^ n) := by ring
        _ ≤ C₀ * M * (K * α ^ n) := mul_le_mul_of_nonneg_left (hpoly n) (by positivity)
        _ = C₀ * M * K * α ^ n := by ring
    have hnum := (abs_sub _ _).trans (add_le_add h1 h2)
    calc _ ≤ ((C₁ + C₀ * M * K) * α ^ n) / d :=
          div_le_div₀ (by positivity) (by linarith) hd_pos (hd_le n)
      _ = (C₁ + C₀ * M * K) / d * α ^ n := by ring

/-- Exponential asymptotic formula for the conditional `i`-th raw moment
`moment (evilLocReal b n) i (condEvilLebIco1 b n)` on `[1, b)` (`i = 0, 1, 2, 3, 4, 5`). -/
theorem moment_evilLocReal_ico1_asymptotic {b : ℕ} [NeZero b] (hb : 1 < b) {i : ℕ} (hi : i ≤ 5) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |moment (evilLocReal b n) i (condEvilLebIco1 b n) -
        rawMomentPoly (b : ℝ) i (n : ℝ)| ≤ C * α ^ n := by
  obtain ⟨α, hα0, hα1, C, hC, h⟩ := moment_seqEvilLocReal_asymptotic b hb hi
  exact ⟨α, hα0, hα1, C, hC, fun n ↦ by
    rw [moment_evilLocReal_ico1 hb n i, ← moment_seqEvilLocReal b hb n i]; exact h n⟩

/-- Exponential asymptotic formula for the conditional `i`-th raw moment
`moment (evilLocReal b n) i (condEvilLebIco01 b n)` on `[0, 1)` (`i = 0, 1, 2, 3, 4, 5`). -/
theorem moment_evilLocReal_ico01_asymptotic {b : ℕ} [NeZero b] (hb : 1 < b) {i : ℕ} (hi : i ≤ 5) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |moment (evilLocReal b n) i (condEvilLebIco01 b n) -
        rawMomentPoly (b : ℝ) i (n : ℝ)| ≤ C * α ^ n := by
  obtain ⟨α, hα0, hα1, C, hC, h⟩ := moment_seqEvilLocReal_asymptotic b hb hi
  exact ⟨α, hα0, hα1, C, hC, fun n ↦ by
    rw [moment_evilLocReal_ico01 hb n i, ← moment_seqEvilLocReal b hb n i]; exact h n⟩

end Papers.arxiv_2510_03940

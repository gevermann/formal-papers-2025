module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doron Zeilberger, "Every Fifth Real Number
   is Evil", arXiv:2510.03940, https://arxiv.org/abs/2510.03940. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2510_03940.GeneratingFunctions

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Bivariate Probability Generating Function `H_b(x, t)` (Theorem 2)

This module formalizes the bivariate probability generating function `H_b(x, t)` (Theorem 2)
from `hodes.tex` (`arXiv:2510.03940`) in formal bivariate power
series `(ℝ⟦X⟧)⟦X⟧` and convergent complex and real double-sum forms on `‖x‖ < 1`, `‖t‖ ≤ 1`,
and deduces Theorem 1 (`t = 1` specialization).

## Main declarations

* `Papers.«arxiv-2510.03940».evilBivarSeries`: bivariate generating series `H_b(X, T)` in
  `(ℝ⟦X⟧)⟦X⟧`.
* `Papers.«arxiv-2510.03940».theorem2_bivarPowerSeries_geometric`,
  `Papers.«arxiv-2510.03940».theorem2_bivarPowerSeries`: formal bivariate power series identities.
* `Papers.«arxiv-2510.03940».bivarDenom_complex_ne_zero`,
  `Papers.«arxiv-2510.03940».summable_evilHitProb_mul_pow_complex`,
  `Papers.«arxiv-2510.03940».theorem2_complex_swap`,
  `Papers.«arxiv-2510.03940».theorem2_complex`,
  `Papers.«arxiv-2510.03940».summable_evilHitProb_mul_pow_real`,
  `Papers.«arxiv-2510.03940».theorem2_real_swap`,
  `Papers.«arxiv-2510.03940».theorem2_real`: convergent complex and real identities on `‖x‖ < 1`,
  `‖t‖ ≤ 1`.
* `Papers.«arxiv-2510.03940».theorem2_eval_one_eq_theorem1`,
  `Papers.«arxiv-2510.03940».theorem1_complex_from_theorem2`: specializing `t = 1` in Theorem 2
  yields Theorem 1.

## Source correspondence

* `hodes.tex` (`arXiv:2510.03940`):
  - Theorem 2 (lines 103-146): `evilBivarSeries`, `theorem2_bivarPowerSeries_geometric`,
    `theorem2_bivarPowerSeries`, `theorem2_complex`, `theorem2_real`,
    `theorem2_eval_one_eq_theorem1`, `theorem1_complex_from_theorem2`.

## Formalization notes

None in the sections formalized in this module.
-/

public section

namespace Papers.arxiv_2510_03940

open MeasureTheory Filter
open scoped BigOperators PowerSeries Topology

/-! ### Bivariate probability generating function `H_b(x, t)` (Theorem 2) -/

section TheoremTwo

/-- Bivariate probability generating series `H_b(X, T) := ∑_k (∑_n A_b(n, k) X^n) T^k`
in `(ℝ⟦X⟧)⟦X⟧`, where the outer indeterminate represents `t` and the inner indeterminate
represents `x`. -/
noncomputable def evilBivarSeries (b : ℕ) : (ℝ⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun k ↦ (slicePoly b k : ℝ⟦X⟧)

/-- Definitional expansion of `evilBivarSeries`. -/
theorem evilBivarSeries_def (b : ℕ) :
    evilBivarSeries b = PowerSeries.mk fun k ↦ (slicePoly b k : ℝ⟦X⟧) :=
  (rfl)

/-- Bivariate coefficient extraction for `evilBivarSeries b`: the `(n, k)` coefficient
equals `evilHitProb b hb n k`. -/
@[simp, grind =]
theorem coeff_coeff_evilBivarSeries (b : ℕ) [NeZero b] (hb : 1 < b) (n k : ℕ) :
    PowerSeries.coeff n (PowerSeries.coeff k (evilBivarSeries b)) = evilHitProb b hb n k := by
  rw [evilBivarSeries_def, PowerSeries.coeff_mk, Polynomial.coeff_coe,
    coeff_slicePoly_eq_evilHitProb b hb n k]

/-- Geometric-series form of the bivariate generating series `H_b(X, T)` in `(ℝ⟦X⟧)⟦X⟧`. -/
theorem theorem2_bivarPowerSeries_geometric (b : ℕ) :
    evilBivarSeries b =
      1 + PowerSeries.C (leadPoly b : ℝ⟦X⟧) * PowerSeries.X +
        PowerSeries.X ^ 2 * PowerSeries.C ((leadPoly b : ℝ⟦X⟧) * (hitTailPoly b : ℝ⟦X⟧)) *
          Ring.inverse (1 - PowerSeries.C (tailPoly b : ℝ⟦X⟧) * PowerSeries.X) := by
  let T : ℝ⟦X⟧ := (tailPoly b : ℝ⟦X⟧)
  have hu : IsUnit (1 - PowerSeries.C T * PowerSeries.X : (ℝ⟦X⟧)⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, PowerSeries.constantCoeff_one,
      map_mul, PowerSeries.constantCoeff_X, mul_zero, sub_zero]
    exact isUnit_one
  have hmul : PowerSeries.mk (fun m ↦ T ^ m) * (1 - PowerSeries.C T * PowerSeries.X) = 1 :=
    TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one T
  have hinv : Ring.inverse (1 - PowerSeries.C T * PowerSeries.X) =
      PowerSeries.mk fun m ↦ T ^ m := by
    calc
      Ring.inverse (1 - PowerSeries.C T * PowerSeries.X)
        = 1 * Ring.inverse (1 - PowerSeries.C T * PowerSeries.X) := (one_mul _).symm
      _ = (PowerSeries.mk fun m ↦ T ^ m) * (1 - PowerSeries.C T * PowerSeries.X) *
            Ring.inverse (1 - PowerSeries.C T * PowerSeries.X) := by
          nth_rw 1 [← hmul]
      _ = (PowerSeries.mk fun m ↦ T ^ m) *
            ((1 - PowerSeries.C T * PowerSeries.X) *
              Ring.inverse (1 - PowerSeries.C T * PowerSeries.X)) := by
          rw [mul_assoc]
      _ = PowerSeries.mk fun m ↦ T ^ m := by
          rw [Ring.mul_inverse_cancel _ hu, mul_one]
  rw [hinv]
  refine PowerSeries.ext fun k ↦ ?_
  rcases k with _ | _ | m
  · simp [evilBivarSeries_def]
  · rw [evilBivarSeries_def, PowerSeries.coeff_mk, slicePoly_one]
    simp [PowerSeries.coeff_one, mul_assoc, PowerSeries.coeff_X_pow_mul']
  · rw [evilBivarSeries_def, PowerSeries.coeff_mk, slicePoly_add_two]
    simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
      mul_zero, add_zero, zero_add,
      mul_assoc (PowerSeries.X ^ 2 : (ℝ⟦X⟧)⟦X⟧), PowerSeries.coeff_X_pow_mul',
      ite_eq_left_iff.mpr (fun h : ¬ 2 ≤ m + 2 ↦ False.elim (by omega)),
      show m + 2 - 2 = m by omega]
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, Polynomial.coe_mul,
      Polynomial.coe_pow]
    ring

/-- Formal bivariate power series formula for `H_b(X, T)` in `(ℝ⟦X⟧)⟦X⟧`. -/
theorem theorem2_bivarPowerSeries (b : ℕ) [NeZero b] (hb : 1 < b) :
    evilBivarSeries b =
      1 + (PowerSeries.C (PowerSeries.X * (1 - PowerSeries.X ^ (b - 1))) *
            Ring.inverse (PowerSeries.C (PowerSeries.C ((b - 1 : ℕ) : ℝ) *
              (1 - PowerSeries.X)))) * PowerSeries.X +
        ((1 - PowerSeries.C PowerSeries.X ^ (b - 1)) ^ 2 * PowerSeries.C PowerSeries.X ^ 2 *
          PowerSeries.X ^ 2) *
          Ring.inverse
            ((PowerSeries.X * PowerSeries.C PowerSeries.X ^ b -
                PowerSeries.C (PowerSeries.C (b : ℝ)) * PowerSeries.C PowerSeries.X +
                PowerSeries.C (PowerSeries.C (b : ℝ)) - PowerSeries.X) *
              PowerSeries.C (PowerSeries.C ((b - 1 : ℕ) : ℝ) * (1 - PowerSeries.X))) := by
  let D_lead : (ℝ⟦X⟧)⟦X⟧ :=
    PowerSeries.C (PowerSeries.C ((b - 1 : ℕ) : ℝ) * (1 - PowerSeries.X))
  let D_hit : (ℝ⟦X⟧)⟦X⟧ :=
    PowerSeries.C (PowerSeries.C (b : ℝ) * (1 - PowerSeries.X))
  let D_bivar : (ℝ⟦X⟧)⟦X⟧ :=
    PowerSeries.X * PowerSeries.C PowerSeries.X ^ b -
      PowerSeries.C (PowerSeries.C (b : ℝ)) * PowerSeries.C PowerSeries.X +
      PowerSeries.C (PowerSeries.C (b : ℝ)) - PowerSeries.X
  let G : (ℝ⟦X⟧)⟦X⟧ := 1 - PowerSeries.C (tailPoly b : ℝ⟦X⟧) * PowerSeries.X
  have hu_lead : IsUnit D_lead := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C,
      PowerSeries.isUnit_iff_constantCoeff, map_mul, PowerSeries.constantCoeff_C, map_sub,
      PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X, sub_zero, mul_one]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hu_bivar : IsUnit D_bivar := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hcc : PowerSeries.constantCoeff D_bivar =
        PowerSeries.C (b : ℝ) * (1 - PowerSeries.X) := by
      dsimp only [D_bivar]
      simp only [map_sub, map_add, map_mul, map_pow, PowerSeries.constantCoeff_X,
        PowerSeries.constantCoeff_C]
      ring
    rw [hcc, PowerSeries.isUnit_iff_constantCoeff, map_mul, PowerSeries.constantCoeff_C, map_sub,
      PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X, sub_zero, mul_one]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne b))
  have hu_G : IsUnit G := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [G]
  have hD_G : D_hit * G = D_bivar := by
    have htail : PowerSeries.C (b : ℝ) * (1 - PowerSeries.X) * (tailPoly b : ℝ⟦X⟧) =
        1 - PowerSeries.X ^ b := by
      have h := congrArg (fun q : Polynomial ℝ ↦ (q : ℝ⟦X⟧)) (tailPoly_mul_identity (b := b))
      simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
        Polynomial.coe_X, Polynomial.coe_C] at h
      exact h
    dsimp only [D_hit, G, D_bivar]
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, htail]
    simp only [map_sub, map_mul, map_one, map_pow]
    ring
  have hD_lead : D_lead * PowerSeries.C (leadPoly b : ℝ⟦X⟧) =
      PowerSeries.C (PowerSeries.X * (1 - PowerSeries.X ^ (b - 1))) := by
    have hlead : PowerSeries.C ((b - 1 : ℕ) : ℝ) * (1 - PowerSeries.X) * (leadPoly b : ℝ⟦X⟧) =
        PowerSeries.X * (1 - PowerSeries.X ^ (b - 1)) := by
      have h := congrArg (fun q : Polynomial ℝ ↦ (q : ℝ⟦X⟧)) (leadPoly_mul_identity hb)
      simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
        Polynomial.coe_X, Polynomial.coe_C] at h
      exact h
    dsimp only [D_lead]
    rw [← map_mul, hlead]
  have hD_hit : D_hit * PowerSeries.C (hitTailPoly b : ℝ⟦X⟧) =
      PowerSeries.C (PowerSeries.X * (1 - PowerSeries.X ^ (b - 1))) := by
    have hhit : PowerSeries.C (b : ℝ) * (1 - PowerSeries.X) * (hitTailPoly b : ℝ⟦X⟧) =
        PowerSeries.X * (1 - PowerSeries.X ^ (b - 1)) := by
      have h := congrArg (fun q : Polynomial ℝ ↦ (q : ℝ⟦X⟧)) (hitTailPoly_mul_identity hb)
      simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
        Polynomial.coe_X, Polynomial.coe_C] at h
      exact h
    dsimp only [D_hit]
    rw [← map_mul, hhit]
  have hmul : evilBivarSeries b * (D_bivar * D_lead) =
      D_bivar * D_lead +
        PowerSeries.C (PowerSeries.X * (1 - PowerSeries.X ^ (b - 1))) *
          PowerSeries.X * D_bivar +
        (1 - PowerSeries.C PowerSeries.X ^ (b - 1)) ^ 2 *
          PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.X ^ 2 := by
    calc
      evilBivarSeries b * (D_bivar * D_lead)
        = (1 + PowerSeries.C (leadPoly b : ℝ⟦X⟧) * PowerSeries.X +
            PowerSeries.X ^ 2 * PowerSeries.C ((leadPoly b : ℝ⟦X⟧) * (hitTailPoly b : ℝ⟦X⟧)) *
              Ring.inverse G) * (D_bivar * D_lead) := by
            rw [theorem2_bivarPowerSeries_geometric b]
      _ = D_bivar * D_lead +
            (D_lead * PowerSeries.C (leadPoly b : ℝ⟦X⟧)) * PowerSeries.X * D_bivar +
            PowerSeries.X ^ 2 * (D_lead * PowerSeries.C (leadPoly b : ℝ⟦X⟧)) *
              (PowerSeries.C (hitTailPoly b : ℝ⟦X⟧) * D_bivar) * Ring.inverse G := by
            simp only [map_mul]
            ring
      _ = D_bivar * D_lead +
            (D_lead * PowerSeries.C (leadPoly b : ℝ⟦X⟧)) * PowerSeries.X * D_bivar +
            PowerSeries.X ^ 2 * (D_lead * PowerSeries.C (leadPoly b : ℝ⟦X⟧)) *
              (D_hit * PowerSeries.C (hitTailPoly b : ℝ⟦X⟧)) * (Ring.inverse G * G) := by
            rw [← hD_G]
            ring
      _ = D_bivar * D_lead +
            PowerSeries.C (PowerSeries.X * (1 - PowerSeries.X ^ (b - 1))) *
              PowerSeries.X * D_bivar +
            (1 - PowerSeries.C PowerSeries.X ^ (b - 1)) ^ 2 *
              PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.X ^ 2 := by
            rw [hD_lead, hD_hit, Ring.inverse_mul_cancel _ hu_G, mul_one]
            simp only [map_mul, map_sub, map_one, map_pow]
            ring
  have hres := congrArg (· * Ring.inverse (D_bivar * D_lead)) hmul
  have hu_prod : IsUnit (D_bivar * D_lead) := hu_bivar.mul hu_lead
  rw [Ring.mul_inverse_cancel_right _ _ hu_prod, add_mul, add_mul,
    Ring.mul_inverse_cancel _ hu_prod] at hres
  have hmid :
      PowerSeries.C (PowerSeries.X * (1 - PowerSeries.X ^ (b - 1))) *
          PowerSeries.X * D_bivar * Ring.inverse (D_bivar * D_lead) =
        PowerSeries.C (PowerSeries.X * (1 - PowerSeries.X ^ (b - 1))) *
          Ring.inverse D_lead * PowerSeries.X := by
    rw [Ring.inverse_mul (Or.inl hu_bivar)]
    calc
      PowerSeries.C (PowerSeries.X * (1 - PowerSeries.X ^ (b - 1))) *
          PowerSeries.X * D_bivar * (Ring.inverse D_lead * Ring.inverse D_bivar)
        = PowerSeries.C (PowerSeries.X * (1 - PowerSeries.X ^ (b - 1))) *
            Ring.inverse D_lead * PowerSeries.X * (D_bivar * Ring.inverse D_bivar) := by ring
      _ = PowerSeries.C (PowerSeries.X * (1 - PowerSeries.X ^ (b - 1))) *
            Ring.inverse D_lead * PowerSeries.X := by
          rw [Ring.mul_inverse_cancel _ hu_bivar, mul_one]
  rw [hmid] at hres
  exact hres

private lemma norm_sum_range_lt_nat (b : ℕ) (hb : 1 < b) {x : ℂ} (hx : ‖x‖ < 1) :
    ‖∑ d ∈ Finset.range b, x ^ d‖ < (b : ℝ) := by
  have hle_sum : ‖∑ d ∈ Finset.range b, x ^ d‖ ≤ ∑ d ∈ Finset.range b, ‖x‖ ^ d := by
    calc
      ‖∑ d ∈ Finset.range b, x ^ d‖ ≤ ∑ d ∈ Finset.range b, ‖x ^ d‖ := norm_sum_le _ _
      _ = ∑ d ∈ Finset.range b, ‖x‖ ^ d := by simp [norm_pow]
  have hlt_b : ∑ d ∈ Finset.range b, ‖x‖ ^ d < ∑ _d ∈ Finset.range b, (1 : ℝ) := by
    refine Finset.sum_lt_sum (fun d _ ↦ pow_le_one₀ (norm_nonneg x) hx.le) ?_
    exact ⟨1, Finset.mem_range.mpr hb, by simpa using hx⟩
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hlt_b
  exact hle_sum.trans_lt hlt_b

/-- The bivariate denominator `t x^b - b x + b - t` is nonzero for `‖x‖ < 1` and `‖t‖ ≤ 1`. -/
theorem bivarDenom_complex_ne_zero (b : ℕ) (hb : 1 < b) {x t : ℂ} (hx : ‖x‖ < 1)
    (ht : ‖t‖ ≤ 1) : t * x ^ b - (b : ℂ) * x + (b : ℂ) - t ≠ 0 := by
  have hfact : t * x ^ b - (b : ℂ) * x + (b : ℂ) - t =
      (1 - x) * ((b : ℂ) - t * ∑ d ∈ Finset.range b, x ^ d) := by
    have hgeom := congrArg (Polynomial.aeval x) (one_sub_X_mul_sum_range (R := ℝ) b)
    simp only [map_mul, map_sub, map_one, Polynomial.aeval_X, map_sum, map_pow] at hgeom
    calc
      t * x ^ b - (b : ℂ) * x + (b : ℂ) - t
        = (1 - x) * (b : ℂ) - t * (1 - x ^ b) := by ring
      _ = (1 - x) * (b : ℂ) - t * ((1 - x) * ∑ d ∈ Finset.range b, x ^ d) := by rw [hgeom]
      _ = (1 - x) * ((b : ℂ) - t * ∑ d ∈ Finset.range b, x ^ d) := by ring
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (fun h ↦ by simp [← h] at hx)
  have hnorm_lt : ‖t * ∑ d ∈ Finset.range b, x ^ d‖ < (b : ℝ) := by
    rw [norm_mul]
    have hle1 : ‖t‖ * ‖∑ d ∈ Finset.range b, x ^ d‖ ≤ 1 * ‖∑ d ∈ Finset.range b, x ^ d‖ :=
      mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    rw [one_mul] at hle1
    exact hle1.trans_lt (norm_sum_range_lt_nat b hb hx)
  have hne : (b : ℂ) - t * ∑ d ∈ Finset.range b, x ^ d ≠ 0 := by
    intro h0
    have heq : (b : ℂ) = t * ∑ d ∈ Finset.range b, x ^ d := sub_eq_zero.mp h0
    have hn : ‖(b : ℂ)‖ = ‖t * ∑ d ∈ Finset.range b, x ^ d‖ := congrArg norm heq
    rw [Complex.norm_natCast] at hn
    linarith
  rw [hfact]
  exact mul_ne_zero hx1 hne

/-- Absolute summability of `(evilHitProb b hb n k : ℂ) * x ^ n * t ^ k` over `ℕ × ℕ` for
`‖x‖ < 1` and `‖t‖ ≤ 1`. -/
theorem summable_evilHitProb_mul_pow_complex (b : ℕ) [NeZero b] (hb : 1 < b) {x t : ℂ}
    (hx : ‖x‖ < 1) (ht : ‖t‖ ≤ 1) :
    Summable fun p : ℕ × ℕ ↦ (evilHitProb b hb p.1 p.2 : ℂ) * x ^ p.1 * t ^ p.2 := by
  let g : ℕ × ℕ → ℝ := fun p ↦ evilHitProb b hb p.1 p.2 * ‖x‖ ^ p.1
  have hg_nn : ∀ p : ℕ × ℕ, 0 ≤ g p := fun p ↦
    mul_nonneg (evilHitProb_nonneg b hb p.1 p.2) (pow_nonneg (norm_nonneg x) p.1)
  have hg_sum : Summable g := by
    refine summable_of_sum_le hg_nn (c := (1 - ‖x‖)⁻¹) fun u ↦ ?_
    let N : ℕ := (u.image Prod.fst).sup id + 1
    let K : ℕ := (u.image Prod.snd).sup id + 1
    have hu_sub : u ⊆ Finset.range N ×ˢ Finset.range K := by
      intro ⟨n, k⟩ hnk
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
      · exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.fst hnk))
      · exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.snd hnk))
    calc
      ∑ p ∈ u, g p
        ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range K, g p :=
          Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun p _ _ ↦ hg_nn p
      _ = ∑ n ∈ Finset.range N, (∑ k ∈ Finset.range K, evilHitProb b hb n k) * ‖x‖ ^ n := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [g, Finset.sum_mul]
      _ ≤ ∑ n ∈ Finset.range N, ‖x‖ ^ n := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          have hk_le : ∑ k ∈ Finset.range K, evilHitProb b hb n k ≤ 1 := by
            have h1 := (summable_evilHitProb b hb n).sum_le_tsum (Finset.range K)
              (fun k _ ↦ evilHitProb_nonneg b hb n k)
            rw [tsum_evilHitProb] at h1
            exact h1.trans (evilProb_le_one b hb n)
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hk_le
            (pow_nonneg (norm_nonneg x) n)
      _ ≤ ∑' n : ℕ, ‖x‖ ^ n :=
          (summable_geometric_of_lt_one (norm_nonneg x) hx).sum_le_tsum (Finset.range N)
            (fun n _ ↦ pow_nonneg (norm_nonneg x) n)
      _ = (1 - ‖x‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg x) hx
  refine Summable.of_norm_bounded hg_sum fun p ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (evilHitProb_nonneg b hb p.1 p.2),
    norm_pow, norm_pow]
  have ht_pow : ‖t‖ ^ p.2 ≤ 1 := pow_le_one₀ (norm_nonneg t) ht
  calc
    evilHitProb b hb p.1 p.2 * ‖x‖ ^ p.1 * ‖t‖ ^ p.2
      ≤ evilHitProb b hb p.1 p.2 * ‖x‖ ^ p.1 * 1 :=
        mul_le_mul_of_nonneg_left ht_pow (hg_nn p)
    _ = g p := mul_one _

private lemma tsum_evilHitProb_mul_pow_eq_aeval (b : ℕ) [NeZero b] (hb : 1 < b) (x : ℂ)
    (k : ℕ) :
    (∑' n : ℕ, (evilHitProb b hb n k : ℂ) * x ^ n) = Polynomial.aeval x (slicePoly b k) := by
  rw [← PowerSeries.evalAt_coe (slicePoly b k) x, PowerSeries.evalAt_def]
  refine tsum_congr fun n ↦ ?_
  rw [Polynomial.coeff_coe, coeff_slicePoly_eq_evilHitProb b hb n k, Algebra.smul_def]
  rfl

/-- Swapped bivariate analytic generating function identity `H_b(x, t)` (outer sum over `k`,
inner sum over `n`) for `‖x‖ < 1` and `‖t‖ ≤ 1`. -/
theorem theorem2_complex_swap (b : ℕ) [NeZero b] (hb : 1 < b) {x t : ℂ} (hx : ‖x‖ < 1)
    (ht : ‖t‖ ≤ 1) :
    (∑' k : ℕ, ∑' n : ℕ, (evilHitProb b hb n k : ℂ) * x ^ n * t ^ k) =
      1 + x * (1 - x ^ (b - 1)) / (((b - 1 : ℕ) : ℂ) * (1 - x)) * t +
        (1 - x ^ (b - 1)) ^ 2 * x ^ 2 * t ^ 2 /
          ((t * x ^ b - (b : ℂ) * x + (b : ℂ) - t) * ((b - 1 : ℕ) : ℂ) * (1 - x)) := by
  have hsum := summable_evilHitProb_mul_pow_complex b hb hx ht
  have hsum_k_raw : Summable fun k : ℕ ↦ ∑' n : ℕ, (evilHitProb b hb n k : ℂ) * x ^ n * t ^ k :=
    hsum.prod_symm.prod
  have hslice_eq : ∀ k : ℕ,
      (∑' n : ℕ, (evilHitProb b hb n k : ℂ) * x ^ n * t ^ k) =
        Polynomial.aeval x (slicePoly b k) * t ^ k := fun k ↦ by
    rw [tsum_mul_right, tsum_evilHitProb_mul_pow_eq_aeval]
  simp_rw [hslice_eq] at hsum_k_raw ⊢
  let L : ℂ := Polynomial.aeval x (leadPoly b)
  let T : ℂ := Polynomial.aeval x (tailPoly b)
  let H : ℂ := Polynomial.aeval x (hitTailPoly b)
  have h0 : Polynomial.aeval x (slicePoly b 0) * t ^ 0 = 1 := by simp
  have h1 : Polynomial.aeval x (slicePoly b 1) * t ^ 1 = L * t := by simp [L]
  have htail_term : ∀ m : ℕ,
      Polynomial.aeval x (slicePoly b (m + 2)) * t ^ (m + 2) =
        (L * H * t ^ 2) * (T * t) ^ m := fun m ↦ by
    simp only [slicePoly_add_two, map_mul, map_pow, L, T, H]
    rw [pow_add, mul_pow]
    ring
  rw [hsum_k_raw.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum_k_raw).tsum_eq_zero_add]
  simp only [h0, h1, zero_add]
  have htail_conv : (∑' m : ℕ, Polynomial.aeval x (slicePoly b (m + 1 + 1)) * t ^ (m + 1 + 1)) =
      ∑' m : ℕ, (L * H * t ^ 2) * (T * t) ^ m :=
    tsum_congr htail_term
  have hT_eq : T = (b : ℂ)⁻¹ * ∑ d ∈ Finset.range b, x ^ d := by
    simp only [T, tailPoly_def, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Finset.mul_sum]
    simp
  have hT_norm : ‖T‖ < 1 := by
    rw [hT_eq, norm_mul, norm_inv, Complex.norm_natCast]
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    calc
      (b : ℝ)⁻¹ * ‖∑ d ∈ Finset.range b, x ^ d‖
        < (b : ℝ)⁻¹ * (b : ℝ) :=
          mul_lt_mul_of_pos_left (norm_sum_range_lt_nat b hb hx) (inv_pos.mpr hb_pos)
      _ = 1 := inv_mul_cancel₀ hb_pos.ne'
  have hTt_norm : ‖T * t‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg T) ht).trans_lt hT_norm
  rw [htail_conv, tsum_mul_left, tsum_geometric_of_norm_lt_one hTt_norm, ← add_assoc]
  have hL_id : L * (((b - 1 : ℕ) : ℂ) * (1 - x)) = x * (1 - x ^ (b - 1)) := by
    have h := congrArg (Polynomial.aeval x) (leadPoly_mul_identity hb)
    simpa [L, mul_comm, mul_left_comm, mul_assoc] using h
  have hH_id : H * ((b : ℂ) * (1 - x)) = x * (1 - x ^ (b - 1)) := by
    have h := congrArg (Polynomial.aeval x) (hitTailPoly_mul_identity hb)
    simpa [H, mul_comm, mul_left_comm, mul_assoc] using h
  have hT_id : T * ((b : ℂ) * (1 - x)) = 1 - x ^ b := by
    have h := congrArg (Polynomial.aeval x) (tailPoly_mul_identity (b := b))
    simpa [T, mul_comm, mul_left_comm, mul_assoc] using h
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (fun h ↦ by simp [← h] at hx)
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbm1C : ((b - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbivar : t * x ^ b - (b : ℂ) * x + (b : ℂ) - t ≠ 0 :=
    bivarDenom_complex_ne_zero b hb hx ht
  have hL : L = x * (1 - x ^ (b - 1)) / (((b - 1 : ℕ) : ℂ) * (1 - x)) :=
    (eq_div_iff (mul_ne_zero hbm1C hx1)).mpr hL_id
  have hH : H = x * (1 - x ^ (b - 1)) / ((b : ℂ) * (1 - x)) :=
    (eq_div_iff (mul_ne_zero hbC hx1)).mpr hH_id
  have hT : T = (1 - x ^ b) / ((b : ℂ) * (1 - x)) :=
    (eq_div_iff (mul_ne_zero hbC hx1)).mpr hT_id
  have h1sub_ne : 1 - T * t ≠ 0 := by
    intro h0
    have h1 := congrArg (· * ((b : ℂ) * (1 - x))) h0
    rw [zero_mul, sub_mul, one_mul, mul_right_comm T t, hT_id] at h1
    apply hbivar
    linear_combination h1
  rw [hL, hH, hT]
  field_simp
  ring

/-- Bivariate analytic generating function identity `H_b(x, t)` for `‖x‖ < 1` and `‖t‖ ≤ 1`. -/
theorem theorem2_complex (b : ℕ) [NeZero b] (hb : 1 < b) {x t : ℂ} (hx : ‖x‖ < 1)
    (ht : ‖t‖ ≤ 1) :
    (∑' n : ℕ, ∑' k : ℕ, (evilHitProb b hb n k : ℂ) * x ^ n * t ^ k) =
      1 + x * (1 - x ^ (b - 1)) / (((b - 1 : ℕ) : ℂ) * (1 - x)) * t +
        (1 - x ^ (b - 1)) ^ 2 * x ^ 2 * t ^ 2 /
          ((t * x ^ b - (b : ℂ) * x + (b : ℂ) - t) * ((b - 1 : ℕ) : ℂ) * (1 - x)) := by
  have hsum :
      Summable (Function.uncurry fun n k : ℕ ↦ (evilHitProb b hb n k : ℂ) * x ^ n * t ^ k) :=
    summable_evilHitProb_mul_pow_complex b hb hx ht
  rw [← Summable.tsum_comm (f := fun n k : ℕ ↦ (evilHitProb b hb n k : ℂ) * x ^ n * t ^ k) hsum,
    theorem2_complex_swap b hb hx ht]

/-- Absolute summability of `evilHitProb b hb n k * x ^ n * t ^ k` over `ℕ × ℕ` for real `‖x‖ < 1`
and `‖t‖ ≤ 1`. -/
theorem summable_evilHitProb_mul_pow_real (b : ℕ) [NeZero b] (hb : 1 < b) {x t : ℝ}
    (hx : ‖x‖ < 1) (ht : ‖t‖ ≤ 1) :
    Summable fun p : ℕ × ℕ ↦ evilHitProb b hb p.1 p.2 * x ^ p.1 * t ^ p.2 := by
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hx
  have htC : ‖(t : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using ht
  have hC := summable_evilHitProb_mul_pow_complex b hb hxC htC
  have hre := Complex.reCLM.summable hC
  refine hre.congr fun p ↦ ?_
  change (((evilHitProb b hb p.1 p.2 : ℝ) : ℂ) * (x : ℂ) ^ p.1 * (t : ℂ) ^ p.2).re = _
  norm_cast

/-- Swapped real bivariate generating function identity `H_b(x, t)` for `‖x‖ < 1` and `‖t‖ ≤ 1`. -/
theorem theorem2_real_swap (b : ℕ) [NeZero b] (hb : 1 < b) {x t : ℝ} (hx : ‖x‖ < 1)
    (ht : ‖t‖ ≤ 1) :
    (∑' k : ℕ, ∑' n : ℕ, evilHitProb b hb n k * x ^ n * t ^ k) =
      1 + x * (1 - x ^ (b - 1)) / (((b - 1 : ℕ) : ℝ) * (1 - x)) * t +
        (1 - x ^ (b - 1)) ^ 2 * x ^ 2 * t ^ 2 /
          ((t * x ^ b - (b : ℝ) * x + (b : ℝ) - t) * ((b - 1 : ℕ) : ℝ) * (1 - x)) := by
  apply Complex.ofReal_injective
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hx
  have htC : ‖(t : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using ht
  have hC := theorem2_complex_swap b hb hxC htC
  simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_mul] at hC
  simp only [← Complex.ofReal_tsum] at hC
  simpa using hC

/-- Real bivariate generating function identity `H_b(x, t)` for `‖x‖ < 1` and `‖t‖ ≤ 1`. -/
theorem theorem2_real (b : ℕ) [NeZero b] (hb : 1 < b) {x t : ℝ} (hx : ‖x‖ < 1)
    (ht : ‖t‖ ≤ 1) :
    (∑' n : ℕ, ∑' k : ℕ, evilHitProb b hb n k * x ^ n * t ^ k) =
      1 + x * (1 - x ^ (b - 1)) / (((b - 1 : ℕ) : ℝ) * (1 - x)) * t +
        (1 - x ^ (b - 1)) ^ 2 * x ^ 2 * t ^ 2 /
          ((t * x ^ b - (b : ℝ) * x + (b : ℝ) - t) * ((b - 1 : ℕ) : ℝ) * (1 - x)) := by
  apply Complex.ofReal_injective
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hx
  have htC : ‖(t : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using ht
  have hC := theorem2_complex b hb hxC htC
  simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_mul] at hC
  simp only [← Complex.ofReal_tsum] at hC
  simpa using hC

/-- Evaluating the bivariate generating series `H_b(x, t)` at `t = 1` recovers the univariate
generating series `h_b(x)` pointwise for every `x : ℂ`. -/
theorem theorem2_eval_one_eq_theorem1 (b : ℕ) [NeZero b] (hb : 1 < b) (x : ℂ) :
    (∑' n : ℕ, ∑' k : ℕ, (evilHitProb b hb n k : ℂ) * x ^ n * (1 : ℂ) ^ k) =
      ∑' n : ℕ, (evilProb b hb n : ℂ) * x ^ n := by
  refine tsum_congr fun n ↦ ?_
  simp only [one_pow, mul_one]
  rw [tsum_mul_right, ← Complex.ofReal_tsum, tsum_evilHitProb]

/-- Evaluating the rational expression for `H_b(x, t)` at `t = 1` recovers the rational
expression for `h_b(x)`. -/
theorem theorem2_rhs_eval_one (b : ℕ) (hb : 1 < b) (x : ℂ) :
    1 + x * (1 - x ^ (b - 1)) / (((b - 1 : ℕ) : ℂ) * (1 - x)) * (1 : ℂ) +
        (1 - x ^ (b - 1)) ^ 2 * x ^ 2 * (1 : ℂ) ^ 2 /
          (((1 : ℂ) * x ^ b - (b : ℂ) * x + (b : ℂ) - 1) * ((b - 1 : ℕ) : ℂ) * (1 - x)) =
      1 + x * (1 - x ^ (b - 1)) / (((b - 1 : ℕ) : ℂ) * (1 - x)) +
        (-1 + x ^ (b - 1)) ^ 2 * x ^ 2 /
          ((-(b : ℂ) * x + x ^ b + ((b - 1 : ℕ) : ℂ)) * ((b - 1 : ℕ) : ℂ) * (1 - x)) := by
  have hsub : (1 : ℂ) * x ^ b - (b : ℂ) * x + (b : ℂ) - 1 =
      -(b : ℂ) * x + x ^ b + ((b - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub hb.le, Nat.cast_one]
    ring
  rw [hsub]
  ring

/-- Specializing the complex bivariate generating function identity at `t = 1` gives the
complex univariate generating function identity on `‖x‖ < 1`. -/
theorem theorem1_complex_from_theorem2 (b : ℕ) [NeZero b] (hb : 1 < b) {x : ℂ} (hx : ‖x‖ < 1) :
    (∑' n : ℕ, (evilProb b hb n : ℂ) * x ^ n) =
      1 + x * (1 - x ^ (b - 1)) / (((b - 1 : ℕ) : ℂ) * (1 - x)) +
        (-1 + x ^ (b - 1)) ^ 2 * x ^ 2 /
          ((-(b : ℂ) * x + x ^ b + ((b - 1 : ℕ) : ℂ)) * ((b - 1 : ℕ) : ℂ) * (1 - x)) := by
  rw [← theorem2_eval_one_eq_theorem1 b hb x, theorem2_complex b hb hx (by simp),
    theorem2_rhs_eval_one b hb x]

end TheoremTwo

end Papers.arxiv_2510_03940

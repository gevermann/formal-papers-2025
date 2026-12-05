module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doron Zeilberger, "Every Fifth Real Number
   is Evil", arXiv:2510.03940, https://arxiv.org/abs/2510.03940. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.Pringsheim
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2510_03940.DigitPolynomials
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Univariate Probability Generating Function `h_b(x)` (Theorem 1)

This module formalizes the univariate probability generating function `h_b(x)` (Theorem 1) from
`hodes.tex` (`arXiv:2510.03940`), together with the reduced
base-`b` denominator polynomial, the linear recurrence and strict positivity for `a_b(n)`, and the
base-`10` rational form `-9 / (x^9 + ... + x - 9)`.

## Main declarations

* `Papers.«arxiv-2510.03940».evilSeries`, `Papers.«arxiv-2510.03940».reducedDenomPoly`,
  `Papers.«arxiv-2510.03940».theorem1_simplified_powerSeries`,
  `Papers.«arxiv-2510.03940».theorem1_powerSeries`: formal power series `h_b(X)` in `ℝ⟦X⟧`.
* `Papers.«arxiv-2510.03940».evilProb_recurrence`,
  `Papers.«arxiv-2510.03940».evilProb_recurrence_of_le`,
  `Papers.«arxiv-2510.03940».evilProb_pos`: linear recurrence and strict positivity for `a_b(n)`.
* `Papers.«arxiv-2510.03940».evilSeries_ten_eq`,
  `Papers.«arxiv-2510.03940».evilSeries_ten_inverse`,
  `Papers.«arxiv-2510.03940».evilSeries_ten_tsum_real`: base-`10` rational generating function.
* `Papers.«arxiv-2510.03940».reducedDenomPoly_aeval_complex_ne_zero`,
  `Papers.«arxiv-2510.03940».theorem1_simplified_complex`,
  `Papers.«arxiv-2510.03940».theorem1_complex`,
  `Papers.«arxiv-2510.03940».theorem1_simplified_real`,
  `Papers.«arxiv-2510.03940».theorem1_real`: convergent complex and real identities on `‖x‖ < 1`.

## Source correspondence

* `hodes.tex` (`arXiv:2510.03940`):
  - Theorem 1 (lines 92-98): `evilSeries`, `theorem1_powerSeries`, `theorem1_complex`,
    `theorem1_real`.
  - Base-`10` rational expansion (lines 151-156): `evilSeries_ten_eq`, `evilSeries_ten_inverse`,
    `evilSeries_ten_tsum_real`, `evilProb_recurrence`.

## Formalization notes

None in the sections formalized in this module.
-/

public section

namespace Papers.arxiv_2510_03940

open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal PowerSeries Topology

/-! ### Univariate probability generating function `h_b(x)` (Theorem 1) -/

section TheoremOne

/-- Univariate probability generating series `h_b(X) := ∑_{n=0}^\infty a_b(n) X^n` for `n`-evil
reals in base `b > 1`. -/
noncomputable def evilSeries (b : ℕ) [NeZero b] (hb : 1 < b) : ℝ⟦X⟧ :=
  PowerSeries.mk (evilProb b hb)

/-- Definitional expansion of `evilSeries`. -/
theorem evilSeries_def (b : ℕ) [NeZero b] (hb : 1 < b) :
    evilSeries b hb = PowerSeries.mk (evilProb b hb) :=
  (rfl)

/-- Coefficient evaluation of `evilSeries`. -/
@[simp, grind =]
theorem coeff_evilSeries (b : ℕ) [NeZero b] (hb : 1 < b) (n : ℕ) :
    PowerSeries.coeff n (evilSeries b hb) = evilProb b hb n := by
  rw [evilSeries_def, PowerSeries.coeff_mk]

/-- `evilSeries b hb` has nonnegative coefficients. -/
instance instHasNonnegCoeffsEvilSeries (b : ℕ) [NeZero b] (hb : 1 < b) :
    PowerSeries.HasNonnegCoeffs (evilSeries b hb) :=
  PowerSeries.hasNonnegCoeffs_mk_iff.mpr (evilProb_nonneg b hb)

/-- Since `0 ≤ a_b(n) ≤ 1`, `evilSeries b hb` converges on the open unit disc `‖z‖ < 1`. -/
theorem evilSeries_onOpenDisc (b : ℕ) [NeZero b] (hb : 1 < b) :
    (evilSeries b hb).OnOpenDisc 1 := by
  refine PowerSeries.onOpenDisc_of_bddAbove_norm_coeff ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [coeff_evilSeries, Real.norm_of_nonneg (evilProb_nonneg b hb n)]
  exact evilProb_le_one b hb n

/-- Reduced denominator polynomial `(b - 1) - (X + X^2 + ... + X^(b - 1))`. -/
noncomputable def reducedDenomPoly (b : ℕ) : Polynomial ℝ :=
  Polynomial.C ((b - 1 : ℕ) : ℝ) - ∑ d ∈ Finset.Ico 1 b, Polynomial.X ^ d

/-- Definitional expansion of `reducedDenomPoly`. -/
theorem reducedDenomPoly_def (b : ℕ) :
    reducedDenomPoly b =
      Polynomial.C ((b - 1 : ℕ) : ℝ) - ∑ d ∈ Finset.Ico 1 b, Polynomial.X ^ d :=
  (rfl)

/-- Polynomial factorization `-b X + X^b + (b - 1) = (1 - X) * reducedDenomPoly b` (`1 ≤ b`). -/
theorem clearedDenomPoly_eq_one_sub_X_mul_reducedDenomPoly {b : ℕ} (hb : 1 ≤ b) :
    -Polynomial.C (b : ℝ) * Polynomial.X + Polynomial.X ^ b + Polynomial.C ((b - 1 : ℕ) : ℝ) =
      (1 - Polynomial.X) * reducedDenomPoly b := by
  rw [reducedDenomPoly_def, mul_sub, one_sub_X_mul_sum_Ico hb]
  have hcb : (b : ℝ) = ((b - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hb, Nat.cast_one]
    ring
  have hpow : (Polynomial.X : Polynomial ℝ) ^ b = Polynomial.X * Polynomial.X ^ (b - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hb]
  rw [hcb, hpow]
  simp only [map_add, map_one]
  ring

/-- Formal series relation `(1 - tailPoly b) * evilSeries b hb =
(1 - tailPoly b) * (1 + leadPoly b) + leadPoly b * hitTailPoly b`. -/
theorem one_sub_tailPoly_mul_evilSeries (b : ℕ) [NeZero b] (hb : 1 < b) :
    (1 - (tailPoly b : ℝ⟦X⟧)) * evilSeries b hb =
      (1 - (tailPoly b : ℝ⟦X⟧)) * (1 + (leadPoly b : ℝ⟦X⟧)) +
        (leadPoly b : ℝ⟦X⟧) * (hitTailPoly b : ℝ⟦X⟧) := by
  ext n
  let p : ℝ⟦X⟧ := 1 - (tailPoly b : ℝ⟦X⟧)
  let S : ℕ → ℝ⟦X⟧ := fun K ↦ ∑ k ∈ Finset.range K, (slicePoly b k : ℝ⟦X⟧)
  have hS_lim : ∀ m : ℕ,
      Tendsto (fun K : ℕ ↦ PowerSeries.coeff m (S K)) atTop
        (𝓝 (PowerSeries.coeff m (evilSeries b hb))) := fun m ↦ by
    have hcoeff_S : ∀ K : ℕ, PowerSeries.coeff m (S K) =
        ∑ k ∈ Finset.range K, evilHitProb b hb m k := fun K ↦ by
      simp [S, coeff_slicePoly_eq_evilHitProb b hb m]
    simp_rw [hcoeff_S, coeff_evilSeries]
    exact (hasSum_evilHitProb b hb m).tendsto_sum_nat
  have hLHS : Tendsto (fun K : ℕ ↦ PowerSeries.coeff n (p * S K)) atTop
      (𝓝 (PowerSeries.coeff n (p * evilSeries b hb))) := by
    have hprod : ∀ K : ℕ, PowerSeries.coeff n (p * S K) =
        ∑ ij ∈ Finset.antidiagonal n, PowerSeries.coeff ij.1 p * PowerSeries.coeff ij.2 (S K) :=
      fun K ↦ PowerSeries.coeff_mul n p (S K)
    simp_rw [hprod]
    rw [PowerSeries.coeff_mul]
    exact tendsto_finsetSum _ fun ij _ ↦ tendsto_const_nhds.mul (hS_lim ij.2)
  have hS_id : ∀ M : ℕ, p * S (M + 2) =
      p * (1 + (leadPoly b : ℝ⟦X⟧)) +
        (leadPoly b : ℝ⟦X⟧) * (hitTailPoly b : ℝ⟦X⟧) -
        (leadPoly b : ℝ⟦X⟧) * (tailPoly b : ℝ⟦X⟧) ^ M * (hitTailPoly b : ℝ⟦X⟧) := fun M ↦ by
    have hsum : S (M + 2) = (1 + (leadPoly b : ℝ⟦X⟧)) +
        (leadPoly b : ℝ⟦X⟧) * (hitTailPoly b : ℝ⟦X⟧) *
          ∑ m ∈ Finset.range M, (tailPoly b : ℝ⟦X⟧) ^ m := by
      simp only [S, Finset.sum_range_succ' _ (M + 1), Finset.sum_range_succ' _ M]
      have hr : ∑ m ∈ Finset.range M, (slicePoly b (m + 2) : ℝ⟦X⟧) =
          (leadPoly b : ℝ⟦X⟧) * (hitTailPoly b : ℝ⟦X⟧) *
            ∑ m ∈ Finset.range M, (tailPoly b : ℝ⟦X⟧) ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp [slicePoly_add_two]
        ring
      have hshift :
          ∑ k ∈ Finset.range M, (slicePoly b (k + 1 + 1) : ℝ⟦X⟧) =
            ∑ m ∈ Finset.range M, (slicePoly b (m + 2) : ℝ⟦X⟧) := rfl
      rw [hshift, hr, zero_add, slicePoly_zero, slicePoly_one, Polynomial.coe_one]
      ring
    rw [hsum, mul_add, mul_left_comm p]
    have hgeom : ∀ k : ℕ, p * ∑ m ∈ Finset.range k, (tailPoly b : ℝ⟦X⟧) ^ m =
        1 - (tailPoly b : ℝ⟦X⟧) ^ k := fun k ↦ by
      dsimp only [p]
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
    rw [hgeom M]
    ring
  have htail_lim : Tendsto (fun M : ℕ ↦
      PowerSeries.coeff n ((leadPoly b : ℝ⟦X⟧) * (tailPoly b : ℝ⟦X⟧) ^ M * (hitTailPoly b : ℝ⟦X⟧)))
      atTop (𝓝 0) := by
    have hcoeff_eq : ∀ M : ℕ, PowerSeries.coeff n
        ((leadPoly b : ℝ⟦X⟧) * (tailPoly b : ℝ⟦X⟧) ^ M * (hitTailPoly b : ℝ⟦X⟧)) =
        evilHitProb b hb n (M + 2) := fun M ↦ by
      rw [← Polynomial.coe_pow, ← Polynomial.coe_mul, ← Polynomial.coe_mul, ← slicePoly_add_two,
        Polynomial.coeff_coe, coeff_slicePoly_eq_evilHitProb b hb n (M + 2)]
    simp_rw [hcoeff_eq]
    have ht := (summable_evilHitProb b hb n).tendsto_atTop_zero
    exact ht.comp (tendsto_add_atTop_nat 2)
  have hRHS : Tendsto (fun M : ℕ ↦ PowerSeries.coeff n (p * S (M + 2))) atTop
      (𝓝 (PowerSeries.coeff n (p * (1 + (leadPoly b : ℝ⟦X⟧)) +
        (leadPoly b : ℝ⟦X⟧) * (hitTailPoly b : ℝ⟦X⟧)))) := by
    have hsub : ∀ M : ℕ, PowerSeries.coeff n (p * S (M + 2)) =
        PowerSeries.coeff n (p * (1 + (leadPoly b : ℝ⟦X⟧)) +
          (leadPoly b : ℝ⟦X⟧) * (hitTailPoly b : ℝ⟦X⟧)) -
        PowerSeries.coeff n ((leadPoly b : ℝ⟦X⟧) * (tailPoly b : ℝ⟦X⟧) ^ M *
          (hitTailPoly b : ℝ⟦X⟧)) := fun M ↦ by
      rw [hS_id M, map_sub]
    simp_rw [hsub]
    simpa only [sub_zero] using tendsto_const_nhds.sub htail_lim
  exact tendsto_nhds_unique (hLHS.comp (tendsto_add_atTop_nat 2)) hRHS

/-- Simplified formal power series equation `reducedDenomPoly b * evilSeries b hb = b - 1`. -/
theorem reducedDenomPoly_mul_evilSeries (b : ℕ) [NeZero b] (hb : 1 < b) :
    (reducedDenomPoly b : ℝ⟦X⟧) * evilSeries b hb =
      PowerSeries.C ((b - 1 : ℕ) : ℝ) := by
  let S : Polynomial ℝ := ∑ d ∈ Finset.Ico 1 b, Polynomial.X ^ d
  have hS_range : ∑ d ∈ Finset.range b, Polynomial.X ^ d = 1 + S := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (NeZero.pos b), zero_add, pow_zero]
  have h1sub : 1 - tailPoly b = Polynomial.C (b : ℝ)⁻¹ * reducedDenomPoly b := by
    rw [tailPoly_def, ← Finset.mul_sum, hS_range, reducedDenomPoly_def]
    have hcb : (b : ℝ) = ((b - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hb.le, Nat.cast_one]
      ring
    have hmul : Polynomial.C (b : ℝ)⁻¹ * Polynomial.C (b : ℝ) = (1 : Polynomial ℝ) := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne b)), Polynomial.C_1]
    rw [mul_add, mul_one, mul_sub, ← mul_one (Polynomial.C (b : ℝ)⁻¹)]
    nth_rw 1 [← hmul]
    rw [hcb]
    simp only [map_add, map_one]
    ring
  have hlead : leadPoly b = Polynomial.C ((b - 1 : ℕ) : ℝ)⁻¹ * S := by
    rw [leadPoly_def, ← Finset.mul_sum]
  have hhit : hitTailPoly b = Polynomial.C (b : ℝ)⁻¹ * S := by
    rw [hitTailPoly_def, ← Finset.mul_sum]
  have hpoly_rhs :
      (1 - tailPoly b) * (1 + leadPoly b) + leadPoly b * hitTailPoly b =
        Polynomial.C ((b : ℝ)⁻¹ * ((b - 1 : ℕ) : ℝ)) := by
    rw [h1sub, hlead, hhit, reducedDenomPoly_def]
    have hmul1 : Polynomial.C ((b - 1 : ℕ) : ℝ) * Polynomial.C ((b - 1 : ℕ) : ℝ)⁻¹ =
        (1 : Polynomial ℝ) := by
      rw [← Polynomial.C_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Polynomial.C_1]
    rw [Polynomial.C_mul]
    linear_combination (Polynomial.C (b : ℝ)⁻¹ * S) * hmul1
  have hser : (1 - (tailPoly b : ℝ⟦X⟧)) * evilSeries b hb =
      PowerSeries.C ((b : ℝ)⁻¹ * ((b - 1 : ℕ) : ℝ)) := by
    rw [one_sub_tailPoly_mul_evilSeries b hb]
    have hcoe := congrArg (fun q : Polynomial ℝ ↦ (q : ℝ⟦X⟧)) hpoly_rhs
    simpa only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one,
      Polynomial.coe_C] using hcoe
  have h1sub_ser : (1 - (tailPoly b : ℝ⟦X⟧)) =
      PowerSeries.C (b : ℝ)⁻¹ * (reducedDenomPoly b : ℝ⟦X⟧) := by
    have hcoe := congrArg (fun q : Polynomial ℝ ↦ (q : ℝ⟦X⟧)) h1sub
    simpa only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_C]
      using hcoe
  rw [h1sub_ser] at hser
  have hmul_b := congrArg (PowerSeries.C (b : ℝ) * ·) hser
  have hbb : PowerSeries.C (b : ℝ) * PowerSeries.C (b : ℝ)⁻¹ = (1 : ℝ⟦X⟧) := by
    rw [← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne b)), map_one]
  have hLHS : PowerSeries.C (b : ℝ) *
      (PowerSeries.C (b : ℝ)⁻¹ * (reducedDenomPoly b : ℝ⟦X⟧) * evilSeries b hb) =
      (reducedDenomPoly b : ℝ⟦X⟧) * evilSeries b hb := by
    rw [mul_assoc (PowerSeries.C (b : ℝ)⁻¹), ← mul_assoc (PowerSeries.C (b : ℝ)), hbb, one_mul]
  have hRHS : PowerSeries.C (b : ℝ) * PowerSeries.C ((b : ℝ)⁻¹ * ((b - 1 : ℕ) : ℝ)) =
      PowerSeries.C ((b - 1 : ℕ) : ℝ) := by
    rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne b)), one_mul]
  exact hLHS.symm.trans (hmul_b.trans hRHS)

private lemma constantCoeff_reducedDenomPoly (b : ℕ) :
    PowerSeries.constantCoeff (reducedDenomPoly b : ℝ⟦X⟧) = ((b - 1 : ℕ) : ℝ) := by
  rw [Polynomial.constantCoeff_coe, reducedDenomPoly_def, Polynomial.coeff_sub,
    Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff]
  have hsum0 : ∑ d ∈ Finset.Ico 1 b, (Polynomial.X ^ d : Polynomial ℝ).coeff 0 = 0 := by
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hd0 : (0 : ℕ) ≠ d := by
      have := (Finset.mem_Ico.mp hd).1
      omega
    simp [Polynomial.coeff_X_pow, hd0]
  rw [hsum0, sub_zero]

/-- For `1 < b`, `reducedDenomPoly b` is a unit in `ℝ⟦X⟧`. -/
theorem isUnit_reducedDenomPoly {b : ℕ} (hb : 1 < b) :
    IsUnit (reducedDenomPoly b : ℝ⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_reducedDenomPoly]
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))

/-- Cleared-denominator formal power series identity for `evilSeries b hb`. -/
theorem clearedDenomPoly_mul_evilSeries (b : ℕ) [NeZero b] (hb : 1 < b) :
    ((-Polynomial.C (b : ℝ) * Polynomial.X + Polynomial.X ^ b +
        Polynomial.C ((b - 1 : ℕ) : ℝ) : Polynomial ℝ) : ℝ⟦X⟧) * evilSeries b hb =
      ((Polynomial.C ((b - 1 : ℕ) : ℝ) * (1 - Polynomial.X) : Polynomial ℝ) : ℝ⟦X⟧) := by
  rw [clearedDenomPoly_eq_one_sub_X_mul_reducedDenomPoly hb.le, Polynomial.coe_mul, mul_assoc,
    reducedDenomPoly_mul_evilSeries b hb, mul_comm, ← Polynomial.coe_C, ← Polynomial.coe_mul]

/-- Simplified formal power series form `h_b(X) = (b - 1) * (reducedDenomPoly b)⁻¹`. -/
theorem theorem1_simplified_powerSeries (b : ℕ) [NeZero b] (hb : 1 < b) :
    evilSeries b hb =
      PowerSeries.C ((b - 1 : ℕ) : ℝ) * Ring.inverse (reducedDenomPoly b : ℝ⟦X⟧) := by
  have hu := isUnit_reducedDenomPoly hb
  calc
    evilSeries b hb
      = Ring.inverse (reducedDenomPoly b : ℝ⟦X⟧) *
          ((reducedDenomPoly b : ℝ⟦X⟧) * evilSeries b hb) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
    _ = PowerSeries.C ((b - 1 : ℕ) : ℝ) * Ring.inverse (reducedDenomPoly b : ℝ⟦X⟧) := by
        rw [reducedDenomPoly_mul_evilSeries b hb, mul_comm]

/-- Formal power series formula for `h_b(X)` in `ℝ⟦X⟧`. -/
theorem theorem1_powerSeries (b : ℕ) [NeZero b] (hb : 1 < b) :
    evilSeries b hb =
      1 + (PowerSeries.X * (1 - PowerSeries.X ^ (b - 1))) *
            Ring.inverse (PowerSeries.C ((b - 1 : ℕ) : ℝ) * (1 - PowerSeries.X)) +
        ((-1 + PowerSeries.X ^ (b - 1)) ^ 2 * PowerSeries.X ^ 2) *
          Ring.inverse
            ((-PowerSeries.C (b : ℝ) * PowerSeries.X + PowerSeries.X ^ b +
                PowerSeries.C ((b - 1 : ℕ) : ℝ)) *
              PowerSeries.C ((b - 1 : ℕ) : ℝ) * (1 - PowerSeries.X)) := by
  let u₁ : ℝ⟦X⟧ := PowerSeries.C ((b - 1 : ℕ) : ℝ)
  let u₂ : ℝ⟦X⟧ := 1 - PowerSeries.X
  let u₃ : ℝ⟦X⟧ := -PowerSeries.C (b : ℝ) * PowerSeries.X + PowerSeries.X ^ b +
    PowerSeries.C ((b - 1 : ℕ) : ℝ)
  have hu₁ : IsUnit u₁ := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hu₂ : IsUnit u₂ := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, PowerSeries.constantCoeff_one,
      PowerSeries.constantCoeff_X, sub_zero]
    exact isUnit_one
  have hu₃ : IsUnit u₃ := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hcc : PowerSeries.constantCoeff u₃ = ((b - 1 : ℕ) : ℝ) := by
      dsimp only [u₃]
      simp [zero_pow (by omega : b ≠ 0)]
    rw [hcc]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hu₁₂ : IsUnit (u₁ * u₂) := hu₁.mul hu₂
  have hu₃₁₂ : IsUnit (u₃ * u₁ * u₂) := (hu₃.mul hu₁).mul hu₂
  have hclear : u₃ * evilSeries b hb = u₁ * u₂ := by
    have h := clearedDenomPoly_mul_evilSeries b hb
    simp only [Polynomial.coe_add, Polynomial.coe_neg, Polynomial.coe_mul, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C] at h
    exact h
  have hmul :
      evilSeries b hb * (u₃ * u₁ * u₂) =
        (1 + (PowerSeries.X * (1 - PowerSeries.X ^ (b - 1))) * Ring.inverse (u₁ * u₂) +
          ((-1 + PowerSeries.X ^ (b - 1)) ^ 2 * PowerSeries.X ^ 2) *
            Ring.inverse (u₃ * u₁ * u₂)) * (u₃ * u₁ * u₂) := by
    have hLHS : evilSeries b hb * (u₃ * u₁ * u₂) = (u₁ * u₂) * (u₁ * u₂) := by
      calc
        evilSeries b hb * (u₃ * u₁ * u₂) = (u₃ * evilSeries b hb) * (u₁ * u₂) := by ring
        _ = (u₁ * u₂) * (u₁ * u₂) := by rw [hclear]
    have hRHS_mid :
        (PowerSeries.X * (1 - PowerSeries.X ^ (b - 1))) * Ring.inverse (u₁ * u₂) *
            (u₃ * u₁ * u₂) =
          PowerSeries.X * (1 - PowerSeries.X ^ (b - 1)) * u₃ := by
      calc
        (PowerSeries.X * (1 - PowerSeries.X ^ (b - 1))) * Ring.inverse (u₁ * u₂) *
            (u₃ * u₁ * u₂)
          = PowerSeries.X * (1 - PowerSeries.X ^ (b - 1)) *
              (Ring.inverse (u₁ * u₂) * (u₁ * u₂)) * u₃ := by ring
        _ = PowerSeries.X * (1 - PowerSeries.X ^ (b - 1)) * u₃ := by
            rw [Ring.inverse_mul_cancel _ hu₁₂, mul_one]
    have hRHS_last :
        ((-1 + PowerSeries.X ^ (b - 1)) ^ 2 * PowerSeries.X ^ 2) *
            Ring.inverse (u₃ * u₁ * u₂) * (u₃ * u₁ * u₂) =
          (-1 + PowerSeries.X ^ (b - 1)) ^ 2 * PowerSeries.X ^ 2 := by
      rw [mul_assoc, Ring.inverse_mul_cancel _ hu₃₁₂, mul_one]
    rw [hLHS, add_mul, add_mul, one_mul, hRHS_mid, hRHS_last]
    have hcb : PowerSeries.C (b : ℝ) = PowerSeries.C ((b - 1 : ℕ) : ℝ) + 1 := by
      have hcb_R : (b : ℝ) = ((b - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub hb.le, Nat.cast_one]
        ring
      rw [hcb_R, map_add, map_one]
    have hpow : (PowerSeries.X : ℝ⟦X⟧) ^ b = PowerSeries.X * PowerSeries.X ^ (b - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hb.le]
    dsimp only [u₁, u₂, u₃]
    rw [hcb, hpow]
    ring
  have hres := congrArg (· * Ring.inverse (u₃ * u₁ * u₂)) hmul
  simpa only [Ring.mul_inverse_cancel_right _ _ hu₃₁₂] using hres

/-- Linear recurrence satisfied by `evilProb b hb n` for `1 ≤ n`:
`(b - 1) * a_b(n) = ∑_{1 ≤ d < b, d ≤ n} a_b(n - d)`. -/
theorem evilProb_recurrence (b : ℕ) [NeZero b] (hb : 1 < b) {n : ℕ} (hn : 1 ≤ n) :
    ((b - 1 : ℕ) : ℝ) * evilProb b hb n =
      ∑ d ∈ Finset.Ico 1 b, if d ≤ n then evilProb b hb (n - d) else 0 := by
  have hcoeff := congrArg (PowerSeries.coeff n) (reducedDenomPoly_mul_evilSeries b hb)
  have hsum_coe : ((∑ d ∈ Finset.Ico 1 b, Polynomial.X ^ d : Polynomial ℝ) : ℝ⟦X⟧) =
      ∑ d ∈ Finset.Ico 1 b, (PowerSeries.X : ℝ⟦X⟧) ^ d := by
    ext k
    simp [Polynomial.coeff_coe]
  rw [reducedDenomPoly_def, Polynomial.coe_sub, Polynomial.coe_C, hsum_coe,
    sub_mul, Finset.sum_mul, map_sub, map_sum, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_of_ne_zero (by omega), coeff_evilSeries] at hcoeff
  have hsum :
      (∑ d ∈ Finset.Ico 1 b,
          PowerSeries.coeff n ((PowerSeries.X : ℝ⟦X⟧) ^ d * evilSeries b hb)) =
        ∑ d ∈ Finset.Ico 1 b, if d ≤ n then evilProb b hb (n - d) else 0 := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [PowerSeries.coeff_X_pow_mul', coeff_evilSeries]
  rw [hsum] at hcoeff
  exact sub_eq_zero.mp hcoeff

/-- Full `(b - 1)`-term linear recurrence for `evilProb b hb n` when `b - 1 ≤ n`. -/
theorem evilProb_recurrence_of_le (b : ℕ) [NeZero b] (hb : 1 < b) {n : ℕ} (hn : b - 1 ≤ n) :
    ((b - 1 : ℕ) : ℝ) * evilProb b hb n =
      ∑ d ∈ Finset.Ico 1 b, evilProb b hb (n - d) := by
  rw [evilProb_recurrence b hb (by omega)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_lt : d < b := (Finset.mem_Ico.mp hd).2
  exact ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim)

/-- Every `n`-evil probability `a_b(n)` is strictly positive for `b > 1`. -/
theorem evilProb_pos (b : ℕ) [NeZero b] (hb : 1 < b) (n : ℕ) : 0 < evilProb b hb n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [evilProb_zero]
      exact zero_lt_one
    · have hrec := evilProb_recurrence b hb hn
      have hterm_nonneg : ∀ d ∈ Finset.Ico 1 b,
          0 ≤ if d ≤ n then evilProb b hb (n - d) else 0 := fun d _ ↦ by
        split_ifs
        · exact evilProb_nonneg b hb _
        · exact le_rfl
      have h1_mem : (1 : ℕ) ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨le_rfl, hb⟩
      have h1_le : (if 1 ≤ n then evilProb b hb (n - 1) else 0) ≤
          ∑ d ∈ Finset.Ico 1 b, if d ≤ n then evilProb b hb (n - d) else 0 :=
        Finset.single_le_sum hterm_nonneg h1_mem
      rw [← hrec, ite_eq_left_iff.mpr (fun h : ¬ 1 ≤ n ↦ False.elim (by omega))] at h1_le
      have hprev : 0 < evilProb b hb (n - 1) := ih (n - 1) (by omega)
      have hbm1 : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - 1)
      exact pos_of_mul_pos_right (lt_of_lt_of_le hprev h1_le) hbm1.le

private lemma neg_reducedDenomPoly_ten :
    -reducedDenomPoly 10 =
      Polynomial.X ^ 9 + Polynomial.X ^ 8 + Polynomial.X ^ 7 + Polynomial.X ^ 6 +
        Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 +
        Polynomial.X - Polynomial.C 9 := by
  rw [reducedDenomPoly_def, Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num
  ring

/-- Base-`10` polynomial relation `h_{10}(X) * (X^9 + X^8 + ... + X - 9) = -9` in `ℝ⟦X⟧`. -/
theorem evilSeries_ten_eq :
    (evilSeries 10 (by decide) : ℝ⟦X⟧) *
        ((Polynomial.X ^ 9 + Polynomial.X ^ 8 + Polynomial.X ^ 7 + Polynomial.X ^ 6 +
          Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 +
          Polynomial.X - Polynomial.C 9 : Polynomial ℝ) : ℝ⟦X⟧) =
      -PowerSeries.C 9 := by
  rw [← neg_reducedDenomPoly_ten, Polynomial.coe_neg, mul_neg, mul_comm,
    reducedDenomPoly_mul_evilSeries 10 (by decide)]
  norm_num

/-- Explicit base-`10` formal power series formula `h_{10}(X) = -9 * (X^9 + ... + X - 9)⁻¹`. -/
theorem evilSeries_ten_inverse :
    evilSeries 10 (by decide) =
      (-PowerSeries.C 9) *
        Ring.inverse
          ((Polynomial.X ^ 9 + Polynomial.X ^ 8 + Polynomial.X ^ 7 + Polynomial.X ^ 6 +
            Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 +
            Polynomial.X - Polynomial.C 9 : Polynomial ℝ) : ℝ⟦X⟧) := by
  have hu : IsUnit
      ((Polynomial.X ^ 9 + Polynomial.X ^ 8 + Polynomial.X ^ 7 + Polynomial.X ^ 6 +
        Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 +
        Polynomial.X - Polynomial.C 9 : Polynomial ℝ) : ℝ⟦X⟧) := by
    rw [← neg_reducedDenomPoly_ten, Polynomial.coe_neg, IsUnit.neg_iff]
    exact isUnit_reducedDenomPoly (by decide)
  rw [← evilSeries_ten_eq, Ring.mul_inverse_cancel_right _ _ hu]

/-- Base-`10` `666`-evil probability `a_{10}(666)` as the `[X^666]` Maclaurin coefficient of
`-9 / (X^9 + X^8 + ... + X - 9)` (`hodes.tex`, lines 151-156). -/
theorem evilProb_ten_666_eq_coeff :
    evilProb 10 (by decide) 666 =
      PowerSeries.coeff 666
        ((-PowerSeries.C 9) *
          Ring.inverse
            ((Polynomial.X ^ 9 + Polynomial.X ^ 8 + Polynomial.X ^ 7 + Polynomial.X ^ 6 +
              Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 +
              Polynomial.X - Polynomial.C 9 : Polynomial ℝ) : ℝ⟦X⟧)) := by
  rw [← evilSeries_ten_inverse, coeff_evilSeries]

/-- The reduced base-`b` denominator polynomial has no zeros in `{z : ℂ | ‖z‖ ≤ 1} \ {1}`. -/
theorem reducedDenomPoly_aeval_complex_ne_zero {b : ℕ} (hb : 1 < b) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) : Polynomial.aeval z (reducedDenomPoly b) ≠ 0 := by
  have hcard : ((Finset.Ico 1 b).card : ℂ) = ((b - 1 : ℕ) : ℂ) := by simp
  have haeval : Polynomial.aeval z (reducedDenomPoly b) =
      ∑ d ∈ Finset.Ico 1 b, (1 - z ^ d) := by
    rw [reducedDenomPoly_def, map_sub, Polynomial.aeval_C, map_sum, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_one, hcard]
    simp [Polynomial.aeval_X_pow]
  have hre : (Polynomial.aeval z (reducedDenomPoly b)).re =
      ∑ d ∈ Finset.Ico 1 b, (1 - (z ^ d).re) := by
    rw [haeval, Complex.re_sum]
    refine Finset.sum_congr rfl fun d _ ↦ by simp
  have hterm_nn : ∀ d ∈ Finset.Ico 1 b, 0 ≤ 1 - (z ^ d).re := fun d _ ↦ by
    have hle : (z ^ d).re ≤ 1 := (Complex.re_le_norm (z ^ d)).trans
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz)
    linarith
  have hz_re_lt : z.re < 1 := by
    have hre_le : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
    refine lt_of_le_of_ne hre_le fun hre_eq ↦ hz1 ?_
    have him_sq : z.im ^ 2 ≤ 0 := by
      have hsq := Complex.sq_norm_sub_sq_re z
      have hz_sq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      nlinarith [sq_nonneg z.im]
    have him0 : z.im = 0 := by nlinarith [sq_nonneg z.im]
    exact Complex.ext hre_eq him0
  have h1_mem : (1 : ℕ) ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨le_rfl, hb⟩
  have hpos_re : 0 < (Polynomial.aeval z (reducedDenomPoly b)).re := by
    rw [hre]
    have hle := Finset.single_le_sum hterm_nn h1_mem
    rw [pow_one] at hle
    linarith
  intro h0
  rw [h0, Complex.zero_re] at hpos_re
  exact lt_irrefl 0 hpos_re

/-- The reduced base-`b` denominator polynomial has no zeros in the open unit disc `‖z‖ < 1`. -/
theorem reducedDenomPoly_aeval_complex_ne_zero_of_norm_lt_one {b : ℕ} (hb : 1 < b) {z : ℂ}
    (hz : ‖z‖ < 1) : Polynomial.aeval z (reducedDenomPoly b) ≠ 0 :=
  reducedDenomPoly_aeval_complex_ne_zero hb hz.le (fun h ↦ by simp [h] at hz)

/-- Both denominators in the complex formula for `h_b(x)` are nonzero on `‖x‖ < 1`. -/
theorem theorem1_denom_complex_ne_zero (b : ℕ) (hb : 1 < b) {x : ℂ} (hx : ‖x‖ < 1) :
    ((b - 1 : ℕ) : ℂ) * (1 - x) ≠ 0 ∧ -(b : ℂ) * x + x ^ b + ((b - 1 : ℕ) : ℂ) ≠ 0 := by
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (fun h ↦ by simp [← h] at hx)
  have hbm1 : ((b - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfact : -(b : ℂ) * x + x ^ b + ((b - 1 : ℕ) : ℂ) =
      (1 - x) * Polynomial.aeval x (reducedDenomPoly b) := by
    have h := congrArg (Polynomial.aeval x)
      (clearedDenomPoly_eq_one_sub_X_mul_reducedDenomPoly hb.le)
    simpa [map_add, map_sub, map_neg, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      using h
  refine ⟨mul_ne_zero hbm1 hx1, ?_⟩
  rw [hfact]
  exact mul_ne_zero hx1 (reducedDenomPoly_aeval_complex_ne_zero_of_norm_lt_one hb hx)

private lemma evalAt_evilSeries_complex (b : ℕ) [NeZero b] (hb : 1 < b) (x : ℂ) :
    (evilSeries b hb).evalAt x = ∑' n : ℕ, (evilProb b hb n : ℂ) * x ^ n := by
  rw [PowerSeries.evalAt_def]
  refine tsum_congr fun n ↦ ?_
  simp [Algebra.smul_def]

/-- For `‖x‖ < 1`, the complex power series `∑ n, a_b(n) x^n` is summable. -/
theorem summable_evilProb_mul_pow_complex (b : ℕ) [NeZero b] (hb : 1 < b) {x : ℂ}
    (hx : ‖x‖ < 1) : Summable fun n : ℕ ↦ (evilProb b hb n : ℂ) * x ^ n := by
  simpa [Algebra.smul_def] using ((evilSeries_onOpenDisc b hb).hasSum_evalAt hx).summable

/-- Reduced analytic form of `h_b(x)` on the complex open unit disc `‖x‖ < 1`. -/
theorem theorem1_simplified_complex (b : ℕ) [NeZero b] (hb : 1 < b) {x : ℂ} (hx : ‖x‖ < 1) :
    (∑' n : ℕ, (evilProb b hb n : ℂ) * x ^ n) =
      ((b : ℂ) - 1) / ((b : ℂ) - 1 - ∑ d ∈ Finset.Ico 1 b, x ^ d) := by
  have hmul := (PowerSeries.onOpenDisc_coe (reducedDenomPoly b) (R₀ := 1)).evalAt_mul
    (evilSeries_onOpenDisc b hb) hx
  rw [reducedDenomPoly_mul_evilSeries b hb, PowerSeries.evalAt_C, PowerSeries.evalAt_coe,
    evalAt_evilSeries_complex] at hmul
  have hne := reducedDenomPoly_aeval_complex_ne_zero_of_norm_lt_one hb hx
  have haeval : Polynomial.aeval x (reducedDenomPoly b) =
      ((b : ℂ) - 1 - ∑ d ∈ Finset.Ico 1 b, x ^ d) := by
    rw [reducedDenomPoly_def, map_sub, Polynomial.aeval_C, map_sum, Nat.cast_sub hb.le,
      Nat.cast_one]
    simp [Polynomial.aeval_X_pow]
  have hbm1 : algebraMap ℝ ℂ ((b - 1 : ℕ) : ℝ) = (b : ℂ) - 1 := by
    simp [Nat.cast_sub hb.le]
  rw [haeval, hbm1] at hmul
  have hne' : ((b : ℂ) - 1 - ∑ d ∈ Finset.Ico 1 b, x ^ d) ≠ 0 := haeval ▸ hne
  exact (eq_div_iff hne').mpr (by rw [mul_comm]; exact hmul.symm)

/-- Analytic generating function identity `h_b(x)` on the complex open unit disc `‖x‖ < 1`. -/
theorem theorem1_complex (b : ℕ) [NeZero b] (hb : 1 < b) {x : ℂ} (hx : ‖x‖ < 1) :
    (∑' n : ℕ, (evilProb b hb n : ℂ) * x ^ n) =
      1 + x * (1 - x ^ (b - 1)) / (((b - 1 : ℕ) : ℂ) * (1 - x)) +
        (-1 + x ^ (b - 1)) ^ 2 * x ^ 2 /
          ((-(b : ℂ) * x + x ^ b + ((b - 1 : ℕ) : ℂ)) * ((b - 1 : ℕ) : ℂ) * (1 - x)) := by
  have hmul := (PowerSeries.onOpenDisc_coe
    (-Polynomial.C (b : ℝ) * Polynomial.X + Polynomial.X ^ b +
      Polynomial.C ((b - 1 : ℕ) : ℝ)) (R₀ := 1)).evalAt_mul (evilSeries_onOpenDisc b hb) hx
  rw [clearedDenomPoly_mul_evilSeries b hb, PowerSeries.evalAt_coe, PowerSeries.evalAt_coe,
    evalAt_evilSeries_complex] at hmul
  have hden := theorem1_denom_complex_ne_zero b hb hx
  have hLHS :
      Polynomial.aeval x (-Polynomial.C (b : ℝ) * Polynomial.X + Polynomial.X ^ b +
        Polynomial.C ((b - 1 : ℕ) : ℝ)) = -(b : ℂ) * x + x ^ b + ((b - 1 : ℕ) : ℂ) := by
    simp [map_add, map_neg, map_mul, map_pow, Polynomial.aeval_X]
  have hRHS :
      Polynomial.aeval x (Polynomial.C ((b - 1 : ℕ) : ℝ) * (1 - Polynomial.X)) =
        ((b - 1 : ℕ) : ℂ) * (1 - x) := by
    simp [map_mul, map_sub, Polynomial.aeval_X]
  rw [hLHS, hRHS] at hmul
  have hdiv : (∑' n : ℕ, (evilProb b hb n : ℂ) * x ^ n) =
      (((b - 1 : ℕ) : ℂ) * (1 - x)) / (-(b : ℂ) * x + x ^ b + ((b - 1 : ℕ) : ℂ)) :=
    (eq_div_iff hden.2).mpr (by rw [mul_comm]; exact hmul.symm)
  rw [hdiv]
  let d1 : ℂ := -(b : ℂ) * x + x ^ b + ((b - 1 : ℕ) : ℂ)
  let d2 : ℂ := ((b - 1 : ℕ) : ℂ) * (1 - x)
  have hd1 : d1 ≠ 0 := hden.2
  have hd2 : d2 ≠ 0 := hden.1
  have hcb : (b : ℂ) = ((b - 1 : ℕ) : ℂ) + 1 := by
    rw [Nat.cast_sub hb.le, Nat.cast_one]
    ring
  have hpow : x ^ b = x * x ^ (b - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hb.le]
  rw [mul_assoc (-(b : ℂ) * x + x ^ b + ((b - 1 : ℕ) : ℂ)) ((b - 1 : ℕ) : ℂ) (1 - x)]
  change d2 / d1 = 1 + x * (1 - x ^ (b - 1)) / d2 +
    (-1 + x ^ (b - 1)) ^ 2 * x ^ 2 / (d1 * d2)
  field_simp [hd1, hd2]
  dsimp only [d1, d2]
  rw [hcb, hpow]
  ring

/-- For `‖x‖ < 1`, the real power series `∑ n, a_b(n) x^n` is summable. -/
theorem summable_evilProb_mul_pow_real (b : ℕ) [NeZero b] (hb : 1 < b) {x : ℝ}
    (hx : ‖x‖ < 1) : Summable fun n : ℕ ↦ evilProb b hb n * x ^ n := by
  simpa [Algebra.smul_def] using ((evilSeries_onOpenDisc b hb).hasSum_evalAt hx).summable

/-- Reduced analytic form of `h_b(x)` on the real open unit interval `‖x‖ < 1`. -/
theorem theorem1_simplified_real (b : ℕ) [NeZero b] (hb : 1 < b) {x : ℝ} (hx : ‖x‖ < 1) :
    (∑' n : ℕ, evilProb b hb n * x ^ n) =
      ((b : ℝ) - 1) / ((b : ℝ) - 1 - ∑ d ∈ Finset.Ico 1 b, x ^ d) := by
  apply Complex.ofReal_injective
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hx
  have hC := theorem1_simplified_complex b hb hxC
  simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_mul] at hC
  rw [← Complex.ofReal_tsum] at hC
  simpa [Complex.ofReal_sum] using hC

/-- Analytic generating function identity `h_b(x)` on the real open unit interval `‖x‖ < 1`. -/
theorem theorem1_real (b : ℕ) [NeZero b] (hb : 1 < b) {x : ℝ} (hx : ‖x‖ < 1) :
    (∑' n : ℕ, evilProb b hb n * x ^ n) =
      1 + x * (1 - x ^ (b - 1)) / (((b - 1 : ℕ) : ℝ) * (1 - x)) +
        (-1 + x ^ (b - 1)) ^ 2 * x ^ 2 /
          ((-(b : ℝ) * x + x ^ b + ((b - 1 : ℕ) : ℝ)) * ((b - 1 : ℕ) : ℝ) * (1 - x)) := by
  apply Complex.ofReal_injective
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hx
  have hC := theorem1_complex b hb hxC
  simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_mul] at hC
  rw [← Complex.ofReal_tsum] at hC
  simpa using hC

/-- Base-`10` rational sum `-9 / (x^9 + ... + x - 9)` on `‖x‖ < 1`. -/
theorem evilSeries_ten_tsum_real {x : ℝ} (hx : ‖x‖ < 1) :
    (∑' n : ℕ, evilProb 10 (by decide) n * x ^ n) =
      -(9 : ℝ) / (x ^ 9 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x - 9) := by
  rw [theorem1_simplified_real 10 (by decide) hx]
  have hIco : ∑ d ∈ Finset.Ico 1 10, x ^ d =
      x ^ 9 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp [Finset.sum_range_succ]
    ring
  rw [hIco]
  norm_num
  rw [show x ^ 9 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x - 9 =
    -(9 - (x ^ 9 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x)) by ring,
    div_neg, neg_div, neg_neg]

end TheoremOne

end Papers.arxiv_2510_03940

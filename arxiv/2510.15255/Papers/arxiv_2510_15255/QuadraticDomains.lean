module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnathan Cai, Ryan Diehl, William Gasarch,
   Ian Kim, Rohan Sinha, "Estimating the Number of Primes In Unusual Domains",
   arXiv:2510.15255 (v1), https://arxiv.org/abs/2510.15255. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Zsqrtd.ImaginaryOrder
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Papers.arxiv_2510_15255.GaussianPrimes
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.ComputeDegree

/-!
# Quadratic Integral Domains, Prime-Counting Functions, and Maximal Orders

This module formalizes Section 5, Item 1 (imaginary quadratic domains `ℤ[√(-d)]`, standard norm
`N(a + b√(-d)) = a^2 + d b^2`, norm-bounded and Euclidean-bounded prime-counting functions, and
asymptotics at `d = 1`), Section 5, Item 2a (integral closures and Examples 1–5), and the
maximal quadratic orders `𝕆(√d)` of *Estimating the Number of Primes In Unusual Domains*
(`arXiv:2510.15255v1`), proved in Lean with standard axioms.

## Main declarations

- **Prime-counting functions in `ℤ[√(-d)]` (Section 5, Item 1)**: `zsqrtdNegNorm`,
  `zsqrtdNegNorm_def`, `zsqrtdNegNorm_eq`, `zsqrtdNegPrimeFinsetByNorm`,
  `mem_zsqrtdNegPrimeFinsetByNorm`, `zsqrtdNegPrimeCountByNorm`,
  `zsqrtdNegPrimeCountByNorm_def`, `zsqrtdNegPrimeFinsetByEuclid`,
  `mem_zsqrtdNegPrimeFinsetByEuclid`, `zsqrtdNegPrimeCountByEuclid`,
  `zsqrtdNegPrimeCountByEuclid_def`, `zsqrtdNegPrimeCountByNorm_mono`,
  `zsqrtdNegPrimeCountByEuclid_mono`, `zsqrtdNegPrimeCountByNorm_le_euclid`,
  `one_add_sqrtd_neg_one_mem_zsqrtdNegPrimeFinsetByNorm`,
  `zsqrtdNegPrimeCountByNorm_one_eq_gaussianFirstQuadPrimeCount`,
  `zsqrtdNegPrimeCountByEuclid_one_eq_gaussianFirstQuadPrimeCount`,
  `zsqrtdNegPrimeCountByNorm_one_isEquivalent`, and
  `zsqrtdNegPrimeCountByEuclid_one_isEquivalent`.
- **Integral closure specification**: `isIntegral_iff_exists_monic_eval₂_eq_zero` and
  `mem_integralClosure_iff_isIntegral`.
- **Integral closures in quadratic fields**: `integralClosure_int_rat_eq_bot`,
  `ringOfIntegers_rat_equiv_int`, `integralClosure_int_quadraticNegOne_eq`,
  `ringOfIntegers_quadraticNegOne_equiv`, `ringOfIntegers_quadraticNegOne_equiv_gaussianInt`,
  `goldenRatioModel`, `isIntegral_goldenRatioModel`, `goldenRatioModel_notMem_baseChange_range`,
  `not_isIntegrallyClosed_zsqrtd_five`, `integralClosure_int_quadraticFive_ne`,
  `integralClosure_int_quadraticFive_eq`, `ringOfIntegers_quadraticFive_equiv`,
  `integralClosure_int_quadratic_eq_of_mod_four_eq_two_or_three`,
  `ringOfIntegers_quadratic_equiv_of_mod_four_eq_two_or_three`,
  `ringOfIntegers_quadratic_equiv_zsqrtd_of_mod_four_ne_one`,
  `integralClosure_int_quadratic_eq_of_mod_four_eq_one`,
  `ringOfIntegers_quadratic_equiv_of_mod_four_eq_one`,
  `not_nonempty_ringOfIntegers_neg_three_ringEquiv_golden`, and
  `not_nonempty_integralClosure_neg_three_ringEquiv_golden`.
- **Maximal quadratic orders `𝕆(√d)`**: `quadraticOrderO`, `mod_four_ne_one_iff_of_squarefree`,
  `quadraticOrderOEquivZsqrtd`, `quadraticOrderOEquivZsqrtd_apply`, `quadraticOrderOEquivModel`,
  `quadraticOrderOEquivHalf`, `quadraticOrderOEquivHalf_apply`, and
  `quadraticOrderOEquivRingOfIntegers`.

## Source correspondence

- **Section 5, Item 1 (`\label{se:other}`, lines 581–594)**: `zsqrtdNegNorm`,
  `zsqrtdNegPrimeFinsetByNorm`, `zsqrtdNegPrimeCountByNorm`, `zsqrtdNegPrimeFinsetByEuclid`,
  `zsqrtdNegPrimeCountByEuclid`, comparison inequalities, and `d = 1` asymptotics.
- **Definition 5.1 (Integral elements and integral closure)**:
  `isIntegral_iff_exists_monic_eval₂_eq_zero`, `mem_integralClosure_iff_isIntegral`.
- **Examples 1–5 (Integral closure in `ℚ` and `ℚ(√d)`)**: `integralClosure_int_rat_eq_bot`,
  `ringOfIntegers_rat_equiv_int`, `integralClosure_int_quadraticNegOne_eq`,
  `ringOfIntegers_quadraticNegOne_equiv`, `goldenRatioModel`, `isIntegral_goldenRatioModel`,
  `not_isIntegrallyClosed_zsqrtd_five`, `integralClosure_int_quadraticFive_ne`,
  `integralClosure_int_quadraticFive_eq`, `ringOfIntegers_quadraticFive_equiv`,
  `integralClosure_int_quadratic_eq_of_mod_four_eq_two_or_three`,
  `ringOfIntegers_quadratic_equiv_of_mod_four_eq_two_or_three`,
  `integralClosure_int_quadratic_eq_of_mod_four_eq_one`,
  `ringOfIntegers_quadratic_equiv_of_mod_four_eq_one`.
- **Maximal quadratic order `𝕆(√d)`**: `quadraticOrderO` and its `RingEquiv`/`AlgEquiv` API.

## Formalization notes

1. **Integral closure for `d ≡ 1 (mod 4)`**: The source writes `ℤ[(1 + √5)/2]` instead of
   `ℤ[(1 + √d)/2]` for general squarefree `d ≡ 1 (mod 4)`;
   `not_nonempty_ringOfIntegers_neg_three_ringEquiv_golden` and
   `not_nonempty_integralClosure_neg_three_ringEquiv_golden` give counterexamples at `d = -3`.
-/

public section

namespace Papers.arxiv_2510_15255

open scoped Asymptotics
open Polynomial NumberField

/-! ### Section 5, Item 1: Prime-counting functions in `ℤ[√(-d)]` -/

/-- The standard norm `N(a + b√(-d)) = a^2 + d b^2` on `ℤ[√(-d)]`. -/
def zsqrtdNegNorm (d : ℕ) (z : ℤ√(-d : ℤ)) : ℤ :=
  z.norm

/-- Definitional formula for `zsqrtdNegNorm`. -/
theorem zsqrtdNegNorm_def (d : ℕ) (z : ℤ√(-d : ℤ)) :
    zsqrtdNegNorm d z = z.norm := by
  rfl

/-- Coordinate formula `N(a + b√(-d)) = a^2 + d b^2`. -/
theorem zsqrtdNegNorm_eq (d : ℕ) (a b : ℤ) :
    zsqrtdNegNorm d ⟨a, b⟩ = a ^ 2 + (d : ℤ) * b ^ 2 := by
  rw [zsqrtdNegNorm_def, Zsqrtd.norm_def]
  ring

/-- The finite set of primes `a + b√(-d) ∈ ℤ[√(-d)]` with `a, b ≥ 0` and `a^2 + d b^2 ≤ r`
(defined as `∅` when `d = 0`, where `b` is unbounded by `a^2 ≤ r`). -/
noncomputable def zsqrtdNegPrimeFinsetByNorm (d : ℕ) (r : ℝ) : Finset (ℤ√(-d : ℤ)) := by
  classical
  exact if d = 0 then ∅
  else (((Finset.Icc 0 ⌊Real.sqrt r⌋₊) ×ˢ (Finset.Icc 0 ⌊Real.sqrt r⌋₊)).image
    fun p : ℕ × ℕ ↦ (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : ℤ√(-d : ℤ))).filter
    fun z ↦ ((z.re ^ 2 + (d : ℤ) * z.im ^ 2 : ℤ) : ℝ) ≤ r ∧ Prime z

/-- Membership characterization for `zsqrtdNegPrimeFinsetByNorm` when `1 ≤ d`. -/
@[simp, grind =]
theorem mem_zsqrtdNegPrimeFinsetByNorm {d : ℕ} (hd : 1 ≤ d) {r : ℝ} {z : ℤ√(-d : ℤ)} :
    z ∈ zsqrtdNegPrimeFinsetByNorm d r ↔
      0 ≤ z.re ∧ 0 ≤ z.im ∧ ((z.re ^ 2 + (d : ℤ) * z.im ^ 2 : ℤ) : ℝ) ≤ r ∧ Prime z := by
  classical
  have hd0 : d ≠ 0 := by omega
  simp only [zsqrtdNegPrimeFinsetByNorm, hd0, ↓reduceIte, Finset.mem_filter, Finset.mem_image,
    Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨⟨a, b, ⟨⟨_, _⟩, ⟨_, _⟩⟩, rfl⟩, hnorm, hprime⟩
    exact ⟨Nat.cast_nonneg a, Nat.cast_nonneg b, hnorm, hprime⟩
  · rintro ⟨hre, him, hnorm, hprime⟩
    have hsum_nonneg : (0 : ℤ) ≤ z.re ^ 2 + (d : ℤ) * z.im ^ 2 := by positivity
    have hr : 0 ≤ r := (by exact_mod_cast hsum_nonneg : (0 : ℝ) ≤ _).trans hnorm
    have ha_sq : (z.re.toNat : ℝ) ^ 2 ≤ r := by
      have ha_cast : (z.re.toNat : ℝ) = (z.re : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hre
      rw [ha_cast]
      have hle : (z.re : ℝ) ^ 2 ≤ ((z.re ^ 2 + (d : ℤ) * z.im ^ 2 : ℤ) : ℝ) := by
        push_cast
        nlinarith [sq_nonneg (z.im : ℝ), Nat.cast_nonneg (α := ℝ) d]
      exact hle.trans hnorm
    have hb_sq : (z.im.toNat : ℝ) ^ 2 ≤ r := by
      have hb_cast : (z.im.toNat : ℝ) = (z.im : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg him
      rw [hb_cast]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hle : (z.im : ℝ) ^ 2 ≤ ((z.re ^ 2 + (d : ℤ) * z.im ^ 2 : ℤ) : ℝ) := by
        push_cast
        nlinarith [sq_nonneg (z.re : ℝ), sq_nonneg (z.im : ℝ)]
      exact hle.trans hnorm
    have ha_le : z.re.toNat ≤ ⌊Real.sqrt r⌋₊ := by
      refine Nat.le_floor ?_
      rw [← Real.sq_sqrt hr] at ha_sq
      nlinarith [Nat.cast_nonneg (α := ℝ) z.re.toNat, Real.sqrt_nonneg r]
    have hb_le : z.im.toNat ≤ ⌊Real.sqrt r⌋₊ := by
      refine Nat.le_floor ?_
      rw [← Real.sq_sqrt hr] at hb_sq
      nlinarith [Nat.cast_nonneg (α := ℝ) z.im.toNat, Real.sqrt_nonneg r]
    refine ⟨⟨z.re.toNat, z.im.toNat, ⟨⟨Nat.zero_le _, ha_le⟩, ⟨Nat.zero_le _, hb_le⟩⟩, ?_⟩,
      hnorm, hprime⟩
    ext <;> simp [Int.toNat_of_nonneg hre, Int.toNat_of_nonneg him]

/-- The norm-bounded first-quadrant prime counting function in `ℤ[√(-d)]`. -/
noncomputable def zsqrtdNegPrimeCountByNorm (d : ℕ) (r : ℝ) : ℕ :=
  (zsqrtdNegPrimeFinsetByNorm d r).card

/-- Definitional formula for `zsqrtdNegPrimeCountByNorm`. -/
theorem zsqrtdNegPrimeCountByNorm_def (d : ℕ) (r : ℝ) :
    zsqrtdNegPrimeCountByNorm d r = (zsqrtdNegPrimeFinsetByNorm d r).card := by
  rfl

/-- The finite set of primes `a + b√(-d) ∈ ℤ[√(-d)]` with `a, b ≥ 0` and `a^2 + b^2 ≤ r`. -/
noncomputable def zsqrtdNegPrimeFinsetByEuclid (d : ℕ) (r : ℝ) : Finset (ℤ√(-d : ℤ)) := by
  classical
  exact (((Finset.Icc 0 ⌊Real.sqrt r⌋₊) ×ˢ (Finset.Icc 0 ⌊Real.sqrt r⌋₊)).image
    fun p : ℕ × ℕ ↦ (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : ℤ√(-d : ℤ))).filter
    fun z ↦ ((z.re ^ 2 + z.im ^ 2 : ℤ) : ℝ) ≤ r ∧ Prime z

/-- Membership characterization for `zsqrtdNegPrimeFinsetByEuclid`. -/
@[simp, grind =]
theorem mem_zsqrtdNegPrimeFinsetByEuclid {d : ℕ} {r : ℝ} {z : ℤ√(-d : ℤ)} :
    z ∈ zsqrtdNegPrimeFinsetByEuclid d r ↔
      0 ≤ z.re ∧ 0 ≤ z.im ∧ ((z.re ^ 2 + z.im ^ 2 : ℤ) : ℝ) ≤ r ∧ Prime z := by
  classical
  simp only [zsqrtdNegPrimeFinsetByEuclid, Finset.mem_filter, Finset.mem_image,
    Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨⟨a, b, ⟨⟨_, _⟩, ⟨_, _⟩⟩, rfl⟩, heuc, hprime⟩
    exact ⟨Nat.cast_nonneg a, Nat.cast_nonneg b, heuc, hprime⟩
  · rintro ⟨hre, him, heuc, hprime⟩
    have hsum_nonneg : (0 : ℤ) ≤ z.re ^ 2 + z.im ^ 2 := by positivity
    have hr : 0 ≤ r := (by exact_mod_cast hsum_nonneg : (0 : ℝ) ≤ _).trans heuc
    have ha_sq : (z.re.toNat : ℝ) ^ 2 ≤ r := by
      have ha_cast : (z.re.toNat : ℝ) = (z.re : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hre
      rw [ha_cast]
      have hle : (z.re : ℝ) ^ 2 ≤ ((z.re ^ 2 + z.im ^ 2 : ℤ) : ℝ) := by
        push_cast
        linarith [sq_nonneg (z.im : ℝ)]
      exact hle.trans heuc
    have hb_sq : (z.im.toNat : ℝ) ^ 2 ≤ r := by
      have hb_cast : (z.im.toNat : ℝ) = (z.im : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg him
      rw [hb_cast]
      have hle : (z.im : ℝ) ^ 2 ≤ ((z.re ^ 2 + z.im ^ 2 : ℤ) : ℝ) := by
        push_cast
        linarith [sq_nonneg (z.re : ℝ)]
      exact hle.trans heuc
    have ha_le : z.re.toNat ≤ ⌊Real.sqrt r⌋₊ := by
      refine Nat.le_floor ?_
      rw [← Real.sq_sqrt hr] at ha_sq
      nlinarith [Nat.cast_nonneg (α := ℝ) z.re.toNat, Real.sqrt_nonneg r]
    have hb_le : z.im.toNat ≤ ⌊Real.sqrt r⌋₊ := by
      refine Nat.le_floor ?_
      rw [← Real.sq_sqrt hr] at hb_sq
      nlinarith [Nat.cast_nonneg (α := ℝ) z.im.toNat, Real.sqrt_nonneg r]
    refine ⟨⟨z.re.toNat, z.im.toNat, ⟨⟨Nat.zero_le _, ha_le⟩, ⟨Nat.zero_le _, hb_le⟩⟩, ?_⟩,
      heuc, hprime⟩
    ext <;> simp [Int.toNat_of_nonneg hre, Int.toNat_of_nonneg him]

/-- The Euclidean-bounded first-quadrant prime counting function in `ℤ[√(-d)]`. -/
noncomputable def zsqrtdNegPrimeCountByEuclid (d : ℕ) (r : ℝ) : ℕ :=
  (zsqrtdNegPrimeFinsetByEuclid d r).card

/-- Definitional formula for `zsqrtdNegPrimeCountByEuclid`. -/
theorem zsqrtdNegPrimeCountByEuclid_def (d : ℕ) (r : ℝ) :
    zsqrtdNegPrimeCountByEuclid d r = (zsqrtdNegPrimeFinsetByEuclid d r).card := by
  rfl

/-- Monotonicity of `zsqrtdNegPrimeCountByNorm` in the bound `r`. -/
theorem zsqrtdNegPrimeCountByNorm_mono (d : ℕ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    zsqrtdNegPrimeCountByNorm d r₁ ≤ zsqrtdNegPrimeCountByNorm d r₂ := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [zsqrtdNegPrimeCountByNorm_def, zsqrtdNegPrimeFinsetByNorm]
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    refine Finset.card_le_card fun z hz ↦ ?_
    rw [mem_zsqrtdNegPrimeFinsetByNorm hd1] at hz ⊢
    exact ⟨hz.1, hz.2.1, hz.2.2.1.trans hr, hz.2.2.2⟩

/-- Monotonicity of `zsqrtdNegPrimeCountByEuclid` in the bound `r`. -/
theorem zsqrtdNegPrimeCountByEuclid_mono (d : ℕ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    zsqrtdNegPrimeCountByEuclid d r₁ ≤ zsqrtdNegPrimeCountByEuclid d r₂ := by
  refine Finset.card_le_card fun z hz ↦ ?_
  rw [mem_zsqrtdNegPrimeFinsetByEuclid] at hz ⊢
  exact ⟨hz.1, hz.2.1, hz.2.2.1.trans hr, hz.2.2.2⟩

/-- For `1 ≤ d`, the norm-bounded prime count is at most the Euclidean-bounded prime count. -/
theorem zsqrtdNegPrimeCountByNorm_le_euclid {d : ℕ} (hd : 1 ≤ d) (r : ℝ) :
    zsqrtdNegPrimeCountByNorm d r ≤ zsqrtdNegPrimeCountByEuclid d r := by
  refine Finset.card_le_card fun z hz ↦ ?_
  rw [mem_zsqrtdNegPrimeFinsetByNorm hd] at hz
  rw [mem_zsqrtdNegPrimeFinsetByEuclid]
  refine ⟨hz.1, hz.2.1, ?_, hz.2.2.2⟩
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hle : ((z.re ^ 2 + z.im ^ 2 : ℤ) : ℝ) ≤ ((z.re ^ 2 + (d : ℤ) * z.im ^ 2 : ℤ) : ℝ) := by
    push_cast
    nlinarith [sq_nonneg (z.im : ℝ)]
  exact hle.trans hz.2.2.1

/-- Non-vacuity witness: `1 + √(-1)` belongs to `zsqrtdNegPrimeFinsetByNorm 1 2`. -/
theorem one_add_sqrtd_neg_one_mem_zsqrtdNegPrimeFinsetByNorm :
    (⟨1, 1⟩ : ℤ√(-1 : ℤ)) ∈ zsqrtdNegPrimeFinsetByNorm 1 2 := by
  rw [mem_zsqrtdNegPrimeFinsetByNorm le_rfl]
  refine ⟨by decide, by decide, by norm_num, ?_⟩
  exact (GaussianInt.mem_primeFinset.mp GaussianInt.one_add_i_mem_primeFinset_two).2

/-- At `d = 1` and `0 ≤ r`, `zsqrtdNegPrimeCountByNorm 1 r` equals `π_G(√r)`. -/
theorem zsqrtdNegPrimeCountByNorm_one_eq_gaussianFirstQuadPrimeCount {r : ℝ} (hr : 0 ≤ r) :
    zsqrtdNegPrimeCountByNorm 1 r = gaussianFirstQuadPrimeCount (Real.sqrt r) := by
  rw [zsqrtdNegPrimeCountByNorm_def, gaussianFirstQuadPrimeCount_def]
  congr 1
  ext z
  rw [mem_zsqrtdNegPrimeFinsetByNorm le_rfl,
    mem_gaussianFirstQuadPrimeFinset_of_nonneg (Real.sqrt_nonneg r), Real.sq_sqrt hr,
    GaussianInt.norm_eq_sq_add_sq]
  have hnorm : ((z.re ^ 2 + ((1 : ℕ) : ℤ) * z.im ^ 2 : ℤ) : ℝ) =
      ((z.re ^ 2 + z.im ^ 2 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hnorm]
  tauto

/-- At `d = 1` and `0 ≤ r`, `zsqrtdNegPrimeCountByEuclid 1 r` equals `π_G(√r)`. -/
theorem zsqrtdNegPrimeCountByEuclid_one_eq_gaussianFirstQuadPrimeCount {r : ℝ} (hr : 0 ≤ r) :
    zsqrtdNegPrimeCountByEuclid 1 r = gaussianFirstQuadPrimeCount (Real.sqrt r) := by
  rw [zsqrtdNegPrimeCountByEuclid_def, gaussianFirstQuadPrimeCount_def]
  congr 1
  ext z
  rw [mem_zsqrtdNegPrimeFinsetByEuclid,
    mem_gaussianFirstQuadPrimeFinset_of_nonneg (Real.sqrt_nonneg r), Real.sq_sqrt hr,
    GaussianInt.norm_eq_sq_add_sq]
  tauto

private lemma tendsto_sqrt_atTop : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨max b 0 ^ 2, fun r hr ↦ ?_⟩
  calc b ≤ max b 0 := le_max_left b 0
    _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
    _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hr

/-- At `d = 1`, the norm-bounded first-quadrant prime count satisfies
`zsqrtdNegPrimeCountByNorm 1 r ~ r / ln r` as `r → ∞`. -/
theorem zsqrtdNegPrimeCountByNorm_one_isEquivalent :
    (fun r : ℝ ↦ (zsqrtdNegPrimeCountByNorm 1 r : ℝ)) ~[Filter.atTop]
      fun r ↦ r / Real.log r := by
  have hcomp :
      (fun r : ℝ ↦ (gaussianFirstQuadPrimeCount (Real.sqrt r) : ℝ)) ~[Filter.atTop]
        fun r ↦ gaussianPrimeEstimate (Real.sqrt r) :=
    gaussianFirstQuadPrimeCount_isEquivalent.comp_tendsto tendsto_sqrt_atTop
  have hleft :
      (fun r : ℝ ↦ (zsqrtdNegPrimeCountByNorm 1 r : ℝ)) =ᶠ[Filter.atTop]
        fun r ↦ (gaussianFirstQuadPrimeCount (Real.sqrt r) : ℝ) :=
    (Filter.eventually_ge_atTop (0 : ℝ)).mono fun r hr ↦ by
      dsimp only
      rw [zsqrtdNegPrimeCountByNorm_one_eq_gaussianFirstQuadPrimeCount hr]
  have hright :
      (fun r : ℝ ↦ gaussianPrimeEstimate (Real.sqrt r)) =ᶠ[Filter.atTop]
        fun r ↦ r / Real.log r :=
    (Filter.eventually_ge_atTop (2 : ℝ)).mono fun r hr ↦ by
      dsimp only
      rw [gaussianPrimeEstimate_def, Real.sq_sqrt (by linarith), Real.log_sqrt (by linarith)]
      ring
  exact (hcomp.congr_left hleft.symm).congr_right hright

/-- At `d = 1`, the Euclidean-bounded first-quadrant prime count satisfies
`zsqrtdNegPrimeCountByEuclid 1 r ~ r / ln r` as `r → ∞`. -/
theorem zsqrtdNegPrimeCountByEuclid_one_isEquivalent :
    (fun r : ℝ ↦ (zsqrtdNegPrimeCountByEuclid 1 r : ℝ)) ~[Filter.atTop]
      fun r ↦ r / Real.log r := by
  have hleft :
      (fun r : ℝ ↦ (zsqrtdNegPrimeCountByEuclid 1 r : ℝ)) =ᶠ[Filter.atTop]
        fun r ↦ (zsqrtdNegPrimeCountByNorm 1 r : ℝ) :=
    (Filter.eventually_ge_atTop (0 : ℝ)).mono fun r hr ↦ by
      dsimp only
      rw [zsqrtdNegPrimeCountByEuclid_one_eq_gaussianFirstQuadPrimeCount hr,
        zsqrtdNegPrimeCountByNorm_one_eq_gaussianFirstQuadPrimeCount hr]
  exact zsqrtdNegPrimeCountByNorm_one_isEquivalent.congr_left hleft.symm

/-! ### Section 5, Item 2a: Integral closures and Examples 1–5 -/

private lemma not_isSquare_of_squarefree_of_ne_one {d : ℤ} (hsf : Squarefree d) (hd1 : d ≠ 1) :
    ¬ IsSquare d := by
  rintro ⟨m, rfl⟩
  rcases Int.isUnit_iff.mp (hsf m ⟨1, by ring⟩) with rfl | rfl <;> exact hd1 rfl

private lemma fact_not_isSquare_of_squarefree_of_ne_one {d : ℤ} (hsf : Squarefree d)
    (hd1 : d ≠ 1) : Fact (¬ IsSquare d) :=
  ⟨not_isSquare_of_squarefree_of_ne_one hsf hd1⟩

private lemma squarefree_neg_one : Squarefree (-1 : ℤ) :=
  Int.squarefree_natAbs.mp (by simp)

private lemma squarefree_neg_three : Squarefree (-3 : ℤ) :=
  Int.squarefree_natAbs.mp (by simpa using Nat.prime_three.squarefree)

private lemma squarefree_five : Squarefree (5 : ℤ) :=
  Int.squarefree_natAbs.mp (by simpa using Nat.prime_five.squarefree)

local instance instFactNotIsSquareNegOneInt : Fact (¬ IsSquare (-1 : ℤ)) :=
  fact_not_isSquare_of_squarefree_of_ne_one squarefree_neg_one (by decide)

local instance instFactNotIsSquareNegOneRat : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by nlinarith⟩

local instance instFactNotIsSquareNegThreeInt : Fact (¬ IsSquare (-3 : ℤ)) :=
  fact_not_isSquare_of_squarefree_of_ne_one squarefree_neg_three (by decide)

local instance instFactNotIsSquareNegThreeRat : Fact (¬ IsSquare (-3 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by nlinarith⟩

local instance instFactNotIsSquareFiveInt : Fact (¬ IsSquare (5 : ℤ)) :=
  fact_not_isSquare_of_squarefree_of_ne_one squarefree_five (by decide)

local instance instFactNotIsSquareFiveRat : Fact (¬ IsSquare (5 : ℚ)) :=
  ⟨Rat.isSquare_intCast_iff.not.mpr (fact_not_isSquare_of_squarefree_of_ne_one squarefree_five
    (by decide)).out⟩

private def quadraticAlgebraZeroEquivZsqrtd (d : ℤ) : QuadraticAlgebra ℤ d 0 ≃+* ℤ√d where
  toFun z := ⟨z.re, z.im⟩
  invFun w := ⟨w.re, w.im⟩
  left_inv z := by cases z; rfl
  right_inv w := by cases w; rfl
  map_mul' _ _ := by ext <;> simp
  map_add' _ _ := by ext <;> rfl

/-- An element `x : S` is integral over `R` if and only if it is a root of a monic polynomial in
`R[X]`. -/
theorem isIntegral_iff_exists_monic_eval₂_eq_zero {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (x : S) :
    IsIntegral R x ↔ ∃ p : R[X], p.Monic ∧ Polynomial.eval₂ (algebraMap R S) x p = 0 :=
  Iff.rfl

/-- An element `x : S` belongs to `integralClosure R S` if and only if `IsIntegral R x`. -/
theorem mem_integralClosure_iff_isIntegral {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : S) : x ∈ integralClosure R S ↔ IsIntegral R x :=
  Iff.rfl

/-- The integral closure of `ℤ` in `ℚ` is the base subalgebra `⊥`. -/
theorem integralClosure_int_rat_eq_bot : integralClosure ℤ ℚ = ⊥ :=
  IsIntegrallyClosed.integralClosure_eq_bot ℤ ℚ

/-- The ring of integers of `ℚ` is `ℤ`-algebra isomorphic to `ℤ`. -/
noncomputable def ringOfIntegers_rat_equiv_int : 𝓞 ℚ ≃ₐ[ℤ] ℤ :=
  (Subalgebra.equivOfEq (integralClosure ℤ ℚ) ⊥ integralClosure_int_rat_eq_bot).trans
    (Algebra.botEquivOfInjective (Int.cast_injective (α := ℚ)))

/-- The ring of integers of `ℚ(i)` is `ℤ`-algebra isomorphic to `QuadraticAlgebra ℤ (-1) 0`. -/
noncomputable def ringOfIntegers_quadraticNegOne_equiv :
    𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0) ≃ₐ[ℤ] QuadraticAlgebra ℤ (-1) 0 :=
  QuadraticAlgebra.ringOfIntegersEquiv (d := -1) squarefree_neg_one (by decide)

/-- The ring of integers of `ℚ(i)` is ring-isomorphic to `GaussianInt`. -/
noncomputable def ringOfIntegers_quadraticNegOne_equiv_gaussianInt :
    𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0) ≃+* GaussianInt :=
  ringOfIntegers_quadraticNegOne_equiv.toRingEquiv.trans
    (quadraticAlgebraZeroEquivZsqrtd (-1))

/-- The golden ratio `(1 + √5) / 2` modeled in `QuadraticAlgebra ℚ 5 0`. -/
@[expose] def goldenRatioModel : QuadraticAlgebra ℚ 5 0 := ⟨1 / 2, 1 / 2⟩

/-- Definitional formula for `goldenRatioModel`. -/
lemma goldenRatioModel_def :
    goldenRatioModel = (⟨1 / 2, 1 / 2⟩ : QuadraticAlgebra ℚ 5 0) := rfl

/-- `goldenRatioModel` satisfies `x ^ 2 - x - 1 = 0`. -/
theorem goldenRatioModel_sq_sub_sub_one :
    goldenRatioModel ^ 2 - goldenRatioModel - 1 = 0 := by
  ext <;> simp [goldenRatioModel_def, sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;>
    norm_num

/-- `goldenRatioModel` is integral over `ℤ`. -/
theorem isIntegral_goldenRatioModel : IsIntegral ℤ goldenRatioModel := by
  refine ⟨X ^ 2 - X - 1, ?_, ?_⟩
  · have hdeg : (X + 1 : ℤ[X]).degree < 2 := by compute_degree!
    simpa [sub_sub] using monic_X_pow_sub hdeg
  · simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_one]
    exact goldenRatioModel_sq_sub_sub_one

/-- `goldenRatioModel` does not lie in the image of `QuadraticAlgebra ℤ 5 0` inside `ℚ(√5)`. -/
theorem goldenRatioModel_notMem_baseChange_range :
    goldenRatioModel ∉ (QuadraticAlgebra.baseChange ℚ (5 : ℤ) 0).range := by
  rintro ⟨z, hz⟩
  have hre : ((z.re : ℤ) : ℚ) = 1 / 2 := congrArg QuadraticAlgebra.re hz
  have h2 : (2 : ℤ) * z.re = 1 := by
    exact_mod_cast (show (2 : ℚ) * (z.re : ℚ) = 1 by linarith)
  omega

/-- `ℤ[√5]` is not integrally closed. -/
theorem not_isIntegrallyClosed_zsqrtd_five : ¬ IsIntegrallyClosed (ℤ√5) := by
  intro hIC
  have : IsDomain (ℤ√5) := PaperLib.Zsqrtd.isDomain_of_not_isSquare Fact.out
  let K := FractionRing (ℤ√5)
  let f := algebraMap (ℤ√5) K
  have hf_inj : Function.Injective f := IsFractionRing.injective (ℤ√5) K
  have h2_ne : (2 : ℤ√5) ≠ 0 := by decide
  let α : K := IsLocalization.mk' K (⟨1, 1⟩ : ℤ√5) ⟨2, mem_nonZeroDivisors_of_ne_zero h2_ne⟩
  have hα_mul : (2 : K) * α = f ⟨1, 1⟩ := by
    have h := IsLocalization.mk'_spec' K (⟨1, 1⟩ : ℤ√5) ⟨2, mem_nonZeroDivisors_of_ne_zero h2_ne⟩
    change f 2 * α = f ⟨1, 1⟩ at h
    rwa [map_ofNat] at h
  have hrel : (⟨1, 1⟩ : ℤ√5) ^ 2 - (2 : ℤ√5) * ⟨1, 1⟩ - (4 : ℤ√5) = 0 := by decide
  have h4_ne : (4 : K) ≠ 0 := by
    have h4Z : (4 : ℤ√5) ≠ 0 := by decide
    have h4K : f 4 ≠ 0 := map_zero f ▸ hf_inj.ne h4Z
    rwa [map_ofNat] at h4K
  have hrelK : (4 : K) * (α ^ 2 - α - 1) = 0 := by
    have hmap := congrArg f hrel
    simp only [map_sub, map_pow, map_mul, map_ofNat, map_zero, ← hα_mul] at hmap
    linear_combination hmap
  have hα_root : α ^ 2 - α - 1 = 0 := (mul_eq_zero.mp hrelK).resolve_left h4_ne
  have hP_monic : (X ^ 2 - X - 1 : (ℤ√5)[X]).Monic := by
    have hdeg : (X + 1 : (ℤ√5)[X]).degree < 2 := by compute_degree!
    simpa [sub_sub] using monic_X_pow_sub hdeg
  have hα_int : IsIntegral (ℤ√5) α := ⟨X ^ 2 - X - 1, hP_monic, by
    simpa [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_one] using hα_root⟩
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hα_int
  have hz_eq : (2 : ℤ√5) * z = ⟨1, 1⟩ := hf_inj (by
    rw [map_mul, map_ofNat, hz, hα_mul])
  have hre : 2 * z.re = 1 := by simpa using congrArg Zsqrtd.re hz_eq
  omega

/-- The ring of integers of `ℚ(√5)` is `ℤ`-algebra isomorphic to `ℤ[(1 + √5) / 2]`. -/
noncomputable def ringOfIntegers_quadraticFive_equiv :
    𝓞 (QuadraticAlgebra ℚ (5 : ℚ) 0) ≃ₐ[ℤ] QuadraticAlgebra ℤ 1 1 :=
  QuadraticAlgebra.ringOfIntegersEquivHalf (d := 5) squarefree_five (by decide)

/-- For squarefree `d` with `d % 4 = 2 ∨ d % 4 = 3`, the integral closure of `ℤ` in
`QuadraticAlgebra ℚ (d : ℚ) 0` equals the image of `QuadraticAlgebra ℤ d 0`. -/
theorem integralClosure_int_quadratic_eq_of_mod_four_eq_two_or_three {d : ℤ} (hsf : Squarefree d)
    (hd4 : d % 4 = 2 ∨ d % 4 = 3) :
    integralClosure ℤ (QuadraticAlgebra ℚ (d : ℚ) 0) =
      (QuadraticAlgebra.baseChange ℚ d 0).range := by
  have hnsq : Fact (¬ IsSquare d) := fact_not_isSquare_of_squarefree_of_ne_one hsf (by omega)
  have hne1 : d % 4 ≠ 1 := by omega
  ext x
  rw [mem_integralClosure_iff_isIntegral,
    QuadraticAlgebra.isIntegral_iff_of_mod_four_ne_one hsf hne1]
  rw [AlgHom.mem_range]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨⟨m, n⟩, by ext <;> [exact hm.symm; exact hn.symm]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨⟨z.re, rfl⟩, ⟨z.im, rfl⟩⟩

/-- Inside `QuadraticAlgebra ℚ (-1 : ℚ) 0`, the integral closure of `ℤ` is the image of
`QuadraticAlgebra ℤ (-1) 0` (`ℤ[i]`). -/
theorem integralClosure_int_quadraticNegOne_eq :
    integralClosure ℤ (QuadraticAlgebra ℚ (-1 : ℚ) 0) =
      (QuadraticAlgebra.baseChange ℚ (-1 : ℤ) 0).range :=
  integralClosure_int_quadratic_eq_of_mod_four_eq_two_or_three squarefree_neg_one (by decide)

/-- Inside `QuadraticAlgebra ℚ (5 : ℚ) 0`, the integral closure of `ℤ` is strictly larger than
the image of `QuadraticAlgebra ℤ 5 0`. -/
theorem integralClosure_int_quadraticFive_ne :
    integralClosure ℤ (QuadraticAlgebra ℚ (5 : ℚ) 0) ≠
      (QuadraticAlgebra.baseChange ℚ (5 : ℤ) 0).range := fun h ↦
  goldenRatioModel_notMem_baseChange_range (h ▸ isIntegral_goldenRatioModel)

private lemma isIntegral_half_one_one_of_mod_four_eq_one {d : ℤ} (hd4 : d % 4 = 1) :
    IsIntegral ℤ (⟨1 / 2, 1 / 2⟩ : QuadraticAlgebra ℚ (d : ℚ) 0) := by
  refine ⟨X ^ 2 - X - C ((d - 1) / 4), ?_, ?_⟩
  · have hdeg : (X + C ((d - 1) / 4) : ℤ[X]).degree < 2 := by compute_degree!
    simpa [sub_sub] using monic_X_pow_sub hdeg
  · simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
    have h4 : (((d - 1) / 4 : ℤ) : ℚ) = ((d : ℚ) - 1) / 4 := by
      have hdvd : (4 : ℤ) ∣ d - 1 := by omega
      have hmul : (4 : ℚ) * (((d - 1) / 4 : ℤ) : ℚ) = (d : ℚ) - 1 := by
        exact_mod_cast Int.mul_ediv_cancel' hdvd
      linarith
    ext
    · simp only [sq, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul]
      change 1 / 2 * (1 / 2) + (d : ℚ) * (1 / 2) * (1 / 2) - 1 / 2 -
        (((d - 1) / 4 : ℤ) : ℚ) = 0
      rw [h4]
      ring
    · simp only [sq, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul]
      change 1 / 2 * (1 / 2) + 1 / 2 * (1 / 2) + 0 * (1 / 2) * (1 / 2) - 1 / 2 - (0 : ℚ) = 0
      ring

private lemma isIntegral_iff_half_coords_of_one {x : QuadraticAlgebra ℚ (1 : ℚ) 0} :
    IsIntegral ℤ x ↔ (∃ m : ℤ, x.re - x.im = m) ∧ ∃ n : ℤ, 2 * x.im = n := by
  constructor
  · intro hx
    let φ₁ : QuadraticAlgebra ℚ (1 : ℚ) 0 →ₐ[ℚ] ℚ :=
      QuadraticAlgebra.lift ⟨1, by norm_num⟩
    let φ₂ : QuadraticAlgebra ℚ (1 : ℚ) 0 →ₐ[ℚ] ℚ :=
      QuadraticAlgebra.lift ⟨-1, by norm_num⟩
    have h1 : IsIntegral ℤ (φ₁ x) := hx.map (φ₁.restrictScalars ℤ)
    have h2 : IsIntegral ℤ (φ₂ x) := hx.map (φ₂.restrictScalars ℤ)
    rw [← mem_integralClosure_iff_isIntegral, integralClosure_int_rat_eq_bot,
      Algebra.mem_bot] at h1 h2
    obtain ⟨k, hk⟩ := h1
    obtain ⟨m, hm⟩ := h2
    simp only [eq_intCast] at hk hm
    have hk' : x.re + x.im = k := by
      have : φ₁ x = x.re + x.im := by
        simp [φ₁]
      linarith
    have hm' : x.re - x.im = m := by
      have : φ₂ x = x.re - x.im := by
        have h := QuadraticAlgebra.lift_apply_apply (⟨-1, by norm_num⟩ :
          { u : ℚ // u * u = (1 : ℚ) • 1 + (0 : ℚ) • u }) x
        dsimp only [φ₂]
        rw [h]
        ring
      linarith
    exact ⟨⟨m, hm'⟩, ⟨k - m, by push_cast; linarith⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    have hω : IsIntegral ℤ (⟨1 / 2, 1 / 2⟩ : QuadraticAlgebra ℚ (1 : ℚ) 0) :=
      isIntegral_half_one_one_of_mod_four_eq_one (by decide)
    have hsub : (m : QuadraticAlgebra ℚ (1 : ℚ) 0) +
        (n : QuadraticAlgebra ℚ (1 : ℚ) 0) * ⟨1 / 2, 1 / 2⟩ ∈
        integralClosure ℤ (QuadraticAlgebra ℚ (1 : ℚ) 0) :=
      add_mem (intCast_mem _ m) (mul_mem (intCast_mem _ n) hω)
    have heq : x = (m : QuadraticAlgebra ℚ (1 : ℚ) 0) +
        (n : QuadraticAlgebra ℚ (1 : ℚ) 0) * ⟨1 / 2, 1 / 2⟩ := by
      ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_mul,
          QuadraticAlgebra.im_intCast, mul_zero]
        have hm' : (m : ℚ) = x.re - x.im := hm.symm
        have hn' : (n : ℚ) = 2 * x.im := hn.symm
        linarith
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_intCast, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_intCast, zero_add, zero_mul]
        have hn' : (n : ℚ) = 2 * x.im := hn.symm
        linarith
    rwa [← mem_integralClosure_iff_isIntegral, heq]

/-- For squarefree `d` with `d % 4 = 1`, the integral closure of `ℤ` in
`QuadraticAlgebra ℚ (d : ℚ) 0` equals `ℤ[(1 + √d) / 2]`. -/
theorem integralClosure_int_quadratic_eq_of_mod_four_eq_one {d : ℤ} (hsf : Squarefree d)
    (hd4 : d % 4 = 1) :
    integralClosure ℤ (QuadraticAlgebra ℚ (d : ℚ) 0) =
      Algebra.adjoin ℤ {(⟨1 / 2, 1 / 2⟩ : QuadraticAlgebra ℚ (d : ℚ) 0)} := by
  let ω₀ : QuadraticAlgebra ℚ (d : ℚ) 0 := ⟨1 / 2, 1 / 2⟩
  refine le_antisymm ?_ (Algebra.adjoin_le (Set.singleton_subset_iff.mpr
    (isIntegral_half_one_one_of_mod_four_eq_one hd4)))
  intro x hx
  rw [mem_integralClosure_iff_isIntegral] at hx
  have hcoords : (∃ m : ℤ, x.re - x.im = m) ∧ ∃ n : ℤ, 2 * x.im = n := by
    by_cases hd1 : d = 1
    · subst hd1
      exact isIntegral_iff_half_coords_of_one.mp hx
    · have hnsq : Fact (¬ IsSquare d) := fact_not_isSquare_of_squarefree_of_ne_one hsf hd1
      exact (QuadraticAlgebra.isIntegral_iff_of_mod_four_eq_one hsf hd4 x).mp hx
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hcoords
  have heq : x = (m : QuadraticAlgebra ℚ (d : ℚ) 0) +
      (n : QuadraticAlgebra ℚ (d : ℚ) 0) * ω₀ := by
    ext
    · simp only [ω₀, QuadraticAlgebra.re_add, QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_intCast, mul_zero]
      have hm' : (m : ℚ) = x.re - x.im := hm.symm
      have hn' : (n : ℚ) = 2 * x.im := hn.symm
      linarith
    · simp only [ω₀, QuadraticAlgebra.im_add, QuadraticAlgebra.im_intCast, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_intCast, zero_add, zero_mul]
      have hn' : (n : ℚ) = 2 * x.im := hn.symm
      linarith
  rw [heq]
  exact add_mem (intCast_mem _ m)
    (mul_mem (intCast_mem _ n) (Algebra.subset_adjoin (Set.mem_singleton ω₀)))

/-- Inside `QuadraticAlgebra ℚ (5 : ℚ) 0`, the integral closure of `ℤ` equals
`ℤ[(1 + √5) / 2]`. -/
theorem integralClosure_int_quadraticFive_eq :
    integralClosure ℤ (QuadraticAlgebra ℚ (5 : ℚ) 0) = Algebra.adjoin ℤ {goldenRatioModel} := by
  simpa [goldenRatioModel_def] using
    integralClosure_int_quadratic_eq_of_mod_four_eq_one squarefree_five (by decide)

/-- For squarefree nonsquare `d` with `d % 4 = 2 ∨ d % 4 = 3`, the ring of integers of `ℚ(√d)` is
`ℤ`-algebra isomorphic to `QuadraticAlgebra ℤ d 0`. -/
noncomputable def ringOfIntegers_quadratic_equiv_of_mod_four_eq_two_or_three
    {d : ℤ} [Fact (¬ IsSquare d)] (hsf : Squarefree d) (hd4 : d % 4 = 2 ∨ d % 4 = 3) :
    𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ≃ₐ[ℤ] QuadraticAlgebra ℤ d 0 :=
  QuadraticAlgebra.ringOfIntegersEquiv hsf (by omega)

/-- For squarefree nonsquare `d` with `d % 4 ≠ 1`, the ring of integers of `ℚ(√d)` is
ring-isomorphic to `ℤ√d`. -/
noncomputable def ringOfIntegers_quadratic_equiv_zsqrtd_of_mod_four_ne_one
    {d : ℤ} [Fact (¬ IsSquare d)] (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) :
    𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ≃+* ℤ√d :=
  (QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).toRingEquiv.trans
    (quadraticAlgebraZeroEquivZsqrtd d)

/-- For squarefree nonsquare `d` with `d % 4 = 1`, the ring of integers of `ℚ(√d)` is
`ℤ`-algebra isomorphic to `QuadraticAlgebra ℤ ((d - 1) / 4) 1` (`ℤ[(1 + √d) / 2]`). -/
noncomputable def ringOfIntegers_quadratic_equiv_of_mod_four_eq_one
    {d : ℤ} [Fact (¬ IsSquare d)] (hsf : Squarefree d) (hd4 : d % 4 = 1) :
    𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ≃ₐ[ℤ] QuadraticAlgebra ℤ ((d - 1) / 4) 1 :=
  QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4

/-- At `d = -3`, `Squarefree (-3 : ℤ)` and `(-3 : ℤ) % 4 = 1` hold, yet the ring of integers of
`ℚ(√-3)` is not ring-isomorphic to `ℤ[(1 + √5) / 2]`. -/
theorem not_nonempty_ringOfIntegers_neg_three_ringEquiv_golden :
    Squarefree (-3 : ℤ) ∧ (-3 : ℤ) % 4 = 1 ∧
      ¬ Nonempty (𝓞 (QuadraticAlgebra ℚ (-3 : ℚ) 0) ≃+* QuadraticAlgebra ℤ 1 1) := by
  refine ⟨squarefree_neg_three, by decide, ?_⟩
  rintro ⟨e⟩
  let e0 : 𝓞 (QuadraticAlgebra ℚ (-3 : ℚ) 0) ≃ₐ[ℤ] QuadraticAlgebra ℤ (-1) 1 :=
    ringOfIntegers_quadratic_equiv_of_mod_four_eq_one (d := -3) squarefree_neg_three (by decide)
  let φ : QuadraticAlgebra ℤ 1 1 ≃+* QuadraticAlgebra ℤ (-1) 1 := e.symm.trans e0.toRingEquiv
  let z : QuadraticAlgebra ℤ (-1) 1 := φ ⟨0, 1⟩
  have hω : (⟨0, 1⟩ : QuadraticAlgebra ℤ 1 1) ^ 2 - ⟨0, 1⟩ - 1 = 0 := by decide
  have hz : z ^ 2 - z - 1 = 0 := by
    have hmap := congrArg φ hω
    simpa [z] using hmap
  have hre : z.re ^ 2 - z.im ^ 2 - z.re - 1 = 0 := by
    have h1 := congrArg QuadraticAlgebra.re hz
    simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one, QuadraticAlgebra.re_zero, sq,
      QuadraticAlgebra.re_mul] at h1
    linarith
  have him : z.im * (2 * z.re + z.im - 1) = 0 := by
    have h2 := congrArg QuadraticAlgebra.im hz
    simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_one, QuadraticAlgebra.im_zero, sq,
      QuadraticAlgebra.im_mul] at h2
    linarith
  rcases mul_eq_zero.mp him with him0 | him_lin
  · rw [him0] at hre
    have hsq : (2 * z.re - 1) ^ 2 = 5 := by linarith
    have hlo : -2 ≤ z.re := by nlinarith
    have hhi : z.re ≤ 2 := by nlinarith
    interval_cases z.re <;> omega
  · have h3 : 3 * (z.re ^ 2 - z.re) = -2 := by
      linear_combination -hre + (2 * z.re - z.im - 1) * him_lin
    omega

/-- The integral closure of `ℤ` in `QuadraticAlgebra ℚ (-3 : ℚ) 0` is not ring-isomorphic to
`ℤ[(1 + √5) / 2]`. -/
theorem not_nonempty_integralClosure_neg_three_ringEquiv_golden :
    ¬ Nonempty (integralClosure ℤ (QuadraticAlgebra ℚ (-3 : ℚ) 0) ≃+*
      Algebra.adjoin ℤ {goldenRatioModel}) := by
  rintro ⟨e⟩
  let e5 : Algebra.adjoin ℤ {goldenRatioModel} ≃+* QuadraticAlgebra ℤ 1 1 :=
    (Subalgebra.equivOfEq _ _ integralClosure_int_quadraticFive_eq.symm).toRingEquiv.trans
      ringOfIntegers_quadraticFive_equiv.toRingEquiv
  exact not_nonempty_ringOfIntegers_neg_three_ringEquiv_golden.2.2 ⟨e.trans e5⟩

/-! ### Section 5, Definition of `𝕆(√d)` -/

/-- The maximal quadratic order `𝕆(√d)`, equal to `ℤ[√d]` when `d % 4 ≠ 1` and `ℤ[(1 + √d) / 2]`
when `d % 4 = 1`. -/
abbrev quadraticOrderO (d : ℤ) : Type := PaperLib.QuadraticAlgebra.ImaginaryOrder 1 d

/-- For squarefree `d : ℤ`, `d % 4 ≠ 1` is equivalent to `d % 4 = 2 ∨ d % 4 = 3`. -/
theorem mod_four_ne_one_iff_of_squarefree {d : ℤ} (hsf : Squarefree d) :
    d % 4 ≠ 1 ↔ d % 4 = 2 ∨ d % 4 = 3 := by
  have hd0 : d % 4 ≠ 0 := by
    intro h0
    have hunit : IsUnit (2 : ℤ) := hsf 2 ⟨d / 4, by omega⟩
    exact (by decide : ¬ IsUnit (2 : ℤ)) hunit
  omega

/-- When `d % 4 ≠ 1`, `𝕆(√d)` is ring-isomorphic to `ℤ[√d]`. -/
def quadraticOrderOEquivZsqrtd {d : ℤ} (hd : d % 4 ≠ 1) : quadraticOrderO d ≃+* ℤ√d :=
  PaperLib.QuadraticAlgebra.ImaginaryOrder.equivMaximalZsqrtd hd

/-- Coordinate evaluation of `quadraticOrderOEquivZsqrtd`. -/
@[simp]
theorem quadraticOrderOEquivZsqrtd_apply {d : ℤ} (hd : d % 4 ≠ 1) (a b : ℤ) :
    quadraticOrderOEquivZsqrtd hd ⟨a, b⟩ = ⟨a, b⟩ :=
  PaperLib.QuadraticAlgebra.ImaginaryOrder.equivMaximalZsqrtd_apply hd a b

/-- When `d % 4 ≠ 1`, `𝕆(√d)` is `ℤ`-algebra isomorphic to `QuadraticAlgebra ℤ d 0`. -/
def quadraticOrderOEquivModel {d : ℤ} (hd : d % 4 ≠ 1) :
    quadraticOrderO d ≃ₐ[ℤ] QuadraticAlgebra ℤ d 0 :=
  PaperLib.QuadraticAlgebra.ImaginaryOrder.equivModelOfModFourNeOne hd

/-- When `d % 4 = 1`, `𝕆(√d)` is `ℤ`-algebra isomorphic to `QuadraticAlgebra ℤ ((d - 1) / 4) 1`. -/
def quadraticOrderOEquivHalf {d : ℤ} (hd : d % 4 = 1) :
    quadraticOrderO d ≃ₐ[ℤ] QuadraticAlgebra ℤ ((d - 1) / 4) 1 :=
  PaperLib.QuadraticAlgebra.ImaginaryOrder.equivModelOfModFourEqOne hd

/-- Coordinate evaluation of `quadraticOrderOEquivHalf`. -/
@[simp]
theorem quadraticOrderOEquivHalf_apply {d : ℤ} (hd : d % 4 = 1) (a b : ℤ) :
    quadraticOrderOEquivHalf hd ⟨a, b⟩ = ⟨a, b⟩ :=
  PaperLib.QuadraticAlgebra.ImaginaryOrder.equivModelOfModFourEqOne_apply hd a b

/-- For squarefree nonsquare `d`, `𝕆(√d)` is `ℤ`-algebra isomorphic to the ring of integers of
`ℚ(√d)`. -/
noncomputable def quadraticOrderOEquivRingOfIntegers {d : ℤ} [Fact (¬ IsSquare d)]
    (hsf : Squarefree d) :
    quadraticOrderO d ≃ₐ[ℤ] 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) :=
  if hd4 : d % 4 = 1 then
    (quadraticOrderOEquivHalf hd4).trans (QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).symm
  else
    (quadraticOrderOEquivModel hd4).trans (QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm

end Papers.arxiv_2510_15255

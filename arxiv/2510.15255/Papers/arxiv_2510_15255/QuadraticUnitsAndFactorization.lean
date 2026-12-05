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

public import Papers.arxiv_2510_15255.QuadraticDomains

import PaperLib.NumberTheory.Zsqrtd.SignedPell
import Mathlib.Algebra.Order.Star.Int
import TauCeti.NumberTheory.NumberField.Quadratic.Units

/-!
# Unit Groups and Non-Unique Factorization in Maximal Quadratic Orders

This module formalizes Section 5, Item 2c (unit groups of maximal quadratic orders `𝕆(√d)` for
real and imaginary squarefree `d`, including the `d = 1` counterexample) and Items 2d and 2e
(irreducible elements that are not prime, and failure of unique factorization in `𝕆(√(-5))`,
`𝕆(√10)`, and `𝕆(√(-15))`) of *Estimating the Number of Primes In Unusual Domains*
(`arXiv:2510.15255v1`), proved in Lean with standard axioms.

## Main declarations

- **Unit groups of `𝕆(√d)` (Section 5, Item 2c)**:
  `infinite_units_quadraticOrderO_of_squarefree_of_two_le`, `quadraticOrderO_one_equiv_prod`,
  `card_units_quadraticOrderO_one`, `finite_units_quadraticOrderO_one`,
  `exists_squarefree_ge_one_not_infinite_units`, `adjoin_one_add_sqrt_one_div_two_eq_bot`,
  `card_units_adjoin_half_one`, `card_units_quadraticOrderO_of_neg_of_squarefree`,
  `card_units_quadraticOrderO_neg_one`, `units_quadraticOrderO_neg_one_mem`,
  `isUnit_iff_mem_quadraticOrderO_neg_one`, `card_units_quadraticOrderO_neg_two`,
  `card_units_quadraticOrderO_neg_three`, `units_quadraticOrderO_neg_three_mem`,
  `isUnit_iff_mem_quadraticOrderO_neg_three`,
  `pow_six_eq_one_of_mem_units_quadraticOrderO_neg_three`,
  `card_units_quadraticOrderO_of_squarefree_of_five_le`, and
  `units_quadraticOrderO_eq_one_or_neg_one_of_squarefree_of_five_le`.
- **Irreducibles, primes, and non-UFDs (Section 5, Items 2d and 2e)**:
  `irreducible_two_quadraticOrderO_neg_five`, `not_prime_two_quadraticOrderO_neg_five`,
  `irreducible_two_quadraticOrderO_ten`, `not_prime_two_quadraticOrderO_ten`,
  `irreducible_two_quadraticOrderO_neg_fifteen`, `not_prime_two_quadraticOrderO_neg_fifteen`,
  `exists_quadraticOrderO_irreducible_not_prime`,
  `not_uniqueFactorizationMonoid_quadraticOrderO_of_lt_neg_two`,
  `not_uniqueFactorizationMonoid_quadraticOrderO_neg_five`,
  `not_uniqueFactorizationMonoid_quadraticOrderO_ten`,
  `not_uniqueFactorizationMonoid_quadraticOrderO_neg_fifteen`, and
  `exists_quadraticOrderO_not_uniqueFactorizationMonoid`.

## Source correspondence

- **Item 2c (Unit groups of `𝕆(√d)`)**: `infinite_units_quadraticOrderO_of_squarefree_of_two_le`,
  `card_units_quadraticOrderO_one`, `exists_squarefree_ge_one_not_infinite_units`,
  `card_units_quadraticOrderO_neg_one`, `card_units_quadraticOrderO_neg_two`,
  `card_units_quadraticOrderO_neg_three`, `units_quadraticOrderO_neg_three_mem`,
  `isUnit_iff_mem_quadraticOrderO_neg_three`,
  `pow_six_eq_one_of_mem_units_quadraticOrderO_neg_three`,
  `card_units_quadraticOrderO_of_squarefree_of_five_le`, and
  `units_quadraticOrderO_eq_one_or_neg_one_of_squarefree_of_five_le`.
- **Items 2d and 2e (Irreducibles, primes, and non-UFDs)**:
  `irreducible_two_quadraticOrderO_neg_five`, `not_prime_two_quadraticOrderO_neg_five`,
  `irreducible_two_quadraticOrderO_ten`, `not_prime_two_quadraticOrderO_ten`,
  `irreducible_two_quadraticOrderO_neg_fifteen`, `not_prime_two_quadraticOrderO_neg_fifteen`,
  `exists_quadraticOrderO_irreducible_not_prime`,
  `not_uniqueFactorizationMonoid_quadraticOrderO_of_lt_neg_two`,
  `not_uniqueFactorizationMonoid_quadraticOrderO_neg_five`,
  `not_uniqueFactorizationMonoid_quadraticOrderO_ten`,
  `not_uniqueFactorizationMonoid_quadraticOrderO_neg_fifteen`, and
  `exists_quadraticOrderO_not_uniqueFactorizationMonoid`.

## Formalization notes

1. **Lower bound for infinitely many units in `𝕆(√d)`**: The source writes `d ≥ 1` instead of
   `d ≥ 2` for infinitude of units in `𝕆(√d)`; at `d = 1`, `Squarefree (1 : ℤ)` holds yet
   `finite_units_quadraticOrderO_one` and `exists_squarefree_ge_one_not_infinite_units` show
   `𝕆(√1)` has `4` units (and the subring `ℤ[(1 + √1)/2] = ℤ` in `ℚ` has `2` units).
-/

public section

namespace Papers.arxiv_2510_15255

open NumberField

private lemma not_isSquare_of_squarefree_of_ne_one {d : ℤ} (hsf : Squarefree d) (hd1 : d ≠ 1) :
    ¬ IsSquare d := by
  rintro ⟨m, rfl⟩
  rcases Int.isUnit_iff.mp (hsf m ⟨1, by ring⟩) with rfl | rfl <;> exact hd1 rfl

private lemma fact_not_isSquare_of_squarefree_of_ne_one {d : ℤ} (hsf : Squarefree d)
    (hd1 : d ≠ 1) : Fact (¬ IsSquare d) :=
  ⟨not_isSquare_of_squarefree_of_ne_one hsf hd1⟩

private lemma squarefree_neg_one : Squarefree (-1 : ℤ) :=
  Int.squarefree_natAbs.mp (by simp)

private lemma squarefree_neg_two : Squarefree (-2 : ℤ) :=
  Int.squarefree_natAbs.mp (by simpa using Nat.prime_two.squarefree)

private lemma squarefree_neg_three : Squarefree (-3 : ℤ) :=
  Int.squarefree_natAbs.mp (by simpa using Nat.prime_three.squarefree)

/-! ### Section 5, Item 2c: Unit groups of `𝕆(√d)` -/

/-- For every squarefree integer `d ≥ 2`, `𝕆(√d)` has infinitely many units. -/
theorem infinite_units_quadraticOrderO_of_squarefree_of_two_le {d : ℤ} (hsf : Squarefree d)
    (hd : 2 ≤ d) : Infinite (quadraticOrderO d)ˣ := by
  have hnsq : ¬ IsSquare d := not_isSquare_of_squarefree_of_ne_one hsf (by omega)
  by_cases hd4 : d % 4 = 1
  · let e : quadraticOrderO d ≃ₐ[ℤ] QuadraticAlgebra ℤ ((d - 1) / 4) 1 :=
      quadraticOrderOEquivHalf hd4
    have hunit_map : ∀ k : ℕ,
        IsUnit (⟨Pell.pellX d (k + 1) - Pell.pellY d (k + 1),
          2 * Pell.pellY d (k + 1)⟩ : QuadraticAlgebra ℤ ((d - 1) / 4) 1) := by
      intro k
      rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, QuadraticAlgebra.norm_def]
      set x := Pell.pellX d (k + 1)
      set y := Pell.pellY d (k + 1)
      have h4 : 4 * ((d - 1) / 4) = d - 1 := Int.mul_ediv_cancel' (by omega : (4 : ℤ) ∣ d - 1)
      have hnorm : (x - y) * (x - y) + 1 * (x - y) * (2 * y) -
          (d - 1) / 4 * (2 * y) * (2 * y) = x ^ 2 - d * y ^ 2 := by
        linear_combination -y ^ 2 * h4
      rw [hnorm]
      rcases (Pell.isSignedPellSolution_iff.mp
        (Pell.isSignedPellSolution_pell hd hnsq (k + 1))) with h1 | h1 <;> rw [h1]
      · exact isUnit_one
      · exact isUnit_one.neg
    let f : ℕ → (QuadraticAlgebra ℤ ((d - 1) / 4) 1)ˣ := fun k ↦ (hunit_map k).unit
    have hfinj : Function.Injective f := fun j k hjk ↦ by
      have him := congrArg (fun u : (QuadraticAlgebra ℤ ((d - 1) / 4) 1)ˣ ↦
        (u : QuadraticAlgebra ℤ ((d - 1) / 4) 1).im) hjk
      have hy : Pell.pellY d (j + 1) = Pell.pellY d (k + 1) := by simpa [f] using him
      exact Nat.succ_injective ((Pell.pellY_strictMono hd hnsq).injective hy)
    have hinf : Infinite (QuadraticAlgebra ℤ ((d - 1) / 4) 1)ˣ := Infinite.of_injective f hfinj
    exact Equiv.infinite_iff (Units.mapEquiv e.toRingEquiv.toMulEquiv).toEquiv |>.mpr hinf
  · let e : quadraticOrderO d ≃+* ℤ√d := quadraticOrderOEquivZsqrtd hd4
    have hunit_map : ∀ k : ℕ, IsUnit (⟨Pell.pellX d (k + 1), Pell.pellY d (k + 1)⟩ : ℤ√d) :=
      fun k ↦ Zsqrtd.isUnit_iff_isSignedPellSolution.mpr
        (Pell.isSignedPellSolution_pell hd hnsq (k + 1))
    let f : ℕ → (ℤ√d)ˣ := fun k ↦ (hunit_map k).unit
    have hfinj : Function.Injective f := fun j k hjk ↦ by
      have him := congrArg (fun u : (ℤ√d)ˣ ↦ (u : ℤ√d).im) hjk
      exact Nat.succ_injective ((Pell.pellY_strictMono hd hnsq).injective (by simpa [f] using him))
    have hinf : Infinite (ℤ√d)ˣ := Infinite.of_injective f hfinj
    exact Equiv.infinite_iff (Units.mapEquiv e.toMulEquiv).toEquiv |>.mpr hinf

/-- At `d = 1`, `𝕆(√1)` is ring-isomorphic to `ℤ × ℤ`. -/
def quadraticOrderO_one_equiv_prod : quadraticOrderO 1 ≃+* ℤ × ℤ :=
  (quadraticOrderOEquivHalf (by decide : (1 : ℤ) % 4 = 1)).toRingEquiv.trans
    { toFun := fun z ↦ (z.re, z.re + z.im)
      invFun := fun p ↦ ⟨p.1, p.2 - p.1⟩
      left_inv := fun z ↦ by cases z; simp
      right_inv := fun p ↦ by cases p; simp
      map_mul' := fun z w ↦ by
        have h0 : ((1 - 1 : ℤ) / 4) = 0 := by norm_num
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, h0, zero_mul, add_zero,
          one_mul]
        ext <;> simp; ring
      map_add' := fun z w ↦ by
        simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
        ext <;> simp; ring }

private lemma card_int_units : Nat.card ℤˣ = 2 := by
  let e : ℤˣ ≃ Bool :=
    { toFun := fun u ↦ decide ((u : ℤ) = 1)
      invFun := fun b ↦ if b then 1 else -1
      left_inv := fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
      right_inv := fun b ↦ by cases b <;> decide }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- At `d = 1`, `Squarefree (1 : ℤ)` and `1 ≤ (1 : ℤ)` hold, yet `𝕆(√1)` has exactly `4` units. -/
theorem card_units_quadraticOrderO_one : Nat.card (quadraticOrderO 1)ˣ = 4 := by
  let e : (quadraticOrderO 1)ˣ ≃* ℤˣ × ℤˣ :=
    (Units.mapEquiv quadraticOrderO_one_equiv_prod.toMulEquiv).trans MulEquiv.prodUnits
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, card_int_units]

/-- At `d = 1`, the unit group `(𝕆(√1))ˣ` is finite (counterexample to `d ≥ 1` claiming
infinitely many units). -/
theorem finite_units_quadraticOrderO_one : Finite (quadraticOrderO 1)ˣ :=
  Nat.finite_of_card_ne_zero (by rw [card_units_quadraticOrderO_one]; decide)

/-- There exists a squarefree integer `d ≥ 1` (`d = 1`) such that `(𝕆(√d))ˣ` is not infinite. -/
theorem exists_squarefree_ge_one_not_infinite_units :
    ∃ d : ℤ, Squarefree d ∧ 1 ≤ d ∧ ¬ Infinite (quadraticOrderO d)ˣ :=
  ⟨1, squarefree_one, le_rfl, finite_units_quadraticOrderO_one.not_infinite⟩

/-- In `ℚ`, the subalgebra `ℤ[(1 + √1) / 2]` equals `⊥` (i.e. `ℤ`), whose unit group has
cardinality `2`. -/
theorem adjoin_one_add_sqrt_one_div_two_eq_bot :
    Algebra.adjoin ℤ {((1 + (1 : ℚ)) / 2)} = ⊥ := by
  have h1 : (1 + (1 : ℚ)) / 2 = 1 := by norm_num
  rw [h1, eq_bot_iff, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
  exact one_mem _

/-- The unit group of the subring `ℤ[(1 + √1) / 2] ⊆ ℚ` has cardinality `2` and is finite. -/
theorem card_units_adjoin_half_one :
    Nat.card (Algebra.adjoin ℤ {((1 + (1 : ℚ)) / 2)})ˣ = 2 ∧
      Finite (Algebra.adjoin ℤ {((1 + (1 : ℚ)) / 2)})ˣ := by
  let e : Algebra.adjoin ℤ {((1 + (1 : ℚ)) / 2)} ≃ₐ[ℤ] ℤ :=
    (Subalgebra.equivOfEq _ ⊥ adjoin_one_add_sqrt_one_div_two_eq_bot).trans
      (Algebra.botEquivOfInjective (Int.cast_injective (α := ℚ)))
  have hcard : Nat.card (Algebra.adjoin ℤ {((1 + (1 : ℚ)) / 2)})ˣ = 2 := by
    rw [Nat.card_congr (Units.mapEquiv e.toRingEquiv.toMulEquiv).toEquiv, card_int_units]
  exact ⟨hcard, Nat.finite_of_card_ne_zero (by rw [hcard]; decide)⟩

/-- General unit-cardinality formula for imaginary maximal orders `𝕆(√d)` (`d < 0` squarefree). -/
theorem card_units_quadraticOrderO_of_neg_of_squarefree {d : ℤ} (hsf : Squarefree d)
    (hd0 : d < 0) :
    Nat.card (quadraticOrderO d)ˣ = if d = -1 then 4 else if d = -3 then 6 else 2 := by
  have hnsq : Fact (¬ IsSquare d) := fact_not_isSquare_of_squarefree_of_ne_one hsf (by omega)
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  have htc : IsTotallyComplex K := QuadraticAlgebra.isTotallyComplex_iff.mpr (by exact_mod_cast hd0)
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  let e := quadraticOrderOEquivRingOfIntegers hsf
  rw [Nat.card_congr (Units.mapEquiv e.toRingEquiv.toMulEquiv).toEquiv]
  exact TauCeti.NumberField.Units.card_units_of_isTotallyComplex hK
    QuadraticAlgebra.minpoly_integralSqrt_omega hsf

/-- `𝕆(√(-1))` (`ℤ[i]`) has exactly `4` units. -/
theorem card_units_quadraticOrderO_neg_one : Nat.card (quadraticOrderO (-1))ˣ = 4 := by
  rw [card_units_quadraticOrderO_of_neg_of_squarefree squarefree_neg_one (by decide)]
  decide

/-- Every unit of `𝕆(√(-1))` belongs to `{1, -1, ⟨0, 1⟩, ⟨0, -1⟩}`. -/
theorem units_quadraticOrderO_neg_one_mem (u : (quadraticOrderO (-1))ˣ) :
    (u : quadraticOrderO (-1)) ∈ ({1, -1, ⟨0, 1⟩, ⟨0, -1⟩} : Set (quadraticOrderO (-1))) := by
  let e := quadraticOrderOEquivZsqrtd (d := -1) (by decide)
  have hu : IsUnit (e (u : quadraticOrderO (-1))) := u.isUnit.map e.toRingHom
  have hnorm : (e (u : quadraticOrderO (-1))).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by decide) _).mpr hu
  rw [Zsqrtd.norm_def] at hnorm
  have hre_le : -1 ≤ (e u).re ∧ (e u).re ≤ 1 := by
    have hsq : (e u).re ^ 2 ≤ 1 := by nlinarith [sq_nonneg (e u).im]
    exact ⟨by nlinarith, by nlinarith⟩
  have him_le : -1 ≤ (e u).im ∧ (e u).im ≤ 1 := by
    have hsq : (e u).im ^ 2 ≤ 1 := by nlinarith [sq_nonneg (e u).re]
    exact ⟨by nlinarith, by nlinarith⟩
  have hmem : e (u : quadraticOrderO (-1)) ∈ ({1, -1, ⟨0, 1⟩, ⟨0, -1⟩} : Set (ℤ√(-1))) := by
    have hcases : ((e u).re = 1 ∧ (e u).im = 0) ∨ ((e u).re = -1 ∧ (e u).im = 0) ∨
        ((e u).re = 0 ∧ (e u).im = 1) ∨ ((e u).re = 0 ∧ (e u).im = -1) := by
      have hr : (e u).re = -1 ∨ (e u).re = 0 ∨ (e u).re = 1 := by omega
      have hi : (e u).im = -1 ∨ (e u).im = 0 ∨ (e u).im = 1 := by omega
      rcases hr with hr | hr | hr <;> rcases hi with hi | hi | hi <;> rw [hr, hi] at hnorm <;>
        norm_num at hnorm <;> omega
    rcases hcases with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩
    · left; ext <;> simp [hr, hi]
    · right; left; ext <;> simp [hr, hi]
    · right; right; left; ext <;> simp [hr, hi]
    · right; right; right; ext <;> simp [hr, hi]
  rcases hmem with h | h | h | h
  · left; exact e.injective (by simpa using h)
  · right; left; exact e.injective (by simpa using h)
  · right; right; left
    exact e.injective (h.trans (quadraticOrderOEquivZsqrtd_apply (d := -1) (by decide) 0 1).symm)
  · right; right; right
    exact e.injective (h.trans
      (quadraticOrderOEquivZsqrtd_apply (d := -1) (by decide) 0 (-1)).symm)

/-- An element of `𝕆(√(-1))` is a unit if and only if it belongs to `{1, -1, ⟨0, 1⟩, ⟨0, -1⟩}`. -/
theorem isUnit_iff_mem_quadraticOrderO_neg_one (z : quadraticOrderO (-1)) :
    IsUnit z ↔ z ∈ ({1, -1, ⟨0, 1⟩, ⟨0, -1⟩} : Set (quadraticOrderO (-1))) := by
  refine ⟨fun hz ↦ units_quadraticOrderO_neg_one_mem hz.unit, fun hz ↦ ?_⟩
  let e := quadraticOrderOEquivZsqrtd (d := -1) (by decide)
  rw [← MulEquiv.isUnit_map e.toMulEquiv, ← Zsqrtd.norm_eq_one_iff' (by decide)]
  rcases hz with rfl | rfl | rfl | rfl
  · simp
  · simp
  · change (e ⟨0, 1⟩).norm = 1
    rw [quadraticOrderOEquivZsqrtd_apply]
    decide
  · change (e ⟨0, -1⟩).norm = 1
    rw [quadraticOrderOEquivZsqrtd_apply]
    decide

/-- `𝕆(√(-2))` (`ℤ[√(-2)]`) has exactly `2` units. -/
theorem card_units_quadraticOrderO_neg_two : Nat.card (quadraticOrderO (-2))ˣ = 2 := by
  rw [card_units_quadraticOrderO_of_neg_of_squarefree squarefree_neg_two (by decide)]
  decide

/-- `𝕆(√(-3))` (`ℤ[(1 + √(-3)) / 2]`) has exactly `6` units. -/
theorem card_units_quadraticOrderO_neg_three : Nat.card (quadraticOrderO (-3))ˣ = 6 := by
  rw [card_units_quadraticOrderO_of_neg_of_squarefree squarefree_neg_three (by decide)]
  decide

/-- Every unit of `𝕆(√(-3))` belongs to `{1, -1, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, -1⟩, ⟨-1, 1⟩}`. -/
theorem units_quadraticOrderO_neg_three_mem (u : (quadraticOrderO (-3))ˣ) :
    (u : quadraticOrderO (-3)) ∈
      ({1, -1, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, -1⟩, ⟨-1, 1⟩} : Set (quadraticOrderO (-3))) := by
  have hnorm : (u : quadraticOrderO (-3)).norm = 1 :=
    (PaperLib.QuadraticAlgebra.ImaginaryOrder.isUnit_iff_norm_eq_one one_ne_zero (by decide) _).mp
      u.isUnit
  have h4 : 4 * (u : quadraticOrderO (-3)).norm =
      (2 * (u : quadraticOrderO (-3)).re + (u : quadraticOrderO (-3)).im) ^ 2 -
        (-3 : ℤ) * (u : quadraticOrderO (-3)).im ^ 2 :=
    PaperLib.QuadraticAlgebra.ImaginaryOrder.four_mul_norm_maximal_of_mod_four_eq_one
      (by decide) _
  have hy_le : -1 ≤ (u : quadraticOrderO (-3)).im ∧ (u : quadraticOrderO (-3)).im ≤ 1 := by
    have hsq : (u : quadraticOrderO (-3)).im ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (2 * (u : quadraticOrderO (-3)).re + (u : quadraticOrderO (-3)).im)]
    exact ⟨by nlinarith, by nlinarith⟩
  have hx_le : -1 ≤ (u : quadraticOrderO (-3)).re ∧ (u : quadraticOrderO (-3)).re ≤ 1 := by
    have hsq : (2 * (u : quadraticOrderO (-3)).re + (u : quadraticOrderO (-3)).im) ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg (u : quadraticOrderO (-3)).im]
    have h1 : -2 ≤ 2 * (u : quadraticOrderO (-3)).re + (u : quadraticOrderO (-3)).im := by
      nlinarith
    have h2 : 2 * (u : quadraticOrderO (-3)).re + (u : quadraticOrderO (-3)).im ≤ 2 := by
      nlinarith
    omega
  have hr : (u : quadraticOrderO (-3)).re = -1 ∨ (u : quadraticOrderO (-3)).re = 0 ∨
      (u : quadraticOrderO (-3)).re = 1 := by omega
  have hi : (u : quadraticOrderO (-3)).im = -1 ∨ (u : quadraticOrderO (-3)).im = 0 ∨
      (u : quadraticOrderO (-3)).im = 1 := by omega
  have hcases : ((u : quadraticOrderO (-3)).re = 1 ∧ (u : quadraticOrderO (-3)).im = 0) ∨
      ((u : quadraticOrderO (-3)).re = -1 ∧ (u : quadraticOrderO (-3)).im = 0) ∨
      ((u : quadraticOrderO (-3)).re = 0 ∧ (u : quadraticOrderO (-3)).im = 1) ∨
      ((u : quadraticOrderO (-3)).re = 0 ∧ (u : quadraticOrderO (-3)).im = -1) ∨
      ((u : quadraticOrderO (-3)).re = 1 ∧ (u : quadraticOrderO (-3)).im = -1) ∨
      ((u : quadraticOrderO (-3)).re = -1 ∧ (u : quadraticOrderO (-3)).im = 1) := by
    rcases hr with hr | hr | hr <;> rcases hi with hi | hi | hi <;>
      rw [hr, hi, hnorm] at h4 <;> norm_num at h4 <;> omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, h1, h2]
  · right; left; ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, h1, h2]
  · right; right; left; ext <;> simp [h1, h2]
  · right; right; right; left; ext <;> simp [h1, h2]
  · right; right; right; right; left; ext <;> simp [h1, h2]
  · right; right; right; right; right; ext <;> simp [h1, h2]

/-- An element of `𝕆(√(-3))` is a unit if and only if it belongs to
`{1, -1, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, -1⟩, ⟨-1, 1⟩}`. -/
theorem isUnit_iff_mem_quadraticOrderO_neg_three (z : quadraticOrderO (-3)) :
    IsUnit z ↔
      z ∈ ({1, -1, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, -1⟩, ⟨-1, 1⟩} : Set (quadraticOrderO (-3))) := by
  refine ⟨fun hz ↦ units_quadraticOrderO_neg_three_mem hz.unit, fun hz ↦ ?_⟩
  let e := quadraticOrderOEquivHalf (d := -3) (by decide)
  rw [← MulEquiv.isUnit_map e.toRingEquiv.toMulEquiv,
    PaperLib.QuadraticAlgebra.isUnit_iff_norm_eq_one_of_discr_nonpos
      (by rw [QuadraticAlgebra.discr_def]; norm_num)]
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · simp
  · change (e ⟨0, 1⟩).norm = 1
    rw [quadraticOrderOEquivHalf_apply]
    decide
  · change (e ⟨0, -1⟩).norm = 1
    rw [quadraticOrderOEquivHalf_apply]
    decide
  · change (e ⟨1, -1⟩).norm = 1
    rw [quadraticOrderOEquivHalf_apply]
    decide
  · change (e ⟨-1, 1⟩).norm = 1
    rw [quadraticOrderOEquivHalf_apply]
    decide

/-- Every unit of `𝕆(√(-3))` satisfies `u ^ 6 = 1`. -/
theorem pow_six_eq_one_of_mem_units_quadraticOrderO_neg_three (u : (quadraticOrderO (-3))ˣ) :
    u ^ 6 = 1 := by
  apply Units.ext
  push_cast
  let e := quadraticOrderOEquivHalf (d := -3) (by decide)
  apply e.injective
  rw [map_pow, map_one]
  rcases units_quadraticOrderO_neg_three_mem u with h | h | h | h | h | h <;> rw [h]
  · simp
  · norm_num
  · rw [quadraticOrderOEquivHalf_apply]
    decide
  · rw [quadraticOrderOEquivHalf_apply]
    decide
  · rw [quadraticOrderOEquivHalf_apply]
    decide
  · rw [quadraticOrderOEquivHalf_apply]
    decide

/-- For every squarefree natural number `d ≥ 5`, `𝕆(√(-d))` has exactly `2` units. -/
theorem card_units_quadraticOrderO_of_squarefree_of_five_le {d : ℕ} (hd : Squarefree d)
    (hd5 : 5 ≤ d) : Nat.card (quadraticOrderO (-d : ℤ))ˣ = 2 := by
  have hsf : Squarefree (-d : ℤ) := Int.squarefree_natAbs.mp (by simpa using hd)
  rw [card_units_quadraticOrderO_of_neg_of_squarefree hsf (by omega)]
  have h1 : (-d : ℤ) ≠ -1 := by omega
  have h3 : (-d : ℤ) ≠ -3 := by omega
  simp [h1, h3]

/-- For every squarefree natural number `d ≥ 5`, the only units of `𝕆(√(-d))` are `1` and `-1`. -/
theorem units_quadraticOrderO_eq_one_or_neg_one_of_squarefree_of_five_le {d : ℕ}
    (hd : Squarefree d) (hd5 : 5 ≤ d) (u : (quadraticOrderO (-d : ℤ))ˣ) : u = 1 ∨ u = -1 := by
  have hsf : Squarefree (-d : ℤ) := Int.squarefree_natAbs.mp (by simpa using hd)
  have hnsq : Fact (¬ IsSquare (-d : ℤ)) := fact_not_isSquare_of_squarefree_of_ne_one hsf (by omega)
  let K := QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0
  have htc : IsTotallyComplex K :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (by exact_mod_cast (by omega : (-d : ℤ) < 0))
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdiscr_ne : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3 := by
    by_cases hd4 : (-d : ℤ) % 4 = 1
    · rw [QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsf hd4]; omega
    · rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hsf hd4]; omega
  let e := quadraticOrderOEquivRingOfIntegers hsf
  let φ := Units.mapEquiv e.toRingEquiv.toMulEquiv
  have hphi : φ u = 1 ∨ φ u = -1 :=
    TauCeti.NumberField.Units.eq_one_or_neg_one_of_isTotallyComplex hK hdiscr_ne.1 hdiscr_ne.2 (φ u)
  rcases hphi with h1 | h1
  · exact Or.inl (φ.injective (h1.trans (map_one φ).symm))
  · refine Or.inr (Units.ext (e.injective ?_))
    have hval := congrArg Units.val h1
    change e (u : quadraticOrderO (-d : ℤ)) = (-1 : 𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))
      at hval
    rwa [Units.val_neg, Units.val_one, map_neg, map_one]

/-! ### Section 5, Items 2d and 2e: Irreducibles, primes, and failure of unique factorization -/

/-- The element `2` is irreducible in `𝕆(√(-5)) = ℤ[√(-5)]`. -/
theorem irreducible_two_quadraticOrderO_neg_five :
    Irreducible (2 : quadraticOrderO (-5)) := by
  simpa using PaperLib.QuadraticAlgebra.ImaginaryOrder.irreducible_intCast_of_prime_of_lt_neg
    (d := -5) (p := 2) (by decide) (by decide) Int.prime_two (by decide) (by decide)

/-- The element `2` is not prime in `𝕆(√(-5)) = ℤ[√(-5)]`: `2 ∣ (1 + √(-5))(1 - √(-5)) = 6`, yet
`2` divides neither factor. -/
theorem not_prime_two_quadraticOrderO_neg_five : ¬ Prime (2 : quadraticOrderO (-5)) := by
  let e := quadraticOrderOEquivZsqrtd (d := -5) (by decide)
  intro hp
  have hp2 : Prime (2 : ℤ√(-5)) := (map_ofNat e 2) ▸ (MulEquiv.prime_iff e.toMulEquiv).mpr hp
  have hdvd : (2 : ℤ√(-5)) ∣ (⟨1, 1⟩ : ℤ√(-5)) * ⟨1, -1⟩ := ⟨3, by decide⟩
  rcases hp2.dvd_or_dvd hdvd with h1 | h2
  · have h1' := (Zsqrtd.intCast_dvd 2 ⟨1, 1⟩).mp h1
    norm_num at h1'
  · have h2' := (Zsqrtd.intCast_dvd 2 ⟨1, -1⟩).mp h2
    norm_num at h2'

private lemma isUnit_zsqrtd_of_norm_eq_one_or_neg_one {d : ℤ} {z : ℤ√d}
    (hz : z.norm = 1 ∨ z.norm = -1) : IsUnit z := by
  rcases hz with h1 | h1
  · exact IsUnit.of_mul_eq_one (star z)
      (by rw [← Zsqrtd.norm_eq_mul_conj, h1, Int.cast_one])
  · exact IsUnit.of_mul_eq_one (-star z)
      (by rw [mul_neg, ← Zsqrtd.norm_eq_mul_conj, h1, Int.cast_neg, Int.cast_one, neg_neg])

private lemma zsqrtd_ten_norm_ne_two_and_ne_neg_two (z : ℤ√10) :
    z.norm ≠ 2 ∧ z.norm ≠ -2 := by
  rw [Zsqrtd.norm_def]
  set q := z.re / 5
  set r := z.re % 5
  have hdiv : 5 * q + r = z.re := Int.mul_ediv_add_emod z.re 5
  have hr0 : 0 ≤ r := Int.emod_nonneg z.re (by decide)
  have hr5 : r < 5 := Int.emod_lt_of_pos z.re (by decide)
  have hid : z.re * z.re - 10 * z.im * z.im =
      r * r + 5 * (5 * q * q + 2 * q * r - 2 * z.im * z.im) := by
    linear_combination -(z.re + 5 * q + r) * hdiv
  rw [hid]
  interval_cases r <;> omega

/-- The element `2` is irreducible in `𝕆(√10) = ℤ[√10]`. -/
theorem irreducible_two_quadraticOrderO_ten :
    Irreducible (2 : quadraticOrderO 10) := by
  let e := quadraticOrderOEquivZsqrtd (d := 10) (by decide)
  rw [← MulEquiv.irreducible_iff e.toMulEquiv, show e.toMulEquiv 2 = (2 : ℤ√10) from map_ofNat e 2]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · rcases hu with ⟨u, hu⟩
    have hmul : (u : ℤ√10).norm * (↑u⁻¹ : ℤ√10).norm = 1 := by
      rw [← Zsqrtd.norm_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Zsqrtd.norm_one]
    rw [hu] at hmul
    have h2 : (2 : ℤ√10).norm = 4 := by decide
    rw [h2] at hmul
    omega
  · by_contra! hnot
    rcases hnot with ⟨ha, hb⟩
    have hmul : a.norm * b.norm = 4 := by
      have := congrArg Zsqrtd.norm hab
      rw [Zsqrtd.norm_mul] at this
      exact this.symm
    have ha1 : a.norm ≠ 1 ∧ a.norm ≠ -1 :=
      ⟨fun h ↦ ha (isUnit_zsqrtd_of_norm_eq_one_or_neg_one (Or.inl h)),
       fun h ↦ ha (isUnit_zsqrtd_of_norm_eq_one_or_neg_one (Or.inr h))⟩
    have hb1 : b.norm ≠ 1 ∧ b.norm ≠ -1 :=
      ⟨fun h ↦ hb (isUnit_zsqrtd_of_norm_eq_one_or_neg_one (Or.inl h)),
       fun h ↦ hb (isUnit_zsqrtd_of_norm_eq_one_or_neg_one (Or.inr h))⟩
    have hlo : -4 ≤ a.norm := by
      have hdvd : a.norm ∣ (-4 : ℤ) := ⟨-b.norm, by ring_nf; linarith⟩
      have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 4) (Int.neg_dvd.mpr (dvd_neg.mp hdvd))
      linarith
    have hhi : a.norm ≤ 4 := Int.le_of_dvd (by decide : (0 : ℤ) < 4) ⟨b.norm, hmul.symm⟩
    have ha2 : a.norm = 2 ∨ a.norm = -2 := by
      interval_cases hna : a.norm <;> omega
    rcases zsqrtd_ten_norm_ne_two_and_ne_neg_two a with ⟨hne2, hnem2⟩
    rcases ha2 with h | h
    · exact hne2 h
    · exact hnem2 h

/-- The element `2` is not prime in `𝕆(√10) = ℤ[√10]`: `2 ∣ (4 + √10)(4 - √10) = 6`, yet `2`
divides neither factor. -/
theorem not_prime_two_quadraticOrderO_ten : ¬ Prime (2 : quadraticOrderO 10) := by
  let e := quadraticOrderOEquivZsqrtd (d := 10) (by decide)
  intro hp
  have hp2 : Prime (2 : ℤ√10) := (map_ofNat e 2) ▸ (MulEquiv.prime_iff e.toMulEquiv).mpr hp
  have hdvd : (2 : ℤ√10) ∣ (⟨4, 1⟩ : ℤ√10) * ⟨4, -1⟩ := ⟨3, by decide⟩
  rcases hp2.dvd_or_dvd hdvd with h1 | h2
  · have h1' := (Zsqrtd.intCast_dvd 2 ⟨4, 1⟩).mp h1
    norm_num at h1'
  · have h2' := (Zsqrtd.intCast_dvd 2 ⟨4, -1⟩).mp h2
    norm_num at h2'

/-- The element `2` is irreducible in `𝕆(√(-15)) = ℤ[(1 + √(-15)) / 2]`. -/
theorem irreducible_two_quadraticOrderO_neg_fifteen :
    Irreducible (2 : quadraticOrderO (-15)) := by
  simpa using PaperLib.QuadraticAlgebra.ImaginaryOrder.irreducible_intCast_of_prime_of_lt
    (d := -15) (p := 2) (by decide) (by decide) Int.prime_two (by decide) (by decide)

/-- The element `2` is not prime in `𝕆(√(-15)) = ℤ[(1 + √(-15)) / 2]`:
`2 ∣ ω * (1 - ω) = 4`, yet `2` divides neither factor. -/
theorem not_prime_two_quadraticOrderO_neg_fifteen : ¬ Prime (2 : quadraticOrderO (-15)) := by
  let e := quadraticOrderOEquivHalf (d := -15) (by decide)
  intro hp
  have hp2 : Prime (2 : QuadraticAlgebra ℤ (-4) 1) :=
    (map_ofNat e 2) ▸ (MulEquiv.prime_iff e.toRingEquiv.toMulEquiv).mpr hp
  have hdvd : (2 : QuadraticAlgebra ℤ (-4) 1) ∣
      (⟨0, 1⟩ : QuadraticAlgebra ℤ (-4) 1) * ⟨1, -1⟩ :=
    ⟨2, by decide⟩
  rcases hp2.dvd_or_dvd hdvd with ⟨w, hw⟩ | ⟨w, hw⟩
  · have him := congrArg QuadraticAlgebra.im hw
    simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_ofNat, QuadraticAlgebra.re_ofNat,
      zero_mul, add_zero] at him
    omega
  · have him := congrArg QuadraticAlgebra.im hw
    simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_ofNat, QuadraticAlgebra.re_ofNat,
      zero_mul, add_zero] at him
    omega

/-- There exists a squarefree integer `d` for which `𝕆(√d)` contains an irreducible element that is
not prime. -/
theorem exists_quadraticOrderO_irreducible_not_prime :
    ∃ (d : ℤ) (x : quadraticOrderO d), Squarefree d ∧ Irreducible x ∧ ¬ Prime x :=
  ⟨-5, 2, Int.squarefree_natAbs.mp (by simpa using Nat.prime_five.squarefree),
    irreducible_two_quadraticOrderO_neg_five, not_prime_two_quadraticOrderO_neg_five⟩

/-- For every `d < -2` with `d % 4 ≠ 1`, `𝕆(√d) ≃+* ℤ[√d]` is not a unique factorization
domain. -/
theorem not_uniqueFactorizationMonoid_quadraticOrderO_of_lt_neg_two {d : ℤ} (hd2 : d < -2)
    (hd4 : d % 4 ≠ 1) : ¬ UniqueFactorizationMonoid (quadraticOrderO d) := by
  intro hufm
  have hd0 : d < 0 := by omega
  have : IsDomain (ℤ√d) := PaperLib.Zsqrtd.isDomain_of_lt_zero hd0
  have : IsDomain (quadraticOrderO d) :=
    PaperLib.QuadraticAlgebra.ImaginaryOrder.isDomain one_ne_zero hd0
  exact PaperLib.Zsqrtd.not_uniqueFactorizationMonoid_of_lt_neg_two hd2
    ((quadraticOrderOEquivZsqrtd hd4).toMulEquiv.uniqueFactorizationMonoid hufm)

/-- `𝕆(√(-5))` is not a unique factorization domain. -/
theorem not_uniqueFactorizationMonoid_quadraticOrderO_neg_five :
    ¬ UniqueFactorizationMonoid (quadraticOrderO (-5)) :=
  not_uniqueFactorizationMonoid_quadraticOrderO_of_lt_neg_two (by decide) (by decide)

/-- `𝕆(√10)` is not a unique factorization domain. -/
theorem not_uniqueFactorizationMonoid_quadraticOrderO_ten :
    ¬ UniqueFactorizationMonoid (quadraticOrderO 10) := by
  intro hufm
  have hnsq : ¬ IsSquare (10 : ℤ) := by
    rintro ⟨m, hm⟩
    have hlo : -4 ≤ m := by nlinarith
    have hhi : m ≤ 4 := by nlinarith
    interval_cases m <;> omega
  have : IsDomain (ℤ√10) := PaperLib.Zsqrtd.isDomain_of_not_isSquare hnsq
  have : IsDomain (quadraticOrderO 10) :=
    (quadraticOrderOEquivZsqrtd (d := 10) (by decide)).toMulEquiv.isDomain
  exact not_prime_two_quadraticOrderO_ten
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_two_quadraticOrderO_ten)

/-- `𝕆(√(-15))` is not a unique factorization domain. -/
theorem not_uniqueFactorizationMonoid_quadraticOrderO_neg_fifteen :
    ¬ UniqueFactorizationMonoid (quadraticOrderO (-15)) := by
  intro hufm
  have : IsDomain (quadraticOrderO (-15)) :=
    PaperLib.QuadraticAlgebra.ImaginaryOrder.isDomain one_ne_zero (by decide)
  exact not_prime_two_quadraticOrderO_neg_fifteen
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp
      irreducible_two_quadraticOrderO_neg_fifteen)

/-- There exists a squarefree integer `d` for which `𝕆(√d)` is not a unique factorization domain. -/
theorem exists_quadraticOrderO_not_uniqueFactorizationMonoid :
    ∃ d : ℤ, Squarefree d ∧ ¬ UniqueFactorizationMonoid (quadraticOrderO d) :=
  ⟨-5, Int.squarefree_natAbs.mp (by simpa using Nat.prime_five.squarefree),
    not_uniqueFactorizationMonoid_quadraticOrderO_neg_five⟩

end Papers.arxiv_2510_15255

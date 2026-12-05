

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Laurent, Paul Underwood, "A Cubic
   Composite Test", arXiv:2505.02167v1, https://arxiv.org/abs/2505.02167v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.NumberTheory.FermatPsp
public import Papers.arxiv_2505_02167.DiscriminantAndRoots
public import Papers.arxiv_2505_02167.ModCubicRing

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.CarmichaelNumber
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# The Section 10 Quadratic Composite Test and Section 11 Weakness Witnesses (`arXiv:2505.02167`)

Formalization of Sections 10 and 11 of Pierre Laurent and Paul Underwood,
*A Cubic Composite Test* (`arXiv:2505.02167`, `main.tex`,
lines 207–232), under standard Lean axioms:

1. **Quadratic polynomials, discriminants, irreducibility, and change-of-variables isomorphism**:
   `lucasPoly P Q = X ^ 2 - C P * X + C Q`, `quadTestPoly = X ^ 2 + 3 * X + 1`, and
   `fibPoly = X ^ 2 - X - 1`, connected to the reducible cubic `depressedCubic 8` from
   `DiscriminantAndRoots`, together with the explicit `ZMod n`-algebra isomorphism
   `quadTestAlgEquiv n : ModRing n quadTestPoly ≃ₐ[ZMod n] ModRing n fibPoly` (`z ↦ -(x + 1)`,
   `x ↦ -(z + 1)`) and the unique linear coordinate basis `ofQuadCoords` / `quadCoords` on
   `ModRing n (lucasPoly P Q)`.
2. **Base `-4` Euler probable primality and base `2` Fermat probable primality**:
   `IsEulerProbablePrime`, `jacobiSym_neg_four`, `neg_four_zmod_pow_half`, and the equivalence
   `isEulerProbablePrime_neg_four_iff_probablePrime_two` for all odd `n`.
3. **Fibonacci characteristic powers, Selfridge equivalence, prime soundness, and witnesses**:
   power expansion `modX_lucasPoly_pow_succ` and `modX_fibPoly_pow_succ`, the half-exponent image
   `quadTestAlgEquiv_modX_pow_half_succ`, the characterizations
   `modX_quadTestPoly_pow_eq_jacobi_iff`, `modX_fibPoly_pow_eq_neg_one_iff_fib`,
   `jacobiSym_five_eq_neg_one_iff_mod_five`, `quadraticTest_iff_fibFrobenius`, and
   `quadraticTest_imp_selfridge`, unconditional prime soundness
   `quadraticTest_of_prime_of_jacobiSym_five_eq_neg_one`, concrete prime witnesses (`n = 7` and
   `n = 13`), and composite separation witnesses (`n = 323 = 17 * 19` and `n = 1387 = 19 * 73`).
4. **Section 11 weakness witnesses for Fermat and Lucas tests**:
   `carmichael_561_fermat_weakness` at the Carmichael number `561`, and `lucas_weakness_35_one` at
   composite `n = 35 = 5 * 7` with `(P, Q) = (1, 1)` and `kroneckerSym (1 ^ 2 - 4) 35 = -1`.

## Main declarations

* `CubicCompositeTest.lucasPoly`, `CubicCompositeTest.quadTestPoly`, `CubicCompositeTest.fibPoly`,
  `CubicCompositeTest.discrim_lucasPoly`, `CubicCompositeTest.discrim_quadTestPoly`,
  `CubicCompositeTest.discrim_fibPoly`, `CubicCompositeTest.irreducible_quadTestPoly_rat`,
  `CubicCompositeTest.irreducible_fibPoly_rat`:
  characteristic polynomials of Section 10 and Section 11, discriminants, and irreducibility.
* `CubicCompositeTest.quadTestAlgEquiv`, `CubicCompositeTest.ofQuadCoords`,
  `CubicCompositeTest.ofQuadCoords_injective`, `CubicCompositeTest.quadCoords`:
  involutive change-of-variables `ZMod n`-algebra equivalence `z ↦ -(x + 1)` and `(t, u)` basis.
* `CubicCompositeTest.IsEulerProbablePrime`, `CubicCompositeTest.jacobiSym_neg_one_eq_pow`,
  `CubicCompositeTest.jacobiSym_neg_four`, `CubicCompositeTest.neg_four_zmod_pow_half`,
  `CubicCompositeTest.isEulerProbablePrime_neg_four_iff_two_pow_eq_one`,
  `CubicCompositeTest.isEulerProbablePrime_neg_four_iff_probablePrime_two`:
  equivalence of base `-4` Euler-Jacobi probable primality with base `2` Fermat probable primality.
* `CubicCompositeTest.modX_lucasPoly_pow_succ`, `CubicCompositeTest.modX_fibPoly_pow_succ`,
  `CubicCompositeTest.quadTestAlgEquiv_modX_pow_half_succ`,
  `CubicCompositeTest.modX_quadTestPoly_pow_eq_jacobi_iff`,
  `CubicCompositeTest.modX_fibPoly_pow_eq_neg_one_iff_fib`,
  `CubicCompositeTest.jacobiSym_five_eq_neg_one_iff_mod_five`,
  `CubicCompositeTest.quadraticTest_iff_fibFrobenius`,
  `CubicCompositeTest.quadraticTest_imp_selfridge`,
  `CubicCompositeTest.quadraticTest_of_prime_of_jacobiSym_five_eq_neg_one`,
  `CubicCompositeTest.prime_witness_seven`, `CubicCompositeTest.prime_witness_thirteen`,
  `CubicCompositeTest.composite_witness_323`, `CubicCompositeTest.composite_fermatPsp_witness_1387`:
  Section 10 Fibonacci/Selfridge correspondence, prime soundness, and concrete witnesses.
* `CubicCompositeTest.carmichael_561_fermat_weakness`,
  `CubicCompositeTest.lucas_weakness_35_one`:
  Section 11 composite pseudoprime witnesses for free-base Fermat and `(P = c, Q = 1)` Lucas tests.

## Source correspondence

From `main.tex` (`arXiv:2505.02167`):

* Section 10 (*A quadratic test*, lines 207–219):
  `CubicCompositeTest.depressedCubic_eight_eq_mul_lucasPoly`,
  `CubicCompositeTest.jacobiSym_discrim_quad_eight`,
  `CubicCompositeTest.quadTestPoly`, `CubicCompositeTest.fibPoly`,
  `CubicCompositeTest.quadTestAlgEquiv`, `CubicCompositeTest.IsEulerProbablePrime`,
  `CubicCompositeTest.isEulerProbablePrime_neg_four_iff_probablePrime_two`,
  `CubicCompositeTest.modX_quadTestPoly_pow_eq_jacobi_iff`,
  `CubicCompositeTest.modX_fibPoly_pow_eq_neg_one_iff_fib`,
  `CubicCompositeTest.quadraticTest_iff_fibFrobenius`,
  `CubicCompositeTest.quadraticTest_imp_selfridge`,
  `CubicCompositeTest.quadraticTest_of_prime_of_jacobiSym_five_eq_neg_one`,
  `CubicCompositeTest.composite_witness_323`,
  `CubicCompositeTest.composite_fermatPsp_witness_1387`.
* Section 11 (*Conclusion*, lines 221–232):
  `CubicCompositeTest.lucasPoly`, `CubicCompositeTest.carmichael_561_fermat_weakness`,
  `CubicCompositeTest.lucas_weakness_35_one`.

## Formalization notes

* Formalization note on Section 10 (lines 215–218): for odd `n` with `J(5 ∣ n) = -1` (equivalently
  `n % 5 = 2 ∨ n % 5 = 3`), testing base `-4` Euler probable primality together with
  `z ^ ((n + 1) / 2) ≡ J(-1 ∣ n) (mod n, z ^ 2 + 3 * z + 1)` is algebraically equivalent to
  `Nat.ProbablePrime n 2` combined with the polynomial Frobenius congruence
  `x ^ (n + 1) ≡ -1 (mod n, x ^ 2 - x - 1)`, i.e. `n ∣ Nat.fib (n + 1)` and
  `(Nat.fib n : ZMod n) = -1` (`quadraticTest_iff_fibFrobenius`). This implies
  Selfridge's classical Lucas divisibility condition `Nat.ProbablePrime n 2 ∧ n ∣ Nat.fib (n + 1)`
  (`Papers.arxiv_2505_02167.quadraticTest_imp_selfridge`), whereas `n ∣ Nat.fib (n + 1)` alone only
  forces `(Nat.fib n : ZMod n) ^ 2 = 1` (`fib_sq_eq_one_zmod_of_dvd_fib_succ`),
  as separated without the Fermat condition at composite `n = 323 = 17 * 19`
  (`Papers.arxiv_2505_02167.composite_witness_323`).
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2505_02167

/-! ### 1. Quadratic Polynomials, Discriminants, and Irreducibility -/

section QuadraticPolynomials

/-- The Lucas characteristic polynomial `X ^ 2 - C P * X + C Q` in `ℤ[X]` (Section 11). -/
noncomputable def lucasPoly (P Q : ℤ) : ℤ[X] :=
  X ^ 2 - C P * X + C Q

/-- Definitional expansion of `CubicCompositeTest.lucasPoly`. -/
theorem lucasPoly_def (P Q : ℤ) : lucasPoly P Q = X ^ 2 - C P * X + C Q := rfl

/-- The quadratic test polynomial `z ^ 2 + 3 * z + 1` in `ℤ[X]` (Section 10). -/
noncomputable def quadTestPoly : ℤ[X] :=
  X ^ 2 + 3 * X + 1

/-- Definitional expansion of `CubicCompositeTest.quadTestPoly`. -/
theorem quadTestPoly_def : quadTestPoly = X ^ 2 + 3 * X + 1 := rfl

/-- The Fibonacci characteristic polynomial `x ^ 2 - x - 1` in `ℤ[X]` (Section 10). -/
noncomputable def fibPoly : ℤ[X] :=
  X ^ 2 - X - 1

/-- Definitional expansion of `CubicCompositeTest.fibPoly`. -/
theorem fibPoly_def : fibPoly = X ^ 2 - X - 1 := rfl

/-- `quadTestPoly` is `lucasPoly (-3) 1`. -/
theorem quadTestPoly_eq_lucasPoly : quadTestPoly = lucasPoly (-3) 1 := by
  simp only [quadTestPoly_def, lucasPoly_def, map_neg, map_ofNat, map_one]
  ring

/-- `fibPoly` is `lucasPoly 1 (-1)`. -/
theorem fibPoly_eq_lucasPoly : fibPoly = lucasPoly 1 (-1) := by
  simp only [fibPoly_def, lucasPoly_def, map_neg, map_one]
  ring

/-- Connection to Section 10's reducible depressed cubic: `f_8 = (X + 2) * lucasPoly 2 (-4)`,
matching `depressedCubic_eight_factorization`. -/
theorem depressedCubic_eight_eq_mul_lucasPoly :
    depressedCubic 8 = (X + 2) * lucasPoly 2 (-4) := by
  have h8 : depressedCubic 8 = (X ^ 3 - 8 * X - 8 : ℤ[X]) := by
    simp [depressedCubic_def]
  rw [h8, depressedCubic_eight_factorization, lucasPoly_def]
  simp only [map_neg, map_ofNat]
  ring

/-- Substituting `-2 * (X + 1)` into the quadratic factor `X ^ 2 - 2 * X - 4` of `f_8` yields
`4 * quadTestPoly`. -/
theorem lucasPoly_two_neg_four_comp_neg_two_mul_add_one :
    (lucasPoly 2 (-4)).comp (-2 * (X + 1)) = 4 * quadTestPoly := by
  simp only [lucasPoly_def, quadTestPoly_def, map_neg, map_ofNat, sub_comp, add_comp, pow_comp,
    mul_comp, X_comp, ofNat_comp, neg_comp]
  ring

/-- Substituting `2 * X` into the quadratic factor `X ^ 2 - 2 * X - 4` of `f_8` yields
`4 * fibPoly`. -/
theorem lucasPoly_two_neg_four_comp_two_mul_X :
    (lucasPoly 2 (-4)).comp (2 * X) = 4 * fibPoly := by
  simp only [lucasPoly_def, fibPoly_def, map_neg, map_ofNat, sub_comp, add_comp, pow_comp,
    mul_comp, X_comp, ofNat_comp, neg_comp]
  ring

/-- For odd `n`, the Jacobi symbol of the discriminant `20` of `X ^ 2 - 2 * X - 4` equals
`jacobiSym 5 n` (connecting `discrim_quad_eight` to Section 10's hypothesis `J(5 ∣ n) = -1`). -/
theorem jacobiSym_discrim_quad_eight {n : ℕ} (hn : Odd n) :
    jacobiSym (discrim (1 : ℤ) (-2) (-4)) n = jacobiSym 5 n := by
  rw [discrim_quad_eight]
  exact (jacobiSym.div_four_left (a := 20) (by decide) (Nat.odd_iff.mp hn)).symm

private lemma toPoly_quad_lucas {R : Type*} [Ring R] (p q : R) :
    (Cubic.mk 0 1 (-p) q).toPoly = X ^ 2 - C p * X + C q := by
  simp only [Cubic.toPoly, C_0, zero_mul, zero_add, C_1, one_mul, C_neg, neg_mul]
  rw [← sub_eq_add_neg]

/-- `lucasPoly P Q` is monic for all `P, Q : ℤ`. -/
theorem monic_lucasPoly (P Q : ℤ) : (lucasPoly P Q).Monic := by
  rw [lucasPoly_def, ← toPoly_quad_lucas]
  exact Cubic.monic_of_b_eq_one rfl rfl

/-- `quadTestPoly` is monic. -/
theorem monic_quadTestPoly : quadTestPoly.Monic := by
  rw [quadTestPoly_eq_lucasPoly]
  exact monic_lucasPoly (-3) 1

/-- `fibPoly` is monic. -/
theorem monic_fibPoly : fibPoly.Monic := by
  rw [fibPoly_eq_lucasPoly]
  exact monic_lucasPoly 1 (-1)

/-- `lucasPoly P Q` is nonzero. -/
theorem lucasPoly_ne_zero (P Q : ℤ) : lucasPoly P Q ≠ 0 :=
  (monic_lucasPoly P Q).ne_zero

/-- `quadTestPoly` is nonzero. -/
theorem quadTestPoly_ne_zero : quadTestPoly ≠ 0 :=
  monic_quadTestPoly.ne_zero

/-- `fibPoly` is nonzero. -/
theorem fibPoly_ne_zero : fibPoly ≠ 0 :=
  monic_fibPoly.ne_zero

/-- `lucasPoly P Q` has `natDegree` equal to `2`. -/
@[simp]
theorem natDegree_lucasPoly (P Q : ℤ) : (lucasPoly P Q).natDegree = 2 := by
  rw [lucasPoly_def, ← toPoly_quad_lucas]
  exact Cubic.natDegree_of_b_ne_zero rfl one_ne_zero

/-- `quadTestPoly` has `natDegree` equal to `2`. -/
@[simp]
theorem natDegree_quadTestPoly : quadTestPoly.natDegree = 2 := by
  rw [quadTestPoly_eq_lucasPoly, natDegree_lucasPoly]

/-- `fibPoly` has `natDegree` equal to `2`. -/
@[simp]
theorem natDegree_fibPoly : fibPoly.natDegree = 2 := by
  rw [fibPoly_eq_lucasPoly, natDegree_lucasPoly]

/-- `lucasPoly P Q` has `degree` equal to `2`. -/
@[simp]
theorem degree_lucasPoly (P Q : ℤ) : (lucasPoly P Q).degree = 2 := by
  rw [lucasPoly_def, ← toPoly_quad_lucas]
  exact Cubic.degree_of_b_ne_zero rfl one_ne_zero

/-- `quadTestPoly` has `degree` equal to `2`. -/
@[simp]
theorem degree_quadTestPoly : quadTestPoly.degree = 2 := by
  rw [quadTestPoly_eq_lucasPoly, degree_lucasPoly]

/-- `fibPoly` has `degree` equal to `2`. -/
@[simp]
theorem degree_fibPoly : fibPoly.degree = 2 := by
  rw [fibPoly_eq_lucasPoly, degree_lucasPoly]

/-- Modulo `n`, `modPoly n (lucasPoly P Q)` equals `X ^ 2 - C (P : ZMod n) * X + C (Q : ZMod n)`. -/
theorem modPoly_lucasPoly_eq (n : ℕ) (P Q : ℤ) :
    modPoly n (lucasPoly P Q) = X ^ 2 - C (P : ZMod n) * X + C (Q : ZMod n) := by
  simp [lucasPoly_def]

/-- `modPoly n (lucasPoly P Q)` is monic for every `n : ℕ`. -/
theorem modPoly_lucasPoly_monic (n : ℕ) (P Q : ℤ) :
    (modPoly n (lucasPoly P Q)).Monic :=
  monic_modPoly n (monic_lucasPoly P Q)

/-- `modPoly n quadTestPoly` is monic for every `n : ℕ`. -/
theorem modPoly_quadTestPoly_monic (n : ℕ) : (modPoly n quadTestPoly).Monic :=
  monic_modPoly n monic_quadTestPoly

/-- `modPoly n fibPoly` is monic for every `n : ℕ`. -/
theorem modPoly_fibPoly_monic (n : ℕ) : (modPoly n fibPoly).Monic :=
  monic_modPoly n monic_fibPoly

/-- When `ZMod n` is nontrivial (`n ≠ 1`), `modPoly n (lucasPoly P Q)` has `natDegree = 2`. -/
theorem modPoly_lucasPoly_natDegree {n : ℕ} [Nontrivial (ZMod n)] (P Q : ℤ) :
    (modPoly n (lucasPoly P Q)).natDegree = 2 := by
  rw [modPoly_lucasPoly_eq, ← toPoly_quad_lucas]
  exact Cubic.natDegree_of_b_ne_zero rfl one_ne_zero

/-- When `ZMod n` is nontrivial (`n ≠ 1`), `modPoly n quadTestPoly` has `natDegree = 2`. -/
theorem modPoly_quadTestPoly_natDegree {n : ℕ} [Nontrivial (ZMod n)] :
    (modPoly n quadTestPoly).natDegree = 2 := by
  rw [quadTestPoly_eq_lucasPoly]
  exact modPoly_lucasPoly_natDegree (-3) 1

/-- When `ZMod n` is nontrivial (`n ≠ 1`), `modPoly n fibPoly` has `natDegree = 2`. -/
theorem modPoly_fibPoly_natDegree {n : ℕ} [Nontrivial (ZMod n)] :
    (modPoly n fibPoly).natDegree = 2 := by
  rw [fibPoly_eq_lucasPoly]
  exact modPoly_lucasPoly_natDegree 1 (-1)

/-- When `n ≠ 1`, `modPoly n (lucasPoly P Q)` has `natDegree = 2`. -/
theorem modPoly_lucasPoly_natDegree_of_ne_one {n : ℕ} (hn : n ≠ 1) (P Q : ℤ) :
    (modPoly n (lucasPoly P Q)).natDegree = 2 := by
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr hn
  exact modPoly_lucasPoly_natDegree P Q

/-- When `n ≠ 1`, `modPoly n quadTestPoly` has `natDegree = 2`. -/
theorem modPoly_quadTestPoly_natDegree_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    (modPoly n quadTestPoly).natDegree = 2 := by
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr hn
  exact modPoly_quadTestPoly_natDegree

/-- When `n ≠ 1`, `modPoly n fibPoly` has `natDegree = 2`. -/
theorem modPoly_fibPoly_natDegree_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    (modPoly n fibPoly).natDegree = 2 := by
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr hn
  exact modPoly_fibPoly_natDegree

/-- When `ZMod n` is nontrivial (`n ≠ 1`), `modPoly n (lucasPoly P Q)` has `degree = 2`. -/
theorem modPoly_lucasPoly_degree {n : ℕ} [Nontrivial (ZMod n)] (P Q : ℤ) :
    (modPoly n (lucasPoly P Q)).degree = 2 := by
  rw [modPoly_lucasPoly_eq, ← toPoly_quad_lucas]
  exact Cubic.degree_of_b_ne_zero rfl one_ne_zero

/-- The quadratic discriminant of `lucasPoly P Q = X ^ 2 - P * X + Q` is `P ^ 2 - 4 * Q`. -/
theorem discrim_lucasPoly (P Q : ℤ) : discrim (1 : ℤ) (-P) Q = P ^ 2 - 4 * Q := by
  rw [discrim]
  ring

/-- The quadratic discriminant of `quadTestPoly = X ^ 2 + 3 * X + 1` is `5`. -/
theorem discrim_quadTestPoly : discrim (1 : ℤ) 3 1 = 5 := by
  rw [discrim]
  norm_num

/-- The quadratic discriminant of `fibPoly = X ^ 2 - X - 1` is `5`. -/
theorem discrim_fibPoly : discrim (1 : ℤ) (-1) (-1) = 5 := by
  rw [discrim]
  norm_num

private lemma not_sq_eq_five (k : ℤ) : k ^ 2 ≠ 5 := by
  intro h
  have hbd : -3 < k ∧ k < 3 := ⟨by nlinarith, by nlinarith⟩
  rcases (by omega : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2) with
    rfl | rfl | rfl | rfl | rfl <;> norm_num at h

private lemma irreducible_lucasPoly_rat_of_discrim_five {P Q : ℤ}
    (hdisc : P ^ 2 - 4 * Q = 5) :
    Irreducible ((lucasPoly P Q).map (algebraMap ℤ ℚ)) := by
  have hmonic : ((lucasPoly P Q).map (algebraMap ℤ ℚ)).Monic :=
    (monic_lucasPoly P Q).map (algebraMap ℤ ℚ)
  have hdeg : ((lucasPoly P Q).map (algebraMap ℤ ℚ)).natDegree = 2 := by
    rw [(monic_lucasPoly P Q).natDegree_map, natDegree_lucasPoly]
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  rw [mem_roots hmonic.ne_zero, IsRoot.def] at hr
  have haeval : aeval r (lucasPoly P Q) = 0 := by
    rwa [← eval_map_algebraMap]
  obtain ⟨m, rfl⟩ := isInteger_of_is_root_of_monic (monic_lucasPoly P Q) haeval
  have hmz : m ^ 2 - P * m + Q = 0 := by
    have hq : ((m : ℤ) : ℚ) ^ 2 - (P : ℚ) * (m : ℚ) + (Q : ℚ) = 0 := by
      simpa [lucasPoly_def] using hr
    exact_mod_cast hq
  have hsq : (2 * m - P) ^ 2 = 5 := by linear_combination 4 * hmz + hdisc
  exact not_sq_eq_five (2 * m - P) hsq

/-- `quadTestPoly` (`X ^ 2 + 3 * X + 1`) is irreducible over `ℚ`. -/
theorem irreducible_quadTestPoly_rat :
    Irreducible (quadTestPoly.map (algebraMap ℤ ℚ)) := by
  rw [quadTestPoly_eq_lucasPoly]
  exact irreducible_lucasPoly_rat_of_discrim_five (by norm_num)

/-- `quadTestPoly` (`X ^ 2 + 3 * X + 1`) is irreducible over `ℤ`. -/
theorem irreducible_quadTestPoly : Irreducible quadTestPoly := by
  rw [monic_quadTestPoly.irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
  exact irreducible_quadTestPoly_rat

/-- `fibPoly` (`X ^ 2 - X - 1`) is irreducible over `ℚ`. -/
theorem irreducible_fibPoly_rat :
    Irreducible (fibPoly.map (algebraMap ℤ ℚ)) := by
  rw [fibPoly_eq_lucasPoly]
  exact irreducible_lucasPoly_rat_of_discrim_five (by norm_num)

/-- `fibPoly` (`X ^ 2 - X - 1`) is irreducible over `ℤ`. -/
theorem irreducible_fibPoly : Irreducible fibPoly := by
  rw [monic_fibPoly.irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
  exact irreducible_fibPoly_rat

end QuadraticPolynomials

/-! ### 2. Change-of-Variables Isomorphism and Linear Coordinate Basis -/

section QuadTestAlgEquiv

/-- Composing `quadTestPoly` with `-(X + 1)` yields `fibPoly`. -/
theorem quadTestPoly_comp_neg_X_add_one : quadTestPoly.comp (-(X + 1)) = fibPoly := by
  simp only [quadTestPoly_def, fibPoly_def, add_comp, pow_comp, mul_comp, ofNat_comp, X_comp,
    one_comp]
  ring

/-- Composing `fibPoly` with `-(X + 1)` yields `quadTestPoly`. -/
theorem fibPoly_comp_neg_X_add_one : fibPoly.comp (-(X + 1)) = quadTestPoly := by
  simp only [quadTestPoly_def, fibPoly_def, sub_comp, pow_comp, X_comp, one_comp]
  ring

/-- Fundamental quadratic relation in `ModRing n (lucasPoly P Q)`: `x ^ 2 = P * x - Q`. -/
theorem modX_lucasPoly_sq (n : ℕ) (P Q : ℤ) :
    modX n (lucasPoly P Q) ^ 2 =
      (P : ModRing n (lucasPoly P Q)) * modX n (lucasPoly P Q) -
        (Q : ModRing n (lucasPoly P Q)) := by
  have h : Polynomial.aeval (modX n (lucasPoly P Q)) (X ^ 2 - C P * X + C Q) = 0 := by
    rw [← lucasPoly_def]
    exact aeval_modX_int_eq_zero n (lucasPoly P Q)
  rw [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, aeval_C, eq_intCast,
    eq_intCast] at h
  linear_combination h

/-- Fundamental quadratic relation in `ModRing n quadTestPoly`: `z ^ 2 = -3 * z - 1`. -/
theorem modX_quadTestPoly_sq (n : ℕ) :
    modX n quadTestPoly ^ 2 = -3 * modX n quadTestPoly - 1 := by
  rw [quadTestPoly_eq_lucasPoly]
  simpa using modX_lucasPoly_sq n (-3) 1

/-- Fundamental quadratic relation in `ModRing n fibPoly`: `x ^ 2 = x + 1`. -/
theorem modX_fibPoly_sq (n : ℕ) :
    modX n fibPoly ^ 2 = modX n fibPoly + 1 := by
  rw [fibPoly_eq_lucasPoly]
  simpa [sub_neg_eq_add] using modX_lucasPoly_sq n 1 (-1)

/-- Evaluating `modPoly n quadTestPoly` at `-(modX n fibPoly + 1)` yields `0`. -/
theorem eval₂_modPoly_quadTestPoly_neg_modX_add_one (n : ℕ) :
    Polynomial.eval₂ (Algebra.ofId (ZMod n) (ModRing n fibPoly))
        (-(modX n fibPoly + 1)) (modPoly n quadTestPoly) = 0 := by
  have hx := modX_fibPoly_sq n
  simp only [quadTestPoly_def, modPoly_add, modPoly_pow, modPoly_X, modPoly_mul,
    show modPoly n 3 = 3 from by rw [modPoly_def]; simp, modPoly_one, eval₂_add, eval₂_pow,
    eval₂_X, eval₂_mul, eval₂_ofNat, eval₂_one]
  linear_combination hx

/-- Evaluating `modPoly n fibPoly` at `-(modX n quadTestPoly + 1)` yields `0`. -/
theorem eval₂_modPoly_fibPoly_neg_modX_add_one (n : ℕ) :
    Polynomial.eval₂ (Algebra.ofId (ZMod n) (ModRing n quadTestPoly))
        (-(modX n quadTestPoly + 1)) (modPoly n fibPoly) = 0 := by
  have hz := modX_quadTestPoly_sq n
  simp only [fibPoly_def, modPoly_sub, modPoly_pow, modPoly_X, modPoly_one, eval₂_sub, eval₂_pow,
    eval₂_X, eval₂_one]
  linear_combination hz

/-- Forward `ZMod n`-algebra homomorphism `ModRing n quadTestPoly →ₐ[ZMod n] ModRing n fibPoly`
sending `z` to `-(x + 1)`. -/
noncomputable def quadTestToFibAlgHom (n : ℕ) :
    ModRing n quadTestPoly →ₐ[ZMod n] ModRing n fibPoly :=
  AdjoinRoot.liftAlgHom (modPoly n quadTestPoly)
    (Algebra.ofId (ZMod n) (ModRing n fibPoly)) (-(modX n fibPoly + 1))
    (eval₂_modPoly_quadTestPoly_neg_modX_add_one n)

/-- Inverse `ZMod n`-algebra homomorphism `ModRing n fibPoly →ₐ[ZMod n] ModRing n quadTestPoly`
sending `x` to `-(z + 1)`. -/
noncomputable def fibToQuadTestAlgHom (n : ℕ) :
    ModRing n fibPoly →ₐ[ZMod n] ModRing n quadTestPoly :=
  AdjoinRoot.liftAlgHom (modPoly n fibPoly)
    (Algebra.ofId (ZMod n) (ModRing n quadTestPoly)) (-(modX n quadTestPoly + 1))
    (eval₂_modPoly_fibPoly_neg_modX_add_one n)

/-- `quadTestToFibAlgHom n` and `fibToQuadTestAlgHom n` compose to the identity on
`ModRing n fibPoly`. -/
theorem quadTestToFibAlgHom_comp_fibToQuadTestAlgHom (n : ℕ) :
    (quadTestToFibAlgHom n).comp (fibToQuadTestAlgHom n) = AlgHom.id (ZMod n) _ := by
  ext
  rw [AlgHom.comp_apply, AlgHom.id_apply, fibToQuadTestAlgHom, AdjoinRoot.liftAlgHom_root,
    map_neg, map_add, map_one, modX_def, quadTestToFibAlgHom, AdjoinRoot.liftAlgHom_root,
    ← modX_def]
  ring

/-- `fibToQuadTestAlgHom n` and `quadTestToFibAlgHom n` compose to the identity on
`ModRing n quadTestPoly`. -/
theorem fibToQuadTestAlgHom_comp_quadTestToFibAlgHom (n : ℕ) :
    (fibToQuadTestAlgHom n).comp (quadTestToFibAlgHom n) = AlgHom.id (ZMod n) _ := by
  ext
  rw [AlgHom.comp_apply, AlgHom.id_apply, quadTestToFibAlgHom, AdjoinRoot.liftAlgHom_root,
    map_neg, map_add, map_one, modX_def, fibToQuadTestAlgHom, AdjoinRoot.liftAlgHom_root,
    ← modX_def]
  ring

/-- Explicit `ZMod n`-algebra equivalence between `ModRing n quadTestPoly` and `ModRing n fibPoly`
given by `z ↦ -(x + 1)` and inversely `x ↦ -(z + 1)`. -/
noncomputable def quadTestAlgEquiv (n : ℕ) :
    ModRing n quadTestPoly ≃ₐ[ZMod n] ModRing n fibPoly :=
  AlgEquiv.ofAlgHom (quadTestToFibAlgHom n) (fibToQuadTestAlgHom n)
    (quadTestToFibAlgHom_comp_fibToQuadTestAlgHom n)
    (fibToQuadTestAlgHom_comp_quadTestToFibAlgHom n)

/-- Definitional expansion of `CubicCompositeTest.quadTestAlgEquiv`. -/
theorem quadTestAlgEquiv_def (n : ℕ) :
    quadTestAlgEquiv n =
      AlgEquiv.ofAlgHom (quadTestToFibAlgHom n) (fibToQuadTestAlgHom n)
        (quadTestToFibAlgHom_comp_fibToQuadTestAlgHom n)
        (fibToQuadTestAlgHom_comp_quadTestToFibAlgHom n) := rfl

/-- `quadTestAlgEquiv n` sends the generator `z = modX n quadTestPoly` to `-(x + 1)`. -/
@[simp, grind =]
theorem quadTestAlgEquiv_modX (n : ℕ) :
    quadTestAlgEquiv n (modX n quadTestPoly) = -(modX n fibPoly + 1) := by
  rw [quadTestAlgEquiv_def, modX_def]
  change quadTestToFibAlgHom n (AdjoinRoot.root (modPoly n quadTestPoly)) = _
  rw [quadTestToFibAlgHom, AdjoinRoot.liftAlgHom_root]

/-- `(quadTestAlgEquiv n).symm` sends the generator `x = modX n fibPoly` to `-(z + 1)`. -/
@[simp, grind =]
theorem quadTestAlgEquiv_symm_modX (n : ℕ) :
    (quadTestAlgEquiv n).symm (modX n fibPoly) = -(modX n quadTestPoly + 1) := by
  rw [quadTestAlgEquiv_def, modX_def]
  change fibToQuadTestAlgHom n (AdjoinRoot.root (modPoly n fibPoly)) = _
  rw [fibToQuadTestAlgHom, AdjoinRoot.liftAlgHom_root]

/-- The linear coordinate element `t * x + u` in `ModRing n (lucasPoly P Q)`. -/
noncomputable def ofQuadCoords (n : ℕ) (P Q : ℤ) (t u : ZMod n) : ModRing n (lucasPoly P Q) :=
  (t : ModRing n (lucasPoly P Q)) * modX n (lucasPoly P Q) + u

/-- Definitional expansion of `CubicCompositeTest.ofQuadCoords`. -/
theorem ofQuadCoords_def (n : ℕ) (P Q : ℤ) (t u : ZMod n) :
    ofQuadCoords n P Q t u =
      (t : ModRing n (lucasPoly P Q)) * modX n (lucasPoly P Q) + u := rfl

/-- `ofQuadCoords n P Q 0 0 = 0`. -/
@[simp]
theorem ofQuadCoords_zero_zero (n : ℕ) (P Q : ℤ) : ofQuadCoords n P Q 0 0 = 0 := by
  simp [ofQuadCoords]

/-- `ofQuadCoords n P Q 0 1 = 1`. -/
@[simp]
theorem ofQuadCoords_zero_one (n : ℕ) (P Q : ℤ) : ofQuadCoords n P Q 0 1 = 1 := by
  simp [ofQuadCoords]

/-- `ofQuadCoords n P Q 1 0 = modX n (lucasPoly P Q)`. -/
@[simp]
theorem ofQuadCoords_one_zero (n : ℕ) (P Q : ℤ) :
    ofQuadCoords n P Q 1 0 = modX n (lucasPoly P Q) := by
  simp [ofQuadCoords]

/-- `ofQuadCoords` preserves addition componentwise. -/
theorem ofQuadCoords_add (n : ℕ) (P Q : ℤ) (t₁ u₁ t₂ u₂ : ZMod n) :
    ofQuadCoords n P Q t₁ u₁ + ofQuadCoords n P Q t₂ u₂ =
      ofQuadCoords n P Q (t₁ + t₂) (u₁ + u₂) := by
  simp only [ofQuadCoords, map_add]
  ring

/-- `ofQuadCoords` preserves negation componentwise. -/
theorem ofQuadCoords_neg (n : ℕ) (P Q : ℤ) (t u : ZMod n) :
    -ofQuadCoords n P Q t u = ofQuadCoords n P Q (-t) (-u) := by
  simp only [ofQuadCoords, map_neg]
  ring

/-- Explicit multiplication rule in `ofQuadCoords` coordinates in `ModRing n (lucasPoly P Q)`. -/
theorem ofQuadCoords_mul (n : ℕ) (P Q : ℤ) (t₁ u₁ t₂ u₂ : ZMod n) :
    ofQuadCoords n P Q t₁ u₁ * ofQuadCoords n P Q t₂ u₂ =
      ofQuadCoords n P Q ((P : ZMod n) * t₁ * t₂ + t₁ * u₂ + u₁ * t₂)
        (-(Q : ZMod n) * t₁ * t₂ + u₁ * u₂) := by
  have hx2 := modX_lucasPoly_sq n P Q
  calc
    ofQuadCoords n P Q t₁ u₁ * ofQuadCoords n P Q t₂ u₂
        = (AdjoinRoot.of _ t₁ * AdjoinRoot.of _ t₂) * modX n (lucasPoly P Q) ^ 2 +
            (AdjoinRoot.of _ t₁ * AdjoinRoot.of _ u₂ +
              AdjoinRoot.of _ u₁ * AdjoinRoot.of _ t₂) * modX n (lucasPoly P Q) +
            AdjoinRoot.of _ u₁ * AdjoinRoot.of _ u₂ := by
          rw [ofQuadCoords_def, ofQuadCoords_def]
          ring
    _ = (AdjoinRoot.of _ t₁ * AdjoinRoot.of _ t₂) *
            ((P : ModRing n (lucasPoly P Q)) * modX n (lucasPoly P Q) -
              (Q : ModRing n (lucasPoly P Q))) +
          (AdjoinRoot.of _ t₁ * AdjoinRoot.of _ u₂ +
            AdjoinRoot.of _ u₁ * AdjoinRoot.of _ t₂) * modX n (lucasPoly P Q) +
          AdjoinRoot.of _ u₁ * AdjoinRoot.of _ u₂ := by rw [hx2]
    _ = ofQuadCoords n P Q ((P : ZMod n) * t₁ * t₂ + t₁ * u₂ + u₁ * t₂)
          (-(Q : ZMod n) * t₁ * t₂ + u₁ * u₂) := by
        simp only [ofQuadCoords_def, map_add, map_mul, map_neg, of_intCast_zmod]
        ring

private theorem sum_powerBasis_eq_ofQuadCoords {n : ℕ} [Nontrivial (ZMod n)] (P Q : ℤ)
    (c : Fin (AdjoinRoot.powerBasis' (modPoly_lucasPoly_monic n P Q)).dim → ZMod n) :
    let pb := AdjoinRoot.powerBasis' (modPoly_lucasPoly_monic n P Q)
    let hdeg : pb.dim = 2 := modPoly_lucasPoly_natDegree P Q
    (∑ i : Fin pb.dim, c i • pb.basis i) =
      ofQuadCoords n P Q (c (Fin.cast hdeg.symm 1)) (c (Fin.cast hdeg.symm 0)) := by
  intro pb hdeg
  have hsum :
      (∑ i : Fin pb.dim, c i • pb.basis i) =
        ∑ j : Fin 2, c (Fin.cast hdeg.symm j) • pb.basis (Fin.cast hdeg.symm j) := by
    refine Fintype.sum_equiv (finCongr hdeg) _ _ fun i ↦ ?_
    simp
  rw [hsum, Fin.sum_univ_two]
  have h0 : pb.basis (Fin.cast hdeg.symm 0) = 1 := by
    rw [pb.basis_eq_pow, Fin.val_cast]
    simp
  have h1 : pb.basis (Fin.cast hdeg.symm 1) = modX n (lucasPoly P Q) := by
    rw [pb.basis_eq_pow, Fin.val_cast]
    simp [pb, modX_def]
  rw [h0, h1, zmod_smul_eq_of_mul, zmod_smul_eq_of_mul, mul_one, ofQuadCoords_def]
  ring

/-- Every element of `ModRing n (lucasPoly P Q)` has a linear representation `t * x + u`. -/
theorem exists_quadCoords {n : ℕ} {P Q : ℤ} (z : ModRing n (lucasPoly P Q)) :
    ∃ t u : ZMod n, z = ofQuadCoords n P Q t u := by
  by_cases hn : n = 1
  · subst hn
    have hsub := modRing_subsingleton_of_one (lucasPoly P Q)
    exact ⟨0, 0, Subsingleton.elim z (ofQuadCoords 1 P Q 0 0)⟩
  · have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr hn
    let pb := AdjoinRoot.powerBasis' (modPoly_lucasPoly_monic n P Q)
    let hdeg : pb.dim = 2 := modPoly_lucasPoly_natDegree P Q
    let f := pb.basis.equivFun z
    refine ⟨f (Fin.cast hdeg.symm 1), f (Fin.cast hdeg.symm 0), ?_⟩
    rw [← pb.basis.sum_equivFun z]
    exact sum_powerBasis_eq_ofQuadCoords P Q f

/-- Uniqueness of `(t, u)` coordinates in `ModRing n (lucasPoly P Q)`, proved via
`AdjoinRoot.powerBasis'` for `n ≠ 1` and subsingleton collapse for `n = 1`. -/
theorem ofQuadCoords_injective {n : ℕ} {P Q : ℤ} {t₁ u₁ t₂ u₂ : ZMod n}
    (h : ofQuadCoords n P Q t₁ u₁ = ofQuadCoords n P Q t₂ u₂) :
    t₁ = t₂ ∧ u₁ = u₂ := by
  by_cases hn : n = 1
  · subst hn
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr hn
    let pb := AdjoinRoot.powerBasis' (modPoly_lucasPoly_monic n P Q)
    let hdeg : pb.dim = 2 := modPoly_lucasPoly_natDegree P Q
    let v₁ : Fin pb.dim → ZMod n := fun i ↦ ![u₁, t₁] (Fin.cast hdeg i)
    let v₂ : Fin pb.dim → ZMod n := fun i ↦ ![u₂, t₂] (Fin.cast hdeg i)
    have hv₁ : (∑ i : Fin pb.dim, v₁ i • pb.basis i) = ofQuadCoords n P Q t₁ u₁ := by
      rw [sum_powerBasis_eq_ofQuadCoords P Q v₁]
      simp [v₁]
    have hv₂ : (∑ i : Fin pb.dim, v₂ i • pb.basis i) = ofQuadCoords n P Q t₂ u₂ := by
      rw [sum_powerBasis_eq_ofQuadCoords P Q v₂]
      simp [v₂]
    have heq : (∑ i, v₁ i • pb.basis i) = ∑ i, v₂ i • pb.basis i := hv₁.trans (h.trans hv₂.symm)
    have hcoeff : v₁ = v₂ := pb.basis.equivFun.symm.injective (by
      rw [pb.basis.equivFun_symm_apply, pb.basis.equivFun_symm_apply, heq])
    have h0 := congr_fun hcoeff (Fin.cast hdeg.symm 0)
    have h1 := congr_fun hcoeff (Fin.cast hdeg.symm 1)
    simp only [v₁, v₂, Fin.cast_cast] at h0 h1
    exact ⟨h1, h0⟩

/-- Two coordinate pairs define the same element of `ModRing n (lucasPoly P Q)` if and only if
their entries coincide. -/
@[simp, grind =]
theorem ofQuadCoords_eq_ofQuadCoords_iff {n : ℕ} {P Q : ℤ} {t₁ u₁ t₂ u₂ : ZMod n} :
    ofQuadCoords n P Q t₁ u₁ = ofQuadCoords n P Q t₂ u₂ ↔ t₁ = t₂ ∧ u₁ = u₂ :=
  ⟨ofQuadCoords_injective, by rintro ⟨rfl, rfl⟩; rfl⟩

/-- The coordinate map `(t, u) ↦ ofQuadCoords n P Q t u` is bijective. -/
theorem ofQuadCoords_bijective (n : ℕ) (P Q : ℤ) :
    Function.Bijective (fun p : ZMod n × ZMod n ↦ ofQuadCoords n P Q p.1 p.2) := by
  refine ⟨fun p q hpq ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := ofQuadCoords_injective hpq
    exact Prod.ext h1 h2
  · obtain ⟨t, u, rfl⟩ := exists_quadCoords z
    exact ⟨(t, u), rfl⟩

/-- Canonical coordinate equivalence between `ZMod n × ZMod n` and `ModRing n (lucasPoly P Q)`. -/
noncomputable def quadCoords (n : ℕ) (P Q : ℤ) :
    (ZMod n × ZMod n) ≃ ModRing n (lucasPoly P Q) :=
  Equiv.ofBijective (fun p : ZMod n × ZMod n ↦ ofQuadCoords n P Q p.1 p.2)
    (ofQuadCoords_bijective n P Q)

/-- Forward evaluation of `CubicCompositeTest.quadCoords`. -/
@[simp, grind =]
theorem quadCoords_apply (n : ℕ) (P Q : ℤ) (p : ZMod n × ZMod n) :
    quadCoords n P Q p = ofQuadCoords n P Q p.1 p.2 := rfl

/-- Left inverse property of `CubicCompositeTest.quadCoords` on `ofQuadCoords`. -/
@[simp, grind =]
theorem quadCoords_symm_ofQuadCoords (n : ℕ) (P Q : ℤ) (t u : ZMod n) :
    (quadCoords n P Q).symm (ofQuadCoords n P Q t u) = (t, u) :=
  (quadCoords n P Q).symm_apply_apply (t, u)

/-- Right inverse property of `CubicCompositeTest.quadCoords`. -/
@[simp, grind =]
theorem ofQuadCoords_quadCoords_symm (n : ℕ) (P Q : ℤ) (z : ModRing n (lucasPoly P Q)) :
    ofQuadCoords n P Q ((quadCoords n P Q).symm z).1 ((quadCoords n P Q).symm z).2 = z :=
  (quadCoords n P Q).apply_symm_apply z

end QuadTestAlgEquiv

/-! ### 3. Base `-4` Euler Probable Primality and Base `2` Fermat Probable Primality -/

section EulerBaseNegFour

/-- Euler-Jacobi probable primality of `n : ℕ` to integer base `b : ℤ`:
`(b : ZMod n) ^ ((n - 1) / 2) = (jacobiSym b n : ZMod n)`. -/
def IsEulerProbablePrime (n : ℕ) (b : ℤ) : Prop :=
  (b : ZMod n) ^ ((n - 1) / 2) = (jacobiSym b n : ZMod n)

/-- Definitional expansion of `CubicCompositeTest.IsEulerProbablePrime`. -/
theorem isEulerProbablePrime_def (n : ℕ) (b : ℤ) :
    IsEulerProbablePrime n b =
      ((b : ZMod n) ^ ((n - 1) / 2) = (jacobiSym b n : ZMod n)) := rfl

/-- Unfolding characterization of `CubicCompositeTest.IsEulerProbablePrime`. -/
@[simp, grind =]
theorem isEulerProbablePrime_iff {n : ℕ} {b : ℤ} :
    IsEulerProbablePrime n b ↔
      (b : ZMod n) ^ ((n - 1) / 2) = (jacobiSym b n : ZMod n) := Iff.rfl

/-- For every odd `n`, `jacobiSym (-1) n = (-1) ^ ((n - 1) / 2)`. -/
theorem jacobiSym_neg_one_eq_pow {n : ℕ} (hn : Odd n) :
    jacobiSym (-1) n = (-1) ^ ((n - 1) / 2) := by
  rw [jacobiSym.at_neg_one hn, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hn)]
  obtain ⟨m, rfl⟩ := hn
  congr 1
  omega

/-- For every odd `n`, `jacobiSym (-4) n = jacobiSym (-1) n`. -/
theorem jacobiSym_neg_four {n : ℕ} (hn : Odd n) :
    jacobiSym (-4) n = jacobiSym (-1) n := by
  simpa using (jacobiSym.div_four_left (a := -4) (by decide) (Nat.odd_iff.mp hn)).symm

/-- For every odd `n`, `((-4 : ℤ) : ZMod n) ^ ((n - 1) / 2)` factors as
`(jacobiSym (-1) n : ZMod n) * (2 : ZMod n) ^ (n - 1)`. -/
theorem neg_four_zmod_pow_half {n : ℕ} (hn : Odd n) :
    ((-4 : ℤ) : ZMod n) ^ ((n - 1) / 2) =
      (jacobiSym (-1) n : ZMod n) * (2 : ZMod n) ^ (n - 1) := by
  rw [jacobiSym_neg_one_eq_pow hn]
  obtain ⟨m, rfl⟩ := hn
  have h1 : (2 * m + 1 - 1) / 2 = m := by omega
  have h2 : 2 * m + 1 - 1 = 2 * m := by omega
  rw [h1, h2]
  have h4 : ((-4 : ℤ) : ZMod (2 * m + 1)) = -1 * (2 : ZMod (2 * m + 1)) ^ 2 := by
    push_cast
    ring
  rw [h4, mul_pow, ← pow_mul]
  push_cast
  rfl

/-- For every odd `n`, base `-4` Euler probable primality is equivalent to
`(2 : ZMod n) ^ (n - 1) = 1`. -/
theorem isEulerProbablePrime_neg_four_iff_two_pow_eq_one {n : ℕ} (hn : Odd n) :
    IsEulerProbablePrime n (-4) ↔ (2 : ZMod n) ^ (n - 1) = 1 := by
  rw [isEulerProbablePrime_iff, neg_four_zmod_pow_half hn, jacobiSym_neg_four hn]
  have hsq : (jacobiSym (-1) n : ZMod n) * (jacobiSym (-1) n : ZMod n) = 1 := by
    have hz : jacobiSym (-1) n ^ 2 = 1 := jacobiSym.sq_one (by simp)
    have hcast := congrArg (Int.cast : ℤ → ZMod n) hz
    simpa [sq] using hcast
  constructor
  · intro h
    calc
      (2 : ZMod n) ^ (n - 1)
          = ((jacobiSym (-1) n : ZMod n) * (jacobiSym (-1) n : ZMod n)) *
              (2 : ZMod n) ^ (n - 1) := by rw [hsq, one_mul]
      _ = (jacobiSym (-1) n : ZMod n) *
            ((jacobiSym (-1) n : ZMod n) * (2 : ZMod n) ^ (n - 1)) := by ring
      _ = (jacobiSym (-1) n : ZMod n) * (jacobiSym (-1) n : ZMod n) := by rw [h]
      _ = 1 := hsq
  · intro h
    rw [h, mul_one]

/-- For every odd `n`, base `-4` Euler probable primality is equivalent to base `2` Fermat probable
primality `Nat.ProbablePrime n 2`. -/
theorem isEulerProbablePrime_neg_four_iff_probablePrime_two {n : ℕ} (hn : Odd n) :
    IsEulerProbablePrime n (-4) ↔ Nat.ProbablePrime n 2 := by
  rw [isEulerProbablePrime_neg_four_iff_two_pow_eq_one hn,
    Nat.probablePrime_iff_zmod_one n two_ne_zero]
  rfl

end EulerBaseNegFour

/-! ### 4. Fibonacci Powers, Selfridge Equivalence, Prime Soundness, and Section 10 Witnesses -/

section FibonacciAndSelfridge

private lemma map_lucasU {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p q : R)
    (k : ℕ) :
    f (LinearRecurrence.lucasU p q k) = LinearRecurrence.lucasU (f p) (f q) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [LinearRecurrence.lucasU_add_two, LinearRecurrence.lucasU_add_two, map_sub, map_mul,
      map_mul, ih0, ih1]

/-- Power expansion of the root `x = modX n (lucasPoly P Q)` in terms of `LinearRecurrence.lucasU`:
`x ^ (k + 1) = U_{k + 1}(P, Q) * x - Q * U_k(P, Q)`. -/
theorem modX_lucasPoly_pow_succ (n : ℕ) (P Q : ℤ) (k : ℕ) :
    modX n (lucasPoly P Q) ^ (k + 1) =
      LinearRecurrence.lucasU (P : ModRing n (lucasPoly P Q))
          (Q : ModRing n (lucasPoly P Q)) (k + 1) *
        modX n (lucasPoly P Q) -
      (Q : ModRing n (lucasPoly P Q)) *
        LinearRecurrence.lucasU (P : ModRing n (lucasPoly P Q))
          (Q : ModRing n (lucasPoly P Q)) k := by
  have hsol :
      (LinearRecurrence.orderTwo (P : ModRing n (lucasPoly P Q))
        (Q : ModRing n (lucasPoly P Q))).IsSolution
        (fun m ↦ modX n (lucasPoly P Q) ^ m) := by
    rw [LinearRecurrence.isSolution_orderTwo_iff]
    intro m
    calc
      modX n (lucasPoly P Q) ^ (m + 2)
          = modX n (lucasPoly P Q) ^ 2 * modX n (lucasPoly P Q) ^ m := by ring
      _ = ((P : ModRing n (lucasPoly P Q)) * modX n (lucasPoly P Q) -
            (Q : ModRing n (lucasPoly P Q))) * modX n (lucasPoly P Q) ^ m := by
          rw [modX_lucasPoly_sq]
      _ = (P : ModRing n (lucasPoly P Q)) * modX n (lucasPoly P Q) ^ (m + 1) -
            (Q : ModRing n (lucasPoly P Q)) * modX n (lucasPoly P Q) ^ m := by ring
  have h := LinearRecurrence.succ_eq_lucasU_of_isSolution_orderTwo hsol k
  rw [pow_one, pow_zero, mul_one] at h
  rw [h]
  ring

/-- `ofQuadCoords` form of `modX_lucasPoly_pow_succ`. -/
theorem modX_lucasPoly_pow_succ_eq_ofQuadCoords (n : ℕ) (P Q : ℤ) (k : ℕ) :
    modX n (lucasPoly P Q) ^ (k + 1) =
      ofQuadCoords n P Q (LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) (k + 1))
        (-(Q : ZMod n) * LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) k) := by
  rw [modX_lucasPoly_pow_succ, ofQuadCoords_def]
  have hU (m : ℕ) :
      LinearRecurrence.lucasU (P : ModRing n (lucasPoly P Q))
          (Q : ModRing n (lucasPoly P Q)) m =
        AdjoinRoot.of (modPoly n (lucasPoly P Q))
          (LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) m) := by
    rw [map_lucasU (AdjoinRoot.of (modPoly n (lucasPoly P Q))), of_intCast_zmod, of_intCast_zmod]
  rw [hU (k + 1), hU k, map_mul, map_neg, of_intCast_zmod]
  ring

/-- Power expansion of `x = modX n fibPoly` in terms of Fibonacci numbers:
`x ^ (k + 1) = F_{k + 1} * x + F_k`. -/
theorem modX_fibPoly_pow_succ (n k : ℕ) :
    modX n fibPoly ^ (k + 1) =
      (Nat.fib (k + 1) : ModRing n fibPoly) * modX n fibPoly +
        (Nat.fib k : ModRing n fibPoly) := by
  rw [fibPoly_eq_lucasPoly, modX_lucasPoly_pow_succ]
  simp only [Int.cast_one, Int.cast_neg, LinearRecurrence.lucasU_one_neg_one_eq_fib]
  ring

/-- For every odd `n`, `quadTestAlgEquiv n` maps `z ^ ((n + 1) / 2)` to
`-((jacobiSym (-1) n : ZMod n) • x ^ (n + 1))`. -/
theorem quadTestAlgEquiv_modX_pow_half_succ {n : ℕ} (hn : Odd n) :
    quadTestAlgEquiv n (modX n quadTestPoly ^ ((n + 1) / 2)) =
      -((jacobiSym (-1) n : ZMod n) • modX n fibPoly ^ (n + 1)) := by
  rw [map_pow, quadTestAlgEquiv_modX, ← modX_fibPoly_sq, jacobiSym_neg_one_eq_pow hn]
  obtain ⟨m, rfl⟩ := hn
  have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have h2 : (2 * m + 1 - 1) / 2 = m := by omega
  have h3 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
  rw [h1, h2, intCast_zmod_smul_eq_mul]
  have hneg : -(modX (2 * m + 1) fibPoly ^ 2) = -1 * modX (2 * m + 1) fibPoly ^ 2 := by ring
  rw [hneg, mul_pow, ← pow_mul, h3, pow_succ (-1), Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring

/-- For every odd `n`, `z ^ ((n + 1) / 2) = jacobiSym (-1) n` in `ModRing n quadTestPoly` holds
if and only if `x ^ (n + 1) = -1` in `ModRing n fibPoly`. -/
theorem modX_quadTestPoly_pow_eq_jacobi_iff {n : ℕ} (hn : Odd n) :
    modX n quadTestPoly ^ ((n + 1) / 2) = (jacobiSym (-1) n : ModRing n quadTestPoly) ↔
      modX n fibPoly ^ (n + 1) = -1 := by
  rw [← (quadTestAlgEquiv n).injective.eq_iff, quadTestAlgEquiv_modX_pow_half_succ hn,
    map_intCast, intCast_zmod_smul_eq_mul]
  have hsq : (jacobiSym (-1) n : ModRing n fibPoly) *
      (jacobiSym (-1) n : ModRing n fibPoly) = 1 := by
    have hz : jacobiSym (-1) n ^ 2 = 1 := jacobiSym.sq_one (by simp)
    have hcast := congrArg (Int.cast : ℤ → ModRing n fibPoly) hz
    simpa [sq] using hcast
  constructor
  · intro h
    calc
      modX n fibPoly ^ (n + 1)
          = -((jacobiSym (-1) n : ModRing n fibPoly) *
              (jacobiSym (-1) n : ModRing n fibPoly)) * modX n fibPoly ^ (n + 1) * (-1) := by
            rw [hsq]
            ring
      _ = (jacobiSym (-1) n : ModRing n fibPoly) *
            (-((jacobiSym (-1) n : ModRing n fibPoly) * modX n fibPoly ^ (n + 1))) * (-1) := by
          ring
      _ = (jacobiSym (-1) n : ModRing n fibPoly) *
            (jacobiSym (-1) n : ModRing n fibPoly) * (-1) := by rw [h]
      _ = -1 := by rw [hsq]; ring
  · intro h
    rw [h]
    ring

private lemma modX_lucasPoly_one_neg_one_pow_succ_eq_ofQuadCoords (n k : ℕ) :
    modX n (lucasPoly 1 (-1)) ^ (k + 1) =
      ofQuadCoords n 1 (-1) (Nat.fib (k + 1) : ZMod n) (Nat.fib k : ZMod n) := by
  rw [modX_lucasPoly_pow_succ_eq_ofQuadCoords]
  simp

/-- In `ModRing n fibPoly`, `x ^ (n + 1) = -1` holds if and only if `n ∣ Nat.fib (n + 1)` and
`(Nat.fib n : ZMod n) = -1`. -/
theorem modX_fibPoly_pow_eq_neg_one_iff_fib (n : ℕ) :
    modX n fibPoly ^ (n + 1) = -1 ↔
      n ∣ Nat.fib (n + 1) ∧ (Nat.fib n : ZMod n) = -1 := by
  have hlhs := modX_lucasPoly_one_neg_one_pow_succ_eq_ofQuadCoords n n
  have hrhs : (-1 : ModRing n (lucasPoly 1 (-1))) = ofQuadCoords n 1 (-1) 0 (-1) := by
    simp [ofQuadCoords_def]
  rw [fibPoly_eq_lucasPoly, hlhs, hrhs, ofQuadCoords_eq_ofQuadCoords_iff,
    ZMod.natCast_eq_zero_iff]

/-- By Cassini's identity, for odd `n`, `n ∣ Nat.fib (n + 1)` implies
`(Nat.fib n : ZMod n) ^ 2 = 1`. -/
theorem fib_sq_eq_one_zmod_of_dvd_fib_succ {n : ℕ} (hn : Odd n)
    (hdvd : n ∣ Nat.fib (n + 1)) :
    (Nat.fib n : ZMod n) ^ 2 = 1 := by
  obtain ⟨m, rfl⟩ := hn
  rcases m with _ | k
  · change (Nat.fib 1 : ZMod 1) ^ 2 = 1
    exact Subsingleton.elim _ _
  · have hcass := LinearRecurrence.lucasU_sq_sub_mul (1 : ZMod (2 * (k + 1) + 1)) (-1) (2 * k + 2)
    simp only [LinearRecurrence.lucasU_one_neg_one_eq_fib] at hcass
    have hpow : (-1 : ZMod (2 * (k + 1) + 1)) ^ (2 * k + 2) = 1 := by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul, neg_one_sq, one_pow]
    have hzero : (Nat.fib (2 * k + 2 + 2) : ZMod (2 * (k + 1) + 1)) = 0 := by
      rw [show 2 * k + 2 + 2 = 2 * (k + 1) + 1 + 1 by omega]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hidx : 2 * k + 2 + 1 = 2 * (k + 1) + 1 := by omega
    rw [hpow, hzero, zero_mul, sub_zero, hidx] at hcass
    exact hcass

/-- For odd `n`, `jacobiSym 5 n = -1` holds if and only if `n % 5 = 2 ∨ n % 5 = 3`. -/
theorem jacobiSym_five_eq_neg_one_iff_mod_five {n : ℕ} (hn : Odd n) :
    jacobiSym 5 n = -1 ↔ n % 5 = 2 ∨ n % 5 = 3 := by
  rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl,
    jacobiSym.quadratic_reciprocity_one_mod_four (by decide : 5 % 4 = 1) hn,
    jacobiSym.mod_left (n : ℤ) 5, ← Int.natCast_mod]
  have hlt : n % 5 < 5 := Nat.mod_lt n (by decide)
  rcases (by omega : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with
    h | h | h | h | h <;> rw [h] <;> norm_num

/-- **Section 10 equivalence**: for odd `n`, the joint base `-4` Euler probable prime and
`quadTestPoly` test is equivalent to base `2` Fermat probable primality together with the
Fibonacci Frobenius congruence `n ∣ Nat.fib (n + 1) ∧ (Nat.fib n : ZMod n) = -1`. -/
theorem quadraticTest_iff_fibFrobenius {n : ℕ} (hn : Odd n) :
    (IsEulerProbablePrime n (-4) ∧
        modX n quadTestPoly ^ ((n + 1) / 2) =
          (jacobiSym (-1) n : ModRing n quadTestPoly)) ↔
      (Nat.ProbablePrime n 2 ∧ n ∣ Nat.fib (n + 1) ∧ (Nat.fib n : ZMod n) = -1) := by
  rw [isEulerProbablePrime_neg_four_iff_probablePrime_two hn,
    modX_quadTestPoly_pow_eq_jacobi_iff hn, modX_fibPoly_pow_eq_neg_one_iff_fib]

/-- **Section 10 implication to Selfridge's condition**: for odd `n` with `jacobiSym 5 n = -1`,
passing the Section 10 quadratic test implies `(n % 5 = 2 ∨ n % 5 = 3)` together with
`Nat.ProbablePrime n 2` and `n ∣ Nat.fib (n + 1)`. -/
theorem quadraticTest_imp_selfridge {n : ℕ} (hn : Odd n) (h5 : jacobiSym 5 n = -1)
    (heuler : IsEulerProbablePrime n (-4))
    (hquad : modX n quadTestPoly ^ ((n + 1) / 2) =
      (jacobiSym (-1) n : ModRing n quadTestPoly)) :
    (n % 5 = 2 ∨ n % 5 = 3) ∧ Nat.ProbablePrime n 2 ∧ n ∣ Nat.fib (n + 1) := by
  obtain ⟨h2, hdvd, -⟩ := (quadraticTest_iff_fibFrobenius hn).mp ⟨heuler, hquad⟩
  exact ⟨(jacobiSym_five_eq_neg_one_iff_mod_five hn).mp h5, h2, hdvd⟩

private lemma charP_modRing_lucasPoly (p : ℕ) (P Q : ℤ) :
    CharP (ModRing p (lucasPoly P Q)) p := by
  refine ⟨fun m ↦ ?_⟩
  have h1 : (m : ModRing p (lucasPoly P Q)) = ofQuadCoords p P Q 0 (m : ZMod p) := by
    simp [ofQuadCoords_def]
  have h0 : (0 : ModRing p (lucasPoly P Q)) = ofQuadCoords p P Q 0 0 := by
    simp [ofQuadCoords_def]
  rw [h1, h0, ofQuadCoords_eq_ofQuadCoords_iff, ZMod.natCast_eq_zero_iff]
  simp

/-- Frobenius action on `2 * x - P` in `ModRing p (lucasPoly P Q)` for an odd prime `p`:
`2 * x ^ p - P = jacobiSym (P ^ 2 - 4 * Q) p * (2 * x - P)`. -/
theorem modX_lucasPoly_pow_prime_of_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (P Q : ℤ) :
    2 * modX p (lucasPoly P Q) ^ p - (P : ModRing p (lucasPoly P Q)) =
      (jacobiSym (P ^ 2 - 4 * Q) p : ModRing p (lucasPoly P Q)) *
        (2 * modX p (lucasPoly P Q) - (P : ModRing p (lucasPoly P Q))) := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hchar : CharP (ModRing p (lucasPoly P Q)) p := charP_modRing_lucasPoly p P Q
  let x := modX p (lucasPoly P Q)
  let ι := AdjoinRoot.of (modPoly p (lucasPoly P Q))
  let y := 2 * x - (P : ModRing p (lucasPoly P Q))
  have hy_p : y ^ p = 2 * x ^ p - (P : ModRing p (lucasPoly P Q)) := by
    have hy_eq : y = ι 2 * x - ι (P : ZMod p) := by
      dsimp only [y, ι]
      rw [map_ofNat, of_intCast_zmod]
    rw [hy_eq, sub_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card]
    dsimp only [ι]
    rw [map_ofNat, of_intCast_zmod]
  have hy_sq : y ^ 2 = ι ((P ^ 2 - 4 * Q : ℤ) : ZMod p) := by
    have hx2 : x ^ 2 = (P : ModRing p (lucasPoly P Q)) * x - (Q : ModRing p (lucasPoly P Q)) :=
      modX_lucasPoly_sq p P Q
    have hcast : ι ((P ^ 2 - 4 * Q : ℤ) : ZMod p) =
        (P : ModRing p (lucasPoly P Q)) ^ 2 - 4 * (Q : ModRing p (lucasPoly P Q)) := by
      rw [of_intCast_zmod]
      push_cast
      ring
    rw [hcast]
    dsimp only [y]
    linear_combination 4 * hx2
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp_div : p = 2 * (p / 2) + 1 := by
    obtain ⟨m, hm⟩ := hp_odd
    omega
  have hy_split : y ^ p = (y ^ 2) ^ (p / 2) * y := by
    rw [← pow_mul, ← pow_succ, ← hp_div]
  have hy_euler : y ^ p = (jacobiSym (P ^ 2 - 4 * Q) p : ModRing p (lucasPoly P Q)) * y := by
    rw [hy_split, hy_sq, ← map_pow, ← legendreSym.eq_pow p (P ^ 2 - 4 * Q),
      jacobiSym.legendreSym.to_jacobiSym, of_intCast_zmod]
  exact hy_p.symm.trans hy_euler

private lemma two_inv_mul_two_modRing {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (f : ℤ[X]) :
    AdjoinRoot.of (modPoly p f) (2 : ZMod p)⁻¹ * (2 : ModRing p f) = 1 := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  rw [← map_ofNat (AdjoinRoot.of (modPoly p f)) 2, ← map_mul, inv_mul_cancel₀ h20, map_one]

private lemma prime_ne_two_of_jacobiSym_eq_neg_one {p : ℕ} {D : ℤ}
    (hJ : jacobiSym D p = -1) : p ≠ 2 := by
  rintro rfl
  rw [jacobiSym.mod_left D 2, Nat.cast_ofNat] at hJ
  rcases (by omega : D % 2 = 0 ∨ D % 2 = 1) with h0 | h1
  · rw [h0] at hJ
    norm_num at hJ
  · rw [h1] at hJ
    norm_num at hJ

/-- For any prime `p` with `jacobiSym (P ^ 2 - 4 * Q) p = -1`, the root `x` of `lucasPoly P Q`
satisfies `x ^ (p + 1) = Q` in `ModRing p (lucasPoly P Q)`. -/
theorem modX_lucasPoly_pow_prime_add_one_of_jacobiSym_eq_neg_one {p : ℕ} (hp : p.Prime)
    {P Q : ℤ} (hJ : jacobiSym (P ^ 2 - 4 * Q) p = -1) :
    modX p (lucasPoly P Q) ^ (p + 1) = (Q : ModRing p (lucasPoly P Q)) := by
  have hp2 : p ≠ 2 := prime_ne_two_of_jacobiSym_eq_neg_one hJ
  have hfrob := modX_lucasPoly_pow_prime_of_odd hp hp2 P Q
  rw [hJ, Int.cast_neg, Int.cast_one] at hfrob
  have hsum : (2 : ModRing p (lucasPoly P Q)) *
      (modX p (lucasPoly P Q) ^ p + modX p (lucasPoly P Q) -
        (P : ModRing p (lucasPoly P Q))) = 0 := by
    linear_combination hfrob
  have hinv := two_inv_mul_two_modRing hp hp2 (lucasPoly P Q)
  have hxp : modX p (lucasPoly P Q) ^ p =
      (P : ModRing p (lucasPoly P Q)) - modX p (lucasPoly P Q) := by
    have h0 : modX p (lucasPoly P Q) ^ p + modX p (lucasPoly P Q) -
        (P : ModRing p (lucasPoly P Q)) = 0 := by
      calc
        modX p (lucasPoly P Q) ^ p + modX p (lucasPoly P Q) -
            (P : ModRing p (lucasPoly P Q))
            = (AdjoinRoot.of (modPoly p (lucasPoly P Q)) (2 : ZMod p)⁻¹ * 2) *
                (modX p (lucasPoly P Q) ^ p + modX p (lucasPoly P Q) -
                  (P : ModRing p (lucasPoly P Q))) := by rw [hinv, one_mul]
        _ = AdjoinRoot.of (modPoly p (lucasPoly P Q)) (2 : ZMod p)⁻¹ *
              (2 * (modX p (lucasPoly P Q) ^ p + modX p (lucasPoly P Q) -
                (P : ModRing p (lucasPoly P Q)))) := by ring
        _ = 0 := by rw [hsum, mul_zero]
    linear_combination h0
  calc
    modX p (lucasPoly P Q) ^ (p + 1)
        = modX p (lucasPoly P Q) ^ p * modX p (lucasPoly P Q) := by rw [pow_succ]
    _ = ((P : ModRing p (lucasPoly P Q)) - modX p (lucasPoly P Q)) *
          modX p (lucasPoly P Q) := by rw [hxp]
    _ = (P : ModRing p (lucasPoly P Q)) * modX p (lucasPoly P Q) -
          modX p (lucasPoly P Q) ^ 2 := by ring
    _ = (Q : ModRing p (lucasPoly P Q)) := by rw [modX_lucasPoly_sq]; ring

/-- For any odd prime `p` with `jacobiSym (P ^ 2 - 4 * Q) p = 1` and `(Q : ZMod p) ≠ 0`, the root
`x` of `lucasPoly P Q` satisfies `x ^ (p - 1) = 1` in `ModRing p (lucasPoly P Q)`. -/
theorem modX_lucasPoly_pow_prime_sub_one_of_jacobiSym_eq_one {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {P Q : ℤ} (hJ : jacobiSym (P ^ 2 - 4 * Q) p = 1)
    (hQ : (Q : ZMod p) ≠ 0) :
    modX p (lucasPoly P Q) ^ (p - 1) = 1 := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hfrob := modX_lucasPoly_pow_prime_of_odd hp hp2 P Q
  rw [hJ, Int.cast_one, one_mul] at hfrob
  have hdiff : (2 : ModRing p (lucasPoly P Q)) *
      (modX p (lucasPoly P Q) ^ p - modX p (lucasPoly P Q)) = 0 := by
    linear_combination hfrob
  have hinv2 := two_inv_mul_two_modRing hp hp2 (lucasPoly P Q)
  have hxp : modX p (lucasPoly P Q) ^ p = modX p (lucasPoly P Q) := by
    have h0 : modX p (lucasPoly P Q) ^ p - modX p (lucasPoly P Q) = 0 := by
      calc
        modX p (lucasPoly P Q) ^ p - modX p (lucasPoly P Q)
            = (AdjoinRoot.of (modPoly p (lucasPoly P Q)) (2 : ZMod p)⁻¹ * 2) *
                (modX p (lucasPoly P Q) ^ p - modX p (lucasPoly P Q)) := by rw [hinv2, one_mul]
        _ = AdjoinRoot.of (modPoly p (lucasPoly P Q)) (2 : ZMod p)⁻¹ *
              (2 * (modX p (lucasPoly P Q) ^ p - modX p (lucasPoly P Q))) := by ring
        _ = 0 := by rw [hdiff, mul_zero]
    exact sub_eq_zero.mp h0
  let xinv := ((P : ModRing p (lucasPoly P Q)) - modX p (lucasPoly P Q)) *
    AdjoinRoot.of (modPoly p (lucasPoly P Q)) (Q : ZMod p)⁻¹
  have hx_inv : modX p (lucasPoly P Q) * xinv = 1 := by
    calc
      modX p (lucasPoly P Q) * xinv
          = ((P : ModRing p (lucasPoly P Q)) * modX p (lucasPoly P Q) -
              modX p (lucasPoly P Q) ^ 2) *
              AdjoinRoot.of (modPoly p (lucasPoly P Q)) (Q : ZMod p)⁻¹ := by
            dsimp only [xinv]
            ring
      _ = (Q : ModRing p (lucasPoly P Q)) *
            AdjoinRoot.of (modPoly p (lucasPoly P Q)) (Q : ZMod p)⁻¹ := by
          rw [modX_lucasPoly_sq]
          ring
      _ = AdjoinRoot.of (modPoly p (lucasPoly P Q)) ((Q : ZMod p) * (Q : ZMod p)⁻¹) := by
          rw [← of_intCast_zmod, ← map_mul]
      _ = 1 := by rw [mul_inv_cancel₀ hQ, map_one]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  calc
    modX p (lucasPoly P Q) ^ (p - 1)
        = modX p (lucasPoly P Q) ^ (p - 1) * (modX p (lucasPoly P Q) * xinv) := by
          rw [hx_inv, mul_one]
    _ = modX p (lucasPoly P Q) ^ (p - 1 + 1) * xinv := by rw [pow_succ]; ring
    _ = modX p (lucasPoly P Q) ^ p * xinv := by rw [hp1]
    _ = modX p (lucasPoly P Q) * xinv := by rw [hxp]
    _ = 1 := hx_inv

/-- **Prime soundness of the Section 10 quadratic test**: every prime `n` with `jacobiSym 5 n = -1`
satisfies `n ≠ 2`, `n ≠ 5`, `n % 5 = 2 ∨ n % 5 = 3`, `IsEulerProbablePrime n (-4)`,
`modX n quadTestPoly ^ ((n + 1) / 2) = (jacobiSym (-1) n : ModRing n quadTestPoly)`, and
`modX n fibPoly ^ (n + 1) = -1`. -/
theorem quadraticTest_of_prime_of_jacobiSym_five_eq_neg_one {n : ℕ} (hn : n.Prime)
    (h5 : jacobiSym 5 n = -1) :
    n ≠ 2 ∧ n ≠ 5 ∧ (n % 5 = 2 ∨ n % 5 = 3) ∧
      IsEulerProbablePrime n (-4) ∧
      modX n quadTestPoly ^ ((n + 1) / 2) =
        (jacobiSym (-1) n : ModRing n quadTestPoly) ∧
      modX n fibPoly ^ (n + 1) = -1 := by
  have hn_fact : Fact n.Prime := ⟨hn⟩
  have hn2 : n ≠ 2 := prime_ne_two_of_jacobiSym_eq_neg_one h5
  have hn_odd : Odd n := hn.odd_of_ne_two hn2
  have hmod5 : n % 5 = 2 ∨ n % 5 = 3 :=
    (jacobiSym_five_eq_neg_one_iff_mod_five hn_odd).mp h5
  have hn5 : n ≠ 5 := by
    rintro rfl
    rcases hmod5 with h | h <;> norm_num at h
  have h2_ne_zero : (2 : ZMod n) ≠ 0 := by
    intro h0
    have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h0)
    exact hn2 ((Nat.prime_dvd_prime_iff_eq hn Nat.prime_two).mp hdvd)
  have hprob2 : Nat.ProbablePrime n 2 := by
    rw [Nat.probablePrime_iff_zmod_one n two_ne_zero, Nat.cast_ofNat]
    exact ZMod.pow_card_sub_one_eq_one h2_ne_zero
  have heuler : IsEulerProbablePrime n (-4) :=
    (isEulerProbablePrime_neg_four_iff_probablePrime_two hn_odd).mpr hprob2
  have hfib : modX n fibPoly ^ (n + 1) = -1 := by
    rw [fibPoly_eq_lucasPoly]
    have hdisc : jacobiSym ((1 : ℤ) ^ 2 - 4 * (-1)) n = -1 := by
      simpa using h5
    have hpow := modX_lucasPoly_pow_prime_add_one_of_jacobiSym_eq_neg_one hn hdisc
    simpa using hpow
  have hquad : modX n quadTestPoly ^ ((n + 1) / 2) =
      (jacobiSym (-1) n : ModRing n quadTestPoly) :=
    (modX_quadTestPoly_pow_eq_jacobi_iff hn_odd).mpr hfib
  exact ⟨hn2, hn5, hmod5, heuler, hquad, hfib⟩

/-- **Prime soundness of Section 10 by mod-`5` residue**: every odd prime `n` (`n ≠ 2`) with
`n % 5 = 2 ∨ n % 5 = 3` passes the Section 10 quadratic test. -/
theorem quadraticTest_of_prime_of_mod_five {n : ℕ} (hn : n.Prime) (hn2 : n ≠ 2)
    (hmod : n % 5 = 2 ∨ n % 5 = 3) :
    IsEulerProbablePrime n (-4) ∧
      modX n quadTestPoly ^ ((n + 1) / 2) =
        (jacobiSym (-1) n : ModRing n quadTestPoly) ∧
      modX n fibPoly ^ (n + 1) = -1 := by
  have hn_odd : Odd n := hn.odd_of_ne_two hn2
  have h5 : jacobiSym 5 n = -1 := (jacobiSym_five_eq_neg_one_iff_mod_five hn_odd).mpr hmod
  obtain ⟨-, -, -, heuler, hquad, hfib⟩ :=
    quadraticTest_of_prime_of_jacobiSym_five_eq_neg_one hn h5
  exact ⟨heuler, hquad, hfib⟩

/-- Concrete prime witness at `n = 7` (`7 % 5 = 2`, `jacobiSym (-1) 7 = -1`). -/
theorem prime_witness_seven :
    Nat.Prime 7 ∧ jacobiSym 5 7 = -1 ∧ jacobiSym (-1) 7 = -1 ∧
      IsEulerProbablePrime 7 (-4) ∧
      modX 7 quadTestPoly ^ 4 = -1 ∧
      modX 7 fibPoly ^ 8 = -1 ∧
      7 ∣ Nat.fib 8 ∧ (Nat.fib 7 : ZMod 7) = -1 := by
  have hp : Nat.Prime 7 := by decide
  have h5 : jacobiSym 5 7 = -1 := by norm_num
  have hm1 : jacobiSym (-1) 7 = -1 := by norm_num
  obtain ⟨-, -, -, heuler, hquad, hfib⟩ :=
    quadraticTest_of_prime_of_jacobiSym_five_eq_neg_one hp h5
  obtain ⟨hdvd, hfn⟩ := (modX_fibPoly_pow_eq_neg_one_iff_fib 7).mp hfib
  rw [hm1, Int.cast_neg, Int.cast_one] at hquad
  exact ⟨hp, h5, hm1, heuler, hquad, hfib, hdvd, hfn⟩

/-- Concrete prime witness at `n = 13` (`13 % 5 = 3`, `jacobiSym (-1) 13 = 1`). -/
theorem prime_witness_thirteen :
    Nat.Prime 13 ∧ jacobiSym 5 13 = -1 ∧ jacobiSym (-1) 13 = 1 ∧
      IsEulerProbablePrime 13 (-4) ∧
      modX 13 quadTestPoly ^ 7 = 1 ∧
      modX 13 fibPoly ^ 14 = -1 ∧
      13 ∣ Nat.fib 14 ∧ (Nat.fib 13 : ZMod 13) = -1 := by
  have hp : Nat.Prime 13 := by decide
  have h5 : jacobiSym 5 13 = -1 := by norm_num
  have hm1 : jacobiSym (-1) 13 = 1 := by norm_num
  obtain ⟨-, -, -, heuler, hquad, hfib⟩ :=
    quadraticTest_of_prime_of_jacobiSym_five_eq_neg_one hp h5
  obtain ⟨hdvd, hfn⟩ := (modX_fibPoly_pow_eq_neg_one_iff_fib 13).mp hfib
  rw [hm1, Int.cast_one] at hquad
  exact ⟨hp, h5, hm1, heuler, hquad, hfib, hdvd, hfn⟩

/-- **Composite separation witness at `n = 323 = 17 * 19`**: `323` is composite, satisfies
`jacobiSym 5 323 = -1` and `323 ∣ Nat.fib 324`, yet `(Nat.fib 323 : ZMod 323) = 1 ≠ -1`,
`modX 323 fibPoly ^ 324 ≠ -1`, `modX 323 quadTestPoly ^ 162 ≠ jacobiSym (-1) 323`, and
`¬ Nat.ProbablePrime 323 2`. -/
theorem composite_witness_323 :
    ¬ Nat.Prime 323 ∧ jacobiSym 5 323 = -1 ∧ 323 ∣ Nat.fib 324 ∧
      (Nat.fib 323 : ZMod 323) = 1 ∧ (Nat.fib 323 : ZMod 323) ≠ -1 ∧
      modX 323 fibPoly ^ 324 ≠ -1 ∧
      modX 323 quadTestPoly ^ ((323 + 1) / 2) ≠
        (jacobiSym (-1) 323 : ModRing 323 quadTestPoly) ∧
      ¬ Nat.ProbablePrime 323 2 := by
  have hnot_prime : ¬ Nat.Prime 323 := by
    rw [show 323 = 17 * 19 by norm_num]
    exact Nat.not_prime_mul (by decide) (by decide)
  have h5 : jacobiSym 5 323 = -1 := by norm_num
  have h17 : modX 17 fibPoly ^ 324 = 1 := by
    obtain ⟨-, -, -, -, -, hfib17⟩ :=
      quadraticTest_of_prime_of_jacobiSym_five_eq_neg_one (n := 17) (by decide) (by norm_num)
    calc
      modX 17 fibPoly ^ 324 = (modX 17 fibPoly ^ 18) ^ 18 := by rw [← pow_mul]
      _ = (-1) ^ 18 := by rw [hfib17]
      _ = 1 := by norm_num
  have h19 : modX 19 fibPoly ^ 324 = 1 := by
    have hpow19 := modX_lucasPoly_pow_prime_sub_one_of_jacobiSym_eq_one
      (p := 19) (P := 1) (Q := -1) (by decide) (by decide) (by norm_num) (by decide)
    rw [← fibPoly_eq_lucasPoly] at hpow19
    calc
      modX 19 fibPoly ^ 324 = (modX 19 fibPoly ^ 18) ^ 18 := by rw [← pow_mul]
      _ = 1 ^ 18 := by rw [hpow19]
      _ = 1 := one_pow 18
  have h323_one : modX 323 fibPoly ^ 324 = 1 := by
    have hcop : Nat.Coprime 17 19 := by decide
    have hcrt : modX (17 * 19) fibPoly ^ 324 = 1 := by
      apply (modRingChineseRemainder hcop fibPoly).injective
      rw [map_pow, modRingChineseRemainder_modX, map_one, Prod.ext_iff]
      exact ⟨h17, h19⟩
    have hmul : 17 * 19 = 323 := by norm_num
    rwa [hmul] at hcrt
  have hcoords :
      ofQuadCoords 323 1 (-1) (Nat.fib 324 : ZMod 323) (Nat.fib 323 : ZMod 323) =
        ofQuadCoords 323 1 (-1) 0 1 := by
    have hlhs := modX_lucasPoly_one_neg_one_pow_succ_eq_ofQuadCoords 323 323
    have h1 : modX 323 (lucasPoly 1 (-1)) ^ 324 = 1 := by
      rwa [← fibPoly_eq_lucasPoly]
    rw [← hlhs, h1, ofQuadCoords_zero_one]
  obtain ⟨hf324, hf323⟩ := ofQuadCoords_injective hcoords
  have hdvd324 : 323 ∣ Nat.fib 324 := (ZMod.natCast_eq_zero_iff _ _).mp hf324
  have hne_neg_one : (Nat.fib 323 : ZMod 323) ≠ -1 := by
    rw [hf323]
    intro h1m1
    have h20 : (2 : ZMod 323) = 0 := by linear_combination h1m1
    have hdvd2 : 323 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 323).mp (by simpa using h20)
    omega
  have hfib_ne : modX 323 fibPoly ^ 324 ≠ -1 := by
    rw [Ne, modX_fibPoly_pow_eq_neg_one_iff_fib]
    exact fun ⟨_, h⟩ ↦ hne_neg_one h
  have hquad_ne : modX 323 quadTestPoly ^ ((323 + 1) / 2) ≠
      (jacobiSym (-1) 323 : ModRing 323 quadTestPoly) := by
    rw [Ne, modX_quadTestPoly_pow_eq_jacobi_iff (by decide : Odd 323)]
    exact hfib_ne
  have hnot_prob2 : ¬ Nat.ProbablePrime 323 2 := by
    rw [Nat.probablePrime_iff_zmod_one 323 two_ne_zero, Nat.cast_ofNat]
    intro h2
    have hdvd19 : 19 ∣ 323 := ⟨17, by norm_num⟩
    have hcast := congrArg (ZMod.castHom hdvd19 (ZMod 19)) h2
    simp only [map_pow, map_ofNat, map_one] at hcast
    have hflt : (2 : ZMod 19) ^ 18 = 1 := by decide
    have hexp : (2 : ZMod 19) ^ 322 = (2 : ZMod 19) ^ 16 := by
      rw [show 322 = 18 * 17 + 16 by norm_num, pow_add, pow_mul, hflt, one_pow, one_mul]
    rw [hexp] at hcast
    have hne16 : (2 : ZMod 19) ^ 16 ≠ 1 := by decide
    exact hne16 hcast
  exact ⟨hnot_prime, h5, hdvd324, hf323, hne_neg_one, hfib_ne, hquad_ne, hnot_prob2⟩

/-- **Base-`2` Fermat pseudoprime rejection witness at `n = 1387 = 19 * 73`** (illustrating
Section 10, line 214): `1387` is a base-`2` Fermat pseudoprime with `jacobiSym 5 1387 = -1` (hence
passes `IsEulerProbablePrime 1387 (-4)`), yet fails `1387 ∣ Nat.fib 1388` and fails the quadratic
congruence `modX 1387 quadTestPoly ^ ((1387 + 1) / 2) = jacobiSym (-1) 1387`. -/
theorem composite_fermatPsp_witness_1387 :
    Nat.FermatPsp 1387 2 ∧ jacobiSym 5 1387 = -1 ∧ IsEulerProbablePrime 1387 (-4) ∧
      ¬ (1387 ∣ Nat.fib 1388) ∧
      modX 1387 quadTestPoly ^ ((1387 + 1) / 2) ≠
        (jacobiSym (-1) 1387 : ModRing 1387 quadTestPoly) := by
  have hnot_prime : ¬ Nat.Prime 1387 := by
    rw [show 1387 = 19 * 73 by norm_num]
    exact Nat.not_prime_mul (by decide) (by decide)
  have hcop : Nat.Coprime 19 73 := by decide
  have h2_19 : (2 : ZMod 19) ^ 1386 = 1 := by
    have hflt : (2 : ZMod 19) ^ 18 = 1 := by decide
    rw [show 1386 = 18 * 77 by norm_num, pow_mul, hflt, one_pow]
  have h2_73 : (2 : ZMod 73) ^ 1386 = 1 := by
    have h9 : (2 : ZMod 73) ^ 9 = 1 := by decide
    rw [show 1386 = 9 * 154 by norm_num, pow_mul, h9, one_pow]
  have hprob2 : Nat.ProbablePrime 1387 2 := by
    rw [Nat.probablePrime_iff_zmod_one 1387 two_ne_zero, Nat.cast_ofNat]
    have hcrt : (2 : ZMod (19 * 73)) ^ 1386 = 1 := by
      apply (ZMod.chineseRemainder hcop).injective
      rw [map_pow, map_ofNat, map_one]
      exact Prod.ext h2_19 h2_73
    have hmul : 19 * 73 = 1387 := by norm_num
    rwa [hmul] at hcrt
  have hpsp : Nat.FermatPsp 1387 2 := ⟨hprob2, hnot_prime, by decide⟩
  have h5 : jacobiSym 5 1387 = -1 := by norm_num
  have heuler : IsEulerProbablePrime 1387 (-4) :=
    (isEulerProbablePrime_neg_four_iff_probablePrime_two (by decide : Odd 1387)).mpr hprob2
  have hnot_fib : ¬ (1387 ∣ Nat.fib 1388) := by
    intro hdvd
    have hdvd19 : 19 ∣ Nat.fib 1388 := dvd_trans ⟨73, by norm_num⟩ hdvd
    have hf0 : (Nat.fib 1388 : ZMod 19) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd19
    have hpow19 := modX_lucasPoly_pow_prime_sub_one_of_jacobiSym_eq_one
      (p := 19) (P := 1) (Q := -1) (by decide) (by decide) (by norm_num) (by decide)
    have hx1388 : modX 19 (lucasPoly 1 (-1)) ^ 1388 = ofQuadCoords 19 1 (-1) 1 1 := by
      calc
        modX 19 (lucasPoly 1 (-1)) ^ 1388
            = (modX 19 (lucasPoly 1 (-1)) ^ 18) ^ 77 *
                modX 19 (lucasPoly 1 (-1)) ^ 2 := by
              rw [show 1388 = 18 * 77 + 2 by norm_num, pow_add, pow_mul]
        _ = modX 19 (lucasPoly 1 (-1)) ^ 2 := by rw [hpow19, one_pow, one_mul]
        _ = ofQuadCoords 19 1 (-1) 1 1 := by
            rw [modX_lucasPoly_sq, ofQuadCoords_def]
            simp [sub_neg_eq_add]
    have hexp : modX 19 (lucasPoly 1 (-1)) ^ 1388 =
        ofQuadCoords 19 1 (-1) 0 (Nat.fib 1387 : ZMod 19) := by
      have h := modX_lucasPoly_one_neg_one_pow_succ_eq_ofQuadCoords 19 1387
      rwa [hf0] at h
    have h01 : (0 : ZMod 19) = 1 := (ofQuadCoords_injective (hexp.symm.trans hx1388)).1
    have hne01 : (0 : ZMod 19) ≠ 1 := by decide
    exact hne01 h01
  have hquad_ne : modX 1387 quadTestPoly ^ ((1387 + 1) / 2) ≠
      (jacobiSym (-1) 1387 : ModRing 1387 quadTestPoly) := by
    rw [Ne, modX_quadTestPoly_pow_eq_jacobi_iff (by decide : Odd 1387),
      modX_fibPoly_pow_eq_neg_one_iff_fib]
    exact fun ⟨hdvd, _⟩ ↦ hnot_fib hdvd
  exact ⟨hpsp, h5, heuler, hnot_fib, hquad_ne⟩

end FibonacciAndSelfridge

/-! ### 5. Section 11 Weakness Witnesses for Fermat and Lucas Tests -/

section Section11WeaknessWitnesses

/-- **Section 11 Fermat test weakness witness (`n = 561`)**: `561` is composite (`1 < 561`), yet
passes the Fermat probable prime test `Nat.ProbablePrime 561 b` for every coprime base `b`. -/
theorem carmichael_561_fermat_weakness :
    ¬ Nat.Prime 561 ∧ 1 < 561 ∧ ∀ b, b.Coprime 561 → Nat.ProbablePrime 561 b :=
  ⟨Nat.isCarmichael_561.not_prime, lt_trans one_lt_two Nat.isCarmichael_561.two_lt,
    fun _ hb ↦ Nat.isCarmichael_561.probablePrime_of_coprime hb⟩

/-- In `ModRing n (lucasPoly 1 1)` (`X ^ 2 - X + 1`), the generator `x` has multiplicative order
dividing `6` (`x ^ 6 = 1`) for every modulus `n : ℕ`. -/
theorem modX_lucasPoly_one_one_pow_six (n : ℕ) :
    modX n (lucasPoly 1 1) ^ 6 = 1 := by
  have hx2 := modX_lucasPoly_sq n 1 1
  simp only [Int.cast_one, one_mul] at hx2
  have hx3 : modX n (lucasPoly 1 1) ^ 3 = -1 := by
    calc
      modX n (lucasPoly 1 1) ^ 3 = modX n (lucasPoly 1 1) * modX n (lucasPoly 1 1) ^ 2 := by ring
      _ = modX n (lucasPoly 1 1) * (modX n (lucasPoly 1 1) - 1) := by rw [hx2]
      _ = modX n (lucasPoly 1 1) ^ 2 - modX n (lucasPoly 1 1) := by ring
      _ = -1 := by rw [hx2]; ring
  calc
    modX n (lucasPoly 1 1) ^ 6 = (modX n (lucasPoly 1 1) ^ 3) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [hx3]
    _ = 1 := neg_one_sq

/-- For `(P, Q) = (1, 1)`, every index divisible by `6` satisfies `lucasU (1 : ℤ) 1 (6 * k) = 0`. -/
theorem lucasU_one_one_six_mul (k : ℕ) :
    LinearRecurrence.lucasU (1 : ℤ) 1 (6 * k) = 0 := by
  have h6 : LinearRecurrence.lucasU (1 : ℤ) 1 6 = 0 := by decide
  have hdvd := LinearRecurrence.lucasU_dvd_lucasU_mul (1 : ℤ) 1 6 k
  rwa [h6, zero_dvd_iff] at hdvd

/-- **Section 11 Lucas `(P = c, Q = 1)` weakness witness (`n = 35`, `c = 1`)**: `35 = 5 * 7` is an
odd composite exceeding `1` with `kroneckerSym (1 ^ 2 - 4) 35 = jacobiSym (1 ^ 2 - 4) 35 = -1`,
yet `lucasU (1 : ℤ) 1 36 = 0` (so `35` divides
`lucasU 1 1 (35 - kroneckerSym (1 ^ 2 - 4) 35).toNat`) and even the Frobenius power congruence
`modX 35 (lucasPoly 1 1) ^ 36 = 1` holds, while `35` is not a base-`2` Fermat probable prime. -/
theorem lucas_weakness_35_one :
    ¬ Nat.Prime 35 ∧ 1 < (35 : ℕ) ∧ Odd (35 : ℕ) ∧
      TauCeti.kroneckerSym (1 ^ 2 - 4) 35 = -1 ∧
      jacobiSym (1 ^ 2 - 4) 35 = -1 ∧
      0 ≤ (35 : ℤ) - TauCeti.kroneckerSym (1 ^ 2 - 4) 35 ∧
      (35 : ℤ) ∣
        LinearRecurrence.lucasU 1 1
          ((35 : ℤ) - TauCeti.kroneckerSym (1 ^ 2 - 4) 35).toNat ∧
      modX 35 (lucasPoly 1 1) ^ 36 = 1 ∧
      ¬ Nat.ProbablePrime 35 2 := by
  have hnot_prime : ¬ Nat.Prime 35 := by
    rw [show 35 = 5 * 7 by norm_num]
    exact Nat.not_prime_mul (by decide) (by decide)
  have hodd : Odd (35 : ℕ) := by decide
  have hjac : jacobiSym (1 ^ 2 - 4) 35 = -1 := by norm_num
  have hkron : TauCeti.kroneckerSym (1 ^ 2 - 4) 35 = -1 := by
    rw [show (35 : ℤ) = ((35 : ℕ) : ℤ) from rfl, TauCeti.kroneckerSym_eq_jacobiSym _ hodd]
    exact hjac
  have hnonneg : 0 ≤ (35 : ℤ) - TauCeti.kroneckerSym (1 ^ 2 - 4) 35 := by
    rw [hkron]
    norm_num
  have hdvd : (35 : ℤ) ∣
      LinearRecurrence.lucasU 1 1
        ((35 : ℤ) - TauCeti.kroneckerSym (1 ^ 2 - 4) 35).toNat := by
    have hidx : ((35 : ℤ) - TauCeti.kroneckerSym (1 ^ 2 - 4) 35).toNat = 6 * 6 := by
      rw [hkron]
      decide
    rw [hidx, lucasU_one_one_six_mul]
    exact dvd_zero 35
  have hfrob : modX 35 (lucasPoly 1 1) ^ 36 = 1 := by
    calc
      modX 35 (lucasPoly 1 1) ^ 36 = (modX 35 (lucasPoly 1 1) ^ 6) ^ 6 := by rw [← pow_mul]
      _ = 1 ^ 6 := by rw [modX_lucasPoly_one_one_pow_six]
      _ = 1 := one_pow 6
  have hnot_prob2 : ¬ Nat.ProbablePrime 35 2 := by
    rw [Nat.probablePrime_iff_zmod_one 35 two_ne_zero, Nat.cast_ofNat]
    intro h2
    have hdvd5 : 5 ∣ 35 := ⟨7, by norm_num⟩
    have hcast := congrArg (ZMod.castHom hdvd5 (ZMod 5)) h2
    simp only [map_pow, map_ofNat, map_one] at hcast
    have h4 : (2 : ZMod 5) ^ 4 = 1 := by decide
    have hexp : (2 : ZMod 5) ^ 34 = (2 : ZMod 5) ^ 2 := by
      rw [show 34 = 4 * 8 + 2 by norm_num, pow_add, pow_mul, h4, one_pow, one_mul]
    rw [hexp] at hcast
    exact absurd hcast (by decide)
  exact ⟨hnot_prime, by decide, hodd, hkron, hjac, hnonneg, hdvd, hfrob, hnot_prob2⟩

end Section11WeaknessWitnesses

end Papers.arxiv_2505_02167

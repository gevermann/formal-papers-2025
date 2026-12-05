module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Vega, Félix Hernández, "The
   Complete Weight Distribution of a Family of Irreducible Cyclic Codes of Dimension Two",
   arXiv:2506.11349, https://arxiv.org/abs/2506.11349, DOI:
   https://doi.org/10.1109/tit.2025.3639204. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2506_11349.NormFactorization

import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Explicit Factorizations of $X^{q+1} - c$ over $\mathbb{F}_8$, $\mathbb{F}_9$,
# and $\mathbb{F}_{11}$

Complete formalization of Example 1 from Vega and Hernández, verifying the
reducible and irreducible quadratic index sets and the complete factorizations into monic
irreducibles of $X^{q+1} - c$ for all $c \in \mathbb{F}_q^*$ over:

1. $\mathbb{F}_8 = \mathbb{F}_2(\alpha)$ with $\alpha^3 + \alpha + 1 = 0$ ($7$ factorizations of
   $X^9 + \alpha^{2j+1}$ for $0 \le j < 7$),
2. $\mathbb{F}_9 = \mathbb{F}_3(\alpha)$ with $\alpha^2 + \alpha + 2 = 0$ ($4$ factorizations of
   $X^{10} - \alpha^{2j}$ and $4$ factorizations of $X^{10} - \alpha^{2j+1}$ for $0 \le j < 4$),
3. $\mathbb{F}_{11} = \mathbb{Z}/11\mathbb{Z}$ with $\alpha = 2$ ($5$ factorizations of
   $X^{12} - \alpha^{2j}$ and $5$ factorizations of $X^{12} - \alpha^{2j+1}$ for $0 \le j < 5$).

## Main declarations

* `Papers.arxiv_2506_11349.F8`, `Papers.arxiv_2506_11349.α8`,
  `Papers.arxiv_2506_11349.isPrimitiveRoot_alpha8`,
  `Papers.arxiv_2506_11349.evenRedSet_F8`, `Papers.arxiv_2506_11349.evenIrredSet_F8`,
  `Papers.arxiv_2506_11349.example1A_factorization_1`,
  `Papers.arxiv_2506_11349.example1A_factorization_3`,
  `Papers.arxiv_2506_11349.example1A_factorization_5`,
  `Papers.arxiv_2506_11349.example1A_factorization_0`,
  `Papers.arxiv_2506_11349.example1A_factorization_2`,
  `Papers.arxiv_2506_11349.example1A_factorization_4`,
  `Papers.arxiv_2506_11349.example1A_factorization_6`, and
  `Papers.arxiv_2506_11349.example1A_factors_irreducible`.
* `Papers.arxiv_2506_11349.F9`, `Papers.arxiv_2506_11349.α9`,
  `Papers.arxiv_2506_11349.neg_one_eq_alpha9_pow_four`,
  `Papers.arxiv_2506_11349.isPrimitiveRoot_alpha9`,
  `Papers.arxiv_2506_11349.oddRedSetZero_F9`, `Papers.arxiv_2506_11349.oddRedSetOne_F9`,
  `Papers.arxiv_2506_11349.oddIrredSetZero_F9`, `Papers.arxiv_2506_11349.oddIrredSetOne_F9`,
  `Papers.arxiv_2506_11349.example1B_v0_factorization_0`,
  `Papers.arxiv_2506_11349.example1B_v0_factorization_2`,
  `Papers.arxiv_2506_11349.example1B_v0_factorization_4`,
  `Papers.arxiv_2506_11349.example1B_v0_factorization_6`,
  `Papers.arxiv_2506_11349.example1B_v1_factorization_1`,
  `Papers.arxiv_2506_11349.example1B_v1_factorization_3`,
  `Papers.arxiv_2506_11349.example1B_v1_factorization_5`,
  `Papers.arxiv_2506_11349.example1B_v1_factorization_7`, and
  `Papers.arxiv_2506_11349.example1B_factors_irreducible`.
* `Papers.arxiv_2506_11349.isPrimitiveRoot_two_F11`,
  `Papers.arxiv_2506_11349.neg_one_eq_two_pow_five_F11`,
  `Papers.arxiv_2506_11349.oddRedSetZero_F11`, `Papers.arxiv_2506_11349.oddRedSetOne_F11`,
  `Papers.arxiv_2506_11349.oddIrredSetZero_F11`, `Papers.arxiv_2506_11349.oddIrredSetOne_F11`,
  `Papers.arxiv_2506_11349.example1C_v0_factorization_0`,
  `Papers.arxiv_2506_11349.example1C_v0_factorization_2`,
  `Papers.arxiv_2506_11349.example1C_v0_factorization_4`,
  `Papers.arxiv_2506_11349.example1C_v0_factorization_6`,
  `Papers.arxiv_2506_11349.example1C_v0_factorization_8`,
  `Papers.arxiv_2506_11349.example1C_v1_factorization_1`,
  `Papers.arxiv_2506_11349.example1C_v1_factorization_3`,
  `Papers.arxiv_2506_11349.example1C_v1_factorization_5`,
  `Papers.arxiv_2506_11349.example1C_v1_factorization_7`,
  `Papers.arxiv_2506_11349.example1C_v1_factorization_9`, and
  `Papers.arxiv_2506_11349.example1C_factors_irreducible`.

## Source correspondence

* `GVegaIEEE25.tex`:
  - Example 1 (`\label{ejuno}`, lines 317–387): part (A) for $\mathbb{F}_8$ (lines 320–333),
    part (B) for $\mathbb{F}_9$ (lines 335–358), and part (C) for $\mathbb{F}_{11}$
    (lines 360–385).
-/

namespace Papers.arxiv_2506_11349

open Polynomial

public section

/-! ### Example 1(A): `𝔽_8 = 𝔽_2(α)` with `α^3 + α + 1 = 0` -/

/-- The defining irreducible polynomial `X^3 + X + 1` over `𝔽_2` for `𝔽_8`. -/
@[expose] noncomputable def f8Poly : (ZMod 2)[X] :=
  X ^ 3 + X + 1

private lemma f8Poly_deg_lt : (X + 1 : (ZMod 2)[X]).degree < (X ^ 3 : (ZMod 2)[X]).degree := by
  rw [degree_X_pow 3]
  exact (degree_add_le X 1).trans_lt
    (max_lt (degree_X_le.trans_lt (by decide)) (degree_C_le.trans_lt (by decide)))

private lemma f8Poly_monic : f8Poly.Monic := by
  rw [f8Poly, add_assoc]; exact (monic_X_pow 3).add_of_left f8Poly_deg_lt

private lemma f8Poly_natDegree : f8Poly.natDegree = 3 := by
  rw [f8Poly, add_assoc]
  exact (natDegree_add_eq_left_of_degree_lt f8Poly_deg_lt).trans (natDegree_X_pow 3)

private lemma f8Poly_ne_zero : f8Poly ≠ 0 := f8Poly_monic.ne_zero

/-- `X^3 + X + 1` is irreducible over `𝔽_2`. -/
theorem irreducible_f8Poly : Irreducible f8Poly := by
  rw [f8Poly_monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [f8Poly_natDegree]; decide) (by rw [f8Poly_natDegree]),
    Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  rw [mem_roots f8Poly_ne_zero, IsRoot, f8Poly, Polynomial.eval_add, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hr
  fin_cases r <;> revert hr <;> decide

/-- The finite field `𝔽_8 = 𝔽_2[X] / (X^3 + X + 1)`. -/
@[expose] def F8 : Type := AdjoinRoot f8Poly

instance : Fact (Irreducible f8Poly) := ⟨irreducible_f8Poly⟩
noncomputable instance : Field F8 := inferInstanceAs (Field (AdjoinRoot f8Poly))
noncomputable instance : Algebra (ZMod 2) F8 :=
  inferInstanceAs (Algebra (ZMod 2) (AdjoinRoot f8Poly))
noncomputable instance : DecidableEq F8 := Classical.decEq F8

/-- Coordinate equivalence `𝔽_8 ≃ (Fin 3 → 𝔽_2)` induced by the power basis of `α`. -/
noncomputable def equivF8 : F8 ≃ (Fin 3 → ZMod 2) :=
  (AdjoinRoot.powerBasis f8Poly_ne_zero).basis.equivFun.toEquiv.trans
    (Equiv.piCongrLeft' (fun _ ↦ ZMod 2)
      (finCongr ((AdjoinRoot.powerBasis_dim f8Poly_ne_zero).trans f8Poly_natDegree)))

noncomputable instance : Fintype F8 := by
  classical exact Fintype.ofEquiv (Fin 3 → ZMod 2) equivF8.symm

/-- `|𝔽_8| = 8`. -/
theorem card_F8 : Fintype.card F8 = 8 := by
  rw [Fintype.card_congr equivF8, Fintype.card_fun, ZMod.card, Fintype.card_fin]; decide

/-- The primitive root `α ∈ 𝔽_8` satisfying `α^3 + α + 1 = 0`. -/
@[expose] noncomputable def α8 : F8 := AdjoinRoot.root f8Poly

/-- `α^3 + α + 1 = 0` in `𝔽_8`. -/
theorem alpha8_cube_add_alpha8_add_one : α8 ^ 3 + α8 + 1 = 0 := by
  have h0 : aeval (AdjoinRoot.root f8Poly) f8Poly = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  change aeval α8 f8Poly = 0 at h0
  simpa [f8Poly] using h0

private lemma two_eq_zero_F8 : (2 : F8) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) F8) 2, show (2 : ZMod 2) = 0 by decide, map_zero]

private lemma alpha8_cube : α8 ^ 3 = α8 + 1 := by
  linear_combination alpha8_cube_add_alpha8_add_one - two_eq_zero_F8 * (α8 + 1)

private lemma alpha8_pow_four : α8 ^ 4 = α8 ^ 2 + α8 := by
  linear_combination α8 * alpha8_cube

private lemma alpha8_pow_five : α8 ^ 5 = α8 ^ 2 + α8 + 1 := by
  linear_combination α8 * alpha8_pow_four + alpha8_cube

private lemma alpha8_pow_six : α8 ^ 6 = α8 ^ 2 + 1 := by
  linear_combination α8 * alpha8_pow_five + alpha8_cube + two_eq_zero_F8 * α8

private lemma alpha8_pow_seven : α8 ^ 7 = 1 := by
  linear_combination α8 * alpha8_pow_six + alpha8_cube + two_eq_zero_F8 * α8

private lemma alpha8_ne_one : α8 ≠ 1 := by
  intro h1
  have h0 := alpha8_cube_add_alpha8_add_one
  rw [h1] at h0
  have h10 : (1 : F8) = 0 := by linear_combination h0 - two_eq_zero_F8
  exact one_ne_zero h10

/-- `α` is a primitive `7`-th root of unity in `𝔽_8`, so `⟨α⟩ = 𝔽_8^*`. -/
theorem isPrimitiveRoot_alpha8 : IsPrimitiveRoot α8 7 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨alpha8_pow_seven, fun l hl ↦ ?_⟩
  have hgcd : α8 ^ Nat.gcd l 7 = 1 := pow_gcd_eq_one.mpr ⟨hl, alpha8_pow_seven⟩
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp (Nat.gcd_dvd_right l 7) with h1 | h7
  · rw [h1, pow_one] at hgcd; exact absurd hgcd alpha8_ne_one
  · exact h7 ▸ Nat.gcd_dvd_left l 7

private lemma alpha8_pow_mod (n : ℕ) : α8 ^ (n % 7) = α8 ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 7, pow_add, pow_mul, alpha8_pow_seven, one_pow, one_mul]

private lemma alpha8_pow_eq_iff_mod (a b : ℕ) : α8 ^ a = α8 ^ b ↔ a % 7 = b % 7 := by
  rw [← alpha8_pow_mod a, ← alpha8_pow_mod b]
  exact ⟨fun h ↦ isPrimitiveRoot_alpha8.pow_inj (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) h, fun h ↦ by rw [h]⟩

/-- For `𝔽_8 = 𝔽_2(α)` with `α^3 + α + 1 = 0`, `R = {3, 0, 2}`. -/
theorem evenRedSet_F8 : evenRedSet α8 8 = {3, 0, 2} := by
  have hk0 : α8 ^ (0 + 1) + α8 ^ (8 - 1 - 0) = α8 ^ 3 := by
    linear_combination alpha8_pow_seven - alpha8_cube
  have hk1 : α8 ^ (1 + 1) + α8 ^ (8 - 1 - 1) = α8 ^ 0 := by
    linear_combination alpha8_pow_six + two_eq_zero_F8 * α8 ^ 2
  have hk2 : α8 ^ (2 + 1) + α8 ^ (8 - 1 - 2) = α8 ^ 2 := by
    linear_combination alpha8_cube + alpha8_pow_five + two_eq_zero_F8 * (α8 + 1)
  ext i
  simp only [mem_evenRedSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hi, k, hk, hik⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · rw [hk0, alpha8_pow_eq_iff_mod] at hik; omega
    · rw [hk1, alpha8_pow_eq_iff_mod] at hik; omega
    · rw [hk2, alpha8_pow_eq_iff_mod] at hik; omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨by decide, 0, by decide, hk0.symm⟩
    · exact ⟨by decide, 1, by decide, hk1.symm⟩
    · exact ⟨by decide, 2, by decide, hk2.symm⟩

/-- For `𝔽_8 = 𝔽_2(α)` with `α^3 + α + 1 = 0`, `I = {1, 4, 5, 6}`. -/
theorem evenIrredSet_F8 : evenIrredSet α8 8 = {1, 4, 5, 6} := by
  rw [evenIrredSet_def, evenRedSet_F8]; decide

private lemma factorization_F8_gen (j : ℕ) :
    X ^ 9 + C (α8 ^ ((2 * j + 1) % 7)) =
      (X + C (α8 ^ ((4 + j) % 7))) *
        (X ^ 2 + C (α8 ^ ((1 + j) % 7)) * X + C (α8 ^ ((2 * j + 1) % 7))) *
        (X ^ 2 + C (α8 ^ ((4 + j) % 7)) * X + C (α8 ^ ((2 * j + 1) % 7))) *
        (X ^ 2 + C (α8 ^ ((5 + j) % 7)) * X + C (α8 ^ ((2 * j + 1) % 7))) *
        (X ^ 2 + C (α8 ^ ((6 + j) % 7)) * X + C (α8 ^ ((2 * j + 1) % 7))) := by
  have hα : IsPrimitiveRoot α8 (Fintype.card F8 - 1) := by
    rw [card_F8]; exact isPrimitiveRoot_alpha8
  have h := factorization_X_pow_card_add_one_add_alpha_pow_even
    (F := F8) (hq := by rw [card_F8]; decide) hα j
  rw [card_F8, evenIrredSet_F8] at h
  simp only [show (8 : ℕ) + 1 = 9 by decide, show (8 : ℕ) / 2 = 4 by decide,
    Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton] at h
  simp only [alpha8_pow_mod, h, mul_assoc]

/-- Example 1(A), `j = 0`: complete factorization of `X^9 + α^1` over `𝔽_8`. -/
theorem example1A_factorization_1 :
    X ^ 9 + C (α8 ^ 1) =
      (X + C (α8 ^ 4)) * (X ^ 2 + C (α8 ^ 1) * X + C (α8 ^ 1)) *
        (X ^ 2 + C (α8 ^ 4) * X + C (α8 ^ 1)) * (X ^ 2 + C (α8 ^ 5) * X + C (α8 ^ 1)) *
        (X ^ 2 + C (α8 ^ 6) * X + C (α8 ^ 1)) := by
  simpa using factorization_F8_gen 0

/-- Example 1(A), `j = 1`: complete factorization of `X^9 + α^3` over `𝔽_8`. -/
theorem example1A_factorization_3 :
    X ^ 9 + C (α8 ^ 3) =
      (X + C (α8 ^ 5)) * (X ^ 2 + C (α8 ^ 2) * X + C (α8 ^ 3)) *
        (X ^ 2 + C (α8 ^ 5) * X + C (α8 ^ 3)) * (X ^ 2 + C (α8 ^ 6) * X + C (α8 ^ 3)) *
        (X ^ 2 + C (α8 ^ 0) * X + C (α8 ^ 3)) := by
  simpa using factorization_F8_gen 1

/-- Example 1(A), `j = 2`: complete factorization of `X^9 + α^5` over `𝔽_8`. -/
theorem example1A_factorization_5 :
    X ^ 9 + C (α8 ^ 5) =
      (X + C (α8 ^ 6)) * (X ^ 2 + C (α8 ^ 3) * X + C (α8 ^ 5)) *
        (X ^ 2 + C (α8 ^ 6) * X + C (α8 ^ 5)) * (X ^ 2 + C (α8 ^ 0) * X + C (α8 ^ 5)) *
        (X ^ 2 + C (α8 ^ 1) * X + C (α8 ^ 5)) := by
  simpa using factorization_F8_gen 2

/-- Example 1(A), `j = 3`: complete factorization of `X^9 + α^0` over `𝔽_8`. -/
theorem example1A_factorization_0 :
    X ^ 9 + C (α8 ^ 0) =
      (X + C (α8 ^ 0)) * (X ^ 2 + C (α8 ^ 4) * X + C (α8 ^ 0)) *
        (X ^ 2 + C (α8 ^ 0) * X + C (α8 ^ 0)) * (X ^ 2 + C (α8 ^ 1) * X + C (α8 ^ 0)) *
        (X ^ 2 + C (α8 ^ 2) * X + C (α8 ^ 0)) := by
  simpa using factorization_F8_gen 3

/-- Example 1(A), `j = 4`: complete factorization of `X^9 + α^2` over `𝔽_8`. -/
theorem example1A_factorization_2 :
    X ^ 9 + C (α8 ^ 2) =
      (X + C (α8 ^ 1)) * (X ^ 2 + C (α8 ^ 5) * X + C (α8 ^ 2)) *
        (X ^ 2 + C (α8 ^ 1) * X + C (α8 ^ 2)) * (X ^ 2 + C (α8 ^ 2) * X + C (α8 ^ 2)) *
        (X ^ 2 + C (α8 ^ 3) * X + C (α8 ^ 2)) := by
  simpa using factorization_F8_gen 4

/-- Example 1(A), `j = 5`: complete factorization of `X^9 + α^4` over `𝔽_8`. -/
theorem example1A_factorization_4 :
    X ^ 9 + C (α8 ^ 4) =
      (X + C (α8 ^ 2)) * (X ^ 2 + C (α8 ^ 6) * X + C (α8 ^ 4)) *
        (X ^ 2 + C (α8 ^ 2) * X + C (α8 ^ 4)) * (X ^ 2 + C (α8 ^ 3) * X + C (α8 ^ 4)) *
        (X ^ 2 + C (α8 ^ 4) * X + C (α8 ^ 4)) := by
  simpa using factorization_F8_gen 5

/-- Example 1(A), `j = 6`: complete factorization of `X^9 + α^6` over `𝔽_8`. -/
theorem example1A_factorization_6 :
    X ^ 9 + C (α8 ^ 6) =
      (X + C (α8 ^ 3)) * (X ^ 2 + C (α8 ^ 0) * X + C (α8 ^ 6)) *
        (X ^ 2 + C (α8 ^ 3) * X + C (α8 ^ 6)) * (X ^ 2 + C (α8 ^ 4) * X + C (α8 ^ 6)) *
        (X ^ 2 + C (α8 ^ 5) * X + C (α8 ^ 6)) := by
  simpa using factorization_F8_gen 6

/-- Every linear and quadratic factor appearing in Example 1(A) is irreducible over `𝔽_8`. -/
theorem example1A_factors_irreducible (j : ℕ) :
    Irreducible (X + C (α8 ^ ((4 + j) % 7)) : F8[X]) ∧
      ∀ i ∈ ({1, 4, 5, 6} : Finset ℕ),
        Irreducible (X ^ 2 + C (α8 ^ ((i + j) % 7)) * X + C (α8 ^ ((2 * j + 1) % 7)) : F8[X]) := by
  have hα : IsPrimitiveRoot α8 (Fintype.card F8 - 1) := by
    rw [card_F8]; exact isPrimitiveRoot_alpha8
  have hirr := irreducible_factors_even
    (F := F8) (hq := by rw [card_F8]; decide) hα j
  rw [card_F8, evenIrredSet_F8] at hirr
  simpa only [show (8 : ℕ) / 2 = 4 by decide, alpha8_pow_mod] using hirr

/-! ### Example 1(B): `𝔽_9 = 𝔽_3(α)` with `α^2 + α + 2 = 0` -/

/-- The defining irreducible polynomial `X^2 + X + 2` over `𝔽_3` for `𝔽_9`. -/
@[expose] noncomputable def f9Poly : (ZMod 3)[X] :=
  X ^ 2 + X + 2

private lemma f9Poly_deg_lt : (X + 2 : (ZMod 3)[X]).degree < (X ^ 2 : (ZMod 3)[X]).degree := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [degree_X_pow 2]
  exact (degree_add_le X 2).trans_lt
    (max_lt (degree_X_le.trans_lt (by decide)) (degree_C_le.trans_lt (by decide)))

private lemma f9Poly_monic : f9Poly.Monic := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [f9Poly, add_assoc]; exact (monic_X_pow 2).add_of_left f9Poly_deg_lt

private lemma f9Poly_natDegree : f9Poly.natDegree = 2 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [f9Poly, add_assoc]
  exact (natDegree_add_eq_left_of_degree_lt f9Poly_deg_lt).trans (natDegree_X_pow 2)

private lemma f9Poly_ne_zero : f9Poly ≠ 0 := f9Poly_monic.ne_zero

/-- `X^2 + X + 2` is irreducible over `𝔽_3`. -/
theorem irreducible_f9Poly : Irreducible f9Poly := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [f9Poly_monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [f9Poly_natDegree]) (by rw [f9Poly_natDegree]; decide),
    Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  rw [mem_roots f9Poly_ne_zero, IsRoot, f9Poly, Polynomial.eval_add, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat] at hr
  fin_cases r <;> revert hr <;> decide

/-- The finite field `𝔽_9 = 𝔽_3[X] / (X^2 + X + 2)`. -/
@[expose] def F9 : Type := AdjoinRoot f9Poly

instance : Fact (Irreducible f9Poly) := ⟨irreducible_f9Poly⟩
noncomputable instance : Field F9 :=
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  inferInstanceAs (Field (AdjoinRoot f9Poly))
noncomputable instance : Algebra (ZMod 3) F9 :=
  inferInstanceAs (Algebra (ZMod 3) (AdjoinRoot f9Poly))
noncomputable instance : DecidableEq F9 := Classical.decEq F9

/-- Coordinate equivalence `𝔽_9 ≃ (Fin 2 → 𝔽_3)` induced by the power basis of `α`. -/
noncomputable def equivF9 : F9 ≃ (Fin 2 → ZMod 3) :=
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  (AdjoinRoot.powerBasis f9Poly_ne_zero).basis.equivFun.toEquiv.trans
    (Equiv.piCongrLeft' (fun _ ↦ ZMod 3)
      (finCongr ((AdjoinRoot.powerBasis_dim f9Poly_ne_zero).trans f9Poly_natDegree)))

noncomputable instance : Fintype F9 := by
  classical exact Fintype.ofEquiv (Fin 2 → ZMod 3) equivF9.symm

/-- `|𝔽_9| = 9`. -/
theorem card_F9 : Fintype.card F9 = 9 := by
  rw [Fintype.card_congr equivF9, Fintype.card_fun, ZMod.card, Fintype.card_fin]; decide

/-- The primitive root `α ∈ 𝔽_9` satisfying `α^2 + α + 2 = 0`. -/
@[expose] noncomputable def α9 : F9 := AdjoinRoot.root f9Poly

/-- `α^2 + α + 2 = 0` in `𝔽_9`. -/
theorem alpha9_sq_add_alpha9_add_two : α9 ^ 2 + α9 + 2 = 0 := by
  have h0 : aeval (AdjoinRoot.root f9Poly) f9Poly = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  change aeval α9 f9Poly = 0 at h0
  simpa [f9Poly, map_ofNat] using h0

private lemma three_eq_zero_F9 : (3 : F9) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 3) F9) 3, show (3 : ZMod 3) = 0 by decide, map_zero]

private lemma alpha9_sq : α9 ^ 2 = 2 * α9 + 1 := by
  linear_combination alpha9_sq_add_alpha9_add_two - three_eq_zero_F9 * (α9 + 1)

private lemma alpha9_pow_three : α9 ^ 3 = 2 * α9 + 2 := by
  linear_combination α9 * alpha9_sq + 2 * alpha9_sq + three_eq_zero_F9 * α9

/-- `-1 = α^4` in `𝔽_9`. -/
theorem neg_one_eq_alpha9_pow_four : (-1 : F9) = α9 ^ 4 := by
  linear_combination -α9 * alpha9_pow_three - 2 * alpha9_sq - three_eq_zero_F9 * (2 * α9 + 1)

private lemma alpha9_pow_seven : α9 ^ 7 = α9 + 1 := by
  linear_combination -α9 ^ 3 * neg_one_eq_alpha9_pow_four - alpha9_pow_three -
    three_eq_zero_F9 * (α9 + 1)

private lemma alpha9_pow_eight : α9 ^ 8 = 1 := by
  linear_combination -(α9 ^ 4 - 1) * neg_one_eq_alpha9_pow_four

/-- `α` is a primitive `8`-th root of unity in `𝔽_9`, so `⟨α⟩ = 𝔽_9^*`. -/
theorem isPrimitiveRoot_alpha9 : IsPrimitiveRoot α9 8 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨alpha9_pow_eight, fun l hl ↦ ?_⟩
  have hgcd : α9 ^ Nat.gcd l 8 = 1 := pow_gcd_eq_one.mpr ⟨hl, alpha9_pow_eight⟩
  have hm1_ne_one : (-1 : F9) ≠ 1 := by
    intro h1
    have h10 : (1 : F9) = 0 := by linear_combination three_eq_zero_F9 + h1
    exact one_ne_zero h10
  have hdvd : Nat.gcd l 8 ∈ Nat.divisors 8 :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right l 8, by decide⟩
  rw [show Nat.divisors 8 = {1, 2, 4, 8} by decide] at hdvd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdvd
  rcases hdvd with h | h | h | h
  · rw [h, pow_one] at hgcd
    exact absurd (neg_one_eq_alpha9_pow_four.trans (by rw [hgcd, one_pow])) hm1_ne_one
  · rw [h] at hgcd
    have hp4 : α9 ^ 4 = 1 := by calc α9 ^ 4 = (α9 ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hgcd, one_pow]
    exact absurd (neg_one_eq_alpha9_pow_four.trans hp4) hm1_ne_one
  · rw [h] at hgcd; exact absurd (neg_one_eq_alpha9_pow_four.trans hgcd) hm1_ne_one
  · exact h ▸ Nat.gcd_dvd_left l 8

private lemma alpha9_pow_mod (n : ℕ) : α9 ^ (n % 8) = α9 ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 8, pow_add, pow_mul, alpha9_pow_eight, one_pow, one_mul]

private lemma alpha9_pow_eq_iff_mod (a b : ℕ) : α9 ^ a = α9 ^ b ↔ a % 8 = b % 8 := by
  rw [← alpha9_pow_mod a, ← alpha9_pow_mod b]
  exact ⟨fun h ↦ isPrimitiveRoot_alpha9.pow_inj (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) h, fun h ↦ by rw [h]⟩

/-- For `q = 9`, `δ = 0`. -/
theorem deltaOdd_nine : deltaOdd 9 = 0 := by decide

/-- For `𝔽_9 = 𝔽_3(α)` with `α^2 + α + 2 = 0`, `R_0 = {0, 2}`. -/
theorem oddRedSetZero_F9 : oddRedSetZero α9 9 = {0, 2} := by
  have hk0 : α9 ^ 0 + α9 ^ (9 - 1 - 0) = α9 ^ 4 := by
    linear_combination alpha9_pow_eight + neg_one_eq_alpha9_pow_four + three_eq_zero_F9
  have hk1 : α9 ^ 1 + α9 ^ (9 - 1 - 1) = α9 ^ 2 := by
    linear_combination alpha9_pow_seven - alpha9_sq
  ext i
  simp only [mem_oddRedSetZero, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hi, k, hk, m, hm, hmk, hmmod⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [hk0, alpha9_pow_eq_iff_mod] at hmk; omega
    · rw [hk1, alpha9_pow_eq_iff_mod] at hmk; omega
  · rintro (rfl | rfl)
    · exact ⟨by decide, 0, by decide, 4, by decide, hk0.symm, by decide⟩
    · exact ⟨by decide, 1, by decide, 2, by decide, hk1.symm, by decide⟩

/-- For `𝔽_9 = 𝔽_3(α)` with `α^2 + α + 2 = 0`, `R_1 = {3, 0}`. -/
theorem oddRedSetOne_F9 : oddRedSetOne α9 9 = {3, 0} := by
  have hk0 : α9 ^ (0 + 1) + α9 ^ (9 - 1 - 0) = α9 ^ 7 := by
    linear_combination alpha9_pow_eight - alpha9_pow_seven
  have hk1 : α9 ^ (1 + 1) + α9 ^ (9 - 1 - 1) = α9 ^ 4 := by
    linear_combination alpha9_sq + alpha9_pow_seven + neg_one_eq_alpha9_pow_four +
      three_eq_zero_F9 * (α9 + 1)
  ext i
  simp only [mem_oddRedSetOne, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hi, k, hk, m, hm, hmk, hmmod⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [hk0, alpha9_pow_eq_iff_mod] at hmk; omega
    · rw [hk1, alpha9_pow_eq_iff_mod] at hmk; omega
  · rintro (rfl | rfl)
    · exact ⟨by decide, 0, by decide, 7, by decide, hk0.symm, by decide⟩
    · exact ⟨by decide, 1, by decide, 4, by decide, hk1.symm, by decide⟩

/-- For `𝔽_9 = 𝔽_3(α)` with `α^2 + α + 2 = 0`, `I_0 = {1, 3}`. -/
theorem oddIrredSetZero_F9 : oddIrredSetZero α9 9 = {1, 3} := by
  rw [oddIrredSetZero_def, oddRedSetZero_F9]; decide

/-- For `𝔽_9 = 𝔽_3(α)` with `α^2 + α + 2 = 0`, `I_1 = {1, 2}`. -/
theorem oddIrredSetOne_F9 : oddIrredSetOne α9 9 = {1, 2} := by
  rw [oddIrredSetOne_def, oddRedSetOne_F9]; decide

private lemma neg_alpha9_pow (n : ℕ) : -(α9 ^ n) = α9 ^ ((n + 4) % 8) := by
  rw [alpha9_pow_mod, pow_add, ← neg_one_eq_alpha9_pow_four]; ring

private lemma swap_last_6 {R : Type*} [CommSemiring R] (a b c d e f : R) :
    a * b * c * d * e * f = a * b * c * d * f * e := by
  rw [mul_assoc (a * b * c * d), mul_comm e f, ← mul_assoc]

private lemma swap_pairs_5 {R : Type*} [CommSemiring R] (a b c d e : R) :
    a * b * c * d * e = a * c * b * e * d := by
  calc a * b * c * d * e = a * (b * c) * (d * e) := by simp only [mul_assoc]
    _ = a * (c * b) * (e * d) := by rw [mul_comm b c, mul_comm d e]
    _ = a * c * b * e * d := by simp only [mul_assoc]

private lemma swap_pairs_6 {R : Type*} [CommSemiring R] (a b c d e f : R) :
    a * b * c * d * e * f = a * b * d * c * f * e := by
  calc a * b * c * d * e * f = (a * b) * (c * d) * (e * f) := by simp only [mul_assoc]
    _ = (a * b) * (d * c) * (f * e) := by rw [mul_comm c d, mul_comm e f]
    _ = a * b * d * c * f * e := by simp only [mul_assoc]

private lemma swap_three_pairs_6 {R : Type*} [CommSemiring R] (a b c d e f : R) :
    a * b * c * d * e * f = b * a * d * c * f * e := by
  calc a * b * c * d * e * f = (a * b) * (c * d) * (e * f) := by simp only [mul_assoc]
    _ = (b * a) * (d * c) * (f * e) := by rw [mul_comm a b, mul_comm c d, mul_comm e f]
    _ = b * a * d * c * f * e := by simp only [mul_assoc]

private lemma factorization_F9_v0_gen (j : ℕ) :
    X ^ 10 - C (α9 ^ ((2 * j) % 8)) =
      (X + C (α9 ^ (j % 8))) * (X + C (α9 ^ ((j + 4) % 8))) *
        (X ^ 2 + C (α9 ^ ((1 + j) % 8)) * X + C (α9 ^ ((2 * j) % 8))) *
        (X ^ 2 + C (α9 ^ ((5 + j) % 8)) * X + C (α9 ^ ((2 * j) % 8))) *
        (X ^ 2 + C (α9 ^ ((3 + j) % 8)) * X + C (α9 ^ ((2 * j) % 8))) *
        (X ^ 2 + C (α9 ^ ((7 + j) % 8)) * X + C (α9 ^ ((2 * j) % 8))) := by
  have hα : IsPrimitiveRoot α9 (Fintype.card F9 - 1) := by
    rw [card_F9]; exact isPrimitiveRoot_alpha9
  have h := factorization_X_pow_card_add_one_sub_alpha_pow_odd
    (F := F9) (hq := by rw [card_F9]; decide) hα j (v := 0) (by decide)
  rw [card_F9, deltaOdd_nine] at h
  simp only [↓reduceIte, oddIrredSetZero_F9, etaPoly_zero,
    muPoly_of_ne_one α9 (by decide : (0 : ℕ) ≠ 1), show (9 : ℕ) + 1 = 10 by decide, add_zero,
    mul_one, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.prod_insert, Finset.prod_singleton] at h
  rw [alpha9_pow_mod (2 * j), h]
  simp only [sub_eq_add_neg, ← neg_mul, ← map_neg, neg_alpha9_pow, alpha9_pow_mod,
    show 1 + j + 4 = 5 + j by omega, show 3 + j + 4 = 7 + j by omega, mul_assoc]

/-- Example 1(B), `v = 0, j = 0`: complete factorization of `X^{10} - α^0` over `𝔽_9`. -/
theorem example1B_v0_factorization_0 :
    X ^ 10 - C (α9 ^ 0) =
      (X + C (α9 ^ 0)) * (X + C (α9 ^ 4)) *
        (X ^ 2 + C (α9 ^ 1) * X + C (α9 ^ 0)) * (X ^ 2 + C (α9 ^ 5) * X + C (α9 ^ 0)) *
        (X ^ 2 + C (α9 ^ 3) * X + C (α9 ^ 0)) * (X ^ 2 + C (α9 ^ 7) * X + C (α9 ^ 0)) := by
  simpa using factorization_F9_v0_gen 0

/-- Example 1(B), `v = 0, j = 1`: complete factorization of `X^{10} - α^2` over `𝔽_9`. -/
theorem example1B_v0_factorization_2 :
    X ^ 10 - C (α9 ^ 2) =
      (X + C (α9 ^ 1)) * (X + C (α9 ^ 5)) *
        (X ^ 2 + C (α9 ^ 2) * X + C (α9 ^ 2)) * (X ^ 2 + C (α9 ^ 6) * X + C (α9 ^ 2)) *
        (X ^ 2 + C (α9 ^ 0) * X + C (α9 ^ 2)) * (X ^ 2 + C (α9 ^ 4) * X + C (α9 ^ 2)) := by
  have h := factorization_F9_v0_gen 1
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod] at h
  exact h.trans (swap_last_6 _ _ _ _ _ _)

/-- Example 1(B), `v = 0, j = 2`: complete factorization of `X^{10} - α^4` over `𝔽_9`. -/
theorem example1B_v0_factorization_4 :
    X ^ 10 - C (α9 ^ 4) =
      (X + C (α9 ^ 2)) * (X + C (α9 ^ 6)) *
        (X ^ 2 + C (α9 ^ 3) * X + C (α9 ^ 4)) * (X ^ 2 + C (α9 ^ 7) * X + C (α9 ^ 4)) *
        (X ^ 2 + C (α9 ^ 1) * X + C (α9 ^ 4)) * (X ^ 2 + C (α9 ^ 5) * X + C (α9 ^ 4)) := by
  have h := factorization_F9_v0_gen 2
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod] at h
  exact h.trans (swap_last_6 _ _ _ _ _ _)

/-- Example 1(B), `v = 0, j = 3`: complete factorization of `X^{10} - α^6` over `𝔽_9`. -/
theorem example1B_v0_factorization_6 :
    X ^ 10 - C (α9 ^ 6) =
      (X + C (α9 ^ 3)) * (X + C (α9 ^ 7)) *
        (X ^ 2 + C (α9 ^ 0) * X + C (α9 ^ 6)) * (X ^ 2 + C (α9 ^ 4) * X + C (α9 ^ 6)) *
        (X ^ 2 + C (α9 ^ 2) * X + C (α9 ^ 6)) * (X ^ 2 + C (α9 ^ 6) * X + C (α9 ^ 6)) := by
  have h := factorization_F9_v0_gen 3
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod] at h
  exact h.trans (swap_pairs_6 _ _ _ _ _ _)

private lemma factorization_F9_v1_gen (j : ℕ) :
    X ^ 10 - C (α9 ^ ((2 * j + 1) % 8)) =
      (X ^ 2 + C (α9 ^ ((2 * j + 1) % 8))) *
        (X ^ 2 + C (α9 ^ ((1 + j) % 8)) * X + C (α9 ^ ((2 * j + 1) % 8))) *
        (X ^ 2 + C (α9 ^ ((5 + j) % 8)) * X + C (α9 ^ ((2 * j + 1) % 8))) *
        (X ^ 2 + C (α9 ^ ((2 + j) % 8)) * X + C (α9 ^ ((2 * j + 1) % 8))) *
        (X ^ 2 + C (α9 ^ ((6 + j) % 8)) * X + C (α9 ^ ((2 * j + 1) % 8))) := by
  have hα : IsPrimitiveRoot α9 (Fintype.card F9 - 1) := by
    rw [card_F9]; exact isPrimitiveRoot_alpha9
  have h := factorization_X_pow_card_add_one_sub_alpha_pow_odd
    (F := F9) (hq := by rw [card_F9]; decide) hα j (v := 1) (by decide)
  rw [card_F9, deltaOdd_nine] at h
  simp only [Nat.one_ne_zero, zero_ne_one, ↓reduceIte, oddIrredSetOne_F9,
    etaPoly_of_ne_zero α9 (by decide : (1 : ℕ) ≠ 0), muPoly_one,
    show (9 : ℕ) + 1 = 10 by decide, one_mul, Finset.mem_singleton,
    OfNat.one_ne_ofNat, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton] at h
  rw [alpha9_pow_mod (2 * j + 1), h]
  simp only [sub_eq_add_neg, ← neg_mul, ← map_neg, neg_alpha9_pow, alpha9_pow_mod,
    show 1 + j + 4 = 5 + j by omega, show 2 + j + 4 = 6 + j by omega, mul_assoc]

/-- Example 1(B), `v = 1, j = 0`: complete factorization of `X^{10} - α^1` over `𝔽_9`. -/
theorem example1B_v1_factorization_1 :
    X ^ 10 - C (α9 ^ 1) =
      (X ^ 2 + C (α9 ^ 1)) *
        (X ^ 2 + C (α9 ^ 1) * X + C (α9 ^ 1)) * (X ^ 2 + C (α9 ^ 5) * X + C (α9 ^ 1)) *
        (X ^ 2 + C (α9 ^ 2) * X + C (α9 ^ 1)) * (X ^ 2 + C (α9 ^ 6) * X + C (α9 ^ 1)) := by
  simpa using factorization_F9_v1_gen 0

/-- Example 1(B), `v = 1, j = 1`: complete factorization of `X^{10} - α^3` over `𝔽_9`. -/
theorem example1B_v1_factorization_3 :
    X ^ 10 - C (α9 ^ 3) =
      (X ^ 2 + C (α9 ^ 3)) *
        (X ^ 2 + C (α9 ^ 2) * X + C (α9 ^ 3)) * (X ^ 2 + C (α9 ^ 6) * X + C (α9 ^ 3)) *
        (X ^ 2 + C (α9 ^ 3) * X + C (α9 ^ 3)) * (X ^ 2 + C (α9 ^ 7) * X + C (α9 ^ 3)) := by
  simpa using factorization_F9_v1_gen 1

/-- Example 1(B), `v = 1, j = 2`: complete factorization of `X^{10} - α^5` over `𝔽_9`. -/
theorem example1B_v1_factorization_5 :
    X ^ 10 - C (α9 ^ 5) =
      (X ^ 2 + C (α9 ^ 5)) *
        (X ^ 2 + C (α9 ^ 3) * X + C (α9 ^ 5)) * (X ^ 2 + C (α9 ^ 7) * X + C (α9 ^ 5)) *
        (X ^ 2 + C (α9 ^ 0) * X + C (α9 ^ 5)) * (X ^ 2 + C (α9 ^ 4) * X + C (α9 ^ 5)) := by
  have h := factorization_F9_v1_gen 2
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod] at h
  rw [h, mul_assoc _ (X ^ 2 + C (α9 ^ 4) * X + C (α9 ^ 5)),
    mul_comm (X ^ 2 + C (α9 ^ 4) * X + C (α9 ^ 5)), ← mul_assoc]

/-- Example 1(B), `v = 1, j = 3`: complete factorization of `X^{10} - α^7` over `𝔽_9`. -/
theorem example1B_v1_factorization_7 :
    X ^ 10 - C (α9 ^ 7) =
      (X ^ 2 + C (α9 ^ 7)) *
        (X ^ 2 + C (α9 ^ 0) * X + C (α9 ^ 7)) * (X ^ 2 + C (α9 ^ 4) * X + C (α9 ^ 7)) *
        (X ^ 2 + C (α9 ^ 1) * X + C (α9 ^ 7)) * (X ^ 2 + C (α9 ^ 5) * X + C (α9 ^ 7)) := by
  have h := factorization_F9_v1_gen 3
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod] at h
  exact h.trans (swap_pairs_5 _ _ _ _ _)

/-- Every non-unit factor appearing in Example 1(B) (`v = 0` and `v = 1`) is irreducible over
`𝔽_9`. -/
theorem example1B_factors_irreducible (j : ℕ) :
    (Irreducible (X + C (α9 ^ (j % 8)) : F9[X]) ∧
      Irreducible (X + C (α9 ^ ((j + 4) % 8)) : F9[X]) ∧
      ∀ i ∈ ({1, 3} : Finset ℕ),
        Irreducible (X ^ 2 + C (α9 ^ ((i + j) % 8)) * X + C (α9 ^ ((2 * j) % 8)) : F9[X]) ∧
        Irreducible
          (X ^ 2 + C (α9 ^ ((i + j + 4) % 8)) * X + C (α9 ^ ((2 * j) % 8)) : F9[X])) ∧
    (Irreducible (X ^ 2 + C (α9 ^ ((2 * j + 1) % 8)) : F9[X]) ∧
      ∀ i ∈ ({1, 2} : Finset ℕ),
        Irreducible (X ^ 2 + C (α9 ^ ((i + j) % 8)) * X + C (α9 ^ ((2 * j + 1) % 8)) : F9[X]) ∧
        Irreducible
          (X ^ 2 + C (α9 ^ ((i + j + 4) % 8)) * X + C (α9 ^ ((2 * j + 1) % 8)) : F9[X])) := by
  have hα : IsPrimitiveRoot α9 (Fintype.card F9 - 1) := by
    rw [card_F9]; exact isPrimitiveRoot_alpha9
  have h0 := irreducible_factors_odd (F := F9) (hq := by rw [card_F9]; decide) hα j
    (v := 0) (by decide)
  have h1 := irreducible_factors_odd (F := F9) (hq := by rw [card_F9]; decide) hα j
    (v := 1) (by decide)
  rw [card_F9, deltaOdd_nine, oddIrredSetZero_F9] at h0
  rw [card_F9, deltaOdd_nine, oddIrredSetOne_F9] at h1
  simp only [↓reduceIte, Nat.one_ne_zero, zero_ne_one, add_zero, sub_eq_add_neg, ← neg_mul,
    ← map_neg, neg_alpha9_pow, alpha9_pow_mod] at h0 h1 ⊢
  exact ⟨⟨(h0.1 trivial).1, (h0.1 trivial).2, h0.2.2⟩, ⟨h1.2.1 trivial, h1.2.2⟩⟩

/-! ### Example 1(C): `𝔽_{11} = ℤ/11ℤ` with `α = 2` -/

/-- `α = 2` is a primitive `10`-th root of unity in `𝔽_{11} = ℤ/11ℤ`, so `⟨2⟩ = 𝔽_{11}^*`. -/
theorem isPrimitiveRoot_two_F11 : IsPrimitiveRoot (2 : ZMod 11) 10 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by decide, fun l hl ↦ ?_⟩
  have hgcd : (2 : ZMod 11) ^ Nat.gcd l 10 = 1 := pow_gcd_eq_one.mpr ⟨hl, by decide⟩
  have hdvd : Nat.gcd l 10 ∈ Nat.divisors 10 :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right l 10, by decide⟩
  rw [show Nat.divisors 10 = {1, 2, 5, 10} by decide] at hdvd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdvd
  rcases hdvd with h | h | h | h
  · rw [h] at hgcd; exact absurd hgcd (by decide)
  · rw [h] at hgcd; exact absurd hgcd (by decide)
  · rw [h] at hgcd; exact absurd hgcd (by decide)
  · exact h ▸ Nat.gcd_dvd_left l 10

/-- `-1 = 2^5` in `𝔽_{11}`. -/
theorem neg_one_eq_two_pow_five_F11 : (-1 : ZMod 11) = (2 : ZMod 11) ^ 5 := by decide

/-- For `q = 11`, `δ = 1`. -/
theorem deltaOdd_eleven : deltaOdd 11 = 1 := by decide

/-- For `(q, α) = (11, 2)`, `R_0 = {1, 3, 2}`. -/
theorem oddRedSetZero_F11 : oddRedSetZero (2 : ZMod 11) 11 = {1, 3, 2} := by decide

/-- For `(q, α) = (11, 2)`, `R_1 = {3, 0}`. -/
theorem oddRedSetOne_F11 : oddRedSetOne (2 : ZMod 11) 11 = {3, 0} := by decide

/-- For `(q, α) = (11, 2)`, `I_0 = {0, 4}`. -/
theorem oddIrredSetZero_F11 : oddIrredSetZero (2 : ZMod 11) 11 = {0, 4} := by decide

/-- For `(q, α) = (11, 2)`, `I_1 = {1, 2, 4}`. -/
theorem oddIrredSetOne_F11 : oddIrredSetOne (2 : ZMod 11) 11 = {1, 2, 4} := by decide

private lemma two_pow_mod_F11 (n : ℕ) : (2 : ZMod 11) ^ (n % 10) = (2 : ZMod 11) ^ n := by
  conv_rhs =>
    rw [← Nat.div_add_mod n 10, pow_add, pow_mul,
      show (2 : ZMod 11) ^ 10 = 1 by decide, one_pow, one_mul]

private lemma neg_two_pow_F11 (n : ℕ) : -((2 : ZMod 11) ^ n) = (2 : ZMod 11) ^ ((n + 5) % 10) := by
  rw [two_pow_mod_F11, pow_add, ← neg_one_eq_two_pow_five_F11]; ring

private lemma swap_last_7 {R : Type*} [CommSemiring R] (a b c d e f g : R) :
    a * b * c * d * e * f * g = a * b * c * d * e * g * f := by
  rw [mul_assoc (a * b * c * d * e), mul_comm f g, ← mul_assoc]

private lemma factorization_F11_v0_gen (j : ℕ) :
    X ^ 12 - C ((2 : ZMod 11) ^ ((2 * j) % 10)) =
      (X + C ((2 : ZMod 11) ^ (j % 10))) * (X + C ((2 : ZMod 11) ^ ((j + 5) % 10))) *
        (X ^ 2 + C ((2 : ZMod 11) ^ ((2 * j) % 10))) *
        (X ^ 2 + C ((2 : ZMod 11) ^ (j % 10)) * X + C ((2 : ZMod 11) ^ ((2 * j) % 10))) *
        (X ^ 2 + C ((2 : ZMod 11) ^ ((5 + j) % 10)) * X + C ((2 : ZMod 11) ^ ((2 * j) % 10))) *
        (X ^ 2 + C ((2 : ZMod 11) ^ ((4 + j) % 10)) * X + C ((2 : ZMod 11) ^ ((2 * j) % 10))) *
        (X ^ 2 + C ((2 : ZMod 11) ^ ((9 + j) % 10)) * X + C ((2 : ZMod 11) ^ ((2 * j) % 10))) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hα : IsPrimitiveRoot (2 : ZMod 11) (Fintype.card (ZMod 11) - 1) := by
    rw [ZMod.card]; exact isPrimitiveRoot_two_F11
  have h := factorization_X_pow_card_add_one_sub_alpha_pow_odd
    (F := ZMod 11) (hq := by rw [ZMod.card]; decide) hα j (v := 0) (by decide)
  rw [ZMod.card, deltaOdd_eleven] at h
  simp only [↓reduceIte, one_ne_zero, oddIrredSetZero_F11, etaPoly_zero, muPoly_one,
    show (11 : ℕ) + 1 = 12 by decide, add_zero, Finset.mem_singleton, Nat.reduceEqDiff,
    not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, zero_add] at h
  rw [two_pow_mod_F11 (2 * j), h]
  simp only [sub_eq_add_neg, ← neg_mul, ← map_neg, neg_two_pow_F11, two_pow_mod_F11,
    show 4 + j + 5 = 9 + j by omega, Nat.add_comm j 5, mul_assoc]

/-- Example 1(C), `v = 0, j = 0`: complete factorization of `X^{12} - α^0` over `𝔽_{11}`. -/
theorem example1C_v0_factorization_0 :
    X ^ 12 - C ((2 : ZMod 11) ^ 0) =
      (X + C ((2 : ZMod 11) ^ 0)) * (X + C ((2 : ZMod 11) ^ 5)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 0)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 0) * X + C ((2 : ZMod 11) ^ 0)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 5) * X + C ((2 : ZMod 11) ^ 0)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 4) * X + C ((2 : ZMod 11) ^ 0)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 9) * X + C ((2 : ZMod 11) ^ 0)) := by
  simpa using factorization_F11_v0_gen 0

/-- Example 1(C), `v = 0, j = 1`: complete factorization of `X^{12} - α^2` over `𝔽_{11}`. -/
theorem example1C_v0_factorization_2 :
    X ^ 12 - C ((2 : ZMod 11) ^ 2) =
      (X + C ((2 : ZMod 11) ^ 1)) * (X + C ((2 : ZMod 11) ^ 6)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 2)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 1) * X + C ((2 : ZMod 11) ^ 2)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 6) * X + C ((2 : ZMod 11) ^ 2)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 0) * X + C ((2 : ZMod 11) ^ 2)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 5) * X + C ((2 : ZMod 11) ^ 2)) := by
  have h := factorization_F11_v0_gen 1
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod] at h
  exact h.trans (swap_last_7 _ _ _ _ _ _ _)

/-- Example 1(C), `v = 0, j = 2`: complete factorization of `X^{12} - α^4` over `𝔽_{11}`. -/
theorem example1C_v0_factorization_4 :
    X ^ 12 - C ((2 : ZMod 11) ^ 4) =
      (X + C ((2 : ZMod 11) ^ 2)) * (X + C ((2 : ZMod 11) ^ 7)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 4)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 2) * X + C ((2 : ZMod 11) ^ 4)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 7) * X + C ((2 : ZMod 11) ^ 4)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 1) * X + C ((2 : ZMod 11) ^ 4)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 6) * X + C ((2 : ZMod 11) ^ 4)) := by
  have h := factorization_F11_v0_gen 2
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod] at h
  exact h.trans (swap_last_7 _ _ _ _ _ _ _)

/-- Example 1(C), `v = 0, j = 3`: complete factorization of `X^{12} - α^6` over `𝔽_{11}`. -/
theorem example1C_v0_factorization_6 :
    X ^ 12 - C ((2 : ZMod 11) ^ 6) =
      (X + C ((2 : ZMod 11) ^ 3)) * (X + C ((2 : ZMod 11) ^ 8)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 6)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 3) * X + C ((2 : ZMod 11) ^ 6)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 8) * X + C ((2 : ZMod 11) ^ 6)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 2) * X + C ((2 : ZMod 11) ^ 6)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 7) * X + C ((2 : ZMod 11) ^ 6)) := by
  have h := factorization_F11_v0_gen 3
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod] at h
  exact h.trans (swap_last_7 _ _ _ _ _ _ _)

/-- Example 1(C), `v = 0, j = 4`: complete factorization of `X^{12} - α^8` over `𝔽_{11}`. -/
theorem example1C_v0_factorization_8 :
    X ^ 12 - C ((2 : ZMod 11) ^ 8) =
      (X + C ((2 : ZMod 11) ^ 4)) * (X + C ((2 : ZMod 11) ^ 9)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 8)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 4) * X + C ((2 : ZMod 11) ^ 8)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 9) * X + C ((2 : ZMod 11) ^ 8)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 3) * X + C ((2 : ZMod 11) ^ 8)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 8) * X + C ((2 : ZMod 11) ^ 8)) := by
  have h := factorization_F11_v0_gen 4
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod] at h
  exact h.trans (swap_last_7 _ _ _ _ _ _ _)

private lemma factorization_F11_v1_gen (j : ℕ) :
    X ^ 12 - C ((2 : ZMod 11) ^ ((2 * j + 1) % 10)) =
      (X ^ 2 + C ((2 : ZMod 11) ^ ((1 + j) % 10)) * X +
          C ((2 : ZMod 11) ^ ((2 * j + 1) % 10))) *
        (X ^ 2 + C ((2 : ZMod 11) ^ ((6 + j) % 10)) * X +
          C ((2 : ZMod 11) ^ ((2 * j + 1) % 10))) *
        (X ^ 2 + C ((2 : ZMod 11) ^ ((2 + j) % 10)) * X +
          C ((2 : ZMod 11) ^ ((2 * j + 1) % 10))) *
        (X ^ 2 + C ((2 : ZMod 11) ^ ((7 + j) % 10)) * X +
          C ((2 : ZMod 11) ^ ((2 * j + 1) % 10))) *
        (X ^ 2 + C ((2 : ZMod 11) ^ ((4 + j) % 10)) * X +
          C ((2 : ZMod 11) ^ ((2 * j + 1) % 10))) *
        (X ^ 2 + C ((2 : ZMod 11) ^ ((9 + j) % 10)) * X +
          C ((2 : ZMod 11) ^ ((2 * j + 1) % 10))) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hα : IsPrimitiveRoot (2 : ZMod 11) (Fintype.card (ZMod 11) - 1) := by
    rw [ZMod.card]; exact isPrimitiveRoot_two_F11
  have h := factorization_X_pow_card_add_one_sub_alpha_pow_odd
    (F := ZMod 11) (hq := by rw [ZMod.card]; decide) hα j (v := 1) (by decide)
  rw [ZMod.card, deltaOdd_eleven] at h
  simp only [Nat.one_ne_zero, ↓reduceIte, oddIrredSetOne_F11,
    etaPoly_of_ne_zero (2 : ZMod 11) (by decide : (1 : ℕ) ≠ 0),
    muPoly_of_ne_one (2 : ZMod 11) (by decide : (0 : ℕ) ≠ 1),
    show (11 : ℕ) + 1 = 12 by decide, one_mul, Finset.mem_insert, Finset.mem_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert,
    Finset.prod_singleton] at h
  rw [two_pow_mod_F11 (2 * j + 1), h]
  simp only [sub_eq_add_neg, ← neg_mul, ← map_neg, neg_two_pow_F11, two_pow_mod_F11,
    show 1 + j + 5 = 6 + j by omega, show 2 + j + 5 = 7 + j by omega,
    show 4 + j + 5 = 9 + j by omega, mul_assoc]

/-- Example 1(C), `v = 1, j = 0`: complete factorization of `X^{12} - α^1` over `𝔽_{11}`. -/
theorem example1C_v1_factorization_1 :
    X ^ 12 - C ((2 : ZMod 11) ^ 1) =
      (X ^ 2 + C ((2 : ZMod 11) ^ 1) * X + C ((2 : ZMod 11) ^ 1)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 6) * X + C ((2 : ZMod 11) ^ 1)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 2) * X + C ((2 : ZMod 11) ^ 1)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 7) * X + C ((2 : ZMod 11) ^ 1)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 4) * X + C ((2 : ZMod 11) ^ 1)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 9) * X + C ((2 : ZMod 11) ^ 1)) := by
  simpa using factorization_F11_v1_gen 0

/-- Example 1(C), `v = 1, j = 1`: complete factorization of `X^{12} - α^3` over `𝔽_{11}`. -/
theorem example1C_v1_factorization_3 :
    X ^ 12 - C ((2 : ZMod 11) ^ 3) =
      (X ^ 2 + C ((2 : ZMod 11) ^ 2) * X + C ((2 : ZMod 11) ^ 3)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 7) * X + C ((2 : ZMod 11) ^ 3)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 3) * X + C ((2 : ZMod 11) ^ 3)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 8) * X + C ((2 : ZMod 11) ^ 3)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 0) * X + C ((2 : ZMod 11) ^ 3)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 5) * X + C ((2 : ZMod 11) ^ 3)) := by
  have h := factorization_F11_v1_gen 1
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod] at h
  exact h.trans (swap_last_6 _ _ _ _ _ _)

/-- Example 1(C), `v = 1, j = 2`: complete factorization of `X^{12} - α^5` over `𝔽_{11}`. -/
theorem example1C_v1_factorization_5 :
    X ^ 12 - C ((2 : ZMod 11) ^ 5) =
      (X ^ 2 + C ((2 : ZMod 11) ^ 3) * X + C ((2 : ZMod 11) ^ 5)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 8) * X + C ((2 : ZMod 11) ^ 5)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 4) * X + C ((2 : ZMod 11) ^ 5)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 9) * X + C ((2 : ZMod 11) ^ 5)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 1) * X + C ((2 : ZMod 11) ^ 5)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 6) * X + C ((2 : ZMod 11) ^ 5)) := by
  have h := factorization_F11_v1_gen 2
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod] at h
  exact h.trans (swap_last_6 _ _ _ _ _ _)

/-- Example 1(C), `v = 1, j = 3`: complete factorization of `X^{12} - α^7` over `𝔽_{11}`. -/
theorem example1C_v1_factorization_7 :
    X ^ 12 - C ((2 : ZMod 11) ^ 7) =
      (X ^ 2 + C ((2 : ZMod 11) ^ 4) * X + C ((2 : ZMod 11) ^ 7)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 9) * X + C ((2 : ZMod 11) ^ 7)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 0) * X + C ((2 : ZMod 11) ^ 7)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 5) * X + C ((2 : ZMod 11) ^ 7)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 2) * X + C ((2 : ZMod 11) ^ 7)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 7) * X + C ((2 : ZMod 11) ^ 7)) := by
  have h := factorization_F11_v1_gen 3
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod] at h
  exact h.trans (swap_pairs_6 _ _ _ _ _ _)

/-- Example 1(C), `v = 1, j = 4`: complete factorization of `X^{12} - α^9` over `𝔽_{11}`. -/
theorem example1C_v1_factorization_9 :
    X ^ 12 - C ((2 : ZMod 11) ^ 9) =
      (X ^ 2 + C ((2 : ZMod 11) ^ 0) * X + C ((2 : ZMod 11) ^ 9)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 5) * X + C ((2 : ZMod 11) ^ 9)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 1) * X + C ((2 : ZMod 11) ^ 9)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 6) * X + C ((2 : ZMod 11) ^ 9)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 3) * X + C ((2 : ZMod 11) ^ 9)) *
        (X ^ 2 + C ((2 : ZMod 11) ^ 8) * X + C ((2 : ZMod 11) ^ 9)) := by
  have h := factorization_F11_v1_gen 4
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod] at h
  exact h.trans (swap_three_pairs_6 _ _ _ _ _ _)

/-- Every non-unit factor appearing in Example 1(C) (`v = 0` and `v = 1`) is irreducible over
`𝔽_{11}`. -/
theorem example1C_factors_irreducible (j : ℕ) :
    (Irreducible (X + C ((2 : ZMod 11) ^ (j % 10)) : (ZMod 11)[X]) ∧
      Irreducible (X + C ((2 : ZMod 11) ^ ((j + 5) % 10)) : (ZMod 11)[X]) ∧
      Irreducible (X ^ 2 + C ((2 : ZMod 11) ^ ((2 * j) % 10)) : (ZMod 11)[X]) ∧
      ∀ i ∈ ({0, 4} : Finset ℕ),
        Irreducible
          (X ^ 2 + C ((2 : ZMod 11) ^ ((i + j) % 10)) * X +
            C ((2 : ZMod 11) ^ ((2 * j) % 10)) : (ZMod 11)[X]) ∧
        Irreducible
          (X ^ 2 + C ((2 : ZMod 11) ^ ((i + j + 5) % 10)) * X +
            C ((2 : ZMod 11) ^ ((2 * j) % 10)) : (ZMod 11)[X])) ∧
    ∀ i ∈ ({1, 2, 4} : Finset ℕ),
      Irreducible
        (X ^ 2 + C ((2 : ZMod 11) ^ ((i + j) % 10)) * X +
          C ((2 : ZMod 11) ^ ((2 * j + 1) % 10)) : (ZMod 11)[X]) ∧
      Irreducible
        (X ^ 2 + C ((2 : ZMod 11) ^ ((i + j + 5) % 10)) * X +
          C ((2 : ZMod 11) ^ ((2 * j + 1) % 10)) : (ZMod 11)[X]) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hα : IsPrimitiveRoot (2 : ZMod 11) (Fintype.card (ZMod 11) - 1) := by
    rw [ZMod.card]; exact isPrimitiveRoot_two_F11
  have h0 := irreducible_factors_odd (F := ZMod 11) (hq := by rw [ZMod.card]; decide) hα j
    (v := 0) (by decide)
  have h1 := irreducible_factors_odd (F := ZMod 11) (hq := by rw [ZMod.card]; decide) hα j
    (v := 1) (by decide)
  rw [ZMod.card, deltaOdd_eleven, oddIrredSetZero_F11] at h0
  rw [ZMod.card, deltaOdd_eleven, oddIrredSetOne_F11] at h1
  simp only [↓reduceIte, Nat.one_ne_zero, sub_eq_add_neg, ← neg_mul, ← map_neg,
    neg_two_pow_F11, two_pow_mod_F11] at h0 h1 ⊢
  exact ⟨⟨(h0.1 trivial).1, (h0.1 trivial).2, h0.2.1 trivial, h0.2.2⟩, h1.2.2⟩

end

end Papers.arxiv_2506_11349

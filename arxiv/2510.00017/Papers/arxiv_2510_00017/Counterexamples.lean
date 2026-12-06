module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Es-said En-naoui, "The Exponential
   Congruence Symbol", arXiv:2510.00017 (v1), https://arxiv.org/abs/2510.00017. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00017.AnalyticAspects

/-!
# Counterexamples for Source Boundary Discrepancies

This module provides machine-checked counterexamples verifying each boundary-condition
discrepancy documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.«arxiv-2510.00017».counterexample_crt_mod_two`: in Proposition 2.11 (`prop:CRT`),
  `(5 / 6)_1 = -1` while `(5 / 2)_1 = 1` and `(5 / 3)_1 = -1` (showing `3 ≤ m i` is needed).
- `Papers.«arxiv-2510.00017».counterexample_jacobi_composite`: in Corollary 3.1 (`Jacobi Relation`),
  `(7 / 15)_4 = 1` while `J(7 | 15) = -1`.
- `Papers.«arxiv-2510.00017».counterexample_jacobi_even_primePow`: in Corollary 3.1,
  `(2 / 9)_{φ(9)/2} = -1` while `J(2 | 9) = 1`.
- `Papers.«arxiv-2510.00017».not_two_mul_dvd_two_mul_and_not_dvd`: in Theorems 3.2 and 4.2, the
  literal divisibility condition `2 * d ∣ 2 * k ∧ ¬ d ∣ k` is unsatisfiable.
- `Papers.«arxiv-2510.00017».counterexample_order_composite`: in Theorems 3.2 and 4.2,
  `orderOf (3 : ZMod 8) = 2` divides `2 * 1` and does not divide `1`, yet `(3 / 8)_1 = 0 ≠ -1`.
- `Papers.«arxiv-2510.00017».counterexample_mul_outside_kSign`: in Theorem 3.3,
  `(3 / 7)_2 = 0` and `(5 / 7)_2 = 0`, yet `(3 * 5 / 7)_2 = 1 ≠ 0 * 0`.
- `Papers.«arxiv-2510.00017».counterexample_neg_mod_two`: in Theorem 3.4,
  `(-1 / 2)_1 = 1 ≠ -1 = -(1 / 2)_1`.
- `Papers.«arxiv-2510.00017».counterexample_solvability_mod_two`: in Theorem 4.1(2),
  `1 ^ 1 ≡ -1 [ZMOD 2]` holds while `(1 / 2)_1 = 1 ≠ -1` (showing `3 ≤ n` is needed).
- `Papers.«arxiv-2510.00017».counterexample_higher_residue_zero`: in Theorem 4.5,
  `0 ≡ 0 ^ 3 [ZMOD 7]` is a cubic residue mod `7` with `(p - 1) / m = 2`, yet `(0 / 7)_2 = 0 ≠ 1`.
- `Papers.«arxiv-2510.00017».counterexample_coset_empty`: in Corollary 5.1, for `p = 7, k = 2`,
  `resNeg 7 2 = ∅` is not a coset of `resPosSubgroup 7 2`.
- `Papers.«arxiv-2510.00017».counterexample_index_not_two`: in Corollary 5.2, for `n = 7, k = 1`,
  `6 ^ 1 ≡ -1 (mod 7)` yet `(resPosSubgroup 7 1).index = 6 ≠ 2`.
- `Papers.«arxiv-2510.00017».counterexample_char_three_no_primitive_root`: in Theorem 5.4, no field
  extension of `ZMod 3` contains a primitive `3`-rd root of unity, and for `p = 5, k = 3`,
  `(1 / 5)_3 = 1` while `(4 / 5)_3 = -1` for the same Frobenius automorphism.
- `Papers.«arxiv-2510.00017».counterexample_membership_mod_two`: in Theorem 5.2, at `n = 2, k = 1`,
  `(1 : (ZMod 2)ˣ) ^ 1 = -1` and `1 ∈ 1 • resPosSubgroup 2 1`, yet `unitExpCongSym 1 1 = 1 ≠ -1`.
- `Papers.«arxiv-2510.00017».counterexample_chiK_not_completely_multiplicative`: in Theorem 6.5,
  `chiK 7 2 (3 * 5) = 1 ≠ 0 = chiK 7 2 3 * chiK 7 2 5`.

## Source correspondence

- `README.md#formalization-notes` (items 1–10)
-/

public section

namespace Papers.arxiv_2510_00017

open scoped NumberTheorySymbols Pointwise

/-- Counterexample to unrestricted Chinese Remainder Theorem sign agreement when a coprime factor
equals `2`: `6 = 2 * 3` is a coprime product with `(5 / 6)_1 = -1`, `(5 / 2)_1 = 1`, and
`(5 / 3)_1 = -1`. -/
theorem counterexample_crt_mod_two :
    Nat.Coprime 2 3 ∧
      expCongSym 5 (2 * 3) 1 = -1 ∧
      expCongSym 5 2 1 = 1 ∧
      expCongSym 5 3 1 = -1 := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;> decide

/-- Counterexample to strict equality with the Jacobi symbol for composite odd `n = 15`:
`(7 / 15)_{φ(15)/2} = 1` whereas `J(7 | 15) = -1`. -/
theorem counterexample_jacobi_composite :
    Odd 15 ∧
      expCongSym 7 15 (Nat.totient 15 / 2) = 1 ∧
      J(7 | 15) = -1 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨by decide, by decide, ?_⟩
  rw [show (15 : ℕ) = 3 * 5 by norm_num, jacobiSym.mul_right,
    ← @jacobiSym.legendreSym.to_jacobiSym 3 hp3 7,
    ← @jacobiSym.legendreSym.to_jacobiSym 5 hp5 7]
  exact show @legendreSym 3 ⟨by decide⟩ 7 * @legendreSym 5 ⟨by decide⟩ 7 = -1 by decide

/-- Counterexample to strict equality with the Jacobi symbol for even prime-power exponent
`n = 3 ^ 2 = 9`: `(2 / 9)_{φ(9)/2} = -1` whereas `J(2 | 9) = 1`. -/
theorem counterexample_jacobi_even_primePow :
    Odd 9 ∧
      expCongSym 2 (3 ^ 2) (Nat.totient (3 ^ 2) / 2) = -1 ∧
      J(2 | 3 ^ 2) = 1 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨by decide, by decide, ?_⟩
  rw [jacobiSym.pow_right, ← @jacobiSym.legendreSym.to_jacobiSym 3 hp3 2]
  exact show (@legendreSym 3 ⟨by decide⟩ 2) ^ 2 = 1 by decide

/-- Unsatisfiability of the literal divisibility condition `2 * d ∣ 2 * k ∧ ¬ d ∣ k` written in
Theorems 3.2 and 4.2. -/
theorem not_two_mul_dvd_two_mul_and_not_dvd (d k : ℕ) : ¬ (2 * d ∣ 2 * k ∧ ¬ d ∣ k) := by
  rintro ⟨⟨c, hc⟩, hndvd⟩
  exact hndvd ⟨c, by linarith⟩

/-- Counterexample to the multiplicative-order criterion for composite `n = 8`:
`d = orderOf (3 : ZMod 8) = 2` satisfies `d ∣ 2 * 1` and `¬ d ∣ 1`, yet `(3 / 8)_1 = 0 ≠ -1`. -/
theorem counterexample_order_composite :
    orderOf (3 : ZMod 8) ∣ 2 * 1 ∧
      ¬ orderOf (3 : ZMod 8) ∣ 1 ∧
      expCongSym 3 8 1 = 0 := by
  have hord : orderOf (3 : ZMod 8) = 2 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm0 hm2 ↦ ?_⟩
    interval_cases m; decide
  refine ⟨?_, ?_, ?_⟩
  · rw [hord]
  · rw [hord]
    decide
  · decide

/-- Counterexample to unrestricted multiplicativity on `(ZMod n)ˣ`: `IsCoprime 3 7` and
`IsCoprime 5 7`, yet `(3 * 5 / 7)_2 = 1 ≠ 0 = (3 / 7)_2 * (5 / 7)_2`. -/
theorem counterexample_mul_outside_kSign :
    IsCoprime (3 : ℤ) (7 : ℕ) ∧
      IsCoprime (5 : ℤ) (7 : ℕ) ∧
      expCongSym (3 * 5) 7 2 ≠ expCongSym 3 7 2 * expCongSym 5 7 2 := by
  refine ⟨by decide, by decide, ?_⟩
  decide

/-- Counterexample to odd-`k` negation symmetry at `n = 2`:
`(-1 / 2)_1 = 1 ≠ -1 = -(1 / 2)_1`. -/
theorem counterexample_neg_mod_two :
    expCongSym (-1) 2 1 ≠ -expCongSym 1 2 1 := by
  decide

/-- Counterexample to solvability characterization at `n = 2` in Theorem 4.1(2):
`(1 : ℤ) ^ 1 ≡ -1 [ZMOD 2]` holds, yet `(1 / 2)_1 = 1 ≠ -1` (showing `3 ≤ n` is needed). -/
theorem counterexample_solvability_mod_two :
    (1 : ℤ) ^ 1 ≡ -1 [ZMOD 2] ∧ expCongSym 1 2 1 ≠ -1 := by
  refine ⟨by decide, by decide⟩

/-- Counterexample to higher-power residue equivalence when `p ∣ a`: `0 ≡ 0 ^ 3 [ZMOD 7]` with
`k = (7 - 1) / 3 = 2`, yet `(0 / 7)_2 = 0 ≠ 1`. -/
theorem counterexample_higher_residue_zero :
    (0 : ℤ) ≡ 0 ^ 3 [ZMOD 7] ∧
      expCongSym 0 7 ((7 - 1) / 3) = 0 := by
  refine ⟨rfl, ?_⟩
  decide

/-- Counterexample to nonempty coset representation in Corollary 5.1 when
`¬ Nat.gcd k (p - 1) ∣ (p - 1) / 2`: for `p = 7, k = 2`, `resNeg 7 2 = ∅` and hence is not a
left coset of `resPosSubgroup 7 2`. -/
theorem counterexample_coset_empty :
    resNeg 7 2 = ∅ ∧
      ¬ ∃ g : (ZMod 7)ˣ, (resNeg 7 2 : Set (ZMod 7)ˣ) =
        g • (resPosSubgroup 7 2 : Set (ZMod 7)ˣ) := by
  have hemp : resNeg 7 2 = ∅ := by
    ext u
    simp only [mem_resNeg_iff, Finset.notMem_empty, iff_false]
    revert u
    decide
  refine ⟨hemp, ?_⟩
  rintro ⟨g, hg⟩
  have hmem : g ∈ (resNeg 7 2 : Set (ZMod 7)ˣ) := by
    rw [hg]
    exact ⟨1, (resPosSubgroup 7 2).one_mem, mul_one g⟩
  rw [hemp, Finset.coe_empty] at hmem
  exact hmem

/-- Counterexample to index-two membership without `A_{n,k} = (ZMod n)ˣ`: for `n = 7, k = 1`,
`(-1 : (ZMod 7)ˣ) ^ 1 = -1`, yet `(resPosSubgroup 7 1).index = 6 ≠ 2`. -/
theorem counterexample_index_not_two :
    (-1 : (ZMod 7)ˣ) ^ 1 = -1 ∧
      (resPosSubgroup 7 1).index = 6 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨by decide, ?_⟩
  have hbot : resPosSubgroup 7 1 = ⊥ := by
    ext u
    simp only [mem_resPosSubgroup_iff, pow_one, Subgroup.mem_bot]
  rw [hbot, Subgroup.index_bot, Nat.card_eq_fintype_card, ZMod.card_units]

/-- Boundary verification for Theorem 5.4: in characteristic `3`, `(ζ - 1) ^ 3 = 0` prevents any
field extension of `ZMod 3` from containing a primitive `3`-rd root of unity, and for `p = 5`,
`k = 3`, `(1 / 5)_3 = 1` while `(4 / 5)_3 = -1` despite sharing the same Frobenius automorphism. -/
theorem counterexample_char_three_no_primitive_root :
    (∀ (L : Type) [Field L] [Algebra (ZMod 3) L] (ζ : L), ¬ IsPrimitiveRoot ζ 3) ∧
      expCongSym 1 5 3 = 1 ∧
      expCongSym 4 5 3 = -1 := by
  refine ⟨?_, by decide, by decide⟩
  intro L _ _ ζ hζ
  have h3 : (3 : L) = 0 := by
    have h0 : ((3 : ℕ) : ZMod 3) = 0 := by decide
    calc
      (3 : L) = algebraMap (ZMod 3) L ((3 : ℕ) : ZMod 3) := (map_natCast _ 3).symm
      _ = algebraMap (ZMod 3) L 0 := by rw [h0]
      _ = 0 := map_zero _
  have hcub : (ζ - 1) ^ 3 = 0 := by
    calc
      (ζ - 1) ^ 3 = ζ ^ 3 - (3 : L) * ζ ^ 2 + (3 : L) * ζ - 1 := by ring
      _ = 1 - 0 * ζ ^ 2 + 0 * ζ - 1 := by rw [hζ.pow_eq_one, h3]
      _ = 0 := by ring
  have hsub : ζ - 1 = 0 := by
    by_contra hne
    exact pow_ne_zero 3 hne hcub
  exact hζ.ne_one (by decide) (sub_eq_zero.mp hsub)

/-- Counterexample to the `-1` coset-membership equivalence in Theorem 5.2 at `n = 2`:
`(1 : (ZMod 2)ˣ) ^ 1 = -1` and `1 ∈ 1 • resPosSubgroup 2 1`, yet `unitExpCongSym 1 1 = 1 ≠ -1`. -/
theorem counterexample_membership_mod_two :
    (1 : (ZMod 2)ˣ) ^ 1 = -1 ∧
      (1 : (ZMod 2)ˣ) ∈ (1 : (ZMod 2)ˣ) • (resPosSubgroup 2 1 : Set (ZMod 2)ˣ) ∧
      unitExpCongSym (1 : (ZMod 2)ˣ) 1 ≠ -1 := by
  refine ⟨by decide, ⟨1, (resPosSubgroup 2 1).one_mem, mul_one 1⟩, by decide⟩

/-- Counterexample to unrestricted complete multiplicativity of `chiK` in Theorem 6.5:
for `n = 7, k = 2`, `chiK 7 2 (3 * 5) = 1 ≠ 0 = chiK 7 2 3 * chiK 7 2 5`. -/
theorem counterexample_chiK_not_completely_multiplicative :
    chiK 7 2 ((3 : ZMod 7) * (5 : ZMod 7)) ≠ chiK 7 2 (3 : ZMod 7) * chiK 7 2 (5 : ZMod 7) := by
  decide

end Papers.arxiv_2510_00017

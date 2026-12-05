module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Badie, R. Nikandish, and M. Pirniia,
   "Sombor index of clean graphs", arXiv:2505.10090 (sombor_index_clean_graph.tex),
   https://arxiv.org/abs/2505.10090. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2505_10090.PrimePowerArithmetic
public import Papers.arxiv_2505_10090.ProductSombor

/-!
# Idempotent Counts, Self-Inverse Counts, and Prime-Power / Semiprime Sombor Indices

Lean 4 formalization (under standard Lean axioms) of the idempotent and self-inverse element
counting formulas in `ZMod n` and the exact Sombor index formulas for the reduced clean graph
`cleanGraph₂ (ZMod n)` when `n` is an odd prime power, a power of `2`, or a product of two
distinct prime powers, together with the `n = 24` evaluation, from
`sombor_index_clean_graph.tex`.

## Main declarations

- **Idempotents in `ZMod n`**: `Papers.arxiv_2505_10090.zmod_card_idempotents`,
  `Papers.arxiv_2505_10090.zmod_card_nonzeroIdempotents`,
  `Papers.arxiv_2505_10090.zmod_natCard_idempotents_prod_prime_pow`,
  `Papers.arxiv_2505_10090.zmod_card_idempotents_of_eq_prod_prime_pow`.
- **Self-inverse elements in `ZMod n`**: `Papers.arxiv_2505_10090.zmod_card_selfInverseSet`,
  `Papers.arxiv_2505_10090.zmod_natCard_selfInverseSet_two_pow_mul_prod_odd_prime_pow`,
  `Papers.arxiv_2505_10090.zmod_card_selfInverseSet_of_eq_two_pow_mul_prod_odd_prime_pow`,
  `Papers.arxiv_2505_10090.zmod_selfInverseSet_two_pow_eq_of_three_le`.
- **Prime-power Sombor index and vertex degrees**:
  `Papers.arxiv_2505_10090.degree_cleanGraph₂_zmod_prime_pow`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_prime_pow`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_odd_prime_pow`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_prime_pow_of_ne_two`.
- **Powers of `2` and small-exponent boundary behavior**:
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_two_pow_of_three_le`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_eq_two_pow_of_three_le`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_two_pow`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_two_pow_eq_max`,
  `Papers.arxiv_2505_10090.connected_cleanGraph₂_zmod_two`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_two_eq_zero`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_two_ne_formula`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_four_eq_zero`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_four_ne_formula`.
- **Products of two distinct prime powers and `n = 24`**:
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_mul_prime_pow`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_prime_pow_mul_prime_pow`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_twentyFour`.

## Source correspondence

Corresponds to Section 2 (lines 149–373) of
`sombor_index_clean_graph.tex`:
- `\label{dim1}` (lines 150–152): `zmod_card_idempotents`, `zmod_card_nonzeroIdempotents`,
  `zmod_natCard_idempotents_prod_prime_pow`, `zmod_card_idempotents_of_eq_prod_prime_pow`.
- `\label{dim2}` (lines 156–165) and line 203: `zmod_card_selfInverseSet`,
  `zmod_natCard_selfInverseSet_two_pow_mul_prod_odd_prime_pow`,
  `zmod_card_selfInverseSet_of_eq_two_pow_mul_prod_odd_prime_pow`,
  `zmod_selfInverseSet_two_pow_eq_of_three_le`.
- `\label{dimfinite}` (lines 171–176): `degree_cleanGraph₂_zmod_prime_pow`,
  `somborIndex_cleanGraph₂_zmod_prime_pow`, `somborIndex_cleanGraph₂_zmod_odd_prime_pow`,
  `somborIndex_cleanGraph₂_zmod_prime_pow_of_ne_two`.
- First `\label{dimfi}` (lines 198–204): `somborIndex_cleanGraph₂_zmod_two_pow_of_three_le`,
  `somborIndex_cleanGraph₂_zmod_eq_two_pow_of_three_le`, `somborIndex_cleanGraph₂_zmod_two_pow`,
  `somborIndex_cleanGraph₂_zmod_two_pow_eq_max`, together with the `α ∈ {1, 2}` boundary
  evaluations `connected_cleanGraph₂_zmod_two`, `somborIndex_cleanGraph₂_zmod_two_eq_zero`,
  `somborIndex_cleanGraph₂_zmod_two_ne_formula`, `somborIndex_cleanGraph₂_zmod_four_eq_zero`,
  and `somborIndex_cleanGraph₂_zmod_four_ne_formula`.
- Second `\label{dimfi}` (lines 231–354) and Example at `n = 24` (lines 356–363):
  `somborIndex_cleanGraph₂_zmod_mul_prime_pow`,
  `somborIndex_cleanGraph₂_zmod_prime_pow_mul_prime_pow`,
  `somborIndex_cleanGraph₂_zmod_twentyFour`.

## Formalization Notes

See `README.md#formalization-notes` (Section 1) for the discrepancy at `α ∈ {1, 2}` in the
first `\label{dimfi}` (lines 198–204), where `Cl_2(ℤ_2)` and `Cl_2(ℤ_4)` have no edges so their
Sombor index is `0` while `(φ(2^α) - 4) / 2 * √2` is negative. Clarifications: positive prime-power
exponents `0 < α_i` are needed in `\label{dim1}` and `\label{dim2}` (and `p ≠ q` in the second
`\label{dimfi}`); in `\label{dimfinite}` (line 175), `|Id(ℤ_n)| = 1` stands for `|Id^*(ℤ_n)| = 1`;
in Table 1, rows 8–9 and 13–14 swap the labels for `V_2` and `V_3`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2505_10090

open scoped Papers.arxiv_2505_10090

/-! ### 1. Idempotents and Self-Inverse Elements in `ZMod n` -/

section Idempotents

/-- For every nonzero natural number `n`, `ZMod n` has `2 ^ n.primeFactors.card` idempotent
elements. -/
theorem zmod_card_idempotents (n : ℕ) [NeZero n] :
    Fintype.card (idempotents (ZMod n)) = 2 ^ n.primeFactors.card := by
  rw [Fintype.card_congr (ringEquivIdempotentsEquiv (primePowPiRingEquiv n)),
    pi_card_idempotents, Fintype.card_coe]

/-- For every nonzero natural number `n`, `ZMod n` has `2 ^ n.primeFactors.card - 1` nonzero
idempotent elements. -/
theorem zmod_card_nonzeroIdempotents (n : ℕ) [NeZero n] :
    Fintype.card (nonzeroIdempotents (ZMod n)) = 2 ^ n.primeFactors.card - 1 := by
  rw [Fintype.card_congr (ringEquivNonzeroIdempotentsEquiv (primePowPiRingEquiv n)),
    pi_card_nonzeroIdempotents, Fintype.card_coe]

/-- For a product `∏ i : Fin k, p i ^ α i` of positive powers of `k` distinct primes, `ZMod` of the
product contains `2 ^ k` idempotents (`Nat.card` form). -/
theorem zmod_natCard_idempotents_prod_prime_pow {k : ℕ} {p α : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hα : ∀ i, 0 < α i) :
    Nat.card (idempotents (ZMod (∏ i : Fin k, p i ^ α i))) = 2 ^ k := by
  have : NeZero (∏ i : Fin k, p i ^ α i) := ⟨(prod_prime_pow_pos hp).ne'⟩
  rw [Nat.card_eq_fintype_card, zmod_card_idempotents, primeFactors_prod_prime_pow_card hp hinj hα]

/-- If `n = ∏ i : Fin k, p i ^ α i` is a product of positive powers of `k` distinct primes, then
`ZMod n` contains `2 ^ k` idempotent elements. -/
theorem zmod_card_idempotents_of_eq_prod_prime_pow {n k : ℕ} [NeZero n] {p α : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hα : ∀ i, 0 < α i)
    (hn : n = ∏ i : Fin k, p i ^ α i) :
    Fintype.card (idempotents (ZMod n)) = 2 ^ k := by
  rw [zmod_card_idempotents, hn, primeFactors_prod_prime_pow_card hp hinj hα]

end Idempotents

section SelfInverse

/-- For every nonzero natural number `n`, the cardinality of `selfInverseSet (ZMod n)` equals
`selfInverseCount n`. -/
theorem zmod_card_selfInverseSet (n : ℕ) [NeZero n] :
    Fintype.card (selfInverseSet (ZMod n)) = selfInverseCount n := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_selfInverseSet_iff),
    card_mul_self_eq_one]

/-- For `2 ^ m * ∏ i : Fin k, p i ^ α i` with `k` distinct odd primes `p i` and positive exponents
`α i`, the cardinality (`Nat.card`) of `selfInverseSet` in `ZMod` is `2 ^ k` when
`m ∈ {0, 1}`, `2 ^ (k + 1)` when `m = 2`, and `2 ^ (k + 2)` when `3 ≤ m`. -/
theorem zmod_natCard_selfInverseSet_two_pow_mul_prod_odd_prime_pow {m k : ℕ} {p α : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, p i ≠ 2) (hinj : Function.Injective p)
    (hα : ∀ i, 0 < α i) :
    Nat.card (selfInverseSet (ZMod (2 ^ m * ∏ i : Fin k, p i ^ α i))) =
      if m = 0 ∨ m = 1 then 2 ^ k else if m = 2 then 2 ^ (k + 1) else 2 ^ (k + 2) := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_selfInverseSet_iff),
    natCard_mul_self_eq_one_two_pow_mul_prod_odd_prime_pow hp hp2 hinj hα]

/-- If `n = 2 ^ m * ∏ i : Fin k, p i ^ α i` with `k` distinct odd primes `p i` and positive
exponents `α i`, then `Fintype.card (selfInverseSet (ZMod n))` equals `2 ^ k` when `m ∈ {0, 1}`,
`2 ^ (k + 1)` when `m = 2`, and `2 ^ (k + 2)` when `3 ≤ m`. -/
theorem zmod_card_selfInverseSet_of_eq_two_pow_mul_prod_odd_prime_pow {n m k : ℕ} [NeZero n]
    {p α : Fin k → ℕ} (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, p i ≠ 2) (hinj : Function.Injective p)
    (hα : ∀ i, 0 < α i) (hn : n = 2 ^ m * ∏ i : Fin k, p i ^ α i) :
    Fintype.card (selfInverseSet (ZMod n)) =
      if m = 0 ∨ m = 1 then 2 ^ k else if m = 2 then 2 ^ (k + 1) else 2 ^ (k + 2) := by
  rw [zmod_card_selfInverseSet, hn, selfInverseCount_two_pow_mul_prod_odd_prime_pow hp hp2 hinj hα]

/-- For `3 ≤ α`, the set of self-inverse elements of `ZMod (2 ^ α)` is
`{1, 2 ^ (α - 1) - 1, 2 ^ (α - 1) + 1, 2 ^ α - 1}`. -/
theorem zmod_selfInverseSet_two_pow_eq_of_three_le {α : ℕ} (hα : 3 ≤ α) :
    selfInverseSet (ZMod (2 ^ α)) =
      {1, ((2 ^ (α - 1) - 1 : ℕ) : ZMod (2 ^ α)),
        ((2 ^ (α - 1) + 1 : ℕ) : ZMod (2 ^ α)), ((2 ^ α - 1 : ℕ) : ZMod (2 ^ α))} := by
  ext x
  simp only [mem_selfInverseSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact mul_self_eq_one_iff_two_pow_of_three_le hα x

end SelfInverse

/-! ### 2. Sombor Index of `cleanGraph₂ (ZMod n)` for Prime Powers and Semiprime Powers -/

section PrimePowBridgeHelpers

private lemma card_units_primePowPi (n : ℕ) [NeZero n] :
    Fintype.card (∀ p : n.primeFactors, ZMod (p.1 ^ n.factorization p.1))ˣ = Nat.totient n := by
  rw [← Fintype.card_congr (Units.mapEquiv (primePowPiRingEquiv n).toMulEquiv).toEquiv,
    ZMod.card_units_eq_totient]

private lemma card_selfInverseSet_primePowPi (n : ℕ) [NeZero n] :
    Fintype.card
        (selfInverseSet (∀ p : n.primeFactors, ZMod (p.1 ^ n.factorization p.1))) =
      Fintype.card (selfInverseSet (ZMod n)) :=
  (Fintype.card_congr (ringEquivSelfInverseSetEquiv (primePowPiRingEquiv n))).symm

private lemma card_primeFactors_eq_one_of_prime_pow {n p α : ℕ} (hp : p.Prime) (hα : 0 < α)
    (hn : n = p ^ α) : Fintype.card n.primeFactors = 1 := by
  rw [Fintype.card_coe, hn, Nat.primeFactors_prime_pow hα.ne' hp, Finset.card_singleton]

end PrimePowBridgeHelpers

section PrimePower

/-- Every vertex `(e, u)` of `cleanGraph₂ (ZMod n)` for a prime power `n = p ^ α` (`0 < α`) has
degree `0` if `u` is self-inverse and `1` otherwise. -/
theorem degree_cleanGraph₂_zmod_prime_pow {n p α : ℕ} [NeZero n] (hp : p.Prime) (hα : 0 < α)
    (hn : n = p ^ α) (v : nonzeroIdempotents (ZMod n) × (ZMod n)ˣ) :
    (cleanGraph₂ (ZMod n)).degree v =
      if (v.2 : ZMod n) ∈ selfInverseSet (ZMod n) then 0 else 1 := by
  let e := primePowPiRingEquiv n
  rw [← (cleanGraph₂Iso e).degree_eq v, degree_cleanGraph₂_pi]
  have hk : Fintype.card n.primeFactors = 1 := card_primeFactors_eq_one_of_prime_pow hp hα hn
  set A := piNonzeroIdempotentsEquivNonemptyFinset (cleanGraph₂Iso e v).1
  have ht : A.1.card = 1 :=
    le_antisymm ((Finset.card_le_univ A.1).trans_eq hk) (Finset.card_pos.mpr A.2)
  have hsi : (((cleanGraph₂Iso e v).2 :
      ∀ q : n.primeFactors, ZMod (q.1 ^ n.factorization q.1)) ∈
        selfInverseSet (∀ q : n.primeFactors, ZMod (q.1 ^ n.factorization q.1))) ↔
      (v.2 : ZMod n) ∈ selfInverseSet (ZMod n) := by
    rw [cleanGraph₂Iso_apply]
    change e (v.2 : ZMod n) ∈ _ ↔ _
    rw [mem_selfInverseSet_iff, mem_selfInverseSet_iff, ← map_mul, ← map_one e,
      e.injective.eq_iff]
  rw [hk, ht, cleanDegreeSelfInv_def, cleanDegreeNonSelfInv_def]
  simp only [hsi, Nat.sub_self, pow_zero, zero_mul, zero_add]
  rfl

/-- For every prime `p` and positive exponent `α` with `n = p ^ α`, the Sombor index of
`cleanGraph₂ (ZMod n)` equals `(φ(n) - Fintype.card (selfInverseSet (ZMod n))) / 2 * √2`. -/
theorem somborIndex_cleanGraph₂_zmod_prime_pow {n p α : ℕ} [NeZero n] (hp : p.Prime)
    (hα : 0 < α) (hn : n = p ^ α) :
    (cleanGraph₂ (ZMod n)).somborIndex =
      ((Nat.totient n : ℝ) - (Fintype.card (selfInverseSet (ZMod n)) : ℝ)) / 2 * Real.sqrt 2 := by
  rw [somborIndex_cleanGraph₂_eq (primePowPiRingEquiv n), somborIndex_cleanGraph₂_pi,
    card_primeFactors_eq_one_of_prime_pow hp hα hn, card_units_primePowPi,
    card_selfInverseSet_primePowPi]
  simp only [Finset.Icc_self, Finset.sum_singleton, cleanDegreeNonSelfInv_def, Nat.choose_self,
    Nat.sub_self, Nat.choose_zero_succ, mul_one, mul_zero, ↓reduceIte, pow_zero, pow_one,
    zero_mul, zero_add, Nat.cast_one, Nat.cast_zero, add_zero]
  ring

/-- For an odd prime `p` (`p ≠ 2`) and positive exponent `α` with `n = p ^ α`, the Sombor index of
`cleanGraph₂ (ZMod n)` equals `(φ(n) - 2) / 2 * √2`. -/
theorem somborIndex_cleanGraph₂_zmod_odd_prime_pow {n p α : ℕ} [NeZero n] (hp : p.Prime)
    (hp2 : p ≠ 2) (hα : 0 < α) (hn : n = p ^ α) :
    (cleanGraph₂ (ZMod n)).somborIndex = ((Nat.totient n : ℝ) - 2) / 2 * Real.sqrt 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (selfInverseSet (ZMod n)) = 2 := by
    rw [zmod_card_selfInverseSet, hn, ← card_mul_self_eq_one,
      card_mul_self_eq_one_odd_prime_pow hp2 hα]
  rw [somborIndex_cleanGraph₂_zmod_prime_pow hp hα hn, hcard, Nat.cast_ofNat]

/-- Direct `[Fact p.Prime]` form of the Sombor index formula for `ZMod (p ^ α)` when `p ≠ 2` and
`0 < α`. -/
theorem somborIndex_cleanGraph₂_zmod_prime_pow_of_ne_two {p α : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hα : 0 < α) :
    (cleanGraph₂ (ZMod (p ^ α))).somborIndex =
      ((Nat.totient (p ^ α) : ℝ) - 2) / 2 * Real.sqrt 2 :=
  somborIndex_cleanGraph₂_zmod_odd_prime_pow Fact.out hp2 hα rfl

end PrimePower

section TwoPow

private lemma card_selfInverseSet_two_pow (m : ℕ) :
    Fintype.card (selfInverseSet (ZMod (2 ^ m))) =
      if m ≤ 1 then 1 else if m = 2 then 2 else 4 := by
  rw [zmod_card_selfInverseSet, ← card_mul_self_eq_one, card_mul_self_eq_one_two_pow]

/-- For `3 ≤ α`, the Sombor index of `cleanGraph₂ (ZMod (2 ^ α))` equals
`(φ(2 ^ α) - 4) / 2 * √2`. -/
theorem somborIndex_cleanGraph₂_zmod_two_pow_of_three_le {α : ℕ} (hα : 3 ≤ α) :
    (cleanGraph₂ (ZMod (2 ^ α))).somborIndex =
      ((Nat.totient (2 ^ α) : ℝ) - 4) / 2 * Real.sqrt 2 := by
  have hcard : Fintype.card (selfInverseSet (ZMod (2 ^ α))) = 4 := by
    rw [card_selfInverseSet_two_pow]
    have h1 : ¬ α ≤ 1 := by omega
    have h2 : α ≠ 2 := by omega
    simp only [h1, h2, ↓reduceIte]
  rw [somborIndex_cleanGraph₂_zmod_prime_pow Nat.prime_two (by omega) rfl, hcard, Nat.cast_ofNat]

/-- For `3 ≤ α` and `n = 2 ^ α`, the Sombor index of `cleanGraph₂ (ZMod n)` equals
`(φ(n) - 4) / 2 * √2`. -/
theorem somborIndex_cleanGraph₂_zmod_eq_two_pow_of_three_le {n α : ℕ} [NeZero n] (hα : 3 ≤ α)
    (hn : n = 2 ^ α) :
    (cleanGraph₂ (ZMod n)).somborIndex = ((Nat.totient n : ℝ) - 4) / 2 * Real.sqrt 2 := by
  have hcard : Fintype.card (selfInverseSet (ZMod n)) = 4 := by
    rw [zmod_card_selfInverseSet, hn, ← zmod_card_selfInverseSet, card_selfInverseSet_two_pow]
    have h1 : ¬ α ≤ 1 := by omega
    have h2 : α ≠ 2 := by omega
    simp only [h1, h2, ↓reduceIte]
  rw [somborIndex_cleanGraph₂_zmod_prime_pow Nat.prime_two (by omega) hn, hcard, Nat.cast_ofNat]

/-- The reduced clean graph `cleanGraph₂ (ZMod 2)` has a single vertex and is connected. -/
theorem connected_cleanGraph₂_zmod_two : (cleanGraph₂ (ZMod 2)).Connected := by
  have hpf : (2 : ℕ).primeFactors.card = 1 := by
    have h1 := card_primeFactors_eq_one_of_prime_pow (n := 2) Nat.prime_two (by decide : 0 < 1) rfl
    rwa [Fintype.card_coe] at h1
  have htot : Nat.totient 2 = 1 := by decide
  have hcard : Fintype.card (nonzeroIdempotents (ZMod 2) × (ZMod 2)ˣ) = 1 := by
    rw [Fintype.card_prod, zmod_card_nonzeroIdempotents, ZMod.card_units_eq_totient, hpf, htot]
    rfl
  obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp hcard
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨u, fun v ↦ by rw [hu v]⟩

/-- The Sombor index of `cleanGraph₂ (ZMod 2)` is `0`. -/
theorem somborIndex_cleanGraph₂_zmod_two_eq_zero :
    (cleanGraph₂ (ZMod 2)).somborIndex = 0 := by
  have hcard : Fintype.card (selfInverseSet (ZMod 2)) = 1 :=
    card_selfInverseSet_two_pow 1
  have htot : Nat.totient 2 = 1 := by decide
  rw [somborIndex_cleanGraph₂_zmod_prime_pow (n := 2) Nat.prime_two (by decide : 0 < 1) rfl,
    hcard, htot]
  norm_num

/-- At `α = 1`, the Sombor index of `cleanGraph₂ (ZMod (2 ^ 1))` does not equal
`(φ(2 ^ 1) - 4) / 2 * √2`. -/
theorem somborIndex_cleanGraph₂_zmod_two_ne_formula :
    (cleanGraph₂ (ZMod (2 ^ 1))).somborIndex ≠
      ((Nat.totient (2 ^ 1) : ℝ) - 4) / 2 * Real.sqrt 2 := by
  change (cleanGraph₂ (ZMod 2)).somborIndex ≠ ((Nat.totient 2 : ℝ) - 4) / 2 * Real.sqrt 2
  have htot : Nat.totient 2 = 1 := by decide
  rw [somborIndex_cleanGraph₂_zmod_two_eq_zero, htot]
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  intro heq
  have hlt : (((1 : ℕ) : ℝ) - 4) / 2 * Real.sqrt 2 < 0 :=
    mul_neg_of_neg_of_pos (by norm_num) hsqrt
  linarith

/-- The Sombor index of `cleanGraph₂ (ZMod 4)` is `0`. -/
theorem somborIndex_cleanGraph₂_zmod_four_eq_zero :
    (cleanGraph₂ (ZMod 4)).somborIndex = 0 := by
  have hcard : Fintype.card (selfInverseSet (ZMod 4)) = 2 :=
    card_selfInverseSet_two_pow 2
  have htot : Nat.totient 4 = 2 := by decide
  rw [somborIndex_cleanGraph₂_zmod_prime_pow (n := 4) Nat.prime_two (by decide : 0 < 2) rfl,
    hcard, htot]
  norm_num

/-- At `α = 2`, the Sombor index of `cleanGraph₂ (ZMod (2 ^ 2))` does not equal
`(φ(2 ^ 2) - 4) / 2 * √2`. -/
theorem somborIndex_cleanGraph₂_zmod_four_ne_formula :
    (cleanGraph₂ (ZMod (2 ^ 2))).somborIndex ≠
      ((Nat.totient (2 ^ 2) : ℝ) - 4) / 2 * Real.sqrt 2 := by
  change (cleanGraph₂ (ZMod 4)).somborIndex ≠ ((Nat.totient 4 : ℝ) - 4) / 2 * Real.sqrt 2
  have htot : Nat.totient 4 = 2 := by decide
  rw [somborIndex_cleanGraph₂_zmod_four_eq_zero, htot]
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  intro heq
  have hlt : (((2 : ℕ) : ℝ) - 4) / 2 * Real.sqrt 2 < 0 :=
    mul_neg_of_neg_of_pos (by norm_num) hsqrt
  linarith

/-- Complete sharp Sombor index formula for `cleanGraph₂ (ZMod (2 ^ α))` for every positive
exponent `0 < α`: `0` when `α ≤ 2` and `(φ(2 ^ α) - 4) / 2 * √2` when `3 ≤ α`. -/
theorem somborIndex_cleanGraph₂_zmod_two_pow {α : ℕ} (hα : 0 < α) :
    (cleanGraph₂ (ZMod (2 ^ α))).somborIndex =
      if α ≤ 2 then 0 else ((Nat.totient (2 ^ α) : ℝ) - 4) / 2 * Real.sqrt 2 := by
  by_cases hle : α ≤ 2
  · simp only [hle, ↓reduceIte]
    rcases (show α = 1 ∨ α = 2 by omega) with rfl | rfl
    · exact somborIndex_cleanGraph₂_zmod_two_eq_zero
    · exact somborIndex_cleanGraph₂_zmod_four_eq_zero
  · simp only [hle, ↓reduceIte]
    exact somborIndex_cleanGraph₂_zmod_two_pow_of_three_le (by omega)

/-- Equivalent `max` formulation of the Sombor index of `cleanGraph₂ (ZMod (2 ^ α))` for every
positive exponent `0 < α`. -/
theorem somborIndex_cleanGraph₂_zmod_two_pow_eq_max {α : ℕ} (hα : 0 < α) :
    (cleanGraph₂ (ZMod (2 ^ α))).somborIndex =
      max 0 (((Nat.totient (2 ^ α) : ℝ) - 4) / 2 * Real.sqrt 2) := by
  rw [somborIndex_cleanGraph₂_zmod_two_pow hα]
  have hsqrt : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  by_cases hle : α ≤ 2
  · simp only [hle, ↓reduceIte]
    symm
    apply max_eq_left
    rcases (show α = 1 ∨ α = 2 by omega) with rfl | rfl
    · have htot : Nat.totient (2 ^ 1) = 1 := by decide
      rw [htot]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hsqrt
    · have htot : Nat.totient (2 ^ 2) = 2 := by decide
      rw [htot]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hsqrt
  · simp only [hle, ↓reduceIte]
    symm
    apply max_eq_right
    have h4 : 4 ≤ Nat.totient (2 ^ α) := by
      rw [Nat.totient_prime_pow Nat.prime_two hα]
      have hpow : 4 ≤ 2 ^ (α - 1) :=
        calc
          4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ (α - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hsub : (0 : ℝ) ≤ ((Nat.totient (2 ^ α) : ℝ) - 4) / 2 := by
      have h4r : (4 : ℝ) ≤ (Nat.totient (2 ^ α) : ℝ) := by exact_mod_cast h4
      linarith
    exact mul_nonneg hsub hsqrt

end TwoPow

section MulTwoPrimePow

private lemma card_primeFactors_eq_two_of_mul_prime_pow {n p q α β : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hα : 0 < α) (hβ : 0 < β) (hn : n = p ^ α * q ^ β) :
    Fintype.card n.primeFactors = 2 := by
  have hcop : Nat.Coprime (p ^ α) (q ^ β) := Nat.coprime_pow_primes α β hp hq hpq
  rw [Fintype.card_coe, hn, Nat.Coprime.primeFactors_mul hcop,
    Nat.primeFactors_prime_pow hα.ne' hp, Nat.primeFactors_prime_pow hβ.ne' hq,
    Finset.singleton_union, Finset.card_pair hpq]

/-- For distinct primes `p ≠ q` and positive exponents `0 < α`, `0 < β` with `n = p ^ α * q ^ β`,
explicit six-term Sombor index formula for `cleanGraph₂ (ZMod n)` in terms of `Nat.totient n` and
`Fintype.card (selfInverseSet (ZMod n))`. -/
theorem somborIndex_cleanGraph₂_zmod_mul_prime_pow {n p q α β : ℕ} [NeZero n]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hα : 0 < α) (hβ : 0 < β)
    (hn : n = p ^ α * q ^ β) :
    (cleanGraph₂ (ZMod n)).somborIndex =
      (3 / 2 : ℝ) * Real.sqrt 2 *
        ((Nat.totient n : ℝ) - (Fintype.card (selfInverseSet (ZMod n)) : ℝ)) +
      2 * (Fintype.card (selfInverseSet (ZMod n)) : ℝ) *
        Real.sqrt (4 + (1 + (Nat.totient n : ℝ)) ^ 2) +
      2 * ((Nat.totient n : ℝ) - (Fintype.card (selfInverseSet (ZMod n)) : ℝ)) *
        Real.sqrt (9 + (2 + (Nat.totient n : ℝ)) ^ 2) +
      Real.sqrt 2 *
        ((Nat.totient n : ℝ) - (Fintype.card (selfInverseSet (ZMod n)) : ℝ)) *
        (2 + (Nat.totient n : ℝ)) *
        ((Nat.totient n : ℝ) - (Fintype.card (selfInverseSet (ZMod n)) : ℝ) + 1) +
      (Fintype.card (selfInverseSet (ZMod n)) : ℝ) ^ 2 * Real.sqrt 2 *
        (1 + (Nat.totient n : ℝ)) +
      2 * (Fintype.card (selfInverseSet (ZMod n)) : ℝ) *
        ((Nat.totient n : ℝ) - (Fintype.card (selfInverseSet (ZMod n)) : ℝ)) *
        Real.sqrt (2 * (Nat.totient n : ℝ) ^ 2 + 6 * (Nat.totient n : ℝ) + 5) := by
  rw [somborIndex_cleanGraph₂_eq (primePowPiRingEquiv n), somborIndex_cleanGraph₂_pi,
    card_primeFactors_eq_two_of_mul_prime_pow hp hq hpq hα hβ hn, card_units_primePowPi,
    card_selfInverseSet_primePowPi]
  set φ := Nat.totient n
  set r := Fintype.card (selfInverseSet (ZMod n))
  have hphi : 1 ≤ φ := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hsi1 : cleanDegreeSelfInv 2 φ 1 = φ + 1 := by rw [cleanDegreeSelfInv_def]; omega
  have hsi2 : cleanDegreeSelfInv 2 φ 2 = 2 := by rw [cleanDegreeSelfInv_def]; omega
  have hns1 : cleanDegreeNonSelfInv 2 φ 1 = φ + 2 := by rw [cleanDegreeNonSelfInv_def]; omega
  have hns2 : cleanDegreeNonSelfInv 2 φ 2 = 3 := by rw [cleanDegreeNonSelfInv_def]; omega
  rw [hIcc]
  simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    (show ((1 : ℕ) = 2) ↔ False by decide), (show ((2 : ℕ) = 1) ↔ False by decide),
    ↓reduceIte, hsi1, hsi2, hns1, hns2]
  have hc11 : (Nat.choose 2 1 * Nat.choose (2 - 1) 1 : ℝ) = 2 := by norm_num
  have hc12 : (Nat.choose 2 1 * Nat.choose (2 - 1) 2 : ℝ) = 0 := by norm_num
  have hc21 : (Nat.choose 2 2 * Nat.choose (2 - 2) 1 : ℝ) = 0 := by norm_num
  have hc22 : (Nat.choose 2 2 * Nat.choose (2 - 2) 2 : ℝ) = 0 := by norm_num
  have hi11 : ((Nat.choose 2 1 * Nat.choose 2 1 - Nat.choose 2 1 * Nat.choose (2 - 1) 1 -
      Nat.choose 2 1 : ℕ) : ℝ) = 0 := by norm_num
  have hi12 : ((Nat.choose 2 1 * Nat.choose 2 2 - Nat.choose 2 1 * Nat.choose (2 - 1) 2 -
      0 : ℕ) : ℝ) = 2 := by norm_num
  have hi21 : ((Nat.choose 2 2 * Nat.choose 2 1 - Nat.choose 2 2 * Nat.choose (2 - 2) 1 -
      0 : ℕ) : ℝ) = 2 := by norm_num
  have hi22 : ((Nat.choose 2 2 * Nat.choose 2 2 - Nat.choose 2 2 * Nat.choose (2 - 2) 2 -
      Nat.choose 2 2 : ℕ) : ℝ) = 0 := by norm_num
  have hch1 : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
  have hch2 : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
  rw [hc11, hc12, hc21, hc22, hi11, hi12, hi21, hi22, hch1, hch2]
  have hw_si11 : SimpleGraph.somborWeight ((φ + 1 : ℕ) : ℝ) ((φ + 1 : ℕ) : ℝ) =
      Real.sqrt 2 * (1 + (φ : ℝ)) := by
    rw [SimpleGraph.somborWeight_self (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]
    ring
  have hw_ns11 : SimpleGraph.somborWeight ((φ + 2 : ℕ) : ℝ) ((φ + 2 : ℕ) : ℝ) =
      Real.sqrt 2 * (2 + (φ : ℝ)) := by
    rw [SimpleGraph.somborWeight_self (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_ofNat]
    ring
  have hw_mix11 : SimpleGraph.somborWeight ((φ + 1 : ℕ) : ℝ) ((φ + 2 : ℕ) : ℝ) =
      Real.sqrt (2 * (φ : ℝ) ^ 2 + 6 * (φ : ℝ) + 5) := by
    rw [SimpleGraph.somborWeight_def, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    exact congrArg Real.sqrt (by ring)
  have hw_si12 : SimpleGraph.somborWeight ((φ + 1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) =
      Real.sqrt (4 + (1 + (φ : ℝ)) ^ 2) := by
    rw [SimpleGraph.somborWeight_def, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    exact congrArg Real.sqrt (by ring)
  have hw_si21 : SimpleGraph.somborWeight ((2 : ℕ) : ℝ) ((φ + 1 : ℕ) : ℝ) =
      Real.sqrt (4 + (1 + (φ : ℝ)) ^ 2) := by
    rw [SimpleGraph.somborWeight_comm, hw_si12]
  have hw_ns12 : SimpleGraph.somborWeight ((φ + 2 : ℕ) : ℝ) ((3 : ℕ) : ℝ) =
      Real.sqrt (9 + (2 + (φ : ℝ)) ^ 2) := by
    rw [SimpleGraph.somborWeight_def, Nat.cast_add, Nat.cast_ofNat, Nat.cast_ofNat]
    exact congrArg Real.sqrt (by ring)
  have hw_ns21 : SimpleGraph.somborWeight ((3 : ℕ) : ℝ) ((φ + 2 : ℕ) : ℝ) =
      Real.sqrt (9 + (2 + (φ : ℝ)) ^ 2) := by
    rw [SimpleGraph.somborWeight_comm, hw_ns12]
  rw [hw_si11, hw_ns11, hw_mix11, hw_si12, hw_si21, hw_ns12, hw_ns21]
  push_cast
  ring

/-- Direct `[Fact p.Prime] [Fact q.Prime]` form of the six-term Sombor index formula for
`cleanGraph₂ (ZMod (p ^ α * q ^ β))` when `p ≠ q`, `0 < α`, and `0 < β`. -/
theorem somborIndex_cleanGraph₂_zmod_prime_pow_mul_prime_pow {p q α β : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (hα : 0 < α) (hβ : 0 < β) :
    (cleanGraph₂ (ZMod (p ^ α * q ^ β))).somborIndex =
      (3 / 2 : ℝ) * Real.sqrt 2 *
        ((Nat.totient (p ^ α * q ^ β) : ℝ) -
          (Fintype.card (selfInverseSet (ZMod (p ^ α * q ^ β))) : ℝ)) +
      2 * (Fintype.card (selfInverseSet (ZMod (p ^ α * q ^ β))) : ℝ) *
        Real.sqrt (4 + (1 + (Nat.totient (p ^ α * q ^ β) : ℝ)) ^ 2) +
      2 * ((Nat.totient (p ^ α * q ^ β) : ℝ) -
        (Fintype.card (selfInverseSet (ZMod (p ^ α * q ^ β))) : ℝ)) *
        Real.sqrt (9 + (2 + (Nat.totient (p ^ α * q ^ β) : ℝ)) ^ 2) +
      Real.sqrt 2 *
        ((Nat.totient (p ^ α * q ^ β) : ℝ) -
          (Fintype.card (selfInverseSet (ZMod (p ^ α * q ^ β))) : ℝ)) *
        (2 + (Nat.totient (p ^ α * q ^ β) : ℝ)) *
        ((Nat.totient (p ^ α * q ^ β) : ℝ) -
          (Fintype.card (selfInverseSet (ZMod (p ^ α * q ^ β))) : ℝ) + 1) +
      (Fintype.card (selfInverseSet (ZMod (p ^ α * q ^ β))) : ℝ) ^ 2 * Real.sqrt 2 *
        (1 + (Nat.totient (p ^ α * q ^ β) : ℝ)) +
      2 * (Fintype.card (selfInverseSet (ZMod (p ^ α * q ^ β))) : ℝ) *
        ((Nat.totient (p ^ α * q ^ β) : ℝ) -
          (Fintype.card (selfInverseSet (ZMod (p ^ α * q ^ β))) : ℝ)) *
        Real.sqrt (2 * (Nat.totient (p ^ α * q ^ β) : ℝ) ^ 2 +
          6 * (Nat.totient (p ^ α * q ^ β) : ℝ) + 5) :=
  somborIndex_cleanGraph₂_zmod_mul_prime_pow Fact.out Fact.out hpq hα hβ rfl

/-- Evaluation of the Sombor index of `cleanGraph₂ (ZMod 24)`:
`SO(Cl_2(ℤ_{24})) = 16 √85 + 576 √2`. -/
theorem somborIndex_cleanGraph₂_zmod_twentyFour :
    (cleanGraph₂ (ZMod 24)).somborIndex = 16 * Real.sqrt 85 + 576 * Real.sqrt 2 := by
  rw [somborIndex_cleanGraph₂_zmod_mul_prime_pow (n := 24) (p := 2) (q := 3) (α := 3) (β := 1)
    Nat.prime_two Nat.prime_three (by decide) (by decide) (by decide) (by decide)]
  have hphi : Nat.totient 24 = 8 := by decide
  have hr : Fintype.card (selfInverseSet (ZMod 24)) = 8 := by
    simpa using zmod_card_selfInverseSet_of_eq_two_pow_mul_prod_odd_prime_pow
      (n := 24) (m := 3) (k := 1) (p := fun _ ↦ 3) (α := fun _ ↦ 1)
      (fun _ ↦ Nat.prime_three) (fun _ ↦ by decide) (Function.injective_of_subsingleton _)
      (fun _ ↦ by decide) (by decide)
  rw [hphi, hr]
  have h85 : (4 : ℝ) + (1 + ((8 : ℕ) : ℝ)) ^ 2 = 85 := by norm_num
  rw [h85]
  push_cast
  ring

end MulTwoPrimePow

end Papers.arxiv_2505_10090

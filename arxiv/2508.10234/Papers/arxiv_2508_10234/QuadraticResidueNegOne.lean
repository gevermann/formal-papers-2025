module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Bachman, "An Unimaginative Proof of
   Fermat's Two Squares Theorem", arXiv:2508.10234 (v1), https://arxiv.org/abs/2508.10234.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quadratic Residue `-1` Modulo Primes `p ≡ 1 (mod 4)` via Pairing

This module formalizes the opening pairing proof from `main.tex`
(`arXiv:2508.10234v1`, paragraph 2) showing that `-1` is a quadratic residue modulo every prime
`p ≡ 1 (mod 4)`:

1. The set `S = {2, 3, ..., p - 2}` has cardinality `p - 3 ≡ 2 (mod 4)` and partitions into
   `(p - 3) / 2` (an odd number of) 2-element pairs `{u, v}` with `u * v ≡ 1 [MOD p]`, so
   `∏ x ∈ S, (x : ZMod p) = 1`.
2. Consequently, `S` cannot be partitioned into 2-element parts `{u', v'}` satisfying
   `u' * v' ≡ -1 [ZMOD p]` (as any such partition would yield `∏ x ∈ S, (x : ZMod p) = -1` on
   an odd number of parts, impossible for `p ≥ 5`).
3. Hence some `u ∈ S` satisfies `modInv p u = p - u`, equivalently `(u : ZMod p) ^ 2 = -1` and
   `p ∣ u ^ 2 + 1`.

## Main declarations

- `Papers.arxiv_2508_10234.innerResidueSet`: the interval `{2, ..., p - 2}`.
- `Papers.arxiv_2508_10234.modInv`, `Papers.arxiv_2508_10234.invPair`,
  `Papers.arxiv_2508_10234.invPartition`: modular inverse pairing on `innerResidueSet p`.
- `Papers.arxiv_2508_10234.invPartition_is_odd_pair_partition`,
  `Papers.arxiv_2508_10234.prod_innerResidueSet_eq_one`,
  `Papers.arxiv_2508_10234.no_negOnePairPartition`: oddness of the reciprocal partition and
  impossibility of a `-1`-reciprocal 2-element partition.
- `Papers.arxiv_2508_10234.exists_invPair_compl_eq`,
  `Papers.arxiv_2508_10234.exists_sq_add_one_dvd`: existence of `u ∈ {2, ..., p - 2}` with
  `modInv p u = p - u` and `p ∣ u ^ 2 + 1`.
- `Papers.arxiv_2508_10234.exists_sq_eq_neg_one_of_eq_sq_add_sq`: necessity of `-1` being a
  quadratic residue modulo any prime `p = a ^ 2 + b ^ 2` (`main.tex:47`).

## Source correspondence

- `main.tex`, lines 47–48 (`arXiv:2508.10234v1`): pairing
  verification that `-1` is a quadratic residue modulo every prime `p ≡ 1 (mod 4)` and necessity
  for `p = a ^ 2 + b ^ 2`.
-/

public section

namespace Papers.arxiv_2508_10234

/-! ### The Set `{2, 3, ..., p - 2}` and Modular Inverse Pairs -/

/-- The finite set of intermediate residues `{2, 3, ..., p - 2}` modulo `p`. -/
def innerResidueSet (p : ℕ) : Finset ℕ :=
  Finset.Icc 2 (p - 2)

/-- Definitional unfolding of `innerResidueSet`. -/
theorem innerResidueSet_def (p : ℕ) : innerResidueSet p = Finset.Icc 2 (p - 2) := by
  unfold innerResidueSet
  rfl

@[simp]
theorem mem_innerResidueSet_iff {p x : ℕ} :
    x ∈ innerResidueSet p ↔ 2 ≤ x ∧ x ≤ p - 2 := by
  simp only [innerResidueSet_def, Finset.mem_Icc]

/-- Every prime `p ≡ 1 (mod 4)` satisfies `5 ≤ p`. -/
theorem five_le_of_prime_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    5 ≤ p := by
  have h2 : 2 ≤ p := hp.two_le
  omega

/-- Cardinality of `innerResidueSet p` for a prime `p ≡ 1 (mod 4)`. -/
theorem card_innerResidueSet {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    (innerResidueSet p).card = p - 3 := by
  have h5 := five_le_of_prime_mod_four_eq_one hp hp4
  rw [innerResidueSet_def, Nat.card_Icc]
  omega

/-- The set `{2, ..., p - 2}` has even cardinality and an odd half-cardinality `(p - 3) / 2`. -/
theorem odd_half_card_innerResidueSet {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    Even (innerResidueSet p).card ∧ Odd ((innerResidueSet p).card / 2) := by
  rw [card_innerResidueSet hp hp4]
  have h5 := five_le_of_prime_mod_four_eq_one hp hp4
  refine ⟨⟨(p - 3) / 2, ?_⟩, ⟨(p - 3) / 4, ?_⟩⟩ <;> omega

/-- Canonical representative in `{0, ..., p - 1}` of the multiplicative inverse modulo `p`. -/
def modInv (p x : ℕ) : ℕ :=
  ((x : ZMod p)⁻¹).val

/-- Definitional unfolding of `modInv`. -/
theorem modInv_def (p x : ℕ) : modInv p x = ((x : ZMod p)⁻¹).val := by
  unfold modInv
  rfl

private lemma zmod_ne_zero_of_mem_inner {p x : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hx : x ∈ innerResidueSet p) : (x : ZMod p) ≠ 0 := by
  have h5 := five_le_of_prime_mod_four_eq_one hp hp4
  rw [mem_innerResidueSet_iff] at hx
  have hlt : x < p := by omega
  have hpos : 0 < x := by omega
  intro hz
  rw [ZMod.natCast_eq_zero_iff] at hz
  have hdvd : p ≤ x := Nat.le_of_dvd hpos hz
  omega

/-- Modulo a prime `p ≡ 1 (mod 4)`, `(x : ZMod p) * (modInv p x : ZMod p) = 1` for
`x ∈ innerResidueSet p`. -/
theorem mul_modInv_zmod {p x : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hx : x ∈ innerResidueSet p) :
    (x : ZMod p) * (modInv p x : ZMod p) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [modInv_def, ZMod.natCast_zmod_val]
  exact mul_inv_cancel₀ (zmod_ne_zero_of_mem_inner hp hp4 hx)

/-- Modulo a prime `p ≡ 1 (mod 4)`, `x * modInv p x ≡ 1 [MOD p]` for
`x ∈ innerResidueSet p`. -/
theorem mul_modInv_modEq {p x : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hx : x ∈ innerResidueSet p) :
    x * modInv p x ≡ 1 [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa only [Nat.cast_mul, Nat.cast_one] using mul_modInv_zmod hp hp4 hx

/-- `modInv p` maps `innerResidueSet p` into itself. -/
theorem modInv_mem_innerResidueSet {p x : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hx : x ∈ innerResidueSet p) :
    modInv p x ∈ innerResidueSet p := by
  have : Fact p.Prime := ⟨hp⟩
  have h5 := five_le_of_prime_mod_four_eq_one hp hp4
  have hlt : modInv p x < p := by
    rw [modInv_def]
    exact ZMod.val_lt _
  have hmul := mul_modInv_zmod hp hp4 hx
  have hne0 : modInv p x ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, mul_zero] at hmul
    exact zero_ne_one hmul
  have hne1 : modInv p x ≠ 1 := by
    intro h1
    rw [h1, Nat.cast_one, mul_one] at hmul
    have hx_sub : ((x - 1 : ℕ) : ZMod p) = 0 := by
      rw [mem_innerResidueSet_iff] at hx
      rw [Nat.cast_sub (by omega), Nat.cast_one, hmul, sub_self]
    have hdvd : p ∣ x - 1 := (ZMod.natCast_eq_zero_iff (x - 1) p).mp hx_sub
    rw [mem_innerResidueSet_iff] at hx
    have hle : p ≤ x - 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hne_neg1 : modInv p x ≠ p - 1 := by
    intro hn
    have hn_cast : (modInv p x : ZMod p) = -1 := by
      rw [hn, Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_self, zero_sub]
    rw [hn_cast, mul_neg_one] at hmul
    have hx_add : ((x + 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, Nat.cast_one]
      linear_combination -hmul
    have hdvd : p ∣ x + 1 := (ZMod.natCast_eq_zero_iff (x + 1) p).mp hx_add
    rw [mem_innerResidueSet_iff] at hx
    have hle : p ≤ x + 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  rw [mem_innerResidueSet_iff]
  omega

/-- `modInv p` is an involution on `innerResidueSet p`. -/
theorem modInv_modInv {p x : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hx : x ∈ innerResidueSet p) :
    modInv p (modInv p x) = x := by
  have : Fact p.Prime := ⟨hp⟩
  have h5 := five_le_of_prime_mod_four_eq_one hp hp4
  rw [modInv_def, modInv_def, ZMod.natCast_zmod_val, inv_inv]
  rw [mem_innerResidueSet_iff] at hx
  exact ZMod.val_natCast_of_lt (by omega)

/-- Every `x ∈ innerResidueSet p` differs from its modular inverse `modInv p x`. -/
theorem modInv_ne_self {p x : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hx : x ∈ innerResidueSet p) :
    modInv p x ≠ x := by
  have : Fact p.Prime := ⟨hp⟩
  have h5 := five_le_of_prime_mod_four_eq_one hp hp4
  intro heq
  have hsq : (x : ZMod p) ^ 2 = 1 := by
    rw [sq]
    have hmul := mul_modInv_zmod hp hp4 hx
    rwa [heq] at hmul
  have hsplit : (x : ZMod p) = 1 ∨ (x : ZMod p) = -1 := by
    have hmul0 : ((x : ZMod p) - 1) * ((x : ZMod p) + 1) = 0 := by
      calc
        ((x : ZMod p) - 1) * ((x : ZMod p) + 1) = (x : ZMod p) ^ 2 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hsq
    rcases mul_eq_zero.mp hmul0 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  rw [mem_innerResidueSet_iff] at hx
  rcases hsplit with h1 | h2
  · have hx_sub : ((x - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one, h1, sub_self]
    have hdvd : p ∣ x - 1 := (ZMod.natCast_eq_zero_iff (x - 1) p).mp hx_sub
    have hle : p ≤ x - 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hx_add : ((x + 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, h2, neg_add_cancel]
    have hdvd : p ∣ x + 1 := (ZMod.natCast_eq_zero_iff (x + 1) p).mp hx_add
    have hle : p ≤ x + 1 := Nat.le_of_dvd (by omega) hdvd
    omega

/-! ### Partition into Reciprocal Pairs and Impossibility of `-1`-Pairs -/

/-- The 2-element reciprocal pair `{x, modInv p x}`. -/
def invPair (p x : ℕ) : Finset ℕ :=
  {x, modInv p x}

/-- Definitional unfolding of `invPair`. -/
theorem invPair_def (p x : ℕ) : invPair p x = {x, modInv p x} := by
  unfold invPair
  rfl

/-- The partition of `innerResidueSet p` into 2-element reciprocal pairs. -/
def invPartition (p : ℕ) : Finset (Finset ℕ) :=
  (innerResidueSet p).image (invPair p)

/-- Definitional unfolding of `invPartition`. -/
theorem invPartition_def (p : ℕ) :
    invPartition p = (innerResidueSet p).image (invPair p) := by
  unfold invPartition
  rfl

private lemma invPair_eq_of_mem {p x y : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hx : x ∈ innerResidueSet p) (hy : y ∈ invPair p x) :
    invPair p y = invPair p x := by
  rw [invPair_def, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · rfl
  · rw [invPair_def, invPair_def, modInv_modInv hp hp4 hx, Finset.pair_comm]

/-- `invPartition p` partitions `innerResidueSet p` into an odd number of 2-element pairs
`{u, v}` satisfying `u * v ≡ 1 [MOD p]` (and `(u : ZMod p) * (v : ZMod p) = 1`). -/
theorem invPartition_is_odd_pair_partition {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    (∀ P ∈ invPartition p, P.card = 2 ∧ P ⊆ innerResidueSet p ∧
      ∃ u v : ℕ, u ≠ v ∧ P = {u, v} ∧ u * v ≡ 1 [MOD p]) ∧
    (invPartition p : Set (Finset ℕ)).PairwiseDisjoint id ∧
    (invPartition p).biUnion id = innerResidueSet p ∧
    Odd (invPartition p).card := by
  have hparts : ∀ P ∈ invPartition p, P.card = 2 ∧ P ⊆ innerResidueSet p ∧
      ∃ u v : ℕ, u ≠ v ∧ P = {u, v} ∧ u * v ≡ 1 [MOD p] := by
    intro P hP
    rw [invPartition_def, Finset.mem_image] at hP
    obtain ⟨x, hx, rfl⟩ := hP
    have hne : x ≠ modInv p x := (modInv_ne_self hp hp4 hx).symm
    refine ⟨?_, ?_, x, modInv p x, hne, invPair_def p x, mul_modInv_modEq hp hp4 hx⟩
    · rw [invPair_def, Finset.card_pair hne]
    · intro z hz
      rw [invPair_def, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact modInv_mem_innerResidueSet hp hp4 hx
  have hdisj : (invPartition p : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro P hP Q hQ hPQ
    change Disjoint P Q
    rw [Finset.disjoint_left]
    intro z hzP hzQ
    rw [invPartition_def, Finset.mem_coe, Finset.mem_image] at hP hQ
    obtain ⟨x, hx, rfl⟩ := hP
    obtain ⟨y, hy, rfl⟩ := hQ
    have h1 := invPair_eq_of_mem hp hp4 hx hzP
    have h2 := invPair_eq_of_mem hp hp4 hy hzQ
    exact hPQ (h1.symm.trans h2)
  have hunion : (invPartition p).biUnion id = innerResidueSet p := by
    ext z
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨P, hP, hzP⟩
      exact (hparts P hP).2.1 hzP
    · intro hz
      refine ⟨invPair p z, Finset.mem_image_of_mem _ hz, ?_⟩
      rw [invPair_def]
      exact Finset.mem_insert_self z _
  have hcard : (innerResidueSet p).card = (invPartition p).card * 2 := by
    rw [← hunion, Finset.card_biUnion hdisj]
    calc
      ∑ P ∈ invPartition p, P.card = ∑ _P ∈ invPartition p, 2 :=
        Finset.sum_congr rfl fun P hP ↦ (hparts P hP).1
      _ = (invPartition p).card * 2 := by simp
  have hodd : Odd (invPartition p).card := by
    have hhalf := (odd_half_card_innerResidueSet hp hp4).2
    rwa [hcard, Nat.mul_div_cancel _ zero_lt_two] at hhalf
  exact ⟨hparts, hdisj, hunion, hodd⟩

/-- Consequently, the product of all elements of `{2, ..., p - 2}` modulo `p` is `1`. -/
theorem prod_innerResidueSet_eq_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∏ x ∈ innerResidueSet p, (x : ZMod p) = 1 := by
  obtain ⟨hparts, hdisj, hunion, _⟩ := invPartition_is_odd_pair_partition hp hp4
  rw [← hunion, Finset.prod_biUnion hdisj]
  refine Finset.prod_eq_one fun P hP ↦ ?_
  obtain ⟨_, _, u, v, huv, rfl, hmod⟩ := hparts P hP
  change ∏ i ∈ ({u, v} : Finset ℕ), (i : ZMod p) = 1
  rw [Finset.prod_pair huv]
  rw [← ZMod.natCast_eq_natCast_iff] at hmod
  simpa only [Nat.cast_mul, Nat.cast_one] using hmod

/-- Predicate expressing that `parts` partitions `innerResidueSet p` into 2-element sets
`{u', v'}` with `u' * v' ≡ -1 [MOD p]` (as elements of `ZMod p`). -/
def IsNegOnePairPartition (p : ℕ) (parts : Finset (Finset ℕ)) : Prop :=
  (∀ P ∈ parts, P.card = 2 ∧ P ⊆ innerResidueSet p ∧
    ∃ u v : ℕ, u ≠ v ∧ P = {u, v} ∧ (u : ZMod p) * (v : ZMod p) = -1) ∧
  (parts : Set (Finset ℕ)).PairwiseDisjoint id ∧
  parts.biUnion id = innerResidueSet p

/-- Definitional unfolding of `IsNegOnePairPartition`. -/
theorem isNegOnePairPartition_def (p : ℕ) (parts : Finset (Finset ℕ)) :
    IsNegOnePairPartition p parts ↔
      (∀ P ∈ parts, P.card = 2 ∧ P ⊆ innerResidueSet p ∧
        ∃ u v : ℕ, u ≠ v ∧ P = {u, v} ∧ (u : ZMod p) * (v : ZMod p) = -1) ∧
      (parts : Set (Finset ℕ)).PairwiseDisjoint id ∧
      parts.biUnion id = innerResidueSet p := by
  unfold IsNegOnePairPartition
  rfl

/-- `innerResidueSet p` cannot be partitioned into 2-element pairs `{u', v'}` with
`u' * v' ≡ -1 (mod p)`. -/
theorem no_negOnePairPartition {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ¬ ∃ parts : Finset (Finset ℕ), IsNegOnePairPartition p parts := by
  rintro ⟨parts, hspec⟩
  rw [isNegOnePairPartition_def] at hspec
  obtain ⟨hparts, hdisj, hunion⟩ := hspec
  have hprod_neg : ∏ x ∈ innerResidueSet p, (x : ZMod p) = (-1 : ZMod p) ^ parts.card := by
    rw [← hunion, Finset.prod_biUnion hdisj]
    calc
      ∏ P ∈ parts, ∏ x ∈ id P, (x : ZMod p) = ∏ _P ∈ parts, (-1 : ZMod p) := by
        refine Finset.prod_congr rfl fun P hP ↦ ?_
        obtain ⟨_, _, u, v, huv, rfl, hmul⟩ := hparts P hP
        change ∏ x ∈ ({u, v} : Finset ℕ), (x : ZMod p) = -1
        rw [Finset.prod_pair huv, hmul]
      _ = (-1 : ZMod p) ^ parts.card := Finset.prod_const _
  have hcard : (innerResidueSet p).card = parts.card * 2 := by
    rw [← hunion, Finset.card_biUnion hdisj]
    calc
      ∑ P ∈ parts, P.card = ∑ _P ∈ parts, 2 := Finset.sum_congr rfl fun P hP ↦ (hparts P hP).1
      _ = parts.card * 2 := by simp
  have hodd : Odd parts.card := by
    have hhalf := (odd_half_card_innerResidueSet hp hp4).2
    rwa [hcard, Nat.mul_div_cancel _ zero_lt_two] at hhalf
  rw [prod_innerResidueSet_eq_one hp hp4, hodd.neg_one_pow] at hprod_neg
  have h2dvd : p ∣ 2 := by
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      have : (2 : ZMod p) = (1 : ZMod p) - (-1 : ZMod p) := by ring
      simpa only [Nat.cast_ofNat] using this.trans (by rw [← hprod_neg, sub_self])
    exact (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have h5 := five_le_of_prime_mod_four_eq_one hp hp4
  have hle : p ≤ 2 := Nat.le_of_dvd zero_lt_two h2dvd
  omega

/-- Existence of a pair `{u, modInv p u}` in `innerResidueSet p` with `modInv p u = p - u`. -/
theorem exists_invPair_compl_eq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ u ∈ innerResidueSet p, modInv p u = p - u := by
  have : Fact p.Prime := ⟨hp⟩
  have h5 := five_le_of_prime_mod_four_eq_one hp hp4
  by_contra hnone
  push Not at hnone
  let negInv (x : ℕ) : ℕ := p - modInv p x
  let negPair (x : ℕ) : Finset ℕ := {x, negInv x}
  let parts : Finset (Finset ℕ) := (innerResidueSet p).image negPair
  have hnegInv_mem : ∀ {x}, x ∈ innerResidueSet p → negInv x ∈ innerResidueSet p := by
    intro x hx
    have hv := modInv_mem_innerResidueSet hp hp4 hx
    rw [mem_innerResidueSet_iff] at hv ⊢
    dsimp only [negInv]
    omega
  have hnegInv_mul : ∀ {x}, x ∈ innerResidueSet p →
      (x : ZMod p) * (negInv x : ZMod p) = -1 := by
    intro x hx
    have hv := modInv_mem_innerResidueSet hp hp4 hx
    rw [mem_innerResidueSet_iff] at hv
    have hcast : (negInv x : ZMod p) = -(modInv p x : ZMod p) := by
      dsimp only [negInv]
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [hcast, mul_neg, mul_modInv_zmod hp hp4 hx]
  have hnegInv_ne : ∀ {x}, x ∈ innerResidueSet p → negInv x ≠ x := by
    intro x hx hEq
    apply hnone x hx
    have hx_mem := hx
    rw [mem_innerResidueSet_iff] at hx_mem
    dsimp only [negInv] at hEq
    have hv := modInv_mem_innerResidueSet hp hp4 hx
    rw [mem_innerResidueSet_iff] at hv
    omega
  have hnegInv_invol : ∀ {x}, x ∈ innerResidueSet p → negInv (negInv x) = x := by
    intro x hx
    have hnx := hnegInv_mem hx
    have h1 := hnegInv_mul hx
    have h2 := hnegInv_mul hnx
    have hEqZ : (negInv (negInv x) : ZMod p) = (x : ZMod p) := by
      have hne0 : (negInv x : ZMod p) ≠ 0 := zmod_ne_zero_of_mem_inner hp hp4 hnx
      apply mul_left_cancel₀ hne0
      rw [h2, mul_comm, h1]
    rw [mem_innerResidueSet_iff] at hx
    have hnn := hnegInv_mem hnx
    rw [mem_innerResidueSet_iff] at hnn
    have hv := congrArg ZMod.val hEqZ
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  have hpair_eq : ∀ {x y}, x ∈ innerResidueSet p → y ∈ negPair x → negPair y = negPair x := by
    intro x y hx hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · rfl
    · simp only [negPair, hnegInv_invol hx, Finset.pair_comm]
  apply no_negOnePairPartition hp hp4
  refine ⟨parts, ?_⟩
  rw [isNegOnePairPartition_def]
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    rw [Finset.mem_image] at hP
    obtain ⟨x, hx, rfl⟩ := hP
    have hne : x ≠ negInv x := (hnegInv_ne hx).symm
    refine ⟨Finset.card_pair hne, ?_, x, negInv x, hne, rfl, hnegInv_mul hx⟩
    intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hnegInv_mem hx
  · intro P hP Q hQ hPQ
    change Disjoint P Q
    rw [Finset.disjoint_left]
    intro z hzP hzQ
    rw [Finset.mem_coe, Finset.mem_image] at hP hQ
    obtain ⟨x, hx, rfl⟩ := hP
    obtain ⟨y, hy, rfl⟩ := hQ
    exact hPQ ((hpair_eq hx hzP).symm.trans (hpair_eq hy hzQ))
  · ext z
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨P, hP, hzP⟩
      rw [Finset.mem_image] at hP
      obtain ⟨x, hx, rfl⟩ := hP
      change z ∈ negPair x at hzP
      rw [Finset.mem_insert, Finset.mem_singleton] at hzP
      rcases hzP with rfl | rfl
      · exact hx
      · exact hnegInv_mem hx
    · intro hz
      refine ⟨negPair z, Finset.mem_image_of_mem _ hz, Finset.mem_insert_self z _⟩

/-- **Quadratic residue `-1` modulo primes `p ≡ 1 (mod 4)`**: there exists `u ∈ {2, ..., p - 2}`
such that `(u : ZMod p) ^ 2 = -1` and `p ∣ u ^ 2 + 1`. -/
theorem exists_sq_add_one_dvd {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ u ∈ innerResidueSet p, (u : ZMod p) ^ 2 = -1 ∧ p ∣ u ^ 2 + 1 := by
  have h5 := five_le_of_prime_mod_four_eq_one hp hp4
  obtain ⟨u, hu, hcompl⟩ := exists_invPair_compl_eq hp hp4
  have hu_mem := hu
  rw [mem_innerResidueSet_iff] at hu_mem
  have hmul : (u : ZMod p) * (modInv p u : ZMod p) = 1 := mul_modInv_zmod hp hp4 hu
  have hneg : (modInv p u : ZMod p) = -(u : ZMod p) := by
    rw [hcompl, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  have hsq : (u : ZMod p) ^ 2 = -1 := by
    have hmul' : -((u : ZMod p) * (u : ZMod p)) = 1 := by
      simpa only [hneg, mul_neg] using hmul
    rw [sq]
    exact eq_neg_of_add_eq_zero_left (by linear_combination -hmul')
  have hdvd : p ∣ u ^ 2 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one, hsq,
      neg_add_cancel]
  exact ⟨u, hu, hsq, hdvd⟩

/-- Necessity of `-1` being a quadratic residue (`main.tex:47`): if a prime `p` is expressed as
`p = a ^ 2 + b ^ 2` with positive integers `a, b`, then `-1` is a square in `ZMod p`. -/
theorem exists_sq_eq_neg_one_of_eq_sq_add_sq {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : p = a ^ 2 + b ^ 2) :
    ∃ u : ZMod p, u ^ 2 = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha_lt : a < p := by
    have h1 : a ≤ a ^ 2 := Nat.le_self_pow two_ne_zero a
    have h2 : 0 < b ^ 2 := Nat.pow_pos hb
    omega
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp hz
    have hle : p ≤ a := Nat.le_of_dvd ha hdvd
    omega
  have hsum : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
    have hcast : ((a ^ 2 + b ^ 2 : ℕ) : ZMod p) = 0 := by
      rw [← hab]
      exact ZMod.natCast_self p
    simpa only [Nat.cast_add, Nat.cast_pow] using hcast
  refine ⟨(b : ZMod p) * (a : ZMod p)⁻¹, ?_⟩
  have hb2 : (b : ZMod p) ^ 2 = -((a : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_right hsum
  rw [mul_pow, hb2, inv_pow]
  have ha2_ne : (a : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 ha0
  rw [neg_mul, mul_inv_cancel₀ ha2_ne]

end Papers.arxiv_2508_10234

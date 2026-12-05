module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipa Das, Sushant Kala, Arunabha
   Mukhopadhyay, Anwesh Ray, "On the distribution of shapes of pure quartic number fields",
   arXiv:2506.23766, https://arxiv.org/abs/2506.23766, DOI:
   https://doi.org/10.1017/S0013091526101515. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23766.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.MonotoneConvergence

import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Carefree Conditions, CRT Fiber Counts, and Odd-Prime Euler Product

This module formalizes the local arithmetic and Chinese Remainder Theorem machinery for the
carefree triple sieve in the pure quartic field distribution problem:

* Carefree predicates (`IsPrimeCarefree`, `IsNCarefree`, `IsCarefree`) and their equivalence with
  `IsTripleNorm` on signed natural-number triples.
* Prime-square local sets `localPrimeCarefree ℓ` and per-`b` fibers `localPrimeFiber ℓ b`, exact
  fiber cardinalities, and Lemma 4.7 (`(ℓ - 1) ^ 3 * (ℓ ^ 3 + 3 * ℓ ^ 2)`).
* `2`-adic local carefree fibers modulo `32`, `nCarefreeCountPerB`, `typeResidues`, `typeDensity`,
  negation symmetry, and the `8, 24 (mod 32)` fiber sum.
* CRT product decomposition of `omegaFiber n τ b` modulo `32 * n ^ 2` for odd squarefree `n`, and
  the normalized fiber identity relating `omegaFiber` to `alphaTrue`.
* Convergence and positivity of the odd-prime carefree Euler constant `carefreeEulerOdd`.

## Source correspondence

* Definition 4.6, Lemma 4.7, and the local/CRT calculations underlying Proposition 4.8 and
  Proposition 4.11 of `Apr_14.tex` (`arXiv:2506.23766`).
-/

public section

namespace Papers.arxiv_2506_23766

/-! ### Section 1: Carefree predicates -/

/-- A triple `(a, b, c)` is `ℓ`-carefree if `ℓ ^ 2` divides none of `a * b`, `b * c`, `c * a`. -/
def IsPrimeCarefree (ℓ a b c : ℕ) : Prop :=
  ¬ ℓ ^ 2 ∣ a * b ∧ ¬ ℓ ^ 2 ∣ b * c ∧ ¬ ℓ ^ 2 ∣ c * a

@[simp]
theorem isPrimeCarefree_iff (ℓ a b c : ℕ) :
    IsPrimeCarefree ℓ a b c ↔ ¬ ℓ ^ 2 ∣ a * b ∧ ¬ ℓ ^ 2 ∣ b * c ∧ ¬ ℓ ^ 2 ∣ c * a := by
  rfl

/-- A triple `(a, b, c)` is `n`-carefree if it is `ℓ`-carefree for every prime `ℓ ∣ n`. -/
def IsNCarefree (n a b c : ℕ) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → IsPrimeCarefree ℓ a b c

@[simp]
theorem isNCarefree_iff (n a b c : ℕ) :
    IsNCarefree n a b c ↔ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → IsPrimeCarefree ℓ a b c := by
  rfl

/-- A triple `(a, b, c)` is carefree if `a * b`, `b * c`, and `c * a` are all squarefree. -/
def IsCarefree (a b c : ℕ) : Prop :=
  Squarefree (a * b) ∧ Squarefree (b * c) ∧ Squarefree (c * a)

@[simp]
theorem isCarefree_iff (a b c : ℕ) :
    IsCarefree a b c ↔ Squarefree (a * b) ∧ Squarefree (b * c) ∧ Squarefree (c * a) := by
  rfl

private lemma squarefree_iff_forall_prime_sq (n : ℕ) :
    Squarefree n ↔ ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ^ 2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  simp [sq]

/-- A triple is carefree iff it is `ℓ`-carefree for every prime `ℓ`. -/
theorem isCarefree_iff_forall_prime (a b c : ℕ) :
    IsCarefree a b c ↔ ∀ ℓ : ℕ, ℓ.Prime → IsPrimeCarefree ℓ a b c := by
  simp only [isCarefree_iff, isPrimeCarefree_iff, squarefree_iff_forall_prime_sq]
  exact ⟨fun ⟨h1, h2, h3⟩ ℓ hℓ ↦ ⟨h1 ℓ hℓ, h2 ℓ hℓ, h3 ℓ hℓ⟩,
    fun h ↦ ⟨fun ℓ hℓ ↦ (h ℓ hℓ).1, fun ℓ hℓ ↦ (h ℓ hℓ).2.1, fun ℓ hℓ ↦ (h ℓ hℓ).2.2⟩⟩

/-- A triple is carefree iff its entries are squarefree and pairwise coprime. -/
theorem isCarefree_iff_squarefree_coprime (a b c : ℕ) :
    IsCarefree a b c ↔
      Squarefree a ∧ Squarefree b ∧ Squarefree c ∧
        Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime c a := by
  simp only [isCarefree_iff, Nat.squarefree_mul_iff]
  tauto

/-- `IsTripleNorm` on positive `(a, b, c)` is equivalent to carefree with `¬ (a = 1 ∧ c = 1)`. -/
theorem isTripleNorm_natCast_iff {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsTripleNorm (a : ℤ) (b : ℤ) (c : ℤ) ↔ IsCarefree a b c ∧ ¬ (a = 1 ∧ c = 1) := by
  rw [isTripleNorm_iff, isCarefree_iff_squarefree_coprime, tripleValue_def]
  simp only [Int.squarefree_natCast, Nat.isCoprime_iff_coprime]
  have ha0 : (a : ℤ) ≠ 0 := by omega
  have hb0 : (0 : ℤ) < b := by omega
  have hc0 : (0 : ℤ) < c := by omega
  have hpos : (0 : ℤ) < (a : ℤ) * (b : ℤ) ^ 2 * (c : ℤ) ^ 3 := by positivity
  have hval : (a : ℤ) * (b : ℤ) ^ 2 * (c : ℤ) ^ 3 ≠ -4 := by omega
  constructor
  · rintro ⟨hsa, hsb, hsc, hab, hbc, hca, _, _, _, h11, _⟩
    exact ⟨⟨hsa, hsb, hsc, hab, hbc, hca⟩, fun ⟨ha1, hc1⟩ ↦ h11 ⟨by omega, by omega⟩⟩
  · rintro ⟨⟨hsa, hsb, hsc, hab, hbc, hca⟩, h11⟩
    exact ⟨hsa, hsb, hsc, hab, hbc, hca, hb0, hc0, ha0,
      fun ⟨ha1, hc1⟩ ↦ h11 ⟨by omega, by omega⟩, hval⟩

/-- `IsTripleNorm` on `(-a, b, c)` (`a, b, c > 0`) is equivalent to carefree minus `(1, 2, 1)`. -/
theorem isTripleNorm_neg_natCast_iff {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsTripleNorm (-(a : ℤ)) (b : ℤ) (c : ℤ) ↔ IsCarefree a b c ∧ ¬ (a = 1 ∧ b = 2 ∧ c = 1) := by
  rw [isTripleNorm_iff, isCarefree_iff_squarefree_coprime, tripleValue_def]
  have hsq_neg : Squarefree (-(a : ℤ)) ↔ Squarefree a := by
    rw [← Int.squarefree_natCast]
    exact ⟨fun h d hd ↦ h d (by simpa [dvd_neg] using hd),
      fun h d hd ↦ h d (by simpa [dvd_neg] using hd)⟩
  have hcop_ab : IsCoprime (-(a : ℤ)) (b : ℤ) ↔ Nat.Coprime a b := by
    rw [IsCoprime.neg_left_iff, Nat.isCoprime_iff_coprime]
  have hcop_ca : IsCoprime (c : ℤ) (-(a : ℤ)) ↔ Nat.Coprime c a := by
    rw [IsCoprime.neg_right_iff, Nat.isCoprime_iff_coprime]
  simp only [hsq_neg, Int.squarefree_natCast, hcop_ab, hcop_ca, Nat.isCoprime_iff_coprime]
  constructor
  · rintro ⟨hsa, hsb, hsc, hab, hbc, hca, _, _, _, _, hne4⟩
    refine ⟨⟨hsa, hsb, hsc, hab, hbc, hca⟩, fun ⟨ha1, hb2, hc1⟩ ↦ ?_⟩
    subst ha1; subst hb2; subst hc1
    exact hne4 (by norm_num)
  · rintro ⟨⟨hsa, hsb, hsc, hab, hbc, hca⟩, h121⟩
    refine ⟨hsa, hsb, hsc, hab, hbc, hca, by omega, by omega, by omega, by omega, fun heq ↦ ?_⟩
    have hnat : a * b ^ 2 * c ^ 3 = 4 := by
      have hZ : (a : ℤ) * (b : ℤ) ^ 2 * (c : ℤ) ^ 3 = 4 := by linarith
      exact_mod_cast hZ
    have hc1 : c = 1 := by
      by_contra h
      have h8 : 8 ≤ c ^ 3 := by simpa using Nat.pow_le_pow_left (show 2 ≤ c by omega) 3
      have : 1 ≤ a * b ^ 2 := by nlinarith
      nlinarith
    subst hc1
    simp only [one_pow, mul_one] at hnat
    have hb_le : b ≤ 2 := by
      by_contra h
      have : 3 ≤ b := by omega
      nlinarith
    rcases (by omega : b = 1 ∨ b = 2) with rfl | rfl
    · simp only [one_pow, mul_one] at hnat
      subst hnat
      have hu : IsUnit (2 : ℕ) := hsa 2 (by norm_num)
      simp at hu
    · exact h121 ⟨by omega, rfl, rfl⟩

/-! ### Section 2: Prime-square local sets and Lemma 4.7 -/

/-- The local `ℓ`-carefree set `A_ℓ ⊆ (ℤ / ℓ²ℤ)³` (empty for `ℓ = 0`). -/
def localPrimeCarefree (ℓ : ℕ) : Finset (ZMod (ℓ ^ 2) × ZMod (ℓ ^ 2) × ZMod (ℓ ^ 2)) :=
  if h : ℓ = 0 then ∅
  else
    have : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 h⟩
    Finset.univ.filter fun t ↦ t.1 * t.2.1 ≠ 0 ∧ t.2.1 * t.2.2 ≠ 0 ∧ t.2.2 * t.1 ≠ 0

/-- The per-`b` fiber `{(a, c) ∈ (ℤ / ℓ²ℤ)² | (a, b, c) ∈ A_ℓ}` (empty for `ℓ = 0`). -/
def localPrimeFiber (ℓ : ℕ) (b : ZMod (ℓ ^ 2)) : Finset (ZMod (ℓ ^ 2) × ZMod (ℓ ^ 2)) :=
  if h : ℓ = 0 then ∅
  else
    have : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 h⟩
    Finset.univ.filter fun p ↦ p.1 * b ≠ 0 ∧ b * p.2 ≠ 0 ∧ p.2 * p.1 ≠ 0

theorem mem_localPrimeCarefree_iff {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (t : ZMod (ℓ ^ 2) × ZMod (ℓ ^ 2) × ZMod (ℓ ^ 2)) :
    t ∈ localPrimeCarefree ℓ ↔ t.1 * t.2.1 ≠ 0 ∧ t.2.1 * t.2.2 ≠ 0 ∧ t.2.2 * t.1 ≠ 0 := by
  have : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 hℓ⟩
  simp [localPrimeCarefree, hℓ]

theorem mem_localPrimeFiber_iff {ℓ : ℕ} (hℓ : ℓ ≠ 0) (b : ZMod (ℓ ^ 2))
    (p : ZMod (ℓ ^ 2) × ZMod (ℓ ^ 2)) :
    p ∈ localPrimeFiber ℓ b ↔ p.1 * b ≠ 0 ∧ b * p.2 ≠ 0 ∧ p.2 * p.1 ≠ 0 := by
  have : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 hℓ⟩
  simp [localPrimeFiber, hℓ]

theorem mem_localPrimeFiber_natCast_iff {ℓ : ℕ} (hℓ : ℓ ≠ 0) (a b c : ℕ) :
    ((a : ZMod (ℓ ^ 2)), (c : ZMod (ℓ ^ 2))) ∈ localPrimeFiber ℓ (b : ZMod (ℓ ^ 2)) ↔
      IsPrimeCarefree ℓ a b c := by
  rw [mem_localPrimeFiber_iff hℓ, isPrimeCarefree_iff]
  simp only [← Nat.cast_mul, ne_eq, ZMod.natCast_eq_zero_iff]

/-- The fiber over `b = 0` modulo `ℓ²` is always empty. -/
theorem card_localPrimeFiber_zero (ℓ : ℕ) : (localPrimeFiber ℓ 0).card = 0 := by
  by_cases h : ℓ = 0
  · simp [localPrimeFiber, h]
  · have : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 h⟩
    simp [localPrimeFiber, h]

private lemma zmod_sq_mul_eq_zero_iff {ℓ : ℕ} (hℓ : ℓ.Prime) (x y : ZMod (ℓ ^ 2)) :
    x * y = 0 ↔ x = 0 ∨ y = 0 ∨ (ℓ ∣ x.val ∧ ℓ ∣ y.val) := by
  have : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 hℓ.ne_zero⟩
  have hxy : x * y = 0 ↔ ℓ ^ 2 ∣ x.val * y.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hx0 : x = 0 ↔ ℓ ^ 2 ∣ x.val := by
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
  have hy0 : y = 0 ↔ ℓ ^ 2 ∣ y.val := by
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
  rw [hxy, hx0, hy0]
  constructor
  · intro hd
    by_cases hx : ℓ ∣ x.val
    · by_cases hy : ℓ ∣ y.val
      · exact Or.inr (Or.inr ⟨hx, hy⟩)
      · exact Or.inl (((hℓ.coprime_iff_not_dvd.mpr hy).pow_left 2).dvd_of_dvd_mul_right hd)
    · exact Or.inr (Or.inl (((hℓ.coprime_iff_not_dvd.mpr hx).pow_left 2).dvd_of_dvd_mul_left hd))
  · rintro (hx | hy | ⟨hx, hy⟩)
    · exact dvd_mul_of_dvd_left hx y.val
    · exact dvd_mul_of_dvd_right hy x.val
    · simpa [sq] using mul_dvd_mul hx hy

private lemma card_zmod_sq_dvd {ℓ : ℕ} (hℓ : ℓ.Prime) [NeZero (ℓ ^ 2)] :
    (Finset.univ.filter fun x : ZMod (ℓ ^ 2) ↦ ℓ ∣ x.val).card = ℓ := by
  calc
    (Finset.univ.filter fun x : ZMod (ℓ ^ 2) ↦ ℓ ∣ x.val).card = (Finset.range ℓ).card := by
      refine Finset.card_bij (fun x _ ↦ x.val / ℓ) ?_ ?_ ?_
      · intro x _
        rw [Finset.mem_range]
        exact Nat.div_lt_of_lt_mul (by simpa [sq] using x.val_lt)
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        exact ZMod.val_injective (ℓ ^ 2)
          (by rw [← Nat.mul_div_cancel' hx₁, ← Nat.mul_div_cancel' hx₂, heq])
      · intro k hk
        rw [Finset.mem_range] at hk
        have hlt : ℓ * k < ℓ ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hk hℓ.pos
        refine ⟨((ℓ * k : ℕ) : ZMod (ℓ ^ 2)), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast_of_lt hlt]
          exact dvd_mul_right ℓ k
        · rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_right k hℓ.pos]
    _ = ℓ := Finset.card_range ℓ

private lemma card_zmod_sq_not_dvd {ℓ : ℕ} (hℓ : ℓ.Prime) [NeZero (ℓ ^ 2)] :
    (Finset.univ.filter fun x : ZMod (ℓ ^ 2) ↦ ¬ ℓ ∣ x.val).card = ℓ * (ℓ - 1) := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod (ℓ ^ 2))))
    (p := fun x ↦ ℓ ∣ x.val)
  rw [card_zmod_sq_dvd hℓ, Finset.card_univ, ZMod.card] at hsum
  have hsq : ℓ ^ 2 = ℓ + ℓ * (ℓ - 1) := by
    have hle : 1 ≤ ℓ := hℓ.one_le
    zify [hle]; ring
  omega

private lemma card_zmod_sq_dvd_ne_zero {ℓ : ℕ} (hℓ : ℓ.Prime) [NeZero (ℓ ^ 2)] :
    (Finset.univ.filter fun x : ZMod (ℓ ^ 2) ↦ ℓ ∣ x.val ∧ x ≠ 0).card = ℓ - 1 := by
  let S := Finset.univ.filter fun x : ZMod (ℓ ^ 2) ↦ ℓ ∣ x.val
  have h0 : (0 : ZMod (ℓ ^ 2)) ∈ S := by simp [S]
  have heq : (Finset.univ.filter fun x : ZMod (ℓ ^ 2) ↦ ℓ ∣ x.val ∧ x ≠ 0) = S.erase 0 := by
    ext x; simp [S, and_comm]
  rw [heq, Finset.card_erase_of_mem h0, card_zmod_sq_dvd hℓ]

/-- Fiber cardinality over `b` with `ℓ ∤ b`: `#(localPrimeFiber ℓ b) = ℓ*(ℓ-1)^2*(ℓ+2)`. -/
theorem card_localPrimeFiber_of_not_dvd {ℓ : ℕ} (hℓ : ℓ.Prime) {b : ZMod (ℓ ^ 2)}
    (hb : ¬ ℓ ∣ b.val) :
    (localPrimeFiber ℓ b).card = ℓ * (ℓ - 1) ^ 2 * (ℓ + 2) := by
  have : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 hℓ.ne_zero⟩
  have hb0 : b ≠ 0 := fun h ↦ hb (by subst h; simp)
  let NZ : Finset (ZMod (ℓ ^ 2)) := Finset.univ.erase 0
  let M : Finset (ZMod (ℓ ^ 2)) := Finset.univ.filter fun x : ZMod (ℓ ^ 2) ↦ ℓ ∣ x.val ∧ x ≠ 0
  have hsub : M ×ˢ M ⊆ NZ ×ˢ NZ := by
    intro p hp
    simp only [Finset.mem_product, M, NZ, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase] at hp ⊢
    exact ⟨⟨hp.1.2, trivial⟩, ⟨hp.2.2, trivial⟩⟩
  have heq : localPrimeFiber ℓ b = (NZ ×ˢ NZ) \ (M ×ˢ M) := by
    ext ⟨a, c⟩
    rw [mem_localPrimeFiber_iff hℓ.ne_zero, Finset.mem_sdiff, Finset.mem_product,
      Finset.mem_product]
    simp only [NZ, M, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
      ne_eq, zmod_sq_mul_eq_zero_iff hℓ, hb0, false_or]
    tauto
  rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_product,
    Finset.card_product, show NZ.card = ℓ ^ 2 - 1 by simp [NZ, ZMod.card],
    card_zmod_sq_dvd_ne_zero hℓ]
  have hℓ1 : 1 ≤ ℓ := hℓ.one_le
  have hle_sq : ℓ - 1 ≤ ℓ ^ 2 - 1 := Nat.sub_le_sub_right (by nlinarith) 1
  have hsub_le : (ℓ - 1) * (ℓ - 1) ≤ (ℓ ^ 2 - 1) * (ℓ ^ 2 - 1) :=
    Nat.mul_le_mul hle_sq hle_sq
  zify [hℓ1, hsub_le, show 1 ≤ ℓ ^ 2 by nlinarith]
  ring

/-- Fiber cardinality over `b` with `ℓ ∣ b`, `b ≠ 0`: `#(localPrimeFiber ℓ b) = (ℓ * (ℓ - 1))^2`.
-/
theorem card_localPrimeFiber_of_dvd_ne_zero {ℓ : ℕ} (hℓ : ℓ.Prime) {b : ZMod (ℓ ^ 2)}
    (hb : ℓ ∣ b.val) (hb0 : b ≠ 0) :
    (localPrimeFiber ℓ b).card = (ℓ * (ℓ - 1)) ^ 2 := by
  have : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 hℓ.ne_zero⟩
  let U : Finset (ZMod (ℓ ^ 2)) := Finset.univ.filter fun x : ZMod (ℓ ^ 2) ↦ ¬ ℓ ∣ x.val
  have heq : localPrimeFiber ℓ b = U ×ˢ U := by
    ext ⟨a, c⟩
    rw [mem_localPrimeFiber_iff hℓ.ne_zero, Finset.mem_product]
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      zmod_sq_mul_eq_zero_iff hℓ, hb, hb0, false_or, true_and, and_true]
    constructor
    · rintro ⟨ha, hc, _⟩; exact ⟨by tauto, by tauto⟩
    · rintro ⟨ha, hc⟩
      have ha0 : a ≠ 0 := fun h ↦ ha (by subst h; simp)
      have hc0 : c ≠ 0 := fun h ↦ hc (by subst h; simp)
      exact ⟨by tauto, by tauto, by tauto⟩
  rw [heq, Finset.card_product, card_zmod_sq_not_dvd hℓ, sq]

/-- Lemma 4.7: The cardinality of `A_ℓ` in `(ℤ / ℓ²ℤ)³` is `(ℓ - 1) ^ 3 * (ℓ ^ 3 + 3 * ℓ ^ 2)`. -/
theorem card_localPrimeCarefree {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (localPrimeCarefree ℓ).card = (ℓ - 1) ^ 3 * (ℓ ^ 3 + 3 * ℓ ^ 2) := by
  have : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 hℓ.ne_zero⟩
  have hsum : (localPrimeCarefree ℓ).card = ∑ b : ZMod (ℓ ^ 2), (localPrimeFiber ℓ b).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun t _ ↦ ⟨t.2.1, (t.1, t.2.2)⟩) ?_ ?_ ?_
    · intro t ht
      rw [mem_localPrimeCarefree_iff hℓ.ne_zero] at ht
      simp [mem_localPrimeFiber_iff hℓ.ne_zero, ht]
    · intro ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩; rfl
    · intro ⟨b, a, c⟩ hs
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and,
        mem_localPrimeFiber_iff hℓ.ne_zero] at hs
      exact ⟨(a, b, c), (mem_localPrimeCarefree_iff hℓ.ne_zero _).mpr hs, rfl⟩
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (ZMod (ℓ ^ 2))))
    (p := fun b ↦ ℓ ∣ b.val)]
  let U : Finset (ZMod (ℓ ^ 2)) := Finset.univ.filter fun x : ZMod (ℓ ^ 2) ↦ ¬ ℓ ∣ x.val
  let M : Finset (ZMod (ℓ ^ 2)) := Finset.univ.filter fun x : ZMod (ℓ ^ 2) ↦ ℓ ∣ x.val ∧ x ≠ 0
  have hU : ∑ b ∈ U, (localPrimeFiber ℓ b).card =
      ℓ * (ℓ - 1) * (ℓ * (ℓ - 1) ^ 2 * (ℓ + 2)) := by
    calc
      ∑ b ∈ U, (localPrimeFiber ℓ b).card
          = ∑ _b ∈ U, (ℓ * (ℓ - 1) ^ 2 * (ℓ + 2)) :=
            Finset.sum_congr rfl fun b hb ↦
              card_localPrimeFiber_of_not_dvd hℓ (by simpa [U] using hb)
      _ = ℓ * (ℓ - 1) * (ℓ * (ℓ - 1) ^ 2 * (ℓ + 2)) := by
            rw [Finset.sum_const, smul_eq_mul, card_zmod_sq_not_dvd hℓ]
  have hD : ∑ b ∈ (Finset.univ.filter fun x : ZMod (ℓ ^ 2) ↦ ℓ ∣ x.val),
      (localPrimeFiber ℓ b).card = (ℓ - 1) * (ℓ * (ℓ - 1)) ^ 2 := by
    have h0 : (0 : ZMod (ℓ ^ 2)) ∈ Finset.univ.filter fun x : ZMod (ℓ ^ 2) ↦ ℓ ∣ x.val := by simp
    rw [← Finset.add_sum_erase _ _ h0, card_localPrimeFiber_zero, zero_add,
      show (Finset.univ.filter fun x : ZMod (ℓ ^ 2) ↦ ℓ ∣ x.val).erase 0 = M by
        ext x; simp [M, and_comm]]
    calc
      ∑ b ∈ M, (localPrimeFiber ℓ b).card
          = ∑ _b ∈ M, (ℓ * (ℓ - 1)) ^ 2 :=
            Finset.sum_congr rfl fun b hb ↦ by
              simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hb
              exact card_localPrimeFiber_of_dvd_ne_zero hℓ hb.1 hb.2
      _ = (ℓ - 1) * (ℓ * (ℓ - 1)) ^ 2 := by
            rw [Finset.sum_const, smul_eq_mul, card_zmod_sq_dvd_ne_zero hℓ]
  rw [hD, show (Finset.univ.filter fun x : ZMod (ℓ ^ 2) ↦ ¬ ℓ ∣ x.val) = U from rfl, hU]
  have hℓ1 : 1 ≤ ℓ := hℓ.one_le
  zify [hℓ1]; ring

/-- Lemma 4.7 (density form): `#A_ℓ / ℓ^6 = (1 - 1/ℓ)^3 * (1 + 3/ℓ)`. -/
theorem density_localPrimeCarefree {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ((localPrimeCarefree ℓ).card : ℝ) / (ℓ : ℝ) ^ 6 =
      (1 - 1 / (ℓ : ℝ)) ^ 3 * (1 + 3 / (ℓ : ℝ)) := by
  rw [card_localPrimeCarefree hℓ]
  have hℓpos : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  push_cast [Nat.cast_sub hℓ.one_le]
  field_simp [hℓpos]

/-- Normalized fiber density at a prime `ℓ ∤ b`. -/
theorem density_localPrimeFiber_not_dvd {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ((ℓ * (ℓ - 1) ^ 2 * (ℓ + 2) : ℕ) : ℝ) / (ℓ : ℝ) ^ 4 =
      1 - 3 / (ℓ : ℝ) ^ 2 + 2 / (ℓ : ℝ) ^ 3 := by
  have hℓpos : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  push_cast [Nat.cast_sub hℓ.one_le]
  field_simp [hℓpos]
  ring

/-- Normalized fiber density at a prime `ℓ ∥ b`. -/
theorem density_localPrimeFiber_dvd_ne_zero {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (((ℓ * (ℓ - 1)) ^ 2 : ℕ) : ℝ) / (ℓ : ℝ) ^ 4 =
      (1 - 3 / (ℓ : ℝ) ^ 2 + 2 / (ℓ : ℝ) ^ 3) * ((ℓ : ℝ) / ((ℓ : ℝ) + 2)) := by
  have hℓpos : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hℓ2 : (ℓ : ℝ) + 2 ≠ 0 := by positivity
  push_cast [Nat.cast_sub hℓ.one_le]
  field_simp [hℓpos, hℓ2]
  ring

/-! ### Section 3: 2-adic local carefree fibers mod 32 and Funakura type densities -/

/-- The `2`-carefree condition on residues `(a, b, c) ∈ (ℤ / 32ℤ)³`. -/
def isTwoCarefreeZMod32 (a b c : ZMod 32) : Prop :=
  ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) (a * b) ≠ 0 ∧
    ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) (b * c) ≠ 0 ∧
    ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) (c * a) ≠ 0

@[simp]
theorem isTwoCarefreeZMod32_iff (a b c : ZMod 32) :
    isTwoCarefreeZMod32 a b c ↔
      ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) (a * b) ≠ 0 ∧
        ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) (b * c) ≠ 0 ∧
        ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) (c * a) ≠ 0 := by
  rfl

instance instDecidableIsTwoCarefreeZMod32 (a b c : ZMod 32) :
    Decidable (isTwoCarefreeZMod32 a b c) :=
  decidable_of_iff _ (isTwoCarefreeZMod32_iff a b c).symm

/-- Casting natural numbers into `ZMod 32` satisfies `isTwoCarefreeZMod32` iff `2`-carefree. -/
theorem isTwoCarefreeZMod32_natCast_iff (a b c : ℕ) :
    isTwoCarefreeZMod32 (a : ZMod 32) (b : ZMod 32) (c : ZMod 32) ↔ IsPrimeCarefree 2 a b c := by
  rw [isTwoCarefreeZMod32_iff, isPrimeCarefree_iff]
  have hcast : ∀ x y : ℕ,
      ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) ((x : ZMod 32) * (y : ZMod 32)) =
        ((x * y : ℕ) : ZMod 4) := fun x y ↦ by rw [← Nat.cast_mul, map_natCast]
  simp only [hcast, ne_eq, ZMod.natCast_eq_zero_iff]
  norm_num

/-- The `2`-adic fiber modulo `32` over `(τ, b)`. -/
def localModTwoFiber (τ : ZMod 32) (b : ℕ) : Finset (ZMod 32 × ZMod 32) :=
  Finset.univ.filter fun p ↦
    isTwoCarefreeZMod32 p.1 (b : ZMod 32) p.2 ∧ p.1 * (b : ZMod 32) ^ 2 * p.2 ^ 3 = τ

@[simp]
theorem mem_localModTwoFiber_iff (τ : ZMod 32) (b : ℕ) (p : ZMod 32 × ZMod 32) :
    p ∈ localModTwoFiber τ b ↔
      isTwoCarefreeZMod32 p.1 (b : ZMod 32) p.2 ∧ p.1 * (b : ZMod 32) ^ 2 * p.2 ^ 3 = τ := by
  simp [localModTwoFiber]

/-- The cardinality of the `2`-adic carefree fiber modulo `32` over `(τ, b)`. -/
def nCarefreeCountPerB (τ : ZMod 32) (b : ℕ) : ℕ :=
  (localModTwoFiber τ b).card

theorem nCarefreeCountPerB_def (τ : ZMod 32) (b : ℕ) :
    nCarefreeCountPerB τ b = (localModTwoFiber τ b).card := by
  rfl

/-- Negating `τ` preserves the `2`-adic carefree fiber count (via `(a, c) ↦ (-a, c)`). -/
theorem nCarefreeCountPerB_neg (τ : ZMod 32) (b : ℕ) :
    nCarefreeCountPerB (-τ) b = nCarefreeCountPerB τ b := by
  rw [nCarefreeCountPerB_def, nCarefreeCountPerB_def]
  refine Finset.card_bij (fun p _ ↦ (-p.1, p.2)) ?_ ?_ ?_
  · intro ⟨a, c⟩ hp
    rw [mem_localModTwoFiber_iff] at hp ⊢
    rcases hp with ⟨⟨h1, h2, h3⟩, hτ⟩
    exact ⟨⟨by simpa [neg_mul, map_neg] using h1, h2, by simpa [mul_neg, map_neg] using h3⟩,
      by linear_combination -hτ⟩
  · intro ⟨a₁, c₁⟩ _ ⟨a₂, c₂⟩ _ h
    simp only [Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  · intro ⟨a, c⟩ hp
    rw [mem_localModTwoFiber_iff] at hp
    rcases hp with ⟨⟨h1, h2, h3⟩, hτ⟩
    refine ⟨(-a, c), ?_, by simp⟩
    rw [mem_localModTwoFiber_iff]
    exact ⟨⟨by simpa [neg_mul, map_neg] using h1, h2, by simpa [mul_neg, map_neg] using h3⟩,
      by linear_combination -hτ⟩

/-- When `4 ∣ b`, the `2`-adic carefree fiber is empty. -/
theorem nCarefreeCountPerB_eq_zero_of_four_dvd {b : ℕ} (hb : 4 ∣ b) (τ : ZMod 32) :
    nCarefreeCountPerB τ b = 0 := by
  rw [nCarefreeCountPerB_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ⟨a, c⟩ hp
  rw [mem_localModTwoFiber_iff] at hp
  have hb4 : ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) (b : ZMod 32) = 0 := by
    rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact hb
  exact hp.1.1 (by rw [map_mul, hb4, mul_zero])

/-- Residues `τ ∈ ZMod 32` with `8 ∤ τ` belonging to Funakura congruence type `t`. -/
def typeResidues (t : QuarticType) : Finset (ZMod 32) :=
  Finset.univ.filter fun τ ↦ τ.val % 8 ≠ 0 ∧ quarticTypeOf (τ.val : ℤ) = t

@[simp]
theorem mem_typeResidues_iff (t : QuarticType) (τ : ZMod 32) :
    τ ∈ typeResidues t ↔ τ.val % 8 ≠ 0 ∧ quarticTypeOf (τ.val : ℤ) = t := by
  simp [typeResidues]

private lemma quarticTypeOf_zmod32_val (m : ℤ) :
    quarticTypeOf (((m : ZMod 32).val : ℤ)) = quarticTypeOf m := by
  rw [ZMod.val_intCast, quarticTypeOf_def, quarticTypeOf_def]
  simp only [Nat.cast_ofNat, Int.emod_emod_of_dvd m (by decide : (8 : ℤ) ∣ 32),
    Int.emod_emod_of_dvd m (by decide : (4 : ℤ) ∣ 32),
    Int.emod_emod_of_dvd m (by decide : (16 : ℤ) ∣ 32), Int.emod_emod]

/-- For `m : ℤ` with `8 ∤ m`, `(m : ZMod 32) ∈ typeResidues t` iff `quarticTypeOf m = t`. -/
theorem mem_typeResidues_iff_of_not_eight_dvd {m : ℤ} (hm : ¬ (8 : ℤ) ∣ m) (t : QuarticType) :
    (m : ZMod 32) ∈ typeResidues t ↔ quarticTypeOf m = t := by
  rw [mem_typeResidues_iff, quarticTypeOf_zmod32_val]
  have h8 : (m : ZMod 32).val % 8 ≠ 0 := by
    intro h
    apply hm
    have hv : (((m : ZMod 32).val : ℤ)) = m % 32 := by
      simpa using ZMod.val_intCast m (n := 32)
    have hZ : (m % 32) % 8 = 0 := by
      rw [← hv]; exact_mod_cast h
    rw [Int.emod_emod_of_dvd m (by decide)] at hZ
    exact Int.dvd_of_emod_eq_zero hZ
  simp [h8]

/-- Distinct Funakura types have disjoint residue sets in `ZMod 32`. -/
theorem typeResidues_pairwiseDisjoint :
    Set.PairwiseDisjoint (Set.univ : Set QuarticType) typeResidues := by
  intro t₁ _ t₂ _ hne
  change Disjoint (typeResidues t₁) (typeResidues t₂)
  rw [Finset.disjoint_left]
  intro τ h₁ h₂
  rw [mem_typeResidues_iff] at h₁ h₂
  exact hne (h₁.2.symm.trans h₂.2)

/-- The `2`-adic density weight for Funakura type `t` at parameter `b`. -/
noncomputable def typeDensity (t : QuarticType) (b : ℕ) : ℝ :=
  (∑ τ ∈ typeResidues t, (nCarefreeCountPerB τ b : ℝ)) / 1024

theorem typeDensity_def (t : QuarticType) (b : ℕ) :
    typeDensity t b = (∑ τ ∈ typeResidues t, (nCarefreeCountPerB τ b : ℝ)) / 1024 := by
  rfl

/-- Summing `nCarefreeCountPerB (-τ) b` over `typeResidues t` equals the unnegated sum. -/
theorem sum_nCarefreeCountPerB_neg_typeResidues (t : QuarticType) (b : ℕ) :
    ∑ τ ∈ typeResidues t, nCarefreeCountPerB (-τ) b =
      ∑ τ ∈ typeResidues t, nCarefreeCountPerB τ b :=
  Finset.sum_congr rfl fun τ _ ↦ nCarefreeCountPerB_neg τ b

private lemma nCarefreeCountPerB_eq_one_of_odd {b : ℕ} (hb : Odd b) (τ : ZMod 32) :
    nCarefreeCountPerB τ b = nCarefreeCountPerB τ 1 := by
  have hcop : Nat.Coprime b 32 := by
    have h2 : ¬ 2 ∣ b := Nat.not_even_iff_odd.mpr hb ∘ even_iff_two_dvd.mpr
    simpa [show (32 : ℕ) = 2 ^ 5 by norm_num] using
      ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm).pow_right 5
  let u : (ZMod 32)ˣ := ZMod.unitOfCoprime b hcop
  have hu : (u : ZMod 32) = (b : ZMod 32) := ZMod.coe_unitOfCoprime b hcop
  let φ : ZMod 32 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4)
  have hb4 : φ (b : ZMod 32) ^ 2 = 1 := by
    change ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) (b : ZMod 32) ^ 2 = 1
    rw [map_natCast, ← ZMod.natCast_mod]
    rcases hb with ⟨k, rfl⟩
    rcases (by omega : (2 * k + 1) % 4 = 1 ∨ (2 * k + 1) % 4 = 3) with h | h <;> rw [h] <;> decide
  have hb4_unit : IsUnit (φ (b : ZMod 32)) :=
    isUnit_iff_exists_inv.mpr ⟨φ (b : ZMod 32), by simpa [sq] using hb4⟩
  have hmul_ne : ∀ x : ZMod 4, x * φ (b : ZMod 32) ≠ 0 ↔ x ≠ 0 := fun x ↦
    ⟨fun h hx ↦ h (by rw [hx, zero_mul]), fun hx h ↦ hx (hb4_unit.mul_left_eq_zero.mp h)⟩
  have huinv : ((u⁻¹ : (ZMod 32)ˣ) : ZMod 32) ^ 2 * (b : ZMod 32) ^ 2 = 1 := by
    rw [← hu, ← mul_pow, Units.inv_mul, one_pow]
  have huinv4 : φ (((u⁻¹ : (ZMod 32)ˣ) : ZMod 32) ^ 2) = 1 := by
    have h := congrArg φ huinv
    rw [map_mul, map_pow (f := φ) (b : ZMod 32) 2, hb4, mul_one, map_one] at h
    exact h
  rw [nCarefreeCountPerB_def, nCarefreeCountPerB_def]
  refine Finset.card_bij (fun p _ ↦ (p.1 * (b : ZMod 32) ^ 2, p.2)) ?_ ?_ ?_
  · intro ⟨a, c⟩ hp
    rw [mem_localModTwoFiber_iff] at hp ⊢
    rcases hp with ⟨⟨h1, h2, h3⟩, hτ⟩
    refine ⟨⟨?_, ?_, ?_⟩, by simpa using hτ⟩
    · change φ (a * (b : ZMod 32) ^ 2 * (1 : ℕ)) ≠ 0
      rw [Nat.cast_one, mul_one, map_mul, map_pow, hb4, mul_one]
      exact (hmul_ne (φ a)).mp (by simpa [φ, map_mul] using h1)
    · change φ ((1 : ℕ) * c) ≠ 0
      rw [Nat.cast_one, one_mul]
      exact (hmul_ne (φ c)).mp (by simpa [φ, map_mul, mul_comm] using h2)
    · change φ (c * (a * (b : ZMod 32) ^ 2)) ≠ 0
      rw [map_mul, map_mul, map_pow, hb4, mul_one]
      simpa [φ, map_mul] using h3
  · intro ⟨a₁, c₁⟩ _ ⟨a₂, c₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    refine Prod.ext ?_ h.2
    have hm := congrArg (· * ((u⁻¹ : (ZMod 32)ˣ) : ZMod 32) ^ 2) h.1
    simpa [mul_assoc, ← hu, ← mul_pow, Units.mul_inv] using hm
  · intro ⟨a, c⟩ hp
    rw [mem_localModTwoFiber_iff] at hp
    rcases hp with ⟨⟨h1, h2, h3⟩, hτ⟩
    refine ⟨(a * ((u⁻¹ : (ZMod 32)ˣ) : ZMod 32) ^ 2, c), ?_, ?_⟩
    · rw [mem_localModTwoFiber_iff]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · change φ (a * ((u⁻¹ : (ZMod 32)ˣ) : ZMod 32) ^ 2 * (b : ZMod 32)) ≠ 0
        rw [map_mul, map_mul, huinv4, mul_one]
        exact (hmul_ne (φ a)).mpr (by simpa [φ, map_mul] using h1)
      · change φ ((b : ZMod 32) * c) ≠ 0
        rw [map_mul, mul_comm]
        exact (hmul_ne (φ c)).mpr (by simpa [φ, map_mul] using h2)
      · change φ (c * (a * ((u⁻¹ : (ZMod 32)ˣ) : ZMod 32) ^ 2)) ≠ 0
        rw [map_mul, map_mul, huinv4, mul_one]
        simpa [φ, map_mul] using h3
      · dsimp only
        rw [mul_assoc a, huinv, mul_one]
        simpa using hτ
    · simp only [Prod.mk.injEq, and_true]
      rw [mul_assoc, huinv, mul_one]

/-- For odd `b`, the sum of `2`-adic fiber counts at `τ = 8` and `τ = 24` modulo `32` is `128`. -/
theorem nCarefreeCountPerB_eight_add_twentyFour_of_odd {b : ℕ} (hb : Odd b) :
    nCarefreeCountPerB 8 b + nCarefreeCountPerB 24 b = 128 := by
  rw [nCarefreeCountPerB_eq_one_of_odd hb 8, nCarefreeCountPerB_eq_one_of_odd hb 24]
  decide

/-- For even `b`, the `2`-adic fibers at `τ = 8` and `τ = 24` modulo `32` are both empty. -/
theorem nCarefreeCountPerB_eight_add_twentyFour_of_even {b : ℕ} (hb : Even b) :
    nCarefreeCountPerB 8 b + nCarefreeCountPerB 24 b = 0 := by
  have hzero : ∀ τ : ZMod 32, τ = 8 ∨ τ = 24 → nCarefreeCountPerB τ b = 0 := by
    intro τ hτ
    rw [nCarefreeCountPerB_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ⟨a, c⟩ hp
    rw [mem_localModTwoFiber_iff] at hp
    rcases hp with ⟨⟨hab, hbc, _⟩, heq⟩
    obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hb
    by_cases hk : 2 ∣ k
    · obtain ⟨m, rfl⟩ := hk
      have h0 : ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4) ((2 * (2 * m) : ℕ) : ZMod 32) = 0 := by
        rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact ⟨m, by ring⟩
      exact hab (by rw [map_mul, h0, mul_zero])
    · have ha_odd : ¬ 2 ∣ a.val := fun ⟨r, hr⟩ ↦ hab <| by
        rw [map_mul, map_natCast, ← ZMod.natCast_zmod_val a, map_natCast, ← Nat.cast_mul,
          ZMod.natCast_eq_zero_iff]
        exact ⟨r * k, by rw [hr]; ring⟩
      have hc_odd : ¬ 2 ∣ c.val := fun ⟨r, hr⟩ ↦ hbc <| by
        rw [map_mul, map_natCast, ← ZMod.natCast_zmod_val c, map_natCast, ← Nat.cast_mul,
          ZMod.natCast_eq_zero_iff]
        exact ⟨k * r, by rw [hr]; ring⟩
      have hmod8 := congrArg (ZMod.castHom (by decide : 8 ∣ 32) (ZMod 8)) heq
      have hτ8 : ZMod.castHom (by decide : 8 ∣ 32) (ZMod 8) τ = 0 := by
        rcases hτ with rfl | rfl <;> decide
      rw [hτ8, map_mul, map_mul, map_pow, map_pow, ← ZMod.natCast_zmod_val a,
        ← ZMod.natCast_zmod_val c, map_natCast, map_natCast, map_natCast, ← Nat.cast_pow,
        ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hmod8
      have h4eq : a.val * (2 * k) ^ 2 * c.val ^ 3 = 4 * (a.val * k ^ 2 * c.val ^ 3) := by ring
      have h2k : 2 ∣ a.val * k ^ 2 * c.val ^ 3 :=
        Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) (by simpa [h4eq] using hmod8)
      rcases Nat.prime_two.dvd_mul.mp h2k with hd1 | hd2
      · rcases Nat.prime_two.dvd_mul.mp hd1 with ha | hk2
        · exact ha_odd ha
        · exact hk (Nat.prime_two.dvd_of_dvd_pow hk2)
      · exact hc_odd (Nat.prime_two.dvd_of_dvd_pow hd2)
  rw [hzero 8 (Or.inl rfl), hzero 24 (Or.inr rfl)]

/-! ### Section 4: CRT fiber decomposition modulo `32 * n ^ 2` -/

/-- The combined CRT fiber modulo `32 * n ^ 2` over `(τ, b)` (empty for `n = 0`). -/
def omegaFiber (n : ℕ) (τ : ZMod 32) (b : ℕ) :
    Finset (ZMod (32 * n ^ 2) × ZMod (32 * n ^ 2)) :=
  if h : n = 0 then ∅
  else
    have : NeZero (32 * n ^ 2) := ⟨mul_ne_zero (by decide) (pow_ne_zero 2 h)⟩
    Finset.univ.filter fun p ↦
      isTwoCarefreeZMod32 (ZMod.castHom (dvd_mul_right 32 _) (ZMod 32) p.1)
        (b : ZMod 32) (ZMod.castHom (dvd_mul_right 32 _) (ZMod 32) p.2) ∧
      ZMod.castHom (dvd_mul_right 32 _) (ZMod 32) p.1 * (b : ZMod 32) ^ 2 *
        ZMod.castHom (dvd_mul_right 32 _) (ZMod 32) p.2 ^ 3 = τ ∧
      ∀ ℓ, (hℓ : ℓ ∈ n.primeFactors) →
        (ZMod.castHom (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd
            (Nat.dvd_of_mem_primeFactors hℓ) 2) 32) (ZMod (ℓ ^ 2)) p.1,
         ZMod.castHom (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd
            (Nat.dvd_of_mem_primeFactors hℓ) 2) 32) (ZMod (ℓ ^ 2)) p.2) ∈
          localPrimeFiber ℓ (b : ZMod (ℓ ^ 2))

theorem mem_omegaFiber_iff {n : ℕ} (hn : n ≠ 0) (τ : ZMod 32) (b : ℕ)
    (p : ZMod (32 * n ^ 2) × ZMod (32 * n ^ 2)) :
    p ∈ omegaFiber n τ b ↔
      isTwoCarefreeZMod32 (ZMod.castHom (dvd_mul_right 32 _) (ZMod 32) p.1)
        (b : ZMod 32) (ZMod.castHom (dvd_mul_right 32 _) (ZMod 32) p.2) ∧
      ZMod.castHom (dvd_mul_right 32 _) (ZMod 32) p.1 * (b : ZMod 32) ^ 2 *
        ZMod.castHom (dvd_mul_right 32 _) (ZMod 32) p.2 ^ 3 = τ ∧
      ∀ ℓ, (hℓ : ℓ ∈ n.primeFactors) →
        (ZMod.castHom (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd
            (Nat.dvd_of_mem_primeFactors hℓ) 2) 32) (ZMod (ℓ ^ 2)) p.1,
         ZMod.castHom (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd
            (Nat.dvd_of_mem_primeFactors hℓ) 2) 32) (ZMod (ℓ ^ 2)) p.2) ∈
          localPrimeFiber ℓ (b : ZMod (ℓ ^ 2)) := by
  have : NeZero (32 * n ^ 2) := ⟨mul_ne_zero (by decide) (pow_ne_zero 2 hn)⟩
  simp only [omegaFiber, hn, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership of natural-number casts `(a, c)` in `omegaFiber n τ b` characterizes `2`-carefree,
`n`-carefree triples with `a * b^2 * c^3 ≡ τ (mod 32)`. -/
theorem mem_omegaFiber_natCast_iff {n : ℕ} (hn : n ≠ 0) (τ : ZMod 32) (a b c : ℕ) :
    ((a : ZMod (32 * n ^ 2)), (c : ZMod (32 * n ^ 2))) ∈ omegaFiber n τ b ↔
      IsPrimeCarefree 2 a b c ∧ IsNCarefree n a b c ∧
        (a : ZMod 32) * (b : ZMod 32) ^ 2 * (c : ZMod 32) ^ 3 = τ := by
  rw [mem_omegaFiber_iff hn]
  simp only [map_natCast, isTwoCarefreeZMod32_natCast_iff, isNCarefree_iff]
  constructor
  · rintro ⟨h2, hτ, hfac⟩
    refine ⟨h2, fun ℓ hℓ hdvd ↦ ?_, hτ⟩
    exact (mem_localPrimeFiber_natCast_iff hℓ.ne_zero a b c).mp
      (hfac ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, hdvd, hn⟩))
  · rintro ⟨h2, hn_cf, hτ⟩
    refine ⟨h2, hτ, fun ℓ hmem ↦ ?_⟩
    exact (mem_localPrimeFiber_natCast_iff (Nat.prime_of_mem_primeFactors hmem).ne_zero a b c).mpr
      (hn_cf ℓ (Nat.prime_of_mem_primeFactors hmem) (Nat.dvd_of_mem_primeFactors hmem))

private def oddFiber (n : ℕ) (b : ℕ) : Finset (ZMod (n ^ 2) × ZMod (n ^ 2)) :=
  if h : n = 0 then ∅
  else
    have : NeZero (n ^ 2) := ⟨pow_ne_zero 2 h⟩
    Finset.univ.filter fun p ↦
      ∀ ℓ, (hℓ : ℓ ∈ n.primeFactors) →
        (ZMod.castHom (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hℓ) 2)
            (ZMod (ℓ ^ 2)) p.1,
         ZMod.castHom (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hℓ) 2)
            (ZMod (ℓ ^ 2)) p.2) ∈
          localPrimeFiber ℓ (b : ZMod (ℓ ^ 2))

private lemma mem_oddFiber_iff {n : ℕ} (hn : n ≠ 0) (b : ℕ)
    (p : ZMod (n ^ 2) × ZMod (n ^ 2)) :
    p ∈ oddFiber n b ↔
      ∀ ℓ, (hℓ : ℓ ∈ n.primeFactors) →
        (ZMod.castHom (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hℓ) 2)
            (ZMod (ℓ ^ 2)) p.1,
         ZMod.castHom (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hℓ) 2)
            (ZMod (ℓ ^ 2)) p.2) ∈
          localPrimeFiber ℓ (b : ZMod (ℓ ^ 2)) := by
  have : NeZero (n ^ 2) := ⟨pow_ne_zero 2 hn⟩
  simp only [oddFiber, hn, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma chineseRemainder_fst {m k : ℕ} (h : m.Coprime k) (x : ZMod (m * k)) :
    (ZMod.chineseRemainder h x).1 = ZMod.castHom (dvd_mul_right m k) (ZMod m) x := by
  have heq : (RingHom.fst (ZMod m) (ZMod k)).comp (ZMod.chineseRemainder h).toRingHom =
      ZMod.castHom (dvd_mul_right m k) (ZMod m) := Subsingleton.elim _ _
  exact congrArg (fun f : ZMod (m * k) →+* ZMod m ↦ f x) heq

private lemma chineseRemainder_snd {m k : ℕ} (h : m.Coprime k) (x : ZMod (m * k)) :
    (ZMod.chineseRemainder h x).2 = ZMod.castHom (dvd_mul_left k m) (ZMod k) x := by
  have heq : (RingHom.snd (ZMod m) (ZMod k)).comp (ZMod.chineseRemainder h).toRingHom =
      ZMod.castHom (dvd_mul_left k m) (ZMod k) := Subsingleton.elim _ _
  exact congrArg (fun f : ZMod (m * k) →+* ZMod k ↦ f x) heq

private lemma castHom_comp_apply {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c) (x : ZMod c) :
    ZMod.castHom hab (ZMod a) (ZMod.castHom hbc (ZMod b) x) =
      ZMod.castHom (hab.trans hbc) (ZMod a) x :=
  congrArg (fun f : ZMod c →+* ZMod a ↦ f x) (ZMod.castHom_comp hab hbc)

private lemma card_oddFiber_eq (b : ℕ) :
    ∀ n : ℕ, Squarefree n →
      (oddFiber n b).card =
        ∏ ℓ ∈ n.primeFactors, (localPrimeFiber ℓ (b : ZMod (ℓ ^ 2))).card := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hsq
    have hn0 : n ≠ 0 := hsq.ne_zero
    by_cases hn1 : n = 1
    · subst hn1
      have : NeZero (1 ^ 2) := ⟨by decide⟩
      have huniv : oddFiber 1 b = Finset.univ := by
        ext p; rw [mem_oddFiber_iff hn0]; simp
      rw [huniv, Finset.card_univ, Fintype.card_prod, ZMod.card, Nat.primeFactors_one,
        Finset.prod_empty]
      norm_num
    · have hp : n.minFac.Prime := Nat.minFac_prime hn1
      have hpn : n.minFac ∣ n := Nat.minFac_dvd n
      obtain ⟨m, hm⟩ := hpn
      generalize n.minFac = p at hp hm
      subst hm
      have hsq_mul := Nat.squarefree_mul_iff.mp hsq
      have hcop_pm : p.Coprime m := hsq_mul.1
      have hsq_m : Squarefree m := hsq_mul.2.2
      have hm0 : m ≠ 0 := hsq_m.ne_zero
      have hm_lt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
      have hcop_sq : (p ^ 2).Coprime (m ^ 2) := (hcop_pm.pow_left 2).pow_right 2
      have hmul_sq : (p * m) ^ 2 = p ^ 2 * m ^ 2 := mul_pow p m 2
      let e : ZMod ((p * m) ^ 2) ≃ ZMod (p ^ 2) × ZMod (m ^ 2) :=
        ((ZMod.ringEquivCongr hmul_sq).trans (ZMod.chineseRemainder hcop_sq)).toEquiv
      have he_fst : ∀ x : ZMod ((p * m) ^ 2),
          (e x).1 = ZMod.castHom (pow_dvd_pow_of_dvd (dvd_mul_right p m) 2) (ZMod (p ^ 2)) x := by
        intro x
        have heq : (RingHom.fst (ZMod (p ^ 2)) (ZMod (m ^ 2))).comp
            ((ZMod.ringEquivCongr hmul_sq).trans (ZMod.chineseRemainder hcop_sq)).toRingHom =
            ZMod.castHom (pow_dvd_pow_of_dvd (dvd_mul_right p m) 2) (ZMod (p ^ 2)) :=
          Subsingleton.elim _ _
        exact congrArg (fun f : ZMod ((p * m) ^ 2) →+* ZMod (p ^ 2) ↦ f x) heq
      have he_snd : ∀ x : ZMod ((p * m) ^ 2),
          (e x).2 = ZMod.castHom (pow_dvd_pow_of_dvd (dvd_mul_left m p) 2) (ZMod (m ^ 2)) x := by
        intro x
        have heq : (RingHom.snd (ZMod (p ^ 2)) (ZMod (m ^ 2))).comp
            ((ZMod.ringEquivCongr hmul_sq).trans (ZMod.chineseRemainder hcop_sq)).toRingHom =
            ZMod.castHom (pow_dvd_pow_of_dvd (dvd_mul_left m p) 2) (ZMod (m ^ 2)) :=
          Subsingleton.elim _ _
        exact congrArg (fun f : ZMod ((p * m) ^ 2) →+* ZMod (m ^ 2) ↦ f x) heq
      have hpf : (p * m).primeFactors = insert p m.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors]; ext q; simp
      have hp_not_m : p ∉ m.primeFactors := by
        rw [Nat.mem_primeFactors]
        rintro ⟨_, hpm, _⟩
        exact hp.not_dvd_one (hcop_pm.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpm)
      have hp_mem : p ∈ (p * m).primeFactors := by rw [hpf]; exact Finset.mem_insert_self p _
      have hbij : (oddFiber (p * m) b).card =
          (localPrimeFiber p (b : ZMod (p ^ 2)) ×ˢ oddFiber m b).card := by
        refine Finset.card_bij
          (fun xy _ ↦ (((e xy.1).1, (e xy.2).1), ((e xy.1).2, (e xy.2).2))) ?_ ?_ ?_
        · intro ⟨x, y⟩ hxy
          rw [mem_oddFiber_iff hn0] at hxy
          rw [Finset.mem_product, mem_oddFiber_iff hm0]
          refine ⟨by rw [he_fst, he_fst]; exact hxy p hp_mem, fun ℓ hℓ ↦ ?_⟩
          have hℓ' : ℓ ∈ (p * m).primeFactors := by rw [hpf]; exact Finset.mem_insert_of_mem hℓ
          rw [he_snd, he_snd, castHom_comp_apply, castHom_comp_apply]
          exact hxy ℓ hℓ'
        · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (e.injective (Prod.ext heq.1.1 heq.2.1))
            (e.injective (Prod.ext heq.1.2 heq.2.2))
        · intro ⟨⟨a₁, c₁⟩, ⟨a₂, c₂⟩⟩ hmem
          rw [Finset.mem_product, mem_oddFiber_iff hm0] at hmem
          refine ⟨(e.symm (a₁, a₂), e.symm (c₁, c₂)), ?_, by simp⟩
          rw [mem_oddFiber_iff hn0]
          intro ℓ hℓ
          have hℓ_cases : ℓ = p ∨ ℓ ∈ m.primeFactors := by rwa [hpf, Finset.mem_insert] at hℓ
          rcases hℓ_cases with rfl | hℓm
          · have hx := he_fst (e.symm (a₁, a₂)); have hy := he_fst (e.symm (c₁, c₂))
            simp only [Equiv.apply_symm_apply] at hx hy
            rw [← hx, ← hy]; exact hmem.1
          · have hx := he_snd (e.symm (a₁, a₂)); have hy := he_snd (e.symm (c₁, c₂))
            simp only [Equiv.apply_symm_apply] at hx hy
            rw [← castHom_comp_apply (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hℓm) 2)
              (pow_dvd_pow_of_dvd (dvd_mul_left m p) 2),
              ← castHom_comp_apply (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hℓm) 2)
              (pow_dvd_pow_of_dvd (dvd_mul_left m p) 2), ← hx, ← hy]
            exact hmem.2 ℓ hℓm
      rw [hbij, Finset.card_product, ih m hm_lt hsq_m, hpf, Finset.prod_insert hp_not_m]

/-- CRT product formula for `omegaFiber n τ b` when `n` is odd and squarefree. -/
theorem card_omegaFiber_eq {n : ℕ} (hn_odd : Odd n) (hn_sq : Squarefree n) (τ : ZMod 32)
    (b : ℕ) :
    (omegaFiber n τ b).card =
      nCarefreeCountPerB τ b *
        ∏ ℓ ∈ n.primeFactors, (localPrimeFiber ℓ (b : ZMod (ℓ ^ 2))).card := by
  have hn0 : n ≠ 0 := hn_sq.ne_zero
  have hcop : Nat.Coprime 32 (n ^ 2) := by
    have h2 : ¬ 2 ∣ n := Nat.not_even_iff_odd.mpr hn_odd ∘ even_iff_two_dvd.mpr
    have h32 : Nat.Coprime 32 n := by
      simpa [show (32 : ℕ) = 2 ^ 5 by norm_num] using
        (Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_left 5
    exact h32.pow_right 2
  let e : ZMod (32 * n ^ 2) ≃ ZMod 32 × ZMod (n ^ 2) := (ZMod.chineseRemainder hcop).toEquiv
  have he_fst : ∀ x : ZMod (32 * n ^ 2),
      (e x).1 = ZMod.castHom (dvd_mul_right 32 (n ^ 2)) (ZMod 32) x :=
    chineseRemainder_fst hcop
  have he_snd : ∀ x : ZMod (32 * n ^ 2),
      (e x).2 = ZMod.castHom (dvd_mul_left (n ^ 2) 32) (ZMod (n ^ 2)) x :=
    chineseRemainder_snd hcop
  have hbij : (omegaFiber n τ b).card = (localModTwoFiber τ b ×ˢ oddFiber n b).card := by
    refine Finset.card_bij
      (fun xy _ ↦ (((e xy.1).1, (e xy.2).1), ((e xy.1).2, (e xy.2).2))) ?_ ?_ ?_
    · intro ⟨x, y⟩ hxy
      rw [mem_omegaFiber_iff hn0] at hxy
      rw [Finset.mem_product, mem_localModTwoFiber_iff, mem_oddFiber_iff hn0]
      refine ⟨⟨by rw [he_fst, he_fst]; exact hxy.1, by rw [he_fst, he_fst]; exact hxy.2.1⟩,
        fun ℓ hℓ ↦ ?_⟩
      rw [he_snd, he_snd, castHom_comp_apply, castHom_comp_apply]
      exact hxy.2.2 ℓ hℓ
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (e.injective (Prod.ext heq.1.1 heq.2.1))
        (e.injective (Prod.ext heq.1.2 heq.2.2))
    · intro ⟨⟨a₁, c₁⟩, ⟨a₂, c₂⟩⟩ hmem
      rw [Finset.mem_product, mem_localModTwoFiber_iff, mem_oddFiber_iff hn0] at hmem
      refine ⟨(e.symm (a₁, a₂), e.symm (c₁, c₂)), ?_, by simp⟩
      rw [mem_omegaFiber_iff hn0]
      have hx1 := he_fst (e.symm (a₁, a₂)); have hy1 := he_fst (e.symm (c₁, c₂))
      have hx2 := he_snd (e.symm (a₁, a₂)); have hy2 := he_snd (e.symm (c₁, c₂))
      simp only [Equiv.apply_symm_apply] at hx1 hy1 hx2 hy2
      refine ⟨by rw [← hx1, ← hy1]; exact hmem.1.1, by rw [← hx1, ← hy1]; exact hmem.1.2,
        fun ℓ hℓ ↦ ?_⟩
      rw [← castHom_comp_apply (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hℓ) 2)
        (dvd_mul_left (n ^ 2) 32),
        ← castHom_comp_apply (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hℓ) 2)
        (dvd_mul_left (n ^ 2) 32), ← hx2, ← hy2]
      exact hmem.2 ℓ hℓ
  rw [hbij, Finset.card_product, ← nCarefreeCountPerB_def, card_oddFiber_eq b n hn_sq]

/-- The corrected multiplicative weight `α(b) = b^(-2/3) * ∏_{ℓ ∣ b, ℓ ≠ 2} ℓ / (ℓ + 2)` on
squarefree `b`, and `0` otherwise. -/
noncomputable def alphaTrue (b : ℕ) : ℝ :=
  @ite ℝ (Squarefree b) (Classical.propDecidable _)
    ((b : ℝ) ^ (-(2 : ℝ) / 3) * ∏ ℓ ∈ b.primeFactors.erase 2, ((ℓ : ℝ) / ((ℓ : ℝ) + 2))) 0

theorem alphaTrue_def (b : ℕ) :
    alphaTrue b =
      @ite ℝ (Squarefree b) (Classical.propDecidable _)
        ((b : ℝ) ^ (-(2 : ℝ) / 3) *
          ∏ ℓ ∈ b.primeFactors.erase 2, ((ℓ : ℝ) / ((ℓ : ℝ) + 2))) 0 := by
  rfl

@[simp]
theorem alphaTrue_of_squarefree {b : ℕ} (hb : Squarefree b) :
    alphaTrue b =
      (b : ℝ) ^ (-(2 : ℝ) / 3) * ∏ ℓ ∈ b.primeFactors.erase 2, ((ℓ : ℝ) / ((ℓ : ℝ) + 2)) := by
  rw [alphaTrue_def]
  split_ifs
  rfl

@[simp]
theorem alphaTrue_of_not_squarefree {b : ℕ} (hb : ¬ Squarefree b) :
    alphaTrue b = 0 := by
  rw [alphaTrue_def]
  split_ifs
  rfl

/-- The cumulative type weight `ψ_t(R₂) = ∑_{1 ≤ b ≤ ⌊R₂⌋} typeDensity t b * alphaTrue b`. -/
noncomputable def psiTrue (t : QuarticType) (R₂ : ℝ) : ℝ :=
  ∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, typeDensity t b * alphaTrue b

theorem psiTrue_def (t : QuarticType) (R₂ : ℝ) :
    psiTrue t R₂ = ∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, typeDensity t b * alphaTrue b := by
  rfl

/-- Normalized fiber identity relating `(omegaFiber n τ b).card / (32 * n^2)^2 * b^(-2/3)` to
`nCarefreeCountPerB τ b`, the odd-prime Euler factor over `n`, and `alphaTrue b`. -/
theorem card_omegaFiber_div_eq {n : ℕ} (hn_odd : Odd n) (hn_sq : Squarefree n) (τ : ZMod 32)
    {b : ℕ} (hb : 0 < b) (hbn : ∀ ℓ ∈ b.primeFactors, ℓ ≠ 2 → ℓ ∣ n) :
    ((omegaFiber n τ b).card : ℝ) / ((32 * (n : ℝ) ^ 2) ^ 2) * (b : ℝ) ^ (-(2 : ℝ) / 3) =
      ((nCarefreeCountPerB τ b : ℝ) / 1024) *
        (∏ ℓ ∈ n.primeFactors, (1 - 3 / (ℓ : ℝ) ^ 2 + 2 / (ℓ : ℝ) ^ 3)) * alphaTrue b := by
  rw [card_omegaFiber_eq hn_odd hn_sq τ b]
  have hn0 : n ≠ 0 := hn_sq.ne_zero
  by_cases hsb : Squarefree b
  · rw [alphaTrue_of_squarefree hsb]
    have hprod_n : (n : ℝ) = ∏ ℓ ∈ n.primeFactors, (ℓ : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn_sq]
    have hdenom : (32 * (n : ℝ) ^ 2) ^ 2 = 1024 * ∏ ℓ ∈ n.primeFactors, (ℓ : ℝ) ^ 4 := by
      rw [hprod_n, mul_pow, ← pow_mul, ← Finset.prod_pow]; norm_num
    rw [Nat.cast_mul, Nat.cast_prod, hdenom, mul_div_mul_comm, ← Finset.prod_div_distrib]
    have hsub : b.primeFactors.erase 2 ⊆ n.primeFactors := by
      intro ℓ hℓ
      rw [Finset.mem_erase] at hℓ
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hℓ.2, hbn ℓ hℓ.2 hℓ.1, hn0⟩
    have hfactor : ∀ ℓ ∈ n.primeFactors,
        ((localPrimeFiber ℓ (b : ZMod (ℓ ^ 2))).card : ℝ) / (ℓ : ℝ) ^ 4 =
          (1 - 3 / (ℓ : ℝ) ^ 2 + 2 / (ℓ : ℝ) ^ 3) *
            if ℓ ∈ b.primeFactors.erase 2 then ((ℓ : ℝ) / ((ℓ : ℝ) + 2)) else 1 := by
      intro ℓ hℓ
      have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
      have hℓ_ne2 : ℓ ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr hn_odd)
          (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hℓ))
      have hval_dvd : ℓ ∣ (b : ZMod (ℓ ^ 2)).val ↔ ℓ ∣ b := by
        rw [ZMod.val_natCast]; exact Nat.dvd_mod_iff (dvd_pow_self ℓ two_ne_zero)
      by_cases hℓb : ℓ ∣ b
      · have hmem : ℓ ∈ b.primeFactors.erase 2 :=
          Finset.mem_erase.mpr ⟨hℓ_ne2, Nat.mem_primeFactors.mpr ⟨hℓp, hℓb, hb.ne'⟩⟩
        have hbne : (b : ZMod (ℓ ^ 2)) ≠ 0 := by
          rw [ne_eq, ZMod.natCast_eq_zero_iff]
          exact (squarefree_iff_forall_prime_sq b).mp hsb ℓ hℓp
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h),
          card_localPrimeFiber_of_dvd_ne_zero hℓp (hval_dvd.mpr hℓb) hbne,
          density_localPrimeFiber_dvd_ne_zero hℓp]
      · have hnotmem : ℓ ∉ b.primeFactors.erase 2 := fun hm ↦
          hℓb (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hm))
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotmem), mul_one,
          card_localPrimeFiber_of_not_dvd hℓp (mt hval_dvd.mp hℓb),
          density_localPrimeFiber_not_dvd hℓp]
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_ite_mem,
      Finset.inter_eq_right.mpr hsub]
    ring
  · rw [alphaTrue_of_not_squarefree hsb, mul_zero]
    have hex : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ b := by
      by_contra h
      push Not at h
      exact hsb ((squarefree_iff_forall_prime_sq b).mpr h)
    rcases hex with ⟨p, hp, hp2⟩
    by_cases hp2_eq : p = 2
    · subst hp2_eq
      rw [nCarefreeCountPerB_eq_zero_of_four_dvd (by simpa using hp2) τ]; simp
    · have hp_b : p ∈ b.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_pow_self p two_ne_zero) hp2, hb.ne'⟩
      have hp_n : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hbn p hp_b hp2_eq, hn0⟩
      have hbz : (b : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff b (p ^ 2)).mpr hp2
      have hprod0 : ∏ ℓ ∈ n.primeFactors, (localPrimeFiber ℓ (b : ZMod (ℓ ^ 2))).card = 0 :=
        Finset.prod_eq_zero hp_n (by rw [hbz, card_localPrimeFiber_zero])
      rw [hprod0]; simp

/-! ### Section 5: Odd-prime carefree Euler constant -/

/-- The partial odd-prime carefree Euler product up to `Y`. -/
noncomputable def oddPrimePartialProd (Y : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3)

theorem oddPrimePartialProd_def (Y : ℕ) :
    oddPrimePartialProd Y =
      ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3) := by
  rfl

private lemma euler_factor_pos {p : ℕ} (hp : 3 ≤ p) :
    0 < 1 - 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3 := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have heq : 1 - 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3 =
      ((p : ℝ) - 1) ^ 2 * ((p : ℝ) + 2) / (p : ℝ) ^ 3 := by
    field_simp [hp0.ne']; ring
  rw [heq]; positivity

private lemma euler_factor_le_one {p : ℕ} (hp : 3 ≤ p) :
    1 - 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3 ≤ 1 := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hsub : 3 / (p : ℝ) ^ 2 - 2 / (p : ℝ) ^ 3 = (3 * (p : ℝ) - 2) / (p : ℝ) ^ 3 := by
    field_simp [hp0.ne']
  have hpos : 0 ≤ 3 / (p : ℝ) ^ 2 - 2 / (p : ℝ) ^ 3 := by
    rw [hsub]
    have : 0 ≤ 3 * (p : ℝ) - 2 := by linarith
    positivity
  linarith

/-- Every partial odd-prime carefree Euler product is strictly positive. -/
theorem oddPrimePartialProd_pos (Y : ℕ) : 0 < oddPrimePartialProd Y := by
  rw [oddPrimePartialProd_def]
  exact Finset.prod_pos fun p hp ↦
    euler_factor_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1

/-- Every partial odd-prime carefree Euler product is at most `1`. -/
theorem oddPrimePartialProd_le_one (Y : ℕ) : oddPrimePartialProd Y ≤ 1 := by
  rw [oddPrimePartialProd_def]
  refine Finset.prod_le_one₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_Icc] at hp; exact (euler_factor_pos hp.1.1).le
  · rw [Finset.mem_filter, Finset.mem_Icc] at hp; exact euler_factor_le_one hp.1.1

/-- The partial odd-prime carefree Euler product is antitone in `Y`. -/
theorem oddPrimePartialProd_antitone : Antitone oddPrimePartialProd := by
  intro Y₁ Y₂ hY
  rw [oddPrimePartialProd_def, oddPrimePartialProd_def]
  have hsub : (Finset.Icc 3 Y₁).filter Nat.Prime ⊆ (Finset.Icc 3 Y₂).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hY⟩, hp.2⟩
  rw [← Finset.prod_sdiff hsub]
  have hle1 : ∏ p ∈ ((Finset.Icc 3 Y₂).filter Nat.Prime) \ ((Finset.Icc 3 Y₁).filter Nat.Prime),
      (1 - 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hp
      exact (euler_factor_pos hp.1.1.1).le
    · rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hp
      exact euler_factor_le_one hp.1.1.1
  have hpos : 0 ≤ ∏ p ∈ (Finset.Icc 3 Y₁).filter Nat.Prime,
      (1 - 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3) := (oddPrimePartialProd_pos Y₁).le
  nlinarith

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.prod_insert hxs]
    have hx := ha x (Finset.mem_insert_self x s)
    have hs : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hih := ih hs
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi ↦ (hs i hi).1
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    have hprod_nn : 0 ≤ a x * ∑ i ∈ s, a i := mul_nonneg hx.1 hsum_nn
    linarith

private lemma sum_telescope_Icc_five (Y : ℕ) :
    ∑ n ∈ Finset.Icc 5 Y, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) ≤ 1 / 4 := by
  by_cases hY : Y < 4
  · have hempty : Finset.Icc 5 Y = ∅ := by
      ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]; norm_num
  · have hsum_exact : ∀ m : ℕ, 4 ≤ m →
        ∑ n ∈ Finset.Icc 5 m, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) = 1 / 4 - 1 / (m : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ r ihr =>
        by_cases hr4 : r = 3
        · subst hr4
          rw [show Finset.Icc 5 4 = ∅ by decide, Finset.sum_empty]; norm_num
        · have hIcc : Finset.Icc 5 (r + 1) = insert (r + 1) (Finset.Icc 5 r) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ihr (by omega)]
          push_cast; ring
    rw [hsum_exact Y (by omega)]
    have : (0 : ℝ) ≤ 1 / (Y : ℝ) := by positivity
    linarith

private lemma five_div_twentySeven_le_oddPrimePartialProd (Y : ℕ) :
    (5 : ℝ) / 27 ≤ oddPrimePartialProd Y := by
  by_cases hY : Y < 3
  · have hempty : (Finset.Icc 3 Y).filter Nat.Prime = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [oddPrimePartialProd_def, hempty, Finset.prod_empty]; norm_num
  · have h3mem : 3 ∈ (Finset.Icc 3 Y).filter Nat.Prime := by
      simp [show 3 ≤ Y by omega, Nat.prime_three]
    rw [oddPrimePartialProd_def, ← Finset.mul_prod_erase _ _ h3mem]
    have h3val : (1 - 3 / ((3 : ℕ) : ℝ) ^ 2 + 2 / ((3 : ℕ) : ℝ) ^ 3) = 20 / 27 := by norm_num
    rw [h3val]
    have herase : ((Finset.Icc 3 Y).filter Nat.Prime).erase 3 =
        (Finset.Icc 5 Y).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨hp3, ⟨h3p, hpY⟩, hp⟩ ↦ ?_,
        fun ⟨⟨h5p, hpY⟩, hp⟩ ↦ ⟨by omega, ⟨by omega, hpY⟩, hp⟩⟩
      have hp4 : p ≠ 4 := fun h ↦ absurd (h ▸ hp) (by decide)
      exact ⟨⟨by omega, hpY⟩, hp⟩
    rw [herase]
    let S := (Finset.Icc 5 Y).filter Nat.Prime
    let a : ℕ → ℝ := fun p ↦ 3 / (p : ℝ) ^ 2 - 2 / (p : ℝ) ^ 3
    have hrew : ∏ p ∈ S, (1 - 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3) = ∏ p ∈ S, (1 - a p) :=
      Finset.prod_congr rfl fun p _ ↦ by simp only [a]; ring
    rw [hrew]
    have ha_bounds : ∀ p ∈ S, 0 ≤ a p ∧ a p ≤ 1 := by
      intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp
      have hpos := euler_factor_pos (show 3 ≤ p by omega)
      have hle := euler_factor_le_one (show 3 ≤ p by omega)
      exact ⟨by simp only [a]; linarith, by simp only [a]; linarith⟩
    have hlow := one_sub_sum_le_prod_one_sub S a ha_bounds
    have hsum_le : ∑ p ∈ S, a p ≤ 3 / 4 := by
      have hterm : ∀ p ∈ S, a p ≤ 3 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
        intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp
        have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1
        have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have h1 : a p ≤ 3 / (p : ℝ) ^ 2 := by
          simp only [a]
          have : 0 ≤ 2 / (p : ℝ) ^ 3 := by positivity
          linarith
        have h2 : 3 / (p : ℝ) ^ 2 ≤ 3 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
          rw [show 3 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) = 3 / ((p : ℝ) * ((p : ℝ) - 1)) by
            field_simp [hp0.ne', hp1.ne']; ring]
          gcongr; linarith
        exact h1.trans h2
      calc
        ∑ p ∈ S, a p ≤ ∑ p ∈ S, 3 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := Finset.sum_le_sum hterm
        _ ≤ ∑ n ∈ Finset.Icc 5 Y, 3 * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ ↦ ?_
          rw [Finset.mem_Icc] at hn
          have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
          have : 1 / (n : ℝ) ≤ 1 / ((n : ℝ) - 1) := by gcongr <;> linarith
          linarith
        _ = 3 * ∑ n ∈ Finset.Icc 5 Y, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
          rw [← Finset.mul_sum]
        _ ≤ 3 / 4 := by have := sum_telescope_Icc_five Y; linarith
    linarith

/-- The odd-prime carefree Euler constant `∏_{p ≥ 3 prime} (1 - 3 / p^2 + 2 / p^3)`. -/
noncomputable def carefreeEulerOdd : ℝ :=
  ⨅ Y : ℕ, oddPrimePartialProd Y

theorem carefreeEulerOdd_def : carefreeEulerOdd = ⨅ Y : ℕ, oddPrimePartialProd Y := by
  rfl

/-- The partial odd-prime carefree Euler products converge to `carefreeEulerOdd`. -/
theorem tendsto_oddPrimePartialProd :
    Filter.Tendsto oddPrimePartialProd Filter.atTop (nhds carefreeEulerOdd) := by
  rw [carefreeEulerOdd_def]
  exact tendsto_atTop_ciInf oddPrimePartialProd_antitone
    ⟨5 / 27, by rintro _ ⟨Y, rfl⟩; exact five_div_twentySeven_le_oddPrimePartialProd Y⟩

/-- `carefreeEulerOdd` is bounded below by `5 / 27`, hence strictly positive. -/
theorem carefreeEulerOdd_pos : 0 < carefreeEulerOdd := by
  rw [carefreeEulerOdd_def]
  have hge : (5 : ℝ) / 27 ≤ ⨅ Y : ℕ, oddPrimePartialProd Y :=
    le_ciInf five_div_twentySeven_le_oddPrimePartialProd
  linarith

/-- `carefreeEulerOdd` is at most every partial product `oddPrimePartialProd Y`. -/
theorem carefreeEulerOdd_le_oddPrimePartialProd (Y : ℕ) :
    carefreeEulerOdd ≤ oddPrimePartialProd Y := by
  rw [carefreeEulerOdd_def]
  refine ciInf_le ⟨5 / 27, ?_⟩ Y
  rintro _ ⟨k, rfl⟩
  exact five_div_twentySeven_le_oddPrimePartialProd k

/-- `carefreeEulerOdd` is at most `1`. -/
theorem carefreeEulerOdd_le_one : carefreeEulerOdd ≤ 1 :=
  (carefreeEulerOdd_le_oddPrimePartialProd 0).trans (oddPrimePartialProd_le_one 0)

end Papers.arxiv_2506_23766

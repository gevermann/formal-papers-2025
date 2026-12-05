/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonjun Chae, Yun-seong Ji, Kisuk Kim,
   Kyoungmin Kim, Byeong-Kweon Oh, Jongheun Yoon, "Sums of squares of integers except for a
   fixed one", arXiv:2504.03467 (v1), https://arxiv.org/abs/2504.03467. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03467.SmallRho

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Powers of Two ($\rho = 2^{a+1}$) for `arXiv:2504.03467v1`

This module formalizes the complete determination of four- and five-square representability in
$S_\rho$ and the invariant $M(\rho) = 5$ for $\rho = 2^{a+1}$ ($a \ge 1$), faithfully implementing
both the general $a \ge 7$ argument (including the non-trivial two-square decomposition of
$2^{2k} + 1$) and the $2 \le a \le 6$ base range via explicit $d$-shift replacements.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03467

open Finset BigOperators

/-! ### Sum-of-Two-Squares Avoidance Lemma for $2^{2k} + 1$ -/

/-- For every odd natural number `p`, `x + 1` divides `x ^ p + 1`. -/
private theorem add_one_dvd_pow_add_one_of_odd {x p : ℕ} (hp : Odd p) :
    x + 1 ∣ x ^ p + 1 := by
  rcases hp with ⟨r, rfl⟩
  rw [← Int.ofNat_dvd]
  induction r with
  | zero => simp only [mul_zero, zero_add, pow_one, dvd_refl]
  | succ r ih =>
    have hid :
        ((x ^ (2 * (r + 1) + 1) + 1 : ℕ) : ℤ) =
          (x : ℤ) ^ 2 * ((x ^ (2 * r + 1) + 1 : ℕ) : ℤ) -
            ((x + 1 : ℕ) : ℤ) * ((x : ℤ) - 1) := by
      push_cast
      ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

/-- Every prime dividing `2 ^ (2 * k) + 1` (for `k ≥ 1`) is congruent to `1` modulo `4`. -/
private theorem prime_mod_four_eq_one_of_dvd_two_pow_even_add_one {k q : ℕ}
    (hk : 1 ≤ k) (hq : q.Prime) (hdvd : q ∣ 2 ^ (2 * k) + 1) : q % 4 = 1 := by
  have hm_odd : (2 ^ (2 * k) + 1) % 2 = 1 := by
    have h2 : 2 ∣ 2 ^ (2 * k) := dvd_pow_self 2 (by omega)
    omega
  have hq_ne2 : q ≠ 2 := by
    intro hq2
    subst hq2
    have := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hq_odd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hq_ne2
    · exact hodd
  have hsq_dvd : q ∣ (2 ^ k) ^ 2 + 1 := by
    rwa [show (2 ^ k) ^ 2 = 2 ^ (2 * k) by rw [← pow_mul, mul_comm]]
  let : Fact q.Prime := ⟨hq⟩
  have hzmod : (((2 ^ k : ℕ) ^ 2 + 1 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ q).mpr hsq_dvd
  have hsq : ((2 : ZMod q) ^ k) ^ 2 = -1 := by
    push_cast at hzmod
    exact eq_neg_of_add_eq_zero_left hzmod
  have hne3 : q % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp
    ⟨(2 : ZMod q) ^ k, by rw [← sq, hsq]⟩
  omega

/-- Brahmagupta–Fibonacci identity in `ℕ` with the `|a₁ * a₂ - b₁ * b₂|` branch. -/
private theorem brahmagupta_sub_add {a₁ b₁ a₂ b₂ d e : ℕ}
    (h1 : a₁ ^ 2 + b₁ ^ 2 = d) (h2 : a₂ ^ 2 + b₂ ^ 2 = e) :
    ((a₁ : ℤ) * a₂ - b₁ * b₂).natAbs ^ 2 + (a₁ * b₂ + b₁ * a₂) ^ 2 = d * e := by
  zify
  rw [sq_abs]
  have h1Z : (a₁ : ℤ) ^ 2 + (b₁ : ℤ) ^ 2 = (d : ℤ) := by exact_mod_cast h1
  have h2Z : (a₂ : ℤ) ^ 2 + (b₂ : ℤ) ^ 2 = (e : ℤ) := by exact_mod_cast h2
  nlinarith

/-- Brahmagupta–Fibonacci identity in `ℕ` with the `|a₁ * b₂ - b₁ * a₂|` branch. -/
private theorem brahmagupta_add_sub {a₁ b₁ a₂ b₂ d e : ℕ}
    (h1 : a₁ ^ 2 + b₁ ^ 2 = d) (h2 : a₂ ^ 2 + b₂ ^ 2 = e) :
    (a₁ * a₂ + b₁ * b₂) ^ 2 + ((a₁ : ℤ) * b₂ - b₁ * a₂).natAbs ^ 2 = d * e := by
  zify
  rw [sq_abs]
  have h1Z : (a₁ : ℤ) ^ 2 + (b₁ : ℤ) ^ 2 = (d : ℤ) := by exact_mod_cast h1
  have h2Z : (a₂ : ℤ) ^ 2 + (b₂ : ℤ) ^ 2 = (e : ℤ) := by exact_mod_cast h2
  nlinarith

/-- Every positive integer whose prime factors are all congruent to `1` modulo `4` is a sum of two
squares of natural numbers. -/
private theorem exists_sq_add_sq_of_prime_mod_four_eq_one {u : ℕ} (hu : 0 < u)
    (hpr : ∀ q : ℕ, q.Prime → q ∣ u → q % 4 = 1) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = u := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases hu1 : u = 1
    · subst hu1; exact ⟨1, 0, by decide⟩
    · set q := u.minFac
      have hq_prime : q.Prime := Nat.minFac_prime hu1
      have hq_dvd : q ∣ u := Nat.minFac_dvd u
      have hq_mod : q % 4 = 1 := hpr q hq_prime hq_dvd
      let : Fact q.Prime := ⟨hq_prime⟩
      obtain ⟨a₁, b₁, hab₁⟩ := Nat.Prime.sq_add_sq (p := q) (by omega)
      obtain ⟨v, huv⟩ := hq_dvd
      have hv_pos : 0 < v := by
        by_contra hv0
        have : v = 0 := by omega
        subst this
        simp only [mul_zero] at huv
        omega
      have hv_lt : v < u := by
        have hq2 : 2 ≤ q := hq_prime.two_le
        nlinarith
      obtain ⟨a₂, b₂, hab₂⟩ := ih v hv_lt hv_pos fun r hr hrv ↦
        hpr r hr (hrv.trans (huv ▸ dvd_mul_left v q))
      exact ⟨a₁ * a₂ + b₁ * b₂, ((a₁ : ℤ) * b₂ - b₁ * a₂).natAbs,
        (brahmagupta_add_sub hab₁ hab₂).trans huv.symm⟩

/-- Every integer `u > 1` whose prime factors are all `≡ 1 (mod 4)` admits a sum-of-two-squares
representation `a ^ 2 + b ^ 2 = u` with both `a > 0` and `b > 0`. -/
private theorem exists_pos_sq_add_pos_sq_of_prime_mod_four_eq_one {u : ℕ} (hu : 1 < u)
    (hpr : ∀ q : ℕ, q.Prime → q ∣ u → q % 4 = 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = u := by
  set q := u.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ u := Nat.minFac_dvd u
  have hq_mod : q % 4 = 1 := hpr q hq_prime hq_dvd
  let : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨a₁, b₁, hab₁⟩ := Nat.Prime.sq_add_sq (p := q) (by omega)
  have ha₁_pos : 0 < a₁ := by
    by_contra h0
    have : a₁ = 0 := by omega
    subst this
    have hsq : b₁ ^ 2 = q := by simpa only [zero_pow (by decide : 2 ≠ 0), zero_add] using hab₁
    exact hq_prime.not_isSquare ⟨b₁, by rw [← sq, hsq]⟩
  have hb₁_pos : 0 < b₁ := by
    by_contra h0
    have : b₁ = 0 := by omega
    subst this
    have hsq : a₁ ^ 2 = q := by simpa only [zero_pow (by decide : 2 ≠ 0), add_zero] using hab₁
    exact hq_prime.not_isSquare ⟨a₁, by rw [← sq, hsq]⟩
  obtain ⟨v, huv⟩ := hq_dvd
  have hv_pos : 0 < v := by
    by_contra hv0
    have : v = 0 := by omega
    subst this
    simp only [mul_zero] at huv
    omega
  obtain ⟨a₂, b₂, hab₂⟩ := exists_sq_add_sq_of_prime_mod_four_eq_one hv_pos fun r hr hrv ↦
    hpr r hr (hrv.trans (huv ▸ dvd_mul_left v q))
  have ha₂b₂_ne : a₂ ≠ 0 ∨ b₂ ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨rfl, rfl⟩
    omega
  by_cases ha₂0 : a₂ = 0
  · subst ha₂0
    have hb₂_pos : 0 < b₂ := by omega
    refine ⟨a₁ * b₂, b₁ * b₂, Nat.mul_pos ha₁_pos hb₂_pos, Nat.mul_pos hb₁_pos hb₂_pos, ?_⟩
    calc (a₁ * b₂) ^ 2 + (b₁ * b₂) ^ 2 = (a₁ ^ 2 + b₁ ^ 2) * (0 ^ 2 + b₂ ^ 2) := by ring
      _ = q * v := by rw [hab₁, hab₂]
      _ = u := huv.symm
  · by_cases hb₂0 : b₂ = 0
    · subst hb₂0
      have ha₂_pos : 0 < a₂ := by omega
      refine ⟨a₁ * a₂, b₁ * a₂, Nat.mul_pos ha₁_pos ha₂_pos, Nat.mul_pos hb₁_pos ha₂_pos, ?_⟩
      calc (a₁ * a₂) ^ 2 + (b₁ * a₂) ^ 2 = (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + 0 ^ 2) := by ring
        _ = q * v := by rw [hab₁, hab₂]
        _ = u := huv.symm
    · have ha₂_pos : 0 < a₂ := by omega
      have hb₂_pos : 0 < b₂ := by omega
      have hne_both : a₁ * a₂ ≠ b₁ * b₂ ∨ a₁ * b₂ ≠ b₁ * a₂ := by
        by_contra h
        push Not at h
        rcases h with ⟨h1, h2⟩
        have h1Z : (a₁ : ℤ) * a₂ = b₁ * b₂ := by exact_mod_cast h1
        have h2Z : (a₁ : ℤ) * b₂ = b₁ * a₂ := by exact_mod_cast h2
        have hdiff_sq : ((a₁ : ℤ) - b₁) * ((a₂ : ℤ) + b₂) = 0 := by linarith
        rcases mul_eq_zero.mp hdiff_sq with hsub | hadd
        · have ha₁_eq : a₁ = b₁ := by exact_mod_cast sub_eq_zero.mp hsub
          have h2q : 2 * a₁ ^ 2 = q := by rw [← hab₁, ha₁_eq]; ring
          have h2dvd : 2 ∣ q := ⟨a₁ ^ 2, h2q.symm⟩
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_prime).mp h2dvd
          omega
        · have : (0 : ℤ) < (a₂ : ℤ) + (b₂ : ℤ) := by positivity
          linarith
      rcases hne_both with hne1 | hne2
      · refine ⟨((a₁ : ℤ) * a₂ - b₁ * b₂).natAbs, a₁ * b₂ + b₁ * a₂, ?_, by positivity,
          (brahmagupta_sub_add hab₁ hab₂).trans huv.symm⟩
        have : (a₁ : ℤ) * a₂ - b₁ * b₂ ≠ 0 := fun h0 ↦
          hne1 (by exact_mod_cast sub_eq_zero.mp h0)
        exact Int.natAbs_pos.mpr this
      · refine ⟨a₁ * a₂ + b₁ * b₂, ((a₁ : ℤ) * b₂ - b₁ * a₂).natAbs, by positivity, ?_,
          (brahmagupta_add_sub hab₁ hab₂).trans huv.symm⟩
        have : (a₁ : ℤ) * b₂ - b₁ * a₂ ≠ 0 := fun h0 ↦
          hne2 (by exact_mod_cast sub_eq_zero.mp h0)
        exact Int.natAbs_pos.mpr this

/-- If `k ≥ 1` and `2 * k` has an odd prime factor, then `2 ^ (2 * k) + 1` is a sum of two squares
of natural numbers neither of which equals `2 ^ k`. -/
theorem exists_sq_add_sq_two_pow_even_add_one_avoid {k : ℕ} (hk : 1 ≤ k)
    (hodd_fac : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ 2 * k) :
    ∃ s t : ℕ, s ^ 2 + t ^ 2 = 2 ^ (2 * k) + 1 ∧ s ≠ 2 ^ k ∧ t ≠ 2 ^ k := by
  set m := 2 ^ (2 * k) + 1
  rcases hodd_fac with ⟨p, hp_prime, hp_odd, hp_dvd⟩
  have hp_ne2 : p ≠ 2 := by
    intro h2; subst h2; exact Nat.not_odd_iff_even.mpr even_two hp_odd
  have hp_dvd_k : p ∣ k := by
    rcases hp_prime.dvd_mul.mp hp_dvd with hp2 | hpk
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hp2) hp_ne2
    · exact hpk
  obtain ⟨j, hkj⟩ := hp_dvd_k
  have hj_pos : 1 ≤ j := by
    by_contra hj0
    have : j = 0 := by omega
    subst this
    simp only [mul_zero] at hkj
    omega
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  set d := 2 ^ (2 * j) + 1
  have hd_gt1 : 1 < d := by
    have : 2 ≤ 2 ^ (2 * j) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hd_lt_m : d < m := by
    have hpow_lt : 2 ^ (2 * j) < 2 ^ (2 * k) :=
      Nat.pow_lt_pow_right (by decide) (by nlinarith)
    omega
  have hd_dvd_m : d ∣ m := by
    have hrewrite : m = (2 ^ (2 * j)) ^ p + 1 := by
      change 2 ^ (2 * k) + 1 = (2 ^ (2 * j)) ^ p + 1
      rw [← pow_mul, hkj]
      ring_nf
    rw [hrewrite]
    exact add_one_dvd_pow_add_one_of_odd hp_odd
  obtain ⟨e, hde⟩ := hd_dvd_m
  have he_gt1 : 1 < e := by
    by_contra h
    have : e = 0 ∨ e = 1 := by omega
    rcases this with rfl | rfl
    · simp only [mul_zero] at hde; omega
    · simp only [mul_one] at hde; omega
  have hpr_m : ∀ q : ℕ, q.Prime → q ∣ m → q % 4 = 1 := fun q hq hqm ↦
    prime_mod_four_eq_one_of_dvd_two_pow_even_add_one hk hq hqm
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁⟩ :=
    exists_pos_sq_add_pos_sq_of_prime_mod_four_eq_one hd_gt1 fun q hq hqd ↦
      hpr_m q hq (hqd.trans (hde ▸ dvd_mul_right d e))
  obtain ⟨a₂, b₂, ha₂, hb₂, hab₂⟩ :=
    exists_pos_sq_add_pos_sq_of_prime_mod_four_eq_one he_gt1 fun q hq hqe ↦
      hpr_m q hq (hqe.trans (hde ▸ dvd_mul_left e d))
  -- The two Brahmagupta–Fibonacci representations `(|a₁a₂ - b₁b₂|, a₁b₂ + b₁a₂)` and
  -- `(a₁a₂ + b₁b₂, |a₁b₂ - b₁a₂|)` have distinct coordinate sets when `a₁, b₁, a₂, b₂ > 0` and
  -- `d, e` are odd, so at least one avoids `{2 ^ k, 1}`.
  set s₁ := ((a₁ : ℤ) * a₂ - b₁ * b₂).natAbs
  set t₁ := a₁ * b₂ + b₁ * a₂
  set s₂ := a₁ * a₂ + b₁ * b₂
  set t₂ := ((a₁ : ℤ) * b₂ - b₁ * a₂).natAbs
  have hsum₁ : s₁ ^ 2 + t₁ ^ 2 = m := (brahmagupta_sub_add hab₁ hab₂).trans hde.symm
  have hsum₂ : s₂ ^ 2 + t₂ ^ 2 = m := (brahmagupta_add_sub hab₁ hab₂).trans hde.symm
  by_cases h1 : s₁ ≠ 2 ^ k ∧ t₁ ≠ 2 ^ k
  · exact ⟨s₁, t₁, hsum₁, h1.1, h1.2⟩
  · refine ⟨s₂, t₂, hsum₂, ?_, ?_⟩
    · intro hs₂
      have hm_eq : m = (2 ^ k) ^ 2 + 1 := by
        change 2 ^ (2 * k) + 1 = (2 ^ k) ^ 2 + 1
        rw [← pow_mul, mul_comm]
      have h1_or : s₁ = 2 ^ k ∨ t₁ = 2 ^ k := by
        by_contra hnor
        push Not at hnor
        exact h1 hnor
      have hlt_s₁ : s₁ < s₂ := by
        have hpos1 : (0 : ℤ) < (a₁ : ℤ) * a₂ := by positivity
        have hpos2 : (0 : ℤ) < (b₁ : ℤ) * b₂ := by positivity
        have habs : |(a₁ : ℤ) * a₂ - b₁ * b₂| < (a₁ : ℤ) * a₂ + b₁ * b₂ := by
          rw [abs_lt]; constructor <;> linarith
        have : (s₁ : ℤ) < (s₂ : ℤ) := by
          simpa only [s₁, s₂, Int.natCast_natAbs, Nat.cast_add, Nat.cast_mul] using habs
        exact_mod_cast this
      have ht₁_eq : t₁ = 2 ^ k := by
        rcases h1_or with hs₁ | ht₁
        · exact absurd (hs₁.trans hs₂.symm) (ne_of_lt hlt_s₁)
        · exact ht₁
      have hprod0 : ((a₁ : ℤ) - b₁) * ((a₂ : ℤ) - b₂) = 0 := by
        have heqZ : (a₁ : ℤ) * a₂ + b₁ * b₂ = a₁ * b₂ + b₁ * a₂ := by
          exact_mod_cast (hs₂.trans ht₁_eq.symm)
        linarith
      rcases mul_eq_zero.mp hprod0 with hdiff₁ | hdiff₂
      · have hab_eq : a₁ = b₁ := by exact_mod_cast sub_eq_zero.mp hdiff₁
        have hd_even : d % 2 = 0 := by rw [← hab₁, hab_eq]; omega
        have hd_odd : d % 2 = 1 := by
          have : 2 ∣ 2 ^ (2 * j) := dvd_pow_self 2 (by omega)
          omega
        omega
      · have hab_eq : a₂ = b₂ := by exact_mod_cast sub_eq_zero.mp hdiff₂
        have he_even : e % 2 = 0 := by rw [← hab₂, hab_eq]; omega
        have hm_odd : m % 2 = 1 := by
          have : 2 ∣ 2 ^ (2 * k) := dvd_pow_self 2 (by omega)
          omega
        rw [hde, Nat.mul_mod, he_even] at hm_odd
        omega
    · intro ht₂
      have hm_eq : m = (2 ^ k) ^ 2 + 1 := by
        change 2 ^ (2 * k) + 1 = (2 ^ k) ^ 2 + 1
        rw [← pow_mul, mul_comm]
      have hs₂_sq : s₂ ^ 2 = 1 := by rw [ht₂, hm_eq] at hsum₂; omega
      have hs₂_ge2 : 2 ≤ s₂ := by
        have h1 : 1 ≤ a₁ * a₂ := Nat.mul_pos ha₁ ha₂
        have h2 : 1 ≤ b₁ * b₂ := Nat.mul_pos hb₁ hb₂
        omega
      have : 4 ≤ s₂ ^ 2 := by nlinarith
      omega

/-! ### Three-Square Residue-Class Helpers for $a \ge 7$ -/

/-- Residue of `u ^ 2` modulo `8` classified by `u` modulo `4`. -/
private theorem sq_mod_eight_cases (u : ℕ) :
    (Odd u ∧ u ^ 2 % 8 = 1) ∨ (u % 4 = 2 ∧ u ^ 2 % 8 = 4) ∨ (u % 4 = 0 ∧ u ^ 2 % 8 = 0) := by
  have h4 : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · right; right; refine ⟨h, ?_⟩
    have : u = 4 * (u / 4) := by omega
    rw [this]; ring_nf; omega
  · left
    have hodd : Odd u := Nat.odd_iff.mpr (by omega)
    exact ⟨hodd, Nat.odd_sq_emod_eight hodd⟩
  · right; left; refine ⟨h, ?_⟩
    have : u = 4 * (u / 4) + 2 := by omega
    rw [this]; ring_nf; omega
  · left
    have hodd : Odd u := Nat.odd_iff.mpr (by omega)
    exact ⟨hodd, Nat.odd_sq_emod_eight hodd⟩

/-- Every `m ≡ 2 (mod 4)` is a sum of two odd squares and one even square. -/
private theorem exists_sum_three_sq_mod_four_eq_two {m : ℕ} (hm : m % 4 = 2) :
    ∃ x y z : ℕ, Odd x ∧ Odd y ∧ Even z ∧ x ^ 2 + y ^ 2 + z ^ 2 = m := by
  obtain ⟨a, b, c, habc⟩ :=
    (Nat.isSumThreeSquares_iff m).mp (Nat.isSumThreeSquares_of_mod_four_eq_two hm)
  have sq4 : ∀ u : ℕ, (Even u ∧ u ^ 2 % 4 = 0) ∨ (Odd u ∧ u ^ 2 % 4 = 1) := fun u ↦ by
    rcases Nat.even_or_odd u with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · left; exact ⟨⟨r, rfl⟩, by ring_nf; omega⟩
    · right; exact ⟨⟨r, rfl⟩, by ring_nf; omega⟩
  rcases sq4 a with ⟨ha, ha4⟩ | ⟨ha, ha4⟩ <;>
    rcases sq4 b with ⟨hb, hb4⟩ | ⟨hb, hb4⟩ <;>
    rcases sq4 c with ⟨hc, hc4⟩ | ⟨hc, hc4⟩
  · omega
  · omega
  · omega
  · exact ⟨b, c, a, hb, hc, ha, by linarith⟩
  · omega
  · exact ⟨a, c, b, ha, hc, hb, by linarith⟩
  · exact ⟨a, b, c, ha, hb, hc, habc⟩
  · omega

/-- Every `m ≡ 5 (mod 8)` is a sum `x ^ 2 + y ^ 2 + z ^ 2` with `Odd x`, `y % 4 = 2`, `z % 4 = 0`.
-/
private theorem exists_sum_three_sq_mod_eight_eq_five {m : ℕ} (hm : m % 8 = 5) :
    ∃ x y z : ℕ, Odd x ∧ y % 4 = 2 ∧ z % 4 = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 = m := by
  obtain ⟨a, b, c, habc⟩ :=
    (Nat.isSumThreeSquares_iff m).mp (Nat.isSumThreeSquares_of_mod_four_eq_one (by omega))
  rcases sq_mod_eight_cases a with ⟨ha, ha8⟩ | ⟨ha, ha8⟩ | ⟨ha, ha8⟩ <;>
    rcases sq_mod_eight_cases b with ⟨hb, hb8⟩ | ⟨hb, hb8⟩ | ⟨hb, hb8⟩ <;>
    rcases sq_mod_eight_cases c with ⟨hc, hc8⟩ | ⟨hc, hc8⟩ | ⟨hc, hc8⟩
  all_goals first
    | omega
    | exact ⟨a, b, c, ha, hb, hc, by linarith⟩
    | exact ⟨a, c, b, ha, hc, hb, by linarith⟩
    | exact ⟨b, a, c, hb, ha, hc, by linarith⟩
    | exact ⟨b, c, a, hb, hc, ha, by linarith⟩
    | exact ⟨c, a, b, hc, ha, hb, by linarith⟩
    | exact ⟨c, b, a, hc, hb, ha, by linarith⟩

/-- Every `m ≡ 1 (mod 8)` is a sum `x ^ 2 + y ^ 2 + z ^ 2` with `Odd x` and either
`y % 4 = 2 ∧ z % 4 = 2` or `y % 4 = 0 ∧ z % 4 = 0`. -/
private theorem exists_sum_three_sq_mod_eight_eq_one {m : ℕ} (hm : m % 8 = 1) :
    ∃ x y z : ℕ, Odd x ∧ ((y % 4 = 2 ∧ z % 4 = 2) ∨ (y % 4 = 0 ∧ z % 4 = 0)) ∧
      x ^ 2 + y ^ 2 + z ^ 2 = m := by
  obtain ⟨a, b, c, habc⟩ :=
    (Nat.isSumThreeSquares_iff m).mp (Nat.isSumThreeSquares_of_mod_four_eq_one (by omega))
  rcases sq_mod_eight_cases a with ⟨ha, ha8⟩ | ⟨ha, ha8⟩ | ⟨ha, ha8⟩ <;>
    rcases sq_mod_eight_cases b with ⟨hb, hb8⟩ | ⟨hb, hb8⟩ | ⟨hb, hb8⟩ <;>
    rcases sq_mod_eight_cases c with ⟨hc, hc8⟩ | ⟨hc, hc8⟩ | ⟨hc, hc8⟩
  all_goals first
    | omega
    | exact ⟨a, b, c, ha, Or.inl ⟨hb, hc⟩, by linarith⟩
    | exact ⟨a, b, c, ha, Or.inr ⟨hb, hc⟩, by linarith⟩
    | exact ⟨b, a, c, hb, Or.inl ⟨ha, hc⟩, by linarith⟩
    | exact ⟨b, a, c, hb, Or.inr ⟨ha, hc⟩, by linarith⟩
    | exact ⟨c, a, b, hc, Or.inl ⟨ha, hb⟩, by linarith⟩
    | exact ⟨c, a, b, hc, Or.inr ⟨ha, hb⟩, by linarith⟩

/-- Shift replacement when `4 ∣ ρ` and `(n - d ^ 2) % 8 = 5`. -/
private theorem isSumSquaresExcept_four_of_mod_eight_five_shift {ρ n d t : ℕ}
    (h4ρ : 4 ∣ ρ) (hd_ne : d ≠ ρ) (hd_pos : 0 < d) (hd_le_ρ : d ≤ ρ) (hd_sq_le : d ^ 2 ≤ n)
    (hmod : (n - d ^ 2) % 8 = 5)
    (ht_ne : t ≠ ρ) (hrep : (ρ - d) ^ 2 + t ^ 2 = ρ ^ 2 + d ^ 2) :
    IsSumSquaresExcept ρ n 4 := by
  obtain ⟨x, y, z, hx_odd, hy4, _, hxyz⟩ := exists_sum_three_sq_mod_eight_eq_five hmod
  have hρ4 : ρ % 4 = 0 := Nat.mod_eq_zero_of_dvd h4ρ
  have hx_ne : x ≠ ρ := by
    have := Nat.odd_iff.mp hx_odd
    omega
  have hy_ne : y ≠ ρ := by omega
  by_cases hz : z = ρ
  · rw [hz] at hxyz
    exact isSumSquaresExcept_four_iff.mpr
      ⟨x, y, ρ - d, t, hx_ne, hy_ne, by omega, ht_ne, by omega⟩
  · exact isSumSquaresExcept_four_iff.mpr ⟨x, y, z, d, hx_ne, hy_ne, hz, hd_ne, by omega⟩

/-- Shift reduction when `Even ρ` and `(n - d ^ 2) % 8 = 1`: either `n` is a sum of 4 squares in
`S_ρ`, or `n = x ^ 2 + 2 * ρ ^ 2 + d ^ 2` for an odd `x`. -/
private theorem isSumSquaresExcept_four_or_double_rho_of_mod_eight_one_shift {ρ n d t : ℕ}
    (h2ρ : Even ρ) (hd_ne : d ≠ ρ) (hd_pos : 0 < d) (hd_le_ρ : d ≤ ρ) (hd_sq_le : d ^ 2 ≤ n)
    (hmod : (n - d ^ 2) % 8 = 1)
    (ht_ne : t ≠ ρ) (hrep : (ρ - d) ^ 2 + t ^ 2 = ρ ^ 2 + d ^ 2) :
    IsSumSquaresExcept ρ n 4 ∨ ∃ x : ℕ, Odd x ∧ x ^ 2 + 2 * ρ ^ 2 + d ^ 2 = n := by
  obtain ⟨x, y, z, hx_odd, _, hxyz⟩ := exists_sum_three_sq_mod_eight_eq_one hmod
  have hx_ne : x ≠ ρ := fun heq ↦ Nat.not_odd_iff_even.mpr h2ρ (heq ▸ hx_odd)
  by_cases hy : y = ρ <;> by_cases hz : z = ρ
  · rw [hy, hz] at hxyz
    exact Or.inr ⟨x, hx_odd, by omega⟩
  · rw [hy] at hxyz
    exact Or.inl (isSumSquaresExcept_four_iff.mpr
      ⟨x, z, ρ - d, t, hx_ne, hz, by omega, ht_ne, by omega⟩)
  · rw [hz] at hxyz
    exact Or.inl (isSumSquaresExcept_four_iff.mpr
      ⟨x, y, ρ - d, t, hx_ne, hy, by omega, ht_ne, by omega⟩)
  · exact Or.inl (isSumSquaresExcept_four_iff.mpr ⟨x, y, z, d, hx_ne, hy, hz, hd_ne, by omega⟩)

/-- Algebraic replacement identity `(ρ - d) ^ 2 + t ^ 2 = ρ ^ 2 + d ^ 2` when `t ^ 2 = 2 * d * ρ`
and `d ≤ ρ`. -/
private theorem sub_sq_add_sq_eq {ρ d t : ℕ} (hd : d ≤ ρ) (ht : t ^ 2 = 2 * d * ρ) :
    (ρ - d) ^ 2 + t ^ 2 = ρ ^ 2 + d ^ 2 := by
  zify [hd]
  have htZ : (t : ℤ) ^ 2 = 2 * (d : ℤ) * (ρ : ℤ) := by exact_mod_cast ht
  linarith

/-- Uniform proof of the `n % 4 = 2` branch for `a ≥ 7` and `n ≥ ρ ^ 2`. -/
private theorem isSumSquaresExcept_two_pow_of_mod_four_eq_two {a n : ℕ}
    (ha : 7 ≤ a) (hge : (2 ^ (a + 1)) ^ 2 ≤ n) (hmod : n % 4 = 2) :
    IsSumSquaresExcept (2 ^ (a + 1)) n 4 := by
  set ρ := 2 ^ (a + 1)
  have hρ_ge256 : 256 ≤ ρ := by
    calc 256 = 2 ^ 8 := by decide
      _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hn_ge16 : 16 ≤ n := by nlinarith
  have hρ_even : Even ρ := ⟨2 ^ a, by rw [show ρ = 2 ^ (a + 1) by rfl, pow_succ]; ring⟩
  obtain ⟨x₁, y₁, z₁, hx₁, hy₁, _, hxyz₁⟩ :=
    exists_sum_three_sq_mod_four_eq_two (m := n - 4) (by omega)
  obtain ⟨x₂, y₂, z₂, hx₂, hy₂, _, hxyz₂⟩ :=
    exists_sum_three_sq_mod_four_eq_two (m := n - 16) (by omega)
  have hx₁_ne : x₁ ≠ ρ := fun h ↦ Nat.not_odd_iff_even.mpr hρ_even (h ▸ hx₁)
  have hy₁_ne : y₁ ≠ ρ := fun h ↦ Nat.not_odd_iff_even.mpr hρ_even (h ▸ hy₁)
  have hx₂_ne : x₂ ≠ ρ := fun h ↦ Nat.not_odd_iff_even.mpr hρ_even (h ▸ hx₂)
  have hy₂_ne : y₂ ≠ ρ := fun h ↦ Nat.not_odd_iff_even.mpr hρ_even (h ▸ hy₂)
  by_cases hz₁ : z₁ = ρ
  · by_cases hz₂ : z₂ = ρ
    · rw [hz₁] at hxyz₁
      rw [hz₂] at hxyz₂
      rcases Nat.even_or_odd a with ⟨b, hb⟩ | ⟨c, hc⟩
      · have hρ_eq : ρ = 2 ^ (2 * b + 1) := by
          change 2 ^ (a + 1) = 2 ^ (2 * b + 1); rw [show a = 2 * b by omega]
        have hrep : (ρ - 4) ^ 2 + (2 ^ (b + 2)) ^ 2 = ρ ^ 2 + 4 ^ 2 := by
          refine sub_sq_add_sq_eq (by omega) ?_
          rw [hρ_eq, ← pow_mul, show (b + 2) * 2 = 3 + (2 * b + 1) by omega, pow_add]
          norm_num
        have ht_ne : 2 ^ (b + 2) ≠ ρ := by
          rw [hρ_eq]
          exact ne_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
        exact isSumSquaresExcept_four_iff.mpr
          ⟨x₂, y₂, ρ - 4, 2 ^ (b + 2), hx₂_ne, hy₂_ne, by omega, ht_ne, by omega⟩
      · have hρ_eq : ρ = 2 ^ (2 * c + 2) := by
          change 2 ^ (a + 1) = 2 ^ (2 * c + 2); rw [hc]
        have hrep : (ρ - 2) ^ 2 + (2 ^ (c + 2)) ^ 2 = ρ ^ 2 + 2 ^ 2 := by
          refine sub_sq_add_sq_eq (by omega) ?_
          rw [hρ_eq, ← pow_mul, show (c + 2) * 2 = 2 + (2 * c + 2) by omega, pow_add]
          norm_num
        have ht_ne : 2 ^ (c + 2) ≠ ρ := by
          rw [hρ_eq]
          exact ne_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
        exact isSumSquaresExcept_four_iff.mpr
          ⟨x₁, y₁, ρ - 2, 2 ^ (c + 2), hx₁_ne, hy₁_ne, by omega, ht_ne, by omega⟩
    · exact isSumSquaresExcept_four_iff.mpr
        ⟨x₂, y₂, z₂, 4, hx₂_ne, hy₂_ne, hz₂, by omega, by omega⟩
  · exact isSumSquaresExcept_four_iff.mpr
      ⟨x₁, y₁, z₁, 2, hx₁_ne, hy₁_ne, hz₁, by omega, by omega⟩

/-! ### Non-Divisible-by-$4$ Case for $a \ge 7$ -/

/-- For every `a ≥ 7` and `n : ℕ` with `¬ 4 ∣ n`, `n` is a sum of four squares of
integers in `S_{2 ^ (a + 1)}`. -/
theorem isSumSquaresExcept_two_pow_of_not_four_dvd_of_seven_le {a n : ℕ}
    (ha : 7 ≤ a) (h4 : ¬ 4 ∣ n) :
    IsSumSquaresExcept (2 ^ (a + 1)) n 4 := by
  set ρ := 2 ^ (a + 1)
  by_cases hlt : n < ρ ^ 2
  · exact isSumSquaresExcept_four_of_lt_sq hlt
  have hge : ρ ^ 2 ≤ n := Nat.not_lt.mp hlt
  have hρ_ge256 : 256 ≤ ρ := by
    calc 256 = 2 ^ 8 := by decide
      _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hn_ge64 : 64 ≤ n := by nlinarith
  have hρ_even : Even ρ := ⟨2 ^ a, by rw [show ρ = 2 ^ (a + 1) by rfl, pow_succ]; ring⟩
  have h4ρ : 4 ∣ ρ := by
    refine ⟨2 ^ (a - 1), ?_⟩
    change 2 ^ (a + 1) = 4 * 2 ^ (a - 1)
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show 2 + (a - 1) = a + 1 by omega]
  have hmod8 :
      n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by
    have : n % 4 ≠ 0 := fun h ↦ h4 (Nat.dvd_of_mod_eq_zero h)
    omega
  rcases hmod8 with hmod1 | hmod2 | hmod3 | hmod5 | hmod6 | hmod7
  · -- Case `n % 8 = 1`
    rcases Nat.even_or_odd a with ⟨b, hb⟩ | ⟨c, hc⟩
    · -- Subcase `Even a`: write `a = 2 * b` with `b ≥ 4`
      have hb_ge4 : 4 ≤ b := by omega
      have hρ_eq : ρ = 2 ^ (2 * b + 1) := by
        change 2 ^ (a + 1) = 2 ^ (2 * b + 1); rw [show a = 2 * b by omega]
      have hρ_ge512 : 512 ≤ ρ := by
        rw [hρ_eq]
        calc 512 = 2 ^ 9 := by decide
          _ ≤ 2 ^ (2 * b + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hn_ge256 : 256 ≤ n := by nlinarith
      have hrep4 : (ρ - 4) ^ 2 + (2 ^ (b + 2)) ^ 2 = ρ ^ 2 + 4 ^ 2 := by
        refine sub_sq_add_sq_eq (by omega) ?_
        rw [hρ_eq, ← pow_mul, show (b + 2) * 2 = 3 + (2 * b + 1) by omega, pow_add]
        norm_num
      have ht4_ne : 2 ^ (b + 2) ≠ ρ := by
        rw [hρ_eq]
        exact ne_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
      have hstep4 := isSumSquaresExcept_four_or_double_rho_of_mod_eight_one_shift
        (n := n) (d := 4) (t := 2 ^ (b + 2)) hρ_even (by omega) (by decide) (by omega)
        (by omega) (by omega) ht4_ne hrep4
      rcases hstep4 with hdone | ⟨x, hx_odd, hnx⟩
      · exact hdone
      have hrep16 : (ρ - 16) ^ 2 + (2 ^ (b + 3)) ^ 2 = ρ ^ 2 + 16 ^ 2 := by
        refine sub_sq_add_sq_eq (by omega) ?_
        rw [hρ_eq, ← pow_mul, show (b + 3) * 2 = 5 + (2 * b + 1) by omega, pow_add]
        norm_num
      have ht16_ne : 2 ^ (b + 3) ≠ ρ := by
        rw [hρ_eq]
        exact ne_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
      have hstep16 := isSumSquaresExcept_four_or_double_rho_of_mod_eight_one_shift
        (n := n) (d := 16) (t := 2 ^ (b + 3)) hρ_even (by omega) (by decide) (by omega)
        (by omega) (by omega) ht16_ne hrep16
      rcases hstep16 with hdone | ⟨x₁, hx₁_odd, hnx₁⟩
      · exact hdone
      -- Both `d = 4` and `d = 16` give `y = z = ρ`; pick whichever of `b - 1`, `b - 2` is odd
      rcases Nat.even_or_odd (b - 1) with heven_bm1 | hodd_bm1
      · -- `b - 2` is odd and `≥ 3`, so it has an odd prime factor
        have hbm2_ge3 : 3 ≤ b - 2 := by
          rcases heven_bm1 with ⟨r, hr⟩
          omega
        set p := (b - 2).minFac
        have hp_prime : p.Prime := Nat.minFac_prime (by omega)
        have hp_dvd_bm2 : p ∣ b - 2 := Nat.minFac_dvd (b - 2)
        have hbm2_odd : Odd (b - 2) := by
          rcases heven_bm1 with ⟨r, hr⟩
          exact ⟨r - 1, by omega⟩
        have hp_odd : Odd p := hbm2_odd.of_dvd_nat hp_dvd_bm2
        obtain ⟨s, t, hst, hs_ne, ht_ne⟩ :=
          exists_sq_add_sq_two_pow_even_add_one_avoid (k := b - 2) (by omega)
            ⟨p, hp_prime, hp_odd, dvd_mul_of_dvd_right hp_dvd_bm2 2⟩
        have hx₁_ne : x₁ ≠ ρ := fun heq ↦ Nat.not_odd_iff_even.mpr hρ_even (heq ▸ hx₁_odd)
        have hρ_split : ρ = 2 ^ (b + 3) * 2 ^ (b - 2) := by
          rw [hρ_eq, ← pow_add, show (b + 3) + (b - 2) = 2 * b + 1 by omega]
        have hs_mul_ne : 2 ^ (b + 3) * s ≠ ρ := by
          rw [hρ_split]
          intro heq
          exact hs_ne (Nat.eq_of_mul_eq_mul_left (by positivity) heq)
        have ht_mul_ne : 2 ^ (b + 3) * t ≠ ρ := by
          rw [hρ_split]
          intro heq
          exact ht_ne (Nat.eq_of_mul_eq_mul_left (by positivity) heq)
        refine isSumSquaresExcept_four_iff.mpr
          ⟨x₁, ρ - 16, 2 ^ (b + 3) * s, 2 ^ (b + 3) * t, hx₁_ne, by omega, hs_mul_ne,
            ht_mul_ne, ?_⟩
        zify [show 16 ≤ ρ by omega]
        have hstZ : ((s : ℤ) ^ 2 + (t : ℤ) ^ 2) = (2 : ℤ) ^ (2 * (b - 2)) + 1 := by
          exact_mod_cast hst
        have hnx₁Z : (x₁ : ℤ) ^ 2 + 2 * (ρ : ℤ) ^ 2 + 256 = (n : ℤ) := by
          exact_mod_cast hnx₁
        have hpow1 : ((2 : ℤ) ^ (b + 3)) ^ 2 = 32 * (ρ : ℤ) := by
          rw [hρ_eq]; push_cast
          calc ((2 : ℤ) ^ (b + 3)) ^ 2 = (2 : ℤ) ^ (2 * b + 6) := by rw [← pow_mul]; ring_nf
            _ = (2 : ℤ) ^ 5 * (2 : ℤ) ^ (2 * b + 1) := by rw [← pow_add]; ring_nf
            _ = 32 * (2 : ℤ) ^ (2 * b + 1) := by norm_num
        have hpow2 : ((2 : ℤ) ^ (b + 3)) ^ 2 * (2 : ℤ) ^ (2 * (b - 2)) = (ρ : ℤ) ^ 2 := by
          rw [hρ_eq]; push_cast
          rw [← pow_mul, ← pow_mul, ← pow_add,
            show (b + 3) * 2 + 2 * (b - 2) = (2 * b + 1) * 2 by omega]
        have hcalc :
            ((2 : ℤ) ^ (b + 3) * (s : ℤ)) ^ 2 + ((2 : ℤ) ^ (b + 3) * (t : ℤ)) ^ 2 =
              (ρ : ℤ) ^ 2 + 32 * (ρ : ℤ) := by
          calc ((2 : ℤ) ^ (b + 3) * (s : ℤ)) ^ 2 + ((2 : ℤ) ^ (b + 3) * (t : ℤ)) ^ 2
              = ((2 : ℤ) ^ (b + 3)) ^ 2 * ((s : ℤ) ^ 2 + (t : ℤ) ^ 2) := by ring
            _ = ((2 : ℤ) ^ (b + 3)) ^ 2 * ((2 : ℤ) ^ (2 * (b - 2)) + 1) := by rw [hstZ]
            _ = ((2 : ℤ) ^ (b + 3)) ^ 2 * (2 : ℤ) ^ (2 * (b - 2)) +
                  ((2 : ℤ) ^ (b + 3)) ^ 2 := by ring
            _ = (ρ : ℤ) ^ 2 + 32 * (ρ : ℤ) := by rw [hpow2, hpow1]
        linarith
      · -- `b - 1` is odd and `≥ 3`, so it has an odd prime factor
        set p := (b - 1).minFac
        have hp_prime : p.Prime := Nat.minFac_prime (by omega)
        have hp_dvd_bm1 : p ∣ b - 1 := Nat.minFac_dvd (b - 1)
        have hp_odd : Odd p := hodd_bm1.of_dvd_nat hp_dvd_bm1
        obtain ⟨s, t, hst, hs_ne, ht_ne⟩ :=
          exists_sq_add_sq_two_pow_even_add_one_avoid (k := b - 1) (by omega)
            ⟨p, hp_prime, hp_odd, dvd_mul_of_dvd_right hp_dvd_bm1 2⟩
        have hx_ne : x ≠ ρ := fun heq ↦ Nat.not_odd_iff_even.mpr hρ_even (heq ▸ hx_odd)
        have hρ_split : ρ = 2 ^ (b + 2) * 2 ^ (b - 1) := by
          rw [hρ_eq, ← pow_add, show (b + 2) + (b - 1) = 2 * b + 1 by omega]
        have hs_mul_ne : 2 ^ (b + 2) * s ≠ ρ := by
          rw [hρ_split]
          intro heq
          exact hs_ne (Nat.eq_of_mul_eq_mul_left (by positivity) heq)
        have ht_mul_ne : 2 ^ (b + 2) * t ≠ ρ := by
          rw [hρ_split]
          intro heq
          exact ht_ne (Nat.eq_of_mul_eq_mul_left (by positivity) heq)
        refine isSumSquaresExcept_four_iff.mpr
          ⟨x, ρ - 4, 2 ^ (b + 2) * s, 2 ^ (b + 2) * t, hx_ne, by omega, hs_mul_ne,
            ht_mul_ne, ?_⟩
        zify [show 4 ≤ ρ by omega]
        have hstZ : ((s : ℤ) ^ 2 + (t : ℤ) ^ 2) = (2 : ℤ) ^ (2 * (b - 1)) + 1 := by
          exact_mod_cast hst
        have hnxZ : (x : ℤ) ^ 2 + 2 * (ρ : ℤ) ^ 2 + 16 = (n : ℤ) := by
          exact_mod_cast hnx
        have hpow1 : ((2 : ℤ) ^ (b + 2)) ^ 2 = 8 * (ρ : ℤ) := by
          rw [hρ_eq]; push_cast
          calc ((2 : ℤ) ^ (b + 2)) ^ 2 = (2 : ℤ) ^ (2 * b + 4) := by rw [← pow_mul]; ring_nf
            _ = (2 : ℤ) ^ 3 * (2 : ℤ) ^ (2 * b + 1) := by rw [← pow_add]; ring_nf
            _ = 8 * (2 : ℤ) ^ (2 * b + 1) := by norm_num
        have hpow2 : ((2 : ℤ) ^ (b + 2)) ^ 2 * (2 : ℤ) ^ (2 * (b - 1)) = (ρ : ℤ) ^ 2 := by
          rw [hρ_eq]; push_cast
          rw [← pow_mul, ← pow_mul, ← pow_add,
            show (b + 2) * 2 + 2 * (b - 1) = (2 * b + 1) * 2 by omega]
        have hcalc :
            ((2 : ℤ) ^ (b + 2) * (s : ℤ)) ^ 2 + ((2 : ℤ) ^ (b + 2) * (t : ℤ)) ^ 2 =
              (ρ : ℤ) ^ 2 + 8 * (ρ : ℤ) := by
          calc ((2 : ℤ) ^ (b + 2) * (s : ℤ)) ^ 2 + ((2 : ℤ) ^ (b + 2) * (t : ℤ)) ^ 2
              = ((2 : ℤ) ^ (b + 2)) ^ 2 * ((s : ℤ) ^ 2 + (t : ℤ) ^ 2) := by ring
            _ = ((2 : ℤ) ^ (b + 2)) ^ 2 * ((2 : ℤ) ^ (2 * (b - 1)) + 1) := by rw [hstZ]
            _ = ((2 : ℤ) ^ (b + 2)) ^ 2 * (2 : ℤ) ^ (2 * (b - 1)) +
                  ((2 : ℤ) ^ (b + 2)) ^ 2 := by ring
            _ = (ρ : ℤ) ^ 2 + 8 * (ρ : ℤ) := by rw [hpow2, hpow1]
        linarith
    · -- Subcase `Odd a`: write `a = 2 * c + 1` with `c ≥ 3`; shift by `d = 2`
      have hρ_eq : ρ = 2 ^ (2 * c + 2) := by
        change 2 ^ (a + 1) = 2 ^ (2 * c + 2); rw [hc]
      have hrep : (ρ - 2) ^ 2 + (2 ^ (c + 2)) ^ 2 = ρ ^ 2 + 2 ^ 2 := by
        refine sub_sq_add_sq_eq (by omega) ?_
        rw [hρ_eq, ← pow_mul, show (c + 2) * 2 = 2 + (2 * c + 2) by omega, pow_add]
        norm_num
      have ht_ne : 2 ^ (c + 2) ≠ ρ := by
        rw [hρ_eq]
        exact ne_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
      exact isSumSquaresExcept_four_of_mod_eight_five_shift (n := n) (d := 2) (t := 2 ^ (c + 2))
        h4ρ (by omega) (by decide) (by omega) (by omega) (by omega) ht_ne hrep
  · -- Case `n % 8 = 2`
    exact isSumSquaresExcept_two_pow_of_mod_four_eq_two ha hge (by omega)
  · -- Case `n % 8 = 3`
    exact isSumSquaresExcept_four_of_mod_eight_eq_three_of_even (by positivity) hρ_even hmod3
  · -- Case `n % 8 = 5`
    rcases Nat.even_or_odd a with ⟨b, hb⟩ | ⟨c, hc⟩
    · -- Subcase `Even a`: shift by `d = 4`
      have hρ_eq : ρ = 2 ^ (2 * b + 1) := by
        change 2 ^ (a + 1) = 2 ^ (2 * b + 1); rw [show a = 2 * b by omega]
      have hrep : (ρ - 4) ^ 2 + (2 ^ (b + 2)) ^ 2 = ρ ^ 2 + 4 ^ 2 := by
        refine sub_sq_add_sq_eq (by omega) ?_
        rw [hρ_eq, ← pow_mul, show (b + 2) * 2 = 3 + (2 * b + 1) by omega, pow_add]
        norm_num
      have ht_ne : 2 ^ (b + 2) ≠ ρ := by
        rw [hρ_eq]
        exact ne_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
      exact isSumSquaresExcept_four_of_mod_eight_five_shift (n := n) (d := 4) (t := 2 ^ (b + 2))
        h4ρ (by omega) (by decide) (by omega) (by omega) (by omega) ht_ne hrep
    · -- Subcase `Odd a`: shift by `d = 8`
      have hρ_eq : ρ = 2 ^ (2 * c + 2) := by
        change 2 ^ (a + 1) = 2 ^ (2 * c + 2); rw [hc]
      have hrep : (ρ - 8) ^ 2 + (2 ^ (c + 3)) ^ 2 = ρ ^ 2 + 8 ^ 2 := by
        refine sub_sq_add_sq_eq (by omega) ?_
        rw [hρ_eq, ← pow_mul, show (c + 3) * 2 = 4 + (2 * c + 2) by omega, pow_add]
        norm_num
      have ht_ne : 2 ^ (c + 3) ≠ ρ := by
        rw [hρ_eq]
        exact ne_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
      exact isSumSquaresExcept_four_of_mod_eight_five_shift (n := n) (d := 8) (t := 2 ^ (c + 3))
        h4ρ (by omega) (by decide) (by omega) (by omega) (by omega) ht_ne hrep
  · -- Case `n % 8 = 6`
    exact isSumSquaresExcept_two_pow_of_mod_four_eq_two ha hge (by omega)
  · -- Case `n % 8 = 7`
    exact isSumSquaresExcept_four_of_mod_eight_eq_seven_of_even (by omega) hρ_even hmod7

/-! ### Base Range $1 \le a \le 6$ for $\neg (4 \mid n)$ -/

/-- Helper applying `isSumSquaresExcept_four_of_shift` uniformly to a concrete even `ρ ≥ 4`
whenever `¬ 4 ∣ n`. -/
private theorem isSumSquaresExcept_four_of_not_four_dvd_of_even_shift {ρ n d : ℕ}
    (hρ : 4 ≤ ρ) (heven : Even ρ) (h4 : ¬ 4 ∣ n)
    (hd_ne : d ≠ ρ) (hd_le : d ^ 2 ≤ ρ ^ 2) (hd_even : Even d)
    (hr2 : IsSumSquaresExcept ρ (ρ ^ 2 + d ^ 2) 2)
    (hr3 : IsSumSquaresExcept ρ (2 * ρ ^ 2 + d ^ 2) 3)
    (hr4 : IsSumSquaresExcept ρ (3 * ρ ^ 2 + d ^ 2) 4) :
    IsSumSquaresExcept ρ n 4 := by
  by_cases hlt : n < ρ ^ 2
  · exact isSumSquaresExcept_four_of_lt_sq hlt
  · by_cases hmod3 : n % 8 = 3
    · exact isSumSquaresExcept_four_of_mod_eight_eq_three_of_even (by omega) heven hmod3
    · by_cases hmod7 : n % 8 = 7
      · exact isSumSquaresExcept_four_of_mod_eight_eq_seven_of_even hρ heven hmod7
      · refine isSumSquaresExcept_four_of_shift hd_ne (by omega) ?_ hr2 hr3 hr4
        have hd_sq_mod : d ^ 2 % 8 = 0 ∨ d ^ 2 % 8 = 4 := by
          rcases hd_even with ⟨r, rfl⟩
          have : (r + r) ^ 2 = 4 * r ^ 2 := by ring
          rw [this]
          rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · left; ring_nf; omega
          · right; ring_nf; omega
        have hn4 : n % 4 ≠ 0 := fun h ↦ h4 (Nat.dvd_of_mod_eq_zero h)
        exact isSumThreeSquares_of_mod_eight_good (by omega)

/-- For every `a ≥ 1` and positive integer `n` with `¬ 4 ∣ n`, `n` is a sum of four squares in
`S_{2 ^ (a + 1)}`. -/
theorem isSumSquaresExcept_two_pow_of_not_four_dvd {a n : ℕ}
    (ha : 1 ≤ a) (hn : 0 < n) (h4 : ¬ 4 ∣ n) :
    IsSumSquaresExcept (2 ^ (a + 1)) n 4 := by
  by_cases h7 : 7 ≤ a
  · exact isSumSquaresExcept_two_pow_of_not_four_dvd_of_seven_le h7 h4
  · interval_cases a
    · -- `a = 1`, `ρ = 4`
      have hnot : n ∉ N 4 := by
        rw [N_four_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have : n % 4 ≠ 0 := fun h ↦ h4 (Nat.dvd_of_mod_eq_zero h)
        omega
      exact (isSumSquaresExcept_four_four_iff hn).mpr hnot
    · -- `a = 2`, `ρ = 8`, `d = 6`
      exact isSumSquaresExcept_four_of_not_four_dvd_of_even_shift (ρ := 8) (d := 6)
        (by decide) (by decide) h4 (by decide) (by decide) (by decide)
        (isSumSquaresExcept_two_iff.mpr ⟨0, 10, by decide, by decide, by decide⟩)
        (isSumSquaresExcept_three_iff.mpr
          ⟨2, 4, 12, by decide, by decide, by decide, by decide⟩)
        (isSumSquaresExcept_four_iff.mpr
          ⟨0, 4, 4, 14, by decide, by decide, by decide, by decide, by decide⟩)
    · -- `a = 3`, `ρ = 16`, `d = 12`
      exact isSumSquaresExcept_four_of_not_four_dvd_of_even_shift (ρ := 16) (d := 12)
        (by decide) (by decide) h4 (by decide) (by decide) (by decide)
        (isSumSquaresExcept_two_iff.mpr ⟨0, 20, by decide, by decide, by decide⟩)
        (isSumSquaresExcept_three_iff.mpr
          ⟨4, 8, 24, by decide, by decide, by decide, by decide⟩)
        (isSumSquaresExcept_four_iff.mpr
          ⟨0, 8, 8, 28, by decide, by decide, by decide, by decide, by decide⟩)
    · -- `a = 4`, `ρ = 32`, `d = 6`
      exact isSumSquaresExcept_four_of_not_four_dvd_of_even_shift (ρ := 32) (d := 6)
        (by decide) (by decide) h4 (by decide) (by decide) (by decide)
        (isSumSquaresExcept_two_iff.mpr ⟨22, 24, by decide, by decide, by decide⟩)
        (isSumSquaresExcept_three_iff.mpr
          ⟨2, 28, 36, by decide, by decide, by decide, by decide⟩)
        (isSumSquaresExcept_four_iff.mpr
          ⟨13, 13, 13, 51, by decide, by decide, by decide, by decide, by decide⟩)
    · -- `a = 5`, `ρ = 64`, `d = 12`
      exact isSumSquaresExcept_four_of_not_four_dvd_of_even_shift (ρ := 64) (d := 12)
        (by decide) (by decide) h4 (by decide) (by decide) (by decide)
        (isSumSquaresExcept_two_iff.mpr ⟨44, 48, by decide, by decide, by decide⟩)
        (isSumSquaresExcept_three_iff.mpr
          ⟨4, 56, 72, by decide, by decide, by decide, by decide⟩)
        (isSumSquaresExcept_four_iff.mpr
          ⟨26, 26, 26, 102, by decide, by decide, by decide, by decide, by decide⟩)
    · -- `a = 6`, `ρ = 128`, `d = 24`
      exact isSumSquaresExcept_four_of_not_four_dvd_of_even_shift (ρ := 128) (d := 24)
        (by decide) (by decide) h4 (by decide) (by decide) (by decide)
        (isSumSquaresExcept_two_iff.mpr ⟨88, 96, by decide, by decide, by decide⟩)
        (isSumSquaresExcept_three_iff.mpr
          ⟨8, 112, 144, by decide, by decide, by decide, by decide⟩)
        (isSumSquaresExcept_four_iff.mpr
          ⟨52, 52, 52, 204, by decide, by decide, by decide, by decide, by decide⟩)

/-! ### Full Classification for $\rho = 2^{a+1}$ ($a \ge 1$) and Theorem 3.2 -/

/-- For every `a ≥ 1`, `N (2 ^ (a + 1))` is the `4 ^ (a - 1)`-scaled image of `N 4`. -/
theorem mem_N_two_pow_iff {a n : ℕ} (ha : 1 ≤ a) :
    n ∈ N (2 ^ (a + 1)) ↔ ∃ m ∈ N 4, n = 4 ^ (a - 1) * m := by
  have hhalf : 2 ^ (a + 1) / 2 = 2 ^ a := by
    rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
  have hsq1 : (2 ^ (a + 1)) ^ 2 = 4 ^ (a - 1) * 16 := by
    calc (2 ^ (a + 1)) ^ 2 = (2 ^ 2) ^ (a + 1) := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 4 ^ (a + 1) := by norm_num
      _ = 4 ^ ((a - 1) + 2) := by rw [show a + 1 = (a - 1) + 2 by omega]
      _ = 4 ^ (a - 1) * 16 := by rw [pow_add]; norm_num
  have hsq2 : (2 ^ a) ^ 2 = 4 ^ (a - 1) * 4 := by
    calc (2 ^ a) ^ 2 = (2 ^ 2) ^ a := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 4 ^ a := by norm_num
      _ = 4 ^ ((a - 1) + 1) := by congr 1; omega
      _ = 4 ^ (a - 1) * 4 := by rw [pow_add, pow_one]
  rw [mem_N_iff, hhalf, hsq1, hsq2]
  constructor
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨32, by rw [N_four_eq]; decide, by ring⟩
    · exact ⟨96, by rw [N_four_eq]; decide, by ring⟩
    · exact ⟨160, by rw [N_four_eq]; decide, by ring⟩
    · exact ⟨224, by rw [N_four_eq]; decide, by ring⟩
    · exact ⟨480, by rw [N_four_eq]; decide, by ring⟩
    · exact ⟨736, by rw [N_four_eq]; decide, by ring⟩
    · exact ⟨24, by rw [N_four_eq]; decide, by ring⟩
    · exact ⟨56, by rw [N_four_eq]; decide, by ring⟩
    · exact ⟨88, by rw [N_four_eq]; decide, by ring⟩
    · exact ⟨120, by rw [N_four_eq]; decide, by ring⟩
  · rintro ⟨m, hm, rfl⟩
    rw [N_four_eq] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · right; right; right; right; right; right; left; ring
    · left; ring
    · right; right; right; right; right; right; right; left; ring
    · right; right; right; right; right; right; right; right; left; ring
    · right; left; ring
    · right; right; right; right; right; right; right; right; right; ring
    · right; right; left; ring
    · right; right; right; left; ring
    · right; right; right; right; left; ring
    · right; right; right; right; right; left; ring

/-- Exact characterization of four-square representability in $S_{2^{a+1}}$ for all `a ≥ 1`:
a positive integer `n` is a sum of four squares in $S_{2^{a+1}}$ iff `n ∉ N (2 ^ (a + 1))`. -/
theorem isSumSquaresExcept_two_pow_four_iff {a n : ℕ} (ha : 1 ≤ a) (hn : 0 < n) :
    IsSumSquaresExcept (2 ^ (a + 1)) n 4 ↔ n ∉ N (2 ^ (a + 1)) := by
  constructor
  · intro hrep hmem
    obtain ⟨m, hm, rfl⟩ := (mem_N_two_pow_iff ha).mp hmem
    have hm_pos : 0 < m := by
      rw [N_four_eq] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    have hm2 : 2 ∣ m := by
      rw [N_four_eq] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hρ_eq : 2 ^ (a + 1) = 2 ^ (a - 1) * 4 := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show (a - 1) + 2 = a + 1 by omega]
    rw [hρ_eq, isSumSquaresExcept_four_four_pow_mul_iff hm2 (a - 1)] at hrep
    exact (isSumSquaresExcept_four_four_iff hm_pos).mp hrep hm
  · intro hnot
    obtain ⟨s, t, ht_pos, ht4, rfl⟩ := exists_four_pow_mul_not_four_dvd hn
    by_cases hs0 : s = 0
    · subst hs0
      simpa only [pow_zero, one_mul] using
        isSumSquaresExcept_two_pow_of_not_four_dvd ha ht_pos ht4
    · by_cases hs_big : a + 2 ≤ s
      · obtain ⟨x, y, z, w, hsum⟩ := Nat.sum_four_squares t
        have hne : ∀ u : ℕ, 2 ^ s * u ≠ 2 ^ (a + 1) := fun u heq ↦ by
          by_cases hu0 : u = 0
          · subst hu0
            simp only [mul_zero] at heq
            exact (by positivity : 0 < 2 ^ (a + 1)).ne heq
          · have hlt : 2 ^ (a + 1) < 2 ^ s :=
              Nat.pow_lt_pow_right (by decide) (by omega)
            have hle : 2 ^ s ≤ 2 ^ s * u := Nat.le_mul_of_pos_right _ (by omega)
            omega
        refine isSumSquaresExcept_four_iff.mpr
          ⟨2 ^ s * x, 2 ^ s * y, 2 ^ s * z, 2 ^ s * w,
            hne x, hne y, hne z, hne w, ?_⟩
        have h4s : (2 ^ s) ^ 2 = 4 ^ s := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        calc (2 ^ s * x) ^ 2 + (2 ^ s * y) ^ 2 + (2 ^ s * z) ^ 2 + (2 ^ s * w) ^ 2
            = (2 ^ s) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by ring
          _ = 4 ^ s * t := by rw [h4s, hsum]
      · rcases Nat.even_or_odd t with ht_even | ht_odd
        · -- `1 ≤ s ≤ a + 1` and `t % 4 = 2`
          have ht_mod4 : t % 4 = 2 := by
            have h2 : t % 2 = 0 := Nat.even_iff.mp ht_even
            have h4' : t % 4 ≠ 0 := fun h ↦ ht4 (Nat.dvd_of_mod_eq_zero h)
            omega
          by_cases hs_le : s ≤ a - 1
          · have hbase := isSumSquaresExcept_two_pow_of_not_four_dvd (a := a - s)
              (by omega) ht_pos ht4
            have hscaled := hbase.mul_sq (s := 2 ^ s) (by positivity)
            have hρ_eq : 2 ^ s * 2 ^ (a - s + 1) = 2 ^ (a + 1) := by
              rw [← pow_add, show s + (a - s + 1) = a + 1 by omega]
            have h4s : (2 ^ s) ^ 2 = 4 ^ s := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rwa [hρ_eq, h4s] at hscaled
          · by_cases hs_a : s = a
            · rw [hs_a] at hnot ⊢
              have ht_not : t ∉ ({5, 6, 7, 8, 13, 14, 15, 21, 22, 23, 24,
                  29, 30, 31, 40, 56, 120, 184} : Finset ℕ) := by
                intro hmem
                apply hnot
                have hhalf : 2 ^ (a + 1) / 2 = 2 ^ a := by
                  rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
                have h4a : 4 ^ a = (2 ^ a) ^ 2 := by
                  rw [← pow_mul, mul_comm, pow_mul]; norm_num
                rw [mem_N_iff, hhalf, ← h4a]
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                have ht_sub : t = 6 ∨ t = 14 ∨ t = 22 ∨ t = 30 := by omega
                rcases ht_sub with rfl | rfl | rfl | rfl
                · right; right; right; right; right; right; left; ring
                · right; right; right; right; right; right; right; left; ring
                · right; right; right; right; right; right; right; right; left; ring
                · right; right; right; right; right; right; right; right; right; ring
              have hbase := (isSumSquaresExcept_two_four_iff ht_pos).mpr ht_not
              have hscaled := hbase.mul_sq (s := 2 ^ a) (by positivity)
              have hρ_eq : 2 ^ a * 2 = 2 ^ (a + 1) := by rw [pow_succ]
              have h4a : (2 ^ a) ^ 2 = 4 ^ a := by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num
              rwa [hρ_eq, h4a] at hscaled
            · have hs_eq : s = a + 1 := by omega
              rw [hs_eq] at hnot ⊢
              have ht_not : t ∉ ({1, 2, 3, 5, 6, 7, 10, 11, 14, 15,
                  19, 23, 30, 35, 39, 46, 51, 55} : Finset ℕ) := by
                intro hmem
                apply hnot
                have h4a1 : 4 ^ (a + 1) = (2 ^ (a + 1)) ^ 2 := by
                  rw [← pow_mul, mul_comm, pow_mul]; norm_num
                rw [mem_N_iff, ← h4a1]
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                have ht_sub : t = 2 ∨ t = 6 ∨ t = 10 ∨ t = 14 ∨ t = 30 ∨ t = 46 := by omega
                rcases ht_sub with rfl | rfl | rfl | rfl | rfl | rfl
                · left; ring
                · right; left; ring
                · right; right; left; ring
                · right; right; right; left; ring
                · right; right; right; right; left; ring
                · right; right; right; right; right; left; ring
              have hbase := (isSumSquaresExcept_one_four_iff ht_pos).mpr ht_not
              have hscaled := hbase.mul_sq (s := 2 ^ (a + 1)) (by positivity)
              have h4a1 : (2 ^ (a + 1)) ^ 2 = 4 ^ (a + 1) := by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num
              rwa [mul_one, h4a1] at hscaled
        · -- `1 ≤ s ≤ a + 1` and `Odd t`
          have hmod4 : (4 * t) % 8 = 4 := by
            have := Nat.odd_iff.mp ht_odd
            omega
          have heven_pow : Even (2 ^ (a + 2 - s)) :=
            ⟨2 ^ (a + 1 - s), by
              rw [show a + 2 - s = (a + 1 - s) + 1 by omega, pow_succ]; ring⟩
          have hbase := isSumSquaresExcept_four_of_mod_eight_eq_four_of_even heven_pow hmod4
          have hscaled := hbase.mul_sq (s := 2 ^ (s - 1)) (by positivity)
          have hρ_eq : 2 ^ (s - 1) * 2 ^ (a + 2 - s) = 2 ^ (a + 1) := by
            rw [← pow_add, show (s - 1) + (a + 2 - s) = a + 1 by omega]
          have h4_eq : (2 ^ (s - 1)) ^ 2 * (4 * t) = 4 ^ s * t := by
            have hpow : (2 ^ (s - 1)) ^ 2 = 4 ^ (s - 1) := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [hpow, ← mul_assoc, ← pow_succ, show s - 1 + 1 = s by omega]
          rwa [hρ_eq, h4_eq] at hscaled

/-- Complete classification of $k_{2^{a+1}}(n)$ for all `a ≥ 1` and positive integers `n`. -/
theorem k_two_pow_classification {a n : ℕ} (ha : 1 ≤ a) (hn : 0 < n) :
    (n ∈ N (2 ^ (a + 1)) → k (2 ^ (a + 1)) n = 5) ∧
    (n ∉ N (2 ^ (a + 1)) → k (2 ^ (a + 1)) n ≤ 4) := by
  refine ⟨?_, ?_⟩
  · intro hmem
    refine (k_eq_succ_iff (m := 4) (by positivity : 0 < 2 ^ (a + 1))).mpr
      ⟨?_, fun h4 ↦ ((isSumSquaresExcept_two_pow_four_iff ha hn).mp h4) hmem⟩
    obtain ⟨m, hm, rfl⟩ := (mem_N_two_pow_iff ha).mp hmem
    have hm_pos : 0 < m := by
      rw [N_four_eq] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    have hm5 : IsSumSquaresExcept 4 m 5 := by
      have hk := (k_four_classification hm_pos).1 hm
      exact (k_le_iff (by decide)).mp (le_of_eq hk)
    have hscaled := hm5.mul_sq (s := 2 ^ (a - 1)) (by positivity)
    have hρ_eq : 2 ^ (a - 1) * 4 = 2 ^ (a + 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show (a - 1) + 2 = a + 1 by omega]
    have h4_eq : (2 ^ (a - 1)) ^ 2 = 4 ^ (a - 1) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rwa [hρ_eq, h4_eq] at hscaled
  · intro hnot
    exact k_le_of_isSumSquaresExcept ((isSumSquaresExcept_two_pow_four_iff ha hn).mpr hnot)

/-- Value of the invariant $M(2^{a+1}) = 5$ for every `a ≥ 1`. -/
theorem M_two_pow {a : ℕ} (ha : 1 ≤ a) : M (2 ^ (a + 1)) = 5 := by
  set ρ := 2 ^ (a + 1)
  have hle : ∀ n : ℕ, 0 < n → n ∉ I ρ → k ρ n ≤ 5 := by
    intro n hn _
    obtain ⟨h5, h4⟩ := k_two_pow_classification ha hn
    by_cases hmem : n ∈ N ρ
    · rw [h5 hmem]
    · exact (h4 hmem).trans (by decide)
  have h2ρ : 2 ≤ ρ := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine M_eq_of_bounds hle ⟨2 * ρ ^ 2, by positivity, ?_, ?_⟩
  · rw [I_eq_empty_of_two_le h2ρ]
    exact Set.notMem_empty _
  · have hmem : 2 * ρ ^ 2 ∈ N ρ := by
      rw [mem_N_iff]
      exact Or.inl rfl
    have hk := (k_two_pow_classification ha (by positivity : 0 < 2 * ρ ^ 2)).1 hmem
    rw [hk]

/-- Full statement of the power-of-two classification for $\rho = 2^{a+1}$ ($a \ge 2$):
every positive integer outside $N(\rho)$ is a sum of $4$ squares in $S_\rho$, every integer in
$N(\rho)$ is a sum of $5$ squares in $S_\rho$ with $k_\rho(n) = 5$, and $M(\rho) = 5$. -/
theorem theorem_3_2 {a : ℕ} (ha : 2 ≤ a) :
    let ρ := 2 ^ (a + 1)
    (∀ n : ℕ, 0 < n → n ∉ N ρ → IsSumSquaresExcept ρ n 4) ∧
    (∀ n ∈ N ρ, IsSumSquaresExcept ρ n 5) ∧
    (∀ n ∈ N ρ, k ρ n = 5) ∧
    M ρ = 5 := by
  have ha1 : 1 ≤ a := by omega
  refine ⟨fun n hn hnot ↦ (isSumSquaresExcept_two_pow_four_iff ha1 hn).mpr hnot,
    fun n hmem ↦ ?_, fun n hmem ↦ ?_, M_two_pow ha1⟩
  · have hn_pos : 0 < n := by
      obtain ⟨m, hm, rfl⟩ := (mem_N_two_pow_iff ha1).mp hmem
      rw [N_four_eq] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hm_pos : 0 < m := by omega
      positivity
    exact (k_le_iff (by positivity)).mp (le_of_eq ((k_two_pow_classification ha1 hn_pos).1 hmem))
  · have hn_pos : 0 < n := by
      obtain ⟨m, hm, rfl⟩ := (mem_N_two_pow_iff ha1).mp hmem
      rw [N_four_eq] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hm_pos : 0 < m := by omega
      positivity
    exact (k_two_pow_classification ha1 hn_pos).1 hmem

end Papers.arxiv_2504_03467

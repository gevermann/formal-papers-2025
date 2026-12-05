module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Aguilera, "On the Modern
   Structure of the Gauss-Landau Theorem", arXiv:2506.15101, https://arxiv.org/abs/2506.15101.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ancient Background and Gauss's Proof of the Fundamental Theorem of Arithmetic

This module formalizes the historical foundations of divisibility and unique prime factorization
leading up to the Gauss–Landau theorem:

* Euclid's Elements VII.1 (`euclid_VII_1`), VII.2 (`euclid_VII_2`), VII.3 (`euclid_VII_3_nat`,
  `euclid_VII_3_int`), the Euclidean algorithm reduction step (`euclidean_algorithm_step`), and
  Elements VII.34 (`IsLeastRatioPair`, `euclid_VII_34`, `isLeastRatioPair_unique`) together with
  the worked ratio problem for `8` and `12` (`ratio_problem_8_12`).
* Gauss's first proof of the Fundamental Theorem of Arithmetic (`fta_existence`, `fta_uniqueness`,
  `fundamental_theorem_of_arithmetic`) by strong induction.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2506_15101

public section

/-- Every natural number is a multitude composed of units: the sum of `n` copies of `1` equals
`n`. -/
theorem euclid_VII_1 (n : ℕ) : (∑ _ ∈ Finset.range n, (1 : ℕ)) = n := by
  simp

/-- A natural number is prime if and only if it is greater than `1` and its only proper divisor
is `1`. -/
theorem euclid_VII_2 (p : ℕ) :
    p.Prime ↔ 1 < p ∧ ∀ d : ℕ, d ∣ p → d < p → d = 1 := by
  constructor
  · intro hp
    refine ⟨hp.one_lt, fun d hd hlt ↦ ?_⟩
    rcases hp.eq_one_or_self_of_dvd d hd with rfl | rfl
    · rfl
    · exact (lt_irrefl _ hlt).elim
  · rintro ⟨hp1, hdiv⟩
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun d hlt hd ↦ ?_⟩
    exact hdiv d hd hlt

/-- If a natural number divides two natural numbers `a` and `b` with `b ≤ a`, then it divides
their difference `a - b`. -/
theorem euclid_VII_3_nat {d a b : ℕ} (hda : d ∣ a) (hdb : d ∣ b) (hba : b ≤ a) :
    d ∣ (a - b) := by
  rw [← Nat.add_sub_of_le hba] at hda
  exact (Nat.dvd_add_right hdb).mp hda

/-- If an integer divides two integers `a` and `b`, then it divides their difference `a - b`. -/
theorem euclid_VII_3_int {d a b : ℤ} (hda : d ∣ a) (hdb : d ∣ b) : d ∣ (a - b) := by
  rcases hda with ⟨k, rfl⟩
  rcases hdb with ⟨m, rfl⟩
  exact ⟨k - m, by ring⟩

/-- One recursive reduction step of the Euclidean algorithm: `gcd a b = gcd b (a % b)`. -/
theorem euclidean_algorithm_step (a b : ℕ) : Nat.gcd a b = Nat.gcd b (a % b) := by
  rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]

/-- `(a', b')` is a least positive integer pair having the same ratio as `(a, b)`: both entries
are positive, `a' * b = b' * a`, and every positive integer pair `(c, d)` in the same ratio
satisfies `a' ≤ c` and `b' ≤ d`. -/
def IsLeastRatioPair (a b a' b' : ℕ) : Prop :=
  0 < a' ∧ 0 < b' ∧ a' * b = b' * a ∧
    ∀ c d : ℕ, 0 < c → 0 < d → c * b = d * a → a' ≤ c ∧ b' ≤ d

/-- Definitional unfolding lemma for `IsLeastRatioPair`. -/
theorem isLeastRatioPair_def (a b a' b' : ℕ) :
    IsLeastRatioPair a b a' b' ↔
      0 < a' ∧ 0 < b' ∧ a' * b = b' * a ∧
        ∀ c d : ℕ, 0 < c → 0 < d → c * b = d * a → a' ≤ c ∧ b' ≤ d :=
  Iff.rfl

/-- Characterization of `IsLeastRatioPair` for `simp`. -/
@[simp]
theorem isLeastRatioPair_iff (a b a' b' : ℕ) :
    IsLeastRatioPair a b a' b' ↔
      0 < a' ∧ 0 < b' ∧ a' * b = b' * a ∧
        ∀ c d : ℕ, 0 < c → 0 < d → c * b = d * a → a' ≤ c ∧ b' ≤ d :=
  Iff.rfl

/-- A least ratio pair for `(a, b)` is unique. -/
theorem isLeastRatioPair_unique {a b a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : IsLeastRatioPair a b a₁ b₁) (h₂ : IsLeastRatioPair a b a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  rw [isLeastRatioPair_iff] at h₁ h₂
  obtain ⟨ha₁, hb₁, heq₁, hmin₁⟩ := h₁
  obtain ⟨ha₂, hb₂, heq₂, hmin₂⟩ := h₂
  obtain ⟨ha12, hb12⟩ := hmin₁ a₂ b₂ ha₂ hb₂ heq₂
  obtain ⟨ha21, hb21⟩ := hmin₂ a₁ b₁ ha₁ hb₁ heq₁
  exact ⟨le_antisymm ha12 ha21, le_antisymm hb12 hb21⟩

/-- Reducing a ratio `(a, b)` of positive natural numbers by `g = gcd a b` yields the least
coprime positive pair `(a / g, b / g)` in the same ratio, and every other positive pair in the
same ratio is a positive integer multiple of `(a / g, b / g)`. -/
theorem euclid_VII_34 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsLeastRatioPair a b (a / Nat.gcd a b) (b / Nat.gcd a b) ∧
      Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) ∧
      ∀ c d : ℕ, 0 < c → 0 < d → c * b = d * a →
        ∃ k : ℕ, 0 < k ∧ c = k * (a / Nat.gcd a b) ∧ d = k * (b / Nat.gcd a b) := by
  set g := Nat.gcd a b with hg_def
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have ha_eq : g * (a / g) = a := Nat.mul_div_cancel' hga
  have hb_eq : g * (b / g) = b := Nat.mul_div_cancel' hgb
  have ha'_pos : 0 < a / g :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ha_eq; omega
  have hb'_pos : 0 < b / g :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hb_eq; omega
  have hcop : Nat.Coprime (a / g) (b / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hratio : (a / g) * b = (b / g) * a := by
    have h1 : g * ((a / g) * b) = g * ((b / g) * a) := by
      calc g * ((a / g) * b)
          = (g * (a / g)) * b := by ring
        _ = a * b := by rw [ha_eq]
        _ = (g * (b / g)) * a := by rw [hb_eq, mul_comm]
        _ = g * ((b / g) * a) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1
  have hmult : ∀ c d : ℕ, 0 < c → 0 < d → c * b = d * a →
      ∃ k : ℕ, 0 < k ∧ c = k * (a / g) ∧ d = k * (b / g) := by
    intro c d hc _hd hcd
    have hcd' : c * (b / g) = d * (a / g) := by
      have h1 : g * (c * (b / g)) = g * (d * (a / g)) := by
        calc g * (c * (b / g))
            = c * (g * (b / g)) := by ring
          _ = c * b := by rw [hb_eq]
          _ = d * a := hcd
          _ = d * (g * (a / g)) := by rw [ha_eq]
          _ = g * (d * (a / g)) := by ring
      exact Nat.eq_of_mul_eq_mul_left hg_pos h1
    have hdvd : (a / g) ∣ c := by
      have h1 : (a / g) ∣ c * (b / g) := ⟨d, by linarith⟩
      exact hcop.dvd_of_dvd_mul_right h1
    obtain ⟨k, hk⟩ := hdvd
    have hk_pos : 0 < k :=
      Nat.pos_of_ne_zero fun hk0 ↦ by rw [hk0, mul_zero] at hk; omega
    have hd_eq : d = k * (b / g) := by
      have h1 : (a / g) * d = (a / g) * (k * (b / g)) := by
        calc (a / g) * d
            = d * (a / g) := mul_comm _ _
          _ = c * (b / g) := hcd'.symm
          _ = (a / g) * k * (b / g) := by rw [hk]
          _ = (a / g) * (k * (b / g)) := by ring
      exact Nat.eq_of_mul_eq_mul_left ha'_pos h1
    exact ⟨k, hk_pos, by rw [hk, mul_comm], hd_eq⟩
  refine ⟨?_, hcop, hmult⟩
  rw [isLeastRatioPair_iff]
  refine ⟨ha'_pos, hb'_pos, hratio, fun c d hc hd hcd ↦ ?_⟩
  obtain ⟨k, hk_pos, rfl, rfl⟩ := hmult c d hc hd hcd
  exact ⟨Nat.le_mul_of_pos_left _ hk_pos, Nat.le_mul_of_pos_left _ hk_pos⟩

/-- The least positive pair in the same ratio as `(8, 12)` is `(2, 3)`, and every positive pair
with that ratio is a positive multiple of `(2, 3)`. -/
theorem ratio_problem_8_12 :
    IsLeastRatioPair 8 12 2 3 ∧
      ∀ c d : ℕ, 0 < c → 0 < d → c * 12 = d * 8 →
        ∃ k : ℕ, 0 < k ∧ c = k * 2 ∧ d = k * 3 := by
  have h := euclid_VII_34 (a := 8) (b := 12) (by decide) (by decide)
  have h8 : 8 / Nat.gcd 8 12 = 2 := by decide
  have h12 : 12 / Nat.gcd 8 12 = 3 := by decide
  rw [h8, h12] at h
  exact ⟨h.1, h.2.2⟩

/-- Existence of a prime factorization for every integer `n > 1`, following Gauss's strong
induction proof. -/
theorem fta_existence {n : ℕ} (hn : 1 < n) :
    ∃ s : Multiset ℕ, (∀ p ∈ s, p.Prime) ∧ s.prod = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hp : n.Prime
    · exact ⟨{n}, fun p hmem ↦ by rw [Multiset.mem_singleton.mp hmem]; exact hp, by simp⟩
    · obtain ⟨a, ha_dvd, ha1, han⟩ : ∃ a, a ∣ n ∧ 1 < a ∧ a < n := by
        have hnot := (euclid_VII_2 n).not.mp hp
        push Not at hnot
        obtain ⟨d, hd_dvd, hd_lt, hd_ne1⟩ := hnot hn
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
        exact ⟨d, hd_dvd, by omega, hd_lt⟩
      obtain ⟨b, rfl⟩ := ha_dvd
      have hb_pos : 0 < b :=
        Nat.pos_of_ne_zero fun hb0 ↦ by rw [hb0, mul_zero] at hn; omega
      have hb1 : 1 < b := by
        by_contra h
        have hb_eq1 : b = 1 := by omega
        rw [hb_eq1, mul_one] at han
        exact lt_irrefl _ han
      have hbn : b < a * b := lt_mul_of_one_lt_left hb_pos ha1
      obtain ⟨s₁, hs₁_prime, hs₁_prod⟩ := ih a han ha1
      obtain ⟨s₂, hs₂_prime, hs₂_prod⟩ := ih b hbn hb1
      refine ⟨s₁ + s₂, fun p hmem ↦ ?_, by rw [Multiset.prod_add, hs₁_prod, hs₂_prod]⟩
      rcases Multiset.mem_add.mp hmem with h1 | h2
      · exact hs₁_prime p h1
      · exact hs₂_prime p h2

private theorem prime_dvd_multiset_prod {p : ℕ} (hp : p.Prime) {t : Multiset ℕ}
    (hdvd : p ∣ t.prod) : ∃ q ∈ t, p ∣ q := by
  induction t using Multiset.induction_on with
  | empty =>
    simp only [Multiset.prod_zero] at hdvd
    exact (hp.not_dvd_one hdvd).elim
  | cons q t' ih =>
    rw [Multiset.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with hq | ht'
    · exact ⟨q, Multiset.mem_cons_self q t', hq⟩
    · obtain ⟨r, hr_mem, hr_dvd⟩ := ih ht'
      exact ⟨r, Multiset.mem_cons_of_mem hr_mem, hr_dvd⟩

private theorem multiset_eq_singleton_of_prod_prime {p : ℕ} (hp : p.Prime) {s : Multiset ℕ}
    (hs : ∀ q ∈ s, q.Prime) (hsp : s.prod = p) : s = {p} := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.prod_zero] at hsp
    exact (hp.ne_one hsp.symm).elim
  | cons q s' _ =>
    rw [Multiset.prod_cons] at hsp
    have hq_prime : q.Prime := hs q (Multiset.mem_cons_self q s')
    have hq_dvd : q ∣ p := ⟨s'.prod, hsp.symm⟩
    have hqp : q = p := by
      rcases hp.eq_one_or_self_of_dvd q hq_dvd with h1 | hself
      · exact (hq_prime.ne_one h1).elim
      · exact hself
    subst hqp
    have hs'_prod : s'.prod = 1 := by
      have h1 : q * s'.prod = q * 1 := by simpa using hsp
      exact Nat.eq_of_mul_eq_mul_left hq_prime.pos h1
    have hs'_empty : s' = 0 := by
      by_contra hne
      obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
      have hr_prime : r.Prime := hs r (Multiset.mem_cons_of_mem hr)
      have hr_dvd : r ∣ 1 := hs'_prod ▸ Multiset.dvd_prod hr
      exact hr_prime.not_dvd_one hr_dvd
    rw [hs'_empty]
    rfl

/-- Uniqueness of prime factorizations for every integer `n > 1`, following Gauss's strong
induction proof by extracting a prime factor and canceling it from both multisets. -/
theorem fta_uniqueness {n : ℕ} (hn : 1 < n) {s t : Multiset ℕ}
    (hs : ∀ p ∈ s, p.Prime) (ht : ∀ q ∈ t, q.Prime)
    (hsp : s.prod = n) (htp : t.prod = n) : s = t := by
  induction n using Nat.strong_induction_on generalizing s t with
  | ind n ih =>
    by_cases hnp : n.Prime
    · rw [multiset_eq_singleton_of_prod_prime hnp hs hsp,
        multiset_eq_singleton_of_prod_prime hnp ht htp]
    · have hs_ne : s ≠ 0 := by
        rintro rfl
        simp only [Multiset.prod_zero] at hsp
        omega
      obtain ⟨p, hp_mem⟩ := Multiset.exists_mem_of_ne_zero hs_ne
      obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hp_mem
      have hp_prime : p.Prime := hs p (Multiset.mem_cons_self p s')
      have hp_dvd_t : p ∣ t.prod := by
        rw [htp, ← hsp, Multiset.prod_cons]
        exact dvd_mul_right p s'.prod
      obtain ⟨q, hq_mem, hp_dvd_q⟩ := prime_dvd_multiset_prod hp_prime hp_dvd_t
      have hq_prime : q.Prime := ht q hq_mem
      have hpq : p = q := by
        rcases hq_prime.eq_one_or_self_of_dvd p hp_dvd_q with h1 | hself
        · exact (hp_prime.ne_one h1).elim
        · exact hself
      subst hpq
      obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hq_mem
      rw [Multiset.prod_cons] at hsp htp
      have hs'_prod : s'.prod = n / p := by
        rw [← hsp, Nat.mul_div_cancel_left _ hp_prime.pos]
      have ht'_prod : t'.prod = n / p := by
        rw [← htp, Nat.mul_div_cancel_left _ hp_prime.pos]
      have hdiv_lt : n / p < n := Nat.div_lt_self (by omega) hp_prime.one_lt
      have hdiv_gt1 : 1 < n / p := by
        by_contra hle
        have hpos : 0 < n / p := by
          refine Nat.pos_of_ne_zero fun h0 ↦ ?_
          rw [← hs'_prod] at h0
          rw [h0, mul_zero] at hsp
          omega
        have heq1 : n / p = 1 := by omega
        have hnp_eq : n = p := by
          calc n = p * s'.prod := hsp.symm
            _ = p * (n / p) := by rw [hs'_prod]
            _ = p := by rw [heq1, mul_one]
        exact hnp (hnp_eq ▸ hp_prime)
      have hst' : s' = t' :=
        ih (n / p) hdiv_lt hdiv_gt1
          (fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr))
          (fun r hr ↦ ht r (Multiset.mem_cons_of_mem hr))
          hs'_prod ht'_prod
      rw [hst']

/-- The Fundamental Theorem of Arithmetic: every integer `n > 1` admits a unique prime
factorization as a multiset of primes. -/
theorem fundamental_theorem_of_arithmetic {n : ℕ} (hn : 1 < n) :
    ∃! s : Multiset ℕ, (∀ p ∈ s, p.Prime) ∧ s.prod = n := by
  obtain ⟨s, hs_prime, hs_prod⟩ := fta_existence hn
  exact ⟨s, ⟨hs_prime, hs_prod⟩, fun t ⟨ht_prime, ht_prod⟩ ↦
    fta_uniqueness hn ht_prime hs_prime ht_prod hs_prod⟩

end

end Papers.arxiv_2506_15101

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Ingrid Vukusic, "Bounds for
   sets of remainders", arXiv:2508.20853 (v1), https://arxiv.org/abs/2508.20853v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2508_20853.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Sort

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity

/-!
# Transfer Relations and Double-Logarithmic Jump Bounds (`arXiv:2508.20853`)

Formalization of Lemmas 6–9, Equation (6), and Propositions 1–3 from Section 4
of Omkar Baraskar and Ingrid Vukusic, *Bounds for sets of remainders* (`arXiv:2508.20853v1`,
`main.tex`), under standard Lean axioms.

## Main declarations

- **Transfer relation and upper bound**:
  - `Papers.arxiv_2508_20853.remainderSet_succ_erase_zero_subset`
  - `Papers.arxiv_2508_20853.remainderCount_succ_le`
  - `Papers.arxiv_2508_20853.remainderCount_succ_add_card_nonTransferredSet`
  - `Papers.arxiv_2508_20853.intCast_remainderCount_succ_eq`
- **Divisor characterization and even case**:
  - `Papers.arxiv_2508_20853.mem_nonTransferredSet_iff_isGreatest_properDivisors`
  - `Papers.arxiv_2508_20853.isGreatest_properDivisors_iff`
  - `Papers.arxiv_2508_20853.nonTransferredSet_of_even`
  - `Papers.arxiv_2508_20853.remainderCount_succ_of_even`
- **Prime factorization characterization and double-logarithmic lower bound**:
  - `Papers.arxiv_2508_20853.zero_mem_nonTransferredSet_iff`
  - `Papers.arxiv_2508_20853.sub_two_div_three_mem_nonTransferredSet`
  - `Papers.arxiv_2508_20853.mem_nonTransferredSet_iff_exists_prime_prod_filter`
  - `Papers.arxiv_2508_20853.mem_nonTransferredSet_iff_primeFactorization`
  - `Papers.arxiv_2508_20853.card_nonTransferredSet_sdiff_le_logb`
  - `Papers.arxiv_2508_20853.remainderCount_sub_succ_le_logb`
  - `Papers.arxiv_2508_20853.remainderCount_sub_succ_isBigO`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.20853v1`):
- Section 4 (`\label{sec:diffs}`, lines 534–754): Lemmas 6–9, Equation (6), Propositions 1–3.
  (Proposition 4 and Theorem 2 are in `Papers.arxiv_2508_20853.ConsecutiveDiffsUnbounded`.)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_20853

/-! ### Transfer relation, upper bound, and non-transferred balance -/

/-- Every nonzero element of `remainderSet (n + 1)` equals `r + 1` for some
`r ∈ remainderSet n`. -/
theorem remainderSet_succ_erase_zero_subset {n : ℕ} (hn : 1 ≤ n) :
    (remainderSet (n + 1)).erase 0 ⊆ (remainderSet n).image (· + 1) := by
  intro r hr
  obtain ⟨hr0, hrS⟩ := Finset.mem_erase.mp hr
  have hr_lt : r < (n + 1) / 2 := lt_half_of_mem_remainderSet hrS
  obtain ⟨k, hkmem, hkr⟩ := (mem_remainderSet_iff_exists_properDivisor hr_lt).mp hrS
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hr_pred_lt : r - 1 < n / 2 := by omega
  have hsub : n - (r - 1) = n + 1 - r := by omega
  have hk_mem' : k ∈ (n - (r - 1)).properDivisors := by
    rw [hsub]
    exact hkmem
  have hr_pred_mem : r - 1 ∈ remainderSet n :=
    (mem_remainderSet_iff_exists_properDivisor hr_pred_lt).mpr ⟨k, hk_mem', by omega⟩
  exact Finset.mem_image.mpr ⟨r - 1, hr_pred_mem, Nat.sub_add_cancel hr1⟩

/-- The remainder count increases by at most `1` at each step. -/
theorem remainderCount_succ_le (n : ℕ) : remainderCount (n + 1) ≤ remainderCount n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hcard : ((remainderSet (n + 1)).erase 0).card + 1 = remainderCount (n + 1) :=
      card_remainderSet_erase_zero_add_one (by omega)
    have hsub : ((remainderSet (n + 1)).erase 0).card ≤ ((remainderSet n).image (· + 1)).card :=
      Finset.card_le_card (remainderSet_succ_erase_zero_subset hn)
    have himg : ((remainderSet n).image (· + 1)).card ≤ (remainderSet n).card :=
      Finset.card_image_le
    rw [← hcard, ← card_remainderSet n]
    omega

/-- Counting transferred and non-transferred remainders yields
`remainderCount (n + 1) + (nonTransferredSet n).card = remainderCount n + 1` for `1 ≤ n`. -/
theorem remainderCount_succ_add_card_nonTransferredSet {n : ℕ} (hn : 1 ≤ n) :
    remainderCount (n + 1) + (nonTransferredSet n).card = remainderCount n + 1 := by
  classical
  let transSet : Finset ℕ := (remainderSet n).filter (fun r ↦ r + 1 ∈ remainderSet (n + 1))
  have hpart : transSet.card + (nonTransferredSet n).card = (remainderSet n).card := by
    rw [nonTransferredSet_def]
    exact Finset.card_filter_add_card_filter_not _
  have himg_eq : transSet.image (· + 1) = (remainderSet (n + 1)).erase 0 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase, transSet]
    constructor
    · rintro ⟨r, ⟨_, hr1⟩, rfl⟩
      exact ⟨Nat.succ_ne_zero r, hr1⟩
    · rintro ⟨hx0, hxS⟩
      obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.mp
        (remainderSet_succ_erase_zero_subset hn (Finset.mem_erase.mpr ⟨hx0, hxS⟩))
      exact ⟨r, ⟨hrS, hxS⟩, rfl⟩
  have hinj : Function.Injective (· + 1 : ℕ → ℕ) := fun _ _ h ↦ Nat.succ.inj h
  have hcard_trans : transSet.card = ((remainderSet (n + 1)).erase 0).card := by
    rw [← Finset.card_image_of_injective transSet hinj, himg_eq]
  have hsucc : ((remainderSet (n + 1)).erase 0).card + 1 = remainderCount (n + 1) :=
    card_remainderSet_erase_zero_add_one (by omega)
  rw [← hsucc, ← hcard_trans, ← card_remainderSet n]
  omega

/-- Integer-cast identity relating `remainderCount (n + 1)` and `remainderCount n` via
`(nonTransferredSet n).card`. -/
theorem intCast_remainderCount_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    (remainderCount (n + 1) : ℤ) =
      (remainderCount n : ℤ) + 1 - ((nonTransferredSet n).card : ℤ) := by
  have h := remainderCount_succ_add_card_nonTransferredSet hn
  omega

/-! ### Greatest proper divisor characterization and even integers -/

private lemma mem_remainderSet_iff_exists_properDivisor_ge (n r : ℕ) :
    r ∈ remainderSet n ↔ ∃ d ∈ (n - r).properDivisors, r + 1 ≤ d := by
  by_cases hr : r < n / 2
  · exact mem_remainderSet_iff_exists_properDivisor hr
  · constructor
    · intro hmem
      exact (hr (lt_half_of_mem_remainderSet hmem)).elim
    · rintro ⟨d, hd, hdr⟩
      obtain ⟨⟨q, hq⟩, _⟩ := Nat.mem_properDivisors.mp hd
      have hq2 : 2 ≤ q := by
        rcases q with _ | _ | q
        · simp at hq; omega
        · simp at hq; omega
        · omega
      have hmul : (r + 1) * 2 ≤ d * q := Nat.mul_le_mul hdr hq2
      omega

/-- An integer `r` belongs to `nonTransferredSet n` if and only if `r + 1` is the greatest
proper divisor of `n - r`. -/
theorem mem_nonTransferredSet_iff_isGreatest_properDivisors (n r : ℕ) :
    r ∈ nonTransferredSet n ↔
      r + 1 ∈ (n - r).properDivisors ∧ ∀ d ∈ (n - r).properDivisors, d ≤ r + 1 := by
  rw [mem_nonTransferredSet_iff, mem_remainderSet_iff_exists_properDivisor_ge n r,
    mem_remainderSet_iff_exists_properDivisor_ge (n + 1) (r + 1)]
  have hsub : n + 1 - (r + 1) = n - r := by omega
  rw [hsub]
  push Not
  constructor
  · rintro ⟨⟨d, hd, hdr⟩, hmax⟩
    have hd_le : d ≤ r + 1 := Nat.lt_succ_iff.mp (hmax d hd)
    obtain rfl : d = r + 1 := le_antisymm hd_le hdr
    exact ⟨hd, fun d' hd' ↦ Nat.lt_succ_iff.mp (hmax d' hd')⟩
  · rintro ⟨hrd, hmax⟩
    exact ⟨⟨r + 1, hrd, le_rfl⟩, fun d hd ↦ Nat.lt_succ_iff.mpr (hmax d hd)⟩

/-- For positive `n` and `d`, `d` is the greatest proper divisor of `n` if and only if
`n = d * p` for a prime `p` that is at most every prime divisor of `d`. -/
theorem isGreatest_properDivisors_iff {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (d ∈ n.properDivisors ∧ ∀ d' ∈ n.properDivisors, d' ≤ d) ↔
      ∃ p : ℕ, p.Prime ∧ n = d * p ∧ ∀ q : ℕ, q.Prime → q ∣ d → p ≤ q := by
  constructor
  · rintro ⟨hdmem, hmax⟩
    obtain ⟨⟨p, hp⟩, hdlt⟩ := Nat.mem_properDivisors.mp hdmem
    have hp2 : 2 ≤ p := by
      rcases p with _ | _ | p
      · simp at hp; omega
      · simp at hp; omega
      · omega
    have hp_prime : p.Prime := by
      by_contra hnp
      let q := p.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      obtain ⟨m, hm⟩ := Nat.minFac_dvd p
      have hm2 : 2 ≤ m := by
        rcases m with _ | _ | m
        · simp at hm; omega
        · simp only [zero_add, mul_one] at hm
          exact absurd (hm ▸ hq_prime) hnp
        · omega
      have hd'_mem : d * m ∈ n.properDivisors := by
        refine Nat.mem_properDivisors.mpr ⟨⟨q, by rw [hp, hm]; ring⟩, ?_⟩
        have hq2 : 2 ≤ q := hq_prime.two_le
        nlinarith
      have hle : d * m ≤ d := hmax (d * m) hd'_mem
      nlinarith
    refine ⟨p, hp_prime, hp, fun q hq hqd ↦ ?_⟩
    obtain ⟨m, hm⟩ := hqd
    have hm1 : 1 ≤ m := by
      rcases m with _ | m
      · simp at hm; omega
      · omega
    have hd'_mem : m * p ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨q, by rw [hp, hm]; ring⟩, ?_⟩
      have hq2 : 2 ≤ q := hq.two_le
      have hmp : 1 ≤ m * p := by nlinarith [hp_prime.two_le]
      nlinarith
    have hle : m * p ≤ d := hmax (m * p) hd'_mem
    rw [hm] at hle
    nlinarith
  · rintro ⟨p, hp, rfl, hmin⟩
    have hp_pos : 0 < p := hp.pos
    have hdmem : d ∈ (d * p).properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨p, rfl⟩, ?_⟩
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    refine ⟨hdmem, fun d' hd' ↦ ?_⟩
    obtain ⟨⟨m, hm⟩, hd'lt⟩ := Nat.mem_properDivisors.mp hd'
    have hm2 : 2 ≤ m := by
      rcases m with _ | _ | m
      · simp only [Nat.mul_zero] at hm
        rcases mul_eq_zero.mp hm with rfl | rfl <;> omega
      · simp at hm; omega
      · omega
    let q := m.minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hqm : q ∣ m := Nat.minFac_dvd m
    have hq_le_m : q ≤ m := Nat.le_of_dvd (by omega) hqm
    have hq_dvd_dp : q ∣ d * p := by
      rw [hm]
      exact dvd_mul_of_dvd_right hqm d'
    have hpm : p ≤ m := by
      rcases hq_prime.dvd_mul.mp hq_dvd_dp with hqd | hqp
      · exact le_trans (hmin q hq_prime hqd) hq_le_m
      · exact ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hqp) ▸ hq_le_m
    have hmul : d' * p ≤ d' * m := Nat.mul_le_mul_left d' hpm
    rw [← hm] at hmul
    exact Nat.le_of_mul_le_mul_right hmul hp_pos

private lemma mem_nonTransferredSet_iff_exists_prime {n r : ℕ} :
    r ∈ nonTransferredSet n ↔
      ∃ p : ℕ, p.Prime ∧ n - r = (r + 1) * p ∧ 1 ≤ n - r ∧
        ∀ q : ℕ, q.Prime → q ∣ r + 1 → p ≤ q := by
  rw [mem_nonTransferredSet_iff_isGreatest_properDivisors]
  constructor
  · intro h
    have hn_r : 1 ≤ n - r := by
      obtain ⟨_, hlt⟩ := Nat.mem_properDivisors.mp h.1
      omega
    obtain ⟨p, hp, hmul, hmin⟩ :=
      (isGreatest_properDivisors_iff hn_r (Nat.succ_pos r)).mp h
    exact ⟨p, hp, hmul, hn_r, hmin⟩
  · rintro ⟨p, hp, hmul, hn_r, hmin⟩
    exact (isGreatest_properDivisors_iff hn_r (Nat.succ_pos r)).mpr ⟨p, hp, hmul, hmin⟩

/-- For even `n ≥ 2`, `nonTransferredSet n` is `{(n - 2) / 3}` when `n % 3 = 2` and `∅`
otherwise. -/
theorem nonTransferredSet_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    nonTransferredSet n = if n % 3 = 2 then {(n - 2) / 3} else ∅ := by
  obtain ⟨k, rfl⟩ := heven
  ext r
  split_ifs with hmod
  · simp only [Finset.mem_singleton, mem_nonTransferredSet_iff_exists_prime]
    constructor
    · rintro ⟨p, hp, hmul, _, _⟩
      have hr_lt : r < k + k := by omega
      have hr_even : 2 ∣ r := by
        rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m, by ring⟩
        · have hmul_even : 2 ∣ ((2 * m + 1) + 1) * p :=
            dvd_mul_of_dvd_left ⟨m + 1, by ring⟩ p
          omega
      have h2_dvd : 2 ∣ (r + 1) * p := by
        rw [← hmul]
        rcases hr_even with ⟨m, rfl⟩
        exact ⟨k - m, by omega⟩
      have hp2_dvd : 2 ∣ p := (Nat.prime_two.dvd_mul.mp h2_dvd).resolve_left (by omega)
      have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hp2_dvd).symm
      subst hp2
      omega
    · rintro rfl
      refine ⟨2, Nat.prime_two, ?_, ?_, fun q hq _ ↦ hq.two_le⟩ <;> omega
  · simp only [Finset.notMem_empty, iff_false, mem_nonTransferredSet_iff_exists_prime]
    rintro ⟨p, hp, hmul, _, _⟩
    have hr_lt : r < k + k := by omega
    have hr_even : 2 ∣ r := by
      rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m, by ring⟩
      · have hmul_even : 2 ∣ ((2 * m + 1) + 1) * p :=
          dvd_mul_of_dvd_left ⟨m + 1, by ring⟩ p
        omega
    have h2_dvd : 2 ∣ (r + 1) * p := by
      rw [← hmul]
      rcases hr_even with ⟨m, rfl⟩
      exact ⟨k - m, by omega⟩
    have hp2_dvd : 2 ∣ p := (Nat.prime_two.dvd_mul.mp h2_dvd).resolve_left (by omega)
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hp2_dvd).symm
    subst hp2
    omega

/-- For even `n ≥ 2`, `remainderCount (n + 1)` equals `remainderCount n` when `n % 3 = 2`
and `remainderCount n + 1` otherwise. -/
theorem remainderCount_succ_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    remainderCount (n + 1) = if n % 3 = 2 then remainderCount n else remainderCount n + 1 := by
  have h := remainderCount_succ_add_card_nonTransferredSet (by omega : 1 ≤ n)
  rw [nonTransferredSet_of_even hn heven] at h
  split_ifs at h ⊢ with hmod
  · simp only [Finset.card_singleton] at h
    omega
  · simp only [Finset.card_empty] at h
    omega

/-! ### Prime factorization characterization -/

/-- Zero belongs to `nonTransferredSet n` if and only if `n` is prime. -/
theorem zero_mem_nonTransferredSet_iff (n : ℕ) : 0 ∈ nonTransferredSet n ↔ n.Prime := by
  rcases le_or_gt 2 n with hn | hn
  · rw [mem_nonTransferredSet_iff_exists_prime]
    constructor
    · rintro ⟨p, hp, hmul, _, _⟩
      simp only [tsub_zero, zero_add, one_mul] at hmul
      exact hmul ▸ hp
    · intro hprime
      exact ⟨n, hprime, by simp, by omega, fun q hq hq1 ↦ (hq.not_dvd_one hq1).elim⟩
  · have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl <;> simp [Nat.not_prime_zero, Nat.not_prime_one]

/-- When `n % 3 = 2`, the remainder `(n - 2) / 3` belongs to `nonTransferredSet n`. -/
theorem sub_two_div_three_mem_nonTransferredSet {n : ℕ} (hmod : n % 3 = 2) :
    (n - 2) / 3 ∈ nonTransferredSet n := by
  rw [mem_nonTransferredSet_iff]
  have hn2 : 2 ≤ n := by omega
  set r := (n - 2) / 3
  have h3r : 3 * r + 2 = n := by omega
  constructor
  · rw [mem_remainderSet_iff]
    refine ⟨r + 1, Nat.succ_pos r, by omega, ?_⟩
    have hn_eq : n = (r + 1) * 2 + r := by omega
    rw [hn_eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_succ_self r)]
  · intro hr1
    have hbd := three_mul_add_two_le_of_mem_remainderSet hr1
    omega

private lemma prod_primeFactors_filter_dvd {m : ℕ} (hm : m ≠ 0) (P : ℕ → Prop)
    [DecidablePred P] :
    (∏ q ∈ m.primeFactors.filter P, q ^ m.factorization q) ∣ m := by
  calc
    (∏ q ∈ m.primeFactors.filter P, q ^ m.factorization q) ∣
        ∏ q ∈ m.primeFactors, q ^ m.factorization q :=
      Finset.prod_dvd_prod_of_subset (m.primeFactors.filter P) m.primeFactors
        (fun q ↦ q ^ m.factorization q) (Finset.filter_subset P m.primeFactors)
    _ = m := (Nat.prod_primeFactors_pow_factorization hm).symm

private lemma prime_dvd_finset_prod_iff {q : ℕ} (hq : q.Prime) (s : Finset ℕ) (f : ℕ → ℕ) :
    q ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hq.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hq.dvd_mul, ih]
    simp [or_and_right, exists_or]

private lemma prime_lt_of_mem_primeFactors_succ {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q ∈ (p + 1).primeFactors) : q < p := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ p + 1 := Nat.dvd_of_mem_primeFactors hq
  have hq_le : q ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hqd
  have hq_ne_p : q ≠ p := by
    rintro rfl
    exact hqp.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp hqd)
  have hp_odd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left (by omega)
  have hq_ne_p1 : q ≠ p + 1 := by
    intro h
    rw [h] at hqp
    have h2e : 2 = p + 1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp (by omega)
    omega
  omega

/-- Prime-power filter characterization of `r ∈ nonTransferredSet n` for `1 ≤ r` and
`3 * r + 2 < n`. -/
theorem mem_nonTransferredSet_iff_exists_prime_prod_filter {n r : ℕ}
    (hr1 : 1 ≤ r) (hr3 : 3 * r + 2 < n) :
    r ∈ nonTransferredSet n ↔
      ∃ p : ℕ, p.Prime ∧
        r + 1 = ∏ q ∈ (n + 1).primeFactors.filter (p ≤ ·), q ^ (n + 1).factorization q ∧
        (n + 1) / (r + 1) - 1 = p := by
  classical
  constructor
  · intro hr
    obtain ⟨p, hp, hmul, _, hmin⟩ := mem_nonTransferredSet_iff_exists_prime.mp hr
    have hr_le : r ≤ n := by omega
    have hnr : n = (r + 1) * p + r := by omega
    have hn1 : n + 1 = (r + 1) * (p + 1) := by
      calc
        n + 1 = (r + 1) * p + r + 1 := by rw [hnr]
        _ = (r + 1) * (p + 1) := by ring
    have hp3 : 3 ≤ p := by
      have : 3 * (r + 1) < (r + 1) * (p + 1) := by omega
      nlinarith
    have hpf_union : (n + 1).primeFactors = (r + 1).primeFactors ∪ (p + 1).primeFactors := by
      rw [hn1, Nat.primeFactors_mul (Nat.succ_ne_zero r) (Nat.succ_ne_zero p)]
    have hfac_add : (n + 1).factorization = (r + 1).factorization + (p + 1).factorization := by
      rw [hn1, Nat.factorization_mul (Nat.succ_ne_zero r) (Nat.succ_ne_zero p)]
    have hfilter_eq : (n + 1).primeFactors.filter (p ≤ ·) = (r + 1).primeFactors := by
      ext q
      rw [Finset.mem_filter, hpf_union, Finset.mem_union]
      constructor
      · rintro ⟨hqr | hqp, hpq⟩
        · exact hqr
        · exact ((prime_lt_of_mem_primeFactors_succ hp hp3 hqp).not_ge hpq).elim
      · intro hqr
        exact ⟨Or.inl hqr, hmin q (Nat.prime_of_mem_primeFactors hqr)
          (Nat.dvd_of_mem_primeFactors hqr)⟩
    have hprod_eq :
        ∏ q ∈ (n + 1).primeFactors.filter (p ≤ ·), q ^ (n + 1).factorization q = r + 1 := by
      rw [hfilter_eq]
      have hcongr :
          ∏ q ∈ (r + 1).primeFactors, q ^ (n + 1).factorization q =
            ∏ q ∈ (r + 1).primeFactors, q ^ (r + 1).factorization q := by
        refine Finset.prod_congr rfl fun q hq ↦ ?_
        have hq_not_p1 : q ∉ (p + 1).primeFactors := by
          intro hmem
          have hlt := prime_lt_of_mem_primeFactors_succ hp hp3 hmem
          have hge := hmin q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
          omega
        have hfac0 : (p + 1).factorization q = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hq_not_p1)
        rw [hfac_add, Finsupp.coe_add, Pi.add_apply, hfac0, add_zero]
      rw [hcongr, ← Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero r)]
    have hdiv : (n + 1) / (r + 1) - 1 = p := by
      rw [hn1, Nat.mul_div_cancel_left _ (Nat.succ_pos r)]
      omega
    exact ⟨p, hp, hprod_eq.symm, hdiv⟩
  · rintro ⟨p, hp, hrprod, hdiv⟩
    have hdvd : r + 1 ∣ n + 1 := by
      rw [hrprod]
      exact prod_primeFactors_filter_dvd (Nat.succ_ne_zero n) (p ≤ ·)
    have hq_pos : 1 ≤ (n + 1) / (r + 1) :=
      Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) (Nat.succ_pos r)
    have hmul : n + 1 = (r + 1) * (p + 1) := by
      have hmul_div : (r + 1) * ((n + 1) / (r + 1)) = n + 1 := Nat.mul_div_cancel' hdvd
      rw [show (n + 1) / (r + 1) = p + 1 by omega] at hmul_div
      exact hmul_div.symm
    have hp2 : 2 ≤ p := hp.two_le
    have hr_lt : r < n := by
      have : r + 1 < (r + 1) * (p + 1) := by nlinarith
      omega
    have hmul' : n + 1 = (r + 1) * p + r + 1 := by linarith
    refine mem_nonTransferredSet_iff_exists_prime.mpr
      ⟨p, hp, by omega, by omega, fun q hq hqd ↦ ?_⟩
    rw [hrprod] at hqd
    obtain ⟨s, hs, hqs⟩ := (prime_dvd_finset_prod_iff hq _ _).mp hqd
    have hs_mem := Finset.mem_filter.mp hs
    have hqs_eq : q = s :=
      (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hs_mem.1)).mp
        (hq.dvd_of_dvd_pow hqs)
    exact hqs_eq ▸ hs_mem.2

/-- Prime factorization characterization of `r ∈ nonTransferredSet n` for `1 ≤ r` and
`3 * r + 2 < n`. -/
theorem mem_nonTransferredSet_iff_primeFactorization {n r : ℕ}
    (hr1 : 1 ≤ r) (hr3 : 3 * r + 2 < n) :
    r ∈ nonTransferredSet n ↔
      ∃ I : Fin (n + 1).primeFactors.card, 1 ≤ I.val ∧
        r + 1 = ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1).primeFactors.card ↦ I ≤ i),
          ((n + 1).primeFactors.orderIsoOfFin rfl i).val ^
            ((n + 1).factorization ((n + 1).primeFactors.orderIsoOfFin rfl i).val) ∧
        ∃ p : ℕ, p.Prime ∧ (n + 1) / (r + 1) - 1 = p ∧
          p ≤ ((n + 1).primeFactors.orderIsoOfFin rfl I).val := by
  classical
  let S := (n + 1).primeFactors
  let f : Fin S.card ≃o S := S.orderIsoOfFin rfl
  have hf_inj : Function.Injective (fun i : Fin S.card ↦ (f i : ℕ)) :=
    Subtype.coe_injective.comp f.injective
  constructor
  · intro hrNT
    obtain ⟨p, hp, hrprod, hdiv⟩ :=
      (mem_nonTransferredSet_iff_exists_prime_prod_filter hr1 hr3).mp hrNT
    have hne : (S.filter (p ≤ ·)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.prod_empty] at hrprod
      omega
    let q₀ := (S.filter (p ≤ ·)).min' hne
    have hq₀_mem : q₀ ∈ S.filter (p ≤ ·) := Finset.min'_mem _ hne
    have hq₀_S : q₀ ∈ S := (Finset.mem_filter.mp hq₀_mem).1
    have hp_le_q₀ : p ≤ q₀ := (Finset.mem_filter.mp hq₀_mem).2
    let I : Fin S.card := f.symm ⟨q₀, hq₀_S⟩
    have hfI : (f I : ℕ) = q₀ := by simp [I]
    have hfilter_img :
        (Finset.univ.filter (fun i : Fin S.card ↦ I ≤ i)).image (fun i ↦ (f i : ℕ)) =
          S.filter (p ≤ ·) := by
      ext q
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hle : (f I : ℕ) ≤ (f i : ℕ) := f.monotone hi
        rw [hfI] at hle
        exact ⟨(f i).2, le_trans hp_le_q₀ hle⟩
      · rintro ⟨hqS, hpq⟩
        refine ⟨f.symm ⟨q, hqS⟩, ?_, by simp⟩
        rw [← f.le_iff_le]
        change (f I : ℕ) ≤ (f (f.symm ⟨q, hqS⟩) : ℕ)
        simp only [OrderIso.apply_symm_apply, hfI]
        exact Finset.min'_le _ q (Finset.mem_filter.mpr ⟨hqS, hpq⟩)
    have hrprod' :
        r + 1 = ∏ i ∈ Finset.univ.filter (fun i : Fin S.card ↦ I ≤ i),
          (f i).val ^ (n + 1).factorization (f i).val := by
      rw [hrprod, ← hfilter_img, Finset.prod_image (fun _ _ _ _ h ↦ hf_inj h)]
    have hI_pos : 1 ≤ I.val := by
      have hdvd : r + 1 ∣ n + 1 := by
        rw [hrprod]
        exact prod_primeFactors_filter_dvd (Nat.succ_ne_zero n) (p ≤ ·)
      have hmul : n + 1 = (r + 1) * (p + 1) := by
        have h1 : (r + 1) * ((n + 1) / (r + 1)) = n + 1 := Nat.mul_div_cancel' hdvd
        have h2 : 1 ≤ (n + 1) / (r + 1) :=
          Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) (Nat.succ_pos r)
        rw [show (n + 1) / (r + 1) = p + 1 by omega] at h1
        exact h1.symm
      have hp3 : 3 ≤ p := by
        have : 3 * (r + 1) < (r + 1) * (p + 1) := by omega
        nlinarith
      have hp_odd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left (by omega)
      have h2_dvd : 2 ∣ n + 1 := by
        rw [hmul]
        exact dvd_mul_of_dvd_right (by omega) (r + 1)
      have h2_mem : 2 ∈ S := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd, Nat.succ_ne_zero n⟩
      let i0 : Fin S.card := f.symm ⟨2, h2_mem⟩
      have hi0_lt : i0 < I := by
        rw [← f.lt_iff_lt]
        change (f i0 : ℕ) < (f I : ℕ)
        simp only [i0, OrderIso.apply_symm_apply, hfI]
        omega
      exact Nat.lt_of_le_of_lt (Nat.zero_le i0.val) hi0_lt
    exact ⟨I, hI_pos, hrprod', p, hp, hdiv, hfI ▸ hp_le_q₀⟩
  · rintro ⟨I, _, hrprod, p, hp, hdiv, hpI⟩
    let P : ℕ := (f I : ℕ)
    have hfilter_img :
        (Finset.univ.filter (fun i : Fin S.card ↦ I ≤ i)).image (fun i ↦ (f i : ℕ)) =
          S.filter (P ≤ ·) := by
      ext q
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(f i).2, f.monotone hi⟩
      · rintro ⟨hqS, hPq⟩
        refine ⟨f.symm ⟨q, hqS⟩, ?_, by simp⟩
        rw [← f.le_iff_le, f.apply_symm_apply]
        exact hPq
    have hrprod' : r + 1 = ∏ q ∈ S.filter (P ≤ ·), q ^ (n + 1).factorization q := by
      rw [hrprod, ← hfilter_img, Finset.prod_image (fun _ _ _ _ h ↦ hf_inj h)]
    have hdvd : r + 1 ∣ n + 1 := by
      rw [hrprod']
      exact prod_primeFactors_filter_dvd (Nat.succ_ne_zero n) (P ≤ ·)
    have hmul : n + 1 = (r + 1) * (p + 1) := by
      have h1 : (r + 1) * ((n + 1) / (r + 1)) = n + 1 := Nat.mul_div_cancel' hdvd
      have h2 : 1 ≤ (n + 1) / (r + 1) :=
        Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) (Nat.succ_pos r)
      rw [show (n + 1) / (r + 1) = p + 1 by omega] at h1
      exact h1.symm
    have hr_lt : r < n := by
      have : r + 1 < (r + 1) * (p + 1) := by nlinarith [hp.two_le]
      omega
    have hmul' : n + 1 = (r + 1) * p + r + 1 := by linarith
    refine mem_nonTransferredSet_iff_exists_prime.mpr
      ⟨p, hp, by omega, by omega, fun q hq hqd ↦ ?_⟩
    rw [hrprod'] at hqd
    obtain ⟨s, hs, hqs⟩ := (prime_dvd_finset_prod_iff hq _ _).mp hqd
    have hs_mem := Finset.mem_filter.mp hs
    have hsd : q = s :=
      (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hs_mem.1)).mp
        (hq.dvd_of_dvd_pow hqs)
    exact le_trans hpI (hsd ▸ hs_mem.2)

/-! ### Double-logarithmic lower bound for odd integers -/

private lemma pow_two_pow_card_sub_one_le_prod (S : Finset ℕ) (hS : S.Nonempty)
    (h3 : ∀ q ∈ S, 3 ≤ q) (hstep : ∀ q ∈ S, ∏ q' ∈ S.filter (· < q), q' ≤ q) :
    3 ^ (2 ^ (S.card - 1)) ≤ ∏ q ∈ S, q := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    let M := S.max' hS
    have hM_mem : M ∈ S := S.max'_mem hS
    let S' := S.erase M
    rcases S'.eq_empty_or_nonempty with hS'_empty | hS'_ne
    · have hS_eq : S = {M} := by
        ext q
        constructor
        · intro hq
          by_contra hqM
          have hmem : q ∈ S' := Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp hqM, hq⟩
          rw [hS'_empty] at hmem
          exact Finset.notMem_empty q hmem
        · intro hq
          rw [Finset.mem_singleton.mp hq]
          exact hM_mem
      have hk1 : k = 1 := by rw [← hcard, hS_eq, Finset.card_singleton]
      subst hk1
      rw [hS_eq]
      simpa using h3 M hM_mem
    · have hS'_card : S'.card = k - 1 := by
        rw [Finset.card_erase_of_mem hM_mem, hcard]
      have hk2 : 2 ≤ k := by
        have := Finset.card_pos.mpr hS'_ne
        omega
      have hS'_lt : S'.card < k := by omega
      have hS'_3 : ∀ q ∈ S', 3 ≤ q := fun q hq ↦ h3 q (Finset.erase_subset M S hq)
      have hS'_step : ∀ q ∈ S', ∏ q' ∈ S'.filter (· < q), q' ≤ q := by
        intro q hq
        have hq_S : q ∈ S := Finset.erase_subset M S hq
        have hq_lt_M : q < M := lt_of_le_of_ne (Finset.le_max' S q hq_S) (Finset.mem_erase.mp hq).1
        have hfilt : S'.filter (· < q) = S.filter (· < q) := by
          ext q'
          simp only [Finset.mem_filter, Finset.mem_erase, S']
          constructor
          · rintro ⟨⟨_, hq'S⟩, hq'q⟩
            exact ⟨hq'S, hq'q⟩
          · rintro ⟨hq'S, hq'q⟩
            exact ⟨⟨ne_of_lt (lt_trans hq'q hq_lt_M), hq'S⟩, hq'q⟩
        rw [hfilt]
        exact hstep q hq_S
      have hIH := ih S'.card hS'_lt S' hS'_ne hS'_3 hS'_step rfl
      have hfilt_M : S.filter (· < M) = S' := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_erase, S']
        constructor
        · rintro ⟨hqS, hqM⟩
          exact ⟨ne_of_lt hqM, hqS⟩
        · rintro ⟨hqne, hqS⟩
          exact ⟨hqS, lt_of_le_of_ne (Finset.le_max' S q hqS) hqne⟩
      have hprod_le_M : ∏ q ∈ S', q ≤ M := by
        rw [← hfilt_M]
        exact hstep M hM_mem
      have hprod_split : ∏ q ∈ S, q = M * ∏ q ∈ S', q := (Finset.mul_prod_erase S id hM_mem).symm
      have hsq : (3 ^ (2 ^ (S'.card - 1))) ^ 2 ≤ (∏ q ∈ S', q) * (∏ q ∈ S', q) := by
        rw [sq]
        exact Nat.mul_le_mul hIH hIH
      have hpow : (3 ^ (2 ^ (S'.card - 1))) ^ 2 = 3 ^ (2 ^ (S.card - 1)) := by
        rw [← pow_mul, hcard, hS'_card]
        have hexp : 2 ^ (k - 1 - 1) * 2 = 2 ^ (k - 1) := by
          have : k - 1 - 1 + 1 = k - 1 := by omega
          nth_rw 2 [← this]
          ring
        rw [hexp]
      rw [hcard] at hpow
      rw [← hpow]
      calc
        (3 ^ (2 ^ (S'.card - 1))) ^ 2 ≤ (∏ q ∈ S', q) * (∏ q ∈ S', q) := hsq
        _ ≤ M * ∏ q ∈ S', q := Nat.mul_le_mul_right _ hprod_le_M
        _ = ∏ q ∈ S, q := hprod_split.symm

/-- For odd `n ≥ 3`, the number of non-transferred remainders other than `0` and `(n - 2) / 3`
is at most `2 + log₂(log₃ n)`. -/
theorem card_nonTransferredSet_sdiff_le_logb {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ((nonTransferredSet n \ {0, (n - 2) / 3}).card : ℝ) ≤
      2 + Real.logb 2 (Real.logb 3 (n : ℝ)) := by
  classical
  let A : Finset ℕ := nonTransferredSet n \ {0, (n - 2) / 3}
  let Q : Finset ℕ := (n + 1).primeFactors.filter fun q₀ ↦
    3 ≤ q₀ ∧ ∃ p : ℕ, p.Prime ∧
      (∏ q ∈ (n + 1).primeFactors.filter (· < q₀), q ^ (n + 1).factorization q) - 1 = p ∧ p ≤ q₀
  have h2_mem : 2 ∈ (n + 1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp hodd.add_one, Nat.succ_ne_zero n⟩
  have hmem_split :
      ∀ r ∈ A, (r + 1).minFac ∈ Q ∧
        r + 1 = ∏ q ∈ (n + 1).primeFactors.filter ((r + 1).minFac ≤ ·),
          q ^ (n + 1).factorization q := by
    intro r hr
    obtain ⟨hrNT, hrnot⟩ := Finset.mem_sdiff.mp hr
    have hr0 : r ≠ 0 := fun h ↦ hrnot (by simp [h])
    have hr_div : r ≠ (n - 2) / 3 := fun h ↦ hrnot (by simp [h])
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hr3_le : 3 * r + 2 ≤ n :=
      three_mul_add_two_le_of_mem_remainderSet (nonTransferredSet_subset_remainderSet n hrNT)
    have hr3 : 3 * r + 2 < n := lt_of_le_of_ne hr3_le (fun h ↦ hr_div (by omega))
    obtain ⟨p, hp, hrprod, hdiv⟩ :=
      (mem_nonTransferredSet_iff_exists_prime_prod_filter hr1 hr3).mp hrNT
    have hp_prod_dvd : r + 1 ∣ n + 1 := by
      rw [hrprod]
      exact prod_primeFactors_filter_dvd (Nat.succ_ne_zero n) (p ≤ ·)
    have hmul : n + 1 = (r + 1) * (p + 1) := by
      have h1 : (r + 1) * ((n + 1) / (r + 1)) = n + 1 := Nat.mul_div_cancel' hp_prod_dvd
      have h2 : 1 ≤ (n + 1) / (r + 1) :=
        Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hp_prod_dvd) (Nat.succ_pos r)
      rw [show (n + 1) / (r + 1) = p + 1 by omega] at h1
      exact h1.symm
    have hp3 : 3 ≤ p := by
      have : 3 * (r + 1) < (r + 1) * (p + 1) := by omega
      nlinarith
    let q₀ := (r + 1).minFac
    have hq₀_prime : q₀.Prime := Nat.minFac_prime (by omega)
    have hq₀_dvd_r : q₀ ∣ r + 1 := Nat.minFac_dvd (r + 1)
    have hq₀_pf : q₀ ∈ (n + 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq₀_prime, dvd_trans hq₀_dvd_r hp_prod_dvd, Nat.succ_ne_zero n⟩
    have hp_le_q₀ : p ≤ q₀ := by
      have hqd := hq₀_dvd_r
      rw [hrprod] at hqd
      obtain ⟨s, hs, hqs⟩ := (prime_dvd_finset_prod_iff hq₀_prime _ _).mp hqd
      have hs_mem := Finset.mem_filter.mp hs
      have hqs_eq : q₀ = s :=
        (Nat.prime_dvd_prime_iff_eq hq₀_prime (Nat.prime_of_mem_primeFactors hs_mem.1)).mp
          (hq₀_prime.dvd_of_dvd_pow hqs)
      exact hqs_eq ▸ hs_mem.2
    have hq_iff : ∀ q ∈ (n + 1).primeFactors, q < q₀ ↔ q < p := by
      intro q hq
      refine ⟨fun hlt ↦ ?_, fun hlt ↦ lt_of_lt_of_le hlt hp_le_q₀⟩
      by_contra hle
      push Not at hle
      have hq_dvd_r : q ∣ r + 1 := by
        rw [hrprod]
        have hq_pow : q ^ (n + 1).factorization q ∣
            ∏ s ∈ (n + 1).primeFactors.filter (p ≤ ·), s ^ (n + 1).factorization s :=
          Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hq, hle⟩)
        have hfac_pos : 1 ≤ (n + 1).factorization q :=
          Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hq)
            (Nat.succ_ne_zero n) (Nat.dvd_of_mem_primeFactors hq)
        exact dvd_trans (dvd_pow_self q (by omega)) hq_pow
      exact hlt.not_ge (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le hq_dvd_r)
    have hfilt_lt :
        (n + 1).primeFactors.filter (· < q₀) = (n + 1).primeFactors.filter (· < p) := by
      ext q
      simp only [Finset.mem_filter]
      exact and_congr_right fun hq ↦ hq_iff q hq
    have hfilt_ge :
        (n + 1).primeFactors.filter (q₀ ≤ ·) = (n + 1).primeFactors.filter (p ≤ ·) := by
      ext q
      simp only [Finset.mem_filter]
      exact and_congr_right fun hq ↦ by have := hq_iff q hq; omega
    have hsplit_full :
        (∏ q ∈ (n + 1).primeFactors.filter (· < p), q ^ (n + 1).factorization q) *
          (∏ q ∈ (n + 1).primeFactors.filter (p ≤ ·), q ^ (n + 1).factorization q) = n + 1 := by
      have hdisj : Disjoint ((n + 1).primeFactors.filter (· < p))
          ((n + 1).primeFactors.filter (p ≤ ·)) := by
        rw [Finset.disjoint_filter]
        intro q _ h1 h2
        omega
      have hunion :
          (n + 1).primeFactors.filter (· < p) ∪ (n + 1).primeFactors.filter (p ≤ ·) =
            (n + 1).primeFactors := by
        ext q
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
        · intro hq
          rcases lt_or_ge q p with hlt | hge
          · exact Or.inl ⟨hq, hlt⟩
          · exact Or.inr ⟨hq, hge⟩
      rw [← Finset.prod_union hdisj, hunion, ← Nat.prod_primeFactors_pow_factorization
        (Nat.succ_ne_zero n)]
    have hlt_prod :
        ∏ q ∈ (n + 1).primeFactors.filter (· < q₀), q ^ (n + 1).factorization q = p + 1 := by
      rw [hfilt_lt]
      have hsplit2 :
          (∏ q ∈ (n + 1).primeFactors.filter (· < p), q ^ (n + 1).factorization q) * (r + 1) =
            (p + 1) * (r + 1) := by
        calc
          (∏ q ∈ (n + 1).primeFactors.filter (· < p), q ^ (n + 1).factorization q) * (r + 1) =
              (∏ q ∈ (n + 1).primeFactors.filter (· < p), q ^ (n + 1).factorization q) *
                (∏ q ∈ (n + 1).primeFactors.filter (p ≤ ·), q ^ (n + 1).factorization q) := by
            rw [hrprod]
          _ = n + 1 := hsplit_full
          _ = (r + 1) * (p + 1) := hmul
          _ = (p + 1) * (r + 1) := Nat.mul_comm _ _
      exact Nat.mul_right_cancel (Nat.succ_pos r) hsplit2
    have hq₀_Q : q₀ ∈ Q :=
      Finset.mem_filter.mpr ⟨hq₀_pf, le_trans hp3 hp_le_q₀, p, hp, by omega, hp_le_q₀⟩
    have hr_ge_prod :
        r + 1 = ∏ q ∈ (n + 1).primeFactors.filter (q₀ ≤ ·), q ^ (n + 1).factorization q := by
      rw [hfilt_ge, hrprod]
    exact ⟨hq₀_Q, hr_ge_prod⟩
  have hA_le_Q : A.card ≤ Q.card := by
    refine Finset.card_le_card_of_injOn (fun r ↦ (r + 1).minFac)
      (fun r hr ↦ (hmem_split r hr).1) fun r₁ hr₁ r₂ hr₂ hmin_eq ↦ ?_
    dsimp only at hmin_eq
    have h1 := (hmem_split r₁ hr₁).2
    have h2 := (hmem_split r₂ hr₂).2
    rw [hmin_eq] at h1
    omega
  have hlog3_ge1 : 1 ≤ Real.logb 3 (n : ℝ) := by
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 3) (by positivity)]
    simpa using hn_ge3
  have hlog2_nonneg : 0 ≤ Real.logb 2 (Real.logb 3 (n : ℝ)) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hlog3_ge1
  rcases Q.eq_empty_or_nonempty with hQ_empty | hQ_ne
  · rw [hQ_empty, Finset.card_empty] at hA_le_Q
    have hA0 : A.card = 0 := Nat.eq_zero_of_le_zero hA_le_Q
    rw [hA0]
    norm_num
    linarith
  · have hQ3 : ∀ q ∈ Q, 3 ≤ q := fun q hq ↦ (Finset.mem_filter.mp hq).2.1
    have hQ_step : ∀ q₀ ∈ Q, ∏ q' ∈ Q.filter (· < q₀), q' ≤ q₀ := by
      intro q₀ hq₀
      obtain ⟨_, hq₀3, p, hp, hp_eq, hp_le⟩ := Finset.mem_filter.mp hq₀
      have hsub :
          insert 2 (Q.filter (· < q₀)) ⊆ (n + 1).primeFactors.filter (· < q₀) := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact Finset.mem_filter.mpr ⟨h2_mem, by omega⟩
        · obtain ⟨hqQ, hqq₀⟩ := Finset.mem_filter.mp hq'
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqQ).1, hqq₀⟩
      have h2_not_Q : 2 ∉ Q.filter (· < q₀) := by
        intro hmem
        have h3 := hQ3 2 (Finset.mem_filter.mp hmem).1
        omega
      have hprod_le :
          ∏ q ∈ insert 2 (Q.filter (· < q₀)), q ≤
            ∏ q ∈ (n + 1).primeFactors.filter (· < q₀), q ^ (n + 1).factorization q := by
        calc
          ∏ q ∈ insert 2 (Q.filter (· < q₀)), q ≤
              ∏ q ∈ insert 2 (Q.filter (· < q₀)), q ^ (n + 1).factorization q := by
            refine Finset.prod_le_prod fun q hq ↦ ?_
            have hq_pf := (Finset.mem_filter.mp (hsub hq)).1
            have hfac : 1 ≤ (n + 1).factorization q :=
              Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hq_pf)
                (Nat.succ_ne_zero n) (Nat.dvd_of_mem_primeFactors hq_pf)
            exact Nat.le_self_pow (by omega) q
          _ ≤ ∏ q ∈ (n + 1).primeFactors.filter (· < q₀), q ^ (n + 1).factorization q := by
            refine Finset.prod_le_prod_of_subset_of_one_le hsub fun q hq _ ↦ ?_
            have hq_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
            exact Nat.one_le_pow _ _ hq_prime.pos
      rw [Finset.prod_insert h2_not_Q] at hprod_le
      have hM_pos : 1 ≤ ∏ q' ∈ Q.filter (· < q₀), q' :=
        Finset.one_le_prod fun q' hq' ↦ by
          have := hQ3 q' (Finset.mem_filter.mp hq').1
          omega
      omega
    have hpow_le : 3 ^ (2 ^ (Q.card - 1)) ≤ ∏ q ∈ Q, q :=
      pow_two_pow_card_sub_one_le_prod Q hQ_ne hQ3 hQ_step
    have h2_not_Q : 2 ∉ Q := fun hmem ↦ by have := hQ3 2 hmem; omega
    have hsub_full : insert 2 Q ⊆ (n + 1).primeFactors := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqQ
      · exact h2_mem
      · exact (Finset.mem_filter.mp hqQ).1
    have hprod_Q_le : 2 * ∏ q ∈ Q, q ≤ n + 1 := by
      have hins : ∏ q ∈ insert 2 Q, q = 2 * ∏ q ∈ Q, q := Finset.prod_insert h2_not_Q
      have hfull : n + 1 = ∏ q ∈ (n + 1).primeFactors, q ^ (n + 1).factorization q :=
        Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero n)
      calc
        2 * ∏ q ∈ Q, q = ∏ q ∈ insert 2 Q, q := hins.symm
        _ ≤ ∏ q ∈ insert 2 Q, q ^ (n + 1).factorization q := by
          refine Finset.prod_le_prod fun q hq ↦ ?_
          have hq_pf := hsub_full hq
          have hfac : 1 ≤ (n + 1).factorization q :=
            Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hq_pf)
              (Nat.succ_ne_zero n) (Nat.dvd_of_mem_primeFactors hq_pf)
          exact Nat.le_self_pow (by omega) q
        _ ≤ ∏ q ∈ (n + 1).primeFactors, q ^ (n + 1).factorization q := by
          refine Finset.prod_le_prod_of_subset_of_one_le hsub_full fun q hq _ ↦ ?_
          exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hq).pos
        _ = n + 1 := hfull.symm
    have hQ_pos : 1 ≤ ∏ q ∈ Q, q :=
      Finset.one_le_prod fun q hq ↦ by have := hQ3 q hq; omega
    have hle_n : 3 ^ (2 ^ (Q.card - 1)) ≤ n := by omega
    have hle_n_real : (3 : ℝ) ^ ((2 ^ (Q.card - 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hle_n
    have hlog3_ge : ((2 : ℝ) ^ ((Q.card - 1 : ℕ) : ℝ)) ≤ Real.logb 3 (n : ℝ) := by
      have h1 : ((2 ^ (Q.card - 1) : ℕ) : ℝ) ≤ Real.logb 3 (n : ℝ) :=
        (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 3) (by positivity)).mpr hle_n_real
      simpa [Real.rpow_natCast] using h1
    have hQ_card_pos : 1 ≤ Q.card := Finset.card_pos.mpr hQ_ne
    have hlog2_ge : ((Q.card - 1 : ℕ) : ℝ) ≤ Real.logb 2 (Real.logb 3 (n : ℝ)) :=
      (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith)).mpr hlog3_ge
    have hA_real : (A.card : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hA_le_Q
    have hQ_real : (Q.card : ℝ) - 1 = ((Q.card - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hQ_card_pos, Nat.cast_one]
    linarith

/-- For odd `n ≥ 3`, `remainderCount n - remainderCount (n + 1)` is at most
`3 + log₂(log₃ n)`. -/
theorem remainderCount_sub_succ_le_logb {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (remainderCount n : ℝ) - (remainderCount (n + 1) : ℝ) ≤
      3 + Real.logb 2 (Real.logb 3 (n : ℝ)) := by
  have heq : (remainderCount (n + 1) : ℤ) =
      (remainderCount n : ℤ) + 1 - ((nonTransferredSet n).card : ℤ) :=
    intCast_remainderCount_succ_eq (by omega)
  have heq_real : (remainderCount n : ℝ) - (remainderCount (n + 1) : ℝ) =
      ((nonTransferredSet n).card : ℝ) - 1 := by
    have h1 : (remainderCount (n + 1) : ℝ) =
        (remainderCount n : ℝ) + 1 - ((nonTransferredSet n).card : ℝ) := by
      exact_mod_cast heq
    linarith
  have hsub : nonTransferredSet n ⊆
      (nonTransferredSet n \ {0, (n - 2) / 3}) ∪ {0, (n - 2) / 3} := by
    intro r hr
    by_cases hmem : r ∈ ({0, (n - 2) / 3} : Finset ℕ)
    · exact Finset.mem_union_right _ hmem
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hr, hmem⟩)
  have hcard : (nonTransferredSet n).card ≤ (nonTransferredSet n \ {0, (n - 2) / 3}).card + 2 := by
    calc
      (nonTransferredSet n).card ≤
          ((nonTransferredSet n \ {0, (n - 2) / 3}) ∪ {0, (n - 2) / 3}).card :=
        Finset.card_le_card hsub
      _ ≤ (nonTransferredSet n \ {0, (n - 2) / 3}).card + ({0, (n - 2) / 3} : Finset ℕ).card :=
        Finset.card_union_le _ _
      _ ≤ (nonTransferredSet n \ {0, (n - 2) / 3}).card + 2 := by
        gcongr
        exact Finset.card_le_two
  have hcard_real : ((nonTransferredSet n).card : ℝ) ≤
      ((nonTransferredSet n \ {0, (n - 2) / 3}).card : ℝ) + 2 := by
    exact_mod_cast hcard
  linarith [card_nonTransferredSet_sdiff_le_logb hn hodd]

/-- Asymptotically as `n → ∞`, `remainderCount n - remainderCount (n + 1)` is
`O(log (log n))`. -/
theorem remainderCount_sub_succ_isBigO :
    (fun n : ℕ ↦ (remainderCount n : ℝ) - (remainderCount (n + 1) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) := by
  rw [Asymptotics.isBigO_iff]
  let c : ℝ := 3 + (1 + |Real.log (Real.log 3)|) / Real.log 2
  let N : ℕ := Nat.ceil (Real.exp (Real.exp 1)) + 3
  refine ⟨c, Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
  have hn3 : 3 ≤ n := by omega
  have hexp_le : Real.exp (Real.exp 1) ≤ (n : ℝ) := by
    have hceil : Real.exp (Real.exp 1) ≤ (Nat.ceil (Real.exp (Real.exp 1)) : ℝ) := Nat.le_ceil _
    have hN : (Nat.ceil (Real.exp (Real.exp 1)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (Real.exp (Real.exp 1)) ≤ n)
    exact le_trans hceil hN
  have hlog_ge : Real.exp 1 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at h
  have hloglog_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos _) hlog_ge
    rwa [Real.log_exp] at h
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hc1 : 1 ≤ c := by
    have hnonneg : 0 ≤ (1 + |Real.log (Real.log 3)|) / Real.log 2 := by positivity
    linarith
  have hlb : -1 ≤ (remainderCount n : ℝ) - (remainderCount (n + 1) : ℝ) := by
    have h := remainderCount_succ_le n
    have hr : (remainderCount (n + 1) : ℝ) ≤ (remainderCount n : ℝ) + 1 := by exact_mod_cast h
    linarith
  have hub : (remainderCount n : ℝ) - (remainderCount (n + 1) : ℝ) ≤
      c * Real.log (Real.log (n : ℝ)) := by
    rcases Nat.even_or_odd n with heven | hodd
    · have hsucc := remainderCount_succ_of_even (by omega) heven
      have hle0 : (remainderCount n : ℝ) - (remainderCount (n + 1) : ℝ) ≤ 0 := by
        split_ifs at hsucc with hmod
        · rw [hsucc]; ring_nf; exact le_rfl
        · rw [hsucc]; push_cast; linarith
      have hc_nonneg : 0 ≤ c * Real.log (Real.log (n : ℝ)) := by nlinarith
      linarith
    · have hlogb_eq : Real.logb 2 (Real.logb 3 (n : ℝ)) =
          (Real.log (Real.log (n : ℝ)) - Real.log (Real.log 3)) / Real.log 2 := by
        have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hlog_ge
        rw [Real.logb, Real.logb, Real.log_div hlog_pos.ne' hlog3_pos.ne']
      have hsub_le : Real.log (Real.log (n : ℝ)) - Real.log (Real.log 3) ≤
          (1 + |Real.log (Real.log 3)|) * Real.log (Real.log (n : ℝ)) := by
        have hneg : -Real.log (Real.log 3) ≤ |Real.log (Real.log 3)| := neg_le_abs _
        have hmul :
            |Real.log (Real.log 3)| ≤ |Real.log (Real.log 3)| * Real.log (Real.log (n : ℝ)) := by
          nlinarith [abs_nonneg (Real.log (Real.log 3))]
        linarith
      have hdiv_le : Real.logb 2 (Real.logb 3 (n : ℝ)) ≤
          ((1 + |Real.log (Real.log 3)|) / Real.log 2) * Real.log (Real.log (n : ℝ)) := by
        rw [hlogb_eq, div_le_iff₀ hlog2_pos]
        calc
          Real.log (Real.log (n : ℝ)) - Real.log (Real.log 3) ≤
              (1 + |Real.log (Real.log 3)|) * Real.log (Real.log (n : ℝ)) := hsub_le
          _ = ((1 + |Real.log (Real.log 3)|) / Real.log 2) * Real.log (Real.log (n : ℝ)) *
                Real.log 2 := by
              field_simp [hlog2_pos.ne']
      have hodd_le := remainderCount_sub_succ_le_logb hn3 hodd
      have h3_le : (3 : ℝ) ≤ 3 * Real.log (Real.log (n : ℝ)) := by linarith
      dsimp only [c]
      linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ Real.log (Real.log (n : ℝ)))]
  refine abs_le.mpr ⟨?_, hub⟩
  nlinarith

end Papers.arxiv_2508_20853

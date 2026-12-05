module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarosh Adenwalla, "A Question of Erdős and
   Graham on Covering Systems", arXiv:2501.15170, https://arxiv.org/abs/2501.15170. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15170.NoCDCovering

import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Intersecting Families, Examples, and Open Questions

Formalizes Sections 4 and 5 of Adenwalla (2025): complete characterizations and exact
coprime-disjoint densities for prime powers `n = p^k` and integers `n = q p^k`, the `n = 20`
counterexample to the converse of Theorem `T1`, Adenwalla's conjecture characterizing
non-intersecting integers, the pairwise-gcd cardinality bound for coprime-disjoint congruence
sets, and Stijn Cambie's example `{3, 6, 12, 18, 30, 42}`.

## Main declarations

* `Papers.arxiv_2501_15170.primePow_isNonIntersecting`: every prime power `p^k` (`k ≥ 1`) is
  non-intersecting.
* `Papers.arxiv_2501_15170.primePow_cd_density`: every CD congruence set of `p^k` has density
  `(p^k - 1) / (p^k (p - 1))`.
* `Papers.arxiv_2501_15170.prime_mul_primePow_isNonIntersecting_iff`: for distinct primes `p, q`
  and `k ≥ 1`, `q p^k` is non-intersecting iff `k = 1` or `p > 2`.
* `Papers.arxiv_2501_15170.prime_mul_primePow_cd_density`: every CD congruence set of `q p^k` has
  density `(p^k - 1) / (p^k (p - 1)) + 1 / q`.
* `Papers.arxiv_2501_15170.twenty_cdDensityFormula` &
  `Papers.arxiv_2501_15170.twenty_not_isNonIntersecting`: `n = 20` has alternating divisor sum
  `19 / 20 < 1` yet is not non-intersecting.
* `Papers.arxiv_2501_15170.AdenwallaConjecture`: Conjecture 5.1 characterizing non-intersecting
  integers via `ω(n / p) < p`.
* `Papers.arxiv_2501_15170.cd_pairwise_gcd_card_le`: any subset of a CD congruence set whose
  moduli have pairwise gcd `m > 1` has size at most `m`.
* `Papers.arxiv_2501_15170.cambieModuli_pairwise_gcd_card_le` &
  `Papers.arxiv_2501_15170.cambieModuli_not_realizable_cd`: Stijn Cambie's modulus set
  `{3, 6, 12, 18, 30, 42}` satisfies the pairwise-gcd bound yet is not the modulus set of any CD
  congruence set.

## Source correspondence

* Proposition 4.1 (`main.tex`, lines 205–212): `n = p^k` (`k ≥ 1`)
  is non-intersecting with CD density `(p^k - 1) / (p^k (p - 1))`.
* Proposition 4.2 (`main.tex`, lines 215–233): `n = q p^k`
  (`p ≠ q` primes, `k ≥ 1`) is non-intersecting iff `k = 1` or `p > 2`, with CD density
  `(p^k - 1) / (p^k (p - 1)) + 1 / q`.
* Section 5 (`main.tex`, lines 237–252): `n = 20` example,
  Conjecture 5.1 (`AdenwallaConjecture`), pairwise-gcd bound, and Stijn Cambie's example
  `{3, 6, 12, 18, 30, 42}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_15170

private theorem geom_sum_Icc_inv_prime {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / (p : ℚ) ^ i =
      ((p : ℚ) ^ k - 1) / ((p : ℚ) ^ k * ((p : ℚ) - 1)) := by
  have hp1 : (1 : ℚ) < (p : ℚ) := Nat.one_lt_cast.mpr hp.one_lt
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have hpm1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have hpk0 : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k hp0
  have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsum0 :
      ∑ j ∈ Finset.range (k + 1), (1 : ℚ) / (p : ℚ) ^ j =
        1 + ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / (p : ℚ) ^ i := by
    rw [hrange, Finset.sum_insert (by simp)]
    norm_num
  have hgeom :
      (∑ j ∈ Finset.range (k + 1), (1 : ℚ) / (p : ℚ) ^ j) * (1 - 1 / (p : ℚ)) =
        1 - (1 / (p : ℚ)) ^ (k + 1) := by
    have hcongr :
        ∑ j ∈ Finset.range (k + 1), (1 : ℚ) / (p : ℚ) ^ j =
          ∑ j ∈ Finset.range (k + 1), (1 / (p : ℚ)) ^ j :=
      Finset.sum_congr rfl fun j _ => (one_div_pow (p : ℚ) j).symm
    rw [hcongr]
    exact geom_sum_mul_neg (1 / (p : ℚ)) (k + 1)
  rw [hsum0] at hgeom
  have hpow1 : (1 / (p : ℚ)) ^ (k + 1) = 1 / ((p : ℚ) ^ k * (p : ℚ)) := by
    rw [one_div_pow, pow_succ]
  rw [hpow1] at hgeom
  have hmul_eq :
      (∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / (p : ℚ) ^ i) * ((p : ℚ) ^ k * ((p : ℚ) - 1)) =
        (p : ℚ) ^ k - 1 := by
    calc
      (∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / (p : ℚ) ^ i) * ((p : ℚ) ^ k * ((p : ℚ) - 1)) =
          ((1 + ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / (p : ℚ) ^ i) * (1 - 1 / (p : ℚ)) -
            (1 - 1 / (p : ℚ))) * ((p : ℚ) ^ k * (p : ℚ)) := by
        field_simp [hp0]
        ring
      _ = ((1 - 1 / ((p : ℚ) ^ k * (p : ℚ))) - (1 - 1 / (p : ℚ))) *
            ((p : ℚ) ^ k * (p : ℚ)) := by
        rw [hgeom]
      _ = (p : ℚ) ^ k - 1 := by
        field_simp [hp0, hpk0]
        ring
  exact (eq_div_iff (mul_ne_zero hpk0 hpm1)).mpr hmul_eq

private theorem not_prime_pow_modEq_pred {p : ℕ} (hp : p.Prime) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j)
    (hmod : ((p ^ (i - 1) : ℕ) : ℤ) ≡ ((p ^ (j - 1) : ℕ) : ℤ)
      [ZMOD (Nat.gcd (p ^ i) (p ^ j) : ℤ)]) : False := by
  have hgcd : Nat.gcd (p ^ i) (p ^ j) = p ^ i :=
    Nat.gcd_eq_left (Nat.pow_dvd_pow p (Nat.le_of_lt hij))
  rw [hgcd] at hmod
  have hdvd_j : ((p ^ i : ℕ) : ℤ) ∣ ((p ^ (j - 1) : ℕ) : ℤ) :=
    Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega))
  have hdvd_diff : ((p ^ i : ℕ) : ℤ) ∣ ((p ^ (j - 1) : ℕ) : ℤ) - ((p ^ (i - 1) : ℕ) : ℤ) :=
    Int.modEq_iff_dvd.mp hmod
  have hdvd_iZ : ((p ^ i : ℕ) : ℤ) ∣ ((p ^ (i - 1) : ℕ) : ℤ) := by
    have heq : ((p ^ (i - 1) : ℕ) : ℤ) =
        ((p ^ (j - 1) : ℕ) : ℤ) - (((p ^ (j - 1) : ℕ) : ℤ) - ((p ^ (i - 1) : ℕ) : ℤ)) := by ring
    rw [heq]
    exact dvd_sub hdvd_j hdvd_diff
  have hdvd_i : p ^ i ∣ p ^ (i - 1) := Int.ofNat_dvd.mp hdvd_iZ
  have hle : p ^ i ≤ p ^ (i - 1) := Nat.le_of_dvd (pow_pos hp.pos _) hdvd_i
  have hlt : p ^ (i - 1) < p ^ i := Nat.pow_lt_pow_right hp.one_lt (by omega)
  omega

/-- For every prime `p` and `k ≥ 1`, `n = p^k` is non-intersecting, witnessed by the
coprime-disjoint congruence set `{p^{i-1} mod p^i : 1 ≤ i ≤ k}`. -/
theorem primePow_isNonIntersecting {p k : ℕ} (hp : p.Prime) (_hk : 1 ≤ k) :
    IsNonIntersecting (p ^ k) := by
  refine ⟨fun d => ((d / p : ℕ) : ℤ), ?_, ?_⟩
  · intro c hc
    exact Nat.zero_lt_of_lt (mem_divisorCongruenceSet.mp hc).2.1
  · intro c₁ hc₁ c₂ hc₂ hne hov
    obtain ⟨hd₁_mem, hd₁_gt1, hc₁_a⟩ := mem_divisorCongruenceSet.mp hc₁
    obtain ⟨hd₂_mem, hd₂_gt1, hc₂_a⟩ := mem_divisorCongruenceSet.mp hc₂
    obtain ⟨i, _, hi_eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors hd₁_mem)
    obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors hd₂_mem)
    have hi1 : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp [hi_eq] at hd₁_gt1
      · exact hpos
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · simp [hj_eq] at hd₂_gt1
      · exact hpos
    have hij_ne : i ≠ j := by
      intro hij
      apply hne
      ext
      · rw [hc₁_a, hc₂_a, hi_eq, hj_eq, hij]
      · rw [hi_eq, hj_eq, hij]
    have hmod := (overlaps_iff_modEq_gcd (Nat.zero_lt_of_lt hd₁_gt1)
      (Nat.zero_lt_of_lt hd₂_gt1)).mp hov
    rw [hc₁_a, hc₂_a, hi_eq, hj_eq] at hmod
    have hdiv_i : p ^ i / p = p ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
      exact Nat.mul_div_cancel _ hp.pos
    have hdiv_j : p ^ j / p = p ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
      exact Nat.mul_div_cancel _ hp.pos
    rw [hdiv_i, hdiv_j] at hmod
    exfalso
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · exact not_prime_pow_modEq_pred hp hi1 hlt hmod
    · rw [Nat.gcd_comm] at hmod
      exact not_prime_pow_modEq_pred hp hj1 hgt hmod.symm

/-- For any prime `p`, `k ≥ 1`, and any coprime-disjoint congruence set of `n = p^k`, the density
of integers covered by the set is `(p^k - 1) / (p^k (p - 1))`. -/
theorem primePow_cd_density {p k : ℕ} (hp : p.Prime) (_hk : 1 ≤ k) {a : ℕ → ℤ}
    (hcd : IsCoprimeDisjoint (divisorCongruenceSet (p ^ k) a)) :
    density (divisorCongruenceSet (p ^ k) a) =
      ((p : ℚ) ^ k - 1) / ((p : ℚ) ^ k * ((p : ℚ) - 1)) := by
  let M := (p ^ k).divisors.filter (1 < ·)
  have hM_img : (divisorCongruenceSet (p ^ k) a).image Prod.snd = M := by
    ext d
    simp only [divisorCongruenceSet_def, Finset.mem_image, Finset.mem_filter, M]
    constructor
    · rintro ⟨_, ⟨d', hd', rfl⟩, rfl⟩
      exact hd'
    · intro hd
      exact ⟨(a d, d), ⟨d, hd, rfl⟩, rfl⟩
  rw [cd_distinct_density_eq_formula (isDistinctCongruenceSet_divisorCongruenceSet (p ^ k) a) hcd,
    hM_img]
  have hM_eq : M = (Finset.Icc 1 k).image (fun i => p ^ i) := by
    ext d
    simp only [M, Finset.mem_filter, Nat.mem_divisors, ne_eq, pow_eq_zero_iff', hp.ne_zero,
      false_and, not_false_eq_true, and_true, Nat.dvd_prime_pow hp, Finset.mem_image,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨i, hik, rfl⟩, hd1⟩
      refine ⟨i, ⟨?_, hik⟩, rfl⟩
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp at hd1
      · exact hpos
    · rintro ⟨i, ⟨hi1, hik⟩, rfl⟩
      exact ⟨⟨i, hik, rfl⟩, Nat.one_lt_pow (by omega) hp.one_lt⟩
  let P_fam := M.powerset.filter (fun I : Finset ℕ =>
    I.Nonempty ∧ ∀ d₁ ∈ I, ∀ d₂ ∈ I, d₁ ≠ d₂ → Nat.Coprime d₁ d₂)
  have hP_singleton : P_fam = M.image singleton := by
    ext I
    simp only [P_fam, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hIM, hIne, hcop⟩
      obtain ⟨d, hdI⟩ := hIne
      refine ⟨d, hIM hdI, ?_⟩
      ext x
      refine ⟨fun hxd => ?_, fun hxI => ?_⟩
      · rw [Finset.mem_singleton] at hxd
        exact hxd ▸ hdI
      · rw [Finset.mem_singleton]
        by_contra hne
        have hcop_xd := hcop x hxI d hdI hne
        have hxM := hIM hxI
        have hdM := hIM hdI
        rw [hM_eq, Finset.mem_image] at hxM hdM
        obtain ⟨i, hi, rfl⟩ := hxM
        obtain ⟨j, hj, rfl⟩ := hdM
        have hi1 := (Finset.mem_Icc.mp hi).1
        have hj1 := (Finset.mem_Icc.mp hj).1
        have hp_dvd : p ∣ Nat.gcd (p ^ i) (p ^ j) :=
          Nat.dvd_gcd (dvd_pow_self p (by omega)) (dvd_pow_self p (by omega))
        rw [hcop_xd] at hp_dvd
        exact hp.not_dvd_one hp_dvd
    · rintro ⟨d, hdM, rfl⟩
      refine ⟨Finset.singleton_subset_iff.mpr hdM, Finset.singleton_nonempty d, ?_⟩
      intro x hx y hy hne
      simp only [Finset.mem_singleton] at hx hy
      exact (hne (hx.trans hy.symm)).elim
  change ∑ I ∈ P_fam, (-1 : ℚ) ^ (I.card - 1) * ∏ d ∈ I, (1 : ℚ) / (d : ℚ) = _
  rw [hP_singleton, Finset.sum_image (fun d₁ _ d₂ _ h => Finset.singleton_injective h)]
  have hsumM :
      ∑ d ∈ M, (-1 : ℚ) ^ (({d} : Finset ℕ).card - 1) *
          ∏ x ∈ ({d} : Finset ℕ), (1 : ℚ) / (x : ℚ) =
        ∑ d ∈ M, (1 : ℚ) / (d : ℚ) := by
    refine Finset.sum_congr rfl fun d _ => by simp
  rw [hsumM, hM_eq, Finset.sum_image]
  · simp only [Nat.cast_pow]
    exact geom_sum_Icc_inv_prime hp k
  · intro i _ j _ heq
    exact Nat.pow_right_injective hp.two_le heq

private theorem prime_dvd_mul_int {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (hdvd : (p : ℤ) ∣ a * b) : (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  have hdvd_nat : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp hdvd
  rcases hp.dvd_mul.mp hdvd_nat with ha | hb
  · exact Or.inl (Int.ofNat_dvd_left.mpr ha)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hb)

private theorem exists_witness_avoid_zero_and_inv {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p ≠ q) :
    ∃ a : ℤ, ¬ ((p : ℤ) ∣ a) ∧ ¬ (a * (q : ℤ) ≡ 1 [ZMOD (p : ℤ)]) := by
  have hnot_dvd_q : ¬ ((p : ℤ) ∣ (q : ℤ)) := by
    intro hdvd
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.ofNat_dvd.mp hdvd))
  have hnot_dvd_one : ¬ ((p : ℤ) ∣ (1 : ℤ)) := by
    intro hdvd
    exact hp.not_dvd_one (Int.ofNat_dvd.mp hdvd)
  by_cases h1 : (1 : ℤ) * (q : ℤ) ≡ 1 [ZMOD (p : ℤ)]
  · refine ⟨2, ?_, ?_⟩
    · intro hdvd2
      have hle : p ≤ 2 := Int.ofNat_le.mp (Int.le_of_dvd (by norm_num) hdvd2)
      omega
    · intro h2
      have hsub : (1 : ℤ) * (q : ℤ) ≡ 0 [ZMOD (p : ℤ)] := by
        have hdiff := h2.sub h1
        have hlhs : (2 : ℤ) * (q : ℤ) - 1 * (q : ℤ) = 1 * (q : ℤ) := by ring
        rw [hlhs, sub_self] at hdiff
        exact hdiff
      rw [one_mul] at hsub
      exact hnot_dvd_q (Int.modEq_zero_iff_dvd.mp hsub)
  · exact ⟨1, hnot_dvd_one, h1⟩

private theorem not_aq_prime_pow_modEq_pred {p q : ℕ} (hp : p.Prime) {a : ℤ}
    (ha : ¬ ((p : ℤ) ∣ a)) (hq : ¬ ((p : ℤ) ∣ (q : ℤ))) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j)
    (hmod : a * (q : ℤ) * ((p ^ (i - 1) : ℕ) : ℤ) ≡ a * (q : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ)
      [ZMOD (Nat.gcd (q * p ^ i) (q * p ^ j) : ℤ)]) : False := by
  have hpi_gcd : ((p ^ i : ℕ) : ℤ) ∣ (Nat.gcd (q * p ^ i) (q * p ^ j) : ℤ) :=
    Int.ofNat_dvd.mpr (Nat.dvd_gcd (dvd_mul_of_dvd_right (dvd_refl _) _)
      (dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (Nat.le_of_lt hij)) _))
  have hmod_pi := hmod.of_dvd hpi_gcd
  have hdvd_j : ((p ^ i : ℕ) : ℤ) ∣ a * (q : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ) :=
    dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega))) _
  have hdvd_diff : ((p ^ i : ℕ) : ℤ) ∣
      a * (q : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ) - a * (q : ℤ) * ((p ^ (i - 1) : ℕ) : ℤ) :=
    Int.modEq_iff_dvd.mp hmod_pi
  have hdvd_i : ((p ^ i : ℕ) : ℤ) ∣ a * (q : ℤ) * ((p ^ (i - 1) : ℕ) : ℤ) := by
    have heq : a * (q : ℤ) * ((p ^ (i - 1) : ℕ) : ℤ) =
        a * (q : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ) -
          (a * (q : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ) - a * (q : ℤ) * ((p ^ (i - 1) : ℕ) : ℤ)) := by
      ring
    rw [heq]
    exact dvd_sub hdvd_j hdvd_diff
  have hpi_split : ((p ^ i : ℕ) : ℤ) = ((p ^ (i - 1) : ℕ) : ℤ) * (p : ℤ) := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
    push_cast
    ring
  rw [hpi_split, mul_comm (a * (q : ℤ))] at hdvd_i
  have hne0 : ((p ^ (i - 1) : ℕ) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
  have hp_dvd : (p : ℤ) ∣ a * (q : ℤ) := (mul_dvd_mul_iff_left hne0).mp hdvd_i
  rcases prime_dvd_mul_int hp hp_dvd with hpa | hpq
  · exact ha hpa
  · exact hq hpq

private theorem not_cross_primePow_modEq {p q : ℕ} (hp : p.Prime) {a : ℤ}
    (ha : ¬ ((p : ℤ) ∣ a)) (hq : ¬ ((p : ℤ) ∣ (q : ℤ)))
    (haq : ¬ (a * (q : ℤ) ≡ 1 [ZMOD (p : ℤ)])) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hmod : ((p ^ (i - 1) : ℕ) : ℤ) ≡ a * (q : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ)
      [ZMOD (Nat.gcd (p ^ i) (q * p ^ j) : ℤ)]) : False := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hpi_gcd : ((p ^ i : ℕ) : ℤ) ∣ (Nat.gcd (p ^ i) (q * p ^ j) : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.dvd_gcd (dvd_refl _)
        (dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (Nat.le_of_lt hij)) _))
    have hmod_pi := hmod.of_dvd hpi_gcd
    have hdvd_j : ((p ^ i : ℕ) : ℤ) ∣ a * (q : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ) :=
      dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega))) _
    have hdvd_iZ : ((p ^ i : ℕ) : ℤ) ∣ ((p ^ (i - 1) : ℕ) : ℤ) := by
      have heq : ((p ^ (i - 1) : ℕ) : ℤ) =
          a * (q : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ) -
            (a * (q : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ) - ((p ^ (i - 1) : ℕ) : ℤ)) := by ring
      rw [heq]
      exact dvd_sub hdvd_j (Int.modEq_iff_dvd.mp hmod_pi)
    have hle : p ^ i ≤ p ^ (i - 1) := Nat.le_of_dvd (pow_pos hp.pos _) (Int.ofNat_dvd.mp hdvd_iZ)
    have hlt : p ^ (i - 1) < p ^ i := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  · have hpi_gcd : ((p ^ i : ℕ) : ℤ) ∣ (Nat.gcd (p ^ i) (q * p ^ i) : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.dvd_gcd (dvd_refl _) (dvd_mul_left _ _))
    have hdvd_diff : ((p ^ i : ℕ) : ℤ) ∣
        a * (q : ℤ) * ((p ^ (i - 1) : ℕ) : ℤ) - ((p ^ (i - 1) : ℕ) : ℤ) :=
      Int.modEq_iff_dvd.mp (hmod.of_dvd hpi_gcd)
    have hpi_split : ((p ^ i : ℕ) : ℤ) = ((p ^ (i - 1) : ℕ) : ℤ) * (p : ℤ) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
      push_cast
      ring
    have hrhs : a * (q : ℤ) * ((p ^ (i - 1) : ℕ) : ℤ) - ((p ^ (i - 1) : ℕ) : ℤ) =
        ((p ^ (i - 1) : ℕ) : ℤ) * (a * (q : ℤ) - 1) := by ring
    rw [hpi_split, hrhs] at hdvd_diff
    have hne0 : ((p ^ (i - 1) : ℕ) : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    have hp_dvd : (p : ℤ) ∣ a * (q : ℤ) - 1 := (mul_dvd_mul_iff_left hne0).mp hdvd_diff
    exact haq (Int.modEq_iff_dvd.mpr hp_dvd).symm
  · have hpj_gcd : ((p ^ j : ℕ) : ℤ) ∣ (Nat.gcd (p ^ i) (q * p ^ j) : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.dvd_gcd (Nat.pow_dvd_pow p (Nat.le_of_lt hji))
        (dvd_mul_left _ _))
    have hmod_pj := hmod.of_dvd hpj_gcd
    have hdvd_i : ((p ^ j : ℕ) : ℤ) ∣ ((p ^ (i - 1) : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega))
    have hdvd_j : ((p ^ j : ℕ) : ℤ) ∣ a * (q : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ) := by
      have heq : a * (q : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ) =
          ((p ^ (i - 1) : ℕ) : ℤ) +
            (a * (q : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ) - ((p ^ (i - 1) : ℕ) : ℤ)) := by ring
      rw [heq]
      exact dvd_add hdvd_i (Int.modEq_iff_dvd.mp hmod_pj)
    have hpj_split : ((p ^ j : ℕ) : ℤ) = ((p ^ (j - 1) : ℕ) : ℤ) * (p : ℤ) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
      push_cast
      ring
    rw [hpj_split, mul_comm (a * (q : ℤ))] at hdvd_j
    have hne0 : ((p ^ (j - 1) : ℕ) : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    have hp_dvd : (p : ℤ) ∣ a * (q : ℤ) := (mul_dvd_mul_iff_left hne0).mp hdvd_j
    rcases prime_dvd_mul_int hp hp_dvd with hpa | hpq
    · exact ha hpa
    · exact hq hpq

private theorem prime_mul_primePow_isNonIntersecting_of_two_lt {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hpq : p ≠ q) :
    IsNonIntersecting (q * p ^ k) := by
  obtain ⟨a, ha, haq⟩ := exists_witness_avoid_zero_and_inv hp hq hp2 hpq
  have hnot_pdvdq : ¬ ((p : ℤ) ∣ (q : ℤ)) := fun h =>
    hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.ofNat_dvd.mp h))
  let res : ℕ → ℤ := fun d =>
    if q ∣ d then (if d = q then 0 else a * (q : ℤ) * ((d / (q * p) : ℕ) : ℤ) + 1)
    else ((d / p : ℕ) : ℤ) + 1
  have hdiv_decomp : ∀ d : ℕ, d ∣ q * p ^ k → 1 < d →
      d = q ∨ (∃ i : ℕ, 1 ≤ i ∧ d = p ^ i) ∨ (∃ j : ℕ, 1 ≤ j ∧ d = q * p ^ j) := by
    intro d hd hd1
    by_cases hqd : q ∣ d
    · obtain ⟨m, rfl⟩ := hqd
      have hm_dvd : m ∣ p ^ k := (mul_dvd_mul_iff_left hq.ne_zero).mp hd
      obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hm_dvd
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · left; simp
      · right; right; exact ⟨j, hj1, rfl⟩
    · have hcop_qd : Nat.Coprime d q := (hq.coprime_iff_not_dvd.mpr hqd).symm
      have hd_dvd : d ∣ p ^ k := hcop_qd.dvd_of_dvd_mul_left hd
      obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd_dvd
      rcases Nat.eq_zero_or_pos i with rfl | hi1
      · simp at hd1
      · right; left; exact ⟨i, hi1, rfl⟩
  have hres_q : res q = 0 := by simp [res]
  have hres_pi : ∀ i : ℕ, 1 ≤ i → res (p ^ i) = ((p ^ (i - 1) : ℕ) : ℤ) + 1 := by
    intro i hi
    have hnotq : ¬ (q ∣ p ^ i) := fun h =>
      hpq.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))
    have hdiv : p ^ i / p = p ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
      exact Nat.mul_div_cancel _ hp.pos
    simp only [res, hnotq, ↓reduceIte]
    rw [hdiv]
  have hres_qpi : ∀ j : ℕ, 1 ≤ j →
      res (q * p ^ j) = a * (q : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ) + 1 := by
    intro j hj
    have hqd : q ∣ q * p ^ j := dvd_mul_right _ _
    have hne_q : q * p ^ j ≠ q := by
      have h1 : 1 < p ^ j := Nat.one_lt_pow (by omega) hp.one_lt
      nlinarith [hq.pos]
    have hdiv : (q * p ^ j) / (q * p) = p ^ (j - 1) := by
      have heq : q * p ^ j = p ^ (j - 1) * (q * p) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
        ring
      rw [heq]
      exact Nat.mul_div_cancel _ (mul_pos hq.pos hp.pos)
    simp only [res, hqd, hne_q, ↓reduceIte]
    rw [hdiv]
  have hq_not_qpi : ∀ j : ℕ, 1 ≤ j →
      ¬ (0 ≡ a * (q : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ) + 1
        [ZMOD (Nat.gcd q (q * p ^ j) : ℤ)]) := by
    intro j _ hmod
    have hq_gcd : (q : ℤ) ∣ (Nat.gcd q (q * p ^ j) : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.dvd_gcd (dvd_refl _) (dvd_mul_right _ _))
    have hdvd1 : (q : ℤ) ∣ a * (q : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ) + 1 - 0 :=
      Int.modEq_iff_dvd.mp (hmod.of_dvd hq_gcd)
    have hdvd_term : (q : ℤ) ∣ a * (q : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ) := by
      rw [mul_comm a (q : ℤ), mul_assoc]
      exact dvd_mul_right _ _
    have hdvd_one : (q : ℤ) ∣ (1 : ℤ) := by
      have heq : (1 : ℤ) = (a * (q : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ) + 1 - 0) -
          a * (q : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ) := by ring
      rw [heq]
      exact dvd_sub hdvd1 hdvd_term
    exact hq.not_dvd_one (Int.ofNat_dvd.mp hdvd_one)
  have hcop0 : Nat.Coprime q p :=
    hq.coprime_iff_not_dvd.mpr fun h =>
      hpq.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  refine ⟨res, ?_, ?_⟩
  · intro c hc
    exact Nat.zero_lt_of_lt (mem_divisorCongruenceSet.mp hc).2.1
  · intro c₁ hc₁ c₂ hc₂ hne hov
    obtain ⟨hd₁_mem, hd₁_gt1, hc₁_a⟩ := mem_divisorCongruenceSet.mp hc₁
    obtain ⟨hd₂_mem, hd₂_gt1, hc₂_a⟩ := mem_divisorCongruenceSet.mp hc₂
    have hmod := (overlaps_iff_modEq_gcd (Nat.zero_lt_of_lt hd₁_gt1)
      (Nat.zero_lt_of_lt hd₂_gt1)).mp hov
    rw [hc₁_a, hc₂_a] at hmod
    rcases hdiv_decomp c₁.2 (Nat.dvd_of_mem_divisors hd₁_mem) hd₁_gt1 with
      hc1_eq | ⟨i, hi1, hc1_eq⟩ | ⟨j, hj1, hc1_eq⟩
    · rcases hdiv_decomp c₂.2 (Nat.dvd_of_mem_divisors hd₂_mem) hd₂_gt1 with
        hc2_eq | ⟨i₂, hi₂, hc2_eq⟩ | ⟨j₂, hj₂, hc2_eq⟩
      · exfalso; apply hne; ext <;> simp [hc₁_a, hc₂_a, hc1_eq, hc2_eq]
      · rw [hc1_eq, hc2_eq]
        exact hcop0.pow_right i₂
      · exfalso
        rw [hc1_eq, hc2_eq, hres_q, hres_qpi j₂ hj₂] at hmod
        exact hq_not_qpi j₂ hj₂ hmod
    · rcases hdiv_decomp c₂.2 (Nat.dvd_of_mem_divisors hd₂_mem) hd₂_gt1 with
        hc2_eq | ⟨i₂, hi₂, hc2_eq⟩ | ⟨j₂, hj₂, hc2_eq⟩
      · rw [hc1_eq, hc2_eq]
        exact (hcop0.pow_right i).symm
      · exfalso
        have hij_ne : i ≠ i₂ := by
          intro hij
          apply hne
          ext <;> simp [hc₁_a, hc₂_a, hc1_eq, hc2_eq, hij]
        rw [hc1_eq, hc2_eq, hres_pi i hi1, hres_pi i₂ hi₂] at hmod
        have hmod' := hmod.sub_right 1
        simp only [add_sub_cancel_right] at hmod'
        rcases lt_or_gt_of_ne hij_ne with hlt | hgt
        · exact not_prime_pow_modEq_pred hp hi1 hlt hmod'
        · rw [Nat.gcd_comm] at hmod'
          exact not_prime_pow_modEq_pred hp hi₂ hgt hmod'.symm
      · exfalso
        rw [hc1_eq, hc2_eq, hres_pi i hi1, hres_qpi j₂ hj₂] at hmod
        have hmod' := hmod.sub_right 1
        simp only [add_sub_cancel_right] at hmod'
        exact not_cross_primePow_modEq hp ha hnot_pdvdq haq hi1 hj₂ hmod'
    · rcases hdiv_decomp c₂.2 (Nat.dvd_of_mem_divisors hd₂_mem) hd₂_gt1 with
        hc2_eq | ⟨i₂, hi₂, hc2_eq⟩ | ⟨j₂, hj₂, hc2_eq⟩
      · exfalso
        rw [hc1_eq, hc2_eq, hres_qpi j hj1, hres_q] at hmod
        rw [Nat.gcd_comm] at hmod
        exact hq_not_qpi j hj1 hmod.symm
      · exfalso
        rw [hc1_eq, hc2_eq, hres_qpi j hj1, hres_pi i₂ hi₂] at hmod
        rw [Nat.gcd_comm] at hmod
        have hmod' := hmod.symm.sub_right 1
        simp only [add_sub_cancel_right] at hmod'
        exact not_cross_primePow_modEq hp ha hnot_pdvdq haq hi₂ hj1 hmod'
      · exfalso
        have hjj_ne : j ≠ j₂ := by
          intro hjj
          apply hne
          ext <;> simp [hc₁_a, hc₂_a, hc1_eq, hc2_eq, hjj]
        rw [hc1_eq, hc2_eq, hres_qpi j hj1, hres_qpi j₂ hj₂] at hmod
        have hmod' := hmod.sub_right 1
        simp only [add_sub_cancel_right] at hmod'
        rcases lt_or_gt_of_ne hjj_ne with hlt | hgt
        · exact not_aq_prime_pow_modEq_pred hp ha hnot_pdvdq hj1 hlt hmod'
        · rw [Nat.gcd_comm] at hmod'
          exact not_aq_prime_pow_modEq_pred hp ha hnot_pdvdq hj₂ hgt hmod'.symm

/-- For distinct primes `p, q` and `k ≥ 1`, `n = q p^k` is non-intersecting if and only if
`k = 1` or `p > 2`. -/
theorem prime_mul_primePow_isNonIntersecting_iff {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hk : 1 ≤ k) :
    IsNonIntersecting (q * p ^ k) ↔ k = 1 ∨ 2 < p := by
  constructor
  · intro hni
    by_contra hnot
    have hp2_le : 2 ≤ p := hp.two_le
    have hp_eq2 : p = 2 := by omega
    have hk2 : 2 ≤ k := by omega
    subst hp_eq2
    have hn1 : 1 < q * 2 ^ k := by
      have h2k : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
      nlinarith [hq.two_le]
    have hlt := nonIntersecting_div_minFac_primeFactors_lt hn1 hni
    have hmin2 : (q * 2 ^ k).minFac = 2 := by
      apply le_antisymm
      · exact Nat.minFac_le_of_dvd (le_refl 2)
          (dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _)
      · exact (Nat.minFac_prime (by omega)).two_le
    rw [hmin2] at hlt
    have hdiv2 : q * 2 ^ k / 2 = q * 2 ^ (k - 1) := by
      have heq : q * 2 ^ k = q * 2 ^ (k - 1) * 2 := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      rw [heq]
      exact Nat.mul_div_cancel _ (by norm_num)
    rw [hdiv2] at hlt
    have hq_mem : q ∈ (q * 2 ^ (k - 1)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_right _ _,
        mul_ne_zero hq.ne_zero (pow_ne_zero _ (by norm_num))⟩
    have h2_mem : 2 ∈ (q * 2 ^ (k - 1)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
        dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _,
        mul_ne_zero hq.ne_zero (pow_ne_zero _ (by norm_num))⟩
    have hsub : ({2, q} : Finset ℕ) ⊆ (q * 2 ^ (k - 1)).primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h2_mem
      · exact hq_mem
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hpq] at hcard
    omega
  · rintro (rfl | hp2)
    · by_cases hp2' : 2 < p
      · exact prime_mul_primePow_isNonIntersecting_of_two_lt hp hq hp2' hpq
      · have hp_eq2 : p = 2 := by have := hp.two_le; omega
        subst hp_eq2
        have hq2 : 2 < q := by have := hq.two_le; omega
        have heq : q * 2 ^ 1 = 2 * q ^ 1 := by ring
        rw [heq]
        exact prime_mul_primePow_isNonIntersecting_of_two_lt hq Nat.prime_two hq2 hpq.symm
    · exact prime_mul_primePow_isNonIntersecting_of_two_lt hp hq hp2 hpq

/-- For distinct primes `p, q`, `k ≥ 1`, and any coprime-disjoint congruence set of `n = q p^k`,
the density of integers covered by the set is `(p^k - 1) / (p^k (p - 1)) + 1 / q`. -/
theorem prime_mul_primePow_cd_density {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (_hk : 1 ≤ k) {a : ℕ → ℤ}
    (hcd : IsCoprimeDisjoint (divisorCongruenceSet (q * p ^ k) a)) :
    density (divisorCongruenceSet (q * p ^ k) a) =
      ((p : ℚ) ^ k - 1) / ((p : ℚ) ^ k * ((p : ℚ) - 1)) + 1 / (q : ℚ) := by
  let n := q * p ^ k
  have hn0 : n ≠ 0 := mul_ne_zero hq.ne_zero (pow_ne_zero k hp.ne_zero)
  let M := n.divisors.filter (1 < ·)
  have hM_img : (divisorCongruenceSet n a).image Prod.snd = M := by
    ext d
    simp only [divisorCongruenceSet_def, Finset.mem_image, Finset.mem_filter, M]
    constructor
    · rintro ⟨_, ⟨d', hd', rfl⟩, rfl⟩
      exact hd'
    · intro hd
      exact ⟨(a d, d), ⟨d, hd, rfl⟩, rfl⟩
  rw [cd_distinct_density_eq_formula (isDistinctCongruenceSet_divisorCongruenceSet n a) hcd,
    hM_img]
  have hM_eq :
      M = insert q ((Finset.Icc 1 k).image (fun i => p ^ i) ∪
        (Finset.Icc 1 k).image (fun i => q * p ^ i)) := by
    ext d
    simp only [M, n, Finset.mem_filter, Nat.mem_divisors,
      Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd_dvd, _⟩, hd1⟩
      by_cases hqd : q ∣ d
      · obtain ⟨m, rfl⟩ := hqd
        have hm_dvd : m ∣ p ^ k := (mul_dvd_mul_iff_left hq.ne_zero).mp hd_dvd
        obtain ⟨i, hik, rfl⟩ := (Nat.dvd_prime_pow hp).mp hm_dvd
        rcases Nat.eq_zero_or_pos i with rfl | hi1
        · left; simp
        · right; right; exact ⟨i, ⟨hi1, hik⟩, rfl⟩
      · have hcop_qd : Nat.Coprime d q := (hq.coprime_iff_not_dvd.mpr hqd).symm
        have hd_dvd' : d ∣ p ^ k := hcop_qd.dvd_of_dvd_mul_left hd_dvd
        obtain ⟨i, hik, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd_dvd'
        rcases Nat.eq_zero_or_pos i with rfl | hi1
        · simp at hd1
        · right; left; exact ⟨i, ⟨hi1, hik⟩, rfl⟩
    · rintro (rfl | ⟨i, ⟨hi1, hik⟩, rfl⟩ | ⟨i, ⟨hi1, hik⟩, rfl⟩)
      · exact ⟨⟨dvd_mul_right _ _, hn0⟩, hq.one_lt⟩
      · exact ⟨⟨dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hik) _, hn0⟩,
          Nat.one_lt_pow (by omega) hp.one_lt⟩
      · refine ⟨⟨mul_dvd_mul_left q (Nat.pow_dvd_pow p hik), hn0⟩, ?_⟩
        have h1 : 1 < p ^ i := Nat.one_lt_pow (by omega) hp.one_lt
        nlinarith [hq.pos]
  have hpi_ne_q : ∀ i ∈ Finset.Icc 1 k, p ^ i ≠ q := by
    intro i hi heq
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hp_dvd : p ∣ q := heq ▸ dvd_pow_self p (by omega)
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hp_dvd)
  have hqpi_ne_q : ∀ i ∈ Finset.Icc 1 k, q * p ^ i ≠ q := by
    intro i hi heq
    have hi1 := (Finset.mem_Icc.mp hi).1
    have h1 : 1 < p ^ i := Nat.one_lt_pow (by omega) hp.one_lt
    nlinarith [hq.pos]
  have hdisj_sets :
      Disjoint ((Finset.Icc 1 k).image (fun i => p ^ i))
        ((Finset.Icc 1 k).image (fun i => q * p ^ i)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨i, _, rfl⟩ := hx1
    obtain ⟨j, _, heq⟩ := hx2
    have hq_dvd : q ∣ p ^ i := heq ▸ dvd_mul_right _ _
    exact hpq.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq_dvd))
  let P_fam := M.powerset.filter (fun I : Finset ℕ =>
    I.Nonempty ∧ ∀ d₁ ∈ I, ∀ d₂ ∈ I, d₁ ≠ d₂ → Nat.Coprime d₁ d₂)
  have hcard_le2 : ∀ I ∈ P_fam, I.card = 1 ∨ I.card = 2 := by
    intro I hI
    rw [Finset.mem_filter, Finset.mem_powerset] at hI
    rcases hI with ⟨hIM, hIne, hcop⟩
    have hcard_pos : 1 ≤ I.card := Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr hIne)
    by_contra hgt2
    have h3 : 3 ≤ I.card := by omega
    obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq h3
    have hS_cop : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y :=
      fun x hx y hy hne => hcop x (hSI hx) y (hSI hy) hne
    have hp_le1 : (S.filter (fun x => p ∣ x)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      by_contra hne
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have hg : p ∣ Nat.gcd x y := Nat.dvd_gcd hx'.2 hy'.2
      rw [hS_cop x hx'.1 y hy'.1 hne] at hg
      exact hp.not_dvd_one hg
    have hq_le1 : (S.filter (fun x => q ∣ x)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      by_contra hne
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have hg : q ∣ Nat.gcd x y := Nat.dvd_gcd hx'.2 hy'.2
      rw [hS_cop x hx'.1 y hy'.1 hne] at hg
      exact hq.not_dvd_one hg
    have hScov : S ⊆ S.filter (fun x => p ∣ x) ∪ S.filter (fun x => q ∣ x) := by
      intro x hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      have hxM := hIM (hSI hx)
      rw [hM_eq, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hxM
      rcases hxM with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact Or.inr ⟨hx, dvd_refl _⟩
      · have hi1 := (Finset.mem_Icc.mp hi).1
        exact Or.inl ⟨hx, dvd_pow_self p (by omega)⟩
      · exact Or.inr ⟨hx, dvd_mul_right _ _⟩
    have hle2 := le_trans (Finset.card_le_card hScov)
      (Finset.card_union_le (S.filter (fun x => p ∣ x)) (S.filter (fun x => q ∣ x)))
    omega
  have hpart : P_fam = P_fam.filter (fun I => I.card = 1) ∪ P_fam.filter (fun I => I.card = 2) := by
    ext I
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hI => (hcard_le2 I hI).imp (fun h1 => ⟨hI, h1⟩) (fun h2 => ⟨hI, h2⟩),
      fun h => h.elim And.left And.left⟩
  have hdisj12 :
      Disjoint (P_fam.filter (fun I => I.card = 1)) (P_fam.filter (fun I => I.card = 2)) := by
    rw [Finset.disjoint_left]
    intro I h1 h2
    have hc1 := (Finset.mem_filter.mp h1).2
    have hc2 := (Finset.mem_filter.mp h2).2
    omega
  change ∑ I ∈ P_fam, (-1 : ℚ) ^ (I.card - 1) * ∏ d ∈ I, (1 : ℚ) / (d : ℚ) = _
  rw [hpart, Finset.sum_union hdisj12]
  have hP1 : P_fam.filter (fun I => I.card = 1) = M.image singleton := by
    ext I
    simp only [P_fam, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨⟨hIM, _, _⟩, hc1⟩
      obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hc1
      exact ⟨d, hIM (Finset.mem_singleton_self d), rfl⟩
    · rintro ⟨d, hdM, rfl⟩
      refine ⟨⟨Finset.singleton_subset_iff.mpr hdM, Finset.singleton_nonempty d, ?_⟩,
        Finset.card_singleton d⟩
      intro x hx y hy hne
      simp only [Finset.mem_singleton] at hx hy
      exact (hne (hx.trans hy.symm)).elim
  have hcop0 : Nat.Coprime q p :=
    hq.coprime_iff_not_dvd.mpr fun h =>
      hpq.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  have hP2 :
      P_fam.filter (fun I => I.card = 2) =
        (Finset.Icc 1 k).image (fun i => ({q, p ^ i} : Finset ℕ)) := by
    ext I
    simp only [P_fam, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨⟨hIM, _, hcop⟩, hc2⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
      have hcop_xy := hcop x (Finset.mem_insert_self x {y}) y
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) hxy
      have hxM := hIM (Finset.mem_insert_self x {y})
      have hyM := hIM (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      rw [hM_eq, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hxM hyM
      rcases hxM with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · rcases hyM with hy_eq | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · exact (hxy hy_eq.symm).elim
        · exact ⟨j, hj, rfl⟩
        · exfalso
          have hg : x ∣ Nat.gcd x (x * p ^ j) := Nat.dvd_gcd (dvd_refl _) (dvd_mul_right _ _)
          rw [hcop_xy] at hg
          exact hq.not_dvd_one hg
      · rcases hyM with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · exact ⟨i, hi, (Finset.pair_comm (p ^ i) y).symm⟩
        · exfalso
          have hi1 := (Finset.mem_Icc.mp hi).1
          have hj1 := (Finset.mem_Icc.mp hj).1
          have hg : p ∣ Nat.gcd (p ^ i) (p ^ j) :=
            Nat.dvd_gcd (dvd_pow_self p (by omega)) (dvd_pow_self p (by omega))
          rw [hcop_xy] at hg
          exact hp.not_dvd_one hg
        · exfalso
          have hi1 := (Finset.mem_Icc.mp hi).1
          have hj1 := (Finset.mem_Icc.mp hj).1
          have hg : p ∣ Nat.gcd (p ^ i) (q * p ^ j) :=
            Nat.dvd_gcd (dvd_pow_self p (by omega))
              (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)
          rw [hcop_xy] at hg
          exact hp.not_dvd_one hg
      · exfalso
        rcases hyM with hy_eq | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · rw [hy_eq] at hcop_xy
          have hg : q ∣ Nat.gcd (q * p ^ i) q := Nat.dvd_gcd (dvd_mul_right _ _) (dvd_refl _)
          rw [hcop_xy] at hg
          exact hq.not_dvd_one hg
        · have hi1 := (Finset.mem_Icc.mp hi).1
          have hj1 := (Finset.mem_Icc.mp hj).1
          have hg : p ∣ Nat.gcd (q * p ^ i) (p ^ j) :=
            Nat.dvd_gcd (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)
              (dvd_pow_self p (by omega))
          rw [hcop_xy] at hg
          exact hp.not_dvd_one hg
        · have hg : q ∣ Nat.gcd (q * p ^ i) (q * p ^ j) :=
            Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _)
          rw [hcop_xy] at hg
          exact hq.not_dvd_one hg
    · rintro ⟨i, hi, rfl⟩
      have hne_qp : q ≠ p ^ i := (hpi_ne_q i hi).symm
      have hcop_qp : Nat.Coprime q (p ^ i) := hcop0.pow_right i
      refine ⟨⟨?_, Finset.insert_nonempty _ _, ?_⟩, Finset.card_pair hne_qp⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [hM_eq, Finset.mem_insert, Finset.mem_union]
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
      · intro x hx y hy hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hne rfl).elim
        · exact hcop_qp
        · exact hcop_qp.symm
        · exact (hne rfl).elim
  have hsum1 :
      ∑ I ∈ P_fam.filter (fun I => I.card = 1),
          (-1 : ℚ) ^ (I.card - 1) * ∏ d ∈ I, (1 : ℚ) / (d : ℚ) =
        ∑ d ∈ M, (1 : ℚ) / (d : ℚ) := by
    rw [hP1, Finset.sum_image (fun d₁ _ d₂ _ h => Finset.singleton_injective h)]
    refine Finset.sum_congr rfl fun d _ => by simp
  have hsum2 :
      ∑ I ∈ P_fam.filter (fun I => I.card = 2),
          (-1 : ℚ) ^ (I.card - 1) * ∏ d ∈ I, (1 : ℚ) / (d : ℚ) =
        - ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / ((q * p ^ i : ℕ) : ℚ) := by
    rw [hP2, Finset.sum_image]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne_qp : q ≠ p ^ i := (hpi_ne_q i hi).symm
      rw [Finset.card_pair hne_qp, Finset.prod_pair hne_qp]
      push_cast
      norm_num
      ring
    · intro i hi j hj heq
      change ({q, p ^ i} : Finset ℕ) = ({q, p ^ j} : Finset ℕ) at heq
      have hpi_mem : p ^ i ∈ ({q, p ^ j} : Finset ℕ) := by
        rw [← heq]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpi_mem
      rcases hpi_mem with hq_eq | hp_eq
      · exact (hpi_ne_q i hi hq_eq).elim
      · exact Nat.pow_right_injective hp.two_le hp_eq
  have hsumM :
      ∑ d ∈ M, (1 : ℚ) / (d : ℚ) =
        1 / (q : ℚ) + ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / ((p ^ i : ℕ) : ℚ) +
          ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / ((q * p ^ i : ℕ) : ℚ) := by
    rw [hM_eq, Finset.sum_insert, Finset.sum_union hdisj_sets, Finset.sum_image, Finset.sum_image]
    · ring
    · intro i _ j _ heq
      exact Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_left hq.pos heq)
    · intro i _ j _ heq
      exact Nat.pow_right_injective hp.two_le heq
    · simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨fun i hi => hpi_ne_q i hi, fun i hi => hqpi_ne_q i hi⟩
  rw [hsum1, hsum2, hsumM]
  simp only [Nat.cast_pow]
  rw [geom_sum_Icc_inv_prime hp k]
  ring

/-- Substituting the divisors `> 1` of `20` into the alternating sum formula gives
`19 / 20 < 1`. -/
theorem twenty_cdDensityFormula :
    cdDensityFormula ((20 : ℕ).divisors.filter (1 < ·)) = 19 / 20 := by
  have hdiv : (20 : ℕ).divisors.filter (1 < ·) = {2, 4, 5, 10, 20} := by decide
  rw [hdiv]
  have hfam :
      (({2, 4, 5, 10, 20} : Finset ℕ).powerset.filter (fun I : Finset ℕ =>
          I.Nonempty ∧ ∀ d₁ ∈ I, ∀ d₂ ∈ I, d₁ ≠ d₂ → Nat.Coprime d₁ d₂)) =
        {{2}, {4}, {5}, {10}, {20}, {2, 5}, {4, 5}} := by
    have hcheck :
        ∀ J ∈ ({2, 4, 5, 10, 20} : Finset ℕ).powerset,
          (J.Nonempty ∧ ∀ d₁ ∈ J, ∀ d₂ ∈ J, d₁ ≠ d₂ → Nat.Coprime d₁ d₂) ↔
            J ∈ ({{2}, {4}, {5}, {10}, {20}, {2, 5}, {4, 5}} : Finset (Finset ℕ)) := by
      decide
    ext I
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hpow, hprop⟩
      exact (hcheck I hpow).mp hprop
    · intro hmem
      have hpow : I ∈ ({2, 4, 5, 10, 20} : Finset ℕ).powerset := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact ⟨hpow, (hcheck I hpow).mpr hmem⟩
  rw [cdDensityFormula_def, hfam,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.prod_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)), Finset.prod_singleton,
    Finset.card_insert_of_notMem (by decide : (2 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.card_insert_of_notMem (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.card_singleton]
  norm_num

/-- Although `cdDensityFormula` for `n = 20` is `19 / 20 < 1`, `20` is not non-intersecting
because `20 / 2 = 10` has `2` prime factors (`≥ 2`). -/
theorem twenty_not_isNonIntersecting : ¬ IsNonIntersecting 20 := by
  intro hni
  have hlt := nonIntersecting_div_minFac_primeFactors_lt (by norm_num : 1 < 20) hni
  have hmin : (20 : ℕ).minFac = 2 := by decide
  have hpf10 : (20 / 2).primeFactors = {2, 5} := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      have hle : p ≤ 10 := Nat.le_of_dvd (by norm_num) hdvd
      interval_cases p <;>
        first | exact absurd hp (by decide) | exact absurd hdvd (by decide) | decide
    · rintro (rfl | rfl) <;> decide
  rw [hmin, hpf10] at hlt
  simp at hlt

/-- Adenwalla's conjecture characterizing non-intersecting integers: if `p` is the smallest prime
dividing `n` and `n / p` has fewer than `p` distinct prime divisors, then `n` is
non-intersecting. -/
def AdenwallaConjecture : Prop :=
  ∀ n : ℕ, 1 < n → (n / n.minFac).primeFactors.card < n.minFac → IsNonIntersecting n

theorem adenwallaConjecture_def :
    AdenwallaConjecture ↔
      ∀ n : ℕ, 1 < n → (n / n.minFac).primeFactors.card < n.minFac → IsNonIntersecting n :=
  Iff.rfl

/-- In any coprime-disjoint distinct congruence set `A`, for every integer `m > 1`, at most `m`
congruences in `A` can have pairwise modulus gcd equal to `m`. -/
theorem cd_pairwise_gcd_card_le {A : Finset (ℤ × ℕ)} (hcd : IsCoprimeDisjoint A)
    (hdist : IsDistinctCongruenceSet A) {S : Finset (ℤ × ℕ)} (hSA : S ⊆ A) {m : ℕ} (hm1 : 1 < m)
    (hgcd : ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → Nat.gcd c₁.2 c₂.2 = m) :
    S.card ≤ m := by
  have hm_pos : 0 < m := Nat.zero_lt_of_lt hm1
  have hmZ_pos : (0 : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr hm_pos
  let f : ℤ × ℕ → ℕ := fun c => (c.1 % (m : ℤ)).toNat
  have hmaps : Set.MapsTo f (S : Set (ℤ × ℕ)) (Finset.range m : Set ℕ) := by
    intro c _
    rw [Finset.mem_coe, Finset.mem_range]
    exact Int.ofNat_lt.mp (by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ_pos.ne')]
      exact Int.emod_lt_of_pos _ hmZ_pos)
  have hinj : Set.InjOn f (S : Set (ℤ × ℕ)) := by
    intro c₁ hc₁ c₂ hc₂ hfeq
    by_contra hne
    have hmod_m : c₁.1 ≡ c₂.1 [ZMOD (m : ℤ)] := by
      have h1 := Int.toNat_of_nonneg (Int.emod_nonneg c₁.1 hmZ_pos.ne')
      have h2 := Int.toNat_of_nonneg (Int.emod_nonneg c₂.1 hmZ_pos.ne')
      have hcast : ((f c₁ : ℕ) : ℤ) = ((f c₂ : ℕ) : ℤ) := congrArg Nat.cast hfeq
      dsimp [f] at hcast
      rw [h1, h2] at hcast
      exact hcast
    have hg_eq : Nat.gcd c₁.2 c₂.2 = m := hgcd c₁ hc₁ c₂ hc₂ hne
    have hov : Overlaps c₁ c₂ := by
      rw [overlaps_iff_modEq_gcd (Nat.zero_lt_of_lt (hdist.1 c₁ (hSA hc₁)))
        (Nat.zero_lt_of_lt (hdist.1 c₂ (hSA hc₂))), hg_eq]
      exact hmod_m
    have hcop := hcd.2 c₁ (hSA hc₁) c₂ (hSA hc₂) hne hov
    rw [Nat.Coprime, hg_eq] at hcop
    omega
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  rwa [Finset.card_range] at hle

/-- Stijn Cambie's modulus set `{3, 6, 12, 18, 30, 42}`. -/
def cambieModuli : Finset ℕ :=
  {3, 6, 12, 18, 30, 42}

private lemma cambieModuli_gcd_mem {d₁ d₂ : ℕ} (h1 : d₁ ∈ cambieModuli) (h2 : d₂ ∈ cambieModuli)
    (hne : d₁ ≠ d₂) : Nat.gcd d₁ d₂ = 3 ∨ Nat.gcd d₁ d₂ = 6 := by
  simp only [cambieModuli, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | decide

private lemma cambieModuli_not_three_gcd_three {d₁ d₂ d₃ : ℕ}
    (h1 : d₁ ∈ cambieModuli) (h2 : d₂ ∈ cambieModuli) (h3 : d₃ ∈ cambieModuli)
    (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h23 : d₂ ≠ d₃)
    (hg12 : Nat.gcd d₁ d₂ = 3) (hg13 : Nat.gcd d₁ d₃ = 3) (hg23 : Nat.gcd d₂ d₃ = 3) :
    False := by
  simp only [cambieModuli, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact (h12 rfl).elim | exact (h13 rfl).elim | exact (h23 rfl).elim | contradiction

/-- Every subset `T ⊆ {3, 6, 12, 18, 30, 42}` whose elements have pairwise gcd `m > 1` has
cardinality at most `m`. -/
theorem cambieModuli_pairwise_gcd_card_le {T : Finset ℕ} (hT : T ⊆ cambieModuli) {m : ℕ}
    (hm1 : 1 < m) (hgcd : ∀ d₁ ∈ T, ∀ d₂ ∈ T, d₁ ≠ d₂ → Nat.gcd d₁ d₂ = m) :
    T.card ≤ m := by
  by_cases hT2 : 2 ≤ T.card
  · obtain ⟨d₁, hd₁, d₂, hd₂, hne⟩ := Finset.one_lt_card.mp hT2
    have hg := hgcd d₁ hd₁ d₂ hd₂ hne
    have hm36 : m = 3 ∨ m = 6 := by
      rw [← hg]
      exact cambieModuli_gcd_mem (hT hd₁) (hT hd₂) hne
    rcases hm36 with rfl | rfl
    · by_contra hgt3
      have h3 : 2 < T.card := by omega
      obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23⟩ := Finset.two_lt_card.mp h3
      exact cambieModuli_not_three_gcd_three (hT hx₁) (hT hx₂) (hT hx₃) h12 h13 h23
        (hgcd x₁ hx₁ x₂ hx₂ h12) (hgcd x₁ hx₁ x₃ hx₃ h13) (hgcd x₂ hx₂ x₃ hx₃ h23)
    · have hle6 : T.card ≤ cambieModuli.card := Finset.card_le_card hT
      have hc6 : cambieModuli.card = 6 := by decide
      omega
  · omega

private lemma not_five_distinct_mod6_avoiding_mod3 {r₃ r₆ r₁₂ r₁₈ r₃₀ r₄₂ : ℤ}
    (h03 : 0 ≤ r₃ ∧ r₃ < 3)
    (h6 : 0 ≤ r₆ ∧ r₆ < 6 ∧ r₆ % 3 ≠ r₃)
    (h12 : 0 ≤ r₁₂ ∧ r₁₂ < 6 ∧ r₁₂ % 3 ≠ r₃)
    (h18 : 0 ≤ r₁₈ ∧ r₁₈ < 6 ∧ r₁₈ % 3 ≠ r₃)
    (h30 : 0 ≤ r₃₀ ∧ r₃₀ < 6 ∧ r₃₀ % 3 ≠ r₃)
    (h42 : 0 ≤ r₄₂ ∧ r₄₂ < 6 ∧ r₄₂ % 3 ≠ r₃)
    (h6_12 : r₆ ≠ r₁₂) (h6_18 : r₆ ≠ r₁₈) (h6_30 : r₆ ≠ r₃₀) (h6_42 : r₆ ≠ r₄₂)
    (h12_18 : r₁₂ ≠ r₁₈) (h12_30 : r₁₂ ≠ r₃₀) (h12_42 : r₁₂ ≠ r₄₂)
    (h18_30 : r₁₈ ≠ r₃₀) (h18_42 : r₁₈ ≠ r₄₂) (h30_42 : r₃₀ ≠ r₄₂) : False := by
  let S : Finset ℤ := {r₆, r₁₂, r₁₈, r₃₀, r₄₂}
  let A : Finset ℤ :=
    {(r₃ + 1) % 3, (r₃ + 2) % 3, (r₃ + 1) % 3 + 3, (r₃ + 2) % 3 + 3}
  have hmem : ∀ r : ℤ, 0 ≤ r → r < 6 → r % 3 ≠ r₃ → r ∈ A := by
    intro r hr0 hr6 hr3
    simp only [A, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hsub : S ⊆ A := by
    intro r hr
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hmem r h6.1 h6.2.1 h6.2.2
    · exact hmem r h12.1 h12.2.1 h12.2.2
    · exact hmem r h18.1 h18.2.1 h18.2.2
    · exact hmem r h30.1 h30.2.1 h30.2.2
    · exact hmem r h42.1 h42.2.1 h42.2.2
  have hScard : S.card = 5 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [h6_12, h6_18, h6_30, h6_42, h12_18, h12_30, h12_42, h18_30, h18_42, h30_42]
  have hAcard : A.card ≤ 4 := by
    dsimp [A]
    exact le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))))
  have hle := Finset.card_le_card hsub
  omega

/-- `{3, 6, 12, 18, 30, 42}` is not the modulus set of any coprime-disjoint congruence set,
showing that the pairwise-gcd bound is not sufficient. -/
theorem cambieModuli_not_realizable_cd :
    ¬ ∃ A : Finset (ℤ × ℕ), IsCoprimeDisjoint A ∧ A.image Prod.snd = cambieModuli := by
  rintro ⟨A, hcd, hA_img⟩
  have hex : ∀ d ∈ cambieModuli, ∃ a : ℤ, (a, d) ∈ A := by
    intro d hd
    rw [← hA_img, Finset.mem_image] at hd
    obtain ⟨c, hcA, rfl⟩ := hd
    exact ⟨c.1, hcA⟩
  obtain ⟨a₃, hc₃⟩ := hex 3 (by simp [cambieModuli])
  obtain ⟨a₆, hc₆⟩ := hex 6 (by simp [cambieModuli])
  obtain ⟨a₁₂, hc₁₂⟩ := hex 12 (by simp [cambieModuli])
  obtain ⟨a₁₈, hc₁₈⟩ := hex 18 (by simp [cambieModuli])
  obtain ⟨a₃₀, hc₃₀⟩ := hex 30 (by simp [cambieModuli])
  obtain ⟨a₄₂, hc₄₂⟩ := hex 42 (by simp [cambieModuli])
  have hnot_mod3 : ∀ {a : ℤ} {d : ℕ}, (a, d) ∈ A → d ≠ 3 → Nat.gcd 3 d = 3 → a % 3 ≠ a₃ % 3 := by
    intro a d hcd_mem hd_ne3 hg heq
    have hne : (a₃, 3) ≠ (a, d) := fun h => hd_ne3 (congrArg Prod.snd h).symm
    have hov : Overlaps (a₃, 3) (a, d) := by
      rw [overlaps_iff_modEq_gcd (by norm_num) (hcd.1 (a, d) hcd_mem), hg]
      exact heq.symm
    have hcop := hcd.2 (a₃, 3) hc₃ (a, d) hcd_mem hne hov
    rw [Nat.Coprime, hg] at hcop
    omega
  have hnot_mod6 : ∀ {a₁ a₂ : ℤ} {d₁ d₂ : ℕ}, (a₁, d₁) ∈ A → (a₂, d₂) ∈ A →
      d₁ ≠ d₂ → Nat.gcd d₁ d₂ = 6 → a₁ % 6 ≠ a₂ % 6 := by
    intro a₁ a₂ d₁ d₂ h1 h2 hd_ne hg heq
    have hne : (a₁, d₁) ≠ (a₂, d₂) := fun h => hd_ne (congrArg Prod.snd h)
    have hov : Overlaps (a₁, d₁) (a₂, d₂) := by
      rw [overlaps_iff_modEq_gcd (hcd.1 (a₁, d₁) h1) (hcd.1 (a₂, d₂) h2), hg]
      exact heq
    have hcop := hcd.2 (a₁, d₁) h1 (a₂, d₂) h2 hne hov
    rw [Nat.Coprime, hg] at hcop
    omega
  have hr₃ : 0 ≤ a₃ % 3 ∧ a₃ % 3 < 3 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hmod36 : ∀ x : ℤ, (x % 6) % 3 = x % 3 := fun x => by omega
  have hb6 : ∀ x : ℤ, 0 ≤ x % 6 ∧ x % 6 < 6 := fun x =>
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  exact not_five_distinct_mod6_avoiding_mod3 hr₃
    ⟨(hb6 a₆).1, (hb6 a₆).2, by rw [hmod36]; exact hnot_mod3 hc₆ (by omega) (by decide)⟩
    ⟨(hb6 a₁₂).1, (hb6 a₁₂).2, by rw [hmod36]; exact hnot_mod3 hc₁₂ (by omega) (by decide)⟩
    ⟨(hb6 a₁₈).1, (hb6 a₁₈).2, by rw [hmod36]; exact hnot_mod3 hc₁₈ (by omega) (by decide)⟩
    ⟨(hb6 a₃₀).1, (hb6 a₃₀).2, by rw [hmod36]; exact hnot_mod3 hc₃₀ (by omega) (by decide)⟩
    ⟨(hb6 a₄₂).1, (hb6 a₄₂).2, by rw [hmod36]; exact hnot_mod3 hc₄₂ (by omega) (by decide)⟩
    (hnot_mod6 hc₆ hc₁₂ (by omega) (by decide))
    (hnot_mod6 hc₆ hc₁₈ (by omega) (by decide))
    (hnot_mod6 hc₆ hc₃₀ (by omega) (by decide))
    (hnot_mod6 hc₆ hc₄₂ (by omega) (by decide))
    (hnot_mod6 hc₁₂ hc₁₈ (by omega) (by decide))
    (hnot_mod6 hc₁₂ hc₃₀ (by omega) (by decide))
    (hnot_mod6 hc₁₂ hc₄₂ (by omega) (by decide))
    (hnot_mod6 hc₁₈ hc₃₀ (by omega) (by decide))
    (hnot_mod6 hc₁₈ hc₄₂ (by omega) (by decide))
    (hnot_mod6 hc₃₀ hc₄₂ (by omega) (by decide))

end Papers.arxiv_2501_15170

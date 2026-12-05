module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Resolution of Erd\H{o}s'
   problems about unimodularity", arXiv:2501.10333, https://arxiv.org/abs/2501.10333. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10333.SmallBoundaryStep

/-!
# Unimodality of $\delta_1(1, m)$ for $m \ge 3$

This module completes the formalization of Section 2 (first theorem) of Stijn Cambie's
*Resolution of Erdős' problems about unimodularity* (`arXiv:2501.10333`), proving that the
sequence $m \mapsto \delta_1(1, m)$ of asymptotic densities of positive integers with exactly one
divisor in $(1, m)$ is non-increasing for $m \ge 3$ and hence unimodal.

## Main declarations

- `Papers.arxiv_2501_10333.divisorIooDensity_one_one_of_not_prime_not_prime_sq`: invariance of
  $\delta_0(1, m)$ and $\delta_1(1, m)$ across composite non-prime-square steps.
- `Papers.arxiv_2501_10333.oneDivisorIooIccCount_div_totient_eq`: closed-form ratio identity
  $A(m) / \varphi(L(m)) = 1 + \sum_{2 < p < m} \frac{1}{p - 1} - \sum_{p^2 < m} \frac{1}{p(p - 1)}$.
- `Papers.arxiv_2501_10333.totient_smallLargePrimeLcm_le_count`: parallel induction bound
  $\varphi(L(m)) \le A(m)$ for all $m \ge 3$ (and strict for $m \ge 6$).
- `Papers.arxiv_2501_10333.antitone_divisorIooDensity_one_shift`,
  `Papers.arxiv_2501_10333.isSeqUnimodal_divisorIooDensity_one_shift`,
  `Papers.arxiv_2501_10333.isSeqUnimodal_divisorIooDensity_one`: non-increasing and unimodal
  behavior of $\delta_1(1, m)$.

## Source correspondence

Corresponds to `main.tex`, Section 2 (`\label{sec:main}`,
lines 120–164, including `\label{eq:p}` and `\label{eq:p^2}`).

## Formalization Notes

None (the statement of the theorem and all recurrences hold as stated; line 160 writes
$A / \varphi(L) \ge 0$ where $A / \varphi(L) \ge 1$ is intended and proved here).
-/

@[expose] public section

namespace Papers.arxiv_2501_10333

section SmallBoundary

private lemma smallLargePrimeLcm_of_not_prime_not_prime_sq {m : ℕ} (hnp : ¬ Nat.Prime m)
    (hnsq : ∀ p : ℕ, Nat.Prime p → m ≠ p ^ 2) :
    smallLargePrimeLcm (m + 1) = smallLargePrimeLcm m := by
  rw [smallLargePrimeLcm_def, smallLargePrimeLcm_def]
  have hset : (Finset.Ioo 1 (m + 1)).filter Nat.Prime = (Finset.Ioo 1 m).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨hq1, hqm1⟩, hq⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hqm1) with hlt | rfl
      · exact ⟨⟨hq1, hlt⟩, hq⟩
      · exact absurd hq hnp
    · rintro ⟨⟨hq1, hqm⟩, hq⟩
      exact ⟨⟨hq1, Nat.lt_succ_of_lt hqm⟩, hq⟩
  rw [hset]
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  have hq_prime : Nat.Prime q := (Finset.mem_filter.mp hq).2
  have hne : q ^ 2 ≠ m := fun heq ↦ hnsq q hq_prime heq.symm
  have hiff : q ^ 2 < m + 1 ↔ q ^ 2 < m := by omega
  simp [hiff]

private lemma oneDivisorIooIccCount_of_not_prime_not_prime_sq {m : ℕ} (hm4 : 4 ≤ m)
    (hnp : ¬ Nat.Prime m) (hnsq : ∀ p : ℕ, Nat.Prime p → m ≠ p ^ 2) :
    oneDivisorIooIccCount (m + 1) = oneDivisorIooIccCount m := by
  rw [oneDivisorIooIccCount_def, oneDivisorIooIccCount_def,
    smallLargePrimeLcm_of_not_prime_not_prime_sq hnp hnsq]
  refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
  rw [divisorIooCount_succ_right (by omega : 1 < m) x]
  by_cases hm_dvd : m ∣ x
  · simp only [hm_dvd, ↓reduceIte]
    have hm_ne1 : m ≠ 1 := by omega
    let q : ℕ := m.minFac
    have hq_prime : Nat.Prime q := Nat.minFac_prime hm_ne1
    have hq_dvd_m : q ∣ m := Nat.minFac_dvd m
    have hq_lt_m : q < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hq_dvd_m)
      (fun heq ↦ hnp (heq ▸ hq_prime))
    let d : ℕ := m / q
    have hqd : q * d = m := Nat.mul_div_cancel' hq_dvd_m
    have hd1 : 1 < d := by
      by_contra! hd_le
      have hmul : q * d ≤ q * 1 := Nat.mul_le_mul_left q hd_le
      omega
    have hdm : d < m := by
      have hq2 : 2 ≤ q := hq_prime.two_le
      nlinarith
    have hqd_ne : q ≠ d := by
      intro heq
      apply hnsq q hq_prime
      calc m = q * d := hqd.symm
        _ = q * q := by rw [heq]
        _ = q ^ 2 := by ring
    have hsub : ({q, d} : Finset ℕ) ⊆ (Finset.Ioo 1 m).filter (· ∣ x) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ioo.mpr ⟨hq_prime.one_lt, hq_lt_m⟩, dvd_trans hq_dvd_m hm_dvd⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ioo.mpr ⟨hd1, hdm⟩, dvd_trans ⟨q, by rw [mul_comm, hqd]⟩ hm_dvd⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hqd_ne] at hle
    rw [divisorIooCount_def]
    omega
  · simp [hm_dvd]

/-- Composite non-square invariance: for $m \ge 4$ neither prime nor a prime square,
$\delta_0(1, m + 1) = \delta_0(1, m)$ and $\delta_1(1, m + 1) = \delta_1(1, m)$. -/
theorem divisorIooDensity_one_one_of_not_prime_not_prime_sq {m : ℕ} (hm4 : 4 ≤ m)
    (hnp : ¬ Nat.Prime m) (hnsq : ∀ p : ℕ, Nat.Prime p → m ≠ p ^ 2) :
    divisorIooDensity 0 1 (m + 1) = divisorIooDensity 0 1 m ∧
      divisorIooDensity 1 1 (m + 1) = divisorIooDensity 1 1 m := by
  refine ⟨?_, ?_⟩
  · rw [divisorIooDensity_zero_one_eq_totient_div, divisorIooDensity_zero_one_eq_totient_div,
      smallLargePrimeLcm_of_not_prime_not_prime_sq hnp hnsq]
  · rw [divisorIooDensity_one_one_eq_count_div, divisorIooDensity_one_one_eq_count_div,
      smallLargePrimeLcm_of_not_prime_not_prime_sq hnp hnsq,
      oneDivisorIooIccCount_of_not_prime_not_prime_sq hm4 hnp hnsq]

private noncomputable def primeRecipDiff (m : ℕ) : ℝ :=
  1 + (∑ p ∈ (Finset.Ioo 2 m).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)) -
    (∑ p ∈ (Finset.Ioo 1 m).filter (fun p ↦ Nat.Prime p ∧ p ^ 2 < m),
      (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))

/-- Closed-form ratio identity from Section 2 (`\eqref{eq:p}` and `\eqref{eq:p^2}`): for all
$m \ge 3$,
$A(m) / \varphi(L(m)) = 1 + \sum_{2 < p < m} \frac{1}{p - 1} - \sum_{p^2 < m} \frac{1}{p(p - 1)}$.
-/
theorem oneDivisorIooIccCount_div_totient_eq {m : ℕ} (hm3 : 3 ≤ m) :
    (oneDivisorIooIccCount m : ℝ) / (Nat.totient (smallLargePrimeLcm m) : ℝ) =
      1 + (∑ p ∈ (Finset.Ioo 2 m).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)) -
        (∑ p ∈ (Finset.Ioo 1 m).filter (fun p ↦ Nat.Prime p ∧ p ^ 2 < m),
          (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
  change (oneDivisorIooIccCount m : ℝ) / (Nat.totient (smallLargePrimeLcm m) : ℝ) =
    primeRecipDiff m
  induction m, hm3 using Nat.le_induction with
  | base =>
    have hL : smallLargePrimeLcm 3 = 2 := by decide
    have hA : oneDivisorIooIccCount 3 = 1 := by decide
    have hS1 : (Finset.Ioo 2 3).filter Nat.Prime = ∅ := by decide
    have hS2 : (Finset.Ioo 1 3).filter (fun p ↦ Nat.Prime p ∧ p ^ 2 < 3) = ∅ := by decide
    dsimp only [primeRecipDiff]
    rw [hL, hA, hS1, hS2]
    norm_num
  | succ k hk ih =>
    by_cases hp : Nat.Prime k
    · have hA := oneDivisorIooIccCount_prime_succ hp hk
      have htot := totient_smallLargePrimeLcm_prime_succ hp hk
      have htot_pos : (0 : ℝ) < (Nat.totient (smallLargePrimeLcm k) : ℝ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr (smallLargePrimeLcm_pos k))
      have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hstep_lhs : (oneDivisorIooIccCount (k + 1) : ℝ) /
          (Nat.totient (smallLargePrimeLcm (k + 1)) : ℝ) =
          (oneDivisorIooIccCount k : ℝ) / (Nat.totient (smallLargePrimeLcm k) : ℝ) +
            1 / ((k : ℝ) - 1) := by
        rw [hA, htot]
        push_cast [hp.one_le]
        field_simp
      have hS1 : (Finset.Ioo 2 (k + 1)).filter Nat.Prime =
          insert k ((Finset.Ioo 2 k).filter Nat.Prime) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hq2, hqk1⟩, hq⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hqk1) with hlt | heq
          · exact Or.inr ⟨⟨hq2, hlt⟩, hq⟩
          · exact Or.inl heq
        · rintro (heq | ⟨⟨hq2, hqk⟩, hq⟩)
          · subst heq
            exact ⟨⟨by omega, Nat.lt_succ_self q⟩, hp⟩
          · exact ⟨⟨hq2, Nat.lt_succ_of_lt hqk⟩, hq⟩
      have hk_not : k ∉ (Finset.Ioo 2 k).filter Nat.Prime := by
        simp only [Finset.mem_filter, Finset.mem_Ioo, not_and]
        intro h
        omega
      have hS2 : (Finset.Ioo 1 (k + 1)).filter (fun q ↦ Nat.Prime q ∧ q ^ 2 < k + 1) =
          (Finset.Ioo 1 k).filter (fun q ↦ Nat.Prime q ∧ q ^ 2 < k) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_Ioo]
        constructor
        · rintro ⟨⟨hq1, hqk1⟩, hq, hq_sq⟩
          have hne : q ^ 2 ≠ k := by
            intro heq
            rcases hp.eq_one_or_self_of_dvd q ⟨q, by linarith [show q ^ 2 = q * q by ring]⟩ with
                h1 | hsame
            · exact hq.ne_one h1
            · rw [hsame] at hq_sq
              have hmul : 3 * k ≤ k * k := Nat.mul_le_mul_right k hk
              have hsq : k ^ 2 = k * k := by ring
              omega
          have hq_sq' : q ^ 2 < k := by omega
          have hq2 : q < q ^ 2 := by
            have hq_ge2 : 2 ≤ q := hq.two_le
            nlinarith
          exact ⟨⟨hq1, lt_trans hq2 hq_sq'⟩, hq, hq_sq'⟩
        · rintro ⟨⟨hq1, hqk⟩, hq, hq_sq⟩
          exact ⟨⟨hq1, Nat.lt_succ_of_lt hqk⟩, hq, Nat.lt_succ_of_lt hq_sq⟩
      rw [hstep_lhs, ih]
      dsimp only [primeRecipDiff]
      rw [hS1, Finset.sum_insert hk_not, hS2]
      ring
    · by_cases hsq : ∃ p : ℕ, Nat.Prime p ∧ k = p ^ 2
      · obtain ⟨p, hp_p, rfl⟩ := hsq
        have hstep := divisorIooDensity_one_one_prime_sq_succ hp_p
        have hratio_eq : ∀ m : ℕ,
            divisorIooDensity 1 1 m / divisorIooDensity 0 1 m =
              (oneDivisorIooIccCount m : ℝ) / (Nat.totient (smallLargePrimeLcm m) : ℝ) := by
          intro m
          rw [divisorIooDensity_one_one_eq_count_div, divisorIooDensity_zero_one_eq_totient_div]
          have hL_ne : (smallLargePrimeLcm m : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (smallLargePrimeLcm_pos m).ne'
          have htot_ne : (Nat.totient (smallLargePrimeLcm m) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (smallLargePrimeLcm_pos m)).ne'
          field_simp
        have hd0_pos : 0 < divisorIooDensity 0 1 (p ^ 2) := divisorIooDensity_zero_one_pos (p ^ 2)
        have hstep_lhs : (oneDivisorIooIccCount (p ^ 2 + 1) : ℝ) /
            (Nat.totient (smallLargePrimeLcm (p ^ 2 + 1)) : ℝ) =
            (oneDivisorIooIccCount (p ^ 2) : ℝ) / (Nat.totient (smallLargePrimeLcm (p ^ 2)) : ℝ) -
              1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [← hratio_eq (p ^ 2 + 1), ← hratio_eq (p ^ 2), hstep.1, hstep.2, sub_div,
            mul_div_cancel_right₀ _ hd0_pos.ne']
        have hnot_prime_sq : ¬ Nat.Prime (p ^ 2) := Nat.Prime.not_prime_pow (by decide)
        have hS1 : (Finset.Ioo 2 (p ^ 2 + 1)).filter Nat.Prime =
            (Finset.Ioo 2 (p ^ 2)).filter Nat.Prime := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_Ioo]
          constructor
          · rintro ⟨⟨hq2, hqp1⟩, hq⟩
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hqp1) with hlt | rfl
            · exact ⟨⟨hq2, hlt⟩, hq⟩
            · exact absurd hq hnot_prime_sq
          · rintro ⟨⟨hq2, hqp⟩, hq⟩
            exact ⟨⟨hq2, Nat.lt_succ_of_lt hqp⟩, hq⟩
        have hp_lt_sq : p < p ^ 2 := by
          have hp2 : 2 ≤ p := hp_p.two_le
          nlinarith
        have hS2 : (Finset.Ioo 1 (p ^ 2 + 1)).filter (fun q ↦ Nat.Prime q ∧ q ^ 2 < p ^ 2 + 1) =
            insert p ((Finset.Ioo 1 (p ^ 2)).filter (fun q ↦ Nat.Prime q ∧ q ^ 2 < p ^ 2)) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_insert]
          constructor
          · rintro ⟨⟨hq1, hqp1⟩, hq, hq_sq⟩
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hq_sq) with hlt | heq
            · have hq2 : q < q ^ 2 := by
                have hq_ge2 : 2 ≤ q := hq.two_le
                nlinarith
              exact Or.inr ⟨⟨hq1, lt_trans hq2 hlt⟩, hq, hlt⟩
            · exact Or.inl (Nat.pow_left_injective (by decide) heq)
          · rintro (heq | ⟨⟨hq1, hqp⟩, hq, hq_sq⟩)
            · subst heq
              exact ⟨⟨hp_p.one_lt, Nat.lt_succ_of_lt hp_lt_sq⟩, hp_p, Nat.lt_succ_self (q ^ 2)⟩
            · exact ⟨⟨hq1, Nat.lt_succ_of_lt hqp⟩, hq, Nat.lt_succ_of_lt hq_sq⟩
        have hp_not : p ∉ (Finset.Ioo 1 (p ^ 2)).filter (fun q ↦ Nat.Prime q ∧ q ^ 2 < p ^ 2) := by
          simp
        rw [hstep_lhs, ih]
        dsimp only [primeRecipDiff]
        rw [hS1, hS2, Finset.sum_insert hp_not]
        ring
      · have hnsq : ∀ p : ℕ, Nat.Prime p → k ≠ p ^ 2 := fun p hp_p heq ↦ hsq ⟨p, hp_p, heq⟩
        have hk4 : 4 ≤ k := by
          rcases eq_or_lt_of_le hk with rfl | hgt
          · exact absurd (by decide : Nat.Prime 3) hp
          · omega
        have hS1 : (Finset.Ioo 2 (k + 1)).filter Nat.Prime =
            (Finset.Ioo 2 k).filter Nat.Prime := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_Ioo]
          constructor
          · rintro ⟨⟨hq2, hqk1⟩, hq⟩
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hqk1) with hlt | rfl
            · exact ⟨⟨hq2, hlt⟩, hq⟩
            · exact absurd hq hp
          · rintro ⟨⟨hq2, hqk⟩, hq⟩
            exact ⟨⟨hq2, Nat.lt_succ_of_lt hqk⟩, hq⟩
        have hS2 : (Finset.Ioo 1 (k + 1)).filter (fun q ↦ Nat.Prime q ∧ q ^ 2 < k + 1) =
            (Finset.Ioo 1 k).filter (fun q ↦ Nat.Prime q ∧ q ^ 2 < k) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_Ioo]
          constructor
          · rintro ⟨⟨hq1, hqk1⟩, hq, hq_sq⟩
            have hne : q ^ 2 ≠ k := fun heq ↦ hnsq q hq heq.symm
            have hq_sq' : q ^ 2 < k := by omega
            have hq2 : q < q ^ 2 := by
              have hq_ge2 : 2 ≤ q := hq.two_le
              nlinarith
            exact ⟨⟨hq1, lt_trans hq2 hq_sq'⟩, hq, hq_sq'⟩
          · rintro ⟨⟨hq1, hqk⟩, hq, hq_sq⟩
            exact ⟨⟨hq1, Nat.lt_succ_of_lt hqk⟩, hq, Nat.lt_succ_of_lt hq_sq⟩
        rw [oneDivisorIooIccCount_of_not_prime_not_prime_sq hk4 hp hnsq,
          smallLargePrimeLcm_of_not_prime_not_prime_sq hp hnsq, ih]
        dsimp only [primeRecipDiff]
        rw [hS1, hS2]

private lemma primeRecipDiff_gt_one {m : ℕ} (hm6 : 6 ≤ m) : 1 < primeRecipDiff m := by
  let P₁ : Finset ℕ := (Finset.Ioo 2 m).filter Nat.Prime
  let P₂ : Finset ℕ := (Finset.Ioo 1 m).filter (fun p ↦ Nat.Prime p ∧ p ^ 2 < m)
  have h2_mem : 2 ∈ P₂ := Finset.mem_filter.mpr
    ⟨Finset.mem_Ioo.mpr ⟨by decide, by omega⟩, by decide, by omega⟩
  have hP₂_erase_sub : P₂.erase 2 ⊆ P₁ := by
    intro q hq
    rcases Finset.mem_erase.mp hq with ⟨hne, hqP₂⟩
    rcases Finset.mem_filter.mp hqP₂ with ⟨hqIoo, hq_prime, hq_sq⟩
    have hq2 : 2 < q := by
      have hq_ge2 : 2 ≤ q := hq_prime.two_le
      omega
    have hqm : q < m := by
      have hq_lt_sq : q < q ^ 2 := by nlinarith
      exact lt_trans hq_lt_sq hq_sq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hq2, hqm⟩, hq_prime⟩
  let f₁ : ℕ → ℝ := fun p ↦ (1 : ℝ) / ((p : ℝ) - 1)
  let f₂ : ℕ → ℝ := fun p ↦ (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
  let g : ℕ → ℝ := fun p ↦ if p ∈ P₂.erase 2 then f₂ p else 0
  have hsum₂ : ∑ p ∈ P₂, f₂ p = 1 / 2 + ∑ p ∈ P₂.erase 2, f₂ p := by
    rw [← Finset.add_sum_erase P₂ f₂ h2_mem]
    dsimp only [f₂]
    norm_num
  have hsum₂_eq : ∑ p ∈ P₂.erase 2, f₂ p = ∑ p ∈ P₁, g p := by
    rw [← Finset.sum_subset hP₂_erase_sub
      (fun p _ hp_not ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp_not)]
    refine Finset.sum_congr rfl fun p hp ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hp h).symm
  have hg_nonneg : ∀ p ∈ P₁, 0 ≤ f₁ p - g p := by
    intro p hp
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    dsimp only [g, f₁, f₂]
    split_ifs
    · have hdiff : (1 : ℝ) / ((p : ℝ) - 1) - 1 / ((p : ℝ) * ((p : ℝ) - 1)) = 1 / (p : ℝ) := by
        have hp_ne : (p : ℝ) ≠ 0 := by linarith
        have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      rw [hdiff]
      positivity
    · have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      rw [sub_zero]
      exact div_nonneg zero_le_one hp1_pos.le
  have h3_mem : 3 ∈ P₁ := Finset.mem_filter.mpr
    ⟨Finset.mem_Ioo.mpr ⟨by decide, by omega⟩, by decide⟩
  have h5_mem : 5 ∈ P₁ := Finset.mem_filter.mpr
    ⟨Finset.mem_Ioo.mpr ⟨by decide, by omega⟩, by decide⟩
  have h3_ge : 1 / 3 ≤ f₁ 3 - g 3 := by
    dsimp only [g, f₁, f₂]
    split_ifs <;> norm_num
  have h5_ge : 1 / 5 ≤ f₁ 5 - g 5 := by
    dsimp only [g, f₁, f₂]
    split_ifs <;> norm_num
  have hpair_sub : ({3, 5} : Finset ℕ) ⊆ P₁ := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact h3_mem
    · exact h5_mem
  have hsum_ge : 8 / 15 ≤ ∑ p ∈ P₁, (f₁ p - g p) := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun p hp _ ↦ hg_nonneg p hp
    rw [Finset.sum_pair (by decide : (3 : ℕ) ≠ 5)] at hle
    calc (8 : ℝ) / 15 = 1 / 3 + 1 / 5 := by norm_num
      _ ≤ (f₁ 3 - g 3) + (f₁ 5 - g 5) := add_le_add h3_ge h5_ge
      _ ≤ ∑ p ∈ P₁, (f₁ p - g p) := hle
  have hdiff_eq : primeRecipDiff m = 1 - 1 / 2 + ∑ p ∈ P₁, (f₁ p - g p) := by
    dsimp only [primeRecipDiff]
    change 1 + ∑ p ∈ P₁, f₁ p - ∑ p ∈ P₂, f₂ p = 1 - 1 / 2 + ∑ p ∈ P₁, (f₁ p - g p)
    rw [hsum₂, hsum₂_eq, Finset.sum_sub_distrib]
    ring
  linarith

/-- Strict parallel induction inequality from Section 2: for all $m \ge 6$,
$\varphi(L(m)) < A(m)$. -/
theorem totient_smallLargePrimeLcm_lt_count {m : ℕ} (hm6 : 6 ≤ m) :
    Nat.totient (smallLargePrimeLcm m) < oneDivisorIooIccCount m := by
  have hratio := oneDivisorIooIccCount_div_totient_eq (by omega : 3 ≤ m)
  change (oneDivisorIooIccCount m : ℝ) / (Nat.totient (smallLargePrimeLcm m) : ℝ) =
    primeRecipDiff m at hratio
  have hgt : 1 < primeRecipDiff m := primeRecipDiff_gt_one hm6
  rw [← hratio] at hgt
  have htot_pos : (0 : ℝ) < (Nat.totient (smallLargePrimeLcm m) : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (smallLargePrimeLcm_pos m))
  rw [one_lt_div htot_pos] at hgt
  exact_mod_cast hgt

/-- Parallel induction inequality from Section 2: for all $m \ge 3$,
$\varphi(L(m)) \le A(m)$. -/
theorem totient_smallLargePrimeLcm_le_count {m : ℕ} (hm3 : 3 ≤ m) :
    Nat.totient (smallLargePrimeLcm m) ≤ oneDivisorIooIccCount m := by
  rcases eq_or_lt_of_le hm3 with rfl | hm4
  · decide
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm4) with rfl | hm5
    · decide
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm5) with rfl | hm6
      · decide
      · exact (totient_smallLargePrimeLcm_lt_count hm6).le

/-- Adjacent step inequality for $\delta_1(1, m)$: for all $m \ge 3$,
$\delta_1(1, m + 1) \le \delta_1(1, m)$. -/
theorem divisorIooDensity_one_one_succ_le {m : ℕ} (hm3 : 3 ≤ m) :
    divisorIooDensity 1 1 (m + 1) ≤ divisorIooDensity 1 1 m := by
  by_cases hp : Nat.Prime m
  · rw [divisorIooDensity_one_one_eq_count_div (m + 1), divisorIooDensity_one_one_eq_count_div m,
      oneDivisorIooIccCount_prime_succ hp hm3, smallLargePrimeLcm_prime_succ hp hm3]
    have hle : (Nat.totient (smallLargePrimeLcm m) : ℝ) ≤ (oneDivisorIooIccCount m : ℝ) :=
      Nat.cast_le.mpr (totient_smallLargePrimeLcm_le_count hm3)
    have hL_pos : (0 : ℝ) < (smallLargePrimeLcm m : ℝ) :=
      Nat.cast_pos.mpr (smallLargePrimeLcm_pos m)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hp.pos
    have hnum : ((oneDivisorIooIccCount m * (m - 1) +
        Nat.totient (smallLargePrimeLcm m) : ℕ) : ℝ) ≤
        (oneDivisorIooIccCount m : ℝ) * (m : ℝ) := by
      push_cast [hp.one_le]
      nlinarith
    have hden : ((m * smallLargePrimeLcm m : ℕ) : ℝ) = (m : ℝ) * (smallLargePrimeLcm m : ℝ) := by
      push_cast
      ring
    rw [hden]
    calc ((oneDivisorIooIccCount m * (m - 1) +
          Nat.totient (smallLargePrimeLcm m) : ℕ) : ℝ) / ((m : ℝ) * (smallLargePrimeLcm m : ℝ))
        ≤ ((oneDivisorIooIccCount m : ℝ) * (m : ℝ)) / ((m : ℝ) * (smallLargePrimeLcm m : ℝ)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (oneDivisorIooIccCount m : ℝ) / (smallLargePrimeLcm m : ℝ) := by
          rw [mul_comm (oneDivisorIooIccCount m : ℝ) (m : ℝ)]
          exact mul_div_mul_left _ _ hm_pos.ne'
  · by_cases hsq : ∃ p : ℕ, Nat.Prime p ∧ m = p ^ 2
    · obtain ⟨p, hp_p, rfl⟩ := hsq
      rw [(divisorIooDensity_one_one_prime_sq_succ hp_p).2]
      have hd0 : 0 ≤ divisorIooDensity 0 1 (p ^ 2) := divisorIooDensity_nonneg 0 1 (p ^ 2)
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_p.two_le
      have hfac : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      nlinarith
    · have hnsq : ∀ p : ℕ, Nat.Prime p → m ≠ p ^ 2 := fun p hp_p heq ↦ hsq ⟨p, hp_p, heq⟩
      have hm4 : 4 ≤ m := by
        rcases eq_or_lt_of_le hm3 with rfl | hgt
        · exact absurd (by decide : Nat.Prime 3) hp
        · omega
      exact (divisorIooDensity_one_one_of_not_prime_not_prime_sq hm4 hp hnsq).2.le

/-- First main theorem of Cambie (`arXiv:2501.10333`, Section 2): the sequence
$(\delta_1(1, m))_{m \ge 3}$ is non-increasing. -/
theorem antitone_divisorIooDensity_one_shift :
    Antitone (fun k : ℕ ↦ divisorIooDensity 1 1 (k + 3)) :=
  antitone_nat_of_succ_le fun k ↦ divisorIooDensity_one_one_succ_le (by omega)

/-- First main theorem of Cambie (`arXiv:2501.10333`, Section 2): the sequence
$(\delta_1(1, m))_{m \ge 3}$ is unimodal. -/
theorem isSeqUnimodal_divisorIooDensity_one_shift :
    IsSeqUnimodal (fun k : ℕ ↦ divisorIooDensity 1 1 (k + 3)) :=
  IsSeqUnimodal.of_antitone antitone_divisorIooDensity_one_shift

/-- Unimodality of $m \mapsto \delta_1(1, m)$ across all $m \in \mathbb{N}$ (with mode $m = 3$,
since $\delta_1(1, m) = 0$ for $m \le 2$ and $\delta_1(1, m)$ is non-increasing for $m \ge 3$). -/
theorem isSeqUnimodal_divisorIooDensity_one :
    IsSeqUnimodal (fun m : ℕ ↦ divisorIooDensity 1 1 m) := by
  refine isSeqUnimodal_of_mode_le_and_antitone (m := 3) (M := 3)
    (fun i j hij hj3 ↦ ?_)
    (fun i j h3i hij hj3 ↦ ?_)
    (fun {i} hi {j} hj hij ↦ ?_)
  · rcases lt_or_eq_of_le hj3 with hj2 | rfl
    · have hi0 : divisorIooDensity 1 1 i = 0 := divisorIooDensity_succ_of_le 0 (by omega)
      have hj0 : divisorIooDensity 1 1 j = 0 := divisorIooDensity_succ_of_le 0 (by omega)
      rw [hi0, hj0]
    · rcases lt_or_eq_of_le hij with hi2 | rfl
      · have hi0 : divisorIooDensity 1 1 i = 0 := divisorIooDensity_succ_of_le 0 (by omega)
        rw [hi0]
        exact divisorIooDensity_nonneg 1 1 3
      · exact le_rfl
  · obtain rfl : j = 3 := Nat.le_antisymm hj3 (le_trans h3i hij)
    obtain rfl : i = 3 := Nat.le_antisymm hij h3i
    exact le_rfl
  · have hi3 : 3 ≤ i := Set.mem_Ici.mp hi
    have hj3 : 3 ≤ j := Set.mem_Ici.mp hj
    have hanti := antitone_divisorIooDensity_one_shift (Nat.sub_le_sub_right hij 3)
    dsimp only at hanti
    rwa [Nat.sub_add_cancel hi3, Nat.sub_add_cancel hj3] at hanti

end SmallBoundary

end Papers.arxiv_2501_10333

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

public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2501_10333.DivisorDensity

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Prime.Nth

/-!
# Cambie's Period $L(m)$, Residue Count $A(m)$, and Prime/Prime-Square Step Identities

This module defines Cambie's period $L(m)$ and residue count $A(m)$ from Section 2 of Stijn
Cambie's *Resolution of Erdős' problems about unimodularity* (`arXiv:2501.10333`), expresses
$\delta_0(1, m)$ and $\delta_1(1, m)$ as exact ratios over $\{1, \dots, L(m)\}$, and proves the
prime and prime-square step identities for $m \mapsto m + 1$.

## Main declarations

- `Papers.arxiv_2501_10333.smallLargePrimeLcm`,
  `Papers.arxiv_2501_10333.oneDivisorIooIccCount`: Cambie's period $L(m)$ and residue count
  $A(m)$ over $\{1, \dots, L(m)\}$.
- `Papers.arxiv_2501_10333.divisorIooDensity_zero_one_eq_totient_div`,
  `Papers.arxiv_2501_10333.divisorIooDensity_one_one_eq_count_div`: exact evaluations
  $\delta_0(1, m) = \varphi(L(m)) / L(m)$ and $\delta_1(1, m) = A(m) / L(m)$.
- `Papers.arxiv_2501_10333.oneDivisorIooIccCount_prime_succ`,
  `Papers.arxiv_2501_10333.totient_smallLargePrimeLcm_prime_succ`: prime step identities
  $A(p + 1) = A(p)(p - 1) + \varphi(L(p))$ and $\varphi(L(p + 1)) = (p - 1)\varphi(L(p))$.
- `Papers.arxiv_2501_10333.divisorIooDensity_one_one_prime_sq_succ`: prime-square step identity
  $\delta_1(1, p^2 + 1) = \delta_1(1, p^2) - \frac{1}{p(p - 1)} \delta_0(1, p^2)$.

## Source correspondence

Corresponds to `main.tex`, Section 2 (`\label{sec:main}`,
lines 125–158).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_10333

section SmallBoundaryStep

/-- Cambie's period $L(m) = \prod_{p < m,\, p\text{ prime}} p^{e_m(p)}$, where $e_m(p) = 2$ if
$p^2 < m$ ($p \le \sqrt{m - 1}$) and $e_m(p) = 1$ otherwise ($\sqrt{m} \le p \le m - 1$). -/
def smallLargePrimeLcm (m : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Ioo 1 m).filter Nat.Prime, p ^ (if p ^ 2 < m then 2 else 1)

/-- Definitional unfolding for `smallLargePrimeLcm`. -/
lemma smallLargePrimeLcm_def (m : ℕ) :
    smallLargePrimeLcm m =
      ∏ p ∈ (Finset.Ioo 1 m).filter Nat.Prime, p ^ (if p ^ 2 < m then 2 else 1) :=
  rfl

/-- The count $A(m)$ of integers in $\{1, \dots, L(m)\}$ with exactly one divisor in
$(1, m) = \{2, \dots, m - 1\}$. -/
def oneDivisorIooIccCount (m : ℕ) : ℕ :=
  ((Finset.Icc 1 (smallLargePrimeLcm m)).filter (fun x ↦ divisorIooCount 1 m x = 1)).card

/-- Definitional unfolding for `oneDivisorIooIccCount`. -/
lemma oneDivisorIooIccCount_def (m : ℕ) :
    oneDivisorIooIccCount m =
      ((Finset.Icc 1 (smallLargePrimeLcm m)).filter (fun x ↦ divisorIooCount 1 m x = 1)).card :=
  rfl

/-- Positivity of $L(m)$ for every $m \in \mathbb{N}$. -/
theorem smallLargePrimeLcm_pos (m : ℕ) : 0 < smallLargePrimeLcm m := by
  rw [smallLargePrimeLcm_def]
  refine Finset.prod_pos fun p hp ↦ pow_pos (Finset.mem_filter.mp hp).2.pos _

private lemma prime_dvd_smallLargePrimeLcm_iff {m p : ℕ} (hp : Nat.Prime p) :
    p ∣ smallLargePrimeLcm m ↔ p < m := by
  rw [smallLargePrimeLcm_def]
  constructor
  · intro hdvd
    obtain ⟨q, hq, hq_dvd⟩ := hp.prime.exists_mem_finset_dvd hdvd
    have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp (Finset.mem_filter.mp hq).2).mp
      (hp.dvd_of_dvd_pow hq_dvd)
    rw [hqp]
    exact (Finset.mem_Ioo.mp (Finset.mem_filter.mp hq).1).2
  · intro hpm
    have hmem : p ∈ (Finset.Ioo 1 m).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hp.one_lt, hpm⟩, hp⟩
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
    split_ifs
    · exact dvd_pow_self p (by decide)
    · rw [pow_one]

private lemma prime_sq_dvd_smallLargePrimeLcm_of_sq_lt {m p : ℕ} (hp : Nat.Prime p)
    (hsq : p ^ 2 < m) : p ^ 2 ∣ smallLargePrimeLcm m := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpm : p < m := lt_trans (by nlinarith) hsq
  have hmem : p ∈ (Finset.Ioo 1 m).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hp.one_lt, hpm⟩, hp⟩
  rw [smallLargePrimeLcm_def]
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  simp only [hsq, ↓reduceIte, dvd_refl]

private lemma divisorIooCount_one_eq_zero_iff_coprime {m x : ℕ} :
    divisorIooCount 1 m x = 0 ↔ Nat.Coprime (smallLargePrimeLcm m) x := by
  rw [divisorIooCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro hno
    refine Nat.coprime_of_dvd fun p hp hpL hpx ↦ ?_
    have hpm : p < m := (prime_dvd_smallLargePrimeLcm_iff hp).mp hpL
    exact hno (Finset.mem_Ioo.mpr ⟨hp.one_lt, hpm⟩) hpx
  · intro hcop d hd hdvd
    have hd1 : 1 < d := (Finset.mem_Ioo.mp hd).1
    have hdm : d < m := (Finset.mem_Ioo.mp hd).2
    let p : ℕ := d.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hpd : p ∣ d := Nat.minFac_dvd d
    have hpm : p < m := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hpd) hdm
    have hpL : p ∣ smallLargePrimeLcm m := (prime_dvd_smallLargePrimeLcm_iff hp).mpr hpm
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpL (dvd_trans hpd hdvd))

private lemma divisorIooCount_one_eq_one_iff {m x : ℕ} :
    divisorIooCount 1 m x = 1 ↔
      (∃ p : ℕ, Nat.Prime p ∧ p < m ∧ p ∣ x ∧
        ∀ q : ℕ, Nat.Prime q → q < m → q ∣ x → q = p) ∧
      (∀ p : ℕ, Nat.Prime p → p ^ 2 < m → ¬ p ^ 2 ∣ x) := by
  constructor
  · intro hcnt
    rw [divisorIooCount_def, Finset.card_eq_one] at hcnt
    obtain ⟨d, hd_eq⟩ := hcnt
    have hd_mem : d ∈ (Finset.Ioo 1 m).filter (· ∣ x) := hd_eq ▸ Finset.mem_singleton_self d
    rcases Finset.mem_filter.mp hd_mem with ⟨hdIoo, hdx⟩
    rcases Finset.mem_Ioo.mp hdIoo with ⟨hd1, hdm⟩
    let p : ℕ := d.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hpd : p ∣ d := Nat.minFac_dvd d
    have hpm : p < m := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hpd) hdm
    have hp_mem : p ∈ (Finset.Ioo 1 m).filter (· ∣ x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hp.one_lt, hpm⟩, dvd_trans hpd hdx⟩
    have hpd_eq : p = d := Finset.mem_singleton.mp (hd_eq ▸ hp_mem)
    have hd_prime : Nat.Prime d := hpd_eq ▸ hp
    refine ⟨⟨d, hd_prime, hdm, hdx, fun q hq hqm hqx ↦ ?_⟩, fun q hq hq_sq hqx2 ↦ ?_⟩
    · have hq_mem : q ∈ (Finset.Ioo 1 m).filter (· ∣ x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hq.one_lt, hqm⟩, hqx⟩
      exact Finset.mem_singleton.mp (hd_eq ▸ hq_mem)
    · have hq_lt_sq : q < q ^ 2 := by
        have hq2 : 2 ≤ q := hq.two_le
        nlinarith
      have hq_mem : q ∈ (Finset.Ioo 1 m).filter (· ∣ x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hq.one_lt, lt_trans hq_lt_sq hq_sq⟩,
          dvd_trans (dvd_pow_self q (by decide)) hqx2⟩
      have hq2_mem : q ^ 2 ∈ (Finset.Ioo 1 m).filter (· ∣ x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨lt_trans hq.one_lt hq_lt_sq, hq_sq⟩, hqx2⟩
      have hq_eq : q = d := Finset.mem_singleton.mp (hd_eq ▸ hq_mem)
      have hq2_eq : q ^ 2 = d := Finset.mem_singleton.mp (hd_eq ▸ hq2_mem)
      omega
  · rintro ⟨⟨p, hp, hpm, hpx, huniq⟩, hsqfree⟩
    have hfilt : (Finset.Ioo 1 m).filter (· ∣ x) = {p} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hd1, hdm⟩, hdx⟩
        have hpf_sub : d.primeFactors ⊆ {p} := by
          intro q hq
          rw [Nat.mem_primeFactors] at hq
          rw [Finset.mem_singleton]
          exact huniq q hq.1 (lt_of_le_of_lt (Nat.le_of_dvd (by omega) hq.2.1) hdm)
            (dvd_trans hq.2.1 hdx)
        have hd_eq : d = p ^ d.factorization p := by
          conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : d ≠ 0)]
          rw [Finset.prod_subset hpf_sub (fun q _ hq_not ↦ by
            rw [Finsupp.notMem_support_iff.mp hq_not, pow_zero]),
            Finset.prod_singleton]
        set k : ℕ := d.factorization p
        rcases lt_trichotomy k 1 with hk0 | hk1 | hk2
        · have hk_zero : k = 0 := by omega
          rw [hd_eq, hk_zero, pow_zero] at hd1
          omega
        · rw [hd_eq, hk1, pow_one]
        · have hpow_le : p ^ 2 ≤ p ^ k := pow_le_pow_right₀ hp.one_le hk2
          have hpow_dvd : p ^ 2 ∣ x :=
            dvd_trans (hd_eq ▸ pow_dvd_pow p hk2) hdx
          exact absurd hpow_dvd (hsqfree p hp (lt_of_le_of_lt (hd_eq ▸ hpow_le) hdm))
      · rintro rfl
        exact ⟨⟨hp.one_lt, hpm⟩, hpx⟩
    rw [divisorIooCount_def, hfilt, Finset.card_singleton]

private lemma dvd_iff_dvd_of_mod_eq {d L x₁ x₂ : ℕ} (hdL : d ∣ L) (hmod : x₁ % L = x₂ % L) :
    d ∣ x₁ ↔ d ∣ x₂ := by
  have hx₁ : d ∣ x₁ ↔ d ∣ x₁ % L := by
    conv_lhs => rw [← Nat.div_add_mod x₁ L]
    exact Nat.dvd_add_right (dvd_mul_of_dvd_left hdL (x₁ / L))
  have hx₂ : d ∣ x₂ ↔ d ∣ x₂ % L := by
    conv_lhs => rw [← Nat.div_add_mod x₂ L]
    exact Nat.dvd_add_right (dvd_mul_of_dvd_left hdL (x₂ / L))
  rw [hx₁, hx₂, hmod]

private lemma divisorIooCount_one_eq_one_mod_eq (m : ℕ) {x₁ x₂ : ℕ}
    (hmod : x₁ % smallLargePrimeLcm m = x₂ % smallLargePrimeLcm m) :
    divisorIooCount 1 m x₁ = 1 ↔ divisorIooCount 1 m x₂ = 1 := by
  rw [divisorIooCount_one_eq_one_iff, divisorIooCount_one_eq_one_iff]
  refine and_congr ?_ ?_
  · constructor
    · rintro ⟨p, hp, hpm, hpx, huniq⟩
      have hdvd_p : p ∣ smallLargePrimeLcm m := (prime_dvd_smallLargePrimeLcm_iff hp).mpr hpm
      refine ⟨p, hp, hpm, (dvd_iff_dvd_of_mod_eq hdvd_p hmod).mp hpx, fun q hq hqm hqx ↦ ?_⟩
      have hdvd_q : q ∣ smallLargePrimeLcm m := (prime_dvd_smallLargePrimeLcm_iff hq).mpr hqm
      exact huniq q hq hqm ((dvd_iff_dvd_of_mod_eq hdvd_q hmod).mpr hqx)
    · rintro ⟨p, hp, hpm, hpx, huniq⟩
      have hdvd_p : p ∣ smallLargePrimeLcm m := (prime_dvd_smallLargePrimeLcm_iff hp).mpr hpm
      refine ⟨p, hp, hpm, (dvd_iff_dvd_of_mod_eq hdvd_p hmod).mpr hpx, fun q hq hqm hqx ↦ ?_⟩
      have hdvd_q : q ∣ smallLargePrimeLcm m := (prime_dvd_smallLargePrimeLcm_iff hq).mpr hqm
      exact huniq q hq hqm ((dvd_iff_dvd_of_mod_eq hdvd_q hmod).mp hqx)
  · constructor
    · intro hsq p hp hpsq hpx2
      have hdvd : p ^ 2 ∣ smallLargePrimeLcm m :=
        prime_sq_dvd_smallLargePrimeLcm_of_sq_lt hp hpsq
      exact hsq p hp hpsq ((dvd_iff_dvd_of_mod_eq hdvd hmod).mpr hpx2)
    · intro hsq p hp hpsq hpx2
      have hdvd : p ^ 2 ∣ smallLargePrimeLcm m :=
        prime_sq_dvd_smallLargePrimeLcm_of_sq_lt hp hpsq
      exact hsq p hp hpsq ((dvd_iff_dvd_of_mod_eq hdvd hmod).mp hpx2)

private lemma card_filter_Icc_coprime_eq_totient {L : ℕ} :
    ((Finset.Icc 1 L).filter (Nat.Coprime L)).card = Nat.totient L := by
  rcases eq_or_ne L 0 with rfl | hL0
  · simp
  · have hL : 1 ≤ L := Nat.pos_of_ne_zero hL0
    rw [Nat.totient_eq_card_coprime]
    have h1 : Finset.Icc 1 L = insert L (Finset.Ico 1 L) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h2 : Finset.range L = insert 0 (Finset.Ico 1 L) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hL_not : L ∉ Finset.Ico 1 L := by simp
    have h0_not : (0 : ℕ) ∉ Finset.Ico 1 L := by simp
    rw [h1, h2, Finset.filter_insert, Finset.filter_insert]
    have hcop_iff : Nat.Coprime L L ↔ Nat.Coprime L 0 := by
      simp [Nat.coprime_self, Nat.coprime_zero_right]
    split_ifs with hL_cop h0 h0'
    · rw [Finset.card_insert_of_notMem (fun h ↦ hL_not (Finset.mem_filter.mp h).1),
        Finset.card_insert_of_notMem (fun h ↦ h0_not (Finset.mem_filter.mp h).1)]
    · exact absurd (hcop_iff.mp hL_cop) h0
    · exact absurd (hcop_iff.mpr h0') hL_cop
    · rfl

/-- Exact formula $\delta_0(1, m) = \varphi(L(m)) / L(m)$ for all $m \in \mathbb{N}$. -/
theorem divisorIooDensity_zero_one_eq_totient_div (m : ℕ) :
    divisorIooDensity 0 1 m =
      (Nat.totient (smallLargePrimeLcm m) : ℝ) / (smallLargePrimeLcm m : ℝ) := by
  have hL : 0 < smallLargePrimeLcm m := smallLargePrimeLcm_pos m
  have hper : ∀ ⦃x y : ℕ⦄, 0 < x → 0 < y →
      x % smallLargePrimeLcm m = y % smallLargePrimeLcm m →
      (x ∈ divisorIooSet 0 1 m ↔ y ∈ divisorIooSet 0 1 m) := by
    intro x y hx hy hmod
    simp only [mem_divisorIooSet_iff, divisorIooCount_one_eq_zero_iff_coprime]
    refine and_congr (iff_of_true hx hy) ?_
    constructor
    · intro hcop
      refine Nat.coprime_of_dvd fun p hp hpL hpy ↦ ?_
      have hpx : p ∣ x := (dvd_iff_dvd_of_mod_eq hpL hmod).mpr hpy
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpL hpx)
    · intro hcop
      refine Nat.coprime_of_dvd fun p hp hpL hpx ↦ ?_
      have hpy : p ∣ y := (dvd_iff_dvd_of_mod_eq hpL hmod).mp hpx
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpL hpy)
  classical
  have hcard : ((Finset.Icc 1 (smallLargePrimeLcm m)).filter
      (· ∈ divisorIooSet 0 1 m)).card =
      ((Finset.Icc 1 (smallLargePrimeLcm m)).filter (Nat.Coprime (smallLargePrimeLcm m))).card := by
    refine congrArg Finset.card (Finset.filter_congr fun x hx ↦ ?_)
    have hx0 : 0 < x := (Finset.mem_Icc.mp hx).1
    simp [mem_divisorIooSet_iff, divisorIooCount_one_eq_zero_iff_coprime, hx0]
  rw [divisorIooDensity_def, setAsymptoticDensity_of_periodic_pos_filter hL hper,
    hcard, card_filter_Icc_coprime_eq_totient]

/-- Exact formula $\delta_1(1, m) = A(m) / L(m)$ for all $m \in \mathbb{N}$. -/
theorem divisorIooDensity_one_one_eq_count_div (m : ℕ) :
    divisorIooDensity 1 1 m =
      (oneDivisorIooIccCount m : ℝ) / (smallLargePrimeLcm m : ℝ) := by
  have hL : 0 < smallLargePrimeLcm m := smallLargePrimeLcm_pos m
  have hper : ∀ ⦃x y : ℕ⦄, 0 < x → 0 < y →
      x % smallLargePrimeLcm m = y % smallLargePrimeLcm m →
      (x ∈ divisorIooSet 1 1 m ↔ y ∈ divisorIooSet 1 1 m) := by
    intro x y hx hy hmod
    simp only [mem_divisorIooSet_iff]
    exact and_congr (iff_of_true hx hy) (divisorIooCount_one_eq_one_mod_eq m hmod)
  classical
  have hcard : ((Finset.Icc 1 (smallLargePrimeLcm m)).filter
      (· ∈ divisorIooSet 1 1 m)).card = oneDivisorIooIccCount m := by
    rw [oneDivisorIooIccCount_def]
    refine congrArg Finset.card (Finset.filter_congr fun x hx ↦ ?_)
    have hx0 : 0 < x := (Finset.mem_Icc.mp hx).1
    simp [mem_divisorIooSet_iff, hx0]
  rw [divisorIooDensity_def, setAsymptoticDensity_of_periodic_pos_filter hL hper, hcard]

/-- Positivity of $\delta_0(1, m)$ for all $m \in \mathbb{N}$. -/
theorem divisorIooDensity_zero_one_pos (m : ℕ) : 0 < divisorIooDensity 0 1 m := by
  rw [divisorIooDensity_zero_one_eq_totient_div]
  exact div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (smallLargePrimeLcm_pos m)))
    (Nat.cast_pos.mpr (smallLargePrimeLcm_pos m))

/-- Period recurrence at an odd prime $p \ge 3$: $L(p + 1) = p L(p)$. -/
theorem smallLargePrimeLcm_prime_succ {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    smallLargePrimeLcm (p + 1) = p * smallLargePrimeLcm p := by
  rw [smallLargePrimeLcm_def, smallLargePrimeLcm_def]
  have hset : (Finset.Ioo 1 (p + 1)).filter Nat.Prime =
      insert p ((Finset.Ioo 1 p).filter Nat.Prime) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hq1, hqp1⟩, hq⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hqp1) with hlt | heq
      · exact Or.inr ⟨⟨hq1, hlt⟩, hq⟩
      · exact Or.inl heq
    · rintro (heq | ⟨⟨hq1, hqp⟩, hq⟩)
      · subst heq
        exact ⟨⟨hp.one_lt, Nat.lt_succ_self q⟩, hp⟩
      · exact ⟨⟨hq1, Nat.lt_succ_of_lt hqp⟩, hq⟩
  have hp_not : p ∉ (Finset.Ioo 1 p).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_Ioo, not_and]
    intro h
    omega
  have hp_sq : ¬ p ^ 2 < p + 1 := by
    have hmul : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
    have hsq : p ^ 2 = p * p := by ring
    omega
  rw [hset, Finset.prod_insert hp_not]
  simp only [hp_sq, ↓reduceIte, pow_one]
  congr 1
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  have hqp : q < p := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hq).1).2
  have hq_prime : Nat.Prime q := (Finset.mem_filter.mp hq).2
  have hne : q ^ 2 ≠ p := by
    intro heq
    have hdvd : q ∣ p := ⟨q, by linarith [show q ^ 2 = q * q by ring]⟩
    rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hqp_eq
    · exact hq_prime.ne_one h1
    · omega
  have hiff : q ^ 2 < p + 1 ↔ q ^ 2 < p := by omega
  simp [hiff]

/-- Totient recurrence at an odd prime $p \ge 3$: $\varphi(L(p + 1)) = (p - 1)\varphi(L(p))$. -/
theorem totient_smallLargePrimeLcm_prime_succ {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    Nat.totient (smallLargePrimeLcm (p + 1)) =
      (p - 1) * Nat.totient (smallLargePrimeLcm p) := by
  have hcop : Nat.Coprime p (smallLargePrimeLcm p) := by
    rw [hp.coprime_iff_not_dvd, prime_dvd_smallLargePrimeLcm_iff hp]
    omega
  rw [smallLargePrimeLcm_prime_succ hp hp3, Nat.totient_mul hcop, Nat.totient_prime hp]

/-- Prime-step count recurrence from Section 2: when $m - 1 = p$ is an odd prime ($p \ge 3$),
$A(p + 1) = A(p)(p - 1) + \varphi(L(p))$. -/
theorem oneDivisorIooIccCount_prime_succ {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    oneDivisorIooIccCount (p + 1) =
      oneDivisorIooIccCount p * (p - 1) + Nat.totient (smallLargePrimeLcm p) := by
  have hdens := divisorIooDensity_succ_prime_succ 0 hp (by omega : 1 < p)
  rw [divisorIooDensity_one_one_eq_count_div (p + 1),
    divisorIooDensity_one_one_eq_count_div p,
    divisorIooDensity_zero_one_eq_totient_div p,
    smallLargePrimeLcm_prime_succ hp hp3] at hdens
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hL_pos : (0 : ℝ) < (smallLargePrimeLcm p : ℝ) :=
    Nat.cast_pos.mpr (smallLargePrimeLcm_pos p)
  have hreal : (oneDivisorIooIccCount (p + 1) : ℝ) =
      (oneDivisorIooIccCount p : ℝ) * ((p : ℝ) - 1) +
        (Nat.totient (smallLargePrimeLcm p) : ℝ) := by
    rw [Nat.cast_mul] at hdens
    field_simp at hdens
    linarith
  have hcast : ((oneDivisorIooIccCount p * (p - 1) +
      Nat.totient (smallLargePrimeLcm p) : ℕ) : ℝ) =
      (oneDivisorIooIccCount p : ℝ) * ((p : ℝ) - 1) +
        (Nat.totient (smallLargePrimeLcm p) : ℝ) := by
    push_cast [hp.one_le]
    ring
  exact Nat.cast_injective (hreal.trans hcast.symm)

private lemma smallLargePrimeLcm_prime_sq_split {p : ℕ} (hp : Nat.Prime p) :
    ∃ M : ℕ, 0 < M ∧ Nat.Coprime p M ∧
      smallLargePrimeLcm (p ^ 2) = p * M ∧
      smallLargePrimeLcm (p ^ 2 + 1) = p ^ 2 * M ∧
      (∀ q : ℕ, Nat.Prime q → (q ∣ M ↔ q < p ^ 2 ∧ q ≠ p)) := by
  let S : Finset ℕ := ((Finset.Ioo 1 (p ^ 2)).filter Nat.Prime).erase p
  let M : ℕ := ∏ q ∈ S, q ^ (if q ^ 2 < p ^ 2 then 2 else 1)
  have hp_lt_sq : p < p ^ 2 := by
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hp_mem : p ∈ (Finset.Ioo 1 (p ^ 2)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hp.one_lt, hp_lt_sq⟩, hp⟩
  have hM_pos : 0 < M := Finset.prod_pos fun q hq ↦
    pow_pos (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2.pos _
  have hq_dvd_M : ∀ q : ℕ, Nat.Prime q → (q ∣ M ↔ q < p ^ 2 ∧ q ≠ p) := by
    intro q hq
    constructor
    · intro hdvd
      obtain ⟨r, hr, hr_dvd⟩ := hq.prime.exists_mem_finset_dvd hdvd
      have hqr : q = r := (Nat.prime_dvd_prime_iff_eq hq
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2).mp (hq.dvd_of_dvd_pow hr_dvd)
      subst hqr
      rcases Finset.mem_erase.mp hr with ⟨hne, hr_mem⟩
      exact ⟨(Finset.mem_Ioo.mp (Finset.mem_filter.mp hr_mem).1).2, hne⟩
    · rintro ⟨hq_lt, hne⟩
      have hr : q ∈ S := Finset.mem_erase.mpr
        ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hq.one_lt, hq_lt⟩, hq⟩⟩
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hr)
      split_ifs
      · exact dvd_pow_self q (by decide)
      · rw [pow_one]
  have hcop : Nat.Coprime p M := by
    rw [hp.coprime_iff_not_dvd, hq_dvd_M p hp]
    tauto
  have hL1 : smallLargePrimeLcm (p ^ 2) = p * M := by
    rw [smallLargePrimeLcm_def, ← Finset.mul_prod_erase _ _ hp_mem]
    simp only [lt_irrefl, ↓reduceIte, pow_one]
    rfl
  have hnot_prime_sq : ¬ Nat.Prime (p ^ 2) := Nat.Prime.not_prime_pow (by decide)
  have hset_eq : (Finset.Ioo 1 (p ^ 2 + 1)).filter Nat.Prime =
      (Finset.Ioo 1 (p ^ 2)).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨hq1, hq_le⟩, hq⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hq_le) with hlt | rfl
      · exact ⟨⟨hq1, hlt⟩, hq⟩
      · exact absurd hq hnot_prime_sq
    · rintro ⟨⟨hq1, hq_lt⟩, hq⟩
      exact ⟨⟨hq1, Nat.lt_succ_of_lt hq_lt⟩, hq⟩
  have hL2 : smallLargePrimeLcm (p ^ 2 + 1) = p ^ 2 * M := by
    rw [smallLargePrimeLcm_def, hset_eq, ← Finset.mul_prod_erase _ _ hp_mem]
    simp only [Nat.lt_succ_self, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hsq_ne : q ^ 2 ≠ p ^ 2 := fun heq ↦ hne (Nat.pow_left_injective (by decide) heq)
    have hiff : q ^ 2 < p ^ 2 + 1 ↔ q ^ 2 < p ^ 2 := by omega
    simp [hiff]
  exact ⟨M, hM_pos, hcop, hL1, hL2, hq_dvd_M⟩

private lemma card_filter_Icc_mul_periodic {L p : ℕ} (hL : 0 < L)
    {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ x₁ x₂ : ℕ, x₁ % L = x₂ % L → (P x₁ ↔ P x₂)) :
    ((Finset.Icc 1 (L * p)).filter P).card = p * ((Finset.Icc 1 L).filter P).card := by
  let S₁ : Finset ℕ := (Finset.Icc 1 L).filter P
  let S₂ : Finset ℕ := (Finset.Icc 1 (L * p)).filter P
  let T : Finset (ℕ × ℕ) := Finset.range p ×ˢ S₁
  let f : ℕ × ℕ → ℕ := fun kr ↦ kr.1 * L + kr.2
  change S₂.card = p * S₁.card
  have himg : T.image f = S₂ := by
    ext x
    simp only [T, S₁, S₂, f, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨k, r⟩, ⟨hk, ⟨hr1, hrL⟩, hrP⟩, rfl⟩
      dsimp only
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have h1 : (k + 1) * L ≤ p * L := Nat.mul_le_mul_right L hk
        rw [Nat.add_mul, one_mul, mul_comm p L] at h1
        omega
      · exact (hP (k * L + r) r (Nat.mul_add_mod' k L r)).mpr hrP
    · rintro ⟨⟨hx1, hxLp⟩, hxP⟩
      let k : ℕ := (x - 1) / L
      let r : ℕ := (x - 1) % L + 1
      have hdiv : k * L + r = x := by
        have hdm := Nat.div_add_mod (x - 1) L
        dsimp only [k, r]
        rw [mul_comm] at hdm
        omega
      have hk : k < p := by
        dsimp only [k]
        rw [Nat.div_lt_iff_lt_mul hL, mul_comm p L]
        omega
      have hr1 : 1 ≤ r := by omega
      have hrL : r ≤ L := by
        dsimp only [r]
        have hlt := Nat.mod_lt (x - 1) hL
        omega
      have hrP : P r := by
        refine (hP x r ?_).mp hxP
        conv_lhs => rw [← hdiv]
        exact Nat.mul_add_mod' k L r
      exact ⟨(k, r), ⟨hk, ⟨hr1, hrL⟩, hrP⟩, hdiv⟩
  have hinj : Set.InjOn f (T : Set (ℕ × ℕ)) := by
    rintro ⟨k₁, r₁⟩ h₁ ⟨k₂, r₂⟩ h₂ heq
    simp only [T, S₁, Finset.coe_product, Finset.coe_range, Finset.coe_filter,
      Set.mem_prod, Set.mem_Iio, Finset.mem_Icc] at h₁ h₂
    dsimp only [f] at heq
    have hr1_ge : 1 ≤ r₁ := h₁.2.1.1
    have hr1_le : r₁ ≤ L := h₁.2.1.2
    have hr2_ge : 1 ≤ r₂ := h₂.2.1.1
    have hr2_le : r₂ ≤ L := h₂.2.1.2
    have heq' : k₁ * L + (r₁ - 1) = k₂ * L + (r₂ - 1) := by omega
    have hr1_lt : r₁ - 1 < L := by omega
    have hr2_lt : r₂ - 1 < L := by omega
    have hmod := congrArg (· % L) heq'
    rw [Nat.mul_add_mod', Nat.mul_add_mod', Nat.mod_eq_of_lt hr1_lt,
      Nat.mod_eq_of_lt hr2_lt] at hmod
    have hr_eq : r₁ = r₂ := by omega
    have hk_eq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_right hL (by omega)
    exact Prod.ext hk_eq hr_eq
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]

/-- Prime-square step identity from Section 2: for every prime $p$,
$\delta_1(1, p^2 + 1) = \delta_1(1, p^2) - \frac{1}{p(p - 1)} \delta_0(1, p^2)$ and
$\delta_0(1, p^2 + 1) = \delta_0(1, p^2)$. -/
theorem divisorIooDensity_one_one_prime_sq_succ {p : ℕ} (hp : Nat.Prime p) :
    divisorIooDensity 0 1 (p ^ 2 + 1) = divisorIooDensity 0 1 (p ^ 2) ∧
      divisorIooDensity 1 1 (p ^ 2 + 1) =
        divisorIooDensity 1 1 (p ^ 2) - (1 / ((p : ℝ) * ((p : ℝ) - 1))) *
          divisorIooDensity 0 1 (p ^ 2) := by
  obtain ⟨M, hM_pos, hcop, hL1, hL2, hq_dvd_M⟩ := smallLargePrimeLcm_prime_sq_split hp
  have hp_lt_sq : p < p ^ 2 := by
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have h1_lt_p2 : 1 < p ^ 2 := lt_trans hp.one_lt hp_lt_sq
  have htot1 : Nat.totient (smallLargePrimeLcm (p ^ 2)) = (p - 1) * Nat.totient M := by
    rw [hL1, Nat.totient_mul hcop, Nat.totient_prime hp]
  have htot2 : Nat.totient (smallLargePrimeLcm (p ^ 2 + 1)) = p * (p - 1) * Nat.totient M := by
    have hcop2 : Nat.Coprime (p ^ 2) M := hcop.pow_left 2
    rw [hL2, Nat.totient_mul hcop2, Nat.totient_prime_pow hp (by decide : 0 < 2)]
    ring
  have hdens0 : divisorIooDensity 0 1 (p ^ 2 + 1) = divisorIooDensity 0 1 (p ^ 2) := by
    rw [divisorIooDensity_zero_one_eq_totient_div, divisorIooDensity_zero_one_eq_totient_div,
      htot1, htot2, hL1, hL2]
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    push_cast
    field_simp
  refine ⟨hdens0, ?_⟩
  let L₁ : ℕ := smallLargePrimeLcm (p ^ 2)
  let L₂ : ℕ := smallLargePrimeLcm (p ^ 2 + 1)
  have hL₁_pos : 0 < L₁ := smallLargePrimeLcm_pos (p ^ 2)
  have hL₂_eq : L₂ = L₁ * p := by
    dsimp only [L₁, L₂]
    rw [hL1, hL2]
    ring
  have hper₁ : ∀ x₁ x₂ : ℕ, x₁ % L₁ = x₂ % L₁ →
      (divisorIooCount 1 (p ^ 2) x₁ = 1 ↔ divisorIooCount 1 (p ^ 2) x₂ = 1) :=
    fun x₁ x₂ hmod ↦ divisorIooCount_one_eq_one_mod_eq (p ^ 2) hmod
  have hstep_count : ∀ x : ℕ, divisorIooCount 1 (p ^ 2 + 1) x = 1 ↔
      divisorIooCount 1 (p ^ 2) x = 1 ∧ ¬ p ^ 2 ∣ x := by
    intro x
    rw [divisorIooCount_succ_right h1_lt_p2 x]
    by_cases hdiv : p ^ 2 ∣ x
    · simp only [hdiv, ↓reduceIte, iff_false, not_true_eq_false, and_false]
      intro hsum
      have hp_dvd : p ∣ x := dvd_trans (dvd_pow_self p (by decide)) hdiv
      have hp_mem : p ∈ (Finset.Ioo 1 (p ^ 2)).filter (· ∣ x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hp.one_lt, hp_lt_sq⟩, hp_dvd⟩
      have hpos : 0 < divisorIooCount 1 (p ^ 2) x :=
        Finset.card_pos.mpr ⟨p, hp_mem⟩
      omega
    · simp [hdiv]
  let U : Finset ℕ := (Finset.Icc 1 (L₁ * p)).filter (fun x ↦ divisorIooCount 1 (p ^ 2) x = 1)
  let V : Finset ℕ := (Finset.Icc 1 (L₁ * p)).filter (fun x ↦ divisorIooCount 1 (p ^ 2 + 1) x = 1)
  let W : Finset ℕ :=
    (Finset.Icc 1 (L₁ * p)).filter (fun x ↦ divisorIooCount 1 (p ^ 2) x = 1 ∧ p ^ 2 ∣ x)
  have hdisj : Disjoint V W := by
    rw [Finset.disjoint_left]
    intro x hxV hxW
    exact ((hstep_count x).mp (Finset.mem_filter.mp hxV).2).2 (Finset.mem_filter.mp hxW).2.2
  have hunion : U = V ∪ W := by
    ext x
    simp only [U, V, W, Finset.mem_filter, Finset.mem_union, hstep_count]
    tauto
  have hU_card : U.card = p * oneDivisorIooIccCount (p ^ 2) :=
    card_filter_Icc_mul_periodic hL₁_pos hper₁
  have hV_card : V.card = oneDivisorIooIccCount (p ^ 2 + 1) := by
    dsimp only [V]
    rw [← hL₂_eq, oneDivisorIooIccCount_def]
  have hW_img : W = ((Finset.Icc 1 M).filter (Nat.Coprime M)).image (fun z ↦ p ^ 2 * z) := by
    have hL1p : L₁ * p = p ^ 2 * M := by
      dsimp only [L₁]
      rw [hL1]
      ring
    ext x
    simp only [W, hL1p, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hx1, hxM⟩, hcnt, ⟨z, rfl⟩⟩
      have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
      have hz1 : 1 ≤ z := by
        by_contra! hz0
        have hz_eq : z = 0 := by omega
        subst hz_eq
        omega
      have hzM : z ≤ M := Nat.le_of_mul_le_mul_left hxM hp2_pos
      refine ⟨z, ⟨⟨hz1, hzM⟩, ?_⟩, rfl⟩
      refine Nat.coprime_of_dvd fun q hq hqM hqz ↦ ?_
      obtain ⟨hq_lt, hqp⟩ := (hq_dvd_M q hq).mp hqM
      have hp_mem : p ∈ (Finset.Ioo 1 (p ^ 2)).filter (· ∣ p ^ 2 * z) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hp.one_lt, hp_lt_sq⟩,
          dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) z⟩
      have hq_mem : q ∈ (Finset.Ioo 1 (p ^ 2)).filter (· ∣ p ^ 2 * z) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hq.one_lt, hq_lt⟩, dvd_mul_of_dvd_right hqz _⟩
      have hsub : ({p, q} : Finset ℕ) ⊆ (Finset.Ioo 1 (p ^ 2)).filter (· ∣ p ^ 2 * z) := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact hp_mem
        · exact hq_mem
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hqp.symm] at hle
      rw [divisorIooCount_def] at hcnt
      omega
    · rintro ⟨z, ⟨⟨hz1, hzM⟩, hcop_z⟩, rfl⟩
      have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
      refine ⟨⟨Nat.mul_pos hp2_pos hz1, Nat.mul_le_mul_left (p ^ 2) hzM⟩, ?_, dvd_mul_right _ _⟩
      have hfilt : (Finset.Ioo 1 (p ^ 2)).filter (· ∣ p ^ 2 * z) = {p} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hd1, hdp2⟩, hd_dvd⟩
          have hpf_sub : d.primeFactors ⊆ {p} := by
            intro q hq
            rw [Nat.mem_primeFactors] at hq
            rw [Finset.mem_singleton]
            by_contra hqp
            have hq_lt : q < p ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hq.2.1) hdp2
            have hqM : q ∣ M := (hq_dvd_M q hq.1).mpr ⟨hq_lt, hqp⟩
            have hq_mul : q ∣ p ^ 2 * z := dvd_trans hq.2.1 hd_dvd
            rcases hq.1.dvd_mul.mp hq_mul with hqp2 | hqz
            · rcases hp.eq_one_or_self_of_dvd q (hq.1.dvd_of_dvd_pow hqp2) with h1 | hsame
              · exact hq.1.ne_one h1
              · exact hqp hsame
            · exact hq.1.not_dvd_one (hcop_z.gcd_eq_one ▸ Nat.dvd_gcd hqM hqz)
          have hd_eq : d = p ^ d.factorization p := by
            conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : d ≠ 0)]
            rw [Finset.prod_subset hpf_sub (fun q _ hq_not ↦ by
              rw [Finsupp.notMem_support_iff.mp hq_not, pow_zero]),
              Finset.prod_singleton]
          set k : ℕ := d.factorization p
          rcases lt_trichotomy k 1 with hk0 | hk1 | hk2
          · have hk_zero : k = 0 := by omega
            rw [hd_eq, hk_zero, pow_zero] at hd1
            omega
          · rw [hd_eq, hk1, pow_one]
          · have hpow_le : p ^ 2 ≤ p ^ k := pow_le_pow_right₀ hp.one_le hk2
            rw [← hd_eq] at hpow_le
            omega
        · rintro heq
          subst heq
          exact ⟨⟨hp.one_lt, hp_lt_sq⟩, dvd_mul_of_dvd_left (dvd_pow_self d (by decide)) z⟩
      rw [divisorIooCount_def, hfilt, Finset.card_singleton]
  have hW_card : W.card = Nat.totient M := by
    have hinj : Function.Injective (fun z : ℕ ↦ p ^ 2 * z) :=
      mul_right_injective₀ (pow_ne_zero 2 hp.ne_zero)
    rw [hW_img, Finset.card_image_of_injective _ hinj, card_filter_Icc_coprime_eq_totient]
  have hcount_eq : oneDivisorIooIccCount (p ^ 2 + 1) + Nat.totient M =
      p * oneDivisorIooIccCount (p ^ 2) := by
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, hU_card, hV_card, hW_card] at hc
    exact hc.symm
  rw [divisorIooDensity_one_one_eq_count_div (p ^ 2 + 1),
    divisorIooDensity_one_one_eq_count_div (p ^ 2),
    divisorIooDensity_zero_one_eq_totient_div (p ^ 2),
    htot1, hL1, hL2]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hreal : (oneDivisorIooIccCount (p ^ 2 + 1) : ℝ) + (Nat.totient M : ℝ) =
      (p : ℝ) * (oneDivisorIooIccCount (p ^ 2) : ℝ) := by
    exact_mod_cast hcount_eq
  push_cast [hp.one_le]
  field_simp
  linarith

end SmallBoundaryStep

end Papers.arxiv_2501_10333

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Es-said En-naoui, "Arithmetic and
   Asymptotic Properties of Restricted Totient Sums", arXiv:2509.07004 (v1),
   https://arxiv.org/abs/2509.07004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Papers.arxiv_2509_07004.Defs

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Exact Identities, Congruences, and Generating Functions for Restricted Totient Sums

This module formalizes the exact arithmetic identities, congruence theorems, and finite
generating function formulas in Sections 2.4, 3, and 4 of Es-said En-naoui,
*Arithmetic and Asymptotic Properties of Restricted Totient Sums* (`arXiv:2509.07004v1`).

## Main declarations

- `divisibleTotientSum_eq_sum_Icc`, `divisibleTotientSum_eq_totientMulPartialSum`:
  representation $\Delta(N, p) = \sum_{m=1}^{\lfloor N/p \rfloor} \varphi(pm)$.
- `divisibleTotientSum_eq_mul_sum_log`, `divisibleTotientSum_eq_mul_sum_of_lt_pow`:
  recursive summatory expansion
  $\Delta(n, p) = (p - 1) \sum_{\alpha=1}^{\lfloor \ln n / \ln p \rfloor}
  \Psi(\lfloor n / p^\alpha \rfloor)$.
- `divisibleTotientSum_succ_sub`, `cast_divisibleTotientSum_succ_sub`:
  finite-difference recurrence for $\Delta(n + 1, p) - \Delta(n, p)$.
- `sub_one_dvd_divisibleTotientSum`, `divisibleTotientSum_modEq_zero`:
  congruence $\Delta(n, p) \equiv 0 \pmod{p - 1}$ for every prime $p$.
- `sum_primes_divisibleTotientSum`, `tsum_primes_divisibleTotientSum`:
  prime-sum identity $\sum_p \Delta(n, p) = \sum_{k=1}^n \varphi(k)\,\omega(k)$.
- `sum_gcd_mul_totient`:
  gcd-weighted identity $\sum_{k=1}^n \gcd(k, p)\,\varphi(k) = \Psi(n) + (p - 1)\,\Delta(n, p)$.
- `sum_divisibleTotientSum_mul_pow`, `sum_divisibleTotientSum_eq`:
  truncated ordinary generating function identities for $\Delta(n, p)$ at $x \ne 1$ and $x = 1$.

## Source correspondence

- `Totient_Sums.tex` (`arXiv:2509.07004v1`):
  - Section 2.4 Lemma `\label{lem_sum_delta}` (`Totient_Sums.tex:158-165`):
    `divisibleTotientSum_eq_mul_sum_log`, `divisibleTotientSum_eq_mul_sum_of_lt_pow`.
  - Section 3 Proposition `\label{prop:diff-Delta}` (`Totient_Sums.tex:175-198`):
    `divisibleTotientSum_succ_sub`, `cast_divisibleTotientSum_succ_sub`.
  - Section 3 Proposition `\label{lem:Delta_divides_pminus1}` (`Totient_Sums.tex:202-226`):
    `divisibleTotientSum_eq_sum_Icc`, `sub_one_dvd_divisibleTotientSum`,
    `divisibleTotientSum_modEq_zero`.
  - Section 4 Proposition `\label{lem:sumDelta_omega}` (`Totient_Sums.tex:235-274`):
    `sum_primes_divisibleTotientSum`, `tsum_primes_divisibleTotientSum`.
  - Section 4 Proposition (Identity 19, `Totient_Sums.tex:278-314`):
    `sum_gcd_mul_totient`.
  - Section 4 Proposition `\label{prop:ogf-Delta}` (`Totient_Sums.tex:316-350`):
    `sum_divisibleTotientSum_mul_pow`, `sum_divisibleTotientSum_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_07004

section MultipleRepresentation

/-- Representation of $\Delta(N, p)$ as a sum over multiples $pm \le N$:
`divisibleTotientSum N p = ∑ m ∈ Finset.Icc 1 (N / p), (p * m).totient`. -/
theorem divisibleTotientSum_eq_sum_Icc (N p : ℕ) (hp : 0 < p) :
    divisibleTotientSum N p = ∑ m ∈ Finset.Icc 1 (N / p), (p * m).totient := by
  rw [divisibleTotientSum_def]
  refine Finset.sum_bij (fun n _ ↦ n / p) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    rcases hn with ⟨⟨hn1, hnN⟩, hdvd⟩
    exact ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hp, Nat.div_le_div_right hnN⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter] at ha hb
    rw [← Nat.mul_div_cancel' ha.2, ← Nat.mul_div_cancel' hb.2, hab]
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    have hmN : p * m ≤ N := by
      have h1 := (Nat.le_div_iff_mul_le hp).mp hm.2
      linarith [mul_comm m p]
    refine ⟨p * m, ?_, Nat.mul_div_cancel_left m hp⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.mul_pos hp hm.1, hmN⟩, dvd_mul_right p m⟩
  · intro n hn
    simp only [Finset.mem_filter] at hn
    rw [Nat.mul_div_cancel' hn.2]

/-- Bridge between `divisibleTotientSum N p` and `Nat.totientMulPartialSum p (N / p)`. -/
theorem divisibleTotientSum_eq_totientMulPartialSum (N p : ℕ) (hp : 0 < p) :
    divisibleTotientSum N p = Nat.totientMulPartialSum p (N / p) := by
  rw [divisibleTotientSum_eq_sum_Icc N p hp, Nat.totientMulPartialSum_def]

/-- When `N < p`, `divisibleTotientSum N p = 0`. -/
theorem divisibleTotientSum_of_lt {N p : ℕ} (hp : 0 < p) (hNp : N < p) :
    divisibleTotientSum N p = 0 := by
  rw [divisibleTotientSum_eq_sum_Icc N p hp, Nat.div_eq_of_lt hNp]
  simp

end MultipleRepresentation

section RecursiveSumExpansion

private lemma sum_range_totient_prime_pow {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 1 ≤ j) :
    ∑ β ∈ Finset.range j, (p ^ β).totient = p ^ (j - 1) := by
  have hsum := Nat.sum_totient (p ^ (j - 1))
  rw [Nat.divisors_prime_pow hp] at hsum
  have hj1 : j - 1 + 1 = j := by omega
  rw [hj1, Finset.sum_map] at hsum
  simpa using hsum

/-- Recursive summatory identity for $\Delta(n, p)$ valid for any truncation bound `L`
satisfying `n < p ^ (L + 1)`:
$\Delta(n, p) = (p - 1) \sum_{j=1}^{L} \Psi(\lfloor n / p^j \rfloor)$. -/
theorem divisibleTotientSum_eq_mul_sum_of_lt_pow {p : ℕ} (hp : p.Prime) {n L : ℕ}
    (hnL : n < p ^ (L + 1)) :
    divisibleTotientSum n p =
      (p - 1) * ∑ j ∈ Finset.Icc 1 L, Nat.totientPartialSum (n / p ^ j) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · let S := (Finset.Icc 1 n).filter (fun k ↦ p ∣ k)
    let S₁ := (Finset.Icc 1 L).sigma (fun j ↦ Finset.Icc 1 (n / p ^ j))
    have hsigma : (∑ j ∈ Finset.Icc 1 L, Nat.totientPartialSum (n / p ^ j)) =
        ∑ z ∈ S₁, z.2.totient := by
      simp_rw [Nat.totientPartialSum_def]
      exact Finset.sum_sigma' (Finset.Icc 1 L) (fun j ↦ Finset.Icc 1 (n / p ^ j))
        (fun _ m ↦ m.totient)
    have hmaps : ∀ z ∈ S₁, p ^ z.1 * z.2 ∈ S := by
      rintro ⟨α, m⟩ hz
      simp only [S₁, Finset.mem_sigma, Finset.mem_Icc] at hz
      rcases hz with ⟨⟨hα1, _⟩, ⟨hm1, hmdiv⟩⟩
      have hpα_pos : 0 < p ^ α := pow_pos hp.pos α
      have hmul_le : p ^ α * m ≤ n := by
        have h1 := (Nat.le_div_iff_mul_le hpα_pos).mp hmdiv
        linarith [mul_comm m (p ^ α)]
      have hdvd : p ∣ p ^ α * m :=
        dvd_mul_of_dvd_left (dvd_pow_self p (by omega : α ≠ 0)) m
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.mul_pos hpα_pos hm1, hmul_le⟩, hdvd⟩
    have hfib := Finset.sum_fiberwise_of_maps_to (g := fun z : (α : ℕ) × ℕ ↦ p ^ z.1 * z.2)
      (f := fun z : (α : ℕ) × ℕ ↦ z.2.totient) hmaps
    rw [divisibleTotientSum_def, hsigma, ← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk with ⟨⟨hk1, hkn⟩, hdvd_k⟩
    set j : ℕ := k.factorization p
    set r : ℕ := k / p ^ j
    have hk0 : k ≠ 0 := by omega
    have hj1 : 1 ≤ j := hp.factorization_pos_of_dvd hk0 hdvd_k
    have hpj_dvd : p ^ j ∣ k := Nat.ordProj_dvd k p
    have hk_eq : k = p ^ j * r := (Nat.mul_div_cancel' hpj_dvd).symm
    have hr_not_dvd : ¬p ∣ r := Nat.not_dvd_ordCompl hp hk0
    have hr1 : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd (by omega) hpj_dvd) (pow_pos hp.pos j)
    have hjL : j ≤ L := by
      have hpj_lt : p ^ j < p ^ (L + 1) := by
        calc p ^ j ≤ p ^ j * r := Nat.le_mul_of_pos_right (p ^ j) hr1
          _ = k := hk_eq.symm
          _ ≤ n := hkn
          _ < p ^ (L + 1) := hnL
      have hlt := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpj_lt
      omega
    have hfiber_sum : (∑ z ∈ S₁ with p ^ z.1 * z.2 = k, z.2.totient) =
        ∑ α ∈ Finset.Icc 1 j, (p ^ (j - α) * r).totient := by
      refine Finset.sum_bij (fun z _ ↦ z.1) ?_ ?_ ?_ ?_
      · rintro ⟨α, m⟩ hz
        simp only [S₁, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hz ⊢
        rcases hz with ⟨⟨⟨hα1, _⟩, _⟩, hprod⟩
        refine ⟨hα1, ?_⟩
        by_contra hgt
        have hle : j + 1 ≤ α := by omega
        have hdvd1 : p ^ (j + 1) ∣ p ^ α * m :=
          dvd_mul_of_dvd_left (pow_dvd_pow p hle) m
        rw [hprod, hk_eq, pow_succ] at hdvd1
        have hdvd2 : p ^ j * p ∣ p ^ j * r := hdvd1
        have hdvd_r : p ∣ r := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos j)).mp hdvd2
        exact hr_not_dvd hdvd_r
      · rintro ⟨α₁, m₁⟩ hz₁ ⟨α₂, m₂⟩ hz₂ hα_eq
        simp only at hα_eq
        simp only [Finset.mem_filter] at hz₁ hz₂
        have hmul_eq : p ^ α₁ * m₁ = p ^ α₁ * m₂ := by
          rw [hz₁.2, hα_eq, hz₂.2]
        have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos α₁) hmul_eq
        exact Sigma.ext hα_eq (heq_of_eq hm_eq)
      · intro α hα
        simp only [Finset.mem_Icc] at hα
        refine ⟨⟨α, p ^ (j - α) * r⟩, ?_, rfl⟩
        have hprod : p ^ α * (p ^ (j - α) * r) = k := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hα.2, ← hk_eq]
        have hpα_pos : 0 < p ^ α := pow_pos hp.pos α
        have hm1 : 1 ≤ p ^ (j - α) * r := Nat.mul_pos (pow_pos hp.pos _) hr1
        have hmdiv : p ^ (j - α) * r ≤ n / p ^ α := by
          rw [Nat.le_div_iff_mul_le hpα_pos, mul_comm, hprod]
          exact hkn
        simp only [S₁, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc]
        exact ⟨⟨⟨hα.1, hα.2.trans hjL⟩, ⟨hm1, hmdiv⟩⟩, hprod⟩
      · rintro ⟨α, m⟩ hz
        simp only [Finset.mem_filter] at hz
        have hprod : p ^ α * m = p ^ α * (p ^ (j - α) * r) := by
          rw [hz.2, hk_eq, ← mul_assoc, ← pow_add]
          have hle : α ≤ j := by
            by_contra hgt
            have hle' : j + 1 ≤ α := by omega
            have hdvd1 : p ^ (j + 1) ∣ p ^ α * m :=
              dvd_mul_of_dvd_left (pow_dvd_pow p hle') m
            rw [hz.2, hk_eq, pow_succ] at hdvd1
            exact hr_not_dvd ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos j)).mp hdvd1)
          rw [Nat.add_sub_of_le hle]
        have hm_eq : m = p ^ (j - α) * r :=
          Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos α) hprod
        rw [hm_eq]
    rw [hfiber_sum]
    have hcop_r : ∀ β : ℕ, (p ^ β).Coprime r := fun β ↦
      (hp.coprime_iff_not_dvd.mpr hr_not_dvd).pow_left β
    have hfactor : (∑ α ∈ Finset.Icc 1 j, (p ^ (j - α) * r).totient) =
        (∑ β ∈ Finset.range j, (p ^ β).totient) * r.totient := by
      have h1 : (∑ α ∈ Finset.Icc 1 j, (p ^ (j - α) * r).totient) =
          (∑ α ∈ Finset.Icc 1 j, (p ^ (j - α)).totient) * r.totient := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ Nat.totient_mul (hcop_r (j - α))
      rw [h1]
      congr 1
      refine Finset.sum_bij (fun α _ ↦ j - α) ?_ ?_ ?_ ?_
      · intro α hα
        simp only [Finset.mem_Icc, Finset.mem_range] at hα ⊢
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_Icc] at ha hb
        omega
      · intro β hβ
        simp only [Finset.mem_range] at hβ
        exact ⟨j - β, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _
        rfl
    rw [hfactor, sum_range_totient_prime_pow hp hj1]
    calc k.totient
        = (p ^ j * r).totient := by rw [← hk_eq]
      _ = (p ^ j).totient * r.totient := Nat.totient_mul (hcop_r j)
      _ = (p ^ (j - 1) * (p - 1)) * r.totient := by rw [Nat.totient_prime_pow hp (by omega : 0 < j)]
      _ = (p - 1) * (p ^ (j - 1) * r.totient) := by ring

/-- Lemma `\label{lem_sum_delta}`: for any prime `p` and positive integer `n ≥ 1`,
$\Delta(n, p) = (p - 1) \sum_{\alpha=1}^{\lfloor \ln n / \ln p \rfloor}
\Psi(\lfloor n / p^\alpha \rfloor)$. -/
theorem divisibleTotientSum_eq_mul_sum_log {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    divisibleTotientSum n p =
      (p - 1) * ∑ α ∈ Finset.Icc 1 ⌊Real.log n / Real.log p⌋₊,
        Nat.totientPartialSum (n / p ^ α) := by
  refine divisibleTotientSum_eq_mul_sum_of_lt_pow hp ?_
  set L : ℕ := ⌊Real.log n / Real.log p⌋₊
  have hp_pos : 0 < p := hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp : 0 < Real.log p := Real.log_pos hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlt_floor : Real.log n / Real.log p < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlog_lt : Real.log n < Real.log ((p ^ (L + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hlogp).mp hlt_floor
  have hreal_lt : (n : ℝ) < ((p ^ (L + 1) : ℕ) : ℝ) :=
    (Real.log_lt_log_iff hn_pos (by positivity)).mp hlog_lt
  exact_mod_cast hreal_lt

end RecursiveSumExpansion

section CongruenceProperties

/-- Proposition `\label{prop:diff-Delta}` on `ℕ`:
`divisibleTotientSum (n + 1) p - divisibleTotientSum n p` equals `(n + 1).totient` if `p ∣ n + 1`
and `0` otherwise. -/
theorem divisibleTotientSum_succ_sub (n p : ℕ) :
    divisibleTotientSum (n + 1) p - divisibleTotientSum n p =
      if p ∣ n + 1 then (n + 1).totient else 0 := by
  rw [divisibleTotientSum_def, divisibleTotientSum_def]
  have hsplit : (Finset.Icc 1 (n + 1)).filter (fun k ↦ p ∣ k) =
      if p ∣ n + 1 then insert (n + 1) ((Finset.Icc 1 n).filter (fun k ↦ p ∣ k))
      else (Finset.Icc 1 n).filter (fun k ↦ p ∣ k) := by
    split_ifs with hdvd
    · ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hk1, hkn1⟩, hk_dvd⟩
        rcases eq_or_lt_of_le hkn1 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hk1, by omega⟩, hk_dvd⟩
      · rintro (rfl | ⟨⟨hk1, hkn⟩, hk_dvd⟩)
        · exact ⟨⟨by omega, le_rfl⟩, hdvd⟩
        · exact ⟨⟨hk1, by omega⟩, hk_dvd⟩
    · ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, and_congr_left_iff]
      intro hk_dvd
      constructor
      · rintro ⟨hk1, hkn1⟩
        refine ⟨hk1, ?_⟩
        rcases eq_or_lt_of_le hkn1 with rfl | hlt
        · exact absurd hk_dvd hdvd
        · omega
      · rintro ⟨hk1, hkn⟩
        exact ⟨hk1, by omega⟩
  rw [hsplit]
  split_ifs with hdvd
  · have hnotMem : n + 1 ∉ (Finset.Icc 1 n).filter (fun k ↦ p ∣ k) := by
      simp
    rw [Finset.sum_insert hnotMem]
    omega
  · simp

/-- Proposition `\label{prop:diff-Delta}` in `ℤ`:
`(divisibleTotientSum (n + 1) p : ℤ) - (divisibleTotientSum n p : ℤ)` equals `((n + 1).totient : ℤ)`
if `p ∣ n + 1` and `0` otherwise. -/
theorem cast_divisibleTotientSum_succ_sub (n p : ℕ) :
    (divisibleTotientSum (n + 1) p : ℤ) - (divisibleTotientSum n p : ℤ) =
      if p ∣ n + 1 then ((n + 1).totient : ℤ) else 0 := by
  have hle : divisibleTotientSum n p ≤ divisibleTotientSum (n + 1) p := by
    rw [divisibleTotientSum_def, divisibleTotientSum_def]
    exact Finset.sum_le_sum_of_subset
      (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.le_succ n)))
  have hnat := divisibleTotientSum_succ_sub n p
  split_ifs at hnat ⊢ <;> omega

/-- Proposition `\label{lem:Delta_divides_pminus1}`: for every prime `p` and `n : ℕ`,
`p - 1` divides `divisibleTotientSum n p`. -/
theorem sub_one_dvd_divisibleTotientSum {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p - 1) ∣ divisibleTotientSum n p := by
  rw [divisibleTotientSum_eq_sum_Icc n p hp.pos]
  refine Finset.dvd_sum fun m hm ↦ ?_
  have hm0 : m ≠ 0 := by
    have hm1 := (Finset.mem_Icc.mp hm).1
    omega
  set a : ℕ := m.factorization p
  set r : ℕ := m / p ^ a
  have hpa_dvd : p ^ a ∣ m := Nat.ordProj_dvd m p
  have hm_eq : m = p ^ a * r := (Nat.mul_div_cancel' hpa_dvd).symm
  have hr_not_dvd : ¬p ∣ r := Nat.not_dvd_ordCompl hp hm0
  have hcop : (p ^ (a + 1)).Coprime r :=
    (hp.coprime_iff_not_dvd.mpr hr_not_dvd).pow_left (a + 1)
  have hpm_eq : p * m = p ^ (a + 1) * r := by
    rw [hm_eq, pow_succ', mul_assoc]
  rw [hpm_eq, Nat.totient_mul hcop, Nat.totient_prime_pow_succ hp a]
  exact ⟨p ^ a * r.totient, by ring⟩

/-- Modular congruence formulation of Proposition `\label{lem:Delta_divides_pminus1}`:
`divisibleTotientSum n p ≡ 0 [MOD p - 1]`. -/
theorem divisibleTotientSum_modEq_zero {p : ℕ} (hp : p.Prime) (n : ℕ) :
    divisibleTotientSum n p ≡ 0 [MOD p - 1] :=
  Nat.modEq_zero_iff_dvd.mpr (sub_one_dvd_divisibleTotientSum hp n)

end CongruenceProperties

section ArithmeticConnections

/-- Proposition `\label{lem:sumDelta_omega}` (finite sum over primes `p ≤ n`):
$\sum_{p \le n} \Delta(n, p) = \sum_{k=1}^n \varphi(k)\,\omega(k)$. -/
theorem sum_primes_divisibleTotientSum (n : ℕ) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, divisibleTotientSum n p =
      ∑ k ∈ Finset.Icc 1 n, k.totient * ArithmeticFunction.cardDistinctFactors k := by
  have hrewrite : (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, divisibleTotientSum n p) =
      ∑ p ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
        if p.Prime ∧ p ∣ k then k.totient else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [divisibleTotientSum_def, Finset.sum_filter]
    split_ifs with hp
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hdvd : p ∣ k <;> simp [hp, hdvd]
    · simp [hp]
  rw [hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_mem := Finset.mem_Icc.mp hk
  have hk0 : k ≠ 0 := by omega
  have hinner : (∑ p ∈ Finset.Icc 1 n, if p.Prime ∧ p ∣ k then k.totient else 0) =
      ∑ _p ∈ k.primeFactors, k.totient := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_, _⟩, hp, hdvd⟩
      exact ⟨hp, hdvd, hk0⟩
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨⟨hp.one_lt.le, (Nat.le_of_dvd hk_mem.1 hdvd).trans hk_mem.2⟩, hp, hdvd⟩
  rw [hinner, Finset.sum_const, smul_eq_mul, mul_comm,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]

/-- Proposition `\label{lem:sumDelta_omega}` as an infinite sum over all primes:
$\sum_{p} \Delta(n, p) = \sum_{k=1}^n \varphi(k)\,\omega(k)$. -/
theorem tsum_primes_divisibleTotientSum (n : ℕ) :
    ∑' p : {p : ℕ // p.Prime}, divisibleTotientSum n p.1 =
      ∑ k ∈ Finset.Icc 1 n, k.totient * ArithmeticFunction.cardDistinctFactors k := by
  let S : Finset {p : ℕ // p.Prime} :=
    ((Finset.Icc 1 n).filter Nat.Prime).attach.map
      ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩, fun a b h ↦ by
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext h⟩
  have hsupp : ∀ p : {p : ℕ // p.Prime}, p ∉ S → divisibleTotientSum n p.1 = 0 := by
    intro p hpS
    have hgt : n < p.1 := by
      by_contra hle
      apply hpS
      refine Finset.mem_map.mpr ⟨⟨p.1, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨p.2.one_lt.le, by omega⟩, p.2⟩⟩, Finset.mem_attach _ _, rfl⟩
    exact divisibleTotientSum_of_lt p.2.pos hgt
  rw [tsum_eq_sum hsupp, ← sum_primes_divisibleTotientSum n, Finset.sum_map]
  exact Finset.sum_attach ((Finset.Icc 1 n).filter Nat.Prime)
    (fun p ↦ divisibleTotientSum n p)

/-- Identity 19 (Section 4): for any prime `p` and `n : ℕ`,
$\sum_{k=1}^n \gcd(k, p)\,\varphi(k) = \Psi(n) + (p - 1)\,\Delta(n, p)$. -/
theorem sum_gcd_mul_totient {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Nat.gcd k p * k.totient =
      Nat.totientPartialSum n + (p - 1) * divisibleTotientSum n p := by
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k ↦ ¬p ∣ k)
    (fun k ↦ Nat.gcd k p * k.totient)).symm
  have hA : (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ ¬p ∣ k), Nat.gcd k p * k.totient) =
      coprimeTotientSum n p := by
    rw [coprimeTotientSum_def]
    refine Finset.sum_bij (fun k _ ↦ k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, (hp.coprime_iff_not_dvd.mpr hk.2).symm⟩
    · intro _ _ _ _ h
      exact h
    · intro k hk
      simp only [Finset.mem_filter] at hk
      exact ⟨k, Finset.mem_filter.mpr ⟨hk.1, hp.coprime_iff_not_dvd.mp hk.2.symm⟩, rfl⟩
    · intro k hk
      simp only [Finset.mem_filter] at hk
      have hgcd : Nat.gcd k p = 1 :=
        Nat.coprime_iff_gcd_eq_one.mp (hp.coprime_iff_not_dvd.mpr hk.2).symm
      rw [hgcd, one_mul]
  have hB : (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ ¬¬p ∣ k), Nat.gcd k p * k.totient) =
      p * divisibleTotientSum n p := by
    rw [divisibleTotientSum_def, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, not_not] at hk ⊢
      exact hk
    · intro _ _ _ _ h
      exact h
    · intro k hk
      simp only [Finset.mem_filter] at hk
      exact ⟨k, Finset.mem_filter.mpr ⟨hk.1, not_not.mpr hk.2⟩, rfl⟩
    · intro k hk
      simp only [Finset.mem_filter, not_not] at hk
      rw [Nat.gcd_eq_right hk.2]
  rw [hpart, hA, hB, totientPartialSum_eq_add hp n]
  have hp1 : 1 ≤ p := hp.one_lt.le
  calc coprimeTotientSum n p + p * divisibleTotientSum n p
      = coprimeTotientSum n p + (1 + (p - 1)) * divisibleTotientSum n p := by
          rw [Nat.add_sub_of_le hp1]
    _ = coprimeTotientSum n p + divisibleTotientSum n p + (p - 1) * divisibleTotientSum n p := by
          ring

private lemma geom_sum_Icc_complex {x : ℂ} (hx : x ≠ 1) {a N : ℕ} (haN : a ≤ N) :
    ∑ n ∈ Finset.Icc a N, x ^ n = (x ^ a - x ^ (N + 1)) / (1 - x) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [eq_div_iff h1x]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le haN
  clear haN
  induction k with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
    ring
  | succ k ih =>
    have hsucc : a + (k + 1) = (a + k) + 1 := by omega
    rw [hsucc, Finset.sum_Icc_succ_top (by omega : a ≤ a + k + 1), add_mul, ih]
    ring

/-- Proposition `\label{prop:ogf-Delta}` (for `x ≠ 1` in `ℂ`):
$\sum_{n=1}^N \Delta(n, p)\,x^n =
\sum_{m=1}^{\lfloor N/p \rfloor} \varphi(pm)\,\frac{x^{pm} - x^{N+1}}{1 - x}$. -/
theorem sum_divisibleTotientSum_mul_pow {p : ℕ} (hp : 0 < p) (N : ℕ) {x : ℂ} (hx : x ≠ 1) :
    ∑ n ∈ Finset.Icc 1 N, (divisibleTotientSum n p : ℂ) * x ^ n =
      ∑ m ∈ Finset.Icc 1 (N / p),
        ((p * m).totient : ℂ) * ((x ^ (p * m) - x ^ (N + 1)) / (1 - x)) := by
  simp_rw [divisibleTotientSum_eq_sum_Icc _ p hp, Nat.cast_sum, Finset.sum_mul]
  let S₁ := (Finset.Icc 1 N).sigma (fun n ↦ Finset.Icc 1 (n / p))
  let S₂ := (Finset.Icc 1 (N / p)).sigma (fun m ↦ Finset.Icc (p * m) N)
  have h1 : (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (n / p), ((p * m).totient : ℂ) * x ^ n) =
      ∑ z ∈ S₁, ((p * z.2).totient : ℂ) * x ^ z.1 :=
    Finset.sum_sigma' (Finset.Icc 1 N) (fun n ↦ Finset.Icc 1 (n / p))
      (fun n m ↦ ((p * m).totient : ℂ) * x ^ n)
  have h2 : (∑ m ∈ Finset.Icc 1 (N / p),
        ((p * m).totient : ℂ) * ((x ^ (p * m) - x ^ (N + 1)) / (1 - x))) =
      ∑ z ∈ S₂, ((p * z.1).totient : ℂ) * x ^ z.2 := by
    have hgeom : ∀ m ∈ Finset.Icc 1 (N / p),
        ((p * m).totient : ℂ) * ((x ^ (p * m) - x ^ (N + 1)) / (1 - x)) =
          ∑ n ∈ Finset.Icc (p * m) N, ((p * m).totient : ℂ) * x ^ n := by
      intro m hm
      have hmN : p * m ≤ N := by
        have h := (Nat.le_div_iff_mul_le hp).mp (Finset.mem_Icc.mp hm).2
        linarith [mul_comm m p]
      rw [← geom_sum_Icc_complex hx hmN, Finset.mul_sum]
    rw [Finset.sum_congr rfl hgeom]
    exact Finset.sum_sigma' (Finset.Icc 1 (N / p)) (fun m ↦ Finset.Icc (p * m) N)
      (fun m n ↦ ((p * m).totient : ℂ) * x ^ n)
  rw [h1, h2]
  refine Finset.sum_bij (fun z _ ↦ ⟨z.2, z.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, m⟩ hz
    simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_Icc] at hz ⊢
    rcases hz with ⟨⟨_, hnN⟩, ⟨hm1, hmn⟩⟩
    have hpm_le_n : p * m ≤ n := by
      have h := (Nat.le_div_iff_mul_le hp).mp hmn
      linarith [mul_comm m p]
    exact ⟨⟨hm1, hmn.trans (Nat.div_le_div_right hnN)⟩, ⟨hpm_le_n, hnN⟩⟩
  · rintro ⟨n₁, m₁⟩ _ ⟨n₂, m₂⟩ _ h
    have hm : m₁ = m₂ := congrArg Sigma.fst h
    have hn : n₁ = n₂ := by simpa [hm] using (Sigma.ext_iff.mp h).2
    exact Sigma.ext hn (heq_of_eq hm)
  · rintro ⟨m, n⟩ hz
    simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_Icc] at hz ⊢
    rcases hz with ⟨⟨hm1, _⟩, ⟨hpm_n, hnN⟩⟩
    have hn1 : 1 ≤ n := (Nat.mul_pos hp hm1).trans_le hpm_n
    have hmn : m ≤ n / p := (Nat.le_div_iff_mul_le hp).mpr (by linarith [mul_comm m p])
    exact ⟨⟨n, m⟩, ⟨⟨hn1, hnN⟩, ⟨hm1, hmn⟩⟩, rfl⟩
  · rintro ⟨n, m⟩ _
    rfl

/-- Proposition `\label{prop:ogf-Delta}` (limiting case `x = 1`):
$$\sum_{n=1}^N \Delta(n, p) = \sum_{m=1}^{\lfloor N/p \rfloor} \varphi(pm)\,(N - pm + 1).$$ -/
theorem sum_divisibleTotientSum_eq {p : ℕ} (hp : 0 < p) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, divisibleTotientSum n p =
      ∑ m ∈ Finset.Icc 1 (N / p), (p * m).totient * (N - p * m + 1) := by
  simp_rw [divisibleTotientSum_eq_sum_Icc _ p hp]
  let S₁ := (Finset.Icc 1 N).sigma (fun n ↦ Finset.Icc 1 (n / p))
  let S₂ := (Finset.Icc 1 (N / p)).sigma (fun m ↦ Finset.Icc (p * m) N)
  have h1 : (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (n / p), (p * m).totient) =
      ∑ z ∈ S₁, (p * z.2).totient :=
    Finset.sum_sigma' (Finset.Icc 1 N) (fun n ↦ Finset.Icc 1 (n / p)) (fun _ m ↦ (p * m).totient)
  have h2 : (∑ m ∈ Finset.Icc 1 (N / p), (p * m).totient * (N - p * m + 1)) =
      ∑ z ∈ S₂, (p * z.1).totient := by
    have hcard : ∀ m ∈ Finset.Icc 1 (N / p),
        (p * m).totient * (N - p * m + 1) = ∑ _n ∈ Finset.Icc (p * m) N, (p * m).totient := by
      intro m hm
      have hmN : p * m ≤ N := by
        have h := (Nat.le_div_iff_mul_le hp).mp (Finset.mem_Icc.mp hm).2
        linarith [mul_comm m p]
      simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      rw [mul_comm]
      congr 1
      omega
    rw [Finset.sum_congr rfl hcard]
    exact Finset.sum_sigma' (Finset.Icc 1 (N / p)) (fun m ↦ Finset.Icc (p * m) N)
      (fun m _ ↦ (p * m).totient)
  rw [h1, h2]
  refine Finset.sum_bij (fun z _ ↦ ⟨z.2, z.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, m⟩ hz
    simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_Icc] at hz ⊢
    rcases hz with ⟨⟨_, hnN⟩, ⟨hm1, hmn⟩⟩
    have hpm_le_n : p * m ≤ n := by
      have h := (Nat.le_div_iff_mul_le hp).mp hmn
      linarith [mul_comm m p]
    exact ⟨⟨hm1, hmn.trans (Nat.div_le_div_right hnN)⟩, ⟨hpm_le_n, hnN⟩⟩
  · rintro ⟨n₁, m₁⟩ _ ⟨n₂, m₂⟩ _ h
    have hm : m₁ = m₂ := congrArg Sigma.fst h
    have hn : n₁ = n₂ := by simpa [hm] using (Sigma.ext_iff.mp h).2
    exact Sigma.ext hn (heq_of_eq hm)
  · rintro ⟨m, n⟩ hz
    simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_Icc] at hz ⊢
    rcases hz with ⟨⟨hm1, _⟩, ⟨hpm_n, hnN⟩⟩
    have hn1 : 1 ≤ n := (Nat.mul_pos hp hm1).trans_le hpm_n
    have hmn : m ≤ n / p := (Nat.le_div_iff_mul_le hp).mpr (by linarith [mul_comm m p])
    exact ⟨⟨n, m⟩, ⟨⟨hn1, hnN⟩, ⟨hm1, hmn⟩⟩, rfl⟩
  · rintro ⟨n, m⟩ _
    rfl

end ArithmeticConnections

end Papers.arxiv_2509_07004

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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2501_10333.DivisorDensity

import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import PaperLib.NumberTheory.EulerProduct.MertensProduct
import PaperLib.NumberTheory.Sieve.CombinatorialSieve
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Comparison of $\delta_0(n, m + 1)$ and $\delta_1(n, m + 1)$ and Finiteness of Plateau Peaks

This module formalizes Section 2 Claim 1 of Stijn Cambie's
*Resolution of Erdős' problems about unimodularity* (`arXiv:2501.10333`), together with the
eventual antitonicity and finiteness of plateau peaks of $(\delta_1(n, m))_{m \ge n + 2}$ needed
for Theorem 2:

- **Lower bound on $\delta_0(n, m + 1)$**: via the $\mathrm{lcm}(1, \dots, m)$ totient
  decomposition and harmonic lower bound, proving
  $\bigl(\prod_{p \le m} (1 - 1 / p)\bigr) \log n \le \delta_0(n, m + 1)$ for $1 \le n \le m$.
- **Upper bound on $\delta_1(n, m + 1)$**: via periodic prime-exclusion densities, Mertens'
  interval prime reciprocal estimates, and the Fundamental Lemma of the Combinatorial Sieve on
  dyadic intervals for composite divisors.
- **Claim 1 (`clm:delta0>delta1`)**: proving $\delta_1(n, m + 1) < \delta_0(n, m + 1)$ eventually
  for $m = \Theta(\exp(3 n^{1/2}))$ (`divisorIooDensity_one_lt_zero_half_pow` and
  `divisorIooDensity_one_lt_zero_of_theta_exp`).
- **Eventual antitonicity and finiteness of plateau peaks**: proving
  $\delta_1(n, m + 1) \le \delta_1(n, m)$ for composite $m > n^2$ and
  $\delta_0(n, m) < \delta_1(n, m)$ for sufficiently large $m$, yielding
  `finite_peaks_divisorIooDensity_one`.

## Main declarations

- `Papers.arxiv_2501_10333.divisorIooDensity_zero_ge_prod_mul_log`
- `Papers.arxiv_2501_10333.divisorIooDensity_one_lt_zero_half_pow`
- `Papers.arxiv_2501_10333.divisorIooDensity_one_lt_zero_of_theta_exp`
- `Papers.arxiv_2501_10333.divisorIooDensity_one_succ_le_of_composite_gt_sq`
- `Papers.arxiv_2501_10333.finite_peaks_divisorIooDensity_one`

## Source correspondence

Corresponds to `main.tex`, Section 2 (`\label{sec:main}`,
lines 182–201): Claim `\label{clm:delta0>delta1}` and finiteness of local maxima for fixed $n$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_10333

open Filter Finset ProbabilityTheory
open scoped Topology

section EulerProdAndDensity

private noncomputable def mertensEulerProd (m : ℕ) : ℝ :=
  ∏ p ∈ (Icc 1 m).filter Nat.Prime, (1 - 1 / (p : ℝ))

private lemma mertensEulerProd_pos (m : ℕ) : 0 < mertensEulerProd m := by
  refine prod_pos fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
  linarith [(div_lt_one (by linarith : (0 : ℝ) < p)).mpr (by linarith : (1 : ℝ) < p)]

private lemma filter_Ioc_prime_eq_sdiff (a b : ℕ) :
    (Ioc a b).filter Nat.Prime = (Icc 1 b).filter Nat.Prime \ (Icc 1 a).filter Nat.Prime := by
  ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_Icc]
  exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨⟨hp.one_le, h2⟩, hp⟩, fun ⟨⟨_, h3⟩, _⟩ ↦ by omega⟩,
    fun ⟨⟨⟨_, h2⟩, hp⟩, hnot⟩ ↦ ⟨⟨by by_contra! h3; exact hnot ⟨⟨hp.one_le, h3⟩, hp⟩, h2⟩, hp⟩⟩

private lemma prod_Ioc_prime_eq_div {n m : ℕ} (hnm : n ≤ m) :
    ∏ p ∈ (Ioc n m).filter Nat.Prime, (1 - 1 / (p : ℝ)) =
      mertensEulerProd m / mertensEulerProd n := by
  have hsub : (Icc 1 n).filter Nat.Prime ⊆ (Icc 1 m).filter Nat.Prime := fun p hp ↦ by
    rcases mem_filter.mp hp with ⟨hIcc, hpr⟩; rcases mem_Icc.mp hIcc with ⟨h1, hn⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, hn.trans hnm⟩, hpr⟩
  rw [filter_Ioc_prime_eq_sdiff, eq_div_iff (mertensEulerProd_pos n).ne', mertensEulerProd,
    mertensEulerProd, prod_sdiff hsub]

private lemma card_coprime_Icc_eq_totient {M : ℕ} (hM : 0 < M) :
    ((Icc 1 M).filter (Nat.Coprime · M)).card = M.totient := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hM) with rfl | hM1
  · decide
  · rw [Nat.totient_eq_card_coprime]; congr 1; ext k
    simp only [mem_filter, mem_Icc, mem_range]
    refine ⟨fun ⟨⟨_, hkM⟩, hcop⟩ ↦ ⟨lt_of_le_of_ne hkM fun h ↦ by
        have : M = 1 := by simpa [h, Nat.coprime_self] using hcop
        omega, hcop.symm⟩,
      fun ⟨hkM, hcop⟩ ↦ ⟨⟨Nat.pos_of_ne_zero fun h ↦ by
        have : M = 1 := by simpa [h, Nat.coprime_zero_right] using hcop
        omega, hkM.le⟩, hcop.symm⟩⟩

private lemma totient_div_eq_prod_primeFactors {M : ℕ} (hM : 0 < M) :
    (M.totient : ℝ) / (M : ℝ) = ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ)) := by
  have h2 : (∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ)))⁻¹ =
      ∏ p ∈ M.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [← prod_inv_distrib]
    refine prod_congr rfl fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
  have hinv := congrArg Inv.inv ((Nat.div_totient_eq_prod_primeFactors hM.ne').trans h2.symm)
  rwa [inv_div, inv_inv] at hinv

private lemma hasAsymptoticDensity_dvd_and_not_mul_prime {y : ℕ} (hy : 0 < y)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    HasAsymptoticDensity {x : ℕ | 0 < x ∧ y ∣ x ∧ ∀ q ∈ Q, ¬ q * y ∣ x}
      ((∏ q ∈ Q, (1 - 1 / (q : ℝ))) / (y : ℝ)) := by
  set M : ℕ := ∏ q ∈ Q, q
  have hM : 0 < M := prod_pos fun q hq ↦ (hQ q hq).pos
  have hpf : M.primeFactors = Q := Nat.primeFactors_prod hQ
  set L : ℕ := y * M
  have hL : 0 < L := Nat.mul_pos hy hM
  have hper : ∀ ⦃x₁ x₂ : ℕ⦄, 0 < x₁ → 0 < x₂ → x₁ % L = x₂ % L →
      (x₁ ∈ {x : ℕ | 0 < x ∧ y ∣ x ∧ ∀ q ∈ Q, ¬ q * y ∣ x} ↔
        x₂ ∈ {x : ℕ | 0 < x ∧ y ∣ x ∧ ∀ q ∈ Q, ¬ q * y ∣ x}) := by
    intro x₁ x₂ hx₁ hx₂ hmod
    have hdvd_mod : ∀ d : ℕ, d ∣ L → (d ∣ x₁ ↔ d ∣ x₂) := fun d hdL ↦ by
      have h1 : d ∣ x₁ ↔ d ∣ x₁ % L := by
        conv_lhs => rw [← Nat.div_add_mod x₁ L]
        exact Nat.dvd_add_right (dvd_mul_of_dvd_left hdL (x₁ / L))
      have h2 : d ∣ x₂ ↔ d ∣ x₂ % L := by
        conv_lhs => rw [← Nat.div_add_mod x₂ L]
        exact Nat.dvd_add_right (dvd_mul_of_dvd_left hdL (x₂ / L))
      rw [h1, h2, hmod]
    have hqyL : ∀ q ∈ Q, q * y ∣ L := fun q hq ↦
      mul_comm q y ▸ mul_dvd_mul_left y (dvd_prod_of_mem _ hq)
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hy₁, hq₁⟩ ↦ ⟨hx₂, (hdvd_mod y (dvd_mul_right y M)).mp hy₁,
        fun q hq hdiv ↦ hq₁ q hq ((hdvd_mod (q * y) (hqyL q hq)).mpr hdiv)⟩,
      fun ⟨_, hy₂, hq₂⟩ ↦ ⟨hx₁, (hdvd_mod y (dvd_mul_right y M)).mpr hy₂,
        fun q hq hdiv ↦ hq₂ q hq ((hdvd_mod (q * y) (hqyL q hq)).mp hdiv)⟩⟩
  classical
  have hdens := hasAsymptoticDensity_of_periodic_pos_filter hL hper
  have hfilt : (Icc 1 L).filter (· ∈ {x : ℕ | 0 < x ∧ y ∣ x ∧ ∀ q ∈ Q, ¬ q * y ∣ x}) =
      ((Icc 1 M).filter (Nat.Coprime · M)).image (y * ·) := by
    ext x; simp only [mem_filter, mem_Icc, Set.mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨⟨hx1, hxL⟩, _, ⟨k, rfl⟩, hq⟩
      refine ⟨k, ⟨⟨Nat.pos_of_mul_pos_left hx1, Nat.le_of_mul_le_mul_left hxL hy⟩, ?_⟩, rfl⟩
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
      set q := (Nat.gcd k M).minFac
      have hq_pr : q.Prime := Nat.minFac_prime hne
      have hq_mem : q ∈ Q := hpf ▸ Nat.mem_primeFactors.mpr
        ⟨hq_pr, (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right k M), hM.ne'⟩
      have hqyk : q * y ∣ y * k :=
        mul_comm q y ▸ mul_dvd_mul_left y ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left k M))
      exact hq q hq_mem hqyk
    · rintro ⟨k, ⟨⟨hk1, hkM⟩, hcop⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hy hk1, Nat.mul_le_mul_left y hkM⟩, Nat.mul_pos hy hk1,
        dvd_mul_right y k, fun q hq hdiv ↦ ?_⟩
      have hqk : q ∣ k := (mul_dvd_mul_iff_left hy.ne').mp (mul_comm q y ▸ hdiv)
      exact (hQ q hq).ne_one (Nat.dvd_one.mp
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqk (dvd_prod_of_mem _ hq)))
  have hval : (((Icc 1 L).filter
      (· ∈ {x : ℕ | 0 < x ∧ y ∣ x ∧ ∀ q ∈ Q, ¬ q * y ∣ x})).card : ℝ) / (L : ℝ) =
      (∏ q ∈ Q, (1 - 1 / (q : ℝ))) / (y : ℝ) := by
    rw [hfilt, card_image_of_injective _ (mul_right_injective₀ hy.ne'),
      card_coprime_Icc_eq_totient hM, show (L : ℝ) = (y : ℝ) * (M : ℝ) by exact_mod_cast rfl,
      ← div_div, div_right_comm, totient_div_eq_prod_primeFactors hM, hpf]
  rwa [hval] at hdens

private lemma natInitialDensity_union_le (A B : Set ℕ) (N : ℕ) :
    natInitialDensity (A ∪ B) N ≤ natInitialDensity A N + natInitialDensity B N := by
  simp only [natInitialDensity_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  rw [← Nat.cast_add]; refine Nat.cast_le.mpr ?_
  simp only [natInitialCount_def, ← sum_add_distrib]
  refine sum_le_sum fun k _ ↦ ?_
  by_cases hk : k ∈ A ∪ B
  · rcases hk with hA | hB
    · simp [Set.indicator_of_mem, hA]
    · simp [Set.indicator_of_mem, hB]
  · simp [Set.indicator_of_notMem hk]

private lemma natInitialDensity_biUnion_le {ι : Type*} (s : Finset ι) (B : ι → Set ℕ) (N : ℕ) :
    natInitialDensity (⋃ i ∈ s, B i) N ≤ ∑ i ∈ s, natInitialDensity (B i) N := by
  simp only [natInitialDensity_def, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  rw [← Nat.cast_sum]; refine Nat.cast_le.mpr ?_
  simp only [natInitialCount_def]; rw [sum_comm]
  refine sum_le_sum fun k _ ↦ ?_
  by_cases hk : k ∈ ⋃ i ∈ s, B i
  · rcases Set.mem_iUnion₂.mp hk with ⟨i, hi, hki⟩
    simpa [Set.indicator_of_mem hk, Set.indicator_of_mem hki] using
      single_le_sum (f := fun j ↦ (B j).indicator (1 : ℕ → ℕ) k) (fun _ _ ↦ Nat.zero_le _) hi
  · simp [Set.indicator_of_notMem hk]

private lemma eventually_abs_sub_lt_of_tendsto_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {d : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (d i)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, |(∑ i ∈ s, f i N) - ∑ i ∈ s, d i| < ε := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨0, fun _ _ ↦ by simpa using hε⟩
  | @insert a s has ih =>
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (h a (mem_insert_self a s)) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := ih (fun i hi ↦ h i (mem_insert_of_mem hi)) (half_pos hε)
    refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
    rw [sum_insert has, sum_insert has, show (f a N + ∑ i ∈ s, f i N) - (d a + ∑ i ∈ s, d i) =
      (f a N - d a) + ((∑ i ∈ s, f i N) - ∑ i ∈ s, d i) by ring]
    have h1 : |f a N - d a| < ε / 2 := by
      simpa [Real.dist_eq] using hN₁ N ((le_max_left _ _).trans hN)
    have h2 := hN₂ N ((le_max_right _ _).trans hN)
    linarith [abs_add_le (f a N - d a) ((∑ i ∈ s, f i N) - ∑ i ∈ s, d i)]

private lemma hasAsymptoticDensity_le_sum_three_iUnion {ι₁ ι₂ ι₃ : Type*}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (s₃ : Finset ι₃)
    {A : Set ℕ} {B₁ : ι₁ → Set ℕ} {B₂ : ι₂ → Set ℕ} {B₃ : ι₃ → Set ℕ}
    {dA : ℝ} {d₁ : ι₁ → ℝ} {d₂ : ι₂ → ℝ} {d₃ : ι₃ → ℝ}
    (hsub : A ⊆ (⋃ i ∈ s₁, B₁ i) ∪ ((⋃ j ∈ s₂, B₂ j) ∪ (⋃ k ∈ s₃, B₃ k)))
    (hA : HasAsymptoticDensity A dA)
    (h₁ : ∀ i ∈ s₁, HasAsymptoticDensity (B₁ i) (d₁ i))
    (h₂ : ∀ j ∈ s₂, HasAsymptoticDensity (B₂ j) (d₂ j))
    (h₃ : ∀ k ∈ s₃, HasAsymptoticDensity (B₃ k) (d₃ k)) :
    dA ≤ (∑ i ∈ s₁, d₁ i) + ((∑ j ∈ s₂, d₂ j) + (∑ k ∈ s₃, d₃ k)) := by
  by_contra! hlt
  set ε : ℝ := (dA - ((∑ i ∈ s₁, d₁ i) + ((∑ j ∈ s₂, d₂ j) + (∑ k ∈ s₃, d₃ k)))) / 4
  have hε : 0 < ε := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hasAsymptoticDensity_iff.mp hA) ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_abs_sub_lt_of_tendsto_sum s₁
    (fun i hi ↦ hasAsymptoticDensity_iff.mp (h₁ i hi)) hε
  obtain ⟨N₂, hN₂⟩ := eventually_abs_sub_lt_of_tendsto_sum s₂
    (fun j hj ↦ hasAsymptoticDensity_iff.mp (h₂ j hj)) hε
  obtain ⟨N₃, hN₃⟩ := eventually_abs_sub_lt_of_tendsto_sum s₃
    (fun k hk ↦ hasAsymptoticDensity_iff.mp (h₃ k hk)) hε
  set N : ℕ := max (max N₀ N₁) (max N₂ N₃)
  have h0 : |natInitialDensity A N - dA| < ε := by
    simpa [Real.dist_eq] using hN₀ N ((le_max_left _ _).trans (le_max_left _ _))
  have hm₁ := hN₁ N ((le_max_right _ _).trans (le_max_left _ _))
  have hm₂ := hN₂ N ((le_max_left _ _).trans (le_max_right _ _))
  have hm₃ := hN₃ N ((le_max_right _ _).trans (le_max_right _ _))
  let U₁ : Set ℕ := ⋃ i ∈ s₁, B₁ i; let U₂ : Set ℕ := ⋃ j ∈ s₂, B₂ j
  let U₃ : Set ℕ := ⋃ k ∈ s₃, B₃ k
  have hle : natInitialDensity A N ≤ (∑ i ∈ s₁, natInitialDensity (B₁ i) N) +
      ((∑ j ∈ s₂, natInitialDensity (B₂ j) N) + (∑ k ∈ s₃, natInitialDensity (B₃ k) N)) := by
    linarith [natInitialDensity_mono_set hsub N, natInitialDensity_union_le U₁ (U₂ ∪ U₃) N,
      natInitialDensity_union_le U₂ U₃ N, natInitialDensity_biUnion_le s₁ B₁ N,
      natInitialDensity_biUnion_le s₂ B₂ N, natInitialDensity_biUnion_le s₃ B₃ N]
  have hε_eq : 4 * ε = dA - ((∑ i ∈ s₁, d₁ i) + ((∑ j ∈ s₂, d₂ j) + (∑ k ∈ s₃, d₃ k))) := by
    dsimp only [ε]; ring
  linarith [(abs_lt.mp h0).1, (abs_lt.mp hm₁).2, (abs_lt.mp hm₂).2, (abs_lt.mp hm₃).2]

end EulerProdAndDensity

section LowerBoundZero

private lemma primeFactors_lcm_Icc_one (m : ℕ) :
    ((Icc 1 m).lcm id).primeFactors = (Icc 1 m).filter Nat.Prime := by
  set L : ℕ := (Icc 1 m).lcm id
  have hL : 0 < L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun d hd ↦ by
    have := (mem_Icc.mp hd).1; dsimp only [id]; omega)
  have hprime_dvd : ∀ p : ℕ, p.Prime → ∀ s : Finset ℕ, p ∣ s.lcm id ↔ ∃ d ∈ s, p ∣ d := by
    intro p hp s; classical
    induction s using Finset.induction_on with
    | empty => simp [hp.ne_one]
    | @insert a s _ ih =>
      rw [lcm_insert]
      exact ⟨fun h ↦ (hp.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul _ _))).elim
          (fun ha ↦ ⟨a, mem_insert_self a s, ha⟩)
          (fun hs ↦ let ⟨d, hd, hpd⟩ := ih.mp hs; ⟨d, mem_insert_of_mem hd, hpd⟩),
        fun ⟨d, hd, hpd⟩ ↦ (mem_insert.mp hd).elim
          (fun h ↦ (h ▸ hpd).trans (Nat.dvd_lcm_left _ _))
          (fun hs ↦ (ih.mpr ⟨d, hs, hpd⟩).trans (Nat.dvd_lcm_right _ _))⟩
  ext p; rw [Nat.mem_primeFactors_of_ne_zero hL.ne', mem_filter, mem_Icc]
  exact ⟨fun ⟨hp, hdvd⟩ ↦ let ⟨d, hd, hpd⟩ := (hprime_dvd p hp _).mp hdvd
      ⟨⟨hp.one_le, (Nat.le_of_dvd (mem_Icc.mp hd).1 hpd).trans (mem_Icc.mp hd).2⟩, hp⟩,
    fun ⟨⟨h1, hm⟩, hp⟩ ↦ ⟨hp, dvd_lcm (mem_Icc.mpr ⟨h1, hm⟩)⟩⟩

private lemma totient_div_le_totient_div_of_dvd {L i : ℕ} (hL : 0 < L) (hi : i ∣ L) :
    (L.totient : ℝ) / (i : ℝ) ≤ ((L / i).totient : ℝ) := by
  have hi_pos : 0 < i := Nat.pos_of_dvd_of_pos hi hL
  have hq_pos : 0 < L / i := Nat.div_pos (Nat.le_of_dvd hL hi) hi_pos
  have hprod : ∏ p ∈ (L / i).primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
      ∏ p ∈ L.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    refine prod_le_prod_of_subset_of_one_le₀
      (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hi) hL.ne')
      (fun p hp ↦ ?_) (fun p hp _ ↦ ?_)
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact div_nonneg (by linarith) (by linarith)
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact (one_le_div (by linarith)).mpr (by linarith)
  rw [← Nat.div_totient_eq_prod_primeFactors hq_pos.ne',
    ← Nat.div_totient_eq_prod_primeFactors hL.ne'] at hprod
  have hL_eq : (L : ℝ) = (i : ℝ) * ((L / i : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hi).symm
  have htotL : (0 : ℝ) < L.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hL)
  have htotq : (0 : ℝ) < (L / i).totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos)
  rw [div_le_div_iff₀ htotq htotL, hL_eq] at hprod
  rw [div_le_iff₀ (Nat.cast_pos.mpr hi_pos : (0 : ℝ) < i)]
  have hq_r : (0 : ℝ) < (L / i : ℕ) := Nat.cast_pos.mpr hq_pos
  nlinarith

/-- Lower bound on $\delta_0(n, m + 1)$ via the $\mathrm{lcm}(1, \dots, m)$ totient decomposition
and the harmonic lower bound $\log n \le \sum_{i=1}^n 1 / i$: for $1 \le n \le m$,
$\bigl(\prod_{p \le m} (1 - 1 / p)\bigr) \log n \le \delta_0(n, m + 1)$. -/
theorem divisorIooDensity_zero_ge_prod_mul_log {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (∏ p ∈ (Icc 1 m).filter Nat.Prime, (1 - 1 / (p : ℝ))) * Real.log (n : ℝ) ≤
      divisorIooDensity 0 n (m + 1) := by
  set L : ℕ := (Icc 1 m).lcm id
  have hL : 0 < L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun d hd ↦ by
    have := (mem_Icc.mp hd).1; dsimp only [id]; omega)
  have hdvd : ∀ d ∈ Ioo n (m + 1), d ∣ L := fun d hd ↦ by
    rcases mem_Ioo.mp hd with ⟨hnd, hdm⟩; exact dvd_lcm (mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [divisorIooDensity_eq_card_div_of_dvd_all hL hdvd 0]
  let S : ℕ → Finset ℕ := fun i ↦ (Icc 1 L).filter (fun x ↦ Nat.gcd x L = i)
  have hdisj : Set.PairwiseDisjoint (Icc 1 n : Set ℕ) S := fun i _ j _ hij ↦
    disjoint_left.mpr fun x hxi hxj ↦ hij ((mem_filter.mp hxi).2.symm.trans (mem_filter.mp hxj).2)
  have hsub : (Icc 1 n).biUnion S ⊆
      (Icc 1 L).filter (fun x ↦ divisorIooCount n (m + 1) x = 0) := by
    intro x hx; rcases mem_biUnion.mp hx with ⟨i, hi, hxi⟩
    rcases mem_Icc.mp hi with ⟨hi1, hin⟩; rcases mem_filter.mp hxi with ⟨hxL, hxgcd⟩
    refine mem_filter.mpr ⟨hxL, ?_⟩
    rw [divisorIooCount_def, card_eq_zero, filter_eq_empty_iff]
    intro d hd hdx
    have : d ≤ i := Nat.le_of_dvd hi1 (hxgcd ▸ Nat.dvd_gcd hdx (hdvd d hd))
    have := (mem_Ioo.mp hd).1; omega
  have hcard_Si : ∀ i ∈ Icc 1 n, (S i).card = (L / i).totient := by
    intro i hi; rcases mem_Icc.mp hi with ⟨hi1, hin⟩
    have hiL : i ∣ L := dvd_lcm (mem_Icc.mpr ⟨hi1, hin.trans hnm⟩)
    have hq_pos : 0 < L / i := Nat.div_pos (Nat.le_of_dvd hL hiL) hi1
    have hL_eq : L = i * (L / i) := (Nat.mul_div_cancel' hiL).symm
    have hSi_eq : S i = ((Icc 1 (L / i)).filter (Nat.Coprime · (L / i))).image (i * ·) := by
      ext x; simp only [S, mem_filter, mem_Icc, mem_image]
      refine ⟨fun ⟨⟨hx1, hxL⟩, hxgcd⟩ ↦ ?_, fun ⟨k, ⟨⟨hk1, hkq⟩, hcop⟩, hk⟩ ↦ ?_⟩
      · rcases hxgcd ▸ Nat.gcd_dvd_left x L with ⟨k, rfl⟩
        refine ⟨k, ⟨⟨Nat.pos_of_mul_pos_left hx1, (Nat.le_div_iff_mul_le hi1).mpr
          (mul_comm i k ▸ hxL)⟩, Nat.coprime_iff_gcd_eq_one.mpr ?_⟩, rfl⟩
        conv_lhs at hxgcd => rw [hL_eq, Nat.gcd_mul_left]
        exact Nat.eq_of_mul_eq_mul_left hi1 (by simpa using hxgcd)
      · rw [← hk]
        refine ⟨⟨Nat.mul_pos hi1 hk1,
          mul_comm i k ▸ (Nat.le_div_iff_mul_le hi1).mp hkq⟩, ?_⟩
        conv_lhs => rw [hL_eq, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    rw [hSi_eq, card_image_of_injective _ (mul_right_injective₀ (by omega : i ≠ 0)),
      card_coprime_Icc_eq_totient hq_pos]
  have hcard_ge : ∑ i ∈ Icc 1 n, (L / i).totient ≤
      ((Icc 1 L).filter (fun x ↦ divisorIooCount n (m + 1) x = 0)).card := by
    calc ∑ i ∈ Icc 1 n, (L / i).totient = ((Icc 1 n).biUnion S).card := by
          rw [card_biUnion hdisj]; exact sum_congr rfl fun i hi ↦ (hcard_Si i hi).symm
      _ ≤ _ := card_le_card hsub
  have hL_r : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have htot_eq : (L.totient : ℝ) / (L : ℝ) = mertensEulerProd m := by
    rw [totient_div_eq_prod_primeFactors hL, primeFactors_lcm_Icc_one m, mertensEulerProd]
  have hlog_le : Real.log (n : ℝ) ≤ ∑ i ∈ Icc 1 n, (1 / (i : ℝ)) :=
    (Real.log_le_log (Nat.cast_pos.mpr hn) (by linarith : (n : ℝ) ≤ n + 1)).trans
      (EulerProduct.log_add_one_le_sum_Icc_one_div n)
  calc (∏ p ∈ (Icc 1 m).filter Nat.Prime, (1 - 1 / (p : ℝ))) * Real.log (n : ℝ)
      ≤ ((L.totient : ℝ) / (L : ℝ)) * ∑ i ∈ Icc 1 n, (1 / (i : ℝ)) := by
        rw [htot_eq]; exact mul_le_mul_of_nonneg_left hlog_le (mertensEulerProd_pos m).le
    _ = (∑ i ∈ Icc 1 n, (L.totient : ℝ) / (i : ℝ)) / (L : ℝ) := by
        rw [mul_sum, sum_div]; exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (∑ i ∈ Icc 1 n, ((L / i).totient : ℝ)) / (L : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum fun i hi ↦ totient_div_le_totient_div_of_dvd hL
          (dvd_lcm (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans hnm⟩))) hL_r.le
    _ ≤ (((Icc 1 L).filter (fun x ↦ divisorIooCount n (m + 1) x = 0)).card : ℝ) / (L : ℝ) := by
        rw [← Nat.cast_sum]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_ge) hL_r.le

end LowerBoundZero

section UpperBoundOne

private def compositePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 2 n).filter Nat.Prime ×ˢ Icc 2 n).filter (fun pz ↦ n < pz.1 * pz.2 ∧ pz.1 ≤ pz.2.minFac)

private lemma prod_filter_erase_div {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) (hpr : p.Prime) :
    (∏ q ∈ S.erase p, (1 - 1 / (q : ℝ))) / (p : ℝ) =
      (∏ q ∈ S, (1 - 1 / (q : ℝ))) / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
  rw [← mul_prod_erase S (fun q ↦ 1 - 1 / (q : ℝ)) hp]
  field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]

private lemma sum_Ioc_prime_inv_sub_one_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Ioc a b).filter Nat.Prime, (1 / ((p : ℝ) - 1)) ≤
      Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 30 / Real.log (a : ℝ) + 1 := by
  have hsplit : ∑ p ∈ (Ioc a b).filter Nat.Prime, (1 / ((p : ℝ) - 1)) =
      (∑ p ∈ (Ioc a b).filter Nat.Prime, (1 / (p : ℝ))) +
        ∑ p ∈ (Ioc a b).filter Nat.Prime, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  have h1 : ∑ p ∈ (Ioc a b).filter Nat.Prime, (1 / (p : ℝ)) ≤
      Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 30 / Real.log (a : ℝ) := by
    have h := EulerProduct.abs_sum_sdiff_prime_one_div_sub_log_div_le
      (by exact_mod_cast ha : (2 : ℝ) ≤ a) (by exact_mod_cast hab : (a : ℝ) ≤ b)
    rw [Nat.floor_natCast, Nat.floor_natCast, ← filter_Ioc_prime_eq_sdiff] at h
    linarith [(abs_le.mp h).2]
  have h2_tele : ∀ N : ℕ, 2 ≤ N →
      ∑ k ∈ Icc 2 N, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 - 1 / (N : ℝ) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => norm_num
    | succ k _ ih =>
      rw [show Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) by
        ext j; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp), ih]
      push_cast; ring
  have h2 : ∑ p ∈ (Ioc a b).filter Nat.Prime, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤ 1 := by
    have hsub : (Ioc a b).filter Nat.Prime ⊆ Icc 2 b := fun p hp ↦
      mem_Icc.mpr ⟨(mem_filter.mp hp).2.two_le, (mem_Ioc.mp (mem_filter.mp hp).1).2⟩
    have hle := (sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))).trans_eq
      (h2_tele b (ha.trans hab))
    linarith [show (0 : ℝ) ≤ 1 / (b : ℝ) by positivity]
  linarith

private lemma sum_Ioc_div_prime_inv_sub_one_le {n m : ℕ} (hn : 4 ≤ n) (hm : n ^ 3 ≤ m) :
    ∑ p ∈ (Ioc (m / n) m).filter Nat.Prime, (1 / ((p : ℝ) - 1)) ≤
      (4 * Real.log (2 * (n : ℝ)) + 120) / Real.log (m : ℝ) := by
  have hq_ge : n ^ 2 ≤ m / n := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hq2 : 2 ≤ m / n := by nlinarith
  have hqm : m / n ≤ m := Nat.div_le_self m n
  have h1 : ∑ p ∈ (Ioc (m / n) m).filter Nat.Prime, (1 / ((p : ℝ) - 1)) ≤
      2 * ∑ p ∈ (Ioc (m / n) m).filter Nat.Prime, (1 / (p : ℝ)) := by
    rw [mul_sum]; refine sum_le_sum fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hmert : ∑ p ∈ (Ioc (m / n) m).filter Nat.Prime, (1 / (p : ℝ)) ≤
      Real.log (Real.log (m : ℝ) / Real.log ((m / n : ℕ) : ℝ)) +
        30 / Real.log ((m / n : ℕ) : ℝ) := by
    have h := EulerProduct.abs_sum_sdiff_prime_one_div_sub_log_div_le
      (by exact_mod_cast hq2 : (2 : ℝ) ≤ ((m / n : ℕ) : ℝ))
      (by exact_mod_cast hqm : ((m / n : ℕ) : ℝ) ≤ m)
    rw [Nat.floor_natCast, Nat.floor_natCast, ← filter_Ioc_prime_eq_sdiff] at h
    linarith [(abs_le.mp h).2]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by nlinarith : 0 < m)
  have hq_pos : (0 : ℝ) < (m / n : ℕ) := by exact_mod_cast (by omega : 0 < m / n)
  have hlogq_pos : 0 < Real.log ((m / n : ℕ) : ℝ) :=
    Real.log_pos (lt_of_lt_of_le one_lt_two (by exact_mod_cast hq2))
  have hlogm_pos : 0 < Real.log (m : ℝ) :=
    hlogq_pos.trans_le (Real.log_le_log hq_pos (by exact_mod_cast hqm))
  have hm_le_mul : (m : ℝ) ≤ (2 * (n : ℝ)) * ((m / n : ℕ) : ℝ) := by
    have := Nat.div_add_mod m n; have := Nat.mod_lt m (by omega : 0 < n)
    exact_mod_cast (show m ≤ 2 * n * (m / n) by nlinarith)
  have hlog2n_le : Real.log (2 * (n : ℝ)) ≤ (1 / 2) * Real.log (m : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 * (n : ℝ)) ^ 2)
      (by exact_mod_cast (show (2 * n) ^ 2 ≤ m by nlinarith) : (2 * (n : ℝ)) ^ 2 ≤ m)
    rw [Real.log_pow] at h; push_cast at h; linarith
  have hlogm_le : Real.log (m : ℝ) ≤ Real.log (2 * (n : ℝ)) + Real.log ((m / n : ℕ) : ℝ) :=
    (Real.log_le_log hm_pos hm_le_mul).trans_eq (Real.log_mul (by positivity) hq_pos.ne')
  have hlogq_ge : (1 / 2) * Real.log (m : ℝ) ≤ Real.log ((m / n : ℕ) : ℝ) := by linarith
  have hlog_ratio : Real.log (Real.log (m : ℝ) / Real.log ((m / n : ℕ) : ℝ)) ≤
      2 * Real.log (2 * (n : ℝ)) / Real.log (m : ℝ) := by
    have hsub := Real.log_le_sub_one_of_pos (div_pos hlogm_pos hlogq_pos)
    have hrew : Real.log (m : ℝ) / Real.log ((m / n : ℕ) : ℝ) - 1 =
        (Real.log (m : ℝ) - Real.log ((m / n : ℕ) : ℝ)) / Real.log ((m / n : ℕ) : ℝ) := by
      field_simp [hlogq_pos.ne']
    have hlog2n_nn : 0 ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * n))
    calc Real.log (Real.log (m : ℝ) / Real.log ((m / n : ℕ) : ℝ))
        ≤ (Real.log (m : ℝ) - Real.log ((m / n : ℕ) : ℝ)) / Real.log ((m / n : ℕ) : ℝ) := by
          linarith
      _ ≤ Real.log (2 * (n : ℝ)) / ((1 / 2) * Real.log (m : ℝ)) :=
          div_le_div₀ hlog2n_nn (by linarith) (by positivity) hlogq_ge
      _ = 2 * Real.log (2 * (n : ℝ)) / Real.log (m : ℝ) := by ring
  have h30 : 30 / Real.log ((m / n : ℕ) : ℝ) ≤ 60 / Real.log (m : ℝ) := by
    calc 30 / Real.log ((m / n : ℕ) : ℝ) ≤ 30 / ((1 / 2) * Real.log (m : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogq_ge
      _ = 60 / Real.log (m : ℝ) := by ring
  have : (4 * Real.log (2 * (n : ℝ)) + 120) / Real.log (m : ℝ) =
      2 * (2 * Real.log (2 * (n : ℝ)) / Real.log (m : ℝ) + 60 / Real.log (m : ℝ)) := by ring
  linarith

private lemma exists_inv_mertensEulerProd_le :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n → (mertensEulerProd n)⁻¹ ≤ C * Real.log (n : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := EulerProduct.exists_abs_prod_prime_div_sub_one_div_log_sub_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.exp Real.eulerMascheroniConstant + C / Real.log 2, by positivity, fun n hn ↦ ?_⟩
  have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log zero_lt_two hn_r
  have h := hC (n : ℝ) hn_r
  rw [Nat.floor_natCast, ← EulerProduct.prod_prime_one_sub_inv_eq_prod_div_sub_one,
    prod_inv_distrib] at h
  have hdiv : C / Real.log (n : ℝ) ≤ C / Real.log 2 :=
    div_le_div_of_nonneg_left hC_pos.le hlog2 hlogn
  refine (div_le_iff₀ (hlog2.trans_le hlogn)).mp ?_
  rw [mertensEulerProd]; linarith [(abs_le.mp h).2]

private lemma exists_dvd_Ioc_sq_of_smooth {n u : ℕ} (hn : 1 ≤ n) (hu : n < u)
    (hsmooth : ∀ q : ℕ, q.Prime → q ∣ u → q ≤ n) :
    ∃ w : ℕ, w ∣ u ∧ n < w ∧ w ≤ n ^ 2 := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases hle : u ≤ n ^ 2
    · exact ⟨u, dvd_rfl, hu, hle⟩
    · set p := u.minFac
      have hp_pr : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ u := Nat.minFac_dvd u
      have hpn : p ≤ n := hsmooth p hp_pr hp_dvd
      have hu'_gt : n < u / p := (Nat.lt_div_iff_mul_lt' hp_dvd n).mpr (by nlinarith)
      obtain ⟨w, hwu', hwn, hwn2⟩ := ih (u / p) (Nat.div_lt_self (by omega) hp_pr.one_lt) hu'_gt
        fun q hq hqu ↦ hsmooth q hq (hqu.trans (Nat.div_dvd_of_dvd hp_dvd))
      exact ⟨w, hwu'.trans (Nat.div_dvd_of_dvd hp_dvd), hwn, hwn2⟩

private lemma divisorIooSet_one_subset_three_cover {n m : ℕ} (hn : 2 ≤ n) (hm : n ^ 3 ≤ m) :
    divisorIooSet 1 n (m + 1) ⊆
      (⋃ p ∈ (Ioc n (m / n)).filter Nat.Prime,
        {x : ℕ | 0 < x ∧ p ∣ x ∧ ∀ q ∈ ((Icc 1 m).filter Nat.Prime).erase p, ¬ q * p ∣ x}) ∪
      ((⋃ p ∈ (Ioc (m / n) m).filter Nat.Prime,
        {x : ℕ | 0 < x ∧ p ∣ x ∧ ∀ q ∈ ((Ioc n m).filter Nat.Prime).erase p, ¬ q * p ∣ x}) ∪
       (⋃ pz ∈ compositePairs n,
        {x : ℕ | 0 < x ∧ (pz.1 * pz.2) ∣ x ∧
          ∀ q ∈ (Icc 1 m).filter Nat.Prime, ¬ q * (pz.1 * pz.2) ∣ x})) := by
  intro x hx
  rcases mem_divisorIooSet_iff.mp hx with ⟨hx0, hcnt⟩
  rw [divisorIooCount_def] at hcnt
  obtain ⟨d, hd_eq⟩ := card_eq_one.mp hcnt
  rcases mem_filter.mp (hd_eq.symm ▸ mem_singleton_self d) with ⟨hd_Ioo, hdx⟩
  rcases mem_Ioo.mp hd_Ioo with ⟨hnd, hdm⟩
  have huniq : ∀ e : ℕ, e ∣ x → n < e → e ≤ m → e = d := fun e hex hne hem ↦ by
    have he : e ∈ (Ioo n (m + 1)).filter (· ∣ x) :=
      mem_filter.mpr ⟨mem_Ioo.mpr ⟨hne, by omega⟩, hex⟩
    rwa [hd_eq, mem_singleton] at he
  by_cases hd_pr : d.Prime
  · by_cases hle : d ≤ m / n
    · left; refine Set.mem_iUnion₂.mpr ⟨d, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hnd, hle⟩, hd_pr⟩,
        hx0, hdx, fun q hq hqdx ↦ ?_⟩
      rcases mem_erase.mp hq with ⟨hqne, hqIcc⟩
      rcases mem_filter.mp hqIcc with ⟨hq_rng, hq_pr⟩
      by_cases hqn : q ≤ n
      · have := (Nat.le_div_iff_mul_le (by omega : 0 < n)).mp hle
        have := huniq (q * d) hqdx (by nlinarith [hq_pr.two_le]) (by nlinarith)
        nlinarith [hq_pr.two_le]
      · exact hqne (huniq q ((dvd_mul_right q d).trans hqdx) (by omega) (mem_Icc.mp hq_rng).2)
    · right; left; refine Set.mem_iUnion₂.mpr ⟨d,
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hd_pr⟩, hx0, hdx, fun q hq hqdx ↦ ?_⟩
      rcases mem_erase.mp hq with ⟨hqne, hqIoc⟩
      rcases mem_Ioc.mp (mem_filter.mp hqIoc).1 with ⟨hnq, hqm⟩
      exact hqne (huniq q ((dvd_mul_right q d).trans hqdx) hnq hqm)
  · right; right
    have hsmooth : ∀ q : ℕ, q.Prime → q ∣ d → q ≤ n := fun q hq hqd ↦ by
      by_contra! hqn
      exact hd_pr ((huniq q (hqd.trans hdx) hqn ((Nat.le_of_dvd (by omega) hqd).trans (by omega)))
        ▸ hq)
    obtain ⟨w, hwd, hwn, hwn2⟩ := exists_dvd_Ioc_sq_of_smooth (by omega) hnd hsmooth
    have hd_le_sq : d ≤ n ^ 2 := (huniq w (hwd.trans hdx) hwn (hwn2.trans (by nlinarith))) ▸ hwn2
    set p := d.minFac; set z := d / p
    have hp_pr : p.Prime := Nat.minFac_prime (by omega)
    have hpz : p * z = d := Nat.mul_div_cancel' (Nat.minFac_dvd d)
    have hpn : p ≤ n := hsmooth p hp_pr (Nat.minFac_dvd d)
    have hz_gt1 : 1 < z := by
      have := Nat.pos_of_mul_pos_left (hpz.symm ▸ (by omega : 0 < d))
      by_contra! hz1; exact hd_pr (by rw [← hpz, show z = 1 by omega, mul_one]; exact hp_pr)
    have hzn : z ≤ n := by
      by_contra! hnz
      have := huniq z ((dvd_mul_left z p).trans (hpz.symm ▸ hdx)) hnz
        (by nlinarith [hp_pr.two_le])
      nlinarith [hp_pr.two_le]
    have hp_le_z : p ≤ z.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
      ((Nat.minFac_dvd z).trans (hpz ▸ dvd_mul_left z p))
    refine Set.mem_iUnion₂.mpr ⟨(p, z), ?_, hx0, hpz.symm ▸ hdx, fun q hq hqdx ↦ ?_⟩
    · simp only [compositePairs, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨⟨hp_pr.two_le, hpn⟩, hp_pr⟩, ⟨hz_gt1, hzn⟩⟩, by omega, hp_le_z⟩
    · rcases mem_filter.mp hq with ⟨hqIcc, hq_pr⟩; rw [hpz] at hqdx
      by_cases hqn : q ≤ n
      · have := huniq (q * d) hqdx (by nlinarith [hq_pr.two_le]) (by nlinarith)
        nlinarith [hq_pr.two_le]
      · exact hd_pr ((huniq q ((dvd_mul_right q d).trans hqdx) (by omega) (mem_Icc.mp hqIcc).2)
          ▸ hq_pr)

private noncomputable def sieveExp : ℝ := Nat.fundamentalLemmaExponent 1 2 21

private lemma sieveExp_ge_seventeen : 17 ≤ sieveExp := by
  rw [sieveExp, Nat.fundamentalLemmaExponent_apply, Nat.brunBaseOrder_apply]; push_cast
  linarith [Nat.cast_nonneg (α := ℝ) ⌈((2 : ℝ) + 2) * (1 + 2 * 21 / Real.log 2)⌉₊]

private lemma sifted_card_minFac_le {p M : ℕ} (hp3 : 3 ≤ p) (hpM : p ≤ M)
    (hM : (2 : ℝ) ^ (3 * sieveExp) ≤ (M : ℝ)) :
    (((Icc 1 M).filter (fun z ↦ 1 < z ∧ p ≤ z.minFac)).card : ℝ) ≤
      (6 * sieveExp + 2) * (M : ℝ) / Real.log (p : ℝ) := by
  have hs17 : 17 ≤ sieveExp := sieveExp_ge_seventeen
  have hM_ge2 : (2 : ℝ) ≤ M := by
    have h1 := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : (1 : ℝ) ≤ 3 * sieveExp)
    simpa using h1.trans hM
  have hM_pos : (0 : ℝ) < M := by linarith
  set z₀ : ℝ := min ((p : ℝ) - 1 / 2) ((M : ℝ) ^ (1 / (3 * sieveExp)))
  have hp_r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hz0_ge2 : 2 ≤ z₀ := le_min (by linarith) <| by
    have h2 : (2 : ℝ) = ((2 : ℝ) ^ (3 * sieveExp)) ^ (1 / (3 * sieveExp)) := by
      rw [← Real.rpow_mul zero_le_two, mul_one_div_cancel (by linarith), Real.rpow_one]
    exact h2 ▸ Real.rpow_le_rpow (by positivity) hM (by positivity)
  have hz0_pos : 0 < z₀ := by linarith
  set D : ℝ := z₀ ^ sieveExp
  have hD_sq_lt : D ^ 2 < (M : ℝ) := by
    calc D ^ 2 = z₀ ^ (2 * sieveExp) := by
          rw [← Real.rpow_natCast D 2, ← Real.rpow_mul hz0_pos.le]; congr 1; push_cast; ring
      _ ≤ ((M : ℝ) ^ (1 / (3 * sieveExp))) ^ (2 * sieveExp) :=
          Real.rpow_le_rpow hz0_pos.le (min_le_right _ _) (by positivity)
      _ = (M : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_mul hM_pos.le]; congr 1; field_simp
      _ < (M : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
      _ = M := Real.rpow_one _
  have hsieve := Nat.siftedSeqSum_le_of_satisfiesSieveAxioms (fun _ _ ↦ zero_le_one) (by simp)
    (Nat.satisfiesSieveAxiomA0_inv_cast ∅)
    (Nat.satisfiesSieveAxiomA1_const_one_inv (Nat.siftingPrimeProd_pos ∅ z₀).ne'
      (Real.one_le_rpow (by linarith) (by linarith)) hD_sq_lt)
    (by simpa using Nat.satisfiesSieveAxiomA2_inv_cast ∅ z₀)
    hz0_ge2 (le_rfl : Nat.fundamentalLemmaExponent 1 2 21 ≤ sieveExp) le_rfl
  have hcard_le : (((Icc 1 M).filter (fun z ↦ 1 < z ∧ p ≤ z.minFac)).card : ℝ) ≤
      Nat.siftedSeqSum (fun _ ↦ (1 : ℝ)) M (Nat.siftingPrimeProd ∅ z₀) := by
    rw [Nat.siftedSeqSum_def, sum_const, nsmul_eq_mul, mul_one]
    refine Nat.cast_le.mpr (card_le_card fun z hz ↦ ?_)
    rcases mem_filter.mp hz with ⟨hzIcc, _, hpz⟩
    refine mem_filter.mpr ⟨hzIcc, ?_⟩; by_contra hne
    set q := (Nat.gcd z (Nat.siftingPrimeProd ∅ z₀)).minFac
    have hq_pr : q.Prime := Nat.minFac_prime hne
    have hq_le : (q : ℝ) ≤ z₀ := ((Nat.mem_siftingPrimes_iff_le hz0_pos.le).mp
      ((Nat.dvd_siftingPrimeProd_iff_of_prime hq_pr).mp
        ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)))).2.2
    have hp_le : (p : ℝ) ≤ q := by
      exact_mod_cast hpz.trans
        (Nat.minFac_le_of_dvd hq_pr.two_le ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)))
    linarith [min_le_left ((p : ℝ) - 1 / 2) ((M : ℝ) ^ (1 / (3 * sieveExp)))]
  have heuler : Nat.sieveEulerProd ∅ (fun d ↦ 1 / (d : ℝ)) z₀ ≤ 1 / Real.log z₀ := by
    rw [Nat.sieveEulerProd_eq_prod, Nat.siftingPrimes_empty,
      ← EulerProduct.filter_Icc_one_prime_eq_primesLE, one_div]
    have hinv := EulerProduct.log_le_prod_floor_prime_one_sub_inv hz0_pos
    rw [prod_inv_distrib] at hinv
    exact (le_inv_comm₀ (Real.log_pos (by linarith)) (mertensEulerProd_pos ⌊z₀⌋₊)).mp hinv
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hlogM_ge : Real.log (p : ℝ) ≤ Real.log (M : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hpM)
  have hlogz0_ge : (1 / (3 * sieveExp)) * Real.log (p : ℝ) ≤ Real.log z₀ := by
    rcases min_cases ((p : ℝ) - 1 / 2) ((M : ℝ) ^ (1 / (3 * sieveExp))) with ⟨heq, _⟩ | ⟨heq, _⟩
    · dsimp only [z₀]; rw [heq]
      have hlog := Real.log_le_log (by linarith) (by nlinarith : (p : ℝ) ≤ ((p : ℝ) - 1 / 2) ^ 2)
      rw [Real.log_pow] at hlog; push_cast at hlog
      have := one_div_le_one_div_of_le zero_lt_two (by linarith : (2 : ℝ) ≤ 3 * sieveExp)
      nlinarith
    · dsimp only [z₀]; rw [heq, Real.log_rpow hM_pos]
      exact mul_le_mul_of_nonneg_left hlogM_ge (by positivity)
  have hterm1 : 2 * (M : ℝ) * Nat.sieveEulerProd ∅ (fun d ↦ 1 / (d : ℝ)) z₀ ≤
      6 * sieveExp * (M : ℝ) / Real.log (p : ℝ) :=
    (mul_le_mul_of_nonneg_left (heuler.trans
      (one_div_le_one_div_of_le (by positivity) hlogz0_ge)) (by positivity)).trans_eq
      (by field_simp; ring)
  have hterm2 : 2 * ((M : ℝ) / (Real.log (M : ℝ)) ^ (1 : ℝ)) ≤
      2 * (M : ℝ) / Real.log (p : ℝ) := by
    rw [Real.rpow_one, mul_div_assoc']
    exact div_le_div_of_nonneg_left (by positivity) hlogp_pos hlogM_ge
  have hsum_eq : 6 * sieveExp * (M : ℝ) / Real.log (p : ℝ) + 2 * (M : ℝ) / Real.log (p : ℝ) =
      (6 * sieveExp + 2) * (M : ℝ) / Real.log (p : ℝ) := by ring
  linarith [hcard_le.trans hsieve]

private lemma sum_Ioc_minFac_inv_le {n p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp2 : p ^ 2 ≤ n)
    (hn : (2 : ℝ) ^ (6 * sieveExp) ≤ (n : ℝ)) :
    ∑ z ∈ (Ioc (n / p) n).filter (fun z ↦ 1 < z ∧ p ≤ z.minFac), (1 / (z : ℝ)) ≤
      (2 / Real.log 2 + 1) * (2 * (6 * sieveExp + 2)) := by
  set u₀ : ℕ := n / p
  have hp_u0 : p ≤ u₀ := (Nat.le_div_iff_mul_le hp.pos).mpr (by nlinarith)
  have hu0_pos : 0 < u₀ := by omega
  have hdm_u0 : p * u₀ + n % p = n := Nat.div_add_mod n p
  have hmod_lt : n % p < p := Nat.mod_lt n hp.pos
  set K : ℕ := Nat.log 2 (2 * p)
  let blk : ℕ → Finset ℕ := fun k ↦
    (Ioc (2 ^ k * u₀) (2 ^ (k + 1) * u₀)).filter (fun z ↦ 1 < z ∧ p ≤ z.minFac)
  have hsub : (Ioc u₀ n).filter (fun z ↦ 1 < z ∧ p ≤ z.minFac) ⊆ (range (K + 1)).biUnion blk := by
    intro z hz; rcases mem_filter.mp hz with ⟨hzIoc, hz1, hpz⟩
    rcases mem_Ioc.mp hzIoc with ⟨hu0z, hzn⟩
    have hdiv_ge : 1 ≤ (z - 1) / u₀ := (Nat.le_div_iff_mul_le hu0_pos).mpr (by omega)
    set k : ℕ := Nat.log 2 ((z - 1) / u₀)
    have h2k_le : 2 ^ k * u₀ ≤ z - 1 :=
      (Nat.le_div_iff_mul_le hu0_pos).mp (Nat.pow_log_le_self 2 (by omega))
    have hk_lt : k < K + 1 := by
      by_contra! hge
      have hcov : n ≤ 2 ^ (K + 1) * u₀ := by
        have hlt1 : 2 * p < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self one_lt_two (2 * p)
        have := Nat.mul_le_mul_right u₀ hlt1.le; nlinarith
      have := Nat.mul_le_mul_right u₀ (Nat.pow_le_pow_right two_pos hge); omega
    have hlt_hi : z - 1 < 2 ^ (k + 1) * u₀ := by
      have h1 : (z - 1) / u₀ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two _
      have := Nat.div_add_mod (z - 1) u₀; have := Nat.mod_lt (z - 1) hu0_pos; nlinarith
    exact mem_biUnion.mpr ⟨k, mem_range.mpr hk_lt,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hz1, hpz⟩⟩
  have hblk_disj : Set.PairwiseDisjoint (range (K + 1) : Set ℕ) blk := by
    have hlt : ∀ i j, i < j → Disjoint (blk i) (blk j) := fun i j hij ↦
      disjoint_left.mpr fun z hzi hzj ↦ by
        have := (mem_Ioc.mp (mem_filter.mp hzi).1).2; have := (mem_Ioc.mp (mem_filter.mp hzj).1).1
        have : 2 ^ (i + 1) * u₀ ≤ 2 ^ j * u₀ :=
          Nat.mul_le_mul_right u₀ (Nat.pow_le_pow_right two_pos hij)
        omega
    exact fun i _ j _ hij ↦ (lt_or_gt_of_ne hij).elim (hlt i j) fun h ↦ (hlt j i h).symm
  have hblk_bound : ∀ k ∈ range (K + 1),
      ∑ z ∈ blk k, (1 / (z : ℝ)) ≤ 2 * (6 * sieveExp + 2) / Real.log (p : ℝ) := by
    intro k _; set M : ℕ := 2 ^ (k + 1) * u₀
    have h2k_ge : 2 ≤ 2 ^ (k + 1) := by have := Nat.one_le_pow k 2 two_pos; rw [pow_succ]; omega
    have hM_ge_pow : (2 : ℝ) ^ (3 * sieveExp) ≤ M := by
      have hsq : ((2 : ℝ) ^ (3 * sieveExp)) ^ 2 ≤ (M : ℝ) ^ 2 := by
        have hpow : ((2 : ℝ) ^ (3 * sieveExp)) ^ 2 = (2 : ℝ) ^ (6 * sieveExp) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring
        have hM2 : (n : ℝ) ≤ (M : ℝ) ^ 2 := by
          have : 2 * u₀ ≤ M := Nat.mul_le_mul_right u₀ h2k_ge
          exact_mod_cast (show n ≤ M ^ 2 by nlinarith)
        linarith
      exact le_of_sq_le_sq hsq (Nat.cast_nonneg M)
    have hpM : p ≤ M := by dsimp only [M]; nlinarith
    have hblk_sub : blk k ⊆ (Icc 1 M).filter (fun z ↦ 1 < z ∧ p ≤ z.minFac) := fun z hz ↦ by
      rcases mem_filter.mp hz with ⟨hzIoc, hz1, hpz⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (mem_Ioc.mp hzIoc).2⟩, hz1, hpz⟩
    have hlo_pos : (0 : ℝ) < ((2 ^ k * u₀ : ℕ) : ℝ) := by positivity
    have hsum1 : ∑ z ∈ blk k, (1 / (z : ℝ)) ≤ ((blk k).card : ℝ) * (1 / ((2 ^ k * u₀ : ℕ) : ℝ)) :=
      (sum_le_sum fun z hz ↦ one_div_le_one_div_of_le hlo_pos
        (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hz).1).1.le)).trans_eq
        (by rw [sum_const, nsmul_eq_mul])
    have hcard := (Nat.cast_le (α := ℝ).mpr (card_le_card hblk_sub)).trans
      (sifted_card_minFac_le hp3 hpM hM_ge_pow)
    have hM_eq : (M : ℝ) = 2 * ((2 ^ k * u₀ : ℕ) : ℝ) := by
      exact_mod_cast (show M = 2 * (2 ^ k * u₀) by simp only [M, pow_succ]; ring)
    refine (hsum1.trans (mul_le_mul_of_nonneg_right hcard (by positivity))).trans_eq ?_
    rw [hM_eq]; field_simp [hlo_pos.ne']
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogp_ge1 : 1 ≤ Real.log (p : ℝ) := by
    have h3 : Real.exp 1 ≤ p := by
      have hp3_r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      linarith [Real.exp_one_lt_d9]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
  have hK_le : ((K + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2 + 1) * Real.log (p : ℝ) := by
    have hpow : (2 : ℝ) ^ K ≤ (p : ℝ) ^ 2 := by
      have := Nat.pow_log_le_self 2 (by omega : 2 * p ≠ 0)
      exact_mod_cast (show 2 ^ K ≤ p ^ 2 by nlinarith)
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ K) hpow
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog
    have hK_div : (K : ℝ) ≤ (2 / Real.log 2) * Real.log (p : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; linarith
    push_cast; nlinarith
  have hpos_rhs : 0 ≤ 2 * (6 * sieveExp + 2) / Real.log (p : ℝ) := by
    have := sieveExp_ge_seventeen; positivity
  calc ∑ z ∈ (Ioc u₀ n).filter (fun z ↦ 1 < z ∧ p ≤ z.minFac), (1 / (z : ℝ))
      ≤ ∑ z ∈ (range (K + 1)).biUnion blk, (1 / (z : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ k ∈ range (K + 1), ∑ z ∈ blk k, (1 / (z : ℝ)) := sum_biUnion hblk_disj
    _ ≤ ((K + 1 : ℕ) : ℝ) * (2 * (6 * sieveExp + 2) / Real.log (p : ℝ)) :=
        (sum_le_sum hblk_bound).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])
    _ ≤ ((2 / Real.log 2 + 1) * Real.log (p : ℝ)) * (2 * (6 * sieveExp + 2) / Real.log (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hK_le hpos_rhs
    _ = (2 / Real.log 2 + 1) * (2 * (6 * sieveExp + 2)) := by
        field_simp [(by linarith : (0 : ℝ) < Real.log (p : ℝ)).ne']

private lemma sum_case2_le {n : ℕ} (hn2 : 2 ≤ n) (hn : (2 : ℝ) ^ (6 * sieveExp) ≤ (n : ℝ)) :
    ∑ pz ∈ compositePairs n, (1 / ((pz.1 * pz.2 : ℕ) : ℝ)) ≤
      1 + (Real.log (Real.log (n : ℝ)) + 6) ^ 2 +
        (2 / Real.log 2 + 1) * (2 * (6 * sieveExp + 2)) * (Real.log (Real.log (n : ℝ)) + 6) := by
  let Z : ℕ → ℝ := fun p ↦
    ∑ z ∈ (Ioc (n / p) n).filter (fun z ↦ 1 < z ∧ p ≤ z.minFac), 1 / (z : ℝ)
  have hrewrite : ∑ pz ∈ compositePairs n, (1 / ((pz.1 * pz.2 : ℕ) : ℝ)) =
      ∑ p ∈ (Icc 2 n).filter Nat.Prime, (1 / (p : ℝ)) * Z p := by
    rw [compositePairs, sum_filter, sum_product]
    refine sum_congr rfl fun p hp ↦ ?_
    have hsub_eq : (Icc 2 n).filter (fun z ↦ n < p * z ∧ p ≤ z.minFac) =
        (Ioc (n / p) n).filter (fun z ↦ 1 < z ∧ p ≤ z.minFac) := by
      ext z; simp only [mem_filter, mem_Icc, mem_Ioc]
      have : n / p < z ↔ n < p * z := by
        rw [Nat.div_lt_iff_lt_mul (mem_filter.mp hp).2.pos, mul_comm]
      omega
    rw [mul_sum, sum_filter, ← sum_filter, hsub_eq, sum_filter]
    exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [Nat.cast_mul, mul_comm]
  rw [hrewrite]
  have hprime_sum : ∑ p ∈ (Icc 2 n).filter Nat.Prime, (1 / (p : ℝ)) ≤
      Real.log (Real.log (n : ℝ)) + 6 := by
    have hset : (Icc 2 n).filter Nat.Prime = Nat.primesLE n := by
      ext p; simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
      exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨h2, hp⟩, fun ⟨h2, hp⟩ ↦ ⟨⟨hp.two_le, h2⟩, hp⟩⟩
    rw [hset]; simpa only [one_div] using Nat.sum_primesLE_inv_le hn2
  have hloglog_nn : 0 ≤ Real.log (Real.log (n : ℝ)) + 6 :=
    (sum_nonneg fun _ _ ↦ by positivity).trans hprime_sum
  set C_s : ℝ := (2 / Real.log 2 + 1) * (2 * (6 * sieveExp + 2))
  have hCs_nn : 0 ≤ C_s := by
    have := sieveExp_ge_seventeen; have := Real.log_pos one_lt_two; positivity
  have hterm : ∀ p ∈ (Icc 2 n).filter Nat.Prime,
      (1 / (p : ℝ)) * Z p ≤ (if p = 2 then (1 : ℝ) else 0) +
        (1 / (p : ℝ)) * (Real.log (Real.log (n : ℝ)) + 6) + (1 / (p : ℝ)) * C_s := by
    intro p hp; have hp_pr : p.Prime := (mem_filter.mp hp).2
    rcases eq_or_lt_of_le hp_pr.two_le with rfl | hp2
    · simp only [↓reduceIte]
      have hZ2 : Z 2 ≤ 1 := by
        have h1 : Z 2 ≤ ∑ _z ∈ Ioc (n / 2) n, (1 / ((n / 2 + 1 : ℕ) : ℝ)) :=
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity).trans
            (sum_le_sum fun z hz ↦ one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast (mem_Ioc.mp hz).1))
        rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one_div] at h1
        exact h1.trans ((div_le_one (by positivity)).mpr
          (by exact_mod_cast (by omega : n - n / 2 ≤ n / 2 + 1)))
      have : (0 : ℝ) ≤ (1 / ((2 : ℕ) : ℝ)) * (Real.log (Real.log (n : ℝ)) + 6) := by positivity
      have : (0 : ℝ) ≤ (1 / ((2 : ℕ) : ℝ)) * C_s := by positivity
      have : (1 / ((2 : ℕ) : ℝ)) * Z 2 ≤ 1 := by norm_num; linarith
      linarith
    · simp only [show p ≠ 2 by omega, ↓reduceIte, zero_add]
      by_cases hsq : p ^ 2 ≤ n
      · have h1 := mul_le_mul_of_nonneg_left (sum_Ioc_minFac_inv_le hp_pr (by omega) hsq hn)
          (by positivity : 0 ≤ 1 / (p : ℝ))
        linarith [show (0 : ℝ) ≤ (1 / (p : ℝ)) * (Real.log (Real.log (n : ℝ)) + 6) by positivity]
      · have hZ_sub : (Ioc (n / p) n).filter (fun z ↦ 1 < z ∧ p ≤ z.minFac) ⊆
            (Icc 2 n).filter Nat.Prime := fun z hz ↦ by
          rcases mem_filter.mp hz with ⟨hzIoc, hz1, hpz⟩
          have hzn : z ≤ n := (mem_Ioc.mp hzIoc).2
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hz1, hzn⟩, ?_⟩
          by_contra hnp
          have := Nat.minFac_sq_le_self (by omega) hnp; have := Nat.pow_le_pow_left hpz 2; omega
        have h1 := mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hZ_sub
          fun _ _ _ ↦ by positivity).trans hprime_sum) (by positivity : 0 ≤ 1 / (p : ℝ))
        linarith [show (0 : ℝ) ≤ (1 / (p : ℝ)) * C_s by positivity]
  have hsum_le := sum_le_sum hterm
  simp only [sum_add_distrib, ← sum_mul] at hsum_le
  have h2_sum : ∑ p ∈ (Icc 2 n).filter Nat.Prime, (if p = 2 then (1 : ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']; split_ifs <;> norm_num
  have hmul1 : (∑ p ∈ (Icc 2 n).filter Nat.Prime, (1 / (p : ℝ))) *
      (Real.log (Real.log (n : ℝ)) + 6) ≤ (Real.log (Real.log (n : ℝ)) + 6) ^ 2 :=
    sq (Real.log (Real.log (n : ℝ)) + 6) ▸ mul_le_mul_of_nonneg_right hprime_sum hloglog_nn
  have hmul2 : (∑ p ∈ (Icc 2 n).filter Nat.Prime, (1 / (p : ℝ))) * C_s ≤
      C_s * (Real.log (Real.log (n : ℝ)) + 6) := by
    rw [mul_comm C_s]; exact mul_le_mul_of_nonneg_right hprime_sum hCs_nn
  linarith

private lemma exists_divisorIooDensity_one_le :
    ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n ^ 3 ≤ m →
      divisorIooDensity 1 n (m + 1) ≤
        mertensEulerProd m *
          (Real.log (Real.log (m : ℝ) / Real.log (n : ℝ)) + 30 / Real.log (n : ℝ) + 1 +
            C * Real.log (n : ℝ) * (4 * Real.log (2 * (n : ℝ)) + 120) / Real.log (m : ℝ) +
            1 + (Real.log (Real.log (n : ℝ)) + 6) ^ 2 +
            C * (Real.log (Real.log (n : ℝ)) + 6)) := by
  obtain ⟨C_M, hCM_pos, hCM⟩ := exists_inv_mertensEulerProd_le
  set C_s : ℝ := (2 / Real.log 2 + 1) * (2 * (6 * sieveExp + 2))
  refine ⟨max C_M C_s, lt_of_lt_of_le hCM_pos (le_max_left _ _),
    max 4 (⌈(2 : ℝ) ^ (6 * sieveExp)⌉₊ + 1), fun n hn m hm ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := by omega
  have hn_sieve : (2 : ℝ) ^ (6 * sieveExp) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by have := (le_max_right 4 _).trans hn; omega :
      ⌈(2 : ℝ) ^ (6 * sieveExp)⌉₊ ≤ n))
  have hmain := hasAsymptoticDensity_le_sum_three_iUnion _ _ _
    (divisorIooSet_one_subset_three_cover hn2 hm) (hasAsymptoticDensity_divisorIooSet 1 n (m + 1))
    (fun p hp ↦ hasAsymptoticDensity_dvd_and_not_mul_prime (mem_filter.mp hp).2.pos _
      fun q hq ↦ (mem_filter.mp (mem_erase.mp hq).2).2)
    (fun p hp ↦ hasAsymptoticDensity_dvd_and_not_mul_prime (mem_filter.mp hp).2.pos _
      fun q hq ↦ (mem_filter.mp (mem_erase.mp hq).2).2)
    (fun pz hpz ↦ hasAsymptoticDensity_dvd_and_not_mul_prime (by
      rw [compositePairs] at hpz
      have h := mem_product.mp (mem_filter.mp hpz).1
      exact Nat.mul_pos (by have := (mem_Icc.mp (mem_filter.mp h.1).1).1; omega)
        (by have := (mem_Icc.mp h.2).1; omega)) _
      fun q hq ↦ (mem_filter.mp hq).2)
  have hPm_pos : 0 < mertensEulerProd m := mertensEulerProd_pos m
  have hq_ge : n ≤ m / n := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have h1a : ∑ p ∈ (Ioc n (m / n)).filter Nat.Prime,
      (∏ q ∈ ((Icc 1 m).filter Nat.Prime).erase p, (1 - 1 / (q : ℝ))) / (p : ℝ) ≤
      mertensEulerProd m *
        (Real.log (Real.log (m : ℝ) / Real.log (n : ℝ)) + 30 / Real.log (n : ℝ) + 1) := by
    have heq : ∑ p ∈ (Ioc n (m / n)).filter Nat.Prime,
        (∏ q ∈ ((Icc 1 m).filter Nat.Prime).erase p, (1 - 1 / (q : ℝ))) / (p : ℝ) =
        mertensEulerProd m * ∑ p ∈ (Ioc n (m / n)).filter Nat.Prime, (1 / ((p : ℝ) - 1)) := by
      rw [mul_sum]; refine sum_congr rfl fun p hp ↦ ?_
      rcases mem_filter.mp hp with ⟨hpIoc, hpr⟩
      have hpm : p ∈ (Icc 1 m).filter Nat.Prime := mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hpr.one_le, (mem_Ioc.mp hpIoc).2.trans (Nat.div_le_self m n)⟩, hpr⟩
      rw [prod_filter_erase_div hpm hpr, mertensEulerProd, mul_one_div]
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hq_pos : (0 : ℝ) < (m / n : ℕ) := by exact_mod_cast (by omega : 0 < m / n)
    have hlog_le : Real.log (Real.log ((m / n : ℕ) : ℝ) / Real.log (n : ℝ)) ≤
        Real.log (Real.log (m : ℝ) / Real.log (n : ℝ)) :=
      Real.log_le_log (div_pos (hlogn_pos.trans_le
        (Real.log_le_log (by positivity) (by exact_mod_cast hq_ge))) hlogn_pos)
        (div_le_div_of_nonneg_right (Real.log_le_log hq_pos
          (by exact_mod_cast Nat.div_le_self m n)) hlogn_pos.le)
    rw [heq]; refine mul_le_mul_of_nonneg_left ?_ hPm_pos.le
    linarith [sum_Ioc_prime_inv_sub_one_le hn2 hq_ge]
  have h1b : ∑ p ∈ (Ioc (m / n) m).filter Nat.Prime,
      (∏ q ∈ ((Ioc n m).filter Nat.Prime).erase p, (1 - 1 / (q : ℝ))) / (p : ℝ) ≤
      mertensEulerProd m * (max C_M C_s * Real.log (n : ℝ) *
        (4 * Real.log (2 * (n : ℝ)) + 120) / Real.log (m : ℝ)) := by
    have hnm : n ≤ m := (Nat.le_self_pow (by decide : 3 ≠ 0) n).trans hm
    have heq : ∑ p ∈ (Ioc (m / n) m).filter Nat.Prime,
        (∏ q ∈ ((Ioc n m).filter Nat.Prime).erase p, (1 - 1 / (q : ℝ))) / (p : ℝ) =
        mertensEulerProd m * ((mertensEulerProd n)⁻¹ *
          ∑ p ∈ (Ioc (m / n) m).filter Nat.Prime, (1 / ((p : ℝ) - 1))) := by
      rw [← mul_assoc, mul_sum]; refine sum_congr rfl fun p hp ↦ ?_
      rcases mem_filter.mp hp with ⟨hpIoc, hpr⟩
      have hp_mem : p ∈ (Ioc n m).filter Nat.Prime := mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hpIoc).1; omega, (mem_Ioc.mp hpIoc).2⟩, hpr⟩
      rw [prod_filter_erase_div hp_mem hpr, prod_Ioc_prime_eq_div hnm]; ring
    rw [heq]; refine mul_le_mul_of_nonneg_left ?_ hPm_pos.le
    have hinv : (mertensEulerProd n)⁻¹ ≤ max C_M C_s * Real.log (n : ℝ) :=
      (hCM n hn2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_natCast_nonneg n))
    have hsum_nn : 0 ≤ ∑ p ∈ (Ioc (m / n) m).filter Nat.Prime, (1 / ((p : ℝ) - 1)) :=
      sum_nonneg fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
        exact div_nonneg zero_le_one (by linarith)
    exact (mul_le_mul hinv (sum_Ioc_div_prime_inv_sub_one_le hn4 hm) hsum_nn
      (by positivity)).trans_eq (by ring)
  have h2 : ∑ pz ∈ compositePairs n,
      (∏ q ∈ (Icc 1 m).filter Nat.Prime, (1 - 1 / (q : ℝ))) / ((pz.1 * pz.2 : ℕ) : ℝ) ≤
      mertensEulerProd m * (1 + (Real.log (Real.log (n : ℝ)) + 6) ^ 2 +
        max C_M C_s * (Real.log (Real.log (n : ℝ)) + 6)) := by
    have heq : ∑ pz ∈ compositePairs n,
        (∏ q ∈ (Icc 1 m).filter Nat.Prime, (1 - 1 / (q : ℝ))) / ((pz.1 * pz.2 : ℕ) : ℝ) =
        mertensEulerProd m * ∑ pz ∈ compositePairs n, (1 / ((pz.1 * pz.2 : ℕ) : ℝ)) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by rw [mertensEulerProd, mul_one_div]
    have hloglog_nn : 0 ≤ Real.log (Real.log (n : ℝ)) + 6 :=
      (sum_nonneg fun _ _ ↦ by positivity).trans (Nat.sum_primesLE_inv_le hn2)
    rw [heq]; refine mul_le_mul_of_nonneg_left ?_ hPm_pos.le
    linarith [sum_case2_le hn2 hn_sieve,
      mul_le_mul_of_nonneg_right (le_max_right C_M C_s) hloglog_nn]
  linarith

end UpperBoundOne

section ClaimDeltaComparison

private lemma log_le_four_mul_sqrt_sqrt {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 4 * Real.sqrt (Real.sqrt t) := by
  have hs1 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hs2 : 0 < Real.sqrt (Real.sqrt t) := Real.sqrt_pos.mpr hs1
  have h1 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    conv_lhs => rw [← Real.mul_self_sqrt ht.le]
    rw [Real.log_mul hs1.ne' hs1.ne']; ring
  have h2 : Real.log (Real.sqrt t) = 2 * Real.log (Real.sqrt (Real.sqrt t)) := by
    conv_lhs => rw [← Real.mul_self_sqrt hs1.le]
    rw [Real.log_mul hs2.ne' hs2.ne']; ring
  linarith [Real.log_le_sub_one_of_pos hs2]

private lemma sq_log_le_sixteen_sqrt {t : ℝ} (ht : 1 ≤ t) :
    (Real.log t) ^ 2 ≤ 16 * Real.sqrt t := by
  have h2 := pow_le_pow_left₀ (Real.log_nonneg ht) (log_le_four_mul_sqrt_sqrt (by linarith)) 2
  have h3 : (4 * Real.sqrt (Real.sqrt t)) ^ 2 = 16 * Real.sqrt t := by
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg t)]; ring
  linarith

/-- Explicit exponent $c = 1 / 2$ version of Claim 1: for any
$0 < C_1 \le C_2$, eventually for all $n$ and all $m$ with
$C_1 \exp(3 n^{1/2}) \le m \le C_2 \exp(3 n^{1/2})$,
$\delta_1(n, m + 1) < \delta_0(n, m + 1)$. -/
theorem divisorIooDensity_one_lt_zero_half_pow {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m : ℕ,
      C₁ * Real.exp (3 * (n : ℝ) ^ (1 / 2 : ℝ)) ≤ (m : ℝ) →
      (m : ℝ) ≤ C₂ * Real.exp (3 * (n : ℝ) ^ (1 / 2 : ℝ)) →
      divisorIooDensity 1 n (m + 1) < divisorIooDensity 0 n (m + 1) := by
  obtain ⟨C, hC_pos, N₁, hbound⟩ := exists_divisorIooDensity_one_le
  set R : ℝ := max (max 4 (3 / C₁)) (max (-Real.log C₁) (Real.log C₂))
  set V₀ : ℝ := 2 * (34 + 2048 * C) + 2 * (100 + 10 * C) + 2
  refine ⟨max (max N₁ (⌈R ^ 2⌉₊ + 1)) (⌈Real.exp (V₀ ^ 2)⌉₊ + 1), fun n hn m hm_lo hm_hi ↦ ?_⟩
  have hn_N1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans (le_max_left _ _))
  have hV0_ge2 : 2 ≤ V₀ := by dsimp only [V₀]; linarith
  rw [(Real.sqrt_eq_rpow (n : ℝ)).symm] at hm_lo hm_hi
  set s : ℝ := Real.sqrt (n : ℝ)
  have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hs_ge_R : R ≤ s := by
    have hceil : ⌈R ^ 2⌉₊ ≤ n := by
      have := ((le_max_right N₁ _).trans (le_max_left _ _)).trans hn; omega
    have h1 : R ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    simpa [Real.sqrt_sq hR_pos.le] using Real.sqrt_le_sqrt h1
  have hs_ge4 : 4 ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs_ge_R
  have hs_ge_C1 : 3 / C₁ ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs_ge_R
  have hs_ge_negC1 : -Real.log C₁ ≤ s :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hs_ge_R
  have hs_ge_logC2 : Real.log C₂ ≤ s :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hs_ge_R
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by nlinarith)
  have hm_ge_cube : n ^ 3 ≤ m := by
    have hexp7 := Real.pow_div_factorial_le_exp (3 * s) (by positivity) 7
    have h7 : (3 * s) ^ 7 = 2187 * (n : ℝ) ^ 3 * s := by rw [← hs_sq]; ring
    have hfac : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
    have hC1s : 3 ≤ s * C₁ := (div_le_iff₀ hC₁).mp hs_ge_C1
    have hcube_r : ((n ^ 3 : ℕ) : ℝ) ≤ m := by
      rw [Nat.cast_pow]
      have h1 : (n : ℝ) ^ 3 ≤ C₁ * ((3 * s) ^ 7 / (Nat.factorial 7 : ℝ)) := by
        rw [h7, hfac]
        have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
        nlinarith
      exact h1.trans ((mul_le_mul_of_nonneg_left hexp7 hC₁.le).trans hm_lo)
    exact_mod_cast hcube_r
  have hnm : n ≤ m := (Nat.le_self_pow (by decide : 3 ≠ 0) n).trans hm_ge_cube
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_lo
  have hlogm_lo : s ≤ Real.log (m : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hm_lo
    rw [Real.log_mul hC₁.ne' (Real.exp_pos _).ne', Real.log_exp] at h1; linarith
  have hlogm_hi : Real.log (m : ℝ) ≤ 4 * s := by
    have h1 := Real.log_le_log hm_pos hm_hi
    rw [Real.log_mul (hC₁.trans_le hC₁₂).ne' (Real.exp_pos _).ne', Real.log_exp] at h1; linarith
  set u : ℝ := Real.log (n : ℝ)
  have hu_ge_V02 : V₀ ^ 2 ≤ u := by
    have h1 : Real.exp (V₀ ^ 2) ≤ n := (Nat.le_ceil _).trans
      (by exact_mod_cast (by have := (le_max_right (max N₁ (⌈R ^ 2⌉₊ + 1)) _).trans hn; omega :
        ⌈Real.exp (V₀ ^ 2)⌉₊ ≤ n))
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hu_ge1 : 1 ≤ u := by nlinarith
  have hu_pos : 0 < u := by linarith
  set v : ℝ := Real.sqrt u
  have hv_ge : V₀ ≤ v := by
    simpa [Real.sqrt_sq (by linarith : 0 ≤ V₀)] using Real.sqrt_le_sqrt hu_ge_V02
  have hv_sq : v ^ 2 = u := Real.sq_sqrt hu_pos.le
  have hterm_log : Real.log (Real.log (m : ℝ) / u) ≤ (1 / 2) * u + 2 := by
    have hdiv : Real.log (m : ℝ) / u ≤ 4 * s :=
      ((div_le_div_of_nonneg_left (by linarith) zero_lt_one hu_ge1).trans_eq (div_one _)).trans
        hlogm_hi
    have h1 := Real.log_le_log (div_pos (by linarith) hu_pos) hdiv
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos two_pos]
    have hlogs : Real.log s = (1 / 2) * u := by
      have h := Real.log_pow s 2; rw [hs_sq] at h; push_cast at h; linarith
    rw [Real.log_mul (by norm_num) (by linarith)] at h1; linarith
  have hterm_30 : 30 / u ≤ 30 :=
    (div_le_div_of_nonneg_left (by norm_num) zero_lt_one hu_ge1).trans_eq (div_one _)
  have hterm_1b : C * u * (4 * Real.log (2 * (n : ℝ)) + 120) / Real.log (m : ℝ) ≤ 2048 * C := by
    have hlog2n : Real.log (2 * (n : ℝ)) ≤ 2 * u := by
      rw [Real.log_mul two_ne_zero (by nlinarith : (n : ℝ) ≠ 0)]
      linarith [Real.log_le_sub_one_of_pos two_pos]
    have hsq_u : u ^ 2 ≤ 16 * Real.log (m : ℝ) :=
      (sq_log_le_sixteen_sqrt (by nlinarith)).trans (by linarith)
    rw [div_le_iff₀ (by linarith : 0 < Real.log (m : ℝ))]
    have h2 := mul_le_mul_of_nonneg_left
      (by linarith : 4 * Real.log (2 * (n : ℝ)) + 120 ≤ 128 * u) hu_pos.le
    nlinarith only [hC_pos, h2, hsq_u]
  have hsv_le : Real.sqrt v ≤ v := by
    have := Real.sq_sqrt (by linarith : 0 ≤ v); nlinarith [Real.sqrt_nonneg v]
  have hlog_u : Real.log u + 6 ≤ 10 * Real.sqrt v := by
    have h2 : 1 ≤ Real.sqrt v := by simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ v)
    linarith [log_le_four_mul_sqrt_sqrt hu_pos]
  have hterm_sq : (Real.log u + 6) ^ 2 ≤ 100 * v := by
    have h1 := pow_le_pow_left₀ (add_nonneg (Real.log_nonneg hu_ge1) (by norm_num)) hlog_u 2
    have h2 : (10 * Real.sqrt v) ^ 2 = 100 * v := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    linarith only [h1, h2]
  have hstrict : Real.log (Real.log (m : ℝ) / u) + 30 / u + 1 +
      C * u * (4 * Real.log (2 * (n : ℝ)) + 120) / Real.log (m : ℝ) +
      1 + (Real.log u + 6) ^ 2 + C * (Real.log u + 6) < u := by
    have hterm_lin : C * (Real.log u + 6) ≤ 10 * C * v := by
      nlinarith only [hC_pos, hlog_u, hsv_le]
    have hV0_def : V₀ = 2 * (34 + 2048 * C) + 2 * (100 + 10 * C) + 2 := rfl
    have hquad : (34 + 2048 * C) + (100 + 10 * C) * v < (1 / 2) * v ^ 2 := by
      nlinarith only [hv_ge, hV0_def, hC_pos]
    linarith only [hterm_log, hterm_30, hterm_1b, hterm_sq, hterm_lin, hquad, hv_sq]
  have hupper := hbound n hn_N1 m hm_ge_cube
  have hlower : mertensEulerProd m * u ≤ divisorIooDensity 0 n (m + 1) :=
    divisorIooDensity_zero_ge_prod_mul_log hn1 hnm
  calc divisorIooDensity 1 n (m + 1)
      ≤ mertensEulerProd m *
          (Real.log (Real.log (m : ℝ) / u) + 30 / u + 1 +
            C * u * (4 * Real.log (2 * (n : ℝ)) + 120) / Real.log (m : ℝ) +
            1 + (Real.log u + 6) ^ 2 + C * (Real.log u + 6)) := hupper
    _ < mertensEulerProd m * u := mul_lt_mul_of_pos_left hstrict (mertensEulerProd_pos m)
    _ ≤ divisorIooDensity 0 n (m + 1) := hlower

/-- Claim 1 from Section 2 of `arXiv:2501.10333`: there exists
$c > 0$ such that for every $0 < C_1 \le C_2$, eventually for all $n$ and all $m$ with
$C_1 \exp(3 n^c) \le m \le C_2 \exp(3 n^c)$, $\delta_1(n, m + 1) < \delta_0(n, m + 1)$. -/
theorem divisorIooDensity_one_lt_zero_of_theta_exp :
    ∃ c : ℝ, 0 < c ∧ ∀ C₁ C₂ : ℝ, 0 < C₁ → C₁ ≤ C₂ → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m : ℕ,
      C₁ * Real.exp (3 * (n : ℝ) ^ c) ≤ (m : ℝ) →
      (m : ℝ) ≤ C₂ * Real.exp (3 * (n : ℝ) ^ c) →
      divisorIooDensity 1 n (m + 1) < divisorIooDensity 0 n (m + 1) :=
  ⟨1 / 2, by norm_num, fun _ _ hC₁ hC₁₂ ↦ divisorIooDensity_one_lt_zero_half_pow hC₁ hC₁₂⟩

end ClaimDeltaComparison

section EventualAntitonicity

private lemma divisorIooDensity_one_ge_prod_mul_sum {n m : ℕ} (hn : 1 ≤ n) :
    mertensEulerProd (m - 1) * ∑ p ∈ (Ioo n m).filter Nat.Prime, (1 / (p : ℝ)) ≤
      divisorIooDensity 1 n m := by
  set S : Finset ℕ := (Ioo n m).filter Nat.Prime
  set Q : Finset ℕ := (Icc 1 (m - 1)).filter Nat.Prime
  let E : ℕ → Set ℕ := fun p ↦ {x : ℕ | 0 < x ∧ p ∣ x ∧ ∀ q ∈ Q, ¬ q * p ∣ x}
  have hdisj : Set.PairwiseDisjoint (S : Set ℕ) E := fun p₁ hp₁ p₂ hp₂ hne ↦
    Set.disjoint_left.mpr fun x ⟨_, hp1x, hq1⟩ ⟨_, hp2x, _⟩ ↦ by
      have hp1_pr : p₁.Prime := (mem_filter.mp hp₁).2
      have hp2_pr : p₂.Prime := (mem_filter.mp hp₂).2
      have hp2_Ioo := mem_Ioo.mp (mem_filter.mp hp₂).1
      have hp2_Q : p₂ ∈ Q := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp2_pr.one_le, by omega⟩, hp2_pr⟩
      exact hq1 p₂ hp2_Q (((Nat.coprime_primes hp2_pr hp1_pr).mpr hne.symm).mul_dvd_of_dvd_of_dvd
        hp2x hp1x)
  have hsub : (⋃ p ∈ S, E p) ⊆ divisorIooSet 1 n m := fun x hx ↦ by
    rcases Set.mem_iUnion₂.mp hx with ⟨p, hpS, hx0, hpx, hq⟩
    rcases mem_filter.mp hpS with ⟨hpIoo, hp_pr⟩; rcases mem_Ioo.mp hpIoo with ⟨hnp, hpm⟩
    refine mem_divisorIooSet_iff.mpr ⟨hx0, ?_⟩
    rw [divisorIooCount_def]
    have hfilt : (Ioo n m).filter (· ∣ x) = {p} := by
      ext d; simp only [mem_filter, mem_Ioo, mem_singleton]
      refine ⟨fun ⟨⟨hnd, hdm⟩, hdx⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨hnp, hpm⟩, hpx⟩⟩
      set r := d.minFac
      have hr_pr : r.Prime := Nat.minFac_prime (by omega)
      have hrd : r ∣ d := Nat.minFac_dvd d
      have hr_eq : r = p := by
        by_contra hrp
        have hr_Q : r ∈ Q := mem_filter.mpr ⟨mem_Icc.mpr
          ⟨hr_pr.one_le, (Nat.le_of_dvd (by omega) hrd).trans (by omega)⟩, hr_pr⟩
        exact hq r hr_Q (((Nat.coprime_primes hr_pr hp_pr).mpr hrp).mul_dvd_of_dvd_of_dvd
          (hrd.trans hdx) hpx)
      have hpd : p ∣ d := hr_eq ▸ hrd
      set k := d / p; have hpk : p * k = d := Nat.mul_div_cancel' hpd
      have hk_pos : 0 < k := Nat.pos_of_mul_pos_left (hpk.symm ▸ (by omega : 0 < d))
      have hk1 : k = 1 := by
        by_contra hk_ne
        set q := k.minFac
        have hq_pr : q.Prime := Nat.minFac_prime (by omega)
        have hqk : q ∣ k := Nat.minFac_dvd k
        have hkd : k ≤ d := by nlinarith [hp_pr.two_le]
        have hq_Q : q ∈ Q := mem_filter.mpr ⟨mem_Icc.mpr
          ⟨hq_pr.one_le, (Nat.le_of_dvd hk_pos hqk).trans (by omega)⟩, hq_pr⟩
        exact hq q hq_Q ((mul_comm k p ▸ mul_dvd_mul_right hqk p).trans (hpk.symm ▸ hdx))
      rw [← hpk, hk1, mul_one]
    rw [hfilt, card_singleton]
  have hU := hasAsymptoticDensity_biUnion_disjoint S hdisj fun p hp ↦
    hasAsymptoticDensity_dvd_and_not_mul_prime (mem_filter.mp hp).2.pos Q
      fun q hq ↦ (mem_filter.mp hq).2
  have hle := hU.le_of_subset hsub (hasAsymptoticDensity_divisorIooSet 1 n m)
  have heq : ∑ p ∈ S, (∏ q ∈ Q, (1 - 1 / (q : ℝ))) / (p : ℝ) =
      mertensEulerProd (m - 1) * ∑ p ∈ S, (1 / (p : ℝ)) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by rw [mertensEulerProd, mul_one_div]
  rwa [heq] at hle

private lemma divisorIooDensity_zero_le_prod_div {n m : ℕ} (hnm : n + 1 ≤ m) :
    divisorIooDensity 0 n m ≤ mertensEulerProd (m - 1) / mertensEulerProd n := by
  set Q : Finset ℕ := (Ioo n m).filter Nat.Prime
  have hsub : divisorIooSet 0 n m ⊆ {x : ℕ | 0 < x ∧ 1 ∣ x ∧ ∀ q ∈ Q, ¬ q * 1 ∣ x} := by
    intro x hx; rcases mem_divisorIooSet_iff.mp hx with ⟨hx0, hcnt⟩
    rw [divisorIooCount_def, card_eq_zero, filter_eq_empty_iff] at hcnt
    exact ⟨hx0, one_dvd x, fun q hq hqx ↦ hcnt (mem_filter.mp hq).1 (mul_one q ▸ hqx)⟩
  have hle := (hasAsymptoticDensity_divisorIooSet 0 n m).le_of_subset hsub
    (hasAsymptoticDensity_dvd_and_not_mul_prime one_pos Q fun q hq ↦ (mem_filter.mp hq).2)
  have hQ_eq : Q = (Ioc n (m - 1)).filter Nat.Prime := by
    ext q; simp only [Q, mem_filter, mem_Ioo, mem_Ioc]; exact and_congr_left fun _ ↦ by omega
  rwa [Nat.cast_one, div_one, hQ_eq, prod_Ioc_prime_eq_div (by omega)] at hle

private lemma exists_divisorIooDensity_zero_lt_one {n : ℕ} (hn : 1 ≤ n) :
    ∃ M₀ : ℕ, n ^ 2 + 1 ≤ M₀ ∧ ∀ m ≥ M₀, divisorIooDensity 0 n m < divisorIooDensity 1 n m := by
  set a : ℕ := max 2 n
  have ha2 : 2 ≤ a := le_max_left 2 n; have han : n ≤ a := le_max_right 2 n
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  set T : ℝ := (mertensEulerProd n)⁻¹ + 30 / Real.log (a : ℝ) + 1
  refine ⟨max (max (n ^ 2 + 1) (a + 2)) (⌈Real.exp (Real.log (a : ℝ) * Real.exp T)⌉₊ + 2),
    (le_max_left _ _).trans (le_max_left _ _), fun m hm ↦ ?_⟩
  have ha_le : a ≤ m - 1 := by
    have := ((le_max_right (n ^ 2 + 1) _).trans (le_max_left _ _)).trans hm; omega
  have hsub_pr : (Ioc a (m - 1)).filter Nat.Prime ⊆ (Ioo n m).filter Nat.Prime := fun p hp ↦ by
    rcases mem_filter.mp hp with ⟨hIoc, hpr⟩; rcases mem_Ioc.mp hIoc with ⟨hap, hpm⟩
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, hpr⟩
  have hsum_ge : ∑ p ∈ (Ioc a (m - 1)).filter Nat.Prime, (1 / (p : ℝ)) ≤
      ∑ p ∈ (Ioo n m).filter Nat.Prime, (1 / (p : ℝ)) :=
    sum_le_sum_of_subset_of_nonneg hsub_pr fun _ _ _ ↦ by positivity
  have hmert := EulerProduct.abs_sum_sdiff_prime_one_div_sub_log_div_le
    (by exact_mod_cast ha2 : (2 : ℝ) ≤ a) (by exact_mod_cast ha_le : (a : ℝ) ≤ ((m - 1 : ℕ) : ℝ))
  rw [Nat.floor_natCast, Nat.floor_natCast, ← filter_Ioc_prime_eq_sdiff] at hmert
  have hm1_ge : Real.exp (Real.log (a : ℝ) * Real.exp T) ≤ ((m - 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by
      have := (le_max_right (max (n ^ 2 + 1) (a + 2)) _).trans hm; omega :
      ⌈Real.exp (Real.log (a : ℝ) * Real.exp T)⌉₊ ≤ m - 1))
  have hlog_m1 : Real.log (a : ℝ) * Real.exp T ≤ Real.log ((m - 1 : ℕ) : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hm1_ge
  have hlog_div : T ≤ Real.log (Real.log ((m - 1 : ℕ) : ℝ) / Real.log (a : ℝ)) := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos T) ((le_div_iff₀ hloga_pos).mpr (by linarith))
  have hgt : (mertensEulerProd n)⁻¹ < ∑ p ∈ (Ioo n m).filter Nat.Prime, (1 / (p : ℝ)) := by
    linarith [(abs_le.mp hmert).1]
  exact ((divisorIooDensity_zero_le_prod_div (by omega : n + 1 ≤ m)).trans_eq
    (div_eq_mul_inv _ _)).trans_lt
    ((mul_lt_mul_of_pos_left hgt (mertensEulerProd_pos (m - 1))).trans_le
      (divisorIooDensity_one_ge_prod_mul_sum hn))

/-- For every composite $m > n^2$ ($n \ge 1$), $\delta_1(n, m + 1) \le \delta_1(n, m)$: any
multiple of $m$ already has a proper divisor $m / \mathrm{minFac}(m) \in (n, m)$. -/
theorem divisorIooDensity_one_succ_le_of_composite_gt_sq {n m : ℕ} (hn : 1 ≤ n)
    (hsq : n ^ 2 < m) (hnp : ¬ m.Prime) :
    divisorIooDensity 1 n (m + 1) ≤ divisorIooDensity 1 n m := by
  have hm2 : 2 ≤ m := by nlinarith
  have hnm : n < m := by nlinarith
  have hsub : divisorIooSet 1 n (m + 1) ⊆ divisorIooSet 1 n m := fun x hx ↦ by
    rcases mem_divisorIooSet_iff.mp hx with ⟨hx0, hcnt⟩
    have hndvd : ¬ m ∣ x := fun hmx ↦ by
      set a := m.minFac; set b := m / a
      have ha_pr : a.Prime := Nat.minFac_prime (by omega)
      have hab : a * b = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
      have ha_sq : a ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
      have ha_le_b : a ≤ b := by nlinarith
      have hnb : n < b := by nlinarith
      have hbm : b < m := by nlinarith [ha_pr.two_le]
      have hpair : ({b, m} : Finset ℕ) ⊆ (Ioo n (m + 1)).filter (· ∣ x) := fun d hd ↦ by
        rcases mem_insert.mp hd with rfl | hdm
        · exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hnb, by omega⟩, (hab ▸ dvd_mul_left b a).trans hmx⟩
        · rw [mem_singleton.mp hdm]
          exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hnm, Nat.lt_succ_self m⟩, hmx⟩
      have hcard2 : 2 ≤ ((Ioo n (m + 1)).filter (· ∣ x)).card := by
        simpa [card_pair hbm.ne] using card_le_card hpair
      rw [divisorIooCount_def] at hcnt; omega
    refine mem_divisorIooSet_iff.mpr ⟨hx0, ?_⟩
    rwa [divisorIooCount_succ_right hnm x, ite_eq_right hndvd, add_zero] at hcnt
  exact (hasAsymptoticDensity_divisorIooSet 1 n (m + 1)).le_of_subset hsub
    (hasAsymptoticDensity_divisorIooSet 1 n m)

/-- For every fixed $n \ge 1$, the sequence $(\delta_1(n, m))_{m \ge n + 2}$ is eventually
antitone and therefore has only finitely many plateau local maxima. -/
theorem finite_peaks_divisorIooDensity_one {n : ℕ} (hn : 1 ≤ n) :
    {k : ℕ | IsSeqPlateauPeak (fun m ↦ divisorIooDensity 1 n (m + (n + 2))) k}.Finite := by
  obtain ⟨M₀, hM₀_sq, hM₀⟩ := exists_divisorIooDensity_zero_lt_one hn
  refine finite_peaks_of_antitoneOn_Ici (M := M₀) ?_
  have hstep : ∀ k : ℕ, M₀ ≤ k →
      divisorIooDensity 1 n ((k + 1) + (n + 2)) ≤ divisorIooDensity 1 n (k + (n + 2)) := by
    intro k hk; set m : ℕ := k + (n + 2)
    rw [show (k + 1) + (n + 2) = m + 1 by omega]
    by_cases hpr : m.Prime
    · rw [divisorIooDensity_succ_prime_succ 0 hpr (by omega)]
      have h1 := mul_le_mul_of_nonneg_left (hM₀ m (by omega)).le
        (by positivity : 0 ≤ 1 / (m : ℝ))
      have hcomb : ((m - 1 : ℝ) / (m : ℝ)) * divisorIooDensity 1 n m +
          (1 / (m : ℝ)) * divisorIooDensity 1 n m = divisorIooDensity 1 n m := by
        field_simp [(Nat.cast_pos.mpr hpr.pos : (0 : ℝ) < m).ne']; ring
      linarith
    · exact divisorIooDensity_one_succ_le_of_composite_gt_sq hn (by omega) hpr
  intro i hi j hj hij
  rw [Set.mem_Ici] at hi; clear hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (hstep k (hi.trans hik)).trans ih

end EventualAntitonicity

end Papers.arxiv_2501_10333

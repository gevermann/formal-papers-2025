module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Funani Sinethemba, Ndiweni Odilo, Nkonkobe
   Sithembele, "Higher Order r-Dowling polynomials", arXiv:2510.20684,
   https://arxiv.org/abs/2510.20684. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2510_20684.AsymptoticsWeights
public import Papers.arxiv_2510_20684.HigherDowlingDeg

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Asymptotic Expansions for Higher-Order Degenerate $r$-Dowling Polynomials

Formalization of Section 5 (Asymptotics) of *Higher Order $r$-Dowling polynomials*
(`arXiv:2510.20684`), proving the Hsu--Chu asymptotic formula, the corrected
power law and asymptotic expansions for $D^{\lambda, x}_{m, r\lambda}(n; \alpha)$ (`\label{result3}`
and `Dowling.tex:673`) in both the non-degenerate ($\alpha = 0$) and degenerate combinatorial
($\alpha \mid m$, $\alpha \mid r$) regimes, exponential coefficient bounds for arbitrary real
$\alpha$, and formal counterexamples documenting all printed Section 5 source discrepancies.

## Main declarations

- `Papers.arxiv_2510_20684.hsuChu_asymptotic`,
  `hsuChu_asymptotic_const`: Hsu--Chu asymptotic expansion as `Asymptotics.IsLittleO` along
  `Filter.atTop`, together with
  `Papers.arxiv_2510_20684.hsuChu_vanishing_weight_counterexample`.
- `Papers.arxiv_2510_20684.higherDowlingEGF_one_pow`,
  `Papers.arxiv_2510_20684.higherDowling_eq_sum_hsuChuWeight`,
  `Papers.arxiv_2510_20684.higherDowling_div_descFactorial_eq_sum`: corrected power law
  $(\Theta(X))^\lambda = \sum_{n=0}^\infty D^{\lambda, x}_{m, r\lambda}(n; \alpha) X^n / n!$ and
  exact falling-factorial expansions.
- `Papers.arxiv_2510_20684.abs_higherDowling_div_factorial_le`: exponential upper bound on
  $|D^{1, x}_{m, r}(k; \alpha)| / k!$ for general real parameters.
- `Papers.arxiv_2510_20684.higherDowling_asymptotic_zero`,
  `Papers.arxiv_2510_20684.higherDowling_five_term_asymptotic`: non-degenerate ($\alpha = 0$)
  asymptotic expansions (`\label{result3}`, `Dowling.tex:673`).
- `Papers.arxiv_2510_20684.dowlingWeight_nonneg_of_dvd`,
  `Papers.arxiv_2510_20684.higherDowling_asymptotic_of_dvd`,
  `Papers.arxiv_2510_20684.higherDowling_five_term_asymptotic_of_dvd`: degenerate combinatorial
  ($1 \le x, m, r$, $\alpha \mid m$, $\alpha \mid r$) asymptotic expansions (`\label{result3}`,
  `Dowling.tex:673`).

## Formalization Notes

- `Dowling.tex:599` prints $(\lambda(z))^\lambda$ instead of $(\Theta(z))^\lambda$ and implicitly
  requires $W(n, K) \ne 0$ (`hsuChu_vanishing_weight_counterexample`).
- `Dowling.tex:609-617` equates $(\Theta(z))^\lambda = e_\alpha^{r\lambda}(z)
  \exp(x\lambda \frac{e_\alpha^m(z)-1}{m})$ with the EGF of $D^{\lambda, x}_{m, r}(n; \alpha)$,
  omitting the shift $r \mapsto r\lambda$ (`higherDowling_shift_erratum_counterexample`).
- `Dowling.tex:623-670` substitutes $D^{\lambda, x}_{m, r}$ in place of $D^{1, x}_{m, r}$ inside
  $W(n, e)$ (`hsuChuWeight_wrong_lambda_counterexample`) and prints $D(5; \alpha)/2!$ for
  $D(2; \alpha)/2!$ at `Dowling.tex:639` (`hsuChuWeight_three_erratum_counterexample`).
-/

public section

namespace Papers.arxiv_2510_20684

open Finset PowerSeries Filter
open scoped Topology

/-! ### Hsu--Chu asymptotic formula (`\label{result2}`, `Dowling.tex:596-601`) -/

private lemma prod_Icc_one_eq_mul_prod_Icc_two {M : Type*} [CommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (f : ℕ → M) :
    ∏ i ∈ Finset.Icc 1 n, f i = f 1 * ∏ i ∈ Finset.Icc 2 n, f i := by
  have h1 : (Finset.Icc 1 n) = insert 1 (Finset.Icc 2 n) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.prod_insert (by simp)]

private lemma sum_Icc_mul_count_eq_sum {n : ℕ} (s : Multiset ℕ)
    (hs : ∀ i ∈ s, 1 ≤ i ∧ i ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, i * s.count i = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    simp_rw [Multiset.count_cons, mul_add, Finset.sum_add_distrib,
      ih (fun i hi ↦ hs i (Multiset.mem_cons_of_mem hi)), Multiset.sum_cons]
    have hsingle : ∑ i ∈ Finset.Icc 1 n, i * (if i = a then 1 else 0) = a := by
      rw [Finset.sum_eq_single a (fun i _ hia ↦ by simp [hia])
        (fun ha' ↦ absurd (Finset.mem_Icc.mpr ha) ha')]; simp
    rw [hsingle, add_comm]

private lemma sum_Icc_count_eq_card {n : ℕ} (s : Multiset ℕ) (hs : ∀ i ∈ s, 1 ≤ i ∧ i ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, s.count i = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    simp_rw [Multiset.count_cons, Finset.sum_add_distrib,
      ih (fun i hi ↦ hs i (Multiset.mem_cons_of_mem hi)), Multiset.card_cons]
    have hsingle : ∑ i ∈ Finset.Icc 1 n, (if i = a then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single a (fun i _ hia ↦ by simp [hia])
        (fun ha' ↦ absurd (Finset.mem_Icc.mpr ha) ha')]; simp
    rw [hsingle, add_comm]

private lemma card_partition_le_two_pow (e : ℕ) : Fintype.card (Nat.Partition e) ≤ 2 ^ e := by
  have h1 := Fintype.card_le_of_surjective _ (Nat.Partition.ofComposition_surj (n := e))
  rw [composition_card e] at h1
  exact le_trans h1 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.sub_le e 1))

private lemma card_le_sum_of_pos (s : Multiset ℕ) (hs : ∀ j ∈ s, 1 ≤ j) : s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have := hs a (Multiset.mem_cons_self a s)
    have := ih fun j hj ↦ hs j (Multiset.mem_cons_of_mem hj)
    rw [Multiset.card_cons, Multiset.sum_cons]; omega

private lemma factorial_div_factorial_le_pow {a b N : ℕ} (hba : b ≤ a) (haN : a ≤ N) :
    (a.factorial : ℝ) / (b.factorial : ℝ) ≤ (N : ℝ) ^ (a - b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
  rw [add_tsub_cancel_left]
  induction d with
  | zero => simp [(div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos b))).mpr le_rfl]
  | succ d ih =>
    have ih' := ih (by omega) (by omega)
    rw [show b + (d + 1) = (b + d) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
      mul_div_assoc, pow_succ']
    calc (((b + d + 1 : ℕ) : ℝ)) * (((b + d).factorial : ℝ) / (b.factorial : ℝ))
        ≤ (N : ℝ) * (((b + d).factorial : ℝ) / (b.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast haN) (by positivity)
      _ ≤ (N : ℝ) * (N : ℝ) ^ d := mul_le_mul_of_nonneg_left ih' (Nat.cast_nonneg N)

private lemma hsuChuWeight_lower_bound {K n : ℕ} (hKn : 2 * K ≤ n) {m : ℕ → ℝ}
    (hm_nonneg : ∀ i, 1 ≤ i → 0 ≤ m i) :
    ((m 1) ^ (n - 2 * K) / ((n - 2 * K).factorial : ℝ)) * ((m 2) ^ K / (K.factorial : ℝ)) ≤
      hsuChuWeight m n K := by
  rw [hsuChuWeight_eq_sum_excess m (by omega)]
  let q₀ : Nat.Partition K :=
    ⟨Multiset.replicate K 1, fun {j} hj ↦ by rw [Multiset.eq_of_mem_replicate hj]; decide, by simp⟩
  have hq₀_mem : q₀ ∈ Finset.univ.filter (fun q : Nat.Partition K ↦ q.parts.card + K ≤ n) := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [q₀]; rw [Multiset.card_replicate]; omega
  have hinv0 : ∀ a : ℕ, 0 ≤ algebraMap ℚ ℝ (a.factorial : ℚ)⁻¹ := fun a ↦ by simp
  have hle := Finset.single_le_sum
    (f := fun q : Nat.Partition K ↦
      (algebraMap ℚ ℝ ((n - K - q.parts.card).factorial : ℚ)⁻¹ * m 1 ^ (n - K - q.parts.card)) *
        ∏ j ∈ Finset.Icc 1 K,
          algebraMap ℚ ℝ ((q.parts.count j).factorial : ℚ)⁻¹ * m (j + 1) ^ (q.parts.count j))
    (fun q _ ↦ mul_nonneg (mul_nonneg (hinv0 _) (pow_nonneg (hm_nonneg 1 (by decide)) _))
      (Finset.prod_nonneg fun j _ ↦ mul_nonneg (hinv0 _)
        (pow_nonneg (hm_nonneg (j + 1) (by omega)) _))) hq₀_mem
  refine le_trans ?_ hle; dsimp [q₀]
  rw [Multiset.card_replicate, show n - K - K = n - 2 * K by omega]
  have hq₀_prod :
      (∏ j ∈ Finset.Icc 1 K,
        algebraMap ℚ ℝ (((Multiset.replicate K 1).count j).factorial : ℚ)⁻¹ *
          m (j + 1) ^ ((Multiset.replicate K 1).count j)) =
      (m 2) ^ K / (K.factorial : ℝ) := by
    rcases Nat.eq_zero_or_pos K with rfl | hKpos
    · simp
    · rw [prod_Icc_one_eq_mul_prod_Icc_two hKpos, Multiset.count_replicate,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hrest : ∏ j ∈ Finset.Icc 2 K,
          algebraMap ℚ ℝ (((Multiset.replicate K 1).count j).factorial : ℚ)⁻¹ *
            m (j + 1) ^ ((Multiset.replicate K 1).count j) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          rw [Multiset.count_replicate, ite_eq_right_iff.mpr (fun h ↦ by omega)]; simp
      rw [hrest, mul_one]; simp [div_eq_inv_mul]
  rw [hq₀_prod]; simp [div_eq_inv_mul]

private lemma hsuChuWeight_upper_bound {K e n : ℕ} (hKe : K < e) (hen : e ≤ n) (hKn : 2 * K ≤ n)
    {m : ℕ → ℝ} (hm1 : 0 < m 1) {M : ℝ} (hm_bound : ∀ i, 1 ≤ i → 0 ≤ m i ∧ m i ≤ M ^ i) :
    let M' := max (max |M| 1) (m 1)⁻¹
    hsuChuWeight m n e ≤
      (2 : ℝ) ^ K * M' ^ (4 * K) * ((2 : ℝ) * M' ^ 4 * (n : ℝ) ^ 2) ^ (e - K) *
        ((m 1) ^ (n - 2 * K) / ((n - 2 * K).factorial : ℝ)) := by
  intro M'
  have hM'1 : 1 ≤ M' := le_trans (le_max_right |M| 1) (le_max_left _ _)
  have hM'0 : 0 < M' := lt_of_lt_of_le zero_lt_one hM'1
  have habsM' : |M| ≤ M' := le_trans (le_max_left |M| 1) (le_max_left _ _)
  have hm1inv : (m 1)⁻¹ ≤ M' := le_max_right _ _
  have hm1_le : m 1 ≤ M' := by
    have h := (hm_bound 1 (by decide)).2; rw [pow_one] at h
    exact le_trans h (le_trans (le_abs_self M) habsM')
  have hn1 : 1 ≤ n := by omega
  rw [hsuChuWeight_eq_sum_excess m hen]
  let F := Finset.univ.filter (fun q : Nat.Partition e ↦ q.parts.card + e ≤ n)
  let B : ℝ := M' ^ (4 * K) * (M' ^ 4 * (n : ℝ) ^ 2) ^ (e - K) *
      ((m 1) ^ (n - 2 * K) / ((n - 2 * K).factorial : ℝ))
  have hterm_le : ∀ q ∈ F,
      (algebraMap ℚ ℝ ((n - e - q.parts.card).factorial : ℚ)⁻¹ * m 1 ^ (n - e - q.parts.card)) *
        ∏ j ∈ Finset.Icc 1 e,
          algebraMap ℚ ℝ ((q.parts.count j).factorial : ℚ)⁻¹ * m (j + 1) ^ (q.parts.count j) ≤
        B := fun q hq ↦ by
    have hq_le : q.parts.card + e ≤ n := (Finset.mem_filter.mp hq).2
    have hq_card_le : q.parts.card ≤ e := by
      have := card_le_sum_of_pos q.parts fun j hj ↦ q.parts_pos hj; rwa [q.parts_sum] at this
    let k₁ := n - e - q.parts.card
    have hfac_ratio : ((n - 2 * K).factorial : ℝ) / (k₁.factorial : ℝ) ≤
        (n : ℝ) ^ (2 * (e - K)) := by
      by_cases hle : n - 2 * K ≤ k₁
      · exact le_trans ((div_le_one (by positivity)).mpr
          (by exact_mod_cast Nat.factorial_le hle)) (one_le_pow₀ (by exact_mod_cast hn1))
      · exact le_trans (factorial_div_factorial_le_pow (by omega) (by omega))
          (pow_le_pow_right₀ (by exact_mod_cast hn1) (by omega : n - 2 * K - k₁ ≤ 2 * (e - K)))
    have hm1_ratio : (m 1) ^ k₁ / (m 1) ^ (n - 2 * K) ≤
        M' ^ (2 * K) * M' ^ (2 * (e - K)) := by
      by_cases hle : n - 2 * K ≤ k₁
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        rw [hd, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ hm1.ne')]
        exact le_trans (pow_le_pow_left₀ hm1.le hm1_le d)
          (le_trans (pow_le_pow_right₀ hM'1 (by omega : d ≤ 2 * K))
            (le_mul_of_one_le_right (pow_nonneg hM'0.le _) (one_le_pow₀ hM'1)))
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k₁ ≤ n - 2 * K by omega)
        rw [hd, pow_add, div_mul_eq_div_div, div_self (pow_ne_zero _ hm1.ne'), one_div, ← inv_pow]
        exact le_trans (pow_le_pow_left₀ (by positivity) hm1inv d)
          (le_trans (pow_le_pow_right₀ hM'1 (by omega : d ≤ 2 * (e - K)))
            (le_mul_of_one_le_left (pow_nonneg hM'0.le _) (one_le_pow₀ hM'1)))
    have hprod_le :
        (∏ j ∈ Finset.Icc 1 e,
          algebraMap ℚ ℝ ((q.parts.count j).factorial : ℚ)⁻¹ * m (j + 1) ^ (q.parts.count j)) ≤
        M' ^ (2 * K) * M' ^ (2 * (e - K)) := by
      have hfactor : ∀ j ∈ Finset.Icc 1 e,
          algebraMap ℚ ℝ ((q.parts.count j).factorial : ℚ)⁻¹ * m (j + 1) ^ (q.parts.count j) ≤
          M' ^ ((j + 1) * q.parts.count j) := fun j _ ↦ by
        have hm_j := hm_bound (j + 1) (by omega)
        have hinv_le : algebraMap ℚ ℝ ((q.parts.count j).factorial : ℚ)⁻¹ ≤ 1 := by
          simpa using inv_le_one_of_one_le₀
            (by exact_mod_cast Nat.factorial_pos _ : (1 : ℝ) ≤ ((q.parts.count j).factorial : ℝ))
        have hm_le' : m (j + 1) ≤ M' ^ (j + 1) := le_trans hm_j.2
          (le_trans (by rw [← abs_pow]; exact le_abs_self _)
            (pow_le_pow_left₀ (abs_nonneg M) habsM' (j + 1)))
        exact le_trans (by simpa using mul_le_mul_of_nonneg_right hinv_le (pow_nonneg hm_j.1 _))
          (by rw [pow_mul]; exact pow_le_pow_left₀ hm_j.1 hm_le' _)
      have hprod1 := Finset.prod_le_prod₀
        (fun j _ ↦ mul_nonneg (by positivity) (pow_nonneg (hm_bound (j + 1) (by omega)).1 _))
        hfactor
      rw [Finset.prod_pow_eq_pow_sum] at hprod1
      have hqmem : ∀ j ∈ q.parts, 1 ≤ j ∧ j ≤ e := fun j hj ↦
        ⟨q.parts_pos hj, Nat.Partition.le_of_mem_parts hj⟩
      have hexp_eq : ∑ j ∈ Finset.Icc 1 e, (j + 1) * q.parts.count j = e + q.parts.card := by
        simp_rw [add_mul, one_mul, Finset.sum_add_distrib, sum_Icc_mul_count_eq_sum q.parts hqmem,
          sum_Icc_count_eq_card q.parts hqmem, q.parts_sum]
      calc _ ≤ M' ^ (∑ j ∈ Finset.Icc 1 e, (j + 1) * q.parts.count j) := hprod1
        _ = M' ^ (e + q.parts.card) := by rw [hexp_eq]
        _ ≤ M' ^ (2 * K + 2 * (e - K)) := pow_le_pow_right₀ hM'1 (by omega)
        _ = M' ^ (2 * K) * M' ^ (2 * (e - K)) := pow_add _ _ _
    have hfront :
        algebraMap ℚ ℝ ((k₁.factorial : ℚ)⁻¹) * m 1 ^ k₁ =
          ((m 1) ^ k₁ / (m 1) ^ (n - 2 * K)) *
            (((n - 2 * K).factorial : ℝ) / (k₁.factorial : ℝ)) *
            ((m 1) ^ (n - 2 * K) / ((n - 2 * K).factorial : ℝ)) := by
      have hm1pow : (m 1) ^ (n - 2 * K) ≠ 0 := pow_ne_zero _ hm1.ne'
      have hfac0 : ((n - 2 * K).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp only [RingHom.algebraMap_toAlgebra, eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
      field_simp [hm1pow, hfac0]
    have hfront_le : algebraMap ℚ ℝ ((k₁.factorial : ℚ)⁻¹) * m 1 ^ k₁ ≤
        (M' ^ (2 * K) * M' ^ (2 * (e - K))) * (n : ℝ) ^ (2 * (e - K)) *
          ((m 1) ^ (n - 2 * K) / ((n - 2 * K).factorial : ℝ)) := by
      rw [hfront]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul hm1_ratio hfac_ratio (by positivity) (by positivity)) (by positivity)
    have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.Icc 1 e,
        algebraMap ℚ ℝ ((q.parts.count j).factorial : ℚ)⁻¹ * m (j + 1) ^ (q.parts.count j) :=
      Finset.prod_nonneg fun j _ ↦ mul_nonneg (by positivity)
        (pow_nonneg (hm_bound (j + 1) (by omega)).1 _)
    have hmul_le := mul_le_mul hfront_le hprod_le hprod_nonneg (by positivity)
    have hBeq : ((M' ^ (2 * K) * M' ^ (2 * (e - K))) * (n : ℝ) ^ (2 * (e - K)) *
        ((m 1) ^ (n - 2 * K) / ((n - 2 * K).factorial : ℝ))) *
        (M' ^ (2 * K) * M' ^ (2 * (e - K))) = B := by
      dsimp [B]; rw [show 4 * K = 2 * K + 2 * K by omega, pow_add,
        show M' ^ 4 * (n : ℝ) ^ 2 = (M' ^ 2 * M' ^ 2) * (n : ℝ) ^ 2 by ring, mul_pow,
        mul_pow, ← pow_mul M' 2 (e - K), ← pow_mul (n : ℝ) 2 (e - K)]; ring
    exact hmul_le.trans_eq hBeq
  have hsum_le := Finset.sum_le_card_nsmul F _ B hterm_le
  have hcard_le : (F.card : ℝ) ≤ (2 : ℝ) ^ e := by
    have h1 : F.card ≤ Fintype.card (Nat.Partition e) := by
      simpa [F] using Finset.card_filter_le (Finset.univ : Finset (Nat.Partition e)) _
    exact_mod_cast le_trans h1 (card_partition_le_two_pow e)
  calc ∑ q ∈ F,
        (algebraMap ℚ ℝ ((n - e - q.parts.card).factorial : ℚ)⁻¹ * m 1 ^ (n - e - q.parts.card)) *
          ∏ j ∈ Finset.Icc 1 e,
            algebraMap ℚ ℝ ((q.parts.count j).factorial : ℚ)⁻¹ * m (j + 1) ^ (q.parts.count j)
      ≤ (F.card : ℝ) * B := by simpa [nsmul_eq_mul] using hsum_le
    _ ≤ (2 : ℝ) ^ e * B := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (2 : ℝ) ^ K * M' ^ (4 * K) * ((2 : ℝ) * M' ^ 4 * (n : ℝ) ^ 2) ^ (e - K) *
          ((m 1) ^ (n - 2 * K) / ((n - 2 * K).factorial : ℝ)) := by
        have h2 : (2 : ℝ) ^ K * (2 : ℝ) ^ (e - K) = (2 : ℝ) ^ e := by
          rw [← pow_add, Nat.add_sub_of_le hKe.le]
        rw [← h2]; dsimp [B]
        rw [show (2 : ℝ) * M' ^ 4 * (n : ℝ) ^ 2 = 2 * (M' ^ 4 * (n : ℝ) ^ 2) by ring, mul_pow]; ring

private lemma descFactorial_tail_ge_pow {lam n K e : ℕ} (hKe : K ≤ e) (h2n : 2 * n ≤ lam) :
    ((lam : ℝ) / 2) ^ (e - K) ≤ ((lam - n + e).descFactorial (e - K) : ℝ) := by
  have hsub : ((lam - n : ℕ) : ℝ) ≥ (lam : ℝ) / 2 := by
    have hr : (lam : ℝ) ≤ 2 * ((lam - n : ℕ) : ℝ) := by
      exact_mod_cast (by omega : lam ≤ 2 * (lam - n))
    linarith
  have hprod : ((lam - n + e).descFactorial (e - K) : ℝ) ≥ ((lam - n : ℕ) : ℝ) ^ (e - K) := by
    have hnat : (lam - n) ^ (e - K) ≤ (lam - n + e).descFactorial (e - K) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKe
      rw [add_tsub_cancel_left]
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 := Nat.descFactorial_le d (k := lam - n + (K + d)) (m := lam - n + (K + (d + 1)))
          (by omega)
        rw [pow_succ', Nat.descFactorial_succ]
        exact Nat.mul_le_mul (by omega) (le_trans (ih (by omega)) h1)
    exact_mod_cast hnat
  exact le_trans (pow_le_pow_left₀ (by positivity) hsub _) hprod

/-- Hsu--Chu asymptotic expansion (`\label{result2}`, `Dowling.tex:596-601`):
for fixed $K \in \mathbb{N}$, $f \in \mathbb{R}\llbracket X \rrbracket$ with $f(0) = 1$,
nonnegative coefficients $m_j = [X^j] f$ with $m_1, m_2 > 0$ and $m_j \le M^j$, and any
$n(\lambda)$ satisfying $n(\lambda)^2 / \lambda \to 0$ and eventually $2 K \le n(\lambda)$,
$$\frac{[X^n] f(X)^\lambda}{(\lambda)_n} - \sum_{e=0}^K \frac{W(n, e)}{(\lambda - n + e)_e}
= o\!\left(\frac{W(n, K)}{(\lambda - n + K)_K}\right) \qquad (\lambda \to \infty).$$ -/
theorem hsuChu_asymptotic (K : ℕ) {f : ℝ⟦X⟧} (hf0 : constantCoeff f = 1) (m : ℕ → ℝ)
    (hm_eq : ∀ j, 1 ≤ j → coeff j f = m j) (hm1 : 0 < m 1) (hm2 : 0 < m 2)
    (hm_nonneg : ∀ j, 1 ≤ j → 0 ≤ m j) (hm_bound : ∃ M : ℝ, ∀ j, 1 ≤ j → m j ≤ M ^ j)
    {n : ℕ → ℕ}
    (hn_lim : Tendsto (fun lam : ℕ ↦ (n lam : ℝ) ^ 2 / (lam : ℝ)) atTop (𝓝 0))
    (hn_large : ∀ᶠ lam in atTop, 2 * K ≤ n lam) :
    (fun lam : ℕ ↦
      coeff (n lam) (f ^ lam) / (lam.descFactorial (n lam) : ℝ) -
        ∑ e ∈ Finset.range (K + 1),
          hsuChuWeight m (n lam) e / ((lam - n lam + e).descFactorial e : ℝ))
      =o[atTop]
    (fun lam : ℕ ↦
      hsuChuWeight m (n lam) K / ((lam - n lam + K).descFactorial K : ℝ)) := by
  rcases hm_bound with ⟨M, hM⟩
  let M' : ℝ := max (max |M| 1) (m 1)⁻¹
  have hM'1 : 1 ≤ M' := le_trans (le_max_right |M| 1) (le_max_left _ _)
  have hM'0 : 0 < M' := lt_of_lt_of_le zero_lt_one hM'1
  let C₀ : ℝ := (2 : ℝ) ^ K * M' ^ (4 * K) * (K.factorial : ℝ) / (m 2) ^ K
  have hC₀_pos : 0 < C₀ := by positivity
  let A : ℝ := 4 * M' ^ 4
  have hA_pos : 0 < A := by positivity
  rw [Asymptotics.isLittleO_iff]; intro c hc
  have hlimA : Tendsto (fun lam : ℕ ↦ A * ((n lam : ℝ) ^ 2 / (lam : ℝ))) atTop (𝓝 0) := by
    simpa using hn_lim.const_mul A
  have hlimc :
      Tendsto (fun lam : ℕ ↦ 2 * C₀ * A * ((n lam : ℝ) ^ 2 / (lam : ℝ))) atTop (𝓝 0) := by
    simpa using hn_lim.const_mul (2 * C₀ * A)
  have h_small1 := hn_lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have h_small2 := hlimA.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have h_small3 := hlimc.eventually (ge_mem_nhds hc)
  filter_upwards [hn_large, h_small1, h_small2, h_small3, eventually_ge_atTop 2] with
    lam hKn hq14 hAr hcr hlam2
  have h2n_lam : 2 * n lam ≤ lam := by
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 0 < lam)
    rcases Nat.eq_zero_or_pos (n lam) with h0 | hn0
    · omega
    · have h1 : (1 : ℝ) ≤ (n lam : ℝ) := by exact_mod_cast hn0
      have hle_sq : (n lam : ℝ) ≤ (n lam : ℝ) ^ 2 := by nlinarith
      have hdiv := le_trans (div_le_div_of_nonneg_right hle_sq hlam_pos.le) hq14
      have hr : 2 * (n lam : ℝ) ≤ (lam : ℝ) := by linarith [(div_le_iff₀ hlam_pos).mp hdiv]
      exact_mod_cast hr
  have hnl : n lam ≤ lam := by omega
  have hsplit :
      coeff (n lam) (f ^ lam) / (lam.descFactorial (n lam) : ℝ) -
        ∑ e ∈ Finset.range (K + 1),
          hsuChuWeight m (n lam) e / ((lam - n lam + e).descFactorial e : ℝ) =
      ∑ e ∈ Finset.Ico (K + 1) (n lam + 1),
        hsuChuWeight m (n lam) e / ((lam - n lam + e).descFactorial e : ℝ) := by
    rw [coeff_pow_div_descFactorial_eq_sum hf0 m (fun i hi1 _ ↦ hm_eq i hi1) hnl,
      Finset.range_eq_Ico (n lam + 1),
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le (K + 1)) (by omega : K + 1 ≤ n lam + 1),
      ← Finset.range_eq_Ico (K + 1)]; ring
  rw [hsplit]
  let g : ℝ := hsuChuWeight m (n lam) K / ((lam - n lam + K).descFactorial K : ℝ)
  have hW_lower := hsuChuWeight_lower_bound hKn hm_nonneg
  have hW_pos : 0 < hsuChuWeight m (n lam) K := lt_of_lt_of_le (by positivity) hW_lower
  have hdescK_pos : (0 : ℝ) < ((lam - n lam + K).descFactorial K : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : K ≤ lam - n lam + K)
  have hg_pos : 0 < g := div_pos hW_pos hdescK_pos
  have hrem_nonneg : 0 ≤ ∑ e ∈ Finset.Ico (K + 1) (n lam + 1),
      hsuChuWeight m (n lam) e / ((lam - n lam + e).descFactorial e : ℝ) :=
    Finset.sum_nonneg fun e _ ↦ div_nonneg
      (hsuChuWeight_nonneg fun i hi1 _ ↦ hm_nonneg i hi1) (Nat.cast_nonneg _)
  rw [Real.norm_of_nonneg hrem_nonneg, Real.norm_of_nonneg hg_pos.le]
  let r : ℝ := A * ((n lam : ℝ) ^ 2 / (lam : ℝ))
  have hr0 : 0 ≤ r := by positivity
  have hterm_bound : ∀ e ∈ Finset.Ico (K + 1) (n lam + 1),
      hsuChuWeight m (n lam) e / ((lam - n lam + e).descFactorial e : ℝ) ≤
        C₀ * g * r ^ (e - K) := fun e he ↦ by
    rw [Finset.mem_Ico] at he
    have hKe : K < e := he.1; have hen : e ≤ n lam := Nat.lt_succ_iff.mp he.2
    have hdesc_split : ((lam - n lam + e).descFactorial e : ℝ) =
        ((lam - n lam + K).descFactorial K : ℝ) *
          ((lam - n lam + e).descFactorial (e - K) : ℝ) := by
      have hnat := Nat.descFactorial_mul_descFactorial
        (k := e - K) (m := e) (n := lam - n lam + e) (Nat.sub_le e K)
      rw [show lam - n lam + e - (e - K) = lam - n lam + K by omega,
        Nat.sub_sub_self hKe.le] at hnat; exact_mod_cast hnat.symm
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 0 < lam)
    have htail_inv : (((lam - n lam + e).descFactorial (e - K) : ℝ))⁻¹ ≤
        (2 / (lam : ℝ)) ^ (e - K) := by
      have h1 := inv_anti₀ (by positivity : (0 : ℝ) < ((lam : ℝ) / 2) ^ (e - K))
        (descFactorial_tail_ge_pow hKe.le h2n_lam)
      rwa [← inv_pow, inv_div] at h1
    have hbase_le : (m 1) ^ (n lam - 2 * K) / ((n lam - 2 * K).factorial : ℝ) ≤
        ((K.factorial : ℝ) / (m 2) ^ K) * hsuChuWeight m (n lam) K := by
      rw [← le_div_iff₀ (by positivity : (0 : ℝ) < (m 2) ^ K / (K.factorial : ℝ))] at hW_lower
      simpa [div_eq_mul_inv, mul_comm, mul_assoc] using hW_lower
    have hW_le : hsuChuWeight m (n lam) e ≤
        C₀ * ((2 : ℝ) * M' ^ 4 * (n lam : ℝ) ^ 2) ^ (e - K) * hsuChuWeight m (n lam) K := by
      have hup := hsuChuWeight_upper_bound hKe hen hKn hm1 (fun i hi1 ↦ ⟨hm_nonneg i hi1, hM i hi1⟩)
      have hup2 := hup.trans (mul_le_mul_of_nonneg_left hbase_le (by positivity))
      convert hup2 using 1; dsimp [C₀]; ring
    have hpow_comb :
        ((2 : ℝ) * M' ^ 4 * (n lam : ℝ) ^ 2) ^ (e - K) * (2 / (lam : ℝ)) ^ (e - K) =
          (4 * M' ^ 4 * ((n lam : ℝ) ^ 2 / (lam : ℝ))) ^ (e - K) := by
      rw [← mul_pow]; congr 1; ring
    rw [hdesc_split, div_mul_eq_div_div, div_eq_mul_inv (hsuChuWeight m (n lam) e / _)]
    have hm1 := mul_le_mul (div_le_div_of_nonneg_right hW_le hdescK_pos.le) htail_inv
      (by positivity) (by positivity)
    convert hm1 using 1; dsimp [g, r]; rw [← hpow_comb]; ring
  have hgeom :
      (∑ e ∈ Finset.Ico (K + 1) (n lam + 1), C₀ * g * r ^ (e - K)) ≤ 2 * C₀ * r * g := by
    have hshift_sum :
        (∑ e ∈ Finset.Ico (K + 1) (n lam + 1), C₀ * g * r ^ (e - K)) =
          C₀ * g * r * ∑ j ∈ Finset.range (n lam - K), r ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_bij (fun e _ ↦ e - (K + 1)) ?_ ?_ ?_ ?_
      · intro e he; rw [Finset.mem_Ico] at he; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + (K + 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro e he; rw [Finset.mem_Ico] at he
        rw [show e - K = (e - (K + 1)) + 1 by omega, pow_succ']; ring
    have hsum_half : ∑ j ∈ Finset.range (n lam - K), r ^ j ≤ 2 := by
      refine (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hr0 hAr j).trans ?_
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have : 0 ≤ (1 / 2 : ℝ) ^ (n lam - K) := by positivity
      norm_num; linarith
    rw [hshift_sum]
    calc C₀ * g * r * ∑ j ∈ Finset.range (n lam - K), r ^ j
        ≤ C₀ * g * r * 2 := mul_le_mul_of_nonneg_left hsum_half (by positivity)
      _ = 2 * C₀ * r * g := by ring
  calc ∑ e ∈ Finset.Ico (K + 1) (n lam + 1),
        hsuChuWeight m (n lam) e / ((lam - n lam + e).descFactorial e : ℝ)
      ≤ ∑ e ∈ Finset.Ico (K + 1) (n lam + 1), C₀ * g * r ^ (e - K) :=
        Finset.sum_le_sum hterm_bound
    _ ≤ 2 * C₀ * r * g := hgeom
    _ = 2 * C₀ * A * ((n lam : ℝ) ^ 2 / (lam : ℝ)) * g := by dsimp [r]; ring
    _ ≤ c * g := mul_le_mul_of_nonneg_right hcr hg_pos.le

/-- Special case of `hsuChu_asymptotic` for a constant order $n \ge 2K$. -/
theorem hsuChu_asymptotic_const (K n : ℕ) (hKn : 2 * K ≤ n) {f : ℝ⟦X⟧}
    (hf0 : constantCoeff f = 1) (m : ℕ → ℝ) (hm_eq : ∀ j, 1 ≤ j → coeff j f = m j)
    (hm1 : 0 < m 1) (hm2 : 0 < m 2) (hm_nonneg : ∀ j, 1 ≤ j → 0 ≤ m j)
    (hm_bound : ∃ M : ℝ, ∀ j, 1 ≤ j → m j ≤ M ^ j) :
    (fun lam : ℕ ↦
      coeff n (f ^ lam) / (lam.descFactorial n : ℝ) -
        ∑ e ∈ Finset.range (K + 1),
          hsuChuWeight m n e / ((lam - n + e).descFactorial e : ℝ))
      =o[atTop]
    (fun lam : ℕ ↦
      hsuChuWeight m n K / ((lam - n + K).descFactorial K : ℝ)) := by
  have hn_lim : Tendsto (fun lam : ℕ ↦ (n : ℝ) ^ 2 / (lam : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact hsuChu_asymptotic K hf0 m hm_eq hm1 hm2 hm_nonneg hm_bound hn_lim
    (Eventually.of_forall fun _ ↦ hKn)

/-- Counterexample showing non-vanishing of $W(n, K)$ is essential in `hsuChu_asymptotic`:
for $\Theta(z) = 1 + z + z^3$, $K = 1$, and $n = 3$, one has $W(3, 1) = 0$ while the remainder
equals $\frac{1}{(\lambda - 1)(\lambda - 2)} \ne 0$, so the little-$o$ relation fails. -/
theorem hsuChu_vanishing_weight_counterexample :
    let f : ℝ⟦X⟧ := 1 + X + X ^ 3
    let m : ℕ → ℝ := fun j ↦ coeff j f
    hsuChuWeight m 3 1 = 0 ∧
      (∀ lam : ℕ, 3 ≤ lam →
        coeff 3 (f ^ lam) / (lam.descFactorial 3 : ℝ) -
          ∑ e ∈ Finset.range 2,
            hsuChuWeight m 3 e / ((lam - 3 + e).descFactorial e : ℝ) =
          1 / (((lam - 1 : ℕ) : ℝ) * ((lam - 2 : ℕ) : ℝ))) ∧
      ¬ ((fun lam : ℕ ↦
          coeff 3 (f ^ lam) / (lam.descFactorial 3 : ℝ) -
            ∑ e ∈ Finset.range 2,
              hsuChuWeight m 3 e / ((lam - 3 + e).descFactorial e : ℝ))
          =o[atTop]
        (fun lam : ℕ ↦ hsuChuWeight m 3 1 / ((lam - 3 + 1).descFactorial 1 : ℝ))) := by
  intro f m
  have hf0 : constantCoeff f = 1 := by simp [f, map_add, map_pow, constantCoeff_X]
  have hm0 : hsuChuWeight m 3 0 = 1 / 6 := by
    have h := factorial_mul_hsuChuWeight_eq_ordBellPoly m (n := 3) (k := 3) le_rfl
    have hm1 : m 1 = 1 := by simp [m, f, coeff_X]
    rw [Nat.sub_self, ordBellPoly_three_three, hm1, one_pow] at h; norm_num at h; linarith
  have hm1 : hsuChuWeight m 3 1 = 0 := by
    have h := factorial_mul_hsuChuWeight_eq_ordBellPoly m (n := 3) (k := 2) (by decide)
    have hm2 : m 2 = 0 := by simp [m, f, coeff_X, coeff_X_pow]
    rw [show 3 - 2 = 1 by decide, ordBellPoly_three_two, hm2, mul_zero] at h; norm_num at h; exact h
  have hm2 : hsuChuWeight m 3 2 = 1 := by
    have h := factorial_mul_hsuChuWeight_eq_ordBellPoly m (n := 3) (k := 1) (by decide)
    have hm3 : m 3 = 1 := by simp [m, f, coeff_X, coeff_X_pow]
    rw [show 3 - 1 = 2 by decide, ordBellPoly_three_one, hm3] at h; norm_num at h; exact h
  have hm3 : hsuChuWeight m 3 3 = 0 := by
    have h := factorial_mul_hsuChuWeight_eq_ordBellPoly m (n := 3) (k := 0) (by decide)
    rw [Nat.sub_zero, ordBellPoly_succ_zero] at h; norm_num at h; exact h
  have hrem : ∀ lam : ℕ, 3 ≤ lam →
      coeff 3 (f ^ lam) / (lam.descFactorial 3 : ℝ) -
        ∑ e ∈ Finset.range 2,
          hsuChuWeight m 3 e / ((lam - 3 + e).descFactorial e : ℝ) =
        1 / (((lam - 1 : ℕ) : ℝ) * ((lam - 2 : ℕ) : ℝ)) := fun lam hlam ↦ by
    have hsum := coeff_pow_div_descFactorial_eq_sum hf0 m (fun i _ _ ↦ rfl) hlam
    rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, hm0, hm1, hm2, hm3]
    simp only [Finset.sum_range_zero, zero_add, zero_div, add_zero]
    have hdesc2 : ((lam - 3 + 2).descFactorial 2 : ℝ) =
        (((lam - 1 : ℕ) : ℝ)) * (((lam - 2 : ℕ) : ℝ)) := by
      rw [show lam - 3 + 2 = lam - 1 by omega, Nat.descFactorial_succ, Nat.descFactorial_one,
        Nat.cast_mul, show lam - 1 - 1 = lam - 2 by omega]; ring
    rw [hdesc2]; ring
  refine ⟨hm1, hrem, fun ho ↦ ?_⟩
  rw [Asymptotics.isLittleO_iff] at ho
  have hlt := ho zero_lt_one; rw [eventually_atTop] at hlt; rcases hlt with ⟨N, hN⟩
  let lam := max N 3
  have h3 : 3 ≤ lam := le_max_right N 3
  have hbound := hN lam (le_max_left N 3)
  rw [hm1, zero_div, norm_zero, mul_zero, norm_le_zero_iff, hrem lam h3] at hbound
  have hpos : (0 : ℝ) < 1 / (((lam - 1 : ℕ) : ℝ) * ((lam - 2 : ℕ) : ℝ)) := by
    have h1 : (0 : ℝ) < ((lam - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < lam - 1)
    have h2 : (0 : ℝ) < ((lam - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < lam - 2)
    positivity
  linarith

/-! ### Higher-order degenerate $r$-Dowling expansion (`\label{result3}`, `Dowling.tex:603-674`) -/

private lemma degExp_pow_nat {R : Type*} [CommRing R] [Algebra ℚ R] (α r : R) (lam : ℕ) :
    (PowerSeries.degExp α r) ^ lam = PowerSeries.degExp α (r * (lam : R)) := by
  induction lam with
  | zero => simp [PowerSeries.degExp_zero_right]
  | succ lam ih => rw [pow_succ, ih, ← degExp_add]; congr 1; push_cast; ring

/-- Power law for `higherDowlingEGF` (`Dowling.tex:609-617`, with the corrected parameter shift
$r \mapsto r\lambda$):
$$\left(\sum_{n=0}^\infty D^{1, x}_{m, r}(n; \alpha)\frac{X^n}{n!}\right)^\lambda =
\sum_{n=0}^\infty D^{\lambda, x}_{m, r\lambda}(n; \alpha)\frac{X^n}{n!}.$$ -/
theorem higherDowlingEGF_one_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    (x α m r : R) (lam : ℕ) :
    (higherDowlingEGF (1 : R) x α m r) ^ lam =
      higherDowlingEGF (lam : R) x α m (r * (lam : R)) := by
  have hs : HasSubst (C x * degExpSubOneDiv α m) := HasSubst.of_constantCoeff_zero' (by simp)
  have hs' : HasSubst (C ((lam : R) * x) * degExpSubOneDiv α m) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  rw [higherDowlingEGF_eq, higherDowlingEGF_eq, mul_pow, degExp_pow_nat, one_mul,
    ← coe_substAlgHom hs, ← map_pow, exp_pow_eq_rescale_exp, coe_substAlgHom]
  congr 1; ext n; rw [coeff_subst' hs, coeff_subst' hs']; congr 1 with d
  rw [coeff_rescale, mul_pow, mul_pow, ← map_pow C x d, ← map_pow C ((lam : R) * x) d,
    coeff_C_mul, coeff_C_mul, smul_eq_mul, smul_eq_mul, mul_pow]; ring

/-- Counterexample to the unshifted `Dowling.tex:609-617` identity at
$(n, \lambda, r, x, m, \alpha) = (1, 2, 1, 1, 1, 1)$: the true coefficient of $X^1 / 1!$ in
$(\Theta(X))^2$ is $D^{2, 1}_{1, 2}(1; 1) = 4$, whereas $D^{2, 1}_{1, 1}(1; 1) = 3$. -/
theorem higherDowling_shift_erratum_counterexample :
    higherDowling (2 : ℚ) 1 1 1 2 1 = 4 ∧
      higherDowling (2 : ℚ) 1 1 1 1 1 = 3 ∧
      higherDowling (2 : ℚ) 1 1 1 2 1 ≠ higherDowling (2 : ℚ) 1 1 1 1 1 := by
  simp only [higherDowling_one]; norm_num

/-- Hsu--Chu weight sequence $m_k = D^{1, x}_{m, r}(k; \alpha) / k!$ associated to the higher-order
degenerate $r$-Dowling polynomials. -/
def dowlingWeight {R : Type*} [CommRing R] [Algebra ℚ R] (x α m r : R) (k : ℕ) : R :=
  (k.factorial : ℚ)⁻¹ • higherDowling (1 : R) x α m r k

/-- Unfolding identity for `dowlingWeight`. -/
theorem dowlingWeight_def {R : Type*} [CommRing R] [Algebra ℚ R] (x α m r : R) (k : ℕ) :
    dowlingWeight x α m r k = (k.factorial : ℚ)⁻¹ • higherDowling (1 : R) x α m r k := by rfl

/-- Exact finite falling-factorial expansion of $D^{\lambda, x}_{m, r\lambda}(n; \alpha) / n!$:
$$\frac{D^{\lambda, x}_{m, r\lambda}(n; \alpha)}{n!} =
\sum_{e=0}^n (\lambda)_{n - e}\, W(n, e),$$
where $W(n, e)$ is evaluated at $m_k = D^{1, x}_{m, r}(k; \alpha) / k!$. -/
theorem higherDowling_eq_sum_hsuChuWeight {R : Type*} [CommRing R] [Algebra ℚ R]
    (x α m r : R) (n lam : ℕ) :
    (n.factorial : ℚ)⁻¹ • higherDowling (lam : R) x α m (r * (lam : R)) n =
      ∑ e ∈ Finset.range (n + 1),
        (lam.descFactorial (n - e) : R) * hsuChuWeight (dowlingWeight x α m r) n e := by
  have hf0 : constantCoeff (higherDowlingEGF (1 : R) x α m r) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_higherDowlingEGF, higherDowling_zero]; simp
  have h := coeff_pow_eq_sum_hsuChuWeight hf0 (dowlingWeight x α m r) (n := n)
    (fun i _ _ ↦ coeff_higherDowlingEGF (1 : R) x α m r i) lam
  rwa [higherDowlingEGF_one_pow, coeff_higherDowlingEGF] at h

/-- Field division form of `higherDowling_eq_sum_hsuChuWeight` for `n ≤ lam` over any `ℚ`-field:
$$\frac{D^{\lambda, x}_{m, r\lambda}(n; \alpha)}{(\lambda)_n\, n!} =
\sum_{e=0}^n \frac{W(n, e)}{(\lambda - n + e)_e}.$$ -/
theorem higherDowling_div_descFactorial_eq_sum {K : Type*} [Field K] [Algebra ℚ K]
    (x α m r : K) {n lam : ℕ} (hnl : n ≤ lam) :
    higherDowling (lam : K) x α m (r * (lam : K)) n /
        ((lam.descFactorial n : K) * (n.factorial : K)) =
      ∑ e ∈ Finset.range (n + 1),
        hsuChuWeight (dowlingWeight x α m r) n e / ((lam - n + e).descFactorial e : K) := by
  have hf0 : constantCoeff (higherDowlingEGF (1 : K) x α m r) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_higherDowlingEGF, higherDowling_zero]; simp
  have h := coeff_pow_div_descFactorial_eq_sum hf0 (dowlingWeight x α m r) (n := n)
    (fun i _ _ ↦ coeff_higherDowlingEGF (1 : K) x α m r i) hnl
  rwa [higherDowlingEGF_one_pow, coeff_higherDowlingEGF, Algebra.smul_def, map_inv₀,
    map_natCast, inv_mul_eq_div, div_div, mul_comm (n.factorial : K)] at h

private lemma abs_genStirling_le (α m r : ℝ) (n k : ℕ) :
    let B := 3 * (1 + |m| + |α| + |r|)
    |genStirling α m r n k| ≤ (n.factorial : ℝ) * B ^ n := by
  intro B
  let A := 1 + |m| + |α| + |r|
  have hA1 : 1 ≤ A := by dsimp [A]; linarith [abs_nonneg m, abs_nonneg α, abs_nonneg r]
  have hmA : |m| ≤ A := by dsimp [A]; linarith [abs_nonneg α, abs_nonneg r]
  have haA : |α| ≤ A := by dsimp [A]; linarith [abs_nonneg m, abs_nonneg r]
  have hrA : |r| ≤ A := by dsimp [A]; linarith [abs_nonneg m, abs_nonneg α]
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [genStirling_succ_zero, abs_mul, Nat.factorial_succ, Nat.cast_mul, pow_succ']
      have hfac : |r - (n : ℝ) * α| ≤ ((n + 1 : ℕ) : ℝ) * B := by
        have htri : |r - (n : ℝ) * α| ≤ |r| + (n : ℝ) * |α| := by
          simpa [abs_mul] using abs_sub r ((n : ℝ) * α)
        push_cast; dsimp [B]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hm1 := mul_le_mul hfac (ih 0) (abs_nonneg _) (by positivity)
      convert hm1 using 1; ring
    | succ k =>
      by_cases hnk : n < k
      · rw [genStirling_eq_zero_of_lt α m r (Nat.succ_lt_succ hnk), abs_zero]; positivity
      · push Not at hnk
        rw [genStirling_succ_succ, Nat.factorial_succ, Nat.cast_mul, pow_succ']
        have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnk
        have hlin : |((k + 1 : ℕ) : ℝ) * m - (n : ℝ) * α + r| ≤ 2 * ((n + 1 : ℕ) : ℝ) * A := by
          have htri : |((k + 1 : ℕ) : ℝ) * m - (n : ℝ) * α + r| ≤
              ((k + 1 : ℕ) : ℝ) * |m| + (n : ℝ) * |α| + |r| := by
            have hsub := abs_sub (((k + 1 : ℕ) : ℝ) * m) ((n : ℝ) * α)
            simp only [abs_mul, Nat.abs_cast] at hsub
            linarith [abs_add_le (((k + 1 : ℕ) : ℝ) * m - (n : ℝ) * α) r]
          have hbound := add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hmA (Nat.cast_nonneg (k + 1)))
              (mul_le_mul_of_nonneg_left haA (Nat.cast_nonneg n))) hrA
          push_cast at htri hbound ⊢
          nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
        have hstep : 1 + 2 * ((n + 1 : ℕ) : ℝ) * A ≤ ((n + 1 : ℕ) : ℝ) * B := by
          have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          dsimp [B]; nlinarith
        have htri2 : |genStirling α m r n k +
            (((k + 1 : ℕ) : ℝ) * m - (n : ℝ) * α + r) * genStirling α m r n (k + 1)| ≤
            |genStirling α m r n k| +
              |((k + 1 : ℕ) : ℝ) * m - (n : ℝ) * α + r| * |genStirling α m r n (k + 1)| := by
          simpa [abs_mul] using abs_add_le (genStirling α m r n k)
            ((((k + 1 : ℕ) : ℝ) * m - (n : ℝ) * α + r) * genStirling α m r n (k + 1))
        have hm2 : |genStirling α m r n k| +
            |((k + 1 : ℕ) : ℝ) * m - (n : ℝ) * α + r| * |genStirling α m r n (k + 1)| ≤
            (1 + 2 * ((n + 1 : ℕ) : ℝ) * A) * ((n.factorial : ℝ) * B ^ n) := by
          have h2 := mul_le_mul hlin (ih (k + 1)) (abs_nonneg _) (by positivity)
          linarith [ih k]
        have hm3 := (htri2.trans hm2).trans (mul_le_mul_of_nonneg_right hstep (by positivity))
        convert hm3 using 1; ring

/-- Exponential upper bound on $|D^{1, x}_{m, r}(k; \alpha)| / k!$ for arbitrary real parameters
$x, \alpha, m, r \in \mathbb{R}$. -/
theorem abs_higherDowling_div_factorial_le (x α m r : ℝ) :
    ∃ M : ℝ, ∀ k : ℕ, |higherDowling 1 x α m r k| / (k.factorial : ℝ) ≤ M ^ k := by
  let B := 3 * (1 + |m| + |α| + |r|)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨2 * (1 + |x|) * B, fun k ↦ ?_⟩
  have hsum : |higherDowling 1 x α m r k| ≤
      ((k + 1 : ℕ) : ℝ) * ((1 + |x|) ^ k * (k.factorial : ℝ) * B ^ k) := by
    rw [higherDowling_def]
    calc |∑ j ∈ Finset.range (k + 1), ((1 : ℝ) * x) ^ j * genStirling α m r k j|
        ≤ ∑ j ∈ Finset.range (k + 1), |((1 : ℝ) * x) ^ j * genStirling α m r k j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (k + 1), ((1 + |x|) ^ k * (k.factorial : ℝ) * B ^ k) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hxj : |((1 : ℝ) * x) ^ j| ≤ (1 + |x|) ^ k := by
            rw [one_mul, abs_pow]
            exact (pow_le_pow_left₀ (abs_nonneg x) (le_add_of_nonneg_left zero_le_one) j).trans
              (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg x))
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          have hg : |genStirling α m r k j| ≤ (k.factorial : ℝ) * B ^ k :=
            abs_genStirling_le α m r k j
          rw [abs_mul]
          calc |((1 : ℝ) * x) ^ j| * |genStirling α m r k j|
              ≤ (1 + |x|) ^ k * ((k.factorial : ℝ) * B ^ k) :=
                mul_le_mul hxj hg (abs_nonneg _) (by positivity)
            _ = (1 + |x|) ^ k * (k.factorial : ℝ) * B ^ k := by ring
      _ = ((k + 1 : ℕ) : ℝ) * ((1 + |x|) ^ k * (k.factorial : ℝ) * B ^ k) := by simp
  have hk2 : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k))
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
  have hm := hsum.trans (mul_le_mul_of_nonneg_right hk2 (by positivity))
  convert hm using 1; simp only [mul_pow]; ring

private lemma genStirling_zero_alpha_nonneg {m r : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r) (n k : ℕ) :
    0 ≤ genStirling (0 : ℝ) m r n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => rw [genStirling_succ_zero, mul_zero, sub_zero]; exact mul_nonneg hr (ih 0)
    | succ k =>
      rw [genStirling_succ_succ, mul_zero, sub_zero]
      exact add_nonneg (ih k) (mul_nonneg (by positivity) (ih (k + 1)))

/-- Nonnegativity of `dowlingWeight x 0 m r k` when `x, m, r ≥ 0`. -/
theorem dowlingWeight_zero_alpha_nonneg {x m r : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) (hr : 0 ≤ r)
    (k : ℕ) :
    0 ≤ dowlingWeight x (0 : ℝ) m r k := by
  rw [dowlingWeight_def, higherDowling_def, Algebra.smul_def, map_inv₀, map_natCast]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (by positivity) (genStirling_zero_alpha_nonneg hm hr k j))

/-- Corrected asymptotic expansion for higher-order degenerate $r$-Dowling polynomials at
$\alpha = 0$ (`\label{result3}`, `Dowling.tex:617`, with $r \mapsto r\lambda$): for $x, m, r > 0$,
fixed $K \in \mathbb{N}$, and $n(\lambda)$ satisfying $n(\lambda)^2 / \lambda \to 0$ and
eventually $2 K \le n(\lambda)$,
$$\frac{D^{\lambda, x}_{m, r\lambda}(n; 0)}{(\lambda)_n\, n!} -
\sum_{e=0}^K \frac{W(n, e)}{(\lambda - n + e)_e} =
o\!\left(\frac{W(n, K)}{(\lambda - n + K)_K}\right) \qquad (\lambda \to \infty).$$ -/
theorem higherDowling_asymptotic_zero (K : ℕ) {x m r : ℝ} (hx : 0 < x) (hm : 0 < m) (hr : 0 < r)
    {n : ℕ → ℕ}
    (hn_lim : Tendsto (fun lam : ℕ ↦ (n lam : ℝ) ^ 2 / (lam : ℝ)) atTop (𝓝 0))
    (hn_large : ∀ᶠ lam in atTop, 2 * K ≤ n lam) :
    (fun lam : ℕ ↦
      higherDowling (lam : ℝ) x 0 m (r * (lam : ℝ)) (n lam) /
          ((lam.descFactorial (n lam) : ℝ) * ((n lam).factorial : ℝ)) -
        ∑ e ∈ Finset.range (K + 1),
          hsuChuWeight (dowlingWeight x 0 m r) (n lam) e /
            ((lam - n lam + e).descFactorial e : ℝ))
      =o[atTop]
    (fun lam : ℕ ↦
      hsuChuWeight (dowlingWeight x 0 m r) (n lam) K /
        ((lam - n lam + K).descFactorial K : ℝ)) := by
  have hf0 : constantCoeff (higherDowlingEGF (1 : ℝ) x 0 m r) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_higherDowlingEGF, higherDowling_zero]; simp
  have hw1 : 0 < dowlingWeight x 0 m r 1 := by
    rw [dowlingWeight_def, higherDowling_one, Algebra.smul_def]; norm_num; linarith
  have hw2 : 0 < dowlingWeight x 0 m r 2 := by
    rw [dowlingWeight_def, higherDowling_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, genStirling_zero_right,
      degenerateDescFactorial_two, genStirling_self, Algebra.smul_def]
    simp only [genStirling_succ_succ, genStirling_succ_zero, genStirling_zero_zero,
      genStirling_zero_succ, Nat.cast_zero, Nat.cast_one, mul_zero, sub_zero, add_zero, zero_add,
      one_mul, pow_zero, pow_one, Nat.factorial_two, Nat.cast_ofNat, eq_ratCast, Rat.cast_inv,
      Rat.cast_ofNat]; nlinarith
  obtain ⟨M, hM⟩ := abs_higherDowling_div_factorial_le x 0 m r
  have hw_bound : ∃ M : ℝ, ∀ j, 1 ≤ j → dowlingWeight x 0 m r j ≤ M ^ j := by
    refine ⟨M, fun j _ ↦ ?_⟩
    have h0 : 0 ≤ higherDowling 1 x 0 m r j := by
      rw [higherDowling_def]; exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (by positivity) (genStirling_zero_alpha_nonneg hm.le hr.le j k)
    rw [dowlingWeight_def, Algebra.smul_def, map_inv₀, map_natCast, inv_mul_eq_div,
      ← abs_of_nonneg h0]; exact hM j
  have h := hsuChu_asymptotic K hf0 (dowlingWeight x 0 m r)
    (fun j _ ↦ coeff_higherDowlingEGF (1 : ℝ) x 0 m r j) hw1 hw2
    (fun j _ ↦ dowlingWeight_zero_alpha_nonneg hx.le hm.le hr.le j) hw_bound hn_lim hn_large
  have hpow : ∀ lam : ℕ,
      coeff (n lam) ((higherDowlingEGF (1 : ℝ) x 0 m r) ^ lam) /
          (lam.descFactorial (n lam) : ℝ) =
        higherDowling (lam : ℝ) x 0 m (r * (lam : ℝ)) (n lam) /
          ((lam.descFactorial (n lam) : ℝ) * ((n lam).factorial : ℝ)) := fun lam ↦ by
    rw [higherDowlingEGF_one_pow, coeff_higherDowlingEGF, Algebra.smul_def, map_inv₀,
      map_natCast, inv_mul_eq_div, div_div, mul_comm ((n lam).factorial : ℝ)]
  simpa only [hpow] using h

private lemma scale_five_term_asymptotic {α m r x : ℝ} {n : ℕ → ℕ}
    (hn_lim : Tendsto (fun lam : ℕ ↦ (n lam : ℝ) ^ 2 / (lam : ℝ)) atTop (𝓝 0))
    (hn_large : ∀ᶠ lam in atTop, 8 ≤ n lam)
    (h : (fun lam : ℕ ↦
        higherDowling (lam : ℝ) x α m (r * (lam : ℝ)) (n lam) /
            ((lam.descFactorial (n lam) : ℝ) * ((n lam).factorial : ℝ)) -
          ∑ e ∈ Finset.range 5,
            hsuChuWeight (dowlingWeight x α m r) (n lam) e /
              ((lam - n lam + e).descFactorial e : ℝ))
        =o[atTop]
      (fun lam : ℕ ↦
        hsuChuWeight (dowlingWeight x α m r) (n lam) 4 /
          ((lam - n lam + 4).descFactorial 4 : ℝ))) :
    (fun lam : ℕ ↦
      higherDowling (lam : ℝ) x α m (r * (lam : ℝ)) (n lam) / ((n lam).factorial : ℝ) -
        ∑ e ∈ Finset.range 5,
          ((lam.descFactorial (n lam - e) : ℝ)) *
            hsuChuWeight (dowlingWeight x α m r) (n lam) e)
      =o[atTop]
    (fun lam : ℕ ↦
      ((lam.descFactorial (n lam - 4) : ℝ)) *
        hsuChuWeight (dowlingWeight x α m r) (n lam) 4) := by
  let w := dowlingWeight x α m r
  have hn_le_lam : ∀ᶠ lam in atTop, n lam ≤ lam := by
    filter_upwards [(tendsto_order.mp hn_lim).2 1 zero_lt_one, eventually_gt_atTop 0] with
      lam hlam hlam0
    by_contra hgt; push Not at hgt
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam0
    have h1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam0
    have hle : (lam : ℝ) ≤ (n lam : ℝ) := by exact_mod_cast hgt.le
    rw [div_lt_one hlam_pos] at hlam; nlinarith
  have hscale : ∀ lam : ℕ, n lam ≤ lam → ∀ e ≤ 4, 8 ≤ n lam →
      (lam.descFactorial (n lam) : ℝ) *
          (hsuChuWeight w (n lam) e / ((lam - n lam + e).descFactorial e : ℝ)) =
        (lam.descFactorial (n lam - e) : ℝ) * hsuChuWeight w (n lam) e := by
    intro lam hnl e he hn8
    have hfac := Nat.descFactorial_mul_descFactorial (k := n lam - e) (m := n lam) (n := lam)
      (Nat.sub_le (n lam) e)
    rw [show lam - (n lam - e) = lam - n lam + e by omega, Nat.sub_sub_self (by omega)] at hfac
    have hpos : (0 : ℝ) < ((lam - n lam + e).descFactorial e : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
    have hfacR : ((lam - n lam + e).descFactorial e : ℝ) *
        (lam.descFactorial (n lam - e) : ℝ) = (lam.descFactorial (n lam) : ℝ) := by
      rw [← Nat.cast_mul, hfac]
    rw [mul_div_assoc', div_eq_iff hpos.ne', ← hfacR]; ring
  rw [Asymptotics.isLittleO_iff] at h ⊢; intro c hc
  filter_upwards [h hc, hn_le_lam, hn_large] with lam hlam hnl hn8
  have hdesc0 : (0 : ℝ) ≤ (lam.descFactorial (n lam) : ℝ) := Nat.cast_nonneg _
  have hd_pos : (0 : ℝ) < (lam.descFactorial (n lam) : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hnl)
  have hlhs : (lam.descFactorial (n lam) : ℝ) *
      (higherDowling (lam : ℝ) x α m (r * (lam : ℝ)) (n lam) /
          ((lam.descFactorial (n lam) : ℝ) * ((n lam).factorial : ℝ)) -
        ∑ e ∈ Finset.range 5,
          hsuChuWeight w (n lam) e / ((lam - n lam + e).descFactorial e : ℝ)) =
      higherDowling (lam : ℝ) x α m (r * (lam : ℝ)) (n lam) / ((n lam).factorial : ℝ) -
        ∑ e ∈ Finset.range 5,
          (lam.descFactorial (n lam - e) : ℝ) * hsuChuWeight w (n lam) e := by
    rw [mul_sub, mul_div_assoc', mul_div_mul_left _ _ hd_pos.ne', Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun e he ↦
      hscale lam hnl e (Nat.lt_succ_iff.mp (Finset.mem_range.mp he)) hn8)
  have hrhs := hscale lam hnl 4 le_rfl hn8
  rw [← hlhs, ← hrhs, norm_mul, norm_mul, Real.norm_of_nonneg hdesc0]
  exact (mul_le_mul_of_nonneg_left hlam hdesc0).trans_eq (by ring)

/-- Five-term asymptotic approximation (`Dowling.tex:673`, for $\alpha = 0$, $r \mapsto r\lambda$):
$$\frac{D^{\lambda, x}_{m, r\lambda}(n; 0)}{n!} -
\sum_{e=0}^4 (\lambda)_{n - e}\, W(n, e) =
o\!\left((\lambda)_{n - 4}\, W(n, 4)\right) \qquad (\lambda \to \infty).$$ -/
theorem higherDowling_five_term_asymptotic {x m r : ℝ} (hx : 0 < x) (hm : 0 < m) (hr : 0 < r)
    {n : ℕ → ℕ}
    (hn_lim : Tendsto (fun lam : ℕ ↦ (n lam : ℝ) ^ 2 / (lam : ℝ)) atTop (𝓝 0))
    (hn_large : ∀ᶠ lam in atTop, 8 ≤ n lam) :
    (fun lam : ℕ ↦
      higherDowling (lam : ℝ) x 0 m (r * (lam : ℝ)) (n lam) / ((n lam).factorial : ℝ) -
        ∑ e ∈ Finset.range 5,
          ((lam.descFactorial (n lam - e) : ℝ)) *
            hsuChuWeight (dowlingWeight x 0 m r) (n lam) e)
      =o[atTop]
    (fun lam : ℕ ↦
      ((lam.descFactorial (n lam - 4) : ℝ)) *
        hsuChuWeight (dowlingWeight x 0 m r) (n lam) 4) :=
  scale_five_term_asymptotic hn_lim hn_large
    (higherDowling_asymptotic_zero 4 hx hm hr hn_lim hn_large)

/-! ### Degenerate combinatorial regime ($\alpha \mid m$, $\alpha \mid r$) -/

private lemma higherDowling_one_int_cast (x α m r : ℕ) (k : ℕ) :
    higherDowling (1 : ℝ) (x : ℝ) (α : ℝ) (m : ℝ) (r : ℝ) k =
      ((higherDowling (1 : ℤ) (x : ℤ) (α : ℤ) (m : ℤ) (r : ℤ) k : ℤ) : ℝ) := by
  have h := RingHom.map_higherDowling (Int.castRingHom ℝ) (1 : ℤ) (x : ℤ) (α : ℤ) (m : ℤ) (r : ℤ) k
  simpa using h.symm

/-- Nonnegativity of `dowlingWeight (x : ℝ) (α : ℝ) (m : ℝ) (r : ℝ) k` under the combinatorial
divisibility conditions $1 \le m$, $\alpha \mid m$, and $\alpha \mid r$. -/
theorem dowlingWeight_nonneg_of_dvd (x : ℕ) {α m r : ℕ} (hm : 1 ≤ m) (hαm : α ∣ m) (hαr : α ∣ r)
    (k : ℕ) :
    0 ≤ dowlingWeight (x : ℝ) (α : ℝ) (m : ℝ) (r : ℝ) k := by
  rw [dowlingWeight_def, higherDowling_one_int_cast, Algebra.smul_def, map_inv₀, map_natCast]
  have hnonneg : (0 : ℝ) ≤ ((higherDowling (1 : ℤ) (x : ℤ) (α : ℤ) (m : ℤ) (r : ℤ) k : ℤ) : ℝ) := by
    exact_mod_cast higherDowling_nonneg_of_dvd 1 x hm hαm hαr k
  exact mul_nonneg (by positivity) hnonneg

/-- Corrected asymptotic expansion for higher-order degenerate $r$-Dowling polynomials in the
combinatorial divisibility regime (`\label{result3}`, `Dowling.tex:617`, with $r \mapsto r\lambda$):
for integers $1 \le x$, $1 \le m$, $1 \le r$ with $\alpha \mid m$ and $\alpha \mid r$, fixed
$K \in \mathbb{N}$, and $n(\lambda)$ satisfying $n(\lambda)^2 / \lambda \to 0$ and eventually
$2 K \le n(\lambda)$,
$$\frac{D^{\lambda, x}_{m, r\lambda}(n; \alpha)}{(\lambda)_n\, n!} -
\sum_{e=0}^K \frac{W(n, e)}{(\lambda - n + e)_e} =
o\!\left(\frac{W(n, K)}{(\lambda - n + K)_K}\right) \qquad (\lambda \to \infty).$$ -/
theorem higherDowling_asymptotic_of_dvd (K : ℕ) {x α m r : ℕ}
    (hx : 1 ≤ x) (hm : 1 ≤ m) (hr : 1 ≤ r) (hαm : α ∣ m) (hαr : α ∣ r)
    {n : ℕ → ℕ}
    (hn_lim : Tendsto (fun lam : ℕ ↦ (n lam : ℝ) ^ 2 / (lam : ℝ)) atTop (𝓝 0))
    (hn_large : ∀ᶠ lam in atTop, 2 * K ≤ n lam) :
    (fun lam : ℕ ↦
      higherDowling (lam : ℝ) (x : ℝ) (α : ℝ) (m : ℝ) ((r : ℝ) * (lam : ℝ)) (n lam) /
          ((lam.descFactorial (n lam) : ℝ) * ((n lam).factorial : ℝ)) -
        ∑ e ∈ Finset.range (K + 1),
          hsuChuWeight (dowlingWeight (x : ℝ) (α : ℝ) (m : ℝ) (r : ℝ)) (n lam) e /
            ((lam - n lam + e).descFactorial e : ℝ))
      =o[atTop]
    (fun lam : ℕ ↦
      hsuChuWeight (dowlingWeight (x : ℝ) (α : ℝ) (m : ℝ) (r : ℝ)) (n lam) K /
        ((lam - n lam + K).descFactorial K : ℝ)) := by
  have hα_le_m : α ≤ m := Nat.le_of_dvd (by omega) hαm
  have hα_le_r : α ≤ r := Nat.le_of_dvd (by omega) hαr
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hαmR : (α : ℝ) ≤ (m : ℝ) := by exact_mod_cast hα_le_m
  have hαrR : (α : ℝ) ≤ (r : ℝ) := by exact_mod_cast hα_le_r
  have hf0 : constantCoeff (higherDowlingEGF (1 : ℝ) (x : ℝ) (α : ℝ) (m : ℝ) (r : ℝ)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_higherDowlingEGF, higherDowling_zero]; simp
  have hw1 : 0 < dowlingWeight (x : ℝ) (α : ℝ) (m : ℝ) (r : ℝ) 1 := by
    rw [dowlingWeight_def, higherDowling_one, Algebra.smul_def]; norm_num; linarith
  have hw2 : 0 < dowlingWeight (x : ℝ) (α : ℝ) (m : ℝ) (r : ℝ) 2 := by
    rw [dowlingWeight_def, higherDowling_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, genStirling_zero_right,
      degenerateDescFactorial_two, genStirling_self, Algebra.smul_def]
    simp only [genStirling_succ_succ, genStirling_succ_zero, genStirling_zero_zero,
      genStirling_zero_succ, Nat.cast_zero, Nat.cast_one, mul_zero, add_zero, zero_add,
      one_mul, pow_zero, pow_one, Nat.factorial_two, Nat.cast_ofNat, eq_ratCast, Rat.cast_inv,
      Rat.cast_ofNat]
    nlinarith
  obtain ⟨M, hM⟩ := abs_higherDowling_div_factorial_le (x : ℝ) (α : ℝ) (m : ℝ) (r : ℝ)
  have hw_bound : ∃ M : ℝ, ∀ j, 1 ≤ j →
      dowlingWeight (x : ℝ) (α : ℝ) (m : ℝ) (r : ℝ) j ≤ M ^ j := by
    refine ⟨M, fun j _ ↦ ?_⟩
    have h0 : 0 ≤ higherDowling (1 : ℝ) (x : ℝ) (α : ℝ) (m : ℝ) (r : ℝ) j := by
      rw [higherDowling_one_int_cast]
      exact_mod_cast higherDowling_nonneg_of_dvd 1 x hm hαm hαr j
    rw [dowlingWeight_def, Algebra.smul_def, map_inv₀, map_natCast, inv_mul_eq_div,
      ← abs_of_nonneg h0]
    exact hM j
  have h := hsuChu_asymptotic K hf0 (dowlingWeight (x : ℝ) (α : ℝ) (m : ℝ) (r : ℝ))
    (fun j _ ↦ coeff_higherDowlingEGF (1 : ℝ) (x : ℝ) (α : ℝ) (m : ℝ) (r : ℝ) j) hw1 hw2
    (fun j _ ↦ dowlingWeight_nonneg_of_dvd x hm hαm hαr j) hw_bound hn_lim hn_large
  have hpow : ∀ lam : ℕ,
      coeff (n lam) ((higherDowlingEGF (1 : ℝ) (x : ℝ) (α : ℝ) (m : ℝ) (r : ℝ)) ^ lam) /
          (lam.descFactorial (n lam) : ℝ) =
        higherDowling (lam : ℝ) (x : ℝ) (α : ℝ) (m : ℝ) ((r : ℝ) * (lam : ℝ)) (n lam) /
          ((lam.descFactorial (n lam) : ℝ) * ((n lam).factorial : ℝ)) := fun lam ↦ by
    rw [higherDowlingEGF_one_pow, coeff_higherDowlingEGF, Algebra.smul_def, map_inv₀,
      map_natCast, inv_mul_eq_div, div_div, mul_comm ((n lam).factorial : ℝ)]
  simpa only [hpow] using h

/-- Five-term asymptotic approximation (`Dowling.tex:673`, with $r \mapsto r\lambda$) in the
degenerate combinatorial regime $1 \le x, m, r$, $\alpha \mid m$, $\alpha \mid r$:
$$\frac{D^{\lambda, x}_{m, r\lambda}(n; \alpha)}{n!} -
\sum_{e=0}^4 (\lambda)_{n - e}\, W(n, e) =
o\!\left((\lambda)_{n - 4}\, W(n, 4)\right) \qquad (\lambda \to \infty).$$ -/
theorem higherDowling_five_term_asymptotic_of_dvd {x α m r : ℕ}
    (hx : 1 ≤ x) (hm : 1 ≤ m) (hr : 1 ≤ r) (hαm : α ∣ m) (hαr : α ∣ r)
    {n : ℕ → ℕ}
    (hn_lim : Tendsto (fun lam : ℕ ↦ (n lam : ℝ) ^ 2 / (lam : ℝ)) atTop (𝓝 0))
    (hn_large : ∀ᶠ lam in atTop, 8 ≤ n lam) :
    (fun lam : ℕ ↦
      higherDowling (lam : ℝ) (x : ℝ) (α : ℝ) (m : ℝ) ((r : ℝ) * (lam : ℝ)) (n lam) /
          ((n lam).factorial : ℝ) -
        ∑ e ∈ Finset.range 5,
          ((lam.descFactorial (n lam - e) : ℝ)) *
            hsuChuWeight (dowlingWeight (x : ℝ) (α : ℝ) (m : ℝ) (r : ℝ)) (n lam) e)
      =o[atTop]
    (fun lam : ℕ ↦
      ((lam.descFactorial (n lam - 4) : ℝ)) *
        hsuChuWeight (dowlingWeight (x : ℝ) (α : ℝ) (m : ℝ) (r : ℝ)) (n lam) 4) :=
  scale_five_term_asymptotic hn_lim hn_large
    (higherDowling_asymptotic_of_dvd 4 hx hm hr hαm hαr hn_lim hn_large)

/-! ### Additional Section 5 erratum counterexamples -/

/-- Counterexample to substituting $D^{\lambda, x}_{m, r}$ for $D^{1, x}_{m, r}$ inside
$W(n, e)$ (`Dowling.tex:623`): for $(\lambda, x, \alpha, m, r) = (2, 1, 1, 1, 1)$ and $n = 1$,
$W(1, 0) = D^{1, 1}_{1, 1}(1; 1)/1! = 2$ whereas $D^{2, 1}_{1, 1}(1; 1)/1! = 3$. -/
theorem hsuChuWeight_wrong_lambda_counterexample :
    hsuChuWeight (dowlingWeight (1 : ℚ) 1 1 1) 1 0 = 2 ∧
      hsuChuWeight (fun k ↦ (k.factorial : ℚ)⁻¹ • higherDowling (2 : ℚ) 1 1 1 1 k) 1 0 = 3 ∧
      hsuChuWeight (fun k ↦ (k.factorial : ℚ)⁻¹ • higherDowling (2 : ℚ) 1 1 1 1 k) 1 0 ≠
        hsuChuWeight (dowlingWeight (1 : ℚ) 1 1 1) 1 0 := by
  simp only [hsuChuWeight_zero, dowlingWeight_def, higherDowling_one]; norm_num

/-- Counterexample to the `Dowling.tex:639` typo printing $D(5; \alpha)/2!$ in place of
$D(2; \alpha)/2!$ inside $W(n, 3)$ (`Dowling.tex:626-641`): at $n = 6$ and
$(\lambda, x, \alpha, m, r) = (1, 1, 0, 1, 1)$, the true value is $W(6, 3) = \frac{311}{16}$,
whereas the literal printed expression evaluates to $\frac{2788745}{16}$. -/
theorem hsuChuWeight_three_erratum_counterexample :
    let w := dowlingWeight (1 : ℚ) 0 1 1
    let printed :=
      (((6 - 4 : ℕ).factorial : ℚ)⁻¹ * w 1 ^ (6 - 4) * w 4) +
        (((6 - 5 : ℕ).factorial : ℚ)⁻¹ * w 1 ^ (6 - 5) * w 2 * w 3) +
        (((3 : ℕ).factorial * (6 - 6 : ℕ).factorial : ℚ)⁻¹ * w 1 ^ (6 - 6) *
          (higherDowling (1 : ℚ) 1 0 1 1 5 / ((2 : ℕ).factorial : ℚ)) ^ 3)
    hsuChuWeight w 6 3 = 311 / 16 ∧ printed = 2788745 / 16 ∧ printed ≠ hsuChuWeight w 6 3 := by
  intro w printed
  rw [hsuChuWeight_three w (by decide : 6 ≤ 6)]
  simp only [printed, w, dowlingWeight_def, higherDowling_def, Finset.sum_range_succ,
    Finset.sum_range_zero, genStirling_zero_zero, genStirling_zero_succ, genStirling_succ_zero,
    genStirling_succ_succ, Algebra.smul_def]
  norm_num

end Papers.arxiv_2510_20684

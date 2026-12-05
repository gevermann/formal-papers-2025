module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Duker Lichtman, "The $abc$ conjecture
   is true almost always", arXiv:2505.13991, https://arxiv.org/abs/2505.13991. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.AbcExceptional
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree
import Papers.arxiv_2505_13991.DivisorRadical

/-!
# Bounded-Radical Counting Estimate (`cor:rad`)

This module proves Corollary `\label{cor:rad}` from Section 2 of Lichtman, *"The $abc$ conjecture
is true almost always"* (`arXiv:2505.13991`), under standard Lean axioms: for every
$0 \le \lambda \le 1$,
\[
  \bigl|\{1 \le n \le N : \mathrm{rad}(n) \le N^\lambda\}\bigr| = N^{\lambda + o(1)}.
\]

## Main declarations

- `Papers.arxiv_2505_13991.cor_rad_rpow`: fixed-$\varepsilon$ upper bound
  $|\mathcal{B}(\lambda, N)| \le C_\varepsilon N^{\lambda + \varepsilon}$ via fiber partitioning
- `Papers.arxiv_2505_13991.cor_rad_lower`: elementary squarefree-density lower bound
  $\frac{7}{36} N^\lambda \le |\mathcal{B}(\lambda, N)|$ for $0 \le \lambda \le 1$ and $N \ge 1$
- `Papers.arxiv_2505_13991.cor_rad`: exact two-sided asymptotic form
  $|\mathcal{B}(\lambda, N)| = N^{\lambda + e(N)}$ with $e(N) = o(1)$

## Source correspondence

Corresponds to `main.tex` (`arXiv:2505.13991`, Section 2):
- `\label{cor:rad}`: `cor_rad_rpow`, `cor_rad_lower`, `cor_rad`

## Formalization Notes

None for the results in this module.
-/

public section

open UniqueFactorizationMonoid

namespace Papers.arxiv_2505_13991

/-- Fixed-$\varepsilon$ bounded-radical upper bound: for every $\lambda \in \mathbb{R}$ and
$\varepsilon > 0$, there exists $C > 0$ such that
$|\{1 \le n \le N : \mathrm{rad}(n) \le N^\lambda\}| \le C N^{\lambda + \varepsilon}$
for all $N \in \mathbb{N}$. -/
theorem cor_rad_rpow (lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ((Nat.boundedRadicalIcc lam N).card : ℝ) ≤ C * (N : ℝ) ^ (lam + ε) := by
  obtain ⟨C, hC_pos, hC⟩ := lem_radical_rpow hε
  refine ⟨C, hC_pos, fun N ↦ ?_⟩
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [Nat.boundedRadicalIcc_zero, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hC_pos.le (Real.rpow_nonneg (by norm_num) (lam + ε))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  let R : ℕ := ⌊(N : ℝ) ^ lam⌋₊
  have hsub : Nat.boundedRadicalIcc lam N ⊆
      (Finset.Icc 1 R).biUnion (fun r ↦ Nat.fixedRadicalIcc r N) := by
    intro n hn
    rw [Nat.mem_boundedRadicalIcc] at hn
    rw [Finset.mem_biUnion]
    refine ⟨radical n, Finset.mem_Icc.mpr ⟨Nat.radical_pos n, ?_⟩,
      Nat.mem_fixedRadicalIcc.mpr ⟨hn.1, rfl⟩⟩
    exact (Nat.le_floor_iff (Real.rpow_nonneg hN_pos.le lam)).mpr hn.2
  have hcard_le : ((Nat.boundedRadicalIcc lam N).card : ℝ) ≤
      ∑ r ∈ Finset.Icc 1 R, ((Nat.fixedRadicalIcc r N).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hR_le : (R : ℝ) ≤ (N : ℝ) ^ lam := Nat.floor_le (Real.rpow_nonneg hN_pos.le lam)
  have hprod_nn : 0 ≤ C * (N : ℝ) ^ ε :=
    mul_nonneg hC_pos.le (Real.rpow_nonneg hN_pos.le ε)
  calc
    ((Nat.boundedRadicalIcc lam N).card : ℝ)
      ≤ ∑ r ∈ Finset.Icc 1 R, ((Nat.fixedRadicalIcc r N).card : ℝ) := hcard_le
    _ ≤ ∑ _r ∈ Finset.Icc 1 R, C * (N : ℝ) ^ ε := Finset.sum_le_sum fun r _ ↦ hC r N
    _ = (R : ℝ) * (C * (N : ℝ) ^ ε) := by simp [Nat.card_Icc, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ lam * (C * (N : ℝ) ^ ε) := mul_le_mul_of_nonneg_right hR_le hprod_nn
    _ = C * ((N : ℝ) ^ lam * (N : ℝ) ^ ε) := by ring
    _ = C * (N : ℝ) ^ (lam + ε) := by rw [Real.rpow_add hN_pos]

/-- Multiples of $a > 0$ in $\{1, \dots, M\}$ have cardinality $\lfloor M / a \rfloor$. -/
private lemma card_filter_Icc_dvd_eq (a M : ℕ) (ha : 0 < a) :
    ((Finset.Icc 1 M).filter (a ∣ ·)).card = M / a := by
  have himg : (Finset.Icc 1 M).filter (a ∣ ·) = (Finset.Icc 1 (M / a)).image (a * ·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk1, hkM⟩, ⟨j, rfl⟩⟩
      have hj1 : 1 ≤ j := by
        rcases eq_or_ne j 0 with rfl | hj0
        · simp at hk1
        · omega
      exact ⟨j, ⟨hj1, (Nat.le_div_iff_mul_le ha).mpr (mul_comm a j ▸ hkM)⟩, rfl⟩
    · rintro ⟨j, ⟨hj1, hjM⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos ha hj1, mul_comm a j ▸ (Nat.le_div_iff_mul_le ha).mp hjM⟩,
        dvd_mul_right a j⟩
  rw [himg, Finset.card_image_of_injective _ (mul_right_injective₀ ha.ne'), Nat.card_Icc,
    Nat.add_sub_cancel]

/-- At least $\frac{7}{18} M$ integers in $\{1, \dots, M\}$ are squarefree. -/
private lemma seven_eighteenths_le_card_squarefree (M : ℕ) :
    (7 / 18 : ℝ) * (M : ℝ) ≤ (((Finset.Icc 1 M).filter Squarefree).card : ℝ) := by
  let S := Finset.Icc 1 M
  have hpart : S.card = (S.filter Squarefree).card + (S.filter (fun n ↦ ¬ Squarefree n)).card :=
    (Finset.card_filter_add_card_filter_not Squarefree).symm
  have hnon_sq : S.filter (fun n ↦ ¬ Squarefree n) ⊆
      S.filter (4 ∣ ·) ∪ S.filter (9 ∣ ·) ∪
        (Finset.Icc 5 M).biUnion (fun k ↦ S.filter (k * k ∣ ·)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn.1).1
    have hnM : n ≤ M := (Finset.mem_Icc.mp hn.1).2
    rw [Nat.squarefree_iff_prime_squarefree] at hn
    push Not at hn
    obtain ⟨p, hp, hpp⟩ := hn.2
    have hpsq : p * p ∣ n := by simpa only [sq] using hpp
    by_cases hp2 : p = 2
    · subst hp2
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn.1, hpsq⟩))
    · by_cases hp3 : p = 3
      · subst hp3
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hn.1, hpsq⟩))
      · have hp5 : 5 ≤ p := by
          have hp2' := hp.two_le
          rcases (by omega : p = 4 ∨ 5 ≤ p) with rfl | hp5
          · exact absurd hp (by decide)
          · exact hp5
        have hpM : p ≤ M := (Nat.le_mul_self p).trans ((Nat.le_of_dvd hn1 hpsq).trans hnM)
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_Icc.mpr ⟨hp5, hpM⟩, Finset.mem_filter.mpr ⟨hn.1, hpsq⟩⟩)
  have hcard_nsq : ((S.filter (fun n ↦ ¬ Squarefree n)).card : ℝ) ≤ (11 / 18 : ℝ) * (M : ℝ) := by
    have h1 : (S.filter (fun n ↦ ¬ Squarefree n)).card ≤
        (S.filter (4 ∣ ·)).card + (S.filter (9 ∣ ·)).card +
          ∑ k ∈ Finset.Icc 5 M, (S.filter (k * k ∣ ·)).card :=
      (Finset.card_le_card hnon_sq).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add
          (Finset.card_union_le _ _) Finset.card_biUnion_le))
    have h1r : ((S.filter (fun n ↦ ¬ Squarefree n)).card : ℝ) ≤
        ((M / 4 : ℕ) : ℝ) + ((M / 9 : ℕ) : ℝ) +
          ∑ k ∈ Finset.Icc 5 M, ((M / (k * k) : ℕ) : ℝ) := by
      have h4 : (S.filter (4 ∣ ·)).card = M / 4 := card_filter_Icc_dvd_eq 4 M (by decide)
      have h9 : (S.filter (9 ∣ ·)).card = M / 9 := card_filter_Icc_dvd_eq 9 M (by decide)
      have hk : ∀ k ∈ Finset.Icc 5 M, (S.filter (k * k ∣ ·)).card = M / (k * k) := fun k hk ↦
        card_filter_Icc_dvd_eq (k * k) M (mul_pos (by linarith [(Finset.mem_Icc.mp hk).1])
          (by linarith [(Finset.mem_Icc.mp hk).1]))
      rw [h4, h9, Finset.sum_congr rfl hk] at h1
      exact_mod_cast h1
    have hdiv4' : ((M / 4 : ℕ) : ℝ) ≤ (M : ℝ) / 4 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self M 4
    have hdiv9' : ((M / 9 : ℕ) : ℝ) ≤ (M : ℝ) / 9 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self M 9
    have hsum_k : ∑ k ∈ Finset.Icc 5 M, ((M / (k * k) : ℕ) : ℝ) ≤ (M : ℝ) / 4 := by
      have hterm : ∀ k ∈ Finset.Icc 5 M,
          ((M / (k * k) : ℕ) : ℝ) ≤ (M : ℝ) * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
        intro k hk
        have hk5 : 5 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkk_pos : (0 : ℝ) < (k : ℝ) * (k : ℝ) := by positivity
        have hdivk : ((M / (k * k) : ℕ) : ℝ) ≤ (M : ℝ) / ((k : ℝ) * (k : ℝ)) := by
          rw [le_div_iff₀ hkk_pos]
          exact_mod_cast Nat.div_mul_le_self M (k * k)
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hk5r : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
        have hdiff : 1 / ((k : ℝ) * (k : ℝ)) ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
          have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          rw [hkcast, div_sub_div _ _ (by linarith : (k : ℝ) - 1 ≠ 0) hk_pos.ne',
            div_le_div_iff₀ hkk_pos (mul_pos (by linarith) hk_pos)]
          nlinarith
        calc
          ((M / (k * k) : ℕ) : ℝ) ≤ (M : ℝ) * (1 / ((k : ℝ) * (k : ℝ))) := by
            simpa only [mul_one_div] using hdivk
          _ ≤ (M : ℝ) * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg M)
      have htele : ∑ k ∈ Finset.Icc 5 M, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) ≤ 1 / 4 := by
        by_cases hM5 : M < 5
        · have : Finset.Icc 5 M = ∅ := Finset.Icc_eq_empty (by omega)
          rw [this, Finset.sum_empty]
          norm_num
        · have hIco : Finset.Icc 5 M = Finset.Ico 5 (M + 1) := rfl
          rw [hIco]
          have hsum : ∀ N : ℕ, 5 ≤ N →
              ∑ k ∈ Finset.Ico 5 N, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
                1 / 4 - 1 / ((N - 1 : ℕ) : ℝ) := by
            intro N hN
            induction N, hN using Nat.le_induction with
            | base => norm_num
            | succ N hN ih =>
              rw [Finset.sum_Ico_succ_top hN, ih]
              have hN1 : N + 1 - 1 = N := by omega
              rw [hN1]
              ring
          rw [hsum (M + 1) (by omega)]
          have : (0 : ℝ) ≤ 1 / (((M + 1 - 1 : ℕ) : ℝ)) := by positivity
          linarith
      calc
        ∑ k ∈ Finset.Icc 5 M, ((M / (k * k) : ℕ) : ℝ)
          ≤ ∑ k ∈ Finset.Icc 5 M, (M : ℝ) * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (M : ℝ) * ∑ k ∈ Finset.Icc 5 M, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (M : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left htele (Nat.cast_nonneg M)
        _ = (M : ℝ) / 4 := by ring
    linarith
  have hpart_r : (M : ℝ) = ((S.filter Squarefree).card : ℝ) +
      ((S.filter (fun n ↦ ¬ Squarefree n)).card : ℝ) := by
    have hc : S.card = M := by simp [S, Nat.card_Icc]
    rw [hc] at hpart
    exact_mod_cast hpart
  linarith

/-- Bounded-radical lower bound: for every $0 \le \lambda \le 1$ and $N \ge 1$,
$\frac{7}{36} N^\lambda \le |\{1 \le n \le N : \mathrm{rad}(n) \le N^\lambda\}|$. -/
theorem cor_rad_lower {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    (7 / 36 : ℝ) * (N : ℝ) ^ lam ≤ ((Nat.boundedRadicalIcc lam N).card : ℝ) := by
  have hNlam : 1 ≤ (N : ℝ) ^ lam := Real.one_le_rpow (by exact_mod_cast hN) hlam0
  let M : ℕ := ⌊(N : ℝ) ^ lam⌋₊
  have hM1 : 1 ≤ M :=
    (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg N) lam)).mpr (by exact_mod_cast hNlam)
  have hMN : M ≤ N := by
    have hle : (N : ℝ) ^ lam ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hlam1
    rw [Real.rpow_one] at hle
    exact_mod_cast (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) lam)).trans hle
  have hsub : (Finset.Icc 1 M).filter Squarefree ⊆ Nat.boundedRadicalIcc lam N := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Nat.mem_boundedRadicalIcc]
    refine ⟨⟨hn.1.1, hn.1.2.trans hMN⟩, ?_⟩
    have hrad_sqf : radical n = n := by
      rw [Nat.radical_eq_prod_primeFactors, Nat.prod_primeFactors_of_squarefree hn.2]
    rw [hrad_sqf]
    exact (by exact_mod_cast hn.1.2 : (n : ℝ) ≤ M).trans
      (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) lam))
  have hcard : (((Finset.Icc 1 M).filter Squarefree).card : ℝ) ≤
      ((Nat.boundedRadicalIcc lam N).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hM_half : (N : ℝ) ^ lam ≤ 2 * (M : ℝ) := by
    have hlt : (N : ℝ) ^ lam < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1M : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    linarith
  have hsqf := seven_eighteenths_le_card_squarefree M
  linarith

/-- Two-sided bounded-radical estimate: for every $0 \le \lambda \le 1$,
$|\{1 \le n \le N : \mathrm{rad}(n) \le N^\lambda\}| = N^{\lambda + o(1)}$, witnessed by an
explicit exponent error $e(N) = o(1)$ with exact equality for all $N \ge 1$. -/
theorem cor_rad {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ∃ e : ℕ → ℝ,
      e =o[Filter.atTop] (fun _ ↦ (1 : ℝ)) ∧
      ∀ N : ℕ, 1 ≤ N →
        ((Nat.boundedRadicalIcc lam N).card : ℝ) = (N : ℝ) ^ (lam + e N) := by
  let e : ℕ → ℝ := fun N ↦
    if 2 ≤ N then Real.log ((Nat.boundedRadicalIcc lam N).card : ℝ) / Real.log (N : ℝ) - lam
    else 0
  refine ⟨e, ?_, fun N hN ↦ ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨C, _, hC⟩ := cor_rad_rpow lam (by positivity : (0 : ℝ) < c / 2)
    let K : ℝ := max C (36 / 7)
    have hK_pos : 0 < K := by positivity
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp (Real.log K / (c / 2)))
    filter_upwards [Filter.eventually_ge_atTop (max N₀ 2)] with N hN
    have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN_pos : (0 : ℝ) < N := by positivity
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hlow : (7 / 36 : ℝ) * (N : ℝ) ^ lam ≤ ((Nat.boundedRadicalIcc lam N).card : ℝ) :=
      cor_rad_lower hlam0 hlam1 (by omega)
    have hcard_pos : (0 : ℝ) < ((Nat.boundedRadicalIcc lam N).card : ℝ) :=
      lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos hN_pos _)) hlow
    have hupp : ((Nat.boundedRadicalIcc lam N).card : ℝ) ≤ C * (N : ℝ) ^ (lam + c / 2) := hC N
    have hlog_upp : Real.log ((Nat.boundedRadicalIcc lam N).card : ℝ) ≤
        Real.log K + (lam + c / 2) * Real.log (N : ℝ) := by
      have hle : ((Nat.boundedRadicalIcc lam N).card : ℝ) ≤ K * (N : ℝ) ^ (lam + c / 2) :=
        hupp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      calc
        Real.log ((Nat.boundedRadicalIcc lam N).card : ℝ)
          ≤ Real.log (K * (N : ℝ) ^ (lam + c / 2)) := Real.log_le_log hcard_pos hle
        _ = Real.log K + (lam + c / 2) * Real.log (N : ℝ) := by
            rw [Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos hN_pos _).ne', Real.log_rpow hN_pos]
    have hlog_low : -Real.log K + lam * Real.log (N : ℝ) ≤
        Real.log ((Nat.boundedRadicalIcc lam N).card : ℝ) := by
      have hge : K⁻¹ * (N : ℝ) ^ lam ≤ ((Nat.boundedRadicalIcc lam N).card : ℝ) := by
        have hinv : K⁻¹ ≤ (7 / 36 : ℝ) := by
          rw [inv_le_comm₀ hK_pos (by norm_num), show (7 / 36 : ℝ)⁻¹ = 36 / 7 by norm_num]
          exact le_max_right C (36 / 7)
        exact (mul_le_mul_of_nonneg_right hinv (by positivity)).trans hlow
      calc
        -Real.log K + lam * Real.log (N : ℝ)
          = Real.log (K⁻¹ * (N : ℝ) ^ lam) := by
            rw [Real.log_mul (inv_pos.mpr hK_pos).ne' (Real.rpow_pos_of_pos hN_pos _).ne',
              Real.log_inv, Real.log_rpow hN_pos]
        _ ≤ Real.log ((Nat.boundedRadicalIcc lam N).card : ℝ) :=
            Real.log_le_log (mul_pos (inv_pos.mpr hK_pos) (Real.rpow_pos_of_pos hN_pos _)) hge
    have hlogK_le : Real.log K / Real.log (N : ℝ) ≤ c / 2 := by
      have hexp_lt : Real.exp (Real.log K / (c / 2)) < (N : ℝ) :=
        hN₀.trans_le (by exact_mod_cast hNN₀)
      have h1 : Real.log K / (c / 2) < Real.log (N : ℝ) := by
        simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt
      rw [div_le_iff₀ hlogN_pos]
      have hc2 : 0 < c / 2 := by positivity
      have h2 := (div_lt_iff₀ hc2).mp h1
      linarith
    have he : e N =
        Real.log ((Nat.boundedRadicalIcc lam N).card : ℝ) / Real.log (N : ℝ) - lam := by
      dsimp [e]; simp only [hN2, ↓reduceIte]
    have hupp_e : e N ≤ c := by
      rw [he]
      have h1 : Real.log ((Nat.boundedRadicalIcc lam N).card : ℝ) / Real.log (N : ℝ) ≤
          Real.log K / Real.log (N : ℝ) + (lam + c / 2) := by
        rw [div_le_iff₀ hlogN_pos, add_mul, div_mul_cancel₀ _ hlogN_pos.ne']
        linarith
      linarith
    have hlow_e : -c ≤ e N := by
      rw [he]
      have h1 : -Real.log K / Real.log (N : ℝ) + lam ≤
          Real.log ((Nat.boundedRadicalIcc lam N).card : ℝ) / Real.log (N : ℝ) := by
        rw [le_div_iff₀ hlogN_pos, add_mul, neg_div, neg_mul, div_mul_cancel₀ _ hlogN_pos.ne']
        linarith
      rw [neg_div] at h1
      linarith
    rw [norm_one, mul_one, Real.norm_eq_abs, abs_le]
    exact ⟨hlow_e, hupp_e⟩
  · by_cases hN2 : 2 ≤ N
    · have hN_pos : (0 : ℝ) < N := by positivity
      have hlogN_ne : Real.log (N : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
      have hlow := cor_rad_lower hlam0 hlam1 hN
      have hcard_pos : (0 : ℝ) < ((Nat.boundedRadicalIcc lam N).card : ℝ) :=
        lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos hN_pos _)) hlow
      have he : e N =
          Real.log ((Nat.boundedRadicalIcc lam N).card : ℝ) / Real.log (N : ℝ) - lam := by
        dsimp [e]; simp only [hN2, ↓reduceIte]
      rw [he, add_sub_cancel, Real.rpow_def_of_pos hN_pos, mul_div_cancel₀ _ hlogN_ne,
        Real.exp_log hcard_pos]
    · have hN_eq : N = 1 := by omega
      subst hN_eq
      have h1_mem : 1 ∈ Nat.boundedRadicalIcc lam 1 := by
        rw [Nat.mem_boundedRadicalIcc]
        refine ⟨⟨le_rfl, le_rfl⟩, ?_⟩
        simp
      have hcard1 : (Nat.boundedRadicalIcc lam 1).card = 1 := by
        have hsub : Nat.boundedRadicalIcc lam 1 ⊆ {1} := by
          intro n hn
          rw [Nat.mem_boundedRadicalIcc] at hn
          simp only [Finset.mem_singleton]
          omega
        have hsup : {1} ⊆ Nat.boundedRadicalIcc lam 1 := Finset.singleton_subset_iff.mpr h1_mem
        rw [Finset.Subset.antisymm hsub hsup, Finset.card_singleton]
      have he1 : e 1 = 0 := by simp [e]
      rw [he1, hcard1]
      norm_num

end Papers.arxiv_2505_13991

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

import PaperLib.NumberTheory.SmoothNumbers.Basic
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Divisor Bound, Fixed-Radical Fibers, and $\log\log$ Exponent Optimizations

This module formalizes the divisor bound, uniform fixed-radical fiber estimate, and
quantitative $O(1 / \log \log N)$ exponent optimizations from Section 2 of Lichtman,
*"The $abc$ conjecture is true almost always"* (`arXiv:2505.13991`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_13991.lem_div_rpow`, `Papers.arxiv_2505_13991.lem_div`: sub-polynomial
  divisor bounds $\tau(n) \le O_\varepsilon(n^\varepsilon)$ and $\tau(n) \le n^{o(1)}$ for
  $n \ge 1$
- `Papers.arxiv_2505_13991.radicalRpowBoundConst`,
  `Papers.arxiv_2505_13991.card_fixedRadicalIcc_le`,
  `Papers.arxiv_2505_13991.lem_radical_rpow`, `Papers.arxiv_2505_13991.lem_radical`:
  explicit Euler-product bound and uniform fixed-radical estimates
  $|\mathcal{R}(r, N)| \le O_\varepsilon(N^\varepsilon)$ and $|\mathcal{R}(r, N)| \le N^{o(1)}$
- `Papers.arxiv_2505_13991.remark_divisor_loglog`,
  `Papers.arxiv_2505_13991.remark_radical_loglog`: explicit $O(1 / \log \log)$ optimizations

## Source correspondence

Corresponds to `main.tex` (`arXiv:2505.13991`, Section 2):
- `\label{lem:div}`: `lem_div_rpow`, `lem_div`
- `\label{lem:radical}`: `radicalRpowBoundConst`, `card_fixedRadicalIcc_le`, `lem_radical_rpow`,
  `lem_radical`
- `\log\log` optimization remark (lines 240–243): `remark_divisor_loglog`, `remark_radical_loglog`

## Formalization Notes

None for the results in this module.
-/

public section

open UniqueFactorizationMonoid

namespace Papers.arxiv_2505_13991

/-! ### Divisor Bound -/

/-- Fixed-$\varepsilon$ divisor bound: for every $\varepsilon > 0$, there exists $C > 0$ such
that $\tau(n) \le C n^\varepsilon$ for all $n \ge 1$. -/
theorem lem_div_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε :=
  ⟨Nat.divisorRpowBoundConst ε, Nat.divisorRpowBoundConst_pos hε,
    fun n _ ↦ Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε n⟩

/-- Sub-polynomial divisor bound: $\tau(n) \le n^{o(1)}$ for all integers $n \ge 1$. -/
theorem lem_div :
    ∃ e : ℕ → ℝ, e =o[Filter.atTop] (fun _ ↦ (1 : ℝ)) ∧
      ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ (n : ℝ) ^ (e n) := by
  let e : ℕ → ℝ := fun n ↦
    if 2 ≤ n then Real.log (n.divisors.card : ℝ) / Real.log (n : ℝ) else 0
  refine ⟨e, ?_, fun n hn ↦ ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨C, hC_pos, hC⟩ := lem_div_rpow (by positivity : (0 : ℝ) < c / 2)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp (Real.log C / (c / 2)))
    filter_upwards [Filter.eventually_ge_atTop (max N₀ 2)] with n hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have htau_pos : (0 : ℝ) < (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    have hle : (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (c / 2) := hC n (by omega)
    have hlog_le : Real.log (n.divisors.card : ℝ) ≤
        Real.log C + (c / 2) * Real.log (n : ℝ) := by
      calc
        Real.log (n.divisors.card : ℝ) ≤ Real.log (C * (n : ℝ) ^ (c / 2)) :=
          Real.log_le_log htau_pos hle
        _ = Real.log C + Real.log ((n : ℝ) ^ (c / 2)) :=
          Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos hn_pos _).ne'
        _ = Real.log C + (c / 2) * Real.log (n : ℝ) := by rw [Real.log_rpow hn_pos]
    have he_eq : e n = Real.log (n.divisors.card : ℝ) / Real.log (n : ℝ) := by
      dsimp [e]; simp only [hn2, ↓reduceIte]
    have he_nonneg : 0 ≤ e n := by
      rw [he_eq]
      have htau1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      exact div_nonneg (Real.log_nonneg htau1) hlogn_pos.le
    have hlog_C_le : Real.log C / Real.log (n : ℝ) ≤ c / 2 := by
      have hexp_lt : Real.exp (Real.log C / (c / 2)) < (n : ℝ) :=
        hN₀.trans_le (by exact_mod_cast hnN₀)
      have h1 : Real.log C / (c / 2) < Real.log (n : ℝ) := by
        simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt
      rw [div_le_iff₀ hlogn_pos]
      have hc2 : 0 < c / 2 := by positivity
      have h2 := (div_lt_iff₀ hc2).mp h1
      linarith
    have he_le : e n ≤ c := by
      rw [he_eq, div_le_iff₀ hlogn_pos]
      have : Real.log C ≤ (c / 2) * Real.log (n : ℝ) := (div_le_iff₀ hlogn_pos).mp hlog_C_le
      linarith
    simpa only [Real.norm_of_nonneg he_nonneg, norm_one, mul_one] using he_le
  · by_cases hn2 : 2 ≤ n
    · have he_eq : e n = Real.log (n.divisors.card : ℝ) / Real.log (n : ℝ) := by
        dsimp [e]; simp only [hn2, ↓reduceIte]
      have hn_pos : (0 : ℝ) < n := by positivity
      have hlogn_ne : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      have htau_pos : (0 : ℝ) < (n.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      rw [he_eq, Real.rpow_def_of_pos hn_pos, mul_div_cancel₀ _ hlogn_ne, Real.exp_log htau_pos]
    · have hn1 : n = 1 := by omega
      subst hn1
      simp [e]

/-! ### Uniform Fixed-Radical Counting Estimate -/

/-- Explicit constant $C^{\mathrm{rad}}_\varepsilon :=
\bigl(\max(2 / \varepsilon, 1)\bigr)^{\lfloor 2^{1 / \varepsilon} \rfloor_+ + 1}$ in the uniform
fixed-radical counting estimate. -/
noncomputable def radicalRpowBoundConst (ε : ℝ) : ℝ :=
  (max (2 / ε) 1) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1)

/-- Explicit closed-form definition of `radicalRpowBoundConst`. -/
theorem radicalRpowBoundConst_def (ε : ℝ) :
    radicalRpowBoundConst ε = (max (2 / ε) 1) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1) := by
  rfl

/-- For every $\varepsilon \in \mathbb{R}$, `radicalRpowBoundConst ε` is at least `1`. -/
theorem one_le_radicalRpowBoundConst (ε : ℝ) : 1 ≤ radicalRpowBoundConst ε := by
  rw [radicalRpowBoundConst_def]
  exact one_le_pow₀ (le_max_right _ _)

/-- For every $\varepsilon \in \mathbb{R}$, `radicalRpowBoundConst ε` is strictly positive. -/
theorem radicalRpowBoundConst_pos (ε : ℝ) : 0 < radicalRpowBoundConst ε :=
  zero_lt_one.trans_le (one_le_radicalRpowBoundConst ε)

/-- Elementary exponential lower bound: $x / 2 + 1 \le 2^x$ for all $x \ge 0$. -/
private lemma half_add_one_le_two_rpow {x : ℝ} (hx : 0 ≤ x) : x / 2 + 1 ≤ (2 : ℝ) ^ x := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hexp : 1 + x * Real.log 2 ≤ Real.exp (x * Real.log 2) := by
    simpa [add_comm] using Real.add_one_le_exp (x * Real.log 2)
  have hrpow : (2 : ℝ) ^ x = Real.exp (x * Real.log 2) := by
    rw [Real.rpow_def_of_pos two_pos, mul_comm]
  have hlin : x / 2 + 1 ≤ 1 + x * Real.log 2 := by
    have : x * (1 / 2) ≤ x * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 hx
    linarith
  linarith

/-- Explicit Euler-product bound on fixed-radical fibers: for every $\varepsilon > 0$ and all
$r, N \in \mathbb{N}$, $|\mathcal{R}(r, N)| \le C^{\mathrm{rad}}_\varepsilon N^\varepsilon$. -/
theorem card_fixedRadicalIcc_le {ε : ℝ} (hε : 0 < ε) (r N : ℕ) :
    ((Nat.fixedRadicalIcc r N).card : ℝ) ≤ radicalRpowBoundConst ε * (N : ℝ) ^ ε := by
  by_cases hempty : (Nat.fixedRadicalIcc r N).card = 0
  · simp only [hempty, Nat.cast_zero]
    exact mul_nonneg (radicalRpowBoundConst_pos ε).le (Real.rpow_nonneg (Nat.cast_nonneg N) ε)
  have hne : (Nat.fixedRadicalIcc r N).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
  obtain ⟨n₀, hn₀⟩ := hne
  rw [Nat.mem_fixedRadicalIcc] at hn₀
  have hr_pos : 0 < r := hn₀.2 ▸ Nat.radical_pos n₀
  have hr_sqfree : Squarefree r := hn₀.2 ▸ UniqueFactorizationMonoid.squarefree_radical
  have hr_prod : r = ∏ p ∈ r.primeFactors, p :=
    (Nat.prod_primeFactors_of_squarefree hr_sqfree).symm
  have h_sum1 : ((Nat.fixedRadicalIcc r N).card : ℝ) ≤
      (N : ℝ) ^ ε * ∑ n ∈ Nat.fixedRadicalIcc r N, (n : ℝ) ^ (-ε) := by
    rw [Finset.mul_sum]
    calc
      ((Nat.fixedRadicalIcc r N).card : ℝ) = ∑ _n ∈ Nat.fixedRadicalIcc r N, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ Nat.fixedRadicalIcc r N, (N : ℝ) ^ ε * (n : ℝ) ^ (-ε) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [Nat.mem_fixedRadicalIcc] at hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn.1.1
        have hle : (n : ℝ) ^ ε ≤ (N : ℝ) ^ ε :=
          Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hn.1.2) hε.le
        rw [Real.rpow_neg hn_pos.le]
        calc
          (1 : ℝ) = (n : ℝ) ^ ε * ((n : ℝ) ^ ε)⁻¹ :=
            (mul_inv_cancel₀ (Real.rpow_pos_of_pos hn_pos ε).ne').symm
          _ ≤ (N : ℝ) ^ ε * ((n : ℝ) ^ ε)⁻¹ :=
            mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (Real.rpow_pos_of_pos hn_pos ε).le)
  have h_inj : ∀ n ∈ Nat.fixedRadicalIcc r N,
      n / r ∈ Nat.factoredNumbersIcc r.primeFactors N ∧ r * (n / r) = n := by
    intro n hn
    rw [Nat.mem_fixedRadicalIcc] at hn
    have hrdvd : r ∣ n := hn.2 ▸ UniqueFactorizationMonoid.radical_dvd_self
    have hmul : r * (n / r) = n := Nat.mul_div_cancel' hrdvd
    have hm1 : 1 ≤ n / r := Nat.div_pos (Nat.le_of_dvd hn.1.1 hrdvd) hr_pos
    have hmN : n / r ≤ N := (Nat.div_le_self n r).trans hn.1.2
    have hm_sub : (n / r).primeFactors ⊆ r.primeFactors := by
      intro p hp
      have hp' := Nat.mem_primeFactors.mp hp
      have hpn : p ∣ n := hp'.2.1.trans (Nat.div_dvd_of_dvd hrdvd)
      have hpen : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp'.1, hpn, by omega⟩
      rw [← Nat.primeFactors_radical, hn.2] at hpen
      exact hpen
    exact ⟨Nat.mem_factoredNumbersIcc.mpr ⟨⟨hm1, hmN⟩, hm_sub⟩, hmul⟩
  have h_sum2 : ∑ n ∈ Nat.fixedRadicalIcc r N, (n : ℝ) ^ (-ε) ≤
      (r : ℝ) ^ (-ε) * ∑ m ∈ Nat.factoredNumbersIcc r.primeFactors N, (m : ℝ) ^ (-ε) := by
    rw [Finset.mul_sum]
    have hmap : (Nat.fixedRadicalIcc r N).image (fun n ↦ n / r) ⊆
        Nat.factoredNumbersIcc r.primeFactors N := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      exact (h_inj n hn).1
    have hinj : Set.InjOn (fun n ↦ n / r) (Nat.fixedRadicalIcc r N) := by
      intro n₁ hn₁ n₂ hn₂ hdiv
      dsimp only at hdiv
      calc
        n₁ = r * (n₁ / r) := (h_inj n₁ hn₁).2.symm
        _ = r * (n₂ / r) := by rw [hdiv]
        _ = n₂ := (h_inj n₂ hn₂).2
    calc
      ∑ n ∈ Nat.fixedRadicalIcc r N, (n : ℝ) ^ (-ε)
        = ∑ n ∈ Nat.fixedRadicalIcc r N, (r : ℝ) ^ (-ε) * ((n / r : ℕ) : ℝ) ^ (-ε) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          conv_lhs => rw [← (h_inj n hn).2]
          push_cast
          exact Real.mul_rpow (Nat.cast_nonneg r) (Nat.cast_nonneg (n / r))
      _ = ∑ m ∈ (Nat.fixedRadicalIcc r N).image (fun n ↦ n / r), (r : ℝ) ^ (-ε) * (m : ℝ) ^ (-ε) :=
          (Finset.sum_image (f := fun m : ℕ ↦ (r : ℝ) ^ (-ε) * (m : ℝ) ^ (-ε)) hinj).symm
      _ ≤ ∑ m ∈ Nat.factoredNumbersIcc r.primeFactors N, (r : ℝ) ^ (-ε) * (m : ℝ) ^ (-ε) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ ↦ by positivity
  have h_euler : (r : ℝ) ^ (-ε) * ∑ m ∈ Nat.factoredNumbersIcc r.primeFactors N, (m : ℝ) ^ (-ε) ≤
      ∏ p ∈ r.primeFactors, ((p : ℝ) ^ ε - 1)⁻¹ := by
    have hprod_r : (r : ℝ) ^ (-ε) = ∏ p ∈ r.primeFactors, (p : ℝ) ^ (-ε) := by
      conv_lhs => rw [hr_prod]
      push_cast
      exact (Real.finsetProd_rpow r.primeFactors (fun p ↦ (p : ℝ))
        (fun p _ ↦ Nat.cast_nonneg p) (-ε)).symm
    have hfact := (Nat.sum_factoredNumbersIcc_rpow_neg_le_prod r.primeFactors
      (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) N ε).trans
      (Nat.prod_sum_range_rpow_neg_le_prod_inv_one_sub r.primeFactors
        (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) N hε)
    calc
      (r : ℝ) ^ (-ε) * ∑ m ∈ Nat.factoredNumbersIcc r.primeFactors N, (m : ℝ) ^ (-ε)
        ≤ (∏ p ∈ r.primeFactors, (p : ℝ) ^ (-ε)) *
            ∏ p ∈ r.primeFactors, (1 - (p : ℝ) ^ (-ε))⁻¹ := by
          rw [← hprod_r]
          exact mul_le_mul_of_nonneg_left hfact (Real.rpow_nonneg (Nat.cast_nonneg r) (-ε))
      _ = ∏ p ∈ r.primeFactors, ((p : ℝ) ^ (-ε) * (1 - (p : ℝ) ^ (-ε))⁻¹) :=
          Finset.prod_mul_distrib.symm
      _ = ∏ p ∈ r.primeFactors, ((p : ℝ) ^ ε - 1)⁻¹ := by
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
          have hpε_pos : 0 < (p : ℝ) ^ ε := Real.rpow_pos_of_pos hp_pos ε
          rw [Real.rpow_neg hp_pos.le, ← mul_inv, mul_sub, mul_one, mul_inv_cancel₀ hpε_pos.ne']
  let P : ℕ := ⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1
  let A : ℝ := max (2 / ε) 1
  have hA : 1 ≤ A := le_max_right _ _
  have h_local : ∀ p ∈ r.primeFactors,
      ((p : ℝ) ^ ε - 1)⁻¹ ≤ (if p < P then A else 1) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
    have h2ε : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    by_cases hpP : p < P
    · simp only [hpP, ↓reduceIte]
      have h_two : ε / 2 + 1 ≤ (2 : ℝ) ^ ε := half_add_one_le_two_rpow hε.le
      have hsub_pos : 0 < (2 : ℝ) ^ ε - 1 := by linarith
      have h_inv1 : ((p : ℝ) ^ ε - 1)⁻¹ ≤ ((2 : ℝ) ^ ε - 1)⁻¹ :=
        inv_anti₀ hsub_pos (by linarith)
      have h_inv2 : ((2 : ℝ) ^ ε - 1)⁻¹ ≤ 2 / ε := by
        rw [inv_le_comm₀ hsub_pos (by positivity)]
        have : ε / 2 ≤ (2 : ℝ) ^ ε - 1 := by linarith
        simpa [one_div_div] using this
      exact (h_inv1.trans h_inv2).trans (le_max_left _ _)
    · simp only [hpP, ↓reduceIte]
      have hp_ge : P ≤ p := Nat.le_of_not_lt hpP
      have hgt : (2 : ℝ) ^ (1 / ε) < (p : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hp_ge)
      have h2le : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        calc
          (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hgt.le hε.le
      exact inv_le_one_of_one_le₀ (by linarith)
  have h_prod_bound : (∏ p ∈ r.primeFactors, ((p : ℝ) ^ ε - 1)⁻¹) ≤
      radicalRpowBoundConst ε := by
    have hpos_terms : ∀ p ∈ r.primeFactors, 0 ≤ ((p : ℝ) ^ ε - 1)⁻¹ := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hgt1 : 1 < (p : ℝ) ^ ε := Real.one_lt_rpow (by linarith) hε
      positivity
    calc
      (∏ p ∈ r.primeFactors, ((p : ℝ) ^ ε - 1)⁻¹)
        ≤ ∏ p ∈ r.primeFactors, (if p < P then A else 1) :=
          Finset.prod_le_prod₀ hpos_terms h_local
      _ = ∏ p ∈ r.primeFactors.filter (· < P), A := by rw [← Finset.prod_filter]
      _ ≤ A ^ P := by
          simpa using Finset.prod_le_prod_of_subset_of_one_le₀
            (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
            (fun _ _ ↦ hA.trans' zero_le_one) (fun _ _ _ ↦ hA)
      _ = radicalRpowBoundConst ε := rfl
  have hsum_le_euler : (N : ℝ) ^ ε * ∑ n ∈ Nat.fixedRadicalIcc r N, (n : ℝ) ^ (-ε) ≤
      (N : ℝ) ^ ε * ((r : ℝ) ^ (-ε) *
        ∑ m ∈ Nat.factoredNumbersIcc r.primeFactors N, (m : ℝ) ^ (-ε)) :=
    mul_le_mul_of_nonneg_left h_sum2 (Real.rpow_nonneg (Nat.cast_nonneg N) ε)
  calc
    ((Nat.fixedRadicalIcc r N).card : ℝ)
      ≤ (N : ℝ) ^ ε * ∑ n ∈ Nat.fixedRadicalIcc r N, (n : ℝ) ^ (-ε) := h_sum1
    _ ≤ (N : ℝ) ^ ε * ((r : ℝ) ^ (-ε) *
          ∑ m ∈ Nat.factoredNumbersIcc r.primeFactors N, (m : ℝ) ^ (-ε)) := hsum_le_euler
    _ ≤ (N : ℝ) ^ ε * ∏ p ∈ r.primeFactors, ((p : ℝ) ^ ε - 1)⁻¹ :=
        mul_le_mul_of_nonneg_left h_euler (Real.rpow_nonneg (Nat.cast_nonneg N) ε)
    _ ≤ (N : ℝ) ^ ε * radicalRpowBoundConst ε :=
        mul_le_mul_of_nonneg_left h_prod_bound (Real.rpow_nonneg (Nat.cast_nonneg N) ε)
    _ = radicalRpowBoundConst ε * (N : ℝ) ^ ε := mul_comm _ _

/-- Fixed-$\varepsilon$ uniform fixed-radical estimate: for every $\varepsilon > 0$, there exists
$C > 0$ such that $|\mathcal{R}(r, N)| \le C N^\varepsilon$ for all $r, N \in \mathbb{N}$. -/
theorem lem_radical_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ r N : ℕ, ((Nat.fixedRadicalIcc r N).card : ℝ) ≤ C * (N : ℝ) ^ ε :=
  ⟨radicalRpowBoundConst ε, radicalRpowBoundConst_pos ε, card_fixedRadicalIcc_le hε⟩

/-- Uniform fixed-radical counting estimate: $|\mathcal{R}(r, N)| \le N^{o(1)}$ uniformly for
all $r \le N$ and $N \ge 1$. -/
theorem lem_radical :
    ∃ e : ℕ → ℝ, e =o[Filter.atTop] (fun _ ↦ (1 : ℝ)) ∧
      ∀ r N : ℕ, r ≤ N → 1 ≤ N → ((Nat.fixedRadicalIcc r N).card : ℝ) ≤ (N : ℝ) ^ (e N) := by
  let S : ℕ → ℕ := fun N ↦ (Finset.Icc 0 N).sup fun r ↦ (Nat.fixedRadicalIcc r N).card
  let M : ℕ → ℕ := fun N ↦ max 1 (S N)
  let e : ℕ → ℝ := fun N ↦ if 2 ≤ N then Real.log (M N : ℝ) / Real.log (N : ℝ) else 0
  refine ⟨e, ?_, fun r N hrN hN1 ↦ ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨C, _, hC⟩ := lem_radical_rpow (by positivity : (0 : ℝ) < c / 2)
    let C' : ℝ := max C 1
    have hC'_pos : 0 < C' := zero_lt_one.trans_le (le_max_right C 1)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp (Real.log C' / (c / 2)))
    filter_upwards [Filter.eventually_ge_atTop (max N₀ 2)] with N hN
    have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN_pos : (0 : ℝ) < N := by positivity
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hM_ge : 1 ≤ M N := le_max_left _ _
    have hM_pos : (0 : ℝ) < (M N : ℝ) := by exact_mod_cast hM_ge
    have hNpow_ge : 1 ≤ (N : ℝ) ^ (c / 2) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by positivity)
    have hM_le : (M N : ℝ) ≤ C' * (N : ℝ) ^ (c / 2) := by
      have hne : (Finset.Icc 0 N).Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le N⟩⟩
      obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup (Finset.Icc 0 N) hne
        (fun r ↦ (Nat.fixedRadicalIcc r N).card)
      have hsup : (S N : ℝ) ≤ C' * (N : ℝ) ^ (c / 2) := by
        dsimp [S]
        rw [hr₀]
        exact (hC r₀ N).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
      have h1 : (1 : ℝ) ≤ C' * (N : ℝ) ^ (c / 2) :=
        one_le_mul_of_one_le_of_one_le (le_max_right C 1) hNpow_ge
      have hcast : (M N : ℝ) = max (1 : ℝ) (S N : ℝ) := by
        dsimp [M]
        rw [Nat.cast_max, Nat.cast_one]
      rw [hcast]
      exact max_le h1 hsup
    have hlog_le : Real.log (M N : ℝ) ≤ Real.log C' + (c / 2) * Real.log (N : ℝ) := by
      calc
        Real.log (M N : ℝ) ≤ Real.log (C' * (N : ℝ) ^ (c / 2)) := Real.log_le_log hM_pos hM_le
        _ = Real.log C' + Real.log ((N : ℝ) ^ (c / 2)) :=
            Real.log_mul hC'_pos.ne' (Real.rpow_pos_of_pos hN_pos _).ne'
        _ = Real.log C' + (c / 2) * Real.log (N : ℝ) := by rw [Real.log_rpow hN_pos]
    have he_eq : e N = Real.log (M N : ℝ) / Real.log (N : ℝ) := by
      dsimp [e]; simp only [hN2, ↓reduceIte]
    have he_nonneg : 0 ≤ e N := by
      rw [he_eq]
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM_ge)) hlogN_pos.le
    have hlog_C_le : Real.log C' / Real.log (N : ℝ) ≤ c / 2 := by
      have hexp_lt : Real.exp (Real.log C' / (c / 2)) < (N : ℝ) :=
        hN₀.trans_le (by exact_mod_cast hNN₀)
      have h1 : Real.log C' / (c / 2) < Real.log (N : ℝ) := by
        simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt
      rw [div_le_iff₀ hlogN_pos]
      have hc2 : 0 < c / 2 := by positivity
      have h2 := (div_lt_iff₀ hc2).mp h1
      linarith
    have he_le : e N ≤ c := by
      rw [he_eq, div_le_iff₀ hlogN_pos]
      have : Real.log C' ≤ (c / 2) * Real.log (N : ℝ) := (div_le_iff₀ hlogN_pos).mp hlog_C_le
      linarith
    simpa only [Real.norm_of_nonneg he_nonneg, norm_one, mul_one] using he_le
  · by_cases hN2 : 2 ≤ N
    · have hcard_le : (Nat.fixedRadicalIcc r N).card ≤ M N :=
        (Finset.le_sup (f := fun r ↦ (Nat.fixedRadicalIcc r N).card)
          (Finset.mem_Icc.mpr ⟨Nat.zero_le r, hrN⟩)).trans (le_max_right _ _)
      have he_eq : e N = Real.log (M N : ℝ) / Real.log (N : ℝ) := by
        dsimp [e]; simp only [hN2, ↓reduceIte]
      have hN_pos : (0 : ℝ) < N := by positivity
      have hlogN_ne : Real.log (N : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
      have hM_pos : (0 : ℝ) < (M N : ℝ) := by exact_mod_cast (le_max_left 1 (S N) : 1 ≤ M N)
      calc
        ((Nat.fixedRadicalIcc r N).card : ℝ) ≤ (M N : ℝ) := by exact_mod_cast hcard_le
        _ = (N : ℝ) ^ (e N) := by
          rw [he_eq, Real.rpow_def_of_pos hN_pos, mul_div_cancel₀ _ hlogN_ne, Real.exp_log hM_pos]
    · have hN_eq : N = 1 := by omega
      subst hN_eq
      have hcard1 : (Nat.fixedRadicalIcc r 1).card ≤ 1 := by
        have hsub : Nat.fixedRadicalIcc r 1 ⊆ Finset.Icc 1 1 := fun n hn ↦
          Finset.mem_Icc.mpr (Nat.mem_fixedRadicalIcc.mp hn).1
        calc
          (Nat.fixedRadicalIcc r 1).card ≤ (Finset.Icc 1 1).card := Finset.card_le_card hsub
          _ = 1 := by simp
      have h_e1 : e 1 = 0 := by simp [e]
      rw [h_e1]
      simpa using (by exact_mod_cast hcard1 : ((Nat.fixedRadicalIcc r 1).card : ℝ) ≤ 1)

/-! ### $O(1 / \log \log N)$ Exponent Optimization -/

/-- Shared threshold setup for the $O(1 / \log \log N)$ optimization: for
$N \ge \lceil e^{e^2} \rceil_+ + 3$, $\log N > e^2$, $L = \log \log N > 2$, and
$\varepsilon = 2 \log 2 / L \in (0, 1)$. -/
private lemma loglog_eps_setup {N : ℕ} (hN : ⌈Real.exp (Real.exp (2 : ℝ))⌉₊ + 3 ≤ N) :
    let x := Real.log (N : ℝ)
    let L := Real.log x
    let ε := 2 * Real.log 2 / L
    1 < x ∧ 2 < L ∧ 0 < Real.log 2 ∧ Real.log 2 < 1 ∧ 0 < ε ∧ ε < 1 := by
  intro x L ε
  have hexp_lt : Real.exp (Real.exp (2 : ℝ)) < (N : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : ⌈Real.exp (Real.exp (2 : ℝ))⌉₊ < N))
  have hx_gt : Real.exp (2 : ℝ) < x := by
    dsimp [x]
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hx_gt1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).trans hx_gt
  have hL_gt2 : 2 < L := by
    dsimp [L]
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hx_gt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    simpa only [Real.log_exp] using Real.log_lt_log (by norm_num) h2e
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < 1 := by
    dsimp [ε]
    rw [div_lt_one (by linarith)]
    linarith
  exact ⟨hx_gt1, hL_gt2, hlog2_pos, hlog2_lt1, hε_pos, hε_lt1⟩

/-- Analytic helper: for $N \ge \lceil e^{e^2} \rceil_+ + 3$ and
$\varepsilon = 2 \log 2 / \log \log N$, we have
$(4 / \varepsilon)^{\lfloor 2^{1/\varepsilon} \rfloor_+ + 1} N^\varepsilon \le
N^{66 / \log \log N}$. -/
private lemma four_div_eps_pow_mul_rpow_le_loglog {N : ℕ}
    (hN : ⌈Real.exp (Real.exp (2 : ℝ))⌉₊ + 3 ≤ N) :
    let x := Real.log (N : ℝ)
    let L := Real.log x
    let ε := 2 * Real.log 2 / L
    (4 / ε) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1) * (N : ℝ) ^ ε ≤ (N : ℝ) ^ (66 / L) := by
  intro x L ε
  obtain ⟨hx_gt1, hL_gt2, hlog2_pos, hlog2_lt1, hε_pos, hε_lt1⟩ := loglog_eps_setup hN
  have hx_pos : 0 < x := zero_lt_one.trans hx_gt1
  have hL_pos : 0 < L := by linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h2pow : (2 : ℝ) ^ (1 / ε) = Real.sqrt x := by
    rw [Real.rpow_def_of_pos two_pos]
    have hexp_arg : Real.log 2 * (1 / ε) = L / 2 := by
      dsimp [ε]
      field_simp [hlog2_pos.ne', hL_pos.ne']
    rw [hexp_arg]
    refine (Real.sqrt_eq_iff_mul_self_eq hx_pos.le (Real.exp_pos _).le |>.mpr ?_).symm
    rw [← Real.exp_add, add_halves]
    exact (Real.exp_log hx_pos).symm
  have hfloor_le : ((⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt x := by
    rw [h2pow]
    have hsqrt1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx_gt1.le
    have hfl := Nat.floor_le (Real.sqrt_nonneg x)
    push_cast
    linarith
  have h4div_le : 4 / ε ≤ 4 * L := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    dsimp [ε]
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hlog_4div : Real.log (4 / ε) ≤ 2 * L := by
    have h4div_pos : 0 < 4 / ε := by positivity
    have hle1 : Real.log (4 / ε) ≤ Real.log (4 * L) := Real.log_le_log h4div_pos h4div_le
    have h4L : Real.log (4 * L) = 2 * Real.log 2 + Real.log L := by
      rw [Real.log_mul (by norm_num) hL_pos.ne', show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
        Real.log_pow, Nat.cast_ofNat]
    have hlogL : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos hL_pos
    linarith
  have hL_sq : L ^ 2 ≤ 16 * Real.sqrt x := by
    have hquart : L = 4 * Real.log (x ^ (1 / 4 : ℝ)) := by
      dsimp [L]
      rw [Real.log_rpow hx_pos]
      ring
    have hx4_pos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have hlog4 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) :=
      (Real.log_le_sub_one_of_pos hx4_pos).trans (by linarith)
    have hL_le : L ≤ 4 * x ^ (1 / 4 : ℝ) := by linarith
    have hL_nn : 0 ≤ L := hL_pos.le
    calc
      L ^ 2 ≤ (4 * x ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hL_nn hL_le 2
      _ = 16 * (x ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ = 16 * Real.sqrt x := by
          rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hx_pos.le, Real.sqrt_eq_rpow]
          norm_num
  have hprod_log : ((⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1 : ℕ) : ℝ) * Real.log (4 / ε) ≤ 64 * x / L := by
    have h4ε_ge1 : 1 ≤ 4 / ε := by
      have hε_lt2 : ε < 2 := hε_lt1.trans one_lt_two
      rw [le_div_iff₀ hε_pos]
      linarith
    have hlog_nn : 0 ≤ Real.log (4 / ε) := Real.log_nonneg h4ε_ge1
    have hstep1 : ((⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1 : ℕ) : ℝ) * Real.log (4 / ε) ≤
        (2 * Real.sqrt x) * (2 * L) :=
      mul_le_mul hfloor_le hlog_4div hlog_nn (by positivity)
    have hstep2 : (2 * Real.sqrt x) * (2 * L) * L ≤ 64 * x := by
      calc
        (2 * Real.sqrt x) * (2 * L) * L = 4 * Real.sqrt x * L ^ 2 := by ring
        _ ≤ 4 * Real.sqrt x * (16 * Real.sqrt x) :=
            mul_le_mul_of_nonneg_left hL_sq (by positivity)
        _ = 64 * (Real.sqrt x * Real.sqrt x) := by ring
        _ = 64 * x := by rw [Real.mul_self_sqrt hx_pos.le]
    have hstep2' : (2 * Real.sqrt x) * (2 * L) ≤ 64 * x / L := (le_div_iff₀ hL_pos).mpr hstep2
    exact hstep1.trans hstep2'
  have hε_x : ε * x ≤ 2 * x / L := by
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hL_pos]
    nlinarith
  have hLHS_pos : 0 < (4 / ε) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1) * (N : ℝ) ^ ε := by positivity
  have hlog_total : Real.log ((4 / ε) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1) * (N : ℝ) ^ ε) ≤
      (66 / L) * x := by
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hN_pos _).ne',
      Real.log_pow, Real.log_rpow hN_pos]
    have hsum : ((⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1 : ℕ) : ℝ) * Real.log (4 / ε) + ε * x ≤
        64 * x / L + 2 * x / L := add_le_add hprod_log hε_x
    linarith [show 64 * x / L + 2 * x / L = (66 / L) * x by ring]
  conv_rhs => rw [Real.rpow_def_of_pos hN_pos, mul_comm]
  calc
    (4 / ε) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1) * (N : ℝ) ^ ε
      = Real.exp (Real.log ((4 / ε) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1) * (N : ℝ) ^ ε)) :=
        (Real.exp_log hLHS_pos).symm
    _ ≤ Real.exp ((66 / L) * x) := Real.exp_le_exp.mpr hlog_total

/-- Quantitative divisor bound optimization: there exists $C > 0$ such that
$\tau(n) \le n^{C / \log \log n}$ for all integers $n \ge 3$. -/
theorem remark_divisor_loglog :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (n.divisors.card : ℝ) ≤ (n : ℝ) ^ (C / Real.log (Real.log (n : ℝ))) := by
  let N₀ : ℕ := ⌈Real.exp (Real.exp (2 : ℝ))⌉₊ + 3
  let C : ℝ := max 66 (Real.log (Real.log (N₀ : ℝ)))
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog3_gt1 : 1 < Real.log (3 : ℝ) := by
    have h3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h3
  have hlogn_gt1 : 1 < Real.log (n : ℝ) :=
    hlog3_gt1.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hL_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  by_cases hnN₀ : N₀ ≤ n
  · have h66_le : 66 ≤ C := le_max_left _ _
    have hpow_le : (n : ℝ) ^ (66 / Real.log (Real.log (n : ℝ))) ≤
        (n : ℝ) ^ (C / Real.log (Real.log (n : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
        (div_le_div_of_nonneg_right h66_le hL_pos.le)
    let x := Real.log (n : ℝ)
    let L := Real.log x
    let ε := 2 * Real.log 2 / L
    obtain ⟨_, _, _, _, hε_pos, hε_lt1⟩ := loglog_eps_setup hnN₀
    have h2ε_le2 : (2 : ℝ) ^ ε ≤ 2 := by
      calc
        (2 : ℝ) ^ ε ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hε_lt1.le
        _ = 2 := Real.rpow_one 2
    have h2ε_ge : ε / 2 + 1 ≤ (2 : ℝ) ^ ε := half_add_one_le_two_rpow hε_pos.le
    have hbase_le : (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1) ≤ 4 / ε := by
      have hsub_pos : 0 < (2 : ℝ) ^ ε - 1 := by linarith
      rw [div_le_div_iff₀ hsub_pos hε_pos]
      have h1 : (2 : ℝ) ^ ε * ε ≤ 2 * ε := mul_le_mul_of_nonneg_right h2ε_le2 hε_pos.le
      have h2 : 2 * ε ≤ 4 * ((2 : ℝ) ^ ε - 1) := by linarith
      linarith
    have hconst_le : Nat.divisorRpowBoundConst ε ≤ (4 / ε) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1) := by
      rw [Nat.divisorRpowBoundConst_def]
      have hsub_pos : 0 < (2 : ℝ) ^ ε - 1 := by linarith
      exact pow_le_pow_left₀ (div_nonneg (by positivity) hsub_pos.le) hbase_le _
    have htau := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε_pos n
    have hmain := four_div_eps_pow_mul_rpow_le_loglog hnN₀
    calc
      (n.divisors.card : ℝ) ≤ Nat.divisorRpowBoundConst ε * (n : ℝ) ^ ε := htau
      _ ≤ (4 / ε) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1) * (n : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg hn_pos.le ε)
      _ ≤ (n : ℝ) ^ (66 / L) := hmain
      _ ≤ (n : ℝ) ^ (C / Real.log (Real.log (n : ℝ))) := hpow_le
  · have hn_lt : n ≤ N₀ := Nat.le_of_not_ge hnN₀
    have hL_le : Real.log (Real.log (n : ℝ)) ≤ C := by
      have h1 : Real.log (n : ℝ) ≤ Real.log (N₀ : ℝ) :=
        Real.log_le_log hn_pos (by exact_mod_cast hn_lt)
      have h2 : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (N₀ : ℝ)) :=
        Real.log_le_log (by linarith) h1
      exact h2.trans (le_max_right _ _)
    have hexp_ge1 : 1 ≤ C / Real.log (Real.log (n : ℝ)) := (one_le_div hL_pos).mpr hL_le
    have hpow_ge : (n : ℝ) ≤ (n : ℝ) ^ (C / Real.log (Real.log (n : ℝ))) := by
      calc
        (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ (C / Real.log (Real.log (n : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hexp_ge1
    have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd ↦
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
    have htau_le_n : (n.divisors.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    exact htau_le_n.trans hpow_ge

/-- Quantitative fixed-radical optimization: there exists $C > 0$ such that
$|\mathcal{R}(r, N)| \le N^{C / \log \log N}$ for all $r \in \mathbb{N}$ and $N \ge 3$. -/
theorem remark_radical_loglog :
    ∃ C : ℝ, 0 < C ∧ ∀ r N : ℕ, 3 ≤ N →
      ((Nat.fixedRadicalIcc r N).card : ℝ) ≤ (N : ℝ) ^ (C / Real.log (Real.log (N : ℝ))) := by
  let N₀ : ℕ := ⌈Real.exp (Real.exp (2 : ℝ))⌉₊ + 3
  let C : ℝ := max 66 (Real.log (Real.log (N₀ : ℝ)))
  refine ⟨C, by positivity, fun r N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by positivity
  have hlog3_gt1 : 1 < Real.log (3 : ℝ) := by
    have h3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h3
  have hlogN_gt1 : 1 < Real.log (N : ℝ) :=
    hlog3_gt1.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hL_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
  by_cases hNN₀ : N₀ ≤ N
  · have h66_le : 66 ≤ C := le_max_left _ _
    have hpow_le : (N : ℝ) ^ (66 / Real.log (Real.log (N : ℝ))) ≤
        (N : ℝ) ^ (C / Real.log (Real.log (N : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
        (div_le_div_of_nonneg_right h66_le hL_pos.le)
    let x := Real.log (N : ℝ)
    let L := Real.log x
    let ε := 2 * Real.log 2 / L
    obtain ⟨_, _, _, _, hε_pos, hε_lt1⟩ := loglog_eps_setup hNN₀
    have h2ε_ge1 : 1 ≤ 2 / ε := by
      have hε_lt2 : ε < 2 := hε_lt1.trans one_lt_two
      rw [le_div_iff₀ hε_pos]
      linarith
    have hbase_le : max (2 / ε) 1 ≤ 4 / ε := by
      rw [max_eq_left h2ε_ge1]
      exact div_le_div_of_nonneg_right (by norm_num) hε_pos.le
    have hconst_le : radicalRpowBoundConst ε ≤ (4 / ε) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1) := by
      rw [radicalRpowBoundConst_def]
      exact pow_le_pow_left₀ (by positivity) hbase_le _
    have hrad := card_fixedRadicalIcc_le hε_pos r N
    have hmain := four_div_eps_pow_mul_rpow_le_loglog hNN₀
    calc
      ((Nat.fixedRadicalIcc r N).card : ℝ) ≤ radicalRpowBoundConst ε * (N : ℝ) ^ ε := hrad
      _ ≤ (4 / ε) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1) * (N : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_right hconst_le (by positivity)
      _ ≤ (N : ℝ) ^ (66 / L) := hmain
      _ ≤ (N : ℝ) ^ (C / Real.log (Real.log (N : ℝ))) := hpow_le
  · have hN_lt : N ≤ N₀ := Nat.le_of_not_ge hNN₀
    have hL_le : Real.log (Real.log (N : ℝ)) ≤ C := by
      have h1 : Real.log (N : ℝ) ≤ Real.log (N₀ : ℝ) :=
        Real.log_le_log hN_pos (by exact_mod_cast hN_lt)
      have h2 : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (N₀ : ℝ)) :=
        Real.log_le_log (by linarith) h1
      exact h2.trans (le_max_right _ _)
    have hexp_ge1 : 1 ≤ C / Real.log (Real.log (N : ℝ)) := (one_le_div hL_pos).mpr hL_le
    have hpow_ge : (N : ℝ) ≤ (N : ℝ) ^ (C / Real.log (Real.log (N : ℝ))) := by
      calc
        (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (N : ℝ) ^ (C / Real.log (Real.log (N : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hexp_ge1
    have hsub : Nat.fixedRadicalIcc r N ⊆ Finset.Icc 1 N := fun n hn ↦
      Finset.mem_Icc.mpr (Nat.mem_fixedRadicalIcc.mp hn).1
    have hrad_le_N : ((Nat.fixedRadicalIcc r N).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    exact hrad_le_N.trans hpow_ge

end Papers.arxiv_2505_13991

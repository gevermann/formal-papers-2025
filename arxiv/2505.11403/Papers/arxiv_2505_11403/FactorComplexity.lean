module

/- Source paper attribution (adapted work):
Title: Novel Constructions of Words with Strong Avoidance Properties and their
Combinatorial Analysis
Authors: Duaa Abdullah, Jasem Hamoud
Source: arXiv:2505.11403 (v1), https://arxiv.org/abs/2505.11403v1
Copyright: Copyright (c) 2025 Duaa Abdullah, Jasem Hamoud
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2505_11403.TwistedRepetition

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import TauCeti.Data.Nat.Digits

/-!
# Factor Complexity of Cyclic Shift Words

Formalization of Conjecture 2.8 (Factor Complexity of $W_{A, \sigma, a_0}$) of Duaa Abdullah and
Jasem Hamoud, *Novel Constructions of Words with Strong Avoidance Properties and their Combinatorial
Analysis* (`arXiv:2505.11403v1`, Section 2.1).

## Main declarations

* `Papers.arxiv_2505_11403.oneSidedComplexity_cyclicShiftWord_lt`: linear upper bound
  $p(k) < 2 N^2 k$ for all $k \ge 1$.
* `Papers.arxiv_2505_11403.mul_sub_one_le_oneSidedComplexity_succ_sub`,
  `Papers.arxiv_2505_11403.add_mul_sub_one_le_oneSidedComplexity`: right-extension lower bound
  $N (N - 1) \le p(k + 1) - p(k)$ and linear lower bound $N + N (N - 1)(k - 1) \le p(k)$.
* `Papers.arxiv_2505_11403.asymptoticEquiv_oneSidedComplexity_cyclicShiftWord`: asymptotic
  equivalence `InfiniteWord.AsymptoticEquiv (InfiniteWord.oneSidedComplexity W) id` for $N \ge 2$.
* `Papers.arxiv_2505_11403.CyclicShiftComplexityConjecture`: universe-polymorphic `Prop`
  predicate encoding both the asymptotic linearity part and the eventual formula
  $p(k) = (N - 1) k + C_N$.
* `Papers.arxiv_2505_11403.not_exists_real_linear_formula_of_ge_three`,
  `Papers.arxiv_2505_11403.not_exists_linear_formula_of_ge_three`,
  `Papers.arxiv_2505_11403.not_cyclicShiftComplexityConjecture`,
  `Papers.arxiv_2505_11403.erratum_conjecture_formula_fin3_false`: refutation of the
  $(N - 1) k + C_N$ formula over $\mathbb{R}$ and $\mathbb{Z}$ for every $N \ge 3$.
* `Papers.arxiv_2505_11403.oneSidedComplexity_thueMorse_{one,two,three,four,five}`: $N = 2$
  Thue–Morse complexity values $p(1) = 2$, $p(2) = 4$, $p(3) = 6$, $p(4) = 10$, $p(5) = 12$.

## Source correspondence

Corresponds to Section 2.1 of `full_research_paper.tex`
(`arXiv:2505.11403v1`):
* Conjecture 2.8: `Papers.arxiv_2505_11403.CyclicShiftComplexityConjecture`,
  `Papers.arxiv_2505_11403.cyclicShiftComplexityConjecture_iff`,
  `Papers.arxiv_2505_11403.asymptoticEquiv_oneSidedComplexity_cyclicShiftWord`,
  `Papers.arxiv_2505_11403.not_exists_real_linear_formula_of_ge_three`,
  `Papers.arxiv_2505_11403.not_exists_linear_formula_of_ge_three`,
  `Papers.arxiv_2505_11403.not_cyclicShiftComplexityConjecture`,
  `Papers.arxiv_2505_11403.erratum_conjecture_formula_fin3_false`,
  `Papers.arxiv_2505_11403.oneSidedComplexity_thueMorse_one`,
  `Papers.arxiv_2505_11403.oneSidedComplexity_thueMorse_two`,
  `Papers.arxiv_2505_11403.oneSidedComplexity_thueMorse_three`,
  `Papers.arxiv_2505_11403.oneSidedComplexity_thueMorse_four`,
  `Papers.arxiv_2505_11403.oneSidedComplexity_thueMorse_five`.

## Formalization Notes

* Conjecture 2.8 (`full_research_paper.tex`, lines 261–264): claims that for $N \ge 3$ and
  sufficiently large $k$, the factor complexity satisfies $p(k) = (N - 1) k + C_N$ for some
  constant $C_N$. This specific formula is false for every $N \ge 3$ and every constant
  $C_N \in \mathbb{R}$ (or $C_N \in \mathbb{Z}$): every factor of length $k$ ending at $q 2^M$ can
  be extended by all $N$ symbols, forcing $p(k + 1) - p(k) \ge N (N - 1) > N - 1$ for every
  $k \ge 1$ (`not_exists_real_linear_formula_of_ge_three`, `not_exists_linear_formula_of_ge_three`,
  `not_cyclicShiftComplexityConjecture`, `erratum_conjecture_formula_fin3_false`). Meanwhile, the
  qualitative linear growth claim `p ~ id` is true
  (`asymptoticEquiv_oneSidedComplexity_cyclicShiftWord`).
-/

@[expose] public section

namespace Papers.arxiv_2505_11403

section LinearComplexityBounds

private lemma sum_digits_two_pow_mul_add {m q r : ℕ} (hr : r < 2 ^ m) :
    (Nat.digits 2 (2 ^ m * q + r)).sum = (Nat.digits 2 q).sum + (Nat.digits 2 r).sum := by
  induction m generalizing q r with
  | zero =>
    obtain rfl : r = 0 := by simpa using hr
    simp
  | succ m ih =>
    have hq_lt : r / 2 < 2 ^ m := by
      rw [pow_succ] at hr
      omega
    rcases Nat.mod_two_eq_zero_or_one r with hpar | hpar
    · have hr0 : r = 2 * (r / 2) := by omega
      have hsum : 2 ^ (m + 1) * q + r = 2 * (2 ^ m * q + r / 2) := by
        rw [pow_succ', mul_assoc]
        omega
      have h1 : (Nat.digits 2 (2 * (2 ^ m * q + r / 2))).sum =
          (Nat.digits 2 (2 ^ m * q + r / 2)).sum := by
        simpa using Nat.sum_digits_add_mul (b := 2) (j := 0) (by decide) (2 ^ m * q + r / 2)
      have h2 : (Nat.digits 2 (2 * (r / 2))).sum = (Nat.digits 2 (r / 2)).sum := by
        simpa using Nat.sum_digits_add_mul (b := 2) (j := 0) (by decide) (r / 2)
      rw [hsum, h1, ih hq_lt]
      conv_rhs => rw [hr0, h2]
    · have hr1 : r = 2 * (r / 2) + 1 := by omega
      have hsum : 2 ^ (m + 1) * q + r = 1 + 2 * (2 ^ m * q + r / 2) := by
        rw [pow_succ', mul_assoc]
        omega
      have h1 : (Nat.digits 2 (1 + 2 * (2 ^ m * q + r / 2))).sum =
          1 + (Nat.digits 2 (2 ^ m * q + r / 2)).sum :=
        Nat.sum_digits_add_mul (b := 2) (j := 1) (by decide) (2 ^ m * q + r / 2)
      have h2 : (Nat.digits 2 (1 + 2 * (r / 2))).sum = 1 + (Nat.digits 2 (r / 2)).sum :=
        Nat.sum_digits_add_mul (b := 2) (j := 1) (by decide) (r / 2)
      rw [hsum, h1, ih hq_lt]
      conv_rhs => rw [hr1, add_comm (2 * (r / 2)) 1, h2]
      omega

private lemma cyclicShiftWord_two_pow_mul_add {α : Type*} {σ : Equiv.Perm α} (a₀ : α)
    {m q r : ℕ} (hr : r < 2 ^ m) :
    cyclicShiftWord σ a₀ (2 ^ m * q + r) =
      (σ ^ (Nat.digits 2 q).sum) ((σ ^ (Nat.digits 2 r).sum) a₀) := by
  rw [cyclicShiftWord_eq_pow_sum_digits, sum_digits_two_pow_mul_add hr, pow_add,
    Equiv.Perm.mul_apply]

private lemma cyclicShiftWord_two_pow_sub_one (m : ℕ) :
    (Nat.digits 2 (2 ^ m - 1)).sum = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h : 2 ^ (m + 1) - 1 = 1 + 2 * (2 ^ m - 1) := by
      rw [pow_succ']
      omega
    rw [h, Nat.sum_digits_add_mul (b := 2) (j := 1) (by decide), ih]
    omega

private lemma infSlice_cyclicShiftWord_eq_of_block_data {α : Type*} [Fintype α]
    {σ : Equiv.Perm α} {a₀ : α} {m k r₁ r₂ : ℕ} (hk : k ≤ 2 ^ m)
    (hrem : r₁ % 2 ^ m = r₂ % 2 ^ m)
    (hq0 : (Nat.digits 2 (r₁ / 2 ^ m)).sum % Fintype.card α =
      (Nat.digits 2 (r₂ / 2 ^ m)).sum % Fintype.card α)
    (hq1 : (Nat.digits 2 (r₁ / 2 ^ m + 1)).sum % Fintype.card α =
      (Nat.digits 2 (r₂ / 2 ^ m + 1)).sum % Fintype.card α)
    (hσ : σ.IsCycleOn Set.univ) :
    InfiniteWord.infSlice (cyclicShiftWord σ a₀) r₁ k =
      InfiniteWord.infSlice (cyclicShiftWord σ a₀) r₂ k := by
  have ha₀ : a₀ ∈ (Finset.univ : Finset α) := Finset.mem_univ a₀
  have hfin : σ.IsCycleOn (Finset.univ : Finset α) := by simpa using hσ
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  rw [InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice]
  have hj : j < k := by simpa using hj₁
  by_cases hwrap : r₁ % 2 ^ m + j < 2 ^ m
  · have hwrap2 : r₂ % 2 ^ m + j < 2 ^ m := by omega
    have hidx1 : r₁ + j = 2 ^ m * (r₁ / 2 ^ m) + (r₁ % 2 ^ m + j) := by
      have := Nat.div_add_mod r₁ (2 ^ m)
      omega
    have hidx2 : r₂ + j = 2 ^ m * (r₂ / 2 ^ m) + (r₂ % 2 ^ m + j) := by
      have := Nat.div_add_mod r₂ (2 ^ m)
      omega
    rw [hidx1, hidx2, cyclicShiftWord_two_pow_mul_add _ hwrap,
      cyclicShiftWord_two_pow_mul_add _ hwrap2, hrem,
      ← Equiv.Perm.mul_apply, ← pow_add, ← Equiv.Perm.mul_apply, ← pow_add]
    have hmod : (σ ^ ((Nat.digits 2 (r₁ / 2 ^ m)).sum +
          (Nat.digits 2 (r₂ % 2 ^ m + j)).sum)) a₀ =
        (σ ^ ((Nat.digits 2 (r₂ / 2 ^ m)).sum +
          (Nat.digits 2 (r₂ % 2 ^ m + j)).sum)) a₀ ↔
        ((Nat.digits 2 (r₁ / 2 ^ m)).sum + (Nat.digits 2 (r₂ % 2 ^ m + j)).sum) ≡
          ((Nat.digits 2 (r₂ / 2 ^ m)).sum + (Nat.digits 2 (r₂ % 2 ^ m + j)).sum)
            [MOD Fintype.card α] := by
      simpa [Finset.card_univ] using (hfin.pow_apply_eq_pow_apply ha₀)
    exact hmod.mpr (Nat.ModEq.add_right _ hq0)
  · have hge : 2 ^ m ≤ r₁ % 2 ^ m + j := by omega
    have hsub_lt : r₁ % 2 ^ m + j - 2 ^ m < 2 ^ m := by
      have := Nat.mod_lt r₁ (by positivity : 0 < 2 ^ m)
      omega
    have hsub_lt2 : r₂ % 2 ^ m + j - 2 ^ m < 2 ^ m := by omega
    have hidx1 : r₁ + j = 2 ^ m * (r₁ / 2 ^ m + 1) + (r₁ % 2 ^ m + j - 2 ^ m) := by
      have := Nat.div_add_mod r₁ (2 ^ m)
      rw [mul_add, mul_one]
      omega
    have hidx2 : r₂ + j = 2 ^ m * (r₂ / 2 ^ m + 1) + (r₂ % 2 ^ m + j - 2 ^ m) := by
      have := Nat.div_add_mod r₂ (2 ^ m)
      rw [mul_add, mul_one]
      omega
    rw [hidx1, hidx2, cyclicShiftWord_two_pow_mul_add _ hsub_lt,
      cyclicShiftWord_two_pow_mul_add _ hsub_lt2, hrem,
      ← Equiv.Perm.mul_apply, ← pow_add, ← Equiv.Perm.mul_apply, ← pow_add]
    have hmod : (σ ^ ((Nat.digits 2 (r₁ / 2 ^ m + 1)).sum +
          (Nat.digits 2 (r₂ % 2 ^ m + j - 2 ^ m)).sum)) a₀ =
        (σ ^ ((Nat.digits 2 (r₂ / 2 ^ m + 1)).sum +
          (Nat.digits 2 (r₂ % 2 ^ m + j - 2 ^ m)).sum)) a₀ ↔
        ((Nat.digits 2 (r₁ / 2 ^ m + 1)).sum + (Nat.digits 2 (r₂ % 2 ^ m + j - 2 ^ m)).sum) ≡
          ((Nat.digits 2 (r₂ / 2 ^ m + 1)).sum + (Nat.digits 2 (r₂ % 2 ^ m + j - 2 ^ m)).sum)
            [MOD Fintype.card α] := by
      simpa [Finset.card_univ] using (hfin.pow_apply_eq_pow_apply ha₀)
    exact hmod.mpr (Nat.ModEq.add_right _ hq1)

/-- Linear upper bound on factor complexity of `cyclicShiftWord σ a₀`: for every finite alphabet `α`
of cardinality `N` and single-cycle permutation `σ`, `p(k) < 2 * N ^ 2 * k` for all `k ≥ 1`. -/
theorem oneSidedComplexity_cyclicShiftWord_lt {α : Type*} [Fintype α]
    {σ : Equiv.Perm α} (hσ : σ.IsCycleOn Set.univ) (a₀ : α) {k : ℕ} (hk : 1 ≤ k) :
    InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀) k <
      2 * (Fintype.card α) ^ 2 * k := by
  have hcard_pos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a₀⟩
  let m : ℕ := Nat.clog 2 k
  have hk_le : k ≤ 2 ^ m := Nat.le_pow_clog (by decide) k
  have hpow_lt : 2 ^ m < 2 * k := by
    by_cases hk1 : k = 1
    · subst hk1
      simp [m]
    · have hm_pos : 0 < m := Nat.clog_pos (by decide) (by omega)
      have hm1 : 2 ^ (m - 1) < k := by
        simpa [Nat.sub_add_cancel hm_pos] using (Nat.lt_clog_iff_pow_lt (by decide)).mp
          (Nat.sub_lt hm_pos Nat.zero_lt_one)
      rw [show 2 ^ m = 2 * 2 ^ (m - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hm_pos]]
      omega
  let key : ℕ → Fin (2 ^ m) × Fin (Fintype.card α) × Fin (Fintype.card α) :=
    fun r ↦
      (⟨r % 2 ^ m, Nat.mod_lt r (by positivity)⟩,
       ⟨(Nat.digits 2 (r / 2 ^ m)).sum % Fintype.card α, Nat.mod_lt _ hcard_pos⟩,
       ⟨(Nat.digits 2 (r / 2 ^ m + 1)).sum % Fintype.card α, Nat.mod_lt _ hcard_pos⟩)
  classical
  let idxOf : Fin (2 ^ m) × Fin (Fintype.card α) × Fin (Fintype.card α) → ℕ :=
    fun p ↦ if h : ∃ r : ℕ, key r = p then Nat.find h else 0
  let decode : Fin (2 ^ m) × Fin (Fintype.card α) × Fin (Fintype.card α) → List α :=
    fun p ↦ InfiniteWord.infSlice (cyclicShiftWord σ a₀) (idxOf p) k
  have hsub : InfiniteWord.oneSidedLanguageOfLength (cyclicShiftWord σ a₀) k ⊆
      Set.range decode := by
    rintro u ⟨r, rfl⟩
    refine ⟨key r, ?_⟩
    have hkey : key (idxOf (key r)) = key r := by
      dsimp [idxOf]
      split_ifs
      · exact Nat.find_spec ‹∃ r' : ℕ, key r' = key r›
      · next hneg => exact False.elim (hneg ⟨r, rfl⟩)
    have hrem : idxOf (key r) % 2 ^ m = r % 2 ^ m := congrArg (fun x ↦ x.1.1) hkey
    have hq0 : (Nat.digits 2 (idxOf (key r) / 2 ^ m)).sum % Fintype.card α =
        (Nat.digits 2 (r / 2 ^ m)).sum % Fintype.card α := congrArg (fun x ↦ x.2.1.1) hkey
    have hq1 : (Nat.digits 2 (idxOf (key r) / 2 ^ m + 1)).sum % Fintype.card α =
        (Nat.digits 2 (r / 2 ^ m + 1)).sum % Fintype.card α := congrArg (fun x ↦ x.2.2.1) hkey
    exact infSlice_cyclicShiftWord_eq_of_block_data hk_le hrem hq0 hq1 hσ
  have hncard :
      InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀) k ≤ 2 ^ m * (Fintype.card α) ^ 2 := by
    rw [InfiniteWord.oneSidedComplexity_def]
    calc (InfiniteWord.oneSidedLanguageOfLength (cyclicShiftWord σ a₀) k).ncard
        ≤ (Set.range decode).ncard := Set.ncard_le_ncard hsub (Set.finite_range _)
      _ ≤ Fintype.card (Fin (2 ^ m) × Fin (Fintype.card α) × Fin (Fintype.card α)) := by
            rw [← Set.image_univ]
            exact (Set.ncard_image_le Set.finite_univ).trans_eq (by
              rw [Set.ncard_univ, Nat.card_eq_fintype_card])
      _ = 2 ^ m * (Fintype.card α) ^ 2 := by
            simp only [Fintype.card_prod, Fintype.card_fin]
            ring
  have hlt_rhs : 2 ^ m * (Fintype.card α) ^ 2 < 2 * (Fintype.card α) ^ 2 * k := by
    have hpos : 0 < (Fintype.card α) ^ 2 := sq_pos_of_pos hcard_pos
    calc 2 ^ m * (Fintype.card α) ^ 2
        < (2 * k) * (Fintype.card α) ^ 2 := Nat.mul_lt_mul_of_pos_right hpow_lt hpos
      _ = 2 * (Fintype.card α) ^ 2 * k := by ring
  exact hncard.trans_lt hlt_rhs

private lemma exists_digits_pair_modEq {N : ℕ} (hN : 1 ≤ N) (a b : ℕ) :
    ∃ q : ℕ, 1 ≤ q ∧
      (Nat.digits 2 (q - 1)).sum ≡ a [MOD N] ∧
      (Nat.digits 2 q).sum ≡ b [MOD N] := by
  let v : ℕ := (N + a % N + 1 - b % N) % N
  have hv_lt : v < N := Nat.mod_lt _ hN
  let r : ℕ := (N + a % N - v) % N
  let q : ℕ := (2 ^ (r + 1) - 1) * 2 ^ v
  have hq_pos : 1 ≤ q := Nat.mul_pos (Nat.sub_pos_of_lt (by
    have := Nat.one_le_two_pow (n := r)
    rw [pow_succ']
    omega)) (Nat.one_le_two_pow)
  have hq_sub : q - 1 = 2 ^ v * (2 ^ (r + 1) - 2) + (2 ^ v - 1) := by
    have h2 : 2 ≤ 2 ^ (r + 1) := by
      rw [pow_succ']
      have := Nat.one_le_two_pow (n := r)
      omega
    have hv1 : 1 ≤ 2 ^ v := Nat.one_le_two_pow
    dsimp [q]
    rw [show 2 ^ (r + 1) - 1 = (2 ^ (r + 1) - 2) + 1 by omega, add_mul, one_mul,
      Nat.mul_comm (2 ^ (r + 1) - 2) (2 ^ v)]
    omega
  have hsum_q : (Nat.digits 2 q).sum = r + 1 := by
    have hzero : (Nat.digits 2 0).sum = 0 := by simp
    rw [show q = 2 ^ v * (2 ^ (r + 1) - 1) + 0 by ring,
      sum_digits_two_pow_mul_add (Nat.one_le_two_pow), hzero, add_zero,
      cyclicShiftWord_two_pow_sub_one]
  have hsum_pred : (Nat.digits 2 (q - 1)).sum = r + v := by
    have hlt_pow : 2 ^ v - 1 < 2 ^ v := by
      have := Nat.one_le_two_pow (n := v)
      omega
    rw [hq_sub, sum_digits_two_pow_mul_add hlt_pow, cyclicShiftWord_two_pow_sub_one]
    have hsub2 : 2 ^ (r + 1) - 2 = 2 * (2 ^ r - 1) := by
      rw [pow_succ']
      have := Nat.one_le_two_pow (n := r)
      omega
    rw [hsub2, show (Nat.digits 2 (2 * (2 ^ r - 1))).sum = (Nat.digits 2 (2 ^ r - 1)).sum by
      simpa using Nat.sum_digits_add_mul (b := 2) (j := 0) (by decide) (2 ^ r - 1),
      cyclicShiftWord_two_pow_sub_one]
  refine ⟨q, hq_pos, ?_, ?_⟩
  · rw [Nat.ModEq, hsum_pred]
    dsimp [r]
    have hv_le : v ≤ N + a % N := by omega
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel hv_le,
      Nat.add_mod_left, Nat.mod_mod]
  · rw [Nat.ModEq, hsum_q]
    dsimp [r, v]
    have hv_lt' : (N + a % N + 1 - b % N) % N < N := Nat.mod_lt _ hN
    have hbmod : b % N < N := Nat.mod_lt _ hN
    have hv_le : (N + a % N + 1 - b % N) % N ≤ N + a % N := by omega
    have h1 : ((N + a % N - (N + a % N + 1 - b % N) % N) % N + 1) % N =
        ((N + a % N - (N + a % N + 1 - b % N) % N) + 1) % N :=
      Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
    have hq_div : N + a % N + 1 - b % N =
        N * ((N + a % N + 1 - b % N) / N) + (N + a % N + 1 - b % N) % N :=
      (Nat.div_add_mod _ _).symm
    have hmod_sub : (N + a % N + 1 - (N + a % N + 1 - b % N) % N) % N = b % N := by
      have heq : N + a % N + 1 - (N + a % N + 1 - b % N) % N =
          b % N + N * ((N + a % N + 1 - b % N) / N) := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbmod]
    rw [show (N + a % N - (N + a % N + 1 - b % N) % N) + 1 =
        N + a % N + 1 - (N + a % N + 1 - b % N) % N by omega, hmod_sub] at h1
    exact h1

/-- Every factor of length `k` over `α` appearing at `q * 2 ^ M` has its last letter determined
by `(q - 1)` and its next letter at `q * 2 ^ M` determined independently by `q`, yielding
`N * (N - 1) ≤ p(k + 1) - p(k)` for every `k ≥ 1`. -/
theorem mul_sub_one_le_oneSidedComplexity_succ_sub {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α) {σ : Equiv.Perm α} (hσ : σ.IsCycleOn Set.univ) (a₀ : α)
    {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card α * (Fintype.card α - 1) ≤
      InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀) (k + 1) -
        InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀) k := by
  let N := Fintype.card α
  have hN1 : 1 ≤ N := by omega
  let M : ℕ := k + 1
  have hk_lt : k < 2 ^ M := lt_of_lt_of_le (Nat.lt_succ_self k) Nat.lt_two_pow_self.le
  have ha₀ : a₀ ∈ (Finset.univ : Finset α) := Finset.mem_univ a₀
  have hfin : σ.IsCycleOn (Finset.univ : Finset α) := by simpa using hσ
  have hpair : ∀ (i j : Fin N), ∃ q : ℕ, 1 ≤ q ∧
      cyclicShiftWord σ a₀ (q * 2 ^ M - 1) = (σ ^ (i : ℕ)) a₀ ∧
      cyclicShiftWord σ a₀ (q * 2 ^ M) = (σ ^ (j : ℕ)) a₀ := by
    intro i j
    let aTarget : ℕ := (N + (i : ℕ) - (M % N)) % N
    obtain ⟨q, hq1, hq_pred, hq_curr⟩ := exists_digits_pair_modEq hN1 aTarget j
    refine ⟨q, hq1, ?_, ?_⟩
    · have hidx : q * 2 ^ M - 1 = 2 ^ M * (q - 1) + (2 ^ M - 1) := by
        have : q * 2 ^ M = 2 ^ M * (q - 1) + 2 ^ M := by
          rw [Nat.mul_sub_left_distrib, mul_one, mul_comm q (2 ^ M)]
          have : 2 ^ M ≤ 2 ^ M * q := Nat.le_mul_of_pos_right _ hq1
          omega
        have : 1 ≤ 2 ^ M := Nat.one_le_two_pow
        omega
      have hrem_lt : 2 ^ M - 1 < 2 ^ M := by
        have : 1 ≤ 2 ^ M := Nat.one_le_two_pow
        omega
      rw [hidx, cyclicShiftWord_two_pow_mul_add _ hrem_lt, ← Equiv.Perm.mul_apply, ← pow_add,
        cyclicShiftWord_two_pow_sub_one]
      have hpow_pred : ((Nat.digits 2 (q - 1)).sum + M) % N = (i : ℕ) % N := by
        have h1 : (Nat.digits 2 (q - 1)).sum + M ≡ aTarget + M [MOD N] :=
          Nat.ModEq.add_right M hq_pred
        have h2 : (aTarget + M) % N = (i : ℕ) % N := by
          dsimp [aTarget]
          have hle : M % N ≤ N + (i : ℕ) := (Nat.mod_lt M hN1).le.trans (Nat.le_add_right N _)
          have hdiv : M = N * (M / N) + M % N := (Nat.div_add_mod M N).symm
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show N + (i : ℕ) - M % N + M =
              (N + (i : ℕ) - M % N + M % N) + N * (M / N) by omega,
            Nat.add_mul_mod_self_left, Nat.sub_add_cancel hle, Nat.add_mod_left]
        rw [Nat.ModEq] at h1
        omega
      have hmod : (σ ^ ((Nat.digits 2 (q - 1)).sum + M)) a₀ = (σ ^ (i : ℕ)) a₀ ↔
          ((Nat.digits 2 (q - 1)).sum + M) ≡ (i : ℕ) [MOD N] := by
        simpa [Finset.card_univ] using (hfin.pow_apply_eq_pow_apply ha₀)
      exact hmod.mpr hpow_pred
    · have hidx : q * 2 ^ M = 2 ^ M * q + 0 := by ring
      rw [hidx, cyclicShiftWord_two_pow_mul_add _ (by positivity : 0 < 2 ^ M)]
      simp only [Nat.digits_zero, List.sum_nil, pow_zero, Equiv.Perm.coe_one, id_eq]
      have hmod : (σ ^ (Nat.digits 2 q).sum) a₀ = (σ ^ (j : ℕ)) a₀ ↔
          (Nat.digits 2 q).sum ≡ (j : ℕ) [MOD N] := by
        simpa [Finset.card_univ] using (hfin.pow_apply_eq_pow_apply ha₀)
      exact hmod.mpr hq_curr
  classical
  let witnessPos : Fin N × Fin N → ℕ := fun p ↦
    Nat.find (hpair p.1 p.2) * 2 ^ M - k
  let witnessWord : Fin N × Fin N → List α := fun p ↦
    InfiniteWord.infSlice (cyclicShiftWord σ a₀) (witnessPos p) (k + 1)
  have hwitness_inj : Function.Injective witnessWord := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    have hq₁ := Nat.find_spec (hpair i₁ j₁)
    have hq₂ := Nat.find_spec (hpair i₂ j₂)
    have hq₁_pos : k ≤ Nat.find (hpair i₁ j₁) * 2 ^ M := by nlinarith [hq₁.1]
    have hq₂_pos : k ≤ Nat.find (hpair i₂ j₂) * 2 ^ M := by nlinarith [hq₂.1]
    have hlen_w : ∀ p, (witnessWord p).length = k + 1 := fun p ↦
      InfiniteWord.length_infSlice _ _ _
    have hlast : (witnessWord (i₁, j₁))[k - 1]'(by rw [hlen_w]; omega) =
        (witnessWord (i₂, j₂))[k - 1]'(by rw [hlen_w]; omega) := by
      have := congrArg (fun l : List α ↦ l[k - 1]?) heq
      rw [List.getElem?_eq_getElem (by rw [hlen_w]; omega),
        List.getElem?_eq_getElem (by rw [hlen_w]; omega)] at this
      exact Option.some.inj this
    have hnext : (witnessWord (i₁, j₁))[k]'(by rw [hlen_w]; omega) =
        (witnessWord (i₂, j₂))[k]'(by rw [hlen_w]; omega) := by
      have := congrArg (fun l : List α ↦ l[k]?) heq
      rw [List.getElem?_eq_getElem (by rw [hlen_w]; omega),
        List.getElem?_eq_getElem (by rw [hlen_w]; omega)] at this
      exact Option.some.inj this
    simp only [witnessWord, InfiniteWord.getElem_infSlice, witnessPos] at hlast hnext
    rw [show Nat.find (hpair i₁ j₁) * 2 ^ M - k + (k - 1) =
        Nat.find (hpair i₁ j₁) * 2 ^ M - 1 by omega,
      show Nat.find (hpair i₂ j₂) * 2 ^ M - k + (k - 1) =
        Nat.find (hpair i₂ j₂) * 2 ^ M - 1 by omega] at hlast
    rw [show Nat.find (hpair i₁ j₁) * 2 ^ M - k + k =
        Nat.find (hpair i₁ j₁) * 2 ^ M by omega,
      show Nat.find (hpair i₂ j₂) * 2 ^ M - k + k =
        Nat.find (hpair i₂ j₂) * 2 ^ M by omega] at hnext
    rw [hq₁.2.1, hq₂.2.1] at hlast
    rw [hq₁.2.2, hq₂.2.2] at hnext
    have hi_mod := (hfin.pow_apply_eq_pow_apply ha₀).mp hlast
    have hj_mod := (hfin.pow_apply_eq_pow_apply ha₀).mp hnext
    rw [Finset.card_univ] at hi_mod hj_mod
    have hi_eq : i₁ = i₂ := Fin.ext (hi_mod.eq_of_lt_of_lt i₁.isLt i₂.isLt)
    have hj_eq : j₁ = j₂ := Fin.ext (hj_mod.eq_of_lt_of_lt j₁.isLt j₂.isLt)
    exact Prod.ext hi_eq hj_eq
  let L0 : Set (List α) :=
    Set.range witnessWord
  let Lrest : Set (List α) :=
    InfiniteWord.oneSidedLanguageOfLength (cyclicShiftWord σ a₀) (k + 1) \ L0
  have hL0_sub : L0 ⊆ InfiniteWord.oneSidedLanguageOfLength (cyclicShiftWord σ a₀) (k + 1) := by
    rintro u ⟨p, rfl⟩
    exact ⟨witnessPos p, rfl⟩
  have hfin_k1 :
      (InfiniteWord.oneSidedLanguageOfLength (cyclicShiftWord σ a₀) (k + 1)).Finite :=
    InfiniteWord.oneSidedLanguageOfLength_finite _ _
  have hfin_L0 : L0.Finite := Set.finite_range _
  have hfin_Lrest : Lrest.Finite := hfin_k1.sdiff
  have hcard_L0 : L0.ncard = N * N := by
    rw [show L0 = Set.range witnessWord from rfl, ← Set.image_univ,
      Set.InjOn.ncard_image (hwitness_inj.injOn), Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin]
  have hpartition :
      InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀) (k + 1) = L0.ncard + Lrest.ncard := by
    rw [InfiniteWord.oneSidedComplexity_def, ← Set.ncard_union_eq
      disjoint_sdiff_self_right hfin_L0 hfin_Lrest, Set.union_sdiff_cancel hL0_sub]
  let Lk : Set (List α) :=
    InfiniteWord.oneSidedLanguageOfLength (cyclicShiftWord σ a₀) k
  let LkWord : Fin N → List α := fun i ↦
    InfiniteWord.infSlice (cyclicShiftWord σ a₀) (witnessPos (i, ⟨0, hN1⟩)) k
  let Lk0 : Set (List α) := Set.range LkWord
  have hLk0_sub : Lk0 ⊆ Lk := by
    rintro u ⟨i, rfl⟩
    exact ⟨witnessPos (i, ⟨0, hN1⟩), rfl⟩
  have hLk0_inj : Function.Injective LkWord := by
    intro i₁ i₂ heq
    have hq₁ := Nat.find_spec (hpair i₁ ⟨0, hN1⟩)
    have hq₂ := Nat.find_spec (hpair i₂ ⟨0, hN1⟩)
    have hq₁_pos : k ≤ Nat.find (hpair i₁ ⟨0, hN1⟩) * 2 ^ M := by nlinarith [hq₁.1]
    have hq₂_pos : k ≤ Nat.find (hpair i₂ ⟨0, hN1⟩) * 2 ^ M := by nlinarith [hq₂.1]
    have hlen_l : ∀ i, (LkWord i).length = k := fun i ↦ InfiniteWord.length_infSlice _ _ _
    have hlast : (LkWord i₁)[k - 1]'(by rw [hlen_l]; omega) =
        (LkWord i₂)[k - 1]'(by rw [hlen_l]; omega) := by
      have := congrArg (fun l : List α ↦ l[k - 1]?) heq
      rw [List.getElem?_eq_getElem (by rw [hlen_l]; omega),
        List.getElem?_eq_getElem (by rw [hlen_l]; omega)] at this
      exact Option.some.inj this
    simp only [LkWord, InfiniteWord.getElem_infSlice, witnessPos] at hlast
    rw [show Nat.find (hpair i₁ ⟨0, hN1⟩) * 2 ^ M - k + (k - 1) =
        Nat.find (hpair i₁ ⟨0, hN1⟩) * 2 ^ M - 1 by omega,
      show Nat.find (hpair i₂ ⟨0, hN1⟩) * 2 ^ M - k + (k - 1) =
        Nat.find (hpair i₂ ⟨0, hN1⟩) * 2 ^ M - 1 by omega] at hlast
    rw [hq₁.2.1, hq₂.2.1] at hlast
    have hi_mod := (hfin.pow_apply_eq_pow_apply ha₀).mp hlast
    rw [Finset.card_univ] at hi_mod
    exact Fin.ext (hi_mod.eq_of_lt_of_lt i₁.isLt i₂.isLt)
  have hcard_Lk0 : Lk0.ncard = N := by
    rw [show Lk0 = Set.range LkWord from rfl, ← Set.image_univ,
      Set.InjOn.ncard_image (hLk0_inj.injOn), Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have htake_L0 : List.take k '' L0 ⊆ Lk0 := by
    have hidx_form : ∀ p : Fin N × Fin N, ∀ t < k,
        witnessPos p + t =
          2 ^ M * (Nat.find (hpair p.1 p.2) - 1) + (2 ^ M - 1 - (k - 1 - t)) := by
      intro p t ht
      have hq := (Nat.find_spec (hpair p.1 p.2)).1
      have hk_le : k ≤ Nat.find (hpair p.1 p.2) * 2 ^ M := by nlinarith
      have hmul : Nat.find (hpair p.1 p.2) * 2 ^ M =
          2 ^ M * (Nat.find (hpair p.1 p.2) - 1) + 2 ^ M := by
        rw [Nat.mul_sub_left_distrib, mul_one, mul_comm _ (2 ^ M)]
        have : 2 ^ M ≤ 2 ^ M * Nat.find (hpair p.1 p.2) := Nat.le_mul_of_pos_right _ hq
        omega
      dsimp [witnessPos]
      omega
    have hlast_form : ∀ p : Fin N × Fin N,
        (σ ^ ((Nat.digits 2 (Nat.find (hpair p.1 p.2) - 1)).sum + M)) a₀ =
          (σ ^ (p.1 : ℕ)) a₀ := by
      intro p
      have hq := Nat.find_spec (hpair p.1 p.2)
      have hl := hq.2.1
      have hidx_l : Nat.find (hpair p.1 p.2) * 2 ^ M - 1 =
          2 ^ M * (Nat.find (hpair p.1 p.2) - 1) + (2 ^ M - 1) := by
        have : Nat.find (hpair p.1 p.2) * 2 ^ M =
            2 ^ M * (Nat.find (hpair p.1 p.2) - 1) + 2 ^ M := by
          rw [Nat.mul_sub_left_distrib, mul_one, mul_comm _ (2 ^ M)]
          have : 2 ^ M ≤ 2 ^ M * Nat.find (hpair p.1 p.2) := Nat.le_mul_of_pos_right _ hq.1
          omega
        have : 1 ≤ 2 ^ M := Nat.one_le_two_pow
        omega
      rw [hidx_l, cyclicShiftWord_two_pow_mul_add _ (by
        have : 1 ≤ 2 ^ M := Nat.one_le_two_pow; omega),
        ← Equiv.Perm.mul_apply, ← pow_add, cyclicShiftWord_two_pow_sub_one] at hl
      exact hl
    rintro u ⟨w, ⟨⟨i, j⟩, rfl⟩, rfl⟩
    refine ⟨i, ?_⟩
    dsimp [witnessWord, LkWord]
    rw [InfiniteWord.infSlice_take, Nat.min_eq_left (Nat.le_succ k)]
    refine List.ext_getElem (by simp) fun t ht₁ ht₂ ↦ ?_
    rw [InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice]
    have ht : t < k := by simpa using ht₁
    have hrem_lt : 2 ^ M - 1 - (k - 1 - t) < 2 ^ M := by
      have : 1 ≤ 2 ^ M := Nat.one_le_two_pow
      omega
    rw [hidx_form (i, j) t ht, hidx_form (i, ⟨0, hN1⟩) t ht,
      cyclicShiftWord_two_pow_mul_add _ hrem_lt,
      cyclicShiftWord_two_pow_mul_add _ hrem_lt, ← Equiv.Perm.mul_apply, ← pow_add,
      ← Equiv.Perm.mul_apply, ← pow_add]
    have hcongr_last :
        (Nat.digits 2 (Nat.find (hpair i j) - 1)).sum + M ≡
          (Nat.digits 2 (Nat.find (hpair i ⟨0, hN1⟩) - 1)).sum + M [MOD N] := by
      have hm1 := (hfin.pow_apply_eq_pow_apply ha₀).mp
        ((hlast_form (i, j)).trans (hlast_form (i, ⟨0, hN1⟩)).symm)
      simpa [Finset.card_univ] using hm1
    have hcongr_q :
        (Nat.digits 2 (Nat.find (hpair i j) - 1)).sum ≡
          (Nat.digits 2 (Nat.find (hpair i ⟨0, hN1⟩) - 1)).sum [MOD N] :=
      Nat.ModEq.add_right_cancel' M hcongr_last
    generalize Nat.find (hpair i j) = q1 at hcongr_q ⊢
    generalize Nat.find (hpair i ⟨0, hN1⟩) = q2 at hcongr_q ⊢
    have hmod : (σ ^ ((Nat.digits 2 (q1 - 1)).sum +
          (Nat.digits 2 (2 ^ M - 1 - (k - 1 - t))).sum)) a₀ =
        (σ ^ ((Nat.digits 2 (q2 - 1)).sum +
          (Nat.digits 2 (2 ^ M - 1 - (k - 1 - t))).sum)) a₀ ↔
        ((Nat.digits 2 (q1 - 1)).sum +
            (Nat.digits 2 (2 ^ M - 1 - (k - 1 - t))).sum) ≡
          ((Nat.digits 2 (q2 - 1)).sum +
            (Nat.digits 2 (2 ^ M - 1 - (k - 1 - t))).sum) [MOD N] := by
      simpa [Finset.card_univ] using (hfin.pow_apply_eq_pow_apply ha₀)
    exact (hmod.mpr (Nat.ModEq.add_right _ hcongr_q)).symm
  have htake_full :
      List.take k '' InfiniteWord.oneSidedLanguageOfLength (cyclicShiftWord σ a₀) (k + 1) = Lk := by
    ext u
    refine ⟨fun ⟨_, ⟨r, rfl⟩, h⟩ ↦ ⟨r, by
        rw [← h, InfiniteWord.infSlice_take, Nat.min_eq_left (Nat.le_succ k)]⟩,
      fun ⟨r, hr⟩ ↦ ⟨InfiniteWord.infSlice (cyclicShiftWord σ a₀) r (k + 1), ⟨r, rfl⟩, by
        rw [InfiniteWord.infSlice_take, Nat.min_eq_left (Nat.le_succ k), hr]⟩⟩
  have hLk_diff_sub : Lk \ Lk0 ⊆ List.take k '' Lrest := by
    rintro u ⟨hu_Lk, hu_not⟩
    have hu_img :
        u ∈ List.take k ''
          InfiniteWord.oneSidedLanguageOfLength (cyclicShiftWord σ a₀) (k + 1) := by
      rwa [htake_full]
    rcases hu_img with ⟨w, hw_mem, hw_take⟩
    refine ⟨w, ⟨hw_mem, ?_⟩, hw_take⟩
    intro hw_L0
    exact hu_not (htake_L0 ⟨w, hw_L0, hw_take⟩)
  have hLk_diff_le : (Lk \ Lk0).ncard ≤ Lrest.ncard := by
    calc (Lk \ Lk0).ncard
        ≤ (List.take k '' Lrest).ncard := Set.ncard_le_ncard hLk_diff_sub (hfin_Lrest.image _)
      _ ≤ Lrest.ncard := Set.ncard_image_le hfin_Lrest
  have hfin_Lk : Lk.Finite := InfiniteWord.oneSidedLanguageOfLength_finite _ _
  have hfin_Lk0 : Lk0.Finite := Set.finite_range _
  have hLk_eq : InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀) k =
      Lk0.ncard + (Lk \ Lk0).ncard := by
    rw [InfiniteWord.oneSidedComplexity_def, ← Set.ncard_union_eq
      disjoint_sdiff_self_right hfin_Lk0 hfin_Lk.sdiff, Set.union_sdiff_cancel hLk0_sub]
  rw [hpartition, hLk_eq, hcard_L0, hcard_Lk0]
  have hmul_eq : N * (N - 1) = N * N - N := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  rw [hmul_eq]
  have hN_sq : N ≤ N * N := Nat.le_mul_self N
  omega

/-- Linear lower bound on the factor complexity of `cyclicShiftWord σ a₀`: for `N ≥ 2` and `k ≥ 1`,
`N + N * (N - 1) * (k - 1) ≤ p(k)`. -/
theorem add_mul_sub_one_le_oneSidedComplexity {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α) {σ : Equiv.Perm α} (hσ : σ.IsCycleOn Set.univ) (a₀ : α)
    {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card α + Fintype.card α * (Fintype.card α - 1) * (k - 1) ≤
      InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀) k := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, mul_zero, add_zero]
    let f : Fin (Fintype.card α) → List α := fun i ↦ [((σ ^ (i : ℕ)) a₀)]
    have hinj : Function.Injective f := by
      intro i₁ i₂ heq
      have h1 : (σ ^ (i₁ : ℕ)) a₀ = (σ ^ (i₂ : ℕ)) a₀ := List.singleton_inj.mp heq
      have ha₀ : a₀ ∈ (Finset.univ : Finset α) := Finset.mem_univ a₀
      have hfin : σ.IsCycleOn (Finset.univ : Finset α) := by simpa using hσ
      have hmod := (hfin.pow_apply_eq_pow_apply ha₀).mp h1
      rw [Finset.card_univ] at hmod
      exact Fin.ext (hmod.eq_of_lt_of_lt i₁.isLt i₂.isLt)
    have hsub : Set.range f ⊆ InfiniteWord.oneSidedLanguageOfLength (cyclicShiftWord σ a₀) 1 := by
      rintro u ⟨i, rfl⟩
      have hpow2 : ∀ t : ℕ, ∃ r : ℕ, (Nat.digits 2 r).sum = t := fun t ↦
        ⟨2 ^ t - 1, cyclicShiftWord_two_pow_sub_one t⟩
      obtain ⟨r, hr⟩ := hpow2 (i : ℕ)
      refine ⟨r, ?_⟩
      rw [InfiniteWord.infSlice_one, cyclicShiftWord_eq_pow_sum_digits, hr]
    rw [InfiniteWord.oneSidedComplexity_def]
    calc Fintype.card α
        = (Set.range f).ncard := by
            rw [← Set.image_univ, Set.InjOn.ncard_image hinj.injOn,
              Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      _ ≤ (InfiniteWord.oneSidedLanguageOfLength (cyclicShiftWord σ a₀) 1).ncard :=
            Set.ncard_le_ncard hsub (InfiniteWord.oneSidedLanguageOfLength_finite _ _)
  | succ k hk ih =>
    have hstep := mul_sub_one_le_oneSidedComplexity_succ_sub hcard hσ a₀ hk
    have hmono :
        InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀) k ≤
          InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀) (k + 1) :=
      InfiniteWord.oneSidedComplexity_mono _ (Nat.le_succ k)
    have hrew : (k + 1) - 1 = (k - 1) + 1 := by omega
    rw [hrew, mul_add, mul_one]
    omega

/-- Qualitative linear factor complexity: for every finite alphabet `α` with `2 ≤ Fintype.card α`
and single-cycle permutation `σ`, the factor complexity of `cyclicShiftWord σ a₀` is
asymptotically equivalent (`InfiniteWord.AsymptoticEquiv`) to `id`. -/
theorem asymptoticEquiv_oneSidedComplexity_cyclicShiftWord {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α) {σ : Equiv.Perm α} (hσ : σ.IsCycleOn Set.univ) (a₀ : α) :
    InfiniteWord.AsymptoticEquiv (InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀)) id := by
  refine ⟨⟨2 * (Fintype.card α) ^ 2, 1, by positivity, Nat.zero_lt_one, ?_⟩,
    ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one, ?_⟩⟩
  · refine Filter.eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩
    simpa only [one_mul, id_eq] using (oneSidedComplexity_cyclicShiftWord_lt hσ a₀ hk).le
  · refine Filter.eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩
    have hlb := add_mul_sub_one_le_oneSidedComplexity hcard hσ a₀ hk
    have h2 : 1 ≤ Fintype.card α * (Fintype.card α - 1) := by
      have : 1 ≤ Fintype.card α - 1 := by omega
      nlinarith
    have h3 : 1 * (k - 1) ≤ Fintype.card α * (Fintype.card α - 1) * (k - 1) :=
      Nat.mul_le_mul_right (k - 1) h2
    have hle : k ≤ Fintype.card α + Fintype.card α * (Fintype.card α - 1) * (k - 1) := by
      omega
    simpa only [one_mul, id_eq] using hle.trans hlb

end LinearComplexityBounds

section ConjectureAndThueMorse

universe u

/-- Universe-polymorphic predicate asserting that for every finite alphabet `α : Type u` with
`3 ≤ Fintype.card α`, single-cycle permutation `σ` (`σ.IsCycleOn Set.univ`), and initial letter
`a₀ : α`, the factor complexity `p(k)` of `cyclicShiftWord σ a₀` is asymptotically equivalent to
`id` and eventually equals `(Fintype.card α - 1) * k + C` for some integer constant `C : ℤ`. -/
def CyclicShiftComplexityConjecture : Prop :=
  ∀ (α : Type u) [Fintype α], 3 ≤ Fintype.card α →
    ∀ (σ : Equiv.Perm α), σ.IsCycleOn Set.univ → ∀ a₀ : α,
      InfiniteWord.AsymptoticEquiv (InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀)) id ∧
        ∃ (C : ℤ) (K : ℕ), ∀ k : ℕ, K ≤ k →
          (InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀) k : ℤ) =
            ((Fintype.card α - 1 : ℕ) : ℤ) * (k : ℤ) + C

/-- Definitional unfolding of `Papers.arxiv_2505_11403.CyclicShiftComplexityConjecture`. -/
theorem cyclicShiftComplexityConjecture_def :
    CyclicShiftComplexityConjecture.{u} =
      (∀ (α : Type u) [Fintype α], 3 ≤ Fintype.card α →
        ∀ (σ : Equiv.Perm α), σ.IsCycleOn Set.univ → ∀ a₀ : α,
          InfiniteWord.AsymptoticEquiv (InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀)) id ∧
            ∃ (C : ℤ) (K : ℕ), ∀ k : ℕ, K ≤ k →
              (InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀) k : ℤ) =
                ((Fintype.card α - 1 : ℕ) : ℤ) * (k : ℤ) + C) := rfl

/-- Characterization of `Papers.arxiv_2505_11403.CyclicShiftComplexityConjecture`. -/
@[simp, grind =]
theorem cyclicShiftComplexityConjecture_iff :
    CyclicShiftComplexityConjecture.{u} ↔
      ∀ (α : Type u) [Fintype α], 3 ≤ Fintype.card α →
        ∀ (σ : Equiv.Perm α), σ.IsCycleOn Set.univ → ∀ a₀ : α,
          InfiniteWord.AsymptoticEquiv (InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀)) id ∧
            ∃ (C : ℤ) (K : ℕ), ∀ k : ℕ, K ≤ k →
              (InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀) k : ℤ) =
                ((Fintype.card α - 1 : ℕ) : ℤ) * (k : ℤ) + C := Iff.rfl

/-- Refutation of the eventual formula `p(k) = (N - 1) * k + C` over `ℝ` for every alphabet of size
`N = Fintype.card α ≥ 3`, single-cycle permutation `σ`, initial symbol `a₀ : α`, and real constant
`C : ℝ`: the stepwise lower bound `p(k + 1) - p(k) ≥ N * (N - 1) > N - 1` contradicts eventual
slope `N - 1`. -/
theorem not_exists_real_linear_formula_of_ge_three {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) {σ : Equiv.Perm α} (hσ : σ.IsCycleOn Set.univ) (a₀ : α) :
    ¬ ∃ (C : ℝ) (K : ℕ), ∀ k : ℕ, K ≤ k →
      (InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀) k : ℝ) =
        ((Fintype.card α - 1 : ℕ) : ℝ) * (k : ℝ) + C := by
  rintro ⟨C, K, hformula⟩
  let k := max K 1
  have hkK : K ≤ k := le_max_left _ _
  have hk1 : 1 ≤ k := le_max_right _ _
  have h1 := hformula k hkK
  have h2 := hformula (k + 1) (hkK.trans (Nat.le_succ k))
  have hstep :=
    mul_sub_one_le_oneSidedComplexity_succ_sub (by omega : 2 ≤ Fintype.card α) hσ a₀ hk1
  have hle : Fintype.card α * (Fintype.card α - 1) +
      InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀) k ≤
      InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀) (k + 1) := by
    have hmono := InfiniteWord.oneSidedComplexity_mono (cyclicShiftWord σ a₀) (Nat.le_add_right k 1)
    omega
  have hleR : ((Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ) +
      (InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀) k : ℝ) ≤
      (InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀) (k + 1) : ℝ) := by
    exact_mod_cast hle
  rw [h1, h2, Nat.cast_add, Nat.cast_one] at hleR
  have hstepN : Fintype.card α * (Fintype.card α - 1) ≤ Fintype.card α - 1 := by
    have hstepR : ((Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ) ≤
        ((Fintype.card α - 1 : ℕ) : ℝ) := by linarith
    exact_mod_cast hstepR
  have hmul : 2 * (Fintype.card α - 1) ≤ Fintype.card α * (Fintype.card α - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Refutation of the eventual formula `p(k) = (N - 1) * k + C` over `ℤ` for every alphabet of size
`N = Fintype.card α ≥ 3`, single-cycle permutation `σ`, initial symbol `a₀ : α`, and integer
constant `C : ℤ`. -/
theorem not_exists_linear_formula_of_ge_three {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) {σ : Equiv.Perm α} (hσ : σ.IsCycleOn Set.univ) (a₀ : α) :
    ¬ ∃ (C : ℤ) (K : ℕ), ∀ k : ℕ, K ≤ k →
      (InfiniteWord.oneSidedComplexity (cyclicShiftWord σ a₀) k : ℤ) =
        ((Fintype.card α - 1 : ℕ) : ℤ) * (k : ℤ) + C := by
  rintro ⟨C, K, hformula⟩
  refine not_exists_real_linear_formula_of_ge_three hcard hσ a₀ ⟨(C : ℝ), K, fun k hk ↦ ?_⟩
  exact_mod_cast hformula k hk

/-- Disproof of `Papers.arxiv_2505_11403.CyclicShiftComplexityConjecture` in every universe `u`.
-/
theorem not_cyclicShiftComplexityConjecture : ¬ CyclicShiftComplexityConjecture.{u} := by
  intro hconj
  let σu : Equiv.Perm (ULift.{u} (Fin 3)) :=
    Equiv.ulift.symm.permCongr (Equiv.addRight (1 : Fin 3))
  have hcard : 3 ≤ Fintype.card (ULift.{u} (Fin 3)) := by simp
  have hcyc : σu.IsCycleOn Set.univ := by
    refine ⟨σu.bijective.bijOn_univ, fun {x} _ {y} _ ↦ ?_⟩
    rcases x with ⟨x₀⟩
    rcases y with ⟨y₀⟩
    have hstep1 : ∀ z : Fin 3, (σu ^ (1 : ℤ)) (ULift.up z) = ULift.up (z + 1) := fun z ↦ rfl
    have hstep2 : ∀ z : Fin 3, (σu ^ (2 : ℤ)) (ULift.up z) = ULift.up (z + 1 + 1) := fun z ↦ rfl
    fin_cases x₀ <;> fin_cases y₀
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simpa using hstep1 0⟩
    · exact ⟨2, by simpa using hstep2 0⟩
    · exact ⟨2, by simpa using hstep2 1⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simpa using hstep1 1⟩
    · exact ⟨1, by simpa using hstep1 2⟩
    · exact ⟨2, by simpa using hstep2 2⟩
    · exact ⟨0, rfl⟩
  exact not_exists_linear_formula_of_ge_three hcard hcyc (ULift.up 0)
    (hconj (ULift.{u} (Fin 3)) hcard σu hcyc (ULift.up 0)).2

/-- Concrete witness on `Fin 3` (`N = 3`, `σ = Equiv.addRight 1`, `a₀ = 0`) refuting eventual
equality of the factor complexity to `2 * k + C` for every `C : ℤ`. -/
theorem erratum_conjecture_formula_fin3_false :
    ¬ ∃ (C : ℤ) (K : ℕ), ∀ k : ℕ, K ≤ k →
      (InfiniteWord.oneSidedComplexity
          (cyclicShiftWord (Equiv.addRight (1 : Fin 3)) 0) k : ℤ) = 2 * (k : ℤ) + C := by
  simpa using not_exists_linear_formula_of_ge_three (by decide : 3 ≤ Fintype.card (Fin 3))
    isCycleOn_addRight_one_fin3 0

private lemma isCycleOn_swap_bool : (Equiv.swap false true).IsCycleOn Set.univ := by
  refine ⟨(Equiv.swap false true).bijective.bijOn_univ, fun {x} _ {y} _ ↦ ?_⟩
  cases x <;> cases y
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

private lemma oneSidedLanguage_thueMorse_eq_image {k : ℕ} (hk : k ≤ 5) :
    InfiniteWord.oneSidedLanguageOfLength TauCeti.thueMorse k =
      ((Finset.range 48).image
        (InfiniteWord.infSlice TauCeti.thueMorse · k) : Set (List Bool)) := by
  have hk8 : k ≤ 8 := by omega
  ext u
  simp only [InfiniteWord.mem_oneSidedLanguageOfLength_iff, Finset.mem_coe, Finset.mem_image,
    Finset.mem_range]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩
  let p0 : ℕ := (Nat.digits 2 (r / 8)).sum % 2
  let p1 : ℕ := (Nat.digits 2 (r / 8 + 1)).sum % 2
  have hex : ∃ q < 6,
      (Nat.digits 2 q).sum % 2 = p0 ∧ (Nat.digits 2 (q + 1)).sum % 2 = p1 := by
    have hp0 : p0 = 0 ∨ p0 = 1 := Nat.mod_two_eq_zero_or_one _
    have hp1 : p1 = 0 ∨ p1 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases hp0 with hp0 | hp0 <;> rcases hp1 with hp1 | hp1
    · exact ⟨5, by decide, by rw [hp0]; decide, by rw [hp1]; decide⟩
    · exact ⟨0, by decide, by rw [hp0]; decide, by rw [hp1]; decide⟩
    · exact ⟨2, by decide, by rw [hp0]; decide, by rw [hp1]; decide⟩
    · exact ⟨1, by decide, by rw [hp0]; decide, by rw [hp1]; decide⟩
  rcases hex with ⟨q, hq6, hq0, hq1⟩
  refine ⟨q * 8 + r % 8, by omega, ?_⟩
  rw [← hr, ← cyclicShiftWord_bool_swap]
  have hrem_eq : (q * 8 + r % 8) % 2 ^ 3 = r % 2 ^ 3 := by
    rw [show (2 ^ 3 : ℕ) = 8 by decide, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_mod]
  have hdiv_eq : (q * 8 + r % 8) / 2 ^ 3 = q := by
    rw [show (2 ^ 3 : ℕ) = 8 by decide]
    omega
  have hmod0 : (Nat.digits 2 ((q * 8 + r % 8) / 2 ^ 3)).sum % Fintype.card Bool =
      (Nat.digits 2 (r / 2 ^ 3)).sum % Fintype.card Bool := by
    rw [hdiv_eq, Fintype.card_bool]
    exact hq0
  have hmod1 : (Nat.digits 2 ((q * 8 + r % 8) / 2 ^ 3 + 1)).sum % Fintype.card Bool =
      (Nat.digits 2 (r / 2 ^ 3 + 1)).sum % Fintype.card Bool := by
    rw [hdiv_eq, Fintype.card_bool]
    exact hq1
  exact infSlice_cyclicShiftWord_eq_of_block_data hk8 hrem_eq hmod0 hmod1 isCycleOn_swap_bool

private def thueMorseBoolTable : List Bool :=
  [false, true, true, false, true, false, false, true,
   true, false, false, true, false, true, true, false,
   true, false, false, true, false, true, true, false,
   false, true, true, false, true, false, false, true,
   true, false, false, true, false, true, true, false,
   false, true, true, false, true, false, false, true,
   false, true, true, false, true, false, false, true]

private lemma thueMorseBoolTable_length : thueMorseBoolTable.length = 56 := by decide

private lemma thueMorse_eq_thueMorseBoolTable_fin (j : Fin 56) :
    TauCeti.thueMorse (j : ℕ) =
      thueMorseBoolTable[(j : ℕ)]'(by rw [thueMorseBoolTable_length]; exact j.isLt) := by
  rw [← cyclicShiftWord_bool_swap, cyclicShiftWord_eq_pow_sum_digits]
  fin_cases j <;> decide

private lemma thueMorse_eq_thueMorseBoolTable {i : ℕ} (hi : i < 56) :
    TauCeti.thueMorse i = thueMorseBoolTable[i]'(by rw [thueMorseBoolTable_length]; exact hi) :=
  thueMorse_eq_thueMorseBoolTable_fin ⟨i, hi⟩

private def thueMorseWordsFin (k : ℕ) : Finset (List Bool) :=
  (Finset.range 48).image fun r ↦
    List.ofFn fun t : Fin k ↦ thueMorseBoolTable[r + (t : ℕ)]?.getD false

private lemma thueMorseWordsFin_eq {k : ℕ} (hk : k ≤ 8) :
    (thueMorseWordsFin k : Set (List Bool)) =
      ((Finset.range 48).image
        (InfiniteWord.infSlice TauCeti.thueMorse · k) : Set (List Bool)) := by
  have hrow : ∀ {r : ℕ}, r < 48 →
      (List.ofFn fun t : Fin k ↦ thueMorseBoolTable[r + (t : ℕ)]?.getD false) =
        InfiniteWord.infSlice TauCeti.thueMorse r k := by
    intro r hr48
    refine List.ext_getElem (by simp) fun t ht₁ ht₂ ↦ ?_
    rw [List.getElem_ofFn, InfiniteWord.getElem_infSlice]
    have ht : t < k := by simpa using ht₂
    have h56 : r + t < 56 := by omega
    have hlen : r + t < thueMorseBoolTable.length := by rw [thueMorseBoolTable_length]; exact h56
    rw [thueMorse_eq_thueMorseBoolTable h56, List.getElem?_eq_getElem hlen, Option.getD_some]
  ext u
  simp only [thueMorseWordsFin, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨r, hr, hu⟩ ↦ ⟨r, hr, (hrow hr).symm.trans hu⟩,
    fun ⟨r, hr, hu⟩ ↦ ⟨r, hr, (hrow hr).trans hu⟩⟩

/-- Thue–Morse factor complexity at length `1`: `p(1) = 2`. -/
theorem oneSidedComplexity_thueMorse_one :
    InfiniteWord.oneSidedComplexity TauCeti.thueMorse 1 = 2 := by
  rw [InfiniteWord.oneSidedComplexity_def, oneSidedLanguage_thueMorse_eq_image (by decide),
    ← thueMorseWordsFin_eq (by decide), Set.ncard_coe_finset]
  decide

/-- Thue–Morse factor complexity at length `2`: `p(2) = 4`. -/
theorem oneSidedComplexity_thueMorse_two :
    InfiniteWord.oneSidedComplexity TauCeti.thueMorse 2 = 4 := by
  rw [InfiniteWord.oneSidedComplexity_def, oneSidedLanguage_thueMorse_eq_image (by decide),
    ← thueMorseWordsFin_eq (by decide), Set.ncard_coe_finset]
  decide

/-- Thue–Morse factor complexity at length `3`: `p(3) = 6`. -/
theorem oneSidedComplexity_thueMorse_three :
    InfiniteWord.oneSidedComplexity TauCeti.thueMorse 3 = 6 := by
  rw [InfiniteWord.oneSidedComplexity_def, oneSidedLanguage_thueMorse_eq_image (by decide),
    ← thueMorseWordsFin_eq (by decide), Set.ncard_coe_finset]
  decide

/-- Thue–Morse factor complexity at length `4`: `p(4) = 10`. -/
theorem oneSidedComplexity_thueMorse_four :
    InfiniteWord.oneSidedComplexity TauCeti.thueMorse 4 = 10 := by
  rw [InfiniteWord.oneSidedComplexity_def, oneSidedLanguage_thueMorse_eq_image (by decide),
    ← thueMorseWordsFin_eq (by decide), Set.ncard_coe_finset]
  decide

/-- Thue–Morse factor complexity at length `5`: `p(5) = 12`. -/
theorem oneSidedComplexity_thueMorse_five :
    InfiniteWord.oneSidedComplexity TauCeti.thueMorse 5 = 12 := by
  rw [InfiniteWord.oneSidedComplexity_def, oneSidedLanguage_thueMorse_eq_image (by decide),
    ← thueMorseWordsFin_eq (by decide), Set.ncard_coe_finset]
  decide

end ConjectureAndThueMorse

end Papers.arxiv_2505_11403

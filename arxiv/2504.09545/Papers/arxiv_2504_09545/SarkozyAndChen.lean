module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "Note on a problem of Sárközy
   on multiplicative representation functions", arXiv:2504.09545 (v2),
   https://arxiv.org/abs/2504.09545. Original paper copyright (c) 2025 Yuchen Ding, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2504_09545.Defs

import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Sárközy's Problem 25 and Chen's Triple-Difference Counterexample

Formalizes the affirmative solution to Sárközy's Problem 25 on unbounded differences of
consecutive restricted divisor counts `|d(A, n + 1) - d(A, n)|` via Dirichlet's theorem on
primes in arithmetic progressions, together with Yong-Gao Chen's negative counterexample for
consecutive triple minimum differences `f_A(n)`.

## Main declarations

- **Sárközy's Problem 25**:
  `Papers.arxiv_2504_09545.sarkozy_problem_25_direct_bound`,
  `Papers.arxiv_2504_09545.sarkozy_problem_25`,
  `Papers.arxiv_2504_09545.sarkozy_problem_25_unbounded_pos`.
- **Chen's triple-difference counterexample**:
  `Papers.arxiv_2504_09545.chenSet`, `Papers.arxiv_2504_09545.chenSet_def`,
  `Papers.arxiv_2504_09545.mem_chenSet`, `Papers.arxiv_2504_09545.chenSet_pos`,
  `Papers.arxiv_2504_09545.chenSet_infinite`,
  `Papers.arxiv_2504_09545.divisorCount_chenSet_eq_zero_of_not_four_dvd`,
  `Papers.arxiv_2504_09545.sarkozyTripleMinDiff_chenSet`,
  `Papers.arxiv_2504_09545.chen_triple_counterexample`.

## Source correspondence

Corresponds to `Sarkozy-Problem-v2.tex` (`arXiv:2504.09545v2`):

- Problem 1 and Dirichlet prime construction (lines 106–122):
  `Papers.arxiv_2504_09545.sarkozy_problem_25_direct_bound`,
  `Papers.arxiv_2504_09545.sarkozy_problem_25`,
  `Papers.arxiv_2504_09545.sarkozy_problem_25_unbounded_pos`.
- Triple-difference counterexample (lines 124–129):
  `Papers.arxiv_2504_09545.chenSet`, `Papers.arxiv_2504_09545.chenSet_pos`,
  `Papers.arxiv_2504_09545.chenSet_infinite`,
  `Papers.arxiv_2504_09545.divisorCount_chenSet_eq_zero_of_not_four_dvd`,
  `Papers.arxiv_2504_09545.sarkozyTripleMinDiff_chenSet`,
  `Papers.arxiv_2504_09545.chen_triple_counterexample`.
-/

public section

namespace Papers.arxiv_2504_09545

/-! ### Sárközy's Problem 25 -/

section SarkozyProblem25

/-- For every infinite set `A ⊆ ℕ`, positive integer `k ≥ 1`, and threshold `N`, there is a prime
`ℓ > N` such that the first `k` positive elements of `A` all divide `ℓ + 1`, giving
`k ≤ d(A, ℓ + 1)`, `d(A, ℓ) ≤ 2`, and `k - 2 ≤ |d(A, ℓ + 1) - d(A, ℓ)|`. -/
theorem sarkozy_problem_25_direct_bound {A : Set ℕ} (hA : A.Infinite) {k : ℕ} (hk : 1 ≤ k)
    (N : ℕ) :
    ∃ ℓ : ℕ, N < ℓ ∧ ℓ.Prime ∧
      (k : ℕ∞) ≤ divisorCount A ((ℓ + 1 : ℕ) : ℤ) ∧
      divisorCount A (ℓ : ℤ) ≤ 2 ∧
      ((k - 2 : ℕ) : ℕ∞) ≤
        enatAbsDiff (divisorCount A ((ℓ + 1 : ℕ) : ℤ)) (divisorCount A (ℓ : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let A' : Set ℕ := A \ {0}
  have hA' : A'.Infinite := hA.sdiff (Set.finite_singleton 0)
  let a : ℕ → ℕ := Nat.nth (· ∈ A')
  have ha_strict : StrictMono a := Nat.nth_strictMono hA'
  have ha_mem : ∀ i : ℕ, a i ∈ A' := Nat.nth_mem_of_infinite hA'
  let P : ℕ := ∏ i ∈ Finset.range (m + 1), a i
  have hP_pos : 0 < P :=
    Finset.prod_pos fun i _ ↦ Nat.pos_of_ne_zero (ha_mem i).2
  have hcop : IsCoprime (-1 : ℤ) (P : ℤ) := ⟨-1, 0, by ring⟩
  obtain ⟨ℓ, hNℓ, hℓ_prime, hℓ_mod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq N hP_pos.ne' hcop
  have hP_dvd_succ : (P : ℤ) ∣ ((ℓ + 1 : ℕ) : ℤ) := by
    have hdvd : (P : ℤ) ∣ (-1 : ℤ) - (ℓ : ℤ) := Int.modEq_iff_dvd.mp hℓ_mod
    have heq : -((-1 : ℤ) - (ℓ : ℤ)) = ((ℓ + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [← heq]
    exact dvd_neg.mpr hdvd
  let s : Finset ℕ := (Finset.range (m + 1)).image a
  have hs_card : s.card = m + 1 := by
    rw [Finset.card_image_of_injective _ ha_strict.injective, Finset.card_range]
  have hsA : ↑s ⊆ A := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact (ha_mem i).1
  have hs_dvd : ∀ x ∈ s, (x : ℤ) ∣ ((ℓ + 1 : ℕ) : ℤ) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hai_dvd_P : (a i : ℤ) ∣ (P : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem a hi)
    exact hai_dvd_P.trans hP_dvd_succ
  have h_succ_ge : ((m + 1 : ℕ) : ℕ∞) ≤ divisorCount A ((ℓ + 1 : ℕ) : ℤ) := by
    rw [← hs_card]
    exact divisorCount_ge_of_finset_subset s hsA hs_dvd
  have h_le : divisorCount A (ℓ : ℤ) ≤ 2 := divisorCount_prime_le A hℓ_prime
  have h_diff : (((m + 1) - 2 : ℕ) : ℕ∞) ≤
      enatAbsDiff (divisorCount A ((ℓ + 1 : ℕ) : ℤ)) (divisorCount A (ℓ : ℤ)) :=
    natCast_sub_le_enatAbsDiff h_succ_ge h_le
  exact ⟨ℓ, hNℓ, hℓ_prime, h_succ_ge, h_le, h_diff⟩

/-- For any infinite set `A ⊆ ℕ`,
`Filter.limsup (fun n ↦ |d(A, n + 1) - d(A, n)|) atTop = ⊤`. -/
theorem sarkozy_problem_25 : HasUnboundedLinearDiff 1 1 1 0 := by
  rw [hasUnboundedLinearDiff_def]
  intro A hA
  rw [limsup_enat_eq_top_iff]
  intro M N
  obtain ⟨ℓ, hNℓ, _, _, _, hdiff⟩ :=
    sarkozy_problem_25_direct_bound hA (k := M + 2) (by omega) N
  refine ⟨ℓ, hNℓ.le, ?_⟩
  have heq1 : (1 : ℤ) * (ℓ : ℤ) + 1 = ((ℓ + 1 : ℕ) : ℤ) := by push_cast; ring
  have heq0 : (1 : ℤ) * (ℓ : ℤ) + 0 = (ℓ : ℤ) := by ring
  rw [heq1, heq0]
  simpa using hdiff

/-- Elementary finite-value formulation of `sarkozy_problem_25`: for every infinite `A ⊆ ℕ` and
bounds `M, N : ℕ`, there exists `n ≥ N` with `1 ≤ n` such that
`M ≤ |d(A, n + 1).toNat - d(A, n).toNat|`. -/
theorem sarkozy_problem_25_unbounded_pos {A : Set ℕ} (hA : A.Infinite) (M N : ℕ) :
    ∃ n ≥ N, 1 ≤ n ∧
      (M : ℤ) ≤
        |((divisorCount A ((n + 1 : ℕ) : ℤ)).toNat : ℤ) -
          ((divisorCount A (n : ℤ)).toNat : ℤ)| := by
  obtain ⟨n, hnN, hn_diff⟩ :=
    (hasUnboundedLinearDiff_iff_forall_unbounded 1 1 1 0).mp sarkozy_problem_25 A hA M (max N 1)
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hnN
  have h1 : (1 : ℤ) * (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  have h0 : (1 : ℤ) * (n : ℤ) + 0 = (n : ℤ) := by ring
  rw [h1, h0] at hn_diff
  have ha_ne : divisorCount A ((n + 1 : ℕ) : ℤ) ≠ ⊤ :=
    (divisorCount_lt_top A (by positivity)).ne
  have hb_ne : divisorCount A (n : ℤ) ≠ ⊤ :=
    (divisorCount_lt_top A (by positivity)).ne
  let a : ℕ := (divisorCount A ((n + 1 : ℕ) : ℤ)).toNat
  let b : ℕ := (divisorCount A (n : ℤ)).toNat
  have ha_coe : (a : ℕ∞) = divisorCount A ((n + 1 : ℕ) : ℤ) := ENat.natCast_toNat ha_ne
  have hb_coe : (b : ℕ∞) = divisorCount A (n : ℤ) := ENat.natCast_toNat hb_ne
  rw [← ha_coe, ← hb_coe, enatAbsDiff_natCast, Nat.cast_le] at hn_diff
  refine ⟨n, (le_max_left N 1).trans hnN, hn1, ?_⟩
  have habs : (|(a : ℤ) - (b : ℤ)|.natAbs : ℤ) = |(a : ℤ) - (b : ℤ)| :=
    Int.natAbs_of_nonneg (abs_nonneg _)
  rw [← habs]
  exact Int.ofNat_le.mpr hn_diff

end SarkozyProblem25

/-! ### Chen's triple-difference counterexample -/

section ChenCounterexample

/-- The set `{4 * m : m ≥ 1}` of positive multiples of `4`. -/
@[expose] def chenSet : Set ℕ := {k : ℕ | ∃ m : ℕ, 1 ≤ m ∧ k = 4 * m}

/-- Unfolding equation for `chenSet`. -/
theorem chenSet_def : chenSet = {k : ℕ | ∃ m : ℕ, 1 ≤ m ∧ k = 4 * m} := rfl

@[simp, grind =]
theorem mem_chenSet {k : ℕ} : k ∈ chenSet ↔ ∃ m : ℕ, 1 ≤ m ∧ k = 4 * m := Iff.rfl

/-- Every element of `chenSet` is positive. -/
theorem chenSet_pos : ∀ a ∈ chenSet, 0 < a := by
  rintro a ha
  rw [mem_chenSet] at ha
  obtain ⟨m, hm, rfl⟩ := ha
  omega

/-- `chenSet` is infinite. -/
theorem chenSet_infinite : chenSet.Infinite :=
  Set.infinite_iff_exists_gt.mpr fun n ↦
    ⟨4 * (n + 1), mem_chenSet.mpr ⟨n + 1, by omega, rfl⟩, by omega⟩

/-- Any positive integer `n` not divisible by `4` has zero divisors in `chenSet`. -/
theorem divisorCount_chenSet_eq_zero_of_not_four_dvd {n : ℕ} (hn4 : ¬ 4 ∣ n) (hn0 : 0 < n) :
    divisorCount chenSet (n : ℤ) = 0 := by
  have hsub : {a ∈ chenSet | (a : ℤ) ∣ (n : ℤ)} ⊆ ↑n.divisors ∩ chenSet := by
    intro a ha
    refine ⟨?_, ha.1⟩
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨Int.natCast_dvd_natCast.mp ha.2, hn0.ne'⟩
  have hdisj : (↑n.divisors ∩ chenSet : Set ℕ) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro a ⟨ha_div, ha_chen⟩
    rw [Finset.mem_coe, Nat.mem_divisors] at ha_div
    rw [mem_chenSet] at ha_chen
    obtain ⟨m, _, rfl⟩ := ha_chen
    exact hn4 ((Nat.dvd_mul_right 4 m).trans ha_div.1)
  rw [divisorCount_def, Set.encard_eq_zero]
  exact Set.eq_empty_of_subset hsub hdisj

private lemma sarkozyTripleMinDiff_chenSet_aux (n i j : ℕ)
    (hi : i ∈ ({1, 2, 3} : Finset ℕ)) (hj : j ∈ ({1, 2, 3} : Finset ℕ)) (hne : i ≠ j)
    (hni : ¬ 4 ∣ (n + i)) (hnj : ¬ 4 ∣ (n + j)) :
    sarkozyTripleMinDiff chenSet n = 0 := by
  refine sarkozyTripleMinDiff_eq_zero_of_pair_zero hi hj hne ?_ ?_
  · exact_mod_cast divisorCount_chenSet_eq_zero_of_not_four_dvd hni (by omega)
  · exact_mod_cast divisorCount_chenSet_eq_zero_of_not_four_dvd hnj (by omega)

/-- For every `n : ℕ`, at least two of `n + 1`, `n + 2`, `n + 3` are not divisible by `4`,
so `sarkozyTripleMinDiff chenSet n = 0`. -/
theorem sarkozyTripleMinDiff_chenSet (n : ℕ) : sarkozyTripleMinDiff chenSet n = 0 := by
  by_cases h1 : 4 ∣ n + 1
  · exact sarkozyTripleMinDiff_chenSet_aux n 2 3 (by simp) (by simp) (by omega)
      (by omega) (by omega)
  · by_cases h2 : 4 ∣ n + 2
    · exact sarkozyTripleMinDiff_chenSet_aux n 1 3 (by simp) (by simp) (by omega)
        h1 (by omega)
    · exact sarkozyTripleMinDiff_chenSet_aux n 1 2 (by simp) (by simp) (by omega)
        h1 h2

/-- There exists an infinite set `A` of positive integers such that
`Filter.limsup (sarkozyTripleMinDiff A) Filter.atTop = 0`. -/
theorem chen_triple_counterexample :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧ A.Infinite ∧
      Filter.limsup (sarkozyTripleMinDiff A) Filter.atTop = 0 :=
  ⟨chenSet, chenSet_pos, chenSet_infinite,
    limsup_enat_eq_zero_of_eventually_zero
      (Filter.Eventually.of_forall sarkozyTripleMinDiff_chenSet)⟩

end ChenCounterexample

end Papers.arxiv_2504_09545

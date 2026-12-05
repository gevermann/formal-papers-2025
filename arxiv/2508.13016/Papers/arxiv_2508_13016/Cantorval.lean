module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Marchwicki, Błażej Żmija, "Bounded
   ranges of cardinal functions", arXiv:2508.13016, https://arxiv.org/abs/2508.13016. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13016.General

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Cantorvals and the Guthrie–Nymann Sequence

This module formalizes Section 9 of Jacek Marchwicki and Błażej Żmija's
*Bounded ranges of cardinal functions* (`arXiv:2508.13016`), inside
`namespace Papers.arxiv_2508_13016`, under standard Lean axioms:

1. **The Guthrie–Nymann sequence**: `gnSeq`, positivity, summability, `tsum_gnSeq`, and
   `{0, 2, 3, 5}` expansions (`gnDigits`, `mem_achievementSet_gnSeq_iff_digits`).
2. **Interval inclusion and Cantorvals**: `Icc_two_thirds_one_subset_achievementSet_gnSeq`,
   `isCantorval_iUnion_translate_gnSeq`, and `isCantorval_achievementSet_gnSeq`.
3. **Direct proof of `[BPW, Theorem 6.1]`**: `BPWTwoRep`, `gnSeq_cardinalFun_le_two`,
   `gnSeq_two_representations_iff`, `gnSeq_cardinalRange`, and `gnSeq_mem_CvClass`.
4. **Section 9 Cantorval ranges**: `{1, 2, 4}`, `{1, 2, 3, 6}`, `{1, 2, 3, 4, 6}`, `{1, 2, 3, 4}`,
   and `{1, 2, 3, 4, 5, 6}` belong to `CvClass`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Cardinal

namespace Papers.arxiv_2508_13016

/-! ### The Guthrie–Nymann sequence and `{0, 2, 3, 5}` digit expansions -/

/-- The Guthrie–Nymann multigeometric sequence `(3, 2; 1/4)`. -/
noncomputable def gnSeq (n : ℕ) : ℝ :=
  if n % 2 = 0 then 3 / (4 : ℝ) ^ (n / 2 + 1) else 2 / (4 : ℝ) ^ (n / 2 + 1)

theorem gnSeq_def (n : ℕ) :
    gnSeq n = if n % 2 = 0 then 3 / (4 : ℝ) ^ (n / 2 + 1) else 2 / (4 : ℝ) ^ (n / 2 + 1) := by
  rfl

@[simp]
theorem gnSeq_two_mul (k : ℕ) : gnSeq (2 * k) = 3 / (4 : ℝ) ^ (k + 1) := by rw [gnSeq_def]; simp

@[simp]
theorem gnSeq_two_mul_add_one (k : ℕ) : gnSeq (2 * k + 1) = 2 / (4 : ℝ) ^ (k + 1) := by
  rw [gnSeq_def]; simp [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]

theorem gnSeq_pos (n : ℕ) : 0 < gnSeq n := by rw [gnSeq_def]; split_ifs <;> positivity
theorem gnSeq_nonneg (n : ℕ) : 0 ≤ gnSeq n := (gnSeq_pos n).le
theorem gnSeq_ne_zero (n : ℕ) : gnSeq n ≠ 0 := (gnSeq_pos n).ne'

private lemma summable_geom_quarter_mul (c : ℝ) : Summable (fun k : ℕ ↦ c / (4 : ℝ) ^ (k + 1)) :=
  ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left
    (c / 4)).congr fun k ↦ by rw [pow_succ', one_div_pow]; ring

private lemma tsum_geom_quarter_mul (c : ℝ) : (∑' k : ℕ, c / (4 : ℝ) ^ (k + 1)) = c / 3 := by
  have hs : (∑' k : ℕ, (1 / 4 : ℝ) ^ k) = 4 / 3 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  rw [show (fun k : ℕ ↦ c / (4 : ℝ) ^ (k + 1)) = fun k ↦ (c / 4) * (1 / 4 : ℝ) ^ k by
    ext k; rw [pow_succ', one_div_pow]; ring, tsum_mul_left, hs]; ring

private lemma tsum_eq_tsum_even_add_odd {f : ℕ → ℝ} (hf : Summable f) :
    (∑' n : ℕ, f n) = ∑' k : ℕ, (f (2 * k) + f (2 * k + 1)) := by
  let e : ℕ ⊕ ℕ ≃ ℕ := ⟨Sum.elim (2 * ·) (2 * · + 1),
    fun n ↦ if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2),
    fun s ↦ by rcases s with k | k <;> simp [show (2 * k + 1) / 2 = k by omega],
    fun n ↦ by by_cases h : n % 2 = 0 <;> simp [h] <;> omega⟩
  have he : Summable (fun k ↦ f (2 * k)) := hf.comp_injective fun a b h ↦ by omega
  have ho : Summable (fun k ↦ f (2 * k + 1)) := hf.comp_injective fun a b h ↦ by omega
  rw [← e.tsum_eq f, Summable.tsum_sum he ho]; exact (he.tsum_add ho).symm

theorem summable_gnSeq : Summable gnSeq := by
  refine Summable.of_nonneg_of_le gnSeq_nonneg (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left 3)
  have h2le : (2 : ℝ) ^ n ≤ (4 : ℝ) ^ (n / 2 + 1) := by
    rw [show (4 : ℝ) ^ (n / 2 + 1) = (2 : ℝ) ^ (2 * (n / 2 + 1)) by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hle3 : 3 / (4 : ℝ) ^ (n / 2 + 1) ≤ 3 * (1 / 2 : ℝ) ^ n := by
    rw [one_div_pow, mul_one_div]; gcongr
  rw [gnSeq_def]; split_ifs; · exact hle3
  · exact le_trans (by gcongr; norm_num) hle3

theorem tsum_gnSeq : (∑' n, gnSeq n) = 5 / 3 := by
  rw [tsum_eq_tsum_even_add_odd summable_gnSeq, show (fun k ↦ gnSeq (2 * k) + gnSeq (2 * k + 1))
    = fun k ↦ 5 / (4 : ℝ) ^ (k + 1) by ext k; rw [gnSeq_two_mul, gnSeq_two_mul_add_one]; ring]
  exact tsum_geom_quarter_mul 5

/-- The `{0, 2, 3, 5}`-digit sequence associated to a `{0, 1}`-selector on `gnSeq`. -/
def gnDigits (ε : {n : ℕ // gnSeq n ≠ 0} → Bool) (k : ℕ) : ℕ :=
  (if ε ⟨2 * k, gnSeq_ne_zero _⟩ then 3 else 0) +
    (if ε ⟨2 * k + 1, gnSeq_ne_zero _⟩ then 2 else 0)

theorem gnDigits_def (ε : {n : ℕ // gnSeq n ≠ 0} → Bool) :
    gnDigits ε = fun k ↦ (if ε ⟨2 * k, gnSeq_ne_zero _⟩ then 3 else 0) +
      (if ε ⟨2 * k + 1, gnSeq_ne_zero _⟩ then 2 else 0) := by rfl

@[simp]
theorem gnDigits_apply (ε : {n : ℕ // gnSeq n ≠ 0} → Bool) (k : ℕ) :
    gnDigits ε k = (if ε ⟨2 * k, gnSeq_ne_zero _⟩ then 3 else 0) +
      (if ε ⟨2 * k + 1, gnSeq_ne_zero _⟩ then 2 else 0) := by rfl

theorem gnDigits_mem (ε : {n : ℕ // gnSeq n ≠ 0} → Bool) (k : ℕ) :
    gnDigits ε k ∈ ({0, 2, 3, 5} : Set ℕ) := by
  rw [gnDigits_apply]
  cases ε ⟨2 * k, gnSeq_ne_zero _⟩ <;> cases ε ⟨2 * k + 1, gnSeq_ne_zero _⟩ <;> simp

theorem gnDigits_injective : Function.Injective gnDigits := by
  intro ε₁ ε₂ h; ext ⟨n, hn⟩; have hk := congrFun h (n / 2); simp only [gnDigits_apply] at hk
  have hp : ε₁ ⟨2 * (n / 2), gnSeq_ne_zero _⟩ = ε₂ ⟨2 * (n / 2), gnSeq_ne_zero _⟩ ∧
      ε₁ ⟨2 * (n / 2) + 1, gnSeq_ne_zero _⟩ = ε₂ ⟨2 * (n / 2) + 1, gnSeq_ne_zero _⟩ := by
    cases h1 : ε₁ ⟨2 * (n / 2), gnSeq_ne_zero _⟩ <;>
    cases h2 : ε₂ ⟨2 * (n / 2), gnSeq_ne_zero _⟩ <;>
    cases h3 : ε₁ ⟨2 * (n / 2) + 1, gnSeq_ne_zero _⟩ <;>
    cases h4 : ε₂ ⟨2 * (n / 2) + 1, gnSeq_ne_zero _⟩ <;> simp_all
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simpa [show 2 * k / 2 = k by omega] using hp.1
  · simpa [show (2 * k + 1) / 2 = k by omega] using hp.2

theorem exists_selector_of_digits {a : ℕ → ℕ} (ha : ∀ k, a k ∈ ({0, 2, 3, 5} : Set ℕ)) :
    ∃ ε : {n : ℕ // gnSeq n ≠ 0} → Bool, gnDigits ε = a := by
  refine ⟨fun i ↦ if i.1 % 2 = 0 then decide (3 ≤ a (i.1 / 2))
    else decide (a (i.1 / 2) = 2 ∨ a (i.1 / 2) = 5), ?_⟩
  ext k; rw [gnDigits_apply]
  have h1 : (2 * k) / 2 = k := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rcases ha k with h | h | h | h <;> simp_all

private lemma summable_digit_terms {a : ℕ → ℕ} (ha : ∀ k, a k ≤ 5) :
    Summable (fun k : ℕ ↦ (a k : ℝ) / (4 : ℝ) ^ (k + 1)) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by gcongr; exact_mod_cast ha k)
    (summable_geom_quarter_mul 5)

theorem subsum_gnSeq_eq_tsum_gnDigits (ε : {n : ℕ // gnSeq n ≠ 0} → Bool) :
    subsum gnSeq ε = ∑' k : ℕ, (gnDigits ε k : ℝ) / (4 : ℝ) ^ (k + 1) := by
  let eIdx : {n : ℕ // gnSeq n ≠ 0} ≃ ℕ :=
    ⟨fun i ↦ i.1, fun n ↦ ⟨n, gnSeq_ne_zero n⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  have hs : Summable (fun n : ℕ ↦ if ε ⟨n, gnSeq_ne_zero n⟩ then gnSeq n else 0) :=
    summable_gnSeq.of_nonneg_of_le (fun n ↦ by split_ifs <;> simp [gnSeq_nonneg])
      (fun n ↦ by split_ifs <;> simp [gnSeq_nonneg])
  rw [show subsum gnSeq ε = ∑' n : ℕ, if ε ⟨n, gnSeq_ne_zero n⟩ then gnSeq n else 0 by
    rw [subsum_def, ← eIdx.symm.tsum_eq]; rfl, tsum_eq_tsum_even_add_odd hs]
  refine tsum_congr fun k ↦ ?_; rw [gnDigits_apply]
  cases ε ⟨2 * k, gnSeq_ne_zero _⟩ <;> cases ε ⟨2 * k + 1, gnSeq_ne_zero _⟩ <;>
    simp [gnSeq_two_mul, gnSeq_two_mul_add_one]; ring

theorem mem_achievementSet_gnSeq_iff_digits {t : ℝ} :
    t ∈ achievementSet gnSeq ↔ ∃ a : ℕ → ℕ, (∀ k, a k ∈ ({0, 2, 3, 5} : Set ℕ)) ∧
      (∑' k : ℕ, (a k : ℝ) / (4 : ℝ) ^ (k + 1)) = t := by
  rw [mem_achievementSet_iff]; constructor
  · rintro ⟨ε, rfl⟩; exact ⟨gnDigits ε, gnDigits_mem ε, (subsum_gnSeq_eq_tsum_gnDigits ε).symm⟩
  · rintro ⟨a, ha, rfl⟩; obtain ⟨ε, rfl⟩ := exists_selector_of_digits ha
    exact ⟨ε, subsum_gnSeq_eq_tsum_gnDigits ε⟩

theorem achievementSet_gnSeq_subset_Icc : achievementSet gnSeq ⊆ Set.Icc 0 (5 / 3 : ℝ) := by
  have h := achievementSet_subset_Icc gnSeq_nonneg summable_gnSeq; rwa [tsum_gnSeq] at h

private lemma digit_mem_le_five {k : ℕ} (hk : k ∈ ({0, 2, 3, 5} : Set ℕ)) : k ≤ 5 := by
  rcases hk with rfl | rfl | rfl | rfl <;> norm_num

private lemma tsum_digit_tail_bound {c : ℕ → ℕ} (hc : ∀ k, c k ≤ 5) (N : ℕ) :
    (∑' k : ℕ, (c (k + N) : ℝ) / (4 : ℝ) ^ (k + N + 1)) ≤ (5 / 3 : ℝ) / (4 : ℝ) ^ N := by
  have hle := ((summable_nat_add_iff N).mpr (summable_digit_terms hc)).tsum_le_tsum (fun k ↦ ?_)
    ((summable_geom_quarter_mul 5).div_const ((4 : ℝ) ^ N))
  · rwa [tsum_div_const, tsum_geom_quarter_mul] at hle
  · have h5 : (c (k + N) : ℝ) ≤ 5 := by exact_mod_cast hc (k + N)
    rw [div_div, ← pow_add, show k + 1 + N = k + N + 1 by omega]; gcongr

private lemma four_pow_mul_sum_range (c : ℕ → ℕ) (M : ℕ) :
    (4 : ℝ) ^ M * (∑ k ∈ Finset.range M, (c k : ℝ) / (4 : ℝ) ^ (k + 1)) =
      ∑ k ∈ Finset.range M, (c k : ℝ) * (4 : ℝ) ^ (M - 1 - k) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt := Finset.mem_range.mp hk; have h4 : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
  rw [show (4 : ℝ) ^ M = (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (M - 1 - k) by
    rw [← pow_add]; congr 1; omega]; field_simp

private def finPrefixConst {m : ℕ} (v : Fin m → ℕ) (d k : ℕ) : ℕ :=
  if h : k < m then v ⟨k, h⟩ else d

private lemma tsum_finPrefixConst {m : ℕ} (v : Fin m → ℕ) (d : ℕ) (hv : ∀ i, v i ≤ 5)
    (hd : d ≤ 5) : (∑' k : ℕ, (finPrefixConst v d k : ℝ) / (4 : ℝ) ^ (k + 1)) =
      (∑ i : Fin m, (v i : ℝ) / (4 : ℝ) ^ (i.1 + 1)) + (d : ℝ) / (3 * (4 : ℝ) ^ m) := by
  have hs := summable_digit_terms (a := finPrefixConst v d) fun k ↦ by
    dsimp [finPrefixConst]; split_ifs with h <;> [exact hv ⟨k, h⟩; exact hd]
  rw [← hs.sum_add_tsum_nat_add m]; congr 1
  · rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (finPrefixConst v d k : ℝ) / (4 : ℝ) ^ (k + 1)) m]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [finPrefixConst, i.2]
  · rw [show (fun k : ℕ ↦ (finPrefixConst v d (k + m) : ℝ) / (4 : ℝ) ^ (k + m + 1)) =
        fun k ↦ ((d : ℝ) / (4 : ℝ) ^ (k + 1)) / (4 : ℝ) ^ m by
      ext k; simp only [finPrefixConst, show ¬ k + m < m by omega, ↓reduceDIte]
      rw [div_div, ← pow_add, show k + 1 + m = k + m + 1 by omega],
      tsum_div_const, tsum_geom_quarter_mul, div_div, mul_comm (3 : ℝ)]

/-! ### `[2/3, 1] ⊆ achievementSet gnSeq` -/

private def gnLower : ℕ → ℕ | 0 => 0 | n + 1 => 4 * gnLower n + 2
private def gnUpper : ℕ → ℕ | 0 => 0 | n + 1 => 4 * gnUpper n + 3
private lemma gnUpper_add_one (n : ℕ) : gnUpper n + 1 = 4 ^ n := by
  induction n with | zero => rfl | succ n ih => simp only [gnUpper, pow_succ']; omega
private lemma gnLower_le_gnUpper (n : ℕ) : gnLower n ≤ gnUpper n := by
  induction n with | zero => exact le_rfl | succ n ih => simp only [gnLower, gnUpper]; omega
private lemma three_mul_gnLower (n : ℕ) : 3 * gnLower n = 2 * (4 ^ n - 1) := by
  induction n with | zero => rfl | succ n ih =>
    have := Nat.one_le_pow n 4 (by norm_num); simp only [gnLower, pow_succ']; omega

private lemma exists_prefix_digits_of_mem_gnIcc (n : ℕ) :
    ∀ m : ℕ, gnLower n ≤ m → m ≤ gnUpper n →
      ∃ c : ℕ → ℕ, (∀ k, c k ∈ ({0, 2, 3, 5} : Set ℕ)) ∧ (∀ k ≥ n, c k = 0) ∧
        (∑ k ∈ Finset.range n, (c k : ℝ) / (4 : ℝ) ^ (k + 1)) = (m : ℝ) / (4 : ℝ) ^ n := by
  induction n with
  | zero =>
    intro m hm1 hm2
    obtain rfl : m = 0 := by simp [gnLower, gnUpper] at hm1 hm2; omega
    exact ⟨fun _ ↦ 0, fun _ ↦ by simp, fun _ _ ↦ rfl, by simp⟩
  | succ n ih =>
    intro m hm1 hm2; simp only [gnLower, gnUpper] at hm1 hm2
    let d := if m % 4 = 0 then 0 else if m % 4 = 1 then 5 else if m % 4 = 2 then 2 else 3
    let q := if m % 4 = 1 then m / 4 - 1 else m / 4
    have hd_mem : d ∈ ({0, 2, 3, 5} : Set ℕ) := by dsimp [d]; split_ifs <;> simp
    have hqm : 4 * q + d = m := by dsimp [d, q]; split_ifs <;> omega
    obtain ⟨c, hc_mem, hc_zero, hc_sum⟩ :=
      ih q (by dsimp [q]; split_ifs <;> omega) (by dsimp [q]; split_ifs <;> omega)
    refine ⟨fun k ↦ if k = n then d else c k,
      fun k ↦ by by_cases hkn : k = n <;> simp [hkn, hd_mem, hc_mem k],
      fun k hk ↦ by simp [show k ≠ n by omega, hc_zero k (by omega)], ?_⟩
    rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun k ↦ (c k : ℝ) / (4 : ℝ) ^ (k + 1))
      fun k hk ↦ by simp [(Finset.mem_range.mp hk).ne], hc_sum]
    simp only [↓reduceIte]; have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    rw [show (m : ℝ) = 4 * (q : ℝ) + (d : ℝ) from by exact_mod_cast hqm.symm, pow_succ']
    field_simp

theorem Icc_two_thirds_one_subset_achievementSet_gnSeq :
    Set.Icc (2 / 3 : ℝ) 1 ⊆ achievementSet gnSeq := by
  intro x hx; rw [← (isClosed_achievementSet summable_gnSeq).closure_eq, Metric.mem_closure_iff]
  intro ε hε; obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 4 : ℝ) < 1)
  have hn' : (1 : ℝ) / (4 : ℝ) ^ n < ε := by simpa using hn
  let m : ℕ := min (Nat.floor (x * (4 : ℝ) ^ n)) (gnUpper n)
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have ha_lt : (gnLower n : ℝ) < x * (4 : ℝ) ^ n := by
    have hcast : (3 * gnLower n : ℝ) = (2 * ((4 : ℕ) ^ n - 1) : ℕ) := by
      exact_mod_cast three_mul_gnLower n
    rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow n 4 (by norm_num))] at hcast
    push_cast at hcast; nlinarith [hx.1, h4pos]
  obtain ⟨c, hc_mem, hc_zero, hc_sum⟩ := exists_prefix_digits_of_mem_gnIcc n m
    (le_min (Nat.le_floor ha_lt.le) (gnLower_le_gnUpper n)) (min_le_right _ _)
  refine ⟨(m : ℝ) / (4 : ℝ) ^ n, mem_achievementSet_gnSeq_iff_digits.mpr ⟨c, hc_mem, ?_⟩, ?_⟩
  · rwa [tsum_eq_sum (s := Finset.range n) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; simp [hc_zero k hk]]
  · have hm_le : (m : ℝ) ≤ x * (4 : ℝ) ^ n :=
      (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by linarith [hx.1, h4pos]))
    have hx_le : x * (4 : ℝ) ^ n ≤ (m : ℝ) + 1 := by
      by_cases hfl : Nat.floor (x * (4 : ℝ) ^ n) ≤ gnUpper n
      · simpa [m, min_eq_left hfl] using (Nat.lt_floor_add_one (x * (4 : ℝ) ^ n)).le
      · have hupp : (gnUpper n : ℝ) + 1 = (4 : ℝ) ^ n := by exact_mod_cast gnUpper_add_one n
        simp only [m, min_eq_right (lt_of_not_ge hfl).le]; rw [hupp]; nlinarith [hx.2]
    have h0 : (m : ℝ) / (4 : ℝ) ^ n ≤ x := (div_le_iff₀ h4pos).mpr hm_le
    have h1 : x ≤ (m : ℝ) / (4 : ℝ) ^ n + 1 / (4 : ℝ) ^ n := by
      rw [← add_div, le_div_iff₀ h4pos]; linarith
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-! ### Cantorval structure of `achievementSet gnSeq` and finite translation unions -/

private lemma closure_interior_achievementSet_gnSeq :
    closure (interior (achievementSet gnSeq)) = achievementSet gnSeq := by
  refine subset_antisymm
    ((isClosed_achievementSet summable_gnSeq).closure_subset_iff.mpr interior_subset) ?_
  intro x hx; obtain ⟨c, hc, rfl⟩ := mem_achievementSet_gnSeq_iff_digits.mp hx
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 5 / 3))
    (by norm_num : (1 / 4 : ℝ) < 1)
  have hN' : (5 / 3 : ℝ) / (4 : ℝ) ^ N < ε := by
    have : (5 / 3 : ℝ) * (1 / 4 : ℝ) ^ N < (5 / 3) * (ε / (5 / 3)) := by gcongr
    rw [one_div_pow, ← mul_div_assoc, mul_one] at this; linarith
  let pN : ℝ := ∑ k ∈ Finset.range N, (c k : ℝ) / (4 : ℝ) ^ (k + 1)
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ N := by positivity
  have hsub : Set.Ioo (pN + (2 / 3 : ℝ) / (4 : ℝ) ^ N) (pN + 1 / (4 : ℝ) ^ N) ⊆
      achievementSet gnSeq := fun t ht ↦ by
    have hy : (t - pN) * (4 : ℝ) ^ N ∈ Set.Icc (2 / 3 : ℝ) 1 :=
      ⟨(div_le_iff₀ h4pos).mp (by linarith [ht.1]), (le_div_iff₀ h4pos).mp (by linarith [ht.2])⟩
    obtain ⟨d, hd, hds⟩ :=
      mem_achievementSet_gnSeq_iff_digits.mp (Icc_two_thirds_one_subset_achievementSet_gnSeq hy)
    refine mem_achievementSet_gnSeq_iff_digits.mpr ⟨fun k ↦ if k < N then c k else d (k - N),
      fun k ↦ by by_cases hk : k < N <;> simp [hk, hc, hd], ?_⟩
    have hs := summable_digit_terms (a := fun k ↦ if k < N then c k else d (k - N)) fun k ↦ by
      by_cases hk : k < N <;> simp [hk, digit_mem_le_five (hc k), digit_mem_le_five (hd _)]
    rw [← hs.sum_add_tsum_nat_add N,
      Finset.sum_congr rfl (g := fun k ↦ (c k : ℝ) / (4 : ℝ) ^ (k + 1))
        fun k hk ↦ by simp [Finset.mem_range.mp hk]]
    have htail : (∑' k : ℕ, ((if k + N < N then c (k + N) else d (k + N - N) : ℕ) : ℝ) /
        (4 : ℝ) ^ (k + N + 1)) = (∑' k : ℕ, (d k : ℝ) / (4 : ℝ) ^ (k + 1)) / (4 : ℝ) ^ N := by
      rw [← tsum_div_const]; refine tsum_congr fun k ↦ ?_
      simp only [show ¬ k + N < N by omega, ↓reduceIte, show k + N - N = k by omega]
      rw [div_div, ← pow_add, show k + 1 + N = k + N + 1 by omega]
    rw [htail, hds, mul_div_cancel_right₀ _ h4pos.ne']; dsimp [pN]; ring
  refine ⟨pN + (5 / 6 : ℝ) / (4 : ℝ) ^ N, interior_maximal hsub isOpen_Ioo
    ⟨by have := div_lt_div_of_pos_right (by norm_num : (2 / 3 : ℝ) < 5 / 6) h4pos; linarith,
     by have := div_lt_div_of_pos_right (by norm_num : (5 / 6 : ℝ) < 1) h4pos; linarith⟩, ?_⟩
  have htail := (summable_digit_terms fun k ↦ digit_mem_le_five (hc k)).sum_add_tsum_nat_add N
  have h0 : 0 ≤ ∑' k : ℕ, (c (k + N) : ℝ) / (4 : ℝ) ^ (k + N + 1) :=
    tsum_nonneg fun _ ↦ by positivity
  have h1 := tsum_digit_tail_bound (fun k ↦ digit_mem_le_five (hc k)) N
  have h56 : (5 / 6 : ℝ) / (4 : ℝ) ^ N ≤ (5 / 3 : ℝ) / (4 : ℝ) ^ N := by gcongr; norm_num
  rw [Real.dist_eq, abs_lt]; dsimp [pN] at htail ⊢
  constructor <;> linarith [show (0 : ℝ) ≤ (5 / 6 : ℝ) / (4 : ℝ) ^ N by positivity]

private lemma eq_one_of_int_add_eleven_twentyfourths_mem {m : ℤ}
    (hm : (m : ℝ) + 11 / 24 ∈ achievementSet gnSeq) : m = 1 := by
  have hIcc := achievementSet_gnSeq_subset_Icc hm
  have hgap : (m : ℝ) + 11 / 24 ≤ 5 / 12 ∨ 6 / 12 ≤ (m : ℝ) + 11 / 24 := by
    obtain ⟨a, ha, has⟩ := mem_achievementSet_gnSeq_iff_digits.mp hm
    rw [(summable_digit_terms fun k ↦ digit_mem_le_five (ha k)).tsum_eq_zero_add] at has
    have h0 : 0 ≤ ∑' k : ℕ, (a (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1 + 1) :=
      tsum_nonneg fun _ ↦ by positivity
    have h1 : (∑' k : ℕ, (a (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1 + 1)) ≤ 5 / 12 := by
      simpa only [pow_one, show (5 / 3 : ℝ) / 4 = 5 / 12 by norm_num] using
        tsum_digit_tail_bound (fun k ↦ digit_mem_le_five (ha k)) 1
    rcases ha 0 with h | h | h | h <;> [left; right; right; right] <;>
      · rw [h] at has; norm_num at has; linarith
  have : (-1 : ℤ) < m := by exact_mod_cast (by linarith [hIcc.1] : (-1 : ℝ) < m)
  have : m < (2 : ℤ) := by exact_mod_cast (by linarith [hIcc.2] : (m : ℝ) < 2)
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl; · norm_num at hgap
  · rfl

private lemma uniform_quarter_pow_of_finset {S : Finset ℝ} {a : ℝ}
    (hS : ∀ σ ∈ S, ∃ M : ℕ, ∃ z : ℤ, (4 : ℝ) ^ M * (a - σ) = (z : ℝ)) :
    ∃ M : ℕ, ∀ σ ∈ S, ∃ z : ℤ, (4 : ℝ) ^ M * (a - σ) = (z : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert σ₀ S _ ih =>
    obtain ⟨M₁, z₁, hz₁⟩ := hS σ₀ (Finset.mem_insert_self _ _)
    obtain ⟨M₂, hM₂⟩ := ih fun σ hσ ↦ hS σ (Finset.mem_insert_of_mem hσ)
    refine ⟨max M₁ M₂, fun σ hσ ↦ ?_⟩
    obtain ⟨M₀, z₀, hle, hz₀⟩ : ∃ (M₀ : ℕ) (z₀ : ℤ),
        M₀ ≤ max M₁ M₂ ∧ (4 : ℝ) ^ M₀ * (a - σ) = (z₀ : ℝ) := by
      rcases Finset.mem_insert.mp hσ with rfl | hσS
      · exact ⟨M₁, z₁, le_max_left _ _, hz₁⟩
      · obtain ⟨z₂, hz₂⟩ := hM₂ σ hσS; exact ⟨M₂, z₂, le_max_right _ _, hz₂⟩
    refine ⟨z₀ * 4 ^ (max M₁ M₂ - M₀), ?_⟩
    rw [show (4 : ℝ) ^ max M₁ M₂ = (4 : ℝ) ^ (max M₁ M₂ - M₀) * (4 : ℝ) ^ M₀ by
      rw [← pow_add, Nat.sub_add_cancel hle], mul_assoc, hz₀]; push_cast; ring

theorem isCantorval_iUnion_translate_gnSeq (F : Finset ℝ) (hF : F.Nonempty) :
    IsCantorval (⋃ σ ∈ F, (σ + ·) '' achievementSet gnSeq) := by
  classical
  let G := achievementSet gnSeq; let L := ⋃ σ ∈ F, (σ + ·) '' G
  have hG_comp := isCompact_achievementSet summable_gnSeq
  have hcomp : IsCompact L :=
    F.finite_toSet.isCompact_biUnion fun _ _ ↦ hG_comp.image (continuous_const.add continuous_id)
  have himg : ∀ σ : ℝ, (σ + ·) '' interior G = interior ((σ + ·) '' G) := fun σ ↦
    (Homeomorph.addLeft σ).image_interior G
  have hclos : closure (interior L) = L := by
    refine subset_antisymm (hcomp.isClosed.closure_subset_iff.mpr interior_subset) fun x hx ↦ ?_
    obtain ⟨σ, hσ, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hx; let h : ℝ ≃ₜ ℝ := Homeomorph.addLeft σ
    refine closure_mono (interior_mono (Set.subset_biUnion_of_mem
      (u := fun τ ↦ (τ + ·) '' G) hσ)) ?_
    rw [← himg, show (fun x : ℝ ↦ σ + x) = h from rfl, ← h.image_closure,
      closure_interior_achievementSet_gnSeq]; exact ⟨y, hy, rfl⟩
  rw [isCantorval_def]; refine ⟨hcomp,
    let ⟨σ, hσ⟩ := hF; ⟨σ + 0, mem_biUnion hσ ⟨0, zero_mem_achievementSet gnSeq, rfl⟩⟩, hclos,
    let ⟨σ, hσ⟩ := hF; ⟨σ + 5 / 6, interior_mono
      (Set.subset_biUnion_of_mem (u := fun τ ↦ (τ + ·) '' G) hσ) (himg σ ▸ ⟨5 / 6, interior_maximal
        (Set.Ioo_subset_Icc_self.trans Icc_two_thirds_one_subset_achievementSet_gnSeq)
        isOpen_Ioo ⟨by norm_num, by norm_num⟩, rfl⟩)⟩, ?_⟩
  intro a b hab hsub hopen; rw [isOpen_induced_iff] at hopen; obtain ⟨U, hUo, hUeq⟩ := hopen
  have hLU : L ∩ U = Set.Icc a b := Set.ext fun t ↦
    ⟨fun ⟨htL, htU⟩ ↦ by simpa using (congrArg (fun T : Set L ↦ (⟨t, htL⟩ : L) ∈ T) hUeq).mp htU,
     fun ht ↦ ⟨hsub ht, (congrArg (fun T : Set L ↦ (⟨t, hsub ht⟩ : L) ∈ T) hUeq).mpr ht⟩⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo a (hLU ▸ Set.left_mem_Icc.mpr hab.le).2
  let Fa := F.filter (fun σ ↦ a ∈ (σ + ·) '' G); let Fna := F.filter (fun σ ↦ a ∉ (σ + ·) '' G)
  have hFna_closed : IsClosed (⋃ σ ∈ Fna, (σ + ·) '' G) := Fna.finite_toSet.isClosed_biUnion
    fun _ _ ↦ (hG_comp.image (continuous_const.add continuous_id)).isClosed
  have ha_not : a ∉ ⋃ σ ∈ Fna, (σ + ·) '' G := by
    simp only [Fna, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    rintro ⟨σ, ⟨_, hnot⟩, hmem⟩; exact hnot hmem
  obtain ⟨δ, hδ, hball_na⟩ := Metric.isOpen_iff.mp hFna_closed.isOpen_compl a ha_not
  let b' : ℝ := min b (a + δ / 2); have hab' : a < b' := lt_min hab (by linarith)
  have hb'_sub : Set.Icc a b' ⊆ ⋃ σ ∈ Fa, (σ + ·) '' G := fun t ht ↦ by
    obtain ⟨σ, hσ, hmem⟩ := Set.mem_iUnion₂.mp (hsub ⟨ht.1, ht.2.trans (min_le_left _ _)⟩)
    by_cases hσa : a ∈ (σ + ·) '' G
    · exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hσ, hσa⟩) hmem
    · exfalso; have htb := ht.2.trans (min_le_right _ _)
      exact hball_na (Metric.mem_ball.mpr <| by rw [Real.dist_eq, abs_lt]; constructor <;>
        linarith [ht.1]) (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hσ, hσa⟩) hmem)
  by_cases hinf : ∃ σ ∈ Fa, ∃ c : ℕ → ℕ, (∀ k, c k ∈ ({0, 2, 3, 5} : Set ℕ)) ∧
      (∑' k : ℕ, (c k : ℝ) / (4 : ℝ) ^ (k + 1)) = a - σ ∧ {k : ℕ | c k ≠ 0}.Infinite
  · obtain ⟨σ, hσ, c, hc_mem, hc_sum, hc_inf⟩ := hinf
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hr (by norm_num : (0 : ℝ) < 5))
      (by norm_num : (1 / 4 : ℝ) < 1)
    have hN' : 5 / (4 : ℝ) ^ N < r := by
      have : 5 * (1 / 4 : ℝ) ^ N < 5 * (r / 5) := by gcongr
      rw [one_div_pow, ← mul_div_assoc, mul_one] at this; linarith
    obtain ⟨k, hk_nz, hk_ge⟩ := (hc_inf.sdiff (Finset.range N).finite_toSet).nonempty
    have hge : N ≤ k := not_lt.mp fun hlt ↦ hk_ge (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt))
    let c' : ℕ → ℕ := fun i ↦ if i = k then 0 else c i
    have hc'_mem : ∀ i, c' i ∈ ({0, 2, 3, 5} : Set ℕ) := fun i ↦ by
      by_cases hi : i = k <;> simp [c', hi, hc_mem i]
    have hsum_diff : (∑' i : ℕ, (c i : ℝ) / (4 : ℝ) ^ (i + 1)) -
        (∑' i : ℕ, (c' i : ℝ) / (4 : ℝ) ^ (i + 1)) = (c k : ℝ) / (4 : ℝ) ^ (k + 1) := by
      rw [← (summable_digit_terms fun i ↦ digit_mem_le_five (hc_mem i)).tsum_sub
        (summable_digit_terms fun i ↦ digit_mem_le_five (hc'_mem i)),
        show (fun i : ℕ ↦ (c i : ℝ) / (4 : ℝ) ^ (i + 1) - (c' i : ℝ) / (4 : ℝ) ^ (i + 1)) =
          fun i ↦ if i = k then (c k : ℝ) / (4 : ℝ) ^ (k + 1) else 0 by
            ext i; by_cases hi : i = k <;> simp [c', hi], tsum_ite_eq]
    have hk_pos : (0 : ℝ) < (c k : ℝ) / (4 : ℝ) ^ (k + 1) := by
      have : 0 < c k := Nat.pos_of_ne_zero hk_nz; positivity
    have hk_lt : (c k : ℝ) / (4 : ℝ) ^ (k + 1) < r := by
      have : (c k : ℝ) ≤ 5 := by exact_mod_cast digit_mem_le_five (hc_mem k)
      have : (4 : ℝ) ^ N ≤ (4 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact (by gcongr : (c k : ℝ) / (4 : ℝ) ^ (k + 1) ≤ 5 / (4 : ℝ) ^ N).trans_lt hN'
    have hyIcc : σ + ∑' i : ℕ, (c' i : ℝ) / (4 : ℝ) ^ (i + 1) ∈ Set.Icc a b :=
      hLU ▸ ⟨Set.mem_biUnion (Finset.mem_filter.mp hσ).1
          ⟨_, mem_achievementSet_gnSeq_iff_digits.mpr ⟨c', hc'_mem, rfl⟩, rfl⟩,
        hball <| by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
          linarith [hc_sum, hsum_diff]⟩
    linarith [hyIcc.1, hc_sum, hsum_diff]
  · push Not at hinf
    have hFa_pow : ∀ σ ∈ Fa, ∃ M : ℕ, ∃ z : ℤ, (4 : ℝ) ^ M * (a - σ) = (z : ℝ) := fun σ hσ ↦ by
      obtain ⟨y, hyG, hyσ⟩ := (Finset.mem_filter.mp hσ).2
      obtain ⟨c, hc_mem, hc_sum⟩ := mem_achievementSet_gnSeq_iff_digits.mp
        (by rwa [← show y = a - σ by dsimp only at hyσ; linarith] : a - σ ∈ G)
      have hfin : {k : ℕ | c k ≠ 0}.Finite := hinf σ hσ c hc_mem hc_sum
      let M : ℕ := hfin.toFinset.sup (fun i : ℕ ↦ i) + 1
      have hM : ∀ k ≥ M, c k = 0 := fun k hk ↦ by_contra fun hkz ↦ by
        have := Finset.le_sup (f := fun i : ℕ ↦ i) (hfin.mem_toFinset.mpr hkz); omega
      refine ⟨M, ∑ k ∈ Finset.range M, (c k : ℤ) * 4 ^ (M - 1 - k), ?_⟩
      rw [← hc_sum, tsum_eq_sum (s := Finset.range M) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk; simp [hM k hk], four_pow_mul_sum_range]
      push_cast; rfl
    obtain ⟨M, hM⟩ := uniform_quarter_pow_of_finset hFa_pow
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (lt_min hr (sub_pos.mpr hab'))
      (by norm_num : (1 / 4 : ℝ) < 1)
    let L' := M + K
    have hL' : (1 : ℝ) / (4 : ℝ) ^ L' < min r (b' - a) := by
      have : (4 : ℝ) ^ K ≤ (4 : ℝ) ^ L' := pow_le_pow_right₀ (by norm_num) (by omega)
      exact (by gcongr : (1 : ℝ) / (4 : ℝ) ^ L' ≤ 1 / (4 : ℝ) ^ K).trans_lt (by simpa using hK)
    let t := a + (11 / 24 : ℝ) / (4 : ℝ) ^ L'
    have ht_mem : t ∈ Set.Icc a b' := by
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ L' := by positivity
      have := div_lt_div_of_pos_right (by norm_num : (11 / 24 : ℝ) < 1) h4pos
      exact ⟨le_add_of_nonneg_right (by positivity),
        by dsimp [t]; linarith [hL'.trans_le (min_le_right r (b' - a))]⟩
    obtain ⟨σ, hσ, y, hyG, hyσ⟩ := Set.mem_iUnion₂.mp (hb'_sub ht_mem)
    obtain ⟨z, hz⟩ := hM σ hσ; let k : ℤ := z * 4 ^ K
    have hk_eq : (4 : ℝ) ^ L' * (a - σ) = (k : ℝ) := by
      dsimp [L', k]; rw [pow_add, mul_comm ((4 : ℝ) ^ M), mul_assoc, hz]; push_cast; ring
    have htsig : (4 : ℝ) ^ L' * (t - σ) = (k : ℝ) + 11 / 24 := by
      have h4pos : (4 : ℝ) ^ L' ≠ 0 := by positivity
      rw [show t - σ = (a - σ) + (11 / 24 : ℝ) / (4 : ℝ) ^ L' by dsimp [t]; ring, mul_add, hk_eq]
      field_simp
    obtain ⟨c, hc_mem, hc_sum⟩ := mem_achievementSet_gnSeq_iff_digits.mp hyG
    have hsplit : (4 : ℝ) ^ L' * (t - σ) =
        (∑ n ∈ Finset.range L', (c n : ℝ) * (4 : ℝ) ^ (L' - 1 - n)) +
          ∑' j : ℕ, (c (L' + j) : ℝ) / (4 : ℝ) ^ (j + 1) := by
      rw [show t - σ = ∑' n : ℕ, (c n : ℝ) / (4 : ℝ) ^ (n + 1) by dsimp only at hyσ; linarith,
        ← (summable_digit_terms fun n ↦ digit_mem_le_five (hc_mem n)).sum_add_tsum_nat_add L',
        mul_add, four_pow_mul_sum_range, ← tsum_mul_left]
      congr 1; refine tsum_congr fun j ↦ ?_; have h4 : (4 : ℝ) ^ L' ≠ 0 := by positivity
      rw [add_comm L' j, show (4 : ℝ) ^ (j + L' + 1) = (4 : ℝ) ^ L' * (4 : ℝ) ^ (j + 1) by
        rw [← pow_add]; congr 1; omega]; field_simp
    let Nint : ℕ := ∑ n ∈ Finset.range L', c n * 4 ^ (L' - 1 - n)
    have hNcast : (Nint : ℝ) = ∑ n ∈ Finset.range L', (c n : ℝ) * (4 : ℝ) ^ (L' - 1 - n) := by
      dsimp [Nint]; push_cast; rfl
    have hkN : k - Nint = 1 := eq_one_of_int_add_eleven_twentyfourths_mem <| by
      rw [show ((k - Nint : ℤ) : ℝ) + 11 / 24 = ∑' j : ℕ, (c (L' + j) : ℝ) / (4 : ℝ) ^ (j + 1) by
        push_cast; linarith [htsig, hsplit, hNcast]]
      exact mem_achievementSet_gnSeq_iff_digits.mpr ⟨fun j ↦ c (L' + j), fun j ↦ hc_mem _, rfl⟩
    have hrem : a - σ - 1 / (4 : ℝ) ^ L' =
        ∑ n ∈ Finset.range L', (c n : ℝ) / (4 : ℝ) ^ (n + 1) := by
      have h4pos : (4 : ℝ) ^ L' ≠ 0 := by positivity
      apply mul_left_cancel₀ h4pos
      rw [mul_sub, hk_eq, show (k : ℝ) - (4 : ℝ) ^ L' * (1 / (4 : ℝ) ^ L') = (k : ℝ) - 1 by
        field_simp, show (k : ℝ) - 1 = (Nint : ℝ) by exact_mod_cast (by omega : k - 1 = Nint),
        hNcast, four_pow_mul_sum_range]
    have hrem_mem : a - σ - 1 / (4 : ℝ) ^ L' ∈ G :=
      mem_achievementSet_gnSeq_iff_digits.mpr ⟨fun n ↦ if n < L' then c n else 0,
        fun n ↦ by by_cases hn : n < L' <;> simp [hn, hc_mem n], by
          rw [tsum_eq_sum (s := Finset.range L') fun n hn ↦ by
            rw [Finset.mem_range, not_lt] at hn; simp [not_lt.mpr hn], hrem]
          exact Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn]⟩
    have hy_new_Icc : a - 1 / (4 : ℝ) ^ L' ∈ Set.Icc a b := hLU ▸
      ⟨Set.mem_biUnion (Finset.mem_filter.mp hσ).1 ⟨_, hrem_mem, by ring⟩, hball <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hL'.trans_le (min_le_left r (b' - a)),
          show (0 : ℝ) < 1 / (4 : ℝ) ^ L' by positivity]⟩
    linarith [hy_new_Icc.1, show (0 : ℝ) < 1 / (4 : ℝ) ^ L' by positivity]

theorem isCantorval_achievementSet_gnSeq : IsCantorval (achievementSet gnSeq) := by
  rw [show achievementSet gnSeq = ⋃ σ ∈ ({0} : Finset ℝ), (σ + ·) '' achievementSet gnSeq by
    ext t; simp]
  exact isCantorval_iUnion_translate_gnSeq {0} (Finset.singleton_nonempty 0)

/-! ### Direct proof of `[BPW, Theorem 6.1]` -/

/-- The Bielas–Plewik–Walczyńska alternating-switching characterization of two distinct
`{0, 2, 3, 5}`-digit sequences `(a, b)` having equal base-`4` sums (oriented so `a n₀ = 2` and
`b n₀ = 3` at the first disagreement `n₀`). -/
def BPWTwoRep (a b : ℕ → ℕ) : Prop :=
  ∃ n : ℕ → ℕ∞, n 0 ≠ ⊤ ∧ (∀ k, n k < n (k + 1) ∨ (n k = ⊤ ∧ n (k + 1) = ⊤)) ∧
    (∀ k : ℕ, (k : ℕ∞) < n 0 → a k = b k) ∧ (∀ j : ℕ, n 0 = (j : ℕ∞) → a j = 2 ∧ b j = 3) ∧
    (∀ k j : ℕ, Odd k → n k = (j : ℕ∞) → a j = 5 ∧ b j = 0) ∧
    (∀ k j : ℕ, 0 < k → Even k → n k = (j : ℕ∞) → a j = 0 ∧ b j = 5) ∧
    (∀ k i : ℕ, n (2 * k) < (i : ℕ∞) → (i : ℕ∞) < n (2 * k + 1) →
      a i ∈ ({3, 5} : Set ℕ) ∧ (a i : ℤ) - (b i : ℤ) = 3) ∧
    (∀ k i : ℕ, n (2 * k + 1) < (i : ℕ∞) → (i : ℕ∞) < n (2 * k + 2) →
      a i ∈ ({0, 2} : Set ℕ) ∧ (b i : ℤ) - (a i : ℤ) = 3)

theorem bpwTwoRep_def (a b : ℕ → ℕ) :
    BPWTwoRep a b ↔
      ∃ n : ℕ → ℕ∞, n 0 ≠ ⊤ ∧ (∀ k, n k < n (k + 1) ∨ (n k = ⊤ ∧ n (k + 1) = ⊤)) ∧
        (∀ k : ℕ, (k : ℕ∞) < n 0 → a k = b k) ∧ (∀ j : ℕ, n 0 = (j : ℕ∞) → a j = 2 ∧ b j = 3) ∧
        (∀ k j : ℕ, Odd k → n k = (j : ℕ∞) → a j = 5 ∧ b j = 0) ∧
        (∀ k j : ℕ, 0 < k → Even k → n k = (j : ℕ∞) → a j = 0 ∧ b j = 5) ∧
        (∀ k i : ℕ, n (2 * k) < (i : ℕ∞) → (i : ℕ∞) < n (2 * k + 1) →
          a i ∈ ({3, 5} : Set ℕ) ∧ (a i : ℤ) - (b i : ℤ) = 3) ∧
        (∀ k i : ℕ, n (2 * k + 1) < (i : ℕ∞) → (i : ℕ∞) < n (2 * k + 2) →
          a i ∈ ({0, 2} : Set ℕ) ∧ (b i : ℤ) - (a i : ℤ) = 3) := Iff.rfl

private def digitRem (a b : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0 | k + 1 => 4 * digitRem a b k + (b k : ℤ) - (a k : ℤ)

private lemma digitRem_eq_zero_of_prefix {a b : ℕ → ℕ} {k : ℕ} (hpre : ∀ i < k, a i = b i) :
    digitRem a b k = 0 := by
  induction k with | zero => rfl | succ k ih =>
    rw [digitRem, ih fun i hi ↦ hpre i (Nat.lt_succ_of_lt hi), hpre k (Nat.lt_succ_self k)]; ring

private lemma digitRem_congr_left {a a' b : ℕ → ℕ} {k : ℕ} (h : ∀ i < k, a i = a' i) :
    digitRem a b k = digitRem a' b k := by
  induction k with | zero => rfl | succ k ih =>
    simp only [digitRem, ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)]

private lemma sum_sub_eq_digitRem (a b : ℕ → ℕ) (k : ℕ) :
    (∑ j ∈ Finset.range k, ((a j : ℝ) / (4 : ℝ) ^ (j + 1) - (b j : ℝ) / (4 : ℝ) ^ (j + 1))) =
      - (digitRem a b k : ℝ) / (4 : ℝ) ^ k := by
  induction k with | zero => simp [digitRem] | succ k ih =>
    rw [Finset.sum_range_succ, ih, digitRem]; push_cast
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    rw [pow_succ']; field_simp; ring

private lemma abs_digitRem_le_one {a b : ℕ → ℕ}
    (ha : ∀ k, a k ∈ ({0, 2, 3, 5} : Set ℕ)) (hb : ∀ k, b k ∈ ({0, 2, 3, 5} : Set ℕ))
    (heq : (∑' k : ℕ, (a k : ℝ) / (4 : ℝ) ^ (k + 1)) =
      ∑' k : ℕ, (b k : ℝ) / (4 : ℝ) ^ (k + 1)) (k : ℕ) : |digitRem a b k| ≤ 1 := by
  have hsa := summable_digit_terms fun i ↦ digit_mem_le_five (ha i)
  have hsb := summable_digit_terms fun i ↦ digit_mem_le_five (hb i)
  have hsd := hsa.sub hsb
  have htail_eq : (digitRem a b k : ℝ) / (4 : ℝ) ^ k =
      ∑' i : ℕ, ((a (i + k) : ℝ) / (4 : ℝ) ^ (i + k + 1) -
        (b (i + k) : ℝ) / (4 : ℝ) ^ (i + k + 1)) := by
    have hsplit := hsd.sum_add_tsum_nat_add k
    rw [hsa.tsum_sub hsb, heq, sub_self, sum_sub_eq_digitRem, neg_div] at hsplit; linarith
  have hst : Summable (fun i : ℕ ↦
      ‖(a (i + k) : ℝ) / (4 : ℝ) ^ (i + k + 1) - (b (i + k) : ℝ) / (4 : ℝ) ^ (i + k + 1)‖) := by
    simpa only [Real.norm_eq_abs] using ((summable_nat_add_iff k).mpr hsd).abs
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hle_div : |(digitRem a b k : ℝ) / (4 : ℝ) ^ k| ≤ (5 / 3 : ℝ) / (4 : ℝ) ^ k := by
    rw [htail_eq]
    have h2 := hst.tsum_le_tsum (fun i ↦ ?_)
      ((summable_geom_quarter_mul 5).div_const ((4 : ℝ) ^ k))
    · rw [tsum_div_const, tsum_geom_quarter_mul] at h2
      exact (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hst).trans h2
    · have h4p : (0 : ℝ) < (4 : ℝ) ^ (i + k + 1) := by positivity
      have ha5 : (a (i + k) : ℝ) ≤ 5 := by exact_mod_cast digit_mem_le_five (ha (i + k))
      have hb5 : (b (i + k) : ℝ) ≤ 5 := by exact_mod_cast digit_mem_le_five (hb (i + k))
      have habs : |(a (i + k) : ℝ) - (b (i + k) : ℝ)| ≤ 5 := abs_le.mpr
        ⟨by linarith [Nat.cast_nonneg (α := ℝ) (a (i + k))],
         by linarith [Nat.cast_nonneg (α := ℝ) (b (i + k))]⟩
      rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos h4p, div_div, ← pow_add,
        show i + 1 + k = i + k + 1 by omega]; gcongr
  rw [abs_div, abs_of_pos h4pos, div_le_div_iff_of_pos_right h4pos] at hle_div
  have hlt2Z : |digitRem a b k| < 2 := by
    exact_mod_cast (by linarith : |(digitRem a b k : ℝ)| < 2)
  omega

private lemma digit_pair_eq_or_two_three {x y : ℕ} (hx : x ∈ ({0, 2, 3, 5} : Set ℕ))
    (hy : y ∈ ({0, 2, 3, 5} : Set ℕ)) (hle : |(y : ℤ) - x| ≤ 1) (hne : x ≠ y) :
    (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) := by
  rw [abs_le] at hle
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> omega

private lemma digitRem_step_one {x y : ℕ} (hx : x ∈ ({0, 2, 3, 5} : Set ℕ))
    (hy : y ∈ ({0, 2, 3, 5} : Set ℕ)) (hnext : |4 + (y : ℤ) - x| ≤ 1) :
    (x ∈ ({3, 5} : Set ℕ) ∧ (x : ℤ) - y = 3 ∧ 4 + (y : ℤ) - x = 1) ∨
      (x = 5 ∧ y = 0 ∧ 4 + (y : ℤ) - x = -1) := by
  rw [abs_le] at hnext
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first | omega | simp

private lemma digitRem_step_neg_one {x y : ℕ} (hx : x ∈ ({0, 2, 3, 5} : Set ℕ))
    (hy : y ∈ ({0, 2, 3, 5} : Set ℕ)) (hnext : |-4 + (y : ℤ) - x| ≤ 1) :
    (x ∈ ({0, 2} : Set ℕ) ∧ (y : ℤ) - x = 3 ∧ -4 + (y : ℤ) - x = -1) ∨
      (x = 0 ∧ y = 5 ∧ -4 + (y : ℤ) - x = 1) := by
  rw [abs_le] at hnext
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first | omega | simp

private lemma digitRem_abs_one_step {a b : ℕ → ℕ} (ha : ∀ k, a k ∈ ({0, 2, 3, 5} : Set ℕ))
    (hb : ∀ k, b k ∈ ({0, 2, 3, 5} : Set ℕ))
    (hsum : (∑' i : ℕ, (a i : ℝ) / (4 : ℝ) ^ (i + 1)) =
      ∑' i : ℕ, (b i : ℝ) / (4 : ℝ) ^ (i + 1))
    {j : ℕ} (hj : |digitRem a b j| = 1) : |digitRem a b (j + 1)| = 1 := by
  have hle := abs_digitRem_le_one ha hb hsum (j + 1); rw [digitRem] at hle ⊢
  rcases eq_or_eq_neg_of_abs_eq hj with h1 | h1
  · rw [h1, mul_one] at hle ⊢
    rcases digitRem_step_one (ha j) (hb j) hle with ⟨_, _, hr⟩ | ⟨_, _, hr⟩ <;> simp [hr]
  · rw [h1, mul_neg_one] at hle ⊢
    rcases digitRem_step_neg_one (ha j) (hb j) hle with ⟨_, _, hr⟩ | ⟨_, _, hr⟩ <;> simp [hr]

private lemma bpw_pair_contra {k : ℕ} {u v w : ℕ → ℕ}
    (hu : ∀ i, u i ∈ ({0, 2, 3, 5} : Set ℕ)) (hv : ∀ i, v i ∈ ({0, 2, 3, 5} : Set ℕ))
    (hw : ∀ i, w i ∈ ({0, 2, 3, 5} : Set ℕ))
    (huv_sum : (∑' i : ℕ, (u i : ℝ) / (4 : ℝ) ^ (i + 1)) =
      ∑' i : ℕ, (v i : ℝ) / (4 : ℝ) ^ (i + 1))
    (huw_sum : (∑' i : ℕ, (u i : ℝ) / (4 : ℝ) ^ (i + 1)) =
      ∑' i : ℕ, (w i : ℝ) / (4 : ℝ) ^ (i + 1))
    (hpre : ∀ i < k, u i = v i ∧ v i = w i) (huvk : u k = v k) (huwk : u k ≠ w k)
    (huv_ne : u ≠ v) : False := by
  classical
  have hdiff_uv : ∃ m : ℕ, u m ≠ v m := Function.ne_iff.mp huv_ne
  let m := Nat.find hdiff_uv
  have hm_pre : ∀ i < m, u i = v i := fun i hi ↦ not_not.mp (Nat.find_min hdiff_uv hi)
  have hm_ne : u m ≠ v m := Nat.find_spec hdiff_uv
  have hkm : k + 1 ≤ m := by
    by_contra hltm; rcases lt_or_eq_of_le (by omega : m ≤ k) with h | rfl
    · exact hm_ne (hpre m h).1
    · exact hm_ne huvk
  have hRuv_m1 := abs_digitRem_le_one hu hv huv_sum (m + 1)
  rw [digitRem, digitRem_eq_zero_of_prefix hm_pre, mul_zero, zero_add] at hRuv_m1
  have huv_23 := digit_pair_eq_or_two_three (hu m) (hv m) hRuv_m1 hm_ne
  have hRuw_k1 : |digitRem u w (k + 1)| = 1 := by
    have hle := abs_digitRem_le_one hu hw huw_sum (k + 1)
    rw [digitRem, digitRem_eq_zero_of_prefix fun i hi ↦ (hpre i hi).1.trans (hpre i hi).2,
      mul_zero, zero_add] at hle ⊢
    rcases digit_pair_eq_or_two_three (hu k) (hw k) hle huwk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [h1, h2]
  have hRuw_nz : ∀ j ≥ k + 1, |digitRem u w j| = 1 := fun j hj ↦ by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le hj with hjk | _
      · rwa [show j + 1 = k + 1 by omega]
      · exact digitRem_abs_one_step hu hw huw_sum (ih (by omega))
  have huw_m1 := abs_digitRem_le_one hu hw huw_sum (m + 1)
  have hvw_m1 := abs_digitRem_le_one hv hw (huv_sum.symm.trans huw_sum) (m + 1)
  rw [digitRem] at huw_m1 hvw_m1
  rw [digitRem_congr_left fun i hi ↦ (hm_pre i hi).symm] at hvw_m1
  rw [abs_le] at huw_m1 hvw_m1; have hw_le5 : w m ≤ 5 := digit_mem_le_five (hw m)
  rcases eq_or_eq_neg_of_abs_eq (hRuw_nz m hkm) with hs | hs <;> rw [hs] at huw_m1 hvw_m1
  · rcases huv_23 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rcases huv_23 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem gnSeq_cardinalFun_le_two (t : ℝ) : cardinalFun gnSeq t ≤ 2 := by
  by_contra hlt; rw [cardinalFun_def] at hlt
  let α := {ε : {n : ℕ // gnSeq n ≠ 0} → Bool // subsum gnSeq ε = t}
  have hex3 : ∃ x y z : α, x ≠ y ∧ y ≠ z ∧ x ≠ z := by
    classical
    by_contra hno; push Not at hno; refine hlt ?_
    rcases isEmpty_or_nonempty α with hem | hne
    · simp
    · obtain ⟨x⟩ := hne
      by_cases hall : ∀ z : α, z = x
      · exact (Cardinal.mk_le_of_injective (f := fun _ : α ↦ ()) fun u v _ ↦
          (hall u).trans (hall v).symm).trans (by simp)
      · obtain ⟨y, hyx⟩ := not_forall.mp hall
        have hy : ∀ z : α, z = x ∨ z = y := fun z ↦ by_contra fun hne ↦ by
          push Not at hne; exact (Ne.symm hne.1) (hno x y z (Ne.symm hyx) (Ne.symm hne.2))
        exact (Cardinal.mk_le_of_injective (f := fun z : α ↦ decide (z = x)) fun u v huv ↦ by
          rcases hy u with rfl | rfl <;> rcases hy v with rfl | rfl <;> simp_all).trans (by simp)
  obtain ⟨⟨ε₁, hε₁⟩, ⟨ε₂, hε₂⟩, ⟨ε₃, hε₃⟩, h12, h23, h13⟩ := hex3
  let a := gnDigits ε₁; let b := gnDigits ε₂; let c := gnDigits ε₃
  have ha := gnDigits_mem ε₁; have hb := gnDigits_mem ε₂; have hc := gnDigits_mem ε₃
  have hab_ne : a ≠ b := fun h ↦ h12 (Subtype.ext (gnDigits_injective h))
  have hbc_ne : b ≠ c := fun h ↦ h23 (Subtype.ext (gnDigits_injective h))
  have hac_ne : a ≠ c := fun h ↦ h13 (Subtype.ext (gnDigits_injective h))
  have hSa := (subsum_gnSeq_eq_tsum_gnDigits ε₁).symm.trans hε₁
  have hSb := (subsum_gnSeq_eq_tsum_gnDigits ε₂).symm.trans hε₂
  have hSc := (subsum_gnSeq_eq_tsum_gnDigits ε₃).symm.trans hε₃
  have hdiff_ex : ∃ n : ℕ, ¬ (a n = b n ∧ b n = c n) := by
    by_contra hall; push Not at hall; exact hab_ne (funext fun n ↦ (hall n).1)
  classical
  let k := Nat.find hdiff_ex
  have hk_pre : ∀ i < k, a i = b i ∧ b i = c i := fun i hi ↦ not_not.mp (Nat.find_min hdiff_ex hi)
  have hk_not : ¬ (a k = b k ∧ b k = c k) := Nat.find_spec hdiff_ex
  have hstep : ∀ {u v : ℕ → ℕ}, (∀ i, u i ∈ ({0, 2, 3, 5} : Set ℕ)) →
      (∀ i, v i ∈ ({0, 2, 3, 5} : Set ℕ)) →
      (∑' i : ℕ, (u i : ℝ) / (4 : ℝ) ^ (i + 1)) = (∑' i : ℕ, (v i : ℝ) / (4 : ℝ) ^ (i + 1)) →
      (∀ i < k, u i = v i) → |(v k : ℤ) - u k| ≤ 1 := fun hu hv huv hpre ↦ by
    have h := abs_digitRem_le_one hu hv huv (k + 1)
    rwa [digitRem, digitRem_eq_zero_of_prefix hpre, mul_zero, zero_add] at h
  have hab_k1 := hstep ha hb (hSa.trans hSb.symm) fun i hi ↦ (hk_pre i hi).1
  have hbc_k1 := hstep hb hc (hSb.trans hSc.symm) fun i hi ↦ (hk_pre i hi).2
  have hac_k1 := hstep ha hc (hSa.trans hSc.symm) fun i hi ↦ (hk_pre i hi).1.trans (hk_pre i hi).2
  by_cases hab : a k = b k
  · exact bpw_pair_contra ha hb hc (hSa.trans hSb.symm) (hSa.trans hSc.symm) hk_pre hab
      (fun h ↦ hk_not ⟨hab, hab.symm.trans h⟩) hab_ne
  · by_cases hac : a k = c k
    · exact bpw_pair_contra ha hc hb (hSa.trans hSc.symm) (hSa.trans hSb.symm)
        (fun i hi ↦ ⟨(hk_pre i hi).1.trans (hk_pre i hi).2, (hk_pre i hi).2.symm⟩) hac hab hac_ne
    · by_cases hbc : b k = c k
      · exact bpw_pair_contra hb hc ha (hSb.trans hSc.symm) (hSb.trans hSa.symm)
          (fun i hi ↦ ⟨(hk_pre i hi).2, ((hk_pre i hi).1.trans (hk_pre i hi).2).symm⟩)
          hbc (Ne.symm hab) hbc_ne
      · rcases digit_pair_eq_or_two_three (ha k) (hb k) hab_k1 hab with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases digit_pair_eq_or_two_three (hb k) (hc k) hbc_k1 hbc with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases digit_pair_eq_or_two_three (ha k) (hc k) hac_k1 hac with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma enat_succ_le_of_lt {k : ℕ} {x : ℕ∞} (h : (k : ℕ∞) < x) :
    ((k + 1 : ℕ) : ℕ∞) ≤ x := by
  cases x with
  | top => exact le_top
  | coe m => exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast h)

private lemma sum_eq_of_bpwTwoRep {a b : ℕ → ℕ}
    (ha : ∀ k, a k ∈ ({0, 2, 3, 5} : Set ℕ)) (hb : ∀ k, b k ∈ ({0, 2, 3, 5} : Set ℕ))
    (hbpw : BPWTwoRep a b) :
    (∑' k : ℕ, (a k : ℝ) / (4 : ℝ) ^ (k + 1)) =
      ∑' k : ℕ, (b k : ℝ) / (4 : ℝ) ^ (k + 1) := by
  rw [bpwTwoRep_def] at hbpw; obtain ⟨n, hn0, hmono, h1, h2, h3, h4, h5, h6⟩ := hbpw
  have hinv : ∀ m : ℕ, ((m : ℕ∞) ≤ n 0 ∧ digitRem a b m = 0) ∨
      (∃ k, n (2 * k) < (m : ℕ∞) ∧ (m : ℕ∞) ≤ n (2 * k + 1) ∧ digitRem a b m = 1) ∨
      (∃ k, n (2 * k + 1) < (m : ℕ∞) ∧ (m : ℕ∞) ≤ n (2 * k + 2) ∧ digitRem a b m = -1) := by
    intro m; induction m with
    | zero => exact Or.inl ⟨zero_le, rfl⟩
    | succ m ih =>
      rcases ih with ⟨hm_le, hRm⟩ | ⟨k, hk1, hk2, hRm⟩ | ⟨k, hk1, hk2, hRm⟩
      · rcases lt_or_eq_of_le hm_le with hm_lt | hm_eq
        · exact Or.inl ⟨enat_succ_le_of_lt hm_lt, by rw [digitRem, hRm, h1 m hm_lt]; ring⟩
        · obtain ⟨ha2, hb3⟩ := h2 m hm_eq.symm
          exact Or.inr (Or.inl ⟨0, by rw [mul_zero, ← hm_eq]; exact_mod_cast Nat.lt_succ_self m,
            enat_succ_le_of_lt (hm_eq.symm ▸ (hmono 0).elim id fun ⟨h, _⟩ ↦ absurd h hn0),
            by rw [digitRem, hRm, ha2, hb3]; norm_num⟩)
      · rcases lt_or_eq_of_le hk2 with hk_lt | hk_eq
        · obtain ⟨_, _⟩ := h5 k m hk1 hk_lt
          exact Or.inr (Or.inl ⟨k, hk1.trans (by exact_mod_cast Nat.lt_succ_self m),
            enat_succ_le_of_lt hk_lt, by rw [digitRem, hRm]; omega⟩)
        · obtain ⟨ha5, hb0⟩ := h3 (2 * k + 1) m (by simp) hk_eq.symm
          exact Or.inr (Or.inr ⟨k, by rw [← hk_eq]; exact_mod_cast Nat.lt_succ_self m,
            enat_succ_le_of_lt (hk_eq.symm ▸ (hmono (2 * k + 1)).elim id
              fun ⟨h, _⟩ ↦ absurd h (hk_eq ▸ WithTop.coe_ne_top)),
            by rw [digitRem, hRm, ha5, hb0]; norm_num⟩)
      · rcases lt_or_eq_of_le hk2 with hk_lt | hk_eq
        · obtain ⟨_, _⟩ := h6 k m hk1 hk_lt
          exact Or.inr (Or.inr ⟨k, hk1.trans (by exact_mod_cast Nat.lt_succ_self m),
            enat_succ_le_of_lt hk_lt, by rw [digitRem, hRm]; omega⟩)
        · obtain ⟨ha0, hb5⟩ := h4 (2 * k + 2) m (by omega) (even_two_mul (k + 1)) hk_eq.symm
          have hlt := (hmono (2 * k + 2)).elim id
            fun ⟨h, _⟩ ↦ absurd h (hk_eq ▸ WithTop.coe_ne_top)
          exact Or.inr (Or.inl ⟨k + 1, by
              rw [show 2 * (k + 1) = 2 * k + 2 by omega, ← hk_eq]
              exact_mod_cast Nat.lt_succ_self m,
            show ((m + 1 : ℕ) : ℕ∞) ≤ n (2 * (k + 1) + 1) from
              (show 2 * (k + 1) + 1 = 2 * k + 3 by omega) ▸ enat_succ_le_of_lt (hk_eq.symm ▸ hlt),
            by rw [digitRem, hRm, ha0, hb5]; norm_num⟩)
  have hR_bound : ∀ m, |digitRem a b m| ≤ 1 := fun m ↦ by
    rcases hinv m with ⟨_, hm⟩ | ⟨_, _, _, hm⟩ | ⟨_, _, _, hm⟩ <;> simp [hm]
  have hsa := summable_digit_terms fun k ↦ digit_mem_le_five (ha k)
  have hsb := summable_digit_terms fun k ↦ digit_mem_le_five (hb k)
  have htsum0 := tendsto_nhds_unique
    (((hsa.sub hsb).hasSum.tendsto_sum_nat).congr fun N ↦ sum_sub_eq_digitRem a b N) <|
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ by
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ N := by positivity
      rw [Real.norm_eq_abs, neg_div, abs_neg, abs_div, abs_of_pos h4pos, one_div_pow]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hR_bound N) h4pos.le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
  rw [hsa.tsum_sub hsb] at htsum0; linarith

private lemma bpwTwoRep_of_eq_first {a b : ℕ → ℕ}
    (ha : ∀ k, a k ∈ ({0, 2, 3, 5} : Set ℕ)) (hb : ∀ k, b k ∈ ({0, 2, 3, 5} : Set ℕ))
    (heq : (∑' k : ℕ, (a k : ℝ) / (4 : ℝ) ^ (k + 1)) =
      ∑' k : ℕ, (b k : ℝ) / (4 : ℝ) ^ (k + 1))
    {n₀ : ℕ} (hpre : ∀ i < n₀, a i = b i) (ha2 : a n₀ = 2) (hb3 : b n₀ = 3) :
    BPWTwoRep a b := by
  classical
  let R := digitRem a b
  have hR_bound := abs_digitRem_le_one ha hb heq
  have hR_n0_succ : R (n₀ + 1) = 1 := by
    dsimp [R]; rw [digitRem, digitRem_eq_zero_of_prefix hpre, ha2, hb3]; norm_num
  let nextSwOpt : Option ℕ → Option ℕ
    | none => none
    | some k => if h : ∃ p : ℕ, k < p ∧ R p ≠ R (p + 1) then some (Nat.find h) else none
  let nOpt : ℕ → Option ℕ := Nat.rec (some n₀) (fun _ prev ↦ nextSwOpt prev)
  let n (k : ℕ) : ℕ∞ := (nOpt k).elim ⊤ Nat.cast
  have hn_zero : n 0 = (n₀ : ℕ∞) := rfl
  have hnOpt_succ : ∀ k, nOpt (k + 1) = nextSwOpt (nOpt k) := fun _ ↦ rfl
  have hn_some : ∀ {k m : ℕ}, n k = (m : ℕ∞) → nOpt k = some m := fun {k m} hm ↦ by
    cases hnk : nOpt k with
    | none => simp [n, hnk] at hm
    | some m' =>
      simp only [n, hnk, Option.elim_some] at hm; exact congrArg some (by exact_mod_cast hm)
  have hmono : ∀ k, n k < n (k + 1) ∨ (n k = ⊤ ∧ n (k + 1) = ⊤) := fun k ↦ by
    cases hnk : nOpt k with
    | none => exact Or.inr ⟨by simp [n, hnk], by simp [n, hnOpt_succ, hnk, nextSwOpt]⟩
    | some m =>
      left; dsimp [n]; rw [hnOpt_succ, hnk]; dsimp [nextSwOpt]; split_ifs with h
      · simp only [Option.elim_some]; exact_mod_cast (Nat.find_spec h).1
      · simp
  have hconst_gap : ∀ {m : ℕ} (j : ℕ), m < j →
      (∀ p, nextSwOpt (some m) = some p → j ≤ p) → |R (m + 1)| = 1 → R j = R (m + 1) := by
    intro m j hmj hjnext hRm1; induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hmj) with rfl | hjgt; · rfl
      have hne : R j = R (j + 1) := by
        by_contra hsw; dsimp [nextSwOpt] at hjnext; split_ifs at hjnext with hex
        · exact Nat.find_min hex (by have := hjnext _ rfl; omega) ⟨hjgt, hsw⟩
        · exact hex ⟨j, hjgt, hsw⟩
      rw [← hne]; exact ih hjgt fun p hp ↦ (Nat.le_succ j).trans (hjnext p hp)
  have hR_inv : ∀ k (m : ℕ), nOpt k = some m →
      R (m + 1) = (if Even k then 1 else -1) ∧ (0 < k → R m = if Even k then -1 else 1) := by
    intro k; induction k with
    | zero =>
      intro m hm; obtain rfl : n₀ = m := Option.some.inj hm
      exact ⟨by simpa using hR_n0_succ, fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
    | succ k ih =>
      intro m hm; rw [hnOpt_succ] at hm; cases hnk : nOpt k with
      | none => rw [hnk] at hm; simp [nextSwOpt] at hm
      | some m₀ =>
        rw [hnk] at hm; dsimp [nextSwOpt] at hm; split_ifs at hm with hex
        · have hm_eq := Option.some.inj hm
          have hp_ge : ∀ p, nextSwOpt (some m₀) = some p → m ≤ p := fun p hp ↦ by
            dsimp [nextSwOpt] at hp; split_ifs at hp
            exact (hm_eq.symm.trans (Option.some.inj hp)).le
          obtain ⟨ih1, _⟩ := ih m₀ hnk
          have hRm1_abs : |R (m₀ + 1)| = 1 := by rw [ih1]; split_ifs <;> norm_num
          have hRm : R m = R (m₀ + 1) :=
            hconst_gap m (hm_eq ▸ (Nat.find_spec hex).1) hp_ge hRm1_abs
          have hRm1 : |R (m + 1)| = 1 := digitRem_abs_one_step ha hb heq
            (by dsimp [R] at hRm; rw [hRm]; exact hRm1_abs)
          have hspec : R m ≠ R (m + 1) := hm_eq ▸ (Nat.find_spec hex).2
          rcases eq_or_eq_neg_of_abs_eq hRm1 with hRm1_eq | hRm1_eq <;>
            by_cases hev : Even k <;> simp only [hev, ↓reduceIte] at ih1 <;> rw [ih1] at hRm
          · exact absurd (hRm.trans hRm1_eq.symm) hspec
          · simp [Nat.even_add_one, hev, hRm, hRm1_eq]
          · simp [Nat.even_add_one, hev, hRm, hRm1_eq]
          · exact absurd (hRm.trans hRm1_eq.symm) hspec
  have hR_gap : ∀ k i : ℕ, n k < (i : ℕ∞) → (i : ℕ∞) < n (k + 1) →
      R i = (if Even k then 1 else -1) ∧ R (i + 1) = R i := by
    intro k i hi1 hi2; cases hnk : nOpt k with
    | none => simp [n, hnk] at hi1
    | some m =>
      have hmi : m < i := by simp only [n, hnk, Option.elim_some] at hi1; exact_mod_cast hi1
      have hRm1 := (hR_inv k m hnk).1
      have hRm1_abs : |R (m + 1)| = 1 := by rw [hRm1]; split_ifs <;> norm_num
      have hi1_le : ∀ p, nextSwOpt (some m) = some p → i + 1 ≤ p := fun p hp ↦ by
        have hn1 : n (k + 1) = (p : ℕ∞) := by simp [n, hnOpt_succ, hnk, hp]
        rw [hn1] at hi2; exact_mod_cast hi2
      have hRi := (hconst_gap i hmi (fun p hp ↦ (Nat.le_succ i).trans (hi1_le p hp))
        hRm1_abs).trans hRm1
      exact ⟨hRi, (hconst_gap (i + 1) (by omega) hi1_le hRm1_abs).trans hRm1 |>.trans hRi.symm⟩
  have hstep1 : ∀ {idx}, R idx = 1 → (R (idx + 1) = -1 → a idx = 5 ∧ b idx = 0) ∧
      (R (idx + 1) = 1 → a idx ∈ ({3, 5} : Set ℕ) ∧ (a idx : ℤ) - b idx = 3) := by
    intro idx hRi; have hle : |R (idx + 1)| ≤ 1 := hR_bound (idx + 1)
    dsimp [R] at hle ⊢; rw [digitRem, show digitRem a b idx = 1 from hRi, mul_one] at hle ⊢
    rcases digitRem_step_one (ha idx) (hb idx) hle with ⟨hm, hd, _⟩ | ⟨h5, h0, _⟩
    · exact ⟨fun _ ↦ by omega, fun _ ↦ ⟨hm, hd⟩⟩
    · exact ⟨fun _ ↦ ⟨h5, h0⟩, fun _ ↦ by omega⟩
  have hstepN1 : ∀ {idx}, R idx = -1 → (R (idx + 1) = 1 → a idx = 0 ∧ b idx = 5) ∧
      (R (idx + 1) = -1 → a idx ∈ ({0, 2} : Set ℕ) ∧ (b idx : ℤ) - a idx = 3) := by
    intro idx hRi; have hle : |R (idx + 1)| ≤ 1 := hR_bound (idx + 1)
    dsimp [R] at hle ⊢; rw [digitRem, show digitRem a b idx = -1 from hRi, mul_neg_one] at hle ⊢
    rcases digitRem_step_neg_one (ha idx) (hb idx) hle with ⟨hm, hd, _⟩ | ⟨h0, h5, _⟩
    · exact ⟨fun _ ↦ by omega, fun _ ↦ ⟨hm, hd⟩⟩
    · exact ⟨fun _ ↦ ⟨h0, h5⟩, fun _ ↦ by omega⟩
  rw [bpwTwoRep_def]; refine ⟨n, by simp [hn_zero], hmono,
    fun k hk ↦ hpre k (by rw [hn_zero] at hk; exact_mod_cast hk),
    fun j hj ↦ by rw [hn_zero] at hj; obtain rfl : n₀ = j := by exact_mod_cast hj
                  exact ⟨ha2, hb3⟩, ?_, ?_, ?_, ?_⟩
  · intro k j hkodd hnj; obtain ⟨hRj1, hRj⟩ := hR_inv k j (hn_some hnj)
    simp only [Nat.not_even_iff_odd.mpr hkodd, ↓reduceIte] at hRj hRj1
    exact (hstep1 (hRj (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hkodd))).1 hRj1
  · intro k j hkpos hkev hnj; obtain ⟨hRj1, hRj⟩ := hR_inv k j (hn_some hnj)
    simp only [hkev, ↓reduceIte] at hRj hRj1; exact (hstepN1 (hRj hkpos)).1 hRj1
  · intro k i hi1 hi2; obtain ⟨hRi, hRi1⟩ := hR_gap (2 * k) i hi1 hi2
    simp only [even_two_mul k, ↓reduceIte] at hRi hRi1; exact (hstep1 hRi).2 (hRi1.trans hRi)
  · intro k i hi1 hi2; obtain ⟨hRi, hRi1⟩ := hR_gap (2 * k + 1) i hi1 hi2
    simp only [show ¬ Even (2 * k + 1) by simp, ↓reduceIte] at hRi hRi1
    exact (hstepN1 hRi).2 (hRi1.trans hRi)

/-- Two distinct `{0, 2, 3, 5}`-digit sequences represent the same Guthrie–Nymann subsum if and
only if one satisfies `BPWTwoRep` with respect to the other. -/
theorem gnSeq_two_representations_iff {a b : ℕ → ℕ}
    (ha : ∀ k, a k ∈ ({0, 2, 3, 5} : Set ℕ))
    (hb : ∀ k, b k ∈ ({0, 2, 3, 5} : Set ℕ)) (hne : a ≠ b) :
    (∑' k : ℕ, (a k : ℝ) / (4 : ℝ) ^ (k + 1)) =
        (∑' k : ℕ, (b k : ℝ) / (4 : ℝ) ^ (k + 1)) ↔
      BPWTwoRep a b ∨ BPWTwoRep b a := by
  constructor
  · intro heq; classical
    have hex : ∃ k : ℕ, a k ≠ b k := Function.ne_iff.mp hne
    let n₀ := Nat.find hex
    have hpre : ∀ i < n₀, a i = b i := fun i hi ↦ not_not.mp (Nat.find_min hex hi)
    have hle := abs_digitRem_le_one ha hb heq (n₀ + 1)
    rw [digitRem, digitRem_eq_zero_of_prefix hpre, mul_zero, zero_add] at hle
    rcases digit_pair_eq_or_two_three (ha n₀) (hb n₀) hle (Nat.find_spec hex) with
        ⟨ha2, hb3⟩ | ⟨ha3, hb2⟩
    · exact Or.inl (bpwTwoRep_of_eq_first ha hb heq hpre ha2 hb3)
    · exact Or.inr (bpwTwoRep_of_eq_first hb ha heq.symm (fun i hi ↦ (hpre i hi).symm) hb2 ha3)
  · rintro (h | h) <;>
      [exact sum_eq_of_bpwTwoRep ha hb h; exact (sum_eq_of_bpwTwoRep hb ha h).symm]

/-- Oriented two-representation characterization for `{0, 2, 3, 5}`-digit base-`4` sums when
`a n₀ < b n₀` at the first disagreement `n₀`. -/
theorem gnSeq_two_representations_oriented_iff {a b : ℕ → ℕ}
    (ha : ∀ k, a k ∈ ({0, 2, 3, 5} : Set ℕ))
    (hb : ∀ k, b k ∈ ({0, 2, 3, 5} : Set ℕ))
    {n₀ : ℕ} (hpre : ∀ k < n₀, a k = b k) (hlt : a n₀ < b n₀) :
    (∑' k : ℕ, (a k : ℝ) / (4 : ℝ) ^ (k + 1)) =
        (∑' k : ℕ, (b k : ℝ) / (4 : ℝ) ^ (k + 1)) ↔
      BPWTwoRep a b := by
  rw [gnSeq_two_representations_iff ha hb fun h ↦ lt_irrefl _ (h ▸ hlt)]
  refine ⟨fun h ↦ h.elim id fun hba ↦ False.elim ?_, Or.inl⟩
  rw [bpwTwoRep_def] at hba; obtain ⟨n, hn0, _, hbpre, hb2, _⟩ := hba
  obtain ⟨m₀, hm₀⟩ := WithTop.ne_top_iff_exists.mp hn0; obtain ⟨_, _⟩ := hb2 m₀ hm₀.symm
  rcases lt_trichotomy m₀ n₀ with hltm | rfl | hgtm
  · have := hpre m₀ hltm; omega
  · omega
  · have := hbpre n₀ (hm₀.symm ▸ WithTop.coe_lt_coe.mpr hgtm); omega

private lemma cardinalFun_gnSeq_eq_two_fin {t : ℝ} {m : ℕ}
    (v₁ : Fin m → ℕ) (d₁ : ℕ) (v₂ : Fin m → ℕ) (d₂ : ℕ)
    (hv₁ : ∀ i, v₁ i ∈ ({0, 2, 3, 5} : Finset ℕ)) (hd₁ : d₁ ∈ ({0, 2, 3, 5} : Finset ℕ))
    (hv₂ : ∀ i, v₂ i ∈ ({0, 2, 3, 5} : Finset ℕ)) (hd₂ : d₂ ∈ ({0, 2, 3, 5} : Finset ℕ))
    (j : Fin m) (hj : v₁ j ≠ v₂ j)
    (hs₁ : (∑ i : Fin m, (v₁ i : ℝ) / (4 : ℝ) ^ (i.1 + 1)) +
      (d₁ : ℝ) / (3 * (4 : ℝ) ^ m) = t)
    (hs₂ : (∑ i : Fin m, (v₂ i : ℝ) / (4 : ℝ) ^ (i.1 + 1)) +
      (d₂ : ℝ) / (3 * (4 : ℝ) ^ m) = t) : cardinalFun gnSeq t = 2 := by
  have toS : ∀ {k : ℕ}, k ∈ ({0, 2, 3, 5} : Finset ℕ) → k ∈ ({0, 2, 3, 5} : Set ℕ) := by simp
  obtain ⟨ε₁, hε₁⟩ := exists_selector_of_digits (a := finPrefixConst v₁ d₁) fun k ↦ by
    dsimp [finPrefixConst]; split_ifs with h <;> [exact toS (hv₁ ⟨k, h⟩); exact toS hd₁]
  obtain ⟨ε₂, hε₂⟩ := exists_selector_of_digits (a := finPrefixConst v₂ d₂) fun k ↦ by
    dsimp [finPrefixConst]; split_ifs with h <;> [exact toS (hv₂ ⟨k, h⟩); exact toS hd₂]
  have hε_ne : ε₁ ≠ ε₂ := fun h ↦ hj <| by
    have hc := congrArg (fun ε ↦ gnDigits ε j.1) h
    rw [hε₁, hε₂] at hc; simpa [finPrefixConst, j.2] using hc
  have ht₁ : subsum gnSeq ε₁ = t := by
    rw [subsum_gnSeq_eq_tsum_gnDigits, hε₁, tsum_finPrefixConst _ _
      (fun i ↦ digit_mem_le_five (toS (hv₁ i))) (digit_mem_le_five (toS hd₁)), hs₁]
  have ht₂ : subsum gnSeq ε₂ = t := by
    rw [subsum_gnSeq_eq_tsum_gnDigits, hε₂, tsum_finPrefixConst _ _
      (fun i ↦ digit_mem_le_five (toS (hv₂ i))) (digit_mem_le_five (toS hd₂)), hs₂]
  refine le_antisymm (gnSeq_cardinalFun_le_two t) ?_
  rw [cardinalFun_def]; exact le_of_eq_of_le (by simp) (Cardinal.mk_le_of_injective
    (f := fun u : Bool ↦ if u then (⟨ε₁, ht₁⟩ : {ε // subsum gnSeq ε = t}) else ⟨ε₂, ht₂⟩)
    fun u v huv ↦ by cases u <;> cases v <;> simp_all [Subtype.ext_iff])

private lemma cardinalRange_subset_Icc_nat {x : ℕ → ℝ} (hxs : Summable x) {N : ℕ}
    (hN : ∀ t ∈ achievementSet x, cardinalFun x t ≤ (N : Cardinal))
    {c : Cardinal} (hc : c ∈ cardinalRange x) : ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ c = n := by
  rw [mem_cardinalRange_iff] at hc; obtain ⟨t, ht, rfl⟩ := hc; have hle := hN t ht
  obtain ⟨n, hn1, hn_eq⟩ | hinf | hcont := cardinalFun_mem_range_values hxs ht
  · exact ⟨n, hn1, by exact_mod_cast (hn_eq ▸ hle), hn_eq⟩
  · exact absurd (hinf ▸ hle) (Cardinal.natCast_lt_aleph0 (n := N)).not_ge
  · exact absurd (hcont ▸ hle)
      ((Cardinal.natCast_lt_aleph0 (n := N)).trans Cardinal.aleph0_lt_continuum).not_ge

private lemma mem_cardinalRange_of_eq {x : ℕ → ℝ} {t : ℝ} {c : Cardinal}
    (hc0 : c ≠ 0) (ht : cardinalFun x t = c) : c ∈ cardinalRange x := by
  rw [mem_cardinalRange_iff]; exact ⟨t, cardinalFun_ne_zero_iff.mp (ht ▸ hc0), ht⟩

private lemma three_sixteenths_cardinalFun_gnSeq : cardinalFun gnSeq (3 / 16 : ℝ) = 2 :=
  cardinalFun_gnSeq_eq_two_fin (![0, 3] : Fin 2 → ℕ) 0 (![0, 2] : Fin 2 → ℕ) 3
    (by decide) (by decide) (by decide) (by decide) 1 (by decide)
    (by simp [Fin.sum_univ_succ]; norm_num) (by simp [Fin.sum_univ_succ]; norm_num)

/-- The cardinal range of the Guthrie–Nymann sequence `gnSeq` is `{1, 2}`. -/
theorem gnSeq_cardinalRange : cardinalRange gnSeq = {1, 2} := by
  ext c; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · intro hc; obtain ⟨n, hn1, hn2, rfl⟩ := cardinalRange_subset_Icc_nat summable_gnSeq (N := 2)
      (fun t _ ↦ gnSeq_cardinalFun_le_two t) hc; interval_cases n <;> simp
  · rintro (rfl | rfl)
    · exact mem_cardinalRange_of_eq one_ne_zero
        (cardinalFun_zero_eq_one gnSeq_nonneg summable_gnSeq)
    · exact mem_cardinalRange_of_eq (by norm_num) three_sixteenths_cardinalFun_gnSeq

/-- `{1, 2}` belongs to `CvClass` (realized by `gnSeq`). -/
theorem gnSeq_mem_CvClass : ({1, 2} : Set Cardinal) ∈ CvClass :=
  mem_CvClass_iff.mpr ⟨gnSeq, gnSeq_nonneg, summable_gnSeq, isCantorval_achievementSet_gnSeq,
    gnSeq_cardinalRange⟩

/-! ### Further Cantorval cardinal ranges (Section 9 Propositions) -/

private lemma one_three_mem_FClass : ({1, 3} : Set Cardinal) ∈ FClass := by
  let v : Fin 3 → ℝ := fun _ ↦ 1; let x := extendFin v
  have hv_ne : ∀ i, v i ≠ 0 := fun _ ↦ one_ne_zero
  have hx0 : ∀ n, 0 ≤ x n := fun n ↦ by
    by_cases hn : n < 3; · simp [x, extendFin_lt v hn, v]
    · simp [x, extendFin_ge v (not_lt.mp hn)]
  have hsum_eq : ∀ ε : Fin 3 → Bool, (∑ i : Fin 3, if ε i then v i else 0) =
      ((∑ i : Fin 3, if ε i then (1 : ℕ) else 0 : ℕ) : ℝ) := fun ε ↦ by
    push_cast; exact Finset.sum_congr rfl fun i _ ↦ by cases ε i <;> simp [v]
  have hmk : ∀ (k : ℕ), k ≤ 3 → cardinalFun x (k : ℝ) = if k = 0 ∨ k = 3 then 1 else 3 := by
    intro k hk; rw [cardinalFun_extendFin hv_ne (k : ℝ), Cardinal.mk_congr (Equiv.subtypeEquivRight
        (q := fun ε : Fin 3 → Bool ↦ (∑ i : Fin 3, if ε i then (1 : ℕ) else 0) = k)
        fun ε ↦ by rw [hsum_eq ε]; exact_mod_cast Iff.rfl),
      Cardinal.mk_fintype, Fintype.card_subtype, show (Finset.univ.filter fun ε : Fin 3 → Bool ↦
        (∑ i : Fin 3, if ε i then (1 : ℕ) else 0) = k).card =
          if k = 0 ∨ k = 3 then 1 else 3 by interval_cases k <;> decide]
    split_ifs <;> norm_num
  rw [mem_FClass_iff]
  refine ⟨x, hx0, summable_extendFin v, finite_achievementSet_extendFin v, ?_⟩
  ext c; simp only [mem_cardinalRange_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨t, ht, rfl⟩; rw [achievementSet_extendFin hv_ne, Set.mem_range] at ht
    obtain ⟨ε, rfl⟩ := ht
    have hk3 : (∑ i : Fin 3, if ε i then (1 : ℕ) else 0) ≤ 3 := by
      rw [Fin.sum_univ_three]; cases ε 0 <;> cases ε 1 <;> cases ε 2 <;> norm_num
    rw [hsum_eq ε, hmk _ hk3]; split_ifs <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, zero_mem_achievementSet x, by simpa using hmk 0 (by norm_num)⟩
    · have hc1 : cardinalFun x 1 = 3 := by simpa using hmk 1 (by norm_num)
      exact ⟨1, cardinalFun_ne_zero_iff.mp (by rw [hc1]; norm_num), hc1⟩

private lemma mem_CvClass_mul_two {F M : Set Cardinal} (hF : F ∈ FClass)
    (hM : M = mulSet F {1, 2}) : M ∈ CvClass :=
  hM ▸ mulFamily_FClass_CvClass ▸ mem_mulFamily_iff.mpr ⟨F, hF, {1, 2}, gnSeq_mem_CvClass, rfl⟩

/-- `{1, 2, 4}` belongs to `CvClass`. -/
theorem one_two_four_mem_CvClass : ({1, 2, 4} : Set Cardinal) ∈ CvClass := by
  refine mem_CvClass_mul_two (F := {1, 2}) (by
    have h := mem_insert_two_of_mem_FClass singleton_one_mem_FClass
    rwa [show ({1} : Set Cardinal) ∪ {2} = {1, 2} by ext x; simp [or_comm]] at h) ?_
  ext c; simp only [mem_mulSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by simp, 1, by simp, by norm_num⟩
    · exact ⟨1, by simp, 2, by simp, by norm_num⟩
    · exact ⟨2, by simp, 2, by simp, by norm_num⟩
  · rintro ⟨a, (rfl | rfl), b, (rfl | rfl), rfl⟩ <;> norm_num

/-- `{1, 2, 3, 6}` belongs to `CvClass`. -/
theorem one_two_three_six_mem_CvClass : ({1, 2, 3, 6} : Set Cardinal) ∈ CvClass := by
  refine mem_CvClass_mul_two one_three_mem_FClass ?_
  ext c; simp only [mem_mulSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, by simp, 1, by simp, by norm_num⟩
    · exact ⟨1, by simp, 2, by simp, by norm_num⟩
    · exact ⟨3, by simp, 1, by simp, by norm_num⟩
    · exact ⟨3, by simp, 2, by simp, by norm_num⟩
  · rintro ⟨a, (rfl | rfl), b, (rfl | rfl), rfl⟩ <;> norm_num

/-- `{1, 2, 3, 4, 6}` belongs to `CvClass`. -/
theorem one_two_three_four_six_mem_CvClass : ({1, 2, 3, 4, 6} : Set Cardinal) ∈ CvClass := by
  refine mem_CvClass_mul_two (F := {1, 2, 3}) (by
    have h := mem_insert_two_of_mem_FClass one_three_mem_FClass
    rwa [show ({1, 3} : Set Cardinal) ∪ {2} = {1, 2, 3} by ext x; simp; tauto] at h) ?_
  ext c; simp only [mem_mulSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, by simp, 1, by simp, by norm_num⟩
    · exact ⟨1, by simp, 2, by simp, by norm_num⟩
    · exact ⟨3, by simp, 1, by simp, by norm_num⟩
    · exact ⟨2, by simp, 2, by simp, by norm_num⟩
    · exact ⟨3, by simp, 2, by simp, by norm_num⟩
  · rintro ⟨a, (rfl | rfl | rfl), b, (rfl | rfl), rfl⟩ <;> norm_num

private lemma cardinalFun_gnSeq_eq_zero_of_outside {t : ℝ} (ht : t < 0 ∨ 5 / 3 < t) :
    cardinalFun gnSeq t = 0 :=
  cardinalFun_eq_zero_of_notMem fun h ↦ by
    have hI := achievementSet_gnSeq_subset_Icc h; rcases ht with ht | ht <;> linarith [hI.1, hI.2]

private lemma cardinalFun_gnSeq_eq_one_of_unique {t : ℝ} {a : ℕ → ℕ}
    (ha : ∀ k, a k ∈ ({0, 2, 3, 5} : Set ℕ))
    (hsa : (∑' k : ℕ, (a k : ℝ) / (4 : ℝ) ^ (k + 1)) = t)
    (huniq : ∀ b : ℕ → ℕ, (∀ k, b k ∈ ({0, 2, 3, 5} : Set ℕ)) → a ≠ b →
      ¬ (BPWTwoRep a b ∨ BPWTwoRep b a)) : cardinalFun gnSeq t = 1 := by
  obtain ⟨ε₀, rfl⟩ := exists_selector_of_digits ha
  have ht₀ : subsum gnSeq ε₀ = t := (subsum_gnSeq_eq_tsum_gnDigits ε₀).trans hsa
  rw [cardinalFun_def, Cardinal.eq_one_iff_unique]
  refine ⟨⟨fun ⟨ε₁, h₁⟩ ⟨ε₂, h₂⟩ ↦ Subtype.ext ?_⟩, ⟨ε₀, ht₀⟩⟩
  have h_eq0 : ∀ ε, subsum gnSeq ε = t → ε = ε₀ := fun ε hε ↦ by_contra fun hne ↦ by
    have hd_ne : gnDigits ε₀ ≠ gnDigits ε := fun h ↦ hne (gnDigits_injective h).symm
    exact huniq (gnDigits ε) (gnDigits_mem ε) hd_ne
      ((gnSeq_two_representations_iff ha (gnDigits_mem ε) hd_ne).mp <| by
        rw [← subsum_gnSeq_eq_tsum_gnDigits ε₀, ← subsum_gnSeq_eq_tsum_gnDigits ε, ht₀, hε])
  exact (h_eq0 ε₁ h₁).trans (h_eq0 ε₂ h₂).symm

private lemma eleven_twelfths_cardinalFun_gnSeq : cardinalFun gnSeq (11 / 12 : ℝ) = 2 :=
  cardinalFun_gnSeq_eq_two_fin (![3] : Fin 1 → ℕ) 2 (![2] : Fin 1 → ℕ) 5
    (by decide) (by decide) (by decide) (by decide) 0 (by decide)
    (by simp; norm_num) (by simp; norm_num)

private lemma cardinalFun_gnSeq_finPrefix1_eq_one (d₀ d₁ : ℕ) {t : ℝ}
    (hd₀ : d₀ ∈ ({0, 3} : Set ℕ)) (hd₁ : d₁ ∈ ({3, 5} : Set ℕ))
    (ht : (d₀ : ℝ) / 4 + (d₁ : ℝ) / 12 = t) : cardinalFun gnSeq t = 1 := by
  let a := finPrefixConst (![d₀] : Fin 1 → ℕ) d₁
  have ha_ge1 : ∀ k ≥ 1, a k = d₁ := fun k hk ↦ by simp [a, finPrefixConst, show ¬ k < 1 by omega]
  have ha : ∀ k, a k ∈ ({0, 2, 3, 5} : Set ℕ) := fun k ↦ by
    cases k with
    | zero => rcases hd₀ with rfl | rfl <;> simp [a, finPrefixConst]
    | succ k => rcases hd₁ with rfl | rfl <;> simp [ha_ge1 (k + 1) (by omega)]
  have hsa : (∑' k : ℕ, (a k : ℝ) / (4 : ℝ) ^ (k + 1)) = t := by
    rw [tsum_finPrefixConst _ _ (fun _ ↦ by rcases hd₀ with rfl | rfl <;> norm_num)
      (by rcases hd₁ with rfl | rfl <;> norm_num)]
    simpa [pow_one, show (3 : ℝ) * 4 = 12 by norm_num] using ht
  refine cardinalFun_gnSeq_eq_one_of_unique ha hsa fun b hb _ hrep ↦ ?_
  rcases hrep with hab | hba
  · rw [bpwTwoRep_def] at hab; obtain ⟨n, hn0, _, _, h2, _⟩ := hab
    obtain ⟨n₀, hn₀⟩ := WithTop.ne_top_iff_exists.mp hn0; obtain ⟨_, _⟩ := h2 n₀ hn₀.symm
    have : a n₀ = d₀ ∨ a n₀ = d₁ := by
      cases n₀ with | zero => left; rfl | succ k => right; exact ha_ge1 (k + 1) (by omega)
    rcases hd₀ with rfl | rfl <;> rcases hd₁ with rfl | rfl <;> omega
  · rw [bpwTwoRep_def] at hba; obtain ⟨n, hn0, hmono, _, h2, h3, _, h5, _⟩ := hba
    obtain ⟨n₀, hn₀⟩ := WithTop.ne_top_iff_exists.mp hn0; obtain _ := h2 n₀ hn₀.symm
    have h01 : (n₀ : ℕ∞) < n 1 := by
      rw [show (n₀ : ℕ∞) = n 0 from hn₀]; exact (hmono 0).elim id fun ⟨h, _⟩ ↦ absurd h hn0
    have ha_s : a (n₀ + 1) = d₁ := ha_ge1 (n₀ + 1) (by omega)
    rcases lt_or_eq_of_le (enat_succ_le_of_lt h01) with hlt1 | heq1
    · obtain ⟨_, _⟩ :=
        h5 0 (n₀ + 1) (hn₀.symm ▸ WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n₀)) hlt1
      have := digit_mem_le_five (hb (n₀ + 1)); rcases hd₁ with rfl | rfl <;> omega
    · obtain ⟨_, _⟩ := h3 1 (n₀ + 1) (by simp) heq1.symm; rcases hd₁ with rfl | rfl <;> omega

private lemma nonneg_consSeq {a : ℝ} {x : ℕ → ℝ} (ha : 0 ≤ a) (hx : ∀ n, 0 ≤ x n) (n : ℕ) :
    0 ≤ consSeq a x n := by cases n with | zero => simpa | succ k => simpa using hx k

/-- `{1, 2, 3, 4}` belongs to `CvClass` (via `consSeq (3 / 4) gnSeq`). -/
theorem one_two_three_four_mem_CvClass : ({1, 2, 3, 4} : Set Cardinal) ∈ CvClass := by
  let x := consSeq (3 / 4 : ℝ) gnSeq
  have hx0 := nonneg_consSeq (by norm_num : (0 : ℝ) ≤ 3 / 4) gnSeq_nonneg
  have hxs : Summable x := summable_consSeq_iff.mpr summable_gnSeq
  have hcf := cardinalFun_consSeq (by norm_num : (3 / 4 : ℝ) ≠ 0) summable_gnSeq
  rw [mem_CvClass_iff]; refine ⟨x, hx0, hxs, ?_, ?_⟩
  · rw [achievementSet_consSeq (by norm_num : (3 / 4 : ℝ) ≠ 0) summable_gnSeq,
      show achievementSet gnSeq ∪ (3 / 4 + ·) '' achievementSet gnSeq =
        ⋃ σ ∈ ({0, 3 / 4} : Finset ℝ), (σ + ·) '' achievementSet gnSeq by ext t; simp]
    exact isCantorval_iUnion_translate_gnSeq {0, 3 / 4} (Finset.insert_nonempty _ _)
  · ext c; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · intro hc; obtain ⟨n, hn1, hn4, rfl⟩ := cardinalRange_subset_Icc_nat hxs (N := 4)
        (fun t _ ↦ by rw [hcf]; exact (add_le_add (gnSeq_cardinalFun_le_two t)
          (gnSeq_cardinalFun_le_two _)).trans (by norm_num)) hc; interval_cases n <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact mem_cardinalRange_of_eq one_ne_zero (cardinalFun_zero_eq_one hx0 hxs)
      · exact mem_cardinalRange_of_eq (t := 3 / 16) (by norm_num) <| by
          rw [hcf, three_sixteenths_cardinalFun_gnSeq,
            cardinalFun_gnSeq_eq_zero_of_outside (Or.inl (by norm_num)), add_zero]
      · exact mem_cardinalRange_of_eq (t := 3 / 4) (by norm_num) <| by
          rw [hcf, cardinalFun_gnSeq_eq_two_fin (![3] : Fin 1 → ℕ) 0 (![2] : Fin 1 → ℕ) 3
            (by decide) (by decide) (by decide) (by decide) 0 (by decide) (by simp)
            (by simp; norm_num), sub_self, cardinalFun_zero_eq_one gnSeq_nonneg summable_gnSeq]
          norm_num
      · exact mem_cardinalRange_of_eq (t := 15 / 16) (by norm_num) <| by
          rw [hcf, cardinalFun_gnSeq_eq_two_fin (![3, 3] : Fin 2 → ℕ) 0 (![3, 2] : Fin 2 → ℕ) 3
            (by decide) (by decide) (by decide) (by decide) 1 (by decide)
            (by simp [Fin.sum_univ_succ]; norm_num) (by simp [Fin.sum_univ_succ]; norm_num),
            show (15 / 16 : ℝ) - 3 / 4 = 3 / 16 by norm_num, three_sixteenths_cardinalFun_gnSeq]
          norm_num

/-- `{1, 2, 3, 4, 5, 6}` belongs to `CvClass` (via prepending `11 / 12` twice to `gnSeq`). -/
theorem one_two_three_four_five_six_mem_CvClass :
    ({1, 2, 3, 4, 5, 6} : Set Cardinal) ∈ CvClass := by
  let y := consSeq (11 / 12 : ℝ) gnSeq; let x := consSeq (11 / 12 : ℝ) y
  have hys : Summable y := summable_consSeq_iff.mpr summable_gnSeq
  have hx0 := nonneg_consSeq (by norm_num : (0 : ℝ) ≤ 11 / 12)
    (nonneg_consSeq (by norm_num : (0 : ℝ) ≤ 11 / 12) gnSeq_nonneg)
  have hxs : Summable x := summable_consSeq_iff.mpr hys
  have hcf : ∀ t, cardinalFun x t = cardinalFun gnSeq t + 2 * cardinalFun gnSeq (t - 11 / 12) +
      cardinalFun gnSeq (t - 11 / 6) := fun t ↦ by
    rw [cardinalFun_consSeq (by norm_num : (11 / 12 : ℝ) ≠ 0) hys t,
      cardinalFun_consSeq (by norm_num : (11 / 12 : ℝ) ≠ 0) summable_gnSeq t,
      cardinalFun_consSeq (by norm_num : (11 / 12 : ℝ) ≠ 0) summable_gnSeq (t - 11 / 12),
      show t - 11 / 12 - 11 / 12 = t - 11 / 6 by ring, two_mul]; ring
  have h0 := cardinalFun_zero_eq_one gnSeq_nonneg summable_gnSeq
  rw [mem_CvClass_iff]; refine ⟨x, hx0, hxs, ?_, ?_⟩
  · let G := achievementSet gnSeq
    rw [achievementSet_consSeq (by norm_num : (11 / 12 : ℝ) ≠ 0) hys,
      achievementSet_consSeq (by norm_num : (11 / 12 : ℝ) ≠ 0) summable_gnSeq, Set.image_union,
      show (11 / 12 + ·) '' ((11 / 12 + ·) '' G) = (11 / 6 + ·) '' G by
        rw [← Set.image_comp]; congr 1; ext t; dsimp; ring,
      show G ∪ (11 / 12 + ·) '' G ∪ ((11 / 12 + ·) '' G ∪ (11 / 6 + ·) '' G) =
        ⋃ σ ∈ ({0, 11 / 12, 11 / 6} : Finset ℝ), (σ + ·) '' G by
        ext t; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton,
          exists_prop, exists_eq_or_imp, exists_eq_left, zero_add, Set.image_id']; tauto]
    exact isCantorval_iUnion_translate_gnSeq {0, 11 / 12, 11 / 6} (Finset.insert_nonempty _ _)
  · ext c; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · intro hc; obtain ⟨n, hn1, hn6, rfl⟩ := cardinalRange_subset_Icc_nat hxs (N := 6)
        (fun t _ ↦ by
          simpa [show (3 : Cardinal) * 2 = 6 by norm_num] using
            cardinalFun_consSeq_consSeq_le_of_gt gnSeq_nonneg summable_gnSeq
              (by norm_num : (11 / 12 : ℝ) ≠ 0) (by norm_num : (11 / 12 : ℝ) ≠ 0)
              (by rw [tsum_gnSeq]; norm_num) gnSeq_cardinalFun_le_two t) hc
      interval_cases n <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact mem_cardinalRange_of_eq one_ne_zero (cardinalFun_zero_eq_one hx0 hxs)
      · exact mem_cardinalRange_of_eq (t := 3 / 16) (by norm_num) <| by
          rw [hcf, three_sixteenths_cardinalFun_gnSeq,
            cardinalFun_gnSeq_eq_zero_of_outside (Or.inl (by norm_num)),
            cardinalFun_gnSeq_eq_zero_of_outside (Or.inl (by norm_num))]; norm_num
      · exact mem_cardinalRange_of_eq (t := 7 / 6) (by norm_num) <| by
          rw [hcf, show (7 / 6 : ℝ) - 11 / 12 = 1 / 4 by norm_num,
            show (7 / 6 : ℝ) - 11 / 6 = -2 / 3 by norm_num,
            cardinalFun_gnSeq_finPrefix1_eq_one 3 5 (by simp) (by simp) (t := 7 / 6) (by norm_num),
            cardinalFun_gnSeq_finPrefix1_eq_one 0 3 (by simp) (by simp) (t := 1 / 4) (by norm_num),
            cardinalFun_gnSeq_eq_zero_of_outside (Or.inl (by norm_num))]; norm_num
      · exact mem_cardinalRange_of_eq (t := 11 / 12) (by norm_num) <| by
          rw [hcf, eleven_twelfths_cardinalFun_gnSeq, sub_self, h0,
            cardinalFun_gnSeq_eq_zero_of_outside (Or.inl (by norm_num))]; norm_num
      · exact mem_cardinalRange_of_eq (t := 11 / 6) (by norm_num) <| by
          rw [hcf, cardinalFun_gnSeq_eq_zero_of_outside (Or.inr (by norm_num)),
            show (11 / 6 : ℝ) - 11 / 12 = 11 / 12 by norm_num, eleven_twelfths_cardinalFun_gnSeq,
            sub_self, h0]; norm_num
      · exact mem_cardinalRange_of_eq (t := 361 / 192) (by norm_num) <| by
          rw [hcf, cardinalFun_gnSeq_eq_zero_of_outside (Or.inr (by norm_num)),
            show (361 / 192 : ℝ) - 11 / 12 = 185 / 192 by norm_num,
            show (361 / 192 : ℝ) - 11 / 6 = 3 / 64 by norm_num,
            cardinalFun_gnSeq_eq_two_fin (![3, 2, 5] : Fin 3 → ℕ) 2 (![3, 3, 0] : Fin 3 → ℕ) 5
              (by decide) (by decide) (by decide) (by decide) 1 (by decide)
              (by simp [Fin.sum_univ_succ]; norm_num) (by simp [Fin.sum_univ_succ]; norm_num),
            cardinalFun_gnSeq_eq_two_fin (![0, 0, 3] : Fin 3 → ℕ) 0 (![0, 0, 2] : Fin 3 → ℕ) 3
              (by decide) (by decide) (by decide) (by decide) 2 (by decide)
              (by simp [Fin.sum_univ_succ]; norm_num) (by simp [Fin.sum_univ_succ]; norm_num)]
          norm_num

end Papers.arxiv_2508_13016

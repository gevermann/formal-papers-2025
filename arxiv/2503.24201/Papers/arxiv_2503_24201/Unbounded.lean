module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norbert Hegyvári, "An elementary question
   of Erdős and Graham", arXiv:2503.24201 (v1), https://arxiv.org/abs/2503.24201v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_24201/README.md.
-/

public import Papers.arxiv_2503_24201.Intersection

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Unbounded Intersection Sizes for `A_n ∩ A_m`

This module formalizes Theorem 1.3 and the unboundedness part of Question 1 of Norbert Hegyvári,
"An elementary question of Erdős and Graham" (`arXiv:2503.24201v1`), constructing for every
`s : ℕ` an infinite strictly increasing sequence `n 0 < m 0 < n 1 < m 1 < ...` such that
`|(A (n k) ∩ A (m k))| = s` for all `k` (with all sets `A (n k)` and `A (m k)` pairwise
distinct).

## Main declarations

- `Papers.arxiv_2503_24201.exists_pair_gt_card_inter_A_eq`: for any prescribed `s` and lower
  bound `N`, constructs `max 2 N < n < m` with `(A n ∩ A m).card = s`.
- `Papers.arxiv_2503_24201.exists_seq_card_inter_A_eq`: constructs a strictly increasing sequence
  `n 0 < m 0 < n 1 < m 1 < ...` with `(A (n k) ∩ A (m k)).card = s` for all `k`.
- `Papers.arxiv_2503_24201.A_ne_of_exists_seq`: proves `A (n j) ≠ A (n i)` and
  `A (m j) ≠ A (m i)` whenever `j < i` for any strictly increasing sequence
  `n 0 < m 0 < n 1 < m 1 < ...`.
- `Papers.arxiv_2503_24201.unbounded_card_inter_A`: for every `s : ℕ`, produces `2 ≤ n < m` with
  `(A n ∩ A m).card = s`.

## Source correspondence

Sections 1 and 3 of `main.tex` (`arXiv:2503.24201v1`):
- Theorem 1.3 & Question 1 unboundedness: `exists_pair_gt_card_inter_A_eq`,
  `exists_seq_card_inter_A_eq`, `A_ne_of_exists_seq`, `unbounded_card_inter_A`. Note that
  `main.tex` Theorem 1.3 contains a typographical duplication
  `{n_1 < m_1 < n_1 < n_2 < m_2 < ...}`, meaning the strictly increasing sequence
  `n_1 < m_1 < n_2 < m_2 < ...` formalized in `exists_seq_card_inter_A_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_24201

/-! ### Unbounded Intersection Sizes -/

section Unboundedness

private lemma sq_diff_eq_of_mul_sub' {m n r k x : ℕ} (hrm : r ≤ m) (hkn : k ≤ n)
    (hrx : r * (m - r) = x) (hkx : k * (n - k) = x) :
    ((m : ℤ) - 2 * r) ^ 2 - ((n : ℤ) - 2 * k) ^ 2 = (m : ℤ) ^ 2 - (n : ℤ) ^ 2 := by
  have hm_eq : (m : ℤ) ^ 2 - ((m : ℤ) - 2 * r) ^ 2 = 4 * ((r : ℤ) * ((m : ℤ) - r)) := by ring
  have hn_eq : (n : ℤ) ^ 2 - ((n : ℤ) - 2 * k) ^ 2 = 4 * ((k : ℤ) * ((n : ℤ) - k)) := by ring
  have hrx_z : (r : ℤ) * ((m : ℤ) - r) = (x : ℤ) := by zify [hrm] at hrx; exact hrx
  have hkx_z : (k : ℤ) * ((n : ℤ) - k) = (x : ℤ) := by zify [hkn] at hkx; exact hkx
  linarith

private lemma mul_sub_eq_of_factorization' {m n r k M N : ℤ}
    (hm : 4 * r = 2 * m - M - N) (hn : 4 * k = 2 * n + M - N)
    (hprod : M * N = m ^ 2 - n ^ 2) :
    r * (m - r) = k * (n - k) := by
  have h16 : 16 * (r * (m - r)) = 16 * (k * (n - k)) := by
    calc
      16 * (r * (m - r)) = (4 * r) * (4 * m - 4 * r) := by ring
      _ = (2 * m - (M + N)) * (2 * m + (M + N)) := by rw [hm]; ring
      _ = 4 * m ^ 2 - (M + N) ^ 2 := by ring
      _ = 4 * n ^ 2 - (M - N) ^ 2 := by
        have hsq : (M + N) ^ 2 - (M - N) ^ 2 = 4 * (M * N) := by ring
        linarith
      _ = (2 * n + M - N) * (2 * n - M + N) := by ring
      _ = (4 * k) * (4 * n - 4 * k) := by rw [hn]; ring
      _ = 16 * (k * (n - k)) := by ring
  linarith

private lemma even_sq_diff_const {α p s : ℕ} (hp : 1 ≤ p) :
    (2 ^ α * p ^ s + 1) ^ 2 - (2 ^ α * p ^ s - 1) ^ 2 = 2 ^ (α + 2) * p ^ s := by
  have hge : 1 ≤ 2 ^ α * p ^ s := Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow _ _ hp)
  have hle : (2 ^ α * p ^ s - 1) ^ 2 ≤ (2 ^ α * p ^ s + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  zify [hge, hle]
  ring

private lemma pair_construction_r_k_identities {α p s i : ℕ} (hi : i < s) (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) (hα : 2 ≤ α) :
    1 ≤ (2 ^ α * p ^ i - 1) * ((p ^ (s - i) - 1) / 2) ∧
      1 ≤ (2 ^ α * p ^ i + 1) * ((p ^ (s - i) - 1) / 2) ∧
      2 * ((p ^ (s - i) - 1) / 2) + 1 = p ^ (s - i) ∧
      (4 : ℤ) * ((2 ^ α * p ^ i - 1) * ((p ^ (s - i) - 1) / 2) : ℕ) =
        2 * (2 ^ α * p ^ s + 1 : ℕ) - (2 * p ^ (s - i) : ℕ) - (2 ^ (α + 1) * p ^ i : ℕ) ∧
      (4 : ℤ) * ((2 ^ α * p ^ i + 1) * ((p ^ (s - i) - 1) / 2) : ℕ) =
        2 * (2 ^ α * p ^ s - 1 : ℕ) + (2 * p ^ (s - i) : ℕ) - (2 ^ (α + 1) * p ^ i : ℕ) ∧
      (2 * p ^ (s - i)) * (2 ^ (α + 1) * p ^ i) =
        (2 ^ α * p ^ s + 1) ^ 2 - (2 ^ α * p ^ s - 1) ^ 2 := by
  set t := (p ^ (s - i) - 1) / 2
  have hB_ge3 : 3 ≤ p ^ (s - i) := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (s - i) := Nat.pow_le_pow_right hp.pos (by omega)
  have hB_odd : Odd (p ^ (s - i)) := (hp.odd_of_ne_two (by omega)).pow
  have ht_eq : 2 * t + 1 = p ^ (s - i) := by
    obtain ⟨c, hc⟩ := hB_odd
    have : t = c := by dsimp [t]; omega
    omega
  have ht_pos : 1 ≤ t := by omega
  have hA_ge4 : 4 ≤ 2 ^ α * p ^ i := by
    have h1 : 4 ≤ 2 ^ α := calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ α := Nat.pow_le_pow_right (by decide) hα
    have h2 : 1 ≤ p ^ i := Nat.one_le_pow _ _ hp.pos
    nlinarith
  have hA1 : 1 ≤ 2 ^ α * p ^ i - 1 := by omega
  have hr1 : 1 ≤ (2 ^ α * p ^ i - 1) * t := Nat.mul_pos hA1 ht_pos
  have hk1 : 1 ≤ (2 ^ α * p ^ i + 1) * t := Nat.mul_pos (by omega) ht_pos
  have hps_split : p ^ s = p ^ i * p ^ (s - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi.le]
  have hps_pos : 1 ≤ 2 ^ α * p ^ s :=
    Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow _ _ hp.pos)
  have hB_z : (p : ℤ) ^ (s - i) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht_eq.symm
  have hps_z : (p : ℤ) ^ s = (p : ℤ) ^ i * (p : ℤ) ^ (s - i) := by exact_mod_cast hps_split
  have h4r : (4 : ℤ) * ((2 ^ α * p ^ i - 1) * t : ℕ) =
      2 * (2 ^ α * p ^ s + 1 : ℕ) - (2 * p ^ (s - i) : ℕ) - (2 ^ (α + 1) * p ^ i : ℕ) := by
    push_cast
    zify [show 1 ≤ 2 ^ α * p ^ i by omega]
    rw [hps_z, hB_z]
    ring
  have h4k : (4 : ℤ) * ((2 ^ α * p ^ i + 1) * t : ℕ) =
      2 * (2 ^ α * p ^ s - 1 : ℕ) + (2 * p ^ (s - i) : ℕ) - (2 ^ (α + 1) * p ^ i : ℕ) := by
    push_cast
    zify [hps_pos]
    rw [hps_z, hB_z]
    ring
  have hprod : (2 * p ^ (s - i)) * (2 ^ (α + 1) * p ^ i) =
      (2 ^ α * p ^ s + 1) ^ 2 - (2 ^ α * p ^ s - 1) ^ 2 := by
    rw [even_sq_diff_const hp.pos]
    calc 2 * p ^ (s - i) * (2 ^ (α + 1) * p ^ i)
        = 2 ^ (α + 2) * (p ^ i * p ^ (s - i)) := by ring
      _ = 2 ^ (α + 2) * p ^ s := by rw [← hps_split]
  exact ⟨hr1, hk1, ht_eq, h4r, h4k, hprod⟩

private lemma pair_construction_extract_idx {α p s M₀ N₀ r : ℕ} (hp : Nat.Prime p)
    (hα2 : 2 ≤ α) (hps_lt : p ^ s < 2 ^ α) (hM₀_le : M₀ ≤ N₀)
    (hsum_lt : M₀ + N₀ < 2 * (2 ^ α * p ^ s + 1))
    (hsum_eq : M₀ + N₀ + 4 * r = 2 * (2 ^ α * p ^ s + 1))
    (hprod : M₀ * N₀ = 2 ^ (α + 2) * p ^ s) :
    ∃ i < s, M₀ = 2 * p ^ (s - i) ∧ N₀ = 2 ^ (α + 1) * p ^ i := by
  have hsum_mod4 : (M₀ + N₀) % 4 = 2 := by
    have hm_mod : (2 * (2 ^ α * p ^ s + 1)) % 4 = 2 := by
      have ha1 : α = (α - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      have h4 : 2 * (2 ^ α * p ^ s + 1) = 4 * (2 ^ (α - 1) * p ^ s) + 2 := by
        conv_lhs => rw [ha1, pow_succ]
        ring
      omega
    omega
  have h4dvd_prod : 4 ∣ M₀ * N₀ := by
    rw [hprod, pow_add]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by norm_num : 4 ∣ 2 ^ 2) _) _
  have h2dvd_prod : 2 ∣ M₀ * N₀ := dvd_trans (by norm_num : 2 ∣ 4) h4dvd_prod
  have h2_both : 2 ∣ M₀ ∧ 2 ∣ N₀ := by
    rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h2dvd_prod with h | h
    · exact ⟨h, by omega⟩
    · exact ⟨by omega, h⟩
  have h_not4_M₀ : ¬ 4 ∣ M₀ := by
    intro h4M₀
    have h_not4_N₀ : ¬ 4 ∣ N₀ := by omega
    obtain ⟨v, hv⟩ := h2_both.2
    have hv_odd : Odd v := by rw [Nat.odd_iff]; omega
    have hmul : M₀ * v = 2 ^ (α + 1) * p ^ s := by
      have h2 : 2 * (M₀ * v) = 2 * (2 ^ (α + 1) * p ^ s) := by
        calc 2 * (M₀ * v) = M₀ * (2 * v) := by ring
          _ = M₀ * N₀ := by rw [← hv]
          _ = 2 ^ (α + 2) * p ^ s := hprod
          _ = 2 * (2 ^ (α + 1) * p ^ s) := by ring
      omega
    have hcop : Nat.Coprime v (2 ^ (α + 1)) := hv_odd.coprime_two_right.pow_right _
    obtain ⟨u, hu⟩ := hcop.symm.dvd_of_dvd_mul_right ⟨p ^ s, hmul⟩
    have huv_eq : u * v = p ^ s := by
      have h1 : 2 ^ (α + 1) * (u * v) = 2 ^ (α + 1) * p ^ s := by
        calc 2 ^ (α + 1) * (u * v) = (2 ^ (α + 1) * u) * v := by ring
          _ = M₀ * v := by rw [← hu]
          _ = 2 ^ (α + 1) * p ^ s := hmul
      exact mul_left_cancel₀ (pow_ne_zero _ (by decide)) h1
    have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, zero_mul] at huv_eq
      exact (pow_ne_zero s hp.ne_zero) huv_eq.symm
    have hv_le : v ≤ p ^ s := Nat.le_of_dvd (Nat.pow_pos hp.pos) ⟨u, by rw [mul_comm, huv_eq]⟩
    have hlt : N₀ < M₀ := by
      calc N₀ = 2 * v := hv
        _ ≤ 2 * p ^ s := by omega
        _ < 2 * 2 ^ α := by omega
        _ = 2 ^ (α + 1) := by ring
        _ ≤ 2 ^ (α + 1) * u := Nat.le_mul_of_pos_right _ hu_pos
        _ = M₀ := hu.symm
    omega
  obtain ⟨u, hu⟩ := h2_both.1
  have hu_odd : Odd u := by rw [Nat.odd_iff]; omega
  have hmul : u * N₀ = 2 ^ (α + 1) * p ^ s := by
    have h2 : 2 * (u * N₀) = 2 * (2 ^ (α + 1) * p ^ s) := by
      calc 2 * (u * N₀) = (2 * u) * N₀ := by ring
        _ = M₀ * N₀ := by rw [← hu]
        _ = 2 ^ (α + 2) * p ^ s := hprod
        _ = 2 * (2 ^ (α + 1) * p ^ s) := by ring
    omega
  have hcop : Nat.Coprime u (2 ^ (α + 1)) := hu_odd.coprime_two_right.pow_right _
  obtain ⟨v, hv⟩ := hcop.symm.dvd_of_dvd_mul_left ⟨p ^ s, hmul⟩
  have huv_eq : u * v = p ^ s := by
    have h1 : 2 ^ (α + 1) * (u * v) = 2 ^ (α + 1) * p ^ s := by
      calc 2 ^ (α + 1) * (u * v) = u * (2 ^ (α + 1) * v) := by ring
        _ = u * N₀ := by rw [← hv]
        _ = 2 ^ (α + 1) * p ^ s := hmul
    exact mul_left_cancel₀ (pow_ne_zero _ (by decide)) h1
  obtain ⟨i, hi_le, hvi⟩ := (Nat.dvd_prime_pow hp).mp ⟨u, by rw [mul_comm, huv_eq]⟩
  have hui : u = p ^ (s - i) := by
    have h1 : p ^ (s - i) * p ^ i = u * p ^ i := by
      calc p ^ (s - i) * p ^ i = p ^ (s - i + i) := (pow_add _ _ _).symm
        _ = p ^ s := by rw [Nat.sub_add_cancel hi_le]
        _ = u * v := huv_eq.symm
        _ = u * p ^ i := by rw [hvi]
    exact mul_right_cancel₀ (pow_ne_zero _ hp.ne_zero) h1.symm
  have hi_lt : i < s := by
    by_contra hge
    have hsi : s - i = 0 := by omega
    have his : i = s := by omega
    rw [hsi, pow_zero] at hui
    rw [his] at hvi
    have hM₀_2 : M₀ = 2 := by rw [hu, hui, mul_one]
    have hN₀_2m : N₀ = 2 ^ (α + 1) * p ^ s := by rw [hv, hvi]
    have hsum_2m : M₀ + N₀ = 2 * (2 ^ α * p ^ s + 1) := by
      rw [hM₀_2, hN₀_2m]; ring
    omega
  exact ⟨i, hi_lt, by rw [hu, hui], by rw [hv, hvi]⟩

/-- For any prescribed cardinality `s` and lower bound `N`, there exist `max 2 N < n < m` such
that `(A n ∩ A m).card = s`. -/
theorem exists_pair_gt_card_inter_A_eq (s N : ℕ) :
    ∃ n m : ℕ, max 2 N < n ∧ n < m ∧ (A n ∩ A m).card = s := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max 3 (N + 2))
  have hp3 : 3 ≤ p := (le_max_left _ _).trans hp_ge
  let α : ℕ := max (p ^ s + 1) (max (N + 2) 2)
  have hα2 : 2 ≤ α := (le_max_right _ _).trans (le_max_right _ _)
  have hps_lt_pow : p ^ s < 2 ^ α :=
    (Nat.lt_succ_self _).trans
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
  have hN_lt_pow : N + 2 < 2 ^ α :=
    Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by decide) ((le_max_left _ _).trans (le_max_right _ _)))
  have h2pow_ge4 : 4 ≤ 2 ^ α :=
    (show 4 = 2 ^ 2 by norm_num).trans_le (Nat.pow_le_pow_right (by decide) hα2)
  have hps_pos : 1 ≤ p ^ s := Nat.one_le_pow _ _ hp_prime.pos
  let m : ℕ := 2 ^ α * p ^ s + 1
  let n : ℕ := 2 ^ α * p ^ s - 1
  have hn_gt_max : max 2 N < n := by
    have h1 : N + 2 ≤ 2 ^ α * p ^ s := hN_lt_pow.le.trans (Nat.le_mul_of_pos_right _ hps_pos)
    have h2 : 4 ≤ 2 ^ α * p ^ s := h2pow_ge4.trans (Nat.le_mul_of_pos_right _ hps_pos)
    dsimp [n]
    omega
  have hnm : n < m := by
    have : 1 ≤ 2 ^ α * p ^ s := Nat.mul_pos Nat.one_le_two_pow hps_pos
    dsimp [n, m]; omega
  have hm_sq_diff : m ^ 2 - n ^ 2 = 2 ^ (α + 2) * p ^ s := even_sq_diff_const hp_prime.pos
  let M : ℕ → ℕ := fun i ↦ 2 * p ^ (s - i)
  let Nseq : ℕ → ℕ := fun i ↦ 2 ^ (α + 1) * p ^ i
  let rSeq : ℕ → ℕ := fun i ↦ (2 ^ α * p ^ i - 1) * ((p ^ (s - i) - 1) / 2)
  have hM_lt_N_fn : ∀ i j, i < s → M i < Nseq j := fun i j _ ↦ by
    have h1 : p ^ (s - i) ≤ p ^ s := Nat.pow_le_pow_right hp_prime.pos (Nat.sub_le s i)
    have h2 : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp_prime.pos
    dsimp [M, Nseq]
    calc 2 * p ^ (s - i) ≤ 2 * p ^ s := by omega
      _ < 2 * 2 ^ α := by omega
      _ = 2 ^ (α + 1) := by ring
      _ ≤ 2 ^ (α + 1) * p ^ j := Nat.le_mul_of_pos_right _ h2
  have h_mem : ∀ i < s, rSeq i * (m - rSeq i) ∈ A n ∩ A m := by
    intro i hi
    obtain ⟨hr1, hk1, -, h4r, h4k, hprod⟩ := pair_construction_r_k_identities hi hp_prime hp3 hα2
    let k := (2 ^ α * p ^ i + 1) * ((p ^ (s - i) - 1) / 2)
    have hM_lt_N : M i < Nseq i := hM_lt_N_fn i i hi
    have h4r' : (4 : ℤ) * rSeq i = 2 * m - M i - Nseq i := h4r
    have h4k' : (4 : ℤ) * k = 2 * n + M i - Nseq i := h4k
    have hr2 : 2 * rSeq i ≤ m := by
      have hle : (2 : ℤ) * (rSeq i : ℤ) ≤ (m : ℤ) := by
        linarith [h4r', Int.natCast_nonneg (M i), Int.natCast_nonneg (Nseq i)]
      exact_mod_cast hle
    have hk2 : 2 * k ≤ n := by
      have hMN_z : (M i : ℤ) < Nseq i := by exact_mod_cast hM_lt_N
      have hle : (2 : ℤ) * (k : ℤ) ≤ (n : ℤ) := by linarith
      exact_mod_cast hle
    have hrk_eq : rSeq i * (m - rSeq i) = k * (n - k) := by
      have hrm_le : rSeq i ≤ m := by omega
      have hkn_le : k ≤ n := by omega
      zify [hrm_le, hkn_le]
      have hprod_z : (M i : ℤ) * Nseq i = (m : ℤ) ^ 2 - n ^ 2 := by
        have hsq : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm.le 2
        have hprod' : M i * Nseq i = m ^ 2 - n ^ 2 := hprod
        zify [hsq] at hprod'
        exact hprod'
      exact mul_sub_eq_of_factorization' h4r' h4k' hprod_z
    rw [Finset.mem_inter]
    exact ⟨mem_A_iff_le_half.mpr ⟨k, hk1, hk2, hrk_eq.symm⟩,
      mem_A_iff_le_half.mpr ⟨rSeq i, hr1, hr2, rfl⟩⟩
  have h_eq : A n ∩ A m = (Finset.range s).image (fun i ↦ rSeq i * (m - rSeq i)) := by
    ext x
    rw [Finset.mem_image]
    constructor
    · intro hx
      rw [Finset.mem_inter] at hx
      obtain ⟨k, hk1, hk2, hkx⟩ := mem_A_iff_le_half.mp hx.1
      obtain ⟨r, hr1, hr2, hrx⟩ := mem_A_iff_le_half.mp hx.2
      have hsq : ((m : ℤ) - 2 * r) ^ 2 - ((n : ℤ) - 2 * k) ^ 2 = (m : ℤ) ^ 2 - (n : ℤ) ^ 2 :=
        sq_diff_eq_of_mul_sub' (by omega) (by omega) hrx hkx
      have hdiff_lt : n - 2 * k < m - 2 * r := by
        have hmn_z : (n : ℤ) < (m : ℤ) := by exact_mod_cast hnm
        have hm2r_nonneg : (0 : ℤ) ≤ (m : ℤ) - 2 * r := by omega
        have hn2k_nonneg : (0 : ℤ) ≤ (n : ℤ) - 2 * k := by omega
        have hlt_z : (n : ℤ) - 2 * k < (m : ℤ) - 2 * r := by nlinarith
        omega
      let M₀ : ℕ := (m - 2 * r) - (n - 2 * k)
      let N₀ : ℕ := (m - 2 * r) + (n - 2 * k)
      have hMN_prod : M₀ * N₀ = 2 ^ (α + 2) * p ^ s := by
        rw [← hm_sq_diff]
        have h1 : n - 2 * k ≤ m - 2 * r := hdiff_lt.le
        have h2 : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm.le 2
        zify [h1, h2, hk2, hr2]
        dsimp [M₀, N₀]
        zify [h1, hk2, hr2]
        calc ((m : ℤ) - 2 * r - (n - 2 * k)) * (m - 2 * r + (n - 2 * k))
            = ((m : ℤ) - 2 * r) ^ 2 - ((n : ℤ) - 2 * k) ^ 2 := by ring
          _ = (m : ℤ) ^ 2 - n ^ 2 := hsq
      obtain ⟨i, hi_lt, hM_eq, hN_eq⟩ :=
        pair_construction_extract_idx hp_prime hα2 hps_lt_pow (by dsimp [M₀, N₀]; omega)
          (by dsimp [M₀, N₀, m]; omega)
          (by dsimp [M₀, N₀]; have h : (m - 2 * r - (n - 2 * k)) +
            (m - 2 * r + (n - 2 * k)) + 4 * r = 2 * m := by omega
              exact h) hMN_prod
      obtain ⟨-, -, -, h4ri, -, -⟩ := pair_construction_r_k_identities hi_lt hp_prime hp3 hα2
      have hr_eq : r = rSeq i := by
        have h4r_z : (4 : ℤ) * r = 2 * m - M₀ - N₀ := by
          dsimp [M₀, N₀]; zify [hdiff_lt.le, hr2, hk2]; ring
        rw [hM_eq, hN_eq] at h4r_z
        have h4r_z' : (4 : ℤ) * r = 4 * rSeq i := by linarith [h4ri]
        omega
      exact ⟨i, Finset.mem_range.mpr hi_lt, hr_eq ▸ hrx⟩
    · rintro ⟨i, hi, rfl⟩
      exact h_mem i (Finset.mem_range.mp hi)
  have h_inj : Set.InjOn (fun i ↦ rSeq i * (m - rSeq i)) (Finset.range s) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    obtain ⟨hri1, -, -, h4ri, -, hprodi⟩ := pair_construction_r_k_identities hi hp_prime hp3 hα2
    obtain ⟨hrj1, -, -, h4rj, -, hprodj⟩ := pair_construction_r_k_identities hj hp_prime hp3 hα2
    have hri2 : 2 * rSeq i ≤ m := by
      have hle : (2 : ℤ) * (rSeq i : ℤ) ≤ (m : ℤ) := by
        linarith [h4ri, Int.natCast_nonneg (M i), Int.natCast_nonneg (Nseq i)]
      exact_mod_cast hle
    have hrj2 : 2 * rSeq j ≤ m := by
      have hle : (2 : ℤ) * (rSeq j : ℤ) ≤ (m : ℤ) := by
        linarith [h4rj, Int.natCast_nonneg (M j), Int.natCast_nonneg (Nseq j)]
      exact_mod_cast hle
    have hr_eq : rSeq i = rSeq j :=
      (strictMonoOn_mul_sub m).injOn ⟨hri1, hri2⟩ ⟨hrj1, hrj2⟩ hij
    have hsum_ij : (M i : ℤ) + Nseq i = M j + Nseq j := by
      have hr_z : (rSeq i : ℤ) = rSeq j := by exact_mod_cast hr_eq
      have h4ri' : (4 : ℤ) * rSeq i = 2 * m - M i - Nseq i := h4ri
      have h4rj' : (4 : ℤ) * rSeq j = 2 * m - M j - Nseq j := h4rj
      linarith
    have hprod_ij : (M i : ℤ) * Nseq i = M j * Nseq j := by
      have h1 : M i * Nseq i = m ^ 2 - n ^ 2 := hprodi
      have h2 : M j * Nseq j = m ^ 2 - n ^ 2 := hprodj
      exact_mod_cast h1.trans h2.symm
    have hroot : ((M i : ℤ) - M j) * ((M i : ℤ) - Nseq j) = 0 := by
      have h1 : ((M i : ℤ) - M j) * ((M i : ℤ) - Nseq j) =
          (M i : ℤ) ^ 2 - (M j + Nseq j) * M i + M j * Nseq j := by ring
      rw [h1, ← hsum_ij, ← hprod_ij]
      ring
    have hMi_lt_Nj : M i < Nseq j := hM_lt_N_fn i j hi
    have hM_eq : M i = M j := by
      rcases mul_eq_zero.mp hroot with h1 | h2
      · omega
      · exfalso; exact absurd (show (M i : ℤ) = Nseq j by omega) (by exact_mod_cast hMi_lt_Nj.ne)
    have hpow_eq : p ^ (s - i) = p ^ (s - j) := by dsimp [M] at hM_eq; omega
    have hsub_eq : s - i = s - j := Nat.pow_right_injective hp_prime.one_lt hpow_eq
    omega
  refine ⟨n, m, hn_gt_max, hnm, ?_⟩
  rw [h_eq, Finset.card_image_of_injOn h_inj, Finset.card_range]

/-- For every `s : ℕ`, there exists a strictly increasing sequence
`n 0 < m 0 < n 1 < m 1 < ...` such that `(A (n k) ∩ A (m k)).card = s` for all `k`. -/
theorem exists_seq_card_inter_A_eq (s : ℕ) :
    ∃ n m : ℕ → ℕ, (∀ k : ℕ, n k < m k ∧ m k < n (k + 1)) ∧
      ∀ k : ℕ, (A (n k) ∩ A (m k)).card = s := by
  classical
  let step : ℕ → {p : ℕ × ℕ // p.1 < p.2 ∧ (A p.1 ∩ A p.2).card = s} :=
    Nat.rec
      (let p := exists_pair_gt_card_inter_A_eq s 0
       ⟨(p.choose, p.choose_spec.choose),
         p.choose_spec.choose_spec.2.1, p.choose_spec.choose_spec.2.2⟩)
      fun _ prev ↦
        let p := exists_pair_gt_card_inter_A_eq s prev.1.2
        ⟨(p.choose, p.choose_spec.choose),
          p.choose_spec.choose_spec.2.1, p.choose_spec.choose_spec.2.2⟩
  refine ⟨fun k ↦ (step k).1.1, fun k ↦ (step k).1.2, fun k ↦ ⟨(step k).2.1, ?_⟩,
    fun k ↦ (step k).2.2⟩
  dsimp [step]
  have hgt := (exists_pair_gt_card_inter_A_eq s (step k).1.2).choose_spec.choose_spec.1
  exact (le_max_right 2 (step k).1.2).trans_lt hgt

/-- For any strictly increasing interleaved sequence `n 0 < m 0 < n 1 < m 1 < ...`, the sets
`A (n k)` and `A (m k)` are pairwise distinct across indices `j < i`. -/
theorem A_ne_of_exists_seq {n m : ℕ → ℕ} (hinc : ∀ k : ℕ, n k < m k ∧ m k < n (k + 1))
    {j i : ℕ} (hji : j < i) : A (n j) ≠ A (n i) ∧ A (m j) ≠ A (m i) := by
  have hmono : ∀ a b : ℕ, a < b → n a + 1 < n b ∧ m a + 1 < m b := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
      · have ih' := ih hlt
        have hc := hinc b
        have hc' := hinc (b + 1)
        exact ⟨by omega, by omega⟩
      · have h1 := hinc a
        have h2 := hinc (a + 1)
        exact ⟨by omega, by omega⟩
  obtain ⟨hn_lt, hm_lt⟩ := hmono j i hji
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := congrArg Finset.card h
    rw [card_A_eq_div_two, card_A_eq_div_two] at hc
    omega
  · have hc := congrArg Finset.card h
    rw [card_A_eq_div_two, card_A_eq_div_two] at hc
    omega

/-- For every `s : ℕ`, there exist `2 ≤ n < m` such that `(A n ∩ A m).card = s`. -/
theorem unbounded_card_inter_A (s : ℕ) :
    ∃ m n : ℕ, 2 ≤ n ∧ n < m ∧ (A n ∩ A m).card = s := by
  obtain ⟨n, m, hgt, hnm, hcard⟩ := exists_pair_gt_card_inter_A_eq s 2
  exact ⟨m, n, by omega, hnm, hcard⟩

end Unboundedness

end Papers.arxiv_2503_24201

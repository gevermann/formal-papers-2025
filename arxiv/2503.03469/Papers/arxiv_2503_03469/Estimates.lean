module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbora Batíková, Tomáš J. Kepka, Petr
   C. Němec, "One inequality inspired by Erdős", arXiv:2503.03469,
   https://arxiv.org/abs/2503.03469. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.03469/README.md.
-/

public import Papers.arxiv_2503_03469.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Interval Expansion Estimates and Asymptotic Positivity (`arXiv:2503.03469`)

This module proves the interval expansion estimates (`lemma2_i`, `lemma2_ii`, `lemma2_iii`),
the maximal constant-`(r, m)` interval characterization (`lemma3` and `kSeq` recurrence laws),
and the dyadic-regime positivity theorem for all $n > 4096$ (`remark3_even`, `remark3_odd`,
`remark3_interval`, `remark3_gt_4096`, `remark3_4096`).

Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.03469».lemma2_i`, `Papers.«arxiv-2503.03469».lemma2_ii`,
  `Papers.«arxiv-2503.03469».lemma2_ii_eq`, `Papers.«arxiv-2503.03469».lemma2_iii`,
  `Papers.«arxiv-2503.03469».lemma2_iii_eq`: two-sided bounds and sign-propagation intervals.
- `Papers.«arxiv-2503.03469».lemma3`, `Papers.«arxiv-2503.03469».a_le_b`,
  `Papers.«arxiv-2503.03469».b_pos`, `Papers.«arxiv-2503.03469».r_b`,
  `Papers.«arxiv-2503.03469».m_b`, `Papers.«arxiv-2503.03469».x_mono_on_b_interval`:
  maximality of $b(a)$ and monotonicity of $x$ on $[a, b(a)]$.
- `Papers.«arxiv-2503.03469».kSeq_pos`, `Papers.«arxiv-2503.03469».kSeq_lt_succ`,
  `Papers.«arxiv-2503.03469».r_kSeq_sub_one`, `Papers.«arxiv-2503.03469».m_kSeq_sub_one`,
  `Papers.«arxiv-2503.03469».r_or_m_kSeq_succ`: properties of the maximal regime sequence
  $k_{i+1}$.
- `Papers.«arxiv-2503.03469».remark3_even`, `Papers.«arxiv-2503.03469».remark3_odd`,
  `Papers.«arxiv-2503.03469».remark3_interval`, `Papers.«arxiv-2503.03469».remark3_gt_4096`,
  `Papers.«arxiv-2503.03469».remark3_4096`: positivity of $x(n)$ on dyadic intervals
  $(2^s, 2^{s+1}]$ ($s \ge 12$) and for all $n > 4096$.

## Source correspondence

- `main.tex` (`arXiv:2503.03469`):
  - Lemma 1: `lemma2_i`, `lemma2_ii`, `lemma2_iii`.
  - Lemma 2: `lemma3`.
  - Remark 1: `remark3_even`, `remark3_odd`, `remark3_interval`, `remark3_gt_4096`,
    `remark3_4096`.
  - Theorem 1(vi) interval partition properties: `kSeq_pos`, `kSeq_lt_succ`,
    `r_kSeq_sub_one`, `m_kSeq_sub_one`, `r_or_m_kSeq_succ`, `x_mono_on_kSeq_interval`.
-/

@[expose] public section

namespace Papers.arxiv_2503_03469

/-! ### 1. Monotonicity Sandwich and Sign Expansion -/

/-- Two-sided sandwich bound for `x n` on `[a, b]`:
`z a - (r b + 1) * m b ≤ x n ≤ z b - (r a + 1) * m a`. -/
theorem lemma2_i {a b n : ℕ} (han : a ≤ n) (hnb : n ≤ b) :
    z a - ((r b : ℤ) + 1) * (m b : ℤ) ≤ x n ∧
      x n ≤ z b - ((r a : ℤ) + 1) * (m a : ℤ) := by
  rw [x_def]
  have hz1 : z a ≤ z n := z_mono han
  have hz2 : z n ≤ z b := z_mono hnb
  have hr1 : (r a : ℤ) ≤ r n := Int.ofNat_le.mpr (r_mono han)
  have hr2 : (r n : ℤ) ≤ r b := Int.ofNat_le.mpr (r_mono hnb)
  have hm1 : (m a : ℤ) ≤ m n := Int.ofNat_le.mpr (m_mono han)
  have hm2 : (m n : ℤ) ≤ m b := Int.ofNat_le.mpr (m_mono hnb)
  have hprod1 : ((r a : ℤ) + 1) * (m a : ℤ) ≤ ((r n : ℤ) + 1) * (m n : ℤ) := by nlinarith
  have hprod2 : ((r n : ℤ) + 1) * (m n : ℤ) ≤ ((r b : ℤ) + 1) * (m b : ℤ) := by nlinarith
  omega

/-- Upward propagation of `x n < 0` from an upper bound `2 * b ≤ 3 * (r a + 1) * m a`. -/
theorem lemma2_ii_of_le {a b n : ℕ} (han : a ≤ n) (hnb : n ≤ b)
    (hb : 2 * (b : ℤ) ≤ 3 * ((r a : ℤ) + 1) * (m a : ℤ)) : x n < 0 := by
  have hlt : 3 * z b < 2 * (b : ℤ) := mul_three_z_lt b
  have hupper : x n ≤ z b - ((r a : ℤ) + 1) * (m a : ℤ) := (lemma2_i han hnb).2
  linarith

/-- Upward sign propagation from `x a < 0` up to the largest integer `b` satisfying
`2 * b ≤ 3 * (r a + 1) * m a`. -/
theorem lemma2_ii {a b : ℕ} (hxa : x a < 0)
    (hb : 2 * (b : ℤ) ≤ 3 * ((r a : ℤ) + 1) * (m a : ℤ) ∧
      ∀ k : ℤ, 2 * k ≤ 3 * ((r a : ℤ) + 1) * (m a : ℤ) → k ≤ b) :
    a ≤ b ∧ ∀ n : ℕ, a ≤ n → n ≤ b → x n < 0 := by
  have hza : z a < ((r a : ℤ) + 1) * (m a : ℤ) := by
    rw [x_def] at hxa
    omega
  have ha_le : 2 * (a : ℤ) ≤ 3 * ((r a : ℤ) + 1) * (m a : ℤ) := by
    simpa only [mul_assoc] using z_lt_iff.mp hza
  have hab : a ≤ b := Int.ofNat_le.mp (hb.2 a ha_le)
  exact ⟨hab, fun n han hnb => lemma2_ii_of_le han hnb hb.1⟩

/-- Explicit floor-division form of upward negative sign propagation. -/
theorem lemma2_ii_eq {a n : ℕ} (han : a ≤ n) (hnb : n ≤ (3 * (r a + 1) * m a) / 2) :
    x n < 0 := by
  apply lemma2_ii_of_le han hnb
  have hdiv : 2 * ((3 * (r a + 1) * m a) / 2) ≤ 3 * (r a + 1) * m a :=
    Nat.mul_div_le (3 * (r a + 1) * m a) 2
  zify at hdiv ⊢
  linarith

/-- Downward propagation of `0 < x n` from a lower bound `3 * (r b + 1) * m b + 4 ≤ 2 * a`. -/
theorem lemma2_iii_of_le {a b n : ℕ} (han : a ≤ n) (hnb : n ≤ b)
    (ha : 3 * ((r b : ℤ) + 1) * (m b : ℤ) + 4 ≤ 2 * (a : ℤ)) : 0 < x n := by
  have hlt : 2 * (a : ℤ) ≤ 3 * (z a + 1) := z_lt_iff.mp (lt_add_one (z a))
  have hlower : z a - ((r b : ℤ) + 1) * (m b : ℤ) ≤ x n := (lemma2_i han hnb).1
  linarith

/-- Downward sign propagation from `0 < x b` down to the least integer `a` satisfying
`2 * a ≥ 3 * (r b + 1) * m b + 4`. -/
theorem lemma2_iii {a b : ℕ} (hxb : 0 < x b)
    (ha : 3 * ((r b : ℤ) + 1) * (m b : ℤ) + 4 ≤ 2 * (a : ℤ) ∧
      ∀ k : ℤ, 3 * ((r b : ℤ) + 1) * (m b : ℤ) + 4 ≤ 2 * k → (a : ℤ) ≤ k) :
    a ≤ b ∧ ∀ n : ℕ, a ≤ n → n ≤ b → 0 < x n := by
  have hzb : ((r b : ℤ) + 1) * (m b : ℤ) + 1 ≤ z b := by
    rw [x_def] at hxb
    omega
  have hb_ge : 3 * ((r b : ℤ) + 1) * (m b : ℤ) + 4 ≤ 2 * (b : ℤ) := by
    have hlt := le_z_iff.mp hzb
    linarith
  have hab : a ≤ b := Int.ofNat_le.mp (ha.2 b hb_ge)
  exact ⟨hab, fun n han hnb => lemma2_iii_of_le han hnb ha.1⟩

/-- Explicit ceiling-division form of downward positive sign propagation. -/
theorem lemma2_iii_eq {b n : ℕ} (han : (3 * (r b + 1) * m b + 5) / 2 ≤ n) (hnb : n ≤ b) :
    0 < x n := by
  apply lemma2_iii_of_le han hnb
  have hdiv : 3 * (r b + 1) * m b + 4 ≤ 2 * ((3 * (r b + 1) * m b + 5) / 2) := by
    omega
  zify at hdiv ⊢
  linarith

/-! ### 2. Constant-Regime Right Endpoint `b(a)` and Sequence `k_{i+1}` -/

private lemma le_half_pred_sq_iff {k t : ℕ} :
    k ≤ ((t + 1) ^ 2 - 1) / 2 ↔ 2 * k < (t + 1) ^ 2 := by
  rw [Nat.le_div_iff_mul_le (by decide)]
  have hsq : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow 2 (t + 1) (Nat.succ_pos t)
  omega

/-- Membership characterization for `k ≤ b a`: `2 * k < (m a + 1) ^ 2` and `k ≤ 2 ^ r a`. -/
theorem le_b_iff {a k : ℕ} : k ≤ b a ↔ 2 * k < (m a + 1) ^ 2 ∧ k ≤ 2 ^ r a := by
  rw [b_def, le_min_iff, le_half_pred_sq_iff]

/-- Every `a` satisfies `a ≤ b a`. -/
theorem a_le_b (a : ℕ) : a ≤ b a :=
  le_b_iff.mpr ⟨lt_succ_m_sq a, le_two_pow_r a⟩

/-- Positivity of `a` implies positivity of `b a`. -/
theorem b_pos {a : ℕ} (ha : 0 < a) : 0 < b a :=
  lt_of_lt_of_le ha (a_le_b a)

/-- `r` is constant on `[a, b a]`: `r (b a) = r a`. -/
@[simp]
theorem r_b (a : ℕ) : r (b a) = r a := by
  apply le_antisymm
  · exact r_le_iff.mpr (le_b_iff.mp le_rfl).2
  · exact r_mono (a_le_b a)

/-- `m` is constant on `[a, b a]`: `m (b a) = m a`. -/
@[simp]
theorem m_b (a : ℕ) : m (b a) = m a := by
  apply le_antisymm
  · rw [← Nat.lt_succ_iff, m_lt_iff]
    exact (le_b_iff.mp le_rfl).1
  · exact m_mono (a_le_b a)

/-- Maximality of `b a`: every `k` with `r k = r a` and `m k = m a` satisfies `k ≤ b a`. -/
theorem le_b_of_r_eq_of_m_eq {a k : ℕ} (hr : r k = r a) (hm : m k = m a) : k ≤ b a := by
  refine le_b_iff.mpr ⟨?_, ?_⟩
  · rw [← hm]
    exact lt_succ_m_sq k
  · rw [← hr]
    exact le_two_pow_r k

/-- Constancy of `r` and `m`, and monotonicity of `x`, across `[a, b a]`. -/
theorem x_mono_on_b_interval {a n₁ n₂ : ℕ} (ha1 : a ≤ n₁) (h12 : n₁ ≤ n₂) (h2b : n₂ ≤ b a) :
    x a ≤ x n₁ ∧ x n₁ = z n₁ - ((r a : ℤ) + 1) * (m a : ℤ) ∧
      x n₁ ≤ x n₂ ∧ x n₂ ≤ x (b a) := by
  have hr1 : r n₁ = r a := le_antisymm (r_b a ▸ r_mono (h12.trans h2b)) (r_mono ha1)
  have hm1 : m n₁ = m a := le_antisymm (m_b a ▸ m_mono (h12.trans h2b)) (m_mono ha1)
  have hr2 : r n₂ = r a := le_antisymm (r_b a ▸ r_mono h2b) (r_mono (ha1.trans h12))
  have hm2 : m n₂ = m a := le_antisymm (m_b a ▸ m_mono h2b) (m_mono (ha1.trans h12))
  have hxa : x a = z a - ((r a : ℤ) + 1) * (m a : ℤ) := x_def a
  have hxn1 : x n₁ = z n₁ - ((r a : ℤ) + 1) * (m a : ℤ) := by rw [x_def, hr1, hm1]
  have hxn2 : x n₂ = z n₂ - ((r a : ℤ) + 1) * (m a : ℤ) := by rw [x_def, hr2, hm2]
  have hxb : x (b a) = z (b a) - ((r a : ℤ) + 1) * (m a : ℤ) := by rw [x_def, r_b, m_b]
  have hz1 : z a ≤ z n₁ := z_mono ha1
  have hz12 : z n₁ ≤ z n₂ := z_mono h12
  have hz2b : z n₂ ≤ z (b a) := z_mono h2b
  omega

/-- Full characterization of `b a` as the largest positive integer with `r k = s` and `m k = t`. -/
theorem lemma3 {a s t q : ℕ} (ha : 0 < a) (hrs : r a = s) (hmt : m a = t)
    (hq : 2 * q < (t + 1) ^ 2 ∧ ∀ k : ℕ, 2 * k < (t + 1) ^ 2 → k ≤ q) :
    b a = min q (2 ^ s) ∧ 0 < b a ∧ r (b a) = s ∧ m (b a) = t ∧
      (∀ k : ℕ, 0 < k → r k = s → m k = t → k ≤ b a) ∧
      (∀ n₁ n₂ : ℕ, 0 < n₁ → 0 < n₂ → a ≤ n₁ → n₁ ≤ n₂ → n₂ ≤ b a →
        x a ≤ x n₁ ∧ x n₁ = z n₁ - ((r a : ℤ) + 1) * (m a : ℤ) ∧
          x n₁ ≤ x n₂ ∧ x n₂ ≤ x (b a)) := by
  have hq_eq : q = ((t + 1) ^ 2 - 1) / 2 :=
    le_antisymm (le_half_pred_sq_iff.mpr hq.1) (hq.2 _ (le_half_pred_sq_iff.mp le_rfl))
  refine ⟨?_, b_pos ha, hrs ▸ r_b a, hmt ▸ m_b a, ?_, ?_⟩
  · rw [b_def, hrs, hmt, hq_eq]
  · intro k _ hrk hmk
    exact le_b_of_r_eq_of_m_eq (hrk.trans hrs.symm) (hmk.trans hmt.symm)
  · intro n₁ n₂ _ _ ha1 h12 h2b
    exact x_mono_on_b_interval ha1 h12 h2b

/-- Every recursive endpoint `kSeq i` is positive. -/
theorem kSeq_pos : ∀ i : ℕ, 0 < kSeq i
  | 0 => by simp
  | i + 1 => by
    rw [kSeq_succ]
    exact Nat.succ_pos _

/-- Strictly increasing step `kSeq i < kSeq (i + 1)`. -/
theorem kSeq_lt_succ (i : ℕ) : kSeq i < kSeq (i + 1) := by
  rw [kSeq_succ, Nat.lt_succ_iff]
  exact a_le_b (kSeq i)

/-- Strict monotonicity of `kSeq`. -/
theorem kSeq_strictMono : StrictMono kSeq :=
  strictMono_nat_of_lt_succ kSeq_lt_succ

/-- Constancy of `r` at the right endpoint `kSeq (i + 1) - 1 = b (kSeq i)`. -/
theorem r_kSeq_sub_one (i : ℕ) : r (kSeq (i + 1) - 1) = r (kSeq i) := by
  rw [kSeq_succ, Nat.add_sub_cancel, r_b]

/-- Constancy of `m` at the right endpoint `kSeq (i + 1) - 1 = b (kSeq i)`. -/
theorem m_kSeq_sub_one (i : ℕ) : m (kSeq (i + 1) - 1) = m (kSeq i) := by
  rw [kSeq_succ, Nat.add_sub_cancel, m_b]

/-- At each regime transition `kSeq (i + 1) = b (kSeq i) + 1`, either `r` or `m` jumps by `1`. -/
theorem r_or_m_kSeq_succ (i : ℕ) :
    r (kSeq (i + 1)) = r (kSeq i) + 1 ∨ m (kSeq (i + 1)) = m (kSeq i) + 1 := by
  set a := kSeq i
  rw [kSeq_succ, b_def]
  rcases min_cases (((m a + 1) ^ 2 - 1) / 2) (2 ^ r a) with ⟨hmin, hle⟩ | ⟨hmin, hle⟩
  · right
    rw [hmin, m_eq_iff]
    have hsq1 : 1 ≤ (m a + 1) ^ 2 := Nat.one_le_pow 2 (m a + 1) (Nat.succ_pos (m a))
    have hdiv1 : (m a + 1) ^ 2 ≤ 2 * ((((m a + 1) ^ 2 - 1) / 2) + 1) := by omega
    have hdiv2 : 2 * ((((m a + 1) ^ 2 - 1) / 2) + 1) ≤ (m a + 1) ^ 2 + 1 := by omega
    have hsq2 : (m a + 1) ^ 2 + 1 < (m a + 1 + 1) ^ 2 := by ring_nf; omega
    exact ⟨hdiv1, lt_of_le_of_lt hdiv2 hsq2⟩
  · left
    rw [hmin, r_eq_succ_iff]
    have hpow1 : 1 ≤ 2 ^ r a := Nat.one_le_pow (r a) 2 (by decide)
    have hpow2 : 2 ^ (r a + 1) = 2 * 2 ^ r a := pow_succ' 2 (r a)
    omega

/-- Monotonicity of `x` on every maximal constant-`(r, m)` interval `[kSeq i, kSeq (i + 1) - 1]`. -/
theorem x_mono_on_kSeq_interval {i n₁ n₂ : ℕ} (h1 : kSeq i ≤ n₁) (h12 : n₁ ≤ n₂)
    (h2 : n₂ ≤ kSeq (i + 1) - 1) :
    x (kSeq i) ≤ x n₁ ∧ x n₁ = z n₁ - ((r (kSeq i) : ℤ) + 1) * (m (kSeq i) : ℤ) ∧
      x n₁ ≤ x n₂ ∧ x n₂ ≤ x (kSeq (i + 1) - 1) := by
  rw [kSeq_succ, Nat.add_sub_cancel] at h2 ⊢
  exact x_mono_on_b_interval h1 h12 h2

/-! ### 3. Dyadic-Interval Bounds and Positivity for `n > 4096` -/

private lemma two_pow_two_mul_add_one_mod_three :
    ∀ k : ℕ, ∃ p : ℕ, 2 ^ (2 * k + 1) = 3 * p + 2
  | 0 => ⟨0, by decide⟩
  | k + 1 => by
    obtain ⟨p, hp⟩ := two_pow_two_mul_add_one_mod_three k
    refine ⟨4 * p + 2, ?_⟩
    have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
    omega

/-- Dyadic evaluation at even powers `s = 2 * k`:
`2 ^ k ≤ m (2 ^ (2 * k)) < 2 ^ (k + 1)` and `2 ^ (2 * k + 1) = 3 * z (2 ^ (2 * k)) + 2`. -/
theorem remark3_even (k : ℕ) :
    2 ^ k ≤ m (2 ^ (2 * k)) ∧ m (2 ^ (2 * k)) < 2 ^ (k + 1) ∧
      (2 ^ (2 * k + 1) : ℤ) = 3 * z (2 ^ (2 * k)) + 2 := by
  have hm1 : (2 ^ k) ^ 2 ≤ 2 * 2 ^ (2 * k) := by
    have h1 : (2 ^ k) ^ 2 = 2 ^ (2 * k) := by ring
    have h2 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow (2 * k) 2 (by decide)
    omega
  have hm2 : 2 * 2 ^ (2 * k) < (2 ^ (k + 1)) ^ 2 := by
    have h1 : (2 ^ (k + 1)) ^ 2 = 2 * (2 * 2 ^ (2 * k)) := by ring
    have h2 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow (2 * k) 2 (by decide)
    omega
  obtain ⟨p, hp⟩ := two_pow_two_mul_add_one_mod_three k
  have hz : z (2 ^ (2 * k)) = (p : ℤ) := by
    rw [z_eq_natCast_iff]
    have hmul : 2 * 2 ^ (2 * k) = 2 ^ (2 * k + 1) := by ring
    omega
  refine ⟨le_m_iff.mpr hm1, m_lt_iff.mpr hm2, ?_⟩
  rw [hz]
  exact_mod_cast hp

/-- Dyadic evaluation at odd powers `s = 2 * k + 1`:
`m (2 ^ (2 * k + 1)) = 2 ^ (k + 1)` and `2 ^ (2 * k + 2) = 3 * z (2 ^ (2 * k + 1)) + 1`. -/
theorem remark3_odd (k : ℕ) :
    m (2 ^ (2 * k + 1)) = 2 ^ (k + 1) ∧
      (2 ^ (2 * k + 2) : ℤ) = 3 * z (2 ^ (2 * k + 1)) + 1 := by
  have hm : m (2 ^ (2 * k + 1)) = 2 ^ (k + 1) := by
    rw [m_def]
    have hpow : 2 * 2 ^ (2 * k + 1) = (2 ^ (k + 1)) ^ 2 := by ring
    rw [hpow, Nat.sqrt_eq']
  obtain ⟨p, hp⟩ := two_pow_two_mul_add_one_mod_three k
  have hpow2 : 2 ^ (2 * k + 2) = 3 * (2 * p + 1) + 1 := by
    have hmul : 2 ^ (2 * k + 2) = 2 * 2 ^ (2 * k + 1) := by ring
    omega
  have hz : z (2 ^ (2 * k + 1)) = ((2 * p + 1 : ℕ) : ℤ) := by
    rw [z_eq_natCast_iff]
    have hmul : 2 * 2 ^ (2 * k + 1) = 2 ^ (2 * k + 2) := by ring
    omega
  refine ⟨hm, ?_⟩
  rw [hz]
  exact_mod_cast hpow2

private lemma six_mul_add_ten_le_two_pow : ∀ {k : ℕ}, 6 ≤ k → 6 * k + 10 ≤ 2 ^ k
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, hk => by omega
  | 3, hk => by omega
  | 4, hk => by omega
  | 5, hk => by omega
  | 6, _ => by decide
  | k + 7, _ => by
    have ih : 6 * (k + 6) + 10 ≤ 2 ^ (k + 6) := six_mul_add_ten_le_two_pow (by omega)
    have hpow : 2 ^ (k + 7) = 2 * 2 ^ (k + 6) := pow_succ' 2 (k + 6)
    omega

/-- For every `s ≥ 12` and every `n` with `2 ^ s < n ≤ 2 ^ (s + 1)`, we have `r n = s + 1` and
`0 < x n`. -/
theorem remark3_interval {s n : ℕ} (hs : 12 ≤ s) (hlo : 2 ^ s < n) (hhi : n ≤ 2 ^ (s + 1)) :
    r n = s + 1 ∧ 0 < x n := by
  have hr : r n = s + 1 := r_eq_succ_iff.mpr ⟨hlo, hhi⟩
  have hlow : z (2 ^ s) - ((r (2 ^ (s + 1)) : ℤ) + 1) * (m (2 ^ (s + 1)) : ℤ) ≤ x n :=
    (lemma2_i (le_of_lt hlo) hhi).1
  rw [r_two_pow] at hlow
  rcases Nat.even_or_odd' s with ⟨k, rfl | rfl⟩
  · have hk : 6 ≤ k := by omega
    obtain ⟨_, _, hz⟩ := remark3_even k
    obtain ⟨hm, _⟩ := remark3_odd k
    have hpow_k : (6 * (k : ℤ) + 10) ≤ (2 ^ k : ℤ) := by
      exact_mod_cast six_mul_add_ten_le_two_pow hk
    have hpow_pos : (0 : ℤ) < 2 ^ (k + 1) := by positivity
    have halg : 3 * x n ≥ (2 ^ (k + 1) : ℤ) * ((2 ^ k : ℤ) - (6 * (k : ℤ) + 6)) - 2 := by
      have h1 : (2 ^ (2 * k + 1) : ℤ) = (2 ^ (k + 1) : ℤ) * (2 ^ k : ℤ) := by ring
      rw [hm] at hlow
      push_cast at hlow ⊢
      linarith
    have hpos : (0 : ℤ) < 3 * x n := by nlinarith
    exact ⟨hr, by omega⟩
  · have hk : 6 ≤ k := by omega
    obtain ⟨_, hz⟩ := remark3_odd k
    obtain ⟨_, hm_lt, _⟩ := remark3_even (k + 1)
    have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
    have hk2 : k + 1 + 1 = k + 2 := by omega
    rw [hidx, hk2] at hm_lt
    zify at hm_lt
    have hm_le : (m (2 ^ (2 * k + 2)) : ℤ) ≤ (2 ^ (k + 2) : ℤ) - 1 := by omega
    have hpow_k : (6 * (k : ℤ) + 10) ≤ (2 ^ k : ℤ) := by
      exact_mod_cast six_mul_add_ten_le_two_pow hk
    have hpow_pos : (0 : ℤ) < 2 ^ (k + 2) := by positivity
    have hmul_le : 3 * (2 * (k : ℤ) + 3) * (m (2 ^ (2 * k + 2)) : ℤ) ≤
        (6 * (k : ℤ) + 9) * ((2 ^ (k + 2) : ℤ) - 1) := by
      have hcoeff : (0 : ℤ) ≤ 6 * (k : ℤ) + 9 := by omega
      have h3 : 3 * (2 * (k : ℤ) + 3) = 6 * (k : ℤ) + 9 := by ring
      rw [h3]
      exact mul_le_mul_of_nonneg_left hm_le hcoeff
    have hpow_eq : (2 ^ (2 * k + 2) : ℤ) = (2 ^ (k + 2) : ℤ) * (2 ^ k : ℤ) := by ring
    have hpow_idx : 2 * k + 1 + 1 = 2 * k + 2 := by omega
    rw [hpow_idx] at hlow
    push_cast at hlow
    have hlow3 : 3 * z (2 ^ (2 * k + 1)) -
        3 * (2 * (k : ℤ) + 3) * (m (2 ^ (2 * k + 2)) : ℤ) ≤ 3 * x n := by
      linarith
    have hge : 3 * x n ≥ (2 ^ (k + 2) : ℤ) * ((2 ^ k : ℤ) - (6 * (k : ℤ) + 9)) +
        (6 * (k : ℤ) + 8) := by
      linarith
    have hpos : (0 : ℤ) < 3 * x n := by nlinarith
    exact ⟨hr, by omega⟩

/-- Positivity of `x n` for every `n > 4096`. -/
theorem remark3_gt_4096 {n : ℕ} (hn : 4096 < n) : 0 < x n := by
  have hn1 : 1 < n := by omega
  have hr_gt : 12 < r n := lt_r_iff.mpr (by omega)
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r n ≠ 0)
  have hs12 : 12 ≤ s := by omega
  have hlo : 2 ^ s < n := by
    have hpred := two_pow_pred_r_lt hn1
    rwa [hs, Nat.succ_sub_one] at hpred
  have hhi : n ≤ 2 ^ (s + 1) := by
    have hle := le_two_pow_r n
    rwa [hs] at hle
  exact (remark3_interval hs12 hlo hhi).2

/-- Exact values `z 4096 = 2730`, `m 4096 = 90`, `r 4096 = 12`, and `x 4096 = 1560`. -/
theorem remark3_4096 :
    z 4096 = 2730 ∧ m 4096 = 90 ∧ r 4096 = 12 ∧ x 4096 = 1560 := by
  have hz : z 4096 = 2730 := z_eq_iff.mpr (by decide)
  have hm : m 4096 = 90 := m_eq_iff.mpr (by decide)
  have hr : r 4096 = 12 := by simpa only [show (4096 : ℕ) = 2 ^ 12 by decide] using r_two_pow 12
  refine ⟨hz, hm, hr, ?_⟩
  rw [x_def, hz, hm, hr]
  norm_num

end Papers.arxiv_2503_03469

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Claudio A. Gallegos,
   Néstor Jara, "Discrete $\mu$-dichotomy spectrum: beyond uniformity and new insights",
   arXiv:2501.04676v1, https://arxiv.org/abs/2501.04676. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Trigonometric Density of the Natural Numbers Modulo $2\pi$

Density of natural-number translates modulo $2\pi$ proved under standard Lean axioms from the
irrationality of $\pi$ and the pigeonhole principle, together with Lipschitz cosine estimates near
even and odd integer multiples of $\pi$.

## Main declarations

- `Papers.arxiv_2501_04676.exists_nat_ge_mod_two_pi_near`: arbitrary real targets can be
  approximated modulo $2\pi$ within any $\delta > 0$ by natural numbers $n \ge N$.
- `Papers.arxiv_2501_04676.cos_gt_of_near_mul_two_pi`,
  `Papers.arxiv_2501_04676.cos_lt_of_near_pi_add_mul_two_pi`: cosine bounds near $2\pi m$ and
  $\pi + 2\pi m$.
- `Papers.arxiv_2501_04676.exists_nat_ge_cos_gt`,
  `Papers.arxiv_2501_04676.exists_nat_ge_cos_lt`: existence of arbitrarily large natural numbers
  $n$ with $\cos n > 1 - \varepsilon$ and $\cos n < -1 + \varepsilon$.
- `Papers.arxiv_2501_04676.exists_nat_pos_mod_pi_near`: existence of positive integer steps
  approximating $\pi$ modulo $2\pi$.

## Source correspondence

Supports the sharp parameter lower bounds and unbounded-trajectory verifications for the discrete
cosine-oscillation examples in `arXiv:2501.04676v1`
(`Newintroresumida.tex`, and
`\label{773}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_04676

private lemma exists_pos_nat_sub_int_mul_two_pi_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℕ, 0 < d ∧ ∃ q : ℤ,
      (d : ℝ) - (q : ℝ) * (2 * Real.pi) ≠ 0 ∧
      |(d : ℝ) - (q : ℝ) * (2 * Real.pi)| < δ := by
  set P : ℝ := 2 * Real.pi
  have hP : 0 < P := Real.two_pi_pos
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (P / δ)
  set K : ℕ := K₀ + 1
  have hK_pos : 0 < K := Nat.succ_pos K₀
  have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hPK : P / (K : ℝ) < δ := by
    rw [div_lt_iff₀ hK_real_pos]
    have hlt : P / δ < K := lt_of_lt_of_le hK₀ (by exact_mod_cast Nat.le_succ K₀)
    have h1 : P < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hlt
    linarith
  let bucket : ℕ → ℕ := fun i => Nat.floor ((K : ℝ) * Int.fract ((i : ℝ) / P))
  have hmaps : Set.MapsTo bucket (Finset.range (K + 1)) (Finset.range K) := by
    intro i _
    rw [Finset.coe_range, Set.mem_Iio]
    refine Nat.floor_lt (mul_nonneg hK_real_pos.le (Int.fract_nonneg _)) |>.mpr ?_
    simpa only [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one _) hK_real_pos
  have hcard : (Finset.range K).card < (Finset.range (K + 1)).card := by
    simp only [Finset.card_range, lt_add_iff_pos_right, zero_lt_one]
  obtain ⟨i, _, j, _, hij, hbij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hpair : ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧ bucket k₁ = bucket k₂ := by
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨i, j, hlt, hbij⟩
    · exact ⟨j, i, hlt, hbij.symm⟩
  obtain ⟨k₁, k₂, hlt, hfeq⟩ := hpair
  set d : ℕ := k₂ - k₁
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
  set q : ℤ := ⌊(k₂ : ℝ) / P⌋ - ⌊(k₁ : ℝ) / P⌋
  have hk₂₁ : ((d : ℝ) / P - (q : ℝ)) =
      Int.fract ((k₂ : ℝ) / P) - Int.fract ((k₁ : ℝ) / P) := by
    have hd_cast : (d : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) := by
      rw [Nat.cast_sub hlt.le]
    simp only [Int.fract, q, Int.cast_sub]
    rw [hd_cast]
    ring
  have hdiff_lt : |(K : ℝ) * (Int.fract ((k₂ : ℝ) / P) - Int.fract ((k₁ : ℝ) / P))| < 1 := by
    set b : ℕ := bucket k₁
    have h₁_le : (b : ℝ) ≤ (K : ℝ) * Int.fract ((k₁ : ℝ) / P) :=
      Nat.floor_le (mul_nonneg hK_real_pos.le (Int.fract_nonneg _))
    have h₁_lt : (K : ℝ) * Int.fract ((k₁ : ℝ) / P) < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    have h₂_le : (b : ℝ) ≤ (K : ℝ) * Int.fract ((k₂ : ℝ) / P) := by
      simpa only [b, hfeq] using Nat.floor_le (mul_nonneg hK_real_pos.le (Int.fract_nonneg _))
    have h₂_lt : (K : ℝ) * Int.fract ((k₂ : ℝ) / P) < (b : ℝ) + 1 := by
      simpa only [b, hfeq] using Nat.lt_floor_add_one _
    rw [mul_sub]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hr_eq : ((d : ℝ) - (q : ℝ) * P) =
      P * (Int.fract ((k₂ : ℝ) / P) - Int.fract ((k₁ : ℝ) / P)) := by
    rw [← hk₂₁]
    field_simp [hP.ne']
  have hr_lt : |(d : ℝ) - (q : ℝ) * P| < δ := by
    have h1 : (K : ℝ) * |(d : ℝ) - (q : ℝ) * P| < P := by
      have hmul : (K : ℝ) * |(d : ℝ) - (q : ℝ) * P| =
          P * |(K : ℝ) * (Int.fract ((k₂ : ℝ) / P) - Int.fract ((k₁ : ℝ) / P))| := by
        rw [hr_eq, abs_mul, abs_of_pos hP]
        have habs : P * |(K : ℝ) * (Int.fract ((k₂ : ℝ) / P) - Int.fract ((k₁ : ℝ) / P))| =
            P * (|(K : ℝ)| * |Int.fract ((k₂ : ℝ) / P) - Int.fract ((k₁ : ℝ) / P)|) := by
          rw [abs_mul]
        rw [habs, abs_of_pos hK_real_pos]
        ring
      rw [hmul]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hdiff_lt hP
    have h2 : |(d : ℝ) - (q : ℝ) * P| < P / (K : ℝ) := (lt_div_iff₀' hK_real_pos).mpr h1
    exact lt_trans h2 hPK
  have hr_ne : (d : ℝ) - (q : ℝ) * P ≠ 0 := by
    intro hzero
    have hdq : (d : ℝ) = (q : ℝ) * P := sub_eq_zero.mp hzero
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, Int.cast_zero, zero_mul] at hdq
      have : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      linarith
    have hpi : Real.pi = ((d : ℤ) : ℝ) / ((2 * q : ℤ) : ℝ) := by
      have h2q : ((2 * q : ℤ) : ℝ) ≠ 0 := by
        exact_mod_cast mul_ne_zero two_ne_zero hq_ne
      rw [eq_div_iff h2q]
      push_cast
      linarith [hdq]
    exact irrational_pi.ne_rational (d : ℤ) (2 * q) hpi
  exact ⟨d, hd_pos, q, hr_ne, hr_lt⟩

/-- For any real target `θ₀`, tolerance `δ > 0`, and lower bound `N : ℕ`, there exists `n ≥ N`
approximating `θ₀` modulo `2 * Real.pi` within `δ`. -/
theorem exists_nat_ge_mod_two_pi_near (θ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∃ m : ℤ, |(n : ℝ) - θ₀ - (m : ℝ) * (2 * Real.pi)| < δ := by
  set P : ℝ := 2 * Real.pi
  have hP : 0 < P := Real.two_pi_pos
  obtain ⟨d, _, q, hr_ne, hr_lt⟩ := exists_pos_nat_sub_int_mul_two_pi_lt hδ
  set r : ℝ := (d : ℝ) - (q : ℝ) * P
  set m₀ : ℤ := ⌊((N : ℝ) - θ₀) / P⌋
  set y : ℝ := ((N : ℝ) - θ₀) - (m₀ : ℝ) * P
  have hy_eq : y = P * Int.fract (((N : ℝ) - θ₀) / P) := by
    simp only [y, m₀, Int.fract]
    rw [mul_sub, mul_div_cancel₀ _ hP.ne', mul_comm P]
  have hy_nonneg : 0 ≤ y := by
    rw [hy_eq]
    exact mul_nonneg hP.le (Int.fract_nonneg _)
  have hy_lt : y < P := by
    rw [hy_eq]
    simpa only [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one _) hP
  rcases lt_or_gt_of_ne hr_ne with hr_neg | hr_pos
  · set s : ℝ := -r
    have hs_pos : 0 < s := neg_pos.mpr hr_neg
    have hs_lt : s < δ := by
      simpa only [s, abs_of_neg hr_neg] using hr_lt
    set t : ℕ := Nat.floor (y / s)
    have ht_le : (t : ℝ) ≤ y / s := Nat.floor_le (div_nonneg hy_nonneg hs_pos.le)
    have hlt_t : y / s < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (t : ℝ) * s ≤ y := (le_div_iff₀ hs_pos).mp ht_le
    have h2 : y < ((t : ℝ) + 1) * s := (div_lt_iff₀ hs_pos).mp hlt_t
    refine ⟨N + t * d, Nat.le_add_right N (t * d), m₀ + (t : ℤ) * q, ?_⟩
    have heq : ((N + t * d : ℕ) : ℝ) - θ₀ - ((m₀ + (t : ℤ) * q : ℤ) : ℝ) * P =
        y + (t : ℝ) * r := by
      simp only [y, r]
      push_cast
      ring
    rw [heq, abs_lt]
    constructor <;> linarith
  · have hy'_pos : 0 < P - y := sub_pos.mpr hy_lt
    set t : ℕ := Nat.floor ((P - y) / r)
    have ht_le : (t : ℝ) ≤ (P - y) / r := Nat.floor_le (div_nonneg hy'_pos.le hr_pos.le)
    have hlt_t : (P - y) / r < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (t : ℝ) * r ≤ P - y := (le_div_iff₀ hr_pos).mp ht_le
    have h2 : P - y < ((t : ℝ) + 1) * r := (div_lt_iff₀ hr_pos).mp hlt_t
    have hr_lt' : r < δ := by
      simpa only [abs_of_pos hr_pos] using hr_lt
    refine ⟨N + t * d, Nat.le_add_right N (t * d), m₀ + 1 + (t : ℤ) * q, ?_⟩
    have heq : ((N + t * d : ℕ) : ℝ) - θ₀ - ((m₀ + 1 + (t : ℤ) * q : ℤ) : ℝ) * P =
        (y - P) + (t : ℝ) * r := by
      simp only [y, r]
      push_cast
      ring
    rw [heq, abs_lt]
    constructor <;> linarith

/-- If `x` lies within `δ` of an integer multiple of `2 * Real.pi`, then `1 - δ < Real.cos x`. -/
lemma cos_gt_of_near_mul_two_pi {x : ℝ} {m : ℤ} {δ : ℝ}
    (h : |x - (m : ℝ) * (2 * Real.pi)| < δ) : 1 - δ < Real.cos x := by
  have hcos : Real.cos x = Real.cos (x - (m : ℝ) * (2 * Real.pi)) :=
    (Real.cos_sub_int_mul_two_pi x m).symm
  have hlip : |Real.cos (x - (m : ℝ) * (2 * Real.pi)) - 1| ≤
      |x - (m : ℝ) * (2 * Real.pi)| := by
    simpa only [Real.cos_zero, sub_zero] using
      Real.abs_cos_sub_cos_le (x - (m : ℝ) * (2 * Real.pi)) 0
  linarith [(abs_lt.mp (lt_of_le_of_lt hlip h)).1]

/-- If `x` lies within `δ` of `Real.pi + m * (2 * Real.pi)`, then `Real.cos x < -1 + δ`. -/
lemma cos_lt_of_near_pi_add_mul_two_pi {x : ℝ} {m : ℤ} {δ : ℝ}
    (h : |x - Real.pi - (m : ℝ) * (2 * Real.pi)| < δ) : Real.cos x < -1 + δ := by
  have hcos : Real.cos x = Real.cos (x - (m : ℝ) * (2 * Real.pi)) :=
    (Real.cos_sub_int_mul_two_pi x m).symm
  have hlip : |Real.cos (x - (m : ℝ) * (2 * Real.pi)) - (-1)| ≤
      |x - (m : ℝ) * (2 * Real.pi) - Real.pi| := by
    simpa only [Real.cos_pi] using
      Real.abs_cos_sub_cos_le (x - (m : ℝ) * (2 * Real.pi)) Real.pi
  have h' : |x - (m : ℝ) * (2 * Real.pi) - Real.pi| < δ := by
    simpa only [sub_right_comm] using h
  linarith [(abs_lt.mp (lt_of_le_of_lt hlip h')).2]

/-- For every `N : ℕ` and `ε > 0`, there exists `n ≥ N` with `1 - ε < Real.cos n`. -/
theorem exists_nat_ge_cos_gt (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, N ≤ n ∧ 1 - ε < Real.cos n := by
  obtain ⟨n, hn, m, hm⟩ := exists_nat_ge_mod_two_pi_near 0 hε N
  refine ⟨n, hn, cos_gt_of_near_mul_two_pi (m := m) ?_⟩
  simpa only [sub_zero] using hm

/-- For every `N : ℕ` and `ε > 0`, there exists `n ≥ N` with `Real.cos n < -1 + ε`. -/
theorem exists_nat_ge_cos_lt (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, N ≤ n ∧ Real.cos n < -1 + ε := by
  obtain ⟨n, hn, m, hm⟩ := exists_nat_ge_mod_two_pi_near Real.pi hε N
  exact ⟨n, hn, cos_lt_of_near_pi_add_mul_two_pi hm⟩

/-- For every `δ > 0`, there exists a positive natural number `M > 0` approximating `Real.pi`
modulo `2 * Real.pi` within `δ`. -/
theorem exists_nat_pos_mod_pi_near {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∃ m : ℤ, |(M : ℝ) - Real.pi - (m : ℝ) * (2 * Real.pi)| < δ := by
  obtain ⟨M, hM, m, hm⟩ := exists_nat_ge_mod_two_pi_near Real.pi hδ 1
  exact ⟨M, hM, m, hm⟩

end Papers.arxiv_2501_04676

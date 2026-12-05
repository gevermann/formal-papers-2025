module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé, "$\mathcal{KL}$ and Lyapunov
   Approaches for Discrete-time Peak Computation Problems", arXiv:2509.24689,
   https://arxiv.org/abs/2509.24689. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24689.RunningExampleTheory
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Running Example Numerical Applications: $\mathsf{X}_a$ and $\mathsf{X}_b$ (`arXiv:2509.24689`)

Formalization of the numerical applications in Section 4.2.2 ($\mathcal{KL}$ bounds for
$\mathsf{X}_a$ and $\mathsf{X}_b$) and Section 5.3.2 (comparison between Lyapunov and
$\mathcal{KL}$ bounds on $\mathsf{X}_a$ and $\mathsf{X}_b$) from Assalé Adjé, *"$\mathcal{KL}$ and
Lyapunov Approaches for Discrete-time Peak Computation Problems"* (`arXiv:2509.24689`), under
standard Lean axioms.

## Main declarations

1. **Box-propagation and strict-maximizer helpers**:
   - `runningH_box_step`, `runningH_norm_sq_le_of_box`, `argmaxSeq_eq_singleton_of_strictMax`.
2. **Section 4.2.2 ($\mathcal{KL}$ numerical applications)**:
   - `runningInitA_kl_setup`, `runningInitA_iterates`, `runningInitA_kl_solution`.
   - `runningInitB_kl_setup`, `runningInitB_iterates`, `runningInitB_kl_solution`.
3. **Section 5.3.2 (Lyapunov vs. $\mathcal{KL}$ numerical comparison)**:
   - `runningInitA_lyap_comparison`, `runningInitB_lyap_comparison`.

## Source correspondence

- `lyapunovworkarxiv.tex` (`arXiv:2509.24689`):
  - Section 4.2.2: initial sets $\mathsf{X}_a$, $\mathsf{X}_b$,
    stopping bounds $\mathfrak{F}_{\omega_a^j}(2, h_a, e^{-1})$,
    $\mathfrak{F}_{\omega_b^1}(0/1, h_b, e^{-1})$, $\mathfrak{F}_{\omega_b^2}(0/3, h_b, e^{-1})$,
    stopping integers, and maximizer sets.
  - Section 5.3.2: numerical Lyapunov vs. $\mathcal{KL}$ comparisons for
    $\mathsf{X}_a$ and $\mathsf{X}_b$.

## Formalization Notes

See `README.md#formalization-notes` and `Errata.lean` regarding the prose attribution of
$\omega_{b,3}^2$ to $y^1$ instead of $y^2$ and the sign typo on $y^1$ in Subsection 5.3.2.
-/

public section

open Filter Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_24689

/-! ## 1. Interval Box Propagation and Strict-Maximizer Helpers -/

private lemma norm_sq_euclid2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma mul_mem_Icc_corners {x y ax bx ay by_ c d : ℝ}
    (hx : ax ≤ x ∧ x ≤ bx) (hy : ay ≤ y ∧ y ≤ by_)
    (hlo : c ≤ min (min (ax * ay) (ax * by_)) (min (bx * ay) (bx * by_)))
    (hhi : max (max (ax * ay) (ax * by_)) (max (bx * ay) (bx * by_)) ≤ d) :
    c ≤ x * y ∧ x * y ≤ d := by
  have hc1 : c ≤ ax * ay := hlo.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc2 : c ≤ ax * by_ := hlo.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc3 : c ≤ bx * ay := hlo.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc4 : c ≤ bx * by_ := hlo.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hd1 : ax * ay ≤ d := ((le_max_left _ _).trans (le_max_left _ _)).trans hhi
  have hd2 : ax * by_ ≤ d := ((le_max_right _ _).trans (le_max_left _ _)).trans hhi
  have hd3 : bx * ay ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hhi
  have hd4 : bx * by_ ≤ d := ((le_max_right _ _).trans (le_max_right _ _)).trans hhi
  have hxy_lo : min (ax * y) (bx * y) ≤ x * y := by
    by_cases hy0 : 0 ≤ y
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 hy0)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge hy0))
  have hxy_hi : x * y ≤ max (ax * y) (bx * y) := by
    by_cases hy0 : 0 ≤ y
    · exact (mul_le_mul_of_nonneg_right hx.2 hy0).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge hy0)).trans (le_max_left _ _)
  have hax_lo : c ≤ ax * y := by
    by_cases hax0 : 0 ≤ ax
    · exact hc1.trans (mul_le_mul_of_nonneg_left hy.1 hax0)
    · exact hc2.trans (mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge hax0))
  have hbx_lo : c ≤ bx * y := by
    by_cases hbx0 : 0 ≤ bx
    · exact hc3.trans (mul_le_mul_of_nonneg_left hy.1 hbx0)
    · exact hc4.trans (mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge hbx0))
  have hax_hi : ax * y ≤ d := by
    by_cases hax0 : 0 ≤ ax
    · exact (mul_le_mul_of_nonneg_left hy.2 hax0).trans hd2
    · exact (mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge hax0)).trans hd1
  have hbx_hi : bx * y ≤ d := by
    by_cases hbx0 : 0 ≤ bx
    · exact (mul_le_mul_of_nonneg_left hy.2 hbx0).trans hd4
    · exact (mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge hbx0)).trans hd3
  exact ⟨(le_min hax_lo hbx_lo).trans hxy_lo, hxy_hi.trans (max_le hax_hi hbx_hi)⟩

private lemma sq_mem_Icc_noncrossing {x a b : ℝ} (hx : a ≤ x ∧ x ≤ b) (hs : 0 ≤ a ∨ b ≤ 0) :
    min (a ^ 2) (b ^ 2) ≤ x ^ 2 ∧ x ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
  rcases hs with ha | hb
  · have h1 : a ^ 2 ≤ x ^ 2 := by nlinarith [hx.1]
    have h2 : x ^ 2 ≤ b ^ 2 := by nlinarith [hx.1, hx.2]
    exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
  · have h1 : b ^ 2 ≤ x ^ 2 := by nlinarith [hx.2]
    have h2 : x ^ 2 ≤ a ^ 2 := by nlinarith [hx.1, hx.2]
    exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩

/-- One-step verified interval-box propagation for `runningH` on axis-aligned boxes not
straddling `0` along either coordinate. -/
theorem runningH_box_step {x : EuclideanSpace ℝ (Fin 2)}
    {a0 b0 a1 b1 c0 d0 c1 d1 : ℝ}
    (hx0 : a0 ≤ x 0 ∧ x 0 ≤ b0) (hx1 : a1 ≤ x 1 ∧ x 1 ≤ b1)
    (hs0 : 0 ≤ a0 ∨ b0 ≤ 0) (hs1 : 0 ≤ a1 ∨ b1 ≤ 0)
    (hc0 : 8 * c0 ≤ min (min ((min (a0 ^ 2) (b0 ^ 2) + min (a1 ^ 2) (b1 ^ 2) - 1) * a0)
        ((min (a0 ^ 2) (b0 ^ 2) + min (a1 ^ 2) (b1 ^ 2) - 1) * b0))
      (min ((max (a0 ^ 2) (b0 ^ 2) + max (a1 ^ 2) (b1 ^ 2) - 1) * a0)
        ((max (a0 ^ 2) (b0 ^ 2) + max (a1 ^ 2) (b1 ^ 2) - 1) * b0)) - b1)
    (hd0 : max (max ((min (a0 ^ 2) (b0 ^ 2) + min (a1 ^ 2) (b1 ^ 2) - 1) * a0)
        ((min (a0 ^ 2) (b0 ^ 2) + min (a1 ^ 2) (b1 ^ 2) - 1) * b0))
      (max ((max (a0 ^ 2) (b0 ^ 2) + max (a1 ^ 2) (b1 ^ 2) - 1) * a0)
        ((max (a0 ^ 2) (b0 ^ 2) + max (a1 ^ 2) (b1 ^ 2) - 1) * b0)) - a1 ≤ 8 * d0)
    (hc1 : 8 * c1 ≤ a0 + min (min ((min (a0 ^ 2) (b0 ^ 2) + min (a1 ^ 2) (b1 ^ 2) - 1) * a1)
        ((min (a0 ^ 2) (b0 ^ 2) + min (a1 ^ 2) (b1 ^ 2) - 1) * b1))
      (min ((max (a0 ^ 2) (b0 ^ 2) + max (a1 ^ 2) (b1 ^ 2) - 1) * a1)
        ((max (a0 ^ 2) (b0 ^ 2) + max (a1 ^ 2) (b1 ^ 2) - 1) * b1)))
    (hd1 : b0 + max (max ((min (a0 ^ 2) (b0 ^ 2) + min (a1 ^ 2) (b1 ^ 2) - 1) * a1)
        ((min (a0 ^ 2) (b0 ^ 2) + min (a1 ^ 2) (b1 ^ 2) - 1) * b1))
      (max ((max (a0 ^ 2) (b0 ^ 2) + max (a1 ^ 2) (b1 ^ 2) - 1) * a1)
        ((max (a0 ^ 2) (b0 ^ 2) + max (a1 ^ 2) (b1 ^ 2) - 1) * b1)) ≤ 8 * d1) :
    (c0 ≤ runningH x 0 ∧ runningH x 0 ≤ d0) ∧ (c1 ≤ runningH x 1 ∧ runningH x 1 ≤ d1) := by
  have hs0' := sq_mem_Icc_noncrossing hx0 hs0
  have hs1' := sq_mem_Icc_noncrossing hx1 hs1
  have hm : min (a0 ^ 2) (b0 ^ 2) + min (a1 ^ 2) (b1 ^ 2) - 1 ≤ ‖x‖ ^ 2 - 1 ∧
      ‖x‖ ^ 2 - 1 ≤ max (a0 ^ 2) (b0 ^ 2) + max (a1 ^ 2) (b1 ^ 2) - 1 := by
    rw [norm_sq_euclid2]
    exact ⟨by linarith [hs0'.1, hs1'.1], by linarith [hs0'.2, hs1'.2]⟩
  have hp0 := mul_mem_Icc_corners hm hx0 le_rfl le_rfl
  have hp1 := mul_mem_Icc_corners hm hx1 le_rfl le_rfl
  rw [runningH_zero_apply, runningH_one_apply]
  exact ⟨⟨by linarith [hp0.1, hx1.2], by linarith [hp0.2, hx1.1]⟩,
    ⟨by linarith [hp1.1, hx0.1], by linarith [hp1.2, hx0.2]⟩⟩

/-- Norm-square upper bound on a non-zero-crossing coordinate box. -/
theorem runningH_norm_sq_le_of_box {x : EuclideanSpace ℝ (Fin 2)}
    {a0 b0 a1 b1 B : ℝ} (hx0 : a0 ≤ x 0 ∧ x 0 ≤ b0) (hx1 : a1 ≤ x 1 ∧ x 1 ≤ b1)
    (hs0 : 0 ≤ a0 ∨ b0 ≤ 0) (hs1 : 0 ≤ a1 ∨ b1 ≤ 0)
    (hB : max (a0 ^ 2) (b0 ^ 2) + max (a1 ^ 2) (b1 ^ 2) ≤ B) :
    ‖x‖ ^ 2 ≤ B := by
  rw [norm_sq_euclid2]
  linarith [(sq_mem_Icc_noncrossing hx0 hs0).2, (sq_mem_Icc_noncrossing hx1 hs1).2]

/-- If `u ∈ bddAboveSeqSet` satisfies `u j < u k₀` for every `j ≠ k₀`, then `seqSup u = u k₀`
and `argmaxSeq u = {k₀}`. -/
theorem argmaxSeq_eq_singleton_of_strictMax {u : ℕ → ℝ} (hu : u ∈ bddAboveSeqSet) {k₀ : ℕ}
    (hstrict : ∀ j : ℕ, j ≠ k₀ → u j < u k₀) :
    seqSup u = u k₀ ∧ argmaxSeq u = {k₀} := by
  have hle : ∀ j : ℕ, u j ≤ u k₀ := fun j ↦ by
    by_cases hj : j = k₀
    · rw [hj]
    · exact (hstrict j hj).le
  have hsup : seqSup u = u k₀ :=
    le_antisymm ((seqSup_le_iff hu).mpr hle) (le_seqSup hu k₀)
  refine ⟨hsup, Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun j hj ↦ ?_⟩⟩
  · rw [mem_argmaxSeq_iff, ← coe_seqSup_eq_seqSupEReal hu, hsup]
  · by_contra hne
    have hlt := hstrict j hne
    rw [argmaxSeq_mem_eq_seqSup hu hj, hsup] at hlt
    exact lt_irrefl _ hlt

private lemma runningH_vec2 (a b : ℝ) :
    runningH (vec2 a b) =
      vec2 (((a ^ 2 + b ^ 2 - 1) * a - b) / 8) ((a + (a ^ 2 + b ^ 2 - 1) * b) / 8) := by
  rw [runningH_def, vec2_norm_sq, vec2_zero_apply, vec2_one_apply]

/-! ## 2. Private Logarithm Rational-Enclosure Helpers -/

private lemma log_two_pow_three_pow_five (a b c : ℤ) :
    Real.log ((2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c) =
      (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 := by
  have h2 : (2 : ℝ) ^ a ≠ 0 := zpow_ne_zero a (by norm_num)
  have h3 : (3 : ℝ) ^ b ≠ 0 := zpow_ne_zero b (by norm_num)
  have h5 : (5 : ℝ) ^ c ≠ 0 := zpow_ne_zero c (by norm_num)
  rw [Real.log_mul (mul_ne_zero h2 h3) h5, Real.log_mul h2 h3,
    Real.log_zpow, Real.log_zpow, Real.log_zpow]

private lemma log_one_sub_bounds {x : ℝ} (hx : |x| < 1) :
    -(x + x ^ 2 / 2 + x ^ 3 / 3) - |x| ^ 4 / (1 - |x|) ≤ Real.log (1 - x) ∧
      Real.log (1 - x) ≤ -(x + x ^ 2 / 2 + x ^ 3 / 3) + |x| ^ 4 / (1 - |x|) := by
  have h := Real.abs_log_sub_add_sum_range_le hx 3
  have hsum : (∑ i ∈ Finset.range 3, x ^ (i + 1) / (i + 1)) =
      x + x ^ 2 / 2 + x ^ 3 / 3 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  rw [hsum, show (3 : ℕ) + 1 = 4 from rfl, abs_le] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma le_log_of_scale {y : ℝ} (a b c : ℤ) (x lo : ℝ) (hx : |x| < 1)
    (hy : (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (1 - x) ≤ y)
    (hlo : lo ≤ (if 0 ≤ a then (a : ℝ) * 0.6931471803 else (a : ℝ) * 0.6931471808) +
      (if 0 ≤ b then (b : ℝ) * 1.0986122885 else (b : ℝ) * 1.0986122888) +
      (if 0 ≤ c then (c : ℝ) * 1.6094379123 else (c : ℝ) * 1.6094379126) -
      (x + x ^ 2 / 2 + x ^ 3 / 3) - |x| ^ 4 / (1 - |x|)) :
    lo ≤ Real.log y := by
  have h1mx : 0 < 1 - x := sub_pos.mpr (abs_lt.mp hx).2
  have hpos : 0 < (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (1 - x) := by positivity
  have hlog_le : Real.log ((2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (1 - x)) ≤ Real.log y :=
    Real.log_le_log hpos hy
  have hmul : Real.log ((2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (1 - x)) =
      (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
        Real.log (1 - x) := by
    rw [Real.log_mul (by positivity) h1mx.ne', log_two_pow_three_pow_five]
  have ha : (if 0 ≤ a then (a : ℝ) * 0.6931471803 else (a : ℝ) * 0.6931471808) ≤
      (a : ℝ) * Real.log 2 := by
    split_ifs with ha0
    · exact mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by exact_mod_cast ha0)
    · exact mul_le_mul_of_nonpos_left Real.log_two_lt_d9.le
        (by exact_mod_cast (not_le.mp ha0).le)
  have hb : (if 0 ≤ b then (b : ℝ) * 1.0986122885 else (b : ℝ) * 1.0986122888) ≤
      (b : ℝ) * Real.log 3 := by
    split_ifs with hb0
    · exact mul_le_mul_of_nonneg_left Real.log_three_gt_d9.le (by exact_mod_cast hb0)
    · exact mul_le_mul_of_nonpos_left Real.log_three_lt_d9.le
        (by exact_mod_cast (not_le.mp hb0).le)
  have hc : (if 0 ≤ c then (c : ℝ) * 1.6094379123 else (c : ℝ) * 1.6094379126) ≤
      (c : ℝ) * Real.log 5 := by
    split_ifs with hc0
    · exact mul_le_mul_of_nonneg_left Real.log_five_gt_d9.le (by exact_mod_cast hc0)
    · exact mul_le_mul_of_nonpos_left Real.log_five_lt_d9.le
        (by exact_mod_cast (not_le.mp hc0).le)
  linarith [(log_one_sub_bounds hx).1]

private lemma log_le_of_scale {y : ℝ} (a b c : ℤ) (x hi : ℝ) (hy_pos : 0 < y) (hx : |x| < 1)
    (hy : y ≤ (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (1 - x))
    (hhi : (if 0 ≤ a then (a : ℝ) * 0.6931471808 else (a : ℝ) * 0.6931471803) +
      (if 0 ≤ b then (b : ℝ) * 1.0986122888 else (b : ℝ) * 1.0986122885) +
      (if 0 ≤ c then (c : ℝ) * 1.6094379126 else (c : ℝ) * 1.6094379123) -
      (x + x ^ 2 / 2 + x ^ 3 / 3) + |x| ^ 4 / (1 - |x|) ≤ hi) :
    Real.log y ≤ hi := by
  have h1mx : 0 < 1 - x := sub_pos.mpr (abs_lt.mp hx).2
  have hlog_le : Real.log y ≤ Real.log ((2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (1 - x)) :=
    Real.log_le_log hy_pos hy
  have hmul : Real.log ((2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (1 - x)) =
      (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
        Real.log (1 - x) := by
    rw [Real.log_mul (by positivity) h1mx.ne', log_two_pow_three_pow_five]
  have ha : (a : ℝ) * Real.log 2 ≤
      (if 0 ≤ a then (a : ℝ) * 0.6931471808 else (a : ℝ) * 0.6931471803) := by
    split_ifs with ha0
    · exact mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by exact_mod_cast ha0)
    · exact mul_le_mul_of_nonpos_left Real.log_two_gt_d9.le
        (by exact_mod_cast (not_le.mp ha0).le)
  have hb : (b : ℝ) * Real.log 3 ≤
      (if 0 ≤ b then (b : ℝ) * 1.0986122888 else (b : ℝ) * 1.0986122885) := by
    split_ifs with hb0
    · exact mul_le_mul_of_nonneg_left Real.log_three_lt_d9.le (by exact_mod_cast hb0)
    · exact mul_le_mul_of_nonpos_left Real.log_three_gt_d9.le
        (by exact_mod_cast (not_le.mp hb0).le)
  have hc : (c : ℝ) * Real.log 5 ≤
      (if 0 ≤ c then (c : ℝ) * 1.6094379126 else (c : ℝ) * 1.6094379123) := by
    split_ifs with hc0
    · exact mul_le_mul_of_nonneg_left Real.log_five_lt_d9.le (by exact_mod_cast hc0)
    · exact mul_le_mul_of_nonpos_left Real.log_five_gt_d9.le
        (by exact_mod_cast (not_le.mp hc0).le)
  linarith [(log_one_sub_bounds hx).2]

private lemma div_bounds_of_neg {N : ℝ} (N_lo N_hi : ℝ) {D D_lo D_hi L U : ℝ}
    (hN_lo : N_lo ≤ N) (hN_hi : N ≤ N_hi) (hN_nonpos : N_hi ≤ 0)
    (hD_lo : D_lo ≤ D) (hD_hi : D ≤ D_hi) (hD_neg : D_hi < 0)
    (hL : L ≤ N_hi / D_lo) (hU : N_lo / D_hi ≤ U) :
    L ≤ N / D ∧ N / D ≤ U := by
  have hmD_pos : 0 < -D := neg_pos.mpr (hD_hi.trans_lt hD_neg)
  have hmD_hi_pos : 0 < -D_hi := neg_pos.mpr hD_neg
  have hmD_lo_pos : 0 < -D_lo := neg_pos.mpr (hD_lo.trans_lt (hD_hi.trans_lt hD_neg))
  have h1 : (-N_hi) / (-D_lo) ≤ (-N) / (-D) := by
    calc (-N_hi) / (-D_lo) ≤ (-N) / (-D_lo) :=
          div_le_div_of_nonneg_right (neg_le_neg hN_hi) hmD_lo_pos.le
      _ ≤ (-N) / (-D) :=
          div_le_div_of_nonneg_left (neg_nonneg.mpr (hN_hi.trans hN_nonpos))
            hmD_pos (neg_le_neg hD_lo)
  have h2 : (-N) / (-D) ≤ (-N_lo) / (-D_hi) := by
    calc (-N) / (-D) ≤ (-N_lo) / (-D) :=
          div_le_div_of_nonneg_right (neg_le_neg hN_lo) hmD_pos.le
      _ ≤ (-N_lo) / (-D_hi) :=
          div_le_div_of_nonneg_left (neg_nonneg.mpr (hN_lo.trans (hN_hi.trans hN_nonpos)))
            hmD_hi_pos (neg_le_neg hD_hi)
  simp only [neg_div_neg_eq] at h1 h2
  exact ⟨hL.trans h1, h2.trans hU⟩

private lemma floor_eq_of_Ioo {x : ℝ} {n : ℕ} (hlo : (n : ℝ) < x)
    (hhi : x < ((n + 1 : ℕ) : ℝ)) : ⌊x⌋₊ = n :=
  (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hlo.le)).mpr ⟨hlo.le, by simpa using hhi⟩

private lemma two_point_omega_eq {X : Set (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (hX : X = {p, q}) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (k : ℕ) :
    dpcpStepVal X runningH φ k = max (φ (runningH^[k] p)) (φ (runningH^[k] q)) := by
  rw [dpcpStepVal_apply, hX, Set.image_pair, csSup_pair]; rfl

private lemma stateSupOn_pair_norm_eq {p q : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (_hr : 0 ≤ r) (hp : ‖p‖ ^ 2 ≤ r) (hq : ‖q‖ ^ 2 = r) :
    stateSupOn (fun x ↦ ‖x‖) {p, q} = Real.sqrt r := by
  rw [stateSupOn_apply, Set.image_pair, csSup_pair]
  have hle : ‖p‖ ≤ ‖q‖ := (sq_le_sq₀ (norm_nonneg p) (norm_nonneg q)).mp (hp.trans hq.symm.le)
  rw [max_eq_right hle, ← Real.sqrt_sq (norm_nonneg q), hq]

private lemma pair_ne_zero {p q : EuclideanSpace ℝ (Fin 2)} (hq : ‖q‖ ^ 2 ≠ 0) :
    ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) ≠ {0} := fun h ↦ by
  have hmem : q ∈ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := h ▸ Set.mem_insert_of_mem p rfl
  rw [Set.mem_singleton_iff] at hmem
  exact hq (by simp [hmem])

private lemma pair_sub_closedBall {p q : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hp : ‖p‖ ^ 2 ≤ r) (hq : ‖q‖ ^ 2 ≤ r) :
    ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 (Real.sqrt r) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases hx with rfl | rfl
  · exact Real.le_sqrt_of_sq_le hp
  · exact Real.le_sqrt_of_sq_le hq

/-! ## 3. Section 4.2.2: Initial Condition Set $\mathsf{X}_a$ ($\mathcal{KL}$ Approach) -/

section CaseXa

private lemma xA1_norm_sq : ‖vec2 (-13 / 10) (-3 / 10)‖ ^ 2 = 89 / 50 := by
  rw [vec2_norm_sq]; norm_num

private lemma xA2_norm_sq : ‖vec2 (-11 / 10) (-8 / 10)‖ ^ 2 = 37 / 20 := by
  rw [vec2_norm_sq]; norm_num

private lemma rA_lt_rhoUnder : (185 / 100 : ℝ) < runningRhoUnder := by
  linarith [runningRhoUnder_bounds]

/-- Setup and closed-form stopping formula for $\mathsf{X}_a$:
$\overline{\|\cdot\|_{\mathsf{X}_a}} = \sqrt{1.85}$, $(h_a, e^{-1})$ is useful for both
coordinate sequences, and $\mathfrak{F}_{\omega_a^j}(k, h_a, e^{-1}) =
\ln(1.85) - 2 \ln(\omega_{a,k}^j)$ whenever $\omega_{a,k}^j > 0$. -/
theorem runningInitA_kl_setup :
    let h := runningHKLFun runningInitA
    let β := Real.exp (-1)
    runningInitA.Nonempty ∧ runningInitA ≠ {0} ∧
      stateSupOn (fun x ↦ ‖x‖) runningInitA = Real.sqrt (185 / 100) ∧
      (185 / 100 : ℝ) < runningRhoUnder ∧
      runningInitA ⊆ Metric.closedBall 0 (Real.sqrt (185 / 100)) ∧
      HoldsMainAssum runningInitA runningH coordProj1 ∧
      HoldsMainAssum runningInitA runningH coordProj2 ∧
      HoldsPositivityAssum runningInitA runningH coordProj1 ∧
      HoldsPositivityAssum runningInitA runningH coordProj2 ∧
      IsUsefulPair (runningOmega1 runningInitA) h β ∧
      IsUsefulPair (runningOmega2 runningInitA) h β ∧
      (∀ y ∈ Set.Icc (0 : ℝ) (Real.sqrt (185 / 100)), omegaInv h y = y ^ 2 / (185 / 100)) ∧
      (∀ k : ℕ, 0 < runningOmega1 runningInitA k →
        k ∈ residualRanks (runningOmega1 runningInitA) h ∧
        stoppingBoundFuReal (runningOmega1 runningInitA) k h β =
          Real.log (185 / 100) - 2 * Real.log (runningOmega1 runningInitA k)) ∧
      (∀ k : ℕ, 0 < runningOmega2 runningInitA k →
        k ∈ residualRanks (runningOmega2 runningInitA) h ∧
        stoppingBoundFuReal (runningOmega2 runningInitA) k h β =
          Real.log (185 / 100) - 2 * Real.log (runningOmega2 runningInitA k)) := by
  intro h β
  have hne : runningInitA.Nonempty :=
    ⟨vec2 (-13 / 10) (-3 / 10), by rw [runningInitA_def]; exact Set.mem_insert _ _⟩
  have hne0 : runningInitA ≠ {0} := by
    rw [runningInitA_def]
    exact pair_ne_zero (by rw [xA2_norm_sq]; norm_num)
  have hsup : stateSupOn (fun x ↦ ‖x‖) runningInitA = Real.sqrt (185 / 100) := by
    rw [runningInitA_def]
    exact stateSupOn_pair_norm_eq (by norm_num) (by rw [xA1_norm_sq]; norm_num)
      (by rw [xA2_norm_sq]; norm_num)
  have hsub : runningInitA ⊆ Metric.closedBall 0 (Real.sqrt (185 / 100)) := by
    rw [runningInitA_def]
    exact pair_sub_closedBall (by rw [xA1_norm_sq]; norm_num) (by rw [xA2_norm_sq]; norm_num)
  have hkl := running_kl_pair_useful hne hne0 (by norm_num : (0 : ℝ) < 185 / 100)
    rA_lt_rhoUnder.le hsub
  have hM_pos : 0 < stateSupOn (fun x ↦ ‖x‖) runningInitA := by
    rw [hsup]; positivity
  have hinv : ∀ y ∈ Set.Icc (0 : ℝ) (Real.sqrt (185 / 100)),
      omegaInv h y = y ^ 2 / (185 / 100) := fun y hy ↦ by
    have h1 := omegaInv_runningHKLFun hM_pos hy.1 (hsup ▸ hy.2)
    rw [hsup, div_pow, Real.sq_sqrt (by norm_num)] at h1
    exact h1
  have hlogM : 2 * Real.log (stateSupOn (fun x ↦ ‖x‖) runningInitA) = Real.log (185 / 100) := by
    rw [hsup, show (2 : ℝ) * Real.log (Real.sqrt (185 / 100)) =
        ((2 : ℕ) : ℝ) * Real.log (Real.sqrt (185 / 100)) by norm_num,
      ← Real.log_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨hne, hne0, hsup, rA_lt_rhoUnder, hsub, hkl.1, hkl.2.1, hkl.2.2.1, hkl.2.2.2.1,
    hkl.2.2.2.2.1, hkl.2.2.2.2.2.1, hinv, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simpa only [hlogM] using hkl.2.2.2.2.2.2.1 k hk
  · simpa only [hlogM] using hkl.2.2.2.2.2.2.2 k hk

/-- Explicit `k = 0, 1` coordinates and interval bounds at `k = 2, 3` for the trajectories of
$x^1, x^2 \in \mathsf{X}_a$. -/
theorem runningInitA_iterates :
    let x1 := vec2 (-13 / 10) (-3 / 10)
    let x2 := vec2 (-11 / 10) (-8 / 10)
    runningH x1 = vec2 (-357 / 4000) (-767 / 4000) ∧
      runningH x2 = vec2 (-27 / 1600) (-89 / 400) ∧
      (277 / 8000 ≤ (runningH^[2] x1) 0 ∧ (runningH^[2] x1) 0 ≤ 17313 / 500000) ∧
      (587 / 50000 ≤ (runningH^[2] x1) 1 ∧ (runningH^[2] x1) 1 ≤ 11741 / 1000000) ∧
      (3727 / 125000 ≤ (runningH^[2] x2) 0 ∧ (runningH^[2] x2) 0 ≤ 29817 / 1000000) ∧
      (12159 / 500000 ≤ (runningH^[2] x2) 1 ∧ (runningH^[2] x2) 1 ≤ 24319 / 1000000) ∧
      ‖runningH^[3] x1‖ ^ 2 ≤ 42 / 1000000 ∧
      ‖runningH^[3] x2‖ ^ 2 ≤ 47 / 1000000 ∧
      runningOmega1 runningInitA 0 = -11 / 10 ∧
      runningOmega2 runningInitA 0 = -3 / 10 ∧
      runningOmega1 runningInitA 1 = -27 / 1600 ∧
      runningOmega2 runningInitA 1 = -767 / 4000 ∧
      runningOmega1 runningInitA 2 = coordProj1 (runningH^[2] x1) ∧
      runningOmega2 runningInitA 2 = coordProj2 (runningH^[2] x2) := by
  intro x1 x2
  have h1x1 : runningH x1 = vec2 (-357 / 4000) (-767 / 4000) := by
    dsimp [x1]; rw [runningH_vec2]; norm_num
  have h1x2 : runningH x2 = vec2 (-27 / 1600) (-89 / 400) := by
    dsimp [x2]; rw [runningH_vec2]; norm_num
  have h1x1_box : (-357 / 4000 ≤ (runningH x1) 0 ∧ (runningH x1) 0 ≤ -357 / 4000) ∧
      (-767 / 4000 ≤ (runningH x1) 1 ∧ (runningH x1) 1 ≤ -767 / 4000) := by
    simp [h1x1]
  have h1x2_box : (-27 / 1600 ≤ (runningH x2) 0 ∧ (runningH x2) 0 ≤ -27 / 1600) ∧
      (-89 / 400 ≤ (runningH x2) 1 ∧ (runningH x2) 1 ≤ -89 / 400) := by
    simp [h1x2]
  have h2x1 : (277 / 8000 ≤ (runningH^[2] x1) 0 ∧ (runningH^[2] x1) 0 ≤ 17313 / 500000) ∧
      (587 / 50000 ≤ (runningH^[2] x1) 1 ∧ (runningH^[2] x1) 1 ≤ 11741 / 1000000) := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact runningH_box_step h1x1_box.1 h1x1_box.2 (Or.inr (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2x2 : (3727 / 125000 ≤ (runningH^[2] x2) 0 ∧ (runningH^[2] x2) 0 ≤ 29817 / 1000000) ∧
      (12159 / 500000 ≤ (runningH^[2] x2) 1 ∧ (runningH^[2] x2) 1 ≤ 24319 / 1000000) := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact runningH_box_step h1x2_box.1 h1x2_box.2 (Or.inr (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3x1 : (-5791 / 1000000 ≤ (runningH^[3] x1) 0 ∧ (runningH^[3] x1) 0 ≤ -5789 / 1000000) ∧
      (1431 / 500000 ≤ (runningH^[3] x1) 1 ∧ (runningH^[3] x1) 1 ≤ 2863 / 1000000) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h2x1.1 h2x1.2 (Or.inl (by norm_num)) (Or.inl (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3x2 : (-3381 / 500000 ≤ (runningH^[3] x2) 0 ∧ (runningH^[3] x2) 0 ≤ -6761 / 1000000) ∧
      (691 / 1000000 ≤ (runningH^[3] x2) 1 ∧ (runningH^[3] x2) 1 ≤ 173 / 250000) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h2x2.1 h2x2.2 (Or.inl (by norm_num)) (Or.inl (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hn3x1 : ‖runningH^[3] x1‖ ^ 2 ≤ 42 / 1000000 :=
    runningH_norm_sq_le_of_box h3x1.1 h3x1.2 (Or.inr (by norm_num)) (Or.inl (by norm_num))
      (by norm_num)
  have hn3x2 : ‖runningH^[3] x2‖ ^ 2 ≤ 47 / 1000000 :=
    runningH_norm_sq_le_of_box h3x2.1 h3x2.2 (Or.inr (by norm_num)) (Or.inl (by norm_num))
      (by norm_num)
  have hw0_1 : runningOmega1 runningInitA 0 = -11 / 10 := by
    rw [runningOmega1_def, two_point_omega_eq runningInitA_def]
    simp only [Function.iterate_zero, id_eq, coordProj1_apply, vec2_zero_apply]; norm_num
  have hw0_2 : runningOmega2 runningInitA 0 = -3 / 10 := by
    rw [runningOmega2_def, two_point_omega_eq runningInitA_def]
    simp only [Function.iterate_zero, id_eq, coordProj2_apply, vec2_one_apply]; norm_num
  have hw1_1 : runningOmega1 runningInitA 1 = -27 / 1600 := by
    rw [runningOmega1_def, two_point_omega_eq runningInitA_def]
    simp only [Function.iterate_one, coordProj1_apply]
    rw [show runningH (vec2 (-13 / 10) (-3 / 10)) = vec2 (-357 / 4000) (-767 / 4000) from h1x1,
      show runningH (vec2 (-11 / 10) (-8 / 10)) = vec2 (-27 / 1600) (-89 / 400) from h1x2,
      vec2_zero_apply, vec2_zero_apply]
    norm_num
  have hw1_2 : runningOmega2 runningInitA 1 = -767 / 4000 := by
    rw [runningOmega2_def, two_point_omega_eq runningInitA_def]
    simp only [Function.iterate_one, coordProj2_apply]
    rw [show runningH (vec2 (-13 / 10) (-3 / 10)) = vec2 (-357 / 4000) (-767 / 4000) from h1x1,
      show runningH (vec2 (-11 / 10) (-8 / 10)) = vec2 (-27 / 1600) (-89 / 400) from h1x2,
      vec2_one_apply, vec2_one_apply]
    norm_num
  have hw2_1 : runningOmega1 runningInitA 2 = coordProj1 (runningH^[2] x1) := by
    rw [runningOmega1_def, two_point_omega_eq runningInitA_def]
    dsimp only [x1, x2] at h2x1 h2x2 ⊢
    exact max_eq_left (by simp only [coordProj1_apply]; linarith [h2x1.1.1, h2x2.1.2])
  have hw2_2 : runningOmega2 runningInitA 2 = coordProj2 (runningH^[2] x2) := by
    rw [runningOmega2_def, two_point_omega_eq runningInitA_def]
    dsimp only [x1, x2] at h2x1 h2x2 ⊢
    exact max_eq_right (by simp only [coordProj2_apply]; linarith [h2x1.2.2, h2x2.2.1])
  exact ⟨h1x1, h1x2, h2x1.1, h2x1.2, h2x2.1, h2x2.2, hn3x1, hn3x2,
    hw0_1, hw0_2, hw1_1, hw1_2, hw2_1, hw2_2⟩

/-- Complete $\mathcal{KL}$ resolution for $\mathsf{X}_a$ (Section 4.2.2):
stopping bounds $\mathfrak{F}_{\omega_a^1}(2, h_a, e^{-1}) \in (7.34, 7.35)$ (floor `7`) and
$\mathfrak{F}_{\omega_a^2}(2, h_a, e^{-1}) \in (8.04, 8.05)$ (floor `8`), stopping integers `7` and
`8`, $\mathrm{Argmax}(\omega_a^1) = \mathrm{Argmax}(\omega_a^2) = \{2\}$, optimal DPCP solutions,
and exact Algorithm 1 termination states at steps `8` and `9`. -/
theorem runningInitA_kl_solution :
    let h := runningHKLFun runningInitA
    let β := Real.exp (-1)
    let x1 := vec2 (-13 / 10) (-3 / 10)
    let x2 := vec2 (-11 / 10) (-8 / 10)
    0 ∉ residualRanks (runningOmega1 runningInitA) h ∧
      1 ∉ residualRanks (runningOmega1 runningInitA) h ∧
      2 ∈ residualRanks (runningOmega1 runningInitA) h ∧
      0 ∉ residualRanks (runningOmega2 runningInitA) h ∧
      1 ∉ residualRanks (runningOmega2 runningInitA) h ∧
      2 ∈ residualRanks (runningOmega2 runningInitA) h ∧
      (734 / 100 < stoppingBoundFuReal (runningOmega1 runningInitA) 2 h β ∧
        stoppingBoundFuReal (runningOmega1 runningInitA) 2 h β < 735 / 100 ∧
        ⌊stoppingBoundFuReal (runningOmega1 runningInitA) 2 h β⌋₊ = 7) ∧
      (804 / 100 < stoppingBoundFuReal (runningOmega2 runningInitA) 2 h β ∧
        stoppingBoundFuReal (runningOmega2 runningInitA) 2 h β < 805 / 100 ∧
        ⌊stoppingBoundFuReal (runningOmega2 runningInitA) 2 h β⌋₊ = 8) ∧
      IsStoppingInteger runningInitA runningH coordProj1 7 ∧
      IsStoppingInteger runningInitA runningH coordProj2 8 ∧
      argmaxSeq (runningOmega1 runningInitA) = {2} ∧
      argmaxSeq (runningOmega2 runningInitA) = {2} ∧
      dpcpOptVal runningInitA runningH coordProj1 = coordProj1 (runningH^[2] x1) ∧
      dpcpOptVal runningInitA runningH coordProj2 = coordProj2 (runningH^[2] x2) ∧
      IsDPCPOptSol runningInitA runningH coordProj1 x1 2 ∧
      IsDPCPOptSol runningInitA runningH coordProj2 x2 2 ∧
      algoRunSteps (runningOmega1 runningInitA) h β 8 =
        { stopK := 7, uMax := (runningOmega1 runningInitA 2 : EReal), kMax := 2 } ∧
      algoRunSteps (runningOmega2 runningInitA) h β 9 =
        { stopK := 8, uMax := (runningOmega2 runningInitA 2 : EReal), kMax := 2 } := by
  intro h β x1 x2
  rcases runningInitA_kl_setup with
    ⟨_, _, _, _, _, hmain1, hmain2, _, _, huse1, huse2, _, hresF1, hresF2⟩
  rcases runningInitA_iterates with
    ⟨_, _, h2x1_0, _, _, h2x2_1, hn3x1, hn3x2, hw0_1, hw0_2, hw1_1, hw1_2, hw2_1, hw2_2⟩
  have hh0 : h 0 = 0 := (runningHKLFun_zero_and_one runningInitA).1
  have hres1_0 : 0 ∉ residualRanks (runningOmega1 runningInitA) h := by
    rw [mem_residualRanks_iff, hh0, hw0_1]; norm_num
  have hres1_1 : 1 ∉ residualRanks (runningOmega1 runningInitA) h := by
    rw [mem_residualRanks_iff, hh0, hw1_1]; norm_num
  have hres2_0 : 0 ∉ residualRanks (runningOmega2 runningInitA) h := by
    rw [mem_residualRanks_iff, hh0, hw0_2]; norm_num
  have hres2_1 : 1 ∉ residualRanks (runningOmega2 runningInitA) h := by
    rw [mem_residualRanks_iff, hh0, hw1_2]; norm_num
  have hw1_2_bounds : 277 / 8000 ≤ runningOmega1 runningInitA 2 ∧
      runningOmega1 runningInitA 2 ≤ 17313 / 500000 := by
    rw [hw2_1, coordProj1_apply]; exact h2x1_0
  have hw2_2_bounds : 12159 / 500000 ≤ runningOmega2 runningInitA 2 ∧
      runningOmega2 runningInitA 2 ≤ 24319 / 1000000 := by
    rw [hw2_2, coordProj2_apply]; exact h2x2_1
  have hres1_2 : 2 ∈ residualRanks (runningOmega1 runningInitA) h := by
    rw [mem_residualRanks_iff, hh0]; linarith [hw1_2_bounds.1]
  have hres2_2 : 2 ∈ residualRanks (runningOmega2 runningInitA) h := by
    rw [mem_residualRanks_iff, hh0]; linarith [hw2_2_bounds.1]
  have hlog_rA_lo : (0.615185 : ℝ) ≤ Real.log (185 / 100) :=
    le_log_of_scale 1 (-3) 2 (1 / 1000) 0.615185 (by norm_num) (by norm_num) (by norm_num)
  have hlog_rA_hi : Real.log (185 / 100) ≤ (0.615186 : ℝ) :=
    log_le_of_scale 1 (-3) 2 (1 / 1000) 0.615186 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hlog_w1_lo : (-3.363180 : ℝ) ≤ Real.log (runningOmega1 runningInitA 2) :=
    le_log_of_scale (-4) (-2) 1 (7 / 2500) (-3.363180) (by norm_num)
      (le_trans (by norm_num) hw1_2_bounds.1) (by norm_num)
  have hlog_w1_hi : Real.log (runningOmega1 runningInitA 2) ≤ (-3.363150 : ℝ) :=
    log_le_of_scale (-4) (-2) 1 (433 / 156250) (-3.363150) (by linarith [hw1_2_bounds.1])
      (by norm_num) (le_trans hw1_2_bounds.2 (by norm_num)) (by norm_num)
  have hlog_w2_lo : (-3.716539 : ℝ) ≤ Real.log (runningOmega2 runningInitA 2) :=
    le_log_of_scale (-4) 5 (-4) (-1 / 1350) (-3.716539) (by norm_num)
      (le_trans (by norm_num) hw2_2_bounds.1) (by norm_num)
  have hlog_w2_hi : Real.log (runningOmega2 runningInitA 2) ≤ (-3.716497 : ℝ) :=
    log_le_of_scale (-4) 5 (-4) (-19 / 24300) (-3.716497) (by linarith [hw2_2_bounds.1])
      (by norm_num) (le_trans hw2_2_bounds.2 (by norm_num)) (by norm_num)
  have hfu1_eq := (hresF1 2 (by linarith [hw1_2_bounds.1])).2
  have hfu2_eq := (hresF2 2 (by linarith [hw2_2_bounds.1])).2
  have hfu1_lo : 734 / 100 < stoppingBoundFuReal (runningOmega1 runningInitA) 2 h β := by
    rw [hfu1_eq]; linarith
  have hfu1_hi : stoppingBoundFuReal (runningOmega1 runningInitA) 2 h β < 735 / 100 := by
    rw [hfu1_eq]; linarith
  have hfu2_lo : 804 / 100 < stoppingBoundFuReal (runningOmega2 runningInitA) 2 h β := by
    rw [hfu2_eq]; linarith
  have hfu2_hi : stoppingBoundFuReal (runningOmega2 runningInitA) 2 h β < 805 / 100 := by
    rw [hfu2_eq]; linarith
  have hfl1 : ⌊stoppingBoundFuReal (runningOmega1 runningInitA) 2 h β⌋₊ = 7 :=
    floor_eq_of_Ioo (by push_cast; linarith) (by push_cast; linarith)
  have hfl2 : ⌊stoppingBoundFuReal (runningOmega2 runningInitA) 2 h β⌋₊ = 8 :=
    floor_eq_of_Ioo (by push_cast; linarith) (by push_cast; linarith)
  have hstop1 : IsStoppingInteger runningInitA runningH coordProj1 7 := by
    rw [isStoppingInteger_iff, ← runningOmega1_def, ← hfl1]
    exact isSeqStoppingInteger_floor_stoppingBoundFu huse1 hres1_2
  have hstop2 : IsStoppingInteger runningInitA runningH coordProj2 8 := by
    rw [isStoppingInteger_iff, ← runningOmega2_def, ← hfl2]
    exact isSeqStoppingInteger_floor_stoppingBoundFu huse2 hres2_2
  have hbar : (185 / 100 : ℝ) ≤ runningRhoBar :=
    (rA_lt_rhoUnder.trans runningRhoUnder_lt_runningRhoBar).le
  have hx1_anti := runningH_iterate_norm_antitone
    (by dsimp only [x1]; rw [xA1_norm_sq]; linarith : ‖x1‖ ^ 2 ≤ runningRhoBar)
  have hx2_anti := runningH_iterate_norm_antitone
    (by dsimp only [x2]; rw [xA2_norm_sq]; linarith : ‖x2‖ ^ 2 ≤ runningRhoBar)
  have h3norm1 : ‖runningH^[3] x1‖ < 12159 / 500000 := by
    have hsq : ‖runningH^[3] x1‖ ^ 2 < (12159 / 500000 : ℝ) ^ 2 := by
      dsimp only [x1] at hn3x1 ⊢; linarith
    exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have h3norm2 : ‖runningH^[3] x2‖ < 12159 / 500000 := by
    have hsq : ‖runningH^[3] x2‖ ^ 2 < (12159 / 500000 : ℝ) ^ 2 := by
      dsimp only [x2] at hn3x2 ⊢; linarith
    exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hstrict1 : ∀ j : ℕ, j ≠ 2 → runningOmega1 runningInitA j < runningOmega1 runningInitA 2 := by
    intro j hj
    rcases lt_trichotomy j 2 with hlt | rfl | hgt
    · interval_cases j
      · linarith [hw0_1, hw1_2_bounds.1]
      · linarith [hw1_1, hw1_2_bounds.1]
    · exact absurd rfl hj
    · conv_lhs => rw [runningOmega1_def, two_point_omega_eq runningInitA_def]
      have h3j : 3 ≤ j := hgt
      have b1 : coordProj1 (runningH^[j] x1) < 277 / 8000 :=
        (coordProj1_le_norm _).trans_lt ((hx1_anti h3j).trans_lt (by linarith))
      have b2 : coordProj1 (runningH^[j] x2) < 277 / 8000 :=
        (coordProj1_le_norm _).trans_lt ((hx2_anti h3j).trans_lt (by linarith))
      dsimp only [x1, x2] at b1 b2
      exact max_lt (by linarith [hw1_2_bounds.1]) (by linarith [hw1_2_bounds.1])
  have hstrict2 : ∀ j : ℕ, j ≠ 2 → runningOmega2 runningInitA j < runningOmega2 runningInitA 2 := by
    intro j hj
    rcases lt_trichotomy j 2 with hlt | rfl | hgt
    · interval_cases j
      · linarith [hw0_2, hw2_2_bounds.1]
      · linarith [hw1_2, hw2_2_bounds.1]
    · exact absurd rfl hj
    · conv_lhs => rw [runningOmega2_def, two_point_omega_eq runningInitA_def]
      have h3j : 3 ≤ j := hgt
      have b1 : coordProj2 (runningH^[j] x1) < 12159 / 500000 :=
        (coordProj2_le_norm _).trans_lt ((hx1_anti h3j).trans_lt (by linarith))
      have b2 : coordProj2 (runningH^[j] x2) < 12159 / 500000 :=
        (coordProj2_le_norm _).trans_lt ((hx2_anti h3j).trans_lt (by linarith))
      dsimp only [x1, x2] at b1 b2
      exact max_lt (by linarith [hw2_2_bounds.1]) (by linarith [hw2_2_bounds.1])
  have harg1 := argmaxSeq_eq_singleton_of_strictMax huse1.bddAbove hstrict1
  have harg2 := argmaxSeq_eq_singleton_of_strictMax huse2.bddAbove hstrict2
  have hopt1 : dpcpOptVal runningInitA runningH coordProj1 = coordProj1 (runningH^[2] x1) := by
    rw [dpcpOptVal_eq_seqSup, ← runningOmega1_def, harg1.1, hw2_1]
  have hopt2 : dpcpOptVal runningInitA runningH coordProj2 = coordProj2 (runningH^[2] x2) := by
    rw [dpcpOptVal_eq_seqSup, ← runningOmega2_def, harg2.1, hw2_2]
  have hsol1 : IsDPCPOptSol runningInitA runningH coordProj1 x1 2 := by
    refine isDPCPOptSol_of_argmaxSeq hmain1 ?_
      (by rw [runningInitA_def]; exact Set.mem_insert _ _) ?_
    · rw [← runningOmega1_def, harg1.2]; exact Set.mem_singleton 2
    · dsimp only [x1]; rw [← runningOmega1_def, hw2_1]
  have hsol2 : IsDPCPOptSol runningInitA runningH coordProj2 x2 2 := by
    refine isDPCPOptSol_of_argmaxSeq hmain2 ?_
      (by rw [runningInitA_def]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)) ?_
    · rw [← runningOmega2_def, harg2.2]; exact Set.mem_singleton 2
    · dsimp only [x2]; rw [← runningOmega2_def, hw2_2]
  have halgo_trace : ∀ (u : ℕ → ℝ) (hp : (h, β) ∈ gammaPairs u)
      (h0 : 0 ∉ residualRanks u h) (h1 : 1 ∉ residualRanks u h) (h2 : 2 ∈ residualRanks u h)
      (hstrict : ∀ j, j ≠ 2 → u j < u 2) (K : ℕ) (hfl : ⌊stoppingBoundFuReal u 2 h β⌋₊ = K),
      ∀ m ≥ 3, algoRunSteps u h β m = { stopK := (K : ℕ∞), uMax := (u 2 : EReal), kMax := 2 } := by
    intro u hp h0 h1 h2 hstrict K hfl m hm
    have hs1 : algoRunSteps u h β 1 = { stopK := ⊤, uMax := ⊥, kMax := 0 } := by
      rw [algoRunSteps_succ, algoRunSteps_zero, algoStep_def]
      simp [h0]
    have hs2 : algoRunSteps u h β 2 = { stopK := ⊤, uMax := ⊥, kMax := 0 } := by
      rw [algoRunSteps_succ, hs1, algoStep_def]
      simp [h1]
    have hs3 : algoRunSteps u h β 3 =
        { stopK := (K : ℕ∞), uMax := (u 2 : EReal), kMax := 2 } := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, algoRunSteps_succ, hs2, algoStep_def]
      split_ifs with h_k h_r
      · rw [(stoppingBoundFu_eq_coe_of_mem hp h2).1, erealFloorNat_coe, hfl]
      · exact absurd ⟨h2, EReal.bot_lt_coe _⟩ h_r
      · exact absurd (le_top : (2 : ℕ∞) ≤ ⊤) h_k
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => exact hs3
    | succ d ih =>
      rw [← add_assoc, algoRunSteps_succ, ih (Nat.le_add_right 3 d), algoStep_def]
      split_ifs with hk hcond
      · exact absurd (EReal.coe_lt_coe_iff.mp hcond.2)
          (hstrict (3 + d) (by omega)).not_gt
      · rfl
      · rfl
  have halgo1 := halgo_trace (runningOmega1 runningInitA) (isUsefulPair_iff.mp huse1).1
    hres1_0 hres1_1 hres1_2 hstrict1 7 hfl1 8 (by omega)
  have halgo2 := halgo_trace (runningOmega2 runningInitA) (isUsefulPair_iff.mp huse2).1
    hres2_0 hres2_1 hres2_2 hstrict2 8 hfl2 9 (by omega)
  exact ⟨hres1_0, hres1_1, hres1_2, hres2_0, hres2_1, hres2_2,
    ⟨hfu1_lo, hfu1_hi, hfl1⟩, ⟨hfu2_lo, hfu2_hi, hfl2⟩,
    hstop1, hstop2, harg1.2, harg2.2, hopt1, hopt2, hsol1, hsol2, halgo1, halgo2⟩

end CaseXa

/-! ## 4. Section 4.2.2: Initial Condition Set $\mathsf{X}_b$ ($\mathcal{KL}$ Approach) -/

section CaseXb

private lemma yB1_norm_sq : ‖vec2 (-23 / 10) (13 / 1000)‖ ^ 2 = 5290169 / 1000000 := by
  rw [vec2_norm_sq]; norm_num

private lemma yB2_norm_sq : ‖vec2 (7 / 10) (-229 / 100)‖ ^ 2 = 57341 / 10000 := by
  rw [vec2_norm_sq]; norm_num

private lemma rB_lt_rhoUnder : (57341 / 10000 : ℝ) < runningRhoUnder := by
  linarith [runningRhoUnder_bounds]

/-- Setup and closed-form stopping formula for $\mathsf{X}_b$:
$\overline{\|\cdot\|_{\mathsf{X}_b}} = \sqrt{5.7341}$, $(h_b, e^{-1})$ is useful for both
coordinate sequences, and $\mathfrak{F}_{\omega_b^j}(k, h_b, e^{-1}) =
\ln(5.7341) - 2 \ln(\omega_{b,k}^j)$ whenever $\omega_{b,k}^j > 0$. -/
theorem runningInitB_kl_setup :
    let h := runningHKLFun runningInitB
    let β := Real.exp (-1)
    runningInitB.Nonempty ∧ runningInitB ≠ {0} ∧
      stateSupOn (fun x ↦ ‖x‖) runningInitB = Real.sqrt (57341 / 10000) ∧
      (57341 / 10000 : ℝ) < runningRhoUnder ∧
      runningInitB ⊆ Metric.closedBall 0 (Real.sqrt (57341 / 10000)) ∧
      HoldsMainAssum runningInitB runningH coordProj1 ∧
      HoldsMainAssum runningInitB runningH coordProj2 ∧
      HoldsPositivityAssum runningInitB runningH coordProj1 ∧
      HoldsPositivityAssum runningInitB runningH coordProj2 ∧
      IsUsefulPair (runningOmega1 runningInitB) h β ∧
      IsUsefulPair (runningOmega2 runningInitB) h β ∧
      (∀ y ∈ Set.Icc (0 : ℝ) (Real.sqrt (57341 / 10000)),
        omegaInv h y = y ^ 2 / (57341 / 10000)) ∧
      (∀ k : ℕ, 0 < runningOmega1 runningInitB k →
        k ∈ residualRanks (runningOmega1 runningInitB) h ∧
        stoppingBoundFuReal (runningOmega1 runningInitB) k h β =
          Real.log (57341 / 10000) - 2 * Real.log (runningOmega1 runningInitB k)) ∧
      (∀ k : ℕ, 0 < runningOmega2 runningInitB k →
        k ∈ residualRanks (runningOmega2 runningInitB) h ∧
        stoppingBoundFuReal (runningOmega2 runningInitB) k h β =
          Real.log (57341 / 10000) - 2 * Real.log (runningOmega2 runningInitB k)) := by
  intro h β
  have hne : runningInitB.Nonempty :=
    ⟨vec2 (-23 / 10) (13 / 1000), by rw [runningInitB_def]; exact Set.mem_insert _ _⟩
  have hne0 : runningInitB ≠ {0} := by
    rw [runningInitB_def]
    exact pair_ne_zero (by rw [yB2_norm_sq]; norm_num)
  have hsup : stateSupOn (fun x ↦ ‖x‖) runningInitB = Real.sqrt (57341 / 10000) := by
    rw [runningInitB_def]
    exact stateSupOn_pair_norm_eq (by norm_num) (by rw [yB1_norm_sq]; norm_num)
      (by rw [yB2_norm_sq])
  have hsub : runningInitB ⊆ Metric.closedBall 0 (Real.sqrt (57341 / 10000)) := by
    rw [runningInitB_def]
    exact pair_sub_closedBall (by rw [yB1_norm_sq]; norm_num) (by rw [yB2_norm_sq])
  have hkl := running_kl_pair_useful hne hne0 (by norm_num : (0 : ℝ) < 57341 / 10000)
    rB_lt_rhoUnder.le hsub
  have hM_pos : 0 < stateSupOn (fun x ↦ ‖x‖) runningInitB := by
    rw [hsup]; positivity
  have hinv : ∀ y ∈ Set.Icc (0 : ℝ) (Real.sqrt (57341 / 10000)),
      omegaInv h y = y ^ 2 / (57341 / 10000) := fun y hy ↦ by
    have h1 := omegaInv_runningHKLFun hM_pos hy.1 (hsup ▸ hy.2)
    rw [hsup, div_pow, Real.sq_sqrt (by norm_num)] at h1
    exact h1
  have hlogM : 2 * Real.log (stateSupOn (fun x ↦ ‖x‖) runningInitB) =
      Real.log (57341 / 10000) := by
    rw [hsup, show (2 : ℝ) * Real.log (Real.sqrt (57341 / 10000)) =
        ((2 : ℕ) : ℝ) * Real.log (Real.sqrt (57341 / 10000)) by norm_num,
      ← Real.log_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨hne, hne0, hsup, rB_lt_rhoUnder, hsub, hkl.1, hkl.2.1, hkl.2.2.1, hkl.2.2.2.1,
    hkl.2.2.2.2.1, hkl.2.2.2.2.2.1, hinv, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simpa only [hlogM] using hkl.2.2.2.2.2.2.1 k hk
  · simpa only [hlogM] using hkl.2.2.2.2.2.2.2 k hk

/-- Trajectory bounds for `y¹` and `y²` in $\mathsf{X}_b$ (`k = 0..4`) and exact evaluations of
$\omega_{b,k}^j$. -/
theorem runningInitB_iterates :
    let y1 := vec2 (-23 / 10) (13 / 1000)
    let y2 := vec2 (7 / 10) (-229 / 100)
    runningH y2 = vec2 (560387 / 800000) (-10141089 / 8000000) ∧
      runningOmega1 runningInitB 0 = 7 / 10 ∧
      runningOmega2 runningInitB 0 = 13 / 1000 ∧
      runningOmega1 runningInitB 1 = 560387 / 800000 ∧
      runningOmega2 runningInitB 1 < 0 ∧
      runningOmega1 runningInitB 2 ≤ 1591 / 6250 ∧
      runningOmega2 runningInitB 2 < 0 ∧
      runningOmega2 runningInitB 3 = coordProj2 (runningH^[3] y2) ∧
      (20917 / 500000 ≤ coordProj2 (runningH^[3] y2) ∧
        coordProj2 (runningH^[3] y2) ≤ 8367 / 200000) ∧
      ‖runningH^[2] y1‖ ^ 2 ≤ 35 / 1000 ∧
      ‖runningH^[2] y2‖ ^ 2 ≤ 73 / 1000 ∧
      ‖runningH^[4] y1‖ ^ 2 ≤ 33 / 1000000 ∧
      ‖runningH^[4] y2‖ ^ 2 ≤ 66 / 1000000 := by
  intro y1 y2
  have h1y2_eq : runningH y2 = vec2 (560387 / 800000) (-10141089 / 8000000) := by
    dsimp [y2]; rw [runningH_vec2]; norm_num
  have h0y1 : (-23 / 10 ≤ y1 0 ∧ y1 0 ≤ -23 / 10) ∧ (13 / 1000 ≤ y1 1 ∧ y1 1 ≤ 13 / 1000) := by
    simp [y1]
  have h1y1 : (-1235049 / 1000000 ≤ (runningH y1) 0 ∧ (runningH y1) 0 ≤ -154381 / 125000) ∧
      (-280529 / 1000000 ≤ (runningH y1) 1 ∧ (runningH y1) 1 ≤ -17533 / 62500) :=
    runningH_box_step h0y1.1 h0y1.2 (Or.inr (by norm_num)) (Or.inl (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2y1 : (-58187 / 1000000 ≤ (runningH^[2] y1) 0 ∧ (runningH^[2] y1) 0 ≤ -29093 / 500000) ∧
      (-175563 / 1000000 ≤ (runningH^[2] y1) 1 ∧ (runningH^[2] y1) 1 ≤ -87781 / 500000) := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact runningH_box_step h1y1.1 h1y1.2 (Or.inr (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3y1 : (28969 / 1000000 ≤ (runningH^[3] y1) 0 ∧ (runningH^[3] y1) 0 ≤ 2897 / 100000) ∧
      (13921 / 1000000 ≤ (runningH^[3] y1) 1 ∧ (runningH^[3] y1) 1 ≤ 6961 / 500000) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h2y1.1 h2y1.2 (Or.inr (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4y1 : (-2679 / 500000 ≤ (runningH^[4] y1) 0 ∧ (runningH^[4] y1) 0 ≤ -5357 / 1000000) ∧
      (941 / 500000 ≤ (runningH^[4] y1) 1 ∧ (runningH^[4] y1) 1 ≤ 1883 / 1000000) := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h3y1.1 h3y1.2 (Or.inl (by norm_num)) (Or.inl (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1y2_box : (560387 / 800000 ≤ (runningH y2) 0 ∧ (runningH y2) 0 ≤ 560387 / 800000) ∧
      (-10141089 / 8000000 ≤ (runningH y2) 1 ∧ (runningH y2) 1 ≤ -10141089 / 8000000) := by
    simp [h1y2_eq]
  have h2y2 : (127279 / 500000 ≤ (runningH^[2] y2) 0 ∧ (runningH^[2] y2) 0 ≤ 1591 / 6250) ∧
      (-86357 / 1000000 ≤ (runningH^[2] y2) 1 ∧ (runningH^[2] y2) 1 ≤ -17271 / 200000) := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact runningH_box_step h1y2_box.1 h1y2_box.2 (Or.inl (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3y2 : (-18727 / 1000000 ≤ (runningH^[3] y2) 0 ∧ (runningH^[3] y2) 0 ≤ -749 / 40000) ∧
      (20917 / 500000 ≤ (runningH^[3] y2) 1 ∧ (runningH^[3] y2) 1 ≤ 8367 / 200000) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h2y2.1 h2y2.2 (Or.inl (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4y2 : (-1447 / 500000 ≤ (runningH^[4] y2) 0 ∧ (runningH^[4] y2) 0 ≤ -2893 / 1000000) ∧
      (-189 / 25000 ≤ (runningH^[4] y2) 1 ∧ (runningH^[4] y2) 1 ≤ -3779 / 500000) := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h3y2.1 h3y2.2 (Or.inr (by norm_num)) (Or.inl (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hn2y1 : ‖runningH^[2] y1‖ ^ 2 ≤ 35 / 1000 :=
    runningH_norm_sq_le_of_box h2y1.1 h2y1.2 (Or.inr (by norm_num)) (Or.inr (by norm_num))
      (by norm_num)
  have hn2y2 : ‖runningH^[2] y2‖ ^ 2 ≤ 73 / 1000 :=
    runningH_norm_sq_le_of_box h2y2.1 h2y2.2 (Or.inl (by norm_num)) (Or.inr (by norm_num))
      (by norm_num)
  have hn4y1 : ‖runningH^[4] y1‖ ^ 2 ≤ 33 / 1000000 :=
    runningH_norm_sq_le_of_box h4y1.1 h4y1.2 (Or.inr (by norm_num)) (Or.inl (by norm_num))
      (by norm_num)
  have hn4y2 : ‖runningH^[4] y2‖ ^ 2 ≤ 66 / 1000000 :=
    runningH_norm_sq_le_of_box h4y2.1 h4y2.2 (Or.inr (by norm_num)) (Or.inr (by norm_num))
      (by norm_num)
  have hw0_1 : runningOmega1 runningInitB 0 = 7 / 10 := by
    rw [runningOmega1_def, two_point_omega_eq runningInitB_def]
    simp only [Function.iterate_zero, id_eq, coordProj1_apply, vec2_zero_apply]; norm_num
  have hw0_2 : runningOmega2 runningInitB 0 = 13 / 1000 := by
    rw [runningOmega2_def, two_point_omega_eq runningInitB_def]
    simp only [Function.iterate_zero, id_eq, coordProj2_apply, vec2_one_apply]; norm_num
  have hw1_1 : runningOmega1 runningInitB 1 = 560387 / 800000 := by
    rw [runningOmega1_def, two_point_omega_eq runningInitB_def]
    simp only [Function.iterate_one, coordProj1_apply]
    dsimp only [y1, y2] at h1y1 h1y2_eq
    rw [h1y2_eq, vec2_zero_apply]
    exact max_eq_right (by linarith [h1y1.1.2])
  have hw1_2 : runningOmega2 runningInitB 1 < 0 := by
    rw [runningOmega2_def, two_point_omega_eq runningInitB_def]
    simp only [Function.iterate_one, coordProj2_apply]
    dsimp only [y1, y2] at h1y1 h1y2_box
    exact max_lt (by linarith [h1y1.2.2]) (by linarith [h1y2_box.2.2])
  have hw2_1 : runningOmega1 runningInitB 2 ≤ 1591 / 6250 := by
    rw [runningOmega1_def, two_point_omega_eq runningInitB_def]
    simp only [coordProj1_apply]
    dsimp only [y1, y2] at h2y1 h2y2
    exact max_le (by linarith [h2y1.1.2]) h2y2.1.2
  have hw2_2 : runningOmega2 runningInitB 2 < 0 := by
    rw [runningOmega2_def, two_point_omega_eq runningInitB_def]
    simp only [coordProj2_apply]
    dsimp only [y1, y2] at h2y1 h2y2
    exact max_lt (by linarith [h2y1.2.2]) (by linarith [h2y2.2.2])
  have hw3_2 : runningOmega2 runningInitB 3 = coordProj2 (runningH^[3] y2) := by
    rw [runningOmega2_def, two_point_omega_eq runningInitB_def]
    dsimp only [y1, y2] at h3y1 h3y2 ⊢
    exact max_eq_right (by simp only [coordProj2_apply]; linarith [h3y1.2.2, h3y2.2.1])
  exact ⟨h1y2_eq, hw0_1, hw0_2, hw1_1, hw1_2, hw2_1, hw2_2, hw3_2,
    ⟨by rw [coordProj2_apply]; exact h3y2.2.1, by rw [coordProj2_apply]; exact h3y2.2.2⟩,
    hn2y1, hn2y2, hn4y1, hn4y2⟩

/-- Complete $\mathcal{KL}$ resolution for $\mathsf{X}_b$ (Section 4.2.2):
$k = 0$ bounds (`2.459..2.460` floor `2`, `10.43..10.44` floor `10`), updated bounds at $k = 1$
for $\omega_b^1$ (`2.458..2.459`, floor `2`) and $k = 3$ for $\omega_b^2$ (`8.094..8.095`, floor
`8`), stopping integers `2` and `8`, maximizer sets `{1}` and `{3}`, and optimal solutions. -/
theorem runningInitB_kl_solution :
    let h := runningHKLFun runningInitB
    let β := Real.exp (-1)
    let y2 := vec2 (7 / 10) (-229 / 100)
    (2459 / 1000 < stoppingBoundFuReal (runningOmega1 runningInitB) 0 h β ∧
      stoppingBoundFuReal (runningOmega1 runningInitB) 0 h β < 2460 / 1000 ∧
      ⌊stoppingBoundFuReal (runningOmega1 runningInitB) 0 h β⌋₊ = 2) ∧
      (1043 / 100 < stoppingBoundFuReal (runningOmega2 runningInitB) 0 h β ∧
        stoppingBoundFuReal (runningOmega2 runningInitB) 0 h β < 1044 / 100 ∧
        ⌊stoppingBoundFuReal (runningOmega2 runningInitB) 0 h β⌋₊ = 10) ∧
      (2458 / 1000 < stoppingBoundFuReal (runningOmega1 runningInitB) 1 h β ∧
        stoppingBoundFuReal (runningOmega1 runningInitB) 1 h β < 2459 / 1000 ∧
        stoppingBoundFuReal (runningOmega1 runningInitB) 1 h β <
          stoppingBoundFuReal (runningOmega1 runningInitB) 0 h β ∧
        ⌊stoppingBoundFuReal (runningOmega1 runningInitB) 1 h β⌋₊ = 2) ∧
      (8094 / 1000 < stoppingBoundFuReal (runningOmega2 runningInitB) 3 h β ∧
        stoppingBoundFuReal (runningOmega2 runningInitB) 3 h β < 8095 / 1000 ∧
        ⌊stoppingBoundFuReal (runningOmega2 runningInitB) 3 h β⌋₊ = 8) ∧
      IsStoppingInteger runningInitB runningH coordProj1 2 ∧
      IsStoppingInteger runningInitB runningH coordProj2 10 ∧
      IsStoppingInteger runningInitB runningH coordProj2 8 ∧
      argmaxSeq (runningOmega1 runningInitB) = {1} ∧
      argmaxSeq (runningOmega2 runningInitB) = {3} ∧
      dpcpOptVal runningInitB runningH coordProj1 = coordProj1 (runningH y2) ∧
      dpcpOptVal runningInitB runningH coordProj2 = coordProj2 (runningH^[3] y2) ∧
      IsDPCPOptSol runningInitB runningH coordProj1 y2 1 ∧
      IsDPCPOptSol runningInitB runningH coordProj2 y2 3 := by
  intro h β y2
  rcases runningInitB_kl_setup with
    ⟨_, _, _, _, _, hmain1, hmain2, _, _, huse1, huse2, _, hresF1, hresF2⟩
  rcases runningInitB_iterates with
    ⟨h1y2_eq, hw0_1, hw0_2, hw1_1, hw1_2, hw2_1, hw2_2, hw3_2, hw3_2_b,
      hn2y1, hn2y2, hn4y1, hn4y2⟩
  have hw1_0_pos : 0 < runningOmega1 runningInitB 0 := by linarith [hw0_1]
  have hw2_0_pos : 0 < runningOmega2 runningInitB 0 := by linarith [hw0_2]
  have hw1_1_pos : 0 < runningOmega1 runningInitB 1 := by linarith [hw1_1]
  have hw2_3_bounds : 20917 / 500000 ≤ runningOmega2 runningInitB 3 ∧
      runningOmega2 runningInitB 3 ≤ 8367 / 200000 := by
    rw [hw3_2]; exact hw3_2_b
  have hw2_3_pos : 0 < runningOmega2 runningInitB 3 := by linarith [hw2_3_bounds.1]
  have hres1_0 := (hresF1 0 hw1_0_pos).1
  have hres2_0 := (hresF2 0 hw2_0_pos).1
  have hres1_1 := (hresF1 1 hw1_1_pos).1
  have hres2_3 := (hresF2 3 hw2_3_pos).1
  have hlog_rB_lo : (1.746430 : ℝ) ≤ Real.log (57341 / 10000) :=
    le_log_of_scale 4 2 (-2) (259 / 57600) 1.746430 (by norm_num) (by norm_num) (by norm_num)
  have hlog_rB_hi : Real.log (57341 / 10000) ≤ (1.746431 : ℝ) :=
    log_le_of_scale 4 2 (-2) (259 / 57600) 1.746431 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hlog_w10_lo : (-0.356675 : ℝ) ≤ Real.log (runningOmega1 runningInitB 0) :=
    le_log_of_scale (-6) 2 1 (1 / 225) (-0.356675) (by norm_num)
      (by rw [hw0_1]; norm_num) (by norm_num)
  have hlog_w10_hi : Real.log (runningOmega1 runningInitB 0) ≤ (-0.356674 : ℝ) :=
    log_le_of_scale (-6) 2 1 (1 / 225) (-0.356674) hw1_0_pos (by norm_num)
      (by rw [hw0_1]; norm_num) (by norm_num)
  have hlog_w20_lo : (-4.342806 : ℝ) ≤ Real.log (runningOmega2 runningInitB 0) :=
    le_log_of_scale (-7) (-1) 1 (1 / 625) (-4.342806) (by norm_num)
      (by rw [hw0_2]; norm_num) (by norm_num)
  have hlog_w20_hi : Real.log (runningOmega2 runningInitB 0) ≤ (-4.342805 : ℝ) :=
    log_le_of_scale (-7) (-1) 1 (1 / 625) (-4.342805) hw2_0_pos (by norm_num)
      (by rw [hw0_2]; norm_num) (by norm_num)
  have hlog_w11_lo : (-0.355985 : ℝ) ≤ Real.log (runningOmega1 runningInitB 1) :=
    le_log_of_scale (-6) 2 1 (2113 / 562500) (-0.355985) (by norm_num)
      (by rw [hw1_1]; norm_num) (by norm_num)
  have hlog_w11_hi : Real.log (runningOmega1 runningInitB 1) ≤ (-0.355984 : ℝ) :=
    log_le_of_scale (-6) 2 1 (2113 / 562500) (-0.355984) hw1_1_pos (by norm_num)
      (by rw [hw1_1]; norm_num) (by norm_num)
  have hlog_w23_lo : (-3.174046 : ℝ) ≤ Real.log (runningOmega2 runningInitB 3) :=
    le_log_of_scale (-3) (-1) 0 (-251 / 62500) (-3.174046) (by norm_num)
      (le_trans (by norm_num) hw2_3_bounds.1) (by norm_num)
  have hlog_w23_hi : Real.log (runningOmega2 runningInitB 3) ≤ (-3.174021 : ℝ) :=
    log_le_of_scale (-3) (-1) 0 (-101 / 25000) (-3.174021) hw2_3_pos (by norm_num)
      (le_trans hw2_3_bounds.2 (by norm_num)) (by norm_num)
  have hfu10_eq := (hresF1 0 hw1_0_pos).2
  have hfu20_eq := (hresF2 0 hw2_0_pos).2
  have hfu11_eq := (hresF1 1 hw1_1_pos).2
  have hfu23_eq := (hresF2 3 hw2_3_pos).2
  have hfu10_lo : 2459 / 1000 < stoppingBoundFuReal (runningOmega1 runningInitB) 0 h β := by
    rw [hfu10_eq]; linarith
  have hfu10_hi : stoppingBoundFuReal (runningOmega1 runningInitB) 0 h β < 2460 / 1000 := by
    rw [hfu10_eq]; linarith
  have hfu20_lo : 1043 / 100 < stoppingBoundFuReal (runningOmega2 runningInitB) 0 h β := by
    rw [hfu20_eq]; linarith
  have hfu20_hi : stoppingBoundFuReal (runningOmega2 runningInitB) 0 h β < 1044 / 100 := by
    rw [hfu20_eq]; linarith
  have hfu11_lo : 2458 / 1000 < stoppingBoundFuReal (runningOmega1 runningInitB) 1 h β := by
    rw [hfu11_eq]; linarith
  have hfu11_hi : stoppingBoundFuReal (runningOmega1 runningInitB) 1 h β < 2459 / 1000 := by
    rw [hfu11_eq]; linarith
  have hfu23_lo : 8094 / 1000 < stoppingBoundFuReal (runningOmega2 runningInitB) 3 h β := by
    rw [hfu23_eq]; linarith
  have hfu23_hi : stoppingBoundFuReal (runningOmega2 runningInitB) 3 h β < 8095 / 1000 := by
    rw [hfu23_eq]; linarith
  have hfl10 : ⌊stoppingBoundFuReal (runningOmega1 runningInitB) 0 h β⌋₊ = 2 :=
    floor_eq_of_Ioo (by push_cast; linarith) (by push_cast; linarith)
  have hfl20 : ⌊stoppingBoundFuReal (runningOmega2 runningInitB) 0 h β⌋₊ = 10 :=
    floor_eq_of_Ioo (by push_cast; linarith) (by push_cast; linarith)
  have hfl11 : ⌊stoppingBoundFuReal (runningOmega1 runningInitB) 1 h β⌋₊ = 2 :=
    floor_eq_of_Ioo (by push_cast; linarith) (by push_cast; linarith)
  have hfl23 : ⌊stoppingBoundFuReal (runningOmega2 runningInitB) 3 h β⌋₊ = 8 :=
    floor_eq_of_Ioo (by push_cast; linarith) (by push_cast; linarith)
  have hstop1 : IsStoppingInteger runningInitB runningH coordProj1 2 := by
    rw [isStoppingInteger_iff, ← runningOmega1_def, ← hfl10]
    exact isSeqStoppingInteger_floor_stoppingBoundFu huse1 hres1_0
  have hstop2_10 : IsStoppingInteger runningInitB runningH coordProj2 10 := by
    rw [isStoppingInteger_iff, ← runningOmega2_def, ← hfl20]
    exact isSeqStoppingInteger_floor_stoppingBoundFu huse2 hres2_0
  have hstop2_8 : IsStoppingInteger runningInitB runningH coordProj2 8 := by
    rw [isStoppingInteger_iff, ← runningOmega2_def, ← hfl23]
    exact isSeqStoppingInteger_floor_stoppingBoundFu huse2 hres2_3
  have hbar : (57341 / 10000 : ℝ) ≤ runningRhoBar :=
    (rB_lt_rhoUnder.trans runningRhoUnder_lt_runningRhoBar).le
  let y1 := vec2 (-23 / 10) (13 / 1000)
  have hy1_anti := runningH_iterate_norm_antitone
    (by dsimp only [y1]; rw [yB1_norm_sq]; linarith : ‖y1‖ ^ 2 ≤ runningRhoBar)
  have hy2_anti := runningH_iterate_norm_antitone
    (by dsimp only [y2]; rw [yB2_norm_sq]; linarith : ‖y2‖ ^ 2 ≤ runningRhoBar)
  have h2norm1 : ‖runningH^[2] y1‖ < 560387 / 800000 :=
    (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (by dsimp only [y1] at hn2y1 ⊢; linarith)
  have h2norm2 : ‖runningH^[2] y2‖ < 560387 / 800000 :=
    (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (by dsimp only [y2] at hn2y2 ⊢; linarith)
  have h4norm1 : ‖runningH^[4] y1‖ < 20917 / 500000 :=
    (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (by dsimp only [y1] at hn4y1 ⊢; linarith)
  have h4norm2 : ‖runningH^[4] y2‖ < 20917 / 500000 :=
    (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (by dsimp only [y2] at hn4y2 ⊢; linarith)
  have hstrict1 : ∀ j : ℕ, j ≠ 1 → runningOmega1 runningInitB j < runningOmega1 runningInitB 1 := by
    intro j hj
    rcases lt_trichotomy j 1 with hlt | rfl | hgt
    · interval_cases j; linarith [hw0_1, hw1_1]
    · exact absurd rfl hj
    · conv_lhs => rw [runningOmega1_def, two_point_omega_eq runningInitB_def]
      have h2j : 2 ≤ j := hgt
      have b1 : coordProj1 (runningH^[j] y1) < 560387 / 800000 :=
        (coordProj1_le_norm _).trans_lt ((hy1_anti h2j).trans_lt h2norm1)
      have b2 : coordProj1 (runningH^[j] y2) < 560387 / 800000 :=
        (coordProj1_le_norm _).trans_lt ((hy2_anti h2j).trans_lt h2norm2)
      dsimp only [y1, y2] at b1 b2
      exact max_lt (by linarith [hw1_1]) (by linarith [hw1_1])
  have hstrict2 : ∀ j : ℕ, j ≠ 3 → runningOmega2 runningInitB j < runningOmega2 runningInitB 3 := by
    intro j hj
    rcases lt_trichotomy j 3 with hlt | rfl | hgt
    · interval_cases j
      · linarith [hw0_2, hw2_3_bounds.1]
      · linarith [hw1_2, hw2_3_bounds.1]
      · linarith [hw2_2, hw2_3_bounds.1]
    · exact absurd rfl hj
    · conv_lhs => rw [runningOmega2_def, two_point_omega_eq runningInitB_def]
      have h4j : 4 ≤ j := hgt
      have b1 : coordProj2 (runningH^[j] y1) < 20917 / 500000 :=
        (coordProj2_le_norm _).trans_lt ((hy1_anti h4j).trans_lt h4norm1)
      have b2 : coordProj2 (runningH^[j] y2) < 20917 / 500000 :=
        (coordProj2_le_norm _).trans_lt ((hy2_anti h4j).trans_lt h4norm2)
      dsimp only [y1, y2] at b1 b2
      exact max_lt (by linarith [hw2_3_bounds.1]) (by linarith [hw2_3_bounds.1])
  have harg1 := argmaxSeq_eq_singleton_of_strictMax huse1.bddAbove hstrict1
  have harg2 := argmaxSeq_eq_singleton_of_strictMax huse2.bddAbove hstrict2
  have hopt1 : dpcpOptVal runningInitB runningH coordProj1 = coordProj1 (runningH y2) := by
    rw [dpcpOptVal_eq_seqSup, ← runningOmega1_def, harg1.1, hw1_1, h1y2_eq]
    simp [coordProj1_apply]
  have hopt2 : dpcpOptVal runningInitB runningH coordProj2 = coordProj2 (runningH^[3] y2) := by
    rw [dpcpOptVal_eq_seqSup, ← runningOmega2_def, harg2.1, hw3_2]
  have hsol1 : IsDPCPOptSol runningInitB runningH coordProj1 y2 1 := by
    refine isDPCPOptSol_of_argmaxSeq hmain1 ?_
      (by rw [runningInitB_def]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)) ?_
    · rw [← runningOmega1_def, harg1.2]; exact Set.mem_singleton 1
    · rw [Function.iterate_one, h1y2_eq, ← runningOmega1_def, hw1_1]; simp [coordProj1_apply]
  have hsol2 : IsDPCPOptSol runningInitB runningH coordProj2 y2 3 := by
    refine isDPCPOptSol_of_argmaxSeq hmain2 ?_
      (by rw [runningInitB_def]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)) ?_
    · rw [← runningOmega2_def, harg2.2]; exact Set.mem_singleton 3
    · dsimp only [y2]; rw [← runningOmega2_def, hw3_2]
  exact ⟨⟨hfu10_lo, hfu10_hi, hfl10⟩, ⟨hfu20_lo, hfu20_hi, hfl20⟩,
    ⟨hfu11_lo, hfu11_hi, by linarith, hfl11⟩, ⟨hfu23_lo, hfu23_hi, hfl23⟩,
    hstop1, hstop2_10, hstop2_8, harg1.2, harg2.2, hopt1, hopt2, hsol1, hsol2⟩

end CaseXb

/-! ## 5. Section 5.3.2: Numerical Lyapunov vs. $\mathcal{KL}$ Comparison -/

section ComparisonXaXb

/-- Numerical Lyapunov vs. $\mathcal{KL}$ comparison on $\mathsf{X}_a$:
$N_{\mathsf{H}}^{1.85}(\mathsf{V}) = 1 / 32 < e^{-1}$, Lyapunov stopping bounds at $k = 2$ are
in $(2.118, 2.119)$ and $(2.322, 2.323)$ (both with floor `2`), strictly smaller than the
$\mathcal{KL}$ stopping bounds. -/
theorem runningInitA_lyap_comparison :
    let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (185 / 100))
    let β_lyap := (posDefRatioOp runningH D runningV).toReal
    let h_lyap := runningHLyapFun runningInitA
    let h_kl := runningHKLFun runningInitA
    posDefRatioOp runningH D runningV = (1 / 32 : ℝ≥0∞) ∧
      β_lyap = 1 / 32 ∧
      β_lyap < Real.exp (-1) ∧
      stateSupOn runningV runningInitA = 185 / 100 ∧
      (∀ s : ℝ, 0 ≤ s → h_lyap s = h_kl s) ∧
      IsUsefulPair (runningOmega1 runningInitA) h_lyap β_lyap ∧
      IsUsefulPair (runningOmega2 runningInitA) h_lyap β_lyap ∧
      (2118 / 1000 < stoppingBoundFuReal (runningOmega1 runningInitA) 2 h_lyap β_lyap ∧
        stoppingBoundFuReal (runningOmega1 runningInitA) 2 h_lyap β_lyap < 2119 / 1000 ∧
        ⌊stoppingBoundFuReal (runningOmega1 runningInitA) 2 h_lyap β_lyap⌋₊ = 2) ∧
      (2322 / 1000 < stoppingBoundFuReal (runningOmega2 runningInitA) 2 h_lyap β_lyap ∧
        stoppingBoundFuReal (runningOmega2 runningInitA) 2 h_lyap β_lyap < 2323 / 1000 ∧
        ⌊stoppingBoundFuReal (runningOmega2 runningInitA) 2 h_lyap β_lyap⌋₊ = 2) ∧
      IsStoppingInteger runningInitA runningH coordProj1 2 ∧
      IsStoppingInteger runningInitA runningH coordProj2 2 ∧
      stoppingBoundFuReal (runningOmega1 runningInitA) 2 h_lyap β_lyap <
        stoppingBoundFuReal (runningOmega1 runningInitA) 2 h_kl (Real.exp (-1)) ∧
      stoppingBoundFuReal (runningOmega2 runningInitA) 2 h_lyap β_lyap <
        stoppingBoundFuReal (runningOmega2 runningInitA) 2 h_kl (Real.exp (-1)) := by
  intro D β_lyap h_lyap h_kl
  rcases runningInitA_kl_setup with
    ⟨hne, hne0, _, _, hsub, _, _, _, _, _, _, _, _, _⟩
  rcases runningInitA_iterates with
    ⟨_, _, h2x1_0, _, _, h2x2_1, _, _, _, _, _, _, hw2_1, hw2_2⟩
  have hratio : posDefRatioOp runningH D runningV = (1 / 32 : ℝ≥0∞) :=
    runningV_posDefRatioOp_eq_branch1 (by norm_num) (by norm_num)
  have hβ_eq : β_lyap = 1 / 32 := by
    dsimp [β_lyap]
    rw [hratio, show (1 / 32 : ℝ≥0∞) = ENNReal.ofReal (1 / 32 : ℝ) by
      norm_num [ENNReal.ofReal_div_of_pos], ENNReal.toReal_ofReal (by norm_num)]
  have hsupV : stateSupOn runningV runningInitA = 185 / 100 :=
    running_stateSupOn_runningV_le_rhoUnder (by norm_num) rA_lt_rhoUnder.le hsub
      ⟨vec2 (-11 / 10) (-8 / 10),
        by rw [runningInitA_def]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _),
        by rw [xA2_norm_sq]; norm_num⟩
  rcases running_lyap_pair_useful hne hne0 (by norm_num : (0 : ℝ) < 185 / 100)
    (rA_lt_rhoUnder.trans runningRhoUnder_lt_runningRhoBar) hsub with
    ⟨_, _, huse1, huse2, hresL1, hresL2⟩
  rcases running_lyap_vs_kl_comparison hne hne0 (by norm_num : (0 : ℝ) < 185 / 100)
    rA_lt_rhoUnder hsub with ⟨hfun_eq, hβ_lt, hcomp1, hcomp2⟩
  have hw1_2_bounds : 277 / 8000 ≤ runningOmega1 runningInitA 2 ∧
      runningOmega1 runningInitA 2 ≤ 17313 / 500000 := by
    rw [hw2_1, coordProj1_apply]; exact h2x1_0
  have hw2_2_bounds : 12159 / 500000 ≤ runningOmega2 runningInitA 2 ∧
      runningOmega2 runningInitA 2 ≤ 24319 / 1000000 := by
    rw [hw2_2, coordProj2_apply]; exact h2x2_1
  have hw1_pos : 0 < runningOmega1 runningInitA 2 := by linarith [hw1_2_bounds.1]
  have hw2_pos : 0 < runningOmega2 runningInitA 2 := by linarith [hw2_2_bounds.1]
  have h1 := hresL1 2 hw1_pos
  have h2 := hresL2 2 hw2_pos
  have hlog_rA_lo : (0.615185 : ℝ) ≤ Real.log (185 / 100) :=
    le_log_of_scale 1 (-3) 2 (1 / 1000) 0.615185 (by norm_num) (by norm_num) (by norm_num)
  have hlog_rA_hi : Real.log (185 / 100) ≤ (0.615186 : ℝ) :=
    log_le_of_scale 1 (-3) 2 (1 / 1000) 0.615186 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hlog_w1_lo : (-3.363180 : ℝ) ≤ Real.log (runningOmega1 runningInitA 2) :=
    le_log_of_scale (-4) (-2) 1 (7 / 2500) (-3.363180) (by norm_num)
      (le_trans (by norm_num) hw1_2_bounds.1) (by norm_num)
  have hlog_w1_hi : Real.log (runningOmega1 runningInitA 2) ≤ (-3.363150 : ℝ) :=
    log_le_of_scale (-4) (-2) 1 (433 / 156250) (-3.363150) hw1_pos (by norm_num)
      (le_trans hw1_2_bounds.2 (by norm_num)) (by norm_num)
  have hlog_w2_lo : (-3.716539 : ℝ) ≤ Real.log (runningOmega2 runningInitA 2) :=
    le_log_of_scale (-4) 5 (-4) (-1 / 1350) (-3.716539) (by norm_num)
      (le_trans (by norm_num) hw2_2_bounds.1) (by norm_num)
  have hlog_w2_hi : Real.log (runningOmega2 runningInitA 2) ≤ (-3.716497 : ℝ) :=
    log_le_of_scale (-4) 5 (-4) (-19 / 24300) (-3.716497) hw2_pos (by norm_num)
      (le_trans hw2_2_bounds.2 (by norm_num)) (by norm_num)
  have hlog_b_eq : Real.log (1 / 32 : ℝ) = -5 * Real.log 2 := by
    rw [show (1 / 32 : ℝ) = (2 : ℝ) ^ (-5 : ℤ) by norm_num, Real.log_zpow]; norm_num
  have hlog_b_lo : (-3.4657360 : ℝ) ≤ Real.log (1 / 32 : ℝ) := by
    rw [hlog_b_eq]; linarith [Real.log_two_lt_d9]
  have hlog_b_hi : Real.log (1 / 32 : ℝ) ≤ (-3.4657359 : ℝ) := by
    rw [hlog_b_eq]; linarith [Real.log_two_gt_d9]
  have hfu1_val : stoppingBoundFuReal (runningOmega1 runningInitA) 2 h_lyap β_lyap =
      (2 * Real.log (runningOmega1 runningInitA 2) - Real.log (185 / 100)) /
        Real.log (1 / 32 : ℝ) := by
    dsimp only [β_lyap, D] at hβ_eq
    rw [h1.2, hsupV, hβ_eq]
  have hfu2_val : stoppingBoundFuReal (runningOmega2 runningInitA) 2 h_lyap β_lyap =
      (2 * Real.log (runningOmega2 runningInitA 2) - Real.log (185 / 100)) /
        Real.log (1 / 32 : ℝ) := by
    dsimp only [β_lyap, D] at hβ_eq
    rw [h2.2, hsupV, hβ_eq]
  have hfu1_icc :
      21181 / 10000 ≤ stoppingBoundFuReal (runningOmega1 runningInitA) 2 h_lyap β_lyap ∧
        stoppingBoundFuReal (runningOmega1 runningInitA) 2 h_lyap β_lyap ≤ 21189 / 10000 := by
    rw [hfu1_val]
    exact div_bounds_of_neg (-7.341546) (-7.341485) (by linarith) (by linarith) (by norm_num)
      hlog_b_lo hlog_b_hi (by norm_num) (by norm_num) (by norm_num)
  have hfu2_icc :
      23221 / 10000 ≤ stoppingBoundFuReal (runningOmega2 runningInitA) 2 h_lyap β_lyap ∧
        stoppingBoundFuReal (runningOmega2 runningInitA) 2 h_lyap β_lyap ≤ 23229 / 10000 := by
    rw [hfu2_val]
    exact div_bounds_of_neg (-8.048264) (-8.048179) (by linarith) (by linarith) (by norm_num)
      hlog_b_lo hlog_b_hi (by norm_num) (by norm_num) (by norm_num)
  have hfu1_strict :
      2118 / 1000 < stoppingBoundFuReal (runningOmega1 runningInitA) 2 h_lyap β_lyap ∧
        stoppingBoundFuReal (runningOmega1 runningInitA) 2 h_lyap β_lyap < 2119 / 1000 :=
    ⟨by linarith [hfu1_icc.1], by linarith [hfu1_icc.2]⟩
  have hfu2_strict :
      2322 / 1000 < stoppingBoundFuReal (runningOmega2 runningInitA) 2 h_lyap β_lyap ∧
        stoppingBoundFuReal (runningOmega2 runningInitA) 2 h_lyap β_lyap < 2323 / 1000 :=
    ⟨by linarith [hfu2_icc.1], by linarith [hfu2_icc.2]⟩
  have hfl1 : ⌊stoppingBoundFuReal (runningOmega1 runningInitA) 2 h_lyap β_lyap⌋₊ = 2 :=
    floor_eq_of_Ioo
      (by push_cast; linarith [hfu1_strict.1]) (by push_cast; linarith [hfu1_strict.2])
  have hfl2 : ⌊stoppingBoundFuReal (runningOmega2 runningInitA) 2 h_lyap β_lyap⌋₊ = 2 :=
    floor_eq_of_Ioo
      (by push_cast; linarith [hfu2_strict.1]) (by push_cast; linarith [hfu2_strict.2])
  have hstop1 : IsStoppingInteger runningInitA runningH coordProj1 2 := by
    rw [isStoppingInteger_iff, ← runningOmega1_def, ← hfl1]
    exact isSeqStoppingInteger_floor_stoppingBoundFu huse1 h1.1
  have hstop2 : IsStoppingInteger runningInitA runningH coordProj2 2 := by
    rw [isStoppingInteger_iff, ← runningOmega2_def, ← hfl2]
    exact isSeqStoppingInteger_floor_stoppingBoundFu huse2 h2.1
  exact ⟨hratio, hβ_eq, hβ_lt, hsupV, hfun_eq, huse1, huse2,
    ⟨hfu1_strict.1, hfu1_strict.2, hfl1⟩, ⟨hfu2_strict.1, hfu2_strict.2, hfl2⟩,
    hstop1, hstop2,
    (hcomp1 2 hw1_pos).2 (by norm_num),
    (hcomp2 2 hw2_pos).2 (by norm_num)⟩

/-- Numerical Lyapunov vs. $\mathcal{KL}$ comparison on $\mathsf{X}_b$:
$N_{\mathsf{H}}^{5.7341}(\mathsf{V}) = (1 + (5.7341 - 1)^2) / 64 \in (0.36580, 0.36581) < e^{-1}$,
Lyapunov stopping bounds at $k = 1$ ($\omega_b^1$) and $k = 3$ ($\omega_b^2$, attained at $y^2$) are
in $(2.4445, 2.4446)$ and $(8.0490, 8.0491)$, strictly smaller than the $\mathcal{KL}$ bounds. -/
theorem runningInitB_lyap_comparison :
    let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (57341 / 10000))
    let β_lyap := (posDefRatioOp runningH D runningV).toReal
    let h_lyap := runningHLyapFun runningInitB
    let h_kl := runningHKLFun runningInitB
    posDefRatioOp runningH D runningV =
        ENNReal.ofReal ((1 + (57341 / 10000 - 1) ^ 2) / 64) ∧
      β_lyap = (1 + (57341 / 10000 - 1) ^ 2) / 64 ∧
      (36580 / 100000 < β_lyap ∧ β_lyap < 36581 / 100000) ∧
      β_lyap < Real.exp (-1) ∧
      stateSupOn runningV runningInitB = 57341 / 10000 ∧
      IsUsefulPair (runningOmega1 runningInitB) h_lyap β_lyap ∧
      IsUsefulPair (runningOmega2 runningInitB) h_lyap β_lyap ∧
      (24445 / 10000 < stoppingBoundFuReal (runningOmega1 runningInitB) 1 h_lyap β_lyap ∧
        stoppingBoundFuReal (runningOmega1 runningInitB) 1 h_lyap β_lyap < 24446 / 10000 ∧
        ⌊stoppingBoundFuReal (runningOmega1 runningInitB) 1 h_lyap β_lyap⌋₊ = 2) ∧
      (80490 / 10000 < stoppingBoundFuReal (runningOmega2 runningInitB) 3 h_lyap β_lyap ∧
        stoppingBoundFuReal (runningOmega2 runningInitB) 3 h_lyap β_lyap < 80491 / 10000 ∧
        ⌊stoppingBoundFuReal (runningOmega2 runningInitB) 3 h_lyap β_lyap⌋₊ = 8) ∧
      stoppingBoundFuReal (runningOmega1 runningInitB) 1 h_lyap β_lyap <
        stoppingBoundFuReal (runningOmega1 runningInitB) 1 h_kl (Real.exp (-1)) ∧
      stoppingBoundFuReal (runningOmega2 runningInitB) 3 h_lyap β_lyap <
        stoppingBoundFuReal (runningOmega2 runningInitB) 3 h_kl (Real.exp (-1)) := by
  intro D β_lyap h_lyap h_kl
  rcases runningInitB_kl_setup with
    ⟨hne, hne0, _, _, hsub, _, _, _, _, _, _, _, _, _⟩
  rcases runningInitB_iterates with
    ⟨_, _, _, hw1_1, _, _, _, hw3_2, hw3_2_b, _, _, _, _⟩
  have hratio : posDefRatioOp runningH D runningV =
      ENNReal.ofReal ((1 + (57341 / 10000 - 1) ^ 2) / 64) := by
    rw [runningV_posDefRatioOp_eq (by norm_num : (0 : ℝ) < 57341 / 10000)
      (rB_lt_rhoUnder.trans runningRhoUnder_lt_runningRhoBar)]
    split_ifs with h2 hu
    · exact absurd h2 (by norm_num)
    · rfl
    · exact absurd rB_lt_rhoUnder.le hu
    · exact absurd rB_lt_rhoUnder.le hu
  have hβ_eq : β_lyap = (1 + (57341 / 10000 - 1) ^ 2) / 64 := by
    dsimp [β_lyap]
    rw [hratio, ENNReal.toReal_ofReal (by positivity)]
  have hβ_lo : (36580 / 100000 : ℝ) < β_lyap := by rw [hβ_eq]; norm_num
  have hβ_hi : β_lyap < 36581 / 100000 := by rw [hβ_eq]; norm_num
  have hsupV : stateSupOn runningV runningInitB = 57341 / 10000 :=
    running_stateSupOn_runningV_le_rhoUnder (by norm_num) rB_lt_rhoUnder.le hsub
      ⟨vec2 (7 / 10) (-229 / 100),
        by rw [runningInitB_def]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _),
        yB2_norm_sq⟩
  rcases running_lyap_pair_useful hne hne0 (by norm_num : (0 : ℝ) < 57341 / 10000)
    (rB_lt_rhoUnder.trans runningRhoUnder_lt_runningRhoBar) hsub with
    ⟨_, _, huse1, huse2, hresL1, hresL2⟩
  rcases running_lyap_vs_kl_comparison hne hne0 (by norm_num : (0 : ℝ) < 57341 / 10000)
    rB_lt_rhoUnder hsub with ⟨_, hβ_lt, hcomp1, hcomp2⟩
  have hw1_pos : 0 < runningOmega1 runningInitB 1 := by linarith [hw1_1]
  have hw2_bounds : 20917 / 500000 ≤ runningOmega2 runningInitB 3 ∧
      runningOmega2 runningInitB 3 ≤ 8367 / 200000 := by
    rw [hw3_2]; exact hw3_2_b
  have hw2_pos : 0 < runningOmega2 runningInitB 3 := by linarith [hw2_bounds.1]
  have h1 := hresL1 1 hw1_pos
  have h2 := hresL2 3 hw2_pos
  have hlog_rB_lo : (1.746430 : ℝ) ≤ Real.log (57341 / 10000) :=
    le_log_of_scale 4 2 (-2) (259 / 57600) 1.746430 (by norm_num) (by norm_num) (by norm_num)
  have hlog_rB_hi : Real.log (57341 / 10000) ≤ (1.746431 : ℝ) :=
    log_le_of_scale 4 2 (-2) (259 / 57600) 1.746431 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hlog_w1_lo : (-0.355985 : ℝ) ≤ Real.log (runningOmega1 runningInitB 1) :=
    le_log_of_scale (-6) 2 1 (2113 / 562500) (-0.355985) (by norm_num)
      (by rw [hw1_1]; norm_num) (by norm_num)
  have hlog_w1_hi : Real.log (runningOmega1 runningInitB 1) ≤ (-0.355984 : ℝ) :=
    log_le_of_scale (-6) 2 1 (2113 / 562500) (-0.355984) hw1_pos (by norm_num)
      (by rw [hw1_1]; norm_num) (by norm_num)
  have hlog_w2_lo : (-3.174046 : ℝ) ≤ Real.log (runningOmega2 runningInitB 3) :=
    le_log_of_scale (-3) (-1) 0 (-251 / 62500) (-3.174046) (by norm_num)
      (le_trans (by norm_num) hw2_bounds.1) (by norm_num)
  have hlog_w2_hi : Real.log (runningOmega2 runningInitB 3) ≤ (-3.174021 : ℝ) :=
    log_le_of_scale (-3) (-1) 0 (-101 / 25000) (-3.174021) hw2_pos (by norm_num)
      (le_trans hw2_bounds.2 (by norm_num)) (by norm_num)
  have hlog_b_lo : (-1.005648 : ℝ) ≤ Real.log β_lyap :=
    le_log_of_scale (-10) 1 3 (2579719 / 2343750000) (-1.005648) (by norm_num)
      (by rw [hβ_eq]; norm_num) (by norm_num)
  have hlog_b_hi : Real.log β_lyap ≤ (-1.005647 : ℝ) :=
    log_le_of_scale (-10) 1 3 (2579719 / 2343750000) (-1.005647)
      (by linarith : 0 < β_lyap) (by norm_num) (by rw [hβ_eq]; norm_num) (by norm_num)
  have hfu1_val : stoppingBoundFuReal (runningOmega1 runningInitB) 1 h_lyap β_lyap =
      (2 * Real.log (runningOmega1 runningInitB 1) - Real.log (57341 / 10000)) /
        Real.log β_lyap := by
    rw [h1.2, hsupV]
  have hfu2_val : stoppingBoundFuReal (runningOmega2 runningInitB) 3 h_lyap β_lyap =
      (2 * Real.log (runningOmega2 runningInitB 3) - Real.log (57341 / 10000)) /
        Real.log β_lyap := by
    rw [h2.2, hsupV]
  have hfu1_icc :
      244458 / 100000 ≤ stoppingBoundFuReal (runningOmega1 runningInitB) 1 h_lyap β_lyap ∧
        stoppingBoundFuReal (runningOmega1 runningInitB) 1 h_lyap β_lyap ≤ 2444599 / 1000000 := by
    rw [hfu1_val]
    exact div_bounds_of_neg (-2.458401) (-2.458398) (by linarith) (by linarith) (by norm_num)
      hlog_b_lo hlog_b_hi (by norm_num) (by norm_num) (by norm_num)
  have hfu2_icc :
      804901 / 100000 ≤ stoppingBoundFuReal (runningOmega2 runningInitB) 3 h_lyap β_lyap ∧
        stoppingBoundFuReal (runningOmega2 runningInitB) 3 h_lyap β_lyap ≤ 804908 / 100000 := by
    rw [hfu2_val]
    exact div_bounds_of_neg (-8.094523) (-8.094472) (by linarith) (by linarith) (by norm_num)
      hlog_b_lo hlog_b_hi (by norm_num) (by norm_num) (by norm_num)
  have hfu1_strict :
      24445 / 10000 < stoppingBoundFuReal (runningOmega1 runningInitB) 1 h_lyap β_lyap ∧
        stoppingBoundFuReal (runningOmega1 runningInitB) 1 h_lyap β_lyap < 24446 / 10000 :=
    ⟨by linarith [hfu1_icc.1], by linarith [hfu1_icc.2]⟩
  have hfu2_strict :
      80490 / 10000 < stoppingBoundFuReal (runningOmega2 runningInitB) 3 h_lyap β_lyap ∧
        stoppingBoundFuReal (runningOmega2 runningInitB) 3 h_lyap β_lyap < 80491 / 10000 :=
    ⟨by linarith [hfu2_icc.1], by linarith [hfu2_icc.2]⟩
  have hfl1 : ⌊stoppingBoundFuReal (runningOmega1 runningInitB) 1 h_lyap β_lyap⌋₊ = 2 :=
    floor_eq_of_Ioo
      (by push_cast; linarith [hfu1_strict.1]) (by push_cast; linarith [hfu1_strict.2])
  have hfl2 : ⌊stoppingBoundFuReal (runningOmega2 runningInitB) 3 h_lyap β_lyap⌋₊ = 8 :=
    floor_eq_of_Ioo
      (by push_cast; linarith [hfu2_strict.1]) (by push_cast; linarith [hfu2_strict.2])
  exact ⟨hratio, hβ_eq, ⟨hβ_lo, hβ_hi⟩, hβ_lt, hsupV, huse1, huse2,
    ⟨hfu1_strict.1, hfu1_strict.2, hfl1⟩, ⟨hfu2_strict.1, hfu2_strict.2, hfl2⟩,
    (hcomp1 1 hw1_pos).2 (by norm_num),
    (hcomp2 3 hw2_pos).2 (by norm_num)⟩

end ComparisonXaXb

end Papers.arxiv_2509_24689

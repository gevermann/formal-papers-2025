module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hariprasad M, "Convex Holder bound and its
   applications", arXiv:2511.21765 (v1), https://arxiv.org/abs/2511.21765. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2511_21765.ConvexHolderBound

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Binomial Sums, Fractional Sine Integrals, and Gamma/Beta Bounds

This module formalizes Sections 3.2 and 3.3 of Hariprasad M, *Convex Holder bound and its
applications* (`arXiv:2511.21765v1`), establishing:

1. Exact identities for $\sum_{k=0}^N \binom{N}{k} k$ and $\sum_{k=0}^N \binom{N}{k} k^2$,
   and the fractional power bound $\sum_{k=0}^N \binom{N}{k} k^s \le N^{2-s}(N+N^2)^{s-1} 2^{N-s}$
   for $1 \le s \le 2$ (Section 3.2).
2. The exact Beta evaluation $\int_0^{\pi/2} (\sin x)^{3/2}\,dx = \frac{1}{2} B(1/2, 5/4)$ and
   the fractional sine integral bound
   $\int_0^{\pi/2} (\sin x)^{3/2}\,dx \le \left(\int_0^{\pi/2} \sin x\,dx\right)^{1/2}
   \left(\int_0^{\pi/2} (\sin x)^2\,dx\right)^{1/2} = \frac{\sqrt{\pi}}{2}$ (Section 3.3).
3. The Gamma function interpolation bound $\Gamma(y + 1) \le (l!)(l + 1)^{y - l}$ for $y > 1$ with
   $l = \lfloor y \rfloor$, and the Beta function bound
   $B(x + 1, y + 1) \le \frac{(l!\,m!)(l + 1)^{x - l}(m + 1)^{y - m}}{(l + m)!}$ for
   $l = \lfloor x \rfloor \ge 1$ and $m = \lfloor y \rfloor \ge 1$ (Section 3.3).

## Main declarations

* `Papers.arxiv_2511_21765.sum_choose_mul_nat`: $\sum_{k=0}^N \binom{N}{k} k = N \cdot 2^{N-1}$
  for $N \ge 1$.
* `Papers.arxiv_2511_21765.sum_choose_mul_sq_nat`:
  $\sum_{k=0}^N \binom{N}{k} k^2 = 2^{N-2}(N + N^2)$ for $N \ge 2$.
* `Papers.arxiv_2511_21765.binomial_rpow_sum_bound`:
  $\sum_{k=0}^N \binom{N}{k} k^s \le N^{2-s}(N+N^2)^{s-1} 2^{N-s}$ for $N \ge 1$, $1 \le s \le 2$.
* `Papers.arxiv_2511_21765.integral_sin_rpow_three_halves_eq_half_beta`:
  $\int_0^{\pi/2} (\sin x)^{3/2}\,dx = \frac{1}{2} B(1/2, 5/4)$.
* `Papers.arxiv_2511_21765.sin_integral_beta_discrepancy`: disproof of the omitted $1/2$ factor
  in $\int_0^{\pi/2} \sin(x)^{3/2}\,dx = \beta(1/2, 5/4)$ on line 225.
* `Papers.arxiv_2511_21765.integral_sin_rpow_three_halves_bound`:
  $\int_0^{\pi/2} (\sin x)^{3/2}\,dx \le \frac{\sqrt{\pi}}{2}$.
* `Papers.arxiv_2511_21765.sin_integral_closed_form_discrepancy`: disproof of the typographical
  value $\sqrt{\pi / 2}$ printed on line 228.
* `Papers.arxiv_2511_21765.gamma_add_one_floor_bound`:
  $\Gamma(y + 1) \le (l!)(l + 1)^{y - l}$ for $y > 1$ and $l = \lfloor y \rfloor$.
* `Papers.arxiv_2511_21765.beta_add_one_floor_bound`:
  $B(x + 1, y + 1) \le \frac{(l!\,m!)(l + 1)^{x - l}(m + 1)^{y - m}}{(l + m)!}$ for
  $l = \lfloor x \rfloor \ge 1$ and $m = \lfloor y \rfloor \ge 1$ (using `ProbabilityTheory.beta`).
* `Papers.arxiv_2511_21765.binomial_rpow_sum_bound_witness`,
  `Papers.arxiv_2511_21765.gamma_add_one_floor_bound_witness`,
  `Papers.arxiv_2511_21765.beta_add_one_floor_bound_witness`: concrete non-vacuity witnesses.

## Source correspondence

* `dinus_inequality_1_.tex` (lines 214–254):
  * Binomial identities and fractional sum bound (lines 215–221): `sum_choose_mul_nat`,
    `sum_choose_mul_sq_nat`, `binomial_rpow_sum_bound`, `binomial_rpow_sum_bound_witness`.
  * Sine integral Beta evaluation and bound (lines 225–229):
    `integral_sin_rpow_three_halves_eq_half_beta`, `sin_integral_beta_discrepancy`,
    `integral_sin_rpow_three_halves_bound`, `sin_integral_closed_form_discrepancy`.
  * Gamma function bound (lines 231–242): `gamma_add_one_bound_of_mem_Icc`,
    `gamma_add_one_floor_bound`, `gamma_add_one_floor_bound_witness`.
  * Beta function bound (lines 246–253): `beta_add_one_floor_bound`,
    `beta_add_one_floor_bound_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Nat Real

namespace Papers.arxiv_2511_21765

/-! ### 1. Binomial Sums with Fractional Powers (Section 3.2, Lines 214–222) -/

private lemma add_one_mul_choose_eq (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  rcases le_or_gt k n with hkn | hkn
  · have h1 := Nat.choose_mul_factorial_mul_factorial hkn
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.add_le_add_right hkn 1)
    rw [Nat.add_sub_add_right] at h2
    apply Nat.mul_right_cancel (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k)))
    calc
      (n + 1) * n.choose k * (k ! * (n - k)!)
          = (n + 1) * (n.choose k * k ! * (n - k)!) := by ring
      _ = (n + 1) * n ! := by rw [h1]
      _ = (n + 1)! := (Nat.factorial_succ n).symm
      _ = (n + 1).choose (k + 1) * (k + 1)! * (n - k)! := h2.symm
      _ = (n + 1).choose (k + 1) * (k + 1) * (k ! * (n - k)!) := by
          rw [Nat.factorial_succ k]
          ring
  · rw [Nat.choose_eq_zero_of_lt hkn, Nat.choose_eq_zero_of_lt (Nat.add_lt_add_right hkn 1),
      mul_zero, zero_mul]

/-- Exact evaluation $\sum_{k=0}^N \binom{N}{k} k = N \cdot 2^{N - 1}$ for $N \ge 1$ (line 215). -/
theorem sum_choose_mul_nat {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (N + 1), N.choose k * k = N * 2 ^ (N - 1) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [Finset.sum_range_succ', Nat.succ_sub_one]
  simp only [mul_zero, add_zero]
  have h_term : ∀ k ∈ Finset.range (M + 1),
      (M + 1).choose (k + 1) * (k + 1) = (M + 1) * M.choose k := fun k _ ↦
    (add_one_mul_choose_eq M k).symm
  rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum, Nat.sum_range_choose]

/-- Exact evaluation $\sum_{k=0}^N \binom{N}{k} k^2 = 2^{N - 2} (N + N^2)$ for $N \ge 2$
(line 216). -/
theorem sum_choose_mul_sq_nat {N : ℕ} (hN : 2 ≤ N) :
    ∑ k ∈ Finset.range (N + 1), N.choose k * k ^ 2 = 2 ^ (N - 2) * (N + N ^ 2) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  have h_split : ∀ k ∈ Finset.range (2 + M + 1),
      (2 + M).choose k * k ^ 2 =
        (2 + M).choose k * (k * (k - 1)) + (2 + M).choose k * k := by
    intro k _
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring
  rw [Finset.sum_congr rfl h_split, Finset.sum_add_distrib, sum_choose_mul_nat (by omega)]
  have h_pair : ∑ k ∈ Finset.range (2 + M + 1), (2 + M).choose k * (k * (k - 1)) =
      (2 + M) * (1 + M) * 2 ^ M := by
    rw [show 2 + M + 1 = (M + 1) + 1 + 1 by ring, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [mul_zero, zero_mul, Nat.sub_self, add_zero, Nat.add_sub_cancel]
    have h_term : ∀ k ∈ Finset.range (M + 1),
        (2 + M).choose (k + 1 + 1) * ((k + 1 + 1) * (k + 1)) =
          (2 + M) * (1 + M) * M.choose k := by
      intro k _
      have h1 := add_one_mul_choose_eq (1 + M) (k + 1)
      have h2 := add_one_mul_choose_eq M k
      have hM1 : (1 + M) + 1 = 2 + M := by ring
      rw [hM1] at h1
      rw [add_comm 1 M]
      calc
        (2 + M).choose (k + 1 + 1) * ((k + 1 + 1) * (k + 1))
            = ((2 + M).choose (k + 1 + 1) * (k + 1 + 1)) * (k + 1) := by ring
        _ = ((2 + M) * (1 + M).choose (k + 1)) * (k + 1) := by rw [← h1]
        _ = (2 + M) * ((M + 1).choose (k + 1) * (k + 1)) := by rw [add_comm 1 M]; ring
        _ = (2 + M) * ((M + 1) * M.choose k) := by rw [← h2]
        _ = (2 + M) * (M + 1) * M.choose k := by ring
    rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum, Nat.sum_range_choose]
  rw [h_pair]
  have h_sub2 : 2 + M - 2 = M := by omega
  have h_sub1 : 2 + M - 1 = M + 1 := by omega
  rw [h_sub2, h_sub1, pow_succ]
  ring

private lemma sum_choose_mul_real_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * (k : ℝ) ^ (1 : ℝ) =
      (N : ℝ) * (2 : ℝ) ^ ((N : ℝ) - 1) := by
  have hnat := congrArg (fun m : ℕ ↦ (m : ℝ)) (sum_choose_mul_nat hN)
  push_cast at hnat
  simp only [Real.rpow_one]
  rw [hnat, ← Real.rpow_natCast (2 : ℝ) (N - 1), Nat.cast_sub hN, Nat.cast_one]

private lemma sum_choose_mul_real_two {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * (k : ℝ) ^ (2 : ℝ) =
      ((N : ℝ) + (N : ℝ) ^ 2) * (2 : ℝ) ^ ((N : ℝ) - 2) := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · norm_num [Finset.sum_range_succ]
  · have hnat := congrArg (fun m : ℕ ↦ (m : ℝ)) (sum_choose_mul_sq_nat hN2)
    push_cast at hnat
    simp only [Real.rpow_two]
    rw [hnat, ← Real.rpow_natCast (2 : ℝ) (N - 2), Nat.cast_sub hN2]
    norm_cast
    ring

/-- **Fractional binomial sum upper bound (Section 3.2, lines 219–220)**: for every $N \ge 1$ and
every $1 \le s \le 2$,
\[
  \sum_{k=0}^N \binom{N}{k} k^s
  \le \bigl(N^{2 - s} (N + N^2)^{s - 1}\bigr) 2^{(N - 1)(2 - s) + (N - 2)(s - 1)}
  = \bigl(N^{2 - s} (N + N^2)^{s - 1}\bigr) 2^{N - s}.
\]
-/
theorem binomial_rpow_sum_bound {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * (k : ℝ) ^ s ≤
      ((N : ℝ) ^ (2 - s) * ((N : ℝ) + (N : ℝ) ^ 2) ^ (s - 1)) *
        (2 : ℝ) ^ (((N : ℝ) - 1) * (2 - s) + ((N : ℝ) - 2) * (s - 1)) ∧
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * (k : ℝ) ^ s ≤
      ((N : ℝ) ^ (2 - s) * ((N : ℝ) + (N : ℝ) ^ 2) ^ (s - 1)) *
        (2 : ℝ) ^ ((N : ℝ) - s) := by
  have h_exp_eq : ((N : ℝ) - 1) * (2 - s) + ((N : ℝ) - 2) * (s - 1) = (N : ℝ) - s := by ring
  suffices hmain :
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * (k : ℝ) ^ s ≤
        ((N : ℝ) ^ (2 - s) * ((N : ℝ) + (N : ℝ) ^ 2) ^ (s - 1)) *
          (2 : ℝ) ^ (((N : ℝ) - 1) * (2 - s) + ((N : ℝ) - 2) * (s - 1)) by
    refine ⟨hmain, ?_⟩
    rwa [h_exp_eq] at hmain
  rcases eq_or_lt_of_le hs1 with rfl | hs1'
  · rw [sum_choose_mul_real_one hN]
    norm_num
  rcases eq_or_lt_of_le hs2 with rfl | hs2'
  · rw [sum_choose_mul_real_two hN]
    norm_num
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h_interp := convex_holder_bound_finset (Finset.range (N + 1))
    (w := fun k ↦ (N.choose k : ℝ)) (g := fun k ↦ (k : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _) (fun _ _ ↦ Nat.cast_nonneg _)
    (l := 1) (s := s) (m := 2) zero_lt_one hs1' hs2'
  rw [sum_choose_mul_real_one hN, sum_choose_mul_real_two hN] at h_interp
  norm_num at h_interp
  refine h_interp.trans_eq ?_
  rw [Real.mul_rpow hN_pos.le (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
    mul_assoc, mul_left_comm ((2 : ℝ) ^ (((N : ℝ) - 1) * (2 - s))),
    ← Real.rpow_add (by norm_num)]
  ring

/-! ### 2. Fractional Sine Integral Evaluation and Bound (Section 3.3, Lines 225–229) -/

private lemma integral_sin_zero_pi_div_two :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x = 1 := by
  rw [integral_sin, Real.cos_zero, Real.cos_pi_div_two, sub_zero]

private lemma integral_sin_sq_zero_pi_div_two :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ 2 = Real.pi / 4 := by
  rw [integral_sin_sq]
  simp only [Real.sin_zero, Real.cos_zero, mul_one, Real.sin_pi_div_two, Real.cos_pi_div_two,
    mul_zero, sub_zero]
  ring

/-- **Exact Beta evaluation of the fractional sine integral (line 225)**:
\[
  \int_0^{\pi/2} (\sin x)^{3/2}\,dx = \frac{1}{2} B\!\left(\frac{1}{2}, \frac{5}{4}\right).
\]
-/
theorem integral_sin_rpow_three_halves_eq_half_beta :
    (∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ (3 / 2 : ℝ)) =
      (1 / 2 : ℝ) * ProbabilityTheory.beta (1 / 2) (5 / 4) := by
  let s : Set ℝ := Ioo (0 : ℝ) (Real.pi / 2)
  let psi : ℝ → ℝ := fun x ↦ Real.sin x ^ 2
  let g : ℝ → ℝ := fun t ↦ t ^ (5 / 4 - 1 : ℝ) * (1 - t) ^ (1 / 2 - 1 : ℝ)
  have h_sin_pos : ∀ x ∈ s, 0 < Real.sin x := fun x hx ↦
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have h_cos_pos : ∀ x ∈ s, 0 < Real.cos x := fun x hx ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have h_sin_lt_one : ∀ x ∈ s, Real.sin x < 1 := by
    intro x hx
    have hlt := Real.strictMonoOn_sin ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hx.2
    simpa [Real.sin_pi_div_two] using hlt
  have h_mono : MonotoneOn psi s := by
    intro x hx y hy hxy
    have hsin_le : Real.sin x ≤ Real.sin y :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩ ⟨by linarith [hy.1, Real.pi_pos], hy.2.le⟩ hxy
    exact pow_le_pow_left₀ (h_sin_pos x hx).le hsin_le 2
  have h_deriv : ∀ x ∈ s, HasDerivWithinAt psi (2 * Real.sin x * Real.cos x) s x := by
    intro x _
    have hd := (Real.hasDerivAt_sin x).pow 2
    norm_num at hd
    exact hd.hasDerivWithinAt
  have h_img : psi '' s = Ioo (0 : ℝ) 1 := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨sq_pos_of_pos (h_sin_pos x hx), ?_⟩
      have hs0 := h_sin_pos x hx
      have hs1 := h_sin_lt_one x hx
      dsimp [psi]
      nlinarith
    · intro t ht
      have hpsi_cont : ContinuousOn psi (Icc (0 : ℝ) (Real.pi / 2)) :=
        (Real.continuous_sin.pow 2).continuousOn
      have hpsi0 : psi 0 = 0 := by simp [psi]
      have hpsi1 : psi (Real.pi / 2) = 1 := by simp [psi]
      have hmem : t ∈ Ioo (psi 0) (psi (Real.pi / 2)) := by
        rw [hpsi0, hpsi1]
        exact ht
      exact intermediate_value_Ioo (by positivity : (0 : ℝ) ≤ Real.pi / 2) hpsi_cont hmem
  have h_cov := MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioo h_deriv h_mono g
  rw [h_img] at h_cov
  have h_lhs : (∫ t in Ioo (0 : ℝ) 1, g t) = ProbabilityTheory.beta (1 / 2) (5 / 4) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) (by norm_num),
      ProbabilityTheory.beta_comm]
  have h_integrand : EqOn (fun x ↦ (2 * Real.sin x * Real.cos x) • g (psi x))
      (fun x ↦ 2 * Real.sin x ^ (3 / 2 : ℝ)) s := by
    intro x hx
    have hs_pos := h_sin_pos x hx
    have hc_pos := h_cos_pos x hx
    have h1_sub : 1 - psi x = Real.cos x ^ 2 := by
      dsimp [psi]
      linarith [Real.sin_sq_add_cos_sq x]
    dsimp [g, psi]
    rw [h1_sub]
    rw [show (5 / 4 - 1 : ℝ) = 1 / 4 by norm_num,
      show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      ← Real.rpow_natCast (Real.sin x) 2, ← Real.rpow_mul hs_pos.le,
      ← Real.rpow_natCast (Real.cos x) 2, ← Real.rpow_mul hc_pos.le]
    norm_num
    rw [Real.rpow_neg_one]
    calc
      2 * Real.sin x * Real.cos x * (Real.sin x ^ (1 / 2 : ℝ) * (Real.cos x)⁻¹)
          = 2 * (Real.sin x * Real.sin x ^ (1 / 2 : ℝ)) * (Real.cos x * (Real.cos x)⁻¹) := by
            ring
      _ = 2 * (Real.sin x ^ (1 : ℝ) * Real.sin x ^ (1 / 2 : ℝ)) * 1 := by
            rw [Real.rpow_one, mul_inv_cancel₀ hc_pos.ne']
      _ = 2 * Real.sin x ^ ((1 : ℝ) + 1 / 2) := by
            rw [mul_one, ← Real.rpow_add hs_pos]
      _ = 2 * Real.sin x ^ (3 / 2 : ℝ) := by norm_num
  have h_rhs : (∫ x in s, (2 * Real.sin x * Real.cos x) • g (psi x)) =
      2 * ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ (3 / 2 : ℝ) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h_integrand,
      MeasureTheory.integral_const_mul,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [h_lhs, h_rhs] at h_cov
  linarith

/-- Disproof of the formula $\int_0^{\pi/2} \sin(x)^{3/2}\,dx = \beta(1/2, 5/4)$ on line 225,
which omits the factor $1/2$. -/
theorem sin_integral_beta_discrepancy :
    (∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ (3 / 2 : ℝ)) ≠
      ProbabilityTheory.beta (1 / 2) (5 / 4) := by
  rw [integral_sin_rpow_three_halves_eq_half_beta]
  have hpos : 0 < ProbabilityTheory.beta (1 / 2) (5 / 4) :=
    ProbabilityTheory.beta_pos (by norm_num) (by norm_num)
  linarith

/-- **Fractional sine integral bound (lines 225–229)**:
\[
  \int_0^{\pi/2} (\sin x)^{3/2}\,dx
  \le \Biggl(\int_0^{\pi/2} \sin x\,dx\Biggr)^{1/2}
      \Biggl(\int_0^{\pi/2} (\sin x)^2\,dx\Biggr)^{1/2}
  = \frac{\sqrt{\pi}}{2}.
\]
-/
theorem integral_sin_rpow_three_halves_bound :
    (∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ (3 / 2 : ℝ)) ≤
      (∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x) ^ (1 / 2 : ℝ) *
        (∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ 2) ^ (1 / 2 : ℝ) ∧
    (∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ (3 / 2 : ℝ)) ≤ Real.sqrt Real.pi / 2 := by
  have h_prod_val :
      (∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x) ^ (1 / 2 : ℝ) *
        (∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ 2) ^ (1 / 2 : ℝ) =
      Real.sqrt Real.pi / 2 := by
    rw [integral_sin_zero_pi_div_two, integral_sin_sq_zero_pi_div_two, Real.one_rpow, one_mul,
      ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  suffices hmain :
      (∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ (3 / 2 : ℝ)) ≤
        (∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x) ^ (1 / 2 : ℝ) *
          (∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ 2) ^ (1 / 2 : ℝ) by
    refine ⟨hmain, ?_⟩
    rwa [h_prod_val] at hmain
  rw [h_prod_val]
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (Real.pi / 2))
  have h_sin_nn : ∀ x ∈ Ioc (0 : ℝ) (Real.pi / 2), 0 ≤ Real.sin x := fun x hx ↦
    Real.sin_nonneg_of_mem_Icc ⟨hx.1.le, hx.2.trans (by linarith [Real.pi_pos])⟩
  have h_lint_eq : ∀ {p : ℝ}, 0 < p →
      (∫⁻ x, ‖Real.sin x‖ₑ ^ p ∂μ) =
        ENNReal.ofReal (∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ p) := by
    intro p hp
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    have hint : IntegrableOn (fun x ↦ Real.sin x ^ p) (Ioc 0 (Real.pi / 2)) volume :=
      (ContinuousOn.integrableOn_Icc
        (Real.continuous_sin.continuousOn.rpow_const fun _ _ ↦ Or.inr hp.le)).mono_set
        Ioc_subset_Icc_self
    rw [ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ Real.rpow_nonneg (h_sin_nn x hx) p)]
    refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal (h_sin_nn x hx),
      ENNReal.ofReal_rpow_of_nonneg (h_sin_nn x hx) hp.le]
  have h_interp := convex_holder_bound (μ := μ) (f := Real.sin)
    Real.continuous_sin.aestronglyMeasurable (l := 1) (s := 3 / 2) (m := 2)
    zero_lt_one (by norm_num) (by norm_num)
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top
      Real.continuous_sin.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr zero_lt_one).ne' ENNReal.ofReal_ne_top
      Real.continuous_sin.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr zero_lt_two).ne' ENNReal.ofReal_ne_top
      Real.continuous_sin.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal zero_le_one,
    ENNReal.toReal_ofReal zero_le_two, eLpNorm', eLpNorm', eLpNorm',
    ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    h_lint_eq (by norm_num), h_lint_eq zero_lt_one, h_lint_eq zero_lt_two] at h_interp
  norm_num [Real.rpow_one, Real.rpow_two, integral_sin_zero_pi_div_two,
    integral_sin_sq_zero_pi_div_two] at h_interp
  have h_int_nn : 0 ≤ ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ (3 / 2 : ℝ) := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    exact setIntegral_nonneg measurableSet_Ioc fun x hx ↦ Real.rpow_nonneg (h_sin_nn x hx) _
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2 / 2) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h_interp
  refine h_interp.trans_eq ?_
  rw [← Real.sqrt_eq_rpow, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
    Real.sqrt_div Real.pi_pos.le,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Disproof of the typographical expression $\sqrt{\pi / 2}$ on line 228, showing that
$\frac{\sqrt{\pi}}{2} \ne \sqrt{\frac{\pi}{2}}$. -/
theorem sin_integral_closed_form_discrepancy :
    Real.sqrt Real.pi / 2 ≠ Real.sqrt (Real.pi / 2) := by
  intro heq
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
  rw [div_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by positivity)] at hsq
  linarith [Real.pi_pos]

/-! ### 3. Gamma and Beta Function Bounds (Section 3.3, Lines 231–253) -/

/-- **Gamma function interpolation bound (lines 231–242)**: for any integer $l \ge 1$ and any
$y \in [l, l + 1]$,
\[
  \Gamma(y + 1) \le \Gamma(l + 1)^{l + 1 - y} \Gamma(l + 2)^{y - l} = (l!) (l + 1)^{y - l}.
\]
-/
theorem gamma_add_one_bound_of_mem_Icc {l : ℕ} (hl : 1 ≤ l) {y : ℝ}
    (hly : (l : ℝ) ≤ y) (hyl : y ≤ (l : ℝ) + 1) :
    Real.Gamma (y + 1) ≤
      Real.Gamma ((l : ℝ) + 1) ^ ((l : ℝ) + 1 - y) *
        Real.Gamma ((l : ℝ) + 2) ^ (y - (l : ℝ)) ∧
    Real.Gamma (y + 1) ≤ (l ! : ℝ) * ((l : ℝ) + 1) ^ (y - (l : ℝ)) := by
  have h_fac1 : Real.Gamma ((l : ℝ) + 1) = (l ! : ℝ) := Real.Gamma_nat_eq_factorial l
  have h_fac2 : Real.Gamma ((l : ℝ) + 2) = ((l : ℝ) + 1) * (l ! : ℝ) := by
    have h2 : Real.Gamma (((l + 1 : ℕ) : ℝ) + 1) = ((l + 1)! : ℝ) :=
      Real.Gamma_nat_eq_factorial (l + 1)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h2
    convert h2 using 2
    ring
  have h_rhs_eq :
      Real.Gamma ((l : ℝ) + 1) ^ ((l : ℝ) + 1 - y) *
        Real.Gamma ((l : ℝ) + 2) ^ (y - (l : ℝ)) =
      (l ! : ℝ) * ((l : ℝ) + 1) ^ (y - (l : ℝ)) := by
    have hfac_pos : (0 : ℝ) < (l ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
    rw [h_fac1, h_fac2, Real.mul_rpow (by positivity) hfac_pos.le]
    calc
      (l ! : ℝ) ^ ((l : ℝ) + 1 - y) * (((l : ℝ) + 1) ^ (y - (l : ℝ)) * (l ! : ℝ) ^ (y - (l : ℝ)))
          = ((l ! : ℝ) ^ ((l : ℝ) + 1 - y) * (l ! : ℝ) ^ (y - (l : ℝ))) *
              ((l : ℝ) + 1) ^ (y - (l : ℝ)) := by ring
      _ = (l ! : ℝ) ^ (((l : ℝ) + 1 - y) + (y - (l : ℝ))) *
              ((l : ℝ) + 1) ^ (y - (l : ℝ)) := by rw [← Real.rpow_add hfac_pos]
      _ = (l ! : ℝ) * ((l : ℝ) + 1) ^ (y - (l : ℝ)) := by
          have : ((l : ℝ) + 1 - y) + (y - (l : ℝ)) = 1 := by ring
          rw [this, Real.rpow_one]
  suffices hmain :
      Real.Gamma (y + 1) ≤
        Real.Gamma ((l : ℝ) + 1) ^ ((l : ℝ) + 1 - y) *
          Real.Gamma ((l : ℝ) + 2) ^ (y - (l : ℝ)) by
    refine ⟨hmain, ?_⟩
    rwa [h_rhs_eq] at hmain
  rw [h_rhs_eq]
  rcases eq_or_lt_of_le hly with rfl | hly'
  · rw [h_fac1, sub_self, Real.rpow_zero, mul_one]
  rcases eq_or_lt_of_le hyl with rfl | hyl'
  · rw [show (l : ℝ) + 1 + 1 = (l : ℝ) + 2 by ring, h_fac2, add_sub_cancel_left,
      Real.rpow_one, mul_comm]
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  let μ : Measure ℝ :=
    (volume.restrict (Ioi (0 : ℝ))).withDensity fun x ↦ ENNReal.ofReal (Real.exp (-x))
  have h_gamma_lint : ∀ {p : ℝ}, 0 < p →
      (∫⁻ x, ‖x‖ₑ ^ p ∂μ) = ENNReal.ofReal (Real.Gamma (p + 1)) := by
    intro p hp
    dsimp [μ]
    have hmeas_exp : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x)) :=
      (Real.measurable_exp.comp measurable_neg).ennreal_ofReal
    have hmeas_pow : Measurable fun x : ℝ ↦ ‖x‖ₑ ^ p :=
      measurable_id.eNorm.pow_const p
    rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_exp hmeas_pow]
    have hp1 : 0 < p + 1 := by positivity
    rw [Real.Gamma_eq_integral hp1,
      ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent hp1)
        ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _))]
    refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
    dsimp only [Pi.mul_apply]
    have hx_nn : 0 ≤ x := hx.le
    rw [Real.eNorm_eq_ofReal hx_nn, ENNReal.ofReal_rpow_of_nonneg hx_nn hp.le,
      ← ENNReal.ofReal_mul (Real.exp_pos (-x)).le, add_sub_cancel_right]
  have haesm_id : AEStronglyMeasurable (fun x : ℝ ↦ x) μ := aestronglyMeasurable_id
  have h_interp := convex_holder_bound (μ := μ) (f := fun x : ℝ ↦ x)
    haesm_id (l := (l : ℝ)) (s := y) (m := (l : ℝ) + 1) hl_pos hly' hyl'
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr (hl_pos.trans hly')).ne' ENNReal.ofReal_ne_top
      haesm_id,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hl_pos).ne' ENNReal.ofReal_ne_top
      haesm_id,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
      haesm_id,
    ENNReal.toReal_ofReal (hl_pos.trans hly').le, ENNReal.toReal_ofReal hl_pos.le,
    ENNReal.toReal_ofReal (by positivity), eLpNorm', eLpNorm', eLpNorm',
    ← ENNReal.rpow_mul, one_div_mul_cancel (hl_pos.trans hly').ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    h_gamma_lint (hl_pos.trans hly'), h_gamma_lint hl_pos, h_gamma_lint (by positivity)] at h_interp
  have h_exp1 : (1 / (l : ℝ)) * ((l : ℝ) * ((l : ℝ) + 1 - y) / ((l : ℝ) + 1 - (l : ℝ))) =
      (l : ℝ) + 1 - y := by
    field_simp [hl_pos.ne']
    ring
  have h_exp2 : (1 / ((l : ℝ) + 1)) * (((l : ℝ) + 1) * (y - (l : ℝ)) / ((l : ℝ) + 1 - (l : ℝ))) =
      y - (l : ℝ) := by
    have hl1_ne : (l : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hl1_ne]
    ring
  rw [h_exp1, h_exp2, show (l : ℝ) + 1 + 1 = (l : ℝ) + 2 by ring] at h_interp
  have h_g1_nn : 0 ≤ Real.Gamma ((l : ℝ) + 1) := (Real.Gamma_pos_of_pos (by positivity)).le
  have h_g2_nn : 0 ≤ Real.Gamma ((l : ℝ) + 2) := (Real.Gamma_pos_of_pos (by positivity)).le
  rw [ENNReal.ofReal_rpow_of_nonneg h_g1_nn (sub_nonneg.mpr hyl),
    ENNReal.ofReal_rpow_of_nonneg h_g2_nn (sub_nonneg.mpr hly),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg h_g1_nn _),
    ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.rpow_nonneg h_g1_nn _) (Real.rpow_nonneg h_g2_nn _))] at h_interp
  rwa [h_rhs_eq] at h_interp

/-- Floor specialization of the Gamma function bound (lines 233–242): for $y > 1$ and
$l = \lfloor y \rfloor_+$, $\Gamma(y + 1) \le (l!)(l + 1)^{y - l}$. -/
theorem gamma_add_one_floor_bound {y : ℝ} (hy : 1 < y) :
    let l : ℕ := ⌊y⌋₊
    Real.Gamma (y + 1) ≤ (l ! : ℝ) * ((l : ℝ) + 1) ^ (y - (l : ℝ)) := by
  dsimp only
  have hl : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy.le)
  exact (gamma_add_one_bound_of_mem_Icc hl (Nat.floor_le (zero_lt_one.trans hy).le)
    (Nat.lt_floor_add_one y).le).2

private lemma realGamma_monoOn_Ici_two : MonotoneOn Real.Gamma (Ici (2 : ℝ)) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hab'
  · exact le_rfl
  have h1_mem : (1 : ℝ) ∈ Ioi (0 : ℝ) := zero_lt_one
  have ha_mem : a ∈ Ioi (0 : ℝ) := lt_of_lt_of_le zero_lt_two ha
  have hb_mem : b ∈ Ioi (0 : ℝ) := ha_mem.trans hab'
  have hG2 : Real.Gamma 2 = 1 := by simp
  have ha_ge_one : 1 ≤ Real.Gamma a := by
    rcases eq_or_lt_of_le ha with rfl | ha2
    · exact hG2.ge
    · have hsl := Real.convexOn_Gamma.slope_mono_adjacent h1_mem ha_mem one_lt_two ha2
      rw [Real.Gamma_one, hG2, sub_self, zero_div] at hsl
      exact sub_nonneg.mp ((div_nonneg_iff.mp hsl).resolve_right
        (fun h ↦ (sub_pos.mpr ha2).not_ge h.2)).1
  have hsl2 := Real.convexOn_Gamma.slope_mono_adjacent h1_mem hb_mem
    (lt_of_lt_of_le one_lt_two ha) hab'
  rw [Real.Gamma_one] at hsl2
  have h_left_nn : 0 ≤ (Real.Gamma a - 1) / (a - 1) :=
    div_nonneg (sub_nonneg.mpr ha_ge_one) (by linarith [mem_Ici.mp ha])
  have h_right_nn : 0 ≤ (Real.Gamma b - Real.Gamma a) / (b - a) := h_left_nn.trans hsl2
  exact sub_nonneg.mp ((div_nonneg_iff.mp h_right_nn).resolve_right
    (fun h ↦ (sub_pos.mpr hab').not_ge h.2)).1

/-- **Beta function upper bound (lines 250–252)**: for $x, y \in \mathbb{R}$ with
$l = \lfloor x \rfloor_+ \ge 1$ and $m = \lfloor y \rfloor_+ \ge 1$,
\[
  \beta(x + 1, y + 1)
  \le \frac{(l!\,m!)(l + 1)^{x - l}(m + 1)^{y - m}}{(l + m)!}.
\]
-/
theorem beta_add_one_floor_bound {x y : ℝ}
    (hl : 1 ≤ ⌊x⌋₊) (hm : 1 ≤ ⌊y⌋₊) :
    let l : ℕ := ⌊x⌋₊
    let m : ℕ := ⌊y⌋₊
    ProbabilityTheory.beta (x + 1) (y + 1) ≤
      (((l ! : ℝ) * (m ! : ℝ)) * ((l : ℝ) + 1) ^ (x - (l : ℝ)) * ((m : ℝ) + 1) ^ (y - (m : ℝ))) /
        ((l + m)! : ℝ) := by
  dsimp only
  set l : ℕ := ⌊x⌋₊
  set m : ℕ := ⌊y⌋₊
  have hx_ge_one : (1 : ℝ) ≤ x := Nat.floor_pos.mp (by omega : 0 < ⌊x⌋₊)
  have hy_ge_one : (1 : ℝ) ≤ y := Nat.floor_pos.mp (by omega : 0 < ⌊y⌋₊)
  have hxl : (l : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hxm : (m : ℝ) ≤ y := Nat.floor_le (by positivity)
  have hGx := (gamma_add_one_bound_of_mem_Icc hl hxl (Nat.lt_floor_add_one x).le).2
  have hGy := (gamma_add_one_bound_of_mem_Icc hm hxm (Nat.lt_floor_add_one y).le).2
  have hGx_pos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hGy_pos : 0 < Real.Gamma (y + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hl_ge_one : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h_den_ge : ((l + m)! : ℝ) ≤ Real.Gamma ((x + 1) + (y + 1)) := by
    have h_fac : Real.Gamma (((l + m : ℕ) : ℝ) + 1) = ((l + m)! : ℝ) :=
      Real.Gamma_nat_eq_factorial (l + m)
    have ha_mem : ((l + m : ℕ) : ℝ) + 1 ∈ Ici (2 : ℝ) := by
      rw [mem_Ici, Nat.cast_add]
      linarith [hl_ge_one, hm_ge_one]
    have hb_mem : (x + 1) + (y + 1) ∈ Ici (2 : ℝ) := by
      rw [mem_Ici]
      linarith [hx_ge_one, hy_ge_one]
    have hab_le : ((l + m : ℕ) : ℝ) + 1 ≤ (x + 1) + (y + 1) := by
      rw [Nat.cast_add]
      linarith [hxl, hxm]
    have h_mono := realGamma_monoOn_Ici_two ha_mem hb_mem hab_le
    rwa [h_fac] at h_mono
  have h_fac_pos : (0 : ℝ) < ((l + m)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (l + m))
  dsimp [ProbabilityTheory.beta]
  calc
    Real.Gamma (x + 1) * Real.Gamma (y + 1) / Real.Gamma ((x + 1) + (y + 1))
        ≤ (((l ! : ℝ) * ((l : ℝ) + 1) ^ (x - (l : ℝ))) *
            ((m ! : ℝ) * ((m : ℝ) + 1) ^ (y - (m : ℝ)))) /
            Real.Gamma ((x + 1) + (y + 1)) := by
          gcongr
    _ ≤ (((l ! : ℝ) * ((l : ℝ) + 1) ^ (x - (l : ℝ))) *
            ((m ! : ℝ) * ((m : ℝ) + 1) ^ (y - (m : ℝ)))) /
            ((l + m)! : ℝ) := by
          gcongr
    _ = (((l ! : ℝ) * (m ! : ℝ)) * ((l : ℝ) + 1) ^ (x - (l : ℝ)) *
            ((m : ℝ) + 1) ^ (y - (m : ℝ))) / ((l + m)! : ℝ) := by ring

/-! ### 4. Non-Vacuity Instantiation Witnesses -/

/-- Non-vacuity witness for `binomial_rpow_sum_bound` at $N = 2$ and $s = 3/2$. -/
theorem binomial_rpow_sum_bound_witness :
    let N : ℕ := 2
    let s : ℝ := 3 / 2
    (1 ≤ N ∧ 1 ≤ s ∧ s ≤ 2) ∧
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * (k : ℝ) ^ s ≤
        ((N : ℝ) ^ (2 - s) * ((N : ℝ) + (N : ℝ) ^ 2) ^ (s - 1)) *
          (2 : ℝ) ^ ((N : ℝ) - s) := by
  dsimp only
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  exact (binomial_rpow_sum_bound (by norm_num : 1 ≤ 2) (by norm_num : (1 : ℝ) ≤ 3 / 2)
    (by norm_num : (3 / 2 : ℝ) ≤ 2)).2

/-- Non-vacuity witness for `gamma_add_one_floor_bound` at $y = 3/2$. -/
theorem gamma_add_one_floor_bound_witness :
    let y : ℝ := 3 / 2
    let l : ℕ := ⌊y⌋₊
    1 < y ∧ Real.Gamma (y + 1) ≤ (l ! : ℝ) * ((l : ℝ) + 1) ^ (y - (l : ℝ)) := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  exact gamma_add_one_floor_bound (by norm_num : (1 : ℝ) < 3 / 2)

/-- Non-vacuity witness for `beta_add_one_floor_bound` at $x = 3/2$ and $y = 5/2$. -/
theorem beta_add_one_floor_bound_witness :
    let x : ℝ := 3 / 2
    let y : ℝ := 5 / 2
    let l : ℕ := ⌊x⌋₊
    let m : ℕ := ⌊y⌋₊
    (1 ≤ l ∧ 1 ≤ m) ∧
      ProbabilityTheory.beta (x + 1) (y + 1) ≤
        (((l ! : ℝ) * (m ! : ℝ)) * ((l : ℝ) + 1) ^ (x - (l : ℝ)) *
          ((m : ℝ) + 1) ^ (y - (m : ℝ))) / ((l + m)! : ℝ) := by
  dsimp only
  have hl : 1 ≤ ⌊(3 / 2 : ℝ)⌋₊ := Nat.le_floor (by norm_num)
  have hm : 1 ≤ ⌊(5 / 2 : ℝ)⌋₊ := Nat.le_floor (by norm_num)
  exact ⟨⟨hl, hm⟩, beta_add_one_floor_bound hl hm⟩

end Papers.arxiv_2511_21765

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Seddighin, Saeed Seddighin, "Quantum
   Pattern Matching with Wildcards", arXiv:2507.13885, https://arxiv.org/abs/2507.13885.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
public import Papers.arxiv_2507_13885.BernoulliTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Threshold Counting (Observation 3.1)

This module proves **Observation 3.1** (`\label{obs:sampling}`, `main.tex:214-216`) of
*Quantum Pattern Matching with Wildcards* (Masoud Seddighin, Saeed Seddighin, `arXiv:2507.13885`)
unconditionally under standard Lean axioms directly in the canonical Boolean quantum query model
`Cslib.Quantum.run` from `CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch`.

Given a `0`/`1` array `x : Fin α → Bool` of length `α ≥ 1`, a real threshold `β > 0`, and error
tolerance `δ ∈ (0, 1)`, our algorithm runs `R = O(log(1 / δ))` independent trials of
`Cslib.Quantum.randomGrover` followed by `Cslib.Quantum.check` with iteration bound
`m = O(√(α / β))` (or `m = 1` uniform sampling when `α < 600 * β`), and compares the empirical
number of successes against an explicit midpoint threshold:

- **Trigonometric separation** (`avgGroverProb_le_of_le`, `avgGroverProb_ge_of_ge`): when
  `600 * β ≤ α` and `m = ⌊(13 / 25) √(α / β)⌋₊`, the single-trial acceptance probability
  `avgGroverProb α m t` satisfies `≤ 30 / 100` for `t ≤ β` and `≥ 32 / 100` for
  `3 / 2 * β ≤ t ≤ α` (in particular for `2 * β ≤ t ≤ α`).
- **Bernoulli-Hoeffding tail** (`bernoulliTail_upper_le`, `bernoulliTail_lower_le`): elementary
  exponential tail bounds on `R` independent Bernoulli(`p`) trials.
- **Independent repetition in `Cslib.Quantum.run`** (`seqCopy`, `repeatBoolAlg`): realizes `R`
  independent copies of any Boolean quantum query algorithm directly inside `Cslib.Quantum.run`,
  producing exact product Bernoulli measurement probabilities.
- **Observation 3.1** (`observation_sampling`, `observation_sampling_three_halves`): distinguishes
  `weight x ≤ β` from `weight x ≥ 2 * β` (and even `weight x ≥ (3 / 2) * β`, used in Section 3.3's
  factor-`2` estimation of `k`) with error at most `δ` in `O(√(α / β) · (log(1 / δ) + 1))`
  coherent quantum queries.
-/

public section

namespace Papers.arxiv_2507_13885

open Finset Real Cslib.Quantum Cslib.BitString

/-! ### Trigonometric Separation for `randomGrover` -/

section TrigSeparation

/-- Average Grover success probability `(1 / m) ∑_{j < m} sin²((2j + 1) θ)` for angle `θ`. -/
@[expose] noncomputable def avgSinSq (m : ℕ) (θ : ℝ) : ℝ :=
  (∑ j ∈ range m, Real.sin ((2 * j + 1) * θ) ^ 2) / m

/-- Explicit average formula for `avgSinSq`. -/
theorem avgSinSq_eq_div_sum (m : ℕ) (θ : ℝ) :
    avgSinSq m θ = (∑ j ∈ range m, Real.sin ((2 * j + 1) * θ) ^ 2) / m := rfl

/-- At angle `0`, `avgSinSq m 0 = 0`. -/
theorem avgSinSq_zero (m : ℕ) : avgSinSq m 0 = 0 := by
  simp [avgSinSq]

/-- On `(0, π]`, `x ↦ sin x / x` is antitone. -/
private theorem sin_div_antitone : AntitoneOn (fun x : ℝ => Real.sin x / x) (Set.Ioc 0 π) := by
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) π,
      HasDerivAt (fun t : ℝ => Real.sin t / t) ((x * Real.cos x - Real.sin x) / x ^ 2) x := by
    intro x hx
    exact ((Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx.1.ne').congr_deriv
      (by simp only [id_eq]; ring)
  have hneg : ∀ x ∈ Set.Ioo (0 : ℝ) π, (x * Real.cos x - Real.sin x) / x ^ 2 ≤ 0 := by
    intro x hx
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg x)
    -- Show `x * cos x ≤ sin x` on `(0, π)`.
    rcases le_or_gt x (π / 2) with hle | hgt
    · -- On `(0, π / 2]`, `f(t) = sin t - t * cos t` has derivative `t * sin t ≥ 0`.
      have hmono : MonotoneOn (fun t : ℝ => Real.sin t - t * Real.cos t) (Set.Icc 0 (π / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
        · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
        · intro t _
          exact ((Real.hasDerivAt_sin t).sub
            ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hd : HasDerivAt (fun u : ℝ => Real.sin u - u * Real.cos u) (t * Real.sin t) t := by
            have hsub : HasDerivAt (fun u : ℝ => Real.sin u - u * Real.cos u)
                (Real.cos t - (1 * Real.cos t + t * -Real.sin t)) t :=
              (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
            convert hsub using 1
            ring
          rw [hd.deriv]
          exact mul_nonneg ht.1.le
            (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, Real.pi_pos]))
      have h0 := hmono ⟨le_rfl, by positivity⟩ ⟨hx.1.le, hle⟩ hx.1.le
      simp only [Real.sin_zero, zero_mul, sub_zero] at h0
      linarith
    · -- On `(π / 2, π)`, `cos x ≤ 0 ≤ sin x`.
      have hcos : Real.cos x ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hgt.le (by linarith [hx.2])
      have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le
      nlinarith [hx.1]
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hanti : AntitoneOn (fun x : ℝ => Real.sin x / x) (Set.Icc a b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
      · exact Real.continuous_sin.continuousOn.div continuousOn_id
          fun t ht => (ha.1.trans_le ht.1).ne'
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t ⟨ha.1.trans ht.1,
          ht.2.trans_le hb.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hderiv t ⟨ha.1.trans ht.1, ht.2.trans_le hb.2⟩).deriv]
        exact hneg t ⟨ha.1.trans ht.1, ht.2.trans_le hb.2⟩
    exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- For `0 ≤ θ < π / 2`, `θ * cos θ ≤ sin θ` (equivalently `θ ≤ tan θ`). -/
private theorem mul_cos_le_sin {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ π / 2) :
    θ * Real.cos θ ≤ Real.sin θ := by
  have hmono : MonotoneOn (fun t : ℝ => Real.sin t - t * Real.cos t) (Set.Icc 0 (π / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    · intro t _
      exact ((Real.hasDerivAt_sin t).sub
        ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun u : ℝ => Real.sin u - u * Real.cos u) (t * Real.sin t) t := by
        have hsub : HasDerivAt (fun u : ℝ => Real.sin u - u * Real.cos u)
            (Real.cos t - (1 * Real.cos t + t * -Real.sin t)) t :=
          (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
        convert hsub using 1
        ring
      rw [hd.deriv]
      exact mul_nonneg ht.1.le
        (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, Real.pi_pos]))
  have h0 := hmono ⟨le_rfl, by positivity⟩ ⟨hθ0, hθpi⟩ hθ0
  simp only [Real.sin_zero, zero_mul, sub_zero] at h0
  linarith

/-- For `0 ≤ u ≤ 1.05`, `u - u ^ 3 / 6 ≤ sin u`. -/
private theorem sub_cube_div_six_le_sin {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 2) :
    u - u ^ 3 / 6 ≤ Real.sin u := by
  have hpow2 (s : ℝ) : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
    have h : HasDerivAt (fun r : ℝ => r * r) (1 * s + s * 1) s :=
      (hasDerivAt_id s).mul (hasDerivAt_id s)
    convert h using 1
    · ext r; ring
    · ring
  have hpow3 (s : ℝ) : HasDerivAt (fun r : ℝ => r ^ 3) (3 * s ^ 2) s := by
    have h : HasDerivAt (fun r : ℝ => r * (r ^ 2)) (1 * s ^ 2 + s * (2 * s)) s :=
      (hasDerivAt_id s).mul (hpow2 s)
    convert h using 1
    · ext r; ring
    · ring
  have hmono : MonotoneOn (fun t : ℝ => Real.sin t - (t - t ^ 3 / 6)) (Set.Icc 0 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact (Real.continuous_sin.sub
        (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
    · intro t _
      have hd : HasDerivAt (fun s : ℝ => Real.sin s - (s - s ^ 3 / 6))
          (Real.cos t - (1 - t ^ 2 / 2)) t := by
        have h1 := Real.hasDerivAt_sin t
        have h2 := (hasDerivAt_id t).sub ((hpow3 t).div_const 6)
        exact (h1.sub h2).congr_deriv (by ring)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun s : ℝ => Real.sin s - (s - s ^ 3 / 6))
          (Real.cos t - (1 - t ^ 2 / 2)) t := by
        have h1 := Real.hasDerivAt_sin t
        have h2 := (hasDerivAt_id t).sub ((hpow3 t).div_const 6)
        exact (h1.sub h2).congr_deriv (by ring)
      rw [hd.deriv]
      -- `1 - t^2 / 2 ≤ cos t` for all `t ≥ 0`.
      have hcos : 1 - t ^ 2 / 2 ≤ Real.cos t := by
        have hm2 : MonotoneOn (fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2)) (Set.Icc 0 2) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
          · exact (Real.continuous_cos.sub
              (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
          · intro s _
            have hd2 : HasDerivAt (fun r : ℝ => Real.cos r - (1 - r ^ 2 / 2)) (s -
              Real.sin s) s := by
              have h1 := Real.hasDerivAt_cos s
              have h2 := (hasDerivAt_const s (1 : ℝ)).sub ((hpow2 s).div_const 2)
              convert h1.sub h2 using 1
              ring
            exact hd2.differentiableAt.differentiableWithinAt
          · intro s hs
            rw [interior_Icc] at hs
            have hd2 : HasDerivAt (fun r : ℝ => Real.cos r - (1 - r ^ 2 / 2)) (s -
              Real.sin s) s := by
              have h1 := Real.hasDerivAt_cos s
              have h2 := (hasDerivAt_const s (1 : ℝ)).sub ((hpow2 s).div_const 2)
              convert h1.sub h2 using 1
              ring
            rw [hd2.deriv]
            linarith [Real.sin_le hs.1.le]
        have h0 := hm2 ⟨le_rfl, by norm_num⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
        simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_div, sub_zero, sub_self] at h0
        linarith
      linarith
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self] at h0
  linarith

/-- Symmetry of `avgSinSq`: replacing `θ` by `π / 2 - θ` reflects the probability about `1`. -/
theorem avgSinSq_pi_div_two_sub (m : ℕ) (θ : ℝ) (hm : 0 < m) :
    avgSinSq m (π / 2 - θ) = 1 - avgSinSq m θ := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold avgSinSq
  have hterm (j : ℕ) :
      Real.sin ((2 * (j : ℝ) + 1) * (π / 2 - θ)) ^ 2 = 1 - Real.sin ((2 * j + 1) * θ) ^ 2 := by
    have harg : (2 * (j : ℝ) + 1) * (π / 2 - θ) = (j * π + π / 2) - (2 * j + 1) * θ := by ring
    rw [harg, Real.sin_sub]
    have hs : Real.sin ((j : ℝ) * π + π / 2) = Real.cos ((j : ℝ) * π) := by
      rw [Real.sin_add_pi_div_two]
    have hc : Real.cos ((j : ℝ) * π + π / 2) = -Real.sin ((j : ℝ) * π) := by
      rw [Real.cos_add_pi_div_two]
    have hneg1sq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [hs, hc, Real.sin_nat_mul_pi, neg_zero, zero_mul, sub_zero, mul_pow,
      Real.cos_nat_mul_pi, hneg1sq, one_mul]
    linarith [Real.sin_sq_add_cos_sq ((2 * (j : ℝ) + 1) * θ)]
  simp only [hterm, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, sub_div,
    div_self hm']

/-- Universal lower bound for the upper regime `π / 4 ≤ θ ≤ π / 2` and `m ≥ 10`:
`avgSinSq m θ ≥ 32 / 100`. This is shared between Observation 3.1 and Amplitude Amplification. -/
theorem avgSinSq_ge_of_ge_pi_div_four {m : ℕ} (hm : 10 ≤ m) {θ : ℝ}
    (hθ1 : π / 4 ≤ θ) (hθ2 : θ ≤ π / 2) :
    (32 / 100 : ℝ) ≤ avgSinSq m θ := by
  have hm_pos : 0 < m := by omega
  have hm' : (10 : ℝ) ≤ m := by exact_mod_cast hm
  rcases eq_or_lt_of_le hθ2 with rfl | hlt
  · have hone (j : ℕ) : Real.sin ((2 * (j : ℝ) + 1) * (π / 2)) ^ 2 = 1 := by
      have hneg1sq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      rw [show (2 * (j : ℝ) + 1) * (π / 2) = j * π + π / 2 by ring, Real.sin_add_pi_div_two,
        Real.cos_nat_mul_pi, hneg1sq]
    unfold avgSinSq
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    simp only [hone, sum_const, card_range, nsmul_eq_mul, mul_one, div_self hm_ne]
    norm_num
  · set φ := π / 2 - θ with hφ_def
    have hφ0 : 0 < φ := by linarith
    have hφ4 : φ ≤ π / 4 := by linarith
    have h2φ0 : 0 < 2 * φ := by linarith
    have h2φpi : 2 * φ ≤ π / 2 := by linarith
    have hsin2φ : 0 < Real.sin (2 * φ) := Real.sin_pos_of_pos_of_lt_pi h2φ0 (by linarith)
    have hsym : avgSinSq m θ = 1 - avgSinSq m φ := by
      have h1 := avgSinSq_pi_div_two_sub m φ hm_pos
      rw [show π / 2 - φ = θ by linarith] at h1
      exact h1
    have hclosed : avgSinSq m φ = 1 / 2 - Real.sin (4 * m * φ) / (4 * m * Real.sin (2 * φ)) :=
      sum_sin_sq_div φ hm_pos hsin2φ.ne'
    rw [hsym, hclosed]
    have hpi_gt : (3.1415 : ℝ) < π := Real.pi_gt_d4
    have hpi_lt : π < 3.1416 := Real.pi_lt_d4
    by_cases h1 : 4 * (m : ℝ) * φ ≤ π
    · have hsin_nn : 0 ≤ Real.sin (4 * m * φ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) h1
      have hdiv_nn : 0 ≤ Real.sin (4 * m * φ) / (4 * m * Real.sin (2 * φ)) :=
        div_nonneg hsin_nn (by positivity)
      linarith
    · push Not at h1
      by_cases h2 : 4 * (m : ℝ) * φ ≤ 2 * π
      · -- `π < 4 m φ ≤ 2 π`, so `2 φ ≤ π / m ≤ π / 10 < 1 / 3`.
        have h2φ_small : 2 * φ ≤ 1 / 3 := by
          have : 2 * φ * (2 * m) ≤ 2 * π := by linarith
          nlinarith
        have hsin_lb : (9 / 10 : ℝ) * (2 * φ) ≤ Real.sin (2 * φ) := by
          have hsub := sub_cube_div_six_le_sin h2φ0.le (by linarith)
          nlinarith [sq_nonneg (2 * φ)]
        have hden : (56 / 10 : ℝ) ≤ 4 * (m : ℝ) * Real.sin (2 * φ) := by
          have hmul : (9 / 5 : ℝ) * (4 * (m : ℝ) * φ) ≤ 4 * (m : ℝ) * Real.sin (2 * φ) := by
            nlinarith
          linarith
        have hneg1 : -1 ≤ Real.sin (4 * m * φ) := Real.neg_one_le_sin _
        have hdiv : -(1 / (56 / 10 : ℝ)) ≤ Real.sin (4 * m * φ) / (4 * m * Real.sin (2 * φ)) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        linarith
      · push Not at h2
        -- `4 m φ > 2 π` and `2 φ ≤ π / 2`, so `sin(2 φ) ≥ (2 / π) (2 φ)`.
        have hsin_lb : (2 / π) * (2 * φ) ≤ Real.sin (2 * φ) := by
          have := Real.mul_le_sin h2φ0.le h2φpi
          linarith
        have hden : (8 : ℝ) ≤ 4 * (m : ℝ) * Real.sin (2 * φ) := by
          have hmul : (4 / π) * (4 * (m : ℝ) * φ) ≤ 4 * (m : ℝ) * Real.sin (2 * φ) := by
            have : (4 / π) * (4 * (m : ℝ) * φ) = 4 * (m : ℝ) * ((2 / π) * (2 * φ)) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hsin_lb (by positivity)
          have hgt8 : (8 : ℝ) < (4 / π) * (4 * (m : ℝ) * φ) := by
            have : (8 : ℝ) = (4 / π) * (2 * π) := by field_simp; ring
            rw [this]
            exact mul_lt_mul_of_pos_left h2 (by positivity)
          linarith
        have hneg1 : -1 ≤ Real.sin (4 * m * φ) := Real.neg_one_le_sin _
        have hdiv : -(1 / 8 : ℝ) ≤ Real.sin (4 * m * φ) / (4 * m * Real.sin (2 * φ)) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        linarith

/-- Upper bound for the low regime `t ≤ β` when `600 * β ≤ α` and
`m = ⌊(13 / 25) √(α / β)⌋₊`: `avgSinSq m (searchAngle α t) ≤ 30 / 100`. -/
theorem avgSinSq_le_of_le_beta {α t : ℕ} {β : ℝ} (hβ : 0 < β) (hαβ : 600 * β ≤ α)
    (ht : (t : ℝ) ≤ β) :
    avgSinSq ⌊(13 / 25 : ℝ) * Real.sqrt ((α : ℝ) / β)⌋₊ (searchAngle α t) ≤ 30 / 100 := by
  have hα_pos : (0 : ℝ) < α := by linarith
  set m := ⌊(13 / 25 : ℝ) * Real.sqrt ((α : ℝ) / β)⌋₊ with hm_def
  have hsqrt_ge : (24 : ℝ) ≤ Real.sqrt ((α : ℝ) / β) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    rw [le_div_iff₀ hβ]
    linarith
  have hm_ge12 : 12 ≤ m := by
    rw [hm_def, Nat.le_floor_iff (by positivity)]
    linarith
  have hm_pos : 0 < m := by omega
  have hm_le : (m : ℝ) ≤ (13 / 25 : ℝ) * Real.sqrt ((α : ℝ) / β) := Nat.floor_le (by positivity)
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp only [avgSinSq, searchAngle_zero, mul_zero, Real.sin_zero, zero_pow two_ne_zero,
      sum_const_zero, zero_div]
    norm_num
  · set θ := searchAngle α t with hθ_def
    have ht_lt : t < α := by
      have : (t : ℝ) < α := by linarith
      exact_mod_cast this
    have ht_div_le : (t : ℝ) / α ≤ 1 / 600 := by
      rw [div_le_div_iff₀ hα_pos (by norm_num)]
      linarith
    have hsinθ : Real.sin θ = Real.sqrt ((t : ℝ) / α) := sin_searchAngle ht_lt.le
    have hcosθ : Real.cos θ = Real.sqrt (1 - (t : ℝ) / α) := cos_searchAngle t
    have hcos_ge : (99 / 100 : ℝ) ≤ Real.cos θ := by
      rw [hcosθ, Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    have hθ_pos : 0 < θ := by
      rw [hθ_def, searchAngle, Real.arcsin_pos]
      exact Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr ht_pos) hα_pos)
    have hθ_lt_half : θ < π / 2 := by
      rw [hθ_def, searchAngle]
      refine Real.arcsin_lt_pi_div_two.mpr ?_
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hθ_le : θ ≤ (100 / 99 : ℝ) * Real.sqrt (β / α) := by
      have h1 : θ * (99 / 100 : ℝ) ≤ Real.sin θ := by
        calc θ * (99 / 100 : ℝ) ≤ θ * Real.cos θ := mul_le_mul_of_nonneg_left hcos_ge hθ_pos.le
          _ ≤ Real.sin θ := mul_cos_le_sin hθ_pos.le hθ_lt_half.le
      have h2 : Real.sin θ ≤ Real.sqrt (β / α) := by
        rw [hsinθ]
        exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ht hα_pos.le)
      linarith
    have hsqrt_prod : Real.sqrt ((α : ℝ) / β) * Real.sqrt (β / α) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have : ((α : ℝ) / β) * (β / α) = 1 := by field_simp
      rw [this, Real.sqrt_one]
    set w := 4 * (m : ℝ) * θ with hw_def
    have hw_pos : 0 < w := by positivity
    have hw_le : w ≤ 211 / 100 := by
      calc w = 4 * (m : ℝ) * θ := rfl
        _ ≤ 4 * ((13 / 25 : ℝ) * Real.sqrt ((α : ℝ) / β)) * ((100 / 99 : ℝ) * Real.sqrt (β / α))
          := by
            gcongr
        _ = (208 / 99 : ℝ) * (Real.sqrt ((α : ℝ) / β) * Real.sqrt (β / α)) := by ring
        _ = 208 / 99 := by rw [hsqrt_prod, mul_one]
        _ ≤ 211 / 100 := by norm_num
    have hpi_gt : (3.1415 : ℝ) < π := Real.pi_gt_d4
    have hw_lt_pi : w < π := by linarith
    have h2θ_lt_pi : 2 * θ < π := by
      have hm12' : (12 : ℝ) ≤ m := by exact_mod_cast hm_ge12
      nlinarith
    have hsin2θ_pos : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h2θ_lt_pi
    have hsin2θ_le : Real.sin (2 * θ) ≤ 2 * θ := Real.sin_le (by linarith)
    have hclosed : avgSinSq m θ = 1 / 2 - Real.sin w / (4 * m * Real.sin (2 * θ)) :=
      sum_sin_sq_div θ hm_pos hsin2θ_pos.ne'
    have hsinw_pos : 0 ≤ Real.sin w := Real.sin_nonneg_of_nonneg_of_le_pi hw_pos.le hw_lt_pi.le
    have hstep1 : Real.sin w / (2 * w) ≤ Real.sin w / (4 * m * Real.sin (2 * θ)) := by
      refine div_le_div_of_nonneg_left hsinw_pos (by positivity) ?_
      rw [hw_def]
      nlinarith
    have hstep2 : Real.sin (211 / 100 : ℝ) / (211 / 100 : ℝ) ≤ Real.sin w / w :=
      sin_div_antitone ⟨hw_pos, hw_lt_pi.le⟩ ⟨by norm_num, by linarith⟩ hw_le
    have hsin211 : (844 / 1000 : ℝ) ≤ Real.sin (211 / 100 : ℝ) := by
      rw [← Real.sin_pi_sub]
      set u := π - 211 / 100 with hu_def
      have hu_lo : (10315 / 10000 : ℝ) ≤ u := by linarith
      have hu_hi : u ≤ 104 / 100 := by linarith [Real.pi_lt_d4]
      have hcub := sub_cube_div_six_le_sin (by linarith) (by linarith) (u := u)
      -- `u - u^3 / 6` is increasing on `[0, 1.05]`, and at `1.0315` it exceeds `0.844`.
      have hpoly : (844 / 1000 : ℝ) ≤ u - u ^ 3 / 6 := by
        have h1 : u ^ 3 ≤ (104 / 100 : ℝ) ^ 3 := by
          exact pow_le_pow_left₀ (by linarith) hu_hi 3
        linarith
      linarith
    have hdiv_ge : (4 / 10 : ℝ) ≤ Real.sin w / w := by
      have : (4 / 10 : ℝ) ≤ Real.sin (211 / 100 : ℝ) / (211 / 100 : ℝ) := by
        rw [le_div_iff₀ (by norm_num)]
        linarith
      linarith
    have hdiv2 : (2 / 10 : ℝ) ≤ Real.sin w / (2 * w) := by
      rw [show Real.sin w / (2 * w) = (Real.sin w / w) / 2 by ring]
      linarith
    linarith

/-- Lower bound for the high regime `(3 / 2) * β ≤ t ≤ α` when `600 * β ≤ α` and
`m = ⌊(13 / 25) √(α / β)⌋₊`: `32 / 100 ≤ avgSinSq m (searchAngle α t)`. -/
theorem avgSinSq_ge_of_ge_three_halves_beta {α t : ℕ} {β : ℝ} (hβ : 0 < β) (hαβ : 600 * β ≤ α)
    (ht_lo : (3 / 2 : ℝ) * β ≤ t) (ht_hi : t ≤ α) :
    (32 / 100 : ℝ) ≤ avgSinSq ⌊(13 / 25 : ℝ) * Real.sqrt ((α : ℝ) / β)⌋₊ (searchAngle α t) := by
  have hα_pos : (0 : ℝ) < α := by linarith
  set m := ⌊(13 / 25 : ℝ) * Real.sqrt ((α : ℝ) / β)⌋₊ with hm_def
  have hsqrt_ge : (24 : ℝ) ≤ Real.sqrt ((α : ℝ) / β) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    rw [le_div_iff₀ hβ]
    linarith
  have hm_ge12 : 12 ≤ m := by
    rw [hm_def, Nat.le_floor_iff (by positivity)]
    linarith
  have hm_pos : 0 < m := by omega
  have hm_ge : (12 / 25 : ℝ) * Real.sqrt ((α : ℝ) / β) ≤ m := by
    have hlt : (13 / 25 : ℝ) * Real.sqrt ((α : ℝ) / β) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm12' : (12 : ℝ) ≤ m := by exact_mod_cast hm_ge12
    linarith
  set θ := searchAngle α t with hθ_def
  have hθ_pos : 0 < θ := by
    rw [hθ_def, searchAngle, Real.arcsin_pos]
    exact Real.sqrt_pos.mpr (div_pos (by linarith) hα_pos)
  have hθ_le_half : θ ≤ π / 2 := Real.arcsin_le_pi_div_two _
  by_cases hhigh : π / 4 ≤ θ
  · exact avgSinSq_ge_of_ge_pi_div_four (by omega) hhigh hθ_le_half
  · push Not at hhigh
    have hsinθ : Real.sin θ = Real.sqrt ((t : ℝ) / α) := sin_searchAngle ht_hi
    have hθ_ge_sin : Real.sqrt ((t : ℝ) / α) ≤ θ := by
      rw [← hsinθ]
      exact Real.sin_le hθ_pos.le
    have hθ_ge : Real.sqrt ((3 / 2 : ℝ) * (β / α)) ≤ θ := by
      refine le_trans (Real.sqrt_le_sqrt ?_) hθ_ge_sin
      rw [show (3 / 2 : ℝ) * (β / α) = ((3 / 2 : ℝ) * β) / α by ring]
      exact div_le_div_of_nonneg_right ht_lo hα_pos.le
    have hsqrt_prod : Real.sqrt ((α : ℝ) / β) * Real.sqrt ((3 / 2 : ℝ) * (β / α)) =
        Real.sqrt (3 / 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    set w := 4 * (m : ℝ) * θ with hw_def
    have hw_ge : (235 / 100 : ℝ) ≤ w := by
      have h1 : (48 / 25 : ℝ) * Real.sqrt (3 / 2) ≤ w := by
        calc (48 / 25 : ℝ) * Real.sqrt (3 / 2)
            = 4 * ((12 / 25 : ℝ) * Real.sqrt ((α : ℝ) / β)) *
                Real.sqrt ((3 / 2 : ℝ) * (β / α)) := by
                rw [show 4 * ((12 / 25 : ℝ) * Real.sqrt ((α : ℝ) / β)) *
                    Real.sqrt ((3 / 2 : ℝ) * (β / α)) =
                    (48 / 25 : ℝ) * (Real.sqrt ((α : ℝ) / β) *
                    Real.sqrt ((3 / 2 : ℝ) * (β / α))) by ring, hsqrt_prod]
          _ ≤ 4 * (m : ℝ) * θ := by gcongr
      have h2 : (235 / 100 : ℝ) ≤ (48 / 25 : ℝ) * Real.sqrt (3 / 2) := by
        rw [← sq_le_sq₀ (by norm_num) (by positivity), mul_pow,
          Real.sq_sqrt (by norm_num)]
        norm_num
      linarith
    have h2θ_pos : 0 < 2 * θ := by linarith
    have h2θ_lt_half : 2 * θ < π / 2 := by linarith
    have hsin2θ_pos : 0 < Real.sin (2 * θ) :=
      Real.sin_pos_of_pos_of_lt_pi h2θ_pos (by linarith)
    have hclosed : avgSinSq m θ = 1 / 2 - Real.sin w / (4 * m * Real.sin (2 * θ)) :=
      sum_sin_sq_div θ hm_pos hsin2θ_pos.ne'
    rw [hclosed]
    have hpi_gt : (3.1415 : ℝ) < π := Real.pi_gt_d4
    have hpi_lt : π < 3.1416 := Real.pi_lt_d4
    by_cases hw1 : w ≤ π
    · -- `2.35 ≤ w ≤ π`, and `2 θ = w / (2 m) ≤ π / 24 < 1 / 7`.
      have hm12' : (12 : ℝ) ≤ m := by exact_mod_cast hm_ge12
      have h2θ_small : 2 * θ ≤ 1 / 7 := by nlinarith
      have hsin2θ_lb : (99 / 100 : ℝ) * (2 * θ) ≤ Real.sin (2 * θ) := by
        have hsub := sub_cube_div_six_le_sin h2θ_pos.le (by linarith)
        nlinarith [sq_nonneg (2 * θ)]
      have hden : (465 / 100 : ℝ) ≤ 4 * (m : ℝ) * Real.sin (2 * θ) := by
        have hmul : (99 / 50 : ℝ) * w ≤ 4 * (m : ℝ) * Real.sin (2 * θ) := by
          rw [hw_def]; nlinarith
        linarith
      have hsinw_le : Real.sin w ≤ 80 / 100 := by
        rw [← Real.sin_pi_sub]
        have hle := Real.sin_le (show 0 ≤ π - w by linarith)
        linarith
      have hdiv : Real.sin w / (4 * m * Real.sin (2 * θ)) ≤ 18 / 100 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    · push Not at hw1
      by_cases hw2 : w ≤ 2 * π
      · have hsinw_np : Real.sin w ≤ 0 := by
          have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := w - π) (by linarith) (by linarith)
          rw [Real.sin_sub_pi] at h
          linarith
        have hdiv : Real.sin w / (4 * m * Real.sin (2 * θ)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hsinw_np (by positivity)
        linarith
      · push Not at hw2
        have hsin2θ_lb : (2 / π) * (2 * θ) ≤ Real.sin (2 * θ) := by
          have := Real.mul_le_sin h2θ_pos.le h2θ_lt_half.le
          linarith
        have hden : (8 : ℝ) ≤ 4 * (m : ℝ) * Real.sin (2 * θ) := by
          have hmul : (4 / π) * w ≤ 4 * (m : ℝ) * Real.sin (2 * θ) := by
            have : (4 / π) * w = 4 * (m : ℝ) * ((2 / π) * (2 * θ)) := by rw [hw_def]; ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hsin2θ_lb (by positivity)
          have hgt8 : (8 : ℝ) < (4 / π) * w := by
            have : (8 : ℝ) = (4 / π) * (2 * π) := by field_simp; ring
            rw [this]
            exact mul_lt_mul_of_pos_left hw2 (by positivity)
          linarith
        have hdiv : Real.sin w / (4 * m * Real.sin (2 * θ)) ≤ 1 / 8 := by
          rw [div_le_iff₀ (by positivity)]
          linarith [Real.sin_le_one w]
        linarith

end TrigSeparation

/-! ### Independent Repetition in `Cslib.Quantum.run` -/

section IndependentRepetition

variable {N : ℕ} {W : Type*}

/-- Swap the active `(index, ctrl, work)` register with slot `r` in a `Fin R`-indexed array of
saved `QueryBasis N W` registers. This involution generalizes `Cslib.Quantum.swapCopy`. -/
@[expose] def swapSlot {R : ℕ} (r : Fin R) :
    Equiv.Perm (Fin N × Bool × (W × (Fin R → QueryBasis N W))) where
  toFun := fun (i, b, w, slots) =>
    ((slots r).index, (slots r).ctrl, (slots r).work, Function.update slots r ⟨i, b, w⟩)
  invFun := fun (i, b, w, slots) =>
    ((slots r).index, (slots r).ctrl, (slots r).work, Function.update slots r ⟨i, b, w⟩)
  left_inv := by
    rintro ⟨i, b, w, slots⟩
    ext <;> simp
  right_inv := by
    rintro ⟨i, b, w, slots⟩
    ext <;> simp

@[simp] theorem swapSlot_symm {R : ℕ} (r : Fin R) :
    (swapSlot (N := N) (W := W) r).symm = swapSlot r := rfl

@[simp] theorem swapSlot_apply {R : ℕ} (r : Fin R) (i : Fin N) (b : Bool) (w : W)
    (slots : Fin R → QueryBasis N W) :
    swapSlot r (i, b, w, slots) =
      ((slots r).index, (slots r).ctrl, (slots r).work, Function.update slots r ⟨i, b, w⟩) := rfl

/-- Splitting a run with a prefix congruence condition on `V`. -/
private theorem run_add_congr [Fintype W] {U V : ℕ → State N W →ₗᵢ[ℂ] State N W} {T₀ s : ℕ}
    (h0 : V 0 = LinearIsometry.id)
    (hV : ∀ r < s, V (r + 1) = U (T₀ + r + 1)) (ψ₀ : State N W) (x : Fin N → Bool) :
    run U ψ₀ x (T₀ + s) = run V (run U ψ₀ x T₀) x s := by
  induction s with
  | zero => simp [run, h0]
  | succ s ih =>
    rw [← Nat.add_assoc, run, run, hV s (Nat.lt_succ_self s),
      ih (fun r hr => hV r (Nat.lt_succ_of_lt hr))]

variable [Fintype W] [DecidableEq W]

/-- Intermediate product state after `k` completed independent runs of an algorithm with initial
state `ψ₀` and final state `F`: the active register holds a fixed dummy state `q₀`, slots `< k`
hold `F`, and slots `≥ k` hold `ψ₀`. -/
noncomputable def stageState (ψ₀ F : State N W) (q₀ : QueryBasis N W) (R k : ℕ) :
    State N (W × (Fin R → QueryBasis N W)) :=
  WithLp.toLp 2 fun (i, b, w, slots) =>
    if (⟨i, b, w⟩ : QueryBasis N W) = q₀ then
      ∏ r : Fin R, if r.1 < k then F.ofLp (QueryBasis.equiv (slots r))
        else ψ₀.ofLp (QueryBasis.equiv (slots r))
    else 0

/-- Initial state for `R` independent runs: `stageState ψ₀ ψ₀ q₀ R 0`. -/
noncomputable def repeatBoolInit (ψ₀ : State N W) (q₀ : QueryBasis N W) (R : ℕ) :
    State N (W × (Fin R → QueryBasis N W)) :=
  stageState ψ₀ ψ₀ q₀ R 0

theorem norm_repeatBoolInit {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (q₀ : QueryBasis N W) (R : ℕ) :
    ‖repeatBoolInit ψ₀ q₀ R‖ = 1 := by
  have hsq : ‖repeatBoolInit ψ₀ q₀ R‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    let e : (Fin N × Bool × (W × (Fin R → QueryBasis N W))) ≃
        QueryBasis N W × (Fin R → QueryBasis N W) :=
      { toFun := fun (i, b, w, slots) => (⟨i, b, w⟩, slots)
        invFun := fun (q, slots) => (q.index, q.ctrl, q.work, slots)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
    rw [Fintype.sum_equiv e _ (fun p =>
        ‖if p.1 = q₀ then ∏ r : Fin R, ψ₀.ofLp (QueryBasis.equiv (p.2 r)) else 0‖ ^ 2)
      (fun ⟨_, _, _, _⟩ => by simp [repeatBoolInit, stageState, e])]
    rw [Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single q₀ (fun q hq => by simp [hq])]
    simp only [↓reduceIte, norm_prod, ← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun (_ : Fin R) (q : QueryBasis N W) =>
      ‖ψ₀.ofLp (QueryBasis.equiv q)‖ ^ 2)]
    have hnorm1 : ∑ q : QueryBasis N W, ‖ψ₀.ofLp (QueryBasis.equiv q)‖ ^ 2 = 1 := by
      rw [Fintype.sum_equiv QueryBasis.equiv _ (fun p => ‖ψ₀.ofLp p‖ ^ 2) (fun _ => rfl),
        ← EuclideanSpace.norm_sq_eq, hψ₀, one_pow]
    rw [hnorm1, prod_const_one]
  nlinarith [norm_nonneg (repeatBoolInit ψ₀ q₀ R)]

/-- The isometries of `R` independent sequential runs of a `T`-query (`T ≥ 1`) Boolean algorithm
`U`, making `R * T` queries total. -/
noncomputable def repeatBoolAlg (T : ℕ) (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (R : ℕ) :
    ℕ → State N (W × (Fin R → QueryBasis N W)) →ₗᵢ[ℂ] State N (W × (Fin R → QueryBasis N W)) :=
  fun t =>
    if hR : 0 < R then
      if t = 0 then
        (controlled fun _ => U 0).comp (permute (swapSlot ⟨0, hR⟩)).toLinearIsometry
      else if t < R * T then
        if t % T = 0 then
          let k := t / T
          if hk : 0 < k ∧ k < R then
            (controlled fun _ => U 0).comp
              ((permute (swapSlot ⟨k, hk.2⟩)).toLinearIsometry.comp
                ((permute (swapSlot ⟨k - 1, by omega⟩)).toLinearIsometry.comp
                  (controlled fun _ => U T)))
          else LinearIsometry.id
        else
          controlled fun _ => U (t % T)
      else if t = R * T then
        (permute (swapSlot ⟨R - 1, by omega⟩)).toLinearIsometry.comp (controlled fun _ => U T)
      else LinearIsometry.id
    else LinearIsometry.id

/-- One round of `repeatBoolAlg` transforms `startRound k (stageState k)` into
`stageState (k + 1)` after `T` queries. -/
private theorem run_repeatBoolAlg_round {T R : ℕ} (hT : 1 ≤ T)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W) (q₀ : QueryBasis N W)
    (x : Fin N → Bool) (k : Fin R) :
    let F := run U ψ₀ x T
    let startK := (controlled fun _ : Fin R → QueryBasis N W => U 0)
      (permute (swapSlot k) (stageState ψ₀ F q₀ R k.1))
    let V : ℕ → State N (W × (Fin R → QueryBasis N W)) →ₗᵢ[ℂ]
        State N (W × (Fin R → QueryBasis N W)) := fun r =>
      if r = 0 then LinearIsometry.id
      else if r < T then controlled fun _ => U r
      else (permute (swapSlot k)).toLinearIsometry.comp (controlled fun _ => U T)
    run V startK x T = stageState ψ₀ F q₀ R (k.1 + 1) := by
  intro F startK V
  let W_ctrl : ℕ → State N (W × (Fin R → QueryBasis N W)) →ₗᵢ[ℂ]
      State N (W × (Fin R → QueryBasis N W)) := fun r =>
    if r = 0 then LinearIsometry.id else controlled fun _ => U r
  have hpre : run V startK x T = permute (swapSlot k) (run W_ctrl startK x T) := by
    cases T with
    | zero => omega
    | succ T' =>
      rw [run, run]
      have hcongr : run V startK x T' = run W_ctrl startK x T' := by
        refine run_congr (fun s hs => ?_) startK x
        by_cases hs0 : s = 0
        · simp [V, W_ctrl, hs0]
        · simp [V, W_ctrl, hs0, show ¬ T' < s by omega]
      rw [hcongr]
      simp [V, W_ctrl]
  have hslice_swap (slots : Fin R → QueryBasis N W) :
      slice slots (permute (swapSlot k) (stageState ψ₀ F q₀ R k.1)) =
        (if slots k = q₀ then
          ∏ r ∈ univ.erase k,
            if r.1 < k.1 then F.ofLp (QueryBasis.equiv (slots r))
            else ψ₀.ofLp (QueryBasis.equiv (slots r))
        else 0) • ψ₀ := by
    ext ⟨i, b, w⟩
    simp only [slice_apply, permute_apply, swapSlot_symm, swapSlot_apply, stageState,
      PiLp.smul_apply, smul_eq_mul]
    change (if slots k = q₀ then
      ∏ r : Fin R,
        if r.1 < k.1 then F.ofLp (QueryBasis.equiv (Function.update slots k ⟨i, b, w⟩ r))
        else ψ₀.ofLp (QueryBasis.equiv (Function.update slots k ⟨i, b, w⟩ r))
      else 0) = _
    split_ifs with hq
    · have hprod := mul_prod_erase univ
        (fun r : Fin R =>
          if r.1 < k.1 then F.ofLp (QueryBasis.equiv (Function.update slots k ⟨i, b, w⟩ r))
          else ψ₀.ofLp (QueryBasis.equiv (Function.update slots k ⟨i, b, w⟩ r)))
        (mem_univ k)
      rw [← hprod]
      simp only [lt_self_iff_false, ↓reduceIte, Function.update_self, QueryBasis.equiv_apply]
      rw [mul_comm]
      congr 1
      refine prod_congr rfl fun r hr => ?_
      rw [Function.update_of_ne (mem_erase.mp hr).1]
    · simp
  have hslice_start (slots : Fin R → QueryBasis N W) :
      slice slots startK =
        (if slots k = q₀ then
          ∏ r ∈ univ.erase k,
            if r.1 < k.1 then F.ofLp (QueryBasis.equiv (slots r))
            else ψ₀.ofLp (QueryBasis.equiv (slots r))
        else 0) • U 0 ψ₀ := by
    dsimp only [startK]
    rw [slice_controlled, hslice_swap, map_smul]
  have hU_from_zero : run (fun r => if r = 0 then LinearIsometry.id else U r) (U 0 ψ₀) x T = F := by
    simpa [run] using (run_add (U := U) (T := 0) (by simp) (fun _ => by simp) ψ₀ x T).symm
  have hslice_run (slots : Fin R → QueryBasis N W) :
      slice slots (run W_ctrl startK x T) =
        (if slots k = q₀ then
          ∏ r ∈ univ.erase k,
            if r.1 < k.1 then F.ofLp (QueryBasis.equiv (slots r))
            else ψ₀.ofLp (QueryBasis.equiv (slots r))
        else 0) • F := by
    have hW_eq : W_ctrl = fun r => controlled fun _ : Fin R → QueryBasis N W =>
        if r = 0 then LinearIsometry.id else U r := by
      funext r
      by_cases hr : r = 0
      · simp [W_ctrl, hr]
      · simp [W_ctrl, hr]
    rw [hW_eq, slice_run, hslice_start, run_smul, hU_from_zero]
  rw [hpre]
  ext ⟨i, b, w, slots⟩
  simp only [permute_apply, swapSlot_symm, swapSlot_apply, stageState]
  have hcoord := congrArg (fun φ => φ.ofLp ((slots k).index, (slots k).ctrl, (slots k).work))
    (hslice_run (Function.update slots k ⟨i, b, w⟩))
  simp only [slice_apply, PiLp.smul_apply, smul_eq_mul, Function.update_self] at hcoord
  rw [hcoord]
  split_ifs with hq
  · have hprod := mul_prod_erase univ
      (fun r : Fin R =>
        if r.1 < k.1 + 1 then F.ofLp (QueryBasis.equiv (slots r))
        else ψ₀.ofLp (QueryBasis.equiv (slots r)))
      (mem_univ k)
    rw [← hprod, mul_comm]
    simp only [Nat.lt_add_one, ↓reduceIte, QueryBasis.equiv_apply]
    congr 1
    refine prod_congr rfl fun r hr => ?_
    have hne : r ≠ k := (mem_erase.mp hr).1
    rw [Function.update_of_ne hne]
    have hlt_iff : r.1 < k.1 ↔ r.1 < k.1 + 1 := by
      have : r.1 ≠ k.1 := fun h => hne (Fin.ext h)
      omega
    simp [hlt_iff]
  · simp

/-- Exact final state of `repeatBoolAlg` after `R * T` queries: every slot `r : Fin R` holds an
independent copy of `run U ψ₀ x T`. -/
theorem run_repeatBoolAlg {T R : ℕ} (hT : 1 ≤ T) (U : ℕ → State N W →ₗᵢ[ℂ] State N W)
    (ψ₀ : State N W) (q₀ : QueryBasis N W) (x : Fin N → Bool) :
    run (repeatBoolAlg T U R) (repeatBoolInit ψ₀ q₀ R) x (R * T) =
      stageState ψ₀ (run U ψ₀ x T) q₀ R R := by
  set F := run U ψ₀ x T
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [repeatBoolAlg, repeatBoolInit, run, stageState]
  · cases T with
    | zero => omega
    | succ T' =>
      set T := T' + 1 with hT_eq
      -- Helper: for any `k < R`, the `T'` interior steps of round `k` match `V`.
      have hmid_step (k : Fin R) :
          let V : ℕ → State N (W × (Fin R → QueryBasis N W)) →ₗᵢ[ℂ]
              State N (W × (Fin R → QueryBasis N W)) := fun r =>
            if r = 0 then LinearIsometry.id
            else if r < T then controlled fun _ => U r
            else (permute (swapSlot k)).toLinearIsometry.comp (controlled fun _ => U T)
          run (repeatBoolAlg T U R) (repeatBoolInit ψ₀ q₀ R) x (k.1 * T + T') =
            run V (run (repeatBoolAlg T U R) (repeatBoolInit ψ₀ q₀ R) x (k.1 * T)) x T' := by
        intro V
        refine run_add_congr (by simp [V]) (fun r hr => ?_) _ _
        have hlt_RT : k.1 * T + r + 1 < R * T := by
          have hk1 : (k.1 + 1) * T ≤ R * T := Nat.mul_le_mul_right T (Nat.succ_le_of_lt k.2)
          have : (k.1 + 1) * T = k.1 * T + T := by ring
          omega
        have hmod : (k.1 * T + r + 1) % T = r + 1 := by
          rw [show k.1 * T + r + 1 = (r + 1) + k.1 * T by ring, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        simp only [V, repeatBoolAlg, hR, ↓reduceDIte, show r + 1 ≠ 0 by omega,
          show r + 1 < T by omega, show k.1 * T + r + 1 ≠ 0 by omega, hlt_RT, hmod, ↓reduceIte]
      have hstep : ∀ k : ℕ, (hk : k < R) →
          run (repeatBoolAlg T U R) (repeatBoolInit ψ₀ q₀ R) x (k * T) =
            (controlled fun _ : Fin R → QueryBasis N W => U 0)
              (permute (swapSlot ⟨k, hk⟩) (stageState ψ₀ F q₀ R k)) := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hst : stageState ψ₀ ψ₀ q₀ R 0 = stageState ψ₀ F q₀ R 0 := by
            ext ⟨i, b, w, slots⟩; simp [stageState]
          simp [run, repeatBoolAlg, hR, repeatBoolInit, hst]
        | succ k ih =>
          intro hk
          have hk' : k < R := by omega
          have hidx : (k + 1) * T = (k * T + T') + 1 := by rw [hT_eq]; ring
          rw [hidx, run, hmid_step ⟨k, hk'⟩, ih hk']
          have hdiv : ((k + 1) * T) % T = 0 := Nat.mul_mod_left (k + 1) T
          have hquot : ((k + 1) * T) / T = k + 1 := Nat.mul_div_cancel (k + 1) (by omega)
          have hlt_RT : (k + 1) * T < R * T := Nat.mul_lt_mul_of_pos_right hk (by omega)
          have hne0 : (k + 1) * T ≠ 0 := by positivity
          have hU_at : repeatBoolAlg T U R ((k * T + T') + 1) =
              (controlled fun _ => U 0).comp
                ((permute (swapSlot ⟨k + 1, hk⟩)).toLinearIsometry.comp
                  ((permute (swapSlot ⟨k, hk'⟩)).toLinearIsometry.comp
                    (controlled fun _ => U T))) := by
            rw [← hidx]
            simp only [repeatBoolAlg, hR, ↓reduceDIte, hne0, ↓reduceIte, hlt_RT, hdiv, hquot,
              show 0 < k + 1 ∧ k + 1 < R from ⟨Nat.succ_pos k, hk⟩]
            rfl
          rw [hU_at]
          have hround := run_repeatBoolAlg_round (T := T) (by omega) U ψ₀ q₀ x ⟨k, hk'⟩
          dsimp only at hround
          rw [run] at hround
          have hV_T : (if T = 0 then LinearIsometry.id
              else if T < T then controlled fun _ => U T
              else (permute (swapSlot ⟨k, hk'⟩)).toLinearIsometry.comp
                (controlled fun _ => U T)) =
              (permute (swapSlot ⟨k, hk'⟩)).toLinearIsometry.comp (controlled fun _ => U T) := by
            simp [show T ≠ 0 by omega]
          rw [hV_T] at hround
          simp only [LinearIsometry.coe_comp, Function.comp_apply,
            LinearIsometryEquiv.coe_toLinearIsometry] at hround ⊢
          rw [hround]
      -- Final round `k = R - 1` → `R * T`.
      have hidx_end : R * T = ((R - 1) * T + T') + 1 := by
        have h1 : R * T = (R - 1 + 1) * T := by rw [Nat.sub_add_cancel hR]
        rw [h1, hT_eq]; ring
      have hlast_lt : R - 1 < R := Nat.sub_lt hR Nat.one_pos
      rw [hidx_end, run, hmid_step ⟨R - 1, hlast_lt⟩, hstep (R - 1) hlast_lt]
      have hU_end : repeatBoolAlg T U R (((R - 1) * T + T') + 1) =
          (permute (swapSlot ⟨R - 1, hlast_lt⟩)).toLinearIsometry.comp
            (controlled fun _ => U T) := by
        rw [← hidx_end]
        simp only [repeatBoolAlg, hR, ↓reduceDIte, show R * T ≠ 0 by positivity, ↓reduceIte,
          lt_irrefl]
      rw [hU_end]
      have hround := run_repeatBoolAlg_round (T := T) (R := R) (by omega) U ψ₀ q₀ x
        ⟨R - 1, hlast_lt⟩
      dsimp only at hround
      rw [run] at hround
      have hV_T : (if T = 0 then LinearIsometry.id
          else if T < T then controlled fun _ => U T
          else (permute (swapSlot ⟨R - 1, hlast_lt⟩)).toLinearIsometry.comp
            (controlled fun _ => U T)) =
          (permute (swapSlot ⟨R - 1, hlast_lt⟩)).toLinearIsometry.comp
            (controlled fun _ => U T) := by
        simp [show T ≠ 0 by omega]
      rw [hV_T] at hround
      rw [hround, Nat.sub_add_cancel hR]

/-- Exact Bernoulli product law for `repeatBoolAlg`: recording whether each of the `R` independent
runs landed in `S` produces bitstring `v : Fin R → Bool` with probability `bernoulliWeight a v`,
where `a = measureProb (run U ψ₀ x T) S`. -/
theorem measureProb_repeatBoolAlg_outcome {T R : ℕ} (hT : 1 ≤ T)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (q₀ : QueryBasis N W) (x : Fin N → Bool) (S : Finset (Fin N × Bool × W))
    (v : Fin R → Bool) :
    measureProb (run (repeatBoolAlg T U R) (repeatBoolInit ψ₀ q₀ R) x (R * T))
        (univ.filter fun (_, _, _, slots) =>
          (fun r : Fin R => decide (QueryBasis.equiv (slots r) ∈ S)) = v) =
      bernoulliWeight (measureProb (run U ψ₀ x T) S) v := by
  set F := run U ψ₀ x T
  have hF_norm : ‖F‖ = 1 := by rw [norm_run, hψ₀]
  have hF_sq : ∑ q : QueryBasis N W, ‖F.ofLp (QueryBasis.equiv q)‖ ^ 2 = 1 := by
    rw [Fintype.sum_equiv QueryBasis.equiv _ (fun p => ‖F.ofLp p‖ ^ 2) (fun _ => rfl),
      ← EuclideanSpace.norm_sq_eq, hF_norm, one_pow]
  have hS_true :
      ∑ q ∈ (univ : Finset (QueryBasis N W)).filter (fun q => decide (QueryBasis.equiv q ∈ S) =
        true),
          ‖F.ofLp (QueryBasis.equiv q)‖ ^ 2 = measureProb F S := by
    rw [measureProb, sum_filter]
    rw [Fintype.sum_equiv QueryBasis.equiv _ (fun p => if p ∈ S then ‖F.ofLp p‖ ^ 2 else 0)
      (fun q => by by_cases h : (q.index, q.ctrl, q.work) ∈ S <;> simp [h])]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have hS_false :
      ∑ q ∈ (univ : Finset (QueryBasis N W)).filter (fun q => decide (QueryBasis.equiv q ∈ S) =
        false),
          ‖F.ofLp (QueryBasis.equiv q)‖ ^ 2 = 1 - measureProb F S := by
    have hpart := sum_filter_add_sum_filter_not (s := (univ : Finset (QueryBasis N W)))
      (p := fun q => decide (QueryBasis.equiv q ∈ S) = true)
      (f := fun q => ‖F.ofLp (QueryBasis.equiv q)‖ ^ 2)
    have hnot : (univ : Finset (QueryBasis N W)).filter
        (fun q => ¬ decide (QueryBasis.equiv q ∈ S) = true) =
        univ.filter (fun q => decide (QueryBasis.equiv q ∈ S) = false) := by
      ext q; simp
    rw [hnot, hS_true, hF_sq] at hpart
    linarith
  rw [run_repeatBoolAlg hT U ψ₀ q₀ x, measureProb, sum_filter]
  let e : (Fin N × Bool × (W × (Fin R → QueryBasis N W))) ≃
      QueryBasis N W × (Fin R → QueryBasis N W) :=
    { toFun := fun (i, b, w, slots) => (⟨i, b, w⟩, slots)
      invFun := fun (q, slots) => (q.index, q.ctrl, q.work, slots)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
  rw [Fintype.sum_equiv e _
    (fun p => if (fun r : Fin R => decide (QueryBasis.equiv (p.2 r) ∈ S)) = v then
      ‖if p.1 = q₀ then ∏ r : Fin R, F.ofLp (QueryBasis.equiv (p.2 r)) else 0‖ ^ 2 else 0)
    (fun ⟨_, _, _, _⟩ => by
      simp only [e, stageState, F, Equiv.coe_fn_mk]
      split_ifs <;> simp)]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single q₀ (fun q hq => by
    refine sum_eq_zero fun slots _ => ?_
    simp [hq])]
  simp only [↓reduceIte, norm_prod, ← Finset.prod_pow]
  have hfactor :
      ∑ slots : Fin R → QueryBasis N W,
        (if (fun r : Fin R => decide (QueryBasis.equiv (slots r) ∈ S)) = v then
          ∏ r : Fin R, ‖F.ofLp (QueryBasis.equiv (slots r))‖ ^ 2 else 0) =
      ∑ slots : Fin R → QueryBasis N W,
        ∏ r : Fin R,
          if decide (QueryBasis.equiv (slots r) ∈ S) = v r then
            ‖F.ofLp (QueryBasis.equiv (slots r))‖ ^ 2 else 0 := by
    refine sum_congr rfl fun slots _ => ?_
    by_cases hv : (fun r : Fin R => decide (QueryBasis.equiv (slots r) ∈ S)) = v
    · rw [ite_eq_left hv]
      refine prod_congr rfl fun r _ => ?_
      rw [ite_eq_left (congrFun hv r)]
    · rw [ite_eq_right hv]
      have hex : ∃ r : Fin R, decide (QueryBasis.equiv (slots r) ∈ S) ≠ v r := by
        by_contra hall
        push Not at hall
        exact hv (funext hall)
      obtain ⟨r₀, hr₀⟩ := hex
      exact (prod_eq_zero (mem_univ r₀) (ite_eq_right hr₀)).symm
  rw [hfactor, ← Fintype.prod_sum (fun (r : Fin R) (q : QueryBasis N W) =>
    if decide (QueryBasis.equiv q ∈ S) = v r then ‖F.ofLp (QueryBasis.equiv q)‖ ^ 2 else 0),
    bernoulliWeight_eq_prod]
  refine prod_congr rfl fun r _ => ?_
  rw [← sum_filter]
  cases v r
  · exact hS_false
  · exact hS_true

/-- Aggregate Bernoulli law: the probability that the outcome bitstring satisfies predicate `Q`
equals the sum of `bernoulliWeight a v` over `v` satisfying `Q`. -/
theorem measureProb_repeatBoolAlg_pred {T R : ℕ} (hT : 1 ≤ T)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (q₀ : QueryBasis N W) (x : Fin N → Bool) (S : Finset (Fin N × Bool × W))
    (Q : (Fin R → Bool) → Prop) [DecidablePred Q] :
    measureProb (run (repeatBoolAlg T U R) (repeatBoolInit ψ₀ q₀ R) x (R * T))
        (univ.filter fun (_, _, _, slots) =>
          Q (fun r : Fin R => decide (QueryBasis.equiv (slots r) ∈ S))) =
      ∑ v ∈ (univ : Finset (Fin R → Bool)).filter Q,
        bernoulliWeight (measureProb (run U ψ₀ x T) S) v := by
  have hpart :
      (univ.filter fun p : Fin N × Bool × (W × (Fin R → QueryBasis N W)) =>
        Q (fun r : Fin R => decide (QueryBasis.equiv (p.2.2.2 r) ∈ S))) =
      ((univ : Finset (Fin R → Bool)).filter Q).biUnion
        (fun v => univ.filter fun p : Fin N × Bool × (W × (Fin R → QueryBasis N W)) =>
          (fun r : Fin R => decide (QueryBasis.equiv (p.2.2.2 r) ∈ S)) = v) := by
    ext ⟨i, b, w, slots⟩
    simp
  rw [measureProb, hpart, sum_biUnion]
  · refine sum_congr rfl fun v _ => ?_
    exact measureProb_repeatBoolAlg_outcome hT U hψ₀ q₀ x S v
  · intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
    exact hne (hp₁.symm.trans hp₂)

end IndependentRepetition

/-! ### Observation 3.1 (`\label{obs:sampling}`, `main.tex:214-216`) -/

section ObservationSampling

/-- Single-trial Grover+check algorithm with iteration range `m`. -/
noncomputable def randGroverCheck (α m : ℕ) :
    ℕ → State α (Unit × Fin m) →ₗᵢ[ℂ] State α (Unit × Fin m) :=
  check (m - 1) (randomGrover α m)

/-- Acceptance probability of one trial of `randGroverCheck α m` equals
`avgSinSq m (searchAngle α (weight x))`. -/
theorem measureProb_randGroverCheck {α m : ℕ} (hα : 0 < α) (hm : 0 < m) (x : Fin α → Bool) :
    measureProb (run (randGroverCheck α m) (randomGroverInit α m) x m)
        (univ.filter fun (_, b, _) => b = true) =
      avgSinSq m (searchAngle α (weight x)) := by
  have h1 := measureProb_run_check (T := m - 1) (U := randomGrover α m)
    (ψ₀ := randomGroverInit α m) (x := x)
    (fun i w => run_randomGrover_ctrl hα (by omega) x i w)
  rw [Nat.sub_add_cancel hm] at h1
  rw [randGroverCheck, h1, sum_regProb_run_randomGrover hα (by omega)]
  rfl

/-- Zero-false-positive property of `randGroverCheck`: if `x j = false`, then the `ctrl = true`
branch at index `j` has amplitude `0`. -/
theorem randGroverCheck_ctrl_zero_of_false {α m : ℕ} (hα : 0 < α) (hm : 0 < m)
    (x : Fin α → Bool) (j : Fin α) (hx : x j = false) (w : Unit × Fin m) :
    (run (randGroverCheck α m) (randomGroverInit α m) x m).ofLp (j, true, w) = 0 := by
  have h1 := run_check (T := m - 1) (U := randomGrover α m) (ψ₀ := randomGroverInit α m)
    (x := x) (fun i w' => run_randomGrover_ctrl hα (by omega) x i w') j true w
  rw [Nat.sub_add_cancel hm] at h1
  rw [randGroverCheck, h1, hx]
  simp

/-- Special case `m = 1`: `randGroverCheck α 1` makes `1` query and accepts with exact
probability `(weight x : ℝ) / α`. -/
theorem measureProb_randGroverCheck_one {α : ℕ} (hα : 0 < α) (x : Fin α → Bool) :
    measureProb (run (randGroverCheck α 1) (randomGroverInit α 1) x 1)
        (univ.filter fun (_, b, _) => b = true) = (weight x : ℝ) / α := by
  rw [measureProb_randGroverCheck hα Nat.one_pos x]
  simp only [avgSinSq, range_one, sum_singleton, Nat.cast_zero, mul_zero, zero_add, one_mul,
    Nat.cast_one, div_one, sin_searchAngle (weight_le_length x),
    Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]

/-- Iteration range `m` used by Observation 3.1: `⌊(13 / 25) √(α / β)⌋₊` when `600 * β ≤ α`,
and `1` when `α < 600 * β`. -/
noncomputable def samplingRange (α : ℕ) (β : ℝ) : ℕ :=
  if 600 * β ≤ α then ⌊(13 / 25 : ℝ) * Real.sqrt ((α : ℝ) / β)⌋₊ else 1

theorem samplingRange_pos (α : ℕ) {β : ℝ} (hβ : 0 < β) : 0 < samplingRange α β := by
  unfold samplingRange
  split_ifs with h
  · have hsqrt : (24 : ℝ) ≤ Real.sqrt ((α : ℝ) / β) := by
      rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ hβ]
      linarith
    have h12 : 12 ≤ ⌊(13 / 25 : ℝ) * Real.sqrt ((α : ℝ) / β)⌋₊ := by
      rw [Nat.le_floor_iff (by positivity)]
      linarith
    omega
  · exact Nat.one_pos

theorem samplingRange_le (α : ℕ) {β : ℝ} (hβ : 0 < β) (hβα : β ≤ α) :
    (samplingRange α β : ℝ) ≤ Real.sqrt ((α : ℝ) / β) := by
  unfold samplingRange
  split_ifs with h
  · calc (⌊(13 / 25 : ℝ) * Real.sqrt ((α : ℝ) / β)⌋₊ : ℝ)
        ≤ (13 / 25 : ℝ) * Real.sqrt ((α : ℝ) / β) := Nat.floor_le (by positivity)
      _ ≤ Real.sqrt ((α : ℝ) / β) := by nlinarith [Real.sqrt_nonneg ((α : ℝ) / β)]
  · rw [Nat.cast_one, Real.le_sqrt zero_le_one (by positivity), one_pow, le_div_iff₀ hβ]
    linarith

/-- Decision threshold `τ` for the empirical acceptance frequency in Observation 3.1. -/
noncomputable def samplingCut (α : ℕ) (β : ℝ) : ℝ :=
  if 600 * β ≤ α then 31 / 100 else (5 / 4) * β / α

/-- Repetition count `R` ensuring failure probability at most `δ` in Observation 3.1. -/
noncomputable def samplingReps (α : ℕ) (β δ : ℝ) : ℕ :=
  if 600 * β ≤ α then
    Nat.ceil (40000 * (Real.log (1 / δ) + 1))
  else
    Nat.ceil (23040000 * (Real.log (1 / δ) + 1))

/-- Workspace type of the Observation 3.1 threshold-counting algorithm. -/
abbrev SamplingWork (α : ℕ) (β δ : ℝ) :=
  (Unit × Fin (samplingRange α β)) ×
    (Fin (samplingReps α β δ) → QueryBasis α (Unit × Fin (samplingRange α β)))

/-- Query count `T = samplingReps α β δ * samplingRange α β` of Observation 3.1. -/
noncomputable def samplingQueries (α : ℕ) (β δ : ℝ) : ℕ :=
  samplingReps α β δ * samplingRange α β

/-- Unitary sequence of Observation 3.1 in `Cslib.Quantum.run`. -/
noncomputable def samplingAlg (α : ℕ) (β δ : ℝ) :
    ℕ → State α (SamplingWork α β δ) →ₗᵢ[ℂ] State α (SamplingWork α β δ) :=
  repeatBoolAlg (samplingRange α β) (randGroverCheck α (samplingRange α β)) (samplingReps α β δ)

/-- Unit initial state of Observation 3.1 in `Cslib.Quantum.run`. -/
noncomputable def samplingInit (α : ℕ) (hα : 0 < α) (β : ℝ) (hβ : 0 < β) (δ : ℝ) :
    State α (SamplingWork α β δ) :=
  repeatBoolInit (randomGroverInit α (samplingRange α β))
    ⟨⟨0, hα⟩, false, ((), ⟨0, samplingRange_pos α hβ⟩)⟩ (samplingReps α β δ)

/-- Accepting basis set (outputting "HIGH") of Observation 3.1. -/
noncomputable def samplingAccept (α : ℕ) (β δ : ℝ) :
    Finset (Fin α × Bool × SamplingWork α β δ) := by
  classical
  exact univ.filter fun (_, _, _, slots) =>
    samplingCut α β * (samplingReps α β δ : ℝ) ≤
      (weight (fun r : Fin (samplingReps α β δ) =>
        decide (QueryBasis.equiv (slots r) ∈
          (univ.filter fun (_, b, _) => b = true))) : ℝ)

theorem norm_samplingInit {α : ℕ} (hα : 0 < α) {β : ℝ} (hβ : 0 < β) (δ : ℝ) :
    ‖samplingInit α hα β hβ δ‖ = 1 :=
  norm_repeatBoolInit (norm_randomGroverInit hα (samplingRange_pos α hβ)) _ _

/-- **Observation 3.1 (strengthened `3/2`-gap version)** (`arXiv:2507.13885`, `main.tex:214-216`):
For any `α ≥ 1`, `0 < β ≤ α`, and `0 < δ < 1`, `samplingAlg α β δ` starts from a unit state,
makes `T ≤ 23040001 * √(α / β) * (log (1 / δ) + 1)` coherent quantum queries in
`Cslib.Quantum.run`, and:
- if `weight x ≤ β`, accepts ("HIGH") with probability at most `δ`;
- if `(3 / 2) * β ≤ weight x`, accepts ("HIGH") with probability at least `1 - δ`. -/
theorem observation_sampling_three_halves {α : ℕ} (hα : 0 < α) {β δ : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ‖samplingInit α hα β hβ δ‖ = 1 ∧
    (samplingQueries α β δ : ℝ) ≤
      23040001 * Real.sqrt ((α : ℝ) / β) * (Real.log (1 / δ) + 1) ∧
    (∀ x : Fin α → Bool, (weight x : ℝ) ≤ β →
      measureProb (run (samplingAlg α β δ) (samplingInit α hα β hβ δ) x
        (samplingQueries α β δ)) (samplingAccept α β δ) ≤ δ) ∧
    (∀ x : Fin α → Bool, (3 / 2 : ℝ) * β ≤ (weight x : ℝ) →
      1 - δ ≤ measureProb (run (samplingAlg α β δ) (samplingInit α hα β hβ δ) x
        (samplingQueries α β δ)) (samplingAccept α β δ)) := by
  classical
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hm_pos : 0 < samplingRange α β := samplingRange_pos α hβ
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((α : ℝ) / β) := by
    rw [Real.le_sqrt zero_le_one (by positivity), one_pow, le_div_iff₀ hβ]
    linarith
  refine ⟨norm_samplingInit hα hβ δ, ?_, ?_, ?_⟩
  · -- Query complexity bound.
    have hR_le : (samplingReps α β δ : ℝ) ≤ 23040001 * (Real.log (1 / δ) + 1) := by
      unfold samplingReps
      split_ifs
      · have hceil := Nat.ceil_lt_add_one (a := 40000 * (Real.log (1 / δ) + 1)) (by positivity)
        linarith
      · have hceil := Nat.ceil_lt_add_one (a := 23040000 * (Real.log (1 / δ) + 1)) (by positivity)
        linarith
    have hm_le := samplingRange_le α hβ hβα
    unfold samplingQueries
    push_cast
    calc (samplingReps α β δ : ℝ) * samplingRange α β
        ≤ (23040001 * (Real.log (1 / δ) + 1)) * Real.sqrt ((α : ℝ) / β) := by gcongr
      _ = 23040001 * Real.sqrt ((α : ℝ) / β) * (Real.log (1 / δ) + 1) := by ring
  · -- Low-weight soundness (`weight x ≤ β` → prob of HIGH `≤ δ`).
    intro x hwt
    have hprob := measureProb_repeatBoolAlg_pred (T := samplingRange α β)
      (R := samplingReps α β δ) hm_pos
      (randGroverCheck α (samplingRange α β))
      (norm_randomGroverInit hα hm_pos)
      ⟨⟨0, hα⟩, false, ((), ⟨0, hm_pos⟩)⟩ x
      (univ.filter fun (_, b, _) => b = true)
      (fun v => samplingCut α β * (samplingReps α β δ : ℝ) ≤ (weight v : ℝ))
    have hacc_eq : samplingAccept α β δ =
        univ.filter fun (_, _, _, slots) =>
          samplingCut α β * (samplingReps α β δ : ℝ) ≤
            (weight (fun r : Fin (samplingReps α β δ) =>
              decide (QueryBasis.equiv (slots r) ∈
                (univ.filter fun (_, b, _) => b = true))) : ℝ) := by
      ext p; simp [samplingAccept]
    rw [samplingAlg, samplingInit, samplingQueries, hacc_eq, hprob,
      measureProb_randGroverCheck hα hm_pos x]
    set p := avgSinSq (samplingRange α β) (searchAngle α (weight x))
    have hp0 : 0 ≤ p := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    by_cases hregime : 600 * β ≤ α
    · have hp_le : p ≤ 30 / 100 := by
        simpa [p, samplingRange, hregime] using avgSinSq_le_of_le_beta hβ hregime hwt
      have hτ_eq : samplingCut α β = 31 / 100 := by simp [samplingCut, hregime]
      rw [hτ_eq]
      have htail := bernoulliTail_upper_le (τ := 31 / 100) hp0 (by linarith) (by norm_num)
        (samplingReps α β δ)
      have hR_ge : 40000 * (Real.log (1 / δ) + 1) ≤ (samplingReps α β δ : ℝ) := by
        simp only [samplingReps, hregime, ↓reduceIte]
        exact Nat.le_ceil _
      have hexp : Real.exp (-(samplingReps α β δ : ℝ) * (31 / 100 - p) ^ 2 / 4) ≤ δ := by
        have hgap : (1 / 100 : ℝ) ^ 2 ≤ (31 / 100 - p) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 2
        have harg : -(samplingReps α β δ : ℝ) * (31 / 100 - p) ^ 2 / 4 ≤ -Real.log (1 / δ) := by
          have : (40000 * (Real.log (1 / δ) + 1)) * (1 / 100 : ℝ) ^ 2 / 4 ≤
              (samplingReps α β δ : ℝ) * (31 / 100 - p) ^ 2 / 4 := by gcongr
          linarith
        calc Real.exp (-(samplingReps α β δ : ℝ) * (31 / 100 - p) ^ 2 / 4)
            ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr harg
          _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
      exact htail.trans hexp
    · push Not at hregime
      have hα_pos : (0 : ℝ) < α := by exact_mod_cast hα
      have hm1 : samplingRange α β = 1 := by simp [samplingRange, not_le.mpr hregime]
      have hp_eq : p = (weight x : ℝ) / α := by
        simpa [p, hm1, measureProb_randGroverCheck hα Nat.one_pos x] using
          measureProb_randGroverCheck_one hα x
      have hp_le : p ≤ β / α := by
        rw [hp_eq]
        exact div_le_div_of_nonneg_right hwt hα_pos.le
      have hτ_eq : samplingCut α β = (5 / 4) * β / α := by
        simp [samplingCut, not_le.mpr hregime]
      rw [hτ_eq]
      by_cases hτ1 : (5 / 4 : ℝ) * β / α ≤ 1
      · have hgap_lb : (1 / 2400 : ℝ) ≤ (5 / 4) * β / α - p := by
          have hba : (1 / 600 : ℝ) < β / α := by
            rw [div_lt_div_iff₀ (by norm_num) hα_pos]
            linarith
          have hdiv5 : (5 / 4 : ℝ) * β / α = (5 / 4) * (β / α) := mul_div_assoc _ _ _
          linarith
        have htail := bernoulliTail_upper_le (τ := (5 / 4) * β / α) hp0 (by linarith) hτ1
          (samplingReps α β δ)
        have hR_ge : 23040000 * (Real.log (1 / δ) + 1) ≤ (samplingReps α β δ : ℝ) := by
          simp only [samplingReps, not_le.mpr hregime, ↓reduceIte]
          exact Nat.le_ceil _
        have hexp : Real.exp (-(samplingReps α β δ : ℝ) * ((5 / 4) * β / α - p) ^ 2 / 4) ≤ δ := by
          have hgap2 : (1 / 2400 : ℝ) ^ 2 ≤ ((5 / 4) * β / α - p) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) hgap_lb 2
          have harg : -(samplingReps α β δ : ℝ) * ((5 / 4) * β / α - p) ^ 2 / 4 ≤
              -Real.log (1 / δ) := by
            have : (23040000 * (Real.log (1 / δ) + 1)) * (1 / 2400 : ℝ) ^ 2 / 4 ≤
                (samplingReps α β δ : ℝ) * ((5 / 4) * β / α - p) ^ 2 / 4 := by gcongr
            linarith
          calc Real.exp (-(samplingReps α β δ : ℝ) * ((5 / 4) * β / α - p) ^ 2 / 4)
              ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr harg
            _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
        exact htail.trans hexp
      · -- If `(5 / 4) * β / α > 1`, `weight v ≤ R < τ * R` for all `v`, so the filter is empty.
        push Not at hτ1
        have hR_pos : 0 < samplingReps α β δ := by
          simp only [samplingReps, not_le.mpr hregime, ↓reduceIte]
          exact Nat.ceil_pos.mpr (by positivity)
        have hempty : ((univ : Finset (Fin (samplingReps α β δ) → Bool)).filter
            fun v => (5 / 4) * β / α * (samplingReps α β δ : ℝ) ≤ (weight v : ℝ)) = ∅ := by
          rw [filter_eq_empty_iff]
          intro v _
          have hwl : (weight v : ℝ) ≤ samplingReps α β δ := by exact_mod_cast weight_le_length v
          have hR' : (0 : ℝ) < samplingReps α β δ := by exact_mod_cast hR_pos
          nlinarith
        rw [hempty, sum_empty]
        exact hδ0.le
  · -- High-weight completeness (`(3 / 2) * β ≤ weight x` → prob of HIGH `≥ 1 - δ`).
    intro x hwt
    have hcompl_eq :
        (1 : ℝ) - measureProb (run (samplingAlg α β δ) (samplingInit α hα β hβ δ) x
          (samplingQueries α β δ)) (samplingAccept α β δ) =
        measureProb (run (samplingAlg α β δ) (samplingInit α hα β hβ δ) x
          (samplingQueries α β δ))
          (univ.filter fun (_, _, _, slots) =>
            ¬ samplingCut α β * (samplingReps α β δ : ℝ) ≤
              (weight (fun r : Fin (samplingReps α β δ) =>
                decide (QueryBasis.equiv (slots r) ∈
                  (univ.filter fun (_, b, _) => b = true))) : ℝ)) := by
      have htot : measureProb (run (samplingAlg α β δ) (samplingInit α hα β hβ δ) x
          (samplingQueries α β δ)) univ = 1 := by
        rw [measureProb_univ, norm_run, norm_samplingInit hα hβ δ, one_pow]
      have hadd := sum_filter_add_sum_filter_not
        (s := (univ : Finset (Fin α × Bool × SamplingWork α β δ)))
        (p := fun (_, _, _, slots) =>
          samplingCut α β * (samplingReps α β δ : ℝ) ≤
            (weight (fun r : Fin (samplingReps α β δ) =>
              decide (QueryBasis.equiv (slots r) ∈
                (univ.filter fun (_, b, _) => b = true))) : ℝ))
        (f := fun q => ‖(run (samplingAlg α β δ) (samplingInit α hα β hβ δ) x
          (samplingQueries α β δ)).ofLp q‖ ^ 2)
      have hfilt_eq :
          (univ.filter fun q : Fin α × Bool × SamplingWork α β δ =>
            ¬ (match q with
              | (_, _, _, slots) =>
                samplingCut α β * (samplingReps α β δ : ℝ) ≤
                  (weight (fun r : Fin (samplingReps α β δ) =>
                    decide (QueryBasis.equiv (slots r) ∈
                      (univ.filter fun (_, b, _) => b = true))) : ℝ))) =
          (univ.filter fun (_, _, _, slots) =>
            ¬ samplingCut α β * (samplingReps α β δ : ℝ) ≤
              (weight (fun r : Fin (samplingReps α β δ) =>
                decide (QueryBasis.equiv (slots r) ∈
                  (univ.filter fun (_, b, _) => b = true))) : ℝ)) := by
        ext ⟨_, _, _, _⟩; simp
      rw [hfilt_eq] at hadd
      have hacc_sum : measureProb (run (samplingAlg α β δ) (samplingInit α hα β hβ δ) x
          (samplingQueries α β δ)) (samplingAccept α β δ) =
          ∑ q ∈ univ.filter _, _ := rfl
      rw [hacc_sum]; unfold measureProb at htot ⊢; linarith
    suffices hfail :
        measureProb (run (samplingAlg α β δ) (samplingInit α hα β hβ δ) x
          (samplingQueries α β δ))
          (univ.filter fun (_, _, _, slots) =>
            ¬ samplingCut α β * (samplingReps α β δ : ℝ) ≤
              (weight (fun r : Fin (samplingReps α β δ) =>
                decide (QueryBasis.equiv (slots r) ∈
                  (univ.filter fun (_, b, _) => b = true))) : ℝ)) ≤ δ by
      linarith
    have hprob := measureProb_repeatBoolAlg_pred (T := samplingRange α β)
      (R := samplingReps α β δ) hm_pos
      (randGroverCheck α (samplingRange α β))
      (norm_randomGroverInit hα hm_pos)
      ⟨⟨0, hα⟩, false, ((), ⟨0, hm_pos⟩)⟩ x
      (univ.filter fun (_, b, _) => b = true)
      (fun v => ¬ samplingCut α β * (samplingReps α β δ : ℝ) ≤ (weight v : ℝ))
    rw [samplingAlg, samplingInit, samplingQueries, hprob,
      measureProb_randGroverCheck hα hm_pos x]
    set p := avgSinSq (samplingRange α β) (searchAngle α (weight x))
    have hp0 : 0 ≤ p := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    have hp1 : p ≤ 1 := by
      have hm' : (0 : ℝ) < samplingRange α β := by exact_mod_cast hm_pos
      unfold p avgSinSq
      rw [div_le_one hm']
      calc ∑ j ∈ range (samplingRange α β), Real.sin ((2 * ↑j + 1) * searchAngle α (weight x)) ^ 2
          ≤ ∑ _j ∈ range (samplingRange α β), (1 : ℝ) :=
            sum_le_sum fun j _ => by nlinarith [Real.sin_sq_add_cos_sq ((2 * (j : ℝ) +
              1) * searchAngle α (weight x)), sq_nonneg (Real.cos ((2 * (j : ℝ) +
                1) * searchAngle α (weight x)))]
        _ = samplingRange α β := by simp
    have hsub_tail :
        ∑ v ∈ (univ : Finset (Fin (samplingReps α β δ) → Bool)).filter
            (fun v => ¬ samplingCut α β * (samplingReps α β δ : ℝ) ≤ (weight v : ℝ)),
          bernoulliWeight p v ≤
        ∑ v ∈ (univ : Finset (Fin (samplingReps α β δ) → Bool)).filter
            (fun v => (weight v : ℝ) ≤ samplingCut α β * (samplingReps α β δ : ℝ)),
          bernoulliWeight p v := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => bernoulliWeight_nonneg hp0 hp1 v)
      intro v hv
      simp only [mem_filter, mem_univ, true_and, not_le] at hv ⊢
      exact hv.le
    refine hsub_tail.trans ?_
    by_cases hregime : 600 * β ≤ α
    · have hp_ge : 32 / 100 ≤ p := by
        simpa [p, samplingRange, hregime] using
          avgSinSq_ge_of_ge_three_halves_beta hβ hregime hwt (weight_le_length x)
      have hτ_eq : samplingCut α β = 31 / 100 := by simp [samplingCut, hregime]
      rw [hτ_eq]
      have htail := bernoulliTail_lower_le (τ := 31 / 100) (by norm_num) (by linarith) hp1
        (samplingReps α β δ)
      have hR_ge : 40000 * (Real.log (1 / δ) + 1) ≤ (samplingReps α β δ : ℝ) := by
        simp only [samplingReps, hregime, ↓reduceIte]
        exact Nat.le_ceil _
      have hexp : Real.exp (-(samplingReps α β δ : ℝ) * (p - 31 / 100) ^ 2 / 4) ≤ δ := by
        have hgap : (1 / 100 : ℝ) ^ 2 ≤ (p - 31 / 100) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 2
        have harg : -(samplingReps α β δ : ℝ) * (p - 31 / 100) ^ 2 / 4 ≤ -Real.log (1 / δ) := by
          have : (40000 * (Real.log (1 / δ) + 1)) * (1 / 100 : ℝ) ^ 2 / 4 ≤
              (samplingReps α β δ : ℝ) * (p - 31 / 100) ^ 2 / 4 := by gcongr
          linarith
        calc Real.exp (-(samplingReps α β δ : ℝ) * (p - 31 / 100) ^ 2 / 4)
            ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr harg
          _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
      exact htail.trans hexp
    · push Not at hregime
      have hα_pos : (0 : ℝ) < α := by exact_mod_cast hα
      have hm1 : samplingRange α β = 1 := by simp [samplingRange, not_le.mpr hregime]
      have hp_eq : p = (weight x : ℝ) / α := by
        simpa [p, hm1, measureProb_randGroverCheck hα Nat.one_pos x] using
          measureProb_randGroverCheck_one hα x
      have hp_ge : (3 / 2) * β / α ≤ p := by
        rw [hp_eq]
        exact div_le_div_of_nonneg_right hwt hα_pos.le
      have hτ_eq : samplingCut α β = (5 / 4) * β / α := by
        simp [samplingCut, not_le.mpr hregime]
      rw [hτ_eq]
      have hgap_lb : (1 / 2400 : ℝ) ≤ p - (5 / 4) * β / α := by
        have hba : (1 / 600 : ℝ) < β / α := by
          rw [div_lt_div_iff₀ (by norm_num) hα_pos]
          linarith
        have hdiv3 : (3 / 2 : ℝ) * β / α = (3 / 2) * (β / α) := mul_div_assoc _ _ _
        have hdiv5 : (5 / 4 : ℝ) * β / α = (5 / 4) * (β / α) := mul_div_assoc _ _ _
        linarith
      have htail := bernoulliTail_lower_le (τ := (5 / 4) * β / α) (by positivity) (by linarith)
        hp1 (samplingReps α β δ)
      have hR_ge : 23040000 * (Real.log (1 / δ) + 1) ≤ (samplingReps α β δ : ℝ) := by
        simp only [samplingReps, not_le.mpr hregime, ↓reduceIte]
        exact Nat.le_ceil _
      have hexp : Real.exp (-(samplingReps α β δ : ℝ) * (p - (5 / 4) * β / α) ^ 2 / 4) ≤ δ := by
        have hgap2 : (1 / 2400 : ℝ) ^ 2 ≤ (p - (5 / 4) * β / α) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hgap_lb 2
        have harg : -(samplingReps α β δ : ℝ) * (p - (5 / 4) * β / α) ^ 2 / 4 ≤
            -Real.log (1 / δ) := by
          have : (23040000 * (Real.log (1 / δ) + 1)) * (1 / 2400 : ℝ) ^ 2 / 4 ≤
              (samplingReps α β δ : ℝ) * (p - (5 / 4) * β / α) ^ 2 / 4 := by gcongr
          linarith
        calc Real.exp (-(samplingReps α β δ : ℝ) * (p - (5 / 4) * β / α) ^ 2 / 4)
            ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr harg
          _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
      exact htail.trans hexp

/-- **Observation 3.1** (`\label{obs:sampling}`, `arXiv:2507.13885`, `main.tex:214-216`):
Given a `0`/`1` array `x : Fin α → Bool` of length `α ≥ 1`, threshold `0 < β ≤ α`, and error
bound `0 < δ < 1`, `samplingAlg α β δ` determines in `O(√(α / β) · (log(1 / δ) + 1))`
coherent quantum queries (with error probability at most `δ`) whether `∑ x_i ∈ [0, β]` or
`∑ x_i ∈ [2 β, α]`. -/
theorem observation_sampling {α : ℕ} (hα : 0 < α) {β δ : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ‖samplingInit α hα β hβ δ‖ = 1 ∧
    (samplingQueries α β δ : ℝ) ≤
      23040001 * Real.sqrt ((α : ℝ) / β) * (Real.log (1 / δ) + 1) ∧
    (∀ x : Fin α → Bool, (weight x : ℝ) ≤ β →
      measureProb (run (samplingAlg α β δ) (samplingInit α hα β hβ δ) x
        (samplingQueries α β δ)) (samplingAccept α β δ) ≤ δ) ∧
    (∀ x : Fin α → Bool, 2 * β ≤ (weight x : ℝ) →
      1 - δ ≤ measureProb (run (samplingAlg α β δ) (samplingInit α hα β hβ δ) x
        (samplingQueries α β δ)) (samplingAccept α β δ)) := by
  obtain ⟨hn, hq, hlo, hhi⟩ := observation_sampling_three_halves hα hβ hβα hδ0 hδ1
  exact ⟨hn, hq, hlo, fun x hx => hhi x (by linarith)⟩

end ObservationSampling

end Papers.arxiv_2507_13885

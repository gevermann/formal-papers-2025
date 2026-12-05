module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem M. Ponomarenko, "Generalization of
   Jamet's test for convergence of number series and its new modifications", arXiv:2502.15753
   (v1), https://arxiv.org/abs/2502.15753. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15753.Section2JametAndMod

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2 Convergence Counterexamples via `spikePhi` (`arXiv:2502.15753`)

Constructs the continuously differentiable weight function
`spikePhi x = x + 3 + ∫ t in 0..x, spikeDeriv t` obtained by integrating narrow exponential
spikes of height `exp (k + 1)` and integral `≤ (3 / 8) * 2 ^ (-k)` centered at each `k : ℕ`,
proves `IsClassPhi spikePhi` and `spikePhi n / (spikePhi (n + 1) - spikePhi n) → +∞`, and exhibits
the non-summable series `a n = 1` refuting the literal convergence statements of `Theorem 6(1)`,
`Theorem 7(1)`, `Theorem 7*(1)`, `Theorem 8(1)`, `Theorem 8.1(1)`, `Theorem 9(1)`,
`Theorem 9.1(1)`, `Theorem 10(1)`, `Theorem 10.1(1)`, and the convergence parts of `Remark 2`
when `HasPhiUpperDeriv` is omitted.

## Main declarations

* `Papers.arxiv_2502_15753.spikePhi`, `Papers.arxiv_2502_15753.isClassPhi_spikePhi`,
  `Papers.arxiv_2502_15753.tendsto_spikePhi_ratio_atTop`: smooth-integral weight function in
  `Φ` with bounded increments and exponentially large derivatives at integer nodes.
* `Papers.arxiv_2502_15753.counterexample_theorem6_converges`,
  `Papers.arxiv_2502_15753.counterexample_theorem7_converges`,
  `Papers.arxiv_2502_15753.counterexample_theorem7Star_converges`: counterexamples to
  unrepaired convergence tests in `Section2LogSchlomilch`.
* `Papers.arxiv_2502_15753.counterexample_theorem8_converges`,
  `Papers.arxiv_2502_15753.counterexample_theorem8_1_converges`,
  `Papers.arxiv_2502_15753.counterexample_theorem9_and_10_converges`: counterexamples to
  unrepaired weighted Jamet, modification, and `Remark 2` convergence statements.

## Source correspondence

* `aaaa.tex` (`arXiv:2502.15753v1`, Section 2, `Theorem 6(1)`–
  `Theorem 10.1(1)` and `Remark 2`, lines 582–923).

## Formalization Notes

Supports `README.md#formalization-notes` (Section 2 missing upper derivative-to-increment
bound `HasPhiUpperDeriv`).
-/

public section

noncomputable section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2502_15753

/-- Height of the piecewise-linear spike of `spikeDeriv` at `k : ℕ`. -/
def spikeH (k : ℕ) : ℝ := Real.exp ((k : ℝ) + 1)

/-- Half-width of the piecewise-linear spike of `spikeDeriv` at `k : ℕ`. -/
def spikeW (k : ℕ) : ℝ := (1 / 4 : ℝ) * (2 : ℝ) ^ (-k : ℤ) * (spikeH k)⁻¹

private lemma spikeH_gt_two (k : ℕ) : (2 : ℝ) < spikeH k := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact h2.trans_le (Real.exp_le_exp.mpr h1)

private lemma spikeW_pos (k : ℕ) : 0 < spikeW k := by
  dsimp [spikeW, spikeH]
  positivity

private lemma spikeW_lt_eighth (k : ℕ) : spikeW k < 1 / 8 := by
  have hz : (2 : ℝ) ^ (-k : ℤ) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hinv : (spikeH k)⁻¹ < 1 / 2 := by
    rw [inv_eq_one_div, div_lt_div_iff₀ (lt_trans zero_lt_two (spikeH_gt_two k)) two_pos]
    linarith [spikeH_gt_two k]
  calc
    spikeW k = (1 / 4 : ℝ) * (2 : ℝ) ^ (-k : ℤ) * (spikeH k)⁻¹ := rfl
    _ ≤ (1 / 4 : ℝ) * 1 * (spikeH k)⁻¹ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num))
          (inv_nonneg.mpr (lt_trans zero_lt_two (spikeH_gt_two k)).le)
    _ = (1 / 4 : ℝ) * (spikeH k)⁻¹ := by ring
    _ < (1 / 4 : ℝ) * (1 / 2 : ℝ) := by gcongr
    _ = 1 / 8 := by norm_num

private lemma spikeW_mul_spikeH (k : ℕ) :
    spikeW k * spikeH k = (1 / 4 : ℝ) * (2 : ℝ) ^ (-k : ℤ) := by
  have hh : spikeH k ≠ 0 := (lt_trans zero_lt_two (spikeH_gt_two k)).ne'
  dsimp [spikeW]
  rw [mul_assoc, inv_mul_cancel₀ hh, mul_one]

/-- Single piecewise-linear tent spike centered at `k : ℕ`. -/
def spikeTent (k : ℕ) (t : ℝ) : ℝ :=
  spikeH k * max 0 (1 - |t - (k : ℝ)| / spikeW k)

private lemma spikeTent_nonneg (k : ℕ) (t : ℝ) : 0 ≤ spikeTent k t :=
  mul_nonneg (lt_trans zero_lt_two (spikeH_gt_two k)).le (le_max_left _ _)

private lemma spikeTent_le (k : ℕ) (t : ℝ) : spikeTent k t ≤ spikeH k := by
  have hmax : max 0 (1 - |t - (k : ℝ)| / spikeW k) ≤ 1 := by
    refine max_le zero_le_one ?_
    have hnn : 0 ≤ |t - (k : ℝ)| / spikeW k :=
      div_nonneg (abs_nonneg _) (spikeW_pos k).le
    linarith
  exact mul_le_of_le_one_right (lt_trans zero_lt_two (spikeH_gt_two k)).le hmax

private lemma spikeTent_self (k : ℕ) : spikeTent k (k : ℝ) = spikeH k := by
  simp [spikeTent]

private lemma spikeTent_eq_zero_of_le_abs {k : ℕ} {t : ℝ} (ht : spikeW k ≤ |t - (k : ℝ)|) :
    spikeTent k t = 0 := by
  have h1 : 1 ≤ |t - (k : ℝ)| / spikeW k := (one_le_div (spikeW_pos k)).mpr ht
  have h0 : 1 - |t - (k : ℝ)| / spikeW k ≤ 0 := by linarith
  simp [spikeTent, max_eq_left h0]

private lemma continuous_spikeTent (k : ℕ) : Continuous (spikeTent k) := by
  refine continuous_const.mul (continuous_const.max (continuous_const.sub ?_))
  exact ((continuous_id.sub continuous_const).abs).div_const _

/-- Piecewise-linear tent derivative supported near natural numbers `k` with height `exp (k + 1)`
and vanishing outside `(k - spikeW k, k + spikeW k)`. -/
def spikeDeriv (t : ℝ) : ℝ :=
  spikeTent (Nat.floor (max 0 (t + 1 / 2))) t

/-- Definitional expansion of `spikeDeriv`. -/
theorem spikeDeriv_def (t : ℝ) :
    spikeDeriv t = spikeTent (Nat.floor (max 0 (t + 1 / 2))) t := by rfl

private lemma floor_max_eq_of_abs_lt {n : ℕ} {t : ℝ} (ht : |t - (n : ℝ)| < 1 / 2) :
    Nat.floor (max 0 (t + 1 / 2)) = n := by
  rw [abs_sub_lt_iff] at ht
  rw [Nat.floor_eq_iff (le_max_left 0 _)]
  refine ⟨?_, max_lt (by positivity) (by linarith)⟩
  rcases n with _ | m
  · simp
  · push_cast at ht ⊢
    exact le_max_of_le_right (by linarith)

private lemma continuous_spikeDeriv : Continuous spikeDeriv := by
  rw [continuous_iff_continuousAt]
  intro x
  let n : ℕ := Nat.floor (max 0 (x + 1 / 2))
  by_cases hx : |x - (n : ℝ)| < 1 / 4
  · have hmem : Set.Ioo ((n : ℝ) - 1 / 4) ((n : ℝ) + 1 / 4) ∈ 𝓝 x :=
      Ioo_mem_nhds (by linarith [(abs_sub_lt_iff.mp hx).2])
        (by linarith [(abs_sub_lt_iff.mp hx).1])
    have hev : spikeDeriv =ᶠ[𝓝 x] spikeTent n := by
      filter_upwards [hmem] with t ht
      have htn : |t - (n : ℝ)| < 1 / 2 :=
        abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [spikeDeriv_def, floor_max_eq_of_abs_lt htn]
    exact (continuous_spikeTent n).continuousAt.congr hev.symm
  · have hge : 1 / 4 ≤ |x - (n : ℝ)| := not_lt.mp hx
    have hmem : Metric.ball x (1 / 16) ∈ 𝓝 x := Metric.ball_mem_nhds x (by norm_num)
    have hev : spikeDeriv =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hmem] with t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      let m : ℕ := Nat.floor (max 0 (t + 1 / 2))
      have hmt : 1 / 8 ≤ |t - (m : ℝ)| := by
        by_contra hlt
        have hlt' : |t - (m : ℝ)| < 1 / 8 := lt_of_not_ge hlt
        have hxm : |x - (m : ℝ)| < 1 / 4 := by
          have htri : |x - (m : ℝ)| ≤ |x - t| + |t - (m : ℝ)| := by
            simpa using abs_sub_le x t (m : ℝ)
          rw [abs_sub_comm x t] at htri
          linarith
        have hmn : m = n := (floor_max_eq_of_abs_lt (by linarith)).symm
        rw [hmn] at hxm
        linarith
      rw [spikeDeriv_def]
      exact spikeTent_eq_zero_of_le_abs ((spikeW_lt_eighth m).le.trans hmt)
    exact continuousAt_const.congr hev.symm

/-- Continuously differentiable weight function in class `Φ` with bounded increments and
exponentially large derivatives at integer nodes. -/
def spikePhi (x : ℝ) : ℝ :=
  x + 3 + ∫ t in (0 : ℝ)..x, spikeDeriv t

/-- Definitional expansion of `spikePhi`. -/
theorem spikePhi_def (x : ℝ) :
    spikePhi x = x + 3 + ∫ t in (0 : ℝ)..x, spikeDeriv t := by rfl

private lemma hasDerivAt_spikePhi (x : ℝ) : HasDerivAt spikePhi (1 + spikeDeriv x) x := by
  have heq : spikePhi = fun t ↦ (t + 3) + ∫ s in (0 : ℝ)..t, spikeDeriv s := funext spikePhi_def
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ ↦ t + 3) 1 x := (hasDerivAt_id x).add_const 3
  have h2 : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, spikeDeriv s) (spikeDeriv x) x :=
    (continuous_spikeDeriv.integral_hasStrictDerivAt (0 : ℝ) x).hasDerivAt
  exact h1.add h2

/-- Derivative of `spikePhi` everywhere on `ℝ`. -/
theorem deriv_spikePhi (x : ℝ) : deriv spikePhi x = 1 + spikeDeriv x :=
  (hasDerivAt_spikePhi x).deriv

/-- Derivative of `spikePhi` at any natural number `n`: `1 + exp (n + 1)`. -/
theorem deriv_spikePhi_nat (n : ℕ) :
    deriv spikePhi (n : ℝ) = 1 + Real.exp ((n : ℝ) + 1) := by
  rw [deriv_spikePhi, spikeDeriv_def]
  have hfloor : Nat.floor (max 0 ((n : ℝ) + 1 / 2)) = n := by
    rw [Nat.floor_eq_iff (le_max_left 0 _)]
    exact ⟨le_max_of_le_right (by linarith), max_lt (by positivity) (by linarith)⟩
  rw [hfloor, spikeTent_self, spikeH]

private lemma spikeDeriv_nonneg (t : ℝ) : 0 ≤ spikeDeriv t :=
  spikeTent_nonneg _ _

private lemma spikeDeriv_eq_zero_mid {n : ℕ} {t : ℝ}
    (ht1 : (n : ℝ) + 1 / 4 ≤ t) (ht2 : t ≤ (n : ℝ) + 3 / 4) : spikeDeriv t = 0 := by
  let m : ℕ := Nat.floor (max 0 (t + 1 / 2))
  have hm_ge : (n : ℝ) ≤ (m : ℝ) := by
    have hge : (n : ℝ) ≤ max 0 (t + 1 / 2) := le_max_of_le_right (by linarith)
    exact_mod_cast (Nat.le_floor hge)
  have hm_lt : (m : ℝ) < (n : ℝ) + 2 := by
    have hlt : max 0 (t + 1 / 2) < ((n + 2 : ℕ) : ℝ) := by
      push_cast
      exact max_lt (by positivity) (by linarith)
    have hfloor_lt : m < n + 2 := Nat.floor_lt (le_max_left 0 _) |>.mpr hlt
    exact_mod_cast hfloor_lt
  have hcases : m = n ∨ m = n + 1 := by
    have h1 : n ≤ m := by exact_mod_cast hm_ge
    have h2 : m < n + 2 := by exact_mod_cast hm_lt
    omega
  have hdist : 1 / 4 ≤ |t - (m : ℝ)| := by
    rcases hcases with hm | hm
    · rw [hm, abs_of_nonneg (by linarith)]
      linarith
    · rw [hm]
      push_cast
      rw [abs_of_nonpos (by linarith)]
      linarith
  rw [spikeDeriv_def]
  change spikeTent m t = 0
  have h8 : (1 / 8 : ℝ) ≤ 1 / 4 := by norm_num
  exact spikeTent_eq_zero_of_le_abs (((spikeW_lt_eighth m).le.trans h8).trans hdist)

private lemma spikePhi_step_bounds (n : ℕ) :
    1 ≤ spikePhi ((n + 1 : ℕ) : ℝ) - spikePhi (n : ℝ) ∧
      spikePhi ((n + 1 : ℕ) : ℝ) - spikePhi (n : ℝ) ≤ 1 + (3 / 8 : ℝ) * (2 : ℝ) ^ (-n : ℤ) := by
  have hint_full :
      IntervalIntegrable spikeDeriv MeasureTheory.volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
    continuous_spikeDeriv.intervalIntegrable _ _
  have hsub_eq :
      spikePhi ((n + 1 : ℕ) : ℝ) - spikePhi (n : ℝ) =
        1 + ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), spikeDeriv t := by
    have h1 : spikePhi ((n + 1 : ℕ) : ℝ) - spikePhi (n : ℝ) =
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (1 + spikeDeriv t) := by
      symm
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_spikePhi t)
        ((continuous_const.add continuous_spikeDeriv).intervalIntegrable _ _)
    rw [h1, intervalIntegral.integral_add intervalIntegrable_const hint_full,
      intervalIntegral.integral_const, smul_eq_mul]
    have hdiff1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hdiff1, mul_one]
  have hnn : 0 ≤ ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), spikeDeriv t :=
    intervalIntegral.integral_nonneg (by exact_mod_cast Nat.le_succ n)
      fun t _ ↦ spikeDeriv_nonneg t
  have hsplit1 :
      ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), spikeDeriv t =
        (∫ t in (n : ℝ)..((n : ℝ) + 1 / 4), spikeDeriv t) +
          (∫ t in ((n : ℝ) + 1 / 4)..((n + 1 : ℕ) : ℝ), spikeDeriv t) :=
    (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (continuous_spikeDeriv.intervalIntegrable _ _)
      (continuous_spikeDeriv.intervalIntegrable _ _)).symm
  have hsplit2 :
      ∫ t in ((n : ℝ) + 1 / 4)..((n + 1 : ℕ) : ℝ), spikeDeriv t =
        (∫ t in ((n : ℝ) + 1 / 4)..((n : ℝ) + 3 / 4), spikeDeriv t) +
          (∫ t in ((n : ℝ) + 3 / 4)..((n + 1 : ℕ) : ℝ), spikeDeriv t) :=
    (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (continuous_spikeDeriv.intervalIntegrable _ _)
      (continuous_spikeDeriv.intervalIntegrable _ _)).symm
  have hmid : ∫ t in ((n : ℝ) + 1 / 4)..((n : ℝ) + 3 / 4), spikeDeriv t = 0 := by
    have heq : Set.EqOn spikeDeriv (fun _ ↦ 0) (Set.uIcc ((n : ℝ) + 1 / 4) ((n : ℝ) + 3 / 4)) := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact spikeDeriv_eq_zero_mid ht.1 ht.2
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  have hleft :
      ∫ t in (n : ℝ)..((n : ℝ) + 1 / 4), spikeDeriv t ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-n : ℤ) := by
    have hs := (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (a := (n : ℝ)) (b := (n : ℝ) + spikeW n) (c := (n : ℝ) + 1 / 4)
      (continuous_spikeDeriv.intervalIntegrable _ _)
      (continuous_spikeDeriv.intervalIntegrable _ _)).symm
    have hL1 : ∫ t in (n : ℝ)..((n : ℝ) + spikeW n), spikeDeriv t ≤ spikeW n * spikeH n := by
      have hc := intervalIntegral.integral_const (a := (n : ℝ)) (b := (n : ℝ) + spikeW n) (spikeH n)
      rw [smul_eq_mul, add_sub_cancel_left] at hc
      rw [← hc]
      refine intervalIntegral.integral_mono_on (by linarith [spikeW_pos n])
        (continuous_spikeDeriv.intervalIntegrable _ _) intervalIntegrable_const fun t ht ↦ ?_
      have htm : |t - (n : ℝ)| < 1 / 2 := by
        rw [abs_of_nonneg (by linarith [ht.1])]
        linarith [ht.2, spikeW_lt_eighth n]
      have hfl : Nat.floor (max 0 (t + 1 / 2)) = n := floor_max_eq_of_abs_lt htm
      rw [spikeDeriv_def, hfl]
      exact spikeTent_le n t
    have hL2 : ∫ t in ((n : ℝ) + spikeW n)..((n : ℝ) + 1 / 4), spikeDeriv t = 0 := by
      have heq : Set.EqOn spikeDeriv (fun _ ↦ 0)
          (Set.uIcc ((n : ℝ) + spikeW n) ((n : ℝ) + 1 / 4)) := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith [spikeW_lt_eighth n])] at ht
        have htm : |t - (n : ℝ)| < 1 / 2 := by
          rw [abs_of_nonneg (by linarith [ht.1, spikeW_pos n])]
          linarith [ht.2]
        have hfl : Nat.floor (max 0 (t + 1 / 2)) = n := floor_max_eq_of_abs_lt htm
        rw [spikeDeriv_def, hfl]
        refine spikeTent_eq_zero_of_le_abs ?_
        rw [abs_of_nonneg (by linarith [ht.1, spikeW_pos n])]
        linarith [ht.1]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
    rw [hs, hL2, add_zero]
    exact hL1.trans_eq (spikeW_mul_spikeH n)
  have hright :
      ∫ t in ((n : ℝ) + 3 / 4)..((n + 1 : ℕ) : ℝ), spikeDeriv t ≤
        (1 / 4 : ℝ) * (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
    have hn1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hs := (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (a := (n : ℝ) + 3 / 4) (b := ((n + 1 : ℕ) : ℝ) - spikeW (n + 1))
      (c := ((n + 1 : ℕ) : ℝ))
      (continuous_spikeDeriv.intervalIntegrable _ _)
      (continuous_spikeDeriv.intervalIntegrable _ _)).symm
    have hR1 :
        ∫ t in ((n : ℝ) + 3 / 4)..(((n + 1 : ℕ) : ℝ) - spikeW (n + 1)), spikeDeriv t = 0 := by
      have hle_end : (n : ℝ) + 3 / 4 ≤ ((n + 1 : ℕ) : ℝ) - spikeW (n + 1) := by
        linarith [spikeW_lt_eighth (n + 1)]
      have heq : Set.EqOn spikeDeriv (fun _ ↦ 0)
          (Set.uIcc ((n : ℝ) + 3 / 4) (((n + 1 : ℕ) : ℝ) - spikeW (n + 1))) := by
        intro t ht
        rw [Set.uIcc_of_le hle_end] at ht
        have htm : |t - ((n + 1 : ℕ) : ℝ)| < 1 / 2 := by
          rw [abs_of_nonpos (by linarith [ht.2, spikeW_pos (n + 1)])]
          linarith [ht.1]
        have hfl : Nat.floor (max 0 (t + 1 / 2)) = n + 1 := floor_max_eq_of_abs_lt htm
        rw [spikeDeriv_def, hfl]
        refine spikeTent_eq_zero_of_le_abs ?_
        rw [abs_of_nonpos (by linarith [ht.2, spikeW_pos (n + 1)])]
        linarith [ht.2]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
    have hR2 :
        ∫ t in (((n + 1 : ℕ) : ℝ) - spikeW (n + 1))..((n + 1 : ℕ) : ℝ), spikeDeriv t ≤
          spikeW (n + 1) * spikeH (n + 1) := by
      have hc := intervalIntegral.integral_const
        (a := ((n + 1 : ℕ) : ℝ) - spikeW (n + 1)) (b := ((n + 1 : ℕ) : ℝ)) (spikeH (n + 1))
      rw [smul_eq_mul, sub_sub_cancel] at hc
      rw [← hc]
      refine intervalIntegral.integral_mono_on (by linarith [spikeW_pos (n + 1)])
        (continuous_spikeDeriv.intervalIntegrable _ _) intervalIntegrable_const fun t ht ↦ ?_
      have htm : |t - ((n + 1 : ℕ) : ℝ)| < 1 / 2 := by
        rw [abs_of_nonpos (by linarith [ht.2])]
        linarith [ht.1, spikeW_lt_eighth (n + 1)]
      have hfl : Nat.floor (max 0 (t + 1 / 2)) = n + 1 := floor_max_eq_of_abs_lt htm
      rw [spikeDeriv_def, hfl]
      exact spikeTent_le (n + 1) t
    rw [hs, hR1, zero_add]
    exact hR2.trans_eq (by simpa [Nat.cast_add, Nat.cast_one] using spikeW_mul_spikeH (n + 1))
  have hsum_zpow :
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-n : ℤ) + (1 / 4 : ℝ) * (2 : ℝ) ^ (-(n + 1 : ℤ)) =
        (3 / 8 : ℝ) * (2 : ℝ) ^ (-n : ℤ) := by
    have hzp : (2 : ℝ) ^ (-(n + 1 : ℤ)) = (2 : ℝ) ^ (-n : ℤ) * (2 : ℝ)⁻¹ := by
      have harg : (-(n + 1 : ℤ) : ℤ) = (-n : ℤ) + (-1 : ℤ) := by ring
      rw [harg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]
    rw [hzp]
    ring
  rw [hsub_eq]
  refine ⟨by linarith, ?_⟩
  rw [hsplit1, hsplit2, hmid, zero_add]
  linarith

private lemma spikePhi_nat_bounds (n : ℕ) :
    (n : ℝ) + 3 ≤ spikePhi (n : ℝ) ∧ spikePhi (n : ℝ) ≤ (n : ℝ) + 4 := by
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..(n : ℝ), spikeDeriv t :=
    intervalIntegral.integral_nonneg (Nat.cast_nonneg n) fun t _ ↦ spikeDeriv_nonneg t
  have hstep_int (k : ℕ) :
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), spikeDeriv t ≤ (3 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
    have hdiff : spikePhi ((k + 1 : ℕ) : ℝ) - spikePhi (k : ℝ) =
        1 + ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), spikeDeriv t := by
      have h1 : spikePhi ((k + 1 : ℕ) : ℝ) - spikePhi (k : ℝ) =
          ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (1 + spikeDeriv t) := by
        symm
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ hasDerivAt_spikePhi t)
          ((continuous_const.add continuous_spikeDeriv).intervalIntegrable _ _)
      rw [h1, intervalIntegral.integral_add intervalIntegrable_const
        (continuous_spikeDeriv.intervalIntegrable _ _), intervalIntegral.integral_const,
        smul_eq_mul]
      have hdiff1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      rw [hdiff1, mul_one]
    have hzp : (2 : ℝ) ^ (-k : ℤ) = (1 / 2 : ℝ) ^ k := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    linarith [(spikePhi_step_bounds k).2]
  have hsum_int :
      ∫ t in (0 : ℝ)..(n : ℝ), spikeDeriv t =
        ∑ k ∈ Finset.range n, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), spikeDeriv t := by
    simpa only [Nat.cast_zero] using
      (intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ))
        (fun k _ ↦ continuous_spikeDeriv.intervalIntegrable _ _)).symm
  have hgeom : ∑ k ∈ Finset.range n, (3 / 8 : ℝ) * (1 / 2 : ℝ) ^ k ≤ 3 / 4 := by
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) n
    have hdiv : ((1 / 2 : ℝ) ^ n - 1) / ((1 / 2 : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff_of_neg (by norm_num)]
      linarith
    linarith
  have hub : ∫ t in (0 : ℝ)..(n : ℝ), spikeDeriv t ≤ 3 / 4 := by
    rw [hsum_int]
    exact (Finset.sum_le_sum fun k _ ↦ hstep_int k).trans hgeom
  rw [spikePhi_def]
  exact ⟨by linarith, by linarith⟩

/-- `spikePhi` belongs to class `Φ` (witnessed on `[1, ∞)`). -/
theorem isClassPhi_spikePhi : IsClassPhi spikePhi := by
  refine IsClassPhi.of_deriv one_pos (fun x hx ↦ ?_)
    (fun x _ ↦ (hasDerivAt_spikePhi x).differentiableAt) ?_ (fun x _ ↦ ?_) ?_
  · have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, spikeDeriv t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ spikeDeriv_nonneg t
    rw [spikePhi_def]
    linarith
  · have heq : deriv spikePhi = fun t ↦ 1 + spikeDeriv t := funext deriv_spikePhi
    rw [heq]
    exact (continuous_const.add continuous_spikeDeriv).continuousOn
  · rw [deriv_spikePhi]
    linarith [spikeDeriv_nonneg x]
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_add (tendsto_const_nhds (x := (3 : ℝ))))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, spikeDeriv t :=
      intervalIntegral.integral_nonneg hx fun t _ ↦ spikeDeriv_nonneg t
    change x + 3 ≤ spikePhi x
    rw [spikePhi_def]
    linarith

/-- Asymptotic condition of Theorem 7* (`lim spikePhi n / (spikePhi (n+1) - spikePhi n) = +∞`)
holds for `spikePhi`. -/
theorem tendsto_spikePhi_ratio_atTop :
    Tendsto (fun n : ℕ ↦ spikePhi n / (spikePhi (n + 1) - spikePhi n)) atTop atTop := by
  have hlin : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3) / 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const two_pos
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop 1] with n _
  have hstep := spikePhi_step_bounds n
  have hnat := (spikePhi_nat_bounds n).1
  have hz : (2 : ℝ) ^ (-n : ℤ) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hdiff_pos : 0 < spikePhi ((n + 1 : ℕ) : ℝ) - spikePhi (n : ℝ) := by linarith
  have hdiff_le2 : spikePhi ((n + 1 : ℕ) : ℝ) - spikePhi (n : ℝ) ≤ 2 := by linarith
  have hpos : 0 ≤ ((n : ℝ) + 3) / 2 := by positivity
  simpa only [Nat.cast_add, Nat.cast_one] using
    div_le_div₀ (by linarith) hnat hdiff_pos hdiff_le2

private lemma spikePhi_diff_lim :
    Tendsto (fun n : ℕ ↦ spikePhi (n + 1) - spikePhi n) atTop (𝓝 1) := by
  have hub : Tendsto (fun n : ℕ ↦ 1 + (3 / 8 : ℝ) * (2 : ℝ) ^ (-n : ℤ)) atTop (𝓝 1) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hzp : (fun n : ℕ ↦ 1 + (3 / 8 : ℝ) * (2 : ℝ) ^ (-n : ℤ)) =
        fun n : ℕ ↦ 1 + (3 / 8 : ℝ) * (1 / 2 : ℝ) ^ n := by
      ext n
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [hzp]
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add ((tendsto_const_nhds (x := (3 / 8 : ℝ))).mul hpow)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub ?_ ?_
  · intro n
    simpa only [Nat.cast_add, Nat.cast_one] using (spikePhi_step_bounds n).1
  · intro n
    simpa only [Nat.cast_add, Nat.cast_one] using (spikePhi_step_bounds n).2

private lemma not_summable_const_one : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
  intro hs
  have ht := hs.tendsto_atTop_zero
  have heq : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  norm_num at heq

private lemma spikePhi_aux_seq_props :
    IsPosSeq (fun _ : ℕ ↦ (1 : ℝ)) ∧
      IsPosSeq (fun n : ℕ ↦ (n : ℝ)) ∧
      IsStrictIncSeq (fun n : ℕ ↦ (n : ℝ)) ∧
      IsUnboundedSeq (fun n : ℕ ↦ (n : ℝ)) ∧
      IsNondecSeq (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine ⟨isPosSeq_iff.mpr fun _ _ ↦ one_pos,
    isPosSeq_iff.mpr fun n hn ↦ by exact_mod_cast (by omega : 0 < n),
    isStrictIncSeq_iff.mpr fun n _ ↦ by exact_mod_cast Nat.lt_succ_self n,
    isUnboundedSeq_iff.mpr fun A ↦ ?_, isNondecSeq_iff.mpr fun _ _ ↦ le_rfl⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (max A 1)
  refine ⟨M, by exact_mod_cast ((le_max_right A 1).trans_lt hM).le, ?_⟩
  rw [abs_of_nonneg (Nat.cast_nonneg M)]
  exact ((le_max_left A 1).trans_lt hM).le

private lemma log_add_four_le_half {n : ℕ} (hn : 10 ≤ n) :
    2 * Real.log ((n : ℝ) + 4) ≤ (n : ℝ) + 1 := by
  have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) + 4 := by positivity
  have hsq_pos : 0 < Real.sqrt ((n : ℝ) + 4) := Real.sqrt_pos.mpr hpos
  have hlog : Real.log ((n : ℝ) + 4) = 2 * Real.log (Real.sqrt ((n : ℝ) + 4)) := by
    have hsq := Real.mul_self_sqrt hpos.le
    calc
      Real.log ((n : ℝ) + 4) = Real.log (Real.sqrt ((n : ℝ) + 4) * Real.sqrt ((n : ℝ) + 4)) := by
          rw [hsq]
      _ = Real.log (Real.sqrt ((n : ℝ) + 4)) + Real.log (Real.sqrt ((n : ℝ) + 4)) :=
          Real.log_mul hsq_pos.ne' hsq_pos.ne'
      _ = 2 * Real.log (Real.sqrt ((n : ℝ) + 4)) := by ring
  have hsqrt_le : Real.sqrt ((n : ℝ) + 4) ≤ ((n : ℝ) + 5) / 4 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith
  have h1 : Real.log (Real.sqrt ((n : ℝ) + 4)) ≤ Real.sqrt ((n : ℝ) + 4) - 1 :=
    Real.log_le_sub_one_of_pos hsq_pos
  linarith

private lemma tendsto_log_spikePhi_div_nat :
    Tendsto (fun n : ℕ ↦ Real.log (spikePhi n) / (n : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ (2 * Real.sqrt ((n : ℝ) + 4)) / (n : ℝ)) atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.sqrt ((n : ℝ) + 4)) atTop atTop := by
      have hmul : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * ((n : ℝ) /
          (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 4)))) atTop atTop := by
        refine Filter.Tendsto.atTop_mul_pos one_pos
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) ?_
        have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / ((n : ℝ) + 4))) atTop (𝓝 1) := by
          have hrat : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 1) := by
            have hinv : Tendsto (fun n : ℕ ↦ 1 + 4 / (n : ℝ)) atTop (𝓝 1) := by
              have h4 : Tendsto (fun n : ℕ ↦ (4 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
                simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
                  (tendsto_const_nhds (x := (4 : ℝ))).mul
                    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
              simpa only [add_zero] using tendsto_const_nhds.add h4
            have hinv' := hinv.inv₀ one_ne_zero
            rw [inv_one] at hinv'
            refine hinv'.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            field_simp [hn_ne]
          simpa only [Real.sqrt_one, Function.comp_def] using
            Real.continuous_sqrt.continuousAt.tendsto.comp hrat
        have hhalf : Tendsto (fun n : ℕ ↦ (n : ℝ) /
            (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 4))) atTop (𝓝 1) := by
          refine hlim.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hsq := Real.mul_self_sqrt hn_pos.le
          rw [Real.sqrt_div hn_pos.le, div_eq_mul_inv]
          calc
            Real.sqrt (n : ℝ) * (Real.sqrt ((n : ℝ) + 4))⁻¹
              = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
                  (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 4))⁻¹ := by
                have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
                field_simp [hs]
            _ = (n : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 4)) := by
                rw [hsq, div_eq_mul_inv]
        exact hhalf
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp [hs]
    have hinv := (tendsto_inv_atTop_zero.comp htop).const_mul 2
    rw [mul_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [Function.comp_def]
    field_simp [hn_ne]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    have hsp1 : (1 : ℝ) ≤ spikePhi n := by linarith [(spikePhi_nat_bounds n).1]
    exact div_nonneg (Real.log_nonneg hsp1) (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 1] with n _
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsp_pos : 0 < spikePhi n := by linarith [(spikePhi_nat_bounds n).1]
    have hsp_le : spikePhi n ≤ (n : ℝ) + 4 := (spikePhi_nat_bounds n).2
    have hlog_le : Real.log (spikePhi n) ≤ Real.log ((n : ℝ) + 4) := Real.log_le_log hsp_pos hsp_le
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) + 4) := Real.sqrt_pos.mpr (by positivity)
    have hlog_ub : Real.log ((n : ℝ) + 4) ≤ 2 * Real.sqrt ((n : ℝ) + 4) := by
      have hsq := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 4)
      have h1 : Real.log ((n : ℝ) + 4) = 2 * Real.log (Real.sqrt ((n : ℝ) + 4)) := by
        calc
          Real.log ((n : ℝ) + 4) =
              Real.log (Real.sqrt ((n : ℝ) + 4) * Real.sqrt ((n : ℝ) + 4)) := by rw [hsq]
          _ = Real.log (Real.sqrt ((n : ℝ) + 4)) + Real.log (Real.sqrt ((n : ℝ) + 4)) :=
              Real.log_mul hsq_pos.ne' hsq_pos.ne'
          _ = 2 * Real.log (Real.sqrt ((n : ℝ) + 4)) := by ring
      linarith [Real.log_le_sub_one_of_pos hsq_pos]
    exact div_le_div_of_nonneg_right (hlog_le.trans hlog_ub) (Nat.cast_nonneg n)

private lemma deriv_spikePhi_ratio_le (n : ℕ) :
    deriv spikePhi (n : ℝ) / deriv spikePhi ((n + 1 : ℕ) : ℝ) ≤ 3 / 4 := by
  rw [deriv_spikePhi_nat n, deriv_spikePhi_nat (n + 1)]
  push_cast
  have hexp : Real.exp ((n : ℝ) + 1 + 1) = Real.exp 1 * Real.exp ((n : ℝ) + 1) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have he1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) + 1) := Real.one_le_exp (by positivity)
  have hpos : 0 < 1 + Real.exp ((n : ℝ) + 1 + 1) := by positivity
  rw [div_le_iff₀ hpos, hexp]
  nlinarith

/-- Counterexample to the literal convergence conclusion of `Theorem 6(1)` without
`HasPhiUpperDeriv`: `phiLogTestExpr (fun _ ↦ 1) spikePhi 0 n ≥ 2` for all `n ≥ 10`, yet `a ≡ 1`
is not summable. -/
theorem counterexample_theorem6_converges :
    let a : ℕ → ℝ := fun _ ↦ 1
    IsClassPhi spikePhi ∧ IsPosSeq a ∧
      (∀ n : ℕ, 10 < n → 1 + 1 ≤ phiLogTestExpr a spikePhi 0 n) ∧
      ¬ Summable a := by
  intro a
  refine ⟨isClassPhi_spikePhi, isPosSeq_iff.mpr fun _ _ ↦ one_pos, fun n hn ↦ ?_,
    not_summable_const_one⟩
  have hn11 : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsp_ge : (14 : ℝ) ≤ spikePhi n := by linarith [(spikePhi_nat_bounds n).1]
  have hlog_pos : 0 < Real.log (spikePhi n) := Real.log_pos (by linarith)
  have hlog_ub : Real.log (spikePhi n) ≤ Real.log ((n : ℝ) + 4) :=
    Real.log_le_log (by linarith) (spikePhi_nat_bounds n).2
  have hd_ge : Real.exp ((n : ℝ) + 1) ≤ deriv spikePhi n := by
    rw [deriv_spikePhi_nat]
    linarith
  have hlog_d : (n : ℝ) + 1 ≤ Real.log (deriv spikePhi n) := by
    calc
      (n : ℝ) + 1 = Real.log (Real.exp ((n : ℝ) + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (deriv spikePhi n) := Real.log_le_log (Real.exp_pos _) hd_ge
  have hnum : 2 * Real.log (spikePhi n) ≤ Real.log (deriv spikePhi n) :=
    (mul_le_mul_of_nonneg_left hlog_ub two_pos.le).trans
      ((log_add_four_le_half (by omega : 10 ≤ n)).trans hlog_d)
  rw [phiLogTestExpr_apply, iterLogProd_zero, mul_one, Real.iteratedLog_one, le_div_iff₀ hlog_pos]
  dsimp [a]
  rw [div_one]
  linarith

/-- Counterexample to the literal convergence conclusion of `Theorem 7(1)` without
`HasPhiUpperDeriv`: `phiSchlomilchTestExpr (fun _ ↦ 1) spikePhi 0 n ≥ 2` eventually, yet
`a ≡ 1` is not summable. -/
theorem counterexample_theorem7_converges :
    let a : ℕ → ℝ := fun _ ↦ 1
    IsClassPhi spikePhi ∧ IsPosSeq a ∧
      (∃ N : ℕ, ∀ n : ℕ, N < n → 1 + 1 ≤ phiSchlomilchTestExpr a spikePhi 0 n) ∧
      ¬ Summable a := by
  intro a
  refine ⟨isClassPhi_spikePhi, isPosSeq_iff.mpr fun _ _ ↦ one_pos, ?_, not_summable_const_one⟩
  let c : ℝ := Real.log (4 / 3)
  have hc : 0 < c := Real.log_pos (by norm_num)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 4 / c < N := exists_nat_gt (4 / c)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hratio : 4 / 3 ≤ deriv spikePhi ((n + 1 : ℕ) : ℝ) / deriv spikePhi (n : ℝ) := by
    have hle := deriv_spikePhi_ratio_le n
    have hpos1 : 0 < deriv spikePhi (n : ℝ) := by rw [deriv_spikePhi_nat]; positivity
    have hpos2 : 0 < deriv spikePhi ((n + 1 : ℕ) : ℝ) := by rw [deriv_spikePhi_nat]; positivity
    rw [div_le_iff₀ hpos2] at hle
    rw [le_div_iff₀ hpos1]
    linarith
  have hlog_num : c ≤ phiSchlomilchLogRatio a spikePhi 0 n := by
    rw [phiSchlomilchLogRatio_apply, iterLogProd_zero, iterLogProd_zero, div_one, mul_one]
    simp only [a, one_mul]
    exact Real.log_le_log (by norm_num) hratio
  have hsp_n : (n : ℝ) + 3 ≤ spikePhi (n : ℝ) := (spikePhi_nat_bounds n).1
  have hsp_n1 : spikePhi ((n + 1 : ℕ) : ℝ) ≤ spikePhi (n : ℝ) + 2 := by
    have hstep := (spikePhi_step_bounds n).2
    have hz : (2 : ℝ) ^ (-n : ℤ) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    linarith
  have hsp_inc : spikePhi (n : ℝ) < spikePhi ((n + 1 : ℕ) : ℝ) := by
    linarith [(spikePhi_step_bounds n).1]
  have hden_pos : 0 < Real.log (spikePhi ((n + 1 : ℕ) : ℝ)) - Real.log (spikePhi (n : ℝ)) := by
    have hsp_pos : 0 < spikePhi (n : ℝ) := by linarith
    exact sub_pos.mpr (Real.log_lt_log hsp_pos hsp_inc)
  have hden_ub :
      Real.log (spikePhi ((n + 1 : ℕ) : ℝ)) - Real.log (spikePhi (n : ℝ)) ≤ 2 / ((n : ℝ) + 3) := by
    have hsp_pos : 0 < spikePhi (n : ℝ) := by linarith
    have hsp1_pos : 0 < spikePhi ((n + 1 : ℕ) : ℝ) := hsp_pos.trans hsp_inc
    rw [← Real.log_div hsp1_pos.ne' hsp_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hsp1_pos hsp_pos)
    have h2 : spikePhi ((n + 1 : ℕ) : ℝ) / spikePhi (n : ℝ) - 1 =
        (spikePhi ((n + 1 : ℕ) : ℝ) - spikePhi (n : ℝ)) / spikePhi (n : ℝ) := by
      field_simp [hsp_pos.ne']
    have h3 : (spikePhi ((n + 1 : ℕ) : ℝ) - spikePhi (n : ℝ)) / spikePhi (n : ℝ) ≤
        2 / ((n : ℝ) + 3) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) hsp_n
    linarith
  have hN_n : 4 / c < (n : ℝ) := hN.trans (by exact_mod_cast hn)
  have hprod : 4 ≤ c * ((n : ℝ) + 3) := by
    have h1 : 4 < c * (n : ℝ) := (div_lt_iff₀' hc).mp hN_n
    linarith
  rw [phiSchlomilchTestExpr_apply, Real.iteratedLog_one, Real.iteratedLog_one,
    le_div_iff₀ hden_pos]
  have hmul : (1 + 1 : ℝ) * (Real.log (spikePhi ((n + 1 : ℕ) : ℝ)) - Real.log (spikePhi (n : ℝ))) ≤
      2 * (2 / ((n : ℝ) + 3)) := by linarith
  have hrhs : 2 * (2 / ((n : ℝ) + 3)) ≤ c := by
    rw [show 2 * (2 / ((n : ℝ) + 3)) = 4 / ((n : ℝ) + 3) by ring, div_le_iff₀ (by positivity)]
    linarith
  exact hmul.trans (hrhs.trans hlog_num)

/-- Counterexample to the literal convergence conclusion of `Theorem 7*(1)` without
`HasPhiUpperDeriv`: `tendsto_spikePhi_ratio_atTop` holds and
`phiSchlomilchAltExpr (fun _ ↦ 1) spikePhi 0 n ≥ 2` eventually, yet `a ≡ 1` is not summable. -/
theorem counterexample_theorem7Star_converges :
    let a : ℕ → ℝ := fun _ ↦ 1
    IsClassPhi spikePhi ∧
      Tendsto (fun n : ℕ ↦ spikePhi n / (spikePhi (n + 1) - spikePhi n)) atTop atTop ∧
      IsPosSeq a ∧
      (∃ N : ℕ, ∀ n : ℕ, N < n → 1 + 1 ≤ phiSchlomilchAltExpr a spikePhi 0 n) ∧
      ¬ Summable a := by
  intro a
  refine ⟨isClassPhi_spikePhi, tendsto_spikePhi_ratio_atTop, isPosSeq_iff.mpr fun _ _ ↦ one_pos,
    ?_, not_summable_const_one⟩
  let c : ℝ := Real.log (4 / 3)
  have hc : 0 < c := Real.log_pos (by norm_num)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 4 / c < N := exists_nat_gt (4 / c)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hratio : 4 / 3 ≤ deriv spikePhi ((n + 1 : ℕ) : ℝ) / deriv spikePhi (n : ℝ) := by
    have hle := deriv_spikePhi_ratio_le n
    have hpos1 : 0 < deriv spikePhi (n : ℝ) := by rw [deriv_spikePhi_nat]; positivity
    have hpos2 : 0 < deriv spikePhi ((n + 1 : ℕ) : ℝ) := by rw [deriv_spikePhi_nat]; positivity
    rw [div_le_iff₀ hpos2] at hle
    rw [le_div_iff₀ hpos1]
    linarith
  have hlog_num : c ≤ phiSchlomilchLogRatio a spikePhi 0 n := by
    rw [phiSchlomilchLogRatio_apply, iterLogProd_zero, iterLogProd_zero, div_one, mul_one]
    simp only [a, one_mul]
    exact Real.log_le_log (by norm_num) hratio
  have hsp_n : (n : ℝ) + 3 ≤ spikePhi (n : ℝ) := (spikePhi_nat_bounds n).1
  have hz : (2 : ℝ) ^ (-n : ℤ) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hdiff_pos : 0 < spikePhi ((n + 1 : ℕ) : ℝ) - spikePhi (n : ℝ) := by
    linarith [(spikePhi_step_bounds n).1]
  have hdiff_le : spikePhi ((n + 1 : ℕ) : ℝ) - spikePhi (n : ℝ) ≤ 2 := by
    linarith [(spikePhi_step_bounds n).2]
  have hfac : ((n : ℝ) + 3) / 2 ≤
      iterLogProd 1 (spikePhi (n : ℝ)) / (spikePhi ((n + 1 : ℕ) : ℝ) - spikePhi (n : ℝ)) := by
    calc
      ((n : ℝ) + 3) / 2 ≤ spikePhi (n : ℝ) / 2 :=
        div_le_div_of_nonneg_right hsp_n two_pos.le
      _ ≤ iterLogProd 1 (spikePhi (n : ℝ)) / (spikePhi ((n + 1 : ℕ) : ℝ) - spikePhi (n : ℝ)) := by
        rw [iterLogProd_one]
        exact div_le_div_of_nonneg_left (by linarith : 0 ≤ spikePhi n) hdiff_pos hdiff_le
  have hN_n : 4 / c < (n : ℝ) := hN.trans (by exact_mod_cast hn)
  have hprod : 4 ≤ c * ((n : ℝ) + 3) := by
    have h1 : 4 < c * (n : ℝ) := (div_lt_iff₀' hc).mp hN_n
    linarith
  rw [phiSchlomilchAltExpr_apply]
  have hmul : c * (((n : ℝ) + 3) / 2) ≤
      phiSchlomilchLogRatio a spikePhi 0 n *
        (iterLogProd 1 (spikePhi (n : ℝ)) / (spikePhi ((n + 1 : ℕ) : ℝ) - spikePhi (n : ℝ))) :=
    mul_le_mul hlog_num hfac (by positivity) (le_trans hc.le hlog_num)
  linarith

/-- Counterexample to the literal convergence conclusion of `Theorem 8(1)` (`Q = 1`) without
`HasPhiUpperDeriv`: all regularity, positivity, monotonicity, unboundedness, and limit
hypotheses hold, `phiJametExpr (fun _ ↦ 1) f g φ spikePhi 0 n ≥ 2` eventually, yet `a ≡ 1` is not
summable. -/
theorem counterexample_theorem8_converges :
    let a : ℕ → ℝ := fun _ ↦ 1
    let f : ℕ → ℝ := fun n ↦ (n : ℝ)
    let φ : ℕ → ℝ := fun n ↦ (n : ℝ)
    let g : ℕ → ℝ := fun n ↦ Real.log (spikePhi n)
    IsClassPhi spikePhi ∧ IsPosSeq a ∧
      IsPosSeq f ∧ IsStrictIncSeq f ∧ IsUnboundedSeq f ∧
      IsPosSeq φ ∧ IsStrictIncSeq φ ∧ IsUnboundedSeq φ ∧
      IsPosSeq g ∧
      Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ φ n * g n / (f n * Real.iteratedLog 1 (spikePhi n))) atTop (𝓝 1) ∧
      (∃ N : ℕ, ∀ n : ℕ, N < n → 2 ≤ phiJametExpr a f g φ spikePhi 0 n) ∧
      ¬ Summable a := by
  intro a f φ g
  obtain ⟨ha_pos, hf_pos, hf_inc, hf_ub, _⟩ := spikePhi_aux_seq_props
  have hg_pos : IsPosSeq g := isPosSeq_iff.mpr fun n _ ↦ by
    dsimp [g]
    exact Real.log_pos (by linarith [(spikePhi_nat_bounds n).1])
  have hlim : Tendsto (fun n : ℕ ↦ φ n * g n / (f n * Real.iteratedLog 1 (spikePhi n)))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hlog_ne : Real.log (spikePhi (n : ℝ)) ≠ 0 := (isPosSeq_iff.mp hg_pos n hn).ne'
    dsimp [f, φ, g]
    field_simp [hn_ne, hlog_ne]
  refine ⟨isClassPhi_spikePhi, ha_pos, hf_pos, hf_inc, hf_ub, hf_pos, hf_inc, hf_ub, hg_pos,
    tendsto_log_spikePhi_div_nat, hlim, ?_, not_summable_const_one⟩
  refine ⟨256, fun n hn ↦ ?_⟩
  have hn256 : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 256 ≤ n)
  have hsp_ge : (259 : ℝ) ≤ spikePhi n := by linarith [(spikePhi_nat_bounds n).1]
  have hlog_pos : 0 < Real.log (spikePhi n) := Real.log_pos (by linarith)
  have hd_ge : Real.exp (n : ℝ) ≤ deriv spikePhi n := by
    rw [deriv_spikePhi_nat]
    have hle : Real.exp (n : ℝ) ≤ Real.exp ((n : ℝ) + 1) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hd_pos : 0 < deriv spikePhi n := (Real.exp_pos _).trans_le hd_ge
  have hinv_le : (deriv spikePhi n)⁻¹ ≤ Real.exp (-(n : ℝ)) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hd_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrpow_le : (a n / deriv spikePhi n * iterLogProd 0 (spikePhi n)) ^ (1 / φ n) ≤
      Real.exp (-1) := by
    have hbase : (a n / deriv spikePhi n * iterLogProd 0 (spikePhi n)) = (deriv spikePhi n)⁻¹ := by
      simp [a]
    rw [hbase]
    calc
      ((deriv spikePhi n)⁻¹) ^ (1 / φ n) ≤ (Real.exp (-(n : ℝ))) ^ (1 / φ n) :=
        Real.rpow_le_rpow (inv_nonneg.mpr hd_pos.le) hinv_le (div_nonneg zero_le_one hn_pos.le)
      _ = Real.exp (-(n : ℝ) * (1 / (n : ℝ))) := by rw [← Real.exp_mul]
      _ = Real.exp (-1) := by
        congr 1
        field_simp [hn_pos.ne']
  have hexp_half : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    rw [div_le_div_iff₀ (Real.exp_pos 1) two_pos]
    linarith [Real.add_one_lt_exp one_ne_zero]
  have hfac1 : 1 / 2 ≤ 1 - (a n / deriv spikePhi n * iterLogProd 0 (spikePhi n)) ^ (1 / φ n) := by
    linarith
  have hlog_ub : 4 * Real.log (spikePhi n) ≤ (n : ℝ) := by
    have hlog_add : Real.log (spikePhi n) ≤ Real.log ((n : ℝ) + 4) :=
      Real.log_le_log (by linarith) (spikePhi_nat_bounds n).2
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) + 4) := Real.sqrt_pos.mpr (by positivity)
    have hlog2 : Real.log ((n : ℝ) + 4) = 2 * Real.log (Real.sqrt ((n : ℝ) + 4)) := by
      have hsq := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 4)
      calc
        Real.log ((n : ℝ) + 4)
          = Real.log (Real.sqrt ((n : ℝ) + 4) * Real.sqrt ((n : ℝ) + 4)) := by rw [hsq]
        _ = Real.log (Real.sqrt ((n : ℝ) + 4)) + Real.log (Real.sqrt ((n : ℝ) + 4)) :=
            Real.log_mul hsq_pos.ne' hsq_pos.ne'
        _ = 2 * Real.log (Real.sqrt ((n : ℝ) + 4)) := by ring
    have hsqrt_le : Real.sqrt ((n : ℝ) + 4) ≤ ((n : ℝ) + 16) / 16 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith
    have h1 := Real.log_le_sub_one_of_pos hsq_pos
    linarith
  have hfac2 : 4 ≤ f n / g n := by
    rw [le_div_iff₀ hlog_pos]
    dsimp [f, g]
    linarith
  rw [phiJametExpr_apply]
  have hprod : (1 / 2 : ℝ) * 4 ≤
      (1 - (a n / deriv spikePhi n * iterLogProd 0 (spikePhi n)) ^ (1 / φ n)) * (f n / g n) :=
    mul_le_mul hfac1 hfac2 (by norm_num) (by linarith)
  linarith

/-- Counterexample to the literal convergence conclusion of `Theorem 8.1(1)` (`Q = +∞`) without
`HasPhiUpperDeriv`: using `φ n = n * sqrt n`, `Q = +∞` and `phiJametExpr ≥ 2` eventually, yet
`a ≡ 1` is not summable. -/
theorem counterexample_theorem8_1_converges :
    let a : ℕ → ℝ := fun _ ↦ 1
    let f : ℕ → ℝ := fun n ↦ (n : ℝ)
    let φ : ℕ → ℝ := fun n ↦ (n : ℝ) * Real.sqrt (n : ℝ)
    let g : ℕ → ℝ := fun n ↦ Real.log (spikePhi n)
    IsClassPhi spikePhi ∧ IsPosSeq a ∧
      IsPosSeq f ∧ IsStrictIncSeq f ∧ IsUnboundedSeq f ∧
      IsPosSeq φ ∧ IsStrictIncSeq φ ∧ IsUnboundedSeq φ ∧
      IsPosSeq g ∧
      Tendsto (fun n : ℕ ↦ g n / f n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ φ n * g n / (f n * Real.iteratedLog 1 (spikePhi n))) atTop atTop ∧
      (∃ N : ℕ, ∀ n : ℕ, N < n → 2 ≤ phiJametExpr a f g φ spikePhi 0 n) ∧
      ¬ Summable a := by
  intro a f φ g
  obtain ⟨ha_pos, hf_pos, hf_inc, hf_ub, _⟩ := spikePhi_aux_seq_props
  have hφ_pos : IsPosSeq φ := isPosSeq_iff.mpr fun n hn ↦
    mul_pos (isPosSeq_iff.mp hf_pos n hn) (Real.sqrt_pos.mpr (isPosSeq_iff.mp hf_pos n hn))
  have hφ_inc : IsStrictIncSeq φ := isStrictIncSeq_iff.mpr fun n hn ↦ by
    have hlt := isStrictIncSeq_iff.mp hf_inc n hn
    have hpos := isPosSeq_iff.mp hf_pos n hn
    have hpos1 : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsq_lt : Real.sqrt (n : ℝ) < Real.sqrt ((n + 1 : ℕ) : ℝ) :=
      Real.sqrt_lt_sqrt hpos.le hlt
    exact mul_lt_mul' hlt.le hsq_lt (Real.sqrt_nonneg _) hpos1
  have hφ_ub : IsUnboundedSeq φ := isUnboundedSeq_iff.mpr fun A ↦ by
    obtain ⟨M, hM1, hMA⟩ := isUnboundedSeq_iff.mp hf_ub A
    refine ⟨M, hM1, ?_⟩
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hM_ge1
    rw [abs_of_nonneg (Nat.cast_nonneg M)] at hMA
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg M) (Real.sqrt_nonneg M))]
    exact hMA.trans (le_mul_of_one_le_right (Nat.cast_nonneg M) hsq1)
  have hg_pos : IsPosSeq g := isPosSeq_iff.mpr fun n _ ↦ by
    dsimp [g]
    exact Real.log_pos (by linarith [(spikePhi_nat_bounds n).1])
  have hlim : Tendsto (fun n : ℕ ↦ φ n * g n / (f n * Real.iteratedLog 1 (spikePhi n)))
      atTop atTop := by
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    refine hsq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hlog_ne : Real.log (spikePhi (n : ℝ)) ≠ 0 := (isPosSeq_iff.mp hg_pos n hn).ne'
    dsimp [f, φ, g]
    field_simp [hn_ne, hlog_ne]
  refine ⟨isClassPhi_spikePhi, ha_pos, hf_pos, hf_inc, hf_ub, hφ_pos, hφ_inc, hφ_ub, hg_pos,
    tendsto_log_spikePhi_div_nat, hlim, ?_, not_summable_const_one⟩
  have hsqrt4 : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.sqrt (n : ℝ)) / 16) atTop atTop :=
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop).comp
      tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsqrt4.eventually_ge_atTop 2)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := ((le_max_left N 1).trans_lt hn).le
  have hn1 : 1 ≤ n := ((le_max_right N 1).trans_lt hn).le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hd_ge : Real.exp (n : ℝ) ≤ deriv spikePhi n := by
    rw [deriv_spikePhi_nat]
    linarith [Real.exp_le_exp.mpr (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)]
  have hd_pos : 0 < deriv spikePhi n := (Real.exp_pos _).trans_le hd_ge
  have hinv_le : (deriv spikePhi n)⁻¹ ≤ Real.exp (-(n : ℝ)) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hd_ge
  let u : ℝ := 1 / Real.sqrt (n : ℝ)
  have hu_pos : 0 < u := one_div_pos.mpr hsq_pos
  have hu_le1 : u ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
    exact (div_le_one hsq_pos).mpr h1
  have hrpow_le : (a n / deriv spikePhi n * iterLogProd 0 (spikePhi n)) ^ (1 / φ n) ≤
      Real.exp (-u) := by
    have hbase : a n / deriv spikePhi n * iterLogProd 0 (spikePhi n) = (deriv spikePhi n)⁻¹ := by
      simp [a]
    rw [hbase]
    calc
      ((deriv spikePhi n)⁻¹) ^ (1 / φ n) ≤ (Real.exp (-(n : ℝ))) ^ (1 / φ n) :=
        Real.rpow_le_rpow (inv_nonneg.mpr hd_pos.le) hinv_le
          (div_nonneg zero_le_one (isPosSeq_iff.mp hφ_pos n hn1).le)
      _ = Real.exp (-(n : ℝ) * (1 / ((n : ℝ) * Real.sqrt (n : ℝ)))) := by rw [← Real.exp_mul]
      _ = Real.exp (-u) := by
        congr 1
        dsimp [u]
        field_simp [hn_pos.ne', hsq_pos.ne']
  have hexp_neg_u : Real.exp (-u) ≤ (1 + u)⁻¹ := by
    rw [Real.exp_neg]
    have hexp_ge : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    exact inv_anti₀ (by linarith) hexp_ge
  have hone_sub : u / 2 ≤
      1 - (a n / deriv spikePhi n * iterLogProd 0 (spikePhi n)) ^ (1 / φ n) := by
    have h1 : u / (1 + u) ≤ 1 - (1 + u)⁻¹ := by
      have hne : 1 + u ≠ 0 := by positivity
      have heq : 1 - (1 + u)⁻¹ = u / (1 + u) := by
        field_simp [hne]
        ring
      rw [heq]
    have h2 : u / 2 ≤ u / (1 + u) :=
      div_le_div_of_nonneg_left hu_pos.le (by positivity) (by linarith)
    linarith
  have hsp_pos : 0 < spikePhi n := by linarith [(spikePhi_nat_bounds n).1]
  have hlog_pos : 0 < Real.log (spikePhi n) := (isPosSeq_iff.mp hg_pos n hn1)
  have hy_pos : 0 < Real.sqrt (Real.sqrt ((n : ℝ) + 4)) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hlog_sp : Real.log (spikePhi n) ≤ 8 * Real.sqrt (Real.sqrt (n : ℝ)) := by
    have hsp_le : spikePhi n ≤ (n : ℝ) + 4 := (spikePhi_nat_bounds n).2
    have hlog1 : Real.log (spikePhi n) ≤ Real.log ((n : ℝ) + 4) := Real.log_le_log hsp_pos hsp_le
    have hy4 : Real.sqrt (Real.sqrt ((n : ℝ) + 4)) * Real.sqrt (Real.sqrt ((n : ℝ) + 4)) =
        Real.sqrt ((n : ℝ) + 4) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
    have hz2 : Real.sqrt ((n : ℝ) + 4) * Real.sqrt ((n : ℝ) + 4) = (n : ℝ) + 4 :=
      Real.mul_self_sqrt (by positivity)
    have hlog_y : Real.log ((n : ℝ) + 4) = 4 * Real.log (Real.sqrt (Real.sqrt ((n : ℝ) + 4))) := by
      have hsq_pos : 0 < Real.sqrt ((n : ℝ) + 4) := Real.sqrt_pos.mpr (by positivity)
      calc
        Real.log ((n : ℝ) + 4)
          = Real.log (Real.sqrt ((n : ℝ) + 4) * Real.sqrt ((n : ℝ) + 4)) := by rw [hz2]
        _ = 2 * Real.log (Real.sqrt ((n : ℝ) + 4)) := by
            rw [Real.log_mul hsq_pos.ne' hsq_pos.ne']; ring
        _ = 2 * Real.log (Real.sqrt (Real.sqrt ((n : ℝ) + 4)) *
              Real.sqrt (Real.sqrt ((n : ℝ) + 4))) := by rw [hy4]
        _ = 4 * Real.log (Real.sqrt (Real.sqrt ((n : ℝ) + 4))) := by
            rw [Real.log_mul hy_pos.ne' hy_pos.ne']; ring
    have hy_le : Real.sqrt (Real.sqrt ((n : ℝ) + 4)) ≤ 2 * Real.sqrt (Real.sqrt (n : ℝ)) := by
      have h16 : (n : ℝ) + 4 ≤ 16 * (n : ℝ) := by linarith [(by exact_mod_cast hn1 : (1 : ℝ) ≤ n)]
      have h16_eq : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h4_eq : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsq1 : Real.sqrt ((n : ℝ) + 4) ≤ 4 * Real.sqrt (n : ℝ) := by
        calc
          Real.sqrt ((n : ℝ) + 4) ≤ Real.sqrt (16 * (n : ℝ)) := Real.sqrt_le_sqrt h16
          _ = Real.sqrt 16 * Real.sqrt (n : ℝ) := Real.sqrt_mul (by norm_num) _
          _ = 4 * Real.sqrt (n : ℝ) := by rw [h16_eq]
      calc
        Real.sqrt (Real.sqrt ((n : ℝ) + 4)) ≤ Real.sqrt (4 * Real.sqrt (n : ℝ)) :=
          Real.sqrt_le_sqrt hsq1
        _ = Real.sqrt 4 * Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt (Real.sqrt (n : ℝ)) := by rw [h4_eq]
    have hlog_ub := Real.log_le_sub_one_of_pos hy_pos
    linarith
  have hlower : Real.sqrt (Real.sqrt (n : ℝ)) / 16 ≤ phiJametExpr a f g φ spikePhi 0 n := by
    rw [phiJametExpr_apply]
    have hprod : (u / 2) * ((n : ℝ) / (8 * Real.sqrt (Real.sqrt (n : ℝ)))) ≤
        (1 - (a n / deriv spikePhi n * iterLogProd 0 (spikePhi n)) ^ (1 / φ n)) * (f n / g n) := by
      refine mul_le_mul hone_sub ?_ ?_ (by linarith)
      · exact div_le_div_of_nonneg_left hn_pos.le hlog_pos hlog_sp
      · exact div_nonneg hn_pos.le (by positivity)
    refine le_trans ?_ hprod
    have h4_sq : Real.sqrt (Real.sqrt (n : ℝ)) ^ 2 = Real.sqrt (n : ℝ) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have h4_pos : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.mpr hsq_pos
    have hmul_eq :
        (u / 2) * ((n : ℝ) / (8 * Real.sqrt (Real.sqrt (n : ℝ)))) =
          Real.sqrt (Real.sqrt (n : ℝ)) / 16 := by
      dsimp [u]
      calc
        (1 / Real.sqrt (n : ℝ) / 2) * ((n : ℝ) / (8 * Real.sqrt (Real.sqrt (n : ℝ))))
          = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) /
              (16 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) := by
            rw [Real.mul_self_sqrt hn_pos.le]; ring
        _ = Real.sqrt (n : ℝ) / (16 * Real.sqrt (Real.sqrt (n : ℝ))) := by
            field_simp [hsq_pos.ne']
        _ = (Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ))) /
              (16 * Real.sqrt (Real.sqrt (n : ℝ))) := by
            rw [← sq, h4_sq]
        _ = Real.sqrt (Real.sqrt (n : ℝ)) / 16 := by
            field_simp [h4_pos.ne']
    rw [← hmul_eq]
  exact (hN n hnN).trans hlower

/-- Counterexample to literal `Theorem 9(1)`, `Theorem 9.1(1)`, `Theorem 10(1)`,
`Theorem 10.1(1)`, and the convergence parts of `Remark 2` (`S = ω = 1` and `S = ω = +∞`)
without `HasPhiUpperDeriv`: all regularity and limit conditions hold, yet `a ≡ 1` is not
summable. -/
theorem counterexample_theorem9_and_10_converges :
    let a : ℕ → ℝ := fun _ ↦ 1
    let f₁ : ℕ → ℝ := fun n ↦ (n : ℝ)
    let f₂ : ℕ → ℝ := fun n ↦ Real.sqrt (n : ℝ)
    let g : ℕ → ℝ := fun _ ↦ 1
    let ζ : ℕ → ℝ := fun _ ↦ 1
    IsClassPhi spikePhi ∧ IsPosSeq a ∧
      IsPosSeq f₁ ∧ IsStrictIncSeq f₁ ∧ IsUnboundedSeq f₁ ∧
      IsPosSeq f₂ ∧ IsStrictIncSeq f₂ ∧ IsUnboundedSeq f₂ ∧
      IsPosSeq g ∧ IsPosSeq ζ ∧ IsNondecSeq ζ ∧
      Tendsto (fun n : ℕ ↦ spikePhi n / (spikePhi (n + 1) - spikePhi n)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ g n / f₁ n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ζ n * g n / f₁ n * (iterLogProd 1 (spikePhi n) /
        (spikePhi (n + 1) - spikePhi n))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ζ n * g n / (f₁ n * (Real.iteratedLog 1 (spikePhi (n + 1 : ℕ)) -
        Real.iteratedLog 1 (spikePhi n)))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ g n / f₂ n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ζ n * g n / f₂ n * (iterLogProd 1 (spikePhi n) /
        (spikePhi (n + 1) - spikePhi n))) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ ζ n * g n / (f₂ n * (Real.iteratedLog 1 (spikePhi (n + 1 : ℕ)) -
        Real.iteratedLog 1 (spikePhi n)))) atTop atTop ∧
      (∀ n : ℕ, 64 < n →
        2 ≤ phiModTestExpr a f₁ g ζ spikePhi 0 n ∧
        2 ≤ phiModOneTestExpr a f₁ g spikePhi 0 n ∧
        2 ≤ phiModTestExpr a f₂ g ζ spikePhi 0 n ∧
        2 ≤ phiModOneTestExpr a f₂ g spikePhi 0 n) ∧
      ¬ Summable a := by
  intro a f₁ f₂ g ζ
  obtain ⟨ha_pos, hf1_pos, hf1_inc, hf1_ub, hζ_nondec⟩ := spikePhi_aux_seq_props
  have hf2_pos : IsPosSeq f₂ := isPosSeq_iff.mpr fun n hn ↦
    Real.sqrt_pos.mpr (isPosSeq_iff.mp hf1_pos n hn)
  have hf2_inc : IsStrictIncSeq f₂ := isStrictIncSeq_iff.mpr fun n hn ↦
    Real.sqrt_lt_sqrt (isPosSeq_iff.mp hf1_pos n hn).le (isStrictIncSeq_iff.mp hf1_inc n hn)
  have hf2_ub : IsUnboundedSeq f₂ := isUnboundedSeq_iff.mpr fun A ↦ by
    obtain ⟨M, hM⟩ := exists_nat_gt (max ((max A 0) ^ 2) 1)
    refine ⟨M, by exact_mod_cast ((le_max_right _ _).trans_lt hM).le, ?_⟩
    rw [abs_of_nonneg (Real.sqrt_nonneg M)]
    have h1 : (max A 0) ^ 2 ≤ (M : ℝ) := ((le_max_left _ _).trans_lt hM).le
    calc
      A ≤ max A 0 := le_max_left A 0
      _ = Real.sqrt ((max A 0) ^ 2) := (Real.sqrt_sq (le_max_right A 0)).symm
      _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt h1
  have hrat1 : Tendsto (fun n : ℕ ↦ g n / f₁ n) atTop (𝓝 0) := by
    simpa only [g, f₁, one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hrat2 : Tendsto (fun n : ℕ ↦ g n / f₂ n) atTop (𝓝 0) := by
    simpa only [g, f₂, one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hdiv_nat : Tendsto (fun n : ℕ ↦ spikePhi n / (n : ℝ)) atTop (𝓝 1) := by
    have hlo : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3) / (n : ℝ)) atTop (𝓝 1) := by
      have h3 : Tendsto (fun n : ℕ ↦ 1 + 3 / (n : ℝ)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ ↦ (3 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
          simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
            (tendsto_const_nhds (x := (3 : ℝ))).mul
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        simpa only [add_zero] using tendsto_const_nhds.add hinv
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn_ne]
    have hhi : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 4) / (n : ℝ)) atTop (𝓝 1) := by
      have h4 : Tendsto (fun n : ℕ ↦ 1 + 4 / (n : ℝ)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ ↦ (4 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
          simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
            (tendsto_const_nhds (x := (4 : ℝ))).mul
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        simpa only [add_zero] using tendsto_const_nhds.add hinv
      refine h4.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn_ne]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _
      exact div_le_div_of_nonneg_right (spikePhi_nat_bounds n).1 (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 1] with n _
      exact div_le_div_of_nonneg_right (spikePhi_nat_bounds n).2 (Nat.cast_nonneg n)
  have hlim1_rem : Tendsto (fun n : ℕ ↦ ζ n * g n / f₁ n * (iterLogProd 1 (spikePhi n) /
      (spikePhi (n + 1) - spikePhi n))) atTop (𝓝 1) := by
    have hq : Tendsto (fun n : ℕ ↦ (spikePhi n / (n : ℝ)) / (spikePhi (n + 1) - spikePhi n))
        atTop (𝓝 1) := by
      have hdiv := hdiv_nat.div spikePhi_diff_lim one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp [ζ, g, f₁]
    rw [iterLogProd_one]
    ring
  have hlim2_rem : Tendsto (fun n : ℕ ↦ ζ n * g n / f₂ n * (iterLogProd 1 (spikePhi n) /
      (spikePhi (n + 1) - spikePhi n))) atTop atTop := by
    have hmul : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) *
        (ζ n * g n / f₁ n * (iterLogProd 1 (spikePhi n) /
          (spikePhi (n + 1) - spikePhi n)))) atTop atTop :=
      Filter.Tendsto.atTop_mul_pos one_pos
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hlim1_rem
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    simp only [ζ, g, f₁, f₂, iterLogProd_one, one_mul]
    calc
      Real.sqrt (n : ℝ) * ((1 : ℝ) / (n : ℝ) * (spikePhi n / (spikePhi (n + 1) - spikePhi n)))
        = (Real.sqrt (n : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) *
            (spikePhi n / (spikePhi (n + 1) - spikePhi n)) := by rw [hsq]; ring
      _ = 1 / Real.sqrt (n : ℝ) * (spikePhi n / (spikePhi (n + 1) - spikePhi n)) := by
          field_simp [hsq_ne]
  have hdiff_factor : ∀ {u : ℕ → ℝ} {l : Filter ℝ},
      Tendsto (fun n : ℕ ↦ u n * (iterLogProd 1 (spikePhi n) /
        (spikePhi (n + 1) - spikePhi n))) atTop l →
      Tendsto (fun x : ℝ × ℝ ↦ x.1 / x.2) (l ×ˢ 𝓝 (1 : ℝ)) l →
      Tendsto (fun n : ℕ ↦ u n / (Real.iteratedLog 1 (spikePhi (n + 1 : ℕ)) -
        Real.iteratedLog 1 (spikePhi n))) atTop l := by
    intro u l hu hl
    let r : ℕ → ℝ := fun n ↦
      (Real.iteratedLog 1 (spikePhi (n + 1)) - Real.iteratedLog 1 (spikePhi n)) *
        (iterLogProd 1 (spikePhi n) / (spikePhi (n + 1) - spikePhi n))
    have hr : Tendsto r atTop (𝓝 1) :=
      tendsto_iteratedLog_sub_mul_iterLogProd_div isClassPhi_spikePhi 0 tendsto_spikePhi_ratio_atTop
    have hdiv : Tendsto (fun n ↦ (u n * (iterLogProd 1 (spikePhi n) /
        (spikePhi (n + 1) - spikePhi n))) / r n) atTop l := by
      simpa only [Function.comp_def] using hl.comp (hu.prodMk hr)
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hsp_ne : iterLogProd 1 (spikePhi n) ≠ 0 := by
      rw [iterLogProd_one]
      linarith [(spikePhi_nat_bounds n).1]
    have hdiff_ne : spikePhi (n + 1) - spikePhi n ≠ 0 := by
      have h1 : 1 ≤ spikePhi ((n + 1 : ℕ) : ℝ) - spikePhi (n : ℝ) := (spikePhi_step_bounds n).1
      push_cast at h1
      linarith
    simp only [r, Nat.cast_add, Nat.cast_one]
    field_simp [hsp_ne, hdiff_ne]
  have hlim1_diff : Tendsto (fun n : ℕ ↦ ζ n * g n /
      (f₁ n * (Real.iteratedLog 1 (spikePhi (n + 1 : ℕ)) - Real.iteratedLog 1 (spikePhi n))))
      atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ ζ n * g n / (f₁ n * (Real.iteratedLog 1 (spikePhi (n + 1 : ℕ)) -
        Real.iteratedLog 1 (spikePhi n)))) = fun n ↦ (ζ n * g n / f₁ n) /
        (Real.iteratedLog 1 (spikePhi (n + 1 : ℕ)) - Real.iteratedLog 1 (spikePhi n)) := by
      ext n
      rw [div_div]
    rw [heq]
    refine hdiff_factor (u := fun n ↦ ζ n * g n / f₁ n) hlim1_rem ?_
    have h : Tendsto (fun x : ℝ × ℝ ↦ x.1 / x.2) (𝓝 (1 : ℝ) ×ˢ 𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) / 1)) :=
      tendsto_fst.div tendsto_snd one_ne_zero
    simpa only [div_one] using h
  have hlim2_diff : Tendsto (fun n : ℕ ↦ ζ n * g n /
      (f₂ n * (Real.iteratedLog 1 (spikePhi (n + 1 : ℕ)) - Real.iteratedLog 1 (spikePhi n))))
      atTop atTop := by
    have heq : (fun n : ℕ ↦ ζ n * g n / (f₂ n * (Real.iteratedLog 1 (spikePhi (n + 1 : ℕ)) -
        Real.iteratedLog 1 (spikePhi n)))) = fun n ↦ (ζ n * g n / f₂ n) /
        (Real.iteratedLog 1 (spikePhi (n + 1 : ℕ)) - Real.iteratedLog 1 (spikePhi n)) := by
      ext n
      rw [div_div]
    rw [heq]
    refine hdiff_factor (u := fun n ↦ ζ n * g n / f₂ n) hlim2_rem ?_
    have hinv : Tendsto (fun x : ℝ × ℝ ↦ x.2⁻¹) (atTop ×ˢ 𝓝 (1 : ℝ)) (𝓝 1) := by
      simpa only [inv_one] using
        (tendsto_snd (f := atTop) (g := 𝓝 (1 : ℝ))).inv₀ one_ne_zero
    have h1 : Tendsto (fun x : ℝ × ℝ ↦ x.1 * x.2⁻¹) (atTop ×ˢ 𝓝 (1 : ℝ)) atTop :=
      Filter.Tendsto.atTop_mul_pos one_pos tendsto_fst hinv
    simpa only [div_eq_mul_inv] using h1
  have hP : ∀ n : ℕ, 64 < n →
      2 ≤ phiModTestExpr a f₁ g ζ spikePhi 0 n ∧
      2 ≤ phiModOneTestExpr a f₁ g spikePhi 0 n ∧
      2 ≤ phiModTestExpr a f₂ g ζ spikePhi 0 n ∧
      2 ≤ phiModOneTestExpr a f₂ g spikePhi 0 n := fun n hn ↦ by
    have hfac : 1 / 4 ≤ 1 - (a (n + 1) / a n) * (deriv spikePhi n / deriv spikePhi (n + 1 : ℕ)) *
        (iterLogProd 0 (spikePhi (n + 1 : ℕ)) / iterLogProd 0 (spikePhi n)) := by
      rw [iterLogProd_zero, iterLogProd_zero, div_one, mul_one]
      dsimp [a]
      rw [one_mul]
      linarith [deriv_spikePhi_ratio_le n]
    have hf1_ge : 8 ≤ f₁ n / g n := by
      dsimp [f₁, g]
      rw [div_one]
      have : (64 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      linarith
    have hf2_ge : 8 ≤ f₂ n / g n := by
      dsimp [f₂, g]
      rw [div_one]
      have h64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 64 ≤ n)
      have h64_eq : Real.sqrt 64 = 8 := by
        rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc
        (8 : ℝ) = Real.sqrt 64 := h64_eq.symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt h64
    have h1 : 2 ≤ (1 - (a (n + 1) / a n) * (deriv spikePhi n / deriv spikePhi (n + 1 : ℕ)) *
        (iterLogProd 0 (spikePhi (n + 1 : ℕ)) / iterLogProd 0 (spikePhi n))) * (f₁ n / g n) := by
      have hm := mul_le_mul hfac hf1_ge (by norm_num) (by linarith)
      linarith
    have h2 : 2 ≤ (1 - (a (n + 1) / a n) * (deriv spikePhi n / deriv spikePhi (n + 1 : ℕ)) *
        (iterLogProd 0 (spikePhi (n + 1 : ℕ)) / iterLogProd 0 (spikePhi n))) * (f₂ n / g n) := by
      have hm := mul_le_mul hfac hf2_ge (by norm_num) (by linarith)
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [phiModTestExpr_apply, ζ, div_one, Real.rpow_one, mul_assoc] using h1
    · simpa only [phiModOneTestExpr_apply, mul_assoc] using h1
    · simpa only [phiModTestExpr_apply, ζ, div_one, Real.rpow_one, mul_assoc] using h2
    · simpa only [phiModOneTestExpr_apply, mul_assoc] using h2
  exact ⟨isClassPhi_spikePhi, ha_pos, hf1_pos, hf1_inc, hf1_ub, hf2_pos, hf2_inc, hf2_ub,
    ha_pos, ha_pos, hζ_nondec, tendsto_spikePhi_ratio_atTop, hrat1, hlim1_rem, hlim1_diff,
    hrat2, hlim2_rem, hlim2_diff, hP, not_summable_const_one⟩

end Papers.arxiv_2502_15753

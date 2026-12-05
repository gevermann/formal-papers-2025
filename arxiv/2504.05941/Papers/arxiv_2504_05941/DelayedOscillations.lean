module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang Tong, Christian Grussler, Michelle S.
   Chong, "Self-sustained oscillations in discrete-time relay feedback systems",
   arXiv:2504.05941, https://arxiv.org/abs/2504.05941. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2504_05941/README.md.
-/

public import Papers.arxiv_2504_05941.OpenLoopAndNonOscillation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Data.Fin.Basic

/-!
# Delayed Self-Oscillations and Period Bounds

This module formalizes the delayed relay feedback oscillation bounds and period-`2 * P_d`
characterization from Section 5.3 of Kang Tong, Christian Grussler, and Michelle S. Chong,
*Self-sustained oscillations in discrete-time relay feedback systems* (`arXiv:2504.05941`):

* `settlingTime` (`P_s` in `main.tex:330-333`): the least `t : ℕ` where the tail impulse sum
  `∑_{k=t}^∞ g₀(k)` falls strictly below the prefix sum `∑_{k=0}^{t-1} g₀(k)`, together with
  `exists_settlingTime`, `one_le_settlingTime`, `settlingTime_lt`, `settlingTime_le_of_lt`, and
  `settlingTime_ge_mono`.
* Block normalization for delayed oscillations (`exists_fourBlockSign_of_isDelayedSelfOscillation`,
  `delayed_fourBlock_pos_of_lt`, `delayed_fourBlock_eval`): combining `thm_osci_pres_open_loop`
  with cyclic shift invariance reduces any unimodal delayed self-oscillation to a balanced
  four-block sign pattern `fourBlockSign p z₁ p z₂`.
* `thm_bound_max_osc` (`\label{thm:bound_max_osc}`, `main.tex:325-340`): for `1 ≤ P_d`,
  `IsMonoDecImpulse g₀`, `0 < g₀ 0`, and `P_d ≤ P`, every unimodal delayed self-oscillation has
  period satisfying `2 * P_d ≤ P ≤ 2 * (P_d + settlingTime g₀)`, with complete `P = 2 * P_d`
  characterizations (`thm_bound_max_osc_two_mul_shift`,
  `conv_pos_of_isDelayedSelfOscillation_two_mul`, `delayed_twoBlockSign_witness`,
  `exists_isDelayedSelfOscillation_two_mul_of_conv_pos`, and `thm_bound_max_osc_two_mul_iff`).
* `rem_no_oscillation_between_delay_and_two_delay` (`main.tex:341-343`): nonexistence of unimodal
  delayed self-oscillations for `P_d ≤ P < 2 * P_d`.

## Source correspondence

* `main.tex`:
  - Theorem `thm:bound_max_osc` (`main.tex:325-340`, proof `main.tex:759-798`) ->
    `settlingTime`, `thm_bound_max_osc`, `thm_bound_max_osc_two_mul_shift`,
    `thm_bound_max_osc_two_mul_iff`
  - Remark (`main.tex:341-343`) -> `rem_no_oscillation_between_delay_and_two_delay`

## Formalization Notes

* The proof text at `main.tex:797` omits a minus sign in
  `C_{g₀}(sign u)(0) = -u^{2P_d}_{P_d+1} > 0` (`u^{2P_d}_{P_d+1} < 0`); `thm_bound_max_osc`
  holds as stated.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_05941

/-! ### 1. Settling Time `P_s` -/

section SettlingTime

/-- Settling time `P_s` of a causal impulse response `g₀` (`main.tex:330-333`): the least `t : ℕ`
such that `∑_{k=t}^∞ g₀(k) < ∑_{k=0}^{t-1} g₀(k)` (and `0` if no such `t` exists). -/
noncomputable def settlingTime (g₀ : ℤ → ℝ) : ℕ := by
  classical
  exact if h : ∃ t : ℕ, (∑' k : ℕ, g₀ ((t + k : ℕ) : ℤ)) < ∑ k ∈ Finset.range t, g₀ (k : ℤ)
    then Nat.find h else 0

/-- Under `IsMonoDecImpulse g₀` and `0 < g₀ 0`, there exists `t : ℕ` whose tail sum is strictly
less than its prefix sum. -/
theorem exists_settlingTime {g₀ : ℤ → ℝ} (hg₀ : IsMonoDecImpulse g₀) (hg₀0 : 0 < g₀ 0) :
    ∃ t : ℕ, (∑' k : ℕ, g₀ ((t + k : ℕ) : ℤ)) < ∑ k ∈ Finset.range t, g₀ (k : ℤ) := by
  let f : ℕ → ℝ := fun k ↦ g₀ (k : ℤ)
  have hf_sum : Summable f := hg₀.summable_nat
  have hS_pos : 0 < ∑' k : ℕ, f k :=
    lt_of_lt_of_le hg₀0 (hf_sum.le_tsum 0 fun k _ ↦ hg₀.nonneg (k : ℤ))
  have htend : Filter.Tendsto (fun t : ℕ ↦ ∑ k ∈ Finset.range t, f k)
      Filter.atTop (nhds (∑' k : ℕ, f k)) := hf_sum.tendsto_sum_tsum_nat
  obtain ⟨t, ht⟩ := (htend.eventually (eventually_gt_nhds (half_lt_self hS_pos))).exists
  refine ⟨t, ?_⟩
  have hsplit := hf_sum.sum_add_tsum_nat_add t
  have htail : (∑' k : ℕ, g₀ ((t + k : ℕ) : ℤ)) = ∑' k : ℕ, f (k + t) := by
    congr 1; ext k; simp [f, add_comm]
  rw [htail]
  change (∑' k : ℕ, f (k + t)) < ∑ k ∈ Finset.range t, f k
  linarith

/-- Under `IsMonoDecImpulse g₀` and `0 < g₀ 0`, the settling time is at least `1`. -/
theorem one_le_settlingTime {g₀ : ℤ → ℝ} (hg₀ : IsMonoDecImpulse g₀) (hg₀0 : 0 < g₀ 0) :
    1 ≤ settlingTime g₀ := by
  classical
  unfold settlingTime
  split_ifs with h
  · by_contra hlt
    have h0 : Nat.find h = 0 := by omega
    have hspec := Nat.find_spec h
    rw [h0] at hspec
    simp only [zero_add, Finset.range_zero, Finset.sum_empty] at hspec
    have hS_pos : 0 < ∑' k : ℕ, g₀ (k : ℤ) :=
      lt_of_lt_of_le hg₀0 (hg₀.summable_nat.le_tsum 0 fun k _ ↦ hg₀.nonneg (k : ℤ))
    exact not_lt_of_gt hS_pos hspec
  · exact absurd (exists_settlingTime hg₀ hg₀0) h

/-- At `t = settlingTime g₀`, the tail sum is strictly less than the prefix sum. -/
theorem settlingTime_lt {g₀ : ℤ → ℝ} (hg₀ : IsMonoDecImpulse g₀) (hg₀0 : 0 < g₀ 0) :
    (∑' k : ℕ, g₀ ((settlingTime g₀ + k : ℕ) : ℤ)) <
      ∑ k ∈ Finset.range (settlingTime g₀), g₀ (k : ℤ) := by
  classical
  unfold settlingTime
  split_ifs with h
  · exact Nat.find_spec h
  · exact absurd (exists_settlingTime hg₀ hg₀0) h

/-- Minimality of `settlingTime g₀`: any `t` whose tail sum is strictly less than its prefix sum
satisfies `settlingTime g₀ ≤ t`. -/
theorem settlingTime_le_of_lt {g₀ : ℤ → ℝ} {t : ℕ}
    (ht : (∑' k : ℕ, g₀ ((t + k : ℕ) : ℤ)) < ∑ k ∈ Finset.range t, g₀ (k : ℤ)) :
    settlingTime g₀ ≤ t := by
  classical
  unfold settlingTime
  split_ifs with h
  · exact Nat.find_min' h ht
  · exact absurd ⟨t, ht⟩ h

/-- Monotonicity above `settlingTime g₀`: for every `t ≥ settlingTime g₀`, the tail sum from `t`
remains strictly less than the prefix sum up to `t - 1`. -/
theorem settlingTime_ge_mono {g₀ : ℤ → ℝ} (hg₀ : IsMonoDecImpulse g₀) (hg₀0 : 0 < g₀ 0)
    {t : ℕ} (ht : settlingTime g₀ ≤ t) :
    (∑' k : ℕ, g₀ ((t + k : ℕ) : ℤ)) < ∑ k ∈ Finset.range t, g₀ (k : ℤ) := by
  let f : ℕ → ℝ := fun k ↦ g₀ (k : ℤ)
  have hf_sum : Summable f := hg₀.summable_nat
  have hpref : ∑ k ∈ Finset.range (settlingTime g₀), f k ≤ ∑ k ∈ Finset.range t, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht) fun k _ _ ↦ hg₀.nonneg (k : ℤ)
  have hs_lt := settlingTime_lt hg₀ hg₀0
  have hsplit_s := hf_sum.sum_add_tsum_nat_add (settlingTime g₀)
  have hsplit_t := hf_sum.sum_add_tsum_nat_add t
  have htail_s : (∑' k : ℕ, g₀ ((settlingTime g₀ + k : ℕ) : ℤ)) =
      ∑' k : ℕ, f (k + settlingTime g₀) := by congr 1; ext k; simp [f, add_comm]
  have htail_t : (∑' k : ℕ, g₀ ((t + k : ℕ) : ℤ)) = ∑' k : ℕ, f (k + t) := by
    congr 1; ext k; simp [f, add_comm]
  rw [htail_t]
  rw [htail_s] at hs_lt
  change (∑' k : ℕ, f (k + t)) < ∑ k ∈ Finset.range t, f k
  change (∑' k : ℕ, f (k + settlingTime g₀)) < ∑ k ∈ Finset.range (settlingTime g₀), f k at hs_lt
  linarith

end SettlingTime

/-! ### 2. Block Normalization for Delayed Oscillations -/

section DelayedBlockNormalization

private lemma periodic_add_mul {x : ℤ → ℝ} {P : ℕ} (hx : Function.Periodic x (P : ℤ))
    (t m : ℤ) : x (t + m * (P : ℤ)) = x t := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have heq : t + (k + 1) * (P : ℤ) = (t + k * (P : ℤ)) + (P : ℤ) := by ring
    rw [heq, hx]
    exact ih
  | pred k ih =>
    have hstep := hx (t + (-k - 1) * (P : ℤ))
    have heq : t + (-k - 1) * (P : ℤ) + (P : ℤ) = t + (-k) * (P : ℤ) := by ring
    rw [heq] at hstep
    exact hstep.symm.trans ih

private lemma isDelayedSelfOscillation_congr_period {P Q P_d : ℕ} (hPQ : P = Q)
    {g₀ u : ℤ → ℝ} :
    IsDelayedSelfOscillation P P_d g₀ u ↔ IsDelayedSelfOscillation Q P_d g₀ u := by
  subst hPQ; exact Iff.rfl

private lemma isUnimodalOscillationPattern_congr_period {P Q : ℕ} (hPQ : P = Q)
    {u : ℤ → ℝ} :
    IsUnimodalOscillationPattern P u ↔ IsUnimodalOscillationPattern Q u := by
  subst hPQ; exact Iff.rfl

private lemma posCount_comp_equiv {n : ℕ} (v : Fin n → ℝ) (e : Fin n ≃ Fin n) :
    posCount (v ∘ e) = posCount v := by
  classical
  rw [posCount_def, posCount_def]
  refine Finset.card_bij (fun i _ ↦ e i) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ e.injective h) fun j hj ↦ ⟨e.symm j, by simpa using hj, by simp⟩

private lemma negCount_comp_equiv {n : ℕ} (v : Fin n → ℝ) (e : Fin n ≃ Fin n) :
    negCount (v ∘ e) = negCount v := by
  classical
  rw [negCount_def, negCount_def]
  refine Finset.card_bij (fun i _ ↦ e i) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ e.injective h) fun j hj ↦ ⟨e.symm j, by simpa using hj, by simp⟩

/-- For any delayed self-oscillation `u`, `truncation P u` is a cyclic shift of
`truncation P (openLoop g₀ u)`, so their positive and negative entry counts coincide. -/
theorem posCount_negCount_truncation_eq_openLoop_of_isDelayedSelfOscillation
    {P P_d : ℕ} {g₀ u : ℤ → ℝ} (hg₀ : Memℓp g₀ 1)
    (hu_del : IsDelayedSelfOscillation P P_d g₀ u) :
    posCount (truncation P u) = posCount (truncation P (openLoop g₀ u)) ∧
      negCount (truncation P u) = negCount (truncation P (openLoop g₀ u)) := by
  have hper_o : Function.Periodic (openLoop g₀ u) (P : ℤ) :=
    periodic_openLoop hg₀ hu_del.pos_period hu_del.periodic
  have hu_shift : truncation P u =
      truncation P (openLoop g₀ u) ∘ ⇑(finRotate P ^ P_d).symm := by
    have h1 : truncation P u = truncation P (fun t ↦ openLoop g₀ u (t - (P_d : ℤ))) := by
      ext i
      simp [truncation_apply, openLoop_apply, hu_del.fixed_point (i : ℤ)]
    rw [h1, truncation_shift_sub hper_o P_d]
    ext i
    rw [Matrix.cyclicBackShiftMatrix_pow_mulVec]
    rfl
  rw [hu_shift]
  exact ⟨posCount_comp_equiv _ _, negCount_comp_equiv _ _⟩

/-- Every unimodal delayed self-oscillation has equal positive and negative entry counts in a
period. -/
theorem posCount_eq_negCount_of_isDelayedSelfOscillation {P P_d : ℕ} {g₀ u : ℤ → ℝ}
    (hg₀ : IsMonoDecImpulse g₀) (hu_del : IsDelayedSelfOscillation P P_d g₀ u)
    (hu_uni : IsUnimodalOscillationPattern P u) :
    posCount (truncation P u) = negCount (truncation P u) := by
  obtain ⟨hp_eq, hn_eq⟩ :=
    posCount_negCount_truncation_eq_openLoop_of_isDelayedSelfOscillation hg₀.memℓp hu_del
  exact (thm_osci_pres_open_loop hu_uni.one_lt_period hg₀ hu_uni hp_eq hn_eq).1

/-- Any unimodal delayed self-oscillation `u` shifts to a unimodal delayed self-oscillation `u'`
whose relay vector is `fourBlockSign p z₁ p z₂` with `1 ≤ p` and `z₁, z₂ ≤ 1`. -/
theorem exists_fourBlockSign_of_isDelayedSelfOscillation {P P_d : ℕ} {g₀ u : ℤ → ℝ}
    (hg₀ : IsMonoDecImpulse g₀) (hu_del : IsDelayedSelfOscillation P P_d g₀ u)
    (hu_uni : IsUnimodalOscillationPattern P u) :
    ∃ (k : Fin P) (p z₁ z₂ : ℕ) (hsum : p + z₁ + p + z₂ = P),
      1 ≤ p ∧ z₁ ≤ 1 ∧ z₂ ≤ 1 ∧
      IsDelayedSelfOscillation P P_d g₀ (fun t ↦ u (t + (k.1 : ℤ))) ∧
      IsUnimodalOscillationPattern P (fun t ↦ u (t + (k.1 : ℤ))) ∧
      relayVec (truncation P (fun t ↦ u (t + (k.1 : ℤ)))) =
        fun i : Fin P ↦ fourBlockSign p z₁ p z₂ (Fin.cast hsum.symm i) := by
  have hbal := posCount_eq_negCount_of_isDelayedSelfOscillation hg₀ hu_del hu_uni
  obtain ⟨k, p, z₁, z₂, hsum, hp, hz1, hz2, hrot⟩ :=
    exists_fourBlockSign_of_isUnimodal_of_posCount_eq_negCount hu_uni hbal
  refine ⟨k, p, z₁, z₂, hsum, hp, hz1, hz2, hu_del.shift (k.1 : ℤ), hu_uni.shift (k.1 : ℤ), ?_⟩
  rw [truncation_shift_add hu_uni.periodic k.1, relayVec_comp_finRotate_pow, hrot]

/-- Positivity on the first positive block of a normalized four-block delayed self-oscillation:
if `t % (p + z₁ + p + z₂) < p`, then `0 < u t`. -/
theorem delayed_fourBlock_pos_of_lt {p z₁ z₂ P_d : ℕ} {g₀ u : ℤ → ℝ}
    (hu_del : IsDelayedSelfOscillation (p + z₁ + p + z₂) P_d g₀ u)
    (hsign : relayVec (truncation (p + z₁ + p + z₂) u) = fourBlockSign p z₁ p z₂)
    {t : ℕ} (ht : t % (p + z₁ + p + z₂) < p) :
    0 < u (t : ℤ) := by
  let P := p + z₁ + p + z₂
  let i : Fin P := ⟨t % P, Nat.mod_lt t hu_del.pos_period⟩
  have hper : u (t : ℤ) = u (i.1 : ℤ) := by rw [periodic_eq_mod hu_del.periodic (t : ℤ)]; rfl
  rw [hper]
  have hrel := congrFun hsign i
  simp only [relayVec_apply, truncation_apply, fourBlockSign_apply] at hrel
  have hi : i.1 < p := ht
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hrel
  exact relay_pos_iff.mp (hrel ▸ zero_lt_one)

private lemma delayed_fourBlock_nonneg_of_outside_neg {p z₁ z₂ P_d : ℕ} {g₀ u : ℤ → ℝ}
    (hu_del : IsDelayedSelfOscillation (p + z₁ + p + z₂) P_d g₀ u)
    (hsign : relayVec (truncation (p + z₁ + p + z₂) u) = fourBlockSign p z₁ p z₂)
    {t : ℕ} (ht : t % (p + z₁ + p + z₂) < p + z₁ ∨ p + z₁ + p ≤ t % (p + z₁ + p + z₂)) :
    0 ≤ u (t : ℤ) := by
  let P := p + z₁ + p + z₂
  let i : Fin P := ⟨t % P, Nat.mod_lt t hu_del.pos_period⟩
  have hi_val : i.1 = t % (p + z₁ + p + z₂) := rfl
  have hper : u (t : ℤ) = u (i.1 : ℤ) := by rw [periodic_eq_mod hu_del.periodic (t : ℤ)]; rfl
  rw [hper]
  have hrel := congrFun hsign i
  simp only [relayVec_apply, truncation_apply, fourBlockSign_apply] at hrel
  rcases ht with h1 | h2
  · rcases lt_or_ge i.1 p with hp_lt | hp_ge
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp_lt h] at hrel
      exact (relay_pos_iff.mp (hrel ▸ zero_lt_one)).le
    · have hi1 : i.1 < p + z₁ := by rw [hi_val]; exact h1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd hp_ge (not_le_of_gt h),
        ite_eq_left_iff.mpr fun h ↦ absurd hi1 h] at hrel
      exact (relay_eq_zero_iff.mp hrel).symm.le
  · have hn1 : ¬ i.1 < p := by rw [hi_val]; omega
    have hn2 : ¬ i.1 < p + z₁ := by rw [hi_val]; omega
    have hn3 : ¬ i.1 < p + z₁ + p := by rw [hi_val]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hn2,
      ite_eq_right_iff.mpr fun h ↦ absurd h hn3] at hrel
    exact (relay_eq_zero_iff.mp hrel).symm.le

/-- Evaluation formula for a normalized four-block delayed self-oscillation: at index `m + P_d`,
`u` equals minus the `m`-th entry of `Matrix.circulant (fourBlockSign p z₁ p z₂) *ᵥ gbar`. -/
theorem delayed_fourBlock_eval {p z₁ z₂ P_d : ℕ} {g₀ u : ℤ → ℝ}
    (hg₀ : IsMonoDecImpulse g₀)
    (hu_del : IsDelayedSelfOscillation (p + z₁ + p + z₂) P_d g₀ u)
    (hsign : relayVec (truncation (p + z₁ + p + z₂) u) = fourBlockSign p z₁ p z₂)
    (m : Fin (p + z₁ + p + z₂)) :
    u ((m.1 + P_d : ℕ) : ℤ) =
      -((Matrix.circulant (fourBlockSign p z₁ p z₂) *ᵥ
        truncation (p + z₁ + p + z₂) (periodicSum g₀ (p + z₁ + p + z₂))) m) := by
  let P := p + z₁ + p + z₂
  have hs_per : Function.Periodic (fun s : ℤ ↦ relay (u s)) (P : ℤ) :=
    fun s ↦ congrArg relay (hu_del.periodic s)
  have hconv := (truncation_conv_eq_circulant hg₀.memℓp hu_del.pos_period hs_per).2
  rw [← relayVec_truncation, hsign] at hconv
  have hm := congrFun hconv m
  simp only [truncation_apply] at hm
  rw [← hm, hu_del.fixed_point ((m.1 + P_d : ℕ) : ℤ)]
  congr 2; push_cast; ring

end DelayedBlockNormalization

/-! ### 3. Main Theorem `thm_bound_max_osc` and Period `2 * P_d` Characterization -/

section BoundMaxOsc

private lemma circulant_fourBlockSign_pos_at_pred {p z₁ z₂ : ℕ} (hp : 1 ≤ p)
    {gbar : Fin (p + z₁ + p + z₂) → ℝ} (hanti : StrictAnti gbar) :
    0 < (Matrix.circulant (fourBlockSign p z₁ p z₂) *ᵥ gbar) ⟨p - 1, by omega⟩ := by
  let i₀ : Fin (p + z₁ + p + z₂) := ⟨p - 1, by omega⟩
  rw [circulant_fourBlockSign_mulVec_apply, sub_pos]
  refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun j _ ↦ hanti ?_
  rw [Fin.lt_def,
    Fin.coe_sub_iff_le.mpr (by change j.1 ≤ i₀.1; dsimp [i₀]; omega),
    Fin.coe_sub_iff_lt.mpr (by change i₀.1 < p + z₁ + j.1; dsimp [i₀]; omega)]
  dsimp [i₀]; omega

private lemma circulant_fourBlockSign_pos_at_p {p z₂ : ℕ} (hp : 1 ≤ p)
    {gbar : Fin (p + 1 + p + z₂) → ℝ} (hanti : StrictAnti gbar) :
    0 < (Matrix.circulant (fourBlockSign p 1 p z₂) *ᵥ gbar) ⟨p, by omega⟩ := by
  let i₁ : Fin (p + 1 + p + z₂) := ⟨p, by omega⟩
  rw [circulant_fourBlockSign_mulVec_apply, sub_pos]
  refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun j _ ↦ hanti ?_
  rw [Fin.lt_def,
    Fin.coe_sub_iff_le.mpr (by change j.1 ≤ i₁.1; dsimp [i₁]; omega),
    Fin.coe_sub_iff_lt.mpr (by change i₁.1 < p + 1 + j.1; dsimp [i₁]; omega)]
  dsimp [i₁]; omega

private lemma nat_mod_eq_sub_of_le_lt {a P : ℕ} (h1 : P ≤ a) (h2 : a < P + P) :
    a % P = a - P := by
  have ha : a = (a - P) + P := by omega
  nth_rw 1 [ha]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma delayed_fourBlock_lower_bound {p z₁ z₂ P_d : ℕ}
    (hp : 1 ≤ p) (hz1 : z₁ ≤ 1) (hz2 : z₂ ≤ 1)
    (_hPd : 1 ≤ P_d) (hPdP : P_d ≤ p + z₁ + p + z₂)
    {g₀ u : ℤ → ℝ} (hg₀ : IsMonoDecImpulse g₀) (hg₀0 : 0 < g₀ 0)
    (hu_del : IsDelayedSelfOscillation (p + z₁ + p + z₂) P_d g₀ u)
    (hsign : relayVec (truncation (p + z₁ + p + z₂) u) = fourBlockSign p z₁ p z₂) :
    2 * P_d ≤ p + z₁ + p + z₂ ∧
      (p + z₁ + p + z₂ = 2 * P_d → z₁ = 0 ∧ z₂ = 0 ∧ p = P_d) := by
  let P := p + z₁ + p + z₂
  have hanti : StrictAnti (truncation P (periodicSum g₀ P)) :=
    hg₀.strictAnti_periodicSum_of_zero_lt hg₀0 hu_del.pos_period
  have hlow : 2 * P_d ≤ P := by
    by_contra hlt
    push Not at hlt
    rcases (by omega : z₁ = 0 ∨ z₁ = 1) with rfl | rfl
    · have hy_pos := circulant_fourBlockSign_pos_at_pred hp hanti
      have hu_neg : u (((p - 1) + P_d : ℕ) : ℤ) < 0 := by
        rw [delayed_fourBlock_eval hg₀ hu_del hsign ⟨p - 1, by omega⟩]; linarith
      have hmod : ((p - 1 + P_d) % P < p + 0) ∨ (p + 0 + p ≤ (p - 1 + P_d) % P) := by
        rcases lt_or_ge (p - 1 + P_d) P with hltP | hgeP
        · rw [Nat.mod_eq_of_lt hltP]; right; dsimp [P] at hlt hltP ⊢; omega
        · rw [nat_mod_eq_sub_of_le_lt hgeP (by dsimp [P] at hPdP ⊢; omega)]
          left; dsimp [P] at hPdP ⊢; omega
      exact not_lt_of_ge (delayed_fourBlock_nonneg_of_outside_neg hu_del hsign hmod) hu_neg
    · rcases (by omega : z₂ = 0 ∨ z₂ = 1) with rfl | rfl
      · have hy_pos := circulant_fourBlockSign_pos_at_p hp hanti
        have hu_neg : u ((p + P_d : ℕ) : ℤ) < 0 := by
          rw [delayed_fourBlock_eval hg₀ hu_del hsign ⟨p, by omega⟩]; linarith
        have hP_le : P ≤ p + P_d := by dsimp [P] at hlt ⊢; omega
        have hmod : (p + P_d) % P < p + 1 := by
          rw [nat_mod_eq_sub_of_le_lt hP_le (by dsimp [P] at hPdP ⊢; omega)]
          dsimp [P] at hPdP ⊢; omega
        exact not_lt_of_ge
          (delayed_fourBlock_nonneg_of_outside_neg hu_del hsign (Or.inl hmod)) hu_neg
      · have hy_pos := circulant_fourBlockSign_pos_at_pred (z₁ := 1) (z₂ := 1) hp hanti
        have hu_neg : u (((p - 1) + P_d : ℕ) : ℤ) < 0 := by
          rw [delayed_fourBlock_eval hg₀ hu_del hsign ⟨p - 1, by omega⟩]; linarith
        have hmod : ((p - 1 + P_d) % P < p + 1) ∨ (p + 1 + p ≤ (p - 1 + P_d) % P) := by
          rcases lt_or_ge (p - 1 + P_d) P with hltP | hgeP
          · rw [Nat.mod_eq_of_lt hltP]; right; dsimp [P] at hlt hltP ⊢; omega
          · rw [nat_mod_eq_sub_of_le_lt hgeP (by dsimp [P] at hPdP ⊢; omega)]
            left; dsimp [P] at hPdP ⊢; omega
        exact not_lt_of_ge (delayed_fourBlock_nonneg_of_outside_neg hu_del hsign hmod) hu_neg
  refine ⟨hlow, fun heq ↦ ?_⟩
  rcases (by omega : z₁ = 0 ∧ z₂ = 0 ∨ z₁ = 1 ∧ z₂ = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, by omega⟩
  · exfalso
    have hy_pos := circulant_fourBlockSign_pos_at_p (z₂ := 1) hp hanti
    have hu_neg : u ((p + P_d : ℕ) : ℤ) < 0 := by
      rw [delayed_fourBlock_eval hg₀ hu_del hsign ⟨p, by omega⟩]; linarith
    have hpd_eq : p + P_d = p + 1 + p := by omega
    have hmod_eq : (p + P_d) % P = p + 1 + p := by
      rw [hpd_eq, Nat.mod_eq_of_lt (by dsimp [P]; omega)]
    exact not_lt_of_ge
      (delayed_fourBlock_nonneg_of_outside_neg hu_del hsign (Or.inr hmod_eq.ge)) hu_neg

private lemma tsum_comp_le_tsum_of_inj_nat {α : Type*} (e : α → ℕ) (he : Function.Injective e)
    {h : ℕ → ℝ} (hh_nn : ∀ n : ℕ, 0 ≤ h n) (hh_sum : Summable h) :
    (∑' a : α, h (e a)) ≤ ∑' n : ℕ, h n := by
  refine (hh_sum.comp_injective he).tsum_le_of_sum_le fun s ↦ ?_
  simp only [Function.comp_apply]
  rw [← Finset.sum_image fun _ _ _ _ hab ↦ he hab]
  exact hh_sum.sum_le_tsum (s.image e) fun n _ ↦ hh_nn n

private lemma delayed_fourBlock_upper_bound {p z₁ z₂ P_d : ℕ}
    (hz1 : z₁ ≤ 1) (hz2 : z₂ ≤ 1) (hPd : 1 ≤ P_d)
    {g₀ u : ℤ → ℝ} (hg₀ : IsMonoDecImpulse g₀) (hg₀0 : 0 < g₀ 0)
    (hu_del : IsDelayedSelfOscillation (p + z₁ + p + z₂) P_d g₀ u)
    (hsign : relayVec (truncation (p + z₁ + p + z₂) u) = fourBlockSign p z₁ p z₂) :
    p + z₁ + p + z₂ ≤ 2 * (P_d + settlingTime g₀) := by
  let P := p + z₁ + p + z₂
  have hP : 0 < P := hu_del.pos_period
  have : NeZero P := ⟨hP.ne'⟩
  by_contra hgt
  push Not at hgt
  let P_s := settlingTime g₀
  have hPs1 : 1 ≤ P_s := one_le_settlingTime hg₀ hg₀0
  have hp_ge : P_d + P_s ≤ p := by dsimp [P, P_s] at hgt ⊢; omega
  let P_k := p - P_d
  have hPk_ge : P_s ≤ P_k := by dsimp [P_k]; omega
  have hPk1 : 1 ≤ P_k := hPs1.trans hPk_ge
  have hPk_lt_p : P_k < p := by dsimp [P_k]; omega
  have hu_pos : 0 < u (((p - 1 : ℕ) : ℤ)) := by
    refine delayed_fourBlock_pos_of_lt hu_del hsign ?_
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hu_neg : u (((p - 1 : ℕ) : ℤ)) < 0 := by
    have hp_eq : p - 1 = (P_k - 1) + P_d := by dsimp [P_k]; omega
    rw [hp_eq, delayed_fourBlock_eval hg₀ hu_del hsign ⟨P_k - 1, by omega⟩, neg_lt_zero]
    let gbar := truncation P (periodicSum g₀ P)
    let m₀ : Fin P := ⟨P_k - 1, by omega⟩
    have hgbar_pos : ∀ i : Fin P, 0 < gbar i := fun i ↦ by
      dsimp [gbar]; rw [truncation_apply]; exact hg₀.periodicSum_pos hP (i : ℤ)
    have hcirc : (Matrix.circulant (fourBlockSign p z₁ p z₂) *ᵥ gbar) m₀ =
        ∑ j : Fin P, fourBlockSign p z₁ p z₂ j * gbar (m₀ - j) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply]
      refine Fintype.sum_bijective (fun j : Fin P ↦ m₀ - j) (Equiv.subLeft m₀).bijective _ _
        fun j ↦ by rw [sub_sub_cancel, mul_comm]
    rw [hcirc]
    have hsplit_fin := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin P)))
      (p := fun j : Fin P ↦ j.1 < P_k)
      (f := fun j : Fin P ↦ fourBlockSign p z₁ p z₂ j * gbar (m₀ - j))
    have hpart1 :
        ∑ j ∈ Finset.univ.filter (fun j : Fin P ↦ j.1 < P_k),
          fourBlockSign p z₁ p z₂ j * gbar (m₀ - j) =
        ∑ i ∈ Finset.range P_k, periodicSum g₀ P (i : ℤ) := by
      have hval : ∀ j ∈ Finset.univ.filter (fun j : Fin P ↦ j.1 < P_k),
          fourBlockSign p z₁ p z₂ j * gbar (m₀ - j) = gbar (m₀ - j) := fun j hj ↦ by
        simp [fourBlockSign_apply, lt_trans (Finset.mem_filter.mp hj).2 hPk_lt_p]
      rw [Finset.sum_congr rfl hval]
      refine Finset.sum_bij (fun j _ ↦ (m₀ - j).1)
        (fun j hj ↦ Finset.mem_range.mpr (by
          have hj_lt := (Finset.mem_filter.mp hj).2
          rw [Fin.coe_sub_iff_le.mpr (by change j.1 ≤ m₀.1; dsimp [m₀]; omega)]
          dsimp [m₀]; omega))
        (fun j₁ _ j₂ _ heq ↦ sub_right_inj.mp (Fin.ext heq))
        (fun i hi ↦ ?_) (fun _ _ ↦ by dsimp [gbar]; rw [truncation_apply])
      have hi_lt : i < P_k := Finset.mem_range.mp hi
      refine ⟨m₀ - ⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [Fin.coe_sub_iff_le.mpr (by change i ≤ m₀.1; dsimp [m₀]; omega)]; dsimp [m₀]; omega
    have hpart2 :
        -(∑ i ∈ Finset.Ico P_k P, periodicSum g₀ P (i : ℤ)) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin P ↦ ¬ j.1 < P_k),
            fourBlockSign p z₁ p z₂ j * gbar (m₀ - j) := by
      have hge : ∀ j ∈ Finset.univ.filter (fun j : Fin P ↦ ¬ j.1 < P_k),
          -(gbar (m₀ - j)) ≤ fourBlockSign p z₁ p z₂ j * gbar (m₀ - j) := fun j _ ↦ by
        have hfb_ge : (-1 : ℝ) ≤ fourBlockSign p z₁ p z₂ j := by
          simp only [fourBlockSign_apply]; split_ifs <;> norm_num
        simpa using mul_le_mul_of_nonneg_right hfb_ge (hgbar_pos (m₀ - j)).le
      refine le_trans ?_ (Finset.sum_le_sum hge)
      rw [Finset.sum_neg_distrib, neg_le_neg_iff]
      refine le_of_eq (Finset.sum_bij (fun j _ ↦ (m₀ - j).1)
        (fun j hj ↦ Finset.mem_Ico.mpr (by
          have hj_ge : P_k ≤ j.1 := not_lt.mp (Finset.mem_filter.mp hj).2
          rw [Fin.coe_sub_iff_lt.mpr (by change m₀.1 < j.1; dsimp [m₀]; omega)]
          dsimp [m₀]; omega))
        (fun j₁ _ j₂ _ heq ↦ sub_right_inj.mp (Fin.ext heq))
        (fun i hi ↦ ?_) (fun _ _ ↦ by dsimp [gbar]; rw [truncation_apply]))
      obtain ⟨hi_ge, hi_lt⟩ := Finset.mem_Ico.mp hi
      refine ⟨m₀ - ⟨i, hi_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [Fin.coe_sub_iff_lt.mpr (by change m₀.1 < i; dsimp [m₀]; omega)]; dsimp [m₀]; omega
    have hpref : ∑ i ∈ Finset.range P_k, g₀ (i : ℤ) ≤
        ∑ i ∈ Finset.range P_k, periodicSum g₀ P (i : ℤ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [periodicSum_def]
      have hsum := summable_periodicSum hg₀.memℓp hP (i : ℤ)
      rw [show g₀ (i : ℤ) = g₀ ((i : ℤ) + (0 : ℤ) * (P : ℤ)) by simp]
      exact hsum.le_tsum (0 : ℤ) fun m _ ↦ hg₀.nonneg _
    have htail : ∑ i ∈ Finset.Ico P_k P, periodicSum g₀ P (i : ℤ) ≤
        ∑' k : ℕ, g₀ ((P_k + k : ℕ) : ℤ) := by
      have hnat_sum : ∀ i : Fin P,
          periodicSum g₀ P (i.1 : ℤ) = ∑' m : ℕ, g₀ ((i.1 + m * P : ℕ) : ℤ) := fun i ↦ by
        rw [periodicSum_def]
        have hnat_eq : ∑' m : ℕ, g₀ ((i.1 : ℤ) + (m : ℤ) * (P : ℤ)) =
            ∑' z : ℤ, g₀ ((i.1 : ℤ) + z * (P : ℤ)) := by
          refine (Nat.cast_injective (R := ℤ)).tsum_eq
            (f := fun z : ℤ ↦ g₀ ((i.1 : ℤ) + z * (P : ℤ))) fun z hz ↦ ?_
          have hge0 : (0 : ℤ) ≤ (i.1 : ℤ) + z * (P : ℤ) := by
            by_contra hlt; push Not at hlt; exact hz (hg₀.zero_of_lt_zero hlt)
          have hz_nn : 0 ≤ z := by
            have hiP : (i.1 : ℤ) < (P : ℤ) := by exact_mod_cast i.2
            nlinarith
          exact ⟨z.toNat, Int.toNat_of_nonneg hz_nn⟩
        rw [← hnat_eq]
        refine tsum_congr fun m ↦ ?_
        congr 1
      let I_sub := {i : Fin P // P_k ≤ i.1}
      have hsum_eq : ∑ i ∈ Finset.Ico P_k P, periodicSum g₀ P (i : ℤ) =
          ∑ i : I_sub, ∑' m : ℕ, g₀ ((i.1.1 + m * P : ℕ) : ℤ) :=
        Finset.sum_bij (fun i hi ↦ (⟨⟨i, (Finset.mem_Ico.mp hi).2⟩,
            (Finset.mem_Ico.mp hi).1⟩ : I_sub))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg (fun x : I_sub ↦ x.1.1) h)
          (fun x _ ↦ ⟨x.1.1, Finset.mem_Ico.mpr ⟨x.2, x.1.2⟩, rfl⟩)
          (fun i hi ↦ hnat_sum ⟨i, (Finset.mem_Ico.mp hi).2⟩)
      rw [hsum_eq]
      let e : I_sub × ℕ → ℕ := fun p ↦ (p.1.1.1 - P_k) + p.2 * P
      have he_inj : Function.Injective e := by
        rintro ⟨⟨i₁, hi₁⟩, m₁⟩ ⟨⟨i₂, hi₂⟩, m₂⟩ heq
        dsimp [e] at heq
        have hi₁P := i₁.2; have hi₂P := i₂.2
        have hmod := congrArg (· % P) heq
        rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        have hi_eq : i₁ = i₂ := Fin.ext (by omega)
        have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_right hP (by omega)
        cases hi_eq; subst hm_eq; rfl
      have hshift_sum : Summable (fun k : ℕ ↦ g₀ ((P_k + k : ℕ) : ℤ)) :=
        hg₀.summable_nat.comp_injective fun k₁ k₂ h ↦ by omega
      have hprod_sum : Summable (fun p : I_sub × ℕ ↦ g₀ ((P_k + e p : ℕ) : ℤ)) :=
        hshift_sum.comp_injective he_inj
      have htsum_eq : ∑ i : I_sub, ∑' m : ℕ, g₀ ((i.1.1 + m * P : ℕ) : ℤ) =
          ∑' p : I_sub × ℕ, g₀ ((P_k + e p : ℕ) : ℤ) := by
        rw [hprod_sum.tsum_prod, tsum_fintype]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1; ext m; have hi_le : P_k ≤ i.1.1 := i.2; dsimp [e]
        congr 1
        linarith [show (P_k : ℤ) + ((i.1.1 - P_k : ℕ) : ℤ) = (i.1.1 : ℤ) by omega]
      rw [htsum_eq]
      exact tsum_comp_le_tsum_of_inj_nat e he_inj (fun k ↦ hg₀.nonneg _) hshift_sum
    have hsett := settlingTime_ge_mono hg₀ hg₀0 hPk_ge
    linarith
  exact not_lt_of_gt hu_pos hu_neg

/-- Theorem `\label{thm:bound_max_osc}` (`main.tex:325-340`): for `1 ≤ P_d`, `IsMonoDecImpulse g₀`,
`0 < g₀ 0`, and `P_d ≤ P`, every unimodal delayed self-oscillation of period `P` satisfies
`2 * P_d ≤ P ≤ 2 * (P_d + settlingTime g₀)`. -/
theorem thm_bound_max_osc {P P_d : ℕ} (hPd : 1 ≤ P_d) {g₀ u : ℤ → ℝ}
    (hg₀ : IsMonoDecImpulse g₀) (hg₀0 : 0 < g₀ 0)
    (hu_del : IsDelayedSelfOscillation P P_d g₀ u)
    (hu_uni : IsUnimodalOscillationPattern P u) (hPdP : P_d ≤ P) :
    2 * P_d ≤ P ∧ P ≤ 2 * (P_d + settlingTime g₀) := by
  obtain ⟨k, p, z₁, z₂, hsum, hp, hz1, hz2, hu_del', _, hsign⟩ :=
    exists_fourBlockSign_of_isDelayedSelfOscillation hg₀ hu_del hu_uni
  subst hsum
  have hsign' : relayVec (truncation (p + z₁ + p + z₂) (fun t ↦ u (t + (k.1 : ℤ)))) =
      fourBlockSign p z₁ p z₂ := by ext i; exact congrFun hsign i
  exact ⟨(delayed_fourBlock_lower_bound hp hz1 hz2 hPd hPdP hg₀ hg₀0 hu_del' hsign').1,
    delayed_fourBlock_upper_bound hz1 hz2 hPd hg₀ hg₀0 hu_del' hsign'⟩

/-- Remark (`main.tex:341-343`): when `1 ≤ P_d`, `IsMonoDecImpulse g₀`, `0 < g₀ 0`, and
`P_d ≤ P < 2 * P_d`, no `u` satisfies `IsDelayedSelfOscillation P P_d g₀ u` and
`IsUnimodalOscillationPattern P u`. -/
theorem rem_no_oscillation_between_delay_and_two_delay {P P_d : ℕ} (hPd : 1 ≤ P_d)
    {g₀ : ℤ → ℝ} (hg₀ : IsMonoDecImpulse g₀) (hg₀0 : 0 < g₀ 0)
    (hPdP : P_d ≤ P) (hP_lt : P < 2 * P_d) :
    ¬ ∃ u : ℤ → ℝ, IsDelayedSelfOscillation P P_d g₀ u ∧ IsUnimodalOscillationPattern P u := by
  rintro ⟨u, hu_del, hu_uni⟩
  exact absurd (thm_bound_max_osc hPd hg₀ hg₀0 hu_del hu_uni hPdP).1 (not_le_of_gt hP_lt)

/-- If `u` is a delayed self-oscillation of period `2 * P_d` whose relay vector is already the
two-block square wave `[1_{P_d}, -1_{P_d}]`, then `0 < conv g₀ (fun t ↦ relay (u t)) 0`. -/
theorem conv_pos_of_isDelayedSelfOscillation_two_mul {P_d : ℕ} (hPd : 1 ≤ P_d)
    {g₀ u : ℤ → ℝ} (hu_del : IsDelayedSelfOscillation (2 * P_d) P_d g₀ u)
    (hsign : relayVec (truncation (2 * P_d) u) = twoBlockSign P_d P_d ∘ Fin.cast (two_mul P_d)) :
    0 < conv g₀ (fun t ↦ relay (u t)) 0 := by
  let idx : Fin (2 * P_d) := ⟨P_d, by omega⟩
  have hrel := congrFun hsign idx
  simp only [Function.comp_apply, relayVec_apply, truncation_apply, twoBlockSign_apply,
    Fin.val_cast] at hrel
  have hnot : ¬ (idx.1 < P_d) := by dsimp [idx]; omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hrel
  have hu_neg : u (P_d : ℤ) < 0 := relay_neg_iff.mp (hrel ▸ by norm_num)
  have hfp := hu_del.fixed_point (P_d : ℤ)
  rw [sub_self] at hfp
  linarith

/-- Forward direction of the period-`2 * P_d` characterization (`main.tex:334-340`): any unimodal
delayed self-oscillation of period `2 * P_d` has a cyclic shift `u'` with relay vector
`[1_{P_d}, -1_{P_d}]` and `0 < conv g₀ (fun t ↦ relay (u' t)) 0`. -/
theorem thm_bound_max_osc_two_mul_shift {P_d : ℕ} (hPd : 1 ≤ P_d) {g₀ u : ℤ → ℝ}
    (hg₀ : IsMonoDecImpulse g₀) (hg₀0 : 0 < g₀ 0)
    (hu_del : IsDelayedSelfOscillation (2 * P_d) P_d g₀ u)
    (hu_uni : IsUnimodalOscillationPattern (2 * P_d) u) :
    ∃ k : ℤ,
      let u' : ℤ → ℝ := fun t ↦ u (t + k)
      IsDelayedSelfOscillation (2 * P_d) P_d g₀ u' ∧
      IsUnimodalOscillationPattern (2 * P_d) u' ∧
      relayVec (truncation (2 * P_d) u') = twoBlockSign P_d P_d ∘ Fin.cast (two_mul P_d) ∧
      0 < conv g₀ (fun t ↦ relay (u' t)) 0 := by
  obtain ⟨k, p, z₁, z₂, hsum, hp, hz1, hz2, hu_del', hu_uni', hsign⟩ :=
    exists_fourBlockSign_of_isDelayedSelfOscillation hg₀ hu_del hu_uni
  let P := p + z₁ + p + z₂
  have hu_del'' : IsDelayedSelfOscillation P P_d g₀ (fun t ↦ u (t + (k.1 : ℤ))) :=
    (isDelayedSelfOscillation_congr_period hsum).mpr hu_del'
  have hsign'' : relayVec (truncation P (fun t ↦ u (t + (k.1 : ℤ)))) = fourBlockSign p z₁ p z₂ := by
    ext i
    have hi := congrFun hsign (Fin.cast hsum i)
    simp only [relayVec_apply, truncation_apply] at hi ⊢
    rw [show (Fin.cast hsum i : Fin (2 * P_d)).1 = i.1 from rfl] at hi
    simpa [Fin.cast_cast] using hi
  obtain ⟨hz10, hz20, hpPd⟩ :=
    (delayed_fourBlock_lower_bound hp hz1 hz2 hPd (by omega) hg₀ hg₀0 hu_del'' hsign'').2 hsum
  have hsign_two : relayVec (truncation (2 * P_d) (fun t ↦ u (t + (k.1 : ℤ)))) =
      twoBlockSign P_d P_d ∘ Fin.cast (two_mul P_d) := by
    ext i
    have hi := congrFun hsign'' ⟨i.1, by omega⟩
    simp only [relayVec_apply, truncation_apply, Function.comp_apply, Fin.val_cast,
      fourBlockSign_apply, twoBlockSign_apply] at hi ⊢
    rcases lt_or_ge i.1 P_d with hlt | hge
    · have hp_lt : i.1 < p := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hp_lt h] at hi
      exact hi
    · have hp_ge : ¬ i.1 < p := by omega
      have hz1_ge : ¬ i.1 < p + z₁ := by omega
      have hpp_lt : i.1 < p + z₁ + p := by have hi2 := i.2; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hge)]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_ge,
        ite_eq_right_iff.mpr fun h ↦ absurd h hz1_ge,
        ite_eq_left_iff.mpr fun h ↦ absurd hpp_lt h] at hi
      exact hi
  refine ⟨(k.1 : ℤ), hu_del', hu_uni', hsign_two,
    conv_pos_of_isDelayedSelfOscillation_two_mul hPd hu_del' hsign_two⟩

private lemma periodicExt_twoBlockSign_anti {h : ℕ} (hh : 0 < h) (t : ℤ) :
    periodicExt (by omega : 0 < h + h) (twoBlockSign h h) (t + (h : ℤ)) =
      -periodicExt (by omega : 0 < h + h) (twoBlockSign h h) t := by
  let P := h + h
  have hP : 0 < P := by omega
  have hP0 : (P : ℤ) ≠ 0 := by omega
  have hPz : (0 : ℤ) < (P : ℤ) := by exact_mod_cast hP
  have hlt1 : ((t + (h : ℤ)) % (P : ℤ)).toNat < P :=
    (Int.toNat_lt (Int.emod_nonneg _ hP0)).mpr (Int.emod_lt_of_pos _ hPz)
  have hlt2 : (t % (P : ℤ)).toNat < P :=
    (Int.toNat_lt (Int.emod_nonneg _ hP0)).mpr (Int.emod_lt_of_pos _ hPz)
  rw [periodicExt_apply hP _ _ hlt1, periodicExt_apply hP _ _ hlt2]
  simp only [twoBlockSign_apply]
  have hr_nn : 0 ≤ t % (P : ℤ) := Int.emod_nonneg t hP0
  have hr_lt : t % (P : ℤ) < (P : ℤ) := Int.emod_lt_of_pos t hPz
  have hmod1 : (t + (h : ℤ)) % (P : ℤ) = (t % (P : ℤ) + (h : ℤ)) % (P : ℤ) := by
    rw [Int.add_emod,
      Int.emod_eq_of_lt (Int.natCast_nonneg h) (by exact_mod_cast (by omega : h < P))]
  rcases lt_or_ge (t % (P : ℤ)) (h : ℤ) with hlt_h | hge_h
  · have hlt_nat : (t % (P : ℤ)).toNat < h := (Int.toNat_lt hr_nn).mpr (by exact_mod_cast hlt_h)
    have hsum_nn : 0 ≤ t % (P : ℤ) + (h : ℤ) := by omega
    have hsum_lt : t % (P : ℤ) + (h : ℤ) < (P : ℤ) := by dsimp [P] at *; omega
    have heq_mod : (t + (h : ℤ)) % (P : ℤ) = t % (P : ℤ) + (h : ℤ) := by
      rw [hmod1, Int.emod_eq_of_lt hsum_nn hsum_lt]
    have hge_nat : ¬ ((t + (h : ℤ)) % (P : ℤ)).toNat < h := by
      rw [heq_mod, Int.toNat_add hr_nn (Int.natCast_nonneg h), Int.toNat_natCast]; omega
    rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hge_nat,
      ite_eq_left_iff.mpr fun hn ↦ absurd hlt_nat hn]
  · have hge_nat : ¬ (t % (P : ℤ)).toNat < h := fun hlt ↦ by
      have := (Int.toNat_lt hr_nn).mp hlt; omega
    have hsub_nn : 0 ≤ t % (P : ℤ) + (h : ℤ) - (P : ℤ) := by dsimp [P] at *; omega
    have hsub_lt : t % (P : ℤ) + (h : ℤ) - (P : ℤ) < (P : ℤ) := by dsimp [P] at *; omega
    have hsplit_eq : t % (P : ℤ) + (h : ℤ) = (t % (P : ℤ) + (h : ℤ) - (P : ℤ)) + 1 * (P : ℤ) :=
      by ring
    have heq_mod : (t + (h : ℤ)) % (P : ℤ) = t % (P : ℤ) + (h : ℤ) - (P : ℤ) := by
      conv_lhs => rw [hmod1, hsplit_eq, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt hsub_nn hsub_lt]
    have hlt_nat : ((t + (h : ℤ)) % (P : ℤ)).toNat < h := by
      rw [heq_mod]; refine (Int.toNat_lt hsub_nn).mpr ?_; dsimp [P] at hr_lt ⊢; omega
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hlt_nat hn,
      ite_eq_right_iff.mpr fun hn ↦ absurd hn hge_nat]
    norm_num

private lemma sum_fin_shift_diff {h : ℕ} (hh : 0 < h) (gbar : Fin (h + h) → ℝ)
    (k0 k1 : Fin (h + h)) (hk1 : k1 = k0 + ⟨1, by omega⟩) (a : ℕ) (ha : a + h ≤ h + h) :
    (∑ j : Fin h, gbar (k1 - ⟨a + j.1, by omega⟩)) -
        (∑ j : Fin h, gbar (k0 - ⟨a + j.1, by omega⟩)) =
      gbar (k1 - ⟨a, by omega⟩) - gbar (k0 - ⟨a + (h - 1), by omega⟩) := by
  have : NeZero (h + h) := ⟨by omega⟩
  have hlen : h = (h - 1) + 1 := by omega
  let g₁ : Fin h → ℝ := fun j ↦ gbar (k1 - ⟨a + j.1, by omega⟩)
  let g₀ : Fin h → ℝ := fun j ↦ gbar (k0 - ⟨a + j.1, by omega⟩)
  have hs1 : ∑ j : Fin h, g₁ j =
      gbar (k1 - ⟨a, by omega⟩) +
        ∑ j : Fin (h - 1), gbar (k1 - ⟨a + (j.1 + 1), by omega⟩) := by
    rw [Fintype.sum_equiv (finCongr hlen) g₁ (fun i ↦ g₁ (Fin.cast hlen.symm i)) (fun _ ↦ rfl),
      Fin.sum_univ_succ]
    simp [g₁]
  have hs0 : ∑ j : Fin h, g₀ j =
      (∑ j : Fin (h - 1), gbar (k0 - ⟨a + j.1, by omega⟩)) +
        gbar (k0 - ⟨a + (h - 1), by omega⟩) := by
    rw [Fintype.sum_equiv (finCongr hlen) g₀ (fun i ↦ g₀ (Fin.cast hlen.symm i)) (fun _ ↦ rfl),
      Fin.sum_univ_castSucc]
    simp [g₀]
  have hmid : ∑ j : Fin (h - 1), gbar (k1 - ⟨a + (j.1 + 1), by omega⟩) =
      ∑ j : Fin (h - 1), gbar (k0 - ⟨a + j.1, by omega⟩) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hj : j.1 < h - 1 := j.2
    have hadd : (⟨a + (j.1 + 1), by omega⟩ : Fin (h + h)) =
        ⟨a + j.1, by omega⟩ + ⟨1, by omega⟩ := by
      ext; dsimp; rw [Fin.val_add]; dsimp
      rw [Nat.mod_eq_of_lt (by omega : a + j.1 + 1 < h + h)]
      omega
    rw [hk1, hadd]
    abel
  change (∑ j : Fin h, g₁ j) - (∑ j : Fin h, g₀ j) = _
  rw [hs1, hs0, hmid]
  ring

private lemma circulant_twoBlockSign_strictMono_lt {h : ℕ} (hh : 0 < h)
    {gbar : Fin (h + h) → ℝ} (hanti : StrictAnti gbar) :
    ∀ {i j : Fin (h + h)}, i ≤ j → j.1 < h →
      (Matrix.circulant (twoBlockSign h h) *ᵥ gbar) i ≤
        (Matrix.circulant (twoBlockSign h h) *ᵥ gbar) j := by
  let P := h + h
  have hP : 0 < P := by omega
  have : NeZero P := ⟨hP.ne'⟩
  have heq_fb : fourBlockSign h 0 h 0 = twoBlockSign h h := by
    ext z
    simp only [fourBlockSign_apply, twoBlockSign_apply]
    rcases lt_or_ge z.1 h with hlt | hge
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn]
    · have hn1 : ¬ z.1 < h := not_lt_of_ge hge
      have hn2 : ¬ z.1 < h + 0 := by omega
      have h3 : z.1 < h + 0 + h := z.2
      rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hn1,
        ite_eq_right_iff.mpr fun hn ↦ absurd hn hn2,
        ite_eq_left_iff.mpr fun hn ↦ absurd h3 hn,
        ite_eq_right_iff.mpr fun hn ↦ absurd hn hn1]
  have hstep : ∀ (k : ℕ) (hk : k + 1 < h),
      (Matrix.circulant (twoBlockSign h h) *ᵥ gbar) ⟨k, by omega⟩ <
        (Matrix.circulant (twoBlockSign h h) *ᵥ gbar) ⟨k + 1, by omega⟩ := fun k hk ↦ by
    let k0 : Fin P := ⟨k, by omega⟩
    let k1 : Fin P := ⟨k + 1, by omega⟩
    have hk1 : k1 = k0 + ⟨1, by omega⟩ := by
      ext; rw [Fin.val_add, Nat.mod_eq_of_lt (by dsimp [k0, P]; omega)]
    have hcalc : ∀ x : Fin P,
        (Matrix.circulant (twoBlockSign h h) *ᵥ gbar) x =
          (∑ j : Fin h, gbar (x - ⟨j.1, by omega⟩)) -
            (∑ j : Fin h, gbar (x - ⟨h + j.1, by omega⟩)) := fun x ↦ by
      have hc := circulant_fourBlockSign_mulVec_apply (p := h) (z₁ := 0) (q := h) (z₂ := 0) gbar x
      rw [heq_fb] at hc
      exact hc
    rw [hcalc k0, hcalc k1]
    have hp_diff := sum_fin_shift_diff hh gbar k0 k1 hk1 0 (by omega)
    have hn_diff := sum_fin_shift_diff hh gbar k0 k1 hk1 h (by omega)
    simp only [Nat.zero_add] at hp_diff
    have heq1 : k1 - ⟨0, by omega⟩ = ⟨k + 1, by omega⟩ := by
      ext; rw [Fin.coe_sub_iff_le.mpr (by change 0 ≤ k1.1; omega)]; dsimp [k1]
    have heq2 : k0 - ⟨h - 1, by omega⟩ = ⟨h + k + 1, by omega⟩ := by
      ext; rw [Fin.coe_sub_iff_lt.mpr (by change k0.1 < h - 1; dsimp [k0]; omega)]
      dsimp [k0, P]; omega
    have heq3 : k1 - ⟨h, by omega⟩ = ⟨h + k + 1, by omega⟩ := by
      ext; rw [Fin.coe_sub_iff_lt.mpr (by change k1.1 < h; dsimp [k1]; omega)]
      dsimp [k1, P]; omega
    have heq4 : k0 - ⟨h + (h - 1), by omega⟩ = ⟨k + 1, by omega⟩ := by
      ext; rw [Fin.coe_sub_iff_lt.mpr (by change k0.1 < h + (h - 1); dsimp [k0]; omega)]
      dsimp [k0, P]; omega
    rw [heq1, heq2] at hp_diff
    rw [heq3, heq4] at hn_diff
    have hlt_gbar : gbar ⟨h + k + 1, by omega⟩ < gbar ⟨k + 1, by omega⟩ :=
      hanti (by change k + 1 < h + k + 1; omega)
    linarith
  intro i j hij hj
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i.1 ≤ j.1 from hij)
  have hind : ∀ (m : ℕ) (hm : i.1 + m < h),
      (Matrix.circulant (twoBlockSign h h) *ᵥ gbar) i ≤
        (Matrix.circulant (twoBlockSign h h) *ᵥ gbar) ⟨i.1 + m, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih => intro hm; exact le_trans (ih (by omega)) (hstep (i.1 + m) hm).le
  have hres := hind d (by omega)
  have hj_eq : (⟨i.1 + d, by omega⟩ : Fin P) = j := Fin.ext hd.symm
  simpa [hj_eq] using hres

/-- Witness constructor for a `2 * h`-periodic two-block delayed self-oscillation: whenever
`0 < h`, `P_d % (h + h) = h`, `IsMonoDecImpulse g₀`, `0 < g₀ 0`, and
`0 < conv g₀ (periodicExt (twoBlockSign h h)) 0`, the shifted convolution
`u t := -conv g₀ s (t - P_d)` is a unimodal delayed self-oscillation of period `h + h` with
relay vector `twoBlockSign h h`. -/
theorem delayed_twoBlockSign_witness {h P_d : ℕ} (hh : 0 < h) (hmod : P_d % (h + h) = h)
    {g₀ : ℤ → ℝ} (hg₀ : IsMonoDecImpulse g₀) (hg₀0 : 0 < g₀ 0)
    (hs_pos : 0 < conv g₀ (periodicExt (by omega : 0 < h + h) (twoBlockSign h h)) 0) :
    let P := h + h
    let s := periodicExt (by omega : 0 < P) (twoBlockSign h h)
    let u : ℤ → ℝ := fun t ↦ -conv g₀ s (t - (P_d : ℤ))
    IsDelayedSelfOscillation P P_d g₀ u ∧
      IsUnimodalOscillationPattern P u ∧
      relayVec (truncation P u) = twoBlockSign h h := by
  intro P s u
  have hP : 0 < P := by omega
  have : NeZero P := ⟨hP.ne'⟩
  let y : ℤ → ℝ := conv g₀ s
  have hs_per : Function.Periodic s (P : ℤ) := periodic_periodicExt hP (twoBlockSign h h)
  have hy_per : Function.Periodic y (P : ℤ) := periodic_conv hg₀.memℓp hP hs_per
  have hy_anti : ∀ t : ℤ, y (t + (h : ℤ)) = -y t := fun t ↦ by
    have hs_fn : (fun r : ℤ ↦ s (r + (h : ℤ))) = -s :=
      funext (periodicExt_twoBlockSign_anti hh)
    dsimp [y]
    rw [← conv_shift_input g₀ s (h : ℤ) t, hs_fn, conv_neg_right]
  have hPd_div : (P_d : ℤ) = (P_d / P : ℕ) * (P : ℤ) + (h : ℤ) := by
    have hdiv := Nat.div_add_mod P_d P
    rw [hmod] at hdiv
    exact_mod_cast (by linarith [mul_comm (P_d / P) P] : P_d = (P_d / P) * P + h)
  have hu_eq_y : ∀ t : ℤ, u t = y t := fun t ↦ by
    dsimp [u]
    change -y (t - (P_d : ℤ)) = y t
    have hshift : t - (P_d : ℤ) = (t - (h : ℤ)) + (-(P_d / P : ℕ) : ℤ) * (P : ℤ) := by
      rw [hPd_div]; ring
    rw [hshift, periodic_add_mul hy_per (t - (h : ℤ)) (-(P_d / P : ℕ))]
    have h1 := hy_anti (t - (h : ℤ))
    rw [sub_add_cancel] at h1
    linarith
  have hanti : StrictAnti (truncation P (periodicSum g₀ P)) :=
    hg₀.strictAnti_periodicSum_of_zero_lt hg₀0 hP
  have hy_circ : truncation P y =
      Matrix.circulant (twoBlockSign h h) *ᵥ truncation P (periodicSum g₀ P) := by
    have h1 := (truncation_conv_eq_circulant hg₀.memℓp hP hs_per).2
    simpa [y, s, truncation_periodicExt] using h1
  have hy_mono : ∀ {i j : Fin P}, i ≤ j → j.1 < h → y (i : ℤ) ≤ y (j : ℤ) := fun hij hj ↦ by
    have h1 := circulant_twoBlockSign_strictMono_lt hh hanti hij hj
    rw [← hy_circ, truncation_apply, truncation_apply] at h1
    exact h1
  have hy_pos_lt_h : ∀ {i : Fin P}, i.1 < h → 0 < y (i : ℤ) := fun {i} hi ↦
    lt_of_lt_of_le hs_pos (hy_mono (Fin.zero_le i) hi)
  have hrel_u : relayVec (truncation P u) = twoBlockSign h h := by
    ext i
    simp only [relayVec_apply, truncation_apply, twoBlockSign_apply, hu_eq_y (i : ℤ)]
    rcases lt_or_ge i.1 h with hlt | hge
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn, relay_of_pos (hy_pos_lt_h hlt)]
    · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn (not_lt_of_ge hge)]
      let i' : Fin P := ⟨i.1 - h, by dsimp [P] at i ⊢; omega⟩
      have hi_eq : (i : ℤ) = (i' : ℤ) + (h : ℤ) := by dsimp [i']; omega
      rw [hi_eq, hy_anti (i' : ℤ)]
      exact relay_of_neg (neg_lt_zero.mpr (hy_pos_lt_h (by dsimp [i']; omega)))
  have hu_per : Function.Periodic u (P : ℤ) := fun t ↦ by
    rw [hu_eq_y (t + (P : ℤ)), hu_eq_y t, hy_per t]
  have hrel_eq_s : ∀ t : ℤ, relay (u t) = s t := fun t ↦ by
    have hs_rel : Function.Periodic (fun r ↦ relay (u r)) (P : ℤ) :=
      fun r ↦ congrArg relay (hu_per r)
    rw [periodic_eq_mod hs_rel t, periodic_eq_mod hs_per t]
    have hP0 : (P : ℤ) ≠ 0 := by omega
    have hPz : (0 : ℤ) < (P : ℤ) := by exact_mod_cast hP
    have hnn := Int.emod_nonneg t hP0
    let i : Fin P := ⟨(t % (P : ℤ)).toNat, (Int.toNat_lt hnn).mpr (Int.emod_lt_of_pos t hPz)⟩
    have hi_eq : (i : ℤ) = t % (P : ℤ) := Int.toNat_of_nonneg hnn
    rw [← hi_eq]
    have h1 := congrFun hrel_u i
    have h2 := congrFun (truncation_periodicExt hP (twoBlockSign h h)) i
    simp only [relayVec_apply, truncation_apply] at h1 h2
    exact h1.trans h2.symm
  have hu_fp : ∀ t : ℤ, u t = -conv g₀ (fun r ↦ relay (u r)) (t - (P_d : ℤ)) := fun t ↦ by
    have hfn : (fun r : ℤ ↦ relay (u r)) = s := funext hrel_eq_s
    rw [hfn]
  have hu_uni_vec : Matrix.IsCyclicUnimodal (truncation P u) := by
    rw [Matrix.isCyclicUnimodal_def]
    refine Or.inr ⟨⟨0, hP⟩, ⟨h - 1, by dsimp [P]; omega⟩, ?_, ?_⟩
    · intro i j hij hjm
      simp only [pow_zero, Equiv.Perm.coe_one, Function.comp_id, truncation_apply, hu_eq_y]
      exact hy_mono hij (by change j.1 ≤ h - 1 at hjm; omega)
    · intro i j hmi hij
      simp only [pow_zero, Equiv.Perm.coe_one, Function.comp_id, truncation_apply, hu_eq_y]
      have hmi' : h - 1 ≤ i.1 := hmi
      have hij' : i.1 ≤ j.1 := hij
      rcases lt_or_ge j.1 h with hj_lt | hj_ge
      · have hieq : i = j := Fin.ext (by omega)
        subst hieq; exact le_rfl
      · rcases lt_or_ge i.1 h with hi_lt | hi_ge
        · have hyj : y (j : ℤ) < 0 := by
            let j' : Fin P := ⟨j.1 - h, by dsimp [P] at j ⊢; omega⟩
            have hj_eq : (j : ℤ) = (j' : ℤ) + (h : ℤ) := by dsimp [j']; omega
            rw [hj_eq, hy_anti (j' : ℤ), neg_lt_zero]
            exact hy_pos_lt_h (by dsimp [j']; omega)
          exact le_of_lt (hyj.trans (hy_pos_lt_h hi_lt))
        · let i' : Fin P := ⟨i.1 - h, by dsimp [P] at i ⊢; omega⟩
          let j' : Fin P := ⟨j.1 - h, by dsimp [P] at j ⊢; omega⟩
          have hi_eq : (i : ℤ) = (i' : ℤ) + (h : ℤ) := by dsimp [i']; omega
          have hj_eq : (j : ℤ) = (j' : ℤ) + (h : ℤ) := by dsimp [j']; omega
          rw [hi_eq, hj_eq, hy_anti (i' : ℤ), hy_anti (j' : ℤ), neg_le_neg_iff]
          exact hy_mono (by change i'.1 ≤ j'.1; dsimp [i', j']; omega) (by dsimp [j']; omega)
  have hdiff_le2 : Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff (truncation P u)) ≤ 2 :=
    (Matrix.cyclicWeakSignChanges_cyclicForwardDiff_le_two_iff_isCyclicUnimodal _).mpr hu_uni_vec
  have hdiff_ge2 :
      2 ≤ Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff (truncation P u)) := by
    let d := Matrix.cyclicForwardDiff (truncation P u)
    have hd_nz : d ≠ 0 := by
      intro h0
      have hstep : ∀ (m : ℕ) (hm : m < P),
          truncation P u ⟨m, hm⟩ = truncation P u ⟨0, hP⟩ := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          have hdm := congrFun h0 ⟨m, by omega⟩
          dsimp [d] at hdm
          rw [sub_eq_zero] at hdm
          have hrot : finRotate P ⟨m, by omega⟩ = ⟨m + 1, hm⟩ := by
            ext; rw [Fin.coe_finRotate_of_add_one_lt hm]
          rw [hrot] at hdm
          exact hdm.trans (ih (by omega))
      have heq := hstep h (by dsimp [P]; omega)
      simp only [truncation_apply, hu_eq_y, Nat.cast_zero] at heq
      have hpos0 : 0 < y 0 := hs_pos
      have hneg_h : y (h : ℤ) < 0 := by
        rw [show (h : ℤ) = (0 : ℤ) + (h : ℤ) by ring, hy_anti 0, neg_lt_zero]
        exact hs_pos
      linarith
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin P, d j₀ ≠ 0 := by
      by_contra hno; push Not at hno; exact hd_nz (funext hno)
    have hsum0 : ∑ j : Fin P, d j = 0 := Matrix.sum_cyclicForwardDiff _
    have hpos_neg : (∃ a : Fin P, 0 < d a) ∧ (∃ b : Fin P, d b < 0) := by
      rcases lt_or_gt_of_ne hj₀ with hlt | hgt
      · refine ⟨?_, ⟨j₀, hlt⟩⟩
        by_contra hno; push Not at hno
        exact (Finset.sum_neg' (fun j _ ↦ hno j) ⟨j₀, Finset.mem_univ _, hlt⟩).ne hsum0
      · refine ⟨⟨j₀, hgt⟩, ?_⟩
        by_contra hno; push Not at hno
        exact (Finset.sum_pos' (fun j _ ↦ hno j) ⟨j₀, Finset.mem_univ _, hgt⟩).ne' hsum0
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hpos_neg
    exact (Matrix.two_le_cyclicWeakSignChanges_iff d).mpr
      ⟨a, b, 1, by simpa using sign_eq_one_iff.mpr ha,
        by simpa using sign_eq_neg_one_iff.mpr hb⟩
  have hs_u : Matrix.cyclicStrongSignChanges (truncation P u) = 2 := by
    rw [← cyclicStrongSignChanges_relayVec (truncation P u), hrel_u,
      Matrix.cyclicStrongSignChanges_eq_weakSignChanges_of_forall_ne_zero (fun i ↦ by
        simp [twoBlockSign_apply]; split_ifs <;> norm_num)]
    have htb_uni : Matrix.IsCyclicUnimodal (twoBlockSign h h) := by
      rw [Matrix.isCyclicUnimodal_def]
      refine Or.inr ⟨⟨0, hP⟩, ⟨h - 1, by omega⟩, ?_, ?_⟩
      · intro i j hij hjm
        simp only [pow_zero, Equiv.Perm.coe_one, Function.comp_id, twoBlockSign_apply]
        have hi_le_j : i.1 ≤ j.1 := hij
        have hi : i.1 < h := by change j.1 ≤ h - 1 at hjm; omega
        have hj : j.1 < h := by change j.1 ≤ h - 1 at hjm; omega
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hi hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd hj hn]
      · intro i j _ hij
        simp only [pow_zero, Equiv.Perm.coe_one, Function.comp_id, twoBlockSign_apply]
        have hij' : i.1 ≤ j.1 := hij
        split_ifs <;> first | (norm_num; done) | omega
    refine le_antisymm htb_uni.cyclicWeakSignChanges_le_two ?_
    exact (Matrix.two_le_cyclicWeakSignChanges_iff (twoBlockSign h h)).mpr
      ⟨⟨0, hP⟩, ⟨h, by omega⟩, 1,
        by simp [twoBlockSign_apply, hh], by simp [twoBlockSign_apply]⟩
  rw [isDelayedSelfOscillation_def, isUnimodalOscillationPattern_def]
  exact ⟨⟨hP, hu_per, hu_fp, hdiff_ge2⟩,
    ⟨hP, hu_per, le_antisymm hdiff_le2 hdiff_ge2, hs_u⟩, hrel_u⟩

/-- Period-`2 * P_d` witness construction (`main.tex:782-796`): when `0 < conv g₀ s 0` for the
`2 * P_d`-periodic square wave `s`, the signal `u t := -conv g₀ s (t - P_d)` is a unimodal
delayed self-oscillation of period `2 * P_d` with relay vector `[1_{P_d}, -1_{P_d}]`. -/
theorem exists_isDelayedSelfOscillation_two_mul_of_conv_pos {P_d : ℕ} (hPd : 1 ≤ P_d)
    {g₀ : ℤ → ℝ} (hg₀ : IsMonoDecImpulse g₀) (hg₀0 : 0 < g₀ 0)
    (hs_pos : 0 < conv g₀ (periodicExt (by omega : 0 < P_d + P_d) (twoBlockSign P_d P_d)) 0) :
    let s := periodicExt (by omega : 0 < P_d + P_d) (twoBlockSign P_d P_d)
    let u : ℤ → ℝ := fun t ↦ -conv g₀ s (t - (P_d : ℤ))
    IsDelayedSelfOscillation (2 * P_d) P_d g₀ u ∧
      IsUnimodalOscillationPattern (2 * P_d) u ∧
      relayVec (truncation (2 * P_d) u) = twoBlockSign P_d P_d ∘ Fin.cast (two_mul P_d) := by
  have hmod : P_d % (P_d + P_d) = P_d := Nat.mod_eq_of_lt (by omega)
  obtain ⟨hdel, huni, hrel⟩ := delayed_twoBlockSign_witness hPd hmod hg₀ hg₀0 hs_pos
  have h2 : P_d + P_d = 2 * P_d := (two_mul P_d).symm
  refine ⟨(isDelayedSelfOscillation_congr_period h2).mp hdel,
    (isUnimodalOscillationPattern_congr_period h2).mp huni, ?_⟩
  ext i
  have hi := congrFun hrel (Fin.cast h2.symm i)
  simpa [Function.comp_apply, relayVec_apply, truncation_apply, twoBlockSign_apply] using hi

/-- Period-`2 * P_d` existence equivalence (`main.tex:334-340`): a unimodal delayed
self-oscillation of period `2 * P_d` exists if and only if `0 < conv g₀ s 0` for the
`2 * P_d`-periodic square wave `s`. -/
theorem thm_bound_max_osc_two_mul_iff {P_d : ℕ} (hPd : 1 ≤ P_d) {g₀ : ℤ → ℝ}
    (hg₀ : IsMonoDecImpulse g₀) (hg₀0 : 0 < g₀ 0) :
    (∃ u : ℤ → ℝ, IsDelayedSelfOscillation (2 * P_d) P_d g₀ u ∧
      IsUnimodalOscillationPattern (2 * P_d) u) ↔
      0 < conv g₀ (periodicExt (by omega : 0 < P_d + P_d) (twoBlockSign P_d P_d)) 0 := by
  constructor
  · rintro ⟨u, hu_del, hu_uni⟩
    obtain ⟨k, hu_del', _, hsign, hconv⟩ :=
      thm_bound_max_osc_two_mul_shift hPd hg₀ hg₀0 hu_del hu_uni
    let u' : ℤ → ℝ := fun t ↦ u (t + k)
    have hu'_per : Function.Periodic u' ((P_d + P_d : ℕ) : ℤ) := by
      have hp := hu_del'.periodic; rwa [two_mul] at hp
    have hs_eq : (fun t : ℤ ↦ relay (u' t)) =
        periodicExt (by omega : 0 < P_d + P_d) (twoBlockSign P_d P_d) := by
      ext t
      have hrel_per : Function.Periodic (fun r : ℤ ↦ relay (u' r)) ((P_d + P_d : ℕ) : ℤ) :=
        fun r ↦ congrArg relay (hu'_per r)
      have hs_per := periodic_periodicExt (by omega : 0 < P_d + P_d) (twoBlockSign P_d P_d)
      rw [periodic_eq_mod hrel_per t, periodic_eq_mod hs_per t]
      have hP0 : ((P_d + P_d : ℕ) : ℤ) ≠ 0 := by omega
      have hPz : (0 : ℤ) < ((P_d + P_d : ℕ) : ℤ) := by
        exact_mod_cast (by omega : 0 < P_d + P_d)
      have hnn := Int.emod_nonneg t hP0
      have hlt := Int.emod_lt_of_pos t hPz
      let i : Fin (2 * P_d) := ⟨(t % ((P_d + P_d : ℕ) : ℤ)).toNat, by
        have := (Int.toNat_lt hnn).mpr hlt; omega⟩
      have hi_eq : (i : ℤ) = t % ((P_d + P_d : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
      rw [← hi_eq]
      have hi_sign := congrFun hsign i
      simp only [Function.comp_apply, relayVec_apply, truncation_apply, twoBlockSign_apply,
        Fin.val_cast] at hi_sign
      have hi0 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg _
      have hi2 := i.2
      have hiP : (i : ℤ) < ((P_d + P_d : ℕ) : ℤ) := by
        exact_mod_cast (by omega : i.1 < P_d + P_d)
      have hmod_i : ((i : ℤ) % ((P_d + P_d : ℕ) : ℤ)).toNat = i.1 := by
        rw [Int.emod_eq_of_lt hi0 hiP, Int.toNat_natCast]
      rw [hi_sign, periodicExt_apply (by omega : 0 < P_d + P_d) _ _ (by rw [hmod_i]; omega)]
      simp only [twoBlockSign_apply, hmod_i]
    rwa [← hs_eq]
  · intro hs_pos
    obtain ⟨hdel, huni, _⟩ :=
      exists_isDelayedSelfOscillation_two_mul_of_conv_pos hPd hg₀ hg₀0 hs_pos
    exact ⟨_, hdel, huni⟩

end BoundMaxOsc

end Papers.arxiv_2504_05941

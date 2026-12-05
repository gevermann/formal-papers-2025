module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Krisanu Sarkar, "Hindsight-Guided Momentum (HGM) Optimizer: An Approach to Adaptive Learning
Rates", arXiv:2506.22479 (v1), https://arxiv.org/abs/2506.22479v1. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2506_22479/README.md.
-/

public import Papers.arxiv_2506_22479.RegretBound

import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Analysis.Convex.Differentiability

/-!
# Non-Vacuity and Step-Weight Sharpness Witnesses for Decaying-Momentum HGM

Unconditional joint-hypothesis non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for the
decaying-momentum, `1 / √t`-scheduled HGM regret and average-regret theorems
(`hgmDecaying_regret_le_of_mono`, `hgmDecaying_regret_le_sqrt_horizon`,
`hgmDecaying_avgRegret_le_div_sqrt`, `hgmDecaying_avgRegret_eventually_lt`), together with a
sharpness counterexample showing that monotonicity of `hgmInvStepWeight` is not automatic under
admissible hyperparameters alone.

## Main declarations

- `hgmDecaying_regret_fin2_nonvacuous`: unconditional joint-hypothesis witness on
  `EuclideanSpace ℝ (Fin 2)` with nonzero hindsight sensitivity (`γ = 1 / 2`), positive smoothed
  hindsight (`0 < s₂`), monotone `hgmInvStepWeight`, strictly positive regret for all `T ≥ 1`, and
  `O(1 / √T)` average-regret convergence.
- `exists_not_mono_hgmInvStepWeight`: witness on `EuclideanSpace ℝ (Fin 2)` showing that
  `hgmInvStepWeight` can strictly decrease from step `0` to step `1` under admissible parameters.
-/

public section

namespace Papers.arxiv_2506_22479

open Optimization

private lemma nat_add_one_le_two_pow_real (t : ℕ) : (t : ℝ) + 1 ≤ (2 : ℝ) ^ t := by
  induction t with
  | zero => norm_num
  | succ n ih =>
    have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)
    rw [Nat.cast_add_one, pow_succ]; linarith

private lemma exp_half_le_two_real : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 2 : ℝ)).le
  rw [mul_inv_cancel₀ (Real.exp_ne_zero _)] at h2; linarith

private lemma exp_le_one_add_two_mul_of_le {u b : ℝ} (hb0 : 0 ≤ b) (hub : u ≤ b)
    (hb1 : b ≤ 1 / 2) : Real.exp u ≤ 1 + 2 * b := by
  by_cases hu0 : u ≤ 0
  · exact (Real.exp_le_one_iff.mpr hu0).trans (by linarith)
  · push Not at hu0
    have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    rw [Real.exp_neg] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
    rw [mul_inv_cancel₀ (Real.exp_ne_zero u)] at h2
    have h3 : Real.exp u * (1 - u) ≤ (1 + 2 * u) * (1 - u) := h2.trans (by nlinarith)
    exact (le_of_mul_le_mul_right h3 (by linarith)).trans (by linarith)

private noncomputable def fin2SumLinear (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  r * (x 0 + x 1)

private lemma fin2SumLinear_props (r : ℝ) :
    ConvexOn ℝ Set.univ (fin2SumLinear r) ∧ Differentiable ℝ (fin2SumLinear r) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        gradient (fin2SumLinear r) x = WithLp.toLp 2 (fun _ : Fin 2 ↦ r) := by
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ r)
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) c
  have hEq : fin2SumLinear r = ⇑L := by
    ext x
    simp only [fin2SumLinear, L, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
      Fin.sum_univ_two, c, RCLike.inner_apply, conj_trivial]
    ring
  refine ⟨hEq ▸ L.toLinearMap.convexOn convex_univ, hEq ▸ L.differentiable, fun x ↦ ?_⟩
  have hg : HasGradientAt (fin2SumLinear r) c x := by
    rw [hasGradientAt_iff_hasFDerivAt]; exact hEq ▸ L.hasFDerivAt
  exact hg.gradient

private noncomputable def witnessCfg : HgmParams :=
  { lr := 1, beta1 := 1 / 4, beta2 := 1 / 4, gamma := 1 / 2, betaS := 1 / 4, eps := 1 }

private lemma witnessCfg_isAdmissible : witnessCfg.IsAdmissible := by
  rw [HgmParams.isAdmissible_iff]; norm_num [witnessCfg]

private noncomputable def witnessLoss (t : ℕ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fin2SumLinear ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ t)

private noncomputable def witnessGrad (t : ℕ) (_ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ t)

private noncomputable def wRollout (θ₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ) : HgmState 2 :=
  hgmDecayingRollout witnessCfg (1 / 4) witnessGrad t (HgmState.init θ₀)

private lemma witness_emaSecondMoment (n : ℕ) :
    emaSecondMoment (1 / 4 : ℝ) (fun k ↦ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k) n =
      (1 - (1 / 4 : ℝ) ^ n) * (4 * (1 / 8 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ m ih => rw [emaSecondMoment_succ, ih, pow_succ]; ring

private lemma witness_sqrt_secondMomentHat (θ₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ) (i : Fin 2) :
    Real.sqrt (hgmSecondMomentHat witnessCfg (wRollout θ₀ (t + 1)) i) =
      (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ t := by
  rw [wRollout, hgmSecondMomentHat_decayingRollout_init_eq_emaSecondMomentHat]
  change Real.sqrt (emaSecondMomentHat witnessCfg.beta2
    (fun k ↦ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k) (t + 1)) = _
  rw [emaSecondMomentHat_def, witnessCfg, witness_emaSecondMoment]
  have hden : (1 - (1 / 4 : ℝ) ^ (t + 1)) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero t))).ne'
  rw [mul_div_cancel_left₀ _ hden,
    show 4 * (1 / 8 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (t + 1) = ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ t) ^ 2 from
      by rw [mul_pow, ← pow_mul, mul_comm t 2, pow_mul, pow_succ]; norm_num; ring,
    Real.sqrt_sq (by positivity)]

private lemma witness_abs_firstMoment_succ_le (θ₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (i : Fin 2) :
    |(wRollout θ₀ (t + 1)).firstMoment i| ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ t := by
  rw [wRollout, hgmDecayingRollout_init_firstMoment_eq_emaDecayingFirstMoment]
  have hsum := abs_emaDecayingFirstMoment_le_sum (β1 := witnessCfg.beta1) (lam := (1 / 4 : ℝ))
    (by norm_num [witnessCfg]) (by norm_num [witnessCfg]) (by norm_num) (by norm_num)
    (fun k ↦ witnessGrad k (wRollout θ₀ k).params i) (t + 1)
  have hcongr : ∀ k ∈ Finset.range (t + 1),
      witnessCfg.beta1 ^ (t + 1 - 1 - k) * |witnessGrad k (wRollout θ₀ k).params i| =
        (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ t := fun k hk ↦ by
    have hk_le : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [abs_of_pos (by simp only [witnessGrad]; positivity : 0 < witnessGrad k _ i),
      witnessCfg, Nat.add_sub_cancel]
    calc (1 / 4 : ℝ) ^ (t - k) * ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k)
        = (1 / 8 : ℝ) * ((1 / 4 : ℝ) ^ (t - k) * (1 / 4 : ℝ) ^ k) := by ring
      _ = (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ t := by rw [← pow_add, Nat.sub_add_cancel hk_le]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add_one] at hsum
  dsimp only [wRollout] at hsum
  have hle := mul_le_mul_of_nonneg_right (nat_add_one_le_two_pow_real t)
    (by positivity : 0 ≤ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ t)
  have heq : (2 : ℝ) ^ t * ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ t) = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ t := by
    rw [mul_left_comm, ← mul_pow]; norm_num
  linarith

private lemma witness_abs_cosineSim_le (θ₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    |hgmCosineSim (witnessGrad t (wRollout θ₀ t).params) (wRollout θ₀ t).firstMoment
      witnessCfg.eps| ≤ (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ t := by
  cases t with
  | zero =>
    simp only [wRollout, hgmDecayingRollout_zero, HgmState.init_firstMoment,
      hgmCosineSim_zero_right, abs_zero, pow_zero, mul_one]; norm_num
  | succ k =>
    rw [hgmCosineSim_def]
    have hden_ge : 1 ≤ ‖witnessGrad (k + 1) (wRollout θ₀ (k + 1)).params‖ *
        ‖(wRollout θ₀ (k + 1)).firstMoment‖ + witnessCfg.eps := by
      have := mul_nonneg (norm_nonneg (witnessGrad (k + 1) (wRollout θ₀ (k + 1)).params))
        (norm_nonneg (wRollout θ₀ (k + 1)).firstMoment)
      simp only [witnessCfg]; linarith
    have hden_pos : 0 < ‖witnessGrad (k + 1) (wRollout θ₀ (k + 1)).params‖ *
        ‖(wRollout θ₀ (k + 1)).firstMoment‖ + witnessCfg.eps := by linarith
    rw [abs_div, abs_of_pos hden_pos]
    refine (div_le_self (abs_nonneg _) hden_ge).trans ?_
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    have hterm : ∀ i : Fin 2, |inner ℝ (witnessGrad (k + 1) (wRollout θ₀ (k + 1)).params i)
        ((wRollout θ₀ (k + 1)).firstMoment i)| ≤ (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := fun i ↦ by
      have hm := witness_abs_firstMoment_succ_le θ₀ k i
      have hg : witnessGrad (k + 1) (wRollout θ₀ (k + 1)).params i =
          (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := rfl
      rw [RCLike.inner_apply, conj_trivial, mul_comm, abs_mul, hg,
        abs_of_pos (by positivity : (0 : ℝ) < (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ (k + 1))]
      have hk_pow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hp4 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k + 1) := by positivity
      nlinarith
    exact (abs_add_le _ _).trans (by linarith [hterm 0, hterm 1])

private lemma witness_abs_hindsight_succ_le (θ₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    |(wRollout θ₀ (t + 1)).hindsight| ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ t := by
  induction t with
  | zero =>
    simp only [wRollout, hgmDecayingRollout_succ, hgmDecayingRollout_zero,
      hgmDecayingStep_hindsight, HgmState.init_hindsight, HgmState.init_firstMoment,
      hgmCosineSim_zero_right, hgmSmoothSignal_self, abs_zero, pow_zero, mul_one]; norm_num
  | succ m ih =>
    have hstep : (wRollout θ₀ (m + 1)).step = m + 1 := by simp [wRollout]
    have hc := witness_abs_cosineSim_le θ₀ (m + 1)
    have hpow : (1 / 4 : ℝ) ^ (m + 1) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by norm_num)
    have hsucc : wRollout θ₀ (m + 2) = hgmDecayingStep witnessCfg (1 / 4)
        (wRollout θ₀ (m + 1)) (witnessGrad (m + 1) (wRollout θ₀ (m + 1)).params) := by
      simp [wRollout, hgmDecayingRollout_succ]
    rw [hsucc, hgmDecayingStep_hindsight, hgmSmoothSignal_def]
    have htri := abs_add_le (witnessCfg.betaS * (wRollout θ₀ (m + 1)).hindsight)
      ((1 - witnessCfg.betaS) * hgmCosineSim (witnessGrad (m + 1) (wRollout θ₀ (m + 1)).params)
        (wRollout θ₀ (m + 1)).firstMoment witnessCfg.eps)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num [witnessCfg] : 0 < witnessCfg.betaS),
      abs_of_pos (by norm_num [witnessCfg] : 0 < 1 - witnessCfg.betaS)] at htri
    have hp_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
    simp only [witnessCfg] at ih hc htri ⊢
    rw [pow_succ']; linarith

private lemma witness_hindsight_two_pos (θ₀ : EuclideanSpace ℝ (Fin 2)) :
    0 < (wRollout θ₀ 2).hindsight := by
  have hs1 : (wRollout θ₀ 1).hindsight = 0 := by
    simp [wRollout, hgmDecayingRollout_succ, hgmDecayingRollout_zero]
  have hm1 : ∀ i : Fin 2, (wRollout θ₀ 1).firstMoment i = 3 / 32 := fun i ↦ by
    simp only [wRollout, hgmDecayingRollout_succ, hgmDecayingRollout_zero,
      hgmDecayingStep_firstMoment_apply, HgmState.init_step, HgmState.init_firstMoment,
      PiLp.zero_apply, witnessGrad, witnessCfg]; norm_num
  have hinner : 0 < inner ℝ (witnessGrad 1 (wRollout θ₀ 1).params) (wRollout θ₀ 1).firstMoment := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      hm1 0, hm1 1, witnessGrad]; norm_num
  have hc : 0 < hgmCosineSim (witnessGrad 1 (wRollout θ₀ 1).params)
      (wRollout θ₀ 1).firstMoment witnessCfg.eps :=
    div_pos hinner (norm_mul_norm_add_eps_pos _ _ witnessCfg_isAdmissible.eps_pos)
  have hstep : (wRollout θ₀ 1).step = 1 := by simp [wRollout]
  rw [show wRollout θ₀ 2 = hgmDecayingStep witnessCfg (1 / 4) (wRollout θ₀ 1)
    (witnessGrad (wRollout θ₀ 1).step (wRollout θ₀ 1).params) from rfl,
    hgmDecayingStep_hindsight, hstep, hs1, hgmSmoothSignal_def]
  have h1β : (0 : ℝ) < 1 - witnessCfg.betaS := by norm_num [witnessCfg]
  linarith [mul_pos h1β hc]

private lemma witness_invStepWeight_eq (θ₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ) (i : Fin 2) :
    hgmInvStepWeight witnessCfg (1 / 4) witnessGrad θ₀ t i =
      ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ t + 1) * Real.sqrt ((t : ℝ) + 1) /
        (2 * Real.exp ((1 / 2 : ℝ) * (wRollout θ₀ (t + 1)).hindsight)) := by
  rw [hgmInvStepWeight_def]
  change ((1 - witnessCfg.beta1 ^ (t + 1)) / (1 - witnessCfg.beta1 * (1 / 4 : ℝ) ^ t)) *
      ((Real.sqrt (hgmSecondMomentHat witnessCfg (wRollout θ₀ (t + 1)) i) + witnessCfg.eps) /
        (2 * hgmEffectiveLr (witnessCfg.lr / Real.sqrt ((t : ℝ) + 1)) witnessCfg.gamma
          (wRollout θ₀ (t + 1)).hindsight)) = _
  rw [witness_sqrt_secondMomentHat, hgmEffectiveLr_def]
  simp only [witnessCfg, ← pow_succ']
  have hden : 1 - (1 / 4 : ℝ) ^ (t + 1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero t))).ne'
  have hs_ne : Real.sqrt ((t : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp_ne : Real.exp ((1 / 2 : ℝ) * (wRollout θ₀ (t + 1)).hindsight) ≠ 0 :=
    Real.exp_ne_zero _
  field_simp [hden, hs_ne, hexp_ne]

private lemma witness_invStepWeight_mono (θ₀ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) (t : ℕ) :
    hgmInvStepWeight witnessCfg (1 / 4) witnessGrad θ₀ t i ≤
      hgmInvStepWeight witnessCfg (1 / 4) witnessGrad θ₀ (t + 1) i := by
  rw [witness_invStepWeight_eq, witness_invStepWeight_eq]
  set s1 := (wRollout θ₀ (t + 1)).hindsight
  set s2 := (wRollout θ₀ (t + 2)).hindsight
  set p : ℝ := (1 / 2 : ℝ) ^ t
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hu_le : (1 / 2 : ℝ) * (s2 - s1) ≤ (1 / 16 : ℝ) * p := by
    have hs1 := (abs_le.mp (witness_abs_hindsight_succ_le θ₀ t)).1
    have hs2 := (abs_le.mp (witness_abs_hindsight_succ_le θ₀ (t + 1))).2
    have hp_next : (1 / 2 : ℝ) ^ (t + 1) ≤ p := by rw [pow_succ']; linarith
    linarith
  have hexp_u : Real.exp ((1 / 2 : ℝ) * (s2 - s1)) ≤ 1 + (1 / 8 : ℝ) * p := by
    linarith [exp_le_one_add_two_mul_of_le (by positivity) hu_le (by linarith)]
  have hpoly : ((1 / 8 : ℝ) * p + 1) * Real.exp ((1 / 2 : ℝ) * (s2 - s1)) ≤
      ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (t + 1) + 1) * (1 + (1 / 4 : ℝ) * p) := by
    have h1 := mul_le_mul_of_nonneg_left hexp_u (by positivity : (0 : ℝ) ≤ (1 / 8 : ℝ) * p + 1)
    rw [show (1 / 2 : ℝ) ^ (t + 1) = (1 / 2 : ℝ) * p by rw [pow_succ']]; nlinarith
  have hsqrt_le :
      (1 + (1 / 4 : ℝ) * p) * Real.sqrt ((t : ℝ) + 1) ≤ Real.sqrt ((t : ℝ) + 1 + 1) := by
    have hp_t : p * ((t : ℝ) + 1) ≤ 1 := by
      calc p * ((t : ℝ) + 1) ≤ p * (2 : ℝ) ^ t :=
            mul_le_mul_of_nonneg_left (nat_add_one_le_two_pow_real t) hp0
        _ = ((1 / 2 : ℝ) * 2) ^ t := by rw [mul_pow]
        _ = 1 := by norm_num
    have hquad : (1 + (1 / 4 : ℝ) * p) ^ 2 ≤ 1 + p := by nlinarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + (1 / 4 : ℝ) * p), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hs_nn : 0 ≤ Real.sqrt ((t : ℝ) + 1) := Real.sqrt_nonneg _
  have hmain :
      ((1 / 8 : ℝ) * p + 1) * Real.sqrt ((t : ℝ) + 1) * Real.exp ((1 / 2 : ℝ) * (s2 - s1)) ≤
        ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (t + 1) + 1) * Real.sqrt ((t : ℝ) + 1 + 1) := by
    have h1 := mul_le_mul_of_nonneg_right hpoly hs_nn
    have h2 := mul_le_mul_of_nonneg_left hsqrt_le
      (by positivity : 0 ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (t + 1) + 1)
    linarith
  rw [Nat.cast_add_one, div_le_div_iff₀ (by positivity) (by positivity),
    show Real.exp ((1 / 2 : ℝ) * s2) =
      Real.exp ((1 / 2 : ℝ) * s1) * Real.exp ((1 / 2 : ℝ) * (s2 - s1)) from
      by rw [← Real.exp_add]; congr 1; ring]
  have hmul :=
    mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ 2 * Real.exp ((1 / 2 : ℝ) * s1))
  linarith

private lemma witness_step_params_diff_le (θ₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ) (i : Fin 2) :
    |(wRollout θ₀ (t + 1)).params i - (wRollout θ₀ t).params i| ≤
      (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ t := by
  have hnext_eq : wRollout θ₀ (t + 1) =
      hgmDecayingStep witnessCfg (1 / 4) (wRollout θ₀ t)
        (witnessGrad t (wRollout θ₀ t).params) := by simp [wRollout, hgmDecayingRollout_succ]
  have hstep : (wRollout θ₀ t).step = t := by simp [wRollout]
  rw [hnext_eq, hgmDecayingStep_params_eq_hat, hstep, ← hnext_eq, sub_sub_cancel_left, abs_neg,
    abs_mul, abs_div]
  have hs_abs : |(wRollout θ₀ (t + 1)).hindsight| ≤ 1 := by
    have hp : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [witness_abs_hindsight_succ_le θ₀ t]
  have hη_pos : 0 < hgmEffectiveLr (witnessCfg.lr / Real.sqrt ((t + 1 : ℕ) : ℝ))
      witnessCfg.gamma (wRollout θ₀ (t + 1)).hindsight :=
    hgmEffectiveLr_pos (div_pos witnessCfg_isAdmissible.lr_pos (Real.sqrt_pos.mpr (by positivity)))
  have hη_le : hgmEffectiveLr (witnessCfg.lr / Real.sqrt ((t + 1 : ℕ) : ℝ))
      witnessCfg.gamma (wRollout θ₀ (t + 1)).hindsight ≤ 2 := by
    have h1 := hgmEffectiveLr_le_of_abs_le_one (gamma := witnessCfg.gamma)
      (div_nonneg witnessCfg_isAdmissible.lr_pos.le (Real.sqrt_nonneg ((t + 1 : ℕ) : ℝ))) hs_abs
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt ((t + 1 : ℕ) : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos t)
    have hlr_le : witnessCfg.lr / Real.sqrt ((t + 1 : ℕ) : ℝ) ≤ 1 := by
      simp only [witnessCfg]; exact div_le_one_of_le₀ hsqrt_ge (by positivity)
    have hexp : Real.exp |witnessCfg.gamma| ≤ 2 := by
      rw [show |witnessCfg.gamma| = 1 / 2 by norm_num [witnessCfg]]; exact exp_half_le_two_real
    nlinarith [Real.exp_pos |witnessCfg.gamma|]
  have hm_hat_le : |hgmFirstMomentHat witnessCfg (wRollout θ₀ (t + 1)) i| ≤
      (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ t := by
    rw [hgmFirstMomentHat_def]
    have hstep1 : (wRollout θ₀ (t + 1)).step = t + 1 := by simp [wRollout]
    have hden_ge : (3 / 4 : ℝ) ≤ 1 - witnessCfg.beta1 ^ (wRollout θ₀ (t + 1)).step := by
      rw [hstep1]; simp only [witnessCfg]
      have hp : (1 / 4 : ℝ) ^ (t + 1) ≤ 1 / 4 := by
        simpa [pow_one] using pow_le_pow_of_le_one
          (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) (Nat.succ_pos t)
      linarith
    have hden_pos : 0 < 1 - witnessCfg.beta1 ^ (wRollout θ₀ (t + 1)).step := by linarith
    rw [abs_div, abs_of_pos hden_pos]
    have hd := div_le_div₀ (by positivity) (witness_abs_firstMoment_succ_le θ₀ t i)
      (by norm_num) hden_ge
    linarith
  have hsqrt_nn : 0 ≤ Real.sqrt (hgmSecondMomentHat witnessCfg (wRollout θ₀ (t + 1)) i) :=
    Real.sqrt_nonneg _
  have hden_v_ge : 1 ≤ Real.sqrt (hgmSecondMomentHat witnessCfg (wRollout θ₀ (t + 1)) i) +
      witnessCfg.eps := by simp only [witnessCfg] at hsqrt_nn ⊢; linarith
  have hden_v_pos : 0 < Real.sqrt (hgmSecondMomentHat witnessCfg (wRollout θ₀ (t + 1)) i) +
      witnessCfg.eps := by linarith
  rw [abs_of_pos hη_pos, abs_of_pos hden_v_pos]
  have hfrac_le : |hgmFirstMomentHat witnessCfg (wRollout θ₀ (t + 1)) i| /
      (Real.sqrt (hgmSecondMomentHat witnessCfg (wRollout θ₀ (t + 1)) i) + witnessCfg.eps) ≤
      (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ t := (div_le_self (abs_nonneg _) hden_v_ge).trans hm_hat_le
  have hmul := mul_le_mul hη_le hfrac_le (by positivity) (by norm_num)
  linarith

private lemma witness_params_bounds (t : ℕ) (i : Fin 2) :
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    1 / 3 + (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ t ≤ (wRollout θ₀ t).params i ∧
      (wRollout θ₀ t).params i ≤ 5 / 3 - (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ t := by
  dsimp only
  set θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  induction t with
  | zero =>
    have h0 : (wRollout θ₀ 0).params i = 1 := by fin_cases i <;> simp [wRollout, θ₀]
    rw [h0]; norm_num
  | succ m ih =>
    have hdiff := abs_le.mp (witness_step_params_diff_le θ₀ m i)
    have hp : (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) = (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ m := by
      rw [pow_succ']; ring
    rw [hp]; exact ⟨by linarith [ih.1, hdiff.1], by linarith [ih.2, hdiff.2]⟩

/-- Unconditional joint-hypothesis non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for
`hgmDecaying_regret_le_of_mono`, `hgmDecaying_regret_le_sqrt_horizon`,
`hgmDecaying_avgRegret_le_div_sqrt`, and `hgmDecaying_avgRegret_eventually_lt`. -/
theorem hgmDecaying_regret_fin2_nonvacuous :
    ∃ (cfg : HgmParams) (lam DInf GInf : ℝ) (f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (θ₀ θStar : EuclideanSpace ℝ (Fin 2)),
      cfg.IsAdmissible ∧ 0 < cfg.beta1 ∧ 0 < cfg.beta2 ∧
      cfg.beta1 ^ 2 / cfg.beta2 < 1 ∧ 0 < cfg.gamma ∧ 0 < cfg.betaS ∧
      0 < lam ∧ lam < 1 ∧ 0 < DInf ∧ 0 < GInf ∧
      (∀ t, ConvexOn ℝ Set.univ (f t)) ∧
      (∀ t, Differentiable ℝ (f t)) ∧
      (∀ t, ∀ i : Fin 2,
        |gradient (f t) (hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t
          (HgmState.init θ₀)).params i| ≤ GInf) ∧
      (∀ t, ∀ i : Fin 2,
        |(hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t
          (HgmState.init θ₀)).params i - θStar i| ≤ DInf) ∧
      (∀ i : Fin 2, ∀ t,
        hgmInvStepWeight cfg lam (fun k ↦ gradient (f k)) θ₀ t i ≤
          hgmInvStepWeight cfg lam (fun k ↦ gradient (f k)) θ₀ (t + 1) i) ∧
      0 < (hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) 2
        (HgmState.init θ₀)).hindsight ∧
      (∀ T : ℕ, 1 ≤ T →
        0 < onlineRegret T f
          (fun t ↦ (hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t
            (HgmState.init θ₀)).params) θStar) ∧
      (∀ δ : ℝ, 0 < δ → ∃ T₀ : ℕ, ∀ T ≥ T₀,
        onlineRegret T f
          (fun t ↦ (hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t
            (HgmState.init θ₀)).params) θStar / (T : ℝ) < δ) := by
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hgrad_eq : (fun k ↦ gradient (witnessLoss k)) = witnessGrad := by
    ext k x i; rw [witnessLoss, (fin2SumLinear_props _).2.2 x]; rfl
  have hconv : ∀ t, ConvexOn ℝ Set.univ (witnessLoss t) := fun t ↦ (fin2SumLinear_props _).1
  have hdiff : ∀ t, Differentiable ℝ (witnessLoss t) := fun t ↦ (fin2SumLinear_props _).2.1
  have hbdd_g : ∀ t, ∀ i : Fin 2,
      |gradient (witnessLoss t) (wRollout θ₀ t).params i| ≤ (1 / 8 : ℝ) := fun t i ↦ by
    rw [witnessLoss, (fin2SumLinear_props _).2.2 _]
    have hp : (1 / 4 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [abs_of_pos (by positivity)]; linarith
  have hbdd_θ : ∀ t, ∀ i : Fin 2,
      |(wRollout θ₀ t).params i - (0 : EuclideanSpace ℝ (Fin 2)) i| ≤ 2 := fun t i ↦ by
    have hb := witness_params_bounds t i
    have hp : (0 : ℝ) < (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ t := by positivity
    simp only [PiLp.zero_apply, sub_zero]
    exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  dsimp only [wRollout] at hbdd_g hbdd_θ
  rw [← hgrad_eq] at hbdd_g hbdd_θ
  have hmono : ∀ i : Fin 2, ∀ t,
      hgmInvStepWeight witnessCfg (1 / 4) (fun k ↦ gradient (witnessLoss k)) θ₀ t i ≤
        hgmInvStepWeight witnessCfg (1 / 4) (fun k ↦ gradient (witnessLoss k)) θ₀ (t + 1) i :=
    fun i t ↦ by rw [hgrad_eq]; exact witness_invStepWeight_mono θ₀ i t
  refine ⟨witnessCfg, 1 / 4, 2, 1 / 8, witnessLoss, θ₀, 0,
    witnessCfg_isAdmissible, by norm_num [witnessCfg], by norm_num [witnessCfg],
    by norm_num [witnessCfg], by norm_num [witnessCfg], by norm_num [witnessCfg],
    by norm_num, by norm_num, by norm_num, by norm_num,
    hconv, hdiff, hbdd_g, hbdd_θ, hmono, ?_, ?_, ?_⟩
  · rw [hgrad_eq]; exact witness_hindsight_two_pos θ₀
  · intro T hT
    rw [onlineRegret_def, hgrad_eq]
    refine Finset.sum_pos (fun t _ ↦ ?_) ⟨0, Finset.mem_range.mpr hT⟩
    change 0 < witnessLoss t (wRollout θ₀ t).params - witnessLoss t 0
    have hb0 := witness_params_bounds t 0; have hb1 := witness_params_bounds t 1
    have hp : (0 : ℝ) < (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ t := by positivity
    simp only [witnessLoss, fin2SumLinear, PiLp.zero_apply, add_zero, mul_zero, sub_zero]
    exact mul_pos (by positivity) (by linarith [hb0.1, hb1.1])
  · intro δ hδ
    exact hgmDecaying_avgRegret_eventually_lt witnessCfg_isAdmissible (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [witnessCfg]) (by norm_num [witnessCfg])
      witnessLoss θ₀ 0 hconv (fun t ↦ hdiff t _) hbdd_g hbdd_θ hmono hδ

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)` showing that `hgmInvStepWeight` can strictly
decrease from step `0` to step `1` under admissible hyperparameters with bounded gradients. -/
theorem exists_not_mono_hgmInvStepWeight :
    ∃ (cfg : HgmParams) (lam G GInf : ℝ) (f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (θ₀ : EuclideanSpace ℝ (Fin 2)),
      cfg.IsAdmissible ∧ 0 < cfg.beta2 ∧ cfg.beta1 ^ 2 / cfg.beta2 < 1 ∧
      0 < lam ∧ lam < 1 ∧ 0 < G ∧ 0 < GInf ∧
      (∀ t, ConvexOn ℝ Set.univ (f t) ∧ Differentiable ℝ (f t) ∧
        (∀ x, ‖gradient (f t) x‖ ≤ G ∧ ‖(gradient (f t) x).ofLp‖ ≤ GInf)) ∧
      hgmInvStepWeight cfg lam (fun k ↦ gradient (f k)) θ₀ 1 0 <
        hgmInvStepWeight cfg lam (fun k ↦ gradient (f k)) θ₀ 0 0 := by
  let cfg : HgmParams :=
    { lr := 1, beta1 := 0, beta2 := 1 / 2, gamma := 10, betaS := 0, eps := 1 / 100 }
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ fin2SumLinear 1
  have hcfg : cfg.IsAdmissible := by rw [HgmParams.isAdmissible_iff]; norm_num [cfg]
  have hnorm_g : ‖g‖ ≤ 2 := by
    have hsq : ‖g‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp only [g]; norm_num
    nlinarith [norm_nonneg g]
  have hnorm_inf_g : ‖g.ofLp‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp [g]
  refine ⟨cfg, 1 / 2, 2, 1, f, 0, hcfg, by norm_num [cfg], by norm_num [cfg], by norm_num,
    by norm_num, by norm_num, by norm_num,
    fun t ↦ ⟨(fin2SumLinear_props 1).1, (fin2SumLinear_props 1).2.1,
      fun x ↦ ⟨by rw [(fin2SumLinear_props 1).2.2 x]; exact hnorm_g,
        by rw [(fin2SumLinear_props 1).2.2 x]; exact hnorm_inf_g⟩⟩,
    ?_⟩
  have hgrad_fun : (fun k ↦ gradient (f k)) = fun _ _ ↦ g := by
    ext k x i; rw [(fin2SumLinear_props 1).2.2 x]
  rw [hgrad_fun]
  let st1 := hgmDecayingRollout cfg (1 / 2) (fun _ _ ↦ g) 1 (HgmState.init 0)
  let st2 := hgmDecayingRollout cfg (1 / 2) (fun _ _ ↦ g) 2 (HgmState.init 0)
  have hm1 : st1.firstMoment = g := by
    ext i; simp [st1, hgmDecayingRollout_succ, hgmDecayingRollout_zero, cfg]
  have hs1 : st1.hindsight = 0 := by simp [st1, hgmDecayingRollout_succ, hgmDecayingRollout_zero]
  have hs2 : st2.hindsight = 200 / 201 := by
    rw [show st2 = hgmDecayingStep cfg (1 / 2) st1 g from rfl, hgmDecayingStep_hindsight, hm1]
    have hinner : inner ℝ g g = 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [g]; norm_num
    have hnorm : ‖g‖ * ‖g‖ = 2 := by
      rw [← sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [g]; norm_num
    simp only [cfg, hgmSmoothSignal_zero_left, hgmCosineSim_def, hinner, hnorm]; norm_num
  have hv1 : hgmSecondMomentHat cfg st1 0 = 1 := by
    simp [st1, hgmSecondMomentHat_def, g, cfg]; norm_num
  have hv2 : hgmSecondMomentHat cfg st2 0 = 1 := by
    simp [st2, hgmSecondMomentHat_def, g, cfg]; norm_num
  have hw0 : hgmInvStepWeight cfg (1 / 2) (fun _ _ ↦ g) 0 0 0 = 101 / 200 := by
    rw [hgmInvStepWeight_def, hv1, hs1]; simp only [cfg]; norm_num
  have hw1 : hgmInvStepWeight cfg (1 / 2) (fun _ _ ↦ g) 0 1 0 =
      (101 / 200 : ℝ) * (Real.sqrt 2 / Real.exp (2000 / 201)) := by
    rw [hgmInvStepWeight_def, hv2, hs2, hgmEffectiveLr_def]; simp only [cfg]
    have hsqrt2 : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hexp : Real.exp (2000 / 201 : ℝ) ≠ 0 := Real.exp_ne_zero _
    field_simp [hsqrt2, hexp]; norm_num; ring
  rw [hw0, hw1]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hexp_gt : (2 : ℝ) < Real.exp (2000 / 201 : ℝ) := by
    linarith [Real.add_one_le_exp (2000 / 201 : ℝ)]
  have hfrac_lt : Real.sqrt 2 / Real.exp (2000 / 201 : ℝ) < 1 :=
    (div_lt_one (Real.exp_pos _)).mpr (hsqrt2_lt.trans hexp_gt)
  nlinarith

end Papers.arxiv_2506_22479

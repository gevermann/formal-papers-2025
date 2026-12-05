module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Clarkson, Konstantin Avrachenkov,
   Eitan Altman, "Queues with inspection cost: To see or not to see?", arXiv:2503.13232 (v1),
   https://arxiv.org/abs/2503.13232, DOI: https://doi.org/10.1007/s11134-025-09940-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13232.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form Steady-State Distribution and Expected Utility Identities

Derives the normalization and detailed-balance equations for the state-dependent M/M/1 steady-state
queue-length distribution `π_i`, along with closed-form algebraic expressions for `U_J(P_I, P_J)`,
`U_I(P_I, P_J)`, `U_{J-I}(P_I, P_J)`, and their boundary specializations (`P_I = 0`, `P_I = 1`,
`P_B = 0`, and `n_e = 1`).

## Main declarations

- `hasSum_steadyStateProb`, `tsum_steadyStateProb_eq_one`, `detailed_balance_below`,
  `detailed_balance_above`: steady-state normalization and detailed balance
  (`\eqref{eqn:steadystate}`, `\eqref{eqn:pi_0}`).
- `probQueueLt_threshold_eq`, `probQueueGe_threshold_eq`, `expectedQueue_add_one_eq`: closed-form
  queue-length tail probabilities and expectations.
- `utilityJoin_eq`, `utilityInspect_eq`: general closed-form utility expressions
  (`\eqref{eqn:VJ_form_gen}`, `\eqref{eqn:EQ_gen_supp}`, `\eqref{eqn:VI_form_gen}`).
- `utilityJoin_zero_left`, `utilityInspect_zero_left`: no-inspection specializations (`P_I = 0`,
  `\eqref{eqn:VJ_0,p_J}`, `\eqref{eqn:VI_0,p_J}`).
- `utilityJoin_one_zero`, `utilityInspect_one_zero`: full-inspection specializations (`P_I = 1`,
  `\eqref{eqn:VJ_1,*}`, `\eqref{eqn:VI_1,*}`).
- `utilityDiff_eq_cond`, `utilityDiff_eq`: utility difference `U_{J-I}` (`\eqref{eqn:V_J-I_eqn}`,
  `\eqref{eqn:V_J-I_eqn_closed}`).
- `utilityJoin_of_threshold_one`, `utilityInspect_of_threshold_one`, `utilityInspect_noBalk`:
  specializations for `n_e = 1` (`\eqref{eqn:VJ_l=1}`, `\eqref{eqn:VI_l=1}`) and `P_B = 0`
  (`\eqref{eqn:V_I_nobalk}`).

## Source correspondence

- `PriceofInfo.tex`, Section 2 (`sec:utility`), equations
  `\eqref{eqn:steadystate}`–`\eqref{eqn:V_J-I_eqn_closed}`, plus Section 4.3 equations
  `\eqref{eqn:VJ_l=1}`, `\eqref{eqn:VI_l=1}` and Appendix C.2 equation `\eqref{eqn:V_I_nobalk}`.

## Formalization Notes

- None in this module.
-/

public section

namespace Papers.arxiv_2503_13232

noncomputable section

private lemma arith_geom_sum_mul_sq (r : ℝ) (n : ℕ) :
    (1 - r) ^ 2 * (∑ i ∈ Finset.range n, (i : ℝ) * r ^ i) =
      r * (1 - r ^ n) - (n : ℝ) * r ^ n * (1 - r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma geom_sum_of_ne_one {r : ℝ} (hr : r ≠ 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ i = (1 - r ^ n) / (1 - r) := by
  have h1 : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  have h2 := geom_sum_mul r n
  apply (eq_div_iff h1).mpr
  linarith [show (∑ i ∈ Finset.range n, r ^ i) * (1 - r) =
      -((∑ i ∈ Finset.range n, r ^ i) * (r - 1)) by ring,
    show 1 - r ^ n = -(r ^ n - 1) by ring]

private lemma traffic_bounds {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    0 ≤ aboveTrafficIntensity lam mu P_J ∧
      aboveTrafficIntensity lam mu P_J ≤ belowTrafficIntensity lam mu P_I P_J ∧
      belowTrafficIntensity lam mu P_I P_J < 1 := by
  rw [isValidBaseParams_iff] at hp
  rw [isValidStrategy_iff] at hs
  rcases hp with ⟨hlam, hmu, _, _⟩
  rcases hs with ⟨hPI, hPJ, hsum⟩
  have hmu_pos : 0 < mu := lt_trans hlam hmu
  have hrho_nonneg : 0 ≤ lam / mu := div_nonneg hlam.le hmu_pos.le
  have hrho_lt : lam / mu < 1 := (div_lt_one hmu_pos).2 hmu
  simp only [aboveTrafficIntensity_apply, belowTrafficIntensity_apply]
  refine ⟨mul_nonneg hPJ hrho_nonneg, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) hrho_nonneg
  · calc
      (P_I + P_J) * (lam / mu) ≤ 1 * (lam / mu) :=
        mul_le_mul_of_nonneg_right hsum hrho_nonneg
      _ = lam / mu := one_mul _
      _ < 1 := hrho_lt

/-- Denominator `1 - ρ_U - (ρ_L - ρ_U) * ρ_L ^ n_e` appearing in `\eqref{eqn:VI_form_gen}` and
`\eqref{eqn:VJ_form_gen}` is strictly positive. -/
lemma denom_pos {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    let n := naorThreshold mu R c_w
    let rL := belowTrafficIntensity lam mu P_I P_J
    let rU := aboveTrafficIntensity lam mu P_J
    0 < 1 - rU - (rL - rU) * rL ^ n := by
  dsimp only
  obtain ⟨hrU0, hrUL, hrL1⟩ := traffic_bounds hp hs
  have hrU1 : aboveTrafficIntensity lam mu P_J < 1 := lt_of_le_of_lt hrUL hrL1
  have hrL0 : 0 ≤ belowTrafficIntensity lam mu P_I P_J := le_trans hrU0 hrUL
  have hpow_le : belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w ≤ 1 :=
    pow_le_one₀ hrL0 hrL1.le
  have hdiff_nonneg :
      0 ≤ belowTrafficIntensity lam mu P_I P_J - aboveTrafficIntensity lam mu P_J :=
    sub_nonneg.mpr hrUL
  nlinarith [pow_nonneg hrL0 (naorThreshold mu R c_w)]

private lemma denom_ne_zero {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    1 - aboveTrafficIntensity lam mu P_J -
      (belowTrafficIntensity lam mu P_I P_J - aboveTrafficIntensity lam mu P_J) *
        belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w ≠ 0 :=
  (denom_pos hp hs).ne'

/-- The steady-state empty-queue probability `π_0` is strictly positive and satisfies the
rational identity `\eqref{eqn:pi_0}`. -/
lemma steadyStateProb0_eq {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    let n := naorThreshold mu R c_w
    let rL := belowTrafficIntensity lam mu P_I P_J
    let rU := aboveTrafficIntensity lam mu P_J
    steadyStateProb0 lam mu R c_w P_I P_J =
      (1 - rL) * (1 - rU) / (1 - rU - (rL - rU) * rL ^ n) := by
  dsimp only
  obtain ⟨hrU0, hrUL, hrL1⟩ := traffic_bounds hp hs
  have hrU1 : aboveTrafficIntensity lam mu P_J < 1 := lt_of_le_of_lt hrUL hrL1
  have h1rL : 1 - belowTrafficIntensity lam mu P_I P_J ≠ 0 := by linarith
  have h1rU : 1 - aboveTrafficIntensity lam mu P_J ≠ 0 := by linarith
  have hden := denom_ne_zero hp hs
  rw [steadyStateProb0_def]
  field_simp
  ring

lemma steadyStateProb0_pos {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    0 < steadyStateProb0 lam mu R c_w P_I P_J := by
  rw [steadyStateProb0_eq hp hs]
  obtain ⟨_, hrUL, hrL1⟩ := traffic_bounds hp hs
  have hrU1 : aboveTrafficIntensity lam mu P_J < 1 := lt_of_le_of_lt hrUL hrL1
  have hden := denom_pos hp hs
  dsimp only at hden
  exact div_pos (mul_pos (sub_pos.mpr hrL1) (sub_pos.mpr hrU1)) hden

lemma steadyStateProb_nonneg {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) (i : ℕ) :
    0 ≤ steadyStateProb lam mu R c_w P_I P_J i := by
  rw [steadyStateProb_def]
  dsimp only
  obtain ⟨hrU0, hrUL, _⟩ := traffic_bounds hp hs
  have hrL0 : 0 ≤ belowTrafficIntensity lam mu P_I P_J := le_trans hrU0 hrUL
  have hp0 := (steadyStateProb0_pos hp hs).le
  split_ifs
  · exact mul_nonneg (pow_nonneg hrL0 i) hp0
  · exact mul_nonneg (mul_nonneg (pow_nonneg hrL0 _) (pow_nonneg hrU0 _)) hp0

/-- Detailed balance below Naor's threshold: `lam * (P_I + P_J) * π_i = mu * π_{i + 1}` for
`i < n_e`. -/
lemma detailed_balance_below {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) {i : ℕ} (hi : i < naorThreshold mu R c_w) :
    lam * (P_I + P_J) * steadyStateProb lam mu R c_w P_I P_J i =
      mu * steadyStateProb lam mu R c_w P_I P_J (i + 1) := by
  have hmu : mu ≠ 0 := hp.mu_pos.ne'
  rw [steadyStateProb_def, steadyStateProb_def]
  dsimp only
  simp only [hi, ↓reduceIte]
  by_cases hi1 : i + 1 < naorThreshold mu R c_w
  · simp only [hi1, ↓reduceIte, belowTrafficIntensity_apply, pow_succ]
    field_simp
  · simp only [hi1, ↓reduceIte]
    have heq : i + 1 = naorThreshold mu R c_w := by omega
    simp only [← heq, Nat.sub_self, pow_zero, mul_one, belowTrafficIntensity_apply, pow_succ]
    field_simp

/-- Detailed balance at or above Naor's threshold: `lam * P_J * π_i = mu * π_{i + 1}` for
`i ≥ n_e`. -/
lemma detailed_balance_above {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) {i : ℕ} (hi : naorThreshold mu R c_w ≤ i) :
    lam * P_J * steadyStateProb lam mu R c_w P_I P_J i =
      mu * steadyStateProb lam mu R c_w P_I P_J (i + 1) := by
  have hmu : mu ≠ 0 := hp.mu_pos.ne'
  have hnot1 : ¬ i < naorThreshold mu R c_w := not_lt.mpr hi
  have hnot2 : ¬ i + 1 < naorThreshold mu R c_w := by omega
  rw [steadyStateProb_def, steadyStateProb_def]
  dsimp only
  simp only [hnot1, hnot2, ↓reduceIte]
  have hsub : i + 1 - naorThreshold mu R c_w = (i - naorThreshold mu R c_w) + 1 := by omega
  rw [hsub]
  simp only [aboveTrafficIntensity_apply, pow_succ]
  field_simp

private lemma sum_steadyStateProb_lt (lam mu R c_w P_I P_J : ℝ) :
    ∑ i ∈ Finset.range (naorThreshold mu R c_w), steadyStateProb lam mu R c_w P_I P_J i =
      (∑ i ∈ Finset.range (naorThreshold mu R c_w), belowTrafficIntensity lam mu P_I P_J ^ i) *
        steadyStateProb0 lam mu R c_w P_I P_J := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [steadyStateProb_def]
  dsimp only
  simp only [hi, ↓reduceIte]

private lemma sum_mul_steadyStateProb_lt (lam mu R c_w P_I P_J : ℝ) :
    ∑ i ∈ Finset.range (naorThreshold mu R c_w),
      (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i =
    (∑ i ∈ Finset.range (naorThreshold mu R c_w),
      (i : ℝ) * belowTrafficIntensity lam mu P_I P_J ^ i) *
      steadyStateProb0 lam mu R c_w P_I P_J := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [steadyStateProb_def]
  dsimp only
  simp only [hi, ↓reduceIte]
  ring

/-- Closed form for lower-tail probability `P(Q < n_e)`. -/
lemma probQueueLt_threshold_eq {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    let n := naorThreshold mu R c_w
    let rL := belowTrafficIntensity lam mu P_I P_J
    let rU := aboveTrafficIntensity lam mu P_J
    probQueueLt lam mu R c_w P_I P_J n =
      (1 - rU) * (1 - rL ^ n) / (1 - rU - (rL - rU) * rL ^ n) := by
  dsimp only
  obtain ⟨_, hrUL, hrL1⟩ := traffic_bounds hp hs
  have hrU1 : aboveTrafficIntensity lam mu P_J < 1 := lt_of_le_of_lt hrUL hrL1
  have hrL_ne : belowTrafficIntensity lam mu P_I P_J ≠ 1 := hrL1.ne
  rw [probQueueLt_def, sum_steadyStateProb_lt, geom_sum_of_ne_one hrL_ne, steadyStateProb0_eq hp hs]
  have h1rL : 1 - belowTrafficIntensity lam mu P_I P_J ≠ 0 := by linarith
  have hden := denom_ne_zero hp hs
  field_simp

/-- Upper-tail probability `P(Q ≥ n_e)` summability and closed form. -/
lemma hasSum_steadyStateProb_ge_threshold {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    let n := naorThreshold mu R c_w
    let rL := belowTrafficIntensity lam mu P_I P_J
    let rU := aboveTrafficIntensity lam mu P_J
    HasSum (fun k : ℕ ↦ steadyStateProb lam mu R c_w P_I P_J (n + k))
      ((1 - rL) * rL ^ n / (1 - rU - (rL - rU) * rL ^ n)) := by
  dsimp only
  obtain ⟨hrU0, hrUL, hrL1⟩ := traffic_bounds hp hs
  have hrU1 : aboveTrafficIntensity lam mu P_J < 1 := lt_of_le_of_lt hrUL hrL1
  have hgeom := (hasSum_geometric_of_lt_one hrU0 hrU1).mul_left
    (belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w *
      steadyStateProb0 lam mu R c_w P_I P_J)
  have hfun :
      (fun k : ℕ ↦ belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w *
        steadyStateProb0 lam mu R c_w P_I P_J * aboveTrafficIntensity lam mu P_J ^ k) =
      (fun k : ℕ ↦ steadyStateProb lam mu R c_w P_I P_J (naorThreshold mu R c_w + k)) := by
    ext k
    rw [steadyStateProb_def]
    dsimp only
    have hnot : ¬ naorThreshold mu R c_w + k < naorThreshold mu R c_w := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    ring
  rw [hfun] at hgeom
  convert hgeom using 1
  rw [steadyStateProb0_eq hp hs]
  have h1rU : 1 - aboveTrafficIntensity lam mu P_J ≠ 0 := by linarith
  have hden : 1 - aboveTrafficIntensity lam mu P_J -
      (belowTrafficIntensity lam mu P_I P_J - aboveTrafficIntensity lam mu P_J) *
        belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w ≠ 0 :=
    (denom_pos hp hs).ne'
  field_simp

/-- The steady-state distribution `π_i` sums to `1`. -/
lemma hasSum_steadyStateProb {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    HasSum (steadyStateProb lam mu R c_w P_I P_J) 1 := by
  have htail := hasSum_steadyStateProb_ge_threshold hp hs
  dsimp only at htail
  have hcomm : (fun k : ℕ ↦ steadyStateProb lam mu R c_w P_I P_J (k + naorThreshold mu R c_w)) =
      (fun k : ℕ ↦ steadyStateProb lam mu R c_w P_I P_J (naorThreshold mu R c_w + k)) := by
    ext k
    rw [Nat.add_comm]
  rw [← hcomm] at htail
  have hsum1 : (1 : ℝ) =
      (1 - belowTrafficIntensity lam mu P_I P_J) *
        belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w /
        (1 - aboveTrafficIntensity lam mu P_J -
          (belowTrafficIntensity lam mu P_I P_J - aboveTrafficIntensity lam mu P_J) *
            belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w) +
      ∑ i ∈ Finset.range (naorThreshold mu R c_w), steadyStateProb lam mu R c_w P_I P_J i := by
    rw [← probQueueLt_def, probQueueLt_threshold_eq hp hs]
    have hden : 1 - aboveTrafficIntensity lam mu P_J -
        (belowTrafficIntensity lam mu P_I P_J - aboveTrafficIntensity lam mu P_J) *
          belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w ≠ 0 :=
      (denom_pos hp hs).ne'
    generalize hden_eq : 1 - aboveTrafficIntensity lam mu P_J -
        (belowTrafficIntensity lam mu P_I P_J - aboveTrafficIntensity lam mu P_J) *
          belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w = d at hden ⊢
    field_simp [hden]
    rw [← hden_eq]
    ring
  rw [hsum1, ← hasSum_nat_add_iff (naorThreshold mu R c_w)]
  exact htail

lemma tsum_steadyStateProb_eq_one {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    ∑' i : ℕ, steadyStateProb lam mu R c_w P_I P_J i = 1 :=
  (hasSum_steadyStateProb hp hs).tsum_eq

/-- Closed form for `P(Q ≥ n_e)`. -/
lemma probQueueGe_threshold_eq {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    let n := naorThreshold mu R c_w
    let rL := belowTrafficIntensity lam mu P_I P_J
    let rU := aboveTrafficIntensity lam mu P_J
    probQueueGe lam mu R c_w P_I P_J n =
      (1 - rL) * rL ^ n / (1 - rU - (rL - rU) * rL ^ n) := by
  dsimp only
  rw [probQueueGe_def]
  have hs_summable : Summable (fun i : ℕ ↦
      if naorThreshold mu R c_w ≤ i then steadyStateProb lam mu R c_w P_I P_J i else 0) := by
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_)
      (hasSum_steadyStateProb hp hs).summable
    · split_ifs
      · exact steadyStateProb_nonneg hp hs i
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact steadyStateProb_nonneg hp hs i
  rw [← hs_summable.sum_add_tsum_nat_add (naorThreshold mu R c_w)]
  have hzero : ∑ i ∈ Finset.range (naorThreshold mu R c_w),
      (if naorThreshold mu R c_w ≤ i then steadyStateProb lam mu R c_w P_I P_J i else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hnot : ¬ naorThreshold mu R c_w ≤ i := not_le.mpr hi
    simp only [hnot, ↓reduceIte]
  rw [hzero, zero_add]
  have hcongr : (fun k : ℕ ↦ if naorThreshold mu R c_w ≤ k + naorThreshold mu R c_w then
      steadyStateProb lam mu R c_w P_I P_J (k + naorThreshold mu R c_w) else 0) =
      (fun k : ℕ ↦ steadyStateProb lam mu R c_w P_I P_J (naorThreshold mu R c_w + k)) := by
    ext k
    have hle : naorThreshold mu R c_w ≤ k + naorThreshold mu R c_w := Nat.le_add_left _ _
    simp only [hle, ↓reduceIte, Nat.add_comm]
  rw [hcongr]
  exact (hasSum_steadyStateProb_ge_threshold hp hs).tsum_eq

lemma probQueueLt_add_probQueueGe {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    let n := naorThreshold mu R c_w
    probQueueLt lam mu R c_w P_I P_J n + probQueueGe lam mu R c_w P_I P_J n = 1 := by
  dsimp only
  rw [probQueueLt_threshold_eq hp hs, probQueueGe_threshold_eq hp hs]
  have hden : 1 - aboveTrafficIntensity lam mu P_J -
      (belowTrafficIntensity lam mu P_I P_J - aboveTrafficIntensity lam mu P_J) *
        belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w ≠ 0 :=
    (denom_pos hp hs).ne'
  generalize hden_eq : 1 - aboveTrafficIntensity lam mu P_J -
      (belowTrafficIntensity lam mu P_I P_J - aboveTrafficIntensity lam mu P_J) *
        belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w = d at hden ⊢
  field_simp [hden]
  rw [← hden_eq]
  ring

/-- Closed form for `U_I(P_I, P_J)` (`\eqref{eqn:VI_form_gen}`). -/
theorem utilityInspect_eq {lam mu R c_w C_I P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    let n := naorThreshold mu R c_w
    let rL := belowTrafficIntensity lam mu P_I P_J
    let rU := aboveTrafficIntensity lam mu P_J
    let rD := rL - rU
    utilityInspect lam mu R c_w C_I P_I P_J =
      (1 - rU) / (1 - rU - rD * rL ^ n) *
        (R * (1 - rL ^ n) -
          c_w * (1 + (n : ℝ) * rL ^ (n + 1) - ((n : ℝ) + 1) * rL ^ n) / (mu * (1 - rL))) - C_I := by
  dsimp only
  obtain ⟨_, hrUL, hrL1⟩ := traffic_bounds hp hs
  have hrU1 : aboveTrafficIntensity lam mu P_J < 1 := lt_of_le_of_lt hrUL hrL1
  have hrL_ne : belowTrafficIntensity lam mu P_I P_J ≠ 1 := hrL1.ne
  have hp_raw := isValidBaseParams_iff.mp hp
  have hn1 : 1 ≤ naorThreshold mu R c_w :=
    one_le_naorThreshold hp_raw.2.2.1 hp_raw.2.2.2
  have hplt_pos : 0 < probQueueLt lam mu R c_w P_I P_J (naorThreshold mu R c_w) := by
    rw [probQueueLt_threshold_eq hp hs]
    have hrL0 : 0 ≤ belowTrafficIntensity lam mu P_I P_J :=
      le_trans (traffic_bounds hp hs).1 hrUL
    have hpow_lt : belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w < 1 :=
      pow_lt_one₀ hrL0 hrL1 (by omega)
    exact div_pos (mul_pos (sub_pos.mpr hrU1) (sub_pos.mpr hpow_lt)) (denom_pos hp hs)
  rw [utilityInspect_def, condExpectedQueueLt_def]
  dsimp only
  have hcancel :
      probQueueLt lam mu R c_w P_I P_J (naorThreshold mu R c_w) *
        (R - c_w * ((∑ i ∈ Finset.range (naorThreshold mu R c_w),
          (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i) /
          probQueueLt lam mu R c_w P_I P_J (naorThreshold mu R c_w) + 1) / mu) =
      R * probQueueLt lam mu R c_w P_I P_J (naorThreshold mu R c_w) -
        c_w * ((∑ i ∈ Finset.range (naorThreshold mu R c_w),
          (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i) +
          probQueueLt lam mu R c_w P_I P_J (naorThreshold mu R c_w)) / mu := by
    have hne := hplt_pos.ne'
    have hmu := hp.mu_pos.ne'
    field_simp
  rw [hcancel, sum_mul_steadyStateProb_lt, probQueueLt_def, sum_steadyStateProb_lt,
    geom_sum_of_ne_one hrL_ne, steadyStateProb0_eq hp hs]
  have hag := arith_geom_sum_mul_sq (belowTrafficIntensity lam mu P_I P_J)
    (naorThreshold mu R c_w)
  have h1rL : 1 - belowTrafficIntensity lam mu P_I P_J ≠ 0 := by linarith
  have h1rU : 1 - aboveTrafficIntensity lam mu P_J ≠ 0 := by linarith
  have hmu : mu ≠ 0 := hp.mu_pos.ne'
  have hden := denom_ne_zero hp hs
  have hag_div :
      ∑ i ∈ Finset.range (naorThreshold mu R c_w),
        (i : ℝ) * belowTrafficIntensity lam mu P_I P_J ^ i =
      (belowTrafficIntensity lam mu P_I P_J *
        (1 - belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w) -
        (naorThreshold mu R c_w : ℝ) *
          belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w *
          (1 - belowTrafficIntensity lam mu P_I P_J)) /
        (1 - belowTrafficIntensity lam mu P_I P_J) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 h1rL), mul_comm]
    exact hag
  rw [hag_div]
  field_simp
  ring

private lemma hasSum_tail_mul_steadyStateProb {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    let n := naorThreshold mu R c_w
    let rL := belowTrafficIntensity lam mu P_I P_J
    let rU := aboveTrafficIntensity lam mu P_J
    HasSum (fun k : ℕ ↦ ((k + n : ℕ) : ℝ) * steadyStateProb lam mu R c_w P_I P_J (k + n))
      ((rL ^ n * steadyStateProb0 lam mu R c_w P_I P_J) *
        ((n : ℝ) * (1 - rU)⁻¹ + rU / (1 - rU) ^ 2)) := by
  dsimp only
  obtain ⟨hrU0, hrUL, hrL1⟩ := traffic_bounds hp hs
  have hrU1 : aboveTrafficIntensity lam mu P_J < 1 := lt_of_le_of_lt hrUL hrL1
  have hnorm_U : ‖aboveTrafficIntensity lam mu P_J‖ < 1 := by
    rw [Real.norm_of_nonneg hrU0]
    exact hrU1
  have h1 := (hasSum_geometric_of_lt_one hrU0 hrU1).mul_left (naorThreshold mu R c_w : ℝ)
  have h2 := hasSum_coe_mul_geometric_of_norm_lt_one hnorm_U
  have h3 := (h1.add h2).mul_left
    (belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w *
      steadyStateProb0 lam mu R c_w P_I P_J)
  convert h3 using 1
  ext k
  rw [steadyStateProb_def]
  dsimp only
  have hnot : ¬ k + naorThreshold mu R c_w < naorThreshold mu R c_w := by omega
  simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
  push_cast
  ring

/-- Closed form for `E[Q] + 1` in terms of `ρ_L`, `ρ_U`, and `n_e`. -/
lemma expectedQueue_add_one_eq {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    let n := naorThreshold mu R c_w
    let rL := belowTrafficIntensity lam mu P_I P_J
    let rU := aboveTrafficIntensity lam mu P_J
    let rD := rL - rU
    let a := 2 - ((n : ℝ) + 2) * rL ^ n + (n : ℝ) * rL ^ (n + 1)
    let b := (1 - ((n : ℝ) + 1) * rL ^ n + (n : ℝ) * rL ^ (n + 1)) / (1 - rL)
    expectedQueue lam mu R c_w P_I P_J + 1 =
      (1 - rL + rD * a + rD ^ 2 * b) / ((1 - rU) * (1 - rU - rD * rL ^ n)) := by
  dsimp only
  obtain ⟨hrU0, hrUL, hrL1⟩ := traffic_bounds hp hs
  have hrU1 : aboveTrafficIntensity lam mu P_J < 1 := lt_of_le_of_lt hrUL hrL1
  have hrL_ne : belowTrafficIntensity lam mu P_I P_J ≠ 1 := hrL1.ne
  have htail_hasSum := hasSum_tail_mul_steadyStateProb hp hs
  dsimp only at htail_hasSum
  have hfull_hasSum :
      HasSum (fun i : ℕ ↦ (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i)
        ((belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w *
          steadyStateProb0 lam mu R c_w P_I P_J) *
          ((naorThreshold mu R c_w : ℝ) * (1 - aboveTrafficIntensity lam mu P_J)⁻¹ +
            aboveTrafficIntensity lam mu P_J / (1 - aboveTrafficIntensity lam mu P_J) ^ 2) +
          ∑ i ∈ Finset.range (naorThreshold mu R c_w),
            (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i) := by
    rw [← hasSum_nat_add_iff (naorThreshold mu R c_w)]
    exact htail_hasSum
  rw [expectedQueue_def, hfull_hasSum.tsum_eq, sum_mul_steadyStateProb_lt]
  have h1rL : 1 - belowTrafficIntensity lam mu P_I P_J ≠ 0 := by linarith
  have h1rU : 1 - aboveTrafficIntensity lam mu P_J ≠ 0 := by linarith
  have hden := denom_ne_zero hp hs
  have hag_div :
      ∑ i ∈ Finset.range (naorThreshold mu R c_w),
        (i : ℝ) * belowTrafficIntensity lam mu P_I P_J ^ i =
      (belowTrafficIntensity lam mu P_I P_J *
        (1 - belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w) -
        (naorThreshold mu R c_w : ℝ) *
          belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w *
          (1 - belowTrafficIntensity lam mu P_I P_J)) /
        (1 - belowTrafficIntensity lam mu P_I P_J) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 h1rL), mul_comm]
    exact arith_geom_sum_mul_sq _ _
  rw [hag_div, steadyStateProb0_eq hp hs]
  generalize hden_eq : 1 - aboveTrafficIntensity lam mu P_J -
      (belowTrafficIntensity lam mu P_I P_J - aboveTrafficIntensity lam mu P_J) *
        belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w = d at hden ⊢
  field_simp [h1rL, h1rU, hden]
  rw [← hden_eq]
  ring

/-- Closed form for `U_J(P_I, P_J)` (`\eqref{eqn:VJ_form_gen}`, `\eqref{eqn:EQ_gen_supp}`). -/
theorem utilityJoin_eq {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    let n := naorThreshold mu R c_w
    let rL := belowTrafficIntensity lam mu P_I P_J
    let rU := aboveTrafficIntensity lam mu P_J
    let rD := rL - rU
    let a := 2 - ((n : ℝ) + 2) * rL ^ n + (n : ℝ) * rL ^ (n + 1)
    let b := (1 - ((n : ℝ) + 1) * rL ^ n + (n : ℝ) * rL ^ (n + 1)) / (1 - rL)
    utilityJoin lam mu R c_w P_I P_J =
      R - c_w * (1 - rL + rD * a + rD ^ 2 * b) / (mu * (1 - rU) * (1 - rU - rD * rL ^ n)) := by
  dsimp only
  rw [utilityJoin_def, expectedQueue_add_one_eq hp hs]
  have hmu : mu ≠ 0 := hp.mu_pos.ne'
  field_simp [hmu]

/-- When no customers inspect (`P_I = 0`), `U_J(0, P_J) = R - c_w / (mu - lam * P_J)`
(`\eqref{eqn:VJ_0,p_J}`). -/
theorem utilityJoin_zero_left {lam mu R c_w P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hPJ0 : 0 ≤ P_J) (hPJ1 : P_J ≤ 1) :
    utilityJoin lam mu R c_w 0 P_J = R - c_w / (mu - lam * P_J) := by
  have hs : IsValidStrategy 0 P_J := isValidStrategy_iff.mpr ⟨le_rfl, hPJ0, by linarith⟩
  rw [utilityJoin_eq hp hs]
  simp only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply, zero_add, sub_self,
    zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero]
  have hp_raw := isValidBaseParams_iff.mp hp
  have hmu : 0 < mu := hp.mu_pos
  have hlam : 0 < lam := hp_raw.1
  have hlmu : lam < mu := hp_raw.2.1
  have h1rU : 1 - P_J * (lam / mu) ≠ 0 := by
    have : P_J * (lam / mu) < 1 := by
      calc
        P_J * (lam / mu) ≤ 1 * (lam / mu) :=
          mul_le_mul_of_nonneg_right hPJ1 (div_nonneg hlam.le hmu.le)
        _ = lam / mu := one_mul _
        _ < 1 := (div_lt_one hmu).2 hlmu
    linarith
  have hml : mu - lam * P_J ≠ 0 := by nlinarith
  have hmu_ne : mu ≠ 0 := hmu.ne'
  field_simp

/-- When no customers inspect (`P_I = 0`), closed form for `U_I(0, P_J)`
(`\eqref{eqn:VI_0,p_J}`). -/
theorem utilityInspect_zero_left {lam mu R c_w C_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hPJ0 : 0 ≤ P_J) (hPJ1 : P_J ≤ 1) :
    let n := naorThreshold mu R c_w
    let r := trafficIntensity lam mu
    utilityInspect lam mu R c_w C_I 0 P_J =
      R * (1 - (r * P_J) ^ n) -
        c_w * (1 + (n : ℝ) * (r * P_J) ^ (n + 1) - ((n : ℝ) + 1) * (r * P_J) ^ n) /
          (mu - lam * P_J) - C_I := by
  dsimp only
  have hs : IsValidStrategy 0 P_J := isValidStrategy_iff.mpr ⟨le_rfl, hPJ0, by linarith⟩
  rw [utilityInspect_eq hp hs]
  simp only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply, trafficIntensity_apply,
    zero_add, sub_self, zero_mul, sub_zero]
  have hp_raw := isValidBaseParams_iff.mp hp
  have hmu : 0 < mu := hp.mu_pos
  have hlam : 0 < lam := hp_raw.1
  have hlmu : lam < mu := hp_raw.2.1
  have h1rU : 1 - P_J * (lam / mu) ≠ 0 := by
    have : P_J * (lam / mu) < 1 := by
      calc
        P_J * (lam / mu) ≤ 1 * (lam / mu) :=
          mul_le_mul_of_nonneg_right hPJ1 (div_nonneg hlam.le hmu.le)
        _ = lam / mu := one_mul _
        _ < 1 := (div_lt_one hmu).2 hlmu
    linarith
  have hml : mu - lam * P_J ≠ 0 := by nlinarith
  have hmu_ne : mu ≠ 0 := hmu.ne'
  have hcomm : P_J * (lam / mu) = lam / mu * P_J := mul_comm _ _
  rw [hcomm]
  field_simp

private lemma base_rho_ne_props {lam mu R c_w : ℝ} (hp : IsValidBaseParams lam mu R c_w) :
    1 - lam / mu ≠ 0 ∧
      1 - (lam / mu) ^ (naorThreshold mu R c_w + 1) ≠ 0 ∧
      mu - lam ≠ 0 ∧
      mu ≠ 0 ∧
      1 - lam / mu * (lam / mu) ^ naorThreshold mu R c_w ≠ 0 := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hmu : 0 < mu := hp.mu_pos
  have hlam : 0 < lam := hp_raw.1
  have hlmu : lam < mu := hp_raw.2.1
  have hr0 : 0 ≤ lam / mu := div_nonneg hlam.le hmu.le
  have hr1 : lam / mu < 1 := (div_lt_one hmu).2 hlmu
  have h1rn : 1 - (lam / mu) ^ (naorThreshold mu R c_w + 1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero _))).ne'
  refine ⟨by linarith, h1rn, by linarith, hmu.ne', ?_⟩
  rw [← pow_succ']
  exact h1rn

/-- When all customers inspect (`P_I = 1, P_J = 0`), closed form for `U_J(1, 0)`
(`\eqref{eqn:VJ_1,*}`). -/
theorem utilityJoin_one_zero {lam mu R c_w : ℝ} (hp : IsValidBaseParams lam mu R c_w) :
    let n := naorThreshold mu R c_w
    let r := trafficIntensity lam mu
    utilityJoin lam mu R c_w 1 0 =
      R - c_w * (1 - r ^ (n + 1) - (1 - r) * ((n : ℝ) + 1) * r ^ (n + 1)) /
        ((mu - lam) * (1 - r ^ (n + 1))) := by
  dsimp only
  have hs : IsValidStrategy 1 0 := isValidStrategy_iff.mpr ⟨zero_le_one, le_rfl, by norm_num⟩
  rw [utilityJoin_eq hp hs]
  simp only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply, trafficIntensity_apply,
    add_zero, one_mul, zero_mul, sub_zero]
  obtain ⟨h1r, h1rn, hml, hmu_ne, hden⟩ := base_rho_ne_props hp
  rw [pow_succ']
  field_simp
  ring

/-- When all customers inspect (`P_I = 1, P_J = 0`), closed form for `U_I(1, 0)`
(`\eqref{eqn:VI_1,*}`). -/
theorem utilityInspect_one_zero {lam mu R c_w C_I : ℝ} (hp : IsValidBaseParams lam mu R c_w) :
    let n := naorThreshold mu R c_w
    let r := trafficIntensity lam mu
    utilityInspect lam mu R c_w C_I 1 0 =
      R * (1 - r ^ n) / (1 - r ^ (n + 1)) -
        c_w * (1 + (n : ℝ) * r ^ (n + 1) - ((n : ℝ) + 1) * r ^ n) /
          ((mu - lam) * (1 - r ^ (n + 1))) - C_I := by
  dsimp only
  have hs : IsValidStrategy 1 0 := isValidStrategy_iff.mpr ⟨zero_le_one, le_rfl, by norm_num⟩
  rw [utilityInspect_eq hp hs]
  simp only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply, trafficIntensity_apply,
    add_zero, one_mul, zero_mul, sub_zero]
  obtain ⟨h1r, h1rn, hml, hmu_ne, hden⟩ := base_rho_ne_props hp
  rw [pow_succ']
  field_simp

/-- Closed form `E[Q | Q ≥ n_e] = n_e + ρ_U / (1 - ρ_U)` whenever `P_I + P_J > 0`
(Section 2, eq. `\eqref{eqn:V_J-I_eqn_closed}`). -/
lemma condExpectedQueueGe_eq {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J)
    (hpos : 0 < P_I + P_J) :
    let n := naorThreshold mu R c_w
    let rU := aboveTrafficIntensity lam mu P_J
    condExpectedQueueGe lam mu R c_w P_I P_J = (n : ℝ) + rU / (1 - rU) := by
  dsimp only
  obtain ⟨hrU0, hrUL, hrL1⟩ := traffic_bounds hp hs
  have hrU1 : aboveTrafficIntensity lam mu P_J < 1 := lt_of_le_of_lt hrUL hrL1
  have h1rU : 1 - aboveTrafficIntensity lam mu P_J ≠ 0 := by linarith
  have h1rL : 1 - belowTrafficIntensity lam mu P_I P_J ≠ 0 := by linarith
  have hp_raw := isValidBaseParams_iff.mp hp
  have hrho_pos : 0 < lam / mu := div_pos hp_raw.1 hp.mu_pos
  have hrL_pos : 0 < belowTrafficIntensity lam mu P_I P_J := by
    rw [belowTrafficIntensity_apply]
    exact mul_pos hpos hrho_pos
  have htail := hasSum_tail_mul_steadyStateProb hp hs
  dsimp only at htail
  have hs_full : Summable (fun i : ℕ ↦ (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i) :=
    (summable_nat_add_iff (naorThreshold mu R c_w)).1 htail.summable
  have hs_ge : Summable (fun i : ℕ ↦
      if naorThreshold mu R c_w ≤ i then
        (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i
      else 0) := by
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hs_full
    · split_ifs
      · exact mul_nonneg (Nat.cast_nonneg i) (steadyStateProb_nonneg hp hs i)
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg (Nat.cast_nonneg i) (steadyStateProb_nonneg hp hs i)
  have hnum :
      (∑' i : ℕ, if naorThreshold mu R c_w ≤ i then
        (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i else 0) =
      (belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w *
        steadyStateProb0 lam mu R c_w P_I P_J) *
        ((naorThreshold mu R c_w : ℝ) * (1 - aboveTrafficIntensity lam mu P_J)⁻¹ +
          aboveTrafficIntensity lam mu P_J / (1 - aboveTrafficIntensity lam mu P_J) ^ 2) := by
    rw [← hs_ge.sum_add_tsum_nat_add (naorThreshold mu R c_w)]
    have hzero : ∑ i ∈ Finset.range (naorThreshold mu R c_w),
        (if naorThreshold mu R c_w ≤ i then
          (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      simp only [not_le.mpr hi, ↓reduceIte]
    rw [hzero, zero_add]
    have hcongr : (fun k : ℕ ↦ if naorThreshold mu R c_w ≤ k + naorThreshold mu R c_w then
        ((k + naorThreshold mu R c_w : ℕ) : ℝ) *
          steadyStateProb lam mu R c_w P_I P_J (k + naorThreshold mu R c_w) else 0) =
        (fun k : ℕ ↦ ((k + naorThreshold mu R c_w : ℕ) : ℝ) *
          steadyStateProb lam mu R c_w P_I P_J (k + naorThreshold mu R c_w)) := by
      ext k
      simp only [Nat.le_add_left, ↓reduceIte]
    rw [hcongr]
    exact htail.tsum_eq
  rw [condExpectedQueueGe_def]
  dsimp only
  rw [hnum, probQueueGe_threshold_eq hp hs, steadyStateProb0_eq hp hs]
  have hden := denom_ne_zero hp hs
  have hpow_ne : belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w ≠ 0 :=
    (pow_pos hrL_pos _).ne'
  generalize hden_eq : 1 - aboveTrafficIntensity lam mu P_J -
      (belowTrafficIntensity lam mu P_I P_J - aboveTrafficIntensity lam mu P_J) *
        belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w = d at hden ⊢
  field_simp [h1rU, h1rL, hden, hpow_ne]

/-- Closed form for `U_{J-I}(P_I, P_J)` (`\eqref{eqn:V_J-I_eqn_closed}`). -/
theorem utilityDiff_eq {lam mu R c_w C_I P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    let n := naorThreshold mu R c_w
    let rL := belowTrafficIntensity lam mu P_I P_J
    let rU := aboveTrafficIntensity lam mu P_J
    utilityDiff lam mu R c_w C_I P_I P_J =
      rL ^ n * (1 - rL) / (1 - rU + (rU - rL) * rL ^ n) *
        (R - c_w * ((n : ℝ) + 1 + rU / (1 - rU)) / mu) + C_I := by
  dsimp only
  obtain ⟨hrU0, hrUL, hrL1⟩ := traffic_bounds hp hs
  have hrU1 : aboveTrafficIntensity lam mu P_J < 1 := lt_of_le_of_lt hrUL hrL1
  have h1rL : 1 - belowTrafficIntensity lam mu P_I P_J ≠ 0 := by linarith
  have h1rU : 1 - aboveTrafficIntensity lam mu P_J ≠ 0 := by linarith
  have hmu : mu ≠ 0 := hp.mu_pos.ne'
  have hden := denom_ne_zero hp hs
  rw [utilityDiff_def, utilityJoin_eq hp hs, utilityInspect_eq hp hs]
  have hden'_eq : 1 - aboveTrafficIntensity lam mu P_J +
      (aboveTrafficIntensity lam mu P_J - belowTrafficIntensity lam mu P_I P_J) *
        belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w =
      1 - aboveTrafficIntensity lam mu P_J -
        (belowTrafficIntensity lam mu P_I P_J - aboveTrafficIntensity lam mu P_J) *
          belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w := by ring
  rw [hden'_eq]
  generalize hden_eq : 1 - aboveTrafficIntensity lam mu P_J -
      (belowTrafficIntensity lam mu P_I P_J - aboveTrafficIntensity lam mu P_J) *
        belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w = d at hden ⊢
  field_simp [h1rL, h1rU, hmu, hden]
  rw [← hden_eq]
  ring

/-- Conditional representation of `U_{J-I}(P_I, P_J)` (`\eqref{eqn:V_J-I_eqn}`). -/
theorem utilityDiff_eq_cond {lam mu R c_w C_I P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    let n := naorThreshold mu R c_w
    utilityDiff lam mu R c_w C_I P_I P_J =
      probQueueGe lam mu R c_w P_I P_J n *
        (R - c_w * (condExpectedQueueGe lam mu R c_w P_I P_J + 1) / mu) + C_I := by
  dsimp only
  have hs_raw := isValidStrategy_iff.mp hs
  rw [utilityDiff_eq hp hs, probQueueGe_threshold_eq hp hs]
  rcases eq_or_lt_of_le (add_nonneg hs_raw.1 hs_raw.2.1) with hzero | hpos
  · have hrL0 : belowTrafficIntensity lam mu P_I P_J = 0 := by
      rw [belowTrafficIntensity_apply, ← hzero, zero_mul]
    have hp_raw := isValidBaseParams_iff.mp hp
    have hn1 := one_le_naorThreshold hp_raw.2.2.1 hp_raw.2.2.2
    have hpow0 : (0 : ℝ) ^ naorThreshold mu R c_w = 0 := zero_pow (by omega)
    rw [hrL0, hpow0]
    simp
  · rw [condExpectedQueueGe_eq hp hs hpos]
    ring_nf

/-- Simplified `U_I(P_I, P_J)` when `n_e = 1` (`\eqref{eqn:VI_l=1}`). -/
lemma utilityInspect_of_threshold_one {lam mu R c_w C_I P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J)
    (hn : naorThreshold mu R c_w = 1) :
    let r := trafficIntensity lam mu
    utilityInspect lam mu R c_w C_I P_I P_J =
      (R - c_w / mu) * ((1 - r * P_J) / (1 + r * P_I)) - C_I := by
  dsimp only
  obtain ⟨_, hrUL, hrL1⟩ := traffic_bounds hp hs
  have h1rL : 1 - belowTrafficIntensity lam mu P_I P_J ≠ 0 := by linarith
  have hmu : mu ≠ 0 := hp.mu_pos.ne'
  rw [utilityInspect_eq hp hs, hn]
  simp only [Nat.cast_one, pow_one, belowTrafficIntensity_apply, aboveTrafficIntensity_apply,
    trafficIntensity_apply] at h1rL ⊢
  have hp_raw := isValidBaseParams_iff.mp hp
  have hs_raw := isValidStrategy_iff.mp hs
  have hr0 : 0 ≤ lam / mu := div_nonneg hp_raw.1.le hp.mu_pos.le
  set r := lam / mu
  have h1rPI : 1 + r * P_I ≠ 0 := by nlinarith [hs_raw.1]
  have h1rL' : 1 - P_J * r - r * P_I ≠ 0 := by convert h1rL using 1; ring
  have hfac : 1 - P_J * r - ((P_I + P_J) * r - P_J * r) * ((P_I + P_J) * r) =
      (1 - (P_I + P_J) * r) * (1 + r * P_I) := by ring
  have hnum : 1 + 1 * ((P_I + P_J) * r) ^ (1 + 1) - (1 + 1) * ((P_I + P_J) * r) =
      (1 - (P_I + P_J) * r) ^ 2 := by ring
  rw [hfac, hnum, mul_div_assoc c_w,
    show 1 - (P_I + P_J) * r = 1 - P_J * r - r * P_I by ring]
  have hdiv1 : (1 - P_J * r - r * P_I) ^ 2 / (mu * (1 - P_J * r - r * P_I)) =
      (1 - P_J * r - r * P_I) / mu := by
    field_simp [h1rL', hmu]
  rw [hdiv1]
  field_simp [h1rL', h1rPI, hmu]

/-- Simplified `U_J(P_I, P_J)` when `n_e = 1` (`\eqref{eqn:VJ_l=1}`). -/
lemma utilityJoin_of_threshold_one {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J)
    (hn : naorThreshold mu R c_w = 1) :
    let r := trafficIntensity lam mu
    utilityJoin lam mu R c_w P_I P_J =
      R - c_w / mu * (1 + r * (P_I + P_J) / ((1 - r * P_J) * (1 + r * P_I))) := by
  dsimp only
  have hdiff := utilityDiff_eq hp hs (C_I := 0)
  dsimp only at hdiff
  rw [add_zero] at hdiff
  have hins := utilityInspect_of_threshold_one hp hs hn (C_I := 0)
  dsimp only at hins
  rw [sub_zero] at hins
  have hjoin : utilityJoin lam mu R c_w P_I P_J =
      utilityInspect lam mu R c_w 0 P_I P_J + utilityDiff lam mu R c_w 0 P_I P_J := by
    rw [utilityDiff_def]
    ring
  rw [hjoin, hins, hdiff, hn]
  simp only [Nat.cast_one, pow_one, belowTrafficIntensity_apply, aboveTrafficIntensity_apply,
    trafficIntensity_apply]
  obtain ⟨_, hrUL, hrL1⟩ := traffic_bounds hp hs
  have hrU1 : aboveTrafficIntensity lam mu P_J < 1 := lt_of_le_of_lt hrUL hrL1
  have h1rL : 1 - belowTrafficIntensity lam mu P_I P_J ≠ 0 := by linarith
  have h1rU : 1 - aboveTrafficIntensity lam mu P_J ≠ 0 := by linarith
  simp only [aboveTrafficIntensity_apply, belowTrafficIntensity_apply] at h1rU h1rL
  have hp_raw := isValidBaseParams_iff.mp hp
  have hs_raw := isValidStrategy_iff.mp hs
  have hr0 : 0 ≤ lam / mu := div_nonneg hp_raw.1.le hp.mu_pos.le
  have hmu : mu ≠ 0 := hp.mu_pos.ne'
  set r := lam / mu
  have h1rPJ : 1 - r * P_J ≠ 0 := by rwa [mul_comm]
  have h1rPI : 1 + r * P_I ≠ 0 := by nlinarith [hs_raw.1]
  have h1rL' : 1 - r * P_J - r * P_I ≠ 0 := by convert h1rL using 1; ring
  have hfac : 1 - P_J * r + (P_J * r - (P_I + P_J) * r) * ((P_I + P_J) * r) =
      (1 - r * P_J - r * P_I) * (1 + r * P_I) := by ring
  rw [hfac, show 1 - (P_I + P_J) * r = 1 - r * P_J - r * P_I by ring]
  field_simp [h1rU, h1rPJ, h1rPI, h1rL', hmu]
  ring

/-- Simplified `U_I(1 - P_J, P_J)` when `P_B = 0` (`\eqref{eqn:V_I_nobalk}`). -/
lemma utilityInspect_noBalk {lam mu R c_w C_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hPJ0 : 0 ≤ P_J) (hPJ1 : P_J ≤ 1) :
    let n := naorThreshold mu R c_w
    let r := trafficIntensity lam mu
    let b := c_w * (1 + (n : ℝ) * r ^ (n + 1) - ((n : ℝ) + 1) * r ^ n) / (mu * (1 - r))
    utilityInspect lam mu R c_w C_I (1 - P_J) P_J =
      (1 - r ^ n * (1 - (1 - r) / (1 - P_J * r)))⁻¹ * (R * (1 - r ^ n) - b) - C_I := by
  dsimp only
  have hs : IsValidStrategy (1 - P_J) P_J :=
    isValidStrategy_iff.mpr ⟨by linarith, hPJ0, by linarith⟩
  rw [utilityInspect_eq hp hs]
  have hp_raw := isValidBaseParams_iff.mp hp
  have hmu : 0 < mu := hp.mu_pos
  have hlam : 0 < lam := hp_raw.1
  have hlmu : lam < mu := hp_raw.2.1
  have hr0 : 0 ≤ lam / mu := div_nonneg hlam.le hmu.le
  have hr1 : lam / mu < 1 := (div_lt_one hmu).2 hlmu
  have hden := (denom_pos hp hs).ne'
  simp only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply, trafficIntensity_apply,
    sub_add_cancel, one_mul] at hden ⊢
  set r := lam / mu
  have h1r : 1 - r ≠ 0 := by linarith
  have h1PJr : 1 - P_J * r ≠ 0 := by
    have : P_J * r < 1 := by nlinarith
    linarith
  have hfac : 1 - P_J * r - (r - P_J * r) * r ^ naorThreshold mu R c_w =
      (1 - P_J * r) * (1 - r ^ naorThreshold mu R c_w * (1 - (1 - r) / (1 - P_J * r))) := by
    field_simp
    ring
  have hfac_ne : 1 - r ^ naorThreshold mu R c_w * (1 - (1 - r) / (1 - P_J * r)) ≠ 0 := by
    intro h0
    rw [hfac, h0, mul_zero] at hden
    exact hden rfl
  have hmu_ne : mu ≠ 0 := hmu.ne'
  rw [hfac]
  field_simp

end

end Papers.arxiv_2503_13232

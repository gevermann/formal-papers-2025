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

public import Papers.arxiv_2503_13232.StochasticOrder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotonicity of Utility Functions and Equilibrium Uniqueness

Formalizes Lemma 2 (`lem:mono_all_U`), Corollary 3 (`corol:mono_diff`), Remark 4
(`remark:compare_Hassin_mono`), and symmetric Nash equilibrium uniqueness
(`nashEquilibrium_unique`) of Clarkson, Avrachenkov, and Altman (2025).

## Main declarations

- `lemma2_utilityJoin_mono`, `lemma2_utilityInspect_mono`: Lemma 2 (`lem:mono_all_U`) for
  `U = U_J` and `U = U_I`.
- `corollary3_utilityDiff_mono_a`, `corollary3_utilityDiff_mono_b_nonneg`,
  `corollary3_utilityDiff_mono_b`, `corollary3_utilityDiff_mono_c`: Corollary 3 (`corol:mono_diff`)
  for `U_{J-I}`.
- `nashEquilibrium_unique`: uniqueness of the symmetric Nash equilibrium `(P_I^*, P_J^*)`
  (Section 4, Remark 4).

## Source correspondence

- `PriceofInfo.tex`, Section 3 (`sec:props`), Lemma 2
  (`lem:mono_all_U`), Corollary 3 (`corol:mono_diff`), Remark 4 (`remark:compare_Hassin_mono`),
  and Section 4 (`sec:find_eq`) equilibrium uniqueness.

## Formalization Notes

- Corollary 3 `(b)` (`corol:mono_diff`) in `PriceofInfo.tex` asserts strict decrease
  `U_{J-I}(P_I, P_J) > U_{J-I}(P_I + x, P_J)` for all valid `(P_I, P_J)`; when
  `R * μ = (n_e + 1) * c_w` and `P_J = 0`, `U_{J-I}(P_I, 0) = C_I` is constant in `P_I`.
  `corollary3_utilityDiff_mono_b` includes the exact sharp condition
  `0 < P_J ∨ R * μ < (n_e + 1) * c_w`. See `Papers/arxiv_2503_13232/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2503_13232

noncomputable section

private lemma shift_traffic_intensities {lam mu P_I P_J x : ℝ}
    (hp_lam : 0 < lam) (hp_mu : 0 < mu) (hx : 0 < x) :
    belowTrafficIntensity lam mu P_I P_J < belowTrafficIntensity lam mu P_I (P_J + x) ∧
      aboveTrafficIntensity lam mu P_J < aboveTrafficIntensity lam mu (P_J + x) ∧
      belowTrafficIntensity lam mu P_I P_J < belowTrafficIntensity lam mu (P_I + x) P_J ∧
      belowTrafficIntensity lam mu P_I P_J = belowTrafficIntensity lam mu (P_I - x) (P_J + x) ∧
      aboveTrafficIntensity lam mu P_J < aboveTrafficIntensity lam mu (P_J + x) := by
  have hr : 0 < lam / mu := div_pos hp_lam hp_mu
  simp only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · ring
  · nlinarith

/-- Monotonicity of blind-joining utility `U_J(P_I, P_J)` under congestion-increasing strategy
shifts (Lemma 2 for `U = U_J`, `lem:mono_all_U`). -/
theorem lemma2_utilityJoin_mono {lam mu R c_w P_I P_J x : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) (hx : 0 < x) :
    (IsValidStrategy P_I (P_J + x) →
      utilityJoin lam mu R c_w P_I (P_J + x) < utilityJoin lam mu R c_w P_I P_J) ∧
    (IsValidStrategy (P_I + x) P_J →
      utilityJoin lam mu R c_w (P_I + x) P_J < utilityJoin lam mu R c_w P_I P_J) ∧
    (IsValidStrategy (P_I - x) (P_J + x) →
      utilityJoin lam mu R c_w (P_I - x) (P_J + x) < utilityJoin lam mu R c_w P_I P_J) := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hcw : 0 < c_w := hp_raw.2.2.1
  have hmu : 0 < mu := hp.mu_pos
  obtain ⟨hLa, hUa, hLb, hLc, hUc⟩ := shift_traffic_intensities (P_I := P_I) (P_J := P_J)
    hp_raw.1 hmu hx
  refine ⟨fun hs' ↦ ?_, fun hs' ↦ ?_, fun hs' ↦ ?_⟩
  · have hE := lemma1_expectedQueue_strictMono hp hs hs' hLa.le hUa.le (Or.inl hLa)
    rw [utilityJoin_def, utilityJoin_def]
    exact sub_lt_sub_left (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hcw) hmu) R
  · have hE := lemma1_expectedQueue_strictMono hp hs hs' hLb.le le_rfl (Or.inl hLb)
    rw [utilityJoin_def, utilityJoin_def]
    exact sub_lt_sub_left (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hcw) hmu) R
  · have hE := lemma1_expectedQueue_strictMono hp hs hs' (le_of_eq hLc) hUc.le (Or.inr hUc)
    rw [utilityJoin_def, utilityJoin_def]
    exact sub_lt_sub_left (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hcw) hmu) R

private lemma condExpectedQueueLt_val_pos {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    0 < R - c_w * (condExpectedQueueLt lam mu R c_w P_I P_J + 1) / mu := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hLt_pos := probQueueLt_threshold_pos hp hs
  have hE_le : condExpectedQueueLt lam mu R c_w P_I P_J + 1 ≤
      (naorThreshold mu R c_w : ℝ) := by
    rw [condExpectedQueueLt_def]
    dsimp only
    have hsum_le : ∑ i ∈ Finset.range (naorThreshold mu R c_w),
        ((i : ℝ) + 1) * steadyStateProb lam mu R c_w P_I P_J i ≤
        ∑ i ∈ Finset.range (naorThreshold mu R c_w),
        (naorThreshold mu R c_w : ℝ) * steadyStateProb lam mu R c_w P_I P_J i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hcast : (i : ℝ) + 1 ≤ (naorThreshold mu R c_w : ℝ) := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right hcast (steadyStateProb_nonneg hp hs i)
    have hlin : ∑ i ∈ Finset.range (naorThreshold mu R c_w),
        ((i : ℝ) + 1) * steadyStateProb lam mu R c_w P_I P_J i =
      (∑ i ∈ Finset.range (naorThreshold mu R c_w),
        (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i) +
      probQueueLt lam mu R c_w P_I P_J (naorThreshold mu R c_w) := by
      rw [probQueueLt_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hrhs : ∑ i ∈ Finset.range (naorThreshold mu R c_w),
        (naorThreshold mu R c_w : ℝ) * steadyStateProb lam mu R c_w P_I P_J i =
      (naorThreshold mu R c_w : ℝ) *
        probQueueLt lam mu R c_w P_I P_J (naorThreshold mu R c_w) := by
      rw [probQueueLt_def, Finset.mul_sum]
    rw [hlin, hrhs] at hsum_le
    have hdiv := (div_le_iff₀ hLt_pos).mpr
      (by linarith : ∑ i ∈ Finset.range (naorThreshold mu R c_w),
        (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i ≤
        ((naorThreshold mu R c_w : ℝ) - 1) *
          probQueueLt lam mu R c_w P_I P_J (naorThreshold mu R c_w))
    linarith
  have hne := naorThreshold_mul_lt hp_raw.2.2.1 hp_raw.2.2.2
  have h1 : c_w * (condExpectedQueueLt lam mu R c_w P_I P_J + 1) ≤
      c_w * (naorThreshold mu R c_w : ℝ) :=
    mul_le_mul_of_nonneg_left hE_le hp_raw.2.2.1.le
  rw [sub_pos, div_lt_iff₀ hp.mu_pos]
  linarith [mul_comm c_w (naorThreshold mu R c_w : ℝ)]

private lemma utilityInspect_strictMono_of_intensities {lam mu R c_w C_I P_I P_J P_I' P_J' : ℝ}
    (hp : IsValidBaseParams lam mu R c_w)
    (hs : IsValidStrategy P_I P_J) (hs' : IsValidStrategy P_I' P_J')
    (hL : belowTrafficIntensity lam mu P_I P_J ≤ belowTrafficIntensity lam mu P_I' P_J')
    (hU : aboveTrafficIntensity lam mu P_J ≤ aboveTrafficIntensity lam mu P_J')
    (hstrict : belowTrafficIntensity lam mu P_I P_J < belowTrafficIntensity lam mu P_I' P_J' ∨
      aboveTrafficIntensity lam mu P_J < aboveTrafficIntensity lam mu P_J') :
    utilityInspect lam mu R c_w C_I P_I' P_J' < utilityInspect lam mu R c_w C_I P_I P_J := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hn1 := one_le_naorThreshold hp_raw.2.2.1 hp_raw.2.2.2
  have hGe_lt := lemma1_probQueueGe_strictMono hp hs hs' hL hU hstrict hn1 (Or.inl le_rfl)
  have hLt_lt : probQueueLt lam mu R c_w P_I' P_J' (naorThreshold mu R c_w) <
      probQueueLt lam mu R c_w P_I P_J (naorThreshold mu R c_w) := by
    linarith [probQueueLt_add_probQueueGe hp hs, probQueueLt_add_probQueueGe hp hs']
  have hLt'_pos := probQueueLt_threshold_pos hp hs'
  have hE_le := lemma1_condExpectedQueueLt_mono hp hs hs' hL hU
  have hval_le :
      R - c_w * (condExpectedQueueLt lam mu R c_w P_I' P_J' + 1) / mu ≤
      R - c_w * (condExpectedQueueLt lam mu R c_w P_I P_J + 1) / mu :=
    sub_le_sub_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hp_raw.2.2.1.le)
        hp.mu_pos.le) R
  have hval'_pos := condExpectedQueueLt_val_pos hp hs'
  rw [utilityInspect_def, utilityInspect_def]
  dsimp only
  have hprod :
      probQueueLt lam mu R c_w P_I' P_J' (naorThreshold mu R c_w) *
        (R - c_w * (condExpectedQueueLt lam mu R c_w P_I' P_J' + 1) / mu) <
      probQueueLt lam mu R c_w P_I P_J (naorThreshold mu R c_w) *
        (R - c_w * (condExpectedQueueLt lam mu R c_w P_I P_J + 1) / mu) := by
    calc
      probQueueLt lam mu R c_w P_I' P_J' (naorThreshold mu R c_w) *
          (R - c_w * (condExpectedQueueLt lam mu R c_w P_I' P_J' + 1) / mu) <
        probQueueLt lam mu R c_w P_I P_J (naorThreshold mu R c_w) *
          (R - c_w * (condExpectedQueueLt lam mu R c_w P_I' P_J' + 1) / mu) :=
        mul_lt_mul_of_pos_right hLt_lt hval'_pos
      _ ≤ probQueueLt lam mu R c_w P_I P_J (naorThreshold mu R c_w) *
          (R - c_w * (condExpectedQueueLt lam mu R c_w P_I P_J + 1) / mu) :=
        mul_le_mul_of_nonneg_left hval_le (by linarith)
  linarith

/-- Monotonicity of inspection utility `U_I(P_I, P_J)` under congestion-increasing strategy shifts
(Lemma 2 for `U = U_I`, `lem:mono_all_U`). -/
theorem lemma2_utilityInspect_mono {lam mu R c_w C_I P_I P_J x : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) (hx : 0 < x) :
    (IsValidStrategy P_I (P_J + x) →
      utilityInspect lam mu R c_w C_I P_I (P_J + x) < utilityInspect lam mu R c_w C_I P_I P_J) ∧
    (IsValidStrategy (P_I + x) P_J →
      utilityInspect lam mu R c_w C_I (P_I + x) P_J < utilityInspect lam mu R c_w C_I P_I P_J) ∧
    (IsValidStrategy (P_I - x) (P_J + x) →
      utilityInspect lam mu R c_w C_I (P_I - x) (P_J + x) <
        utilityInspect lam mu R c_w C_I P_I P_J) := by
  have hp_raw := isValidBaseParams_iff.mp hp
  obtain ⟨hLa, hUa, hLb, hLc, hUc⟩ := shift_traffic_intensities (P_I := P_I) (P_J := P_J)
    hp_raw.1 hp.mu_pos hx
  refine ⟨fun hs' ↦ utilityInspect_strictMono_of_intensities hp hs hs' hLa.le hUa.le (Or.inl hLa),
    fun hs' ↦ utilityInspect_strictMono_of_intensities hp hs hs' hLb.le le_rfl (Or.inl hLb),
    fun hs' ↦ utilityInspect_strictMono_of_intensities hp hs hs' (le_of_eq hLc) hUc.le (Or.inr hUc)⟩

private lemma condExpectedQueueGe_val_nonpos {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J)
    (hpos : 0 < P_I + P_J) :
    R - c_w * (condExpectedQueueGe lam mu R c_w P_I P_J + 1) / mu ≤ 0 := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hs_raw := isValidStrategy_iff.mp hs
  have hr0 : 0 ≤ lam / mu := div_nonneg hp_raw.1.le hp.mu_pos.le
  have hrU0 : 0 ≤ aboveTrafficIntensity lam mu P_J := by
    simp only [aboveTrafficIntensity_apply]; exact mul_nonneg hs_raw.2.1 hr0
  have hrU1 : aboveTrafficIntensity lam mu P_J < 1 := by
    simp only [aboveTrafficIntensity_apply]
    nlinarith [(div_lt_one hp.mu_pos).2 hp_raw.2.1, hs_raw.1, hs_raw.2.2]
  have hE_ge_n : (naorThreshold mu R c_w : ℝ) ≤ condExpectedQueueGe lam mu R c_w P_I P_J := by
    rw [condExpectedQueueGe_eq hp hs hpos]
    have : 0 ≤ aboveTrafficIntensity lam mu P_J / (1 - aboveTrafficIntensity lam mu P_J) :=
      div_nonneg hrU0 (by linarith)
    linarith
  have hle := le_naorThreshold_add_one_mul hp_raw.2.2.1 hp_raw.2.2.2
  push_cast at hle
  have h1 : ((naorThreshold mu R c_w : ℝ) + 1) * c_w ≤
      (condExpectedQueueGe lam mu R c_w P_I P_J + 1) * c_w :=
    mul_le_mul_of_nonneg_right (by linarith) hp_raw.2.2.1.le
  rw [sub_nonpos, le_div_iff₀ hp.mu_pos]
  nlinarith

private lemma utilityDiff_mono_of_intensities {lam mu R c_w C_I P_I P_J P_I' P_J' : ℝ}
    (hp : IsValidBaseParams lam mu R c_w)
    (hs : IsValidStrategy P_I P_J) (hs' : IsValidStrategy P_I' P_J')
    (hL : belowTrafficIntensity lam mu P_I P_J ≤ belowTrafficIntensity lam mu P_I' P_J')
    (hU : aboveTrafficIntensity lam mu P_J ≤ aboveTrafficIntensity lam mu P_J')
    (hstrict : belowTrafficIntensity lam mu P_I P_J < belowTrafficIntensity lam mu P_I' P_J' ∨
      aboveTrafficIntensity lam mu P_J < aboveTrafficIntensity lam mu P_J') :
    utilityDiff lam mu R c_w C_I P_I' P_J' ≤ utilityDiff lam mu R c_w C_I P_I P_J ∧
      ((0 < aboveTrafficIntensity lam mu P_J' ∨
          R * mu < ((naorThreshold mu R c_w + 1 : ℕ) : ℝ) * c_w) →
        utilityDiff lam mu R c_w C_I P_I' P_J' < utilityDiff lam mu R c_w C_I P_I P_J) := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hs_raw := isValidStrategy_iff.mp hs
  have hs'_raw := isValidStrategy_iff.mp hs'
  have hn1 := one_le_naorThreshold hp_raw.2.2.1 hp_raw.2.2.2
  have hGe_lt := lemma1_probQueueGe_strictMono hp hs hs' hL hU hstrict hn1 (Or.inl le_rfl)
  have hGe_nonneg : 0 ≤ probQueueGe lam mu R c_w P_I P_J (naorThreshold mu R c_w) := by
    rw [probQueueGe_threshold_eq hp hs]
    have hr0 : 0 ≤ lam / mu := div_nonneg hp_raw.1.le hp.mu_pos.le
    have hrL0 : 0 ≤ belowTrafficIntensity lam mu P_I P_J := by
      simp only [belowTrafficIntensity_apply]
      exact mul_nonneg (by linarith) hr0
    have hrL1 : belowTrafficIntensity lam mu P_I P_J < 1 := by
      simp only [belowTrafficIntensity_apply]
      nlinarith [(div_lt_one hp.mu_pos).2 hp_raw.2.1]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hrL1.le) (pow_nonneg hrL0 _))
      (denom_pos hp hs).le
  have hrho_pos : 0 < lam / mu := div_pos hp_raw.1 hp.mu_pos
  have hpos' : 0 < P_I' + P_J' := by
    rcases hstrict with hL_lt | hU_lt
    · have hrL0 : 0 ≤ belowTrafficIntensity lam mu P_I P_J := by
        simp only [belowTrafficIntensity_apply]
        exact mul_nonneg (add_nonneg hs_raw.1 hs_raw.2.1) hrho_pos.le
      have hrL'_pos : 0 < belowTrafficIntensity lam mu P_I' P_J' := lt_of_le_of_lt hrL0 hL_lt
      simp only [belowTrafficIntensity_apply] at hrL'_pos
      exact pos_of_mul_pos_left hrL'_pos hrho_pos.le
    · have hrU0 : 0 ≤ aboveTrafficIntensity lam mu P_J := by
        simp only [aboveTrafficIntensity_apply]
        exact mul_nonneg hs_raw.2.1 hrho_pos.le
      have hrU'_pos : 0 < aboveTrafficIntensity lam mu P_J' := lt_of_le_of_lt hrU0 hU_lt
      simp only [aboveTrafficIntensity_apply] at hrU'_pos
      linarith [hs'_raw.1, pos_of_mul_pos_left hrU'_pos hrho_pos.le]
  have hval'_neg_of_sharp :
      (0 < aboveTrafficIntensity lam mu P_J' ∨
        R * mu < ((naorThreshold mu R c_w + 1 : ℕ) : ℝ) * c_w) →
      R - c_w * (condExpectedQueueGe lam mu R c_w P_I' P_J' + 1) / mu < 0 := by
    intro hsharp
    rcases hsharp with hrU'_pos | hR_lt
    · have hrU'1 : aboveTrafficIntensity lam mu P_J' < 1 := by
        simp only [aboveTrafficIntensity_apply]
        nlinarith [hs'_raw.1, hs'_raw.2.2, (div_lt_one hp.mu_pos).2 hp_raw.2.1]
      have hgt_n : (naorThreshold mu R c_w : ℝ) < condExpectedQueueGe lam mu R c_w P_I' P_J' := by
        rw [condExpectedQueueGe_eq hp hs' hpos']
        have : 0 < aboveTrafficIntensity lam mu P_J' / (1 - aboveTrafficIntensity lam mu P_J') :=
          div_pos hrU'_pos (by linarith)
        linarith
      have hle := le_naorThreshold_add_one_mul hp_raw.2.2.1 hp_raw.2.2.2
      push_cast at hle
      have h1 : ((naorThreshold mu R c_w : ℝ) + 1) * c_w <
          (condExpectedQueueGe lam mu R c_w P_I' P_J' + 1) * c_w :=
        mul_lt_mul_of_pos_right (by linarith) hp_raw.2.2.1
      rw [sub_lt_zero, lt_div_iff₀ hp.mu_pos]
      nlinarith
    · push_cast at hR_lt
      have hE'_ge_n :
          (naorThreshold mu R c_w : ℝ) ≤ condExpectedQueueGe lam mu R c_w P_I' P_J' := by
        rw [condExpectedQueueGe_eq hp hs' hpos']
        have hrU'0 : 0 ≤ aboveTrafficIntensity lam mu P_J' := by
          simp only [aboveTrafficIntensity_apply]; exact mul_nonneg hs'_raw.2.1 hrho_pos.le
        have hrU'1 : aboveTrafficIntensity lam mu P_J' < 1 := by
          simp only [aboveTrafficIntensity_apply]
          nlinarith [hs'_raw.1, hs'_raw.2.2, (div_lt_one hp.mu_pos).2 hp_raw.2.1]
        have : 0 ≤ aboveTrafficIntensity lam mu P_J' / (1 - aboveTrafficIntensity lam mu P_J') :=
          div_nonneg hrU'0 (by linarith)
        linarith
      have h1 : ((naorThreshold mu R c_w : ℝ) + 1) * c_w ≤
          (condExpectedQueueGe lam mu R c_w P_I' P_J' + 1) * c_w :=
        mul_le_mul_of_nonneg_right (by linarith) hp_raw.2.2.1.le
      rw [sub_lt_zero, lt_div_iff₀ hp.mu_pos]
      nlinarith
  rw [utilityDiff_eq_cond hp hs, utilityDiff_eq_cond hp hs']
  rcases eq_or_lt_of_le (add_nonneg hs_raw.1 hs_raw.2.1) with hzero | hpos
  · have hGe0 : probQueueGe lam mu R c_w P_I P_J (naorThreshold mu R c_w) = 0 := by
      rw [probQueueGe_threshold_eq hp hs]
      have hrL0 : belowTrafficIntensity lam mu P_I P_J = 0 := by
        rw [belowTrafficIntensity_apply, ← hzero, zero_mul]
      rw [hrL0, zero_pow (by omega : naorThreshold mu R c_w ≠ 0), mul_zero, zero_div]
    have hGe'_pos : 0 < probQueueGe lam mu R c_w P_I' P_J' (naorThreshold mu R c_w) := by
      linarith
    have hval'_nonpos := condExpectedQueueGe_val_nonpos hp hs' hpos'
    refine ⟨?_, fun hsharp ↦ ?_⟩
    · have hprod_le :
          probQueueGe lam mu R c_w P_I' P_J' (naorThreshold mu R c_w) *
            (R - c_w * (condExpectedQueueGe lam mu R c_w P_I' P_J' + 1) / mu) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hGe'_pos.le hval'_nonpos
      rw [hGe0, zero_mul]
      linarith
    · have hprod_lt :
          probQueueGe lam mu R c_w P_I' P_J' (naorThreshold mu R c_w) *
            (R - c_w * (condExpectedQueueGe lam mu R c_w P_I' P_J' + 1) / mu) < 0 :=
        mul_neg_of_pos_of_neg hGe'_pos (hval'_neg_of_sharp hsharp)
      rw [hGe0, zero_mul]
      linarith
  · have hE_le := lemma1_condExpectedQueueGe_mono hp hs hs' hpos hL hU
    have hval_le :
        R - c_w * (condExpectedQueueGe lam mu R c_w P_I' P_J' + 1) / mu ≤
        R - c_w * (condExpectedQueueGe lam mu R c_w P_I P_J + 1) / mu :=
      sub_le_sub_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hp_raw.2.2.1.le)
          hp.mu_pos.le) R
    have hval_nonpos := condExpectedQueueGe_val_nonpos hp hs hpos
    refine ⟨?_, fun hsharp ↦ ?_⟩
    · have hprod :
          probQueueGe lam mu R c_w P_I' P_J' (naorThreshold mu R c_w) *
            (R - c_w * (condExpectedQueueGe lam mu R c_w P_I' P_J' + 1) / mu) ≤
          probQueueGe lam mu R c_w P_I P_J (naorThreshold mu R c_w) *
            (R - c_w * (condExpectedQueueGe lam mu R c_w P_I P_J + 1) / mu) := by
        calc
          probQueueGe lam mu R c_w P_I' P_J' (naorThreshold mu R c_w) *
              (R - c_w * (condExpectedQueueGe lam mu R c_w P_I' P_J' + 1) / mu) ≤
            probQueueGe lam mu R c_w P_I' P_J' (naorThreshold mu R c_w) *
              (R - c_w * (condExpectedQueueGe lam mu R c_w P_I P_J + 1) / mu) :=
            mul_le_mul_of_nonneg_left hval_le (by linarith)
          _ ≤ probQueueGe lam mu R c_w P_I P_J (naorThreshold mu R c_w) *
              (R - c_w * (condExpectedQueueGe lam mu R c_w P_I P_J + 1) / mu) :=
            mul_le_mul_of_nonpos_right hGe_lt.le hval_nonpos
      linarith
    · have hval'_neg := hval'_neg_of_sharp hsharp
      have hprod :
          probQueueGe lam mu R c_w P_I' P_J' (naorThreshold mu R c_w) *
            (R - c_w * (condExpectedQueueGe lam mu R c_w P_I' P_J' + 1) / mu) <
          probQueueGe lam mu R c_w P_I P_J (naorThreshold mu R c_w) *
            (R - c_w * (condExpectedQueueGe lam mu R c_w P_I P_J + 1) / mu) := by
        calc
          probQueueGe lam mu R c_w P_I' P_J' (naorThreshold mu R c_w) *
              (R - c_w * (condExpectedQueueGe lam mu R c_w P_I' P_J' + 1) / mu) <
            probQueueGe lam mu R c_w P_I P_J (naorThreshold mu R c_w) *
              (R - c_w * (condExpectedQueueGe lam mu R c_w P_I' P_J' + 1) / mu) :=
            mul_lt_mul_of_neg_right hGe_lt hval'_neg
          _ ≤ probQueueGe lam mu R c_w P_I P_J (naorThreshold mu R c_w) *
              (R - c_w * (condExpectedQueueGe lam mu R c_w P_I P_J + 1) / mu) :=
            mul_le_mul_of_nonneg_left hval_le hGe_nonneg
      linarith

/-- Corollary 3 `(a)` (`corol:mono_diff`): switching balkers with blind joiners strictly
decreases `U_{J-I}`. -/
theorem corollary3_utilityDiff_mono_a {lam mu R c_w C_I P_I P_J x : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) (hx : 0 < x)
    (hs' : IsValidStrategy P_I (P_J + x)) :
    utilityDiff lam mu R c_w C_I P_I (P_J + x) < utilityDiff lam mu R c_w C_I P_I P_J := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hs_raw := isValidStrategy_iff.mp hs
  obtain ⟨hLa, hUa, _, _, _⟩ := shift_traffic_intensities (P_I := P_I) (P_J := P_J)
    hp_raw.1 hp.mu_pos hx
  have hrU'_pos : 0 < aboveTrafficIntensity lam mu (P_J + x) := by
    have : 0 ≤ aboveTrafficIntensity lam mu P_J := by
      simp only [aboveTrafficIntensity_apply]
      exact mul_nonneg hs_raw.2.1 (div_nonneg hp_raw.1.le hp.mu_pos.le)
    linarith
  exact (utilityDiff_mono_of_intensities hp hs hs' hLa.le hUa.le (Or.inl hLa)).2
    (Or.inl hrU'_pos)

/-- Non-strict Corollary 3 `(b)` (`corol:mono_diff`): switching balkers with inspectors
non-strictly decreases `U_{J-I}` unconditionally. -/
lemma corollary3_utilityDiff_mono_b_nonneg {lam mu R c_w C_I P_I P_J x : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) (hx : 0 < x)
    (hs' : IsValidStrategy (P_I + x) P_J) :
    utilityDiff lam mu R c_w C_I (P_I + x) P_J ≤ utilityDiff lam mu R c_w C_I P_I P_J := by
  have hp_raw := isValidBaseParams_iff.mp hp
  obtain ⟨_, _, hLb, _, _⟩ := shift_traffic_intensities (P_I := P_I) (P_J := P_J)
    hp_raw.1 hp.mu_pos hx
  exact (utilityDiff_mono_of_intensities hp hs hs' hLb.le le_rfl (Or.inl hLb)).1

/-- Sharp Corollary 3 `(b)` (`corol:mono_diff`): switching balkers with inspectors strictly
decreases `U_{J-I}` whenever `P_J > 0` or `R * μ < (n_e + 1) * c_w`. -/
theorem corollary3_utilityDiff_mono_b {lam mu R c_w C_I P_I P_J x : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) (hx : 0 < x)
    (hs' : IsValidStrategy (P_I + x) P_J)
    (hsharp : 0 < P_J ∨ R * mu < ((naorThreshold mu R c_w + 1 : ℕ) : ℝ) * c_w) :
    utilityDiff lam mu R c_w C_I (P_I + x) P_J < utilityDiff lam mu R c_w C_I P_I P_J := by
  have hp_raw := isValidBaseParams_iff.mp hp
  obtain ⟨_, _, hLb, _, _⟩ := shift_traffic_intensities (P_I := P_I) (P_J := P_J)
    hp_raw.1 hp.mu_pos hx
  refine (utilityDiff_mono_of_intensities hp hs hs' hLb.le le_rfl (Or.inl hLb)).2 ?_
  rcases hsharp with hPJ | hR
  · left
    simp only [aboveTrafficIntensity_apply]
    exact mul_pos hPJ (div_pos hp_raw.1 hp.mu_pos)
  · exact Or.inr hR

/-- Corollary 3 `(c)` (`corol:mono_diff`): switching inspectors with blind joiners strictly
decreases `U_{J-I}`. -/
theorem corollary3_utilityDiff_mono_c {lam mu R c_w C_I P_I P_J x : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) (hx : 0 < x)
    (hs' : IsValidStrategy (P_I - x) (P_J + x)) :
    utilityDiff lam mu R c_w C_I (P_I - x) (P_J + x) < utilityDiff lam mu R c_w C_I P_I P_J := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hs_raw := isValidStrategy_iff.mp hs
  obtain ⟨_, _, _, hLc, hUc⟩ := shift_traffic_intensities (P_I := P_I) (P_J := P_J)
    hp_raw.1 hp.mu_pos hx
  have hrU'_pos : 0 < aboveTrafficIntensity lam mu (P_J + x) := by
    have : 0 ≤ aboveTrafficIntensity lam mu P_J := by
      simp only [aboveTrafficIntensity_apply]
      exact mul_nonneg hs_raw.2.1 (div_nonneg hp_raw.1.le hp.mu_pos.le)
    linarith
  exact (utilityDiff_mono_of_intensities hp hs hs' (le_of_eq hLc) hUc.le (Or.inr hUc)).2
    (Or.inl hrU'_pos)

private lemma utilityJoin_strictDec_of_lt_join {lam mu R c_w P_I P_J P_I' P_J' : ℝ}
    (hp : IsValidBaseParams lam mu R c_w)
    (hs : IsValidStrategy P_I P_J) (hs' : IsValidStrategy P_I' P_J')
    (hsum : P_I + P_J ≤ P_I' + P_J') (hPJ : P_J < P_J') :
    utilityJoin lam mu R c_w P_I' P_J' < utilityJoin lam mu R c_w P_I P_J := by
  have hs_raw := isValidStrategy_iff.mp hs
  have hs'_raw := isValidStrategy_iff.mp hs'
  by_cases hPI_le : P_I ≤ P_I'
  · have hs_mid : IsValidStrategy P_I P_J' :=
      isValidStrategy_iff.mpr ⟨hs_raw.1, hs'_raw.2.1, by linarith⟩
    have h1 := (lemma2_utilityJoin_mono hp hs (sub_pos.mpr hPJ)).1
      (by convert hs_mid using 1; ring)
    rw [show P_J + (P_J' - P_J) = P_J' by ring] at h1
    by_cases hPI_eq : P_I = P_I'
    · subst hPI_eq; exact h1
    · have hPI_lt : P_I < P_I' := lt_of_le_of_ne hPI_le hPI_eq
      have h2 := (lemma2_utilityJoin_mono hp hs_mid (sub_pos.mpr hPI_lt)).2.1
        (by convert hs' using 1; ring)
      rw [show P_I + (P_I' - P_I) = P_I' by ring] at h2
      exact lt_trans h2 h1
  · have hPI_gt : P_I' < P_I := not_le.mp hPI_le
    set d := P_J' - P_J
    have hd_pos : 0 < d := sub_pos.mpr hPJ
    by_cases hd_le : d ≤ P_I
    · have hs_mid : IsValidStrategy (P_I - d) P_J' :=
        isValidStrategy_iff.mpr ⟨by linarith, hs'_raw.2.1, by linarith⟩
      have h1 := (lemma2_utilityJoin_mono hp hs hd_pos).2.2
        (by convert hs_mid using 1; ring)
      rw [show P_J + d = P_J' by ring] at h1
      by_cases hmid_eq : P_I - d = P_I'
      · rw [hmid_eq] at h1; exact h1
      · have hmid_lt : P_I - d < P_I' := lt_of_le_of_ne (by linarith) hmid_eq
        have h2 := (lemma2_utilityJoin_mono hp hs_mid (sub_pos.mpr hmid_lt)).2.1
          (by convert hs' using 1; ring)
        rw [show P_I - d + (P_I' - (P_I - d)) = P_I' by ring] at h2
        exact lt_trans h2 h1
    · have hPI_lt_d : P_I < d := not_le.mp hd_le
      have hmid_val : utilityJoin lam mu R c_w 0 P_J' < utilityJoin lam mu R c_w P_I P_J := by
        have hs0_PJ' : IsValidStrategy 0 P_J' :=
          isValidStrategy_iff.mpr ⟨le_rfl, hs'_raw.2.1, by linarith⟩
        by_cases hPI_pos : 0 < P_I
        · have hs0_sum : IsValidStrategy (P_I - P_I) (P_J + P_I) :=
            isValidStrategy_iff.mpr ⟨by linarith, by linarith, by linarith⟩
          have h1 := (lemma2_utilityJoin_mono hp hs hPI_pos).2.2 hs0_sum
          rw [sub_self] at h1
          have hs0_sum' : IsValidStrategy 0 (P_J + P_I) :=
            isValidStrategy_iff.mpr ⟨le_rfl, by linarith, by linarith⟩
          have h2 := (lemma2_utilityJoin_mono hp hs0_sum' (by linarith : 0 < P_J' - (P_J + P_I))).1
            (by convert hs0_PJ' using 1; ring)
          rw [show P_J + P_I + (P_J' - (P_J + P_I)) = P_J' by ring] at h2
          exact lt_trans h2 h1
        · have hPI0 : P_I = 0 := le_antisymm (not_lt.mp hPI_pos) hs_raw.1
          subst hPI0
          have h1 := (lemma2_utilityJoin_mono hp hs hd_pos).1 (by convert hs0_PJ' using 1; ring)
          rwa [show P_J + d = P_J' by ring] at h1
      by_cases hPI'_pos : 0 < P_I'
      · have hs0_PJ' : IsValidStrategy 0 P_J' :=
          isValidStrategy_iff.mpr ⟨le_rfl, hs'_raw.2.1, by linarith⟩
        have h3 := (lemma2_utilityJoin_mono hp hs0_PJ' hPI'_pos).2.1
          (by convert hs' using 1; ring)
        rw [zero_add] at h3
        exact lt_trans h3 hmid_val
      · have hPI'0 : P_I' = 0 := le_antisymm (not_lt.mp hPI'_pos) hs'_raw.1
        rwa [hPI'0]

private lemma nashEquilibrium_unique_ordered {lam mu R c_w C_I P_I P_J P_I' P_J' : ℝ}
    (hp : IsValidBaseParams lam mu R c_w)
    (heq : IsNashEquilibrium lam mu R c_w C_I P_I P_J)
    (heq' : IsNashEquilibrium lam mu R c_w C_I P_I' P_J')
    (hsum : P_I + P_J ≤ P_I' + P_J') (hPJ : P_J ≤ P_J') :
    P_I = P_I' ∧ P_J = P_J' := by
  rw [isNashEquilibrium_def] at heq heq'
  rcases heq with ⟨hs, hI, hJ, hB⟩
  rcases heq' with ⟨hs', hI', hJ', hB'⟩
  have hs_raw := isValidStrategy_iff.mp hs
  have hs'_raw := isValidStrategy_iff.mp hs'
  by_cases hPJ_eq : P_J = P_J'
  · subst hPJ_eq
    by_cases hPI_eq : P_I = P_I'
    · exact ⟨hPI_eq, rfl⟩
    · have hPI_lt : P_I < P_I' := lt_of_le_of_ne (by linarith) hPI_eq
      have hPI'_pos : 0 < P_I' := by linarith [hs_raw.1]
      have hB_pos : 0 < balkProb P_I P_J := by rw [balkProb_apply]; linarith
      have hUI_le : utilityInspect lam mu R c_w C_I P_I P_J ≤ 0 := (hB hB_pos).1
      have hUI'_ge : 0 ≤ utilityInspect lam mu R c_w C_I P_I' P_J := (hI' hPI'_pos).2
      have hmono := (lemma2_utilityInspect_mono (C_I := C_I) hp hs (sub_pos.mpr hPI_lt)).2.1
        (by convert hs' using 1; ring)
      have heq_pi : P_I + (P_I' - P_I) = P_I' := by ring
      rw [heq_pi] at hmono
      linarith
  · have hPJ_lt : P_J < P_J' := lt_of_le_of_ne hPJ hPJ_eq
    have hPJ'_pos : 0 < P_J' := by linarith [hs_raw.2.1]
    have hUJ'_ge0 : 0 ≤ utilityJoin lam mu R c_w P_I' P_J' := (hJ' hPJ'_pos).2
    have hUJ_lt := utilityJoin_strictDec_of_lt_join hp hs hs' hsum hPJ_lt
    have hUJ_pos : 0 < utilityJoin lam mu R c_w P_I P_J := lt_of_le_of_lt hUJ'_ge0 hUJ_lt
    have hB_not_pos : ¬ 0 < balkProb P_I P_J := fun hb ↦ by linarith [(hB hb).2]
    have hsum_eq1 : P_I + P_J = 1 := by
      rw [balkProb_apply] at hB_not_pos
      linarith [hs_raw.2.2]
    have hsum'_eq1 : P_I' + P_J' = 1 := by linarith [hs'_raw.2.2]
    have hPI_pos : 0 < P_I := by linarith [hs'_raw.2.2]
    have hdiff_le0 : utilityDiff lam mu R c_w C_I P_I P_J ≤ 0 := by
      rw [utilityDiff_def]; linarith [(hI hPI_pos).1]
    have hdiff'_ge0 : 0 ≤ utilityDiff lam mu R c_w C_I P_I' P_J' := by
      rw [utilityDiff_def]; linarith [(hJ' hPJ'_pos).1]
    set d := P_J' - P_J
    have hd_pos : 0 < d := sub_pos.mpr hPJ_lt
    have hs_eq : IsValidStrategy (P_I - d) (P_J + d) := by
      convert hs' using 1 <;> linarith
    have hdiff_lt := corollary3_utilityDiff_mono_c (C_I := C_I) hp hs hd_pos hs_eq
    rw [show P_I - d = P_I' by linarith, show P_J + d = P_J' by ring] at hdiff_lt
    linarith

private lemma nashEquilibrium_unique_cross {lam mu R c_w C_I P_I P_J P_I' P_J' : ℝ}
    (hp : IsValidBaseParams lam mu R c_w)
    (heq : IsNashEquilibrium lam mu R c_w C_I P_I P_J)
    (heq' : IsNashEquilibrium lam mu R c_w C_I P_I' P_J')
    (hsum : P_I + P_J ≤ P_I' + P_J') (hPJ : P_J' < P_J) :
    False := by
  rw [isNashEquilibrium_def] at heq heq'
  rcases heq with ⟨hs, _, hJ, hB⟩
  rcases heq' with ⟨hs', hI', _, _⟩
  have hs_raw := isValidStrategy_iff.mp hs
  have hs'_raw := isValidStrategy_iff.mp hs'
  have hPJ_pos : 0 < P_J := by linarith [hs'_raw.2.1]
  have hPI'_pos : 0 < P_I' := by linarith [hs_raw.1]
  have hdiff_ge0 : 0 ≤ utilityDiff lam mu R c_w C_I P_I P_J := by
    rw [utilityDiff_def]; linarith [(hJ hPJ_pos).1]
  have hdiff'_le0 : utilityDiff lam mu R c_w C_I P_I' P_J' ≤ 0 := by
    rw [utilityDiff_def]; linarith [(hI' hPI'_pos).1]
  by_cases hsum_eq : P_I + P_J = P_I' + P_J'
  · set d := P_J - P_J'
    have hd_pos : 0 < d := sub_pos.mpr hPJ
    have hs_eq : IsValidStrategy (P_I' - d) (P_J' + d) := by
      convert hs using 1 <;> linarith
    have hdiff_lt := corollary3_utilityDiff_mono_c (C_I := C_I) hp hs' hd_pos hs_eq
    rw [show P_I' - d = P_I by linarith, show P_J' + d = P_J by ring] at hdiff_lt
    linarith
  · have hsum_lt : P_I + P_J < P_I' + P_J' := lt_of_le_of_ne hsum hsum_eq
    have hB_pos : 0 < balkProb P_I P_J := by rw [balkProb_apply]; linarith [hs'_raw.2.2]
    have hUI_le0 : utilityInspect lam mu R c_w C_I P_I P_J ≤ 0 := (hB hB_pos).1
    have hUI'_ge0 : 0 ≤ utilityInspect lam mu R c_w C_I P_I' P_J' := (hI' hPI'_pos).2
    have hp_raw := isValidBaseParams_iff.mp hp
    have hrho_pos : 0 < lam / mu := div_pos hp_raw.1 hp.mu_pos
    have hL : belowTrafficIntensity lam mu P_I P_J ≤
        belowTrafficIntensity lam mu P_I' P_J' := by
      simp only [belowTrafficIntensity_apply]
      exact mul_le_mul_of_nonneg_right hsum hrho_pos.le
    have hE_le := condExpectedQueueLt_mono_of_below hp hs hs' hL
    have hv_lt_le :
        R - c_w * (condExpectedQueueLt lam mu R c_w P_I' P_J' + 1) / mu ≤
        R - c_w * (condExpectedQueueLt lam mu R c_w P_I P_J + 1) / mu :=
      sub_le_sub_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hp_raw.2.2.1.le)
          hp.mu_pos.le) R
    have hv'_pos := condExpectedQueueLt_val_pos hp hs'
    have hLt_nonneg : 0 ≤ probQueueLt lam mu R c_w P_I P_J (naorThreshold mu R c_w) :=
      (probQueueLt_threshold_pos hp hs).le
    rw [utilityInspect_def] at hUI_le0
    rw [utilityInspect_def] at hUI'_ge0
    dsimp only at hUI_le0 hUI'_ge0
    have hprod_le :
        probQueueLt lam mu R c_w P_I P_J (naorThreshold mu R c_w) *
          (R - c_w * (condExpectedQueueLt lam mu R c_w P_I' P_J' + 1) / mu) ≤
        probQueueLt lam mu R c_w P_I' P_J' (naorThreshold mu R c_w) *
          (R - c_w * (condExpectedQueueLt lam mu R c_w P_I' P_J' + 1) / mu) := by
      have h1 :
          probQueueLt lam mu R c_w P_I P_J (naorThreshold mu R c_w) *
            (R - c_w * (condExpectedQueueLt lam mu R c_w P_I' P_J' + 1) / mu) ≤
          probQueueLt lam mu R c_w P_I P_J (naorThreshold mu R c_w) *
            (R - c_w * (condExpectedQueueLt lam mu R c_w P_I P_J + 1) / mu) :=
        mul_le_mul_of_nonneg_left hv_lt_le hLt_nonneg
      linarith
    have hLt_le :
        probQueueLt lam mu R c_w P_I P_J (naorThreshold mu R c_w) ≤
        probQueueLt lam mu R c_w P_I' P_J' (naorThreshold mu R c_w) :=
      le_of_mul_le_mul_right hprod_le hv'_pos
    have hGe_le :
        probQueueGe lam mu R c_w P_I' P_J' (naorThreshold mu R c_w) ≤
        probQueueGe lam mu R c_w P_I P_J (naorThreshold mu R c_w) := by
      linarith [probQueueLt_add_probQueueGe hp hs, probQueueLt_add_probQueueGe hp hs']
    have hGe_pos : 0 < probQueueGe lam mu R c_w P_I P_J (naorThreshold mu R c_w) := by
      rw [probQueueGe_threshold_eq hp hs]
      have hrL_pos : 0 < belowTrafficIntensity lam mu P_I P_J := by
        simp only [belowTrafficIntensity_apply]
        exact mul_pos (by linarith [hs_raw.1]) hrho_pos
      have hrL_lt1 : belowTrafficIntensity lam mu P_I P_J < 1 := by
        simp only [belowTrafficIntensity_apply]
        nlinarith [(div_lt_one hp.mu_pos).2 hp_raw.2.1]
      exact div_pos (mul_pos (sub_pos.mpr hrL_lt1) (pow_pos hrL_pos _)) (denom_pos hp hs)
    have hrU_lt : aboveTrafficIntensity lam mu P_J' < aboveTrafficIntensity lam mu P_J := by
      simp only [aboveTrafficIntensity_apply]
      exact mul_lt_mul_of_pos_right hPJ hrho_pos
    have hpos : 0 < P_I + P_J := by linarith [hs_raw.1, hPJ_pos]
    have hpos' : 0 < P_I' + P_J' := by linarith [hs'_raw.2.1, hPI'_pos]
    have hEge_lt : condExpectedQueueGe lam mu R c_w P_I' P_J' <
        condExpectedQueueGe lam mu R c_w P_I P_J := by
      rw [condExpectedQueueGe_eq hp hs' hpos', condExpectedQueueGe_eq hp hs hpos]
      have hrU'0 : 0 ≤ aboveTrafficIntensity lam mu P_J' := by
        simp only [aboveTrafficIntensity_apply]
        exact mul_nonneg hs'_raw.2.1 hrho_pos.le
      have hrU1 : aboveTrafficIntensity lam mu P_J < 1 := by
        simp only [aboveTrafficIntensity_apply]
        nlinarith [(div_lt_one hp.mu_pos).2 hp_raw.2.1]
      have h1 : 0 < 1 - aboveTrafficIntensity lam mu P_J := by linarith
      have h2 : 0 < 1 - aboveTrafficIntensity lam mu P_J' := by linarith
      have hdiv : aboveTrafficIntensity lam mu P_J' / (1 - aboveTrafficIntensity lam mu P_J') <
          aboveTrafficIntensity lam mu P_J / (1 - aboveTrafficIntensity lam mu P_J) := by
        rw [div_lt_div_iff₀ h2 h1]
        nlinarith
      linarith
    have hv_ge_lt :
        R - c_w * (condExpectedQueueGe lam mu R c_w P_I P_J + 1) / mu <
        R - c_w * (condExpectedQueueGe lam mu R c_w P_I' P_J' + 1) / mu :=
      sub_lt_sub_left
        (div_lt_div_of_pos_right
          (mul_lt_mul_of_pos_left (by linarith) hp_raw.2.2.1) hp.mu_pos) R
    have hv'_ge_nonpos := condExpectedQueueGe_val_nonpos hp hs' hpos'
    have hdiff_lt :
        utilityDiff lam mu R c_w C_I P_I P_J < utilityDiff lam mu R c_w C_I P_I' P_J' := by
      rw [utilityDiff_eq_cond hp hs, utilityDiff_eq_cond hp hs']
      have hprod :
          probQueueGe lam mu R c_w P_I P_J (naorThreshold mu R c_w) *
            (R - c_w * (condExpectedQueueGe lam mu R c_w P_I P_J + 1) / mu) <
          probQueueGe lam mu R c_w P_I' P_J' (naorThreshold mu R c_w) *
            (R - c_w * (condExpectedQueueGe lam mu R c_w P_I' P_J' + 1) / mu) := by
        calc
          probQueueGe lam mu R c_w P_I P_J (naorThreshold mu R c_w) *
              (R - c_w * (condExpectedQueueGe lam mu R c_w P_I P_J + 1) / mu) <
            probQueueGe lam mu R c_w P_I P_J (naorThreshold mu R c_w) *
              (R - c_w * (condExpectedQueueGe lam mu R c_w P_I' P_J' + 1) / mu) :=
            mul_lt_mul_of_pos_left hv_ge_lt hGe_pos
          _ ≤ probQueueGe lam mu R c_w P_I' P_J' (naorThreshold mu R c_w) *
              (R - c_w * (condExpectedQueueGe lam mu R c_w P_I' P_J' + 1) / mu) :=
            mul_le_mul_of_nonpos_right hGe_le hv'_ge_nonpos
      linarith
    linarith

/-- Uniqueness of the symmetric Nash equilibrium `(P_I^*, P_J^*)` (Section 4, Remark 4). -/
theorem nashEquilibrium_unique {lam mu R c_w C_I P_I P_J P_I' P_J' : ℝ}
    (hp : IsValidBaseParams lam mu R c_w)
    (heq : IsNashEquilibrium lam mu R c_w C_I P_I P_J)
    (heq' : IsNashEquilibrium lam mu R c_w C_I P_I' P_J') :
    P_I = P_I' ∧ P_J = P_J' := by
  by_cases hsum : P_I + P_J ≤ P_I' + P_J'
  · by_cases hPJ : P_J ≤ P_J'
    · exact nashEquilibrium_unique_ordered hp heq heq' hsum hPJ
    · exact False.elim (nashEquilibrium_unique_cross hp heq heq' hsum (not_le.mp hPJ))
  · have hsum' : P_I' + P_J' ≤ P_I + P_J := le_of_not_ge hsum
    by_cases hPJ' : P_J' ≤ P_J
    · have h := nashEquilibrium_unique_ordered hp heq' heq hsum' hPJ'
      exact ⟨h.1.symm, h.2.symm⟩
    · exact False.elim (nashEquilibrium_unique_cross hp heq' heq hsum' (not_le.mp hPJ'))

end

end Papers.arxiv_2503_13232

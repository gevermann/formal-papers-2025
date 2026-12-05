module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Basu, "Competing Bandits in Matching
   Markets via Super Stability", arXiv:2506.15926 (v2), https://arxiv.org/abs/2506.15926.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15926.Decentralized

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic

/-!
# Decentralized Matching Bandit Regret Bound (`arxiv-2506.15926v2`, §4 and Appendix B)

Formalizes Theorem 4.1 (`\label{thm:decentralized_main}`, `decentralized.tex:17–25`,
`appendix_upper.tex:127–145`) directly on the round-by-round Algorithms 3 & 4 protocol
`IsDecentralizedExec` from `Decentralized.lean` under standard Lean axioms:
- `decExploreCount_le_of_goodEvent`: pathwise two-phase exploration bound
  `2 * (N^2 + 1) + K + 96 * K * log T / Δ_A^2` on `goodEvent`.
- `decBadCard_le`: injective phase-charging bound `(N^2 + 1)` from unstable rounds with bad
  predecessor phases to bad `goodEvent` rounds.
- `decBinaryStableRegretSum_le`, `thm_decentralized_main`, `thm_decentralized_main_sq`:
  normalized and direct `[0, 1]` pessimal regret bounds plus the exact `v2` additive `O(N^3 K)`
  bound `2 * (N^2 + 1) + K + 2 * π^2 * N * K * (N^2 + 1) / 3 + 96 * K * log T / Δ_A^2`.
- `exists_decentralized_two_two_subGaussianBandit`: non-vacuity witness on `Fin 2 × Fin 2`
  realizing `IsDecentralizedExec` whose Algorithms 3 & 4 phase duration `decPhaseLenOf m Y Ya`
  genuinely varies with the sample outcome `ω`.
-/

public section

open scoped BigOperators NNReal
open MeasureTheory Relation GameTheory ProbabilityTheory

namespace Papers.arxiv_2506_15926

section DecentralizedUpperBound

private theorem lt_nat_div_of_add_mul_lt {m K : ℕ} (hK : 1 ≤ K) {x : ℝ}
    (hx : (K : ℝ) + (K : ℝ) * x < (m : ℝ) + 1) : x < ((m / K : ℕ) : ℝ) := by
  have hm_eq : (m : ℝ) = (K : ℝ) * ((m / K : ℕ) : ℝ) + ((m % K : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod m K).symm
  have hmod_le : ((m % K : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt m hK)
  exact (mul_lt_mul_iff_right₀ (Nat.cast_pos.mpr hK)).mp (by linarith)

private theorem abs_sub_lt_of_not_sep {m₁ m₂ e₁ e₂ r₁ r₂ Δ : ℝ}
    (hm1 : |m₁ - e₁| ≤ r₁) (hm2 : |m₂ - e₂| ≤ r₂) (hr1 : r₁ < Δ / 4) (hr2 : r₂ < Δ / 4)
    (h12 : e₂ - r₂ ≤ e₁ + r₁) (h21 : e₁ - r₁ ≤ e₂ + r₂) : |m₁ - m₂| < Δ := by
  have := abs_sub_le_iff.mp hm1; have := abs_sub_le_iff.mp hm2
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

private theorem lemm_admissible_of_isDecentralizedExec {Ω : Type*} {N K : ℕ} [NeZero K]
    (hN : 1 ≤ N) (hNK : N ≤ K) (hK : 2 ≤ K) {μ : Fin N → Fin K → ℝ}
    {γ : Fin K → Fin N → ℝ} (hnt : HasNoTies μ γ) {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    (hm : IsDecentralizedExec hNK m Y Ya) {T r : ℕ} (hr : r < T) {ω : Ω}
    (hω : ω ∈ goodEvent m Y Ya μ γ r)
    (hexp : (K : ℝ) + 96 * (K : ℝ) * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 <
      (decExploreCount m Y Ya r ω : ℝ) + 1) :
    (ucbLcbUserDag m Y r ω, ucbLcbArmDag m Ya r ω) ∈
      admissiblePartialRanks (trueUserRank μ hnt) (trueArmRank γ hnt) := by
  have hΔ_pos := admissibleGap_pos hN hK hnt
  have hT_ge2 : 2 ≤ T := by
    by_contra hlt; have hT1 : T = 1 := by omega
    subst hT1; obtain rfl : r = 0 := by omega
    simp only [Nat.cast_one, Real.log_one, mul_zero, zero_div, add_zero, decExploreCount_zero,
      Nat.cast_zero, zero_add] at hexp
    have : K < 1 := by exact_mod_cast hexp
    omega
  have hdiv_lt : 96 * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 <
      ((decExploreCount m Y Ya r ω / K : ℕ) : ℝ) := by
    rw [show (K : ℝ) + 96 * (K : ℝ) * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 =
      (K : ℝ) + (K : ℝ) * (96 * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2) by ring] at hexp
    exact lt_nat_div_of_add_mul_lt (by omega) hexp
  have hpull_rad : ∀ (i : Fin N) (j : Fin K), 0 < pullCount m r i j ω ∧
      confRadius r (pullCount m r i j ω) < admissibleGap μ γ hnt / 4 := fun i j ↦ by
    have hn_gt : 96 * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 <
        (pullCount m r i j ω : ℝ) :=
      hdiv_lt.trans_le (Nat.cast_le.mpr (pullCount_ge_div_of_isDecentralizedExec hm r ω i j))
    have hn_pos : (0 : ℝ) < (pullCount m r i j ω : ℝ) := lt_trans (div_pos
      (mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hT_ge2)))
      (sq_pos_of_pos hΔ_pos)) hn_gt
    refine ⟨Nat.cast_pos.mp hn_pos, ?_⟩
    rw [confRadius_apply, Real.sqrt_lt' (by positivity)]
    have hlog : Real.log ((r : ℝ) + 1) ≤ Real.log (T : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_of_lt hr)
    have h6 : 6 * Real.log ((r : ℝ) + 1) / (pullCount m r i j ω : ℝ) ≤
        6 * Real.log (T : ℝ) / (pullCount m r i j ω : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) hn_pos.le
    have hmul := (div_lt_iff₀ (sq_pos_of_pos hΔ_pos)).mp hn_gt
    exact h6.trans_lt ((div_lt_iff₀ hn_pos).mpr (by nlinarith))
  let Pu := ucbLcbUserDag m Y r ω; let Pa := ucbLcbArmDag m Ya r ω
  have hP := isPartialRank_ucbLcbDag m Y Ya r ω
  have hcompat := lemm_contains_true (m := m) (Y := Y) (Ya := Ya) (r := r) hnt hω
  have hcomp_u : ∀ (i : Fin N) (j j' : Fin K), admissibleGap μ γ hnt ≤ |μ i j - μ i j'| →
      userStrictPref Pu i j j' ∨ userStrictPref Pu i j' j := fun i j j' hgap ↦ by
    by_contra hn; push Not at hn
    simp only [Pu, userStrictPref_ucbLcbUserDag_iff, ucbLcbUserDag_adj, userUCB_apply,
      userLCB_apply, not_and, not_lt] at hn
    obtain ⟨hj, hjr⟩ := hpull_rad i j; obtain ⟨hj', hj'r⟩ := hpull_rad i j'
    have hlt := abs_sub_lt_of_not_sep (mem_goodEvent_iff.mp hω i j hj).1
      (mem_goodEvent_iff.mp hω i j' hj').1 hjr hj'r (hn.2 hj hj') (hn.1 hj' hj)
    linarith
  have hcomp_a : ∀ (j : Fin K) (i i' : Fin N), admissibleGap μ γ hnt ≤ |γ j i - γ j i'| →
      armStrictPref Pa j i i' ∨ armStrictPref Pa j i' i := fun j i i' hgap ↦ by
    by_contra hn; push Not at hn
    simp only [Pa, armStrictPref_ucbLcbArmDag_iff, ucbLcbArmDag_adj, armUCB_apply, armLCB_apply,
      not_and, not_lt] at hn
    obtain ⟨hi, hir⟩ := hpull_rad i j; obtain ⟨hi', hi'r⟩ := hpull_rad i' j
    have hlt := abs_sub_lt_of_not_sep (mem_goodEvent_iff.mp hω i j hi).2
      (mem_goodEvent_iff.mp hω i' j hi').2 hir hi'r (hn.2 hi hi') (hn.1 hi' hi)
    linarith
  obtain ⟨P', hP'_adm, hP'_gap⟩ := exists_mem_admissible_minGap_eq_admissibleGap μ γ hnt
  rcases isAdmissiblePartialRank_iff.mp (mem_admissiblePartialRanks_iff.mp hP'_adm) with
    ⟨hP'_acyc, hP'_compat, hP'_ss⟩
  have hc := (isCompatibleFullRank_iff hP).mp (mem_compatibleFullRanks_iff.mp hcompat)
  have hc' := (isCompatibleFullRank_iff hP'_acyc).mp (mem_compatibleFullRanks_iff.mp hP'_compat)
  have hfull_sub : compatibleFullRanks Pu Pa ⊆ compatibleFullRanks P'.1 P'.2 := fun F hF ↦ by
    rw [mem_compatibleFullRanks_iff, isCompatibleFullRank_iff hP] at hF
    rw [mem_compatibleFullRanks_iff, isCompatibleFullRank_iff hP'_acyc]
    refine ⟨fun i j j' hp' ↦ hF.1 i j j' ?_, fun j i i' hp' ↦ hF.2 j i i' ?_⟩
    · rcases hcomp_u i j j' (hP'_gap ▸ minGap_le_user_of_strictPref hp') with h1 | h2
      · exact h1
      · have := (trueUserRank_lt_iff (hnt := hnt)).mp (hc'.1 i j j' hp')
        have := (trueUserRank_lt_iff (hnt := hnt)).mp (hc.1 i j' j h2); linarith
    · rcases hcomp_a j i i' (hP'_gap ▸ minGap_le_arm_of_strictPref hp') with h1 | h2
      · exact h1
      · have := (trueArmRank_lt_iff (hnt := hnt)).mp (hc'.2 j i i' hp')
        have := (trueArmRank_lt_iff (hnt := hnt)).mp (hc.2 j i' i h2); linarith
  have hss_sub : superStableMatchings P'.1 P'.2 ⊆ superStableMatchings Pu Pa := by
    rw [superStableMatchings_eq_iInter_compatibleFullRanks hP'_acyc,
      superStableMatchings_eq_iInter_compatibleFullRanks hP]
    exact Set.biInter_subset_biInter_left hfull_sub
  exact mem_admissiblePartialRanks_iff.mpr
    (isAdmissiblePartialRank_iff.mpr ⟨hP, hcompat, hP'_ss.mono hss_sub⟩)

private theorem decPhaseSuccess_of_admissible {Ω : Type*} {N K : ℕ} (hNK : N ≤ K)
    {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} {hnt : HasNoTies μ γ}
    {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    {s : ℕ} {ω : Ω}
    (hadm : (ucbLcbUserDag m Y (decPhaseStartOf m Y Ya s ω) ω,
        ucbLcbArmDag m Ya (decPhaseStartOf m Y Ya s ω) ω) ∈
      admissiblePartialRanks (trueUserRank μ hnt) (trueArmRank γ hnt)) :
    decPhaseSuccess m Y Ya s ω = true := by
  rcases isAdmissiblePartialRank_iff.mp (mem_admissiblePartialRanks_iff.mp hadm) with
    ⟨hP, _, hne⟩
  rw [decPhaseSuccess_apply]
  exact (alg34_nonempty_superStable_phase_outcome hP hNK hne).1

private theorem mem_trueStableMatchings_of_goodEvent_of_decPhaseSuccess {Ω : Type*} {N K : ℕ}
    {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} (hnt : HasNoTies μ γ)
    {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    {r : ℕ} {ω : Ω} (hω : ω ∈ goodEvent m Y Ya μ γ r)
    (hsuc : alg34PhaseSuccess (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω) = true)
    {M : Fin N ≃. Fin K}
    (hM : alg34PhaseMatch? (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω) = some M) :
    M ∈ trueStableMatchings μ γ hnt :=
  mem_trueStableMatchings_of_goodEvent_of_extendedGS_eq_some hnt hω
    ((alg34PhaseMatch?_eq_extendedGS_of_success hsuc).symm.trans hM)

private theorem decGoodExploreCard_le {Ω : Type*} {N K : ℕ} [NeZero K]
    (hN : 1 ≤ N) (hNK : N ≤ K) (hK : 2 ≤ K) {μ : Fin N → Fin K → ℝ}
    {γ : Fin K → Fin N → ℝ} (hnt : HasNoTies μ γ) {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    (hm : IsDecentralizedExec hNK m Y Ya) {T : ℕ} {ω : Ω} (Pgood : Fin T → Prop)
    [DecidablePred Pgood]
    (hexp : ∀ t : Fin T, Pgood t →
      decPhaseExplore m Y Ya (adaptivePhaseIndex (decPhaseLenOf m Y Ya) t.1 ω) ω = true)
    (hgood : ∀ t : Fin T, Pgood t → ∀ s',
      adaptivePhaseIndex (decPhaseLenOf m Y Ya) t.1 ω = s' + 1 →
      ω ∈ goodEvent m Y Ya μ γ (decPhaseStartOf m Y Ya s' ω)) :
    ((Finset.univ.filter Pgood).card : ℝ) ≤
      2 * ((N : ℝ) ^ 2 + 1) + (K : ℝ) +
        96 * (K : ℝ) * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 := by
  let A : Finset (Fin T) := Finset.univ.filter Pgood
  let B₀ : ℝ := (K : ℝ) + 96 * (K : ℝ) * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2
  have hlogT_nonneg : 0 ≤ Real.log (T : ℝ) := by
    rcases eq_or_ne T 0 with rfl | hT0
    · simp
    · exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hT0))
  have hB₀_nonneg : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  by_cases hA : A.Nonempty
  · let t₀ := A.max' hA
    have ht₀_mem : t₀ ∈ A := Finset.max'_mem A hA
    have ht₀_P : Pgood t₀ := (Finset.mem_filter.mp ht₀_mem).2
    have hlen_pos : ∀ u ω', 1 ≤ decPhaseLenOf m Y Ya u ω' := fun u ω' ↦
      (decPhaseLenOf_bounds m Y Ya u ω').1
    have hA_le_two_phases : ∀ {k : ℕ}, (∀ t ∈ A, t.1 < k) → A.card ≤ k := fun {k} hk ↦ by
      have hsub : A.image Fin.val ⊆ Finset.range k := fun r hr ↦ by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
        exact Finset.mem_range.mpr (hk t ht)
      calc A.card = (A.image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range k).card := Finset.card_le_card hsub
        _ = k := Finset.card_range k
    cases hs₀ : adaptivePhaseIndex (decPhaseLenOf m Y Ya) t₀.1 ω with
    | zero =>
      have ht₀_lt : t₀.1 < N ^ 2 + 1 := by
        have hlt := lt_adaptivePhaseStart_adaptivePhaseIndex_succ hlen_pos t₀.1 ω
        rw [hs₀, zero_add, adaptivePhaseStart_succ, adaptivePhaseStart_zero, zero_add] at hlt
        exact hlt.trans_le (decPhaseLenOf_bounds m Y Ya 0 ω).2
      have hcard_le : A.card ≤ 2 * (N ^ 2 + 1) := hA_le_two_phases fun t ht ↦
        lt_of_le_of_lt (Finset.le_max' A t ht) (by omega)
      calc ((Finset.univ.filter Pgood).card : ℝ)
          = (A.card : ℝ) := rfl
        _ ≤ (2 * (N ^ 2 + 1) : ℕ) := by exact_mod_cast hcard_le
        _ ≤ 2 * ((N : ℝ) ^ 2 + 1) + B₀ := by push_cast; linarith
        _ = _ := by dsimp only [B₀]; ring
    | succ s₀ =>
      cases s₀ with
      | zero =>
        have ht₀_lt : t₀.1 < 2 * (N ^ 2 + 1) := by
          have hlt := lt_adaptivePhaseStart_adaptivePhaseIndex_succ hlen_pos t₀.1 ω
          rw [hs₀, adaptivePhaseStart_succ, adaptivePhaseStart_succ, adaptivePhaseStart_zero,
            zero_add] at hlt
          have h0 := (decPhaseLenOf_bounds m Y Ya 0 ω).2
          have h1 := (decPhaseLenOf_bounds m Y Ya 1 ω).2
          omega
        have hcard_le : A.card ≤ 2 * (N ^ 2 + 1) := hA_le_two_phases fun t ht ↦
          lt_of_le_of_lt (Finset.le_max' A t ht) ht₀_lt
        calc ((Finset.univ.filter Pgood).card : ℝ)
            = (A.card : ℝ) := rfl
          _ ≤ (2 * (N ^ 2 + 1) : ℕ) := by exact_mod_cast hcard_le
          _ ≤ 2 * ((N : ℝ) ^ 2 + 1) + B₀ := by push_cast; linarith
          _ = _ := by dsimp only [B₀]; ring
      | succ s' =>
        let r₁ := decPhaseStartOf m Y Ya (s' + 1) ω
        have hr₁_lt : r₁ < t₀.1 := by
          dsimp only [r₁]; rw [← adaptivePhaseStart_decPhaseLenOf]
          exact adaptivePhaseStart_pred_lt hlen_pos hs₀
        have hr₁_lt_T : r₁ < T := hr₁_lt.trans t₀.2
        have hgood_r₁ : ω ∈ goodEvent m Y Ya μ γ r₁ := hgood t₀ ht₀_P (s' + 1) hs₀
        have hexp_t₀ := hexp t₀ ht₀_P
        rw [hs₀, decPhaseExplore_succ] at hexp_t₀
        have hsuc_false : decPhaseSuccess m Y Ya (s' + 1) ω = false := by
          simpa using hexp_t₀
        have hcnt_le : (decExploreCount m Y Ya r₁ ω : ℝ) + 1 ≤ B₀ := by
          by_contra hgt; push Not at hgt
          have hadm := lemm_admissible_of_isDecentralizedExec hN hNK hK hnt hm hr₁_lt_T hgood_r₁ hgt
          have hsuc_true := decPhaseSuccess_of_admissible hNK hadm
          rw [hsuc_false] at hsuc_true; cases hsuc_true
        let A_lt := A.filter fun t : Fin T ↦ t.1 < r₁
        let A_ge := A.filter fun t : Fin T ↦ ¬ t.1 < r₁
        have hA_lt_le : A_lt.card ≤ decExploreCount m Y Ya r₁ ω := by
          have hsub : A_lt.image Fin.val ⊆ (Finset.range r₁).filter fun k ↦
              decPhaseExplore m Y Ya (adaptivePhaseIndex (decPhaseLenOf m Y Ya) k ω) ω = true := by
            intro k hk
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
            obtain ⟨htA, htr⟩ := Finset.mem_filter.mp ht
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr htr, hexp t (Finset.mem_filter.mp htA).2⟩
          calc A_lt.card = (A_lt.image Fin.val).card :=
                (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ ≤ ((Finset.range r₁).filter fun k ↦ decPhaseExplore m Y Ya
                  (adaptivePhaseIndex (decPhaseLenOf m Y Ya) k ω) ω = true).card :=
                Finset.card_le_card hsub
            _ = decExploreCount m Y Ya r₁ ω := by rw [decExploreCount_apply, Finset.card_filter]
        have hA_ge_le : A_ge.card ≤ 2 * (N ^ 2 + 1) := by
          have hsub : A_ge.image Fin.val ⊆ Finset.Ico r₁ (decPhaseStartOf m Y Ya (s' + 3) ω) := by
            intro k hk
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
            obtain ⟨htA, htr⟩ := Finset.mem_filter.mp ht
            have ht_le : t.1 ≤ t₀.1 := Finset.le_max' A t htA
            have ht₀_lt : t₀.1 < decPhaseStartOf m Y Ya (s' + 3) ω := by
              rw [← adaptivePhaseStart_decPhaseLenOf]
              have h := lt_adaptivePhaseStart_adaptivePhaseIndex_succ hlen_pos t₀.1 ω
              rwa [hs₀] at h
            exact Finset.mem_Ico.mpr ⟨not_lt.mp htr, ht_le.trans_lt ht₀_lt⟩
          calc A_ge.card = (A_ge.image Fin.val).card :=
                (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ ≤ (Finset.Ico r₁ (decPhaseStartOf m Y Ya (s' + 3) ω)).card := Finset.card_le_card hsub
            _ = decPhaseStartOf m Y Ya (s' + 3) ω - r₁ := Nat.card_Ico _ _
            _ = decPhaseLenOf m Y Ya (s' + 1) ω + decPhaseLenOf m Y Ya (s' + 2) ω := by
                dsimp only [r₁]
                rw [show s' + 3 = (s' + 2) + 1 by ring, decPhaseStartOf_succ, ← decPhaseLenOf_apply,
                  decPhaseStartOf_succ, ← decPhaseLenOf_apply]
                omega
            _ ≤ 2 * (N ^ 2 + 1) := by
                have h1 := (decPhaseLenOf_bounds m Y Ya (s' + 1) ω).2
                have h2 := (decPhaseLenOf_bounds m Y Ya (s' + 2) ω).2
                omega
        have hsum_card : A.card = A_lt.card + A_ge.card :=
          (Finset.card_filter_add_card_filter_not (s := A) (p := fun t : Fin T ↦ t.1 < r₁)).symm
        have hA_nat : A.card ≤ decExploreCount m Y Ya r₁ ω + 2 * (N ^ 2 + 1) := by omega
        calc ((Finset.univ.filter Pgood).card : ℝ)
            = (A.card : ℝ) := rfl
          _ ≤ (decExploreCount m Y Ya r₁ ω : ℝ) + (2 * (N ^ 2 + 1) : ℕ) := by
              exact_mod_cast hA_nat
          _ ≤ 2 * ((N : ℝ) ^ 2 + 1) + B₀ := by push_cast; linarith
          _ = _ := by dsimp only [B₀]; ring
  · change (A.card : ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty, Nat.cast_zero]
    dsimp only [B₀] at hB₀_nonneg
    linarith [show (0 : ℝ) ≤ 2 * ((N : ℝ) ^ 2 + 1) by positivity]

/-- Pathwise two-phase exploration bound for Algorithms 3 & 4 (`IsDecentralizedExec`) on
`goodEvent`: `decExploreCount m Y Ya T ω ≤ 2 * (N^2 + 1) + K + 96 * K * log T / Δ_A^2`. -/
theorem decExploreCount_le_of_goodEvent {Ω : Type*} {N K : ℕ} [NeZero K]
    (hN : 1 ≤ N) (hNK : N ≤ K) (hK : 2 ≤ K) {μ : Fin N → Fin K → ℝ}
    {γ : Fin K → Fin N → ℝ} (hnt : HasNoTies μ γ) {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    (hm : IsDecentralizedExec hNK m Y Ya) {T : ℕ} {ω : Ω}
    (hgood : ∀ r < T, ω ∈ goodEvent m Y Ya μ γ r) :
    (decExploreCount m Y Ya T ω : ℝ) ≤
      2 * ((N : ℝ) ^ 2 + 1) + (K : ℝ) +
        96 * (K : ℝ) * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 := by
  let Pgood : Fin T → Prop := fun t ↦
    decPhaseExplore m Y Ya (adaptivePhaseIndex (decPhaseLenOf m Y Ya) t.1 ω) ω = true
  have hcnt : decExploreCount m Y Ya T ω = (Finset.univ.filter Pgood).card := by
    rw [decExploreCount_apply, Finset.card_filter,
      ← Fin.sum_univ_eq_sum_range (fun k ↦
        if decPhaseExplore m Y Ya (adaptivePhaseIndex (decPhaseLenOf m Y Ya) k ω) ω
        then 1 else 0) T]
  rw [hcnt]
  refine decGoodExploreCard_le hN hNK hK hnt hm Pgood (fun _ ht ↦ ht) fun t _ s' hs ↦ ?_
  have hlt : decPhaseStartOf m Y Ya s' ω < t.1 := by
    rw [← adaptivePhaseStart_decPhaseLenOf]
    exact adaptivePhaseStart_pred_lt (fun u ω' ↦ (decPhaseLenOf_bounds m Y Ya u ω').1) hs
  exact hgood _ (hlt.trans t.2)

/-- Phase-charging bound for Algorithms 3 & 4: every round `t < T` in phase `s' + 1` whose
predecessor phase start `decPhaseStartOf m Y Ya s' ω` lies outside `goodEvent` maps to a bad
`goodEvent` round `u < T` with fiber size at most `N^2 + 1` (`appendix_upper.tex:134–138`). -/
theorem decBadCard_le {Ω : Type*} {N K : ℕ}
    (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ)
    (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ) (T : ℕ) (ω : Ω) :
    let B : Finset (Fin T) := by
      classical
      exact Finset.univ.filter fun t ↦ ∃ s',
        adaptivePhaseIndex (decPhaseLenOf m Y Ya) t.1 ω = s' + 1 ∧
        ω ∉ goodEvent m Y Ya μ γ (decPhaseStartOf m Y Ya s' ω)
    let G : Finset (Fin T) := by
      classical
      exact Finset.univ.filter fun u ↦ ω ∉ goodEvent m Y Ya μ γ u.1
    B.card ≤ (N ^ 2 + 1) * G.card := by
  classical
  intro B G
  have hlen : ∀ u ω', 1 ≤ decPhaseLenOf m Y Ya u ω' := fun u ω' ↦
    (decPhaseLenOf_bounds m Y Ya u ω').1
  let f : Fin T → Fin T := fun t ↦
    match h : adaptivePhaseIndex (decPhaseLenOf m Y Ya) t.1 ω with
    | 0 => t
    | s' + 1 => ⟨decPhaseStartOf m Y Ya s' ω,
        ((by rw [← adaptivePhaseStart_decPhaseLenOf]
             exact adaptivePhaseStart_pred_lt hlen h :
            decPhaseStartOf m Y Ya s' ω < t.1)).trans t.2⟩
  have hf_val : ∀ (t : Fin T) (s' : ℕ),
      adaptivePhaseIndex (decPhaseLenOf m Y Ya) t.1 ω = s' + 1 →
      (f t).1 = decPhaseStartOf m Y Ya s' ω := fun t s' hs' ↦ by
    dsimp only [f]
    split
    · rename_i h0; omega
    · rename_i s'' hs''; obtain rfl : s'' = s' := (by omega); rfl
  have hmaps : ∀ t ∈ B, f t ∈ G := fun t ht ↦ by
    obtain ⟨s', hs', hnot⟩ := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rwa [hf_val t s' hs']
  have hfiber : ∀ u ∈ G, (B.filter fun t ↦ f t = u).card ≤ N ^ 2 + 1 := fun u _ ↦ by
    by_cases hne : (B.filter fun t ↦ f t = u).Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      obtain ⟨ht₀B, ht₀f⟩ := Finset.mem_filter.mp ht₀
      obtain ⟨s₀, hs₀, -⟩ := (Finset.mem_filter.mp ht₀B).2
      have hu_eq : u.1 = decPhaseStartOf m Y Ya s₀ ω := by
        rw [← ht₀f, hf_val t₀ s₀ hs₀]
      have hsub : (B.filter fun t ↦ f t = u).image Fin.val ⊆
          Finset.Ico (decPhaseStartOf m Y Ya (s₀ + 1) ω)
            (decPhaseStartOf m Y Ya (s₀ + 2) ω) := by
        intro r hr
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨htB, htf⟩ := Finset.mem_filter.mp ht
        obtain ⟨s', hs', -⟩ := (Finset.mem_filter.mp htB).2
        have hts' : decPhaseStartOf m Y Ya s' ω = decPhaseStartOf m Y Ya s₀ ω := by
          rw [← hu_eq, ← htf, hf_val t s' hs']
        have hs_eq : s' = s₀ := by
          rw [← adaptivePhaseStart_decPhaseLenOf, ← adaptivePhaseStart_decPhaseLenOf] at hts'
          exact StrictMono.injective (fun _ _ h ↦ adaptivePhaseStart_strictMono hlen h ω) hts'
        subst hs_eq
        refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
        · rw [← adaptivePhaseStart_decPhaseLenOf]
          have h := adaptivePhaseStart_adaptivePhaseIndex_le hlen t.1 ω
          rwa [hs'] at h
        · rw [← adaptivePhaseStart_decPhaseLenOf]
          have h := lt_adaptivePhaseStart_adaptivePhaseIndex_succ hlen t.1 ω
          rwa [hs'] at h
      calc (B.filter fun t ↦ f t = u).card
          = ((B.filter fun t ↦ f t = u).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.Ico (decPhaseStartOf m Y Ya (s₀ + 1) ω)
              (decPhaseStartOf m Y Ya (s₀ + 2) ω)).card := Finset.card_le_card hsub
        _ = decPhaseLenOf m Y Ya (s₀ + 1) ω := by
            rw [Nat.card_Ico, decPhaseStartOf_succ, ← decPhaseLenOf_apply]
            exact Nat.add_sub_cancel_left _ _
        _ ≤ N ^ 2 + 1 := (decPhaseLenOf_bounds m Y Ya (s₀ + 1) ω).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hle := Finset.card_le_mul_card_image_of_maps_to (s := B) (t := G) (f := f) (n := N ^ 2 + 1)
    hmaps hfiber
  linarith

/-- Binary stable regret sum bound for Algorithms 3 & 4 (`IsDecentralizedExec`,
`decentralized.tex:22–23`, `appendix_upper.tex:127–143`). -/
theorem decBinaryStableRegretSum_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {N K : ℕ} (hN : 1 ≤ N) (hNK : N ≤ K) (hK : 2 ≤ K) [NeZero K]
    {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} (hnt : HasNoTies μ γ)
    {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    (hbandit : IsTwoSidedSubGaussianBandit ℱ P μ γ m Y Ya)
    (hm : IsDecentralizedExec hNK m Y Ya) (T : ℕ) :
    ∑ t : Fin T, P.real {ω | m t.1 ω ∉ trueStableMatchings μ γ hnt} ≤
      2 * ((N : ℝ) ^ 2 + 1) + (K : ℝ) +
        2 * Real.pi ^ 2 * (N : ℝ) * (K : ℝ) * ((N : ℝ) ^ 2 + 1) / 3 +
        96 * (K : ℝ) * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 := by
  have hb := isTwoSidedSubGaussianBandit_iff.mp hbandit
  have hm_meas : ∀ (t : Fin T), MeasurableSet {ω | m t.1 ω ∉ trueStableMatchings μ γ hnt} := by
    intro t
    have hfin : Finite (Fin N ≃. Fin K) :=
      Finite.of_injective (fun M : Fin N ≃. Fin K ↦ (M : Fin N → Option (Fin K)))
        fun _ _ h ↦ PEquiv.ext (congrFun h)
    have hset : {ω | m t.1 ω ∉ trueStableMatchings μ γ hnt} =
        ⋃ (M : Fin N ≃. Fin K) (_ : M ∉ trueStableMatchings μ γ hnt), {ω | m t.1 ω = M} := by
      ext ω; simp
    rw [hset]
    exact MeasurableSet.iUnion fun M ↦ MeasurableSet.iUnion fun _ ↦ ℱ.le t.1 _ (hb.1 t.1 M)
  let B₁ : ℝ := 2 * ((N : ℝ) ^ 2 + 1) + (K : ℝ) +
    96 * (K : ℝ) * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2
  let lhsFn : Ω → ℝ := fun ω ↦
    ∑ t : Fin T, ({ω' | m t.1 ω' ∉ trueStableMatchings μ γ hnt}).indicator (fun _ ↦ (1 : ℝ)) ω
  let rhsFn : Ω → ℝ := fun ω ↦ B₁ + ((N : ℝ) ^ 2 + 1) *
    ∑ u : Fin T, ((goodEvent m Y Ya μ γ u.1)ᶜ).indicator (fun _ ↦ (1 : ℝ)) ω
  have hpt : ∀ ω : Ω, lhsFn ω ≤ rhsFn ω := fun ω ↦ by
    classical
    let E : Finset (Fin T) := Finset.univ.filter fun t ↦ m t.1 ω ∉ trueStableMatchings μ γ hnt
    let Pgood : Fin T → Prop := fun t ↦
      match adaptivePhaseIndex (decPhaseLenOf m Y Ya) t.1 ω with
      | 0 => True
      | s' + 1 => ω ∈ goodEvent m Y Ya μ γ (decPhaseStartOf m Y Ya s' ω) ∧
          decPhaseSuccess m Y Ya s' ω = false
    let A : Finset (Fin T) := Finset.univ.filter Pgood
    let B : Finset (Fin T) := Finset.univ.filter fun t ↦
      ∃ s', adaptivePhaseIndex (decPhaseLenOf m Y Ya) t.1 ω = s' + 1 ∧
        ω ∉ goodEvent m Y Ya μ γ (decPhaseStartOf m Y Ya s' ω)
    let G : Finset (Fin T) := Finset.univ.filter fun u ↦ ω ∉ goodEvent m Y Ya μ γ u.1
    have hsub : E ⊆ A ∪ B := fun t ht ↦ by
      have hnot : m t.1 ω ∉ trueStableMatchings μ γ hnt := (Finset.mem_filter.mp ht).2
      rw [Finset.mem_union]
      cases hs : adaptivePhaseIndex (decPhaseLenOf m Y Ya) t.1 ω with
      | zero => exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Pgood, hs]⟩)
      | succ s' =>
        by_cases hg : ω ∈ goodEvent m Y Ya μ γ (decPhaseStartOf m Y Ya s' ω)
        · left; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only [Pgood]; rw [hs]; refine ⟨hg, ?_⟩
          cases hsuc : decPhaseSuccess m Y Ya s' ω with
          | false => rfl
          | true =>
            have hmt := (isDecentralizedExec_iff.mp hm) t.1 ω
            rw [hs] at hmt; dsimp only at hmt
            have hsuc' : alg34PhaseSuccess (ucbLcbUserDag m Y (decPhaseStartOf m Y Ya s' ω) ω)
                (ucbLcbArmDag m Ya (decPhaseStartOf m Y Ya s' ω) ω) = true := by
              rwa [← decPhaseSuccess_apply]
            have hisSome : (alg34PhaseMatch? (ucbLcbUserDag m Y (decPhaseStartOf m Y Ya s' ω) ω)
                (ucbLcbArmDag m Ya (decPhaseStartOf m Y Ya s' ω) ω)).isSome = true := by
              rw [alg34PhaseMatch?_isSome_eq_success, hsuc']
            obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp hisSome
            rw [hsuc', hM] at hmt; dsimp only at hmt
            exact absurd (hmt ▸ mem_trueStableMatchings_of_goodEvent_of_decPhaseSuccess
              hnt hg hsuc' hM) hnot
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s', hs, hg⟩)
    have hA_le : (A.card : ℝ) ≤ B₁ := by
      refine decGoodExploreCard_le hN hNK hK hnt hm (ω := ω) Pgood
        (fun t ht ↦ ?_) (fun t ht s' hs ↦ ?_)
      · dsimp only [Pgood] at ht
        cases hs : adaptivePhaseIndex (decPhaseLenOf m Y Ya) t.1 ω with
        | zero => simp
        | succ s' =>
          rw [hs] at ht; dsimp only at ht
          simp only [decPhaseExplore_succ, ht.2]; rfl
      · dsimp only [Pgood] at ht; rw [hs] at ht; exact ht.1
    have hB_le : (B.card : ℝ) ≤ ((N : ℝ) ^ 2 + 1) * (G.card : ℝ) := by
      exact_mod_cast decBadCard_le m Y Ya μ γ T ω
    have hE_eq : lhsFn ω = (E.card : ℝ) := by
      dsimp only [lhsFn, E]; rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by
        by_cases ht : m t.1 ω ∉ trueStableMatchings μ γ hnt
        · rw [Set.indicator_of_mem ht, ite_eq_left ht, Nat.cast_one]
        · rw [Set.indicator_of_notMem ht, ite_eq_right ht, Nat.cast_zero]
    have hG_eq : ∑ u : Fin T, ((goodEvent m Y Ya μ γ u.1)ᶜ).indicator (fun _ ↦ (1 : ℝ)) ω =
        (G.card : ℝ) := by
      dsimp only [G]; rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by
        by_cases hu : ω ∈ goodEvent m Y Ya μ γ u.1 <;> simp [hu]
    have hcard_union : (E.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
    dsimp only [rhsFn]; rw [hE_eq, hG_eq]; linarith
  have hint_lhs : Integrable lhsFn P :=
    integrable_finsetSum Finset.univ fun t _ ↦ (integrable_const (1 : ℝ)).indicator (hm_meas t)
  have hint_bad : ∀ u : Fin T,
      Integrable (((goodEvent m Y Ya μ γ u.1)ᶜ).indicator (fun _ ↦ (1 : ℝ))) P :=
    fun u ↦ (integrable_const (1 : ℝ)).indicator (measurableSet_goodEvent hbandit u.1).compl
  have hint_rhs : Integrable rhsFn P :=
    (integrable_const B₁).add ((integrable_finsetSum Finset.univ fun u _ ↦ hint_bad u).const_mul _)
  have hint_mono := integral_mono hint_lhs hint_rhs hpt
  have hlhs_int : ∫ ω, lhsFn ω ∂P =
      ∑ t : Fin T, P.real {ω | m t.1 ω ∉ trueStableMatchings μ γ hnt} := by
    dsimp only [lhsFn]
    rw [integral_finsetSum Finset.univ fun t _ ↦ (integrable_const (1 : ℝ)).indicator (hm_meas t)]
    exact Finset.sum_congr rfl fun t _ ↦ integral_indicator_one (hm_meas t)
  have hrhs_int : ∫ ω, rhsFn ω ∂P =
      B₁ + ((N : ℝ) ^ 2 + 1) * ∑ u : Fin T, P.real (goodEvent m Y Ya μ γ u.1)ᶜ := by
    dsimp only [rhsFn]
    rw [integral_add (integrable_const B₁)
      ((integrable_finsetSum Finset.univ fun u _ ↦ hint_bad u).const_mul _),
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul, integral_finsetSum Finset.univ fun u _ ↦ hint_bad u]
    congr 2; exact Finset.sum_congr rfl fun u _ ↦
      integral_indicator_one (measurableSet_goodEvent hbandit u.1).compl
  have hbad_sum : ∑ u : Fin T, P.real (goodEvent m Y Ya μ γ u.1)ᶜ ≤
      (N : ℝ) * (K : ℝ) * Real.pi ^ 2 / 3 := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ P.real (goodEvent m Y Ya μ γ r)ᶜ) T]
    exact sum_lemm_bad_event_prob_le hbandit T
  rw [hlhs_int, hrhs_int] at hint_mono
  have hmul : ((N : ℝ) ^ 2 + 1) * ∑ u : Fin T, P.real (goodEvent m Y Ya μ γ u.1)ᶜ ≤
      2 * Real.pi ^ 2 * (N : ℝ) * (K : ℝ) * ((N : ℝ) ^ 2 + 1) / 3 := by
    have h1 := (mul_le_mul_of_nonneg_left hbad_sum (by positivity)).trans_eq (by ring :
      ((N : ℝ) ^ 2 + 1) * ((N : ℝ) * (K : ℝ) * Real.pi ^ 2 / 3) =
        Real.pi ^ 2 * (N : ℝ) * (K : ℝ) * ((N : ℝ) ^ 2 + 1) / 3)
    have hnn : 0 ≤ Real.pi ^ 2 * (N : ℝ) * (K : ℝ) * ((N : ℝ) ^ 2 + 1) / 3 := by positivity
    linarith
  dsimp only [B₁] at hint_mono; linarith

/-- **Theorem 4.1 (`\label{thm:decentralized_main}`, `decentralized.tex:17–25`,
`appendix_upper.tex:127–145`)**: under any two-sided conditional `1`-sub-Gaussian matching bandit
model `(ℱ, P, μ, γ)` with no ties (`1 ≤ N ≤ K`, `2 ≤ K`) and any faithful decentralized
Algorithms 3 & 4 execution `IsDecentralizedExec hNK m Y Ya`, for every horizon `T : ℕ`:
1. normalized user pessimal regret `E[R_{u, i}(T)] / (μ_{i, pess} - μ_{i, min}) ≤ E[R_{0/1}(T)]`;
2. normalized arm pessimal regret `E[R_{a, j}(T)] / (γ_{j, pess} - γ_{j, min}) ≤ E[R_{0/1}(T)]`;
3. direct `[0, 1]` user pessimal regret `E[R_{u, i}(T)] ≤ E[R_{0/1}(T)]`;
4. direct `[0, 1]` arm pessimal regret `E[R_{a, j}(T)] ≤ E[R_{0/1}(T)]`;
5. `E[R_{0/1}(T)] ≤ 2 * (N^2 + 1) + K + 2 * π^2 * N * K * (N^2 + 1) / 3 + 96 * K * log T / Δ_A^2`.
-/
theorem thm_decentralized_main {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {N K : ℕ} (hN : 1 ≤ N) (hNK : N ≤ K) (hK : 2 ≤ K) [NeZero K]
    {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} (hnt : HasNoTies μ γ)
    {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    (hbandit : IsTwoSidedSubGaussianBandit ℱ P μ γ m Y Ya)
    (hm : IsDecentralizedExec hNK m Y Ya) (T : ℕ) :
    (∀ i : Fin N, userMinReward μ i < userPessimalReward μ γ hnt i →
      expectedUserRegret P μ γ hnt T (fun t : Fin T ↦ m t.1) i /
          (userPessimalReward μ γ hnt i - userMinReward μ i) ≤
        expectedBinaryStableRegret P μ γ hnt T (fun t : Fin T ↦ m t.1)) ∧
    (∀ j : Fin K, armMinReward γ j < armPessimalReward μ γ hnt j →
      expectedArmRegret P μ γ hnt T (fun t : Fin T ↦ m t.1) j /
          (armPessimalReward μ γ hnt j - armMinReward γ j) ≤
        expectedBinaryStableRegret P μ γ hnt T (fun t : Fin T ↦ m t.1)) ∧
    (∀ i : Fin N, (∀ j : Fin K, μ i j ∈ Set.Icc (0 : ℝ) 1) →
      expectedUserRegret P μ γ hnt T (fun t : Fin T ↦ m t.1) i ≤
        expectedBinaryStableRegret P μ γ hnt T (fun t : Fin T ↦ m t.1)) ∧
    (∀ j : Fin K, (∀ i : Fin N, γ j i ∈ Set.Icc (0 : ℝ) 1) →
      expectedArmRegret P μ γ hnt T (fun t : Fin T ↦ m t.1) j ≤
        expectedBinaryStableRegret P μ γ hnt T (fun t : Fin T ↦ m t.1)) ∧
    expectedBinaryStableRegret P μ γ hnt T (fun t : Fin T ↦ m t.1) ≤
      2 * ((N : ℝ) ^ 2 + 1) + (K : ℝ) +
        2 * Real.pi ^ 2 * (N : ℝ) * (K : ℝ) * ((N : ℝ) ^ 2 + 1) / 3 +
        96 * (K : ℝ) * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 := by
  have hb := isTwoSidedSubGaussianBandit_iff.mp hbandit
  have hm_meas : ∀ (t : Fin T) (M : Fin N ≃. Fin K), MeasurableSet {ω | m t.1 ω = M} :=
    fun t M ↦ ℱ.le t.1 _ (hb.1 t.1 M)
  refine ⟨fun i hi ↦ expectedUserRegret_div_le_binaryRegret P μ γ hnt T _ hm_meas hi,
    fun j hj ↦ expectedArmRegret_div_le_binaryRegret P μ γ hnt T _ hm_meas hj,
    fun i hi ↦ expectedUserRegret_le_binaryRegret_of_Icc P μ γ hnt T _ hm_meas hi,
    fun j hj ↦ expectedArmRegret_le_binaryRegret_of_Icc P μ γ hnt T _ hm_meas hj, ?_⟩
  rw [expectedBinaryStableRegret_def]
  exact decBinaryStableRegretSum_le hN hNK hK hnt hbandit hm T

/-- Symmetric-market (`N = K`) specialization of `thm_decentralized_main`. -/
theorem thm_decentralized_main_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} (hN : 2 ≤ N) [NeZero N]
    {μ : Fin N → Fin N → ℝ} {γ : Fin N → Fin N → ℝ} (hnt : HasNoTies μ γ)
    {m : ℕ → Ω → (Fin N ≃. Fin N)} {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin N → Ω → ℝ}
    (hbandit : IsTwoSidedSubGaussianBandit ℱ P μ γ m Y Ya)
    (hm : IsDecentralizedExec le_rfl m Y Ya) (T : ℕ) :
    expectedBinaryStableRegret P μ γ hnt T (fun t : Fin T ↦ m t.1) ≤
      2 * ((N : ℝ) ^ 2 + 1) + (N : ℝ) +
        2 * Real.pi ^ 2 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 + 1) / 3 +
        96 * (N : ℝ) * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 := by
  have h := (thm_decentralized_main (Nat.one_le_of_lt hN) le_rfl hN hnt hbandit hm T).2.2.2.2
  exact h.trans_eq (by ring)

end DecentralizedUpperBound

section DecentralizedWitness

private noncomputable def decWitnessTuple {Ω : Type*} {N K : ℕ} [NeZero K] (hNK : N ≤ K)
    (uObs : ℕ → Fin N → Fin K → Ω → ℝ) (aObs : ℕ → Fin K → Fin N → Ω → ℝ)
    (r : ℕ) (ω : Ω) : (Fin N ≃. Fin K) × (Fin N → ℝ) × (Fin K → ℝ) :=
  let mPrev : ℕ → Ω → (Fin N ≃. Fin K) := fun k ω' ↦
    if _ : k < r then (decWitnessTuple hNK uObs aObs k ω').1 else exploreMatching N K hNK 0
  let YPrev : ℕ → Fin N → Ω → ℝ := fun k i ω' ↦
    if _ : k < r then (decWitnessTuple hNK uObs aObs k ω').2.1 i else 0
  let YaPrev : ℕ → Fin K → Ω → ℝ := fun k j ω' ↦
    if _ : k < r then (decWitnessTuple hNK uObs aObs k ω').2.2 j else 0
  let mr : Fin N ≃. Fin K :=
    match adaptivePhaseIndex (decPhaseLenOf mPrev YPrev YaPrev) r ω with
    | 0 => exploreMatching N K hNK (decExploreCount mPrev YPrev YaPrev r ω)
    | s' + 1 =>
      let Pu := ucbLcbUserDag mPrev YPrev (decPhaseStartOf mPrev YPrev YaPrev s' ω) ω
      let Pa := ucbLcbArmDag mPrev YaPrev (decPhaseStartOf mPrev YPrev YaPrev s' ω) ω
      match alg34PhaseSuccess Pu Pa, alg34PhaseMatch? Pu Pa with
      | true, some M => M
      | _, _ => exploreMatching N K hNK (decExploreCount mPrev YPrev YaPrev r ω)
  (mr,
   fun i ↦ match mr i with | none => 0 | some j => uObs r i j ω,
   fun j ↦ match mr.symm j with | none => 0 | some i => aObs r j i ω)
termination_by r

private theorem decWitnessTuple_exec_eqs {Ω : Type*} {N K : ℕ} [NeZero K] (hNK : N ≤ K)
    (uObs : ℕ → Fin N → Fin K → Ω → ℝ) (aObs : ℕ → Fin K → Fin N → Ω → ℝ) :
    IsDecentralizedExec hNK
      (fun r ω ↦ (decWitnessTuple hNK uObs aObs r ω).1)
      (fun r i ω ↦ (decWitnessTuple hNK uObs aObs r ω).2.1 i)
      (fun r j ω ↦ (decWitnessTuple hNK uObs aObs r ω).2.2 j) ∧
    (∀ r i ω, (decWitnessTuple hNK uObs aObs r ω).2.1 i =
      match (decWitnessTuple hNK uObs aObs r ω).1 i with
      | none => 0 | some j => uObs r i j ω) ∧
    (∀ r j ω, (decWitnessTuple hNK uObs aObs r ω).2.2 j =
      match (decWitnessTuple hNK uObs aObs r ω).1.symm j with
      | none => 0 | some i => aObs r j i ω) := by
  let m : ℕ → Ω → (Fin N ≃. Fin K) := fun r ω ↦ (decWitnessTuple hNK uObs aObs r ω).1
  let Y : ℕ → Fin N → Ω → ℝ := fun r i ω ↦ (decWitnessTuple hNK uObs aObs r ω).2.1 i
  let Ya : ℕ → Fin K → Ω → ℝ := fun r j ω ↦ (decWitnessTuple hNK uObs aObs r ω).2.2 j
  have hcon (r : ℕ) (ω : Ω) := decUcbLcb_congr_of_lt
    (m₁ := fun k ω' ↦ if _ : k < r then m k ω' else exploreMatching N K hNK 0) (m₂ := m)
    (Y₁ := fun k i ω' ↦ if _ : k < r then Y k i ω' else 0) (Y₂ := Y)
    (Ya₁ := fun k j ω' ↦ if _ : k < r then Ya k j ω' else 0) (Ya₂ := Ya)
    (r := r) (ω₁ := ω) (ω₂ := ω)
    (fun _ hk ↦ dite_eq_left hk) (fun _ hk _ ↦ dite_eq_left hk) (fun _ hk _ ↦ dite_eq_left hk)
  have hm_exec : IsDecentralizedExec hNK m Y Ya := isDecentralizedExec_iff.mpr fun r ω ↦ by
    obtain ⟨hud, had, hst, hpi, hexp⟩ := hcon r ω
    conv_lhs => dsimp only [m]; rw [decWitnessTuple]
    dsimp only; rw [hpi r le_rfl, hexp]
    cases hs : adaptivePhaseIndex (decPhaseLenOf m Y Ya) r ω with
    | zero => rfl
    | succ s' =>
      have hlt : decPhaseStartOf m Y Ya s' ω < r := by
        rw [← adaptivePhaseStart_decPhaseLenOf]
        exact adaptivePhaseStart_pred_lt (fun u ω' ↦ (decPhaseLenOf_bounds m Y Ya u ω').1) hs
      have heq := hst s' (Or.inr hlt.le)
      dsimp only [m, Y, Ya] at heq hud had ⊢
      rw [heq, hud _ hlt.le, had _ hlt.le]
      rfl
  have hObs : ∀ r ω,
      (∀ i, Y r i ω = match m r ω i with | none => 0 | some j => uObs r i j ω) ∧
      (∀ j, Ya r j ω = match (m r ω).symm j with | none => 0 | some i => aObs r j i ω) := by
    intro r ω
    have hY_eq : ∀ i, Y r i ω = match (decWitnessTuple hNK uObs aObs r ω).1 i with
        | none => 0 | some j => uObs r i j ω := fun i ↦ by
      dsimp only [Y]; conv_lhs => rw [decWitnessTuple]
      conv_rhs => rw [decWitnessTuple]
    have hYa_eq : ∀ j, Ya r j ω = match (decWitnessTuple hNK uObs aObs r ω).1.symm j with
        | none => 0 | some i => aObs r j i ω := fun j ↦ by
      dsimp only [Ya]; conv_lhs => rw [decWitnessTuple]
      conv_rhs => rw [decWitnessTuple]
    exact ⟨hY_eq, hYa_eq⟩
  exact ⟨hm_exec, fun r i ω ↦ (hObs r ω).1 i, fun r j ω ↦ (hObs r ω).2 j⟩

private noncomputable def decWitnessCoinPair : Measure (Bool × Bool) :=
  (4⁻¹ : ENNReal) • (Measure.dirac (true, true) + Measure.dirac (true, false) +
    Measure.dirac (false, true) + Measure.dirac (false, false))

private theorem decWitnessCoinPair_isProb : IsProbabilityMeasure decWitnessCoinPair := by
  refine ⟨?_⟩; dsimp only [decWitnessCoinPair]
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _)]
  norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem dec_cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have hunit : ∀ y : ℝ, |y| ≤ 1 → Real.cosh y ≤ Real.exp (y ^ 2 / 2) := fun y hy ↦ by
    have hb1 := (abs_sub_le_iff.mp (Real.exp_bound hy (n := 6) (by decide))).1
    have hb2 := (abs_sub_le_iff.mp
      (Real.exp_bound (x := -y) (by simpa [abs_neg] using hy) (n := 6) (by decide))).1
    have hs1 : ∑ m ∈ Finset.range 6, y ^ m / (m.factorial : ℝ) =
        1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    have hs2 : ∑ m ∈ Finset.range 6, (-y) ^ m / (m.factorial : ℝ) =
        1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 := by
      simp [Finset.sum_range_succ, Nat.factorial]; ring
    rw [hs1] at hb1; rw [hs2, abs_neg] at hb2; norm_num at hb1 hb2
    have hsq : |y| ^ 2 ≤ 1 := by nlinarith [abs_nonneg y]
    have hy6 : |y| ^ 6 ≤ y ^ 4 := by
      calc |y| ^ 6 = (|y| ^ 2) ^ 2 * |y| ^ 2 := by ring
        _ ≤ (|y| ^ 2) ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = y ^ 4 := by rw [mul_one, sq_abs]; ring
    have hpoly : 1 + y ^ 2 / 2 + y ^ 4 / 24 + |y| ^ 6 * ((7 : ℝ) / 4320) ≤
        ∑ i ∈ Finset.range 3, (y ^ 2 / 2) ^ i / (i.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial]
      nlinarith [hy6]
    have hexp := Real.sum_le_exp_of_nonneg (x := y ^ 2 / 2) (by positivity) 3
    rw [Real.cosh_eq]; linarith
  by_cases hx2 : |x| ≤ 2
  · have hhalf := hunit (x / 2) (by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith)
    have hdouble : Real.cosh x = 2 * Real.cosh (x / 2) ^ 2 - 1 := by
      have hc := Real.cosh_add (x / 2) (x / 2); have hs := Real.cosh_sq (x / 2)
      rw [show x / 2 + x / 2 = x by ring] at hc; linarith
    have hsq : Real.cosh (x / 2) ^ 2 ≤ Real.exp (x ^ 2 / 4) :=
      (pow_le_pow_left₀ (by rw [Real.cosh_eq]; positivity) hhalf 2).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have hexp2 : Real.exp (x ^ 2 / 2) = Real.exp (x ^ 2 / 4) * Real.exp (x ^ 2 / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [sq_nonneg (Real.exp (x ^ 2 / 4) - 1)]
  · push Not at hx2
    have habs : |x| ≤ x ^ 2 / 2 := by
      nlinarith [mul_nonneg (abs_nonneg x) (by linarith : 0 ≤ |x| - 2), sq_abs x]
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr ((le_abs_self x).trans habs),
      Real.exp_le_exp.mpr ((neg_le_abs x).trans habs)]

private noncomputable def decWitnessUserMean (i : Fin 2) (j : Fin 2) : ℝ :=
  if i = 0 then (if j = 0 then (11 : ℝ) / 2 else 0) else (if j = 1 then 10 else 0)

private def decWitnessArmMean (j : Fin 2) (i : Fin 2) : ℝ :=
  if j = i then 1 else 0

private theorem confRadius_two_one_bounds :
    (12 : ℝ) / 5 < confRadius 2 1 ∧ confRadius 2 1 < (14 : ℝ) / 5 := by
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog_gt : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; exact he1
  have hlog_lt : Real.log 3 < (5 : ℝ) / 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hpow : (3 : ℝ) ^ 4 < (Real.exp 1) ^ 5 := by
      have he2 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h1 : (2.71 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
        pow_lt_pow_left₀ he2 (by norm_num) (by decide)
      norm_num at h1 ⊢; linarith
    have h5 : (Real.exp ((5 : ℝ) / 4)) ^ 4 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    nlinarith [pow_lt_pow_left₀ (a := (3 : ℝ)) (b := Real.exp ((5 : ℝ) / 4)),
      Real.exp_pos ((5 : ℝ) / 4),
      show (3 : ℝ) < Real.exp ((5 : ℝ) / 4) by
        by_contra hle; push Not at hle
        have := pow_le_pow_left₀ (Real.exp_pos _).le hle 4; linarith]
  have hr : confRadius 2 1 = Real.sqrt (6 * Real.log 3) := by
    simp [confRadius_apply]; norm_num
  rw [hr]; constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

/-- Non-vacuity witness on `Fin 2 × Fin 2`: genuine stochastic two-sided `1`-sub-Gaussian matching
bandit with strict no-tie means `(μ, γ)` realizing `IsDecentralizedExec` whose Algorithms 3 & 4
phase duration `decPhaseLenOf m Y Ya` genuinely varies with the random sample `ω`
(`decPhaseLenOf m Y Ya 2 (true, true) = 1 ≠ 2 = decPhaseLenOf m Y Ya 2 (false, true)`). -/
theorem exists_decentralized_two_two_subGaussianBandit :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (μ : Fin 2 → Fin 2 → ℝ) (γ : Fin 2 → Fin 2 → ℝ)
      (m : ℕ → Ω → (Fin 2 ≃. Fin 2)) (Y : ℕ → Fin 2 → Ω → ℝ) (Ya : ℕ → Fin 2 → Ω → ℝ),
      IsProbabilityMeasure P ∧ HasNoTies μ γ ∧
        IsTwoSidedSubGaussianBandit ℱ P μ γ m Y Ya ∧
        IsDecentralizedExec (le_rfl : 2 ≤ 2) m Y Ya ∧
        ∃ s ω₁ ω₂, decPhaseLenOf m Y Ya s ω₁ ≠ decPhaseLenOf m Y Ya s ω₂ := by
  classical
  let Ω := Bool × Bool; let mΩ : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := decWitnessCoinPair
  have hP_prob : IsProbabilityMeasure P := decWitnessCoinPair_isProb
  let ℱseq : ℕ → MeasurableSpace Ω := fun r ↦ if r = 0 then ⊥ else mΩ
  let ℱ : Filtration ℕ mΩ := ⟨ℱseq, fun r₁ r₂ hr ↦ by
      dsimp only [ℱseq]; split_ifs with h1 h2 h2 <;> first | exact le_rfl | exact bot_le | omega,
    fun r ↦ by dsimp only [ℱseq]; split_ifs <;> [exact bot_le; exact le_rfl]⟩
  let uObs : ℕ → Fin 2 → Fin 2 → Ω → ℝ := fun r i j ω ↦
    decWitnessUserMean i j + if r = 0 then (if ω.1 then 1 else -1) else 0
  let aObs : ℕ → Fin 2 → Fin 2 → Ω → ℝ := fun r j i ω ↦
    decWitnessArmMean j i + if r = 0 then (if ω.2 then 1 else -1) else 0
  let m : ℕ → Ω → (Fin 2 ≃. Fin 2) := fun r ω ↦ (decWitnessTuple le_rfl uObs aObs r ω).1
  let Y : ℕ → Fin 2 → Ω → ℝ := fun r i ω ↦ (decWitnessTuple le_rfl uObs aObs r ω).2.1 i
  let Ya : ℕ → Fin 2 → Ω → ℝ := fun r j ω ↦ (decWitnessTuple le_rfl uObs aObs r ω).2.2 j
  obtain ⟨hm_exec, hY_eq, hYa_eq⟩ := decWitnessTuple_exec_eqs le_rfl uObs aObs
  have hm_zero : ∀ ω : Ω, m 0 ω = exploreMatching 2 2 le_rfl 0 := fun ω ↦ by
    have h := (isDecentralizedExec_iff.mp hm_exec) 0 ω
    rwa [adaptivePhaseIndex_zero, decExploreCount_zero] at h
  have hnt : HasNoTies decWitnessUserMean decWitnessArmMean := by
    rw [hasNoTies_iff]; refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_⟩
    · fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
        first | rfl | (dsimp only [decWitnessUserMean] at h; norm_num at h)
    · fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;>
        first | rfl | (dsimp only [decWitnessArmMean] at h; norm_num at h)
  have hm_meas : ∀ (r : ℕ) (M : Fin 2 ≃. Fin 2), MeasurableSet[ℱ r] {ω | m r ω = M} := by
    intro r M; rcases eq_or_ne r 0 with rfl | hr0
    · by_cases hM : exploreMatching 2 2 le_rfl 0 = M
      · rw [show {ω | m 0 ω = M} = Set.univ from
          Set.eq_univ_iff_forall.mpr fun ω ↦ (hm_zero ω).trans hM]
        exact @MeasurableSet.univ Ω (ℱ 0)
      · rw [show {ω | m 0 ω = M} = ∅ from
          Set.eq_empty_iff_forall_notMem.mpr fun ω h ↦ hM ((hm_zero ω).symm.trans h)]
        exact @MeasurableSet.empty Ω (ℱ 0)
    · exact (by dsimp only [ℱ, ℱseq]; rw [ite_eq_right hr0] : mΩ ≤ ℱ r) _ MeasurableSet.of_discrete
  have hFr_succ : ∀ r, mΩ ≤ ℱ (r + 1) := fun r ↦ by
    dsimp only [ℱ, ℱseq]; rw [ite_eq_right (Nat.succ_ne_zero r)]
  have hcond_proj : ∀ (proj : Ω → Bool), (proj = Prod.fst ∨ proj = Prod.snd) → ∀ lam : ℝ,
      P[fun ω ↦ Real.exp (lam * if proj ω then 1 else -1) | ℱ 0] ≤ᵐ[P]
        fun _ ↦ Real.exp (lam ^ 2 / 2) := fun proj hp lam ↦ by
    have hbot : ℱ 0 = ⊥ := rfl; rw [hbot, condExp_bot (μ := P)]
    have hc := dec_cosh_le_exp_half_sq lam; rw [Real.cosh_eq] at hc
    have hint_coin : ∀ f : Ω → ℝ, ∫ ω, f ω ∂decWitnessCoinPair =
        (f (true, true) + f (true, false) + f (false, true) + f (false, false)) / 4 := fun f ↦ by
      have hadd : ∀ (μ ν : Measure Ω), [IsFiniteMeasure μ] → [IsFiniteMeasure ν] →
          ∫ ω, f ω ∂(μ + ν) = ∫ ω, f ω ∂μ + ∫ ω, f ω ∂ν :=
        fun _ _ _ _ ↦ integral_add_measure Integrable.of_finite Integrable.of_finite
      dsimp only [decWitnessCoinPair]
      rw [integral_smul_measure, hadd, hadd, hadd, integral_dirac, integral_dirac,
        integral_dirac, integral_dirac]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; ring
    refine Filter.Eventually.of_forall fun _ ↦ ?_
    rw [show P = decWitnessCoinPair from rfl, hint_coin]
    rcases hp with rfl | rfl <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg]; linarith
  have hcond_one : ∀ (r : ℕ) (f : Ω → ℝ) (lam : ℝ), (∀ ω, f ω = 1) →
      P[f | ℱ r] ≤ᵐ[P] fun _ ↦ Real.exp (lam ^ 2 / 2) := fun r f lam hf ↦ by
    rw [funext hf, condExp_const (ℱ.le r) 1]
    exact Filter.Eventually.of_forall fun _ ↦ Real.one_le_exp (by positivity)
  have hbandit : IsTwoSidedSubGaussianBandit ℱ P decWitnessUserMean decWitnessArmMean m Y Ya := by
    rw [isTwoSidedSubGaussianBandit_iff]
    refine ⟨hm_meas,
      fun r i ↦ (measurable_of_countable (Y r i)).stronglyMeasurable.mono (hFr_succ r),
      fun r j ↦ (measurable_of_countable (Ya r j)).stronglyMeasurable.mono (hFr_succ r),
      fun _ _ _ _ ↦ Integrable.of_finite, fun r i j lam ↦ ?_,
      fun _ _ _ _ ↦ Integrable.of_finite, fun r j i lam ↦ ?_⟩
    · rcases eq_or_ne r 0 with rfl | hr0
      · by_cases hij : exploreMatching 2 2 le_rfl 0 i = some j
        · have heq : (fun ω : Ω ↦ Real.exp (lam * if m 0 ω i = some j then
              Y 0 i ω - decWitnessUserMean i j else 0)) =
              fun ω ↦ Real.exp (lam * if ω.1 then 1 else -1) := by
            ext ω; have hm0 : m 0 ω i = some j := (hm_zero ω).symm ▸ hij
            dsimp only [Y, m] at hm0 ⊢; rw [hY_eq 0 i ω]; simp [hm0, uObs]
          exact heq ▸ hcond_proj Prod.fst (Or.inl rfl) lam
        · exact hcond_one 0 _ lam fun ω ↦ by
            have hm0 : m 0 ω i ≠ some j := fun h ↦ hij (hm_zero ω ▸ h)
            simp [hm0]
      · exact hcond_one r _ lam fun ω ↦ by
          dsimp only [Y, m]; rw [hY_eq r i ω]
          by_cases hm_i : (decWitnessTuple le_rfl uObs aObs r ω).1 i = some j <;>
            simp [hm_i, hr0, uObs]
    · rcases eq_or_ne r 0 with rfl | hr0
      · by_cases hij : (exploreMatching 2 2 le_rfl 0).symm j = some i
        · have heq : (fun ω : Ω ↦ Real.exp (lam * if (m 0 ω).symm j = some i then
              Ya 0 j ω - decWitnessArmMean j i else 0)) =
              fun ω ↦ Real.exp (lam * if ω.2 then 1 else -1) := by
            ext ω; have hm0 : (m 0 ω).symm j = some i := (hm_zero ω).symm ▸ hij
            dsimp only [Ya, m] at hm0 ⊢; rw [hYa_eq 0 j ω]; simp [hm0, aObs]
          exact heq ▸ hcond_proj Prod.snd (Or.inr rfl) lam
        · exact hcond_one 0 _ lam fun ω ↦ by
            have hm0 : (m 0 ω).symm j ≠ some i := fun h ↦ hij (hm_zero ω ▸ h)
            simp [hm0]
      · exact hcond_one r _ lam fun ω ↦ by
          dsimp only [Ya, m]; rw [hYa_eq r j ω]
          by_cases hm_j : (decWitnessTuple le_rfl uObs aObs r ω).1.symm j = some i <;>
            simp [hm_j, hr0, aObs]
  have hlen0 : ∀ ω : Ω, decPhaseLenOf m Y Ya 0 ω = 1 := fun ω ↦ by
    have hu0 : (fun i j' j ↦ decide ((ucbLcbUserDag m Y 0 ω i).Adj j' j)) =
        fun _ _ _ ↦ false := by funext i j' j; simp [ucbLcbUserDag_adj]
    have ha0 : (fun j i' i ↦ decide ((ucbLcbArmDag m Ya 0 ω j).Adj i' i)) =
        fun _ _ _ ↦ false := by funext j i' i; simp [ucbLcbArmDag_adj]
    rw [decPhaseLenOf_apply, decPhaseStartOf_zero, alg34PhaseLen_eq_min_extendedGSSteps,
      extendedGSSteps_eq_extendedGSStepsBool, hu0, ha0, extendedGSStepsBool_empty_fin2]
    decide
  have ht1 : ∀ ω : Ω, decPhaseStartOf m Y Ya 1 ω = 1 := fun ω ↦ by
    rw [decPhaseStartOf_succ, decPhaseStartOf_zero, zero_add]
    have h0 := hlen0 ω
    rwa [decPhaseLenOf_apply, decPhaseStartOf_zero] at h0
  have hsuc0 : ∀ ω : Ω, decPhaseSuccess m Y Ya 0 ω = false := fun ω ↦ by
    rw [decPhaseSuccess_apply, decPhaseStartOf_zero, Bool.eq_false_iff]; intro hsuc
    have hnone : extendedGS (ucbLcbUserDag m Y 0 ω) (ucbLcbArmDag m Ya 0 ω) = none := by
      rw [extendedGS_eq_none_iff (isPartialRank_ucbLcbDag m Y Ya 0 ω) le_rfl]
      have hu0 : ucbLcbUserDag m Y 0 ω = ⊥ := by
        funext i; ext j' j; simp [ucbLcbUserDag_adj]
      have ha0 : ucbLcbArmDag m Ya 0 ω = ⊥ := by
        funext j; ext i' i; simp [ucbLcbArmDag_adj]
      rw [hu0, ha0]
      exact superStableMatchings_bot_eq_empty_of_two_le (by decide) (by decide)
    have hisSome := (alg34PhaseSuccess_iff.mp hsuc).2
    rw [hnone] at hisSome; cases hisSome
  have hm_one : ∀ ω : Ω, m 1 ω = exploreMatching 2 2 le_rfl 1 := fun ω ↦ by
    have hidx : adaptivePhaseIndex (decPhaseLenOf m Y Ya) 1 ω = 1 := by
      refine adaptivePhaseIndex_eq_of_bounds (fun u ω' ↦ (decPhaseLenOf_bounds m Y Ya u ω').1)
        ?_ ?_
      · rw [adaptivePhaseStart_decPhaseLenOf, ht1 ω]
      · rw [adaptivePhaseStart_decPhaseLenOf, decPhaseStartOf_succ, ht1 ω]
        have := one_le_alg34PhaseLen (ucbLcbUserDag m Y 1 ω) (ucbLcbArmDag m Ya 1 ω)
        omega
    have hcnt : decExploreCount m Y Ya 1 ω = 1 := by
      simp only [decExploreCount_apply, Finset.sum_range_one, adaptivePhaseIndex_zero,
        decPhaseExplore_zero, ↓reduceIte]
    have h := (isDecentralizedExec_iff.mp hm_exec) 1 ω
    rw [hidx] at h; dsimp only at h
    have hsuc0' : alg34PhaseSuccess (ucbLcbUserDag m Y (decPhaseStartOf m Y Ya 0 ω) ω)
        (ucbLcbArmDag m Ya (decPhaseStartOf m Y Ya 0 ω) ω) = false := by
      rw [← decPhaseSuccess_apply]; exact hsuc0 ω
    rw [hsuc0', hcnt] at h; exact h
  have hlen1 : ∀ ω : Ω, decPhaseLenOf m Y Ya 1 ω = 1 := fun ω ↦ by
    have hp1 : ∀ i j : Fin 2, pullCount m 1 i j ω = if i.1 = j.1 then 1 else 0 := fun i j ↦ by
      rw [pullCount_apply, Finset.sum_range_one, hm_zero ω, exploreMatching_apply]
      fin_cases i <;> fin_cases j <;> simp
    have hu1 : (fun i j' j ↦ decide ((ucbLcbUserDag m Y 1 ω i).Adj j' j)) =
        fun _ _ _ ↦ false := by
      funext i j' j; rw [decide_eq_false_iff_not, ucbLcbUserDag_adj]; rintro ⟨h1, h2, h3⟩
      rw [hp1] at h1 h2
      have hij : i.1 = j.1 := by by_contra hn; simp [hn] at h1
      have hij' : i.1 = j'.1 := by by_contra hn; simp [hn] at h2
      have hj_eq : j' = j := Fin.ext (hij'.symm.trans hij)
      subst hj_eq; exact (userLCB_le_userUCB m Y 1 i j' ω).not_gt h3
    have ha1 : (fun j i' i ↦ decide ((ucbLcbArmDag m Ya 1 ω j).Adj i' i)) =
        fun _ _ _ ↦ false := by
      funext j i' i; rw [decide_eq_false_iff_not, ucbLcbArmDag_adj]; rintro ⟨h1, h2, h3⟩
      rw [hp1] at h1 h2
      have hij : i.1 = j.1 := by by_contra hn; simp [hn] at h1
      have hij' : i'.1 = j.1 := by by_contra hn; simp [hn] at h2
      have hi_eq : i' = i := Fin.ext (hij'.trans hij.symm)
      subst hi_eq; exact (armLCB_le_armUCB m Ya 1 j i' ω).not_gt h3
    rw [decPhaseLenOf_apply, ht1 ω, alg34PhaseLen_eq_min_extendedGSSteps,
      extendedGSSteps_eq_extendedGSStepsBool, hu1, ha1, extendedGSStepsBool_empty_fin2]
    decide
  have ht2 : ∀ ω : Ω, decPhaseStartOf m Y Ya 2 ω = 2 := fun ω ↦ by
    rw [decPhaseStartOf_succ, ← decPhaseLenOf_apply, ht1 ω, hlen1 ω]
  have hpull2 : ∀ (ω : Ω) (i j : Fin 2), pullCount m 2 i j ω = 1 := fun ω i j ↦ by
    rw [pullCount_apply, Finset.sum_range_succ, Finset.sum_range_one, hm_zero ω, hm_one ω]
    fin_cases i <;> fin_cases j <;> simp
  have hY2 : ∀ (r : ℕ) (i : Fin 2) (ω : Ω),
      Y r i ω = match m r ω i with | none => 0 | some j => uObs r i j ω := fun r i ω ↦ by
    dsimp only [Y, m]; rw [hY_eq r i ω]
    cases (decWitnessTuple le_rfl uObs aObs r ω).1 i <;> rfl
  have hYa2 : ∀ (r : ℕ) (j : Fin 2) (ω : Ω),
      Ya r j ω = match (m r ω).symm j with | none => 0 | some i => aObs r j i ω := fun r j ω ↦ by
    dsimp only [Ya, m]; rw [hYa_eq r j ω]
    cases (decWitnessTuple le_rfl uObs aObs r ω).1.symm j <;> rfl
  have hempU : ∀ (ω : Ω) (i j : Fin 2), empUserMean m Y 2 i j ω =
      (if exploreMatching 2 2 le_rfl 0 i = some j then uObs 0 i j ω else 0) +
      (if exploreMatching 2 2 le_rfl 1 i = some j then uObs 1 i j ω else 0) := fun ω i j ↦ by
    rw [empUserMean_of_pos (by rw [hpull2]; omega), hpull2, Nat.cast_one, div_one,
      empUserSum_apply, Finset.sum_range_succ, Finset.sum_range_one, hm_zero, hm_one,
      hY2 0 i, hY2 1 i, hm_zero, hm_one]
    split_ifs with h0 h1 h1 <;> simp [h0, h1]
  have hempA : ∀ (ω : Ω) (j i : Fin 2), empArmMean m Ya 2 j i ω =
      (if exploreMatching 2 2 le_rfl 0 i = some j then aObs 0 j i ω else 0) +
      (if exploreMatching 2 2 le_rfl 1 i = some j then aObs 1 j i ω else 0) := fun ω j i ↦ by
    rw [empArmMean_of_pos (by rw [hpull2]; omega), hpull2, Nat.cast_one, div_one,
      empArmSum_apply, Finset.sum_range_succ, Finset.sum_range_one, hm_zero, hm_one,
      hYa2 0 j, hYa2 1 j, hm_zero, hm_one]
    have h0 : ((exploreMatching 2 2 le_rfl 0).symm j = some i) ↔
        (exploreMatching 2 2 le_rfl 0 i = some j) := (exploreMatching 2 2 le_rfl 0).mem_iff_mem
    have h1 : ((exploreMatching 2 2 le_rfl 1).symm j = some i) ↔
        (exploreMatching 2 2 le_rfl 1 i = some j) := (exploreMatching 2 2 le_rfl 1).mem_iff_mem
    simp only [← h0, ← h1]
    split_ifs with hc0 hc1 hc1 <;> simp [hc0, hc1]
  have hcb := confRadius_two_one_bounds
  have hdecU_t : ∀ (ω : Ω) (i j' j : Fin 2),
      empUserMean m Y 2 i j ω + confRadius 2 1 < empUserMean m Y 2 i j' ω - confRadius 2 1 →
      decide ((ucbLcbUserDag m Y 2 ω i).Adj j' j) = true := fun ω i j' j h ↦
    decide_eq_true ((ucbLcbUserDag_adj ..).mpr ⟨by rw [hpull2]; omega, by rw [hpull2]; omega, by
      rwa [userUCB_apply, userLCB_apply, hpull2, hpull2]⟩)
  have hdecU_f : ∀ (ω : Ω) (i j' j : Fin 2),
      empUserMean m Y 2 i j' ω - confRadius 2 1 ≤ empUserMean m Y 2 i j ω + confRadius 2 1 →
      decide ((ucbLcbUserDag m Y 2 ω i).Adj j' j) = false := fun ω i j' j h ↦
    decide_eq_false fun hadj ↦ by
      have hlt := ((ucbLcbUserDag_adj ..).mp hadj).2.2
      rw [userUCB_apply, userLCB_apply, hpull2, hpull2] at hlt; linarith
  have hdecA_f : ∀ (ω : Ω) (j i' i : Fin 2),
      empArmMean m Ya 2 j i' ω - confRadius 2 1 ≤ empArmMean m Ya 2 j i ω + confRadius 2 1 →
      decide ((ucbLcbArmDag m Ya 2 ω j).Adj i' i) = false := fun ω j i' i h ↦
    decide_eq_false fun hadj ↦ by
      have hlt := ((ucbLcbArmDag_adj ..).mp hadj).2.2
      rw [armUCB_apply, armLCB_apply, hpull2, hpull2] at hlt; linarith
  have hu2_tt : (fun i j' j ↦ decide ((ucbLcbUserDag m Y 2 (true, true) i).Adj j' j)) =
      fun i j' j ↦ if i = 0 then (j' == 0 && j == 1) else (j' == 1 && j == 0) := by
    funext i j' j
    fin_cases i <;> fin_cases j' <;> fin_cases j <;>
      first
      | (refine hdecU_t _ _ _ _ ?_; simp only [hempU];
          simp [-confRadius_apply, uObs, decWitnessUserMean]; linarith [hcb.1, hcb.2])
      | (refine hdecU_f _ _ _ _ ?_; simp only [hempU];
          simp [-confRadius_apply, uObs, decWitnessUserMean]; linarith [hcb.1, hcb.2])
  have hu2_ft : (fun i j' j ↦ decide ((ucbLcbUserDag m Y 2 (false, true) i).Adj j' j)) =
      fun i j' j ↦ if i = 0 then false else (j' == 1 && j == 0) := by
    funext i j' j
    fin_cases i <;> fin_cases j' <;> fin_cases j <;>
      first
      | (refine hdecU_t _ _ _ _ ?_; simp only [hempU];
          simp [-confRadius_apply, uObs, decWitnessUserMean]; linarith [hcb.1, hcb.2])
      | (refine hdecU_f _ _ _ _ ?_; simp only [hempU];
          simp [-confRadius_apply, uObs, decWitnessUserMean]; linarith [hcb.1, hcb.2])
  have ha2_empty : ∀ (b : Bool),
      (fun j i' i ↦ decide ((ucbLcbArmDag m Ya 2 (b, true) j).Adj i' i)) =
        fun _ _ _ ↦ false := fun b ↦ by
    funext j i' i
    fin_cases j <;> fin_cases i' <;> fin_cases i <;>
      · refine hdecA_f _ _ _ _ ?_; simp only [hempA]
        simp [-confRadius_apply, aObs, decWitnessArmMean]; linarith [hcb.1]
  have hlen2_tt : decPhaseLenOf m Y Ya 2 (true, true) = 1 := by
    rw [decPhaseLenOf_apply, ht2, alg34PhaseLen_eq_min_extendedGSSteps,
      extendedGSSteps_eq_extendedGSStepsBool, hu2_tt, ha2_empty true,
      extendedGSStepsBool_diag_fin2]
    decide
  have hlen2_ft : decPhaseLenOf m Y Ya 2 (false, true) = 2 := by
    rw [decPhaseLenOf_apply, ht2, alg34PhaseLen_eq_min_extendedGSSteps,
      extendedGSSteps_eq_extendedGSStepsBool, hu2_ft, ha2_empty false,
      extendedGSStepsBool_half_fin2]
    decide
  exact ⟨Ω, mΩ, ℱ, P, decWitnessUserMean, decWitnessArmMean, m, Y, Ya,
    hP_prob, hnt, hbandit, hm_exec, 2, (true, true), (false, true),
    by rw [hlen2_tt, hlen2_ft]; decide⟩

end DecentralizedWitness

end Papers.arxiv_2506_15926

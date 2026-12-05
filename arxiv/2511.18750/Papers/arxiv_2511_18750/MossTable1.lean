module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Praharaj, Koulik Khamaru, "On
   Instability of Minimax Optimal Optimism-Based Bandit Algorithms", arXiv:2511.18750 (v1),
   https://arxiv.org/abs/2511.18750. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18750.InstabilityTheorem
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Instability of the MOSS Family (Table 1 and Anytime-MOSS)

This module defines the five minimax-optimal optimism-based UCB rules from Table 1
(`tab:upd-rule`, `main.tex:310-341`) of `arXiv:2511.18750v1`—MOSS, Anytime-MOSS, Vanilla-MOSS,
OC-UCB, and ADA-UCB—verifies their structural properties (`IsMeasurableUCB`, `IsSymmetricUCB`,
`IsHorizonIndepUCB`, `IsNonPulledAntitone`, and `HasTailSandwich`), and proves the five
instability corollaries corresponding to `cor:instab-Table-1` (`main.tex:625-628`) and the
Appendix E two-envelope argument for Anytime-MOSS (`main.tex:1835-1909`).

## Main declarations

* `Papers.«arxiv-2511.18750».ucbMOSS`, `Papers.«arxiv-2511.18750».ucbAnytimeMOSS`,
  `Papers.«arxiv-2511.18750».ucbVanillaMOSS`, `Papers.«arxiv-2511.18750».ucbOCUCB`,
  `Papers.«arxiv-2511.18750».adaHarmonic`, `Papers.«arxiv-2511.18750».ucbADAUCB`: UCB index rules.
* `Papers.«arxiv-2511.18750».ucbVanillaMOSS_eq_bare_log`,
  `Papers.«arxiv-2511.18750».ucbOCUCB_eq_bare_log`,
  `Papers.«arxiv-2511.18750».ucbADAUCB_eq_bare_log`,
  `Papers.«arxiv-2511.18750».adaUCB_log_neg_on_lockIn`: logarithmic positivity and totalized
  equivalence lemmas plus counterexample showing `Real.log (T / adaHarmonic n 0) < 0` on valid
  lock-in pull counts.
* `Papers.«arxiv-2511.18750».cor_instab_MOSS`,
  `Papers.«arxiv-2511.18750».cor_instab_AnytimeMOSS`,
  `Papers.«arxiv-2511.18750».cor_instab_VanillaMOSS`,
  `Papers.«arxiv-2511.18750».cor_instab_OCUCB`,
  `Papers.«arxiv-2511.18750».cor_instab_ADAUCB`: instability corollaries (`cor_instab_AnytimeMOSS`
  is unconditional via `thm_anytime_instability` with upper envelope `ucbVanillaMOSS`).

## Source correspondence

* `alg:moss` (`main.tex:282-302`), `tab:upd-rule` (`main.tex:310-341`): `ucbMOSS`,
  `ucbAnytimeMOSS`, `ucbVanillaMOSS`, `ucbOCUCB`, `adaHarmonic`, `ucbADAUCB`
* `cor:instab-Table-1` (`main.tex:625-628`), Appendix E Anytime-MOSS (`main.tex:1835-1909`):
  `cor_instab_MOSS`, `cor_instab_AnytimeMOSS`, `cor_instab_VanillaMOSS`, `cor_instab_OCUCB`,
  `cor_instab_ADAUCB`

## Formalization notes

* In `tab:upd-rule` (`main.tex:336`), the harmonic-type term for ADA-UCB has a comma typo
  `\sqrt{n_{a,t}, n_{j,t}}` (intended geometric mean `\sqrt{n_{a,t} n_{j,t}}`, formalized as
  `adaHarmonic`) and uses lowercase `k` instead of `K`.
* In `tab:upd-rule` (`main.tex:335`), ADA-UCB omits `\log^+` (`max 0 (Real.log ...)`): on valid
  lock-in pull counts with `K = 2`, `T ≥ 16`, `∑ b, n b = T`, and `T / (4 * K ^ 2) ≤ n b`, one
  can have `T < adaHarmonic n 0` and hence `Real.log (T / adaHarmonic n 0) < 0`
  (`adaUCB_log_neg_on_lockIn`). Under Lean's totalized `Real.sqrt` on nonpositive reals, the
  bare-log formula still agrees with `ucbADAUCB` (`ucbADAUCB_eq_bare_log`).
* As recorded in `InstabilityTheorem.lean`, the horizon-dependent rules (`ucbMOSS`,
  `ucbVanillaMOSS`, `ucbOCUCB`, `ucbADAUCB`) assume sub-horizon stability at `T / (2 * K)` via
  `thm_Instability`, while `ucbAnytimeMOSS` is proved unstable unconditionally via
  `thm_anytime_instability`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2511_18750

section Table1Definitions

/-- MOSS upper confidence bound index. -/
noncomputable def ucbMOSS {K : ℕ} (T : ℕ) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ) : ℝ :=
  m a + √(max 0 (Real.log ((T : ℝ) / ((K : ℝ) * (n a : ℝ)))) / (n a : ℝ))

theorem ucbMOSS_def {K : ℕ} (T : ℕ) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ) :
    ucbMOSS T a m n =
      m a + √(max 0 (Real.log ((T : ℝ) / ((K : ℝ) * (n a : ℝ)))) / (n a : ℝ)) := by
  rfl

/-- Anytime-MOSS upper confidence bound index replacing the horizon `T` by the total round
`t = ∑ b, n b`. -/
noncomputable def ucbAnytimeMOSS {K : ℕ} (_T : ℕ) (a : Fin K) (m : Fin K → ℝ)
    (n : Fin K → ℕ) : ℝ :=
  let t : ℝ := ∑ b : Fin K, (n b : ℝ)
  m a + √(max 0 (Real.log (t / ((K : ℝ) * (n a : ℝ)))) / (n a : ℝ))

theorem ucbAnytimeMOSS_def {K : ℕ} (T : ℕ) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ) :
    ucbAnytimeMOSS T a m n =
      let t : ℝ := ∑ b : Fin K, (n b : ℝ)
      m a + √(max 0 (Real.log (t / ((K : ℝ) * (n a : ℝ)))) / (n a : ℝ)) := by
  rfl

/-- Vanilla-MOSS upper confidence bound index dropping the factor `K` from MOSS. -/
noncomputable def ucbVanillaMOSS {K : ℕ} (T : ℕ) (a : Fin K) (m : Fin K → ℝ)
    (n : Fin K → ℕ) : ℝ :=
  m a + √(max 0 (Real.log ((T : ℝ) / (n a : ℝ))) / (n a : ℝ))

theorem ucbVanillaMOSS_def {K : ℕ} (T : ℕ) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ) :
    ucbVanillaMOSS T a m n = m a + √(max 0 (Real.log ((T : ℝ) / (n a : ℝ))) / (n a : ℝ)) := by
  rfl

/-- On any valid bandit history with `0 < n a` and `∑ b, n b ≤ T`, the nonnegative-part
logarithm in Vanilla-MOSS coincides with the bare logarithm. -/
theorem ucbVanillaMOSS_eq_bare_log {K : ℕ} (T : ℕ) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ)
    (hna : 0 < n a) (hsum : ∑ b : Fin K, n b ≤ T) :
    ucbVanillaMOSS T a m n = m a + √(Real.log ((T : ℝ) / (n a : ℝ)) / (n a : ℝ)) := by
  have hna_le_T : n a ≤ T :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans hsum
  have hna_pos : (0 : ℝ) < (n a : ℝ) := Nat.cast_pos.mpr hna
  have hratio : 1 ≤ (T : ℝ) / (n a : ℝ) := (one_le_div hna_pos).mpr (Nat.cast_le.mpr hna_le_T)
  rw [ucbVanillaMOSS_def, max_eq_right (Real.log_nonneg hratio)]

/-- OC-UCB upper confidence bound index with exploration parameter `eps > 0`. -/
noncomputable def ucbOCUCB {K : ℕ} (eps : ℝ) (T : ℕ) (a : Fin K) (m : Fin K → ℝ)
    (n : Fin K → ℕ) : ℝ :=
  let t : ℝ := ∑ b : Fin K, (n b : ℝ)
  m a + √((2 * (1 + eps) / (n a : ℝ)) * max 0 (Real.log ((T : ℝ) / t)))

theorem ucbOCUCB_def {K : ℕ} (eps : ℝ) (T : ℕ) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ) :
    ucbOCUCB eps T a m n =
      let t : ℝ := ∑ b : Fin K, (n b : ℝ)
      m a + √((2 * (1 + eps) / (n a : ℝ)) * max 0 (Real.log ((T : ℝ) / t))) := by
  rfl

/-- On any valid bandit history with `0 < ∑ b, n b ≤ T`, the nonnegative-part logarithm in OC-UCB
coincides with the bare logarithm. -/
theorem ucbOCUCB_eq_bare_log {K : ℕ} (eps : ℝ) (T : ℕ) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ)
    (ht : 0 < ∑ b : Fin K, n b) (hsum : ∑ b : Fin K, n b ≤ T) :
    ucbOCUCB eps T a m n =
      m a + √((2 * (1 + eps) / (n a : ℝ)) * Real.log ((T : ℝ) / ∑ b : Fin K, (n b : ℝ))) := by
  have ht_pos : (0 : ℝ) < ∑ b : Fin K, (n b : ℝ) := by exact_mod_cast ht
  have ht_le_T : ∑ b : Fin K, (n b : ℝ) ≤ (T : ℝ) := by exact_mod_cast hsum
  have hratio : 1 ≤ (T : ℝ) / ∑ b : Fin K, (n b : ℝ) := (one_le_div ht_pos).mpr ht_le_T
  rw [ucbOCUCB_def]
  dsimp only
  rw [max_eq_right (Real.log_nonneg hratio)]

/-- ADA-UCB harmonic-type effective sample size `H_a := ∑ j, min (n a) (√(n a * n j))`. -/
noncomputable def adaHarmonic {K : ℕ} (n : Fin K → ℕ) (a : Fin K) : ℝ :=
  ∑ j : Fin K, min (n a : ℝ) (√((n a : ℝ) * (n j : ℝ)))

theorem adaHarmonic_def {K : ℕ} (n : Fin K → ℕ) (a : Fin K) :
    adaHarmonic n a = ∑ j : Fin K, min (n a : ℝ) (√((n a : ℝ) * (n j : ℝ))) := by
  rfl

/-- ADA-UCB upper confidence bound index using `max 0 (Real.log (T / adaHarmonic n a))`. -/
noncomputable def ucbADAUCB {K : ℕ} (T : ℕ) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ) : ℝ :=
  m a + √((2 / (n a : ℝ)) * max 0 (Real.log ((T : ℝ) / adaHarmonic n a)))

theorem ucbADAUCB_def {K : ℕ} (T : ℕ) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ) :
    ucbADAUCB T a m n =
      m a + √((2 / (n a : ℝ)) * max 0 (Real.log ((T : ℝ) / adaHarmonic n a))) := by
  rfl

/-- Under Lean's totalized `Real.sqrt` on nonpositive reals, `ucbADAUCB` coincides unconditionally
with the bare-log expression `m a + √((2 / n a) * Real.log (T / adaHarmonic n a))`. -/
theorem ucbADAUCB_eq_bare_log {K : ℕ} (T : ℕ) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ) :
    ucbADAUCB T a m n = m a + √((2 / (n a : ℝ)) * Real.log ((T : ℝ) / adaHarmonic n a)) := by
  rw [ucbADAUCB_def]
  rcases Nat.eq_zero_or_pos (n a) with hna | hna
  · simp [hna]
  · have hcoef : 0 ≤ 2 / (n a : ℝ) := by positivity
    rcases le_total (Real.log ((T : ℝ) / adaHarmonic n a)) 0 with hlog | hlog
    · rw [max_eq_left hlog, mul_zero, Real.sqrt_zero,
        Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hcoef hlog)]
    · rw [max_eq_right hlog]

/-- For two arms and every horizon `T ≥ 16`, there exist valid balanced/lock-in pull counts
`n` with `∑ b, n b = T` and `T / (4 * 2 ^ 2) ≤ n b` such that `T < adaHarmonic n 0` and hence
`Real.log (T / adaHarmonic n 0) < 0`, showing why `max 0` is mathematically required in
ADA-UCB. -/
theorem adaUCB_log_neg_on_lockIn (T : ℕ) (hT : 16 ≤ T) :
    ∃ n : Fin 2 → ℕ,
      ∑ b : Fin 2, n b = T ∧
      (∀ b : Fin 2, (T : ℝ) / (4 * (2 : ℝ) ^ 2) ≤ (n b : ℝ)) ∧
      (T : ℝ) < adaHarmonic n 0 ∧
      Real.log ((T : ℝ) / adaHarmonic n 0) < 0 := by
  let n : Fin 2 → ℕ := ![T - T / 4, T / 4]
  have hHa_gt : (T : ℝ) < adaHarmonic n 0 := by
    have hlt_nat : n 1 < n 0 := by dsimp [n]; omega
    have hpos1 : 0 < n 1 := by dsimp [n]; omega
    have hlt_r : (n 1 : ℝ) < (n 0 : ℝ) := Nat.cast_lt.mpr hlt_nat
    have hpos1_r : (0 : ℝ) < (n 1 : ℝ) := Nat.cast_pos.mpr hpos1
    have hsq1 : (n 1 : ℝ) < √((n 0 : ℝ) * (n 1 : ℝ)) := by
      rw [Real.lt_sqrt (Nat.cast_nonneg _)]
      nlinarith
    have hsq0 : √((n 0 : ℝ) * (n 1 : ℝ)) < (n 0 : ℝ) := by
      rw [Real.sqrt_lt' (hpos1_r.trans hlt_r)]
      nlinarith
    have hsum_r : (n 0 : ℝ) + (n 1 : ℝ) = (T : ℝ) := by
      have hnat : n 0 + n 1 = T := by dsimp [n]; omega
      exact_mod_cast hnat
    rw [adaHarmonic_def, Fin.sum_univ_two]
    have h00 : √((n 0 : ℝ) * (n 0 : ℝ)) = (n 0 : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg _)
    simp only [Fin.isValue, h00, min_self, min_eq_right hsq0.le]
    linarith
  refine ⟨n, ?_, ?_, hHa_gt, ?_⟩
  · rw [Fin.sum_univ_two]
    dsimp [n]
    omega
  · intro b
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (2 : ℝ) ^ 2)]
    fin_cases b
    · have hnat : T ≤ 16 * (T - T / 4) := by omega
      have hr : (T : ℝ) ≤ 16 * ((T - T / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      dsimp [n]
      linarith
    · have hnat : T ≤ 16 * (T / 4) := by omega
      have hr : (T : ℝ) ≤ 16 * ((T / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      dsimp [n]
      linarith
  · have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hHa_pos : 0 < adaHarmonic n 0 := hT_pos.trans hHa_gt
    exact Real.log_neg (div_pos hT_pos hHa_pos) ((div_lt_one hHa_pos).mpr hHa_gt)

end Table1Definitions

section StructuralProperties

variable {K : ℕ}

theorem ucbMOSS_isMeasurableUCB : IsMeasurableUCB (ucbMOSS (K := K)) := by
  rw [isMeasurableUCB_iff]
  intro T a n
  simp_rw [ucbMOSS_def]
  exact (measurable_pi_apply a).add measurable_const

theorem ucbAnytimeMOSS_isMeasurableUCB : IsMeasurableUCB (ucbAnytimeMOSS (K := K)) := by
  rw [isMeasurableUCB_iff]
  intro T a n
  simp_rw [ucbAnytimeMOSS_def]
  exact (measurable_pi_apply a).add measurable_const

theorem ucbVanillaMOSS_isMeasurableUCB : IsMeasurableUCB (ucbVanillaMOSS (K := K)) := by
  rw [isMeasurableUCB_iff]
  intro T a n
  simp_rw [ucbVanillaMOSS_def]
  exact (measurable_pi_apply a).add measurable_const

theorem ucbOCUCB_isMeasurableUCB (eps : ℝ) : IsMeasurableUCB (ucbOCUCB (K := K) eps) := by
  rw [isMeasurableUCB_iff]
  intro T a n
  simp_rw [ucbOCUCB_def]
  exact (measurable_pi_apply a).add measurable_const

theorem ucbADAUCB_isMeasurableUCB : IsMeasurableUCB (ucbADAUCB (K := K)) := by
  rw [isMeasurableUCB_iff]
  intro T a n
  simp_rw [ucbADAUCB_def]
  exact (measurable_pi_apply a).add measurable_const

theorem ucbMOSS_isSymmetricUCB : IsSymmetricUCB (ucbMOSS (K := K)) := by
  rw [isSymmetricUCB_iff]
  intro T σ a m n
  simp [ucbMOSS_def]

theorem ucbAnytimeMOSS_isSymmetricUCB : IsSymmetricUCB (ucbAnytimeMOSS (K := K)) := by
  rw [isSymmetricUCB_iff]
  intro T σ a m n
  simp only [ucbAnytimeMOSS_def, Function.comp_apply, σ.symm_apply_apply]
  rw [Equiv.sum_comp σ.symm (fun b : Fin K ↦ (n b : ℝ))]

theorem ucbVanillaMOSS_isSymmetricUCB : IsSymmetricUCB (ucbVanillaMOSS (K := K)) := by
  rw [isSymmetricUCB_iff]
  intro T σ a m n
  simp [ucbVanillaMOSS_def]

theorem ucbOCUCB_isSymmetricUCB (eps : ℝ) : IsSymmetricUCB (ucbOCUCB (K := K) eps) := by
  rw [isSymmetricUCB_iff]
  intro T σ a m n
  simp only [ucbOCUCB_def, Function.comp_apply, σ.symm_apply_apply]
  rw [Equiv.sum_comp σ.symm (fun b : Fin K ↦ (n b : ℝ))]

private lemma adaHarmonic_perm (σ : Equiv.Perm (Fin K)) (a : Fin K) (n : Fin K → ℕ) :
    adaHarmonic (n ∘ σ.symm) (σ a) = adaHarmonic n a := by
  simp only [adaHarmonic_def, Function.comp_apply, σ.symm_apply_apply]
  exact Equiv.sum_comp σ.symm (fun j : Fin K ↦ min (n a : ℝ) (√((n a : ℝ) * (n j : ℝ))))

theorem ucbADAUCB_isSymmetricUCB : IsSymmetricUCB (ucbADAUCB (K := K)) := by
  rw [isSymmetricUCB_iff]
  intro T σ a m n
  simp only [ucbADAUCB_def, Function.comp_apply, σ.symm_apply_apply, adaHarmonic_perm]

theorem ucbAnytimeMOSS_isHorizonIndepUCB : IsHorizonIndepUCB (ucbAnytimeMOSS (K := K)) := by
  rw [isHorizonIndepUCB_iff]
  intro _ _ _ _ _
  rfl

theorem ucbMOSS_isNonPulledAntitone : IsNonPulledAntitone (ucbMOSS (K := K)) := by
  rw [isNonPulledAntitone_iff]
  intro T a b m m' n hba _ _ hma
  simp only [ucbMOSS_def, Function.update_of_ne hba.symm, hma, le_rfl]

theorem ucbVanillaMOSS_isNonPulledAntitone : IsNonPulledAntitone (ucbVanillaMOSS (K := K)) := by
  rw [isNonPulledAntitone_iff]
  intro T a b m m' n hba _ _ hma
  simp only [ucbVanillaMOSS_def, Function.update_of_ne hba.symm, hma, le_rfl]

theorem ucbOCUCB_isNonPulledAntitone {eps : ℝ} (heps : 0 < eps) :
    IsNonPulledAntitone (ucbOCUCB (K := K) eps) := by
  rw [isNonPulledAntitone_iff]
  intro T a b m m' n hba hpos hsum_lt hma
  have hna_pos : (0 : ℝ) < (n a : ℝ) := Nat.cast_pos.mpr (hpos a)
  have ht_pos : (0 : ℝ) < ∑ c : Fin K, (n c : ℝ) :=
    lt_of_lt_of_le hna_pos
      (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ a))
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have ha_sum : 0 < ∑ c : Fin K, n c :=
      lt_of_lt_of_le (hpos a) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a))
    exact Nat.cast_pos.mpr (ha_sum.trans hsum_lt)
  have hsum_upd : ∑ c : Fin K, (Function.update n b (n b + 1) c : ℝ) =
      (∑ c : Fin K, (n c : ℝ)) + 1 := by
    have hpt : ∀ c : Fin K, (Function.update n b (n b + 1) c : ℝ) =
        (n c : ℝ) + if c = b then 1 else 0 := fun c ↦ by
      by_cases hc : c = b
      · subst hc; simp
      · simp [hc]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rw [ucbOCUCB_def, ucbOCUCB_def]
  dsimp only
  rw [Function.update_of_ne hba.symm, hma, hsum_upd]
  refine add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  refine max_le_max le_rfl (Real.log_le_log (div_pos hT_pos (by linarith)) ?_)
  exact div_le_div_of_nonneg_left hT_pos.le ht_pos (by linarith)

theorem ucbADAUCB_isNonPulledAntitone : IsNonPulledAntitone (ucbADAUCB (K := K)) := by
  rw [isNonPulledAntitone_iff]
  intro T a b m m' n hba hpos hsum_lt hma
  have hna_pos : (0 : ℝ) < (n a : ℝ) := Nat.cast_pos.mpr (hpos a)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have ha_sum : 0 < ∑ c : Fin K, n c :=
      lt_of_lt_of_le (hpos a) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a))
    exact Nat.cast_pos.mpr (ha_sum.trans hsum_lt)
  have hHa_lb : (n a : ℝ) ≤ adaHarmonic n a := by
    rw [adaHarmonic_def]
    have h00 : min (n a : ℝ) (√((n a : ℝ) * (n a : ℝ))) = (n a : ℝ) := by
      rw [Real.sqrt_mul_self (Nat.cast_nonneg _), min_self]
    calc (n a : ℝ)
        = min (n a : ℝ) (√((n a : ℝ) * (n a : ℝ))) := h00.symm
      _ ≤ ∑ j : Fin K, min (n a : ℝ) (√((n a : ℝ) * (n j : ℝ))) :=
          Finset.single_le_sum
            (f := fun j : Fin K ↦ min (n a : ℝ) (√((n a : ℝ) * (n j : ℝ))))
            (fun j _ ↦ le_min (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
            (Finset.mem_univ a)
  have hHa_pos : 0 < adaHarmonic n a := lt_of_lt_of_le hna_pos hHa_lb
  have hHa_mono : adaHarmonic n a ≤ adaHarmonic (Function.update n b (n b + 1)) a := by
    simp only [adaHarmonic_def, Function.update_of_ne hba.symm]
    refine Finset.sum_le_sum fun j _ ↦ min_le_min le_rfl (Real.sqrt_le_sqrt ?_)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    by_cases hj : j = b
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  have hHa'_pos : 0 < adaHarmonic (Function.update n b (n b + 1)) a := hHa_pos.trans_le hHa_mono
  rw [ucbADAUCB_def, ucbADAUCB_def, Function.update_of_ne hba.symm, hma]
  refine add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  refine max_le_max le_rfl (Real.log_le_log (div_pos hT_pos hHa'_pos) ?_)
  exact div_le_div_of_nonneg_left hT_pos.le hHa_pos hHa_mono

private lemma sandwich_sqrt_div_of_le {a_n num bound : ℝ} (hna : 0 < a_n)
    (hnum_nn : 0 ≤ num) (hnum_le : num ≤ bound) :
    0 ≤ √(num / a_n) ∧ √(num / a_n) ≤ √bound / √a_n := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have hbound_nn : 0 ≤ bound := hnum_nn.trans hnum_le
  calc √(num / a_n)
      ≤ √(bound / a_n) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hnum_le hna.le)
    _ = √bound / √a_n := Real.sqrt_div hbound_nn a_n

private lemma tail_count_ge_one [NeZero K] {T : ℕ} (hT : 4 * K ^ 2 ≤ T)
    {n n₀ : Fin K → ℕ}
    (hn₀ : ∀ b : Fin K, (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (n₀ b : ℝ) ∧
      (n₀ b : ℝ) ≤ 3 * (T : ℝ) / (4 * (K : ℝ) ^ 2))
    (hle : ∀ b : Fin K, n₀ b ≤ n b) (b : Fin K) :
    1 ≤ (T : ℝ) / (4 * (K : ℝ) ^ 2) ∧ (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (n b : ℝ) ∧
      (0 : ℝ) < (n b : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hT_ge : 4 * (K : ℝ) ^ 2 ≤ (T : ℝ) := by exact_mod_cast hT
  have h1 : (1 : ℝ) ≤ (T : ℝ) / (4 * (K : ℝ) ^ 2) := (one_le_div (by positivity)).mpr hT_ge
  have h2 : (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (n b : ℝ) :=
    (hn₀ b).1.trans (Nat.cast_le.mpr (hle b))
  exact ⟨h1, h2, lt_of_lt_of_le zero_lt_one (h1.trans h2)⟩

private lemma hasTailSandwich_sqrt_mul_log [NeZero K]
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (arg : ℕ → Fin K → (Fin K → ℕ) → ℝ)
    (M : ℝ) (hM : 1 ≤ M)
    (hucb : ∀ T a m n, ucb T a m n = m a + √(c * max 0 (Real.log (arg T a n)) / (n a : ℝ)))
    (harg : ∀ T ≥ 4 * K ^ 2, ∀ (a : Fin K) (n n₀ : Fin K → ℕ),
      (∀ b : Fin K, (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (n₀ b : ℝ) ∧
        (n₀ b : ℝ) ≤ 3 * (T : ℝ) / (4 * (K : ℝ) ^ 2)) →
      (∀ b : Fin K, n₀ b ≤ n b) →
      ∑ b : Fin K, n b ≤ T →
      0 < arg T a n ∧ arg T a n ≤ M) :
    HasTailSandwich ucb 0 (√(c * Real.log M)) (4 * K ^ 2) := by
  rw [hasTailSandwich_iff]
  intro T hT a m n n₀ hn₀ hle _ hsum_le
  obtain ⟨_, _, ha_pos⟩ := tail_count_ge_one hT hn₀ hle a
  obtain ⟨harg_pos, harg_le⟩ := harg T hT a n n₀ hn₀ hle hsum_le
  have hlog_le : max 0 (Real.log (arg T a n)) ≤ Real.log M :=
    max_le (Real.log_nonneg hM) (Real.log_le_log harg_pos harg_le)
  have hnum_le : c * max 0 (Real.log (arg T a n)) ≤ c * Real.log M :=
    mul_le_mul_of_nonneg_left hlog_le hc
  have hs := sandwich_sqrt_div_of_le ha_pos (mul_nonneg hc (le_max_left _ _)) hnum_le
  rw [hucb, zero_div, add_zero]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

theorem ucbMOSS_hasTailSandwich [NeZero K] :
    HasTailSandwich (ucbMOSS (K := K)) 0 (√(Real.log (4 * (K : ℝ)))) (4 * K ^ 2) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (NeZero.pos K)
  simpa only [one_mul] using hasTailSandwich_sqrt_mul_log ucbMOSS 1 zero_le_one
    (fun T a n ↦ (T : ℝ) / ((K : ℝ) * (n a : ℝ))) (4 * (K : ℝ)) (by linarith)
    (fun T a m n ↦ by rw [ucbMOSS_def, one_mul]) fun T hT a n n₀ hn₀ hle _ ↦ by
      obtain ⟨_, ha_ge, ha_pos⟩ := tail_count_ge_one hT hn₀ hle a
      have h4 : 0 < 4 * K ^ 2 := Nat.mul_pos (by decide) (pow_pos (NeZero.pos K) 2)
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le h4 hT)
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have hmul : (T : ℝ) / (4 * (K : ℝ)) ≤ (K : ℝ) * (n a : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left ha_ge hK_pos.le
        have h2 : (K : ℝ) * ((T : ℝ) / (4 * (K : ℝ) ^ 2)) = (T : ℝ) / (4 * (K : ℝ)) := by
          field_simp [hK_pos.ne']
        linarith
      calc (T : ℝ)
          = (4 * (K : ℝ)) * ((T : ℝ) / (4 * (K : ℝ))) := by field_simp [hK_pos.ne']
        _ ≤ (4 * (K : ℝ)) * ((K : ℝ) * (n a : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)

theorem ucbAnytimeMOSS_hasTailSandwich [NeZero K] :
    HasTailSandwich (ucbAnytimeMOSS (K := K)) 0 (√(Real.log (4 * (K : ℝ)))) (4 * K ^ 2) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (NeZero.pos K)
  simpa only [one_mul] using hasTailSandwich_sqrt_mul_log ucbAnytimeMOSS 1 zero_le_one
    (fun _ a n ↦ (∑ b : Fin K, (n b : ℝ)) / ((K : ℝ) * (n a : ℝ))) (4 * (K : ℝ)) (by linarith)
    (fun T a m n ↦ by rw [ucbAnytimeMOSS_def, one_mul]) fun T hT a n n₀ hn₀ hle hsum_le ↦ by
      obtain ⟨_, ha_ge, ha_pos⟩ := tail_count_ge_one hT hn₀ hle a
      have ht_pos : (0 : ℝ) < ∑ b : Fin K, (n b : ℝ) :=
        lt_of_lt_of_le ha_pos
          (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ a))
      have ht_le_T : ∑ b : Fin K, (n b : ℝ) ≤ (T : ℝ) := by exact_mod_cast hsum_le
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have hmul : (T : ℝ) / (4 * (K : ℝ)) ≤ (K : ℝ) * (n a : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left ha_ge hK_pos.le
        have h2 : (K : ℝ) * ((T : ℝ) / (4 * (K : ℝ) ^ 2)) = (T : ℝ) / (4 * (K : ℝ)) := by
          field_simp [hK_pos.ne']
        linarith
      calc ∑ b : Fin K, (n b : ℝ)
          ≤ (T : ℝ) := ht_le_T
        _ = (4 * (K : ℝ)) * ((T : ℝ) / (4 * (K : ℝ))) := by field_simp [hK_pos.ne']
        _ ≤ (4 * (K : ℝ)) * ((K : ℝ) * (n a : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)

theorem ucbVanillaMOSS_hasTailSandwich [NeZero K] :
    HasTailSandwich (ucbVanillaMOSS (K := K)) 0 (√(Real.log (4 * (K : ℝ) ^ 2))) (4 * K ^ 2) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (NeZero.pos K)
  simpa only [one_mul] using hasTailSandwich_sqrt_mul_log ucbVanillaMOSS 1 zero_le_one
    (fun T a n ↦ (T : ℝ) / (n a : ℝ)) (4 * (K : ℝ) ^ 2) (by nlinarith)
    (fun T a m n ↦ by rw [ucbVanillaMOSS_def, one_mul]) fun T hT a n n₀ hn₀ hle _ ↦ by
      obtain ⟨_, ha_ge, ha_pos⟩ := tail_count_ge_one hT hn₀ hle a
      have h4 : 0 < 4 * K ^ 2 := Nat.mul_pos (by decide) (pow_pos (NeZero.pos K) 2)
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le h4 hT)
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ ha_pos]
      calc (T : ℝ)
          = (4 * (K : ℝ) ^ 2) * ((T : ℝ) / (4 * (K : ℝ) ^ 2)) := by field_simp [hK_pos.ne']
        _ ≤ (4 * (K : ℝ) ^ 2) * (n a : ℝ) := mul_le_mul_of_nonneg_left ha_ge (by positivity)

theorem ucbOCUCB_hasTailSandwich [NeZero K] {eps : ℝ} (heps : 0 < eps) :
    HasTailSandwich (ucbOCUCB (K := K) eps) 0 (√(2 * (1 + eps) * Real.log (4 * (K : ℝ))))
      (4 * K ^ 2) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (NeZero.pos K)
  refine hasTailSandwich_sqrt_mul_log (ucbOCUCB eps) (2 * (1 + eps)) (by linarith)
    (fun T _ n ↦ (T : ℝ) / ∑ b : Fin K, (n b : ℝ)) (4 * (K : ℝ)) (by linarith)
    (fun T a m n ↦ by rw [ucbOCUCB_def]; dsimp only; rw [div_mul_eq_mul_div])
    fun T hT a n n₀ hn₀ hle _ ↦ by
      have h4 : 0 < 4 * K ^ 2 := Nat.mul_pos (by decide) (pow_pos (NeZero.pos K) 2)
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le h4 hT)
      have ht_lb : (T : ℝ) / (4 * (K : ℝ)) ≤ ∑ b : Fin K, (n b : ℝ) := by
        have hsum_ge : ∑ _b : Fin K, (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ ∑ b : Fin K, (n b : ℝ) :=
          Finset.sum_le_sum fun b _ ↦ (tail_count_ge_one hT hn₀ hle b).2.1
        calc (T : ℝ) / (4 * (K : ℝ))
            = (K : ℝ) * ((T : ℝ) / (4 * (K : ℝ) ^ 2)) := by field_simp [hK_pos.ne']
          _ = ∑ _b : Fin K, (T : ℝ) / (4 * (K : ℝ) ^ 2) := by simp
          _ ≤ ∑ b : Fin K, (n b : ℝ) := hsum_ge
      have ht_pos : 0 < ∑ b : Fin K, (n b : ℝ) := lt_of_lt_of_le (by positivity) ht_lb
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ ht_pos]
      calc (T : ℝ)
          = (4 * (K : ℝ)) * ((T : ℝ) / (4 * (K : ℝ))) := by field_simp [hK_pos.ne']
        _ ≤ (4 * (K : ℝ)) * ∑ b : Fin K, (n b : ℝ) :=
            mul_le_mul_of_nonneg_left ht_lb (by positivity)

theorem ucbADAUCB_hasTailSandwich [NeZero K] :
    HasTailSandwich (ucbADAUCB (K := K)) 0 (√(2 * Real.log (4 * (K : ℝ)))) (4 * K ^ 2) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (NeZero.pos K)
  refine hasTailSandwich_sqrt_mul_log ucbADAUCB 2 (by norm_num)
    (fun T a n ↦ (T : ℝ) / adaHarmonic n a) (4 * (K : ℝ)) (by linarith)
    (fun T a m n ↦ by rw [ucbADAUCB_def, div_mul_eq_mul_div])
    fun T hT a n n₀ hn₀ hle _ ↦ by
      obtain ⟨_, ha_ge, ha_pos⟩ := tail_count_ge_one hT hn₀ hle a
      have h4 : 0 < 4 * K ^ 2 := Nat.mul_pos (by decide) (pow_pos (NeZero.pos K) 2)
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le h4 hT)
      have hHa_lb : (T : ℝ) / (4 * (K : ℝ)) ≤ adaHarmonic n a := by
        have hterm : ∀ j : Fin K,
            (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ min (n a : ℝ) (√((n a : ℝ) * (n j : ℝ))) := by
          intro j
          obtain ⟨_, hj_ge, _⟩ := tail_count_ge_one hT hn₀ hle j
          refine le_min ha_ge ?_
          rw [Real.le_sqrt' (by positivity), sq]
          exact mul_le_mul ha_ge hj_ge (by positivity) ha_pos.le
        calc (T : ℝ) / (4 * (K : ℝ))
            = (K : ℝ) * ((T : ℝ) / (4 * (K : ℝ) ^ 2)) := by field_simp [hK_pos.ne']
          _ = ∑ _j : Fin K, (T : ℝ) / (4 * (K : ℝ) ^ 2) := by simp
          _ ≤ adaHarmonic n a := Finset.sum_le_sum fun j _ ↦ hterm j
      have hHa_pos : 0 < adaHarmonic n a := lt_of_lt_of_le (by positivity) hHa_lb
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hHa_pos]
      calc (T : ℝ)
          = (4 * (K : ℝ)) * ((T : ℝ) / (4 * (K : ℝ))) := by field_simp [hK_pos.ne']
        _ ≤ (4 * (K : ℝ)) * adaHarmonic n a := mul_le_mul_of_nonneg_left hHa_lb (by positivity)

/-- Anytime-MOSS is pointwise dominated by Vanilla-MOSS whenever `0 < n a` and `∑ b, n b ≤ T`. -/
theorem ucbAnytimeMOSS_le_ucbVanillaMOSS [NeZero K] {T : ℕ} {a : Fin K} {m : Fin K → ℝ}
    {n : Fin K → ℕ} (hna : 0 < n a) (hsum : ∑ b : Fin K, n b ≤ T) :
    ucbAnytimeMOSS T a m n ≤ ucbVanillaMOSS T a m n := by
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (NeZero.pos K)
  have ha_pos : (0 : ℝ) < (n a : ℝ) := Nat.cast_pos.mpr hna
  have ht_pos : (0 : ℝ) < ∑ b : Fin K, (n b : ℝ) :=
    lt_of_lt_of_le ha_pos (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ a))
  have ht_le_T : ∑ b : Fin K, (n b : ℝ) ≤ (T : ℝ) := by exact_mod_cast hsum
  have hratio : (∑ b : Fin K, (n b : ℝ)) / ((K : ℝ) * (n a : ℝ)) ≤ (T : ℝ) / (n a : ℝ) := by
    calc (∑ b : Fin K, (n b : ℝ)) / ((K : ℝ) * (n a : ℝ))
        ≤ (T : ℝ) / ((K : ℝ) * (n a : ℝ)) := div_le_div_of_nonneg_right ht_le_T (by positivity)
      _ ≤ (T : ℝ) / (1 * (n a : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right hK_ge1 ha_pos.le)
      _ = (T : ℝ) / (n a : ℝ) := by rw [one_mul]
  rw [ucbAnytimeMOSS_def, ucbVanillaMOSS_def]
  dsimp only
  refine add_le_add le_rfl (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ ha_pos.le))
  exact max_le_max le_rfl (Real.log_le_log (by positivity) hratio)

end StructuralProperties

section InstabilityCorollaries

/-- Instability of MOSS under sub-horizon stability at `T / (2 * K)`. -/
theorem cor_instab_MOSS {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν) (hσ_pos : 0 < √(variance id ν))
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s))
    (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (hsub : IsStableBandit P
      (fun T a ω ↦ pullCount (runOptimismAct ucbMOSS T tape tie) a (T / (2 * K)) ω)) :
    ¬ IsStableBandit P (fun T a ω ↦ pullCount (runOptimismAct ucbMOSS T tape tie) a T ω) :=
  thm_Instability hK hsubG hσ_pos htie htape_law htie_law htape_indep htie_indep hjoint_indep
    ucbMOSS ucbMOSS_isMeasurableUCB ucbMOSS_isSymmetricUCB ucbMOSS_isNonPulledAntitone
    ucbMOSS_hasTailSandwich hsub

/-- Unconditional instability of Anytime-MOSS via `thm_anytime_instability` using Vanilla-MOSS
as the `(A2)`/`(A3)` upper envelope. -/
theorem cor_instab_AnytimeMOSS {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν) (hσ_pos : 0 < √(variance id ν))
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s))
    (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P) :
    ¬ IsStableBandit P
      (fun T a ω ↦ pullCount (runOptimismAct ucbAnytimeMOSS T tape tie) a T ω) := by
  refine thm_anytime_instability hK hsubG hσ_pos htie htape_law htie_law htape_indep htie_indep
    hjoint_indep ucbAnytimeMOSS ucbVanillaMOSS ucbAnytimeMOSS_isMeasurableUCB
    ucbAnytimeMOSS_isSymmetricUCB ucbAnytimeMOSS_isHorizonIndepUCB
    ucbVanillaMOSS_isNonPulledAntitone zero_lt_one (fun _ _ ↦ Set.mem_univ _)
    ((hasTailSandwichOn_univ_iff _ _ _ _).mpr ucbAnytimeMOSS_hasTailSandwich)
    ((hasTailSandwichOn_univ_iff _ _ _ _).mpr ucbVanillaMOSS_hasTailSandwich)
    (T₀'' := 4 * K ^ 2) ?_
  intro T hT a m n _ hn _ hsum
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hT_ge : 4 * (K : ℝ) ^ 2 ≤ (T : ℝ) := by exact_mod_cast hT
  have ha_ge1 : (1 : ℝ) ≤ (n a : ℝ) := ((one_le_div (by positivity)).mpr hT_ge).trans (hn a)
  have ha_pos : 0 < n a := Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one ha_ge1)
  exact ucbAnytimeMOSS_le_ucbVanillaMOSS ha_pos hsum

/-- Instability of Vanilla-MOSS under sub-horizon stability at `T / (2 * K)`. -/
theorem cor_instab_VanillaMOSS {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν) (hσ_pos : 0 < √(variance id ν))
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s))
    (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (hsub : IsStableBandit P
      (fun T a ω ↦ pullCount (runOptimismAct ucbVanillaMOSS T tape tie) a (T / (2 * K)) ω)) :
    ¬ IsStableBandit P
      (fun T a ω ↦ pullCount (runOptimismAct ucbVanillaMOSS T tape tie) a T ω) :=
  thm_Instability hK hsubG hσ_pos htie htape_law htie_law htape_indep htie_indep hjoint_indep
    ucbVanillaMOSS ucbVanillaMOSS_isMeasurableUCB ucbVanillaMOSS_isSymmetricUCB
    ucbVanillaMOSS_isNonPulledAntitone ucbVanillaMOSS_hasTailSandwich hsub

/-- Instability of OC-UCB (`eps > 0`) under sub-horizon stability at `T / (2 * K)`. -/
theorem cor_instab_OCUCB {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν) (hσ_pos : 0 < √(variance id ν))
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s))
    (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    {eps : ℝ} (heps : 0 < eps)
    (hsub : IsStableBandit P
      (fun T a ω ↦ pullCount (runOptimismAct (ucbOCUCB eps) T tape tie) a (T / (2 * K)) ω)) :
    ¬ IsStableBandit P
      (fun T a ω ↦ pullCount (runOptimismAct (ucbOCUCB eps) T tape tie) a T ω) :=
  thm_Instability hK hsubG hσ_pos htie htape_law htie_law htape_indep htie_indep hjoint_indep
    (ucbOCUCB eps) (ucbOCUCB_isMeasurableUCB eps) (ucbOCUCB_isSymmetricUCB eps)
    (ucbOCUCB_isNonPulledAntitone heps) (ucbOCUCB_hasTailSandwich heps) hsub

/-- Instability of ADA-UCB under sub-horizon stability at `T / (2 * K)`. -/
theorem cor_instab_ADAUCB {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν) (hσ_pos : 0 < √(variance id ν))
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s))
    (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (hsub : IsStableBandit P
      (fun T a ω ↦ pullCount (runOptimismAct ucbADAUCB T tape tie) a (T / (2 * K)) ω)) :
    ¬ IsStableBandit P (fun T a ω ↦ pullCount (runOptimismAct ucbADAUCB T tape tie) a T ω) :=
  thm_Instability hK hsubG hσ_pos htie htape_law htie_law htape_indep htie_indep hjoint_indep
    ucbADAUCB ucbADAUCB_isMeasurableUCB ucbADAUCB_isSymmetricUCB ucbADAUCB_isNonPulledAntitone
    ucbADAUCB_hasTailSandwich hsub

end InstabilityCorollaries

end Papers.arxiv_2511_18750

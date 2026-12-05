module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Stephenson, Alex Newcombe, Eric
   Piette, Dennis Soemers, "Best Agent Identification for General Game Playing",
   arXiv:2507.00451 (v1), https://arxiv.org/abs/2507.00451. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00451.Witnesses

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Finite-Time Halting Witness for 1-Pull-Initialized `RCP + PAC`

Proves almost-sure finite-time confidence-interval separation (`IsSeparatedAt`) and jointly
instantiates every fixed-confidence guarantee (`rcpPACInit_prob_uniformCoverageEvent_ge`,
`rcpPACInit_prob_exists_notMem_optimalArms_le`, `rcpPACInit_avgProbError_le`,
`rcpPACInit_prob_simpleRegret_eq_zero_ge`, `rcpPACInit_expectedSimpleRegret_le`) on the
unequal-arm scaled-Bernoulli environment `ggpSepEnv` (`ggpSeparatedDemo_rcpPACInit_nonvacuous`).

## Main declarations

* `Papers.«arxiv-2507.00451».ggpSeparatedDemo_rcpPACInit_nonvacuous`: Joint non-vacuity and
  almost-sure finite-time stopping witness on `ggpSepEnv` for every `δ ∈ (0, 1)`.

## Source correspondence

* Section 5.3 (1-pull initialization) & Appendix D (`\label{app:pac}`): end-to-end halting and
  fixed-confidence PAC instantiation on `ggpSepEnv`.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2507_00451

section SeparatedWitnessProofs

private lemma ggpSep_empiricalMean_opt {δ : ℝ} {ω : GgpDemoSampleSpace} {t : ℕ} (ht : 5 ≤ t)
    (m : Fin 2) :
    empiricalMean (rcpPACInitPullSeq δ (fun m' k' s ↦ ggpSepRewards m' k' s ω))
        (fun m' k' s ↦ ggpSepRewards m' k' s ω) t m (ggpSepOptIdx m) ∈
      Set.Icc (7 / 8 : ℝ) (15 / 16) := by
  let X := fun m' k' s ↦ ggpSepRewards m' k' s ω
  let I := rcpPACInitPullSeq δ X
  have hp : 1 ≤ pullCount I t m (ggpSepOptIdx m) :=
    one_le_pullCount_rcpPACInitPullSeq δ X (by rwa [totalArms_ggpArmCounts]) m (ggpSepOptIdx m)
  rw [empiricalMean_def]
  exact sampleMean_mem_Icc_of_forall (fun s ↦ ggpSepRewards_mem_Icc_opt m s ω) hp

private lemma ggpSep_empiricalMean_sub {δ : ℝ} {ω : GgpDemoSampleSpace} {t : ℕ} (ht : 5 ≤ t)
    (m : Fin 2) {k : Fin (ggpArmCounts m)} (hk : k ≠ ggpSepOptIdx m) :
    empiricalMean (rcpPACInitPullSeq δ (fun m' k' s ↦ ggpSepRewards m' k' s ω))
        (fun m' k' s ↦ ggpSepRewards m' k' s ω) t m k ∈
      Set.Icc (1 / 16 : ℝ) (1 / 8) := by
  let X := fun m' k' s ↦ ggpSepRewards m' k' s ω
  let I := rcpPACInitPullSeq δ X
  have hp : 1 ≤ pullCount I t m k :=
    one_le_pullCount_rcpPACInitPullSeq δ X (by rwa [totalArms_ggpArmCounts]) m k
  rw [empiricalMean_def]
  exact sampleMean_mem_Icc_of_forall (fun s ↦ ggpSepRewards_mem_Icc_sub hk s ω) hp

private lemma ggpSep_empiricalBestMean_eq {δ : ℝ} {ω : GgpDemoSampleSpace} {t : ℕ} (ht : 5 ≤ t)
    (m : Fin 2) :
    let X := fun m' k' s ↦ ggpSepRewards m' k' s ω
    let I := rcpPACInitPullSeq δ X
    empiricalBestMean (empiricalMean I X t m) = empiricalMean I X t m (ggpSepOptIdx m) := by
  intro X I
  refine le_antisymm ?_ (le_empiricalBestMean _ _)
  rw [empiricalBestMean_def]
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  by_cases hk : k = ggpSepOptIdx m
  · subst hk; rfl
  · exact (ggpSep_empiricalMean_sub ht m hk (δ := δ) (ω := ω)).2.trans
      ((by norm_num : (1 / 8 : ℝ) ≤ 7 / 8).trans
        (ggpSep_empiricalMean_opt ht m (δ := δ) (ω := ω)).1)

private lemma ggpSep_recommend_eq {δ : ℝ} {ω : GgpDemoSampleSpace} {t : ℕ} (ht : 5 ≤ t)
    (m : Fin 2) :
    rcpPACInitRecommend δ (fun m' k' s ↦ ggpSepRewards m' k' s ω) t m = ggpSepOptIdx m := by
  rw [rcpPACInitRecommend_def, defaultChooseInBandit_eq_iff]
  refine ⟨fun j ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hj : j = ggpSepOptIdx m
    · subst hj; rfl
    · exact (ggpSep_empiricalMean_sub ht m hj (δ := δ) (ω := ω)).2.trans
        ((by norm_num : (1 / 8 : ℝ) ≤ 7 / 8).trans
          (ggpSep_empiricalMean_opt ht m (δ := δ) (ω := ω)).1)
  · have hne : i ≠ ggpSepOptIdx m := Fin.ne_of_lt hi
    exact not_forall.mpr ⟨ggpSepOptIdx m, not_le_of_gt
      ((ggpSep_empiricalMean_sub ht m hne (δ := δ) (ω := ω)).2.trans_lt
        ((by norm_num : (1 / 8 : ℝ) < 7 / 8).trans_le
          (ggpSep_empiricalMean_opt ht m (δ := δ) (ω := ω)).1))⟩

private noncomputable def sepStepLog (δ : ℝ) (t : ℕ) : ℝ :=
  Real.log (5 * Real.pi ^ 2 / (3 * δ)) + 2 * Real.log ((t + 1 : ℕ) : ℝ)

private lemma sepStepLog_eq (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (t : ℕ) :
    sepStepLog δ t = Real.log (2 / pacAlphaAdapt δ 5 (t + 1)) := by
  rw [sepStepLog, pacAlphaAdapt_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have ht1 : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have hratio : 2 / (6 * δ / (Real.pi ^ 2 * (5 : ℕ) * ((t + 1 : ℕ) : ℝ) ^ 2)) =
      (5 * Real.pi ^ 2 / (3 * δ)) * ((t + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast; field_simp; ring
  have hfac1 : (5 * Real.pi ^ 2 / (3 * δ)) ≠ 0 :=
    div_ne_zero (by positivity) (by linarith [hδ.1])
  have hfac2 : ((t + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 ht1.ne'
  rw [hratio, Real.log_mul hfac1 hfac2, Real.log_pow]; norm_cast

private lemma one_lt_sepStepLog_const {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 < Real.log (5 * Real.pi ^ 2 / (3 * δ)) := by
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hexp1 : Real.exp 1 < 15 := Real.exp_one_lt_d9.trans (by norm_num)
  have h15 : (15 : ℝ) < 5 * Real.pi ^ 2 / (3 * δ) := by
    rw [lt_div_iff₀ (by linarith [hδ.1])]; nlinarith [hpi2, hδ.2]
  exact (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) (hexp1.trans h15))

private lemma one_lt_sepStepLog {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (t : ℕ) :
    1 < sepStepLog δ t := by
  unfold sepStepLog
  have hlog : 0 ≤ Real.log ((t + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t + 1))
  linarith [one_lt_sepStepLog_const hδ]

private lemma sepStepLog_mono {δ : ℝ} {s t : ℕ} (hst : s ≤ t) :
    sepStepLog δ s ≤ sepStepLog δ t := by
  unfold sepStepLog
  have hs_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  have hle : ((s + 1 : ℕ) : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.add_le_add_right hst 1)
  linarith [Real.log_le_log hs_pos hle]

private lemma sepStepLog_succ_sub_le {δ : ℝ} (s : ℕ) :
    sepStepLog δ (s + 1) - sepStepLog δ s ≤ 2 / ((s + 1 : ℕ) : ℝ) := by
  have hs_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  have hs2_pos : (0 : ℝ) < ((s + 2 : ℕ) : ℝ) := by positivity
  have hdiv : ((s + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) = 1 + 1 / ((s + 1 : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  have hlog : Real.log ((s + 2 : ℕ) : ℝ) - Real.log ((s + 1 : ℕ) : ℝ) ≤
      1 / ((s + 1 : ℕ) : ℝ) := by
    rw [← Real.log_div hs2_pos.ne' hs_pos.ne', hdiv]
    simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((s + 1 : ℕ) : ℝ))
  calc sepStepLog δ (s + 1) - sepStepLog δ s
      = 2 * (Real.log ((s + 2 : ℕ) : ℝ) - Real.log ((s + 1 : ℕ) : ℝ)) := by
          unfold sepStepLog; rw [show (s + 1 + 1 : ℕ) = s + 2 by omega]; ring
    _ ≤ 2 * (1 / ((s + 1 : ℕ) : ℝ)) := by linarith
    _ = 2 / ((s + 1 : ℕ) : ℝ) := by ring

private lemma sepStepLog_ratio {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {N r : ℕ} (hN : 1 ≤ N)
    (hr : N / 4 ≤ r) : sepStepLog δ (16 * N) ≤ 127 * sepStepLog δ r := by
  have h64 : ((16 * N + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ 64 := by
    have hN4 : (N : ℝ) ≤ 4 * (r : ℝ) + 3 := by exact_mod_cast (by omega : N ≤ 4 * r + 3)
    rw [div_le_iff₀ (by positivity)]
    push_cast; linarith
  have hlog64 : Real.log (((16 * N + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) ≤ 63 := by
    calc Real.log (((16 * N + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ))
        ≤ Real.log 64 := Real.log_le_log (by positivity) h64
      _ ≤ 64 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ = 63 := by norm_num
  have hdiff : sepStepLog δ (16 * N) - sepStepLog δ r ≤ 126 := by
    unfold sepStepLog
    have heq : (Real.log (5 * Real.pi ^ 2 / (3 * δ)) + 2 * Real.log ((16 * N + 1 : ℕ) : ℝ)) -
          (Real.log (5 * Real.pi ^ 2 / (3 * δ)) + 2 * Real.log ((r + 1 : ℕ) : ℝ)) =
        2 * (Real.log ((16 * N + 1 : ℕ) : ℝ) - Real.log ((r + 1 : ℕ) : ℝ)) := by ring
    rw [heq, ← Real.log_div (by positivity) (by positivity)]
    linarith
  have hr1 : 1 < sepStepLog δ r := one_lt_sepStepLog hδ r
  linarith

private lemma pacBetaAdapt_succ_eq_sepStepLog {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (t : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    pacBetaAdapt δ 5 (t + 1) n = √(sepStepLog δ t / (2 * (n : ℝ))) := by
  rw [pacBetaAdapt_of_pos _ _ _ hn, sepStepLog_eq δ hδ t]

private lemma rcpPotentialAt_opt_eq {δ : ℝ} {ω : GgpDemoSampleSpace} {t : ℕ} (ht : 5 ≤ t)
    (m : Fin 2) :
    let X := fun m' k' s ↦ ggpSepRewards m' k' s ω
    let I := rcpPACInitPullSeq δ X
    rcpPotentialAt (pacCI δ 5) I X t ⟨m, ggpSepOptIdx m⟩ =
      min (empiricalBestMean (empiricalMean I X t m))
        (pacBetaAdapt δ 5 (t + 1) (pullCount I t m (ggpSepOptIdx m))) := by
  intro X I
  have hp : 1 ≤ pullCount I t m (ggpSepOptIdx m) :=
    one_le_pullCount_rcpPACInitPullSeq δ X (by rwa [totalArms_ggpArmCounts]) m (ggpSepOptIdx m)
  rw [rcpPotentialAt_def]; dsimp only
  rw [ggpSep_empiricalBestMean_eq ht m, regretChangePotential_self, pacCI_def,
    pacInterval_of_ne_zero _ _ _ _ (by omega), pacRawInterval_fst]
  rcases le_or_gt (empiricalMean I X t m (ggpSepOptIdx m))
      (pacBetaAdapt δ 5 (t + 1) (pullCount I t m (ggpSepOptIdx m))) with hle | hlt
  · rw [max_eq_left (by linarith), min_eq_left hle]; ring
  · rw [max_eq_right (by linarith), min_eq_right hlt.le]; ring

private lemma rcpPotentialAt_opt_pos {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ω : GgpDemoSampleSpace}
    {t : ℕ} (ht : 5 ≤ t) (m : Fin 2) :
    let X := fun m' k' s ↦ ggpSepRewards m' k' s ω
    let I := rcpPACInitPullSeq δ X
    0 < rcpPotentialAt (pacCI δ 5) I X t ⟨m, ggpSepOptIdx m⟩ := by
  intro X I
  rw [rcpPotentialAt_opt_eq ht m]
  have hp : 1 ≤ pullCount I t m (ggpSepOptIdx m) :=
    one_le_pullCount_rcpPACInitPullSeq δ X (by rwa [totalArms_ggpArmCounts]) m (ggpSepOptIdx m)
  have hbest_pos : 0 < empiricalBestMean (empiricalMean I X t m) := by
    rw [ggpSep_empiricalBestMean_eq ht m]
    linarith [(ggpSep_empiricalMean_opt ht m (δ := δ) (ω := ω)).1]
  have hβ_pos : 0 < pacBetaAdapt δ 5 (t + 1) (pullCount I t m (ggpSepOptIdx m)) := by
    rw [pacBetaAdapt_succ_eq_sepStepLog hδ t hp]
    have hlog := one_lt_sepStepLog hδ t
    have hn : (0 : ℝ) < pullCount I t m (ggpSepOptIdx m) := Nat.cast_pos.mpr hp
    exact Real.sqrt_pos.mpr (by positivity)
  exact lt_min hbest_pos hβ_pos

private lemma rcpPotentialAt_sub_eq {δ : ℝ} {ω : GgpDemoSampleSpace} {t : ℕ} (ht : 5 ≤ t)
    (m : Fin 2) {k : Fin (ggpArmCounts m)} (hk : k ≠ ggpSepOptIdx m) :
    let X := fun m' k' s ↦ ggpSepRewards m' k' s ω
    let I := rcpPACInitPullSeq δ X
    rcpPotentialAt (pacCI δ 5) I X t ⟨m, k⟩ =
      min 1 (empiricalMean I X t m k + pacBetaAdapt δ 5 (t + 1) (pullCount I t m k)) -
        empiricalBestMean (empiricalMean I X t m) := by
  intro X I
  have hp : 1 ≤ pullCount I t m k :=
    one_le_pullCount_rcpPACInitPullSeq δ X (by rwa [totalArms_ggpArmCounts]) m k
  have hne : empiricalMean I X t m k ≠ empiricalBestMean (empiricalMean I X t m) := by
    rw [ggpSep_empiricalBestMean_eq ht m]
    linarith [(ggpSep_empiricalMean_sub ht m hk (δ := δ) (ω := ω)).2,
      (ggpSep_empiricalMean_opt ht m (δ := δ) (ω := ω)).1]
  rw [rcpPotentialAt_def]; dsimp only
  rw [regretChangePotential_of_ne hne, pacCI_def,
    pacInterval_of_ne_zero _ _ _ _ (by omega), pacRawInterval_snd]

private lemma ggpSep_subarm_pullCount_le {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (ω : GgpDemoSampleSpace) {m N : ℕ} (hm : 600000 ≤ m) (hN : N = m ^ 16)
    (s : ℕ) (hs : s ≤ 16 * N) (p : ArmIndex ggpArmCounts) (hp : p ∈ ggpSepSubArms) :
    pullCount (rcpPACInitPullSeq δ (fun m' k' s ↦ ggpSepRewards m' k' s ω)) s p.1 p.2 ≤
      Nat.floor (sepStepLog δ (16 * N)) + 1 := by
  let X := fun m' k' s ↦ ggpSepRewards m' k' s ω
  let I := rcpPACInitPullSeq δ X
  let B : ℕ := Nat.floor (sepStepLog δ (16 * N)) + 1
  have hL_le_B : sepStepLog δ (16 * N) < (B : ℝ) := by
    dsimp [B]; push_cast; exact Nat.lt_floor_add_one (sepStepLog δ (16 * N))
  have hpk : p.2 ≠ ggpSepOptIdx p.1 := mem_ggpSepSubArms_iff.mp hp
  have hN_ge : m ≤ N := hN ▸ Nat.le_self_pow (by decide) m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  induction s with
  | zero => simp [pullCount_zero]
  | succ r ih =>
    have ihr := ih (Nat.le_of_succ_le hs)
    by_cases hhit : I r = p
    · by_cases hr5 : r < 5
      · have h5B : 5 ≤ B := by
          have hc : 1 < Real.log (5 * Real.pi ^ 2 / (3 * δ)) := one_lt_sepStepLog_const hδ
          have hexp2 : Real.exp 2 < (m : ℝ) := by
            have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
            have he2 : Real.exp 2 < 9 := by
              rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]; nlinarith [Real.exp_pos 1]
            exact he2.trans_le (by exact_mod_cast (by omega : 9 ≤ m))
          have hlogm : 2 < Real.log (m : ℝ) :=
            (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) hexp2)
          have hle16 : (m : ℝ) ≤ ((16 * N + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m ≤ 16 * N + 1)
          have hlog16 : 2 < Real.log ((16 * N + 1 : ℕ) : ℝ) :=
            hlogm.trans_le (Real.log_le_log hm_pos hle16)
          have h5L : (5 : ℝ) ≤ sepStepLog δ (16 * N) := by
            change 5 ≤ Real.log (5 * Real.pi ^ 2 / (3 * δ)) +
              2 * Real.log ((16 * N + 1 : ℕ) : ℝ)
            linarith
          exact_mod_cast (h5L.trans_lt hL_le_B).le
        exact (pullCount_le I (r + 1) p.1 p.2).trans (by omega)
      · have hr_ge5 : 5 ≤ r := Nat.le_of_not_lt hr5
        have hchoose : I r = defaultChooseArm (rcpPotentialAt (pacCI δ 5) I X r) := by
          simpa [I, totalArms_ggpArmCounts] using rcpPACInitPullSeq_eq_chooseArm (t := r) δ X
            (by rw [totalArms_ggpArmCounts]; exact hr_ge5)
        have hle_opt : rcpPotentialAt (pacCI δ 5) I X r ⟨0, ggpSepOptIdx 0⟩ ≤
            rcpPotentialAt (pacCI δ 5) I X r p := by
          rw [← hhit, hchoose]; exact le_defaultChooseArm _ _
        have hpot_pos : 0 < rcpPotentialAt (pacCI δ 5) I X r p :=
          (rcpPotentialAt_opt_pos hδ hr_ge5 0).trans_le hle_opt
        have hsub_eq := rcpPotentialAt_sub_eq hr_ge5 p.1 hpk (δ := δ) (ω := ω)
        rw [hsub_eq] at hpot_pos
        have hmin : empiricalBestMean (empiricalMean I X r p.1) <
            empiricalMean I X r p.1 p.2 + pacBetaAdapt δ 5 (r + 1) (pullCount I r p.1 p.2) := by
          linarith [min_le_right (1 : ℝ)
            (empiricalMean I X r p.1 p.2 + pacBetaAdapt δ 5 (r + 1) (pullCount I r p.1 p.2))]
        have hβ_gt : (3 / 4 : ℝ) < pacBetaAdapt δ 5 (r + 1) (pullCount I r p.1 p.2) := by
          have hmu_s := (ggpSep_empiricalMean_sub hr_ge5 p.1 hpk (δ := δ) (ω := ω)).2
          have hmu_b : (7 / 8 : ℝ) ≤ empiricalBestMean (empiricalMean I X r p.1) := by
            rw [ggpSep_empiricalBestMean_eq hr_ge5 p.1]
            exact (ggpSep_empiricalMean_opt hr_ge5 p.1 (δ := δ) (ω := ω)).1
          linarith
        have hp_pos : 1 ≤ pullCount I r p.1 p.2 :=
          one_le_pullCount_rcpPACInitPullSeq δ X (by rw [totalArms_ggpArmCounts]; exact hr_ge5)
            p.1 p.2
        rw [pacBetaAdapt_succ_eq_sepStepLog hδ r hp_pos] at hβ_gt
        have hsq : (9 / 16 : ℝ) < sepStepLog δ r / (2 * (pullCount I r p.1 p.2 : ℝ)) := by
          have hsq' := (Real.lt_sqrt (by norm_num)).mp hβ_gt
          linarith
        have hp_lt_L : (pullCount I r p.1 p.2 : ℝ) < sepStepLog δ (16 * N) := by
          have hLr : sepStepLog δ r ≤ sepStepLog δ (16 * N) := sepStepLog_mono (by omega)
          have hnp : (0 : ℝ) < pullCount I r p.1 p.2 := Nat.cast_pos.mpr hp_pos
          have h1 : (9 / 8 : ℝ) * (pullCount I r p.1 p.2 : ℝ) < sepStepLog δ r := by
            rw [lt_div_iff₀ (by positivity)] at hsq; linarith
          linarith
        have hp_lt_B : pullCount I r p.1 p.2 + 1 ≤ B :=
          Nat.add_le_add_right (Nat.le_floor hp_lt_L.le) 1
        rw [pullCount_succ]
        split_ifs
        · exact hp_lt_B
        · omega
    · rw [pullCount_succ]
      split_ifs with h
      · exact absurd h hhit
      · omega

private lemma ggpSep_optarm_bounds {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (ω : GgpDemoSampleSpace) {Kω m N : ℕ}
    (hrate : ∀ i : Fin 2, ∀ n, Kω ≤ n → 1 ≤ n →
      |sampleMean (fun s ↦ ggpSepRewards i (ggpSepOptIdx i) s ω) n - 29 / 32| ≤
        1 / √(√(n : ℝ)))
    (hm : 600000 ≤ m) (hKω : Kω < m) (hN : N = m ^ 16)
    (hL_upper : sepStepLog δ (16 * N) ≤ 34 * (m : ℝ))
    {s : ℕ} (hs_lo : 2 * N ≤ s) (hs_hi : s ≤ 16 * N) (i : Fin 2) :
    let X := fun m' k' s ↦ ggpSepRewards m' k' s ω
    let I := rcpPACInitPullSeq δ X
    pacBetaAdapt δ 5 (s + 1) (pullCount I s i (ggpSepOptIdx i)) ≤ 1 / (m : ℝ) ^ 3 ∧
      |empiricalMean I X s i (ggpSepOptIdx i) - 29 / 32| ≤ 1 / (m : ℝ) ^ 3 := by
  intro X I
  let B : ℕ := Nat.floor (sepStepLog δ (16 * N)) + 1
  have hm_pow_ge : ∀ k : ℕ, 1 ≤ k → m ≤ m ^ k := fun k hk ↦
    Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hk) m
  have hN_ge20 : 20 ≤ N := hN ▸ (by omega : 20 ≤ m).trans (hm_pow_ge 16 (by decide))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_r : (600000 : ℝ) ≤ m := by exact_mod_cast hm
  have hB_le : (B : ℝ) ≤ 34 * (m : ℝ) + 1 := by
    have hf : (Nat.floor (sepStepLog δ (16 * N)) : ℝ) ≤ sepStepLog δ (16 * N) :=
      Nat.floor_le (by linarith [one_lt_sepStepLog hδ (16 * N)])
    dsimp [B]; push_cast; linarith
  have hsum_s : ∑ p : ArmIndex ggpArmCounts, pullCount I s p.1 p.2 = s := sum_pullCount I s
  have hsub_sum : ∑ p ∈ ggpSepSubArms, pullCount I s p.1 p.2 ≤ 3 * B := by
    calc ∑ p ∈ ggpSepSubArms, pullCount I s p.1 p.2
        ≤ ∑ _p ∈ ggpSepSubArms, B := Finset.sum_le_sum fun p hp ↦
          ggpSep_subarm_pullCount_le hδ ω hm hN s hs_hi p hp
      _ = 3 * B := by rw [Finset.sum_const, card_ggpSepSubArms, smul_eq_mul]
  have hpart := Finset.sum_sdiff (s₁ := ggpSepSubArms) (s₂ := Finset.univ)
    (f := fun p : ArmIndex ggpArmCounts ↦ pullCount I s p.1 p.2) (Finset.subset_univ _)
  rw [univ_sdiff_ggpSepSubArms, Finset.sum_pair ggpSepOptPair_ne, hsum_s] at hpart
  dsimp only at hpart
  have hm16_ge_m2 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 16 := pow_le_pow_right₀ (by linarith) (by decide)
  have h3B_le_N : 3 * B ≤ N := by
    have h3B_r : (3 * B : ℝ) ≤ 102 * (m : ℝ) + 3 := by linarith
    have hm2 : 102 * (m : ℝ) + 3 ≤ (m : ℝ) ^ 2 := by nlinarith
    have : (3 * B : ℝ) ≤ N := by rw [hN]; push_cast; linarith
    exact_mod_cast this
  have hopt_sum : N ≤ pullCount I s 0 (ggpSepOptIdx 0) + pullCount I s 1 (ggpSepOptIdx 1) := by
    omega
  let eta : ℝ := 1 / (m : ℝ) ^ 3
  let tau : ℝ := 1 / (m : ℝ) ^ 7
  have htau_pos : 0 < tau := by positivity
  have htau_le_eta : tau ≤ eta := by
    dsimp [tau, eta]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by linarith) (by decide))
  have hsqrt_le : √(127 * 2 * sepStepLog δ (16 * N) / (N : ℝ)) ≤ tau := by
    have hN_r : (N : ℝ) = (m : ℝ) ^ 16 := by rw [hN]; push_cast; rfl
    have hnum : 127 * 2 * sepStepLog δ (16 * N) / (N : ℝ) ≤ 8636 / (m : ℝ) ^ 15 := by
      have h127 : 127 * 2 * sepStepLog δ (16 * N) ≤ 8636 * (m : ℝ) := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 127 * 2 * sepStepLog δ (16 * N) * (m : ℝ) ^ 15
          ≤ (8636 * (m : ℝ)) * (m : ℝ) ^ 15 := mul_le_mul_of_nonneg_right h127 (by positivity)
        _ = 8636 * (m : ℝ) ^ 16 := by ring
        _ = 8636 * (N : ℝ) := by rw [← hN_r]
    have h8636 : 8636 / (m : ℝ) ^ 15 ≤ tau ^ 2 := by
      dsimp [tau]
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 8636 * ((m : ℝ) ^ 7) ^ 2
          = 8636 * (m : ℝ) ^ 14 := by ring
        _ ≤ (m : ℝ) * (m : ℝ) ^ 14 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 1 ^ 2 * (m : ℝ) ^ 15 := by ring
    calc √(127 * 2 * sepStepLog δ (16 * N) / (N : ℝ))
        ≤ √(tau ^ 2) := Real.sqrt_le_sqrt (hnum.trans h8636)
      _ = tau := Real.sqrt_sq htau_pos.le
  have hdom : ∀ i₀ : Fin 2, N / 2 ≤ pullCount I s i₀ (ggpSepOptIdx i₀) →
      pacBetaAdapt δ 5 (s + 1) (pullCount I s i (ggpSepOptIdx i)) ≤ tau := by
    intro i₀ hi₀
    by_cases hii : i = i₀
    · subst hii
      have hp_pos : 1 ≤ pullCount I s i (ggpSepOptIdx i) := by omega
      rw [pacBetaAdapt_succ_eq_sepStepLog hδ s hp_pos]
      have hN4_le : (N : ℝ) / 4 ≤ pullCount I s i (ggpSepOptIdx i) := by
        have hN4_nat : N ≤ 4 * pullCount I s i (ggpSepOptIdx i) := by omega
        have hN4_r : (N : ℝ) ≤ 4 * (pullCount I s i (ggpSepOptIdx i) : ℝ) := by
          exact_mod_cast hN4_nat
        linarith
      have hdiv : sepStepLog δ s / (2 * (pullCount I s i (ggpSepOptIdx i) : ℝ)) ≤
          127 * 2 * sepStepLog δ (16 * N) / (N : ℝ) := by
        have hLs : sepStepLog δ s ≤ sepStepLog δ (16 * N) := sepStepLog_mono hs_hi
        have hLpos := one_lt_sepStepLog hδ (16 * N)
        calc sepStepLog δ s / (2 * (pullCount I s i (ggpSepOptIdx i) : ℝ))
            ≤ sepStepLog δ (16 * N) / (2 * ((N : ℝ) / 4)) :=
              div_le_div₀ (zero_le_one.trans hLpos.le) hLs (by positivity) (by linarith)
          _ = 2 * sepStepLog δ (16 * N) / (N : ℝ) := by ring
          _ ≤ 127 * 2 * sepStepLog δ (16 * N) / (N : ℝ) := by gcongr; linarith
      exact (Real.sqrt_le_sqrt hdiv).trans hsqrt_le
    · let S_i := (Finset.range s).filter (fun r ↦ I r = ⟨i₀, ggpSepOptIdx i₀⟩)
      have hSi_card : S_i.card = pullCount I s i₀ (ggpSepOptIdx i₀) :=
        (pullCount_def I s i₀ (ggpSepOptIdx i₀)).symm
      have hSi_ne : S_i.Nonempty := Finset.card_pos.mp (by omega)
      let r := S_i.max' hSi_ne
      have hr_mem : r ∈ S_i := Finset.max'_mem S_i hSi_ne
      have hr_lt : r < s := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
      have hIr : I r = ⟨i₀, ggpSepOptIdx i₀⟩ := (Finset.mem_filter.mp hr_mem).2
      have hcnt_r1 : pullCount I (r + 1) i₀ (ggpSepOptIdx i₀) =
          pullCount I s i₀ (ggpSepOptIdx i₀) := by
        rw [pullCount_def, pullCount_def]; congr 1
        ext u; simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨fun ⟨hu, hIu⟩ ↦ ⟨by omega, hIu⟩, fun ⟨hu, hIu⟩ ↦ ⟨?_, hIu⟩⟩
        exact Nat.lt_succ_of_le (Finset.le_max' S_i u (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hu, hIu⟩))
      have hr_pull : pullCount I r i₀ (ggpSepOptIdx i₀) =
          pullCount I s i₀ (ggpSepOptIdx i₀) - 1 := by
        have := pullCount_succ I r i₀ (ggpSepOptIdx i₀)
        simp [hcnt_r1, hIr] at this; omega
      have hr_ge_N4 : N / 4 ≤ r := by
        have : pullCount I r i₀ (ggpSepOptIdx i₀) ≤ r := pullCount_le I r i₀ (ggpSepOptIdx i₀)
        omega
      have hr_ge5 : 5 ≤ r := by omega
      have hchoose : I r = defaultChooseArm (rcpPotentialAt (pacCI δ 5) I X r) := by
        simpa [I, totalArms_ggpArmCounts] using rcpPACInitPullSeq_eq_chooseArm (t := r) δ X
          (by rw [totalArms_ggpArmCounts]; exact hr_ge5)
      have hpot_le : rcpPotentialAt (pacCI δ 5) I X r ⟨i, ggpSepOptIdx i⟩ ≤
          rcpPotentialAt (pacCI δ 5) I X r ⟨i₀, ggpSepOptIdx i₀⟩ := by
        rw [← hIr, hchoose]; exact le_defaultChooseArm _ _
      have hi0_pos : 1 ≤ pullCount I r i₀ (ggpSepOptIdx i₀) := by omega
      have hi_pos : 1 ≤ pullCount I r i (ggpSepOptIdx i) :=
        one_le_pullCount_rcpPACInitPullSeq δ X (by rw [totalArms_ggpArmCounts]; exact hr_ge5)
          i (ggpSepOptIdx i)
      have hpot_i0_le : rcpPotentialAt (pacCI δ 5) I X r ⟨i₀, ggpSepOptIdx i₀⟩ ≤
          √(2 * sepStepLog δ r / (N : ℝ)) := by
        rw [rcpPotentialAt_opt_eq hr_ge5 i₀, pacBetaAdapt_succ_eq_sepStepLog hδ r hi0_pos]
        refine (min_le_right _ _).trans (Real.sqrt_le_sqrt ?_)
        have hN4 : (N : ℝ) / 4 ≤ pullCount I r i₀ (ggpSepOptIdx i₀) := by
          have hN4_nat : N ≤ 4 * pullCount I r i₀ (ggpSepOptIdx i₀) := by omega
          have hN4_r : (N : ℝ) ≤ 4 * (pullCount I r i₀ (ggpSepOptIdx i₀) : ℝ) := by
            exact_mod_cast hN4_nat
          linarith
        have hLr := (one_lt_sepStepLog hδ r).le
        calc sepStepLog δ r / (2 * (pullCount I r i₀ (ggpSepOptIdx i₀) : ℝ))
            ≤ sepStepLog δ r / (2 * ((N : ℝ) / 4)) :=
              div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
          _ = 2 * sepStepLog δ r / (N : ℝ) := by ring
      have hr_lt_78 : √(2 * sepStepLog δ r / (N : ℝ)) < 7 / 8 := by
        have h1 : 2 * sepStepLog δ r / (N : ℝ) ≤ 68 / (m : ℝ) ^ 15 := by
          have hLs : sepStepLog δ r ≤ sepStepLog δ (16 * N) := sepStepLog_mono (by omega)
          have h2r : 2 * sepStepLog δ r ≤ 68 * (m : ℝ) := by linarith
          have hN_r : (N : ℝ) = (m : ℝ) ^ 16 := by rw [hN]; push_cast; rfl
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc 2 * sepStepLog δ r * (m : ℝ) ^ 15
              ≤ (68 * (m : ℝ)) * (m : ℝ) ^ 15 := mul_le_mul_of_nonneg_right h2r (by positivity)
            _ = 68 * (m : ℝ) ^ 16 := by ring
            _ = 68 * (N : ℝ) := by rw [← hN_r]
        have h68 : 68 / (m : ℝ) ^ 15 < (7 / 8 : ℝ) ^ 2 := by
          have hm15 : (600000 : ℝ) ^ 15 ≤ (m : ℝ) ^ 15 :=
            pow_le_pow_left₀ (by norm_num) hm_r 15
          rw [div_lt_iff₀ (by positivity)]; linarith
        calc √(2 * sepStepLog δ r / (N : ℝ))
            < √((7 / 8 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by
              have := one_lt_sepStepLog hδ r; positivity) (h1.trans_lt h68)
          _ = 7 / 8 := Real.sqrt_sq (by norm_num)
      have hpot_i_min : rcpPotentialAt (pacCI δ 5) I X r ⟨i, ggpSepOptIdx i⟩ =
          pacBetaAdapt δ 5 (r + 1) (pullCount I r i (ggpSepOptIdx i)) := by
        rw [rcpPotentialAt_opt_eq hr_ge5 i] at hpot_le ⊢
        have hlt_best : pacBetaAdapt δ 5 (r + 1) (pullCount I r i (ggpSepOptIdx i)) <
            empiricalBestMean (empiricalMean I X r i) := by
          have hbest_ge : (7 / 8 : ℝ) ≤ empiricalBestMean (empiricalMean I X r i) := by
            rw [ggpSep_empiricalBestMean_eq hr_ge5 i]
            exact (ggpSep_empiricalMean_opt hr_ge5 i (δ := δ) (ω := ω)).1
          have hmin_lt : min (empiricalBestMean (empiricalMean I X r i))
              (pacBetaAdapt δ 5 (r + 1) (pullCount I r i (ggpSepOptIdx i))) < 7 / 8 :=
            hpot_le.trans_lt (hpot_i0_le.trans_lt hr_lt_78)
          by_contra hle; push Not at hle
          rw [min_eq_left hle] at hmin_lt
          linarith
        exact min_eq_right hlt_best.le
      have hβr_le : √(sepStepLog δ r / (2 * (pullCount I r i (ggpSepOptIdx i) : ℝ))) ≤
          √(2 * sepStepLog δ r / (N : ℝ)) := by
        rw [← pacBetaAdapt_succ_eq_sepStepLog hδ r hi_pos, ← hpot_i_min]
        exact hpot_le.trans hpot_i0_le
      have hβs_le : pacBetaAdapt δ 5 (s + 1) (pullCount I s i (ggpSepOptIdx i)) ≤
          √(127 * 2 * sepStepLog δ (16 * N) / (N : ℝ)) := by
        have his_pos : 1 ≤ pullCount I s i (ggpSepOptIdx i) :=
          one_le_pullCount_rcpPACInitPullSeq δ X
            (by rw [totalArms_ggpArmCounts]; omega) i (ggpSepOptIdx i)
        have hmono_cnt : pullCount I r i (ggpSepOptIdx i) ≤
            pullCount I s i (ggpSepOptIdx i) :=
          pullCount_monotone I i (ggpSepOptIdx i) hr_lt.le
        rw [pacBetaAdapt_succ_eq_sepStepLog hδ s his_pos]
        refine Real.sqrt_le_sqrt ?_
        have hLrat := sepStepLog_ratio hδ (by omega) hr_ge_N4
        have hLr_pos := one_lt_sepStepLog hδ r
        have hsq_r : sepStepLog δ r / (2 * (pullCount I r i (ggpSepOptIdx i) : ℝ)) ≤
            2 * sepStepLog δ r / (N : ℝ) := by
          have := Real.sq_sqrt (by positivity :
            0 ≤ sepStepLog δ r / (2 * (pullCount I r i (ggpSepOptIdx i) : ℝ)))
          have := Real.sq_sqrt (by positivity : 0 ≤ 2 * sepStepLog δ r / (N : ℝ))
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hβr_le 2
          linarith
        have h1 : sepStepLog δ s / (2 * (pullCount I s i (ggpSepOptIdx i) : ℝ)) ≤
            (127 * sepStepLog δ r) / (2 * (pullCount I r i (ggpSepOptIdx i) : ℝ)) :=
          div_le_div₀ (by positivity) ((sepStepLog_mono hs_hi).trans hLrat)
            (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 hmono_cnt)
        have hLmono : sepStepLog δ r ≤ sepStepLog δ (16 * N) := sepStepLog_mono (by omega)
        have h3 : 127 * (2 * sepStepLog δ r / (N : ℝ)) ≤
            127 * 2 * sepStepLog δ (16 * N) / (N : ℝ) := by
          rw [show 127 * (2 * sepStepLog δ r / (N : ℝ)) = 127 * 2 * sepStepLog δ r / (N : ℝ) by
            ring]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        calc sepStepLog δ s / (2 * (pullCount I s i (ggpSepOptIdx i) : ℝ))
            ≤ (127 * sepStepLog δ r) / (2 * (pullCount I r i (ggpSepOptIdx i) : ℝ)) := h1
          _ = 127 * (sepStepLog δ r / (2 * (pullCount I r i (ggpSepOptIdx i) : ℝ))) := by ring
          _ ≤ 127 * (2 * sepStepLog δ r / (N : ℝ)) := by gcongr
          _ ≤ 127 * 2 * sepStepLog δ (16 * N) / (N : ℝ) := h3
      exact hβs_le.trans hsqrt_le
  have hβ_tau : pacBetaAdapt δ 5 (s + 1) (pullCount I s i (ggpSepOptIdx i)) ≤ tau := by
    by_cases h0 : N / 2 ≤ pullCount I s 0 (ggpSepOptIdx 0)
    · exact hdom 0 h0
    · exact hdom 1 (by omega)
  refine ⟨hβ_tau.trans htau_le_eta, ?_⟩
  have hp_pos : 1 ≤ pullCount I s i (ggpSepOptIdx i) :=
    one_le_pullCount_rcpPACInitPullSeq δ X
      (by rw [totalArms_ggpArmCounts]; omega) i (ggpSepOptIdx i)
  rw [pacBetaAdapt_succ_eq_sepStepLog hδ s hp_pos] at hβ_tau
  have hcnt_ge : m ^ 12 ≤ pullCount I s i (ggpSepOptIdx i) := by
    have hsq : sepStepLog δ s / (2 * (pullCount I s i (ggpSepOptIdx i) : ℝ)) ≤ tau ^ 2 := by
      have := Real.sq_sqrt (by
        have := one_lt_sepStepLog hδ s; positivity :
        0 ≤ sepStepLog δ s / (2 * (pullCount I s i (ggpSepOptIdx i) : ℝ)))
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hβ_tau 2
      linarith
    have h1_lt : 1 / (2 * (pullCount I s i (ggpSepOptIdx i) : ℝ)) ≤ 1 / (m : ℝ) ^ 14 := by
      have hLs1 : 1 ≤ sepStepLog δ s := (one_lt_sepStepLog hδ s).le
      have hnp : (0 : ℝ) < pullCount I s i (ggpSepOptIdx i) := Nat.cast_pos.mpr hp_pos
      have : 1 / (2 * (pullCount I s i (ggpSepOptIdx i) : ℝ)) ≤
          sepStepLog δ s / (2 * (pullCount I s i (ggpSepOptIdx i) : ℝ)) :=
        div_le_div_of_nonneg_right hLs1 (by positivity)
      have htau2 : tau ^ 2 = 1 / (m : ℝ) ^ 14 := by dsimp [tau]; ring
      linarith
    have hm14_le : (m : ℝ) ^ 14 ≤ 2 * (pullCount I s i (ggpSepOptIdx i) : ℝ) := by
      rwa [one_div_le_one_div (by positivity) (by positivity)] at h1_lt
    have hm14_nat : m ^ 14 ≤ 2 * pullCount I s i (ggpSepOptIdx i) := by exact_mod_cast hm14_le
    have hm2_ge : 2 * m ^ 12 ≤ m ^ 14 := by
      have h2m : 2 ≤ m ^ 2 := (by omega : 2 ≤ m).trans (hm_pow_ge 2 (by decide))
      calc 2 * m ^ 12 ≤ m ^ 2 * m ^ 12 := Nat.mul_le_mul_right _ h2m
        _ = m ^ 14 := by ring
    omega
  have hcnt_ge_K : Kω ≤ pullCount I s i (ggpSepOptIdx i) := hKω.le.trans
    ((hm_pow_ge 12 (by decide)).trans hcnt_ge)
  have hdev := hrate i (pullCount I s i (ggpSepOptIdx i)) hcnt_ge_K hp_pos
  have hrad_le : 1 / √(√((pullCount I s i (ggpSepOptIdx i) : ℝ))) ≤ eta := by
    have hm12_r : (m : ℝ) ^ 12 ≤ (pullCount I s i (ggpSepOptIdx i) : ℝ) := by
      exact_mod_cast hcnt_ge
    have hsq1 : (m : ℝ) ^ 6 ≤ √(pullCount I s i (ggpSepOptIdx i) : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (m : ℝ) ^ 6)]
      exact Real.sqrt_le_sqrt (by linarith [show ((m : ℝ) ^ 6) ^ 2 = (m : ℝ) ^ 12 by ring])
    have hsq2 : (m : ℝ) ^ 3 ≤ √(√((pullCount I s i (ggpSepOptIdx i) : ℝ))) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (m : ℝ) ^ 3)]
      exact Real.sqrt_le_sqrt (by linarith [show ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 6 by ring])
    dsimp [eta]
    exact (one_div_le_one_div (by positivity) (by positivity)).mpr hsq2
  rw [empiricalMean_def]
  exact hdev.trans hrad_le

private lemma sep_m_step_bound {m : ℕ} (hm : 600000 ≤ m) :
    103 * (m : ℝ) / (m : ℝ) ^ 16 < 2 / (205 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_r : (600000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm14 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 14 := pow_le_pow_right₀ (by linarith) (by decide)
  have h21115 : (103 : ℝ) * 205 < 2 * (m : ℝ) ^ 14 := by nlinarith only [hm14, hm_r]
  have h205 : (103 : ℝ) * 205 * (m : ℝ) ^ 2 < 2 * (m : ℝ) ^ 16 := by
    calc (103 : ℝ) * 205 * (m : ℝ) ^ 2
        < (2 * (m : ℝ) ^ 14) * (m : ℝ) ^ 2 := mul_lt_mul_of_pos_right h21115 (pow_pos hm_pos 2)
      _ = 2 * (m : ℝ) ^ 16 := by ring
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma ggpSep_eventually_separated_of_rate (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {ω : GgpDemoSampleSpace} {Kω : ℕ}
    (hrate : ∀ i : Fin 2, ∀ n, Kω ≤ n → 1 ≤ n →
      |sampleMean (fun s ↦ ggpSepRewards i (ggpSepOptIdx i) s ω) n - 29 / 32| ≤
        1 / √(√(n : ℝ))) :
    ∃ t, 1 ≤ t ∧ IsSeparatedAt
      (fun m k ↦ (armPacInterval δ
        (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ ggpSepRewards m' k' s ω'))
        ggpSepRewards ω t m k).1)
      (fun m k ↦ (armPacInterval δ
        (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ ggpSepRewards m' k' s ω'))
        ggpSepRewards ω t m k).2)
      (rcpPACInitRecommend δ (fun m' k' s ↦ ggpSepRewards m' k' s ω) t) := by
  let X := fun m' k' s ↦ ggpSepRewards m' k' s ω
  let I := rcpPACInitPullSeq δ X
  let c₀ : ℝ := Real.log (5 * Real.pi ^ 2 / (3 * δ))
  let m : ℕ := max 600000 (max (Nat.ceil c₀ + 1) (Kω + 1))
  let N : ℕ := m ^ 16
  have hm_ge : (600000 : ℕ) ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_r : (600000 : ℝ) ≤ m := by exact_mod_cast hm_ge
  have hKω_lt : Kω < m := by
    have : Kω + 1 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    omega
  have hc₀_le : c₀ ≤ m := by
    have hceil : c₀ ≤ (Nat.ceil c₀ : ℝ) := Nat.le_ceil c₀
    have hnat : Nat.ceil c₀ + 1 ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    have hnat_r : (Nat.ceil c₀ : ℝ) ≤ m := by exact_mod_cast (by omega : Nat.ceil c₀ ≤ m)
    exact hceil.trans hnat_r
  have hm_pow_ge : ∀ k : ℕ, 1 ≤ k → m ≤ m ^ k := fun k hk ↦
    Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hk) m
  have hN_ge5 : 5 ≤ N := (by omega : 5 ≤ m).trans (hm_pow_ge 16 (by decide))
  have hN_ge1 : 1 ≤ N := by omega
  have hL_upper : sepStepLog δ (16 * N) ≤ 34 * (m : ℝ) := by
    change c₀ + 2 * Real.log (((16 * N + 1 : ℕ) : ℝ)) ≤ 34 * (m : ℝ)
    have h17 : ((16 * N + 1 : ℕ) : ℝ) ≤ (17 : ℝ) * (m : ℝ) ^ 16 := by
      push_cast [N]
      have h1N : (1 : ℝ) ≤ (m : ℝ) ^ 16 := by exact_mod_cast (by omega : 1 ≤ m ^ 16)
      linarith
    have hlog_17 : Real.log ((16 * N + 1 : ℕ) : ℝ) ≤ Real.log 17 + 16 * Real.log (m : ℝ) := by
      calc Real.log ((16 * N + 1 : ℕ) : ℝ)
          ≤ Real.log ((17 : ℝ) * (m : ℝ) ^ 16) := Real.log_le_log (by positivity) h17
        _ = Real.log 17 + Real.log ((m : ℝ) ^ 16) :=
            Real.log_mul (by norm_num) (pow_ne_zero 16 hm_pos.ne')
        _ = Real.log 17 + 16 * Real.log (m : ℝ) := by rw [Real.log_pow]; norm_cast
    have h16 : Real.log (17 : ℝ) ≤ 16 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17)]
    have hm_log : Real.log (m : ℝ) ≤ (m : ℝ) - 1 := Real.log_le_sub_one_of_pos hm_pos
    linarith
  let B : ℕ := Nat.floor (sepStepLog δ (16 * N)) + 1
  have hB_le : (B : ℝ) ≤ 34 * (m : ℝ) + 1 := by
    have hf : (Nat.floor (sepStepLog δ (16 * N)) : ℝ) ≤ sepStepLog δ (16 * N) :=
      Nat.floor_le (by linarith [one_lt_sepStepLog hδ (16 * N)])
    dsimp [B]; push_cast; linarith
  let eta : ℝ := 1 / (m : ℝ) ^ 3
  have heta_pos : 0 < eta := by positivity
  let eps : ℝ := 3 / (m : ℝ) ^ 3
  have hm_pow3 : (600000 : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hm_r 3
  have heps_small : eps < 1 / 64 := by
    dsimp [eps]; rw [div_lt_iff₀ (by positivity)]; linarith
  have heta_le_eps : eta ≤ eps := by dsimp [eta, eps]; gcongr; norm_num
  let K_bins : ℕ := 6 * B + 1
  let a_start : ℝ := sepStepLog δ (2 * N)
  let a_end : ℝ := sepStepLog δ (16 * N)
  let w : ℝ := (a_end - a_start) / (K_bins : ℝ)
  have hexp_half : Real.exp (1 / 2) < 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith [Real.exp_pos (1 / 2)]
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 :=
    (Real.log_exp (1 / 2)).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hexp_half)
  have ha_diff : 2 < a_end - a_start := by
    have hdiv : ((16 * N + 1 : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ) ≥ 4 := by
      rw [ge_iff_le, le_div_iff₀ (by positivity)]
      push_cast; linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN_ge1]
    have hlog4 : (1 : ℝ) < Real.log (((16 * N + 1 : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) := by
      calc (1 : ℝ) = 2 * (1 / 2) := by ring
        _ < 2 * Real.log 2 := by linarith
        _ = Real.log ((2 : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
        _ = Real.log 4 := by norm_num
        _ ≤ Real.log (((16 * N + 1 : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) :=
            Real.log_le_log (by norm_num) hdiv
    change 2 < (c₀ + 2 * Real.log ((16 * N + 1 : ℕ) : ℝ)) -
        (c₀ + 2 * Real.log ((2 * N + 1 : ℕ) : ℝ))
    rw [show (c₀ + 2 * Real.log ((16 * N + 1 : ℕ) : ℝ)) -
          (c₀ + 2 * Real.log ((2 * N + 1 : ℕ) : ℝ)) =
        2 * (Real.log ((16 * N + 1 : ℕ) : ℝ) - Real.log ((2 * N + 1 : ℕ) : ℝ)) by ring,
      ← Real.log_div (by positivity) (by positivity)]
    linarith
  have hw_pos : 0 < w := div_pos (by linarith) (by positivity)
  have hw_lb : 2 / (205 * (m : ℝ)) < w := by
    have hKb : (K_bins : ℝ) ≤ 205 * (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      push_cast [K_bins]; linarith
    calc 2 / (205 * (m : ℝ)) ≤ 2 / (K_bins : ℝ) :=
        div_le_div_of_nonneg_left zero_le_two (by positivity) hKb
      _ < (a_end - a_start) / (K_bins : ℝ) :=
        div_lt_div_of_pos_right ha_diff (by positivity)
  let gFixed : ArmIndex ggpArmCounts → ℕ → ℝ :=
    fun p n ↦ 29 / 32 - sampleMean (fun r ↦ X p.1 p.2 r) n
  let loBad : ArmIndex ggpArmCounts → ℕ → ℝ := fun p n ↦ 2 * (n : ℝ) * (gFixed p n - eps) ^ 2
  let hiBad : ArmIndex ggpArmCounts → ℕ → ℝ := fun p n ↦ 2 * (n : ℝ) * (gFixed p n + eps) ^ 2
  have hgFixed_mem : ∀ p ∈ ggpSepSubArms, ∀ n, 1 ≤ n →
      gFixed p n ∈ Set.Icc (25 / 32 : ℝ) (27 / 32) := by
    intro p hp n hn
    have hpk : p.2 ≠ ggpSepOptIdx p.1 := mem_ggpSepSubArms_iff.mp hp
    have hsm := sampleMean_mem_Icc_of_forall (fun r ↦ ggpSepRewards_mem_Icc_sub hpk r ω) hn
    dsimp only [gFixed, X]
    constructor <;> linarith [hsm.1, hsm.2]
  have hbad_width : ∀ p ∈ ggpSepSubArms, ∀ n ∈ Finset.Icc 1 B, hiBad p n - loBad p n < w := by
    intro p hp n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnB : n ≤ B := (Finset.mem_Icc.mp hn).2
    have hg := hgFixed_mem p hp n hn1
    have hdiff : hiBad p n - loBad p n = 8 * (n : ℝ) * gFixed p n * eps := by
      dsimp [hiBad, loBad]; ring
    have hnB_r : (n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnB
    have hn_r : (n : ℝ) ≤ 34 * (m : ℝ) + 1 := hnB_r.trans hB_le
    have h1 : 8 * (n : ℝ) * gFixed p n * eps ≤ 8 * (34 * (m : ℝ) + 1) * 1 * (3 / (m : ℝ) ^ 3) := by
      have hpos1 : 0 ≤ 8 * (n : ℝ) := by positivity
      have hg1 : gFixed p n ≤ 1 := hg.2.trans (by norm_num)
      calc 8 * (n : ℝ) * gFixed p n * eps
          ≤ 8 * (n : ℝ) * 1 * eps := by gcongr
        _ ≤ 8 * (34 * (m : ℝ) + 1) * 1 * (3 / (m : ℝ) ^ 3) := by gcongr
    have h2 : 8 * (34 * (m : ℝ) + 1) * 1 * (3 / (m : ℝ) ^ 3) < 2 / (205 * (m : ℝ)) := by
      have hnum : (8 * (34 * (m : ℝ) + 1) * 1 * 3) * (205 * (m : ℝ)) < 2 * (m : ℝ) ^ 3 := by
        have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm_r]
        nlinarith only [hm_r, hm_le_sq]
      rw [show 8 * (34 * (m : ℝ) + 1) * 1 * (3 / (m : ℝ) ^ 3) =
          (8 * (34 * (m : ℝ) + 1) * 1 * 3) / (m : ℝ) ^ 3 by ring,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      exact hnum
    linarith [hdiff, h1, h2, hw_lb]
  let badBins : ArmIndex ggpArmCounts → ℕ → Finset (Fin K_bins) := fun p n ↦
    let z₀ := Int.floor ((loBad p n - a_start) / w)
    Finset.univ.filter (fun j : Fin K_bins ↦ (j.val : ℤ) = z₀ ∨ (j.val : ℤ) = z₀ + 1)
  have hbadBins_card : ∀ p n, (badBins p n).card ≤ 2 := fun p n ↦ by
    let z₀ := Int.floor ((loBad p n - a_start) / w)
    have hinj : Set.InjOn (fun j : Fin K_bins ↦ (j.val : ℤ)) (badBins p n) := by
      intro j₁ _ j₂ _ hEq; exact Fin.ext (Int.ofNat.inj hEq)
    have himg : Set.MapsTo (fun j : Fin K_bins ↦ (j.val : ℤ)) (badBins p n)
        (({z₀, z₀ + 1} : Finset ℤ) : Set ℤ) := fun j hj ↦ by
      dsimp [badBins] at hj
      rw [Finset.mem_coe, Finset.mem_filter] at hj
      simpa using hj.2
    exact (Finset.card_le_card_of_injOn (fun j : Fin K_bins ↦ (j.val : ℤ)) himg hinj).trans
      (Finset.card_le_two)
  let allBad : Finset (Fin K_bins) :=
    (ggpSepSubArms ×ˢ Finset.Icc 1 B).biUnion fun pn ↦ badBins pn.1 pn.2
  have hallBad_lt : allBad.card < K_bins := by
    have h1 : allBad.card ≤ ∑ pn ∈ ggpSepSubArms ×ˢ Finset.Icc 1 B, (badBins pn.1 pn.2).card :=
      Finset.card_biUnion_le
    have h2 : ∑ pn ∈ ggpSepSubArms ×ˢ Finset.Icc 1 B, (badBins pn.1 pn.2).card ≤
        (ggpSepSubArms ×ˢ Finset.Icc 1 B).card * 2 := by
      calc ∑ pn ∈ ggpSepSubArms ×ˢ Finset.Icc 1 B, (badBins pn.1 pn.2).card
          ≤ ∑ _pn ∈ ggpSepSubArms ×ˢ Finset.Icc 1 B, 2 :=
            Finset.sum_le_sum fun pn _ ↦ hbadBins_card pn.1 pn.2
        _ = (ggpSepSubArms ×ˢ Finset.Icc 1 B).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    have h3 : (ggpSepSubArms ×ˢ Finset.Icc 1 B).card = 3 * B := by
      rw [Finset.card_product, card_ggpSepSubArms, Nat.card_Icc]; omega
    omega
  have hclean_ne : (Finset.univ \ allBad : Finset (Fin K_bins)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : (Finset.univ : Finset (Fin K_bins)) ⊆ allBad :=
      Finset.sdiff_eq_empty_iff_subset.mp hempty
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_fin] at hcard; omega
  obtain ⟨j₀, hj₀⟩ := hclean_ne
  rw [Finset.mem_sdiff] at hj₀
  let leftB : ℝ := a_start + (j₀.val : ℝ) * w
  let rightB : ℝ := a_start + ((j₀.val : ℝ) + 1) * w
  have hleft_ge : a_start ≤ leftB := by
    have : 0 ≤ (j₀.val : ℝ) * w := mul_nonneg (Nat.cast_nonneg _) hw_pos.le
    linarith
  have hright_le : rightB ≤ a_end := by
    have hj_le : (j₀.val : ℝ) + 1 ≤ K_bins := by exact_mod_cast j₀.isLt
    have hmul : ((j₀.val : ℝ) + 1) * w ≤ (K_bins : ℝ) * w := mul_le_mul_of_nonneg_right hj_le
      hw_pos.le
    have hKw : (K_bins : ℝ) * w = a_end - a_start := by
      dsimp [w]; have : (K_bins : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp
    linarith
  have hclean_disj : ∀ p ∈ ggpSepSubArms, ∀ n ∈ Finset.Icc 1 B, ∀ y ∈ Set.Icc leftB rightB,
      y ≤ loBad p n ∨ hiBad p n < y := by
    intro p hp n hn y hy
    by_contra hcon
    push Not at hcon
    have hw_lt := hbad_width p hp n hn
    let z₀ := Int.floor ((loBad p n - a_start) / w)
    have hz_le : (z₀ : ℝ) ≤ (loBad p n - a_start) / w := Int.floor_le _
    have hj_lb : (loBad p n - a_start) / w < (j₀.val : ℝ) + 1 := by
      rw [div_lt_iff₀ hw_pos]; linarith [hcon.1, hy.2]
    have hj_ub : (j₀.val : ℝ) < (loBad p n - a_start) / w + 1 := by
      have h_le : leftB < loBad p n + w := by
        calc leftB ≤ y := hy.1
          _ ≤ hiBad p n := hcon.2
          _ < loBad p n + w := by linarith
      have hsub : (j₀.val : ℝ) - 1 < (loBad p n - a_start) / w := by
        rw [lt_div_iff₀ hw_pos]; dsimp [leftB] at h_le; linarith
      linarith
    have hj_int_ge : z₀ ≤ (j₀.val : ℤ) := by
      have hreal : ((z₀ : ℤ) : ℝ) < (((j₀.val : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast; exact hz_le.trans_lt hj_lb
      have hz : z₀ < (j₀.val : ℤ) + 1 := Int.cast_lt.mp hreal
      omega
    have hj_int_le : (j₀.val : ℤ) ≤ z₀ + 1 := by
      have hz_lt : (loBad p n - a_start) / w < (z₀ : ℝ) + 1 := Int.lt_floor_add_one _
      have hreal : ((j₀.val : ℤ) : ℝ) < ((z₀ + 2 : ℤ) : ℝ) := by
        push_cast; linarith [hj_ub, hz_lt]
      have hz : (j₀.val : ℤ) < z₀ + 2 := Int.cast_lt.mp hreal
      omega
    have hj_in_bad : j₀ ∈ badBins p n := by
      simp only [badBins, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    exact hj₀.2 (Finset.mem_biUnion.mpr ⟨(p, n), Finset.mem_product.mpr ⟨hp, hn⟩, hj_in_bad⟩)
  let T_lo : Finset ℕ := (Finset.Ico (2 * N) (16 * N)).filter (fun s ↦ sepStepLog δ s ≤ leftB)
  have h2N_mem : 2 * N ∈ T_lo := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hleft_ge⟩
  let s₀ : ℕ := T_lo.max' ⟨2 * N, h2N_mem⟩
  have hs₀_mem : s₀ ∈ T_lo := Finset.max'_mem T_lo ⟨2 * N, h2N_mem⟩
  have hs₀_ge : 2 * N ≤ s₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs₀_mem).1).1
  have hs₀_L : sepStepLog δ s₀ ≤ leftB := (Finset.mem_filter.mp hs₀_mem).2
  have hL_step : ∀ k : ℕ, sepStepLog δ (s₀ + k) ≤ sepStepLog δ s₀ + (k : ℝ) / (N : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      have hdiff := sepStepLog_succ_sub_le (δ := δ) (s₀ + r)
      have h1 : 2 / ((s₀ + r + 1 : ℕ) : ℝ) ≤ 1 / (N : ℝ) := by
        have hN_pos : (0 : ℝ) < N := by positivity
        have hle : (2 * (N : ℝ)) ≤ ((s₀ + r + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * N ≤ s₀ + r + 1)
        rw [div_le_div_iff₀ (by positivity) hN_pos]; linarith
      rw [show s₀ + (r + 1) = (s₀ + r) + 1 by omega]
      push_cast; rw [add_div]; linarith
  have hstep_lt_w : ((3 * B + 1 : ℕ) : ℝ) / (N : ℝ) < w := by
    have h3B1 : (3 : ℝ) * (B : ℝ) + 1 ≤ 103 * (m : ℝ) := by linarith
    have hlt := sep_m_step_bound hm_ge
    have hdiv_le : ((3 * B + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 103 * (m : ℝ) / (m : ℝ) ^ 16 := by
      push_cast [N]; exact div_le_div_of_nonneg_right h3B1 (by positivity)
    linarith [hdiv_le, hlt, hw_lb]
  have hwin_bounds : ∀ s ∈ Finset.Ico (s₀ + 1) (s₀ + 3 * B + 2),
      2 * N ≤ s ∧ s < 16 * N ∧ sepStepLog δ s ∈ Set.Icc leftB rightB := by
    intro s hs
    rw [Finset.mem_Ico] at hs
    obtain ⟨k, hk_eq⟩ : ∃ k, s = s₀ + k ∧ 1 ≤ k ∧ k ≤ 3 * B + 1 := ⟨s - s₀, by omega, by omega,
      by omega⟩
    have hLs_lt_right : sepStepLog δ s < rightB := by
      have hk_r : (k : ℝ) ≤ ((3 * B + 1 : ℕ) : ℝ) := by exact_mod_cast hk_eq.2.2
      have hdiv_k : (k : ℝ) / (N : ℝ) ≤ ((3 * B + 1 : ℕ) : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right hk_r (by positivity)
      calc sepStepLog δ s = sepStepLog δ (s₀ + k) := by rw [hk_eq.1]
        _ ≤ sepStepLog δ s₀ + (k : ℝ) / (N : ℝ) := hL_step k
        _ ≤ leftB + ((3 * B + 1 : ℕ) : ℝ) / (N : ℝ) := by linarith
        _ < leftB + w := by linarith
        _ = rightB := by dsimp [leftB, rightB]; ring
    have hs_lt_16N : s < 16 * N := by
      by_contra hge
      have h16_le : 16 * N ≤ s := Nat.le_of_not_lt hge
      have := sepStepLog_mono (δ := δ) h16_le
      have : sepStepLog δ (16 * N) < a_end := (this.trans_lt hLs_lt_right).trans_le hright_le
      exact lt_irrefl a_end this
    have hs_gt_left : leftB < sepStepLog δ s := by
      by_contra hle
      push Not at hle
      have hs_mem : s ∈ T_lo := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hs_lt_16N⟩,
        hle⟩
      have := Finset.le_max' T_lo s hs_mem
      omega
    exact ⟨by omega, hs_lt_16N, hs_gt_left.le, hLs_lt_right.le⟩
  let win : Finset ℕ := Finset.Ico (s₀ + 1) (s₀ + 3 * B + 2)
  have hwin_sub : ∃ s ∈ win, I s ∉ ggpSepSubArms := by
    by_contra hall
    push Not at hall
    have hsub_win : win ⊆ (Finset.range (16 * N)).filter (fun s ↦ I s ∈ ggpSepSubArms) := by
      intro s hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hwin_bounds s hs).2.1, hall s hs⟩
    have hcard_le := Finset.card_le_card hsub_win
    have hwin_card : win.card = 3 * B + 1 := by simp [win]; omega
    have hfib : ((Finset.range (16 * N)).filter (fun s ↦ I s ∈ ggpSepSubArms)).card ≤
        ∑ p ∈ ggpSepSubArms, ((Finset.range (16 * N)).filter (fun s ↦ I s = p)).card := by
      rw [← Finset.card_biUnion (fun p _ q _ hpq ↦ by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_filter] at hx1 hx2; exact hpq (hx1.2.symm.trans hx2.2))]
      refine Finset.card_le_card fun s hs ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion] at hs ⊢
      exact ⟨I s, hs.2, hs.1, rfl⟩
    have hsum_B : (∑ p ∈ ggpSepSubArms, ((Finset.range (16 * N)).filter (fun s ↦ I s = p)).card) ≤
        3 * B := by
      calc ∑ p ∈ ggpSepSubArms, ((Finset.range (16 * N)).filter (fun s ↦ I s = p)).card
          = ∑ p ∈ ggpSepSubArms, pullCount I (16 * N) p.1 p.2 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [pullCount_def]
        _ ≤ ∑ _p ∈ ggpSepSubArms, B := Finset.sum_le_sum fun p hp ↦
            ggpSep_subarm_pullCount_le hδ ω hm_ge rfl (16 * N) le_rfl p hp
        _ = 3 * B := by rw [Finset.sum_const, card_ggpSepSubArms, smul_eq_mul]
    omega
  obtain ⟨s, hs_win, hs_opt⟩ := hwin_sub
  obtain ⟨hs_lo, hs_hi, hs_L_mem⟩ := hwin_bounds s hs_win
  have hs_5 : 5 ≤ s := hN_ge5.trans (by omega)
  have hs_1 : 1 ≤ s := by omega
  have hchoose_s : I s = defaultChooseArm (rcpPotentialAt (pacCI δ 5) I X s) := by
    simpa [I, totalArms_ggpArmCounts] using rcpPACInitPullSeq_eq_chooseArm (t := s) δ X
      (by rw [totalArms_ggpArmCounts]; exact hs_5)
  have hIs_opt : (I s).2 = ggpSepOptIdx (I s).1 := by
    by_contra hne
    exact hs_opt (mem_ggpSepSubArms_iff.mpr hne)
  refine ⟨s, hs_1, ?_⟩
  rw [isSeparatedAt_iff]
  intro m₀ k₀ hk₀
  rw [ggpSep_recommend_eq hs_5 m₀] at hk₀ ⊢
  let p : ArmIndex ggpArmCounts := ⟨m₀, k₀⟩
  have hp_sub : p ∈ ggpSepSubArms := mem_ggpSepSubArms_iff.mpr hk₀
  let n : ℕ := pullCount I s m₀ k₀
  have hn1 : 1 ≤ n :=
    one_le_pullCount_rcpPACInitPullSeq δ X (by rw [totalArms_ggpArmCounts]; exact hs_5) m₀ k₀
  have hnB : n ≤ B := ggpSep_subarm_pullCount_le hδ ω hm_ge rfl s hs_hi.le p hp_sub
  have hn_mem : n ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨hn1, hnB⟩
  have hopt_Is := ggpSep_optarm_bounds hδ ω hrate hm_ge hKω_lt rfl hL_upper hs_lo hs_hi.le (I s).1
  have hopt_m₀ := ggpSep_optarm_bounds hδ ω hrate hm_ge hKω_lt rfl hL_upper hs_lo hs_hi.le m₀
  have hpot_sub_le : rcpPotentialAt (pacCI δ 5) I X s p ≤ eta := by
    have hle_Is : rcpPotentialAt (pacCI δ 5) I X s p ≤ rcpPotentialAt (pacCI δ 5) I X s (I s) := by
      rw [hchoose_s]; exact le_defaultChooseArm _ _
    have hIs_eq : I s = ⟨(I s).1, ggpSepOptIdx (I s).1⟩ := Sigma.ext rfl (heq_of_eq hIs_opt)
    have hopt_le : rcpPotentialAt (pacCI δ 5) I X s (I s) ≤ eta := by
      rw [hIs_eq, rcpPotentialAt_opt_eq hs_5 (I s).1]
      exact (min_le_right _ _).trans hopt_Is.1
    exact hle_Is.trans hopt_le
  have hnot_hi : ¬ hiBad p n < sepStepLog δ s := by
    intro hhi
    have hgt_beta : gFixed p n + eps < pacBetaAdapt δ 5 (s + 1) n := by
      rw [pacBetaAdapt_succ_eq_sepStepLog hδ s hn1]
      dsimp [hiBad] at hhi
      have hdiv : (gFixed p n + eps) ^ 2 < sepStepLog δ s / (2 * (n : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      exact Real.lt_sqrt_of_sq_lt hdiv
    have hbest_eq : empiricalBestMean (empiricalMean I X s m₀) =
        empiricalMean I X s m₀ (ggpSepOptIdx m₀) := ggpSep_empiricalBestMean_eq hs_5 m₀
    have hsub_eq : empiricalMean I X s m₀ k₀ = sampleMean (fun r ↦ X m₀ k₀ r) n := by
      rw [empiricalMean_def]
    have hgap_bound : empiricalBestMean (empiricalMean I X s m₀) - empiricalMean I X s m₀ k₀ ≤
        gFixed p n + eta := by
      dsimp [gFixed, p]; rw [hbest_eq, hsub_eq]
      linarith [(abs_le.mp hopt_m₀.2).2]
    have heta2_lt_beta : empiricalBestMean (empiricalMean I X s m₀) + 2 * eta <
        empiricalMean I X s m₀ k₀ + pacBetaAdapt δ 5 (s + 1) n := by
      have : eps = 3 * eta := by dsimp [eps, eta]; ring
      linarith
    have hbest_lt1 : empiricalBestMean (empiricalMean I X s m₀) + 2 * eta < 1 := by
      have hb_le : empiricalBestMean (empiricalMean I X s m₀) ≤ 15 / 16 := by
        rw [hbest_eq]; exact (ggpSep_empiricalMean_opt hs_5 m₀ (δ := δ) (ω := ω)).2
      have : 2 * eta < 1 / 16 := by linarith [heps_small, heta_le_eps]
      linarith
    have hpot_gt_eta : eta < rcpPotentialAt (pacCI δ 5) I X s p := by
      rw [rcpPotentialAt_sub_eq hs_5 m₀ hk₀]
      have hmin_gt : empiricalBestMean (empiricalMean I X s m₀) + 2 * eta ≤
          min 1 (empiricalMean I X s m₀ k₀ + pacBetaAdapt δ 5 (s + 1) n) :=
        le_min hbest_lt1.le heta2_lt_beta.le
      linarith [heta_pos]
    linarith
  have hlo_ge : sepStepLog δ s ≤ loBad p n := by
    rcases hclean_disj p hp_sub n hn_mem (sepStepLog δ s) hs_L_mem with hle | hlt
    · exact hle
    · exact absurd hlt hnot_hi
  have hg_pos : 0 ≤ gFixed p n - eps := by
    have hg := hgFixed_mem p hp_sub n hn1
    linarith [hg.1, heps_small]
  have hβ_sub_succ : pacBetaAdapt δ 5 (s + 1) n ≤ gFixed p n - eps := by
    rw [pacBetaAdapt_succ_eq_sepStepLog hδ s hn1]
    dsimp [loBad] at hlo_ge
    have hdiv : sepStepLog δ s / (2 * (n : ℝ)) ≤ (gFixed p n - eps) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq hg_pos)
  have hβ_sub_s : pacBetaAdapt δ 5 s n ≤ pacBetaAdapt δ 5 (s + 1) n :=
    pacBetaAdapt_mono_round hδ.1 (by decide) hs_1 (Nat.le_succ s) n
  have hn_opt : 1 ≤ pullCount I s m₀ (ggpSepOptIdx m₀) :=
    one_le_pullCount_rcpPACInitPullSeq δ X
      (by rw [totalArms_ggpArmCounts]; exact hs_5) m₀ (ggpSepOptIdx m₀)
  have hβ_opt_s : pacBetaAdapt δ 5 s (pullCount I s m₀ (ggpSepOptIdx m₀)) ≤ eta :=
    (pacBetaAdapt_mono_round hδ.1 (by decide) hs_1 (Nat.le_succ s) _).trans hopt_m₀.1
  have hU_le : (armPacInterval δ
      (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ ggpSepRewards m' k' s ω'))
      ggpSepRewards ω s m₀ k₀).2 ≤ empiricalMean I X s m₀ k₀ + pacBetaAdapt δ 5 s n := by
    rw [armPacInterval_def, totalArms_ggpArmCounts,
      pacInterval_of_ne_zero _ _ _ _ (Nat.ne_of_gt hn1), pacRawInterval_snd]
    exact min_le_right _ _
  have hL_ge : empiricalMean I X s m₀ (ggpSepOptIdx m₀) -
      pacBetaAdapt δ 5 s (pullCount I s m₀ (ggpSepOptIdx m₀)) ≤
      (armPacInterval δ (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ ggpSepRewards m' k' s ω'))
        ggpSepRewards ω s m₀ (ggpSepOptIdx m₀)).1 := by
    rw [armPacInterval_def, totalArms_ggpArmCounts,
      pacInterval_of_ne_zero _ _ _ _ (Nat.ne_of_gt hn_opt), pacRawInterval_fst]
    exact le_max_right _ _
  have hsub_eq : empiricalMean I X s m₀ k₀ = sampleMean (fun r ↦ X m₀ k₀ r) n := by
    rw [empiricalMean_def]
  have hopt_low : 29 / 32 - eta ≤ empiricalMean I X s m₀ (ggpSepOptIdx m₀) := by
    linarith [(abs_le.mp hopt_m₀.2).1]
  have heps_eq : eps = 3 * eta := by dsimp [eps, eta]; ring
  dsimp only [gFixed, p] at hβ_sub_succ
  linarith [hU_le, hL_ge, hβ_sub_s, hβ_sub_succ, hβ_opt_s, hopt_low, hsub_eq, heps_eq, heta_pos]

end SeparatedWitnessProofs

/-- **Joint non-vacuity and finite-time halting witness for 1-pull-initialized `RCP + PAC`** on
`ggpSepEnv`: simultaneously establishes `[0, 1]` bounds, unequal arm counts (`2 ≠ 3`), unique
optimal arms (`{0}` in game `0`, `{1}` in game `1`), i.i.d. scaled-Bernoulli streams with strictly
positive variances `1 / 1024 > 0`, almost-sure separation stopping `hhalt`, anytime uniform coverage
`≥ 1 - δ`, familywise error `≤ δ`, average error `≤ δ`, zero-regret probability `≥ 1 - δ`, and
expected simple regret `≤ env.bound * δ` for every `δ ∈ (0, 1)`. -/
theorem ggpSeparatedDemo_rcpPACInit_nonvacuous :
    ggpSepEnv.IsUnitBounded ∧
      ggpArmCounts 0 ≠ ggpArmCounts 1 ∧
      ggpSepEnv.optimalArms 0 = {0} ∧
      ggpSepEnv.optimalArms 1 = {1} ∧
      (∀ m k, iIndepFun (ggpSepRewards m k) ggpSepMeasure) ∧
      (∀ m k s, Measurable (ggpSepRewards m k s)) ∧
      (∀ m k s ω, ggpSepRewards m k s ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ m k s, ggpSepMeasure[ggpSepRewards m k s] = ggpSepEnv.mean m k) ∧
      (∀ m k, 0 < ProbabilityTheory.variance (ggpSepRewards m k 0) ggpSepMeasure) ∧
      ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        (∀ᵐ ω ∂ggpSepMeasure, ∃ t, 1 ≤ t ∧ IsSeparatedAt
          (fun m k ↦ (armPacInterval δ
            (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ ggpSepRewards m' k' s ω'))
            ggpSepRewards ω t m k).1)
          (fun m k ↦ (armPacInterval δ
            (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ ggpSepRewards m' k' s ω'))
            ggpSepRewards ω t m k).2)
          (rcpPACInitRecommend δ (fun m' k' s ↦ ggpSepRewards m' k' s ω) t)) ∧
        1 - δ ≤ ggpSepMeasure.real (uniformCoverageEvent ggpSepEnv δ
          (fun ω ↦ rcpPACInitPullSeq δ (fun m k s ↦ ggpSepRewards m k s ω)) ggpSepRewards) ∧
        ggpSepMeasure.real {ω | ∃ m, rcpPACInitRecommend δ (fun m' k' s ↦ ggpSepRewards m' k' s ω)
          (rcpPACInitStoppingTime δ ggpSepRewards ω) m ∉ ggpSepEnv.optimalArms m} ≤ δ ∧
        ggpSepEnv.avgProbError ggpSepMeasure
          (fun ω ↦ rcpPACInitRecommend δ (fun m' k' s ↦ ggpSepRewards m' k' s ω)
            (rcpPACInitStoppingTime δ ggpSepRewards ω)) ≤ δ ∧
        1 - δ ≤ ggpSepMeasure.real {ω | ggpSepEnv.simpleRegret
          (rcpPACInitRecommend δ (fun m' k' s ↦ ggpSepRewards m' k' s ω)
            (rcpPACInitStoppingTime δ ggpSepRewards ω)) = 0} ∧
        ggpSepEnv.expectedSimpleRegret ggpSepMeasure
          (fun ω ↦ rcpPACInitRecommend δ (fun m' k' s ↦ ggpSepRewards m' k' s ω)
            (rcpPACInitStoppingTime δ ggpSepRewards ω)) ≤ ggpSepEnv.bound * δ := by
  have hindep : ∀ m k, iIndepFun (ggpSepRewards m k) ggpSepMeasure := iIndepFun_ggpSepRewards
  have hmeas : ∀ m k s, Measurable (ggpSepRewards m k s) := measurable_ggpSepRewards
  have hbound : ∀ m k s ω, ggpSepRewards m k s ω ∈ Set.Icc (0 : ℝ) 1 := ggpSepRewards_mem_unit_Icc
  have hmean : ∀ m k s, ggpSepMeasure[ggpSepRewards m k s] = ggpSepEnv.mean m k :=
    integral_ggpSepRewards
  have hrate0 : ∀ᵐ ω ∂ggpSepMeasure, ∃ K₀ : ℕ, ∀ n, K₀ ≤ n → 1 ≤ n →
      |sampleMean (fun s ↦ ggpSepRewards 0 (ggpSepOptIdx 0) s ω) n - 29 / 32| ≤
        1 / √(√(n : ℝ)) := by
    have hmu0 : ∀ s, ggpSepMeasure[ggpSepRewards 0 (ggpSepOptIdx 0) s] = 29 / 32 := fun s ↦ by
      rw [hmean, ggpSepEnv_mean, ggpSepMean_opt]
    exact ae_sampleMean_rate_unit_interval (hindep 0 (ggpSepOptIdx 0))
      (hmeas 0 (ggpSepOptIdx 0)) (hbound 0 (ggpSepOptIdx 0)) hmu0
  have hrate1 : ∀ᵐ ω ∂ggpSepMeasure, ∃ K₁ : ℕ, ∀ n, K₁ ≤ n → 1 ≤ n →
      |sampleMean (fun s ↦ ggpSepRewards 1 (ggpSepOptIdx 1) s ω) n - 29 / 32| ≤
        1 / √(√(n : ℝ)) := by
    have hmu1 : ∀ s, ggpSepMeasure[ggpSepRewards 1 (ggpSepOptIdx 1) s] = 29 / 32 := fun s ↦ by
      rw [hmean, ggpSepEnv_mean, ggpSepMean_opt]
    exact ae_sampleMean_rate_unit_interval (hindep 1 (ggpSepOptIdx 1))
      (hmeas 1 (ggpSepOptIdx 1)) (hbound 1 (ggpSepOptIdx 1)) hmu1
  have hrate_both : ∀ᵐ ω ∂ggpSepMeasure, ∃ Kω : ℕ, ∀ i : Fin 2, ∀ n, Kω ≤ n → 1 ≤ n →
      |sampleMean (fun s ↦ ggpSepRewards i (ggpSepOptIdx i) s ω) n - 29 / 32| ≤
        1 / √(√(n : ℝ)) :=
    (hrate0.and hrate1).mono fun ω ⟨⟨K₀, hK₀⟩, ⟨K₁, hK₁⟩⟩ ↦ ⟨max K₀ K₁, fun i n hn hn1 ↦ by
      fin_cases i
      · exact hK₀ n ((le_max_left _ _).trans hn) hn1
      · exact hK₁ n ((le_max_right _ _).trans hn) hn1⟩
  refine ⟨ggpSepEnv_isUnitBounded, ggpArmCounts_ne, ggpSepEnv_optimalArms_zero,
    ggpSepEnv_optimalArms_one, hindep, hmeas, hbound, hmean, variance_ggpSepRewards_pos,
    fun δ hδ ↦ ?_⟩
  have hhalt : ∀ᵐ ω ∂ggpSepMeasure, ∃ t, 1 ≤ t ∧ IsSeparatedAt
      (fun m k ↦ (armPacInterval δ
        (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ ggpSepRewards m' k' s ω'))
        ggpSepRewards ω t m k).1)
      (fun m k ↦ (armPacInterval δ
        (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ ggpSepRewards m' k' s ω'))
        ggpSepRewards ω t m k).2)
      (rcpPACInitRecommend δ (fun m' k' s ↦ ggpSepRewards m' k' s ω) t) :=
    hrate_both.mono fun _ ⟨_, hrate⟩ ↦ ggpSep_eventually_separated_of_rate δ hδ hrate
  exact ⟨hhalt,
    rcpPACInit_prob_uniformCoverageEvent_ge ggpSepEnv hδ.1 hindep hmeas
      (fun m k s ↦ Filter.Eventually.of_forall (hbound m k s)) hmean,
    rcpPACInit_prob_exists_notMem_optimalArms_le ggpSepEnv hδ.1 hindep hmeas
      (fun m k s ↦ Filter.Eventually.of_forall (hbound m k s)) hmean hhalt,
    rcpPACInit_avgProbError_le ggpSepEnv hδ.1 hindep hmeas
      (fun m k s ↦ Filter.Eventually.of_forall (hbound m k s)) hmean hhalt,
    rcpPACInit_prob_simpleRegret_eq_zero_ge ggpSepEnv hδ.1 hindep hmeas
      (fun m k s ↦ Filter.Eventually.of_forall (hbound m k s)) hmean hhalt,
    rcpPACInit_expectedSimpleRegret_le ggpSepEnv hδ.1 hindep hmeas
      (fun m k s ↦ Filter.Eventually.of_forall (hbound m k s)) hmean hhalt⟩

end Papers.arxiv_2507_00451

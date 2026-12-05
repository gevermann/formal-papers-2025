module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aflatoun Amouzandeh, Klaus Jansen, Lis
   Pirotton, Rob van Stee, Corinna Wambsganz, "Minimizing the Weighted Makespan with Restarts on
   a Single Machine", arXiv:2510.09589, https://arxiv.org/abs/2510.09589. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09589.Constants
public import Papers.arxiv_2510_09589.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# General Lower Bound for Online Weighted Makespan with Restarts

Formalizes Section 2 (`sec:generallb`, Theorem 1) of Amouzandeh et al. (`arXiv:2510.09589`):
every deterministic online algorithm for `1 | r_j, online, restart | W C_max` has competitive
ratio at least `R₁ ≈ 1.4656`, the unique real root of `x ^ 3 - x ^ 2 - 1 = 0`.

## Main results

* `Papers.arxiv_2510_09589.general_lower_bound`: for every `A : OnlineAlgorithm`, there exists
  an instance `I` with `0 < opt I` and `R₁ ≤ (A.run I).weightedMakespan / opt I`.
* `Papers.arxiv_2510_09589.general_lower_bound_not_competitive`: no `OnlineAlgorithm` is
  `c`-competitive for `c < R₁`.
* `Papers.arxiv_2510_09589.general_lower_bound_competitiveRatio`:
  `ENNReal.ofReal R₁ ≤ competitiveRatio A` for every `A : OnlineAlgorithm`.
* `Papers.arxiv_2510_09589.onlineAlgorithm_nonempty`: concrete non-vacuity witness showing
  `OnlineAlgorithm` is inhabited by a non-preemptive earliest-release-time algorithm.
-/

public section

namespace Papers.arxiv_2510_09589

/-! ### Adversarial Instances for Theorem 1 -/

/-- Job 1 of the Section 2 lower bound: `r₁ = 0`, `p₁ = 1`, `w₁ = 1`. -/
def genJob1 : Job where
  release := 0
  processing := 1
  weight := 1
  release_nonneg := le_rfl
  processing_nonneg := zero_le_one
  weight_pos := zero_lt_one

/-- Job 2 of the Section 2 lower bound: `r₂ = 1 / (R₁ (R₁ - 1)) - 1 = R₁ - 1`, `p₂ = 0`,
`w₂ = 1 / (R₁ - 1) = R₁ ^ 2`. -/
noncomputable def genJob2 : Job where
  release := 1 / (R1 * (R1 - 1)) - 1
  processing := 0
  weight := 1 / (R1 - 1)
  release_nonneg := by
    rw [inv_R1_mul_sub_one]
    linarith [one_lt_R1]
  processing_nonneg := le_rfl
  weight_pos := div_pos zero_lt_one (by linarith [one_lt_R1])

/-- Job 3 of the Section 2 lower bound: `r₃ = 1`, `p₃ = 0`, `w₃ = 1 / (R₁ - 1) = R₁ ^ 2`. -/
noncomputable def genJob3 : Job where
  release := 1
  processing := 0
  weight := 1 / (R1 - 1)
  release_nonneg := zero_le_one
  processing_nonneg := le_rfl
  weight_pos := div_pos zero_lt_one (by linarith [one_lt_R1])

/-- Job 4 of the Section 2 lower bound: `r₄ = 1`, `p₄ = 1 / (R₁ - 1) - 1 = R₁ ^ 2 - 1`,
`w₄ = 1`. -/
noncomputable def genJob4 : Job where
  release := 1
  processing := 1 / (R1 - 1) - 1
  weight := 1
  release_nonneg := zero_le_one
  processing_nonneg := by
    rw [inv_R1_sub_one]
    nlinarith [one_lt_R1]
  weight_pos := zero_lt_one

private theorem genJob2_release_eq : genJob2.release = R1 - 1 := by
  dsimp only [genJob2]; rw [inv_R1_mul_sub_one]

private theorem genJob2_weight_eq : genJob2.weight = R1 ^ 2 := by
  dsimp only [genJob2]; rw [inv_R1_sub_one]

private theorem genJob3_weight_eq : genJob3.weight = R1 ^ 2 := by
  dsimp only [genJob3]; rw [inv_R1_sub_one]

private theorem genJob4_processing_eq : genJob4.processing = R1 ^ 2 - 1 := by
  dsimp only [genJob4]; rw [inv_R1_sub_one]

/-- Two-job prefix instance `{1, 2}` for Section 2 (Case 1). -/
noncomputable abbrev genInst2 : Instance where
  n := 2
  nonempty := by decide
  jobs
    | ⟨0, _⟩ => genJob1
    | ⟨1, _⟩ => genJob2

/-- Four-job extended instance `{1, 2, 3, 4}` for Section 2 (Case 2). -/
noncomputable abbrev genInst4 : Instance where
  n := 4
  nonempty := by decide
  jobs
    | ⟨0, _⟩ => genJob1
    | ⟨1, _⟩ => genJob2
    | ⟨2, _⟩ => genJob3
    | ⟨3, _⟩ => genJob4

/-- `genInst2` and `genInst4` agree strictly before time `1`. -/
theorem agreesBefore_genInst2_genInst4 : AgreesBefore genInst2 genInst4 (by decide) 1 := by
  rw [agreesBefore_iff]
  constructor
  · intro j
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  · intro j hj
    match j with
    | ⟨0, _⟩ => exfalso; change 2 ≤ 0 at hj; omega
    | ⟨1, _⟩ => exfalso; change 2 ≤ 1 at hj; omega
    | ⟨2, _⟩ => exact le_rfl
    | ⟨3, _⟩ => exact le_rfl

/-- Optimal cost bound `opt genInst2 ≤ R₁` via the schedule `(2, 1)`. -/
theorem opt_genInst2_le : opt genInst2 ≤ R1 := by
  let π : Equiv.Perm (Fin genInst2.n) := Equiv.swap (0 : Fin 2) 1
  refine le_trans (opt_le_permSchedule genInst2 π) ?_
  rw [Schedule.weightedMakespan_le_iff]
  have hπ0 : π (0 : Fin genInst2.n) = ⟨1, by decide⟩ := by decide
  have hπ1 : π (1 : Fin genInst2.n) = ⟨0, by decide⟩ := by decide
  have hps0 : permStart genInst2 π 0 = R1 - 1 := by
    rw [permStart_zero]
    change (genInst2.jobs (π (0 : Fin genInst2.n))).release = R1 - 1
    rw [hπ0]
    exact genJob2_release_eq
  have hps1 : permStart genInst2 π 1 = R1 - 1 := by
    rw [permStart_succ genInst2 π (by decide : 0 + 1 < genInst2.n), hps0]
    change max (genInst2.jobs (π (1 : Fin genInst2.n))).release
      (R1 - 1 + (genInst2.jobs (π (0 : Fin genInst2.n))).processing) = R1 - 1
    rw [hπ1, hπ0]
    simp only [genJob1, genJob2]
    rw [add_zero, max_eq_right (by linarith [one_lt_R1])]
  intro j
  match j with
  | ⟨0, _⟩ =>
    have hct := permSchedule_completionTime genInst2 π (1 : Fin genInst2.n)
    rw [hπ1] at hct
    change genJob1.weight * (permSchedule genInst2 π).completionTime ⟨0, by decide⟩ ≤ R1
    rw [hct, show ((1 : Fin genInst2.n) : ℕ) = 1 from rfl, hps1]
    simp only [genJob1]
    linarith
  | ⟨1, _⟩ =>
    have hct := permSchedule_completionTime genInst2 π (0 : Fin genInst2.n)
    rw [hπ0] at hct
    change genJob2.weight * (permSchedule genInst2 π).completionTime ⟨1, by decide⟩ ≤ R1
    rw [hct, show ((0 : Fin genInst2.n) : ℕ) = 0 from rfl, hps0]
    have hp2 : (genInst2.jobs ⟨1, by decide⟩).processing = 0 := rfl
    rw [hp2, add_zero, genJob2_weight_eq]
    have hR1eq : R1 ^ 2 * (R1 - 1) = 1 := by linarith [R1_eq]
    rw [hR1eq]
    linarith [one_lt_R1]

/-- Strictly positive lower bound `1 ≤ opt genInst2`. -/
theorem one_le_opt_genInst2 : 1 ≤ opt genInst2 := by
  obtain ⟨S, hS⟩ := exists_opt_schedule genInst2
  rw [← hS]
  have h1 := S.le_weightedMakespan (0 : Fin 2)
  have hc := S.completionTime_eq (0 : Fin 2)
  have hs := S.finalStart_nonneg (0 : Fin 2)
  have hw : (genInst2.jobs (0 : Fin 2)).weight = 1 := rfl
  have hp : (genInst2.jobs (0 : Fin 2)).processing = 1 := rfl
  rw [hw, hc, hp] at h1
  linarith

/-- Optimal cost bound `opt genInst4 ≤ R₁ ^ 2` via the schedule `(1, 2, 3, 4)`. -/
theorem opt_genInst4_le : opt genInst4 ≤ R1 ^ 2 := by
  let π : Equiv.Perm (Fin genInst4.n) := Equiv.refl _
  refine le_trans (opt_le_permSchedule genInst4 π) ?_
  rw [Schedule.weightedMakespan_le_iff]
  have hr2_le : R1 - 1 ≤ 1 := by linarith [R1_lt]
  have hps0 : permStart genInst4 π 0 = 0 := by
    rw [permStart_zero]; rfl
  have hps1 : permStart genInst4 π 1 = 1 := by
    rw [permStart_succ genInst4 π (by decide : 0 + 1 < genInst4.n), hps0]
    change max genJob2.release (0 + genJob1.processing) = 1
    rw [genJob2_release_eq]
    simp only [genJob1, zero_add]
    exact max_eq_right hr2_le
  have hps2 : permStart genInst4 π 2 = 1 := by
    rw [permStart_succ genInst4 π (by decide : 1 + 1 < genInst4.n), hps1]
    change max genJob3.release (1 + genJob2.processing) = 1
    simp only [genJob3, genJob2, add_zero, max_self]
  have hps3 : permStart genInst4 π 3 = 1 := by
    rw [permStart_succ genInst4 π (by decide : 2 + 1 < genInst4.n), hps2]
    change max genJob4.release (1 + genJob3.processing) = 1
    simp only [genJob4, genJob3, add_zero, max_self]
  intro j
  match j with
  | ⟨0, _⟩ =>
    have hct := permSchedule_completionTime genInst4 π (0 : Fin genInst4.n)
    change genJob1.weight * (permSchedule genInst4 π).completionTime (0 : Fin genInst4.n) ≤ R1 ^ 2
    rw [show π (0 : Fin genInst4.n) = (0 : Fin genInst4.n) from rfl] at hct
    rw [hct, show ((0 : Fin genInst4.n) : ℕ) = 0 from rfl, hps0]
    change (1 : ℝ) * (0 + 1) ≤ R1 ^ 2
    nlinarith [one_lt_R1]
  | ⟨1, _⟩ =>
    have hct := permSchedule_completionTime genInst4 π (1 : Fin genInst4.n)
    change genJob2.weight * (permSchedule genInst4 π).completionTime (1 : Fin genInst4.n) ≤ R1 ^ 2
    rw [show π (1 : Fin genInst4.n) = (1 : Fin genInst4.n) from rfl] at hct
    rw [hct, show ((1 : Fin genInst4.n) : ℕ) = 1 from rfl, hps1]
    have hp2 : (genInst4.jobs (1 : Fin genInst4.n)).processing = 0 := rfl
    rw [hp2, genJob2_weight_eq]
    linarith
  | ⟨2, _⟩ =>
    have hct := permSchedule_completionTime genInst4 π (2 : Fin genInst4.n)
    change genJob3.weight * (permSchedule genInst4 π).completionTime (2 : Fin genInst4.n) ≤ R1 ^ 2
    rw [show π (2 : Fin genInst4.n) = (2 : Fin genInst4.n) from rfl] at hct
    rw [hct, show ((2 : Fin genInst4.n) : ℕ) = 2 from rfl, hps2]
    have hp3 : (genInst4.jobs (2 : Fin genInst4.n)).processing = 0 := rfl
    rw [hp3, genJob3_weight_eq]
    linarith
  | ⟨3, _⟩ =>
    have hct := permSchedule_completionTime genInst4 π (3 : Fin genInst4.n)
    change genJob4.weight * (permSchedule genInst4 π).completionTime (3 : Fin genInst4.n) ≤ R1 ^ 2
    rw [show π (3 : Fin genInst4.n) = (3 : Fin genInst4.n) from rfl] at hct
    rw [hct, show ((3 : Fin genInst4.n) : ℕ) = 3 from rfl, hps3]
    have hp4 : (genInst4.jobs (3 : Fin genInst4.n)).processing = R1 ^ 2 - 1 := genJob4_processing_eq
    have hw4 : genJob4.weight = 1 := rfl
    rw [hp4, hw4]
    linarith

/-- Strictly positive lower bound `1 ≤ opt genInst4`. -/
theorem one_le_opt_genInst4 : 1 ≤ opt genInst4 := by
  obtain ⟨S, hS⟩ := exists_opt_schedule genInst4
  rw [← hS]
  have h1 := S.le_weightedMakespan (0 : Fin 4)
  have hc := S.completionTime_eq (0 : Fin 4)
  have hs := S.finalStart_nonneg (0 : Fin 4)
  have hw : (genInst4.jobs (0 : Fin 4)).weight = 1 := rfl
  have hp : (genInst4.jobs (0 : Fin 4)).processing = 1 := rfl
  rw [hw, hc, hp] at h1
  linarith

/-! ### Theorem 1 (`sec:generallb`, L139–182) -/

/-- **Theorem 1** (`arXiv:2510.09589`, Section 2): every deterministic online algorithm for
`1 | r_j, online, restart | W C_max` achieves a ratio of at least `R₁` on either `genInst2` or
`genInst4`. -/
theorem general_lower_bound (A : OnlineAlgorithm) :
    ∃ I : Instance, 0 < opt I ∧ R1 ≤ (A.run I).weightedMakespan / opt I := by
  have hopt2_pos : 0 < opt genInst2 := lt_of_lt_of_le zero_lt_one one_le_opt_genInst2
  have hopt4_pos : 0 < opt genInst4 := lt_of_lt_of_le zero_lt_one one_le_opt_genInst4
  let S2 := A.run genInst2
  by_cases hcase : 1 ≤ S2.completionTime (1 : Fin 2)
  · -- Case 1: Job 2 finishes at or after time `1` on `genInst2`.
    refine ⟨genInst2, hopt2_pos, (le_div_iff₀ hopt2_pos).mpr ?_⟩
    have h2 := S2.le_weightedMakespan (1 : Fin 2)
    have hw : (genInst2.jobs (1 : Fin 2)).weight = R1 ^ 2 := genJob2_weight_eq
    rw [hw] at h2
    have hbound : R1 * opt genInst2 ≤ R1 ^ 2 := by
      nlinarith [opt_genInst2_le, R1_pos]
    nlinarith [sq_nonneg R1]
  · -- Case 2: Job 2 completes strictly before time `1` on `genInst2`.
    push Not at hcase
    let S4 := A.run genInst4
    have hag : ScheduleAgreesBefore (by decide : genInst2.n ≤ genInst4.n) 1 S2 S4 :=
      A.causal (by decide) 1 agreesBefore_genInst2_genInst4
    have hc2_eq : S4.completionTime (1 : Fin 4) = S2.completionTime (1 : Fin 2) :=
      hag.completionTime_eq_of_lt (j := (1 : Fin 2)) hcase
    have hc2_lt : S4.completionTime (1 : Fin 4) < 1 := by linarith
    have hc2_ge : R1 - 1 ≤ S4.completionTime (1 : Fin 4) := by
      have hrel := S4.release_le_finalStart (1 : Fin 4)
      have hce := S4.completionTime_eq (1 : Fin 4)
      have hp : (genInst4.jobs (1 : Fin 4)).processing = 0 := rfl
      have hr : (genInst4.jobs (1 : Fin 4)).release = R1 - 1 := genJob2_release_eq
      linarith
    have hs1_ge : R1 - 1 ≤ S4.finalStart (0 : Fin 4) := by
      rcases S4.pairwise_nonoverlap (i := (0 : Fin 4)) (j := (1 : Fin 4))
          (Fin.ne_of_val_ne (by decide)) with h01 | h10
      · exfalso
        have hc0 := S4.completionTime_eq (0 : Fin 4)
        have hs0 := S4.finalStart_nonneg (0 : Fin 4)
        have hp0 : (genInst4.jobs (0 : Fin 4)).processing = 1 := rfl
        have hc1 := S4.completionTime_eq (1 : Fin 4)
        have hp1 : (genInst4.jobs (1 : Fin 4)).processing = 0 := rfl
        linarith
      · linarith
    refine ⟨genInst4, hopt4_pos, (le_div_iff₀ hopt4_pos).mpr ?_⟩
    have hopt4_mul : R1 * opt genInst4 ≤ R1 ^ 3 := by
      nlinarith [opt_genInst4_le, R1_pos]
    rcases S4.pairwise_nonoverlap (i := (0 : Fin 4)) (j := (2 : Fin 4))
        (Fin.ne_of_val_ne (by decide)) with h02 | h20
    · -- Case 2.2: Job 1 completes before job 3 starts, so `C₃ ≥ s₁ + 1 ≥ R₁`.
      have hc0 := S4.completionTime_eq (0 : Fin 4)
      have hp0 : (genInst4.jobs (0 : Fin 4)).processing = 1 := rfl
      have hc2 := S4.completionTime_eq (2 : Fin 4)
      have hp2 : (genInst4.jobs (2 : Fin 4)).processing = 0 := rfl
      have hC3 : R1 ≤ S4.completionTime (2 : Fin 4) := by linarith
      have hm3 := S4.le_weightedMakespan (2 : Fin 4)
      have hw : (genInst4.jobs (2 : Fin 4)).weight = R1 ^ 2 := genJob3_weight_eq
      rw [hw] at hm3
      nlinarith [sq_nonneg R1]
    · -- Case 2.1: Job 3 completes before job 1 starts, so `s₁ ≥ 1` and `s₄ ≥ 1`.
      have hr3 : (genInst4.jobs (2 : Fin 4)).release = 1 := rfl
      have hp2 : (genInst4.jobs (2 : Fin 4)).processing = 0 := rfl
      have hc2 := S4.completionTime_eq (2 : Fin 4)
      have hs3_ge : 1 ≤ S4.finalStart (2 : Fin 4) := by
        simpa [genJob3] using S4.release_le_finalStart (2 : Fin 4)
      have hs0_ge : 1 ≤ S4.finalStart (0 : Fin 4) := by linarith
      have hs4_ge : 1 ≤ S4.finalStart (3 : Fin 4) := by
        simpa [genJob4] using S4.release_le_finalStart (3 : Fin 4)
      have hc0 := S4.completionTime_eq (0 : Fin 4)
      have hp0 : (genInst4.jobs (0 : Fin 4)).processing = 1 := rfl
      have hc4 := S4.completionTime_eq (3 : Fin 4)
      have hp4' : (genInst4.jobs (3 : Fin 4)).processing = R1 ^ 2 - 1 := genJob4_processing_eq
      have hR1cub : R1 ^ 3 = R1 ^ 2 + 1 := by linarith [R1_eq]
      rcases S4.pairwise_nonoverlap (i := (0 : Fin 4)) (j := (3 : Fin 4))
          (Fin.ne_of_val_ne (by decide)) with h03 | h30
      · have hm4 := S4.le_weightedMakespan (3 : Fin 4)
        have hw4 : (genInst4.jobs (3 : Fin 4)).weight = 1 := rfl
        rw [hw4] at hm4
        linarith
      · have hm0 := S4.le_weightedMakespan (0 : Fin 4)
        have hw0 : (genInst4.jobs (0 : Fin 4)).weight = 1 := rfl
        rw [hw0] at hm0
        linarith

/-- No deterministic online algorithm for `1 | r_j, online, restart | W C_max` is `c`-competitive
for any `c < R₁`. -/
theorem general_lower_bound_not_competitive (A : OnlineAlgorithm) {c : ℝ} (hc : c < R1) :
    ¬ IsCompetitive A c := by
  intro hcomp
  obtain ⟨I, hopt, hrat⟩ := general_lower_bound A
  have hle := (div_le_iff₀ hopt).mpr (hcomp.le I)
  linarith

/-- Every deterministic online algorithm for `1 | r_j, online, restart | W C_max` has competitive
ratio at least `R₁`. -/
theorem general_lower_bound_competitiveRatio (A : OnlineAlgorithm) :
    ENNReal.ofReal R1 ≤ competitiveRatio A := by
  obtain ⟨I, hopt, hrat⟩ := general_lower_bound A
  exact ofReal_le_competitiveRatio hopt hrat

/-! ### Non-Vacuity Witness for `OnlineAlgorithm` -/

private noncomputable def ertRuns (I : Instance) :
    (U : Finset (Fin I.n)) → ℝ → List (Run I) := by
  classical
  refine WellFounded.fix (C := fun _ ↦ ℝ → List (Run I)) (measure Finset.card).wf (fun U ih t ↦ ?_)
  by_cases hU : U.Nonempty
  · let t' : ℝ := max t (U.inf' hU fun j ↦ (I.jobs j).release)
    let avail : Finset (Fin I.n) := U.filter fun j ↦ (I.jobs j).release ≤ t'
    have havail : avail.Nonempty := by
      obtain ⟨j₀, hj₀U, hj₀min⟩ := U.exists_mem_eq_inf' hU (fun j ↦ (I.jobs j).release)
      exact ⟨j₀, Finset.mem_filter.mpr
        ⟨hj₀U, by dsimp only [t']; rw [← hj₀min]; exact le_max_right _ _⟩⟩
    let j : Fin I.n := avail.min' havail
    have hj_avail : j ∈ avail := Finset.min'_mem avail havail
    have hjU : j ∈ U := (Finset.mem_filter.mp hj_avail).1
    have hj_rel : (I.jobs j).release ≤ t' := (Finset.mem_filter.mp hj_avail).2
    let r : Run I :=
      { job := j
        start := t'
        stop := t' + (I.jobs j).processing
        completed := true
        release_le_start := hj_rel
        start_le_stop := le_add_of_nonneg_right (I.jobs j).processing_nonneg
        stop_le_start_add := le_rfl
        stop_eq_of_completed := fun _ ↦ rfl
        stop_lt_of_interrupted := fun h ↦ Bool.noConfusion h }
    exact r :: ih (U.erase j) (Finset.card_erase_lt_of_mem hjU) (t' + (I.jobs j).processing)
  · exact []

private theorem ertRuns_empty (I : Instance) (t : ℝ) : ertRuns I ∅ t = [] := by
  classical
  conv_lhs => unfold ertRuns; rw [WellFounded.fix_eq]
  simp

private theorem ertRuns_step (I : Instance) {U : Finset (Fin I.n)} (hU : U.Nonempty) (t : ℝ) :
    let t' := max t (U.inf' hU fun j ↦ (I.jobs j).release)
    let avail := U.filter fun j ↦ (I.jobs j).release ≤ t'
    let havail : avail.Nonempty := by
      obtain ⟨j₀, hj₀U, hj₀min⟩ := U.exists_mem_eq_inf' hU (fun j ↦ (I.jobs j).release)
      exact ⟨j₀, Finset.mem_filter.mpr
        ⟨hj₀U, by dsimp only [t']; rw [← hj₀min]; exact le_max_right _ _⟩⟩
    let j := avail.min' havail
    ∃ r : Run I,
      r.job = j ∧ r.start = t' ∧ r.stop = t' + (I.jobs j).processing ∧
      r.completed = true ∧ j ∈ U ∧
      ertRuns I U t = r :: ertRuns I (U.erase j) r.stop := by
  classical
  dsimp only
  set t' := max t (U.inf' hU fun j ↦ (I.jobs j).release)
  set avail := U.filter fun j ↦ (I.jobs j).release ≤ t'
  have havail : avail.Nonempty := by
    obtain ⟨j₀, hj₀U, hj₀min⟩ := U.exists_mem_eq_inf' hU (fun j ↦ (I.jobs j).release)
    exact ⟨j₀, Finset.mem_filter.mpr
      ⟨hj₀U, by dsimp only [t']; rw [← hj₀min]; exact le_max_right _ _⟩⟩
  set j := avail.min' havail
  have hj_avail : j ∈ avail := Finset.min'_mem avail havail
  let r : Run I :=
    { job := j
      start := t'
      stop := t' + (I.jobs j).processing
      completed := true
      release_le_start := (Finset.mem_filter.mp hj_avail).2
      start_le_stop := le_add_of_nonneg_right (I.jobs j).processing_nonneg
      stop_le_start_add := le_rfl
      stop_eq_of_completed := fun _ ↦ rfl
      stop_lt_of_interrupted := fun h ↦ Bool.noConfusion h }
  refine ⟨r, rfl, rfl, rfl, rfl, (Finset.mem_filter.mp hj_avail).1, ?_⟩
  conv_lhs => unfold ertRuns; rw [WellFounded.fix_eq]
  simp only [hU, ↓reduceDIte]
  rfl

private theorem ertRuns_start_ge (I : Instance) (U : Finset (Fin I.n)) (t : ℝ) :
    ∀ r ∈ ertRuns I U t, t ≤ r.start := by
  classical
  induction hcard : U.card generalizing U t with
  | zero =>
    rw [Finset.card_eq_zero.mp hcard, ertRuns_empty]
    simp
  | succ m ih =>
    have hU : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r₀, hjr, hsr, her, _, hjU, heq⟩ := ertRuns_step I hU t
    rw [← hjr] at hjU heq
    rw [heq]
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · rw [hsr]; exact le_max_left _ _
    · have hcard' : (U.erase r₀.job).card = m := by
        rw [Finset.card_erase_of_mem hjU, hcard]; omega
      have hge := ih _ _ hcard' r hr'
      have ht_le : t ≤ r₀.start := by rw [hsr]; exact le_max_left _ _
      exact le_trans (le_trans ht_le r₀.start_le_stop) hge

private theorem ertRuns_chain (I : Instance) (U : Finset (Fin I.n)) (t : ℝ) :
    (ertRuns I U t).IsChain (fun r₁ r₂ ↦ r₁.stop ≤ r₂.start) := by
  classical
  induction hcard : U.card generalizing U t with
  | zero =>
    rw [Finset.card_eq_zero.mp hcard, ertRuns_empty]
    exact List.isChain_nil
  | succ m ih =>
    have hU : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r₀, hjr, _, _, _, hjU, heq⟩ := ertRuns_step I hU t
    rw [← hjr] at hjU heq
    have hcard' : (U.erase r₀.job).card = m := by
      rw [Finset.card_erase_of_mem hjU, hcard]; omega
    rw [heq, List.isChain_cons]
    exact ⟨fun b hb ↦ ertRuns_start_ge I _ r₀.stop b (List.mem_of_mem_head? hb),
      ih _ r₀.stop hcard'⟩

private theorem ertRuns_mem_iff (I : Instance) (U : Finset (Fin I.n)) (t : ℝ) (j : Fin I.n) :
    (∃ r ∈ ertRuns I U t, r.job = j) ↔ j ∈ U := by
  classical
  induction hcard : U.card generalizing U t with
  | zero =>
    rw [Finset.card_eq_zero.mp hcard, ertRuns_empty]
    simp
  | succ m ih =>
    have hU : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r₀, hjr, _, _, _, hjU, heq⟩ := ertRuns_step I hU t
    rw [← hjr] at hjU heq
    have hcard' : (U.erase r₀.job).card = m := by
      rw [Finset.card_erase_of_mem hjU, hcard]; omega
    rw [heq]
    constructor
    · rintro ⟨r, hr, rfl⟩
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hjU
      · exact Finset.mem_of_mem_erase ((ih _ _ hcard').mp ⟨r, hr', rfl⟩)
    · intro hj
      by_cases hjj : j = r₀.job
      · exact ⟨r₀, List.mem_cons_self, hjj.symm⟩
      · obtain ⟨r, hr, hrj⟩ := (ih _ _ hcard').mpr (Finset.mem_erase.mpr ⟨hjj, hj⟩)
        exact ⟨r, List.mem_cons_of_mem _ hr, hrj⟩

private theorem existsUnique_cons_of_head {α : Type*} {P : α → Prop} {a : α} {L : List α}
    (ha : P a) (hL : ∀ x ∈ L, ¬ P x) :
    ∃! k : Fin (a :: L).length, P ((a :: L)[k]) := by
  refine ⟨⟨0, by simp⟩, ha, ?_⟩
  intro k hk
  cases k using Fin.cases with
  | zero => rfl
  | succ k' => exact False.elim (hL _ (List.getElem_mem _) hk)

private theorem existsUnique_cons_of_tail {α : Type*} {P : α → Prop} {a : α} {L : List α}
    (ha : ¬ P a) (hL : ∃! k : Fin L.length, P (L[k])) :
    ∃! k : Fin (a :: L).length, P ((a :: L)[k]) := by
  obtain ⟨k', hk', huniq⟩ := hL
  refine ⟨k'.succ, hk', ?_⟩
  intro k hk
  cases k using Fin.cases with
  | zero => exact False.elim (ha hk)
  | succ k'' => exact congrArg Fin.succ (huniq k'' hk)

private theorem ertRuns_complete_unique (I : Instance) (U : Finset (Fin I.n)) (t : ℝ)
    {j : Fin I.n} (hj : j ∈ U) :
    ∃! k : Fin (ertRuns I U t).length,
      ((ertRuns I U t)[k]).job = j ∧ ((ertRuns I U t)[k]).completed = true := by
  classical
  induction hcard : U.card generalizing U t with
  | zero => simp [Finset.card_eq_zero.mp hcard] at hj
  | succ m ih =>
    have hU : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r₀, hjr, _, _, hcr, hjU, heq⟩ := ertRuns_step I hU t
    rw [← hjr] at hjU heq
    have hcard' : (U.erase r₀.job).card = m := by
      rw [Finset.card_erase_of_mem hjU, hcard]; omega
    suffices h : ∀ L : List (Run I), L = r₀ :: ertRuns I (U.erase r₀.job) r₀.stop →
        ∃! k : Fin L.length, (L[k]).job = j ∧ (L[k]).completed = true from h _ heq
    rintro _ rfl
    by_cases hjj : j = r₀.job
    · apply existsUnique_cons_of_head (P := fun r : Run I ↦ r.job = j ∧ r.completed = true)
        ⟨hjj.symm, hcr⟩
      intro r hr ⟨hrj, _⟩
      have hmem := (ertRuns_mem_iff I (U.erase r₀.job) r₀.stop j).mp ⟨r, hr, hrj⟩
      rw [hjj] at hmem
      exact (Finset.mem_erase.mp hmem).1 rfl
    · apply existsUnique_cons_of_tail (P := fun r : Run I ↦ r.job = j ∧ r.completed = true)
        (fun h ↦ hjj h.1.symm)
      exact ih _ r₀.stop (Finset.mem_erase.mpr ⟨hjj, hj⟩) hcard'

private theorem ertRuns_trace_agree {I₁ I₂ : Instance} (h : I₁.n ≤ I₂.n) (T : ℝ)
    (hag : AgreesBefore I₁ I₂ h T) (U₁ : Finset (Fin I₁.n)) (U₂ : Finset (Fin I₂.n))
    (hU : U₂.filter (fun j ↦ (I₂.jobs j).release < T) =
      (U₁.filter (fun j ↦ (I₁.jobs j).release < T)).map ⟨Fin.castLE h, Fin.castLE_injective h⟩)
    (t : ℝ) :
    ((ertRuns I₁ U₁ t).filterMap (truncateRun T)).map (TruncatedRun.castLE h) =
      (ertRuns I₂ U₂ t).filterMap (truncateRun T) := by
  classical
  let emb : Fin I₁.n ↪ Fin I₂.n := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  induction hN : U₁.card + U₂.card using Nat.strong_induction_on generalizing U₁ U₂ t with
  | ind N ih =>
    by_cases htT : T ≤ t
    · have h1 : (ertRuns I₁ U₁ t).filterMap (truncateRun T) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro r hr
        exact truncateRun_of_le_start (le_trans htT (ertRuns_start_ge I₁ U₁ t r hr))
      have h2 : (ertRuns I₂ U₂ t).filterMap (truncateRun T) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro r hr
        exact truncateRun_of_le_start (le_trans htT (ertRuns_start_ge I₂ U₂ t r hr))
      simp [h1, h2]
    · push Not at htT
      set F₁ := U₁.filter fun j ↦ (I₁.jobs j).release < T
      set F₂ := U₂.filter fun j ↦ (I₂.jobs j).release < T
      by_cases hF1 : F₁.Nonempty
      · have hF2 : F₂.Nonempty := by rw [hU]; exact hF1.map
        have hU1 : U₁.Nonempty := ⟨hF1.choose, (Finset.mem_filter.mp hF1.choose_spec).1⟩
        have hU2 : U₂.Nonempty := ⟨hF2.choose, (Finset.mem_filter.mp hF2.choose_spec).1⟩
        have hinf_eq : (U₁.inf' hU1 fun j ↦ (I₁.jobs j).release) =
            (U₂.inf' hU2 fun j ↦ (I₂.jobs j).release) ∧
            (U₁.inf' hU1 fun j ↦ (I₁.jobs j).release) < T := by
          have hinf1_lt : (U₁.inf' hU1 fun j ↦ (I₁.jobs j).release) < T := by
            obtain ⟨j, hj⟩ := hF1
            exact lt_of_le_of_lt (Finset.inf'_le _ (Finset.mem_filter.mp hj).1)
              (Finset.mem_filter.mp hj).2
          have hinf2_lt : (U₂.inf' hU2 fun j ↦ (I₂.jobs j).release) < T := by
            obtain ⟨j, hj⟩ := hF2
            exact lt_of_le_of_lt (Finset.inf'_le _ (Finset.mem_filter.mp hj).1)
              (Finset.mem_filter.mp hj).2
          refine ⟨le_antisymm ?_ ?_, hinf1_lt⟩
          · obtain ⟨j₂, hj₂U, hj₂eq⟩ := U₂.exists_mem_eq_inf' hU2 (fun j ↦ (I₂.jobs j).release)
            have hj₂F : j₂ ∈ F₂ := Finset.mem_filter.mpr ⟨hj₂U, by rw [← hj₂eq]; exact hinf2_lt⟩
            rw [hU, Finset.mem_map] at hj₂F
            obtain ⟨j₁, hj₁F, rfl⟩ := hj₂F
            simp only [Function.Embedding.coeFn_mk] at hj₂eq ⊢
            rw [hj₂eq, hag.jobs_eq j₁]
            exact Finset.inf'_le _ (Finset.mem_filter.mp hj₁F).1
          · obtain ⟨j₁, hj₁U, hj₁eq⟩ := U₁.exists_mem_eq_inf' hU1 (fun j ↦ (I₁.jobs j).release)
            have hj₁F : j₁ ∈ F₁ := Finset.mem_filter.mpr ⟨hj₁U, by rw [← hj₁eq]; exact hinf1_lt⟩
            have hj₂F : Fin.castLE h j₁ ∈ F₂ := by
              rw [hU, Finset.mem_map]
              exact ⟨j₁, hj₁F, rfl⟩
            rw [hj₁eq, ← hag.jobs_eq j₁]
            exact Finset.inf'_le _ (Finset.mem_filter.mp hj₂F).1
        obtain ⟨r₁, hj1r, hs1r, he1r, hc1r, hj₁U, hEq1⟩ := ertRuns_step I₁ hU1 t
        obtain ⟨r₂, hj2r, hs2r, he2r, hc2r, hj₂U, hEq2⟩ := ertRuns_step I₂ hU2 t
        set t₁' := max t (U₁.inf' hU1 fun j ↦ (I₁.jobs j).release)
        set t₂' := max t (U₂.inf' hU2 fun j ↦ (I₂.jobs j).release)
        have ht'_eq : t₁' = t₂' := by simp [t₁', t₂', hinf_eq.1]
        have ht'_lt : t₁' < T := max_lt htT hinf_eq.2
        set avail₁ := U₁.filter fun j ↦ (I₁.jobs j).release ≤ t₁'
        set avail₂ := U₂.filter fun j ↦ (I₂.jobs j).release ≤ t₂'
        have havail_eq : avail₂ = avail₁.map emb := by
          ext j₂
          simp only [avail₂, avail₁, emb, Finset.mem_filter, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨hj₂U, hj₂le⟩
            have hj₂F : j₂ ∈ F₂ := Finset.mem_filter.mpr
              ⟨hj₂U, lt_of_le_of_lt hj₂le (ht'_eq ▸ ht'_lt)⟩
            rw [hU, Finset.mem_map] at hj₂F
            obtain ⟨j₁, hj₁F, hj₁eq⟩ := hj₂F
            simp only [Function.Embedding.coeFn_mk] at hj₁eq
            subst hj₁eq
            exact ⟨j₁, ⟨(Finset.mem_filter.mp hj₁F).1,
              by rw [← hag.jobs_eq j₁, ht'_eq]; exact hj₂le⟩, rfl⟩
          · rintro ⟨j₁, ⟨hj₁U, hj₁le⟩, rfl⟩
            have hj₁F : j₁ ∈ F₁ := Finset.mem_filter.mpr ⟨hj₁U, lt_of_le_of_lt hj₁le ht'_lt⟩
            have hj₂F : Fin.castLE h j₁ ∈ F₂ := by rw [hU, Finset.mem_map]; exact ⟨j₁, hj₁F, rfl⟩
            exact ⟨(Finset.mem_filter.mp hj₂F).1,
              by rw [hag.jobs_eq j₁, ← ht'_eq]; exact hj₁le⟩
        have havail₁ : avail₁.Nonempty := by
          obtain ⟨j₀, hj₀U, hj₀min⟩ := U₁.exists_mem_eq_inf' hU1 (fun j ↦ (I₁.jobs j).release)
          exact ⟨j₀, Finset.mem_filter.mpr
            ⟨hj₀U, by dsimp only [t₁']; rw [← hj₀min]; exact le_max_right _ _⟩⟩
        have havail₂ : avail₂.Nonempty := by rw [havail_eq]; exact havail₁.map
        set j₁ := avail₁.min' havail₁
        set j₂ := avail₂.min' havail₂
        have hj_eq : j₂ = Fin.castLE h j₁ := by
          apply le_antisymm
          · apply Finset.min'_le
            rw [havail_eq, Finset.mem_map]
            exact ⟨j₁, Finset.min'_mem avail₁ havail₁, rfl⟩
          · have hj₂m : j₂ ∈ avail₂ := Finset.min'_mem avail₂ havail₂
            rw [havail_eq, Finset.mem_map] at hj₂m
            obtain ⟨x, hx, hx_eq⟩ := hj₂m
            simp only [emb, Function.Embedding.coeFn_mk] at hx_eq
            rw [← hx_eq]
            exact Finset.min'_le avail₁ x hx
        have hjob_eq : I₂.jobs j₂ = I₁.jobs j₁ := by rw [hj_eq, hag.jobs_eq j₁]
        have hr_job : r₂.job = Fin.castLE h r₁.job := by rw [hj2r, hj1r, hj_eq]
        have hr_start : r₁.start = r₂.start := by rw [hs1r, hs2r, ht'_eq]
        have hr_stop : r₁.stop = r₂.stop := by rw [he1r, he2r, hinf_eq.1, hjob_eq]
        have hU_erase : (U₂.erase j₂).filter (fun j ↦ (I₂.jobs j).release < T) =
            ((U₁.erase j₁).filter (fun j ↦ (I₁.jobs j).release < T)).map
              ⟨Fin.castLE h, Fin.castLE_injective h⟩ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨⟨hxne, hxU⟩, hxlt⟩
            have hxF : x ∈ F₂ := Finset.mem_filter.mpr ⟨hxU, hxlt⟩
            rw [hU, Finset.mem_map] at hxF
            obtain ⟨y, hyF, hyeq⟩ := hxF
            simp only [Function.Embedding.coeFn_mk] at hyeq
            subst hyeq
            refine ⟨y, ⟨⟨fun hy ↦ hxne (by rw [hj_eq, hy]), (Finset.mem_filter.mp hyF).1⟩,
              (Finset.mem_filter.mp hyF).2⟩, rfl⟩
          · rintro ⟨y, ⟨⟨hyne, hyU⟩, hylt⟩, rfl⟩
            have hyF : y ∈ F₁ := Finset.mem_filter.mpr ⟨hyU, hylt⟩
            have hxF : Fin.castLE h y ∈ F₂ := by rw [hU, Finset.mem_map]; exact ⟨y, hyF, rfl⟩
            refine ⟨⟨fun heq ↦ hyne (Fin.castLE_injective h (heq.trans hj_eq)),
              (Finset.mem_filter.mp hxF).1⟩, (Finset.mem_filter.mp hxF).2⟩
        have hlt_card : (U₁.erase j₁).card + (U₂.erase j₂).card < N := by
          have h1 := Finset.card_erase_lt_of_mem hj₁U
          have h2 := Finset.card_erase_lt_of_mem hj₂U
          omega
        have hih := ih _ hlt_card (U₁.erase j₁) (U₂.erase j₂) hU_erase r₁.stop rfl
        rw [hEq1, hEq2]
        by_cases hstop1 : r₁.stop < T
        · have hstop2 : r₂.stop < T := hr_stop ▸ hstop1
          simp only [List.filterMap_cons, truncateRun_of_stop_lt hstop1,
            truncateRun_of_stop_lt hstop2, List.map_cons, TruncatedRun.castLE_mk, hr_job, hr_start,
            hr_stop, hc1r, hc2r]
          congr 1
          rw [← hr_stop]
          exact hih
        · have hstop1' : T ≤ r₁.stop := not_lt.mp hstop1
          have hstop2' : T ≤ r₂.stop := hr_stop ▸ hstop1'
          have hs1_lt : r₁.start < T := hs1r ▸ ht'_lt
          have hs2_lt : r₂.start < T := hr_start ▸ hs1_lt
          simp only [List.filterMap_cons,
            truncateRun_of_start_lt_of_le_stop hs1_lt hstop1',
            truncateRun_of_start_lt_of_le_stop hs2_lt hstop2',
            List.map_cons, TruncatedRun.castLE_mk, hr_job, hr_start]
          congr 1
          rw [← hr_stop]
          exact hih
      · -- Neither `U₁` nor `U₂` has any job releasing strictly before `T`.
        have hF2 : ¬ F₂.Nonempty := by
          rw [hU]
          intro ⟨x, hx⟩
          obtain ⟨y, hy, _⟩ := Finset.mem_map.mp hx
          exact hF1 ⟨y, hy⟩
        have h1 : (ertRuns I₁ U₁ t).filterMap (truncateRun T) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro r hr
          have hjU : r.job ∈ U₁ := (ertRuns_mem_iff I₁ U₁ t r.job).mp ⟨r, hr, rfl⟩
          have hrel : T ≤ (I₁.jobs r.job).release := by
            by_contra hlt
            push Not at hlt
            exact hF1 ⟨r.job, Finset.mem_filter.mpr ⟨hjU, hlt⟩⟩
          exact truncateRun_of_le_start (le_trans hrel r.release_le_start)
        have h2 : (ertRuns I₂ U₂ t).filterMap (truncateRun T) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro r hr
          have hjU : r.job ∈ U₂ := (ertRuns_mem_iff I₂ U₂ t r.job).mp ⟨r, hr, rfl⟩
          have hrel : T ≤ (I₂.jobs r.job).release := by
            by_contra hlt
            push Not at hlt
            exact hF2 ⟨r.job, Finset.mem_filter.mpr ⟨hjU, hlt⟩⟩
          exact truncateRun_of_le_start (le_trans hrel r.release_le_start)
        simp [h1, h2]

/-- Concrete non-preemptive earliest-release-time online algorithm, witnessing that
`OnlineAlgorithm` is non-vacuously inhabited on the full general model (including `p_j = 0`). -/
noncomputable def ertOnlineAlgorithm : OnlineAlgorithm where
  run I :=
    { runs := ertRuns I Finset.univ 0
      ordered := ertRuns_chain I Finset.univ 0
      complete_unique := fun j ↦ ertRuns_complete_unique I Finset.univ 0 (Finset.mem_univ j) }
  causal {I₁ I₂} h T hag := by
    apply scheduleAgreesBefore_of_runs
    apply ertRuns_trace_agree h T hag Finset.univ Finset.univ
    ext j₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hlt
      have hlt_n : j₂.val < I₁.n := by
        by_contra hge
        push Not at hge
        linarith [hag.release_ge hge]
      refine ⟨⟨j₂.val, hlt_n⟩, ?_, Fin.ext rfl⟩
      rw [← hag.jobs_eq ⟨j₂.val, hlt_n⟩]
      exact hlt
    · rintro ⟨j₁, hj₁, rfl⟩
      rw [hag.jobs_eq j₁]
      exact hj₁

/-- Non-vacuity witness: `OnlineAlgorithm` is inhabited. -/
theorem onlineAlgorithm_nonempty : Nonempty OnlineAlgorithm :=
  ⟨ertOnlineAlgorithm⟩

end Papers.arxiv_2510_09589

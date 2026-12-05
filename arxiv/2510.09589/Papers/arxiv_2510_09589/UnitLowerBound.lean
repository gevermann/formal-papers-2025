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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lower Bound for Unit-Sized Jobs with Restarts

Formalizes Section 3, Theorem 3 (`main.tex:457–492`) of Amouzandeh et al. (`arXiv:2510.09589`):
every deterministic online algorithm for `1 | r_j, online, p_j = 1, restart | W C_max` has
competitive ratio at least `R₂ ≈ 1.2344`, the unique real root of `4 * x ^ 3 - x ^ 2 - 6 = 0`.

## Main results

* `Papers.arxiv_2510_09589.unit_lower_bound`: for every `A : OnlineUnitAlgorithm`, there exists
  a unit-job instance `I` (`hI : I.IsUnit`) with `R₂ ≤ (A.run I hI).weightedMakespan / opt I`.
* `Papers.arxiv_2510_09589.unit_lower_bound_not_competitive`: no `OnlineUnitAlgorithm` is
  `c`-competitive for `c < R₂`.
* `Papers.arxiv_2510_09589.unit_lower_bound_competitiveRatio`:
  `ENNReal.ofReal R₂ ≤ unitCompetitiveRatio A` for every `A : OnlineUnitAlgorithm`.
-/

public section

namespace Papers.arxiv_2510_09589

/-! ### Parameters and Adversarial Unit-Job Instances for Theorem 3 -/

/-- Release time `r₂ = 3 / R₂ - 2 ≈ 0.4303` of job 2 in Theorem 3. -/
noncomputable def unitLB_r2 : ℝ :=
  3 / R2 - 2

/-- Release time `r₃b = 6 / R₂ ^ 2 - 3 ≈ 0.9376` of job 3 in Case 2 of Theorem 3. -/
noncomputable def unitLB_r3b : ℝ :=
  6 / R2 ^ 2 - 3

/-- Bounds `0 < unitLB_r2 < 1`. -/
theorem unitLB_r2_bounds : 0 < unitLB_r2 ∧ unitLB_r2 < 1 := by
  have h1 := R2_gt
  have h2 := R2_lt
  have hpos := R2_pos
  unfold unitLB_r2
  constructor
  · rw [sub_pos, lt_div_iff₀ hpos]; linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]; linarith

/-- Bounds `unitLB_r2 < unitLB_r3b`, `unitLB_r3b < 1`, and `9 / 10 < unitLB_r3b`. -/
theorem unitLB_r3b_bounds :
    unitLB_r2 < unitLB_r3b ∧ unitLB_r3b < 1 ∧ (9 / 10 : ℝ) < unitLB_r3b := by
  have h1 := R2_gt
  have h2 := R2_lt
  have hpos := R2_pos
  have hR2sq : 0 < R2 ^ 2 := pow_pos hpos 2
  unfold unitLB_r2 unitLB_r3b
  refine ⟨?_, ?_, ?_⟩
  · have hsub : 6 / R2 ^ 2 - 3 - (3 / R2 - 2) = (6 - 3 * R2 - R2 ^ 2) / R2 ^ 2 := by
      field_simp; ring
    have hpos_num : 0 < 6 - 3 * R2 - R2 ^ 2 := by nlinarith
    have := div_pos hpos_num hR2sq
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hR2sq]
    nlinarith
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hR2sq]
    nlinarith

/-- Key identity `unitLB_r3b + 4 = 4 * R₂`. -/
theorem unitLB_r3b_add_four : unitLB_r3b + 4 = 4 * R2 := by
  have hne : R2 ≠ 0 := R2_pos.ne'
  have hne2 : R2 ^ 2 ≠ 0 := pow_ne_zero 2 hne
  unfold unitLB_r3b
  have h1 : 6 / R2 ^ 2 - 3 + 4 = (6 + R2 ^ 2) / R2 ^ 2 := by
    rw [eq_div_iff hne2]
    have hmul : 6 / R2 ^ 2 * R2 ^ 2 = 6 := div_mul_cancel₀ 6 hne2
    linarith
  rw [h1, div_eq_iff hne2]
  have := R2_eq
  linarith

/-- Key identity `2 * (unitLB_r2 + 2) = R₂ * (unitLB_r3b + 3)`. -/
theorem unitLB_case2_eq : 2 * (unitLB_r2 + 2) = R2 * (unitLB_r3b + 3) := by
  have hne : R2 ≠ 0 := R2_pos.ne'
  unfold unitLB_r2 unitLB_r3b
  field_simp
  ring

/-- Job 1 of Theorem 3: `r₁ = 0`, `p₁ = 1`, `w₁ = 1`. -/
def unitJob1 : Job where
  release := 0
  processing := 1
  weight := 1
  release_nonneg := le_rfl
  processing_nonneg := zero_le_one
  weight_pos := zero_lt_one

/-- Job 2 of Theorem 3: `r₂ = 3 / R₂ - 2`, `p₂ = 1`, `w₂ = 4 / 3`. -/
noncomputable def unitJob2 : Job where
  release := unitLB_r2
  processing := 1
  weight := 4 / 3
  release_nonneg := unitLB_r2_bounds.1.le
  processing_nonneg := zero_le_one
  weight_pos := by norm_num

/-- Job 3 in Case 1 of Theorem 3: `r₃ = 1 + r₂`, `p₃ = 1`, `w₃ = (3 + r₂) / (2 + r₂)`. -/
noncomputable def unitJob3a : Job where
  release := 1 + unitLB_r2
  processing := 1
  weight := (3 + unitLB_r2) / (2 + unitLB_r2)
  release_nonneg := by linarith [unitLB_r2_bounds.1]
  processing_nonneg := zero_le_one
  weight_pos := div_pos (by linarith [unitLB_r2_bounds.1]) (by linarith [unitLB_r2_bounds.1])

/-- Job 3 in Case 2 of Theorem 3 with release time `r₃ ≥ 0`, `p₃ = 1`, `w₃ = 2`. -/
def unitJob3b (r3 : ℝ) (hr3 : 0 ≤ r3) : Job where
  release := r3
  processing := 1
  weight := 2
  release_nonneg := hr3
  processing_nonneg := zero_le_one
  weight_pos := by norm_num

/-- Job 4 in Case 2 of Theorem 3: `r₄ = 3`, `p₄ = 1`, `w₄ = 1`. -/
def unitJob4 : Job where
  release := 3
  processing := 1
  weight := 1
  release_nonneg := by norm_num
  processing_nonneg := zero_le_one
  weight_pos := zero_lt_one

/-- Two-job prefix instance `{1, 2}` for Theorem 3. -/
noncomputable abbrev unitInst2 : Instance where
  n := 2
  nonempty := by decide
  jobs
    | ⟨0, _⟩ => unitJob1
    | ⟨1, _⟩ => unitJob2

/-- Three-job Case 1 instance `{1, 2, 3a}` for Theorem 3. -/
noncomputable abbrev unitInst3a : Instance where
  n := 3
  nonempty := by decide
  jobs
    | ⟨0, _⟩ => unitJob1
    | ⟨1, _⟩ => unitJob2
    | ⟨2, _⟩ => unitJob3a

/-- Three-job Case 2 instance `{1, 2, 3b(r₃)}` for Theorem 3. -/
noncomputable abbrev unitInst3b (r3 : ℝ) (hr3 : 0 ≤ r3) : Instance where
  n := 3
  nonempty := by decide
  jobs
    | ⟨0, _⟩ => unitJob1
    | ⟨1, _⟩ => unitJob2
    | ⟨2, _⟩ => unitJob3b r3 hr3

/-- Four-job Case 2 instance `{1, 2, 3b(r₃), 4}` for Theorem 3. -/
noncomputable abbrev unitInst4 (r3 : ℝ) (hr3 : 0 ≤ r3) : Instance where
  n := 4
  nonempty := by decide
  jobs
    | ⟨0, _⟩ => unitJob1
    | ⟨1, _⟩ => unitJob2
    | ⟨2, _⟩ => unitJob3b r3 hr3
    | ⟨3, _⟩ => unitJob4

/-- `unitInst2` has unit processing times. -/
theorem unitInst2_isUnit : unitInst2.IsUnit := by
  rw [Instance.isUnit_iff]; intro j
  match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-- `unitInst3a` has unit processing times. -/
theorem unitInst3a_isUnit : unitInst3a.IsUnit := by
  rw [Instance.isUnit_iff]; intro j
  match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

/-- `unitInst3b r3 hr3` has unit processing times. -/
theorem unitInst3b_isUnit (r3 : ℝ) (hr3 : 0 ≤ r3) : (unitInst3b r3 hr3).IsUnit := by
  rw [Instance.isUnit_iff]; intro j
  match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

/-- `unitInst4 r3 hr3` has unit processing times. -/
theorem unitInst4_isUnit (r3 : ℝ) (hr3 : 0 ≤ r3) : (unitInst4 r3 hr3).IsUnit := by
  rw [Instance.isUnit_iff]; intro j
  match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

/-! ### Prefix Agreement Lemmas -/

private theorem agreesBefore_unit2_unit3a :
    AgreesBefore unitInst2 unitInst3a (by decide) (1 + unitLB_r2) := by
  rw [agreesBefore_iff]
  constructor
  · intro j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  · intro j hj
    match j with
    | ⟨0, _⟩ => exfalso; change 2 ≤ 0 at hj; omega
    | ⟨1, _⟩ => exfalso; change 2 ≤ 1 at hj; omega
    | ⟨2, _⟩ => exact le_rfl

private theorem agreesBefore_unit2_unit3b (r3 : ℝ) (hr3 : 0 ≤ r3) :
    AgreesBefore unitInst2 (unitInst3b r3 hr3) (by change 2 ≤ 3; omega) r3 := by
  rw [agreesBefore_iff]
  constructor
  · intro j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  · intro j hj
    match j with
    | ⟨0, _⟩ => exfalso; change 2 ≤ 0 at hj; omega
    | ⟨1, _⟩ => exfalso; change 2 ≤ 1 at hj; omega
    | ⟨2, _⟩ => exact le_rfl

private theorem agreesBefore_unit3b_unit4 (r3 : ℝ) (hr3 : 0 ≤ r3) :
    AgreesBefore (unitInst3b r3 hr3) (unitInst4 r3 hr3) (by change 3 ≤ 4; omega) 3 := by
  rw [agreesBefore_iff]
  constructor
  · intro j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  · intro j hj
    match j with
    | ⟨0, _⟩ => exfalso; change 3 ≤ 0 at hj; omega
    | ⟨1, _⟩ => exfalso; change 3 ≤ 1 at hj; omega
    | ⟨2, _⟩ => exfalso; change 3 ≤ 2 at hj; omega
    | ⟨3, _⟩ => exact le_rfl

/-! ### Optimal Cost Upper Bounds -/

/-- `opt unitInst2 ≤ 3 / R₂` via schedule `(2, 1)`. -/
theorem opt_unitInst2_le : opt unitInst2 ≤ 3 / R2 := by
  let π : Equiv.Perm (Fin unitInst2.n) := Equiv.swap (0 : Fin 2) 1
  have hπ0 : π (0 : Fin unitInst2.n) = ⟨1, by decide⟩ := by decide
  have hπ1 : π (1 : Fin unitInst2.n) = ⟨0, by decide⟩ := by decide
  refine le_trans (opt_le_permSchedule unitInst2 π) ?_
  rw [Schedule.weightedMakespan_le_iff]
  have hr2_add : unitLB_r2 + 2 = 3 / R2 := by unfold unitLB_r2; ring
  have hps0 : permStart unitInst2 π 0 = unitLB_r2 := by
    rw [permStart_zero]
    change (unitInst2.jobs (π (0 : Fin unitInst2.n))).release = unitLB_r2
    rw [hπ0]; rfl
  have hps1 : permStart unitInst2 π 1 = unitLB_r2 + 1 := by
    rw [permStart_succ unitInst2 π (by decide : 0 + 1 < unitInst2.n), hps0]
    change max (unitInst2.jobs (π (1 : Fin unitInst2.n))).release
      (unitLB_r2 + (unitInst2.jobs (π (0 : Fin unitInst2.n))).processing) = unitLB_r2 + 1
    rw [hπ1, hπ0]
    simp only [unitJob1, unitJob2]
    rw [max_eq_right (by linarith [unitLB_r2_bounds.1])]
  intro j
  match j with
  | ⟨0, _⟩ =>
    have hct := permSchedule_completionTime unitInst2 π (1 : Fin unitInst2.n)
    rw [hπ1] at hct
    change unitJob1.weight * (permSchedule unitInst2 π).completionTime ⟨0, by decide⟩ ≤ 3 / R2
    rw [hct, show ((1 : Fin unitInst2.n) : ℕ) = 1 from rfl, hps1]
    simp only [unitJob1]
    linarith
  | ⟨1, _⟩ =>
    have hct := permSchedule_completionTime unitInst2 π (0 : Fin unitInst2.n)
    rw [hπ0] at hct
    change unitJob2.weight * (permSchedule unitInst2 π).completionTime ⟨1, by decide⟩ ≤ 3 / R2
    rw [hct, show ((0 : Fin unitInst2.n) : ℕ) = 0 from rfl, hps0]
    simp only [unitJob2]
    have hR2 : 1 < R2 := by linarith [R2_gt]
    have hdiv : 1 / R2 < 1 := (div_lt_one R2_pos).mpr hR2
    have h3div : 3 / R2 = 3 * (1 / R2) := by ring
    unfold unitLB_r2
    linarith

/-- `opt unitInst3a ≤ 3 / R₂ + 1` via schedule `(2, 3a, 1)`. -/
theorem opt_unitInst3a_le : opt unitInst3a ≤ 3 / R2 + 1 := by
  let π : Equiv.Perm (Fin unitInst3a.n) :=
    (Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)
  have hπ0 : π (0 : Fin unitInst3a.n) = ⟨1, by decide⟩ := by decide
  have hπ1 : π (1 : Fin unitInst3a.n) = ⟨2, by decide⟩ := by decide
  have hπ2 : π (2 : Fin unitInst3a.n) = ⟨0, by decide⟩ := by decide
  refine le_trans (opt_le_permSchedule unitInst3a π) ?_
  rw [Schedule.weightedMakespan_le_iff]
  have hr2_add : unitLB_r2 + 2 = 3 / R2 := by unfold unitLB_r2; ring
  have hps0 : permStart unitInst3a π 0 = unitLB_r2 := by
    rw [permStart_zero]
    change (unitInst3a.jobs (π (0 : Fin unitInst3a.n))).release = unitLB_r2
    rw [hπ0]; rfl
  have hps1 : permStart unitInst3a π 1 = unitLB_r2 + 1 := by
    rw [permStart_succ unitInst3a π (by decide : 0 + 1 < unitInst3a.n), hps0]
    change max (unitInst3a.jobs (π (1 : Fin unitInst3a.n))).release
      (unitLB_r2 + (unitInst3a.jobs (π (0 : Fin unitInst3a.n))).processing) = unitLB_r2 + 1
    rw [hπ1, hπ0]
    simp only [unitJob3a, unitJob2]
    rw [add_comm 1 unitLB_r2, max_self]
  have hps2 : permStart unitInst3a π 2 = unitLB_r2 + 2 := by
    rw [permStart_succ unitInst3a π (by decide : 1 + 1 < unitInst3a.n), hps1]
    change max (unitInst3a.jobs (π (2 : Fin unitInst3a.n))).release
      (unitLB_r2 + 1 + (unitInst3a.jobs (π (1 : Fin unitInst3a.n))).processing) = unitLB_r2 + 2
    rw [hπ2, hπ1]
    simp only [unitJob1, unitJob3a]
    rw [max_eq_right (by linarith [unitLB_r2_bounds.1])]
    ring
  intro j
  match j with
  | ⟨0, _⟩ =>
    have hct := permSchedule_completionTime unitInst3a π (2 : Fin unitInst3a.n)
    rw [hπ2] at hct
    change unitJob1.weight *
      (permSchedule unitInst3a π).completionTime ⟨0, by decide⟩ ≤ 3 / R2 + 1
    rw [hct, show ((2 : Fin unitInst3a.n) : ℕ) = 2 from rfl, hps2]
    simp only [unitJob1]
    linarith
  | ⟨1, _⟩ =>
    have hct := permSchedule_completionTime unitInst3a π (0 : Fin unitInst3a.n)
    rw [hπ0] at hct
    change unitJob2.weight *
      (permSchedule unitInst3a π).completionTime ⟨1, by decide⟩ ≤ 3 / R2 + 1
    rw [hct, show ((0 : Fin unitInst3a.n) : ℕ) = 0 from rfl, hps0]
    simp only [unitJob2]
    have hR2 : 1 < R2 := by linarith [R2_gt]
    have hdiv : 1 / R2 < 1 := (div_lt_one R2_pos).mpr hR2
    have h3div : 3 / R2 = 3 * (1 / R2) := by ring
    unfold unitLB_r2
    linarith
  | ⟨2, _⟩ =>
    have hct := permSchedule_completionTime unitInst3a π (1 : Fin unitInst3a.n)
    rw [hπ1] at hct
    change unitJob3a.weight *
      (permSchedule unitInst3a π).completionTime ⟨2, by decide⟩ ≤ 3 / R2 + 1
    rw [hct, show ((1 : Fin unitInst3a.n) : ℕ) = 1 from rfl, hps1]
    simp only [unitJob3a]
    have hden : 2 + unitLB_r2 ≠ 0 := by linarith [unitLB_r2_bounds.1]
    have hcancel : (3 + unitLB_r2) / (2 + unitLB_r2) * (unitLB_r2 + 1 + 1) = 3 + unitLB_r2 := by
      have : unitLB_r2 + 1 + 1 = 2 + unitLB_r2 := by ring
      rw [this, div_mul_cancel₀ _ hden]
    rw [hcancel]
    linarith

/-- For any `r₃ ∈ [r₃b, 1]`, `opt (unitInst3b r₃) ≤ r₃ + 3` via schedule `(3b, 2, 1)`. -/
theorem opt_unitInst3b_le {r3 : ℝ} (hr3_lo : unitLB_r3b ≤ r3) (hr3_hi : r3 ≤ 1) :
    opt (unitInst3b r3 (by linarith [unitLB_r3b_bounds.2.2])) ≤ r3 + 3 := by
  let hr3 : 0 ≤ r3 := by linarith [unitLB_r3b_bounds.2.2]
  let I := unitInst3b r3 hr3
  let π : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 2
  have hπ0 : π (0 : Fin 3) = (2 : Fin 3) := by decide
  have hπ1 : π (1 : Fin 3) = (1 : Fin 3) := by decide
  have hπ2 : π (2 : Fin 3) = (0 : Fin 3) := by decide
  refine le_trans (opt_le_permSchedule I π) ?_
  rw [Schedule.weightedMakespan_le_iff]
  have hps0 : permStart I π 0 = r3 := by
    rw [permStart_zero]
    change (I.jobs (π (0 : Fin 3))).release = r3
    rw [hπ0]; rfl
  have hps1 : permStart I π 1 = r3 + 1 := by
    rw [permStart_succ I π (by decide : 0 + 1 < 3), hps0]
    change max (I.jobs (π (1 : Fin 3))).release
      (r3 + (I.jobs (π (0 : Fin 3))).processing) = r3 + 1
    rw [hπ1, hπ0]
    simp only [I, unitJob2, unitJob3b]
    rw [max_eq_right (by linarith [unitLB_r3b_bounds.1])]
  have hps2 : permStart I π 2 = r3 + 2 := by
    rw [permStart_succ I π (by decide : 1 + 1 < 3), hps1]
    change max (I.jobs (π (2 : Fin 3))).release
      (r3 + 1 + (I.jobs (π (1 : Fin 3))).processing) = r3 + 2
    rw [hπ2, hπ1]
    simp only [I, unitJob1, unitJob2]
    rw [max_eq_right (by linarith [hr3])]
    ring
  intro j
  match j with
  | ⟨0, _⟩ =>
    have hct := permSchedule_completionTime I π (2 : Fin 3)
    rw [hπ2] at hct
    change unitJob1.weight * (permSchedule I π).completionTime (0 : Fin 3) ≤ r3 + 3
    rw [hct, Fin.val_two, hps2]
    simp only [I, unitJob1]
    linarith
  | ⟨1, _⟩ =>
    have hct := permSchedule_completionTime I π (1 : Fin 3)
    rw [hπ1] at hct
    change unitJob2.weight * (permSchedule I π).completionTime (1 : Fin 3) ≤ r3 + 3
    rw [hct, Fin.val_one, hps1]
    simp only [I, unitJob2]
    linarith
  | ⟨2, _⟩ =>
    have hct := permSchedule_completionTime I π (0 : Fin 3)
    rw [hπ0] at hct
    change (unitJob3b r3 hr3).weight * (permSchedule I π).completionTime (2 : Fin 3) ≤ r3 + 3
    rw [hct, Fin.val_zero, hps0]
    simp only [I, unitJob3b]
    linarith

/-- For any `r₃ ∈ [r₃b, 1]`, `opt (unitInst4 r₃) ≤ 4` via schedule `(1, 3b, 2, 4)`. -/
theorem opt_unitInst4_le {r3 : ℝ} (hr3_lo : unitLB_r3b ≤ r3) (hr3_hi : r3 ≤ 1) :
    opt (unitInst4 r3 (by linarith [unitLB_r3b_bounds.2.2])) ≤ 4 := by
  let hr3 : 0 ≤ r3 := by linarith [unitLB_r3b_bounds.2.2]
  let I := unitInst4 r3 hr3
  let π : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) 2
  have hπ0 : π (0 : Fin 4) = (0 : Fin 4) := by decide
  have hπ1 : π (1 : Fin 4) = (2 : Fin 4) := by decide
  have hπ2 : π (2 : Fin 4) = (1 : Fin 4) := by decide
  have hπ3 : π (3 : Fin 4) = (3 : Fin 4) := by decide
  refine le_trans (opt_le_permSchedule I π) ?_
  rw [Schedule.weightedMakespan_le_iff]
  have hps0 : permStart I π 0 = 0 := by
    rw [permStart_zero]
    change (I.jobs (π (0 : Fin 4))).release = 0
    rw [hπ0]; rfl
  have hps1 : permStart I π 1 = 1 := by
    rw [permStart_succ I π (by decide : 0 + 1 < 4), hps0]
    change max (I.jobs (π (1 : Fin 4))).release
      (0 + (I.jobs (π (0 : Fin 4))).processing) = 1
    rw [hπ1, hπ0]
    simp only [I, unitJob3b, unitJob1]
    rw [zero_add, max_eq_right hr3_hi]
  have hps2 : permStart I π 2 = 2 := by
    rw [permStart_succ I π (by decide : 1 + 1 < 4), hps1]
    change max (I.jobs (π (2 : Fin 4))).release
      (1 + (I.jobs (π (1 : Fin 4))).processing) = 2
    rw [hπ2, hπ1]
    simp only [I, unitJob2, unitJob3b]
    rw [max_eq_right (by linarith [unitLB_r2_bounds.2])]
    norm_num
  have hps3 : permStart I π 3 = 3 := by
    rw [permStart_succ I π (by decide : 2 + 1 < 4), hps2]
    change max (I.jobs (π (3 : Fin 4))).release
      (2 + (I.jobs (π (2 : Fin 4))).processing) = 3
    rw [hπ3, hπ2]
    simp only [I, unitJob4, unitJob2]
    norm_num
  intro j
  match j with
  | ⟨0, _⟩ =>
    have hct := permSchedule_completionTime I π (0 : Fin 4)
    rw [hπ0] at hct
    change unitJob1.weight * (permSchedule I π).completionTime (0 : Fin 4) ≤ 4
    rw [hct, Fin.val_zero, hps0]
    simp only [I, unitJob1]
    norm_num
  | ⟨1, _⟩ =>
    have hct := permSchedule_completionTime I π (2 : Fin 4)
    rw [hπ2] at hct
    change unitJob2.weight * (permSchedule I π).completionTime (1 : Fin 4) ≤ 4
    rw [hct, Fin.val_two, hps2]
    simp only [I, unitJob2]
    norm_num
  | ⟨2, _⟩ =>
    have hct := permSchedule_completionTime I π (1 : Fin 4)
    rw [hπ1] at hct
    change (unitJob3b r3 hr3).weight * (permSchedule I π).completionTime (2 : Fin 4) ≤ 4
    rw [hct, Fin.val_one, hps1]
    simp only [I, unitJob3b]
    norm_num
  | ⟨3, _⟩ =>
    have hct := permSchedule_completionTime I π (3 : Fin 4)
    rw [hπ3] at hct
    change unitJob4.weight * (permSchedule I π).completionTime (3 : Fin 4) ≤ 4
    rw [hct, show ((3 : Fin 4) : ℕ) = 3 from rfl, hps3]
    simp only [I, unitJob4]
    norm_num

/-! ### Theorem 3 (Unit-Sized Lower Bound, `main.tex:457–492`) -/

/-- Helper: if `S₁` and `S₂` agree before `T`, and job `j` completes strictly before `T` in `S₂`,
then `j` completes at the exact same time in `S₁`. -/
private theorem completionTime_eq_of_lt_symm {I₁ I₂ : Instance} {h : I₁.n ≤ I₂.n} {T : ℝ}
    {S₁ : Schedule I₁} {S₂ : Schedule I₂} (hag : ScheduleAgreesBefore h T S₁ S₂)
    {j : Fin I₁.n} (hlt : S₂.completionTime (Fin.castLE h j) < T) :
    S₁.completionTime j = S₂.completionTime (Fin.castLE h j) := by
  obtain ⟨r₁, hr₁, hjob, _, hstop, hcomp⟩ :=
    hag.mem_of_stop_lt_symm (S₂.completionRun_mem (Fin.castLE h j))
      (by rwa [Schedule.completionRun_stop])
  have hjob' : r₁.job = j :=
    Fin.castLE_injective h (hjob.trans (S₂.completionRun_job (Fin.castLE h j)))
  have hcomp' : r₁.completed = true :=
    hcomp.trans (S₂.completionRun_completed (Fin.castLE h j))
  obtain ⟨k, hk⟩ := List.mem_iff_getElem.mp hr₁
  have hss := S₁.start_stop_eq_of_completed (k := ⟨k, hk.1⟩)
    (by simpa [Fin.getElem_fin, hk.2] using hjob')
    (by simpa [Fin.getElem_fin, hk.2] using hcomp')
  have h1 : r₁.stop = S₁.completionTime j := by simpa [Fin.getElem_fin, hk.2] using hss.2
  rw [Schedule.completionRun_stop] at hstop
  exact h1.symm.trans hstop

/-- **Theorem 3** (`arXiv:2510.09589`, Section 3): every deterministic online algorithm for
`1 | r_j, online, p_j = 1, restart | W C_max` achieves a ratio of at least `R₂` on an adversarial
unit-job instance. -/
theorem unit_lower_bound (A : OnlineUnitAlgorithm) :
    ∃ (I : Instance) (hI : I.IsUnit),
      R2 ≤ (A.run I hI).weightedMakespan / opt I := by
  let S2 := A.run unitInst2 unitInst2_isUnit
  have hopt2_pos : 0 < opt unitInst2 := opt_pos_unit unitInst2_isUnit
  have hr2_add : unitLB_r2 + 2 = 3 / R2 := by unfold unitLB_r2; ring
  rcases S2.pairwise_nonoverlap (i := (0 : Fin 2)) (j := (1 : Fin 2))
      (Fin.ne_of_val_ne (by decide)) with h01 | h10
  · -- Case 1: On `unitInst2`, job 1 completes before job 2 starts.
    by_cases hlate : 1 + unitLB_r2 ≤ S2.completionTime (0 : Fin 2)
    · refine ⟨unitInst2, unitInst2_isUnit, (le_div_iff₀ hopt2_pos).mpr ?_⟩
      have hc1 : 3 / R2 ≤ S2.completionTime (1 : Fin 2) := by
        rw [S2.completionTime_eq_unit unitInst2_isUnit (1 : Fin 2)]
        linarith
      have hm1 := S2.le_weightedMakespan (1 : Fin 2)
      have hw1 : (unitInst2.jobs (1 : Fin 2)).weight = 4 / 3 := rfl
      rw [hw1] at hm1
      have hopt_le := opt_unitInst2_le
      nlinarith [R2_lt_four_thirds, div_pos (by norm_num : (0 : ℝ) < 3) R2_pos]
    · push Not at hlate
      let S3a := A.run unitInst3a unitInst3a_isUnit
      have hopt3a_pos : 0 < opt unitInst3a := opt_pos_unit unitInst3a_isUnit
      have hag := A.causal unitInst2_isUnit unitInst3a_isUnit (by decide) (1 + unitLB_r2)
        agreesBefore_unit2_unit3a
      have hc0_eq : S3a.completionTime (0 : Fin 3) = S2.completionTime (0 : Fin 2) :=
        hag.completionTime_eq_of_lt (j := (0 : Fin 2)) hlate
      have hc0_lt : S3a.completionTime (0 : Fin 3) < 1 + unitLB_r2 := by linarith
      have hc0_ge : 1 ≤ S3a.completionTime (0 : Fin 3) :=
        S3a.one_le_completionTime_unit unitInst3a_isUnit (0 : Fin 3)
      have h01_3a : S3a.completionTime (0 : Fin 3) ≤ S3a.finalStart (1 : Fin 3) := by
        rcases S3a.pairwise_nonoverlap (i := (0 : Fin 3)) (j := (1 : Fin 3))
            (Fin.ne_of_val_ne (by decide)) with h | h
        · exact h
        · exfalso
          have hc1_lt : S3a.completionTime (1 : Fin 3) < 1 + unitLB_r2 := by
            have := S3a.completionTime_eq_unit unitInst3a_isUnit (0 : Fin 3)
            linarith
          have hc1_S2 : S2.completionTime (1 : Fin 2) = S3a.completionTime (1 : Fin 3) :=
            completionTime_eq_of_lt_symm hag (j := (1 : Fin 2)) hc1_lt
          have := S2.completionTime_eq_unit unitInst2_isUnit (1 : Fin 2)
          have := S3a.completionTime_eq_unit unitInst3a_isUnit (0 : Fin 3)
          linarith
      refine ⟨unitInst3a, unitInst3a_isUnit, (le_div_iff₀ hopt3a_pos).mpr ?_⟩
      have hopt_le := opt_unitInst3a_le
      rcases S3a.pairwise_nonoverlap (i := (1 : Fin 3)) (j := (2 : Fin 3))
          (Fin.ne_of_val_ne (by decide)) with h12 | h21
      · have hc1_ge : 2 ≤ S3a.completionTime (1 : Fin 3) := by
          rw [S3a.completionTime_eq_unit unitInst3a_isUnit (1 : Fin 3)]
          linarith
        have hc2_ge : 3 ≤ S3a.completionTime (2 : Fin 3) := by
          rw [S3a.completionTime_eq_unit unitInst3a_isUnit (2 : Fin 3)]
          linarith
        have hm2 := S3a.le_weightedMakespan (2 : Fin 3)
        have hw2 : (unitInst3a.jobs (2 : Fin 3)).weight = (3 + unitLB_r2) / (2 + unitLB_r2) := rfl
        rw [hw2] at hm2
        have hw2_mul : (3 + unitLB_r2) / (2 + unitLB_r2) * 3 = R2 * (3 / R2 + 1) := by
          have hne : R2 ≠ 0 := R2_pos.ne'
          have hden : 2 + unitLB_r2 = 3 / R2 := by linarith
          have hnum : 3 + unitLB_r2 = 3 / R2 + 1 := by linarith
          rw [hden, hnum]
          field_simp
        have hw2_pos : 0 < (3 + unitLB_r2) / (2 + unitLB_r2) :=
          div_pos (by linarith [unitLB_r2_bounds.1]) (by linarith [unitLB_r2_bounds.1])
        have h1 : R2 * opt unitInst3a ≤ R2 * (3 / R2 + 1) :=
          mul_le_mul_of_nonneg_left hopt_le R2_pos.le
        nlinarith
      · have hs2_ge : 1 + unitLB_r2 ≤ S3a.finalStart (2 : Fin 3) := by
          simpa [unitInst3a, unitJob3a] using S3a.release_le_finalStart (2 : Fin 3)
        have hc2_ge : 3 / R2 ≤ S3a.completionTime (2 : Fin 3) := by
          rw [S3a.completionTime_eq_unit unitInst3a_isUnit (2 : Fin 3)]
          linarith
        have hc1_ge : 3 / R2 + 1 ≤ S3a.completionTime (1 : Fin 3) := by
          rw [S3a.completionTime_eq_unit unitInst3a_isUnit (1 : Fin 3)]
          linarith
        have hm1 := S3a.le_weightedMakespan (1 : Fin 3)
        have hw1 : (unitInst3a.jobs (1 : Fin 3)).weight = 4 / 3 := rfl
        rw [hw1] at hm1
        have hpos_rhs : 0 < 3 / R2 + 1 := by
          have := div_pos (by norm_num : (0 : ℝ) < 3) R2_pos
          linarith
        have h1 : R2 * opt unitInst3a ≤ R2 * (3 / R2 + 1) :=
          mul_le_mul_of_nonneg_left hopt_le R2_pos.le
        nlinarith [R2_lt_four_thirds]
  · -- Case 2: On `unitInst2`, job 2 completes before job 1 starts.
    let s2 := S2.finalStart (1 : Fin 2)
    have hs2_ge_r2 : unitLB_r2 ≤ s2 := S2.release_le_finalStart (1 : Fin 2)
    by_cases hs2_ge1 : 1 ≤ s2
    · refine ⟨unitInst2, unitInst2_isUnit, (le_div_iff₀ hopt2_pos).mpr ?_⟩
      have hc1_ge : 2 ≤ S2.completionTime (1 : Fin 2) := by
        rw [S2.completionTime_eq_unit unitInst2_isUnit (1 : Fin 2)]; linarith
      have hc0_ge : 3 ≤ S2.completionTime (0 : Fin 2) := by
        rw [S2.completionTime_eq_unit unitInst2_isUnit (0 : Fin 2)]; linarith
      have hm0 := S2.le_weightedMakespan (0 : Fin 2)
      have hw0 : (unitInst2.jobs (0 : Fin 2)).weight = 1 := rfl
      rw [hw0, one_mul] at hm0
      have hopt_mul : R2 * opt unitInst2 ≤ 3 := by
        have := mul_le_mul_of_nonneg_left opt_unitInst2_le R2_pos.le
        have hne : R2 ≠ 0 := R2_pos.ne'
        rw [mul_div_cancel₀ _ hne] at this
        exact this
      linarith
    · push Not at hs2_ge1
      let r3 : ℝ := if s2 < unitLB_r3b then unitLB_r3b else (s2 + 1) / 2
      have hr3_lo : unitLB_r3b ≤ r3 := by
        simp only [r3]; split_ifs with hlt
        · exact le_rfl
        · push Not at hlt; linarith
      have hr3_gt_s2 : s2 < r3 := by
        simp only [r3]; split_ifs with hlt
        · exact hlt
        · linarith
      have hr3_lt1 : r3 < 1 := by
        simp only [r3]; split_ifs with hlt
        · exact unitLB_r3b_bounds.2.1
        · linarith
      have hr3_nonneg : 0 ≤ r3 := by linarith [unitLB_r3b_bounds.2.2]
      let I3 := unitInst3b r3 hr3_nonneg
      let hI3 := unitInst3b_isUnit r3 hr3_nonneg
      let S3 := A.run I3 hI3
      have hopt3_pos : 0 < opt I3 := opt_pos_unit hI3
      have hopt3_le : opt I3 ≤ r3 + 3 := opt_unitInst3b_le hr3_lo hr3_lt1.le
      have hag23 := A.causal unitInst2_isUnit hI3 (by change 2 ≤ 3; omega) r3
        (agreesBefore_unit2_unit3b r3 hr3_nonneg)
      have hr2_start : (S2.completionRun (1 : Fin 2)).start < r3 := by
        rw [Schedule.completionRun_start]
        exact hr3_gt_s2
      have hr2_stop : r3 ≤ (S2.completionRun (1 : Fin 2)).stop := by
        rw [Schedule.completionRun_stop, S2.completionTime_eq_unit unitInst2_isUnit (1 : Fin 2)]
        linarith [unitLB_r2_bounds.1]
      obtain ⟨run2, hrun2_mem, hrun2_job, hrun2_start, hrun2_stop⟩ :=
        hag23.active_across (S2.completionRun_mem (1 : Fin 2)) hr2_start hr2_stop
      obtain ⟨k2, hk2⟩ := List.mem_iff_getElem.mp hrun2_mem
      have hrun2_job' : run2.job = (1 : Fin 3) := by
        rw [hrun2_job, S2.completionRun_job (1 : Fin 2)]; rfl
      have hrun2_start' : run2.start = s2 :=
        hrun2_start.trans (S2.completionRun_start (1 : Fin 2))
      have hk2_start : (S3.runs[(⟨k2, hk2.1⟩ : Fin S3.runs.length)]).start = s2 := by
        have hget : S3.runs[(⟨k2, hk2.1⟩ : Fin S3.runs.length)] = run2 := hk2.2
        rw [hget, hrun2_start']
      have hk2_stop : (S3.runs[(⟨k2, hk2.1⟩ : Fin S3.runs.length)]).stop = run2.stop := by
        have hget : S3.runs[(⟨k2, hk2.1⟩ : Fin S3.runs.length)] = run2 := hk2.2
        rw [hget]
      have hS3_s0 : r3 ≤ S3.finalStart (0 : Fin 3) := by
        by_contra hlt
        push Not at hlt
        have hne : S3.completionIdx (0 : Fin 3) ≠ ⟨k2, hk2.1⟩ := by
          intro heq
          have hj0 := (S3.completionIdx_spec (0 : Fin 3)).1
          have hget : S3.runs[S3.completionIdx (0 : Fin 3)] = run2 := by
            simp only [heq]; exact hk2.2
          rw [hget, hrun2_job'] at hj0
          exact absurd (congrArg Fin.val hj0) (by decide)
        rcases lt_or_gt_of_ne hne with hlt_idx | hgt_idx
        · have hstep := S3.stop_le_start_of_lt hlt_idx
          have hc0 := S3.one_le_completionTime_unit hI3 (0 : Fin 3)
          rw [← S3.completionTime_eq_getElem (0 : Fin 3), hk2_start] at hstep
          linarith
        · have hstep := S3.stop_le_start_of_lt hgt_idx
          rw [← S3.finalStart_eq_getElem (0 : Fin 3), hk2_stop] at hstep
          linarith
      have hS3_s1 : s2 ≤ S3.finalStart (1 : Fin 3) := by
        rcases lt_trichotomy (S3.completionIdx (1 : Fin 3)) ⟨k2, hk2.1⟩ with
          hlt_idx | heq_idx | hgt_idx
        · exfalso
          have hstep := S3.stop_le_start_of_lt hlt_idx
          have hc1 := S3.one_le_completionTime_unit hI3 (1 : Fin 3)
          rw [← S3.completionTime_eq_getElem (1 : Fin 3), hk2_start] at hstep
          linarith
        · have hget : S3.runs[S3.completionIdx (1 : Fin 3)] =
              S3.runs[(⟨k2, hk2.1⟩ : Fin S3.runs.length)] := by simp only [heq_idx]
          rw [S3.finalStart_eq_getElem (1 : Fin 3), hget, hk2_start]
        · have hstep := S3.stop_le_start_of_lt hgt_idx
          rw [← S3.finalStart_eq_getElem (1 : Fin 3), hk2_stop] at hstep
          linarith
      rcases S3.pairwise_nonoverlap (i := (1 : Fin 3)) (j := (2 : Fin 3))
          (Fin.ne_of_val_ne (by decide)) with h12 | h21
      · refine ⟨I3, hI3, (le_div_iff₀ hopt3_pos).mpr ?_⟩
        have hc1 : s2 + 1 ≤ S3.completionTime (1 : Fin 3) := by
          rw [S3.completionTime_eq_unit hI3 (1 : Fin 3)]; linarith
        have hc2 : s2 + 2 ≤ S3.completionTime (2 : Fin 3) := by
          rw [S3.completionTime_eq_unit hI3 (2 : Fin 3)]; linarith
        have hm2 := S3.le_weightedMakespan (2 : Fin 3)
        have hw2 : (I3.jobs (2 : Fin 3)).weight = 2 := rfl
        rw [hw2] at hm2
        have hbound : R2 * (r3 + 3) ≤ 2 * (s2 + 2) := by
          simp only [r3]
          split_ifs with hlt
          · have := unitLB_case2_eq
            linarith
          · push Not at hlt
            nlinarith [R2_lt, unitLB_r3b_bounds.2.2]
        have hopt_mul : R2 * opt I3 ≤ R2 * (r3 + 3) :=
          mul_le_mul_of_nonneg_left hopt3_le R2_pos.le
        linarith
      · by_cases hC3_ge3 : 3 ≤ S3.completionTime (2 : Fin 3)
        · refine ⟨I3, hI3, (le_div_iff₀ hopt3_pos).mpr ?_⟩
          have hm2 := S3.le_weightedMakespan (2 : Fin 3)
          have hw2 : (I3.jobs (2 : Fin 3)).weight = 2 := rfl
          rw [hw2] at hm2
          have hopt_mul : R2 * opt I3 ≤ R2 * (r3 + 3) :=
            mul_le_mul_of_nonneg_left hopt3_le R2_pos.le
          nlinarith [R2_lt]
        · push Not at hC3_ge3
          rcases S3.pairwise_nonoverlap (i := (0 : Fin 3)) (j := (2 : Fin 3))
              (Fin.ne_of_val_ne (by decide)) with h02 | h20
          · refine ⟨I3, hI3, (le_div_iff₀ hopt3_pos).mpr ?_⟩
            have hc0 : r3 + 1 ≤ S3.completionTime (0 : Fin 3) := by
              rw [S3.completionTime_eq_unit hI3 (0 : Fin 3)]; linarith
            have hc2 : r3 + 2 ≤ S3.completionTime (2 : Fin 3) := by
              rw [S3.completionTime_eq_unit hI3 (2 : Fin 3)]; linarith
            have hm2 := S3.le_weightedMakespan (2 : Fin 3)
            have hw2 : (I3.jobs (2 : Fin 3)).weight = 2 := rfl
            rw [hw2] at hm2
            have hopt_mul : R2 * opt I3 ≤ R2 * (r3 + 3) :=
              mul_le_mul_of_nonneg_left hopt3_le R2_pos.le
            nlinarith [R2_lt]
          · let I4 := unitInst4 r3 hr3_nonneg
            let hI4 := unitInst4_isUnit r3 hr3_nonneg
            let S4 := A.run I4 hI4
            have hopt4_pos : 0 < opt I4 := opt_pos_unit hI4
            have hopt4_le : opt I4 ≤ 4 := opt_unitInst4_le hr3_lo hr3_lt1.le
            have hag34 := A.causal hI3 hI4 (by change 3 ≤ 4; omega) 3
              (agreesBefore_unit3b_unit4 r3 hr3_nonneg)
            have hc2_eq : S4.completionTime (2 : Fin 4) = S3.completionTime (2 : Fin 3) :=
              hag34.completionTime_eq_of_lt (j := (2 : Fin 3)) hC3_ge3
            have hc2_ge : r3 + 1 ≤ S4.completionTime (2 : Fin 4) := by
              rw [S4.completionTime_eq_unit hI4 (2 : Fin 4)]
              have hr : (I4.jobs (2 : Fin 4)).release = r3 := rfl
              linarith [S4.release_le_finalStart (2 : Fin 4)]
            have hstart_ge_r3 : ∀ j : Fin I4.n, r3 ≤ S4.finalStart j := by
              intro j
              match j with
              | ⟨0, _⟩ =>
                rcases S4.pairwise_nonoverlap (i := (0 : Fin 4)) (j := (2 : Fin 4))
                    (Fin.ne_of_val_ne (by decide)) with h02' | h20'
                · exfalso
                  have hc0_lt : S4.completionTime (0 : Fin 4) < 3 := by
                    have := S4.completionTime_eq_unit hI4 (2 : Fin 4)
                    linarith
                  have hc0_S3 : S3.completionTime (0 : Fin 3) = S4.completionTime (0 : Fin 4) :=
                    completionTime_eq_of_lt_symm hag34 (j := (0 : Fin 3)) hc0_lt
                  have := S3.completionTime_eq_unit hI3 (0 : Fin 3)
                  have := S4.completionTime_eq_unit hI4 (2 : Fin 4)
                  linarith
                · exact le_trans (by linarith) h20'
              | ⟨1, _⟩ =>
                rcases S4.pairwise_nonoverlap (i := (1 : Fin 4)) (j := (2 : Fin 4))
                    (Fin.ne_of_val_ne (by decide)) with h12' | h21'
                · exfalso
                  have hc1_lt : S4.completionTime (1 : Fin 4) < 3 := by
                    have := S4.completionTime_eq_unit hI4 (2 : Fin 4)
                    linarith
                  have hc1_S3 : S3.completionTime (1 : Fin 3) = S4.completionTime (1 : Fin 4) :=
                    completionTime_eq_of_lt_symm hag34 (j := (1 : Fin 3)) hc1_lt
                  have := S3.completionTime_eq_unit hI3 (1 : Fin 3)
                  have := S4.completionTime_eq_unit hI4 (2 : Fin 4)
                  linarith
                · exact le_trans (by linarith) h21'
              | ⟨2, _⟩ => exact S4.release_le_finalStart (2 : Fin 4)
              | ⟨3, _⟩ =>
                have hrel3 : (3 : ℝ) ≤ S4.finalStart (3 : Fin 4) :=
                  S4.release_le_finalStart (3 : Fin 4)
                exact le_trans (by linarith) hrel3
            have hpack := S4.mul_add_card_le_weightedMakespan hI4
              (A := Finset.univ) (Finset.univ_nonempty_iff.mpr I4.fin_nonempty)
              (w₀ := 1) (t₀ := r3) zero_le_one
              (fun j _ ↦ by
                match j with
                | ⟨0, _⟩ => exact le_rfl
                | ⟨1, _⟩ => change (1 : ℝ) ≤ 4 / 3; norm_num
                | ⟨2, _⟩ => change (1 : ℝ) ≤ 2; norm_num
                | ⟨3, _⟩ => exact le_rfl)
              (fun j _ ↦ hstart_ge_r3 j)
            have hcard : (Finset.univ : Finset (Fin I4.n)).card = 4 := Fintype.card_fin I4.n
            rw [hcard, one_mul] at hpack
            refine ⟨I4, hI4, (le_div_iff₀ hopt4_pos).mpr ?_⟩
            have hopt_mul : R2 * opt I4 ≤ 4 * R2 := by nlinarith [R2_pos]
            have h4R2 : unitLB_r3b + 4 = 4 * R2 := unitLB_r3b_add_four
            push_cast at hpack
            linarith

/-- No deterministic online algorithm for `1 | r_j, online, p_j = 1, restart | W C_max` is
`c`-competitive for any `c < R₂`. -/
theorem unit_lower_bound_not_competitive (A : OnlineUnitAlgorithm) {c : ℝ} (hc : c < R2) :
    ¬ IsUnitCompetitive A c := by
  intro hcomp
  obtain ⟨I, hI, hrat⟩ := unit_lower_bound A
  have hle := (div_le_iff₀ (opt_pos_unit hI)).mpr (hcomp.le I hI)
  linarith

/-- Every deterministic online algorithm for `1 | r_j, online, p_j = 1, restart | W C_max` has
competitive ratio at least `R₂`. -/
theorem unit_lower_bound_competitiveRatio (A : OnlineUnitAlgorithm) :
    ENNReal.ofReal R2 ≤ unitCompetitiveRatio A := by
  obtain ⟨I, hI, hrat⟩ := unit_lower_bound A
  exact ofReal_le_unitCompetitiveRatio hI hrat

end Papers.arxiv_2510_09589

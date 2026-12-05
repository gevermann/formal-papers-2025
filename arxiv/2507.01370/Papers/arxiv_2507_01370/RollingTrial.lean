module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David C. Norris, "Dose-Escalation Trial
   Protocols that Extend Naturally to Admit Titration", arXiv:2507.01370,
   https://arxiv.org/abs/2507.01370. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01370.Therapeutic
public import TauCeti.Probability.Distributions.LogNormal.Quantile

/-!
# Lognormal MTD Simulation Scenario and Rolling-Enrollment Titration Transition Dynamics

This module formalizes Section 5 (lines 789–802) and Appendix A (`\label{rolling-rules}`,
lines 828–934) of David C. Norris,
*Dose-Escalation Trial Protocols that Extend Naturally to Admit Titration*
(`arXiv:2507.01370`, `escatology.tex`):

1. **Section 5 lognormal MTD scenario**: geometric dose scale `simDoseScale`
   with step ratio `7 / 5 = 1.4` anchored at `x_3 = μ`, population distribution
   `lognormalMtdMeasure μ` (`ln MTD ∼ Normal(ln μ, (ln (3 / 2)) ^ 2)`), median
   `quantile (1 / 2) = μ`, standardization identity to
   `gaussianReal 3 ((ln (3 / 2) / ln (7 / 5)) ^ 2)` at `d`, and toxicity-probability chain
   `0 < p₁ < p₂ < p₃ = 1 / 2 < 1`.
2. **Appendix A rolling-enrollment and titration transition dynamics**:
   `PendingKind`, `ScheduledEvent`, `RollingState`, `TraceEvent`, sorted insertion `insertEvent`,
   scheduling maps `scheduleDose` and `scheduleUpdose`, worst-case pending tallies
   `pendingToxicityTally` and `pessimisticTally`, recommendation `currentRec`, upward-titration
   update `titroUpdate`, and complete DCG transition relation `RollingStep` (`RollingExec`).
3. **Preorder safety and monotonicity bridges**: lower bounds `pessimisticTally_leR_tally` and
   `pessimisticTally_leR_realized` (hence `currentRec_le_resolved`), toxicity-resolution invariance
   (`ax`/`tx`), tolerated-resolution monotonicity (`ao`/`to`, with and without `scheduleUpdose`),
   timestamp-order preservation `insertEvent_sorted`, and a 2-dose multi-step `RollingExec` witness.

## Main declarations

- `Papers.arxiv_2507_01370.simDoseScale`, `Papers.arxiv_2507_01370.simDoseGrid`,
  `Papers.arxiv_2507_01370.lognormalMtdMeasure`,
  `Papers.arxiv_2507_01370.lognormalMtdMeasure_median`,
  `Papers.arxiv_2507_01370.cdf_lognormalMtdMeasure_simDoseScale`,
  `Papers.arxiv_2507_01370.cdf_lognormalMtdMeasure_simDoseScale_three`,
  `Papers.arxiv_2507_01370.strictMono_cdf_lognormalMtdMeasure_simDoseScale`,
  `Papers.arxiv_2507_01370.cdf_lognormalMtdMeasure_simDoseScale_chain`.
- `Papers.arxiv_2507_01370.PendingKind`, `Papers.arxiv_2507_01370.ScheduledEvent`,
  `Papers.arxiv_2507_01370.RollingState`, `Papers.arxiv_2507_01370.TraceEvent`,
  `Papers.arxiv_2507_01370.insertEvent`, `Papers.arxiv_2507_01370.insertEvent_sorted`,
  `Papers.arxiv_2507_01370.scheduleDose`, `Papers.arxiv_2507_01370.scheduleUpdose`,
  `Papers.arxiv_2507_01370.updoseTrace`.
- `Papers.arxiv_2507_01370.pendingToxicityTally`, `Papers.arxiv_2507_01370.pessimisticTally`,
  `Papers.arxiv_2507_01370.currentRec`, `Papers.arxiv_2507_01370.realizedPending`,
  `Papers.arxiv_2507_01370.titroUpdate`, `Papers.arxiv_2507_01370.RollingStep`,
  `Papers.arxiv_2507_01370.RollingExec`.
- `Papers.arxiv_2507_01370.pessimisticTally_leR_tally`,
  `Papers.arxiv_2507_01370.pessimisticTally_leR_realized`,
  `Papers.arxiv_2507_01370.currentRec_le_resolved`,
  `Papers.arxiv_2507_01370.pessimisticTally_toxicity_invariant`,
  `Papers.arxiv_2507_01370.currentRec_toxicity_invariant`,
  `Papers.arxiv_2507_01370.pessimisticTally_ao_mono`,
  `Papers.arxiv_2507_01370.currentRec_ao_mono`,
  `Papers.arxiv_2507_01370.pessimisticTally_to_mono`,
  `Papers.arxiv_2507_01370.currentRec_to_mono`,
  `Papers.arxiv_2507_01370.rollingExec_twoDose_witness`.

## Source correspondence

- `escatology.tex`:
  - Section 5 (`\label{sec-sim}`, lines 789–802): `simDoseScale`, `simDoseGrid`,
    `lognormalMtdMeasure`, `lognormalMtdMeasure_median`, `cdf_lognormalMtdMeasure_simDoseScale`,
    `cdf_lognormalMtdMeasure_simDoseScale_three`, `cdf_lognormalMtdMeasure_simDoseScale_chain`.
  - Appendix A (`\label{rolling-rules}`, lines 828–934): `PendingKind`, `ScheduledEvent`,
    `RollingState`, `TraceEvent`, `insertEvent`, `insertEvent_sorted`, `scheduleDose`,
    `scheduleUpdose`, `pendingToxicityTally`, `pessimisticTally`, `currentRec`, `RollingStep`,
    `RollingExec`, `pessimisticTally_leR_tally`, `pessimisticTally_leR_realized`,
    `currentRec_le_resolved`, `pessimisticTally_toxicity_invariant`,
    `currentRec_toxicity_invariant`, `pessimisticTally_ao_mono`, `currentRec_ao_mono`,
    `pessimisticTally_to_mono`, `currentRec_to_mono`, `rollingExec_twoDose_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_01370

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### 1. Section 5 Lognormal MTD Scenario -/

section LognormalScenario

/-- Geometric dose scale `x_d = μ · (7 / 5) ^ (d - 3)` with step ratio `1.4 = 7 / 5` anchored at
`x_3 = μ` (Section 5 of `escatology.tex`). -/
noncomputable def simDoseScale (d : ℕ) (μ : ℝ) : ℝ := μ * (7 / 5 : ℝ) ^ ((d : ℤ) - 3)

theorem simDoseScale_def (d : ℕ) (μ : ℝ) : simDoseScale d μ = μ * (7 / 5 : ℝ) ^ ((d : ℤ) - 3) := rfl
@[simp, grind =] theorem simDoseScale_three (μ : ℝ) : simDoseScale 3 μ = μ := by simp [simDoseScale]

/-- Geometric step recurrence `x_{d + 1} = (7 / 5) · x_d` for `simDoseScale`. -/
theorem simDoseScale_succ (d : ℕ) (μ : ℝ) :
    simDoseScale (d + 1) μ = (7 / 5 : ℝ) * simDoseScale d μ := by
  have hexp : (((d + 1 : ℕ) : ℤ) - 3) = ((d : ℤ) - 3) + 1 := by omega
  rw [simDoseScale, simDoseScale, hexp, zpow_add₀ (by norm_num), zpow_one]; ring

/-- Every dose `simDoseScale d μ` is strictly positive when `0 < μ`. -/
theorem simDoseScale_pos {μ : ℝ} (hμ : 0 < μ) (d : ℕ) : 0 < simDoseScale d μ :=
  mul_pos hμ (zpow_pos (by norm_num) _)

/-- `simDoseScale · μ` is strictly increasing in the dose level `d` when `0 < μ`. -/
theorem strictMono_simDoseScale {μ : ℝ} (hμ : 0 < μ) :
    StrictMono (fun d : ℕ ↦ simDoseScale d μ) := fun _ _ hd ↦
  mul_lt_mul_of_pos_left (zpow_right_strictMono₀ (by norm_num) (by omega)) hμ

/-- Four-level dose grid `(0, x_1, x_2, x_3)` induced by `simDoseScale` for a 3-dose trial. -/
noncomputable def simDoseGrid (μ : ℝ) : Fin 4 → ℝ :=
  Fin.cases 0 (fun j : Fin 3 ↦ simDoseScale (j.1 + 1) μ)

theorem simDoseGrid_def (μ : ℝ) :
    simDoseGrid μ = Fin.cases 0 (fun j : Fin 3 ↦ simDoseScale (j.1 + 1) μ) := rfl

@[simp, grind =] theorem simDoseGrid_zero (μ : ℝ) : simDoseGrid μ 0 = 0 := rfl
@[simp, grind =]
theorem simDoseGrid_succ (μ : ℝ) (j : Fin 3) : simDoseGrid μ j.succ = simDoseScale (j.1 + 1) μ :=
  rfl

/-- For `0 < μ`, `simDoseGrid μ` forms a valid strict dose grid `0 = x_0 < x_1 < x_2 < x_3`. -/
theorem isStrictDoseGrid_simDoseGrid {μ : ℝ} (hμ : 0 < μ) : IsStrictDoseGrid (simDoseGrid μ) := by
  rw [isStrictDoseGrid_iff]
  refine ⟨fun i j hij ↦ ?_, rfl⟩
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact (lt_irrefl 0 hij).elim
    | succ j' => simpa using simDoseScale_pos hμ (j'.1 + 1)
  | succ i' =>
    induction j using Fin.cases with
    | zero => exact (not_lt_of_gt (Fin.succ_pos i') hij).elim
    | succ j' =>
      simpa using strictMono_simDoseScale hμ (Nat.add_lt_add_right (Fin.succ_lt_succ_iff.mp hij) 1)

/-- Population MTD distribution in Section 5: `ln MTD ∼ Normal(ln μ, (ln (3 / 2)) ^ 2)`. -/
noncomputable def lognormalMtdMeasure (μ : ℝ) : Measure ℝ :=
  TauCeti.Probability.logNormalMeasure (Real.log μ) ⟨(Real.log (3 / 2)) ^ 2, sq_nonneg _⟩

theorem lognormalMtdMeasure_def (μ : ℝ) :
    lognormalMtdMeasure μ =
      TauCeti.Probability.logNormalMeasure (Real.log μ) ⟨(Real.log (3 / 2)) ^ 2, sq_nonneg _⟩ := rfl

/-- `lognormalMtdMeasure μ` is a probability measure for every `μ : ℝ`. -/
instance instIsProbabilityMeasureLognormalMtd (μ : ℝ) :
    IsProbabilityMeasure (lognormalMtdMeasure μ) :=
  TauCeti.Probability.isProbabilityMeasure_logNormalMeasure (Real.log μ)
    ⟨(Real.log (3 / 2)) ^ 2, sq_nonneg _⟩

private lemma log_three_halves_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
private lemma log_seven_fifths_pos : 0 < Real.log (7 / 5 : ℝ) := Real.log_pos (by norm_num)

private lemma mtdLogVar_ne_zero : (⟨(Real.log (3 / 2)) ^ 2, sq_nonneg _⟩ : ℝ≥0) ≠ 0 :=
  fun h ↦ (sq_pos_of_pos log_three_halves_pos).ne' (congrArg NNReal.toReal h)

private lemma mtdScaleVar_ne_zero :
    (⟨(Real.log (3 / 2) / Real.log (7 / 5)) ^ 2, sq_nonneg _⟩ : ℝ≥0) ≠ 0 :=
  fun h ↦ (sq_pos_of_pos (div_pos log_three_halves_pos log_seven_fifths_pos)).ne'
    (congrArg NNReal.toReal h)

/-- For `0 < μ`, the median (`1 / 2`-quantile) of `lognormalMtdMeasure μ` equals `μ`. -/
theorem lognormalMtdMeasure_median {μ : ℝ} (hμ : 0 < μ) :
    (lognormalMtdMeasure μ).quantile (1 / 2) = μ := by
  have hu : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by simp only [Set.mem_Ioo]; norm_num
  have harg : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
  let v : ℝ≥0 := ⟨(Real.log (3 / 2)) ^ 2, sq_nonneg _⟩
  change (TauCeti.Probability.logNormalMeasure (Real.log μ) v).quantile (1 / 2) = μ
  rw [TauCeti.Probability.quantile_logNormalMeasure (Real.log μ) v hu, harg,
    Real.erfInv_zero, mul_zero, add_zero, Real.exp_log hμ]

/-- Exact standardization identity equating the toxicity probability of `lognormalMtdMeasure μ` at
`simDoseScale d μ` (`0 < μ`) to the Gaussian CDF of `Normal(3, (ln (3 / 2) / ln (7 / 5)) ^ 2)`
evaluated at dose index `d` (independent of `μ`). -/
theorem cdf_lognormalMtdMeasure_simDoseScale {μ : ℝ} (hμ : 0 < μ) (d : ℕ) :
    ProbabilityTheory.cdf (lognormalMtdMeasure μ) (simDoseScale d μ) =
      ProbabilityTheory.cdf
        (ProbabilityTheory.gaussianReal 3
          ⟨(Real.log (3 / 2) / Real.log (7 / 5)) ^ 2, sq_nonneg _⟩) d := by
  let v₁ : ℝ≥0 := ⟨(Real.log (3 / 2)) ^ 2, sq_nonneg _⟩
  let v₂ : ℝ≥0 := ⟨(Real.log (3 / 2) / Real.log (7 / 5)) ^ 2, sq_nonneg _⟩
  have hnotle : ¬ simDoseScale d μ ≤ 0 := not_le.mpr (simDoseScale_pos hμ d)
  change ProbabilityTheory.cdf (TauCeti.Probability.logNormalMeasure (Real.log μ) v₁)
      (simDoseScale d μ) = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 3 v₂) d
  rw [TauCeti.Probability.cdf_logNormalMeasure_eq (Real.log μ) mtdLogVar_ne_zero,
    ite_eq_right hnotle, TauCeti.Probability.cdf_gaussianReal_eq 3 mtdScaleVar_ne_zero]
  congr 2
  have hs₁ : 0 < Real.log (3 / 2 : ℝ) := log_three_halves_pos
  have hs₂ : 0 < Real.log (7 / 5 : ℝ) := log_seven_fifths_pos
  have hlog : Real.log (simDoseScale d μ) - Real.log μ = ((d : ℝ) - 3) * Real.log (7 / 5 : ℝ) := by
    rw [simDoseScale_def, Real.log_mul hμ.ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow]
    push_cast; ring
  have hsqrt₁ : √(2 * (v₁ : ℝ)) = √2 * Real.log (3 / 2 : ℝ) := by
    change √(2 * (Real.log (3 / 2 : ℝ)) ^ 2) = √2 * Real.log (3 / 2 : ℝ)
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hs₁.le]
  have hsqrt₂ : √(2 * (v₂ : ℝ)) = √2 * (Real.log (3 / 2 : ℝ) / Real.log (7 / 5 : ℝ)) := by
    change √(2 * (Real.log (3 / 2 : ℝ) / Real.log (7 / 5 : ℝ)) ^ 2) =
      √2 * (Real.log (3 / 2 : ℝ) / Real.log (7 / 5 : ℝ))
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (div_nonneg hs₁.le hs₂.le)]
  have hrt2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [hlog, hsqrt₁, hsqrt₂]
  field_simp [hs₁.ne', hs₂.ne', hrt2]

/-- At the highest dose `d = 3` (`x_3 = μ`), the population toxicity probability is `1 / 2`. -/
theorem cdf_lognormalMtdMeasure_simDoseScale_three {μ : ℝ} (hμ : 0 < μ) :
    ProbabilityTheory.cdf (lognormalMtdMeasure μ) (simDoseScale 3 μ) = 1 / 2 := by
  rw [cdf_lognormalMtdMeasure_simDoseScale hμ 3]
  simpa using TauCeti.Probability.cdf_gaussianReal_self (3 : ℝ) mtdScaleVar_ne_zero

/-- The population toxicity probability `cdf (lognormalMtdMeasure μ) (simDoseScale d μ)` is
strictly increasing in the dose level `d` for `0 < μ`. -/
theorem strictMono_cdf_lognormalMtdMeasure_simDoseScale {μ : ℝ} (hμ : 0 < μ) :
    StrictMono (fun d : ℕ ↦ ProbabilityTheory.cdf (lognormalMtdMeasure μ) (simDoseScale d μ)) := by
  intro d₁ d₂ hd; dsimp only
  rw [cdf_lognormalMtdMeasure_simDoseScale hμ d₁, cdf_lognormalMtdMeasure_simDoseScale hμ d₂]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 3 mtdScaleVar_ne_zero (Nat.cast_lt.mpr hd)

/-- Strict toxicity-probability chain across the three simulation dose levels `d = 1, 2, 3`:
`0 < p₁ < p₂ < p₃ = 1 / 2 < 1`. -/
theorem cdf_lognormalMtdMeasure_simDoseScale_chain {μ : ℝ} (hμ : 0 < μ) :
    0 < ProbabilityTheory.cdf (lognormalMtdMeasure μ) (simDoseScale 1 μ) ∧
      ProbabilityTheory.cdf (lognormalMtdMeasure μ) (simDoseScale 1 μ) <
        ProbabilityTheory.cdf (lognormalMtdMeasure μ) (simDoseScale 2 μ) ∧
      ProbabilityTheory.cdf (lognormalMtdMeasure μ) (simDoseScale 2 μ) <
        ProbabilityTheory.cdf (lognormalMtdMeasure μ) (simDoseScale 3 μ) ∧
      ProbabilityTheory.cdf (lognormalMtdMeasure μ) (simDoseScale 3 μ) = 1 / 2 ∧
      ProbabilityTheory.cdf (lognormalMtdMeasure μ) (simDoseScale 3 μ) < 1 := by
  have hpos : 0 < ProbabilityTheory.cdf (lognormalMtdMeasure μ) (simDoseScale 1 μ) := by
    rw [cdf_lognormalMtdMeasure_simDoseScale hμ 1]
    exact TauCeti.Probability.cdf_gaussianReal_pos 3 mtdScaleVar_ne_zero _
  have h12 := strictMono_cdf_lognormalMtdMeasure_simDoseScale hμ (by decide : 1 < 2)
  have h23 := strictMono_cdf_lognormalMtdMeasure_simDoseScale hμ (by decide : 2 < 3)
  have h3 := cdf_lognormalMtdMeasure_simDoseScale_three hμ
  exact ⟨hpos, h12, h23, h3, by linarith⟩

end LognormalScenario

/-! ### 2. Appendix A Rolling-Enrollment and Titration Event Structures -/

/-- Event payload kinds in the future-event queue `As` of `rolling//4` (Appendix A):
`arr` (arrival), `ao`/`ax` (enrolling assessment), `to`/`tx` (titrated assessment), and `now`
(freeze-frame marker). -/
inductive PendingKind (D : ℕ) : Type
  | arr (mtd : ℝ)
  | ao (dose : Fin D) (mtd : ℝ)
  | ax (dose : Fin D) (mtd : ℝ)
  | to (dose : Fin D) (mtd : ℝ)
  | tx (dose : Fin D) (mtd : ℝ)
  | now (time : ℝ)

/-- Timestamped event pair `Time-A` in the sorted event list `As` of `rolling//4`. -/
@[ext]
structure ScheduledEvent (D : ℕ) where
  /-- Scheduled event timestamp on the normalized assessment-period clock. -/
  time : ℝ
  /-- Event payload kind. -/
  kind : PendingKind D

/-- Operational state `(Q, Ws, As)` of a rolling-enrollment dose-titration trial across `D` active
doses: resolved cumulative `tally`, FIFO patient waiting `queue`, and pending `events`. -/
@[ext]
structure RollingState (D : ℕ) where
  /-- Cumulative dosewise tally `Q` from completed assessments up to the current time. -/
  tally : Fin D → Tally
  /-- FIFO queue `Ws` of latent MTDs of waiting patients arriving while recommended dose was 0. -/
  queue : List ℝ
  /-- Timestamp-ordered list `As` of pending arrivals, assessments, and freeze-frame markers. -/
  events : List (ScheduledEvent D)

/-- Observable trace items emitted by the definite clause grammar `rolling//4` (Appendix A). -/
inductive TraceEvent (D : ℕ) : Type
  | enroll (dose : Fin D) (mtd : ℝ) (time : ℝ)
  | enqueue (mtd : ℝ) (time : ℝ)
  | dequeue (dose : Fin D) (mtd : ℝ) (time : ℝ)
  | updose (dose : Fin D) (mtd : ℝ) (time : ℝ)
  | tolObs (dose : Fin D) (mtd : ℝ) (time : ℝ)
  | toxObs (dose : Fin D) (mtd : ℝ) (time : ℝ)
  | finalNext (tally : Fin D → Tally) (rec : Fin (D + 1))

/-! ### 3. Event Scheduling and Timestamp-Order Preservation -/

section Scheduling

variable {D : ℕ}

/-- Insert a scheduled event into an event list in nondecreasing timestamp order, matching
Prolog's stable `keysort([Za-A | As], As1)` when `As` is sorted (`sched/3` in Appendix A). -/
noncomputable def insertEvent (e : ScheduledEvent D) :
    List (ScheduledEvent D) → List (ScheduledEvent D)
  | [] => [e]
  | a :: as => if e.time ≤ a.time then e :: a :: as else a :: insertEvent e as

@[simp, grind =] theorem insertEvent_nil (e : ScheduledEvent D) : insertEvent e [] = [e] := rfl
theorem insertEvent_cons (e a : ScheduledEvent D) (as : List (ScheduledEvent D)) :
    insertEvent e (a :: as) =
      if e.time ≤ a.time then e :: a :: as else a :: insertEvent e as := rfl

@[simp, grind =]
theorem mem_insertEvent {x e : ScheduledEvent D} {as : List (ScheduledEvent D)} :
    x ∈ insertEvent e as ↔ x = e ∨ x ∈ as := by
  induction as with
  | nil => simp [insertEvent]
  | cons a as ih => rw [insertEvent_cons]; split_ifs <;> simp [ih, or_left_comm]

@[simp, grind =]
theorem length_insertEvent (e : ScheduledEvent D) (as : List (ScheduledEvent D)) :
    (insertEvent e as).length = as.length + 1 := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [insertEvent_cons]; split_ifs <;> simp [ih]

/-- `insertEvent` preserves nondecreasing timestamp order `List.Pairwise (·.time ≤ ·.time)`. -/
theorem insertEvent_sorted (e : ScheduledEvent D) {as : List (ScheduledEvent D)}
    (has : as.Pairwise (fun e₁ e₂ ↦ e₁.time ≤ e₂.time)) :
    (insertEvent e as).Pairwise (fun e₁ e₂ ↦ e₁.time ≤ e₂.time) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.pairwise_cons] at has; rw [insertEvent_cons]
    split_ifs with h
    · rw [List.pairwise_cons]
      refine ⟨fun b hb ↦ ?_, List.pairwise_cons.mpr has⟩
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact h
      · exact h.trans (has.1 b hmem)
    · rw [List.pairwise_cons]
      refine ⟨fun b hb ↦ ?_, ih has.2⟩
      rcases mem_insertEvent.mp hb with rfl | hmem
      · exact le_of_not_ge h
      · exact has.1 b hmem

/-- Schedule the assessment outcome for an enrolling `dose : Fin D` administered to a patient with
threshold `mtd` at time `z` (`dose//3`, lines 858–863): schedules `ax` at
`z + mtd / (dose.1 + 1)` if `mtd < dose.1 + 1`, or `ao` at `z + 1` otherwise. -/
noncomputable def scheduleDose (dose : Fin D) (mtd z : ℝ)
    (events : List (ScheduledEvent D)) : List (ScheduledEvent D) :=
  if mtd < ((dose.1 + 1 : ℕ) : ℝ) then
    insertEvent ⟨z + mtd / ((dose.1 + 1 : ℕ) : ℝ), .ax dose mtd⟩ events
  else insertEvent ⟨z + 1, .ao dose mtd⟩ events

theorem scheduleDose_def (dose : Fin D) (mtd z : ℝ) (events : List (ScheduledEvent D)) :
    scheduleDose dose mtd z events =
      if mtd < ((dose.1 + 1 : ℕ) : ℝ) then
        insertEvent ⟨z + mtd / ((dose.1 + 1 : ℕ) : ℝ), .ax dose mtd⟩ events
      else insertEvent ⟨z + 1, .ao dose mtd⟩ events := rfl

/-- `scheduleDose` preserves nondecreasing timestamp order. -/
theorem scheduleDose_sorted (dose : Fin D) (mtd z : ℝ) {events : List (ScheduledEvent D)}
    (hev : events.Pairwise (fun e₁ e₂ ↦ e₁.time ≤ e₂.time)) :
    (scheduleDose dose mtd z events).Pairwise (fun e₁ e₂ ↦ e₁.time ≤ e₂.time) := by
  rw [scheduleDose_def]; split_ifs <;> exact insertEvent_sorted _ hev

/-- Schedule the subsequent upward-titration assessment after tolerating `dose : Fin D` at time `z`
with pre-titration delay `titrWait` (`d_updose//5`, lines 899–909). -/
noncomputable def scheduleUpdose (titrWait : ℝ) (dose : Fin D) (mtd z : ℝ)
    (events : List (ScheduledEvent D)) : List (ScheduledEvent D) :=
  if hd : dose.1 + 1 < D then
    let rx : Fin D := ⟨dose.1 + 1, hd⟩
    if mtd < ((rx.1 + 1 : ℕ) : ℝ) then
      insertEvent ⟨z + titrWait + mtd / ((rx.1 + 1 : ℕ) : ℝ), .tx rx mtd⟩ events
    else insertEvent ⟨z + titrWait + 1, .to rx mtd⟩ events
  else events

theorem scheduleUpdose_def (titrWait : ℝ) (dose : Fin D) (mtd z : ℝ)
    (events : List (ScheduledEvent D)) :
    scheduleUpdose titrWait dose mtd z events =
      if hd : dose.1 + 1 < D then
        let rx : Fin D := ⟨dose.1 + 1, hd⟩
        if mtd < ((rx.1 + 1 : ℕ) : ℝ) then
          insertEvent ⟨z + titrWait + mtd / ((rx.1 + 1 : ℕ) : ℝ), .tx rx mtd⟩ events
        else insertEvent ⟨z + titrWait + 1, .to rx mtd⟩ events
      else events := rfl

/-- `scheduleUpdose` preserves nondecreasing timestamp order. -/
theorem scheduleUpdose_sorted (titrWait : ℝ) (dose : Fin D) (mtd z : ℝ)
    {events : List (ScheduledEvent D)}
    (hev : events.Pairwise (fun e₁ e₂ ↦ e₁.time ≤ e₂.time)) :
    (scheduleUpdose titrWait dose mtd z events).Pairwise (fun e₁ e₂ ↦ e₁.time ≤ e₂.time) := by
  rw [scheduleUpdose_def]; split_ifs with hd
  · dsimp only; split_ifs <;> exact insertEvent_sorted _ hev
  · exact hev

/-- Observable trace list emitted by `d_updose//5` (lines 899–909). -/
noncomputable def updoseTrace (titrWait : ℝ) (dose : Fin D) (mtd z : ℝ) : List (TraceEvent D) :=
  if hd : dose.1 + 1 < D then
    let rx : Fin D := ⟨dose.1 + 1, hd⟩
    if mtd < ((rx.1 + 1 : ℕ) : ℝ) then
      [.updose rx mtd (z + titrWait + mtd / ((rx.1 + 1 : ℕ) : ℝ))]
    else [.updose rx mtd (z + titrWait + 1)]
  else []

theorem updoseTrace_def (titrWait : ℝ) (dose : Fin D) (mtd z : ℝ) :
    updoseTrace titrWait dose mtd z =
      if hd : dose.1 + 1 < D then
        let rx : Fin D := ⟨dose.1 + 1, hd⟩
        if mtd < ((rx.1 + 1 : ℕ) : ℝ) then
          [.updose rx mtd (z + titrWait + mtd / ((rx.1 + 1 : ℕ) : ℝ))]
        else [.updose rx mtd (z + titrWait + 1)]
      else [] := rfl

end Scheduling

/-! ### 4. Pessimistic Pending Tallies, Current Recommendations, and `titro` Updates -/

section PessimisticTally

variable {D : ℕ}

/-- Worst-case tally contribution of a single scheduled event: `singleTally d Tally.toxOne` for
any pending assessment (`ao`, `ax`, `to`, `tx`) at dose `d`, and `0` for `arr` or `now`. -/
def eventToxicityTally (e : ScheduledEvent D) : Fin D → Tally :=
  match e.kind with
  | .arr _ | .now _ => 0
  | .ao d _ | .ax d _ | .to d _ | .tx d _ => singleTally d Tally.toxOne

/-- Sum of `singleTally d Tally.toxOne` over every pending assessment (`ao`, `ax`, `to`, `tx`) in
`events`. -/
def pendingToxicityTally : List (ScheduledEvent D) → Fin D → Tally
  | [] => 0
  | e :: es => eventToxicityTally e + pendingToxicityTally es

@[simp, grind =]
theorem pendingToxicityTally_nil : pendingToxicityTally ([] : List (ScheduledEvent D)) = 0 := rfl
@[simp, grind =]
theorem pendingToxicityTally_cons (e : ScheduledEvent D) (es : List (ScheduledEvent D)) :
    pendingToxicityTally (e :: es) = eventToxicityTally e + pendingToxicityTally es := rfl

@[simp, grind =]
theorem pendingToxicityTally_append (es₁ es₂ : List (ScheduledEvent D)) :
    pendingToxicityTally (es₁ ++ es₂) = pendingToxicityTally es₁ + pendingToxicityTally es₂ := by
  induction es₁ with
  | nil => simp
  | cons _ _ ih => simp [ih, add_assoc]

@[simp, grind =]
theorem pendingToxicityTally_insertEvent (e : ScheduledEvent D) (es : List (ScheduledEvent D)) :
    pendingToxicityTally (insertEvent e es) = eventToxicityTally e + pendingToxicityTally es := by
  induction es with
  | nil => simp
  | cons _ _ ih =>
    rw [insertEvent_cons]
    split_ifs
    · simp
    · simp [ih, add_left_comm]

@[simp, grind =]
theorem pendingToxicityTally_scheduleDose (dose : Fin D) (mtd z : ℝ)
    (events : List (ScheduledEvent D)) :
    pendingToxicityTally (scheduleDose dose mtd z events) =
      singleTally dose Tally.toxOne + pendingToxicityTally events := by
  rw [scheduleDose_def]; split_ifs <;> simp [eventToxicityTally]

theorem pendingToxicityTally_scheduleUpdose (titrWait : ℝ) (dose : Fin D) (mtd z : ℝ)
    (events : List (ScheduledEvent D)) :
    pendingToxicityTally (scheduleUpdose titrWait dose mtd z events) =
      if hd : dose.1 + 1 < D then
        singleTally ⟨dose.1 + 1, hd⟩ Tally.toxOne + pendingToxicityTally events
      else pendingToxicityTally events := by
  rw [scheduleUpdose_def]; split_ifs with hd
  · dsimp only; split_ifs <;> simp [eventToxicityTally]
  · rfl

/-- Pessimistic cumulative tally `q + pendingToxicityTally events` (`tally_pending_pesstally/3` in
Appendix A), augmenting `q` with a worst-case `1 / 1` toxicity for every pending assessment. -/
def pessimisticTally (q : Fin D → Tally) (events : List (ScheduledEvent D)) : Fin D → Tally :=
  q + pendingToxicityTally events

theorem pessimisticTally_def (q : Fin D → Tally) (events : List (ScheduledEvent D)) :
    pessimisticTally q events = q + pendingToxicityTally events := rfl

@[simp, grind =]
theorem pessimisticTally_nil (q : Fin D → Tally) : pessimisticTally q [] = q := by
  simp [pessimisticTally]

@[simp, grind =]
theorem pessimisticTally_arr_cons (q : Fin D → Tally) (z mtd : ℝ)
    (events : List (ScheduledEvent D)) :
    pessimisticTally q (⟨z, .arr mtd⟩ :: events) = pessimisticTally q events := by
  simp [pessimisticTally, eventToxicityTally]

@[simp, grind =]
theorem pessimisticTally_now_cons (q : Fin D → Tally) (t z : ℝ)
    (events : List (ScheduledEvent D)) :
    pessimisticTally q (⟨t, .now z⟩ :: events) = pessimisticTally q events := by
  simp [pessimisticTally, eventToxicityTally]

/-- Resolving a pending enrolling or titrated toxicity (`ax` or `tx`) at dose `d` leaves
`pessimisticTally` invariant (justifying lines 915–917 of `escatology.tex`). -/
theorem pessimisticTally_toxicity_invariant (q : Fin D → Tally) (e : ScheduledEvent D)
    (d : Fin D) (mtd : ℝ) (he : e.kind = .ax d mtd ∨ e.kind = .tx d mtd)
    (events : List (ScheduledEvent D)) :
    pessimisticTally (q + singleTally d Tally.toxOne) events =
      pessimisticTally q (e :: events) := by
  rcases he with hk | hk <;>
    simp [pessimisticTally, pendingToxicityTally, eventToxicityTally, hk, add_assoc]

@[simp, grind =]
theorem pessimisticTally_ax_cons (q : Fin D → Tally) (z : ℝ) (d : Fin D) (mtd : ℝ)
    (events : List (ScheduledEvent D)) :
    pessimisticTally q (⟨z, .ax d mtd⟩ :: events) =
      pessimisticTally (q + singleTally d Tally.toxOne) events :=
  (pessimisticTally_toxicity_invariant q ⟨z, .ax d mtd⟩ d mtd (Or.inl rfl) events).symm

@[simp, grind =]
theorem pessimisticTally_tx_cons (q : Fin D → Tally) (z : ℝ) (d : Fin D) (mtd : ℝ)
    (events : List (ScheduledEvent D)) :
    pessimisticTally q (⟨z, .tx d mtd⟩ :: events) =
      pessimisticTally (q + singleTally d Tally.toxOne) events :=
  (pessimisticTally_toxicity_invariant q ⟨z, .tx d mtd⟩ d mtd (Or.inr rfl) events).symm

/-- Current cautious dose recommendation `E ⟨pessimisticTally q events⟩ ∈ Fin (D + 1)` under
incremental enrollment `E : TallySpace D r →o Fin (D + 1)` (`rec/4`, line 856). -/
def currentRec {r : ℕ} [NeZero D] (E : TallySpace D r →o Fin (D + 1))
    (q : Fin D → Tally) (events : List (ScheduledEvent D)) : Fin (D + 1) :=
  E ⟨pessimisticTally q events⟩

theorem currentRec_def {r : ℕ} [NeZero D] (E : TallySpace D r →o Fin (D + 1))
    (q : Fin D → Tally) (events : List (ScheduledEvent D)) :
    currentRec E q events = E ⟨pessimisticTally q events⟩ := rfl

@[simp, grind =]
theorem currentRec_nil {r : ℕ} [NeZero D] (E : TallySpace D r →o Fin (D + 1))
    (q : Fin D → Tally) : currentRec E q [] = E ⟨q⟩ := by simp [currentRec]

@[simp, grind =]
theorem currentRec_now_cons {r : ℕ} [NeZero D] (E : TallySpace D r →o Fin (D + 1))
    (q : Fin D → Tally) (t z : ℝ) (events : List (ScheduledEvent D)) :
    currentRec E q (⟨t, .now z⟩ :: events) = currentRec E q events := by simp [currentRec]

/-- Single-event realized tally contribution assigning tally `o` to a pending assessment at its
dose and `0` to `arr` or `now`. -/
def eventRealizedTally (e : ScheduledEvent D) (o : Tally) : Fin D → Tally :=
  match e.kind with
  | .arr _ | .now _ => 0
  | .ao d _ | .ax d _ | .to d _ | .tx d _ => singleTally d o

/-- Total tally contributed by pending assessments in `events` under per-event outcome assignment
`out : ℕ → Tally` (indexed by position in `events`). -/
def realizedPending : List (ScheduledEvent D) → (ℕ → Tally) → Fin D → Tally
  | [], _ => 0
  | e :: es, out => eventRealizedTally e (out 0) + realizedPending es (fun i ↦ out (i + 1))

@[simp, grind =]
theorem realizedPending_nil (out : ℕ → Tally) :
    realizedPending ([] : List (ScheduledEvent D)) out = 0 := rfl

@[simp, grind =]
theorem realizedPending_cons (e : ScheduledEvent D) (es : List (ScheduledEvent D))
    (out : ℕ → Tally) :
    realizedPending (e :: es) out =
      eventRealizedTally e (out 0) + realizedPending es (fun i ↦ out (i + 1)) := rfl

@[simp]
theorem realizedPending_const_toxOne (events : List (ScheduledEvent D)) :
    realizedPending events (fun _ ↦ Tally.toxOne) = pendingToxicityTally events := by
  induction events with
  | nil => rfl
  | cons e _ ih =>
    have he : eventRealizedTally e Tally.toxOne = eventToxicityTally e := by
      cases hk : e.kind <;> simp [eventRealizedTally, eventToxicityTally, hk]
    simp [he, ih]

/-- Remove one tolerated observation `0 / 1` from `q` at dose `d` when `1 ≤ (q d).tolerated`. -/
def subTolAt (q : Fin D → Tally) (d : Fin D) (h : 1 ≤ (q d).tolerated) : Fin D → Tally :=
  fun j ↦ if j = d then
    Tally.mk (q d).tox ((q d).total - 1) (by have hsum := (q d).tox_add_tolerated; omega)
  else q j

theorem add_singleTally_tol_subTolAt {q : Fin D → Tally} {d : Fin D} (h : 1 ≤ (q d).tolerated) :
    subTolAt q d h + singleTally d Tally.tol = q := by
  funext j; by_cases hj : j = d
  · subst hj; apply Tally.ext
    · simp [subTolAt]
    · have hsum := (q j).tox_add_tolerated
      simp only [Pi.add_apply, subTolAt, ↓reduceIte, Tally.add_total, Tally.mk_total,
        singleTally_apply_same, Tally.tol_total]; omega
  · simp [subTolAt, hj]

/-- Upward-titration tally update `titro` (`titro/3` in Appendix A, line 897): transfer one
tolerated observation `0 / 1` from dose `d - 1` to dose `d` when `1 ≤ (q (d - 1)).tolerated`. -/
def titroUpdate (q : Fin D → Tally) (d : Fin D)
    (htol : 1 ≤ (q ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩).tolerated) :
    Fin D → Tally :=
  subTolAt q ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩ htol + singleTally d Tally.tol

theorem titroUpdate_def (q : Fin D → Tally) (d : Fin D)
    (htol : 1 ≤ (q ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩).tolerated) :
    titroUpdate q d htol =
      subTolAt q ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩ htol +
        singleTally d Tally.tol := rfl

/-- For `0 < d.1`, `titroUpdate` realizes an atomic `StepZero.titro` upward-titration step. -/
theorem stepZero_titroUpdate [NeZero D] (q : Fin D → Tally) (d : Fin D) (hd : 0 < d.1)
    (htol : 1 ≤ (q ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩).tolerated) :
    StepZero D q (titroUpdate q d htol) := by
  let b := subTolAt q ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩ htol
  have hq : q = b + singleTally ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩ Tally.tol :=
    (add_singleTally_tol_subTolAt htol).symm
  conv_lhs => rw [hq]
  exact StepZero.titro b d hd

end PessimisticTally

/-! ### 5. Rolling-Enrollment with Titration Transition Relation (`rolling//4`) -/

/-- Single-step operational transition relation of the definite clause grammar `rolling//4`
(Appendix A, lines 849–931), parameterized by incremental enrollment
`E : TallySpace D r →o Fin (D + 1)` and pre-titration delay `titrWait : ℝ`. -/
inductive RollingStep {D r : ℕ} [NeZero D] (E : TallySpace D r →o Fin (D + 1)) (titrWait : ℝ) :
    RollingState D → List (TraceEvent D) → RollingState D → Prop
  /-- Arrival when queue is empty and `Rx > 0` (line 849). -/
  | arrEnroll (q : Fin D → Tally) (d : Fin D) (mtd z : ℝ) (as : List (ScheduledEvent D))
      (hrec : currentRec E q as = d.succ) :
      RollingStep E titrWait ⟨q, [], ⟨z, .arr mtd⟩ :: as⟩ [.enroll d mtd z]
        ⟨q, [], scheduleDose d mtd z as⟩
  /-- Arrival when current recommendation is `0`: enqueue patient (line 852). -/
  | arrEnqueue (q : Fin D → Tally) (ws : List ℝ) (mtd z : ℝ) (as : List (ScheduledEvent D))
      (hrec : currentRec E q as = 0) :
      RollingStep E titrWait ⟨q, ws, ⟨z, .arr mtd⟩ :: as⟩ [.enqueue mtd z] ⟨q, ws ++ [mtd], as⟩
  /-- Dequeue head of waiting queue during freeze-frame when `Rx > 0` (line 871). -/
  | nowDequeue (q : Fin D → Tally) (d : Fin D) (mtd : ℝ) (ws : List ℝ) (z : ℝ)
      (as : List (ScheduledEvent D)) (hrec : currentRec E q as = d.succ) :
      RollingStep E titrWait ⟨q, mtd :: ws, ⟨z, .now z⟩ :: as⟩ [.dequeue d mtd z]
        ⟨q, ws, ⟨z, .now z⟩ :: scheduleDose d mtd z as⟩
  /-- End freeze-frame once waiting queue is empty (line 877). -/
  | nowEmpty (q : Fin D → Tally) (t z : ℝ) (as : List (ScheduledEvent D)) :
      RollingStep E titrWait ⟨q, [], ⟨t, .now z⟩ :: as⟩ [] ⟨q, [], as⟩
  /-- End freeze-frame when waiting queue is nonempty and recommendation drops to `0` (line 878). -/
  | nowZero (q : Fin D → Tally) (w : ℝ) (ws : List ℝ) (t z : ℝ) (as : List (ScheduledEvent D))
      (hrec : currentRec E q as = 0) :
      RollingStep E titrWait ⟨q, w :: ws, ⟨t, .now z⟩ :: as⟩ [] ⟨q, w :: ws, as⟩
  /-- Resolve tolerated enrolling dose `ao` (lines 890–896). -/
  | tolEnroll (q : Fin D → Tally) (ws : List ℝ) (d : Fin D) (mtd z : ℝ)
      (as : List (ScheduledEvent D)) :
      RollingStep E titrWait ⟨q, ws, ⟨z, .ao d mtd⟩ :: as⟩
        (.tolObs d mtd z :: updoseTrace titrWait d mtd z)
        ⟨q + singleTally d Tally.tol, ws, ⟨z, .now z⟩ :: scheduleUpdose titrWait d mtd z as⟩
  /-- Resolve tolerated titrated dose `to` via `titroUpdate` (lines 890–897). -/
  | tolTitrate (q : Fin D → Tally) (ws : List ℝ) (d : Fin D) (mtd z : ℝ)
      (as : List (ScheduledEvent D)) (hd : 0 < d.1)
      (htol : 1 ≤ (q ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩).tolerated) :
      RollingStep E titrWait ⟨q, ws, ⟨z, .to d mtd⟩ :: as⟩
        (.tolObs d mtd z :: updoseTrace titrWait d mtd z)
        ⟨titroUpdate q d htol, ws, ⟨z, .now z⟩ :: scheduleUpdose titrWait d mtd z as⟩
  /-- Resolve toxic enrolling dose `ax` (lines 919–923). -/
  | toxEnroll (q : Fin D → Tally) (ws : List ℝ) (d : Fin D) (mtd z : ℝ)
      (as : List (ScheduledEvent D)) :
      RollingStep E titrWait ⟨q, ws, ⟨z, .ax d mtd⟩ :: as⟩ [.toxObs d mtd z]
        ⟨q + singleTally d Tally.toxOne, ws, as⟩
  /-- Resolve toxic titrated dose `tx` (lines 919–923). -/
  | toxTitrate (q : Fin D → Tally) (ws : List ℝ) (d : Fin D) (mtd z : ℝ)
      (as : List (ScheduledEvent D)) :
      RollingStep E titrWait ⟨q, ws, ⟨z, .tx d mtd⟩ :: as⟩ [.toxObs d mtd z]
        ⟨q + singleTally d Tally.toxOne, ws, as⟩
  /-- Conclude with empty queue and no pending events (line 929). -/
  | finalEmpty (q : Fin D → Tally) :
      RollingStep E titrWait ⟨q, [], []⟩ [.finalNext q (E ⟨q⟩)] ⟨q, [], []⟩
  /-- Conclude with nonempty waiting queue when no events remain and `E ⟨q⟩ = 0` (line 930). -/
  | finalWaiting (q : Fin D → Tally) (w : ℝ) (ws : List ℝ) (hrec : E ⟨q⟩ = 0) :
      RollingStep E titrWait ⟨q, w :: ws, []⟩ [.finalNext q 0] ⟨q, w :: ws, []⟩

/-- Multi-step execution closure of `RollingStep` concatenating emitted trace lists. -/
inductive RollingExec {D r : ℕ} [NeZero D] (E : TallySpace D r →o Fin (D + 1)) (titrWait : ℝ) :
    RollingState D → List (TraceEvent D) → RollingState D → Prop
  | refl (s : RollingState D) : RollingExec E titrWait s [] s
  | step {s₁ s₂ s₃ : RollingState D} {tr₁ tr₂ : List (TraceEvent D)}
      (h₁ : RollingStep E titrWait s₁ tr₁ s₂) (h₂ : RollingExec E titrWait s₂ tr₂ s₃) :
      RollingExec E titrWait s₁ (tr₁ ++ tr₂) s₃

/-! ### 6. Preorder Safety and Monotonicity Theorems for Appendix A -/

section SafetyTheorems

variable {D r : ℕ} [NeZero D]

/-- Adding a toxicity `1 / 1` at any dose `d` yields a tally bounded above by `b` in `⪯₀`. -/
theorem leZero_add_singleTally_toxOne (b : Fin D → Tally) (d : Fin D) :
    leZero (b + singleTally d Tally.toxOne) b := by
  rw [leZero_iff]; exact ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩

private lemma eventToxicityTally_leZero_zero (e : ScheduledEvent D) :
    leZero (eventToxicityTally e) 0 := by
  have htox (d : Fin D) : leZero (singleTally d Tally.toxOne) 0 := by
    simpa using leZero_add_singleTally_toxOne 0 d
  cases hk : e.kind <;> simp [eventToxicityTally, hk, leZero_refl, htox]

private lemma pendingToxicityTally_leZero_zero (events : List (ScheduledEvent D)) :
    leZero (pendingToxicityTally events) 0 := by
  induction events with
  | nil => exact leZero_refl 0
  | cons e _ ih => simpa using leZero_add (eventToxicityTally_leZero_zero e) ih

/-- In `⪯₀`, `pessimisticTally q events` is bounded above by the resolved tally `q`. -/
theorem pessimisticTally_leZero_tally (q : Fin D → Tally) (events : List (ScheduledEvent D)) :
    leZero (pessimisticTally q events) q := by
  rw [pessimisticTally_def]; simpa using leZero_add_left q (pendingToxicityTally_leZero_zero events)

/-- For every grade `r`, `pessimisticTally q events ⪯_r q`. -/
theorem pessimisticTally_leR_tally (q : Fin D → Tally) (events : List (ScheduledEvent D)) :
    leR D r (pessimisticTally q events) q :=
  leZero_le_leR r (pessimisticTally_leZero_tally q events)

private lemma singleTally_toxOne_leZero_tol (d : Fin D) :
    leZero (singleTally d Tally.toxOne) (singleTally d Tally.tol) :=
  leZero_trans
    (by simpa using leZero_add_singleTally_toxOne 0 d)
    (by simpa using leZero_le_add_singleTally_tol 0 d)

private lemma eventToxicityTally_leZero_realized (e : ScheduledEvent D) {o : Tally}
    (ho : o = Tally.tol ∨ o = Tally.toxOne) :
    leZero (eventToxicityTally e) (eventRealizedTally e o) := by
  rcases ho with rfl | rfl <;> cases hk : e.kind <;>
    simp [eventToxicityTally, eventRealizedTally, hk, leZero_refl, singleTally_toxOne_leZero_tol]

private lemma pendingToxicityTally_leZero_realized (events : List (ScheduledEvent D))
    {out : ℕ → Tally} (hout : ∀ i < events.length, out i = Tally.tol ∨ out i = Tally.toxOne) :
    leZero (pendingToxicityTally events) (realizedPending events out) := by
  induction events generalizing out with
  | nil => exact leZero_refl 0
  | cons e _ ih =>
    exact leZero_add (eventToxicityTally_leZero_realized e (hout 0 (Nat.zero_lt_succ _)))
      (ih fun i hi ↦ hout (i + 1) (Nat.succ_lt_succ hi))

/-- Cautious lower-bound property of `pessimisticTally`: for ANY outcome assignment mapping each
pending assessment in `events` to `Tally.tol` (`0 / 1`) or `Tally.toxOne` (`1 / 1`),
`pessimisticTally q events ⪯_r q + realizedPending events out`. -/
theorem pessimisticTally_leR_realized (q : Fin D → Tally) (events : List (ScheduledEvent D))
    {out : ℕ → Tally} (hout : ∀ i < events.length, out i = Tally.tol ∨ out i = Tally.toxOne) :
    leR D r (pessimisticTally q events) (q + realizedPending events out) :=
  leZero_le_leR r (leZero_add_left q (pendingToxicityTally_leZero_realized events hout))

/-- Current cautious dose recommendation `currentRec E q events` never exceeds the resolved-tally
recommendation `E ⟨q⟩`. -/
theorem currentRec_le_resolved (E : TallySpace D r →o Fin (D + 1)) (q : Fin D → Tally)
    (events : List (ScheduledEvent D)) :
    currentRec E q events ≤ E ⟨q⟩ :=
  E.monotone (pessimisticTally_leR_tally q events)

/-- Current cautious dose recommendation `currentRec E q events` never exceeds the recommendation
on any realized completion of pending assessments. -/
theorem currentRec_le_realized (E : TallySpace D r →o Fin (D + 1)) (q : Fin D → Tally)
    (events : List (ScheduledEvent D)) {out : ℕ → Tally}
    (hout : ∀ i < events.length, out i = Tally.tol ∨ out i = Tally.toxOne) :
    currentRec E q events ≤ E ⟨q + realizedPending events out⟩ :=
  E.monotone (pessimisticTally_leR_realized q events hout)

/-- Resolving a pending enrolling or titrated toxicity (`ax` or `tx`) at dose `d` leaves
`currentRec E` invariant (justifying why no `now(Z)` freeze-frame is needed on lines 915–923). -/
theorem currentRec_toxicity_invariant (E : TallySpace D r →o Fin (D + 1)) (q : Fin D → Tally)
    (e : ScheduledEvent D) (d : Fin D) (mtd : ℝ)
    (he : e.kind = .ax d mtd ∨ e.kind = .tx d mtd) (events : List (ScheduledEvent D)) :
    currentRec E (q + singleTally d Tally.toxOne) events = currentRec E q (e :: events) := by
  rw [currentRec_def, currentRec_def, pessimisticTally_toxicity_invariant q e d mtd he events]

/-- Resolving a pending tolerated enrolling assessment `ao` at dose `d` (even after
`scheduleUpdose` injects a pending titration at `d + 1`) advances `pessimisticTally` in `⪯_r`. -/
theorem pessimisticTally_ao_updose_mono (titrWait : ℝ) (q : Fin D → Tally) (d : Fin D)
    (mtd z : ℝ) (events : List (ScheduledEvent D)) :
    leR D r (pessimisticTally q (⟨z, .ao d mtd⟩ :: events))
      (pessimisticTally (q + singleTally d Tally.tol)
        (scheduleUpdose titrWait d mtd z events)) := by
  apply leZero_le_leR
  rw [pessimisticTally_def, pessimisticTally_def, pendingToxicityTally_cons,
    pendingToxicityTally_scheduleUpdose]
  simp only [eventToxicityTally]
  split_ifs with hd
  · have hstep₁ : leZero (singleTally d Tally.toxOne)
        (singleTally ⟨d.1 + 1, hd⟩ Tally.toxOne) := by
      simpa using leZero_of_step (StepZero.titrx 0 d hd)
    have hstep₂ : leZero (singleTally ⟨d.1 + 1, hd⟩ Tally.toxOne)
        (singleTally d Tally.tol + singleTally ⟨d.1 + 1, hd⟩ Tally.toxOne) := by
      rw [add_comm (singleTally d Tally.tol)]; exact leZero_le_add_singleTally_tol _ d
    simpa [add_assoc] using leZero_add_right (leZero_add_left q (leZero_trans hstep₁ hstep₂))
      (pendingToxicityTally events)
  · simpa [add_assoc] using leZero_add_right (leZero_add_left q (singleTally_toxOne_leZero_tol d))
      (pendingToxicityTally events)

/-- Resolving a pending tolerated enrolling assessment `ao` at dose `d` advances
`pessimisticTally` in `⪯_r`. -/
theorem pessimisticTally_ao_mono (q : Fin D → Tally) (d : Fin D) (mtd z : ℝ)
    (events : List (ScheduledEvent D)) :
    leR D r (pessimisticTally q (⟨z, .ao d mtd⟩ :: events))
      (pessimisticTally (q + singleTally d Tally.tol) events) := by
  refine leR_trans (pessimisticTally_ao_updose_mono 0 q d mtd z events) (leZero_le_leR r ?_)
  rw [pessimisticTally_def, pessimisticTally_def, pendingToxicityTally_scheduleUpdose]
  split_ifs with hd
  · simpa [add_assoc, add_left_comm, add_comm] using leZero_add_singleTally_toxOne
      (q + singleTally d Tally.tol + pendingToxicityTally events) ⟨d.1 + 1, hd⟩
  · exact leZero_refl _

/-- Resolving a pending `ao` never decreases `currentRec E` (justifying lines 883–887). -/
theorem currentRec_ao_mono (E : TallySpace D r →o Fin (D + 1)) (q : Fin D → Tally)
    (d : Fin D) (mtd z : ℝ) (events : List (ScheduledEvent D)) :
    currentRec E q (⟨z, .ao d mtd⟩ :: events) ≤
      currentRec E (q + singleTally d Tally.tol) events :=
  E.monotone (pessimisticTally_ao_mono q d mtd z events)

/-- Resolving a pending `ao` combined with `scheduleUpdose` never decreases `currentRec E`. -/
theorem currentRec_ao_updose_mono (E : TallySpace D r →o Fin (D + 1)) (titrWait : ℝ)
    (q : Fin D → Tally) (d : Fin D) (mtd z : ℝ) (events : List (ScheduledEvent D)) :
    currentRec E q (⟨z, .ao d mtd⟩ :: events) ≤
      currentRec E (q + singleTally d Tally.tol) (scheduleUpdose titrWait d mtd z events) :=
  E.monotone (pessimisticTally_ao_updose_mono titrWait q d mtd z events)

/-- Resolving a pending tolerated titrated assessment `to` at dose `d` (`0 < d.1`,
`1 ≤ (q (d - 1)).tolerated`) combined with `scheduleUpdose` advances `pessimisticTally` in `⪯_r`. -/
theorem pessimisticTally_to_updose_mono (titrWait : ℝ) (q : Fin D → Tally) (d : Fin D)
    (mtd z : ℝ) (events : List (ScheduledEvent D)) (hd : 0 < d.1)
    (htol : 1 ≤ (q ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩).tolerated) :
    leR D r (pessimisticTally q (⟨z, .to d mtd⟩ :: events))
      (pessimisticTally (titroUpdate q d htol) (scheduleUpdose titrWait d mtd z events)) := by
  apply leZero_le_leR
  rw [pessimisticTally_def, pessimisticTally_def, pendingToxicityTally_cons,
    pendingToxicityTally_scheduleUpdose]
  simp only [eventToxicityTally]
  have htitro : leZero q (titroUpdate q d htol) :=
    leZero_of_step (stepZero_titroUpdate q d hd htol)
  split_ifs with hd'
  · have htitrx : leZero (singleTally d Tally.toxOne)
        (singleTally ⟨d.1 + 1, hd'⟩ Tally.toxOne) := by
      simpa using leZero_of_step (StepZero.titrx 0 d hd')
    simpa [add_assoc] using leZero_add_right (leZero_add htitro htitrx)
      (pendingToxicityTally events)
  · have htox : leZero (singleTally d Tally.toxOne) 0 := by
      simpa using leZero_add_singleTally_toxOne 0 d
    simpa [add_assoc] using leZero_add_right (leZero_add htitro htox)
      (pendingToxicityTally events)

/-- Resolving a pending tolerated titrated assessment `to` at dose `d` (`0 < d.1`,
`1 ≤ (q (d - 1)).tolerated`) advances `pessimisticTally` in `⪯_r`. -/
theorem pessimisticTally_to_mono (q : Fin D → Tally) (d : Fin D) (mtd z : ℝ)
    (events : List (ScheduledEvent D)) (hd : 0 < d.1)
    (htol : 1 ≤ (q ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩).tolerated) :
    leR D r (pessimisticTally q (⟨z, .to d mtd⟩ :: events))
      (pessimisticTally (titroUpdate q d htol) events) := by
  refine leR_trans (pessimisticTally_to_updose_mono 0 q d mtd z events hd htol)
    (leZero_le_leR r ?_)
  rw [pessimisticTally_def, pessimisticTally_def, pendingToxicityTally_scheduleUpdose]
  split_ifs with hd'
  · simpa [add_assoc, add_left_comm, add_comm] using leZero_add_singleTally_toxOne
      (titroUpdate q d htol + pendingToxicityTally events) ⟨d.1 + 1, hd'⟩
  · exact leZero_refl _

/-- Resolving a pending `to` (`0 < d.1`, `1 ≤ (q (d - 1)).tolerated`) never decreases
`currentRec E`. -/
theorem currentRec_to_mono (E : TallySpace D r →o Fin (D + 1)) (q : Fin D → Tally)
    (d : Fin D) (mtd z : ℝ) (events : List (ScheduledEvent D)) (hd : 0 < d.1)
    (htol : 1 ≤ (q ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩).tolerated) :
    currentRec E q (⟨z, .to d mtd⟩ :: events) ≤ currentRec E (titroUpdate q d htol) events :=
  E.monotone (pessimisticTally_to_mono q d mtd z events hd htol)

/-- Resolving a pending `to` combined with `scheduleUpdose` never decreases `currentRec E`. -/
theorem currentRec_to_updose_mono (E : TallySpace D r →o Fin (D + 1)) (titrWait : ℝ)
    (q : Fin D → Tally) (d : Fin D) (mtd z : ℝ) (events : List (ScheduledEvent D)) (hd : 0 < d.1)
    (htol : 1 ≤ (q ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩).tolerated) :
    currentRec E q (⟨z, .to d mtd⟩ :: events) ≤
      currentRec E (titroUpdate q d htol) (scheduleUpdose titrWait d mtd z events) :=
  E.monotone (pessimisticTally_to_updose_mono titrWait q d mtd z events hd htol)

end SafetyTheorems

/-! ### 7. Concrete Multi-Step 2-Dose Rolling-Enrollment Execution Witness -/

section ExecutionWitness

/-- Net safety score `(∑ u_d) - 2 · (∑ t_d)` on a 2-dose tally vector in `Q₂`. -/
def twoDoseScore (q : Fin 2 → Tally) : ℤ :=
  (∑ d : Fin 2, ((q d).tolerated : ℤ)) - 2 * (∑ d : Fin 2, ((q d).tox : ℤ))

@[simp, grind =] theorem twoDoseScore_zero : twoDoseScore 0 = 0 := by simp [twoDoseScore]

@[simp, grind =]
theorem twoDoseScore_add (q₁ q₂ : Fin 2 → Tally) :
    twoDoseScore (q₁ + q₂) = twoDoseScore q₁ + twoDoseScore q₂ := by
  simp only [twoDoseScore, Pi.add_apply, Tally.tolerated_add, Tally.add_tox, Nat.cast_add,
    Finset.sum_add_distrib]; omega

@[simp, grind =]
theorem twoDoseScore_singleTally (j : Fin 2) (q₀ : Tally) :
    twoDoseScore (singleTally j q₀) = (q₀.tolerated : ℤ) - 2 * (q₀.tox : ℤ) := by
  have hsum (f : Tally → ℤ) (hf : f 0 = 0) : (∑ d : Fin 2, f (singleTally j q₀ d)) = f q₀ := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro d _ hdj; simp [singleTally_apply_ne q₀ hdj, hf]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rw [twoDoseScore, hsum (fun q ↦ (q.tolerated : ℤ)) (by simp),
    hsum (fun q ↦ (q.tox : ℤ)) (by simp)]

private lemma twoDoseScore_mono {q₁ q₂ : Fin 2 → Tally} (h : leR 2 2 q₁ q₂) :
    twoDoseScore q₁ ≤ twoDoseScore q₂ := by
  rw [leR_def] at h
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    refine ih.trans ?_; rw [stepR_def] at hstep
    rcases hstep with h1 | hb
    · rw [stepOne_def] at h1; rcases h1 with h0 | ht
      · cases h0 <;> simp
      · cases ht with | bal => simp | exch => rw [pairTally_def, pairTally_def]; simp
    · cases hb with | mk => simp

/-- Concrete monotone incremental enrollment `E : TallySpace 2 2 →o Fin 3` on a 2-dose trial in
`Q₂`, pausing (`0`) when `twoDoseScore < 0`, assigning dose `1` when `0 ≤ twoDoseScore < 2`, and
escalating to dose `2` when `2 ≤ twoDoseScore`. -/
def twoDoseEnrollment : TallySpace 2 2 →o Fin 3 where
  toFun q := if twoDoseScore q.toFun < 0 then 0 else if twoDoseScore q.toFun < 2 then 1 else 2
  monotone' _ _ hab := by have hs := twoDoseScore_mono hab; dsimp only; split_ifs <;> omega

theorem twoDoseEnrollment_apply (q : TallySpace 2 2) :
    twoDoseEnrollment q =
      if twoDoseScore q.toFun < 0 then 0 else if twoDoseScore q.toFun < 2 then 1 else 2 := rfl

/-- Concrete 11-step `RollingExec` witness on a 2-dose rolling-enrollment trial with `titrWait = 1`
exercising `arrEnroll`, `arrEnqueue`, `tolEnroll`, `nowZero`, `tolTitrate` (`titroUpdate`),
`nowDequeue`, `nowEmpty`, `toxTitrate`, and `finalEmpty`. -/
theorem rollingExec_twoDose_witness :
    let qFinal : Fin 2 → Tally :=
      singleTally 1 Tally.tol + singleTally 0 Tally.tol + singleTally 1 Tally.toxOne
    RollingExec twoDoseEnrollment 1
      ⟨0, [], [⟨0, .arr (5 / 2)⟩, ⟨1 / 2, .arr (3 / 2)⟩]⟩
      [ .enroll 0 (5 / 2) 0, .enqueue (3 / 2) (1 / 2),
        .tolObs 0 (5 / 2) 1, .updose 1 (5 / 2) 3, .tolObs 1 (5 / 2) 3,
        .dequeue 0 (3 / 2) 3, .tolObs 0 (3 / 2) 4, .updose 1 (3 / 2) (23 / 4),
        .toxObs 1 (3 / 2) (23 / 4), .finalNext qFinal 1 ]
      ⟨qFinal, [], []⟩ := by
  intro qFinal
  let E := twoDoseEnrollment
  have hsd1 : scheduleDose (0 : Fin 2) (5 / 2) 0 [⟨1 / 2, .arr (3 / 2)⟩] =
      [⟨1 / 2, .arr (3 / 2)⟩, ⟨1, .ao 0 (5 / 2)⟩] := by
    simp only [scheduleDose_def, Fin.val_zero, zero_add, Nat.cast_one]; norm_num [insertEvent]
  have htr3 : updoseTrace 1 (0 : Fin 2) (5 / 2) 1 = [.updose 1 (5 / 2) 3] := by
    simp only [updoseTrace_def, Fin.val_zero, zero_add]; norm_num
  have hup3 : scheduleUpdose 1 (0 : Fin 2) (5 / 2) 1 [] = [⟨3, .to 1 (5 / 2)⟩] := by
    simp only [scheduleUpdose_def, Fin.val_zero, zero_add]; norm_num [insertEvent]
  have htol1 : 1 ≤ (singleTally (0 : Fin 2) Tally.tol 0).tolerated := by simp
  have htitro : titroUpdate (singleTally (0 : Fin 2) Tally.tol) 1 htol1 =
      singleTally 1 Tally.tol := by
    have hsub : subTolAt (singleTally (0 : Fin 2) Tally.tol) 0 htol1 = 0 := by
      funext ⟨j, hj⟩; rcases j with _ | _ | j
      · ext <;> simp [subTolAt]
      · simp [subTolAt]
      · omega
    simp [titroUpdate_def, hsub]
  have hsd6 : scheduleDose (0 : Fin 2) (3 / 2) 3 [] = [⟨4, .ao 0 (3 / 2)⟩] := by
    simp only [scheduleDose_def, Fin.val_zero, zero_add, Nat.cast_one]; norm_num [insertEvent]
  have htr8 : updoseTrace 1 (0 : Fin 2) (3 / 2) 4 = [.updose 1 (3 / 2) (23 / 4)] := by
    simp only [updoseTrace_def, Fin.val_zero, zero_add]; norm_num
  have hup8 : scheduleUpdose 1 (0 : Fin 2) (3 / 2) 4 [] = [⟨23 / 4, .tx 1 (3 / 2)⟩] := by
    simp only [scheduleUpdose_def, Fin.val_zero, zero_add]; norm_num [insertEvent]
  have h1 := hsd1 ▸ RollingStep.arrEnroll (E := E) (titrWait := 1) 0 0 (5 / 2) 0
    [⟨1 / 2, .arr (3 / 2)⟩] (by simp [E, currentRec_def, twoDoseEnrollment_apply])
  have h2 : RollingStep E 1 ⟨0, [], [⟨1 / 2, .arr (3 / 2)⟩, ⟨1, .ao 0 (5 / 2)⟩]⟩
      [.enqueue (3 / 2) (1 / 2)] ⟨0, [3 / 2], [⟨1, .ao 0 (5 / 2)⟩]⟩ := by
    simpa using RollingStep.arrEnqueue (E := E) (titrWait := 1) 0 [] (3 / 2) (1 / 2)
      [⟨1, .ao 0 (5 / 2)⟩]
      (by simp [E, currentRec_def, pessimisticTally_def, eventToxicityTally,
        twoDoseEnrollment_apply])
  have h3 : RollingStep E 1 ⟨0, [3 / 2], [⟨1, .ao 0 (5 / 2)⟩]⟩
      [.tolObs 0 (5 / 2) 1, .updose 1 (5 / 2) 3]
      ⟨singleTally 0 Tally.tol, [3 / 2], [⟨1, .now 1⟩, ⟨3, .to 1 (5 / 2)⟩]⟩ := by
    simpa [htr3, hup3] using RollingStep.tolEnroll (E := E) (titrWait := 1) 0 [3 / 2] 0 (5 / 2) 1 []
  have h4 := RollingStep.nowZero (E := E) (titrWait := 1) (singleTally 0 Tally.tol) (3 / 2) [] 1 1
    [⟨3, .to 1 (5 / 2)⟩]
    (by simp [E, currentRec_def, pessimisticTally_def, eventToxicityTally, twoDoseEnrollment_apply])
  have h5 : RollingStep E 1 ⟨singleTally 0 Tally.tol, [3 / 2], [⟨3, .to 1 (5 / 2)⟩]⟩
      [.tolObs 1 (5 / 2) 3] ⟨singleTally 1 Tally.tol, [3 / 2], [⟨3, .now 3⟩]⟩ := by
    have htr5 : updoseTrace 1 (1 : Fin 2) (5 / 2) 3 = [] := by simp [updoseTrace_def]
    have hup5 : scheduleUpdose 1 (1 : Fin 2) (5 / 2) 3 [] = [] := by simp [scheduleUpdose_def]
    simpa [htr5, hup5, htitro] using RollingStep.tolTitrate (E := E) (titrWait := 1)
      (singleTally 0 Tally.tol) [3 / 2] 1 (5 / 2) 3 [] Nat.one_pos htol1
  have h6 : RollingStep E 1 ⟨singleTally 1 Tally.tol, [3 / 2], [⟨3, .now 3⟩]⟩
      [.dequeue 0 (3 / 2) 3] ⟨singleTally 1 Tally.tol, [], [⟨3, .now 3⟩, ⟨4, .ao 0 (3 / 2)⟩]⟩ := by
    simpa [hsd6] using RollingStep.nowDequeue (E := E) (titrWait := 1) (singleTally 1 Tally.tol) 0
      (3 / 2) [] 3 [] (by simp [E, currentRec_def, twoDoseEnrollment_apply])
  have h7 := RollingStep.nowEmpty (E := E) (titrWait := 1) (singleTally 1 Tally.tol) 3 3
    [⟨4, .ao 0 (3 / 2)⟩]
  have h8 : RollingStep E 1 ⟨singleTally 1 Tally.tol, [], [⟨4, .ao 0 (3 / 2)⟩]⟩
      [.tolObs 0 (3 / 2) 4, .updose 1 (3 / 2) (23 / 4)]
      ⟨singleTally 1 Tally.tol + singleTally 0 Tally.tol, [],
        [⟨4, .now 4⟩, ⟨23 / 4, .tx 1 (3 / 2)⟩]⟩ := by
    simpa [htr8, hup8] using RollingStep.tolEnroll (E := E) (titrWait := 1)
      (singleTally 1 Tally.tol) [] 0 (3 / 2) 4 []
  have h9 := RollingStep.nowEmpty (E := E) (titrWait := 1)
    (singleTally 1 Tally.tol + singleTally 0 Tally.tol) 4 4 [⟨23 / 4, .tx 1 (3 / 2)⟩]
  have h10 := RollingStep.toxTitrate (E := E) (titrWait := 1)
    (singleTally 1 Tally.tol + singleTally 0 Tally.tol) [] 1 (3 / 2) (23 / 4) []
  have h11 : RollingStep E 1 ⟨qFinal, [], []⟩ [.finalNext qFinal 1] ⟨qFinal, [], []⟩ := by
    have hrec : E ⟨qFinal⟩ = 1 := by simp [E, qFinal, twoDoseEnrollment_apply]
    simpa [hrec] using RollingStep.finalEmpty (E := E) (titrWait := 1) qFinal
  exact RollingExec.step h1 (RollingExec.step h2 (RollingExec.step h3 (RollingExec.step h4
    (RollingExec.step h5 (RollingExec.step h6 (RollingExec.step h7 (RollingExec.step h8
      (RollingExec.step h9 (RollingExec.step h10
        (RollingExec.step h11 (RollingExec.refl _)))))))))))

end ExecutionWitness

end Papers.arxiv_2507_01370

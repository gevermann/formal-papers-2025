module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elishan C. Braun, Gabriella Bretti, Melania
   Di Fazio, Laura Medeghini, Mario Pezzella, "Data-Informed Mathematical Characterization of
   Absorption Properties in Artificial and Natural Porous Materials", arXiv:2506.07656,
   https://arxiv.org/abs/2506.07656, DOI: https://doi.org/10.1016/j.amc.2026.130132. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07656.AbsorptionData
public import Papers.arxiv_2506_07656.DynamicTimeWarping

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Parameter Calibration Objective, Multigrid Boxes, and Admissibility Witnesses

Formalization under standard Lean axioms of Section 5 of Elishan C. Braun,
Gabriella Bretti, Melania Di Fazio, Laura Medeghini, and Mario Pezzella, *Data-Informed
Mathematical Characterization of Absorption Properties in Artificial and Natural Porous Materials*
(`arXiv:2506.07656v1`).

## Main declarations

- **SRE error, combined SRE-DTW trajectory loss, and terminal threshold cost**:
  `Papers.arxiv_2506_07656.sreError`,
  `Papers.arxiv_2506_07656.sreError_nonneg`,
  `Papers.arxiv_2506_07656.sreError_self`,
  `Papers.arxiv_2506_07656.sreError_eq_zero_iff`,
  `Papers.arxiv_2506_07656.sreDtwLoss`,
  `Papers.arxiv_2506_07656.sreDtwLoss_nonneg`,
  `Papers.arxiv_2506_07656.sreDtwLoss_self`,
  `Papers.arxiv_2506_07656.endpointThresholdCost`,
  `Papers.arxiv_2506_07656.defaultFinalPenaltyWeight`,
  `Papers.arxiv_2506_07656.defaultFinalPenaltyThreshold`,
  `Papers.arxiv_2506_07656.endpointThresholdCost_nonneg`,
  `Papers.arxiv_2506_07656.endpointThresholdCost_self`,
  `Papers.arxiv_2506_07656.endpointThresholdCost_le`,
  `Papers.arxiv_2506_07656.endpointThresholdCost_eq_zero_of_dtwError_sq_le`,
  `Papers.arxiv_2506_07656.calibrationObjective`,
  `Papers.arxiv_2506_07656.calibrationObjective_nonneg`,
  `Papers.arxiv_2506_07656.calibrationObjective_self`.
- **Coarse-phase weights and admissible parameter boxes**:
  `Papers.arxiv_2506_07656.coarseCalibrationWeights`,
  `Papers.arxiv_2506_07656.coarseCalibrationWeights_pos`,
  `Papers.arxiv_2506_07656.admissibleParamBox`,
  `Papers.arxiv_2506_07656.coarseParamBox`,
  `Papers.arxiv_2506_07656.coarseParamBox_subset_admissibleParamBox`,
  `Papers.arxiv_2506_07656.coarseParamBox_saturation_mem_Ioo`,
  `Papers.arxiv_2506_07656.isCompact_coarseParamBox`,
  `Papers.arxiv_2506_07656.nonempty_coarseParamBox`.
- **Fine-phase recursive multigrid parameter refinement boxes**:
  `Papers.arxiv_2506_07656.multigridRefinementRadius`,
  `Papers.arxiv_2506_07656.multigridRefinementRadius_pos`,
  `Papers.arxiv_2506_07656.multigridRefinementRadius_le_half`,
  `Papers.arxiv_2506_07656.strictAntiOn_multigridRefinementRadius`,
  `Papers.arxiv_2506_07656.multigridParamBox`,
  `Papers.arxiv_2506_07656.mem_multigridParamBox_self`,
  `Papers.arxiv_2506_07656.nonneg_of_mem_multigridParamBox`,
  `Papers.arxiv_2506_07656.multigridParamBox_antitone_radius`,
  `Papers.arxiv_2506_07656.multigridParamBox_succ_subset`,
  `Papers.arxiv_2506_07656.isCompact_multigridParamBox`,
  `Papers.arxiv_2506_07656.multigridParamBox_coord_width`,
  `Papers.arxiv_2506_07656.multigridParamBox_coord_width_level`.
- **Calibrated parameter admissibility witnesses**:
  `Papers.arxiv_2506_07656.carraraMarbleCalibratedParams`,
  `Papers.arxiv_2506_07656.tivoliTravertineCalibratedParams`,
  `Papers.arxiv_2506_07656.wackestoneCalibratedParams`,
  `Papers.arxiv_2506_07656.gsnCalibratedParams`,
  `Papers.arxiv_2506_07656.ot2CalibratedParams`,
  `Papers.arxiv_2506_07656.calibrated_params_admissible_and_ordered`,
  `Papers.arxiv_2506_07656.calibrated_params_mem_coarseParamBox`.

## Source correspondence

- `BBDMP.tex` (`arXiv:2506.07656v1`), Section 5
  (`\label{sec:Calibration}`, lines 437--465): admissible parameter space $\Omega$, calibration
  objective, combined SRE-DTW loss, and terminal threshold penalty.
- `BBDMP.tex` (`arXiv:2506.07656v1`), Subsection 5.1
  (`\label{subsec:Particle_Swarm_MG}`, lines 466--506): coarse-phase weights and search box and
  fine-phase recursive multigrid boxes $\Omega^{(n)}$.
- `BBDMP.tex` (`arXiv:2506.07656v1`), Subsection 5.2
  (`\label{subsec:Calibration_Results}`, lines 508--602): calibrated parameter vectors reported
  in Tables 3--6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_07656

/-! ### 1. Squared Relative Euclidean Error, SRE-DTW Loss, and Terminal Penalty -/

/-- Squared Relative Euclidean (SRE) error
`(1 / N) * ∑ i : Fin (N + 1), |qData i - qNum i| ^ 2 / (qData i) ^ 2`
between a reference imbibition profile `qData` and a numerical profile `qNum`. -/
noncomputable def sreError {N : ℕ} (qData qNum : Fin (N + 1) → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin (N + 1), |qData i - qNum i| ^ 2 / (qData i) ^ 2

theorem sreError_def {N : ℕ} (qData qNum : Fin (N + 1) → ℝ) :
    sreError qData qNum =
      (1 / (N : ℝ)) * ∑ i : Fin (N + 1), |qData i - qNum i| ^ 2 / (qData i) ^ 2 := by
  unfold sreError; rfl

/-- The Squared Relative Euclidean error is everywhere nonnegative. -/
theorem sreError_nonneg {N : ℕ} (qData qNum : Fin (N + 1) → ℝ) :
    0 ≤ sreError qData qNum := by
  rw [sreError_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- The Squared Relative Euclidean error vanishes when `qNum = qData`. -/
@[simp, grind =]
theorem sreError_self {N : ℕ} (qData : Fin (N + 1) → ℝ) : sreError qData qData = 0 := by
  simp [sreError_def]

/-- When `1 ≤ N` and every `qData i` is nonzero, `sreError qData qNum = 0` iff `qData = qNum`. -/
theorem sreError_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) {qData qNum : Fin (N + 1) → ℝ}
    (hq : ∀ i, qData i ≠ 0) : sreError qData qNum = 0 ↔ qData = qNum := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sreError_self qData⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1N : (1 / (N : ℝ)) ≠ 0 := one_div_ne_zero hNpos.ne'
  rw [sreError_def, mul_eq_zero] at h
  have hsum : ∑ i : Fin (N + 1), |qData i - qNum i| ^ 2 / (qData i) ^ 2 = 0 :=
    h.resolve_left h1N
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity] at hsum
  ext i
  have hi := hsum i (Finset.mem_univ i)
  rw [div_eq_zero_iff, sq_eq_zero_iff, abs_eq_zero, sub_eq_zero, sq_eq_zero_iff] at hi
  exact hi.resolve_right (hq i)

/-- Combined SRE-DTW trajectory loss weighting the Squared Relative Euclidean error at sampled
indices `sampleIdx` by `lambda2` and the Dynamic Time Warping distance across full trajectories
by `lambdaDtw`. -/
noncomputable def sreDtwLoss {N M : ℕ} (lambda2 lambdaDtw : ℝ)
    (qData : Fin (N + 1) → ℝ) (qNumFull : Fin (M + 1) → ℝ)
    (sampleIdx : Fin (N + 1) → Fin (M + 1)) : ℝ :=
  lambda2 * sreError qData (fun i ↦ qNumFull (sampleIdx i)) +
    lambdaDtw * dtwError qData qNumFull

theorem sreDtwLoss_def {N M : ℕ} (lambda2 lambdaDtw : ℝ)
    (qData : Fin (N + 1) → ℝ) (qNumFull : Fin (M + 1) → ℝ)
    (sampleIdx : Fin (N + 1) → Fin (M + 1)) :
    sreDtwLoss lambda2 lambdaDtw qData qNumFull sampleIdx =
      lambda2 * sreError qData (fun i ↦ qNumFull (sampleIdx i)) +
        lambdaDtw * dtwError qData qNumFull := by
  unfold sreDtwLoss; rfl

/-- The combined SRE-DTW trajectory loss is nonnegative whenever `0 ≤ lambda2` and
`0 ≤ lambdaDtw`. -/
theorem sreDtwLoss_nonneg {N M : ℕ} {lambda2 lambdaDtw : ℝ}
    (h2 : 0 ≤ lambda2) (hdtw : 0 ≤ lambdaDtw)
    (qData : Fin (N + 1) → ℝ) (qNumFull : Fin (M + 1) → ℝ)
    (sampleIdx : Fin (N + 1) → Fin (M + 1)) :
    0 ≤ sreDtwLoss lambda2 lambdaDtw qData qNumFull sampleIdx := by
  rw [sreDtwLoss_def]
  exact add_nonneg (mul_nonneg h2 (sreError_nonneg _ _)) (mul_nonneg hdtw (dtwError_nonneg _ _))

/-- The combined SRE-DTW trajectory loss vanishes on an exact synchronous trajectory. -/
@[simp, grind =]
theorem sreDtwLoss_self {N : ℕ} (lambda2 lambdaDtw : ℝ) (qData : Fin (N + 1) → ℝ) :
    sreDtwLoss lambda2 lambdaDtw qData qData id = 0 := by
  simp [sreDtwLoss_def]

/-- Terminal-state threshold penalty `varphi(qDataLast, qNumLast)`: incurs penalty `lambdaPhi`
when `epsPhi < |qDataLast - qNumLast| ^ 2` and `0` otherwise. -/
noncomputable def endpointThresholdCost (lambdaPhi epsPhi qDataLast qNumLast : ℝ) : ℝ :=
  if epsPhi < |qDataLast - qNumLast| ^ 2 then lambdaPhi else 0

theorem endpointThresholdCost_def (lambdaPhi epsPhi qDataLast qNumLast : ℝ) :
    endpointThresholdCost lambdaPhi epsPhi qDataLast qNumLast =
      if epsPhi < |qDataLast - qNumLast| ^ 2 then lambdaPhi else 0 := by
  unfold endpointThresholdCost; rfl

/-- Default terminal penalty weight `10`. -/
noncomputable def defaultFinalPenaltyWeight : ℝ := 10

theorem defaultFinalPenaltyWeight_def : defaultFinalPenaltyWeight = 10 := by
  unfold defaultFinalPenaltyWeight; rfl

/-- Default terminal squared-error threshold `10 ^ (-4)`. -/
noncomputable def defaultFinalPenaltyThreshold : ℝ := (10 : ℝ) ^ (-4 : ℤ)

theorem defaultFinalPenaltyThreshold_def :
    defaultFinalPenaltyThreshold = (10 : ℝ) ^ (-4 : ℤ) := by
  unfold defaultFinalPenaltyThreshold; rfl

/-- The default terminal penalty weight is strictly positive. -/
theorem defaultFinalPenaltyWeight_pos : 0 < defaultFinalPenaltyWeight := by
  rw [defaultFinalPenaltyWeight_def]; norm_num

/-- The default terminal squared-error threshold is strictly positive. -/
theorem defaultFinalPenaltyThreshold_pos : 0 < defaultFinalPenaltyThreshold := by
  rw [defaultFinalPenaltyThreshold_def]; norm_num

/-- The terminal penalty cost is nonnegative when `0 ≤ lambdaPhi`. -/
theorem endpointThresholdCost_nonneg {lambdaPhi epsPhi qDataLast qNumLast : ℝ}
    (hlam : 0 ≤ lambdaPhi) :
    0 ≤ endpointThresholdCost lambdaPhi epsPhi qDataLast qNumLast := by
  rw [endpointThresholdCost_def]; split_ifs
  · exact hlam
  · exact le_rfl

/-- The terminal penalty cost vanishes when `qDataLast = qNumLast` and `0 ≤ epsPhi`. -/
theorem endpointThresholdCost_self {lambdaPhi epsPhi : ℝ} (heps : 0 ≤ epsPhi) (qLast : ℝ) :
    endpointThresholdCost lambdaPhi epsPhi qLast qLast = 0 := by
  rw [endpointThresholdCost_def]; simp [not_lt.mpr heps]

/-- The terminal penalty cost is bounded above by `lambdaPhi` when `0 ≤ lambdaPhi`. -/
theorem endpointThresholdCost_le {lambdaPhi epsPhi qDataLast qNumLast : ℝ}
    (hlam : 0 ≤ lambdaPhi) :
    endpointThresholdCost lambdaPhi epsPhi qDataLast qNumLast ≤ lambdaPhi := by
  rw [endpointThresholdCost_def]; split_ifs
  · exact le_rfl
  · exact hlam

/-- When `|qDataLast - qNumLast| ^ 2 ≤ epsPhi`, the terminal penalty cost is `0`. -/
theorem endpointThresholdCost_eq_zero_of_le {lambdaPhi epsPhi qDataLast qNumLast : ℝ}
    (hle : |qDataLast - qNumLast| ^ 2 ≤ epsPhi) :
    endpointThresholdCost lambdaPhi epsPhi qDataLast qNumLast = 0 := by
  rw [endpointThresholdCost_def]; exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hle)

/-- When `(dtwError qData qNumFull) ^ 2 ≤ epsPhi`, the terminal penalty between `qData (Fin.last N)`
and `qNumFull (Fin.last M)` automatically vanishes. -/
theorem endpointThresholdCost_eq_zero_of_dtwError_sq_le {N M : ℕ}
    {lambdaPhi epsPhi : ℝ} {qData : Fin (N + 1) → ℝ} {qNumFull : Fin (M + 1) → ℝ}
    (hdtw : (dtwError qData qNumFull) ^ 2 ≤ epsPhi) :
    endpointThresholdCost lambdaPhi epsPhi (qData (Fin.last N)) (qNumFull (Fin.last M)) = 0 := by
  refine endpointThresholdCost_eq_zero_of_le (le_trans ?_ hdtw)
  have habs := abs_sub_last_le_dtwError qData qNumFull
  nlinarith [abs_nonneg (qData (Fin.last N) - qNumFull (Fin.last M)),
    dtwError_nonneg qData qNumFull]

/-- Full parameter calibration objective functional combining the weighted SRE-DTW trajectory loss
and the terminal-state threshold penalty. -/
noncomputable def calibrationObjective {N M : ℕ}
    (lambda2 lambdaDtw lambdaPhi epsPhi : ℝ)
    (qData : Fin (N + 1) → ℝ) (qNumFull : Fin (M + 1) → ℝ)
    (sampleIdx : Fin (N + 1) → Fin (M + 1)) : ℝ :=
  sreDtwLoss lambda2 lambdaDtw qData qNumFull sampleIdx +
    endpointThresholdCost lambdaPhi epsPhi (qData (Fin.last N))
      (qNumFull (sampleIdx (Fin.last N)))

theorem calibrationObjective_def {N M : ℕ}
    (lambda2 lambdaDtw lambdaPhi epsPhi : ℝ)
    (qData : Fin (N + 1) → ℝ) (qNumFull : Fin (M + 1) → ℝ)
    (sampleIdx : Fin (N + 1) → Fin (M + 1)) :
    calibrationObjective lambda2 lambdaDtw lambdaPhi epsPhi qData qNumFull sampleIdx =
      sreDtwLoss lambda2 lambdaDtw qData qNumFull sampleIdx +
        endpointThresholdCost lambdaPhi epsPhi (qData (Fin.last N))
          (qNumFull (sampleIdx (Fin.last N))) := by
  unfold calibrationObjective; rfl

/-- The full calibration objective is nonnegative when `0 ≤ lambda2`, `0 ≤ lambdaDtw`, and
`0 ≤ lambdaPhi`. -/
theorem calibrationObjective_nonneg {N M : ℕ} {lambda2 lambdaDtw lambdaPhi epsPhi : ℝ}
    (h2 : 0 ≤ lambda2) (hdtw : 0 ≤ lambdaDtw) (hlam : 0 ≤ lambdaPhi)
    (qData : Fin (N + 1) → ℝ) (qNumFull : Fin (M + 1) → ℝ)
    (sampleIdx : Fin (N + 1) → Fin (M + 1)) :
    0 ≤ calibrationObjective lambda2 lambdaDtw lambdaPhi epsPhi qData qNumFull sampleIdx := by
  rw [calibrationObjective_def]
  exact add_nonneg (sreDtwLoss_nonneg h2 hdtw qData qNumFull sampleIdx)
    (endpointThresholdCost_nonneg hlam)

/-- The full calibration objective vanishes on an exact synchronous trajectory when
`0 ≤ epsPhi`. -/
theorem calibrationObjective_self {N : ℕ} {lambda2 lambdaDtw lambdaPhi epsPhi : ℝ}
    (heps : 0 ≤ epsPhi) (qData : Fin (N + 1) → ℝ) :
    calibrationObjective lambda2 lambdaDtw lambdaPhi epsPhi qData qData id = 0 := by
  rw [calibrationObjective_def, sreDtwLoss_self, id_eq, endpointThresholdCost_self heps, add_zero]

/-! ### 2. Coarse-Phase Weights and Admissible Parameter Boxes -/

/-- Coarse-phase loss weights `(1 / eps2, 1 / epsDtw)` computed from the optimal values `eps2`
and `epsDtw` of the two decoupled single-term calibration subproblems. -/
noncomputable def coarseCalibrationWeights (eps2 epsDtw : ℝ) : ℝ × ℝ :=
  (1 / eps2, 1 / epsDtw)

theorem coarseCalibrationWeights_def (eps2 epsDtw : ℝ) :
    coarseCalibrationWeights eps2 epsDtw = (1 / eps2, 1 / epsDtw) := by
  unfold coarseCalibrationWeights; rfl

/-- Both coarse-phase loss weights are strictly positive when `0 < eps2` and `0 < epsDtw`. -/
theorem coarseCalibrationWeights_pos {eps2 epsDtw : ℝ} (h2 : 0 < eps2) (hdtw : 0 < epsDtw) :
    0 < (coarseCalibrationWeights eps2 epsDtw).1 ∧
      0 < (coarseCalibrationWeights eps2 epsDtw).2 := by
  rw [coarseCalibrationWeights_def]
  exact ⟨one_div_pos.mpr h2, one_div_pos.mpr hdtw⟩

/-- Admissible physical parameter box
`porositySet × [0, 1) × (0, 1] × [0, dBar] × [0, kBar]` in `Fin 5 → ℝ` for parameter vectors
`![n0, sR, sS, D, Kw]`. -/
noncomputable def admissibleParamBox (porositySet : Set ℝ) (dBar kBar : ℝ) : Set (Fin 5 → ℝ) :=
  {p | p 0 ∈ porositySet ∧ p 1 ∈ Set.Ico 0 1 ∧ p 2 ∈ Set.Ioc 0 1 ∧
    p 3 ∈ Set.Icc 0 dBar ∧ p 4 ∈ Set.Icc 0 kBar}

theorem admissibleParamBox_def (porositySet : Set ℝ) (dBar kBar : ℝ) :
    admissibleParamBox porositySet dBar kBar =
      {p | p 0 ∈ porositySet ∧ p 1 ∈ Set.Ico 0 1 ∧ p 2 ∈ Set.Ioc 0 1 ∧
        p 3 ∈ Set.Icc 0 dBar ∧ p 4 ∈ Set.Icc 0 kBar} := by
  unfold admissibleParamBox; rfl

@[simp, grind =]
theorem mem_admissibleParamBox_iff {porositySet : Set ℝ} {dBar kBar : ℝ} {p : Fin 5 → ℝ} :
    p ∈ admissibleParamBox porositySet dBar kBar ↔
      p 0 ∈ porositySet ∧ p 1 ∈ Set.Ico 0 1 ∧ p 2 ∈ Set.Ioc 0 1 ∧
        p 3 ∈ Set.Icc 0 dBar ∧ p 4 ∈ Set.Icc 0 kBar := by
  rw [admissibleParamBox_def]; exact Iff.rfl

/-- Coarse-phase search box
`porositySet × [1/10, 3/4] × [1/2, 49/50] × [0, 1/10] × [0, 100]` in `Fin 5 → ℝ`. -/
noncomputable def coarseParamBox (porositySet : Set ℝ) : Set (Fin 5 → ℝ) :=
  {p | p 0 ∈ porositySet ∧ p 1 ∈ Set.Icc (1 / 10) (3 / 4) ∧
    p 2 ∈ Set.Icc (1 / 2) (49 / 50) ∧ p 3 ∈ Set.Icc 0 (1 / 10) ∧ p 4 ∈ Set.Icc 0 100}

theorem coarseParamBox_def (porositySet : Set ℝ) :
    coarseParamBox porositySet =
      {p | p 0 ∈ porositySet ∧ p 1 ∈ Set.Icc (1 / 10) (3 / 4) ∧
        p 2 ∈ Set.Icc (1 / 2) (49 / 50) ∧ p 3 ∈ Set.Icc 0 (1 / 10) ∧ p 4 ∈ Set.Icc 0 100} := by
  unfold coarseParamBox; rfl

@[simp, grind =]
theorem mem_coarseParamBox_iff {porositySet : Set ℝ} {p : Fin 5 → ℝ} :
    p ∈ coarseParamBox porositySet ↔
      p 0 ∈ porositySet ∧ p 1 ∈ Set.Icc (1 / 10) (3 / 4) ∧
        p 2 ∈ Set.Icc (1 / 2) (49 / 50) ∧ p 3 ∈ Set.Icc 0 (1 / 10) ∧ p 4 ∈ Set.Icc 0 100 := by
  rw [coarseParamBox_def]; exact Iff.rfl

/-- Every parameter vector in the coarse-phase search box is physically admissible with upper
diffusivity bound `1 / 10` and upper exchange-rate bound `100`. -/
theorem coarseParamBox_subset_admissibleParamBox (porositySet : Set ℝ) :
    coarseParamBox porositySet ⊆ admissibleParamBox porositySet (1 / 10) 100 := by
  intro p hp
  rw [mem_coarseParamBox_iff] at hp
  rw [mem_admissibleParamBox_iff]
  rcases hp with ⟨h0, h1, h2, h3, h4⟩
  exact ⟨h0, ⟨by linarith [h1.1], by linarith [h1.2]⟩,
    ⟨by linarith [h2.1], by linarith [h2.2]⟩, h3, h4⟩

/-- Both saturation coordinates `p 1` and `p 2` of any vector in `coarseParamBox porositySet`
lie strictly inside `(0, 1)`. -/
theorem coarseParamBox_saturation_mem_Ioo {porositySet : Set ℝ} {p : Fin 5 → ℝ}
    (hp : p ∈ coarseParamBox porositySet) :
    p 1 ∈ Set.Ioo 0 1 ∧ p 2 ∈ Set.Ioo 0 1 := by
  rw [mem_coarseParamBox_iff] at hp
  rcases hp with ⟨_, h1, h2, _, _⟩
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

private theorem coarseParamBox_eq_univ_pi (porositySet : Set ℝ) :
    coarseParamBox porositySet =
      Set.pi Set.univ ![porositySet, Set.Icc (1 / 10) (3 / 4), Set.Icc (1 / 2) (49 / 50),
        Set.Icc 0 (1 / 10), Set.Icc 0 100] := by
  ext p
  simp only [mem_coarseParamBox_iff, Set.mem_univ_pi, Fin.forall_fin_succ, Fin.isValue,
    Matrix.cons_val_zero, IsEmpty.forall_iff, and_true]
  tauto

/-- When `porositySet` is compact, `coarseParamBox porositySet` is compact in `Fin 5 → ℝ`. -/
theorem isCompact_coarseParamBox {porositySet : Set ℝ} (hcomp : IsCompact porositySet) :
    IsCompact (coarseParamBox porositySet) := by
  rw [coarseParamBox_eq_univ_pi]
  refine isCompact_univ_pi fun i ↦ ?_
  fin_cases i
  · exact hcomp
  · exact isCompact_Icc
  · exact isCompact_Icc
  · exact isCompact_Icc
  · exact isCompact_Icc

/-- Whenever `porositySet` is nonempty, `coarseParamBox porositySet` is nonempty. -/
theorem nonempty_coarseParamBox {porositySet : Set ℝ} (hne : porositySet.Nonempty) :
    (coarseParamBox porositySet).Nonempty := by
  obtain ⟨n0, hn0⟩ := hne
  refine ⟨![n0, 1 / 5, 4 / 5, 1 / 20, 50], ?_⟩
  simp only [mem_coarseParamBox_iff, Set.mem_Icc, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  refine ⟨hn0, ?_⟩
  norm_num

/-! ### 3. Fine-Phase Recursive Multigrid Parameter Refinement Boxes -/

/-- Fine-phase multigrid local refinement radius `1 / (2 * n)` at level `n`. -/
noncomputable def multigridRefinementRadius (n : ℕ) : ℝ := 1 / (2 * (n : ℝ))

theorem multigridRefinementRadius_def (n : ℕ) :
    multigridRefinementRadius n = 1 / (2 * (n : ℝ)) := by
  unfold multigridRefinementRadius; rfl

/-- For `1 ≤ n`, the multigrid refinement radius `multigridRefinementRadius n` is positive. -/
theorem multigridRefinementRadius_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < multigridRefinementRadius n := by
  rw [multigridRefinementRadius_def]
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- For `1 ≤ n`, `multigridRefinementRadius n ≤ 1 / 2`. -/
theorem multigridRefinementRadius_le_half {n : ℕ} (hn : 1 ≤ n) :
    multigridRefinementRadius n ≤ 1 / 2 := by
  rw [multigridRefinementRadius_def]
  have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- On `{n : ℕ | 1 ≤ n}`, `multigridRefinementRadius` is strictly decreasing. -/
theorem strictAntiOn_multigridRefinementRadius :
    StrictAntiOn multigridRefinementRadius (Set.Ici 1) := by
  intro a ha b hb hab
  rw [multigridRefinementRadius_def, multigridRefinementRadius_def]
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
  have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- Fine-phase hyperrectangular refinement box
`∏ i : Fin 5, [pPrev i * (1 - sigma i), pPrev i * (1 + sigma i)]` around `pPrev`. -/
noncomputable def multigridParamBox (pPrev sigma : Fin 5 → ℝ) : Set (Fin 5 → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Icc (pPrev i * (1 - sigma i)) (pPrev i * (1 + sigma i))

theorem multigridParamBox_def (pPrev sigma : Fin 5 → ℝ) :
    multigridParamBox pPrev sigma =
      Set.pi Set.univ fun i ↦ Set.Icc (pPrev i * (1 - sigma i)) (pPrev i * (1 + sigma i)) := by
  unfold multigridParamBox; rfl

@[simp, grind =]
theorem mem_multigridParamBox_iff {pPrev sigma p : Fin 5 → ℝ} :
    p ∈ multigridParamBox pPrev sigma ↔
      ∀ i : Fin 5, pPrev i * (1 - sigma i) ≤ p i ∧ p i ≤ pPrev i * (1 + sigma i) := by
  rw [multigridParamBox_def, Set.mem_univ_pi]; simp only [Set.mem_Icc]

/-- The center `pPrev` belongs to `multigridParamBox pPrev sigma` whenever `pPrev` and `sigma`
are coordinatewise nonnegative. -/
theorem mem_multigridParamBox_self {pPrev sigma : Fin 5 → ℝ}
    (hp : ∀ i, 0 ≤ pPrev i) (hs : ∀ i, 0 ≤ sigma i) :
    pPrev ∈ multigridParamBox pPrev sigma := by
  rw [mem_multigridParamBox_iff]
  intro i
  exact ⟨by nlinarith [hp i, hs i], by nlinarith [hp i, hs i]⟩

/-- Every point in `multigridParamBox pPrev sigma` remains coordinatewise nonnegative when
`0 ≤ pPrev i` and `sigma i ≤ 1` for all `i`. -/
theorem nonneg_of_mem_multigridParamBox {pPrev sigma p : Fin 5 → ℝ}
    (hp : ∀ i, 0 ≤ pPrev i) (hs : ∀ i, sigma i ≤ 1)
    (hmem : p ∈ multigridParamBox pPrev sigma) :
    ∀ i, 0 ≤ p i := by
  intro i
  have hi := (mem_multigridParamBox_iff.mp hmem) i
  have h0 : 0 ≤ pPrev i * (1 - sigma i) := mul_nonneg (hp i) (sub_nonneg.mpr (hs i))
  linarith

/-- For coordinatewise nonnegative `pPrev`, `multigridParamBox pPrev` is monotone in the radius
vector `sigma`. -/
theorem multigridParamBox_antitone_radius {pPrev sigma₁ sigma₂ : Fin 5 → ℝ}
    (hp : ∀ i, 0 ≤ pPrev i) (hs : ∀ i, sigma₁ i ≤ sigma₂ i) :
    multigridParamBox pPrev sigma₁ ⊆ multigridParamBox pPrev sigma₂ := by
  intro p hmem
  rw [mem_multigridParamBox_iff] at hmem ⊢
  intro i
  rcases hmem i with ⟨hlo, hhi⟩
  exact ⟨by nlinarith [hp i, hs i], by nlinarith [hp i, hs i]⟩

/-- Increasing the multigrid refinement level `n` to `n + 1` (`1 ≤ n`) shrinks the refinement box
around a nonnegative center `pPrev`. -/
theorem multigridParamBox_succ_subset {pPrev : Fin 5 → ℝ} (hp : ∀ i, 0 ≤ pPrev i)
    {n : ℕ} (hn : 1 ≤ n) :
    multigridParamBox pPrev (fun _ ↦ multigridRefinementRadius (n + 1)) ⊆
      multigridParamBox pPrev (fun _ ↦ multigridRefinementRadius n) :=
  multigridParamBox_antitone_radius hp fun _ ↦
    (strictAntiOn_multigridRefinementRadius (Set.mem_Ici.mpr hn)
      (Set.mem_Ici.mpr (by omega)) (Nat.lt_succ_self n)).le

/-- Every fine-phase multigrid parameter box is compact in `Fin 5 → ℝ`. -/
theorem isCompact_multigridParamBox (pPrev sigma : Fin 5 → ℝ) :
    IsCompact (multigridParamBox pPrev sigma) := by
  rw [multigridParamBox_def]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Width of the `i`-th coordinate interval of `multigridParamBox pPrev sigma`. -/
theorem multigridParamBox_coord_width (pPrev sigma : Fin 5 → ℝ) (i : Fin 5) :
    pPrev i * (1 + sigma i) - pPrev i * (1 - sigma i) = 2 * pPrev i * sigma i := by
  ring

/-- At multigrid refinement level `n` (`1 ≤ n`), the `i`-th coordinate interval width equals
`pPrev i / n`. -/
theorem multigridParamBox_coord_width_level (pPrev : Fin 5 → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (i : Fin 5) :
    pPrev i * (1 + multigridRefinementRadius n) - pPrev i * (1 - multigridRefinementRadius n) =
      pPrev i / (n : ℝ) := by
  rw [multigridParamBox_coord_width pPrev (fun _ ↦ multigridRefinementRadius n) i,
    multigridRefinementRadius_def]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-! ### 4. Calibrated Parameter Admissibility Witnesses -/

/-- Calibrated parameter vector `![0.0063, 0.227, 0.884, 1.09e-5, 85.7]` for Carrara marble. -/
noncomputable def carraraMarbleCalibratedParams : Fin 5 → ℝ :=
  ![63 / 10000, 227 / 1000, 884 / 1000, 109 / 10000000, 857 / 10]

/-- Calibrated parameter vector `![0.0133, 0.200, 0.816, 9.99e-6, 100]` for Tivoli travertine. -/
noncomputable def tivoliTravertineCalibratedParams : Fin 5 → ℝ :=
  ![133 / 10000, 200 / 1000, 816 / 1000, 999 / 100000000, 100]

/-- Calibrated parameter vector `![0.0022, 0.240, 0.950, 5.70e-7, 0]` for wackestone. -/
noncomputable def wackestoneCalibratedParams : Fin 5 → ℝ :=
  ![22 / 10000, 240 / 1000, 950 / 1000, 57 / 100000000, 0]

/-- Calibrated parameter vector `![0.242, 0.200, 0.944, 0.0755, 0]` for aerial mortar `GSN`. -/
noncomputable def gsnCalibratedParams : Fin 5 → ℝ :=
  ![242 / 1000, 200 / 1000, 944 / 1000, 755 / 10000, 0]

/-- Calibrated parameter vector `![0.388, 0.200, 0.781, 0.0009, 0]` for hydraulic mortar `OT2`. -/
noncomputable def ot2CalibratedParams : Fin 5 → ℝ :=
  ![388 / 1000, 200 / 1000, 781 / 1000, 9 / 10000, 0]

/-- All five calibrated parameter vectors belong to the coarse search box for their material
porosity range. -/
theorem calibrated_params_mem_coarseParamBox :
    carraraMarbleCalibratedParams ∈ coarseParamBox carraraMarblePorosityRange ∧
      tivoliTravertineCalibratedParams ∈ coarseParamBox tivoliTravertinePorosityRange ∧
      wackestoneCalibratedParams ∈ coarseParamBox wackestonePorosityRange ∧
      gsnCalibratedParams ∈ coarseParamBox aerialMortarPorosityRange ∧
      ot2CalibratedParams ∈ coarseParamBox hydraulicMortarPorosityRange := by
  simp only [mem_coarseParamBox_iff, mem_carraraMarblePorosityRange_iff,
    mem_tivoliTravertinePorosityRange_iff, mem_wackestonePorosityRange_iff,
    mem_aerialMortarPorosityRange_iff, mem_hydraulicMortarPorosityRange_iff,
    carraraMarbleCalibratedParams, tivoliTravertineCalibratedParams, wackestoneCalibratedParams,
    gsnCalibratedParams, ot2CalibratedParams, Set.mem_Icc, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  norm_num

/-- All five calibrated parameter vectors belong to `admissibleParamBox` with `dBar = 1 / 10`
and `kBar = 100`, and satisfy strict residual-to-maximum saturation ordering `p 1 < p 2`. -/
theorem calibrated_params_admissible_and_ordered :
    (carraraMarbleCalibratedParams ∈ admissibleParamBox carraraMarblePorosityRange (1 / 10) 100 ∧
        carraraMarbleCalibratedParams 1 < carraraMarbleCalibratedParams 2) ∧
      (tivoliTravertineCalibratedParams ∈
          admissibleParamBox tivoliTravertinePorosityRange (1 / 10) 100 ∧
        tivoliTravertineCalibratedParams 1 < tivoliTravertineCalibratedParams 2) ∧
      (wackestoneCalibratedParams ∈ admissibleParamBox wackestonePorosityRange (1 / 10) 100 ∧
        wackestoneCalibratedParams 1 < wackestoneCalibratedParams 2) ∧
      (gsnCalibratedParams ∈ admissibleParamBox aerialMortarPorosityRange (1 / 10) 100 ∧
        gsnCalibratedParams 1 < gsnCalibratedParams 2) ∧
      (ot2CalibratedParams ∈ admissibleParamBox hydraulicMortarPorosityRange (1 / 10) 100 ∧
        ot2CalibratedParams 1 < ot2CalibratedParams 2) := by
  rcases calibrated_params_mem_coarseParamBox with ⟨hc, ht, hw, hg, ho⟩
  refine ⟨⟨coarseParamBox_subset_admissibleParamBox _ hc, ?_⟩,
    ⟨coarseParamBox_subset_admissibleParamBox _ ht, ?_⟩,
    ⟨coarseParamBox_subset_admissibleParamBox _ hw, ?_⟩,
    ⟨coarseParamBox_subset_admissibleParamBox _ hg, ?_⟩,
    ⟨coarseParamBox_subset_admissibleParamBox _ ho, ?_⟩⟩ <;>
  · simp only [carraraMarbleCalibratedParams, tivoliTravertineCalibratedParams,
      wackestoneCalibratedParams, gsnCalibratedParams, ot2CalibratedParams,
      Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num

end Papers.arxiv_2506_07656

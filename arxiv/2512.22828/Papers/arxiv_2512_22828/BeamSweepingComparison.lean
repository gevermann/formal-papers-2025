module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Park, Ian P. Roberts, Wonjae Shin,
   "Beyond Beam Sweeping: One-Shot Satellite Acquisition with Doppler-Aware Rainbow
   Beamforming", arXiv:2512.22828 (v1), https://arxiv.org/abs/2512.22828v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22828.EffectiveSnrAndConventional

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-!
# Beam-Sweeping Quantization, Hierarchical Search, and Time Averaging (`arXiv:2512.22828v1`, V-B)

This module formalizes conventional uniform beam-sweeping quantization, two-stage coarse-to-fine
hierarchical beam search, coherent multi-slot time-averaged rainbow SNR scaling, and tight
rational enclosures for the Proposition 1 worst-case gain loss on `simLink` from Subsection V-B of
Park, Roberts, and Shin (`arXiv:2512.22828v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22828.sweepStepSize`, `Papers.arxiv_2512_22828.sweepAngle`,
  `Papers.arxiv_2512_22828.exists_sweepAngle_dist_le`,
  `Papers.arxiv_2512_22828.sweepAngle_worst_case_attained`,
  `Papers.arxiv_2512_22828.sweepAngle_one_neg_45_deg_error`: Uniform `N_TS`-slot beam-sweeping
  grid, covering radius `Δθ / 2`, boundary sharpness, and single-slot `-45°` error.
- `Papers.arxiv_2512_22828.coarseSlots`, `Papers.arxiv_2512_22828.fineSlotsPerCandidate`,
  `Papers.arxiv_2512_22828.hierarchicalTotalSlots`, `Papers.arxiv_2512_22828.coarseSweepAngle`,
  `Papers.arxiv_2512_22828.fineSweepAngle`,
  `Papers.arxiv_2512_22828.exists_hierarchical_fine_dist_le`,
  `Papers.arxiv_2512_22828.hierarchical_1024_positive_grid_step`: Two-stage hierarchical slot
  budgeting, coarse-to-fine covering guarantee, and positive grid quantization at `N_TS = 1024`.
- `Papers.arxiv_2512_22828.timeAvgSignal`, `Papers.arxiv_2512_22828.timeAvgEffectiveSNR`,
  `Papers.arxiv_2512_22828.integral_normSq_timeAvg_of_uncorrelated`,
  `Papers.arxiv_2512_22828.probEffectiveSNR_timeAvg_eq`: Multi-slot coherent signal preservation
  and `N_TS`-fold SNR scaling for pairwise uncorrelated slot noise.
- `Papers.arxiv_2512_22828.simWindowSize`,
  `Papers.arxiv_2512_22828.simLink_worst_case_bfGainLossApprox_mem_Ioo`,
  `Papers.arxiv_2512_22828.simLink_worst_case_bfGainLoss_mem_Ioo`: Benchmark smoothing window
  `M = 32` and tight `(1.1 × 10⁻⁴, 1.25 × 10⁻⁴)` enclosures for Proposition 1 on `simLink`.

## Source correspondence

- Subsection V-B, conventional beam sweeping: `sweepStepSize` through
  `sweepAngle_one_neg_45_deg_error`.
- Subsection V-B, hierarchical coarse-to-fine search: `coarseSlots` through
  `hierarchical_1024_positive_grid_step`.
- Subsection V-B, multi-slot rainbow time averaging: `timeAvgSignal` through
  `probEffectiveSNR_timeAvg_eq`.
- Section III (Proposition 1 numerical example) & Section V benchmark parameters: `simWindowSize`,
  `simLink_smoothing_admissible`, `simLink_worst_case_bfGainLossApprox_mem_Ioo`,
  `simLink_worst_case_bfGainLoss_mem_Ioo`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_22828

noncomputable section

/-! ### 1. Conventional Uniform Beam Sweeping -/

private lemma exists_uniformGrid_dist_le {a b θ : ℝ} (hθ : θ ∈ Set.Icc a b)
    {M : ℕ} (hM : 0 < M) :
    ∃ i : Fin M,
      let step := (b - a) / (M : ℝ)
      let grid := a + ((i : ℝ) + 1 / 2) * step
      grid ∈ Set.Icc a b ∧ |θ - grid| ≤ step / 2 := by
  rw [Set.mem_Icc] at hθ
  set step : ℝ := (b - a) / (M : ℝ)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hstep_nonneg : 0 ≤ step := div_nonneg (sub_nonneg.mpr (hθ.1.trans hθ.2)) hM_pos.le
  rcases eq_or_lt_of_le hstep_nonneg with hstep0 | hstep_pos
  · have hab : a = b := by
      rcases div_eq_zero_iff.mp hstep0.symm with hsub | hM0
      · linarith
      · exact absurd hM0 hM_pos.ne'
    exact ⟨⟨0, hM⟩, by rw [Set.mem_Icc, ← hstep0]; simp [hab],
      by rw [← hstep0, show θ = a by linarith]; simp⟩
  · set u : ℝ := (θ - a) / step
    have hu_nonneg : 0 ≤ u := div_nonneg (sub_nonneg.mpr hθ.1) hstep_pos.le
    have hmul : (M : ℝ) * step = b - a := mul_div_cancel₀ (b - a) hM_pos.ne'
    have hu_le : u ≤ (M : ℝ) := by rw [div_le_iff₀ hstep_pos]; linarith
    set idx : ℕ := min (Nat.floor u) (M - 1)
    refine ⟨⟨idx, Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hM zero_lt_one)⟩, ?_, ?_⟩
    · have hidx_le : (idx : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (by omega : idx + 1 ≤ M)
      rw [Set.mem_Icc]; constructor <;> nlinarith
    · have habs_u : |u - ((idx : ℝ) + 1 / 2)| ≤ 1 / 2 := by
        dsimp [idx]
        rcases lt_or_ge u (M : ℝ) with hu_lt | hu_ge
        · have hfl_lt := (Nat.floor_lt hu_nonneg).mpr hu_lt
          rw [min_eq_left (by omega : Nat.floor u ≤ M - 1), abs_le]
          have hfl_le := Nat.floor_le hu_nonneg; have hlt_fl := Nat.lt_floor_add_one u
          constructor <;> linarith
        · have hu_eq : u = (M : ℝ) := le_antisymm hu_le hu_ge
          have hM1_le : M - 1 ≤ Nat.floor u := by
            rw [Nat.le_floor_iff hu_nonneg, hu_eq]; exact_mod_cast Nat.sub_le M 1
          have hidx_real : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
            exact_mod_cast (by omega : M - 1 + 1 = M)
          rw [min_eq_right hM1_le, show u - (((M - 1 : ℕ) : ℝ) + 1 / 2) = 1 / 2 by linarith]
          norm_num
      have hdiff : θ - (a + ((idx : ℝ) + 1 / 2) * step) = step * (u - ((idx : ℝ) + 1 / 2)) := by
        dsimp [u]; field_simp [hstep_pos.ne']; ring
      rw [hdiff, abs_mul, abs_of_pos hstep_pos]; nlinarith

/-- Uniform angular step size `Δθ = (π - 2β) / N_TS` for `N_TS`-slot beam sweeping. -/
def sweepStepSize (beta : ℝ) (N_TS : ℕ) : ℝ := (Real.pi - 2 * beta) / (N_TS : ℝ)

/-- Definitional unfolding of `sweepStepSize`. -/
theorem sweepStepSize_def (beta : ℝ) (N_TS : ℕ) :
    sweepStepSize beta N_TS = (Real.pi - 2 * beta) / (N_TS : ℝ) := rfl

/-- Zero-slot totalization of `sweepStepSize`. -/
@[simp] theorem sweepStepSize_zero (beta : ℝ) :
    sweepStepSize beta 0 = 0 := by simp [sweepStepSize_def]

/-- Positivity of `sweepStepSize beta N_TS` when `beta < π / 2` and `0 < N_TS`. -/
theorem sweepStepSize_pos {beta : ℝ} (hbeta : beta < Real.pi / 2) {N_TS : ℕ} (hN : 0 < N_TS) :
    0 < sweepStepSize beta N_TS := div_pos (by linarith) (Nat.cast_pos.mpr hN)

/-- Total angular span identity `N_TS * sweepStepSize beta N_TS = π - 2β` for `0 < N_TS`. -/
theorem mul_sweepStepSize {beta : ℝ} {N_TS : ℕ} (hN : 0 < N_TS) :
    (N_TS : ℝ) * sweepStepSize beta N_TS = Real.pi - 2 * beta :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')

/-- Steering angle `-π / 2 + β + (m + 1 / 2) Δθ` of slot `m` in `N_TS`-slot beam sweeping. -/
def sweepAngle (beta : ℝ) (N_TS : ℕ) (m : Fin N_TS) : ℝ :=
  -Real.pi / 2 + beta + ((m : ℝ) + 1 / 2) * sweepStepSize beta N_TS

/-- Definitional unfolding of `sweepAngle`. -/
theorem sweepAngle_def (beta : ℝ) (N_TS : ℕ) (m : Fin N_TS) :
    sweepAngle beta N_TS m =
      -Real.pi / 2 + beta + ((m : ℝ) + 1 / 2) * sweepStepSize beta N_TS := rfl

/-- For `N_TS = 1`, conventional beam sweeping points exclusively at boresight `0`. -/
@[simp] theorem sweepAngle_one (beta : ℝ) : sweepAngle beta 1 0 = 0 := by
  rw [sweepAngle_def, sweepStepSize_def]; simp; ring

/-- Every conventional beam-sweeping angle lies inside `fov beta` whenever `beta < π / 2`. -/
theorem sweepAngle_mem_fov {beta : ℝ} (hbeta : beta < Real.pi / 2)
    (N_TS : ℕ) (m : Fin N_TS) : sweepAngle beta N_TS m ∈ fov beta := by
  rw [mem_fov_iff, sweepAngle_def]
  have hN := Fin.pos m; have hstep := sweepStepSize_pos hbeta hN
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hm1 : (m : ℝ) + 1 ≤ (N_TS : ℝ) := by exact_mod_cast m.isLt
  have hlo : 0 ≤ ((m : ℝ) + 1 / 2) * sweepStepSize beta N_TS := by positivity
  have hhi : ((m : ℝ) + 1 / 2) * sweepStepSize beta N_TS ≤ Real.pi - 2 * beta :=
    (mul_le_mul_of_nonneg_right (by linarith) hstep.le).trans_eq (mul_sweepStepSize hN)
  constructor <;> linarith

/-- Every `θ ∈ fov beta` lies within `sweepStepSize beta N_TS / 2` of some `sweepAngle` when
`0 < N_TS`. -/
theorem exists_sweepAngle_dist_le {beta : ℝ} {N_TS : ℕ} (hN : 0 < N_TS)
    {θ : ℝ} (hθ : θ ∈ fov beta) :
    ∃ m : Fin N_TS, |θ - sweepAngle beta N_TS m| ≤ sweepStepSize beta N_TS / 2 := by
  rw [fov_def] at hθ
  obtain ⟨m, _, hm_dist⟩ := exists_uniformGrid_dist_le hθ hN
  refine ⟨m, ?_⟩
  have hstep :
      (Real.pi / 2 - beta - (-Real.pi / 2 + beta)) / (N_TS : ℝ) = sweepStepSize beta N_TS := by
    rw [sweepStepSize_def]; ring
  rwa [hstep] at hm_dist

/-- Worst-case angular quantization lower bound at the FOV boundary `-π / 2 + β`. -/
theorem sweepAngle_worst_case_attained (beta : ℝ) (N_TS : ℕ) (m : Fin N_TS) :
    sweepStepSize beta N_TS / 2 ≤ |(-Real.pi / 2 + beta) - sweepAngle beta N_TS m| := by
  rw [sweepAngle_def]
  have hdiff :
      (-Real.pi / 2 + beta) - (-Real.pi / 2 + beta + ((m : ℝ) + 1 / 2) * sweepStepSize beta N_TS) =
        -(((m : ℝ) + 1 / 2) * sweepStepSize beta N_TS) := by ring
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  rw [hdiff, abs_neg, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (m : ℝ) + 1 / 2)]
  have hm : (1 / 2 : ℝ) ≤ (m : ℝ) + 1 / 2 := by linarith
  have habs := le_abs_self (sweepStepSize beta N_TS)
  calc sweepStepSize beta N_TS / 2 = (1 / 2 : ℝ) * sweepStepSize beta N_TS := by ring
    _ ≤ (1 / 2 : ℝ) * |sweepStepSize beta N_TS| := by linarith
    _ ≤ ((m : ℝ) + 1 / 2) * |sweepStepSize beta N_TS| :=
        mul_le_mul_of_nonneg_right hm (abs_nonneg _)

/-- Equality in `sweepAngle_worst_case_attained` is attained at `m = 0` when `beta ≤ π / 2`. -/
theorem sweepAngle_worst_case_zero {beta : ℝ} (hbeta : beta ≤ Real.pi / 2)
    {N_TS : ℕ} (hN : 0 < N_TS) :
    |(-Real.pi / 2 + beta) - sweepAngle beta N_TS ⟨0, hN⟩| = sweepStepSize beta N_TS / 2 := by
  rw [sweepAngle_def]
  have hstep : 0 ≤ sweepStepSize beta N_TS := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hdiff : (-Real.pi / 2 + beta) - (-Real.pi / 2 + beta +
      (((⟨0, hN⟩ : Fin N_TS) : ℝ) + 1 / 2) * sweepStepSize beta N_TS) =
      -(sweepStepSize beta N_TS / 2) := by simp; ring
  rw [hdiff, abs_neg, abs_of_nonneg (by linarith)]

/-- At `N_TS = 1` on `simLink`, a satellite at `-45°` (`-π / 4` rad) lies in `fov simLink.beta`
and incurs a fixed boresight estimation error of `π / 4` rad (`45°`). -/
theorem sweepAngle_one_neg_45_deg_error :
    -Real.pi / 4 ∈ fov simLink.beta ∧
      |-Real.pi / 4 - sweepAngle simLink.beta 1 0| = Real.pi / 4 := by
  refine ⟨?_, ?_⟩
  · rw [mem_fov_iff, simLink_beta]
    have hpi := Real.pi_pos; constructor <;> linarith
  · rw [sweepAngle_one, sub_zero, neg_div, abs_neg, abs_of_pos (by positivity)]

/-! ### 2. Two-Stage Hierarchical Coarse-to-Fine Beam Search -/

/-- Stage-1 coarse sweep slot count `⌊N_TS / 2⌋` in the two-stage hierarchical beam search. -/
def coarseSlots (N_TS : ℕ) : ℕ := N_TS / 2

/-- Definitional unfolding of `coarseSlots`. -/
theorem coarseSlots_def (N_TS : ℕ) : coarseSlots N_TS = N_TS / 2 := rfl

/-- Stage-1 coarse slots vanish at `N_TS = 0`. -/
@[simp] theorem coarseSlots_zero : coarseSlots 0 = 0 := rfl

/-- Stage-1 coarse slots vanish at `N_TS = 1`. -/
@[simp] theorem coarseSlots_one : coarseSlots 1 = 0 := rfl

/-- Stage-1 coarse slots for an even slot budget `2 * C`. -/
@[simp] theorem coarseSlots_two_mul (C : ℕ) : coarseSlots (2 * C) = C := by simp [coarseSlots]

/-- Stage-2 fine sweep slots `⌊N_TS / (2K)⌋` allocated per candidate satellite. -/
def fineSlotsPerCandidate (N_TS K : ℕ) : ℕ := N_TS / (2 * K)

/-- Definitional unfolding of `fineSlotsPerCandidate`. -/
theorem fineSlotsPerCandidate_def (N_TS K : ℕ) :
    fineSlotsPerCandidate N_TS K = N_TS / (2 * K) := rfl

/-- Stage-2 fine slots per candidate vanish when `K = 0`. -/
@[simp] theorem fineSlotsPerCandidate_zero_right (N_TS : ℕ) :
    fineSlotsPerCandidate N_TS 0 = 0 := by simp [fineSlotsPerCandidate_def]

/-- Stage-2 fine slots per candidate vanish at `N_TS = 1` for every `K`. -/
@[simp] theorem fineSlotsPerCandidate_one (K : ℕ) : fineSlotsPerCandidate 1 K = 0 := by
  rcases eq_or_ne K 0 with rfl | hK; · simp
  · exact Nat.div_eq_of_lt (by omega)

/-- Total time slots consumed across Stage 1 and Stage 2 for `K` candidates. -/
def hierarchicalTotalSlots (N_TS K : ℕ) : ℕ :=
  coarseSlots N_TS + K * fineSlotsPerCandidate N_TS K

/-- Definitional unfolding of `hierarchicalTotalSlots`. -/
theorem hierarchicalTotalSlots_def (N_TS K : ℕ) :
    hierarchicalTotalSlots N_TS K = coarseSlots N_TS + K * fineSlotsPerCandidate N_TS K := rfl

/-- Total hierarchical slots when `K = 0`. -/
@[simp] theorem hierarchicalTotalSlots_zero_right (N_TS : ℕ) :
    hierarchicalTotalSlots N_TS 0 = coarseSlots N_TS := by simp [hierarchicalTotalSlots_def]

/-- Exact floor identity `(fineSlotsPerCandidate N_TS K : ℤ) = ⌊N_TS / (2K)⌋` for `0 < K`. -/
theorem fineSlotsPerCandidate_eq_floor (N_TS : ℕ) {K : ℕ} (hK : 0 < K) :
    (fineSlotsPerCandidate N_TS K : ℤ) = Int.floor ((N_TS : ℝ) / (2 * (K : ℝ))) := by
  rw [fineSlotsPerCandidate_def]; symm; rw [Int.floor_eq_iff]
  have h2K_pos : 0 < 2 * K := by omega
  have h2K_real : (0 : ℝ) < 2 * (K : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ h2K_real]; exact_mod_cast Nat.div_mul_le_self N_TS (2 * K)
  · rw [div_lt_iff₀ h2K_real]
    exact_mod_cast (Nat.lt_mul_div_succ N_TS h2K_pos).trans_eq (mul_comm _ _)

/-- Total hierarchical slot consumption never exceeds the available slot budget `N_TS`. -/
theorem hierarchicalTotalSlots_le (N_TS K : ℕ) : hierarchicalTotalSlots N_TS K ≤ N_TS := by
  rw [hierarchicalTotalSlots_def, coarseSlots_def, fineSlotsPerCandidate_def]
  rcases eq_or_ne K 0 with rfl | hK; · simp [Nat.div_le_self]
  · have hmul : K * (N_TS / (2 * K)) ≤ N_TS / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      calc K * (N_TS / (2 * K)) * 2 = (2 * K) * (N_TS / (2 * K)) := by ring
        _ ≤ N_TS := Nat.mul_div_le N_TS (2 * K)
    omega

/-- With `N_TS = 1` time slot, both Stage-1 coarse slots and Stage-2 fine slots vanish. -/
theorem hierarchical_one_slot_degenerate (K : ℕ) :
    coarseSlots 1 = 0 ∧ fineSlotsPerCandidate 1 K = 0 :=
  ⟨coarseSlots_one, fineSlotsPerCandidate_one K⟩

/-- Stage 2 allocates at least one fine slot per candidate iff `2 * K ≤ N_TS` (for `0 < K`). -/
theorem hierarchical_stage2_nonempty_iff (N_TS : ℕ) {K : ℕ} (hK : 0 < K) :
    1 ≤ fineSlotsPerCandidate N_TS K ↔ 2 * K ≤ N_TS := by
  rw [fineSlotsPerCandidate_def, Nat.le_div_iff_mul_le (by omega), one_mul]

/-- Stage-1 coarse angular step size across `fov beta`. -/
def coarseStepSize (beta : ℝ) (N_TS : ℕ) : ℝ := sweepStepSize beta (coarseSlots N_TS)

/-- Definitional unfolding of `coarseStepSize`. -/
theorem coarseStepSize_def (beta : ℝ) (N_TS : ℕ) :
    coarseStepSize beta N_TS = sweepStepSize beta (coarseSlots N_TS) := rfl

/-- Stage-1 coarse step size vanishes when `N_TS = 0`. -/
@[simp] theorem coarseStepSize_zero (beta : ℝ) :
    coarseStepSize beta 0 = 0 := by simp [coarseStepSize_def]

/-- For an even slot budget `N_TS = 2 * C`, the Stage-1 coarse step size equals `2 Δθ`. -/
theorem coarseStepSize_two_mul (beta : ℝ) (C : ℕ) :
    coarseStepSize beta (2 * C) = 2 * sweepStepSize beta (2 * C) := by
  rw [coarseStepSize_def, coarseSlots_two_mul, sweepStepSize_def, sweepStepSize_def]
  push_cast; ring

/-- Stage-1 coarse sweep angle indexed by `c : Fin (coarseSlots N_TS)`. -/
def coarseSweepAngle (beta : ℝ) (N_TS : ℕ) (c : Fin (coarseSlots N_TS)) : ℝ :=
  sweepAngle beta (coarseSlots N_TS) c

/-- Definitional unfolding of `coarseSweepAngle`. -/
theorem coarseSweepAngle_def (beta : ℝ) (N_TS : ℕ) (c : Fin (coarseSlots N_TS)) :
    coarseSweepAngle beta N_TS c = sweepAngle beta (coarseSlots N_TS) c := rfl

/-- For `N_TS = 2`, the unique Stage-1 coarse beam points at boresight `0`. -/
@[simp] theorem coarseSweepAngle_two (beta : ℝ) :
    coarseSweepAngle beta 2 ⟨0, by decide⟩ = 0 := by
  rw [coarseSweepAngle_def]; exact sweepAngle_one beta

/-- Every Stage-1 coarse sweep angle lies inside `fov beta` whenever `beta < π / 2`. -/
theorem coarseSweepAngle_mem_fov {beta : ℝ} (hbeta : beta < Real.pi / 2)
    (N_TS : ℕ) (c : Fin (coarseSlots N_TS)) : coarseSweepAngle beta N_TS c ∈ fov beta :=
  sweepAngle_mem_fov hbeta (coarseSlots N_TS) c

/-- Stage-2 fine angular step size across `[θ̂_coarse - Δθ, θ̂_coarse + Δθ]` of width `2 Δθ`
divided into `⌊N_TS / (2K)⌋` sub-segments. -/
def fineStepSize (beta : ℝ) (N_TS K : ℕ) : ℝ :=
  2 * sweepStepSize beta N_TS / (fineSlotsPerCandidate N_TS K : ℝ)

/-- Definitional unfolding of `fineStepSize`. -/
theorem fineStepSize_def (beta : ℝ) (N_TS K : ℕ) :
    fineStepSize beta N_TS K =
      2 * sweepStepSize beta N_TS / (fineSlotsPerCandidate N_TS K : ℝ) := rfl

/-- Stage-2 fine step size vanishes under zero-division totalization when `K = 0`. -/
@[simp] theorem fineStepSize_zero_sat (beta : ℝ) (N_TS : ℕ) :
    fineStepSize beta N_TS 0 = 0 := by simp [fineStepSize_def]

/-- Half of the Stage-2 fine step size equals `sweepStepSize beta N_TS / (N_TS / (2 * K))`. -/
theorem fineStepSize_div_two (beta : ℝ) (N_TS K : ℕ) :
    fineStepSize beta N_TS K / 2 =
      sweepStepSize beta N_TS / (fineSlotsPerCandidate N_TS K : ℝ) := by rw [fineStepSize_def]; ring

/-- Stage-2 fine sweep angle `f` within `[θ̂_coarse - Δθ, θ̂_coarse + Δθ]`. -/
def fineSweepAngle (beta : ℝ) (N_TS K : ℕ)
    (c : Fin (coarseSlots N_TS)) (f : Fin (fineSlotsPerCandidate N_TS K)) : ℝ :=
  (coarseSweepAngle beta N_TS c - sweepStepSize beta N_TS) +
    ((f : ℝ) + 1 / 2) * fineStepSize beta N_TS K

/-- Definitional unfolding of `fineSweepAngle`. -/
theorem fineSweepAngle_def (beta : ℝ) (N_TS K : ℕ)
    (c : Fin (coarseSlots N_TS)) (f : Fin (fineSlotsPerCandidate N_TS K)) :
    fineSweepAngle beta N_TS K c f =
      (coarseSweepAngle beta N_TS c - sweepStepSize beta N_TS) +
        ((f : ℝ) + 1 / 2) * fineStepSize beta N_TS K := rfl

/-- For `N_TS = 2` and `K = 1`, the unique Stage-2 fine beam points at boresight `0`. -/
@[simp] theorem fineSweepAngle_two_one (beta : ℝ) :
    fineSweepAngle beta 2 1 ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := by
  rw [fineSweepAngle_def, coarseSweepAngle_two, fineStepSize_def]
  rw [show (fineSlotsPerCandidate 2 1 : ℝ) = 1 by norm_num [fineSlotsPerCandidate_def]]; simp

/-- Every Stage-2 fine sweep angle lies inside `[θ̂_coarse - Δθ, θ̂_coarse + Δθ]` when
`beta ≤ π / 2`. -/
theorem fineSweepAngle_mem_local_region {beta : ℝ} (hbeta : beta ≤ Real.pi / 2)
    (N_TS K : ℕ) (c : Fin (coarseSlots N_TS)) (f : Fin (fineSlotsPerCandidate N_TS K)) :
    fineSweepAngle beta N_TS K c f ∈
      Set.Icc (coarseSweepAngle beta N_TS c - sweepStepSize beta N_TS)
        (coarseSweepAngle beta N_TS c + sweepStepSize beta N_TS) := by
  rw [Set.mem_Icc, fineSweepAngle_def]
  have hF_ne : (fineSlotsPerCandidate N_TS K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos f).ne'
  have hΔ_nonneg : 0 ≤ sweepStepSize beta N_TS := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hδ_nonneg : 0 ≤ fineStepSize beta N_TS K := by rw [fineStepSize_def]; positivity
  have hf0 : (0 : ℝ) ≤ (f : ℝ) := Nat.cast_nonneg _
  have hf1 : (f : ℝ) + 1 ≤ (fineSlotsPerCandidate N_TS K : ℝ) := by exact_mod_cast f.isLt
  have hlo : 0 ≤ ((f : ℝ) + 1 / 2) * fineStepSize beta N_TS K := by positivity
  have hhi : ((f : ℝ) + 1 / 2) * fineStepSize beta N_TS K ≤ 2 * sweepStepSize beta N_TS :=
    (mul_le_mul_of_nonneg_right (show (f : ℝ) + 1 / 2 ≤ (fineSlotsPerCandidate N_TS K : ℝ) by
      linarith) hδ_nonneg).trans_eq (by rw [fineStepSize_def]; exact mul_div_cancel₀ _ hF_ne)
  constructor <;> linarith

/-- Two-stage hierarchical covering guarantee: for even `N_TS = 2 * C` with `1 ≤ C` and
`1 ≤ K ≤ C`, every `θ ∈ fov beta` falls within `sweepStepSize beta N_TS` of a Stage-1 coarse
beam and within `fineStepSize beta N_TS K / 2` of a Stage-2 fine beam inside
`[θ̂_coarse - Δθ, θ̂_coarse + Δθ]`. -/
theorem exists_hierarchical_fine_dist_le {beta : ℝ} {C K : ℕ}
    (hC : 1 ≤ C) (hK1 : 1 ≤ K) (hKC : K ≤ C) {θ : ℝ} (hθ : θ ∈ fov beta) :
    let N_TS := 2 * C
    ∃ (c : Fin (coarseSlots N_TS)) (f : Fin (fineSlotsPerCandidate N_TS K)),
      |θ - coarseSweepAngle beta N_TS c| ≤ sweepStepSize beta N_TS ∧
        fineSweepAngle beta N_TS K c f ∈
          Set.Icc (coarseSweepAngle beta N_TS c - sweepStepSize beta N_TS)
            (coarseSweepAngle beta N_TS c + sweepStepSize beta N_TS) ∧
        |θ - fineSweepAngle beta N_TS K c f| ≤ fineStepSize beta N_TS K / 2 := by
  intro N_TS
  have hc_pos : 0 < coarseSlots N_TS := by dsimp [N_TS]; rw [coarseSlots_two_mul]; omega
  obtain ⟨c, hc_dist⟩ := exists_sweepAngle_dist_le hc_pos hθ
  have hc_le : |θ - coarseSweepAngle beta N_TS c| ≤ sweepStepSize beta N_TS := by
    rw [coarseSweepAngle_def]
    have hstep : coarseStepSize beta N_TS / 2 = sweepStepSize beta N_TS := by
      dsimp [N_TS]; rw [coarseStepSize_two_mul]; ring
    rwa [← hstep, coarseStepSize_def]
  have hθ_icc : θ ∈ Set.Icc (coarseSweepAngle beta N_TS c - sweepStepSize beta N_TS)
      (coarseSweepAngle beta N_TS c + sweepStepSize beta N_TS) := by
    rw [Set.mem_Icc]; have habs := abs_le.mp hc_le; constructor <;> linarith
  have hF_pos : 0 < fineSlotsPerCandidate N_TS K := by
    dsimp [N_TS]; rw [fineSlotsPerCandidate_def]; exact Nat.div_pos (by omega) (by omega)
  obtain ⟨f, hf_mem, hf_dist⟩ := exists_uniformGrid_dist_le hθ_icc hF_pos
  have hstep_eq : ((coarseSweepAngle beta N_TS c + sweepStepSize beta N_TS) -
      (coarseSweepAngle beta N_TS c - sweepStepSize beta N_TS)) /
      (fineSlotsPerCandidate N_TS K : ℝ) = fineStepSize beta N_TS K := by
    rw [fineStepSize_def]; ring
  rw [hstep_eq] at hf_mem hf_dist
  exact ⟨c, f, hc_le, hf_mem, hf_dist⟩

/-- Even with `N_TS = 1024` slots and `1 ≤ K ≤ 512` satellites, the Stage-2 quantization radius
`fineStepSize simLink.beta 1024 K / 2` remains strictly positive. -/
theorem hierarchical_1024_positive_grid_step {K : ℕ} (hK1 : 1 ≤ K) (hK512 : K ≤ 512) :
    0 < fineStepSize simLink.beta 1024 K / 2 := by
  rw [fineStepSize_div_two]
  exact div_pos (sweepStepSize_pos simLink.beta_lt_half_pi (by decide : 0 < 1024))
    (Nat.cast_pos.mpr (by rw [fineSlotsPerCandidate_def]; exact Nat.div_pos (by omega) (by omega)))

/-! ### 3. Multi-Slot Time-Averaged Rainbow SNR Scaling -/

/-- Time-averaged baseband signal `(1 / N_TS) ∑_{t=0}^{N_TS - 1} y_slots[t]`. -/
def timeAvgSignal (N_TS L : ℕ) (y_slots : Fin N_TS → Fin L → ℂ) : Fin L → ℂ :=
  ((N_TS : ℂ)⁻¹) • ∑ t : Fin N_TS, y_slots t

/-- Definitional unfolding of `timeAvgSignal`. -/
theorem timeAvgSignal_def (N_TS L : ℕ) (y_slots : Fin N_TS → Fin L → ℂ) :
    timeAvgSignal N_TS L y_slots = ((N_TS : ℂ)⁻¹) • ∑ t : Fin N_TS, y_slots t := rfl

/-- Sample-wise evaluation of `timeAvgSignal`. -/
@[simp] theorem timeAvgSignal_apply (N_TS L : ℕ) (y_slots : Fin N_TS → Fin L → ℂ) (ℓ : Fin L) :
    timeAvgSignal N_TS L y_slots ℓ = (N_TS : ℂ)⁻¹ * ∑ t : Fin N_TS, y_slots t ℓ := by
  simp [timeAvgSignal_def]

/-- Single-slot identity `timeAvgSignal 1 L y_slots = y_slots 0`. -/
@[simp] theorem timeAvgSignal_one (L : ℕ) (y_slots : Fin 1 → Fin L → ℂ) :
    timeAvgSignal 1 L y_slots = y_slots 0 := by ext ℓ; simp

/-- Coherent signal preservation under `N_TS`-slot time averaging (`0 < N_TS`). -/
theorem timeAvgSignal_signal_plus_noise {N_TS L : ℕ} (hN : 0 < N_TS)
    (y_slots : Fin N_TS → Fin L → ℂ) (y_sig : Fin L → ℂ) (z_slots : Fin N_TS → Fin L → ℂ)
    (hy : ∀ t : Fin N_TS, y_slots t = y_sig + z_slots t) :
    timeAvgSignal N_TS L y_slots = y_sig + timeAvgSignal N_TS L z_slots := by
  ext ℓ; simp only [timeAvgSignal_apply, Pi.add_apply]
  have hsum : ∑ t : Fin N_TS, y_slots t ℓ = (N_TS : ℂ) * y_sig ℓ + ∑ t : Fin N_TS, z_slots t ℓ := by
    simp [hy, Finset.sum_add_distrib]
  rw [hsum, mul_add, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne')]

/-- Effective SNR under `N_TS`-slot coherent averaging with effective noise variance `σ² / N_TS`. -/
def timeAvgEffectiveSNR (p : SatelliteLink) (N_TS : ℕ)
    (expectedGainSq expectedPilotSq noiseVar : ℝ) : ℝ :=
  effectiveSNR p expectedGainSq expectedPilotSq (noiseVar / (N_TS : ℝ))

/-- Definitional unfolding of `timeAvgEffectiveSNR`. -/
theorem timeAvgEffectiveSNR_def (p : SatelliteLink) (N_TS : ℕ)
    (expectedGainSq expectedPilotSq noiseVar : ℝ) :
    timeAvgEffectiveSNR p N_TS expectedGainSq expectedPilotSq noiseVar =
      effectiveSNR p expectedGainSq expectedPilotSq (noiseVar / (N_TS : ℝ)) := rfl

/-- Single-slot identity `timeAvgEffectiveSNR p 1 = effectiveSNR p`. -/
@[simp] theorem timeAvgEffectiveSNR_one_slot (p : SatelliteLink)
    (expectedGainSq expectedPilotSq noiseVar : ℝ) :
    timeAvgEffectiveSNR p 1 expectedGainSq expectedPilotSq noiseVar =
      effectiveSNR p expectedGainSq expectedPilotSq noiseVar := by simp [timeAvgEffectiveSNR_def]

/-- Linear `N_TS`-fold effective SNR scaling under multi-slot time averaging. -/
theorem timeAvgEffectiveSNR_eq_mul (p : SatelliteLink) (N_TS : ℕ)
    (expectedGainSq expectedPilotSq noiseVar : ℝ) :
    timeAvgEffectiveSNR p N_TS expectedGainSq expectedPilotSq noiseVar =
      (N_TS : ℝ) * effectiveSNR p expectedGainSq expectedPilotSq noiseVar := by
  rw [timeAvgEffectiveSNR_def, effectiveSNR_def, effectiveSNR_def, div_div_eq_mul_div]; ring

private lemma complex_mul_star_re (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp

/-- Probabilistic noise-variance scaling: for `0 < N_TS` and pairwise uncorrelated square-integrable
complex noise variables `z : Fin N_TS → Ω → ℂ` with second moment `noiseVar`, the second moment
of the `N_TS`-slot time average equals `noiseVar / N_TS`. -/
theorem integral_normSq_timeAvg_of_uncorrelated {Ω : Type*} [MeasureTheory.MeasureSpace Ω]
    {N_TS : ℕ} (hN : 0 < N_TS) (z : Fin N_TS → Ω → ℂ) (noiseVar : ℝ)
    (hz : ∀ t : Fin N_TS, MeasureTheory.MemLp (z t) 2)
    (horth : ∀ t₁ t₂ : Fin N_TS, t₁ ≠ t₂ → ∫ ω, z t₁ ω * star (z t₂ ω) = 0)
    (hvar : ∀ t : Fin N_TS, ∫ ω, ‖z t ω‖ ^ 2 = noiseVar) :
    ∫ ω, ‖(N_TS : ℂ)⁻¹ * ∑ t : Fin N_TS, z t ω‖ ^ 2 = noiseVar / (N_TS : ℝ) := by
  have hint : ∀ t₁ t₂ : Fin N_TS, MeasureTheory.Integrable (fun ω ↦ z t₁ ω * star (z t₂ ω)) :=
    fun t₁ t₂ ↦ (hz t₁).integrable_mul (hz t₂).star
  have hpoint : ∀ ω, ‖(N_TS : ℂ)⁻¹ * ∑ t : Fin N_TS, z t ω‖ ^ 2 =
      (N_TS : ℝ)⁻¹ ^ 2 * ∑ t₁ : Fin N_TS, ∑ t₂ : Fin N_TS, (z t₁ ω * star (z t₂ ω)).re := by
    intro ω
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow,
      ← complex_mul_star_re (∑ t : Fin N_TS, z t ω), star_sum, Finset.sum_mul,
      Finset.sum_congr rfl fun t₁ _ ↦ Finset.mul_sum _ _ _, Complex.re_sum]
    congr 1; exact Finset.sum_congr rfl fun t₁ _ ↦ Complex.re_sum _ _
  simp_rw [hpoint, MeasureTheory.integral_const_mul]
  have hint_sum : ∀ f : Fin N_TS → Ω → ℝ, (∀ t, MeasureTheory.Integrable (f t)) →
      ∫ ω, ∑ t : Fin N_TS, f t ω = ∑ t : Fin N_TS, ∫ ω, f t ω :=
    fun f hf ↦ MeasureTheory.integral_finsetSum Finset.univ fun t _ ↦ hf t
  have hre : ∀ f : Ω → ℂ, MeasureTheory.Integrable f → ∫ ω, (f ω).re = (∫ ω, f ω).re :=
    fun f hf ↦ by simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hf
  rw [hint_sum (fun t₁ ω ↦ ∑ t₂ : Fin N_TS, (z t₁ ω * star (z t₂ ω)).re)
    fun t₁ ↦ MeasureTheory.integrable_finsetSum Finset.univ fun t₂ _ ↦ (hint t₁ t₂).re]
  have houter : ∀ t₁ : Fin N_TS,
      ∫ ω, ∑ t₂ : Fin N_TS, (z t₁ ω * star (z t₂ ω)).re = noiseVar := by
    intro t₁
    rw [hint_sum (fun t₂ ω ↦ (z t₁ ω * star (z t₂ ω)).re) fun t₂ ↦ (hint t₁ t₂).re,
      Finset.sum_eq_single t₁]
    · simp_rw [complex_mul_star_re]; exact hvar t₁
    · intro t₂ _ hne; rw [hre _ (hint t₁ t₂), horth t₁ t₂ hne.symm, Complex.zero_re]
    · intro hmem; exact absurd (Finset.mem_univ t₁) hmem
  simp_rw [houter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N_TS : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; field_simp

/-- Probabilistic effective SNR under `N_TS`-slot time averaging equals `N_TS` times the
single-slot probabilistic effective SNR for pairwise uncorrelated slot noise. -/
theorem probEffectiveSNR_timeAvg_eq {Ω : Type*} [MeasureTheory.MeasureSpace Ω] (p : SatelliteLink)
    {N_TS : ℕ} (hN : 0 < N_TS) (g_rv x_rv : Ω → ℂ)
    (z_slots : Fin N_TS → Fin p.L → Ω → ℂ) (ℓ : Fin p.L) (noiseVar : ℝ)
    (hz : ∀ t : Fin N_TS, MeasureTheory.MemLp (z_slots t ℓ) 2)
    (horth : ∀ t₁ t₂ : Fin N_TS, t₁ ≠ t₂ → ∫ ω, z_slots t₁ ℓ ω * star (z_slots t₂ ℓ ω) = 0)
    (hvar : ∀ t : Fin N_TS, ∫ ω, ‖z_slots t ℓ ω‖ ^ 2 = noiseVar) :
    probEffectiveSNR p g_rv x_rv
        (∫ ω, ‖timeAvgSignal N_TS p.L (fun t ℓ' ↦ z_slots t ℓ' ω) ℓ‖ ^ 2) =
      (N_TS : ℝ) * probEffectiveSNR p g_rv x_rv noiseVar := by
  simp_rw [timeAvgSignal_apply]
  rw [integral_normSq_timeAvg_of_uncorrelated hN (fun t ↦ z_slots t ℓ) noiseVar hz horth hvar,
    probEffectiveSNR_eq_effectiveSNR, ← timeAvgEffectiveSNR_def, timeAvgEffectiveSNR_eq_mul,
    probEffectiveSNR_eq_effectiveSNR]

/-! ### 4. Benchmark Simulation Parameters and Proposition 1 Numerical Enclosures -/

/-- Benchmark spatial-smoothing window size `M = 32` for `simLink`. -/
def simWindowSize : ℕ := 32

/-- Definitional unfolding of `simWindowSize`. -/
theorem simWindowSize_def : simWindowSize = 32 := rfl

/-- Evaluation of `simWindowSize` as `32`. -/
@[simp] theorem simWindowSize_eq : simWindowSize = 32 := rfl

/-- Admissibility of the spatial-smoothing window size `M = 32` relative to `L = 64`. -/
theorem simLink_smoothing_admissible :
    1 ≤ simWindowSize ∧ simWindowSize < simLink.L := by decide

private lemma simLink_worst_case_phase_bounds :
    let x := (Real.pi * dopplerCoeff simLink / simLink.f_c) * Real.cos simLink.beta ^ 2
    (3.14 : ℝ) * (16175969 / 687100000000 : ℝ) * (3151 / 3200 : ℝ) ^ 2 < x ∧
      x < (3.15 : ℝ) * (16175969 / 687100000000 : ℝ) := by
  intro x
  have hpi_gt := Real.pi_gt_d2; have hpi_lt := Real.pi_lt_d2; have hpi_pos := Real.pi_pos
  have hcos_lo : (3151 / 3200 : ℝ) ≤ Real.cos simLink.beta := by
    have h1 : 1 - simLink.beta ^ 2 / 2 ≤ Real.cos simLink.beta := Real.one_sub_sq_div_two_le_cos
    have hbeta_pos : 0 < simLink.beta := by rw [simLink_beta]; positivity
    have hbeta_lt : simLink.beta < 7 / 40 := by rw [simLink_beta]; linarith
    nlinarith
  have hx_eq : x = Real.pi * (16175969 / 687100000000 : ℝ) * Real.cos simLink.beta ^ 2 := by
    change (Real.pi * dopplerCoeff simLink / simLink.f_c) * Real.cos simLink.beta ^ 2 = _
    rw [show Real.pi * dopplerCoeff simLink / simLink.f_c =
        Real.pi * (dopplerCoeff simLink / simLink.f_c) by ring, simLink_dopplerCoeff_div_fc]
  rw [hx_eq]
  have hpos : 0 ≤ Real.pi * (16175969 / 687100000000 : ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hcos_lo 2) hpos
  have h1 := mul_le_mul_of_nonneg_left (Real.cos_sq_le_one simLink.beta) hpos
  refine ⟨?_, ?_⟩ <;> nlinarith

/-- Tight two-sided numerical enclosure `bfGainLossApprox simLink (π / 2 - β) ∈
(1.1 × 10⁻⁴, 1.25 × 10⁻⁴)` for the worst-case rainbow beamforming gain-loss approximation. -/
theorem simLink_worst_case_bfGainLossApprox_mem_Ioo :
    11 / 100000 < bfGainLossApprox simLink (Real.pi / 2 - simLink.beta) ∧
      bfGainLossApprox simLink (Real.pi / 2 - simLink.beta) < 125 / 1000000 := by
  rw [bfGainLossApprox_eq, Real.sin_pi_div_two_sub, simLink_N]
  push_cast
  obtain ⟨hx_lo, hx_hi⟩ := simLink_worst_case_phase_bounds
  have hx_pos : 0 < (Real.pi * dopplerCoeff simLink / simLink.f_c) *
      Real.cos simLink.beta ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · nlinarith [show (11 / 100000 : ℝ) < (64 : ℝ) ^ 3 / 12 *
      ((3.14 : ℝ) * (16175969 / 687100000000 : ℝ) * (3151 / 3200 : ℝ) ^ 2) ^ 2 by norm_num]
  · nlinarith [show (64 : ℝ) ^ 3 / 12 *
      ((3.15 : ℝ) * (16175969 / 687100000000 : ℝ)) ^ 2 < 125 / 1000000 by norm_num]

/-- Tight two-sided numerical enclosure `bfGainLoss simLink (π / 2 - β) ∈
(1.1 × 10⁻⁴, 1.25 × 10⁻⁴)` for the exact worst-case rainbow beamforming gain loss. -/
theorem simLink_worst_case_bfGainLoss_mem_Ioo :
    11 / 100000 < bfGainLoss simLink (Real.pi / 2 - simLink.beta) ∧
      bfGainLoss simLink (Real.pi / 2 - simLink.beta) < 125 / 1000000 := by
  refine ⟨?_, lt_of_le_of_lt (bfGainLoss_le_approx simLink _)
    simLink_worst_case_bfGainLossApprox_mem_Ioo.2⟩
  rw [bfGainLoss_eq_phaseGainLoss, Real.sin_pi_div_two_sub]
  set x : ℝ := (Real.pi * dopplerCoeff simLink / simLink.f_c) * Real.cos simLink.beta ^ 2
  have hlow := Fourier.quadratic_sub_quartic_le_phaseGainLoss simLink.N_pos x
  rw [simLink_N] at hlow ⊢
  push_cast at hlow
  obtain ⟨hx_lo, hx_hi⟩ := simLink_worst_case_phase_bounds
  have hx_pos : 0 < x := by positivity
  have hx2_lo : ((3.14 : ℝ) * (16175969 / 687100000000 : ℝ) *
      (3151 / 3200 : ℝ) ^ 2) ^ 2 < x ^ 2 := by nlinarith
  have hx4_hi : x ^ 4 < ((3.15 : ℝ) * (16175969 / 687100000000 : ℝ)) ^ 4 := by
    nlinarith [show x ^ 2 < ((3.15 : ℝ) * (16175969 / 687100000000 : ℝ)) ^ 2 by nlinarith]
  linarith [show (11 / 100000 : ℝ) <
      (64 : ℝ) * ((64 : ℝ) ^ 2 - 1) / 12 *
          ((3.14 : ℝ) * (16175969 / 687100000000 : ℝ) * (3151 / 3200 : ℝ) ^ 2) ^ 2 -
        (64 : ℝ) * ((64 : ℝ) ^ 2 - 1) * (2 * (64 : ℝ) ^ 2 - 3) / 720 *
          ((3.15 : ℝ) * (16175969 / 687100000000 : ℝ)) ^ 4 by norm_num]

end

end Papers.arxiv_2512_22828

end

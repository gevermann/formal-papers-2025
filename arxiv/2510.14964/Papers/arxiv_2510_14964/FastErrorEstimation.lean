module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Reynolds, Sylvia Amihere, Dashon
   Mitchell, Vu Thai Luan, "Efficient and Flexible Multirate Temporal Adaptivity",
   arXiv:2510.14964v2, https://arxiv.org/abs/2510.14964v2. Original paper copyright (c) 2025-2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.RichardsonExtrapolation
public import PaperLib.NumericalAnalysis.TimeIntegration.VariableStep
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Order.OrderClosed

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Algebra.Order.Field

/-!
# Fast Temporal Error Estimation for Multirate Time Integration

Formalization of Section 4 (*Fast Temporal Error Estimation*) of Reynolds, Amihere, Mitchell, and
Luan, *Efficient and Flexible Multirate Temporal Adaptivity* (`arXiv:2510.14964v2`).

## Main declarations

- Substep accumulation estimators (`Papers.arxiv_2510_14964`):
  - `additiveFastError`, `additiveFastError_def`, `additiveFastError_apply`,
    `additiveFastErrorWRMS`, `additiveFastErrorWRMS_def`, `additiveFastErrorWRMS_apply`.
  - `maximumFastError`, `maximumFastError_def`, `maximumFastError_zero`,
    `maximumFastError_of_pos`, `maximumFastErrorWRMS`, `maximumFastErrorWRMS_def`,
    `maximumFastErrorWRMS_zero`, `maximumFastErrorWRMS_of_pos`.
  - `averageFastError`, `averageFastError_def`, `averageFastError_apply`,
    `averageFastErrorTotal`, `averageFastErrorTotal_def`, `averageFastErrorTotal_apply`,
    `averageFastErrorWRMS`, `averageFastErrorTotalWRMS`.
  - Nonnegativity, exact ordering chain
    `averageFastError_le_maximumFastError_le_additiveFastError`, equal-error and equal-step
    specializations (`averageFastError_eq_maximumFastError_of_const`), tolerance-factor scaling
    bounds (`additiveFastError_le_mul_tolfac`, `maximumFastError_le_tolfac`,
    `averageFastError_le_tolfac`), and strict separation witness
    `fastError_finTwo_strict_separation_witness`.
- Richardson double-step fast error estimator (`Papers.arxiv_2510_14964`):
  - `doubleStepStageError`, `doubleStepStageErrorWRMS`, `doubleStepFastError`,
    `doubleStepFastErrorWRMS`.
  - Nonnegativity, stagewise domination (`doubleStepStageError_le_doubleStepFastError`),
    dyadic `k = 2` formula (`doubleStepStageError_two`), exact leading-term identity
    (`doubleStepStageError_exact_leading`), quantitative perturbed bound
    (`abs_doubleStepStageError_sub_norm_le`), asymptotic recovery as `h → 0+`
    (`tendsto_doubleStepStageError_div_norm` and `tendsto_doubleStepFastError_div_sup`),
    scalar dyadic bridge with `NumericalAnalysis.richardsonCombine`
    (`doubleStepStageError_two_one_eq_richardsonCombine`), and concrete `Fin 2 → ℝ` witnesses
    (`doubleStepFastError_finTwo_witness`).

## Source correspondence

- Section 4 (`main.tex`, lines 421–454):
  - Additive accumulation: `additiveFastError`, `additiveFastErrorWRMS`.
  - Maximum accumulation: `maximumFastError`, `maximumFastErrorWRMS`.
  - Average accumulation: `averageFastError`, `averageFastErrorTotal`,
    `averageFastErrorWRMS`, `averageFastErrorTotalWRMS`.
  - Richardson double-step accumulation: `doubleStepStageError`, `doubleStepStageErrorWRMS`,
    `doubleStepFastError`, `doubleStepFastErrorWRMS`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2510_14964

open Asymptotics Filter Finset NumericalAnalysis
open scoped Topology

/-! ### Adaptive Substep Accumulation Estimators -/

section SubstepAccumulation

/-- Additive fast error accumulator across `M` fast substeps:
`(reltolF / reltolS) * ∑ m, eNorm m`. -/
def additiveFastError (reltolF reltolS : ℝ) {M : ℕ} (eNorm : Fin M → ℝ) : ℝ :=
  (reltolF / reltolS) * ∑ m : Fin M, eNorm m

/-- Definitional unfolding of `additiveFastError`. -/
lemma additiveFastError_def (reltolF reltolS : ℝ) (M : ℕ) :
    additiveFastError reltolF reltolS (M := M) =
      fun eNorm ↦ (reltolF / reltolS) * ∑ m : Fin M, eNorm m := rfl

/-- Evaluation formula for `additiveFastError`. -/
@[simp, grind =]
lemma additiveFastError_apply (reltolF reltolS : ℝ) {M : ℕ} (eNorm : Fin M → ℝ) :
    additiveFastError reltolF reltolS eNorm = (reltolF / reltolS) * ∑ m : Fin M, eNorm m := rfl

/-- When `M = 0`, `additiveFastError` vanishes. -/
lemma additiveFastError_zero (reltolF reltolS : ℝ) (eNorm : Fin 0 → ℝ) :
    additiveFastError reltolF reltolS eNorm = 0 := by
  simp

/-- Additive fast error accumulator evaluated on component vectors using
`NumericalAnalysis.wrmsNorm` at each substep `m` with weight vector `w m`. -/
def additiveFastErrorWRMS (reltolF reltolS : ℝ) {M N : ℕ} (w e : Fin M → Fin N → ℝ) : ℝ :=
  additiveFastError reltolF reltolS (fun m ↦ wrmsNorm (w m) (e m))

/-- Definitional unfolding of `additiveFastErrorWRMS` into `additiveFastError`. -/
lemma additiveFastErrorWRMS_def (reltolF reltolS : ℝ) {M N : ℕ}
    (w e : Fin M → Fin N → ℝ) :
    additiveFastErrorWRMS reltolF reltolS w e =
      additiveFastError reltolF reltolS (fun m ↦ wrmsNorm (w m) (e m)) := rfl

/-- Evaluation formula for `additiveFastErrorWRMS`. -/
@[simp, grind =]
lemma additiveFastErrorWRMS_apply (reltolF reltolS : ℝ) {M N : ℕ}
    (w e : Fin M → Fin N → ℝ) :
    additiveFastErrorWRMS reltolF reltolS w e =
      (reltolF / reltolS) * ∑ m : Fin M, wrmsNorm (w m) (e m) := rfl

/-- When `M = 0`, `additiveFastErrorWRMS` vanishes. -/
lemma additiveFastErrorWRMS_zero (reltolF reltolS : ℝ) {N : ℕ}
    (w e : Fin 0 → Fin N → ℝ) :
    additiveFastErrorWRMS reltolF reltolS w e = 0 := by
  simp

/-- Maximum fast error accumulator across `M` fast substeps:
`(reltolF / reltolS) * max_{m} eNorm m` for `0 < M`, and `0` when `M = 0`. -/
def maximumFastError (reltolF reltolS : ℝ) {M : ℕ} (eNorm : Fin M → ℝ) : ℝ :=
  if hM : 0 < M then
    (reltolF / reltolS) * Finset.sup' Finset.univ ⟨⟨0, hM⟩, Finset.mem_univ _⟩ eNorm
  else 0

/-- Definitional unfolding of `maximumFastError`. -/
lemma maximumFastError_def (reltolF reltolS : ℝ) {M : ℕ} (eNorm : Fin M → ℝ) :
    maximumFastError reltolF reltolS eNorm =
      if hM : 0 < M then
        (reltolF / reltolS) * Finset.sup' Finset.univ ⟨⟨0, hM⟩, Finset.mem_univ _⟩ eNorm
      else 0 := rfl

/-- When `M = 0`, `maximumFastError` vanishes. -/
@[simp, grind =]
lemma maximumFastError_zero (reltolF reltolS : ℝ) (eNorm : Fin 0 → ℝ) :
    maximumFastError reltolF reltolS eNorm = 0 := by
  simp [maximumFastError_def]

/-- Evaluation formula for `maximumFastError` when `0 < M`. -/
lemma maximumFastError_of_pos (reltolF reltolS : ℝ) {M : ℕ} (hM : 0 < M)
    (eNorm : Fin M → ℝ) :
    maximumFastError reltolF reltolS eNorm =
      (reltolF / reltolS) * Finset.sup' Finset.univ ⟨⟨0, hM⟩, Finset.mem_univ _⟩ eNorm := by
  simp [maximumFastError_def, hM]

/-- Maximum fast error accumulator evaluated on component vectors using `NumericalAnalysis.wrmsNorm`
at each substep `m` with weight vector `w m`. -/
def maximumFastErrorWRMS (reltolF reltolS : ℝ) {M N : ℕ} (w e : Fin M → Fin N → ℝ) : ℝ :=
  maximumFastError reltolF reltolS (fun m ↦ wrmsNorm (w m) (e m))

/-- Definitional unfolding of `maximumFastErrorWRMS` into `maximumFastError`. -/
lemma maximumFastErrorWRMS_def (reltolF reltolS : ℝ) {M N : ℕ} (w e : Fin M → Fin N → ℝ) :
    maximumFastErrorWRMS reltolF reltolS w e =
      maximumFastError reltolF reltolS (fun m ↦ wrmsNorm (w m) (e m)) := rfl

/-- When `M = 0`, `maximumFastErrorWRMS` vanishes. -/
@[simp, grind =]
lemma maximumFastErrorWRMS_zero (reltolF reltolS : ℝ) {N : ℕ} (w e : Fin 0 → Fin N → ℝ) :
    maximumFastErrorWRMS reltolF reltolS w e = 0 := by
  simp [maximumFastErrorWRMS_def]

/-- Evaluation formula for `maximumFastErrorWRMS` when `0 < M`. -/
lemma maximumFastErrorWRMS_of_pos (reltolF reltolS : ℝ) {M N : ℕ} (hM : 0 < M)
    (w e : Fin M → Fin N → ℝ) :
    maximumFastErrorWRMS reltolF reltolS w e =
      (reltolF / reltolS) *
        Finset.sup' Finset.univ ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun m ↦ wrmsNorm (w m) (e m)) := by
  rw [maximumFastErrorWRMS_def, maximumFastError_of_pos _ _ hM]

/-- Step-weighted average fast error accumulator across `M` fast substeps with substep sizes `h m`
and elapsed time `T_M`: `(reltolF / reltolS) * ∑ m, (h m / T_M) * eNorm m`. -/
def averageFastError (reltolF reltolS : ℝ) {M : ℕ} (h eNorm : Fin M → ℝ) (T_M : ℝ) : ℝ :=
  (reltolF / reltolS) * ∑ m : Fin M, (h m / T_M) * eNorm m

/-- Definitional unfolding of `averageFastError`. -/
lemma averageFastError_def (reltolF reltolS : ℝ) {M : ℕ} (h eNorm : Fin M → ℝ) :
    averageFastError reltolF reltolS h eNorm =
      fun T_M ↦ (reltolF / reltolS) * ∑ m : Fin M, (h m / T_M) * eNorm m := rfl

/-- Evaluation formula for `averageFastError`. -/
@[simp, grind =]
lemma averageFastError_apply (reltolF reltolS : ℝ) {M : ℕ} (h eNorm : Fin M → ℝ)
    (T_M : ℝ) :
    averageFastError reltolF reltolS h eNorm T_M =
      (reltolF / reltolS) * ∑ m : Fin M, (h m / T_M) * eNorm m := rfl

/-- When `M = 0`, `averageFastError` vanishes. -/
lemma averageFastError_zero (reltolF reltolS : ℝ) (h eNorm : Fin 0 → ℝ) (T_M : ℝ) :
    averageFastError reltolF reltolS h eNorm T_M = 0 := by
  simp

/-- Step-weighted average fast error accumulator using total elapsed time `T_M = ∑ m, h m`. -/
def averageFastErrorTotal (reltolF reltolS : ℝ) {M : ℕ} (h eNorm : Fin M → ℝ) : ℝ :=
  averageFastError reltolF reltolS h eNorm (∑ m : Fin M, h m)

/-- Definitional unfolding of `averageFastErrorTotal` into `averageFastError`. -/
lemma averageFastErrorTotal_def (reltolF reltolS : ℝ) {M : ℕ} (h eNorm : Fin M → ℝ) :
    averageFastErrorTotal reltolF reltolS h eNorm =
      averageFastError reltolF reltolS h eNorm (∑ m : Fin M, h m) := rfl

/-- Evaluation formula for `averageFastErrorTotal`. -/
lemma averageFastErrorTotal_apply (reltolF reltolS : ℝ) {M : ℕ} (h eNorm : Fin M → ℝ) :
    averageFastErrorTotal reltolF reltolS h eNorm =
      (reltolF / reltolS) * ∑ m : Fin M, (h m / ∑ k : Fin M, h k) * eNorm m := rfl

/-- Step-weighted average fast error accumulator evaluated on component vectors using
`NumericalAnalysis.wrmsNorm` at each substep `m` with weight vector `w m`. -/
def averageFastErrorWRMS (reltolF reltolS : ℝ) {M N : ℕ} (h : Fin M → ℝ)
    (w e : Fin M → Fin N → ℝ) (T_M : ℝ) : ℝ :=
  averageFastError reltolF reltolS h (fun m ↦ wrmsNorm (w m) (e m)) T_M

/-- Definitional unfolding of `averageFastErrorWRMS` into `averageFastError`. -/
lemma averageFastErrorWRMS_def (reltolF reltolS : ℝ) {M N : ℕ} (h : Fin M → ℝ)
    (w e : Fin M → Fin N → ℝ) :
    averageFastErrorWRMS reltolF reltolS h w e =
      fun T_M ↦ averageFastError reltolF reltolS h (fun m ↦ wrmsNorm (w m) (e m)) T_M := rfl

/-- Evaluation formula for `averageFastErrorWRMS`. -/
@[simp, grind =]
lemma averageFastErrorWRMS_apply (reltolF reltolS : ℝ) {M N : ℕ} (h : Fin M → ℝ)
    (w e : Fin M → Fin N → ℝ) (T_M : ℝ) :
    averageFastErrorWRMS reltolF reltolS h w e T_M =
      (reltolF / reltolS) * ∑ m : Fin M, (h m / T_M) * wrmsNorm (w m) (e m) := rfl

/-- Step-weighted average fast error accumulator with `T_M = ∑ m, h m` evaluated using
`NumericalAnalysis.wrmsNorm`. -/
def averageFastErrorTotalWRMS (reltolF reltolS : ℝ) {M N : ℕ} (h : Fin M → ℝ)
    (w e : Fin M → Fin N → ℝ) : ℝ :=
  averageFastErrorTotal reltolF reltolS h (fun m ↦ wrmsNorm (w m) (e m))

/-- Definitional unfolding of `averageFastErrorTotalWRMS` into `averageFastErrorTotal`. -/
lemma averageFastErrorTotalWRMS_def (reltolF reltolS : ℝ) {M N : ℕ} (h : Fin M → ℝ)
    (w e : Fin M → Fin N → ℝ) :
    averageFastErrorTotalWRMS reltolF reltolS h w e =
      averageFastErrorTotal reltolF reltolS h (fun m ↦ wrmsNorm (w m) (e m)) := rfl

/-! #### Nonnegativity, Exact Ordering Chain, and Specializations -/

/-- Nonnegativity of `additiveFastError` under nonnegative tolerances and substep norms. -/
theorem additiveFastError_nonneg {reltolF reltolS : ℝ} {M : ℕ} {eNorm : Fin M → ℝ}
    (hF : 0 ≤ reltolF) (hS : 0 ≤ reltolS) (he : ∀ m : Fin M, 0 ≤ eNorm m) :
    0 ≤ additiveFastError reltolF reltolS eNorm :=
  mul_nonneg (div_nonneg hF hS) (Finset.sum_nonneg fun m _ ↦ he m)

/-- Nonnegativity of `additiveFastErrorWRMS` under nonnegative tolerances. -/
theorem additiveFastErrorWRMS_nonneg {reltolF reltolS : ℝ} {M N : ℕ}
    (w e : Fin M → Fin N → ℝ) (hF : 0 ≤ reltolF) (hS : 0 ≤ reltolS) :
    0 ≤ additiveFastErrorWRMS reltolF reltolS w e :=
  additiveFastError_nonneg hF hS fun m ↦ wrmsNorm_nonneg (w m) (e m)

/-- Nonnegativity of `maximumFastError` under nonnegative tolerances and substep norms. -/
theorem maximumFastError_nonneg {reltolF reltolS : ℝ} {M : ℕ} {eNorm : Fin M → ℝ}
    (hF : 0 ≤ reltolF) (hS : 0 ≤ reltolS) (he : ∀ m : Fin M, 0 ≤ eNorm m) :
    0 ≤ maximumFastError reltolF reltolS eNorm := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · rw [maximumFastError_of_pos _ _ hM]
    refine mul_nonneg (div_nonneg hF hS) ?_
    exact (he ⟨0, hM⟩).trans (Finset.le_sup' eNorm (Finset.mem_univ ⟨0, hM⟩))

/-- Nonnegativity of `maximumFastErrorWRMS` under nonnegative tolerances. -/
theorem maximumFastErrorWRMS_nonneg {reltolF reltolS : ℝ} {M N : ℕ}
    (w e : Fin M → Fin N → ℝ) (hF : 0 ≤ reltolF) (hS : 0 ≤ reltolS) :
    0 ≤ maximumFastErrorWRMS reltolF reltolS w e :=
  maximumFastError_nonneg hF hS fun m ↦ wrmsNorm_nonneg (w m) (e m)

/-- Nonnegativity of `averageFastError` under nonnegative tolerances, substep sizes, elapsed time,
and substep norms. -/
theorem averageFastError_nonneg {reltolF reltolS : ℝ} {M : ℕ} {h eNorm : Fin M → ℝ} {T_M : ℝ}
    (hF : 0 ≤ reltolF) (hS : 0 ≤ reltolS) (hh : ∀ m : Fin M, 0 ≤ h m)
    (he : ∀ m : Fin M, 0 ≤ eNorm m) (hT : 0 ≤ T_M) :
    0 ≤ averageFastError reltolF reltolS h eNorm T_M :=
  mul_nonneg (div_nonneg hF hS)
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (div_nonneg (hh m) hT) (he m))

/-- Nonnegativity of `averageFastErrorTotal` under nonnegative tolerances, substep sizes, and
substep norms. -/
theorem averageFastErrorTotal_nonneg {reltolF reltolS : ℝ} {M : ℕ} {h eNorm : Fin M → ℝ}
    (hF : 0 ≤ reltolF) (hS : 0 ≤ reltolS) (hh : ∀ m : Fin M, 0 ≤ h m)
    (he : ∀ m : Fin M, 0 ≤ eNorm m) :
    0 ≤ averageFastErrorTotal reltolF reltolS h eNorm :=
  averageFastError_nonneg hF hS hh he (Finset.sum_nonneg fun m _ ↦ hh m)

/-- Nonnegativity of `averageFastErrorWRMS` under nonnegative tolerances, substep sizes, and elapsed
time. -/
theorem averageFastErrorWRMS_nonneg {reltolF reltolS : ℝ} {M N : ℕ} {h : Fin M → ℝ}
    (w e : Fin M → Fin N → ℝ) {T_M : ℝ} (hF : 0 ≤ reltolF) (hS : 0 ≤ reltolS)
    (hh : ∀ m : Fin M, 0 ≤ h m) (hT : 0 ≤ T_M) :
    0 ≤ averageFastErrorWRMS reltolF reltolS h w e T_M :=
  averageFastError_nonneg hF hS hh (fun m ↦ wrmsNorm_nonneg (w m) (e m)) hT

/-- Nonnegativity of `averageFastErrorTotalWRMS` under nonnegative tolerances and substep sizes. -/
theorem averageFastErrorTotalWRMS_nonneg {reltolF reltolS : ℝ} {M N : ℕ} {h : Fin M → ℝ}
    (w e : Fin M → Fin N → ℝ) (hF : 0 ≤ reltolF) (hS : 0 ≤ reltolS)
    (hh : ∀ m : Fin M, 0 ≤ h m) :
    0 ≤ averageFastErrorTotalWRMS reltolF reltolS h w e :=
  averageFastErrorTotal_nonneg hF hS hh (fun m ↦ wrmsNorm_nonneg (w m) (e m))

private lemma pos_of_sum_ne_zero {M : ℕ} {h : Fin M → ℝ} {T_M : ℝ}
    (hT_eq : T_M = ∑ m : Fin M, h m) (hT_ne : T_M ≠ 0) : 0 < M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hzero : ∑ m : Fin 0, h m = 0 := Finset.sum_eq_zero fun m _ ↦ Fin.elim0 m
    rw [hzero] at hT_eq
    exact absurd hT_eq hT_ne
  · exact hM

/-- The average fast error estimator is bounded above by the maximum fast error estimator whenever
`0 ≤ reltolF`, `0 < reltolS`, `0 ≤ h m` for every substep `m`, and `T_M = ∑ m, h m > 0`. -/
theorem averageFastError_le_maximumFastError {reltolF reltolS : ℝ} {M : ℕ}
    {h eNorm : Fin M → ℝ} {T_M : ℝ} (hF : 0 ≤ reltolF) (hS : 0 < reltolS)
    (hh : ∀ m : Fin M, 0 ≤ h m) (hT_eq : T_M = ∑ m : Fin M, h m) (hT_pos : 0 < T_M) :
    averageFastError reltolF reltolS h eNorm T_M ≤
      maximumFastError reltolF reltolS eNorm := by
  have hM : 0 < M := pos_of_sum_ne_zero hT_eq hT_pos.ne'
  let S : ℝ := Finset.sup' Finset.univ ⟨⟨0, hM⟩, Finset.mem_univ _⟩ eNorm
  have hsum_le : ∑ m : Fin M, (h m / T_M) * eNorm m ≤ S := by
    calc
      ∑ m : Fin M, (h m / T_M) * eNorm m
          ≤ ∑ m : Fin M, (h m / T_M) * S := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (Finset.le_sup' eNorm (Finset.mem_univ m)) (div_nonneg (hh m) hT_pos.le)
      _ = ((∑ m : Fin M, h m) / T_M) * S := by
            rw [← Finset.sum_mul, ← Finset.sum_div]
      _ = S := by rw [← hT_eq, div_self hT_pos.ne', one_mul]
  rw [averageFastError_apply, maximumFastError_of_pos _ _ hM]
  exact mul_le_mul_of_nonneg_left hsum_le (div_nonneg hF hS.le)

/-- The maximum fast error estimator is bounded above by the additive fast error estimator whenever
`0 ≤ reltolF`, `0 < reltolS`, and `0 ≤ eNorm m` for every substep `m`. -/
theorem maximumFastError_le_additiveFastError {reltolF reltolS : ℝ} {M : ℕ}
    {eNorm : Fin M → ℝ} (hF : 0 ≤ reltolF) (hS : 0 < reltolS)
    (he : ∀ m : Fin M, 0 ≤ eNorm m) :
    maximumFastError reltolF reltolS eNorm ≤ additiveFastError reltolF reltolS eNorm := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · rw [maximumFastError_of_pos _ _ hM, additiveFastError_apply]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hF hS.le)
    refine Finset.sup'_le _ _ fun m _ ↦ ?_
    exact Finset.single_le_sum (fun k _ ↦ he k) (Finset.mem_univ m)

/-- Exact ordering chain `average ≤ maximum ≤ additive` for the three substep accumulators when
`0 ≤ reltolF`, `0 < reltolS`, `0 ≤ eNorm m`, `0 ≤ h m`, and `T_M = ∑ m, h m > 0`. -/
theorem averageFastError_le_maximumFastError_le_additiveFastError {reltolF reltolS : ℝ} {M : ℕ}
    {h eNorm : Fin M → ℝ} {T_M : ℝ} (hF : 0 ≤ reltolF) (hS : 0 < reltolS)
    (hh : ∀ m : Fin M, 0 ≤ h m) (he : ∀ m : Fin M, 0 ≤ eNorm m)
    (hT_eq : T_M = ∑ m : Fin M, h m) (hT_pos : 0 < T_M) :
    averageFastError reltolF reltolS h eNorm T_M ≤
        maximumFastError reltolF reltolS eNorm ∧
      maximumFastError reltolF reltolS eNorm ≤
        additiveFastError reltolF reltolS eNorm :=
  ⟨averageFastError_le_maximumFastError hF hS hh hT_eq hT_pos,
    maximumFastError_le_additiveFastError hF hS he⟩

/-- Transitive bound `averageFastError ≤ additiveFastError` under the chain assumptions. -/
theorem averageFastError_le_additiveFastError {reltolF reltolS : ℝ} {M : ℕ}
    {h eNorm : Fin M → ℝ} {T_M : ℝ} (hF : 0 ≤ reltolF) (hS : 0 < reltolS)
    (hh : ∀ m : Fin M, 0 ≤ h m) (he : ∀ m : Fin M, 0 ≤ eNorm m)
    (hT_eq : T_M = ∑ m : Fin M, h m) (hT_pos : 0 < T_M) :
    averageFastError reltolF reltolS h eNorm T_M ≤
      additiveFastError reltolF reltolS eNorm :=
  (averageFastError_le_maximumFastError hF hS hh hT_eq hT_pos).trans
    (maximumFastError_le_additiveFastError hF hS he)

/-- Exact ordering chain for `averageFastErrorTotal`, `maximumFastError`, and `additiveFastError`
when `0 < ∑ m, h m`. -/
theorem averageFastErrorTotal_le_maximumFastError_le_additiveFastError {reltolF reltolS : ℝ}
    {M : ℕ} {h eNorm : Fin M → ℝ} (hF : 0 ≤ reltolF) (hS : 0 < reltolS)
    (hh : ∀ m : Fin M, 0 ≤ h m) (he : ∀ m : Fin M, 0 ≤ eNorm m)
    (hT_pos : 0 < ∑ m : Fin M, h m) :
    averageFastErrorTotal reltolF reltolS h eNorm ≤
        maximumFastError reltolF reltolS eNorm ∧
      maximumFastError reltolF reltolS eNorm ≤
        additiveFastError reltolF reltolS eNorm :=
  averageFastError_le_maximumFastError_le_additiveFastError hF hS hh he rfl hT_pos

/-- Exact ordering chain for the WRMS-norm substep accumulators. -/
theorem averageFastErrorWRMS_le_maximumFastErrorWRMS_le_additiveFastErrorWRMS
    {reltolF reltolS : ℝ} {M N : ℕ} {h : Fin M → ℝ} (w e : Fin M → Fin N → ℝ) {T_M : ℝ}
    (hF : 0 ≤ reltolF) (hS : 0 < reltolS) (hh : ∀ m : Fin M, 0 ≤ h m)
    (hT_eq : T_M = ∑ m : Fin M, h m) (hT_pos : 0 < T_M) :
    averageFastErrorWRMS reltolF reltolS h w e T_M ≤
        maximumFastErrorWRMS reltolF reltolS w e ∧
      maximumFastErrorWRMS reltolF reltolS w e ≤
        additiveFastErrorWRMS reltolF reltolS w e :=
  averageFastError_le_maximumFastError_le_additiveFastError
    hF hS hh (fun m ↦ wrmsNorm_nonneg (w m) (e m)) hT_eq hT_pos

/-- When every substep error norm equals `c` and `0 < M`, `maximumFastError` equals
`(reltolF / reltolS) * c`. -/
theorem maximumFastError_const {reltolF reltolS : ℝ} {M : ℕ} {eNorm : Fin M → ℝ} (hM : 0 < M)
    {c : ℝ} (he : ∀ m : Fin M, eNorm m = c) :
    maximumFastError reltolF reltolS eNorm = (reltolF / reltolS) * c := by
  rw [maximumFastError_of_pos _ _ hM]
  have hsup : Finset.sup' Finset.univ ⟨⟨0, hM⟩, Finset.mem_univ _⟩ eNorm = c := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun m _ ↦ (he m).le
    · exact (he ⟨0, hM⟩).symm.le.trans (Finset.le_sup' eNorm (Finset.mem_univ ⟨0, hM⟩))
  rw [hsup]

/-- When every substep error norm equals `c`, `T_M = ∑ m, h m`, and `T_M ≠ 0`, `averageFastError`
equals `(reltolF / reltolS) * c`. -/
theorem averageFastError_const {reltolF reltolS : ℝ} {M : ℕ} {h eNorm : Fin M → ℝ} {T_M c : ℝ}
    (hT_eq : T_M = ∑ m : Fin M, h m) (hT_ne : T_M ≠ 0) (he : ∀ m : Fin M, eNorm m = c) :
    averageFastError reltolF reltolS h eNorm T_M = (reltolF / reltolS) * c := by
  rw [averageFastError_apply]
  have hsum : ∑ m : Fin M, (h m / T_M) * eNorm m = c := by
    calc
      ∑ m : Fin M, (h m / T_M) * eNorm m
          = ∑ m : Fin M, (h m / T_M) * c := Finset.sum_congr rfl fun m _ ↦ by rw [he m]
      _ = ((∑ m : Fin M, h m) / T_M) * c := by rw [← Finset.sum_mul, ← Finset.sum_div]
      _ = c := by rw [← hT_eq, div_self hT_ne, one_mul]
  rw [hsum]

/-- When every substep error norm equals `c` and `T_M = ∑ m, h m > 0`, `averageFastError` and
`maximumFastError` coincide and both equal `(reltolF / reltolS) * c`. -/
theorem averageFastError_eq_maximumFastError_of_const {reltolF reltolS : ℝ} {M : ℕ}
    {h eNorm : Fin M → ℝ} {T_M c : ℝ} (hT_eq : T_M = ∑ m : Fin M, h m) (hT_pos : 0 < T_M)
    (he : ∀ m : Fin M, eNorm m = c) :
    averageFastError reltolF reltolS h eNorm T_M = (reltolF / reltolS) * c ∧
      maximumFastError reltolF reltolS eNorm = (reltolF / reltolS) * c :=
  ⟨averageFastError_const hT_eq hT_pos.ne' he,
    maximumFastError_const (pos_of_sum_ne_zero hT_eq hT_pos.ne') he⟩

/-- Equal-error specialization for `additiveFastError`: when `eNorm m = c` for all `m`,
`additiveFastError` equals `M * ((reltolF / reltolS) * c)`. -/
theorem additiveFastError_const (reltolF reltolS : ℝ) {M : ℕ} {eNorm : Fin M → ℝ} {c : ℝ}
    (he : ∀ m : Fin M, eNorm m = c) :
    additiveFastError reltolF reltolS eNorm = (M : ℝ) * ((reltolF / reltolS) * c) := by
  rw [additiveFastError_apply]
  have hsum : ∑ m : Fin M, eNorm m = (M : ℝ) * c := by
    simp [he]
  rw [hsum]; ring

/-- Equal-step specialization for `averageFastError`: when `h m = h₀` (`h₀ ≠ 0`) for all `m : Fin M`
with `0 < M` and `T_M = ∑ m, h m`, `averageFastError` equals the arithmetic mean
`additiveFastError / M`. -/
theorem averageFastError_const_step {reltolF reltolS : ℝ} {M : ℕ} (hM : 0 < M)
    {h eNorm : Fin M → ℝ} {T_M h₀ : ℝ} (hh : ∀ m : Fin M, h m = h₀) (hh₀ : h₀ ≠ 0)
    (hT_eq : T_M = ∑ m : Fin M, h m) :
    averageFastError reltolF reltolS h eNorm T_M =
      additiveFastError reltolF reltolS eNorm / M := by
  have hT_val : T_M = (M : ℝ) * h₀ := by
    rw [hT_eq]
    simp [hh]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [averageFastError_apply, additiveFastError_apply]
  have hsum : ∑ m : Fin M, (h m / T_M) * eNorm m = (∑ m : Fin M, eNorm m) / M := by
    calc
      ∑ m : Fin M, (h m / T_M) * eNorm m
          = ∑ m : Fin M, (h₀ / ((M : ℝ) * h₀)) * eNorm m :=
            Finset.sum_congr rfl fun m _ ↦ by rw [hh m, hT_val]
      _ = ∑ m : Fin M, (1 / (M : ℝ)) * eNorm m := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [div_mul_cancel_right₀ hh₀, one_div]
      _ = (∑ m : Fin M, eNorm m) / M := by
            rw [← Finset.mul_sum, one_div, mul_comm, div_eq_mul_inv]
  rw [hsum, mul_div_assoc]

/-! #### Tolerance-Factor Scaling and Strict Separation Witness -/

/-- When `reltolF = tolfac * reltolS` and `reltolS ≠ 0`, `additiveFastError` scales with
`tolfac`. -/
theorem additiveFastError_eq_of_tolfac {reltolF reltolS tolfac : ℝ} {M : ℕ}
    (eNorm : Fin M → ℝ) (htol : reltolF = tolfac * reltolS) (hS : reltolS ≠ 0) :
    additiveFastError reltolF reltolS eNorm = tolfac * ∑ m : Fin M, eNorm m := by
  rw [additiveFastError_apply, htol, mul_div_cancel_right₀ tolfac hS]

/-- When `reltolF = tolfac * reltolS` and `reltolS ≠ 0`, `maximumFastError` scales with `tolfac`
for `0 < M`. -/
theorem maximumFastError_eq_of_tolfac {reltolF reltolS tolfac : ℝ} {M : ℕ} (hM : 0 < M)
    (eNorm : Fin M → ℝ) (htol : reltolF = tolfac * reltolS) (hS : reltolS ≠ 0) :
    maximumFastError reltolF reltolS eNorm =
      tolfac * Finset.sup' Finset.univ ⟨⟨0, hM⟩, Finset.mem_univ _⟩ eNorm := by
  rw [maximumFastError_of_pos _ _ hM, htol, mul_div_cancel_right₀ tolfac hS]

/-- When `reltolF = tolfac * reltolS` and `reltolS ≠ 0`, `averageFastError` scales with `tolfac`. -/
theorem averageFastError_eq_of_tolfac {reltolF reltolS tolfac : ℝ} {M : ℕ}
    (h eNorm : Fin M → ℝ) (T_M : ℝ) (htol : reltolF = tolfac * reltolS) (hS : reltolS ≠ 0) :
    averageFastError reltolF reltolS h eNorm T_M =
      tolfac * ∑ m : Fin M, (h m / T_M) * eNorm m := by
  rw [averageFastError_apply, htol, mul_div_cancel_right₀ tolfac hS]

/-- Upper bound on `additiveFastError` when `∀ m, eNorm m ≤ 1`. -/
theorem additiveFastError_le_of_le_one {reltolF reltolS : ℝ} {M : ℕ} {eNorm : Fin M → ℝ}
    (hF : 0 ≤ reltolF) (hS : 0 ≤ reltolS) (he : ∀ m : Fin M, eNorm m ≤ 1) :
    additiveFastError reltolF reltolS eNorm ≤ (M : ℝ) * (reltolF / reltolS) := by
  rw [additiveFastError_apply]
  have hsum : ∑ m : Fin M, eNorm m ≤ M := by
    calc
      ∑ m : Fin M, eNorm m ≤ ∑ _m : Fin M, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ he m
      _ = M := by simp
  calc
    (reltolF / reltolS) * ∑ m : Fin M, eNorm m
        ≤ (reltolF / reltolS) * M := mul_le_mul_of_nonneg_left hsum (div_nonneg hF hS)
    _ = (M : ℝ) * (reltolF / reltolS) := mul_comm _ _

/-- Upper bound on `maximumFastError` when `∀ m, eNorm m ≤ 1`. -/
theorem maximumFastError_le_of_le_one {reltolF reltolS : ℝ} {M : ℕ} {eNorm : Fin M → ℝ}
    (hF : 0 ≤ reltolF) (hS : 0 ≤ reltolS) (he : ∀ m : Fin M, eNorm m ≤ 1) :
    maximumFastError reltolF reltolS eNorm ≤ reltolF / reltolS := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [div_nonneg hF hS]
  · rw [maximumFastError_of_pos _ _ hM]
    have hsup : Finset.sup' Finset.univ ⟨⟨0, hM⟩, Finset.mem_univ _⟩ eNorm ≤ 1 :=
      Finset.sup'_le _ _ fun m _ ↦ he m
    calc
      (reltolF / reltolS) * Finset.sup' Finset.univ ⟨⟨0, hM⟩, Finset.mem_univ _⟩ eNorm
          ≤ (reltolF / reltolS) * 1 := mul_le_mul_of_nonneg_left hsup (div_nonneg hF hS)
      _ = reltolF / reltolS := mul_one _

/-- Upper bound on `averageFastError` when `∀ m, eNorm m ≤ 1`, `∀ m, 0 ≤ h m`, and
`T_M = ∑ m, h m > 0`. -/
theorem averageFastError_le_of_le_one {reltolF reltolS : ℝ} {M : ℕ} {h eNorm : Fin M → ℝ}
    {T_M : ℝ} (hF : 0 ≤ reltolF) (hS : 0 ≤ reltolS) (hh : ∀ m : Fin M, 0 ≤ h m)
    (he : ∀ m : Fin M, eNorm m ≤ 1) (hT_eq : T_M = ∑ m : Fin M, h m) (hT_pos : 0 < T_M) :
    averageFastError reltolF reltolS h eNorm T_M ≤ reltolF / reltolS := by
  rw [averageFastError_apply]
  have hsum : ∑ m : Fin M, (h m / T_M) * eNorm m ≤ 1 := by
    calc
      ∑ m : Fin M, (h m / T_M) * eNorm m
          ≤ ∑ m : Fin M, (h m / T_M) * 1 := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (he m) (div_nonneg (hh m) hT_pos.le)
      _ = (∑ m : Fin M, h m) / T_M := by simp [Finset.sum_div]
      _ = 1 := by rw [← hT_eq, div_self hT_pos.ne']
  calc
    (reltolF / reltolS) * ∑ m : Fin M, (h m / T_M) * eNorm m
        ≤ (reltolF / reltolS) * 1 := mul_le_mul_of_nonneg_left hsum (div_nonneg hF hS)
    _ = reltolF / reltolS := mul_one _

/-- Tolerance-factor bound for `additiveFastError`: when `reltolF = tolfac * reltolS`,
`reltolS ≠ 0`, `0 ≤ tolfac`, and `eNorm m ≤ 1` for every substep `m`,
`additiveFastError ≤ M * tolfac`. -/
theorem additiveFastError_le_mul_tolfac {reltolF reltolS tolfac : ℝ} {M : ℕ} {eNorm : Fin M → ℝ}
    (htol : reltolF = tolfac * reltolS) (hS : reltolS ≠ 0) (htolfac : 0 ≤ tolfac)
    (he : ∀ m : Fin M, eNorm m ≤ 1) :
    additiveFastError reltolF reltolS eNorm ≤ (M : ℝ) * tolfac := by
  have hdiv : reltolF / reltolS = tolfac := by rw [htol, mul_div_cancel_right₀ tolfac hS]
  rw [additiveFastError_apply, hdiv]
  have hsum : ∑ m : Fin M, eNorm m ≤ M := by
    calc
      ∑ m : Fin M, eNorm m ≤ ∑ _m : Fin M, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ he m
      _ = M := by simp
  calc
    tolfac * ∑ m : Fin M, eNorm m ≤ tolfac * M := mul_le_mul_of_nonneg_left hsum htolfac
    _ = (M : ℝ) * tolfac := mul_comm _ _

/-- Tolerance-factor bound for `maximumFastError`: when `reltolF = tolfac * reltolS`,
`reltolS ≠ 0`, `0 ≤ tolfac`, and `eNorm m ≤ 1` for every substep `m`,
`maximumFastError ≤ tolfac`. -/
theorem maximumFastError_le_tolfac {reltolF reltolS tolfac : ℝ} {M : ℕ} {eNorm : Fin M → ℝ}
    (htol : reltolF = tolfac * reltolS) (hS : reltolS ≠ 0) (htolfac : 0 ≤ tolfac)
    (he : ∀ m : Fin M, eNorm m ≤ 1) :
    maximumFastError reltolF reltolS eNorm ≤ tolfac := by
  have hdiv : reltolF / reltolS = tolfac := by rw [htol, mul_div_cancel_right₀ tolfac hS]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [htolfac]
  · rw [maximumFastError_of_pos _ _ hM, hdiv]
    have hsup : Finset.sup' Finset.univ ⟨⟨0, hM⟩, Finset.mem_univ _⟩ eNorm ≤ 1 :=
      Finset.sup'_le _ _ fun m _ ↦ he m
    calc
      tolfac * Finset.sup' Finset.univ ⟨⟨0, hM⟩, Finset.mem_univ _⟩ eNorm
          ≤ tolfac * 1 := mul_le_mul_of_nonneg_left hsup htolfac
      _ = tolfac := mul_one _

/-- Tolerance-factor bound for `averageFastError`: when `reltolF = tolfac * reltolS`,
`reltolS ≠ 0`, `0 ≤ tolfac`, `0 ≤ h m`, `T_M = ∑ m, h m > 0`, and `eNorm m ≤ 1` for every `m`,
`averageFastError ≤ tolfac`. -/
theorem averageFastError_le_tolfac {reltolF reltolS tolfac : ℝ} {M : ℕ} {h eNorm : Fin M → ℝ}
    {T_M : ℝ} (htol : reltolF = tolfac * reltolS) (hS : reltolS ≠ 0) (htolfac : 0 ≤ tolfac)
    (hh : ∀ m : Fin M, 0 ≤ h m) (he : ∀ m : Fin M, eNorm m ≤ 1)
    (hT_eq : T_M = ∑ m : Fin M, h m) (hT_pos : 0 < T_M) :
    averageFastError reltolF reltolS h eNorm T_M ≤ tolfac := by
  have hdiv : reltolF / reltolS = tolfac := by rw [htol, mul_div_cancel_right₀ tolfac hS]
  rw [averageFastError_apply, hdiv]
  have hsum : ∑ m : Fin M, (h m / T_M) * eNorm m ≤ 1 := by
    calc
      ∑ m : Fin M, (h m / T_M) * eNorm m
          ≤ ∑ m : Fin M, (h m / T_M) * 1 := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (he m) (div_nonneg (hh m) hT_pos.le)
      _ = (∑ m : Fin M, h m) / T_M := by simp [Finset.sum_div]
      _ = 1 := by rw [← hT_eq, div_self hT_pos.ne']
  calc
    tolfac * ∑ m : Fin M, (h m / T_M) * eNorm m ≤ tolfac * 1 :=
      mul_le_mul_of_nonneg_left hsum htolfac
    _ = tolfac := mul_one _

/-- Combined `tolfac` bounds for WRMS substep error vectors meeting adaptive componentwise
tolerances `|e m j| ≤ wrmsWeights reltolF (abstol m) (y m) j` with `0 ≤ reltolF` and
`0 < abstol m j`. -/
theorem wrmsFastErrors_le_tolfac_of_componentwise {reltolF reltolS tolfac : ℝ} {M N : ℕ}
    {h : Fin M → ℝ} {abstol y e : Fin M → Fin N → ℝ} {T_M : ℝ}
    (htol : reltolF = tolfac * reltolS) (hS : 0 < reltolS) (hF : 0 ≤ reltolF)
    (htolfac : 0 ≤ tolfac) (hh : ∀ m : Fin M, 0 ≤ h m)
    (habs : ∀ m : Fin M, ∀ j : Fin N, 0 < abstol m j)
    (he : ∀ m : Fin M, ∀ j : Fin N, |e m j| ≤ wrmsWeights reltolF (abstol m) (y m) j)
    (hT_eq : T_M = ∑ m : Fin M, h m) (hT_pos : 0 < T_M) :
    let w : Fin M → Fin N → ℝ := fun m ↦ wrmsWeights reltolF (abstol m) (y m)
    averageFastErrorWRMS reltolF reltolS h w e T_M ≤ tolfac ∧
      maximumFastErrorWRMS reltolF reltolS w e ≤ tolfac ∧
      additiveFastErrorWRMS reltolF reltolS w e ≤ (M : ℝ) * tolfac := by
  intro w
  have hw_le : ∀ m : Fin M, wrmsNorm (w m) (e m) ≤ 1 := fun m ↦
    wrmsNorm_wrmsWeights_le_one_of_le hF (habs m) (he m)
  exact ⟨averageFastError_le_tolfac htol hS.ne' htolfac hh hw_le hT_eq hT_pos,
    maximumFastError_le_tolfac htol hS.ne' htolfac hw_le,
    additiveFastError_le_mul_tolfac htol hS.ne' htolfac hw_le⟩

/-- Concrete strict-separation witness on `M = 2` with `h = ![1 / 3, 2 / 3]`,
`eNorm = ![1 / 2, 1]`, `reltolF = 1 / 100`, and `reltolS = 1 / 10`:
`0 < avg = 1 / 12 < max = 1 / 10 < add = 3 / 20`. -/
theorem fastError_finTwo_strict_separation_witness :
    let h : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let eNorm : Fin 2 → ℝ := ![1 / 2, 1]
    let T_M : ℝ := ∑ m : Fin 2, h m
    averageFastError (1 / 100) (1 / 10) h eNorm T_M = 1 / 12 ∧
      maximumFastError (1 / 100) (1 / 10) eNorm = 1 / 10 ∧
      additiveFastError (1 / 100) (1 / 10) eNorm = 3 / 20 ∧
      0 < averageFastError (1 / 100) (1 / 10) h eNorm T_M ∧
      averageFastError (1 / 100) (1 / 10) h eNorm T_M <
        maximumFastError (1 / 100) (1 / 10) eNorm ∧
      maximumFastError (1 / 100) (1 / 10) eNorm <
        additiveFastError (1 / 100) (1 / 10) eNorm := by
  intro h eNorm T_M
  have hT : T_M = 1 := by
    dsimp only [T_M, h]
    rw [Fin.sum_univ_two]
    norm_num
  have havg : averageFastError (1 / 100) (1 / 10) h eNorm T_M = 1 / 12 := by
    rw [averageFastError_apply, hT, Fin.sum_univ_two]
    dsimp only [h, eNorm]
    norm_num
  have hmax : maximumFastError (1 / 100) (1 / 10) eNorm = 1 / 10 := by
    rw [maximumFastError_of_pos _ _ (by norm_num : 0 < 2)]
    have hsup : Finset.sup' Finset.univ ⟨⟨0, by norm_num⟩, Finset.mem_univ _⟩ eNorm = 1 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun m _ ↦ ?_
        fin_cases m <;> norm_num [eNorm]
      · have hle := Finset.le_sup' eNorm (Finset.mem_univ (1 : Fin 2))
        simpa [eNorm] using hle
    rw [hsup]
    norm_num
  have hadd : additiveFastError (1 / 100) (1 / 10) eNorm = 3 / 20 := by
    rw [additiveFastError_apply, Fin.sum_univ_two]
    dsimp only [eNorm]
    norm_num
  refine ⟨havg, hmax, hadd, ?_, ?_, ?_⟩ <;> linarith

end SubstepAccumulation

/-! ### Richardson Double-Step Fast Error Estimator -/

section DoubleStepRichardson

/-- Stagewise Richardson double-step fast error estimator comparing step sizes `h` and `k * h`
for an inner integrator of global order `p`:
`|1 / (k ^ p - 1)| * ‖v_h - v_kh‖`. -/
def doubleStepStageError {E : Type*} [NormedAddCommGroup E] (k : ℝ) (p : ℕ) (v_h v_kh : E) : ℝ :=
  |1 / (k ^ p - 1)| * ‖v_h - v_kh‖

/-- Definitional unfolding of `doubleStepStageError`. -/
lemma doubleStepStageError_def {E : Type*} [NormedAddCommGroup E] (k : ℝ) (p : ℕ) :
    doubleStepStageError (E := E) k p = fun v_h v_kh ↦ |1 / (k ^ p - 1)| * ‖v_h - v_kh‖ := rfl

/-- Evaluation formula for `doubleStepStageError`. -/
@[simp, grind =]
lemma doubleStepStageError_apply {E : Type*} [NormedAddCommGroup E] (k : ℝ) (p : ℕ)
    (v_h v_kh : E) :
    doubleStepStageError k p v_h v_kh = |1 / (k ^ p - 1)| * ‖v_h - v_kh‖ := rfl

/-- Stagewise Richardson double-step fast error estimator measured in `NumericalAnalysis.wrmsNorm`
with weight vector `w`. -/
def doubleStepStageErrorWRMS {N : ℕ} (w : Fin N → ℝ) (k : ℝ) (p : ℕ)
    (v_h v_kh : Fin N → ℝ) : ℝ :=
  |1 / (k ^ p - 1)| * wrmsNorm w (v_h - v_kh)

/-- Definitional unfolding of `doubleStepStageErrorWRMS`. -/
lemma doubleStepStageErrorWRMS_def {N : ℕ} (w : Fin N → ℝ) (k : ℝ) (p : ℕ) :
    doubleStepStageErrorWRMS w k p =
      fun v_h v_kh ↦ |1 / (k ^ p - 1)| * wrmsNorm w (v_h - v_kh) := rfl

/-- Evaluation formula for `doubleStepStageErrorWRMS`. -/
@[simp, grind =]
lemma doubleStepStageErrorWRMS_apply {N : ℕ} (w : Fin N → ℝ) (k : ℝ) (p : ℕ)
    (v_h v_kh : Fin N → ℝ) :
    doubleStepStageErrorWRMS w k p v_h v_kh = |1 / (k ^ p - 1)| * wrmsNorm w (v_h - v_kh) := rfl

/-- Overall Richardson double-step fast error estimator across `s` slow MRI stages:
`max_{i} doubleStepStageError k p (v_h i) (v_kh i)` for `0 < s`, and `0` when `s = 0`. -/
def doubleStepFastError {E : Type*} [NormedAddCommGroup E] {s : ℕ} (k : ℝ) (p : ℕ)
    (v_h v_kh : Fin s → E) : ℝ :=
  if hs : 0 < s then
    Finset.sup' Finset.univ ⟨⟨0, hs⟩, Finset.mem_univ _⟩
      (fun i ↦ doubleStepStageError k p (v_h i) (v_kh i))
  else 0

/-- Definitional unfolding of `doubleStepFastError`. -/
lemma doubleStepFastError_def {E : Type*} [NormedAddCommGroup E] {s : ℕ} (k : ℝ) (p : ℕ)
    (v_h v_kh : Fin s → E) :
    doubleStepFastError k p v_h v_kh =
      if hs : 0 < s then
        Finset.sup' Finset.univ ⟨⟨0, hs⟩, Finset.mem_univ _⟩
          (fun i ↦ doubleStepStageError k p (v_h i) (v_kh i))
      else 0 := rfl

/-- When `s = 0`, `doubleStepFastError` vanishes. -/
@[simp, grind =]
lemma doubleStepFastError_zero {E : Type*} [NormedAddCommGroup E] (k : ℝ) (p : ℕ)
    (v_h v_kh : Fin 0 → E) :
    doubleStepFastError k p v_h v_kh = 0 := by
  simp [doubleStepFastError_def]

/-- Evaluation formula for `doubleStepFastError` when `0 < s`. -/
lemma doubleStepFastError_of_pos {E : Type*} [NormedAddCommGroup E] {s : ℕ} (hs : 0 < s)
    (k : ℝ) (p : ℕ) (v_h v_kh : Fin s → E) :
    doubleStepFastError k p v_h v_kh =
      Finset.sup' Finset.univ ⟨⟨0, hs⟩, Finset.mem_univ _⟩
        (fun i ↦ doubleStepStageError k p (v_h i) (v_kh i)) := by
  simp [doubleStepFastError_def, hs]

/-- Overall Richardson double-step fast error estimator across `s` slow MRI stages measured in
`NumericalAnalysis.wrmsNorm` with weight vector `w`. -/
def doubleStepFastErrorWRMS {s N : ℕ} (w : Fin N → ℝ) (k : ℝ) (p : ℕ)
    (v_h v_kh : Fin s → Fin N → ℝ) : ℝ :=
  if hs : 0 < s then
    Finset.sup' Finset.univ ⟨⟨0, hs⟩, Finset.mem_univ _⟩
      (fun i ↦ doubleStepStageErrorWRMS w k p (v_h i) (v_kh i))
  else 0

/-- Definitional unfolding of `doubleStepFastErrorWRMS`. -/
lemma doubleStepFastErrorWRMS_def {s N : ℕ} (w : Fin N → ℝ) (k : ℝ) (p : ℕ)
    (v_h v_kh : Fin s → Fin N → ℝ) :
    doubleStepFastErrorWRMS w k p v_h v_kh =
      if hs : 0 < s then
        Finset.sup' Finset.univ ⟨⟨0, hs⟩, Finset.mem_univ _⟩
          (fun i ↦ doubleStepStageErrorWRMS w k p (v_h i) (v_kh i))
      else 0 := rfl

/-- When `s = 0`, `doubleStepFastErrorWRMS` vanishes. -/
@[simp, grind =]
lemma doubleStepFastErrorWRMS_zero {N : ℕ} (w : Fin N → ℝ) (k : ℝ) (p : ℕ)
    (v_h v_kh : Fin 0 → Fin N → ℝ) :
    doubleStepFastErrorWRMS w k p v_h v_kh = 0 := by
  simp [doubleStepFastErrorWRMS_def]

/-- Evaluation formula for `doubleStepFastErrorWRMS` when `0 < s`. -/
lemma doubleStepFastErrorWRMS_of_pos {s N : ℕ} (hs : 0 < s) (w : Fin N → ℝ) (k : ℝ) (p : ℕ)
    (v_h v_kh : Fin s → Fin N → ℝ) :
    doubleStepFastErrorWRMS w k p v_h v_kh =
      Finset.sup' Finset.univ ⟨⟨0, hs⟩, Finset.mem_univ _⟩
        (fun i ↦ doubleStepStageErrorWRMS w k p (v_h i) (v_kh i)) := by
  simp [doubleStepFastErrorWRMS_def, hs]

/-! #### Nonnegativity, Stagewise Domination, and Dyadic Specialization -/

/-- Nonnegativity of `doubleStepStageError`. -/
theorem doubleStepStageError_nonneg {E : Type*} [NormedAddCommGroup E] (k : ℝ) (p : ℕ)
    (v_h v_kh : E) : 0 ≤ doubleStepStageError k p v_h v_kh :=
  mul_nonneg (abs_nonneg _) (norm_nonneg _)

/-- Symmetry of `doubleStepStageError` under swapping `v_h` and `v_kh`. -/
theorem doubleStepStageError_symm {E : Type*} [NormedAddCommGroup E] (k : ℝ) (p : ℕ)
    (v_h v_kh : E) :
    doubleStepStageError k p v_h v_kh = doubleStepStageError k p v_kh v_h := by
  rw [doubleStepStageError_apply, doubleStepStageError_apply, norm_sub_rev]

/-- `doubleStepStageError` vanishes on equal stage approximations. -/
theorem doubleStepStageError_self {E : Type*} [NormedAddCommGroup E] (k : ℝ) (p : ℕ) (v : E) :
    doubleStepStageError k p v v = 0 := by
  simp

/-- Nonnegativity of `doubleStepStageErrorWRMS`. -/
theorem doubleStepStageErrorWRMS_nonneg {N : ℕ} (w : Fin N → ℝ) (k : ℝ) (p : ℕ)
    (v_h v_kh : Fin N → ℝ) : 0 ≤ doubleStepStageErrorWRMS w k p v_h v_kh :=
  mul_nonneg (abs_nonneg _) (wrmsNorm_nonneg _ _)

/-- Symmetry of `doubleStepStageErrorWRMS` under swapping `v_h` and `v_kh`. -/
theorem doubleStepStageErrorWRMS_symm {N : ℕ} (w : Fin N → ℝ) (k : ℝ) (p : ℕ)
    (v_h v_kh : Fin N → ℝ) :
    doubleStepStageErrorWRMS w k p v_h v_kh = doubleStepStageErrorWRMS w k p v_kh v_h := by
  rw [doubleStepStageErrorWRMS_apply, doubleStepStageErrorWRMS_apply, ← neg_sub v_kh v_h,
    wrmsNorm_neg]

/-- `doubleStepStageErrorWRMS` vanishes on equal stage approximations. -/
theorem doubleStepStageErrorWRMS_self {N : ℕ} (w : Fin N → ℝ) (k : ℝ) (p : ℕ)
    (v : Fin N → ℝ) :
    doubleStepStageErrorWRMS w k p v v = 0 := by
  simp

/-- Nonnegativity of `doubleStepFastError`. -/
theorem doubleStepFastError_nonneg {E : Type*} [NormedAddCommGroup E] {s : ℕ} (k : ℝ) (p : ℕ)
    (v_h v_kh : Fin s → E) : 0 ≤ doubleStepFastError k p v_h v_kh := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · rw [doubleStepFastError_of_pos hs]
    exact (doubleStepStageError_nonneg k p (v_h ⟨0, hs⟩) (v_kh ⟨0, hs⟩)).trans
      (Finset.le_sup' (fun i ↦ doubleStepStageError k p (v_h i) (v_kh i))
        (Finset.mem_univ ⟨0, hs⟩))

/-- Stagewise domination: every stage error `doubleStepStageError k p (v_h i) (v_kh i)` is
bounded above by `doubleStepFastError k p v_h v_kh`. -/
theorem doubleStepStageError_le_doubleStepFastError {E : Type*} [NormedAddCommGroup E] {s : ℕ}
    (k : ℝ) (p : ℕ) (v_h v_kh : Fin s → E) (i : Fin s) :
    doubleStepStageError k p (v_h i) (v_kh i) ≤ doubleStepFastError k p v_h v_kh := by
  rw [doubleStepFastError_of_pos (Fin.pos i)]
  exact Finset.le_sup' (fun j ↦ doubleStepStageError k p (v_h j) (v_kh j)) (Finset.mem_univ i)

/-- Universal upper bound characterization of `doubleStepFastError` when `0 < s`. -/
theorem doubleStepFastError_le_iff {E : Type*} [NormedAddCommGroup E] {s : ℕ} (hs : 0 < s)
    (k : ℝ) (p : ℕ) (v_h v_kh : Fin s → E) (B : ℝ) :
    doubleStepFastError k p v_h v_kh ≤ B ↔
      ∀ i : Fin s, doubleStepStageError k p (v_h i) (v_kh i) ≤ B := by
  rw [doubleStepFastError_of_pos hs]
  exact ⟨fun hB i ↦ (Finset.le_sup' _ (Finset.mem_univ i)).trans hB,
    fun hB ↦ Finset.sup'_le _ _ fun i _ ↦ hB i⟩

/-- Stagewise domination for `doubleStepFastErrorWRMS`. -/
theorem doubleStepStageErrorWRMS_le_doubleStepFastErrorWRMS {s N : ℕ} (w : Fin N → ℝ) (k : ℝ)
    (p : ℕ) (v_h v_kh : Fin s → Fin N → ℝ) (i : Fin s) :
    doubleStepStageErrorWRMS w k p (v_h i) (v_kh i) ≤
      doubleStepFastErrorWRMS w k p v_h v_kh := by
  rw [doubleStepFastErrorWRMS_of_pos (Fin.pos i)]
  exact Finset.le_sup' (fun j ↦ doubleStepStageErrorWRMS w k p (v_h j) (v_kh j))
    (Finset.mem_univ i)

/-- Nonnegativity of `doubleStepFastErrorWRMS`. -/
theorem doubleStepFastErrorWRMS_nonneg {s N : ℕ} (w : Fin N → ℝ) (k : ℝ) (p : ℕ)
    (v_h v_kh : Fin s → Fin N → ℝ) : 0 ≤ doubleStepFastErrorWRMS w k p v_h v_kh := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · exact (doubleStepStageErrorWRMS_nonneg w k p (v_h ⟨0, hs⟩) (v_kh ⟨0, hs⟩)).trans
      (doubleStepStageErrorWRMS_le_doubleStepFastErrorWRMS w k p v_h v_kh ⟨0, hs⟩)

/-- For `0 < k`, `k ≠ 1`, and `1 ≤ p`, the denominator `k ^ p - 1` is nonzero. -/
lemma pow_sub_one_ne_zero_of_pos_of_ne_one {k : ℝ} {p : ℕ} (hk0 : 0 < k) (hk1 : k ≠ 1)
    (hp : 1 ≤ p) : k ^ p - 1 ≠ 0 := by
  intro heq
  have hpow : k ^ p = k ^ 0 := by simpa using sub_eq_zero.mp heq
  exact Nat.ne_of_gt hp (pow_right_injective₀ hk0 hk1 hpow)

/-- When `1 < k` and `1 ≤ p`, `0 < k ^ p - 1`, so `|1 / (k ^ p - 1)| = 1 / (k ^ p - 1)`. -/
theorem abs_one_div_pow_sub_one_of_one_lt {k : ℝ} {p : ℕ} (hk : 1 < k) (hp : 1 ≤ p) :
    |1 / (k ^ p - 1)| = 1 / (k ^ p - 1) := by
  have hgt : (1 : ℝ) < k ^ p := one_lt_pow₀ hk (Nat.ne_of_gt hp)
  exact abs_of_pos (div_pos zero_lt_one (sub_pos.mpr hgt))

/-- Dyadic (`k = 2`) specialization of the prefactor: for `1 ≤ p`,
`|1 / ((2 : ℝ) ^ p - 1)| = 1 / ((2 : ℝ) ^ p - 1)`. -/
theorem abs_one_div_two_pow_sub_one {p : ℕ} (hp : 1 ≤ p) :
    |1 / ((2 : ℝ) ^ p - 1)| = 1 / ((2 : ℝ) ^ p - 1) :=
  abs_one_div_pow_sub_one_of_one_lt (by norm_num) hp

/-- For `1 < k` and `1 ≤ p`, `doubleStepStageError` simplifies without absolute value. -/
theorem doubleStepStageError_of_one_lt {E : Type*} [NormedAddCommGroup E] {k : ℝ} {p : ℕ}
    (hk : 1 < k) (hp : 1 ≤ p) (v_h v_kh : E) :
    doubleStepStageError k p v_h v_kh = ‖v_h - v_kh‖ / (k ^ p - 1) := by
  rw [doubleStepStageError_apply, abs_one_div_pow_sub_one_of_one_lt hk hp, one_div_mul_eq_div]

/-- Dyadic (`k = 2`) specialization of `doubleStepStageError` for `1 ≤ p`. -/
theorem doubleStepStageError_two {E : Type*} [NormedAddCommGroup E] {p : ℕ} (hp : 1 ≤ p)
    (v_h v_kh : E) :
    doubleStepStageError 2 p v_h v_kh = ‖v_h - v_kh‖ / ((2 : ℝ) ^ p - 1) :=
  doubleStepStageError_of_one_lt (by norm_num) hp v_h v_kh

/-- Dyadic (`k = 2`) specialization of `doubleStepFastError` for `0 < s` and `1 ≤ p`. -/
theorem doubleStepFastError_two {E : Type*} [NormedAddCommGroup E] {s : ℕ} (hs : 0 < s)
    {p : ℕ} (hp : 1 ≤ p) (v_h v_kh : Fin s → E) :
    doubleStepFastError 2 p v_h v_kh =
      Finset.sup' Finset.univ ⟨⟨0, hs⟩, Finset.mem_univ _⟩
        (fun i ↦ ‖v_h i - v_kh i‖ / ((2 : ℝ) ^ p - 1)) := by
  rw [doubleStepFastError_of_pos hs]
  refine Finset.sup'_congr ⟨⟨0, hs⟩, Finset.mem_univ _⟩ rfl fun i _ ↦
    doubleStepStageError_two hp (v_h i) (v_kh i)

/-! #### Richardson Accuracy and Asymptotic Recovery -/

/-- Exact leading-term identity: if `v_h = vExact + (h ^ p) • C` and
`v_kh = vExact + ((k * h) ^ p) • C` with `k ^ p - 1 ≠ 0`, then
`doubleStepStageError k p v_h v_kh = ‖v_h - vExact‖ = |h| ^ p * ‖C‖`. -/
theorem doubleStepStageError_exact_leading {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k h : ℝ} {p : ℕ} (hk : k ^ p - 1 ≠ 0) {v_h v_kh vExact C : E}
    (hv_h : v_h = vExact + (h ^ p) • C) (hv_kh : v_kh = vExact + ((k * h) ^ p) • C) :
    doubleStepStageError k p v_h v_kh = ‖v_h - vExact‖ ∧ ‖v_h - vExact‖ = |h| ^ p * ‖C‖ := by
  have hv_err : v_h - vExact = (h ^ p) • C := by rw [hv_h, add_sub_cancel_left]
  have hnorm_err : ‖v_h - vExact‖ = |h| ^ p * ‖C‖ := by
    rw [hv_err, norm_smul, Real.norm_eq_abs, abs_pow]
  have hdiff : v_h - v_kh = (-(k ^ p - 1) * h ^ p) • C := by
    rw [hv_h, hv_kh, add_sub_add_left_eq_sub, ← sub_smul, mul_pow]
    congr 1
    ring
  have hest : doubleStepStageError k p v_h v_kh = |h| ^ p * ‖C‖ := by
    have hinv : |k ^ p - 1|⁻¹ * |k ^ p - 1| = 1 := inv_mul_cancel₀ (abs_ne_zero.mpr hk)
    rw [doubleStepStageError_apply, hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_pow,
      one_div, abs_inv]
    calc
      |k ^ p - 1|⁻¹ * (|k ^ p - 1| * |h| ^ p * ‖C‖)
          = (|k ^ p - 1|⁻¹ * |k ^ p - 1|) * (|h| ^ p * ‖C‖) := by ring
      _ = |h| ^ p * ‖C‖ := by rw [hinv, one_mul]
  exact ⟨hest.trans hnorm_err.symm, hnorm_err⟩

/-- Exact leading-term identity stated with explicit remainder variables `R₁ = 0` and `R₂ = 0`. -/
theorem doubleStepStageError_exact_leading_of_zero_rem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k h : ℝ} {p : ℕ} (hk : k ^ p - 1 ≠ 0) {v_h v_kh vExact C R₁ R₂ : E}
    (hv_h : v_h = vExact + (h ^ p) • C + R₁) (hv_kh : v_kh = vExact + ((k * h) ^ p) • C + R₂)
    (hR₁ : R₁ = 0) (hR₂ : R₂ = 0) :
    doubleStepStageError k p v_h v_kh = ‖v_h - vExact‖ ∧ ‖v_h - vExact‖ = |h| ^ p * ‖C‖ :=
  doubleStepStageError_exact_leading hk (by simpa [hR₁] using hv_h) (by simpa [hR₂] using hv_kh)

/-- Quantitative perturbed bound for `doubleStepStageError`: if
`v_h = vExact + (h ^ p) • C + R₁` and `v_kh = vExact + ((k * h) ^ p) • C + R₂` with
`k ^ p - 1 ≠ 0`, then
`|doubleStepStageError k p v_h v_kh - ‖v_h - vExact‖| ≤
(1 + |1 / (k ^ p - 1)|) * ‖R₁‖ + |1 / (k ^ p - 1)| * ‖R₂‖`. -/
theorem abs_doubleStepStageError_sub_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k h : ℝ} {p : ℕ} (hk : k ^ p - 1 ≠ 0) {v_h v_kh vExact C R₁ R₂ : E}
    (hv_h : v_h = vExact + (h ^ p) • C + R₁) (hv_kh : v_kh = vExact + ((k * h) ^ p) • C + R₂) :
    |doubleStepStageError k p v_h v_kh - ‖v_h - vExact‖| ≤
      (1 + |1 / (k ^ p - 1)|) * ‖R₁‖ + |1 / (k ^ p - 1)| * ‖R₂‖ := by
  let v_h0 : E := vExact + (h ^ p) • C
  let v_kh0 : E := vExact + ((k * h) ^ p) • C
  have hexact := (doubleStepStageError_exact_leading hk (v_h := v_h0) (v_kh := v_kh0) rfl rfl).1
  have h1 : |doubleStepStageError k p v_h v_kh - doubleStepStageError k p v_h0 v_kh0| ≤
      |1 / (k ^ p - 1)| * (‖R₁‖ + ‖R₂‖) := by
    rw [doubleStepStageError_apply, doubleStepStageError_apply, ← mul_sub, abs_mul,
      abs_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hsub : (v_h - v_kh) - (v_h0 - v_kh0) = R₁ - R₂ := by
      rw [hv_h, hv_kh]
      dsimp only [v_h0, v_kh0]
      abel
    exact (abs_norm_sub_norm_le (v_h - v_kh) (v_h0 - v_kh0)).trans
      (by rw [hsub]; exact norm_sub_le R₁ R₂)
  have h2 : |‖v_h0 - vExact‖ - ‖v_h - vExact‖| ≤ ‖R₁‖ := by
    have hsub : (v_h0 - vExact) - (v_h - vExact) = -R₁ := by
      rw [hv_h]
      dsimp only [v_h0]
      abel
    exact (abs_norm_sub_norm_le (v_h0 - vExact) (v_h - vExact)).trans_eq
      (by rw [hsub, norm_neg])
  calc
    |doubleStepStageError k p v_h v_kh - ‖v_h - vExact‖|
        = |(doubleStepStageError k p v_h v_kh - doubleStepStageError k p v_h0 v_kh0) +
            (‖v_h0 - vExact‖ - ‖v_h - vExact‖)| := by rw [hexact]; ring_nf
    _ ≤ |doubleStepStageError k p v_h v_kh - doubleStepStageError k p v_h0 v_kh0| +
          |‖v_h0 - vExact‖ - ‖v_h - vExact‖| := abs_add_le _ _
    _ ≤ |1 / (k ^ p - 1)| * (‖R₁‖ + ‖R₂‖) + ‖R₁‖ := add_le_add h1 h2
    _ = (1 + |1 / (k ^ p - 1)|) * ‖R₁‖ + |1 / (k ^ p - 1)| * ‖R₂‖ := by ring

/-- Exact leading-term identity for `doubleStepStageErrorWRMS` using `NumericalAnalysis.wrmsNorm`.
-/
theorem doubleStepStageErrorWRMS_exact_leading {N : ℕ} (w : Fin N → ℝ) {k h : ℝ} {p : ℕ}
    (hk : k ^ p - 1 ≠ 0) {v_h v_kh vExact C : Fin N → ℝ}
    (hv_h : v_h = vExact + (h ^ p) • C) (hv_kh : v_kh = vExact + ((k * h) ^ p) • C) :
    doubleStepStageErrorWRMS w k p v_h v_kh = wrmsNorm w (v_h - vExact) ∧
      wrmsNorm w (v_h - vExact) = |h| ^ p * wrmsNorm w C := by
  have hv_err : v_h - vExact = (h ^ p) • C := by rw [hv_h, add_sub_cancel_left]
  have hnorm_err : wrmsNorm w (v_h - vExact) = |h| ^ p * wrmsNorm w C := by
    rw [hv_err, wrmsNorm_smul, abs_pow]
  have hdiff : v_h - v_kh = (-(k ^ p - 1) * h ^ p) • C := by
    rw [hv_h, hv_kh, add_sub_add_left_eq_sub, ← sub_smul, mul_pow]
    congr 1
    ring
  have hest : doubleStepStageErrorWRMS w k p v_h v_kh = |h| ^ p * wrmsNorm w C := by
    have hinv : |k ^ p - 1|⁻¹ * |k ^ p - 1| = 1 := inv_mul_cancel₀ (abs_ne_zero.mpr hk)
    rw [doubleStepStageErrorWRMS_apply, hdiff, wrmsNorm_smul, abs_mul, abs_neg, abs_pow,
      one_div, abs_inv]
    calc
      |k ^ p - 1|⁻¹ * (|k ^ p - 1| * |h| ^ p * wrmsNorm w C)
          = (|k ^ p - 1|⁻¹ * |k ^ p - 1|) * (|h| ^ p * wrmsNorm w C) := by ring
      _ = |h| ^ p * wrmsNorm w C := by rw [hinv, one_mul]
  exact ⟨hest.trans hnorm_err.symm, hnorm_err⟩

/-- Quantitative perturbed bound for `doubleStepStageErrorWRMS` using `NumericalAnalysis.wrmsNorm`.
-/
theorem abs_doubleStepStageErrorWRMS_sub_wrmsNorm_le {N : ℕ} (w : Fin N → ℝ) {k h : ℝ} {p : ℕ}
    (hk : k ^ p - 1 ≠ 0) {v_h v_kh vExact C R₁ R₂ : Fin N → ℝ}
    (hv_h : v_h = vExact + (h ^ p) • C + R₁) (hv_kh : v_kh = vExact + ((k * h) ^ p) • C + R₂) :
    |doubleStepStageErrorWRMS w k p v_h v_kh - wrmsNorm w (v_h - vExact)| ≤
      (1 + |1 / (k ^ p - 1)|) * wrmsNorm w R₁ + |1 / (k ^ p - 1)| * wrmsNorm w R₂ := by
  let v_h0 : Fin N → ℝ := vExact + (h ^ p) • C
  let v_kh0 : Fin N → ℝ := vExact + ((k * h) ^ p) • C
  have hexact := (doubleStepStageErrorWRMS_exact_leading w hk (v_h := v_h0) (v_kh := v_kh0)
    rfl rfl).1
  have h1 : |doubleStepStageErrorWRMS w k p v_h v_kh -
      doubleStepStageErrorWRMS w k p v_h0 v_kh0| ≤
      |1 / (k ^ p - 1)| * (wrmsNorm w R₁ + wrmsNorm w R₂) := by
    rw [doubleStepStageErrorWRMS_apply, doubleStepStageErrorWRMS_apply, ← mul_sub, abs_mul,
      abs_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hsub : (v_h - v_kh) - (v_h0 - v_kh0) = R₁ - R₂ := by
      rw [hv_h, hv_kh]
      dsimp only [v_h0, v_kh0]
      abel
    exact (abs_wrmsNorm_sub_wrmsNorm_le w (v_h - v_kh) (v_h0 - v_kh0)).trans
      (by rw [hsub]; exact wrmsNorm_sub_le w R₁ R₂)
  have h2 : |wrmsNorm w (v_h0 - vExact) - wrmsNorm w (v_h - vExact)| ≤ wrmsNorm w R₁ := by
    have hsub : (v_h0 - vExact) - (v_h - vExact) = -R₁ := by
      rw [hv_h]
      dsimp only [v_h0]
      abel
    exact (abs_wrmsNorm_sub_wrmsNorm_le w (v_h0 - vExact) (v_h - vExact)).trans_eq
      (by rw [hsub, wrmsNorm_neg])
  calc
    |doubleStepStageErrorWRMS w k p v_h v_kh - wrmsNorm w (v_h - vExact)|
        = |(doubleStepStageErrorWRMS w k p v_h v_kh -
              doubleStepStageErrorWRMS w k p v_h0 v_kh0) +
            (wrmsNorm w (v_h0 - vExact) - wrmsNorm w (v_h - vExact))| := by
          rw [hexact]; ring_nf
    _ ≤ |doubleStepStageErrorWRMS w k p v_h v_kh -
          doubleStepStageErrorWRMS w k p v_h0 v_kh0| +
          |wrmsNorm w (v_h0 - vExact) - wrmsNorm w (v_h - vExact)| := abs_add_le _ _
    _ ≤ |1 / (k ^ p - 1)| * (wrmsNorm w R₁ + wrmsNorm w R₂) + wrmsNorm w R₁ :=
          add_le_add h1 h2
    _ = (1 + |1 / (k ^ p - 1)|) * wrmsNorm w R₁ + |1 / (k ^ p - 1)| * wrmsNorm w R₂ := by
          ring

private lemma abs_sup'_sub_sup'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℝ) :
    |s.sup' hs f - s.sup' hs g| ≤ s.sup' hs (fun i ↦ |f i - g i|) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · apply sub_le_iff_le_add.mpr
    refine Finset.sup'_le hs f fun i hi ↦ ?_
    have h1 : f i ≤ |f i - g i| + g i := sub_le_iff_le_add.mp (le_abs_self (f i - g i))
    exact h1.trans
      (add_le_add (Finset.le_sup' (fun j ↦ |f j - g j|) hi) (Finset.le_sup' g hi))
  · apply sub_le_iff_le_add.mpr
    refine Finset.sup'_le hs g fun i hi ↦ ?_
    have h1 : g i ≤ |f i - g i| + f i :=
      sub_le_iff_le_add.mp ((le_abs_self (g i - f i)).trans_eq (abs_sub_comm (g i) (f i)))
    exact h1.trans
      (add_le_add (Finset.le_sup' (fun j ↦ |f j - g j|) hi) (Finset.le_sup' f hi))

/-- Quantitative stage-maximum perturbed bound for `doubleStepFastError`: if `0 < s`,
`k ^ p - 1 ≠ 0`, and each stage `i` satisfies `v_h i = vExact i + (h ^ p) • C i + R₁ i` and
`v_kh i = vExact i + ((k * h) ^ p) • C i + R₂ i`, then
`|doubleStepFastError k p v_h v_kh - sup'_i ‖v_h i - vExact i‖|` is bounded by the stage maxima of
`‖R₁ i‖` and `‖R₂ i‖`. -/
theorem abs_doubleStepFastError_sub_sup_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : ℕ} (hs : 0 < s) {k h : ℝ} {p : ℕ} (hk : k ^ p - 1 ≠ 0)
    {v_h v_kh vExact C R₁ R₂ : Fin s → E}
    (hv_h : ∀ i : Fin s, v_h i = vExact i + (h ^ p) • C i + R₁ i)
    (hv_kh : ∀ i : Fin s, v_kh i = vExact i + ((k * h) ^ p) • C i + R₂ i) :
    let hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    |doubleStepFastError k p v_h v_kh - Finset.sup' Finset.univ hne (fun i ↦ ‖v_h i - vExact i‖)| ≤
      (1 + |1 / (k ^ p - 1)|) * Finset.sup' Finset.univ hne (fun i ↦ ‖R₁ i‖) +
        |1 / (k ^ p - 1)| * Finset.sup' Finset.univ hne (fun i ↦ ‖R₂ i‖) := by
  intro hne
  rw [doubleStepFastError_of_pos hs]
  refine (abs_sup'_sub_sup'_le Finset.univ hne
    (fun i ↦ doubleStepStageError k p (v_h i) (v_kh i))
    (fun i ↦ ‖v_h i - vExact i‖)).trans ?_
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  refine (abs_doubleStepStageError_sub_norm_le hk (hv_h i) (hv_kh i)).trans ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ ‖R₁ j‖) (Finset.mem_univ i))
      (add_nonneg zero_le_one (abs_nonneg _)))
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ ‖R₂ j‖) (Finset.mem_univ i))
      (abs_nonneg _))

private lemma tendsto_const_mul_nhdsGT_zero {k : ℝ} (hk : 0 < k) :
    Tendsto (fun h : ℝ ↦ k * h) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa [mul_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (f := fun h : ℝ ↦ k * h)
        ((continuous_const.mul continuous_id).tendsto 0))
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact mul_pos hk hh

private lemma tendsto_norm_div_pow_zero_of_isLittleO {E : Type*} [NormedAddCommGroup E]
    {R : ℝ → E} {p : ℕ} (hR : R =o[𝓝[>] 0] (fun h : ℝ ↦ h ^ p)) :
    Tendsto (fun h : ℝ ↦ ‖R h‖ / h ^ p) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hR.bound (half_pos hε), self_mem_nhdsWithin] with h hbound hpos
  have hpow_pos : 0 < h ^ p := pow_pos hpos p
  rw [Real.norm_eq_abs, abs_of_pos hpow_pos] at hbound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hpow_pos.le)]
  have hdiv_le : ‖R h‖ / h ^ p ≤ ε / 2 := (div_le_iff₀ hpow_pos).mpr hbound
  linarith

private lemma tendsto_norm_sub_div_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} {v : ℝ → E} {vExact C : E}
    (hv : (fun h ↦ v h - (vExact + (h ^ p) • C)) =o[𝓝[>] 0] (fun h ↦ h ^ p)) :
    Tendsto (fun h : ℝ ↦ ‖v h - vExact‖ / h ^ p) (𝓝[>] 0) (𝓝 ‖C‖) := by
  let R : ℝ → E := fun h ↦ v h - (vExact + (h ^ p) • C)
  have hR_lim : Tendsto (fun h : ℝ ↦ ‖R h‖ / h ^ p) (𝓝[>] 0) (𝓝 0) :=
    tendsto_norm_div_pow_zero_of_isLittleO hv
  have hdist : ∀ᶠ h in 𝓝[>] (0 : ℝ), |‖v h - vExact‖ / h ^ p - ‖C‖| ≤ ‖R h‖ / h ^ p := by
    filter_upwards [self_mem_nhdsWithin] with h hpos
    have hpow_pos : 0 < h ^ p := pow_pos hpos p
    have hC_eq : ‖C‖ = ‖(h ^ p) • C‖ / h ^ p := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpow_pos, mul_div_cancel_left₀ _ hpow_pos.ne']
    have hsub : (v h - vExact) - (h ^ p) • C = R h := by
      dsimp only [R]; abel
    calc
      |‖v h - vExact‖ / h ^ p - ‖C‖|
          = |‖v h - vExact‖ - ‖(h ^ p) • C‖| / h ^ p := by
            rw [hC_eq, ← sub_div, abs_div, abs_of_pos hpow_pos]
      _ ≤ ‖(v h - vExact) - (h ^ p) • C‖ / h ^ p :=
            div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) hpow_pos.le
      _ = ‖R h‖ / h ^ p := by rw [hsub]
  have hneg_lim : Tendsto (fun h : ℝ ↦ -(‖R h‖ / h ^ p)) (𝓝[>] 0) (𝓝 0) :=
    hR_lim.neg.mono_right (le_of_eq (congrArg nhds neg_zero))
  have hsub_lim : Tendsto (fun h : ℝ ↦ ‖v h - vExact‖ / h ^ p - ‖C‖) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg_lim hR_lim
      (hdist.mono fun h hh ↦ by linarith [(abs_sub_le_iff.mp hh).2])
      (hdist.mono fun h hh ↦ by linarith [(abs_sub_le_iff.mp hh).1])
  simpa using hsub_lim.add_const ‖C‖

private lemma tendsto_doubleStepStageError_div_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℝ} {p : ℕ} (hk0 : 0 < k) (hk1 : k ≠ 1) (hp : 1 ≤ p)
    {v : ℝ → E} {vExact C : E}
    (hv : (fun h ↦ v h - (vExact + (h ^ p) • C)) =o[𝓝[>] 0] (fun h ↦ h ^ p)) :
    Tendsto (fun h : ℝ ↦ doubleStepStageError k p (v h) (v (k * h)) / h ^ p)
      (𝓝[>] 0) (𝓝 ‖C‖) := by
  let R : ℝ → E := fun h ↦ v h - (vExact + (h ^ p) • C)
  have hk_ne : k ^ p - 1 ≠ 0 := pow_sub_one_ne_zero_of_pos_of_ne_one hk0 hk1 hp
  have hR_lim : Tendsto (fun h : ℝ ↦ ‖R h‖ / h ^ p) (𝓝[>] 0) (𝓝 0) :=
    tendsto_norm_div_pow_zero_of_isLittleO hv
  have hRk_o : (fun h : ℝ ↦ R (k * h)) =o[𝓝[>] 0] (fun h : ℝ ↦ h ^ p) := by
    have hcomp : (fun h : ℝ ↦ R (k * h)) =o[𝓝[>] 0] (fun h : ℝ ↦ (k * h) ^ p) :=
      hv.comp_tendsto (tendsto_const_mul_nhdsGT_zero hk0)
    have hpow : (fun h : ℝ ↦ (k * h) ^ p) =O[𝓝[>] 0] (fun h : ℝ ↦ h ^ p) := by
      have heq : (fun h : ℝ ↦ (k * h) ^ p) = fun h ↦ k ^ p * h ^ p := by
        ext h; rw [mul_pow]
      rw [heq]
      exact (isBigO_refl (fun h : ℝ ↦ h ^ p) (𝓝[>] 0)).const_mul_left (k ^ p)
    exact hcomp.trans_isBigO hpow
  have hRk_lim : Tendsto (fun h : ℝ ↦ ‖R (k * h)‖ / h ^ p) (𝓝[>] 0) (𝓝 0) :=
    tendsto_norm_div_pow_zero_of_isLittleO hRk_o
  have hnorm_lim : Tendsto (fun h : ℝ ↦ ‖v h - vExact‖ / h ^ p) (𝓝[>] 0) (𝓝 ‖C‖) :=
    tendsto_norm_sub_div_pow hv
  have hbound_lim :
      Tendsto (fun h : ℝ ↦
        (1 + |1 / (k ^ p - 1)|) * (‖R h‖ / h ^ p) +
          |1 / (k ^ p - 1)| * (‖R (k * h)‖ / h ^ p)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hR_lim).add (tendsto_const_nhds.mul hRk_lim)
  have hdiff_le : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      |doubleStepStageError k p (v h) (v (k * h)) / h ^ p - ‖v h - vExact‖ / h ^ p| ≤
        (1 + |1 / (k ^ p - 1)|) * (‖R h‖ / h ^ p) +
          |1 / (k ^ p - 1)| * (‖R (k * h)‖ / h ^ p) := by
    filter_upwards [self_mem_nhdsWithin] with h hpos
    have hpow_pos : 0 < h ^ p := pow_pos hpos p
    have hv_h : v h = vExact + (h ^ p) • C + R h := by dsimp only [R]; abel
    have hv_kh : v (k * h) = vExact + ((k * h) ^ p) • C + R (k * h) := by
      dsimp only [R]; abel
    have hpert := abs_doubleStepStageError_sub_norm_le hk_ne hv_h hv_kh
    calc
      |doubleStepStageError k p (v h) (v (k * h)) / h ^ p - ‖v h - vExact‖ / h ^ p|
          = |doubleStepStageError k p (v h) (v (k * h)) - ‖v h - vExact‖| / h ^ p := by
            rw [← sub_div, abs_div, abs_of_pos hpow_pos]
      _ ≤ ((1 + |1 / (k ^ p - 1)|) * ‖R h‖ + |1 / (k ^ p - 1)| * ‖R (k * h)‖) / h ^ p :=
            div_le_div_of_nonneg_right hpert hpow_pos.le
      _ = (1 + |1 / (k ^ p - 1)|) * (‖R h‖ / h ^ p) +
            |1 / (k ^ p - 1)| * (‖R (k * h)‖ / h ^ p) := by ring
  have hneg_bound :
      Tendsto (fun h : ℝ ↦
        -((1 + |1 / (k ^ p - 1)|) * (‖R h‖ / h ^ p) +
          |1 / (k ^ p - 1)| * (‖R (k * h)‖ / h ^ p))) (𝓝[>] 0) (𝓝 0) :=
    hbound_lim.neg.mono_right (le_of_eq (congrArg nhds neg_zero))
  have hdiff_lim :
      Tendsto (fun h : ℝ ↦
        doubleStepStageError k p (v h) (v (k * h)) / h ^ p - ‖v h - vExact‖ / h ^ p)
        (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg_bound hbound_lim
      (hdiff_le.mono fun h hh ↦ by linarith [(abs_sub_le_iff.mp hh).2])
      (hdiff_le.mono fun h hh ↦ by linarith [(abs_sub_le_iff.mp hh).1])
  simpa using hdiff_lim.add hnorm_lim

/-- Asymptotic recovery for `doubleStepStageError` as `h → 0+`: if `0 < k`, `k ≠ 1`, `1 ≤ p`,
`C ≠ 0`, and `v h - (vExact + (h ^ p) • C) = o(h ^ p)` as `h → 0+`, then the ratio
`doubleStepStageError k p (v h) (v (k * h)) / ‖v h - vExact‖` converges to `1` as `h → 0+`. -/
theorem tendsto_doubleStepStageError_div_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ} {p : ℕ} (hk0 : 0 < k) (hk1 : k ≠ 1) (hp : 1 ≤ p) {v : ℝ → E} {vExact C : E}
    (hC : C ≠ 0) (hv : (fun h ↦ v h - (vExact + (h ^ p) • C)) =o[𝓝[>] 0] (fun h ↦ h ^ p)) :
    Tendsto (fun h ↦ doubleStepStageError k p (v h) (v (k * h)) / ‖v h - vExact‖)
      (𝓝[>] 0) (𝓝 1) := by
  have hnum := tendsto_doubleStepStageError_div_pow hk0 hk1 hp hv
  have hden := tendsto_norm_sub_div_pow hv
  have hdiv : Tendsto
      (fun h : ℝ ↦ (doubleStepStageError k p (v h) (v (k * h)) / h ^ p) /
        (‖v h - vExact‖ / h ^ p)) (𝓝[>] 0) (𝓝 (‖C‖ / ‖C‖)) :=
    hnum.div hden (norm_ne_zero_iff.mpr hC)
  rw [div_self (norm_ne_zero_iff.mpr hC)] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hpos
  exact div_div_div_cancel_right₀ (pow_pos hpos p).ne' _ _

/-- Stage-maximum asymptotic recovery for `doubleStepFastError` as `h → 0+`: if `0 < s`, `0 < k`,
`k ≠ 1`, `1 ≤ p`, each stage satisfies `v i h - (vExact i + (h ^ p) • C i) = o(h ^ p)`, and at
least one stage has `C i ≠ 0`, then `doubleStepFastError k p (v · h) (v · (k * h))` divided by
`max_i ‖v i h - vExact i‖` converges to `1` as `h → 0+`. -/
theorem tendsto_doubleStepFastError_div_sup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} (hs : 0 < s) {k : ℝ} {p : ℕ} (hk0 : 0 < k) (hk1 : k ≠ 1) (hp : 1 ≤ p)
    {v : Fin s → ℝ → E} {vExact C : Fin s → E} (hC : ∃ i : Fin s, C i ≠ 0)
    (hv : ∀ i : Fin s,
      (fun h ↦ v i h - (vExact i + (h ^ p) • C i)) =o[𝓝[>] 0] (fun h ↦ h ^ p)) :
    let hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    Tendsto (fun h ↦
      doubleStepFastError k p (fun i ↦ v i h) (fun i ↦ v i (k * h)) /
        Finset.sup' Finset.univ hne (fun i ↦ ‖v i h - vExact i‖))
      (𝓝[>] 0) (𝓝 1) := by
  intro hne
  let L : ℝ := Finset.sup' Finset.univ hne (fun i ↦ ‖C i‖)
  have hL_pos : 0 < L := by
    obtain ⟨i₀, hi₀⟩ := hC
    exact (norm_pos_iff.mpr hi₀).trans_le (Finset.le_sup' (fun i ↦ ‖C i‖) (Finset.mem_univ i₀))
  have hnum_stage : ∀ i : Fin s,
      Tendsto (fun h : ℝ ↦ doubleStepStageError k p (v i h) (v i (k * h)) / h ^ p)
        (𝓝[>] 0) (𝓝 ‖C i‖) := fun i ↦
    tendsto_doubleStepStageError_div_pow hk0 hk1 hp (hv i)
  have hden_stage : ∀ i : Fin s,
      Tendsto (fun h : ℝ ↦ ‖v i h - vExact i‖ / h ^ p) (𝓝[>] 0) (𝓝 ‖C i‖) := fun i ↦
    tendsto_norm_sub_div_pow (hv i)
  have hsup_tendsto : ∀ {f : Fin s → ℝ → ℝ} {l : Fin s → ℝ},
      (∀ i : Fin s, Tendsto (f i) (𝓝[>] 0) (𝓝 (l i))) →
      Tendsto (fun h ↦ Finset.sup' Finset.univ hne (fun i ↦ f i h))
        (𝓝[>] 0) (𝓝 (Finset.sup' Finset.univ hne l)) := by
    intro f l hf
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hball : ∀ i : Fin s, ∀ᶠ h in 𝓝[>] (0 : ℝ), |f i h - l i| < ε := fun i ↦ by
      filter_upwards [(Metric.tendsto_nhds.mp (hf i)) ε hε] with h hh
      simpa [Real.dist_eq] using hh
    filter_upwards [(Finset.eventually_all (Finset.univ : Finset (Fin s))).mpr fun i _ ↦ hball i]
      with h hh
    rw [Real.dist_eq]
    refine (abs_sup'_sub_sup'_le Finset.univ hne (fun i ↦ f i h) l).trans_lt ?_
    rw [Finset.sup'_lt_iff]
    exact fun i hi ↦ hh i hi
  have hnum : Tendsto (fun h : ℝ ↦
      Finset.sup' Finset.univ hne (fun i ↦ doubleStepStageError k p (v i h) (v i (k * h)) / h ^ p))
      (𝓝[>] 0) (𝓝 L) := hsup_tendsto hnum_stage
  have hden : Tendsto (fun h : ℝ ↦
      Finset.sup' Finset.univ hne (fun i ↦ ‖v i h - vExact i‖ / h ^ p))
      (𝓝[>] 0) (𝓝 L) := hsup_tendsto hden_stage
  have hdiv : Tendsto (fun h : ℝ ↦
      Finset.sup' Finset.univ hne
        (fun i ↦ doubleStepStageError k p (v i h) (v i (k * h)) / h ^ p) /
      Finset.sup' Finset.univ hne (fun i ↦ ‖v i h - vExact i‖ / h ^ p))
      (𝓝[>] 0) (𝓝 (L / L)) := hnum.div hden hL_pos.ne'
  rw [div_self hL_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hpos
  have hpow_pos : 0 < h ^ p := pow_pos hpos p
  have hsup_div : ∀ (g : Fin s → ℝ),
      Finset.sup' Finset.univ hne (fun i ↦ g i / h ^ p) =
        Finset.sup' Finset.univ hne g / h ^ p := fun g ↦ by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i hi ↦ ?_
      exact div_le_div_of_nonneg_right (Finset.le_sup' g hi) hpow_pos.le
    · rw [div_le_iff₀ hpow_pos]
      refine Finset.sup'_le _ _ fun i hi ↦ ?_
      rw [← div_le_iff₀ hpow_pos]
      exact Finset.le_sup' (fun j ↦ g j / h ^ p) hi
  rw [hsup_div, hsup_div, doubleStepFastError_of_pos hs,
    div_div_div_cancel_right₀ hpow_pos.ne' _ _]

/-! #### Scalar Dyadic Bridge with `RichardsonExtrapolation` -/

/-- Scalar dyadic specialization: for `1 ≤ p`, `doubleStepStageError 2 p (u h) (u (2 * h))` equals
`|(u h - u (2 * h)) / (2 ^ p - 1)|`. -/
theorem doubleStepStageError_two_scalar {p : ℕ} (hp : 1 ≤ p) (u : ℝ → ℝ) (h : ℝ) :
    doubleStepStageError 2 p (u h) (u (2 * h)) =
      |(u h - u (2 * h)) / ((2 : ℝ) ^ p - 1)| := by
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ p - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hp))
  rw [doubleStepStageError_two hp, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]

/-- Scalar dyadic `p`-th-order Richardson correction identity: for `1 ≤ p`,
`doubleStepStageError 2 p (u h) (u (2 * h))` equals the magnitude of the correction between `u h`
and the extrapolated value `(2 ^ p * u h - u (2 * h)) / (2 ^ p - 1)`. -/
theorem doubleStepStageError_two_eq_extrapolate_sub {p : ℕ} (hp : 1 ≤ p) (u : ℝ → ℝ) (h : ℝ) :
    doubleStepStageError 2 p (u h) (u (2 * h)) =
      |((2 : ℝ) ^ p * u h - u (2 * h)) / ((2 : ℝ) ^ p - 1) - u h| := by
  have hden_ne : (2 : ℝ) ^ p - 1 ≠ 0 :=
    (sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hp))).ne'
  rw [doubleStepStageError_two_scalar hp]
  congr 1
  field_simp [hden_ne]
  ring

/-- Scalar dyadic bridge to `NumericalAnalysis.richardsonWeight` for arbitrary `1 ≤ p`:
using the `2`-point step-ratio `r = (1 / 2) ^ p`, `doubleStepStageError 2 p (u h) (u (2 * h))`
equals the magnitude of `α₀ * u (2 * h) + α₁ * u h - u h`. -/
theorem doubleStepStageError_two_eq_richardsonWeight_sub {p : ℕ} (hp : 1 ≤ p) (u : ℝ → ℝ)
    (h : ℝ) :
    let r : ℝ := (1 / 2 : ℝ) ^ p
    doubleStepStageError 2 p (u h) (u (2 * h)) =
      |(richardsonWeight r 2 0 * u (2 * h) + richardsonWeight r 2 1 * u h) - u h| := by
  intro r
  have h2p_gt : (1 : ℝ) < (2 : ℝ) ^ p := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hp)
  have hne1 : (2 : ℝ) ^ p ≠ 0 := by linarith
  have hne2 : (2 : ℝ) ^ p - 1 ≠ 0 := by linarith
  have hw0 : richardsonWeight r 2 0 = -(1 / ((2 : ℝ) ^ p - 1)) := by
    rw [richardsonWeight_def]
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [herase, Finset.prod_singleton]
    simp only [Fin.val_one, pow_one, Fin.val_zero, pow_zero]
    have hr_val : r = ((2 : ℝ) ^ p)⁻¹ := by dsimp only [r]; rw [one_div_pow, inv_eq_one_div]
    rw [hr_val]
    have hne3 : ((2 : ℝ) ^ p)⁻¹ - 1 ≠ 0 := by
      intro h0
      have : ((2 : ℝ) ^ p)⁻¹ = 1 := sub_eq_zero.mp h0
      have : (2 : ℝ) ^ p = 1 := inv_eq_one.mp this
      linarith
    rw [← neg_div, div_eq_div_iff hne3 hne2, mul_sub, inv_mul_cancel₀ hne1]
    ring
  have hw1 : richardsonWeight r 2 1 = (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) := by
    rw [richardsonWeight_def]
    have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [herase, Finset.prod_singleton]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one]
    have hr_val : r = ((2 : ℝ) ^ p)⁻¹ := by dsimp only [r]; rw [one_div_pow, inv_eq_one_div]
    rw [hr_val]
    have hne3 : 1 - ((2 : ℝ) ^ p)⁻¹ ≠ 0 := by
      intro h0
      have : ((2 : ℝ) ^ p)⁻¹ = 1 := (sub_eq_zero.mp h0).symm
      have : (2 : ℝ) ^ p = 1 := inv_eq_one.mp this
      linarith
    have heq : 1 * ((2 : ℝ) ^ p - 1) = (2 : ℝ) ^ p * (1 - ((2 : ℝ) ^ p)⁻¹) := by
      rw [one_mul, mul_sub, mul_one, mul_inv_cancel₀ hne1]
    exact (div_eq_div_iff hne3 hne2).mpr heq
  rw [doubleStepStageError_two_eq_extrapolate_sub hp, hw0, hw1]
  congr 1
  ring

/-- Scalar dyadic bridge for `p = 1`: `doubleStepStageError 2 1 (u h) (u (2 * h))` matches
`|richardsonCombine (1 / 2) 2 u (2 * h) - u h|` from `RichardsonExtrapolation`. -/
theorem doubleStepStageError_two_one_eq_richardsonCombine (u : ℝ → ℝ) (h : ℝ) :
    doubleStepStageError 2 1 (u h) (u (2 * h)) =
      |richardsonCombine (1 / 2) 2 u (2 * h) - u h| := by
  have hdyad : richardsonCombine (1 / 2) 2 u (2 * h) = -u (2 * h) + 2 * u h := by
    rw [← dyadicRichardson_def, dyadicRichardson_two]
    ring_nf
  rw [doubleStepStageError_two_scalar le_rfl, hdyad]
  norm_num [show -u (2 * h) + 2 * u h - u h = u h - u (2 * h) by ring]

/-- Scalar dyadic bridge for `p = 1` expressed via `NumericalAnalysis.dyadicRichardson`. -/
theorem doubleStepStageError_two_one_eq_dyadicRichardson (u : ℝ → ℝ) (h : ℝ) :
    doubleStepStageError 2 1 (u h) (u (2 * h)) =
      |dyadicRichardson 2 u (2 * h) - u h| :=
  doubleStepStageError_two_one_eq_richardsonCombine u h

/-! #### Concrete `Fin 2 → ℝ` Witnesses (`s = 3, k = 2, p = 2`) -/

/-- Concrete `Fin 2 → ℝ` witness with `s = 3` stages, `k = 2`, and `p = 2`: computes exact
stage errors `0, 1, 2` for `doubleStepStageError`, `doubleStepFastError = 2`, and the
corresponding WRMS values for weight `w = ![1, 2]`. -/
theorem doubleStepFastError_finTwo_witness :
    let v_h : Fin 3 → Fin 2 → ℝ := ![![1, 2], ![3, -1], ![4, 7]]
    let v_kh : Fin 3 → Fin 2 → ℝ := ![![1, 2], ![0, 2], ![1, 1]]
    let w : Fin 2 → ℝ := ![1, 2]
    doubleStepStageError 2 2 (v_h 0) (v_kh 0) = 0 ∧
      doubleStepStageError 2 2 (v_h 1) (v_kh 1) = 1 ∧
      doubleStepStageError 2 2 (v_h 2) (v_kh 2) = 2 ∧
      doubleStepFastError 2 2 v_h v_kh = 2 ∧
      doubleStepStageErrorWRMS w 2 2 (v_h 2) (v_kh 2) = 1 ∧
      doubleStepFastErrorWRMS w 2 2 v_h v_kh = 1 := by
  intro v_h v_kh w
  have hnorm0 : ‖v_h 0 - v_kh 0‖ = 0 := by
    have hzero : v_h 0 - v_kh 0 = 0 := by
      ext j
      fin_cases j <;> norm_num [v_h, v_kh]
    rw [hzero, norm_zero]
  have hnorm1 : ‖v_h 1 - v_kh 1‖ = 3 := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ ?_
      fin_cases j <;> norm_num [v_h, v_kh]
    · simpa [v_h, v_kh] using norm_le_pi_norm (v_h 1 - v_kh 1) 0
  have hnorm2 : ‖v_h 2 - v_kh 2‖ = 6 := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ ?_
      fin_cases j <;> norm_num [v_h, v_kh]
    · have hle := norm_le_pi_norm (v_h 2 - v_kh 2) 1
      have h6 : ‖(v_h 2 - v_kh 2) 1‖ = 6 := by norm_num [v_h, v_kh]
      linarith
  have hs0 : doubleStepStageError 2 2 (v_h 0) (v_kh 0) = 0 := by
    rw [doubleStepStageError_two (by norm_num), hnorm0]; norm_num
  have hs1 : doubleStepStageError 2 2 (v_h 1) (v_kh 1) = 1 := by
    rw [doubleStepStageError_two (by norm_num), hnorm1]; norm_num
  have hs2 : doubleStepStageError 2 2 (v_h 2) (v_kh 2) = 2 := by
    rw [doubleStepStageError_two (by norm_num), hnorm2]; norm_num
  have hfast : doubleStepFastError 2 2 v_h v_kh = 2 := by
    rw [doubleStepFastError_of_pos (by norm_num : 0 < 3)]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i
      · exact hs0.le.trans (by norm_num)
      · exact hs1.le.trans (by norm_num)
      · exact hs2.le
    · have hle := Finset.le_sup' (fun i ↦ doubleStepStageError 2 2 (v_h i) (v_kh i))
        (Finset.mem_univ (2 : Fin 3))
      exact hs2.symm.le.trans hle
  have hw0 : doubleStepStageErrorWRMS w 2 2 (v_h 0) (v_kh 0) = 0 := by
    rw [doubleStepStageErrorWRMS_apply, wrmsNorm_def, Fin.sum_univ_two]
    norm_num [v_h, v_kh, w]
  have hw1_lt : doubleStepStageErrorWRMS w 2 2 (v_h 1) (v_kh 1) < 1 := by
    rw [doubleStepStageErrorWRMS_apply, wrmsNorm_def, Fin.sum_univ_two]
    have hcoeff : |1 / ((2 : ℝ) ^ 2 - 1)| = 1 / 3 := by norm_num
    have hrad : ((2 : ℕ) : ℝ)⁻¹ * (((v_h 1 - v_kh 1) 0 / w 0) ^ 2 +
        ((v_h 1 - v_kh 1) 1 / w 1) ^ 2) < 3 ^ 2 := by
      norm_num [v_h, v_kh, w]
    have hsqrt : Real.sqrt (((2 : ℕ) : ℝ)⁻¹ * (((v_h 1 - v_kh 1) 0 / w 0) ^ 2 +
        ((v_h 1 - v_kh 1) 1 / w 1) ^ 2)) < 3 :=
      (Real.sqrt_lt' (by norm_num)).mpr hrad
    rw [hcoeff]
    linarith
  have hw2 : doubleStepStageErrorWRMS w 2 2 (v_h 2) (v_kh 2) = 1 := by
    rw [doubleStepStageErrorWRMS_apply, wrmsNorm_def, Fin.sum_univ_two]
    have hcoeff : |1 / ((2 : ℝ) ^ 2 - 1)| = 1 / 3 := by norm_num
    have hrad : ((2 : ℕ) : ℝ)⁻¹ * (((v_h 2 - v_kh 2) 0 / w 0) ^ 2 +
        ((v_h 2 - v_kh 2) 1 / w 1) ^ 2) = 3 ^ 2 := by
      norm_num [v_h, v_kh, w]
    rw [hcoeff, hrad, Real.sqrt_sq (by norm_num)]
    norm_num
  have hfast_w : doubleStepFastErrorWRMS w 2 2 v_h v_kh = 1 := by
    rw [doubleStepFastErrorWRMS_of_pos (by norm_num : 0 < 3)]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i
      · exact hw0.le.trans zero_le_one
      · exact hw1_lt.le
      · exact hw2.le
    · have hle := Finset.le_sup' (fun i ↦ doubleStepStageErrorWRMS w 2 2 (v_h i) (v_kh i))
        (Finset.mem_univ (2 : Fin 3))
      exact hw2.symm.le.trans hle
  exact ⟨hs0, hs1, hs2, hfast, hw2, hfast_w⟩

/-- Concrete exact leading-order witness on `Fin 2 → ℝ` for `k = 2`, `p = 2`, `h = 1 / 2`. -/
theorem doubleStepStageError_finTwo_exact_witness :
    let vExact : Fin 2 → ℝ := ![1, 1]
    let C : Fin 2 → ℝ := ![3, 6]
    let v_h : Fin 2 → ℝ := vExact + ((1 / 2 : ℝ) ^ 2) • C
    let v_kh : Fin 2 → ℝ := vExact + ((2 * (1 / 2 : ℝ)) ^ 2) • C
    doubleStepStageError 2 2 v_h v_kh = ‖v_h - vExact‖ ∧ ‖v_h - vExact‖ = 3 / 2 := by
  intro vExact C v_h v_kh
  have hex := doubleStepStageError_exact_leading (E := Fin 2 → ℝ) (k := 2) (h := 1 / 2) (p := 2)
    (by norm_num) (v_h := v_h) (v_kh := v_kh) rfl rfl
  have hC : ‖C‖ = 6 := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ ?_
      fin_cases j <;> norm_num [C]
    · simpa [C] using norm_le_pi_norm C 1
  refine ⟨hex.1, ?_⟩
  rw [hex.2, hC]
  norm_num

end DoubleStepRichardson

end Papers.arxiv_2510_14964

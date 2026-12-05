module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.07134/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2503_07134.HybridMultiprocessCasesAB
public import Papers.arxiv_2503_07134.HybridMultiprocessSetup
public import Papers.arxiv_2503_07134.MultiprocessDefs
public import Papers.arxiv_2503_07134.Partitions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On

/-!
# Hybrid Investment Multiprocess: Cases (c) and (d)

This module formalizes Cases `(c)` (`0 < x₀ < 1`, `T > T_crit`) and `(d)` (`0 < x₀ < 1`,
`T = T_crit`) of the hybrid investment multiprocess example (`AbschnittBeispielhybrid`,
`2-2-PMP.tex:139-173`, and `AbschnittBeispielhybrid1`, `2-4-Arrow.tex:69-75`) of Nico Tauchnitz's
monograph *Optimal control problems with free right end point* (`arXiv:2503.07134v1`) under
standard Lean axioms, and re-exports `HybridMultiprocessSetup` and `HybridMultiprocessCasesAB`.

## Main declarations

* `hybridStateC`, `hybridCtrlC`, `hybridAdjointC`, `hybridCaseCD_admissible`,
  `hybridCaseCD_objective`, `hybridCaseCD_pmp`, `hybridCaseCD_arrow_fails`: candidate
  `(z_*, w_*, C_*)` for Cases `(c)` and `(d)`, admissibility, objective value, PMP verification,
  and Arrow concavity failure at `z_*(σ) = 1`.
* `hybridStateDVar`, `hybridCtrlDVar`, `hybridCtrlDVar_eq_tauchnitz`, `hybridCaseD_tCrit_values`,
  `hybridCaseD_var_admissible`, `hybridCaseD_var_dist_and_obj`,
  `hybridCaseD_yStar_not_isStrongLocalMin`, `hybridCaseD_arrow_fails_yStar`: explicit
  needle-and-mode variation `(yₙ, vₙ, Bₙ)` refuting `IsStrongLocalMin` for `(y_*, v_*, B_*)` in
  Case `(d)` and Arrow concavity failure at `y_*(σ) = 1`.

## Source correspondence

* `2-2-PMP.tex` (`AbschnittBeispielhybrid`, lines 139–173).
* `2-4-Arrow.tex` (`AbschnittBeispielhybrid1`, lines 69–75).

## Formalization notes

See `HybridMultiprocessSetup` for the `2-2-PMP.tex:100,103` switching errata.
-/

public section

namespace Papers.arxiv_2503_07134

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Cases (c) and (d) Candidate `(z_*, w_*, C_*)` -/

section CaseCD

/-- Case `(c)` / `(d)` candidate trajectory `z_*(t)` (`2-2-PMP.tex:142-145`). -/
noncomputable def hybridStateC (α T x₀ t : ℝ) : ℝ :=
  if t < hybridSigma α x₀ then
    (hybridW α x₀ t) ^ (1 / (1 - α))
  else if t < hybridTau1 T then
    Real.exp (t - hybridSigma α x₀)
  else
    Real.exp (hybridTau1 T - hybridSigma α x₀)

/-- Case `(c)` / `(d)` candidate control `w_*(t)` (`2-2-PMP.tex:146-147`). -/
noncomputable def hybridCtrlC (T t : ℝ) : ℝ :=
  if t < hybridTau1 T then 1 else 0

/-- Case `(c)` / `(d)` adjoint trajectory `p_c(t)`. -/
noncomputable def hybridAdjointC (α T x₀ t : ℝ) : ℝ :=
  if t < hybridSigma α x₀ then
    Real.exp (hybridTau1 T - hybridSigma α x₀) * (hybridW α x₀ t) ^ (-α / (1 - α))
  else if t < hybridTau1 T then
    Real.exp (hybridTau1 T - t)
  else
    T - t

private lemma hybridCD_params {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hx₀ : 0 < x₀)
    (hx₁ : x₀ < 1) (hT : hybridTCrit α x₀ ≤ T) :
    0 < hybridSigma α x₀ ∧ hybridSigma α x₀ < hybridTau1 T ∧ 1 < T ∧
      hybridTau1 T < T ∧ hybridSigma α x₀ < T ∧ 0 < T ∧ 0 < 1 - α := by
  have h0σ : 0 < hybridSigma α x₀ := hybridSigma_pos hα₁ hx₀ hx₁
  have hστ₁ : hybridSigma α x₀ < hybridTau1 T := hybridSigma_lt_tau1_of_tCrit_le hα₀ hα₁ hT
  have h1T : 1 < T :=
    (le_max_left _ _).trans_lt ((hybridTCrit_gt_bounds hα₀ hα₁ hx₀ hx₁).trans_le hT)
  have hτ₁T : hybridTau1 T < T := by rw [hybridTau1_apply]; linarith
  exact ⟨h0σ, hστ₁, h1T, hτ₁T, hστ₁.trans hτ₁T, zero_lt_one.trans h1T, sub_pos.mpr hα₁⟩

private lemma hybridCaseCD_pos_and_ge {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hx₀ : 0 < x₀)
    (hx₁ : x₀ < 1) (hT : hybridTCrit α x₀ ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x₀ ≤ hybridStateC α T x₀ t ∧
    (t < hybridSigma α x₀ → hybridStateC α T x₀ t < 1) ∧
    (hybridSigma α x₀ ≤ t → 1 ≤ hybridStateC α T x₀ t) := by
  have hστ₁ : hybridSigma α x₀ < hybridTau1 T := hybridSigma_lt_tau1_of_tCrit_le hα₀ hα₁ hT
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hx₀_eq : (hybridW α x₀ 0) ^ (1 / (1 - α)) = x₀ := by
    rw [hybridW_apply, mul_zero, zero_add, ← Real.rpow_mul hx₀.le,
      mul_one_div_cancel h1α.ne', Real.rpow_one]
  dsimp [hybridStateC]
  split_ifs with hσ _
  · have hW0 : hybridW α x₀ 0 ≤ hybridW α x₀ t := by
      rw [hybridW_apply, hybridW_apply]; nlinarith [ht.1]
    have hWσ : hybridW α x₀ t < 1 := by
      calc hybridW α x₀ t < hybridW α x₀ (hybridSigma α x₀) := by
            rw [hybridW_apply, hybridW_apply]; nlinarith
        _ = 1 := hybridW_sigma hα₁
    have h_lb : x₀ ≤ (hybridW α x₀ t) ^ (1 / (1 - α)) :=
      hx₀_eq.symm.trans_le
        (Real.rpow_le_rpow (hybridW_pos hα₁ hx₀ le_rfl).le hW0 (div_pos zero_lt_one h1α).le)
    refine ⟨h_lb,
      fun _ ↦ Real.rpow_lt_one (hybridW_pos hα₁ hx₀ ht.1).le hWσ (div_pos zero_lt_one h1α),
      fun hge ↦ (hσ.not_ge hge).elim⟩
  · have h1le : 1 ≤ Real.exp (t - hybridSigma α x₀) :=
      Real.one_le_exp (sub_nonneg.mpr (not_lt.mp hσ))
    exact ⟨hx₁.le.trans h1le, fun hlt ↦ (hσ hlt).elim, fun _ ↦ h1le⟩
  · have h1le : 1 ≤ Real.exp (hybridTau1 T - hybridSigma α x₀) :=
      Real.one_le_exp (sub_nonneg.mpr hστ₁.le)
    exact ⟨hx₁.le.trans h1le, fun hlt ↦ (hσ hlt).elim, fun _ ↦ h1le⟩

theorem hybridCaseCD_admissible {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hx₀ : 0 < x₀)
    (hx₁ : x₀ < 1) (hT : hybridTCrit α x₀ ≤ T) :
    (hybridInvestmentProblem α T x₀).IsAdmissible (hybridStateC α T x₀)
      (fun _ ↦ hybridCtrlC T)
      (switch10Partition (hybridSigma α x₀) T (hybridSigma_pos hα₁ hx₀ hx₁)
        ((hybridSigma_lt_tau1_of_tCrit_le hα₀ hα₁ hT).trans (hybridTau1_lt T))) := by
  obtain ⟨h0σ, hστ₁, _, hτ₁T, hσT, hT_pos, h1α⟩ := hybridCD_params hα₀ hα₁ hx₀ hx₁ hT
  have hW_pos0 : ∀ t ∈ Icc 0 (hybridSigma α x₀), 0 < hybridW α x₀ t :=
    fun _ ht ↦ hybridW_pos hα₁ hx₀ ht.1
  erw [MultiprocessProblem.isAdmissible_iff]
  refine ⟨hT_pos, ?_, fun s ↦ ⟨?_, fun t _ ↦ ?_⟩, ?_, fun t ht ↦ ?_⟩
  · have hcont1 : ContinuousOn (fun t ↦ (hybridW α x₀ t) ^ (1 / (1 - α)))
        (Icc 0 (hybridSigma α x₀)) := by
      simp_rw [hybridW_apply]
      exact ((continuous_const.mul continuous_id).add continuous_const).continuousOn.rpow_const
        fun t ht ↦ Or.inl (by simpa [hybridW_apply] using (hW_pos0 t ht).ne')
    have hcont2 : ContinuousOn (fun t ↦ Real.exp (t - hybridSigma α x₀))
        (Icc (hybridSigma α x₀) (hybridTau1 T)) :=
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn
    have hc11 : ContDiffOn ℝ 1 (fun t ↦ (hybridW α x₀ t) ^ (1 / (1 - α)))
        (Icc 0 (hybridSigma α x₀)) := by
      simp_rw [hybridW_apply]
      exact hybridContDiffOn_rpow_linear_pos fun t ht ↦ hybridW_apply α x₀ t ▸ hW_pos0 t ht
    have hc12 : ContDiffOn ℝ 1 (fun t ↦ Real.exp (t - hybridSigma α x₀))
        (Icc (hybridSigma α x₀) (hybridTau1 T)) :=
      (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)).contDiffOn
    have hm1 : (hybridW α x₀ (hybridSigma α x₀)) ^ (1 / (1 - α)) =
        Real.exp (hybridSigma α x₀ - hybridSigma α x₀) := by
      rw [hybridW_sigma hα₁, sub_self, Real.exp_zero, Real.one_rpow]
    exact hybridIsPiecewiseC1On_splice3 h0σ hστ₁ hτ₁T hcont1 hcont2 continuousOn_const
      hc11 hc12 contDiffOn_const hm1 rfl
  · exact hybridIsPiecewiseContinuousOn_step2 (h0σ.trans hστ₁) hτ₁T
  · rw [hybridInvestmentProblem_U]; dsimp [hybridCtrlC]; split_ifs <;> simp [zero_le_one]
  · simp only [hybridStateC, hybridInvestmentProblem_t₀, hybridInvestmentProblem_x₀,
      ite_eq_left h0σ, hybridW_apply, mul_zero, zero_add, ← Real.rpow_mul hx₀.le]
    rw [mul_one_div_cancel h1α.ne', Real.rpow_one]
  · rw [hybridInvestmentProblem_t₀, hybridInvestmentProblem_t₁] at ht
    change pwDeriv (hybridStateC α T x₀) T t =
      partitionCompose (switch10Partition (hybridSigma α x₀) T h0σ hσT)
        (hybridInvestmentProblem α T x₀).φ t (hybridStateC α T x₀ t) (fun _ ↦ hybridCtrlC T t)
    have hd1 : ∀ u ∈ Icc 0 (hybridSigma α x₀),
        HasDerivAt (fun s ↦ (hybridW α x₀ s) ^ (1 / (1 - α)))
          ((hybridW α x₀ u) ^ (α / (1 - α))) u := fun u hu ↦ by
      have h := hybridHasDerivAt_const_mul_rpow_linear (A := 1) (c := 1 - α)
        (d := x₀ ^ (1 - α)) (p := 1 / (1 - α)) (t := u) (hybridW_apply α x₀ u ▸ hW_pos0 u hu)
      rw [← hybridW_apply α x₀ u] at h
      convert h using 1
      · ext s; simp [hybridW_apply]
      · have hexp : 1 / (1 - α) - 1 = α / (1 - α) := by field_simp [h1α.ne']; ring
        rw [one_mul, div_mul_cancel₀ _ h1α.ne', one_mul, hexp]
    have hd2 : ∀ u ∈ Icc (hybridSigma α x₀) (hybridTau1 T),
        HasDerivAt (fun s ↦ Real.exp (s - hybridSigma α x₀))
          (Real.exp (u - hybridSigma α x₀)) u := fun u _ ↦
      ((hasDerivAt_id' u).sub_const (hybridSigma α x₀)).exp.congr_deriv (mul_one _)
    have hpw := hybridPwDeriv_splice3 h0σ hστ₁ hτ₁T hd1 hd2
      (fun u _ ↦ hasDerivAt_const u (Real.exp (hybridTau1 T - hybridSigma α x₀))) ht
    change pwDeriv (hybridStateC α T x₀) T t = _ at hpw
    rw [hpw]
    rcases lt_or_ge t (hybridSigma α x₀) with hσ | hσ
    · rw [partitionCompose_apply_of_mem _ _
        (show t ∈ (switch10Partition (hybridSigma α x₀) T h0σ hσT).part 1 from ⟨ht.1, hσ⟩),
        hybridInvestmentProblem_φ]
      dsimp [hybridStateC, hybridCtrlC]
      rw [ite_eq_left hσ, ite_eq_left hσ, ite_eq_left (hσ.trans hστ₁), one_mul]
      have hWt_pos : 0 < hybridW α x₀ t := hybridW_pos hα₁ hx₀ ht.1
      rw [← Real.rpow_mul hWt_pos.le, show (1 / (1 - α)) * α = α / (1 - α) by ring]
    · rw [partitionCompose_apply_of_mem _ _
        (show t ∈ (switch10Partition (hybridSigma α x₀) T h0σ hσT).part 0 from ⟨hσ, ht.2⟩),
        hybridInvestmentProblem_φ]
      dsimp [hybridStateC, hybridCtrlC]
      rw [ite_eq_right hσ.not_gt, ite_eq_right hσ.not_gt]
      split_ifs <;> ring

theorem hybridCaseCD_objective {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hx₀ : 0 < x₀)
    (hx₁ : x₀ < 1) (hT : hybridTCrit α x₀ ≤ T) :
    (hybridInvestmentProblem α T x₀).objective (hybridStateC α T x₀)
      (fun _ ↦ hybridCtrlC T)
      (switch10Partition (hybridSigma α x₀) T (hybridSigma_pos hα₁ hx₀ hx₁)
        ((hybridSigma_lt_tau1_of_tCrit_le hα₀ hα₁ hT).trans (hybridTau1_lt T))) =
        -Real.exp (hybridTau1 T - hybridSigma α x₀) := by
  obtain ⟨h0σ, hστ₁, _, hτ₁T, hσT, hT_pos, _⟩ := hybridCD_params hα₀ hα₁ hx₀ hx₁ hT
  have h0τ₁ : 0 < hybridTau1 T := h0σ.trans hστ₁
  let A := switch10Partition (hybridSigma α x₀) T h0σ hσT
  let c : ℝ := -Real.exp (hybridTau1 T - hybridSigma α x₀)
  have heq : EqOn
      (fun t ↦ partitionCompose A (hybridInvestmentProblem α T x₀).f t
        (hybridStateC α T x₀ t) (fun _ ↦ hybridCtrlC T t))
      (fun t ↦ if t < hybridTau1 T then 0 else c) (Icc 0 T) := fun t ht ↦ by
    dsimp only
    rcases lt_or_ge t (hybridSigma α x₀) with hσ | hσ
    · rw [partitionCompose_apply_of_mem A _ (show t ∈ A.part 1 from ⟨ht.1, hσ⟩),
        hybridInvestmentProblem_f]
      dsimp [hybridCtrlC]
      rw [ite_eq_left (hσ.trans hστ₁), ite_eq_left (hσ.trans hστ₁)]
      ring
    · rw [partitionCompose_apply_of_mem A _ (show t ∈ A.part 0 from ⟨hσ, ht.2⟩),
        hybridInvestmentProblem_f]
      dsimp [hybridStateC, hybridCtrlC, c]
      rw [ite_eq_right hσ.not_gt]
      split_ifs <;> ring
  erw [MultiprocessProblem.objective_apply]
  change (∫ t in (0 : ℝ)..T, partitionCompose A (hybridInvestmentProblem α T x₀).f t
    (hybridStateC α T x₀ t) (fun _ ↦ hybridCtrlC T t)) =
      -Real.exp (hybridTau1 T - hybridSigma α x₀)
  rw [intervalIntegral.integral_congr (heq.mono (uIcc_of_le hT_pos.le).le)]
  have hi1 : IntervalIntegrable (fun t ↦ if t < hybridTau1 T then (0 : ℝ) else c)
      volume 0 (hybridTau1 T) :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae <| by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards
        [show ∀ᵐ t ∂volume, t ≠ hybridTau1 T by simp [ae_iff, measure_singleton]]
        with t hne ht
      rw [uIoc_of_le h0τ₁.le] at ht
      simp [lt_of_le_of_ne ht.2 hne]
  have hi2 : IntervalIntegrable (fun t ↦ if t < hybridTau1 T then (0 : ℝ) else c)
      volume (hybridTau1 T) T :=
    (intervalIntegrable_const (c := c)).congr fun t ht ↦ by
      rw [uIoc_of_le hτ₁T.le] at ht; simp [not_lt.mpr ht.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hI1 : ∫ t in (0 : ℝ)..hybridTau1 T, (if t < hybridTau1 T then (0 : ℝ) else c) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ))]
    · simp
    · filter_upwards
        [show ∀ᵐ t ∂volume, t ≠ hybridTau1 T by simp [ae_iff, measure_singleton]]
        with t hne ht
      rw [uIoc_of_le h0τ₁.le] at ht
      simp [lt_of_le_of_ne ht.2 hne]
  have hI2 : ∫ t in hybridTau1 T..T, (if t < hybridTau1 T then (0 : ℝ) else c) = c := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ c)]
    · rw [intervalIntegral.integral_const, smul_eq_mul,
        show T - hybridTau1 T = 1 by rw [hybridTau1_apply]; ring, one_mul]
    · intro t ht; dsimp only; rw [uIcc_of_le hτ₁T.le] at ht; simp [not_lt.mpr ht.1]
  rw [hI1, hI2, zero_add]

theorem hybridCaseCD_pmp {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hx₀ : 0 < x₀)
    (hx₁ : x₀ < 1) (hT : hybridTCrit α x₀ ≤ T) :
    let P := hybridInvestmentProblem α T x₀
    let A := switch10Partition (hybridSigma α x₀) T (hybridSigma_pos hα₁ hx₀ hx₁)
      ((hybridSigma_lt_tau1_of_tCrit_le hα₀ hα₁ hT).trans (hybridTau1_lt T))
    let p := hybridAdjointC α T x₀
    TauCeti.IsPiecewiseC1On p 0 T ∧
    (∀ t ∈ Icc 0 T, pwDeriv p T t =
      -gradient (fun x ↦ multiprocessPontryagin P A t x (fun _ ↦ hybridCtrlC T t) (p t))
        (hybridStateC α T x₀ t)) ∧
    p T = 0 ∧
    (∀ t ∈ Icc 0 T,
      (∀ s : Fin 2, ∀ v ∈ P.U s,
        multiprocessModePontryagin P s t (hybridStateC α T x₀ t) v (p t) ≤
          multiprocessPontryagin P A t (hybridStateC α T x₀ t) (fun _ ↦ hybridCtrlC T t) (p t)) ∧
      multiprocessPontryagin P A t (hybridStateC α T x₀ t) (fun _ ↦ hybridCtrlC T t) (p t) =
        multiprocessHamiltonian P t (hybridStateC α T x₀ t) (p t)) := by
  obtain ⟨h0σ, hστ₁, _, hτ₁T, hσT, _, h1α⟩ := hybridCD_params hα₀ hα₁ hx₀ hx₁ hT
  let A := switch10Partition (hybridSigma α x₀) T h0σ hσT
  let E_c : ℝ := Real.exp (hybridTau1 T - hybridSigma α x₀)
  let g₁ : ℝ → ℝ := fun t ↦ E_c * (hybridW α x₀ t) ^ (-α / (1 - α))
  let g₂ : ℝ → ℝ := fun t ↦ Real.exp (hybridTau1 T - t)
  let g₃ : ℝ → ℝ := fun t ↦ T - t
  have hW_pos0 : ∀ t ∈ Icc 0 (hybridSigma α x₀), 0 < hybridW α x₀ t :=
    fun _ ht ↦ hybridW_pos hα₁ hx₀ ht.1
  have hm1 : g₁ (hybridSigma α x₀) = g₂ (hybridSigma α x₀) := by
    dsimp [g₁, g₂, E_c]; rw [hybridW_sigma hα₁, Real.one_rpow, mul_one]
  have hm2 : g₂ (hybridTau1 T) = g₃ (hybridTau1 T) := by
    dsimp [g₂, g₃]; rw [sub_self, Real.exp_zero, hybridTau1_apply]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcont1 : ContinuousOn g₁ (Icc 0 (hybridSigma α x₀)) := by
      dsimp only [g₁]; simp_rw [hybridW_apply]
      exact continuousOn_const.mul
        (((continuous_const.mul continuous_id).add continuous_const).continuousOn.rpow_const
          fun t ht ↦ Or.inl (by simpa [hybridW_apply] using (hW_pos0 t ht).ne'))
    have hcont2 : ContinuousOn g₂ (Icc (hybridSigma α x₀) (hybridTau1 T)) :=
      (Real.continuous_exp.comp (continuous_const.sub continuous_id)).continuousOn
    have hcont3 : ContinuousOn g₃ (Icc (hybridTau1 T) T) :=
      (continuous_const.sub continuous_id).continuousOn
    have hc11 : ContDiffOn ℝ 1 g₁ (Icc 0 (hybridSigma α x₀)) := by
      dsimp only [g₁]; simp_rw [hybridW_apply]
      exact contDiffOn_const.mul
        (hybridContDiffOn_rpow_linear_pos fun t ht ↦ hybridW_apply α x₀ t ▸ hW_pos0 t ht)
    have hc12 : ContDiffOn ℝ 1 g₂ (Icc (hybridSigma α x₀) (hybridTau1 T)) :=
      (Real.contDiff_exp.comp (contDiff_const.sub contDiff_id)).contDiffOn
    have hc13 : ContDiffOn ℝ 1 g₃ (Icc (hybridTau1 T) T) :=
      (contDiff_const.sub contDiff_id).contDiffOn
    exact hybridIsPiecewiseC1On_splice3 h0σ hστ₁ hτ₁T hcont1 hcont2 hcont3 hc11 hc12 hc13 hm1 hm2
  · intro t ht
    have hd1 : ∀ u ∈ Icc 0 (hybridSigma α x₀),
        HasDerivAt g₁ (-α * g₁ u * (hybridW α x₀ u) ^ (-1 : ℝ)) u := fun u hu ↦ by
      have h := hybridHasDerivAt_const_mul_rpow_linear (A := E_c) (c := 1 - α)
        (d := x₀ ^ (1 - α)) (p := -α / (1 - α)) (t := u) (hybridW_apply α x₀ u ▸ hW_pos0 u hu)
      rw [← hybridW_apply α x₀ u] at h
      convert h using 1
      · ext s; simp [g₁, hybridW_apply]
      · have hexp : -α / (1 - α) - 1 = -α / (1 - α) + (-1 : ℝ) := by ring
        rw [hexp, Real.rpow_add (hW_pos0 u hu)]
        have hc : (-α / (1 - α)) * (1 - α) = -α := by field_simp [h1α.ne']
        dsimp only [g₁]
        exact (calc E_c * (-α / (1 - α)) * (1 - α) *
              (hybridW α x₀ u ^ (-α / (1 - α)) * hybridW α x₀ u ^ (-1 : ℝ))
            = E_c * ((-α / (1 - α)) * (1 - α)) *
                (hybridW α x₀ u ^ (-α / (1 - α)) * hybridW α x₀ u ^ (-1 : ℝ)) := by ring
          _ = -α * (E_c * hybridW α x₀ u ^ (-α / (1 - α))) * hybridW α x₀ u ^ (-1 : ℝ) := by
              rw [hc]; ring).symm
    have hd2 : ∀ u ∈ Icc (hybridSigma α x₀) (hybridTau1 T),
        HasDerivAt g₂ (-g₂ u) u := fun u _ ↦ by
      have h := (Real.hasDerivAt_exp (hybridTau1 T - u)).comp u
        ((hasDerivAt_id u).const_sub (hybridTau1 T))
      exact h.congr_deriv (by dsimp [g₂]; ring)
    have hd3 : ∀ u ∈ Icc (hybridTau1 T) T, HasDerivAt g₃ (-1) u :=
      fun u _ ↦ (hasDerivAt_id u).const_sub T
    have hpw := hybridPwDeriv_splice3 h0σ hστ₁ hτ₁T hd1 hd2 hd3 ht
    change pwDeriv (hybridAdjointC α T x₀) T t = _ at hpw
    rw [hpw]
    rcases lt_or_ge t (hybridSigma α x₀) with hσ | hσ
    · have hgrad : gradient (fun x ↦ multiprocessPontryagin (hybridInvestmentProblem α T x₀)
            A t x (fun _ ↦ hybridCtrlC T t) (hybridAdjointC α T x₀ t))
            (hybridStateC α T x₀ t) =
          ((hybridAdjointC α T x₀ t - 1) * hybridCtrlC T t + 1) *
            (α * (hybridStateC α T x₀ t) ^ (α - 1)) := by
        have heq : (fun x ↦ multiprocessPontryagin (hybridInvestmentProblem α T x₀) A t x
              (fun _ ↦ hybridCtrlC T t) (hybridAdjointC α T x₀ t)) =
            fun x ↦ ((hybridAdjointC α T x₀ t - 1) * hybridCtrlC T t + 1) * (x ^ α) := by
          ext x
          rw [multiprocessPontryagin_apply_of_mem _ A (show t ∈ A.part 1 from ⟨ht.1, hσ⟩),
            hybridModePontryagin_one]
        rw [heq]
        exact hybridGradient_mul_rpow (hx₀.trans_le
          (hybridCaseCD_pos_and_ge hα₀ hα₁ hx₀ hx₁ hT ht).1)
      rw [hgrad]
      dsimp [hybridAdjointC, hybridStateC, hybridCtrlC]
      simp_rw [ite_eq_left hσ, ite_eq_left (hσ.trans hστ₁)]
      have hWt_pos : 0 < hybridW α x₀ t := hybridW_pos hα₁ hx₀ ht.1
      rw [← Real.rpow_mul hWt_pos.le,
        show (1 / (1 - α)) * (α - 1) = -1 by field_simp [h1α.ne']; ring]
      dsimp [g₁, E_c]; ring
    · have hgrad : gradient (fun x ↦ multiprocessPontryagin (hybridInvestmentProblem α T x₀)
            A t x (fun _ ↦ hybridCtrlC T t) (hybridAdjointC α T x₀ t))
            (hybridStateC α T x₀ t) =
          ((hybridAdjointC α T x₀ t - 1) * hybridCtrlC T t + 1) := by
        have heq : (fun x ↦ multiprocessPontryagin (hybridInvestmentProblem α T x₀) A t x
              (fun _ ↦ hybridCtrlC T t) (hybridAdjointC α T x₀ t)) =
            fun x ↦ ((hybridAdjointC α T x₀ t - 1) * hybridCtrlC T t + 1) * x := by
          ext x
          rw [multiprocessPontryagin_apply_of_mem _ A (show t ∈ A.part 0 from ⟨hσ, ht.2⟩),
            hybridModePontryagin_zero]
        rw [heq, hybridGradient_mul_const_id]
      rw [hgrad]
      dsimp [hybridAdjointC, hybridCtrlC, g₂, g₃]
      rw [ite_eq_right hσ.not_gt, ite_eq_right hσ.not_gt]
      split_ifs <;> ring
  · simp [hybridAdjointC, not_lt.mpr hσT.le, not_lt.mpr hτ₁T.le]
  · intro t ht
    have hbd := hybridCaseCD_pos_and_ge hα₀ hα₁ hx₀ hx₁ hT ht
    have hx_pos : 0 < hybridStateC α T x₀ t := hx₀.trans_le hbd.1
    rcases lt_or_ge t (hybridSigma α x₀) with hσ | hσ
    · have hx_lt : hybridStateC α T x₀ t < 1 := hbd.2.1 hσ
      have hmax_x : max (hybridStateC α T x₀ t) ((hybridStateC α T x₀ t) ^ α) =
          (hybridStateC α T x₀ t) ^ α := by
        rw [hybridMaxState_eq_ite hα₀ hα₁ hx_pos, ite_eq_left hx_lt]
      have hWt_pos : 0 < hybridW α x₀ t := hybridW_pos hα₁ hx₀ ht.1
      have hWt_lt : hybridW α x₀ t < 1 := by
        calc hybridW α x₀ t < hybridW α x₀ (hybridSigma α x₀) := by
              rw [hybridW_apply, hybridW_apply]; nlinarith
          _ = 1 := hybridW_sigma hα₁
      have hp_gt : 1 ≤ hybridAdjointC α T x₀ t := by
        dsimp [hybridAdjointC]
        rw [ite_eq_left hσ]
        have h1 : 1 ≤ Real.exp (hybridTau1 T - hybridSigma α x₀) :=
          Real.one_le_exp (sub_nonneg.mpr hστ₁.le)
        have h2 : 1 ≤ (hybridW α x₀ t) ^ (-α / (1 - α)) := by
          have := Real.rpow_le_rpow_of_nonpos hWt_pos hWt_lt.le
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα₀.le) h1α.le)
          simpa using this
        exact one_le_mul_of_one_le_of_one_le h1 h2
      have h_eq : multiprocessPontryagin (hybridInvestmentProblem α T x₀) A t
            (hybridStateC α T x₀ t) (fun _ ↦ hybridCtrlC T t) (hybridAdjointC α T x₀ t) =
          max (hybridAdjointC α T x₀ t) 1 *
            max (hybridStateC α T x₀ t) ((hybridStateC α T x₀ t) ^ α) := by
        rw [multiprocessPontryagin_apply_of_mem _ A (show t ∈ A.part 1 from ⟨ht.1, hσ⟩),
          hybridModePontryagin_one, hmax_x, max_eq_left hp_gt]
        dsimp [hybridCtrlC]
        rw [ite_eq_left (hσ.trans hστ₁)]; ring
      rw [hybridHamiltonian_eq _ _ _ _ _ _ hx_pos, h_eq]
      exact ⟨fun s v hv ↦ hybridPontryagin_le_max_mul hx_pos hv s, rfl⟩
    · have hx_ge : 1 ≤ hybridStateC α T x₀ t := hbd.2.2 hσ
      have hmax_x : max (hybridStateC α T x₀ t) ((hybridStateC α T x₀ t) ^ α) =
          hybridStateC α T x₀ t := by
        rw [hybridMaxState_eq_ite hα₀ hα₁ hx_pos, ite_eq_right (not_lt.mpr hx_ge)]
      have hp_cmp : (hybridAdjointC α T x₀ t - 1) * hybridCtrlC T t + 1 =
          max (hybridAdjointC α T x₀ t) 1 := by
        dsimp [hybridAdjointC, hybridCtrlC]
        rw [ite_eq_right hσ.not_gt]
        split_ifs with hτ₁
        · rw [max_eq_left (Real.one_le_exp (sub_pos.mpr hτ₁).le)]; ring
        · have hle : T - t ≤ 1 := by rw [hybridTau1_apply] at hτ₁; linarith
          rw [max_eq_right hle]; ring
      have h_eq : multiprocessPontryagin (hybridInvestmentProblem α T x₀) A t
            (hybridStateC α T x₀ t) (fun _ ↦ hybridCtrlC T t) (hybridAdjointC α T x₀ t) =
          max (hybridAdjointC α T x₀ t) 1 *
            max (hybridStateC α T x₀ t) ((hybridStateC α T x₀ t) ^ α) := by
        rw [multiprocessPontryagin_apply_of_mem _ A (show t ∈ A.part 0 from ⟨hσ, ht.2⟩),
          hybridModePontryagin_zero, hmax_x, hp_cmp]
      rw [hybridHamiltonian_eq _ _ _ _ _ _ hx_pos, h_eq]
      exact ⟨fun s v hv ↦ hybridPontryagin_le_max_mul hx_pos hv s, rfl⟩

/-- **Arrow failure in Cases `(c)` and `(d)`** (`2-4-Arrow.tex:69-71`): since `z_*(σ) = 1`,
`ℋ^M(σ, ·, p(σ))` is not concave on any ball `ball (z_*(σ)) γ`. -/
theorem hybridCaseCD_arrow_fails {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hT : hybridTCrit α x₀ ≤ T) (p : ℝ → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ¬ ConcaveOn ℝ (Metric.ball (hybridStateC α T x₀ (hybridSigma α x₀)) γ)
      (fun x ↦ multiprocessHamiltonian (hybridInvestmentProblem α T x₀) (hybridSigma α x₀) x
        (p (hybridSigma α x₀))) := by
  have hστ₁ : hybridSigma α x₀ < hybridTau1 T := hybridSigma_lt_tau1_of_tCrit_le hα₀ hα₁ hT
  have hz : hybridStateC α T x₀ (hybridSigma α x₀) = 1 := by
    dsimp [hybridStateC]
    rw [ite_eq_right (lt_irrefl _), ite_eq_left hστ₁, sub_self, Real.exp_zero]
  rw [hz]
  exact hybridHamiltonian_not_concaveOn_at_one hα₀ hα₁ hγ

end CaseCD

/-! ### Case (d): Non-Optimality of `(y_*, v_*, B_*)` -/

section CaseD

/-- Variation state trajectory `yₙ(t)` in Case `(d)` (`2-2-PMP.tex:157-161`). -/
noncomputable def hybridStateDVar (α x₀ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if t < hybridSigma α x₀ then
    (hybridW α x₀ t) ^ (1 / (1 - α))
  else if t < hybridSigma α x₀ + 1 / (n : ℝ) then
    Real.exp (t - hybridSigma α x₀)
  else
    Real.exp (1 / (n : ℝ))

/-- Variation control `vₙ(t)` in Case `(d)` (`2-2-PMP.tex:157`). -/
noncomputable def hybridCtrlDVar (α x₀ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if t < hybridSigma α x₀ + 1 / (n : ℝ) then 1 else 0

lemma hybridCtrlDVar_eq_tauchnitz {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hT : T = hybridTCrit α x₀) {n : ℕ} (hn : α / (1 - α) < n) (t : ℝ) :
    hybridCtrlDVar α x₀ n t = hybridCtrlB α T x₀ t +
      (Ico (hybridSigma α x₀) (hybridSigma α x₀ + 1 / (n : ℝ))).indicator
        (fun s ↦ hybridCtrlC T s - hybridCtrlB α T x₀ s) t := by
  have hτ2σ : hybridTau2 α T x₀ = hybridSigma α x₀ := (hybridTau2_eq_sigma_iff hα₀ hα₁).mpr hT
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hn_pos : (0 : ℝ) < n := (div_pos hα₀ h1α).trans hn
  have hτ₁_sub_σ : hybridTau1 T - hybridSigma α x₀ = (1 - α) / α := by
    rw [hybridTau1_apply, hybridSigma_apply, hT, hybridTCrit_apply]
    field_simp [hα₀.ne', h1α.ne']; ring
  have h1n_lt : 1 / (n : ℝ) < (1 - α) / α := by
    rw [div_lt_div_iff₀ hn_pos hα₀, one_mul, mul_comm (1 - α)]
    exact (div_lt_iff₀ h1α).mp hn
  have hσn_lt_τ₁ : hybridSigma α x₀ + 1 / (n : ℝ) < hybridTau1 T := by linarith
  dsimp [hybridCtrlDVar, hybridCtrlC]
  simp_rw [hybridCtrlB_apply, hτ2σ]
  by_cases hmem : t ∈ Ico (hybridSigma α x₀) (hybridSigma α x₀ + 1 / (n : ℝ))
  · rw [Set.indicator_of_mem hmem, ite_eq_left hmem.2, ite_eq_right hmem.1.not_gt,
      ite_eq_left (hmem.2.trans hσn_lt_τ₁)]
    ring
  · rw [Set.indicator_of_notMem hmem, add_zero]
    simp only [mem_Ico, not_and, not_lt] at hmem
    rcases lt_or_ge t (hybridSigma α x₀) with hlt | hge
    · rw [ite_eq_left (hlt.trans (lt_add_of_pos_right _ (one_div_pos.mpr hn_pos))), ite_eq_left hlt]
    · rw [ite_eq_right (not_lt.mpr (hmem hge)), ite_eq_right hge.not_gt]

lemma hybridCaseD_tCrit_values {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hT : T = hybridTCrit α x₀) :
    hybridTau2 α T x₀ = hybridSigma α x₀ ∧
    T - hybridSigma α x₀ = 1 / α ∧
    hybridTau1 T - hybridSigma α x₀ = 1 / α - 1 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  refine ⟨(hybridTau2_eq_sigma_iff hα₀ hα₁).mpr hT, ?_, ?_⟩
  · rw [hybridSigma_apply, hT, hybridTCrit_apply]; field_simp [hα₀.ne', h1α.ne']; ring
  · rw [hybridTau1_apply, hybridSigma_apply, hT, hybridTCrit_apply]
    field_simp [hα₀.ne', h1α.ne']; ring

private lemma hybridD_var_params {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hx₀ : 0 < x₀)
    (hx₁ : x₀ < 1) (hT : T = hybridTCrit α x₀) {n : ℕ} (hn : α / (1 - α) < n) :
    (0 : ℝ) < n ∧ 1 / (n : ℝ) < (1 - α) / α ∧
      hybridSigma α x₀ < hybridSigma α x₀ + 1 / (n : ℝ) ∧
      hybridSigma α x₀ + 1 / (n : ℝ) < hybridTau1 T ∧
      hybridSigma α x₀ + 1 / (n : ℝ) < T ∧
      0 < hybridSigma α x₀ + 1 / (n : ℝ) := by
  obtain ⟨h0σ, _, _, hτ₁T, _, _, h1α⟩ := hybridCD_params hα₀ hα₁ hx₀ hx₁ hT.ge
  have hn_pos : (0 : ℝ) < n := (div_pos hα₀ h1α).trans hn
  have hvals := hybridCaseD_tCrit_values hα₀ hα₁ hT
  have h1n_lt : 1 / (n : ℝ) < (1 - α) / α := by
    rw [div_lt_div_iff₀ hn_pos hα₀, one_mul, mul_comm (1 - α)]; exact (div_lt_iff₀ h1α).mp hn
  have hσn_gt : hybridSigma α x₀ < hybridSigma α x₀ + 1 / (n : ℝ) :=
    lt_add_of_pos_right _ (one_div_pos.mpr hn_pos)
  have hσn_lt_τ₁ : hybridSigma α x₀ + 1 / (n : ℝ) < hybridTau1 T := by
    have : (1 - α) / α = 1 / α - 1 := by field_simp [hα₀.ne']
    linarith [hvals.2.2]
  exact ⟨hn_pos, h1n_lt, hσn_gt, hσn_lt_τ₁, hσn_lt_τ₁.trans hτ₁T, h0σ.trans hσn_gt⟩

theorem hybridCaseD_var_admissible {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hx₀ : 0 < x₀)
    (hx₁ : x₀ < 1) (hT : T = hybridTCrit α x₀) {n : ℕ} (hn : α / (1 - α) < n) :
    (hybridInvestmentProblem α T x₀).IsAdmissible (hybridStateDVar α x₀ n)
      (fun _ ↦ hybridCtrlDVar α x₀ n)
      (switch10Partition (hybridSigma α x₀) T (hybridSigma_pos hα₁ hx₀ hx₁)
        ((hybridSigma_lt_tau1_of_tCrit_le hα₀ hα₁ hT.ge).trans (hybridTau1_lt T))) := by
  obtain ⟨h0σ, _, _, _, hσT, hT_pos, h1α⟩ := hybridCD_params hα₀ hα₁ hx₀ hx₁ hT.ge
  obtain ⟨_, _, hσn_gt, _, hσn_lt_T, h0σn⟩ := hybridD_var_params hα₀ hα₁ hx₀ hx₁ hT hn
  have hW_pos0 : ∀ t ∈ Icc 0 (hybridSigma α x₀), 0 < hybridW α x₀ t :=
    fun _ ht ↦ hybridW_pos hα₁ hx₀ ht.1
  erw [MultiprocessProblem.isAdmissible_iff]
  refine ⟨hT_pos, ?_, fun s ↦ ⟨?_, fun t _ ↦ ?_⟩, ?_, fun t ht ↦ ?_⟩
  · have hcont1 : ContinuousOn (fun t ↦ (hybridW α x₀ t) ^ (1 / (1 - α)))
        (Icc 0 (hybridSigma α x₀)) := by
      simp_rw [hybridW_apply]
      exact ((continuous_const.mul continuous_id).add continuous_const).continuousOn.rpow_const
        fun t ht ↦ Or.inl (by simpa [hybridW_apply] using (hW_pos0 t ht).ne')
    have hcont2 : ContinuousOn (fun t ↦ Real.exp (t - hybridSigma α x₀))
        (Icc (hybridSigma α x₀) (hybridSigma α x₀ + 1 / (n : ℝ))) :=
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn
    have hc11 : ContDiffOn ℝ 1 (fun t ↦ (hybridW α x₀ t) ^ (1 / (1 - α)))
        (Icc 0 (hybridSigma α x₀)) := by
      simp_rw [hybridW_apply]
      exact hybridContDiffOn_rpow_linear_pos fun t ht ↦ hybridW_apply α x₀ t ▸ hW_pos0 t ht
    have hc12 : ContDiffOn ℝ 1 (fun t ↦ Real.exp (t - hybridSigma α x₀))
        (Icc (hybridSigma α x₀) (hybridSigma α x₀ + 1 / (n : ℝ))) :=
      (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)).contDiffOn
    have hm1 : (hybridW α x₀ (hybridSigma α x₀)) ^ (1 / (1 - α)) =
        Real.exp (hybridSigma α x₀ - hybridSigma α x₀) := by
      rw [hybridW_sigma hα₁, sub_self, Real.exp_zero, Real.one_rpow]
    have hm2 : Real.exp (hybridSigma α x₀ + 1 / (n : ℝ) - hybridSigma α x₀) =
        Real.exp (1 / (n : ℝ)) := by ring_nf
    exact hybridIsPiecewiseC1On_splice3 h0σ hσn_gt hσn_lt_T hcont1 hcont2 continuousOn_const
      hc11 hc12 contDiffOn_const hm1 hm2
  · exact hybridIsPiecewiseContinuousOn_step2 h0σn hσn_lt_T
  · rw [hybridInvestmentProblem_U]; dsimp [hybridCtrlDVar]; split_ifs <;> simp [zero_le_one]
  · simp only [hybridStateDVar, hybridInvestmentProblem_t₀, hybridInvestmentProblem_x₀,
      ite_eq_left h0σ, hybridW_apply, mul_zero, zero_add, ← Real.rpow_mul hx₀.le]
    rw [mul_one_div_cancel h1α.ne', Real.rpow_one]
  · rw [hybridInvestmentProblem_t₀, hybridInvestmentProblem_t₁] at ht
    change pwDeriv (hybridStateDVar α x₀ n) T t =
      partitionCompose (switch10Partition (hybridSigma α x₀) T h0σ hσT)
        (hybridInvestmentProblem α T x₀).φ t (hybridStateDVar α x₀ n t)
        (fun _ ↦ hybridCtrlDVar α x₀ n t)
    have hd1 : ∀ u ∈ Icc 0 (hybridSigma α x₀),
        HasDerivAt (fun s ↦ (hybridW α x₀ s) ^ (1 / (1 - α)))
          ((hybridW α x₀ u) ^ (α / (1 - α))) u := fun u hu ↦ by
      have h := hybridHasDerivAt_const_mul_rpow_linear (A := 1) (c := 1 - α)
        (d := x₀ ^ (1 - α)) (p := 1 / (1 - α)) (t := u) (hybridW_apply α x₀ u ▸ hW_pos0 u hu)
      rw [← hybridW_apply α x₀ u] at h
      convert h using 1
      · ext s; simp [hybridW_apply]
      · have hexp : 1 / (1 - α) - 1 = α / (1 - α) := by field_simp [h1α.ne']; ring
        rw [one_mul, div_mul_cancel₀ _ h1α.ne', one_mul, hexp]
    have hd2 : ∀ u ∈ Icc (hybridSigma α x₀) (hybridSigma α x₀ + 1 / (n : ℝ)),
        HasDerivAt (fun s ↦ Real.exp (s - hybridSigma α x₀))
          (Real.exp (u - hybridSigma α x₀)) u := fun u _ ↦
      ((hasDerivAt_id' u).sub_const (hybridSigma α x₀)).exp.congr_deriv (mul_one _)
    have hpw := hybridPwDeriv_splice3 h0σ hσn_gt hσn_lt_T hd1 hd2
      (fun u _ ↦ hasDerivAt_const u (Real.exp (1 / (n : ℝ)))) ht
    change pwDeriv (hybridStateDVar α x₀ n) T t = _ at hpw
    rw [hpw]
    rcases lt_or_ge t (hybridSigma α x₀) with hσ | hσ
    · rw [partitionCompose_apply_of_mem _ _
        (show t ∈ (switch10Partition (hybridSigma α x₀) T h0σ hσT).part 1 from ⟨ht.1, hσ⟩),
        hybridInvestmentProblem_φ]
      dsimp [hybridStateDVar, hybridCtrlDVar]
      rw [ite_eq_left hσ, ite_eq_left hσ, ite_eq_left (hσ.trans hσn_gt), one_mul]
      have hWt_pos : 0 < hybridW α x₀ t := hybridW_pos hα₁ hx₀ ht.1
      rw [← Real.rpow_mul hWt_pos.le, show (1 / (1 - α)) * α = α / (1 - α) by ring]
    · rw [partitionCompose_apply_of_mem _ _
        (show t ∈ (switch10Partition (hybridSigma α x₀) T h0σ hσT).part 0 from ⟨hσ, ht.2⟩),
        hybridInvestmentProblem_φ]
      dsimp [hybridStateDVar, hybridCtrlDVar]
      rw [ite_eq_right hσ.not_gt, ite_eq_right hσ.not_gt]
      split_ifs <;> ring

theorem hybridCaseD_var_dist_and_obj {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hx₀ : 0 < x₀)
    (hx₁ : x₀ < 1) (hT : T = hybridTCrit α x₀) {n : ℕ} (hn : α / (1 - α) < n) :
    let h0σ := hybridSigma_pos hα₁ hx₀ hx₁
    let hστ₁ := hybridSigma_lt_tau1_of_tCrit_le hα₀ hα₁ hT.ge
    let h1T : 1 < T :=
      (le_max_left _ _).trans_lt ((hybridTCrit_gt_bounds hα₀ hα₁ hx₀ hx₁).trans_le hT.ge)
    let hτ₁T : hybridTau1 T < T := hybridTau1_lt T
    let P := hybridInvestmentProblem α T x₀
    let Aₙ := switch10Partition (hybridSigma α x₀) T h0σ (hστ₁.trans hτ₁T)
    let B := constMode1Partition T (zero_lt_one.trans h1T)
    (∀ t ∈ Icc 0 T, |hybridStateDVar α x₀ n t - hybridStateB α T x₀ t| ≤
      Real.exp (1 / (n : ℝ)) - 1) ∧
    |hybridStateDVar α x₀ n T - hybridStateB α T x₀ T| = Real.exp (1 / (n : ℝ)) - 1 ∧
    P.objective (hybridStateDVar α x₀ n) (fun _ ↦ hybridCtrlDVar α x₀ n) Aₙ -
      P.objective (hybridStateB α T x₀) (fun _ ↦ hybridCtrlB α T x₀) B =
        -(Real.exp (1 / (n : ℝ)) * (T - hybridSigma α x₀ - 1 / (n : ℝ)) -
          (T - hybridSigma α x₀)) ∧
    P.objective (hybridStateDVar α x₀ n) (fun _ ↦ hybridCtrlDVar α x₀ n) Aₙ <
      P.objective (hybridStateB α T x₀) (fun _ ↦ hybridCtrlB α T x₀) B := by
  obtain ⟨h0σ, _, _, _, hσT, hT_pos, h1α⟩ := hybridCD_params hα₀ hα₁ hx₀ hx₁ hT.ge
  obtain ⟨hn_pos, h1n_lt, hσn_gt, _, hσn_lt_T, h0σn⟩ := hybridD_var_params hα₀ hα₁ hx₀ hx₁ hT hn
  have hvals := hybridCaseD_tCrit_values hα₀ hα₁ hT
  have hτ2σ : hybridTau2 α T x₀ = hybridSigma α x₀ := hvals.1
  have hyB_eq : ∀ t, hybridStateB α T x₀ t =
      if t < hybridSigma α x₀ then (hybridW α x₀ t) ^ (1 / (1 - α)) else 1 := fun t ↦ by
    rw [hybridStateB_apply, hτ2σ, hybridW_sigma hα₁, Real.one_rpow]
  have hdist : ∀ t ∈ Icc 0 T,
      |hybridStateDVar α x₀ n t - hybridStateB α T x₀ t| ≤ Real.exp (1 / (n : ℝ)) - 1 := by
    intro t _
    rw [hyB_eq t]
    dsimp [hybridStateDVar]
    split_ifs with hσ _
    · rw [sub_self, abs_zero, sub_nonneg, Real.one_le_exp_iff]
      exact (one_div_pos.mpr hn_pos).le
    · have hnn : 0 ≤ Real.exp (t - hybridSigma α x₀) - 1 := by
        rw [sub_nonneg, Real.one_le_exp_iff]; linarith [not_lt.mp hσ]
      rw [abs_of_nonneg hnn]
      linarith [Real.exp_le_exp.mpr (by linarith : t - hybridSigma α x₀ ≤ 1 / (n : ℝ))]
    · have hnn : 0 ≤ Real.exp (1 / (n : ℝ)) - 1 := by
        rw [sub_nonneg, Real.one_le_exp_iff]; exact (one_div_pos.mpr hn_pos).le
      rw [abs_of_nonneg hnn]
  have hdistT : |hybridStateDVar α x₀ n T - hybridStateB α T x₀ T| =
      Real.exp (1 / (n : ℝ)) - 1 := by
    rw [hyB_eq T]
    dsimp [hybridStateDVar]
    simp_rw [ite_eq_right hσT.not_gt, ite_eq_right hσn_lt_T.not_gt]
    have hnn : 0 ≤ Real.exp (1 / (n : ℝ)) - 1 := by
      rw [sub_nonneg, Real.one_le_exp_iff]; exact (one_div_pos.mpr hn_pos).le
    exact abs_of_nonneg hnn
  let Aₙ := switch10Partition (hybridSigma α x₀) T h0σ hσT
  let B := constMode1Partition T hT_pos
  have hobj_var : (hybridInvestmentProblem α T x₀).objective (hybridStateDVar α x₀ n)
      (fun _ ↦ hybridCtrlDVar α x₀ n) Aₙ =
        -(Real.exp (1 / (n : ℝ)) * (T - hybridSigma α x₀ - 1 / (n : ℝ))) := by
    let c : ℝ := -Real.exp (1 / (n : ℝ))
    have heq : EqOn
        (fun t ↦ partitionCompose Aₙ (hybridInvestmentProblem α T x₀).f t
          (hybridStateDVar α x₀ n t) (fun _ ↦ hybridCtrlDVar α x₀ n t))
        (fun t ↦ if t < hybridSigma α x₀ + 1 / (n : ℝ) then 0 else c) (Icc 0 T) :=
      fun t ht ↦ by
        dsimp only
        rcases lt_or_ge t (hybridSigma α x₀) with hσ | hσ
        · rw [partitionCompose_apply_of_mem Aₙ _ (show t ∈ Aₙ.part 1 from ⟨ht.1, hσ⟩),
            hybridInvestmentProblem_f]
          dsimp [hybridCtrlDVar]
          rw [ite_eq_left (hσ.trans hσn_gt), ite_eq_left (hσ.trans hσn_gt)]
          ring
        · rw [partitionCompose_apply_of_mem Aₙ _ (show t ∈ Aₙ.part 0 from ⟨hσ, ht.2⟩),
            hybridInvestmentProblem_f]
          dsimp [hybridStateDVar, hybridCtrlDVar, c]
          rw [ite_eq_right hσ.not_gt]
          split_ifs <;> ring
    erw [MultiprocessProblem.objective_apply]
    change (∫ t in (0 : ℝ)..T, partitionCompose Aₙ (hybridInvestmentProblem α T x₀).f t
      (hybridStateDVar α x₀ n t) (fun _ ↦ hybridCtrlDVar α x₀ n t)) =
        -(Real.exp (1 / (n : ℝ)) * (T - hybridSigma α x₀ - 1 / (n : ℝ)))
    rw [intervalIntegral.integral_congr (heq.mono (uIcc_of_le hT_pos.le).le)]
    have hi1 : IntervalIntegrable
        (fun t ↦ if t < hybridSigma α x₀ + 1 / (n : ℝ) then (0 : ℝ) else c)
        volume 0 (hybridSigma α x₀ + 1 / (n : ℝ)) :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_ae <| by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        filter_upwards
          [show ∀ᵐ t ∂volume, t ≠
            hybridSigma α x₀ + 1 / (n : ℝ) by simp [ae_iff, measure_singleton]]
          with t hne ht
        rw [uIoc_of_le h0σn.le] at ht
        rw [ite_eq_left (lt_of_le_of_ne ht.2 hne)]
    have hi2 : IntervalIntegrable
        (fun t ↦ if t < hybridSigma α x₀ + 1 / (n : ℝ) then (0 : ℝ) else c)
        volume (hybridSigma α x₀ + 1 / (n : ℝ)) T :=
      (intervalIntegrable_const (c := c)).congr fun t ht ↦ by
        rw [uIoc_of_le hσn_lt_T.le] at ht
        rw [ite_eq_right (not_lt.mpr ht.1.le)]
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hI1 : ∫ t in (0 : ℝ)..(hybridSigma α x₀ + 1 / (n : ℝ)),
        (if t < hybridSigma α x₀ + 1 / (n : ℝ) then (0 : ℝ) else c) = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ))]
      · simp
      · filter_upwards
          [show ∀ᵐ t ∂volume, t ≠ hybridSigma α x₀ + 1 / (n : ℝ) by
            simp [ae_iff, measure_singleton]]
          with t hne ht
        rw [uIoc_of_le h0σn.le] at ht
        rw [ite_eq_left (lt_of_le_of_ne ht.2 hne)]
    have hI2 : ∫ t in (hybridSigma α x₀ + 1 / (n : ℝ))..T,
        (if t < hybridSigma α x₀ + 1 / (n : ℝ) then (0 : ℝ) else c) =
          (T - (hybridSigma α x₀ + 1 / (n : ℝ))) * c := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ c)]
      · rw [intervalIntegral.integral_const, smul_eq_mul]
      · intro t ht
        dsimp only
        rw [uIcc_of_le hσn_lt_T.le] at ht
        rw [ite_eq_right (not_lt.mpr ht.1)]
    rw [hI1, hI2, zero_add]; dsimp [c]; ring
  have hobj_B : (hybridInvestmentProblem α T x₀).objective (hybridStateB α T x₀)
      (fun _ ↦ hybridCtrlB α T x₀) B = -(T - hybridSigma α x₀) := by
    rw [hybridCaseBD_objective hα₀ hα₁ hx₀
      ((hybridTCrit_gt_bounds hα₀ hα₁ hx₀ hx₁).trans_le hT.ge)]
    rw [hybridW_T_eq_T_sub_tau2, hτ2σ, hvals.2.1]
    rw [one_div, Real.inv_rpow hα₀.le, ← neg_inj, neg_neg, neg_neg, ← Real.rpow_neg hα₀.le,
      ← Real.rpow_add hα₀, show α / (1 - α) + -(1 / (1 - α)) = -1 by field_simp [h1α.ne']; ring,
      Real.rpow_neg_one]
  have hdiff_eq : (hybridInvestmentProblem α T x₀).objective (hybridStateDVar α x₀ n)
        (fun _ ↦ hybridCtrlDVar α x₀ n) Aₙ -
      (hybridInvestmentProblem α T x₀).objective (hybridStateB α T x₀)
        (fun _ ↦ hybridCtrlB α T x₀) B =
      -(Real.exp (1 / (n : ℝ)) * (T - hybridSigma α x₀ - 1 / (n : ℝ)) -
        (T - hybridSigma α x₀)) := by
    rw [hobj_var, hobj_B]; ring
  have hpos_gain : 0 < Real.exp (1 / (n : ℝ)) * (T - hybridSigma α x₀ - 1 / (n : ℝ)) -
      (T - hybridSigma α x₀) := by
    have hexp_gt : 1 + 1 / (n : ℝ) < Real.exp (1 / (n : ℝ)) := by
      linarith [Real.add_one_lt_exp (one_div_pos.mpr hn_pos).ne']
    have hrem_pos : 0 < T - hybridSigma α x₀ - 1 / (n : ℝ) := by
      rw [hvals.2.1]; linarith [show 1 / (n : ℝ) < (1 - α) / α from h1n_lt,
        show (1 - α) / α = 1 / α - 1 by field_simp [hα₀.ne']]
    have h1 : (1 + 1 / (n : ℝ)) * (T - hybridSigma α x₀ - 1 / (n : ℝ)) <
        Real.exp (1 / (n : ℝ)) * (T - hybridSigma α x₀ - 1 / (n : ℝ)) :=
      mul_lt_mul_of_pos_right hexp_gt hrem_pos
    have h2 : (1 + 1 / (n : ℝ)) * (T - hybridSigma α x₀ - 1 / (n : ℝ)) -
        (T - hybridSigma α x₀) = (1 / (n : ℝ)) * (1 / α - 1 - 1 / (n : ℝ)) := by
      rw [hvals.2.1]; ring
    have h3 : 0 < 1 / α - 1 - 1 / (n : ℝ) := by
      have : (1 - α) / α = 1 / α - 1 := by field_simp [hα₀.ne']
      linarith
    have h4 : 0 < (1 / (n : ℝ)) * (1 / α - 1 - 1 / (n : ℝ)) :=
      mul_pos (one_div_pos.mpr hn_pos) h3
    linarith
  refine ⟨hdist, hdistT, hdiff_eq, by linarith⟩

/-- **Non-optimality of `(y_*, v_*, B_*)` in Case `(d)`** (`2-2-PMP.tex:169`): although
`(y_*, v_*, B_*)` satisfies Pontryagin's maximum principle (`hybridCaseBD_pmp`), the variation
sequence `(yₙ, vₙ, Bₙ)` refutes `IsStrongLocalMin`. -/
theorem hybridCaseD_yStar_not_isStrongLocalMin {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hx₀ : 0 < x₀) (hx₁ : x₀ < 1) (hT : T = hybridTCrit α x₀) :
    let h1T : 1 < T :=
      (le_max_left _ _).trans_lt ((hybridTCrit_gt_bounds hα₀ hα₁ hx₀ hx₁).trans_le hT.ge)
    ¬ (hybridInvestmentProblem α T x₀).IsStrongLocalMin (hybridStateB α T x₀)
      (fun _ ↦ hybridCtrlB α T x₀) (constMode1Partition T (zero_lt_one.trans h1T)) := by
  intro h1T hmin
  erw [MultiprocessProblem.isStrongLocalMin_iff] at hmin
  obtain ⟨_, ε, hε, hopt⟩ := hmin
  have htend : Tendsto (fun n : ℕ ↦ Real.exp (1 / (n : ℝ)) - 1) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using ((Real.continuous_exp.tendsto 0).comp h0).sub_const 1
  have hev1 : ∀ᶠ n : ℕ in atTop, α / (1 - α) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (α / (1 - α))
  have hev2 : ∀ᶠ n : ℕ in atTop, Real.exp (1 / (n : ℝ)) - 1 < ε :=
    htend.eventually (gt_mem_nhds hε)
  obtain ⟨n, hn, hnε⟩ := (hev1.and hev2).exists
  have h0σ := hybridSigma_pos hα₁ hx₀ hx₁
  have hστ₁ := hybridSigma_lt_tau1_of_tCrit_le hα₀ hα₁ hT.ge
  have hτ₁T : hybridTau1 T < T := by rw [hybridTau1_apply]; linarith
  let Aₙ := switch10Partition (hybridSigma α x₀) T h0σ (hστ₁.trans hτ₁T)
  have hadm := hybridCaseD_var_admissible hα₀ hα₁ hx₀ hx₁ hT hn
  obtain ⟨hdist, _, _, hlt⟩ := hybridCaseD_var_dist_and_obj hα₀ hα₁ hx₀ hx₁ hT hn
  have hball : ∀ t ∈ Icc 0 T,
      ‖hybridStateDVar α x₀ n t - hybridStateB α T x₀ t‖ < ε := fun t ht ↦ by
    rw [Real.norm_eq_abs]; exact (hdist t ht).trans_lt hnε
  linarith [hopt (hybridStateDVar α x₀ n) (fun _ ↦ hybridCtrlDVar α x₀ n) Aₙ hadm hball]

/-- **Arrow failure on `(y_*, v_*, B_*)` in Case `(d)`** (`2-4-Arrow.tex:70-71`): since
`y_*(σ) = 1`, `ℋ^M(σ, ·, p(σ))` is not concave on any ball `ball (y_*(σ)) γ`. -/
theorem hybridCaseD_arrow_fails_yStar {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hT : T = hybridTCrit α x₀) (p : ℝ → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ¬ ConcaveOn ℝ (Metric.ball (hybridStateB α T x₀ (hybridSigma α x₀)) γ)
      (fun x ↦ multiprocessHamiltonian (hybridInvestmentProblem α T x₀) (hybridSigma α x₀) x
        (p (hybridSigma α x₀))) := by
  have hy : hybridStateB α T x₀ (hybridSigma α x₀) = 1 := by
    have hτ2σ := (hybridTau2_eq_sigma_iff hα₀ hα₁).mpr hT
    rw [hybridStateB_apply, hτ2σ, ite_eq_right (lt_irrefl _), hybridW_sigma hα₁, Real.one_rpow]
  rw [hy]
  exact hybridHamiltonian_not_concaveOn_at_one hα₀ hα₁ hγ

end CaseD

end Papers.arxiv_2503_07134

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Derrida, "Lecture notes on large
   deviations in non-equilibrium diffusive systems", arXiv:2505.15618,
   https://arxiv.org/abs/2505.15618v1, DOI: https://doi.org/10.21468/SciPostPhysLectNotes.106.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_15618/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2505_15618.MacroscopicFluctuation
public import Papers.arxiv_2505_15618.SSEPTransport
public import Papers.arxiv_2505_15618.ZeroRangeProcess

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relating Microscopic and Macroscopic Scales on a Ring (`arXiv:2505.15618v1`)

Formalization of Section 12 (Subsections 12.1 and 12.2) of Bernard Derrida, *Lecture notes on large
deviations in non-equilibrium diffusive systems* (`arXiv:2505.15618v1`,
SciPost Phys. Lect. Notes 106 (2025), DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0) under
standard Lean axioms.

## Main declarations

- Section 12.1 (Macroscopic calculation on the unit ring): `macroRingTiltedObjective`,
  `macroRingSliceObjective`,
  `macroRingOptCurrent`, `macroRingCGFRate`, `macroRingSlice_ibp_periodic`,
  `hasDerivAt_macroRingTiltedObjective_periodic`, `macroRingSliceIntegrand_eq_sub_sq`,
  `macroRingSliceObjective_le_and_eq_iff`, `hasDerivAt_macroRingTerminalTilt`.
- Section 12.2 (Microscopic random walk and SSEP on a ring of `L` sites, and SSEP Remark):
  `ringNext`, `ringPrev`, `ringShiftEquiv`, `RWRingJointState`, `rwRingHopFwd`, `rwRingHopBwd`,
  `rwRingGenObs`, `rwRingGenObs_totalParticles`, `rwRingTiltExp`, `rwRingGenObs_tiltExp`,
  `rwRingMGF`, `hasDerivAt_rwRingMGF_alpha`, `rwRingMGF_gen_eq_diff_op`, `microRingRWKernel`,
  `tendsto_inv_sq_mul_microRingRWKernel`, `microRingRWRate`,
  `macroRingCGFRate_rw_eq_microRingRWRate`, `rw_transport_unique_of_macroRingCGFRate_eq`,
  `SSEPRingJointState`, `ssepRingHopFwd`, `ssepRingHopBwd`, `ssepRingGenObs`, `ssepRingTiltExp`,
  `ssepRingMGF`, `ssepRingMGF_gen_eq_diff_op`, `microRingSSEPKernel`,
  `tendsto_inv_sq_mul_microRingSSEPKernel`.

## Source correspondence

- `main.tex` (`arXiv:2505.15618v1`):
  - Section 12.1 (`\label{rhotilde}`, lines 1462–1482).
  - Section 12.2 (`\label{psit}`, and Remark on SSEP on a ring, lines 1484–1531).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Internal Calculus, Periodic Integration-by-Parts, and Asymptotic Helpers -/

private lemma int_unit {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable f volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc zero_le_one hf

private lemma ibp_unit_periodic {u u' v v' : ℝ → ℝ} (hu_per : u 0 = u 1) (hv_per : v 0 = v 1)
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt v (v' x) x)
    (hu' : ContinuousOn u' (Icc 0 1)) (hv' : ContinuousOn v' (Icc 0 1)) :
    ∫ x in (0 : ℝ)..1, u x * v' x = -∫ x in (0 : ℝ)..1, u' x * v x := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact hu)
    (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact hv)
    (int_unit hu') (int_unit hv')
  rw [← hu_per, ← hv_per, sub_self, zero_sub] at h
  exact h

private lemma hasDerivAt_param_unit {F Ft : ℝ → ℝ → ℝ} {t₀ δ : ℝ} (hδ : 0 < δ)
    (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc (0 : ℝ) 1 ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivAt (F x) (Ft x t) t) :
    HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..1, F x t) (∫ x in (0 : ℝ)..1, Ft x t₀) t₀ :=
  (intervalIntegral.hasDerivAt_integral_of_continuousOn hδ hF hFt hd
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    (Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    (hasDerivAt_const t₀ (0 : ℝ)) (hasDerivAt_const t₀ (1 : ℝ))).congr_deriv (by ring)

private lemma eq_zero_on_Icc_of_nonneg_integral_zero {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x) (hint : ∫ x in (0 : ℝ)..1, g x = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, g x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hpos : 0 < g x₀ := lt_of_le_of_ne (hnn x₀ hx₀) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hg x₀ hx₀ (g x₀ / 2) (half_pos hpos)
  let a : ℝ := max 0 (x₀ - δ / 2)
  let b : ℝ := min 1 (x₀ + δ / 2)
  have ha0 : 0 ≤ a := le_max_left 0 _
  have hb1 : b ≤ 1 := min_le_left 1 _
  have hab : a < b := max_lt
    (lt_min zero_lt_one (by linarith [hx₀.1]))
    (lt_min (by linarith [hx₀.2]) (by linarith))
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (ContinuousOn.intervalIntegrable_of_Icc ha0 (hg.mono (Icc_subset_Icc_right (hab.le.trans hb1))))
    (ContinuousOn.intervalIntegrable_of_Icc (hab.le.trans hb1) (hg.mono (Icc_subset_Icc_left ha0)))
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (ContinuousOn.intervalIntegrable_of_Icc hab.le (hg.mono (Icc_subset_Icc ha0 hb1)))
    (ContinuousOn.intervalIntegrable_of_Icc hb1 (hg.mono (Icc_subset_Icc_left (ha0.trans hab.le))))
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..a, g x := intervalIntegral.integral_nonneg ha0
    fun x hx ↦ hnn x ⟨hx.1, hx.2.trans (hab.le.trans hb1)⟩
  have h3 : 0 ≤ ∫ x in b..1, g x := intervalIntegral.integral_nonneg hb1
    fun x hx ↦ hnn x ⟨(ha0.trans hab.le).trans hx.1, hx.2⟩
  have h2 : 0 < ∫ x in a..b, g x := intervalIntegral.intervalIntegral_pos_of_pos_on
    (ContinuousOn.intervalIntegrable_of_Icc hab.le (hg.mono (Icc_subset_Icc ha0 hb1)))
    (fun x hx ↦ by
      have hxm : x ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans hx.1.le, hx.2.le.trans hb1⟩
      have hd : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have hl := le_max_right (0 : ℝ) (x₀ - δ / 2)
        have hr := min_le_right (1 : ℝ) (x₀ + δ / 2)
        constructor <;> linarith [hx.1, hx.2]
      have hb := hball x hxm hd
      rw [Real.dist_eq, abs_lt] at hb
      linarith [hb.1]) hab
  linarith

private lemma tendsto_inv_sq_mul_of_deriv2_zero {f f' : ℝ → ℝ} {L₂ : ℝ} (hf0 : f 0 = 0)
    (hdf : ∀ h : ℝ, HasDerivAt f (f' h) h) (hf'0 : f' 0 = 0) (hd2 : HasDerivAt f' L₂ 0) :
    Tendsto (fun h : ℝ ↦ h⁻¹ ^ 2 * f h) (𝓝[≠] 0) (𝓝 (L₂ / 2)) := by
  have hsl : Tendsto (fun h : ℝ ↦ f' h / (2 * h)) (𝓝[≠] 0) (𝓝 (L₂ / 2)) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hd2).div_const 2
    refine h1.congr fun h ↦ ?_
    rw [slope_def_field, hf'0, sub_zero, sub_zero, div_div, mul_comm]
  have hf_lim : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
    simpa [hf0] using (hdf 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsq_lim : Tendsto (fun h : ℝ ↦ h ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using
      ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hne_ev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), 2 * h ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    exact mul_ne_zero two_ne_zero hh
  have hlh : Tendsto (fun h : ℝ ↦ f h / h ^ 2) (𝓝[≠] 0) (𝓝 (L₂ / 2)) :=
    HasDerivAt.lhopital_zero_nhdsNE
      (Eventually.of_forall hdf)
      (Eventually.of_forall fun h ↦ (hasDerivAt_pow 2 h).congr_deriv (by ring))
      hne_ev hf_lim hsq_lim hsl
  exact hlh.congr fun h ↦ by ring

private lemma integral_sin_cos_sq_two_pi :
    ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * x) * (Real.cos (2 * Real.pi * x)) ^ 2 = 0 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun y ↦ -(Real.cos (2 * Real.pi * y)) ^ 3 / (6 * Real.pi))
      (Real.sin (2 * Real.pi * x) * (Real.cos (2 * Real.pi * x)) ^ 2) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun y ↦ 2 * Real.pi * y) (2 * Real.pi) x :=
      ((hasDerivAt_id x).const_mul (2 * Real.pi)).congr_deriv (mul_one _)
    have hcx : HasDerivAt (fun y ↦ Real.cos (2 * Real.pi * y))
        (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) x :=
      ((Real.hasDerivAt_cos (2 * Real.pi * x)).comp x hlin).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hp := ((hcx.pow 3).neg.div_const (6 * Real.pi)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    refine hp.congr_deriv ?_
    have hne : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hne]; ring
  have hint : IntervalIntegrable
      (fun x ↦ Real.sin (2 * Real.pi * x) * (Real.cos (2 * Real.pi * x)) ^ 2) volume 0 1 :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2)).intervalIntegrable
      (μ := volume) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp [Real.cos_two_pi]

private lemma integral_sin_sq_and_cos_sq_unit :
    (∫ x in (0 : ℝ)..1, (Real.sin (2 * Real.pi * x)) ^ 2 = 1 / 2) ∧
      (∫ x in (0 : ℝ)..1, (Real.cos (2 * Real.pi * x)) ^ 2 = 1 / 2) := by
  have hs_int : IntervalIntegrable (fun x ↦ (Real.sin (2 * Real.pi * x)) ^ 2) volume 0 1 :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable
      (μ := volume) 0 1
  have hc_int : IntervalIntegrable (fun x ↦ (Real.cos (2 * Real.pi * x)) ^ 2) volume 0 1 :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable
      (μ := volume) 0 1
  have hsum : (∫ x in (0 : ℝ)..1, (Real.sin (2 * Real.pi * x)) ^ 2) +
      (∫ x in (0 : ℝ)..1, (Real.cos (2 * Real.pi * x)) ^ 2) = 1 := by
    rw [← intervalIntegral.integral_add hs_int hc_int]
    have h1 : (fun x : ℝ ↦ (Real.sin (2 * Real.pi * x)) ^ 2 + (Real.cos (2 * Real.pi * x)) ^ 2) =
        fun _ ↦ (1 : ℝ) := funext fun x ↦ Real.sin_sq_add_cos_sq (2 * Real.pi * x)
    rw [h1, intervalIntegral.integral_const]; simp
  have hdiff : (∫ x in (0 : ℝ)..1, (Real.cos (2 * Real.pi * x)) ^ 2) -
      (∫ x in (0 : ℝ)..1, (Real.sin (2 * Real.pi * x)) ^ 2) = 0 := by
    rw [← intervalIntegral.integral_sub hc_int hs_int]
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun y ↦ Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y) / (2 * Real.pi))
        ((Real.cos (2 * Real.pi * x)) ^ 2 - (Real.sin (2 * Real.pi * x)) ^ 2) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun y ↦ 2 * Real.pi * y) (2 * Real.pi) x :=
        ((hasDerivAt_id x).const_mul (2 * Real.pi)).congr_deriv (mul_one _)
      have hsx : HasDerivAt (fun y ↦ Real.sin (2 * Real.pi * y))
          (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x :=
        ((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x hlin).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hcx : HasDerivAt (fun y ↦ Real.cos (2 * Real.pi * y))
          (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) x :=
        ((Real.hasDerivAt_cos (2 * Real.pi * x)).comp x hlin).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hp := ((hsx.mul hcx).div_const (2 * Real.pi)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      refine hp.congr_deriv ?_
      have hne : 2 * Real.pi ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
      field_simp [hne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_int.sub hs_int)]
    simp [Real.sin_two_pi]
  exact ⟨by linarith, by linarith⟩

/-! ### Section 12.1: Macroscopic Calculation on the Ring -/

/-- Joint density-and-current tilted MFT objective on `[0, 1] × [τ₀, τ]` (`main.tex` lines
1467–1469): `∫_{0..1} A(x) ρ(x, τ) dx + ∫_{τ₀..τ} dt ∫_{0..1} (B(x) j - mftLagrangian ...) dx`. -/
def macroRingTiltedObjective (D σ A B : ℝ → ℝ) (τ₀ τ : ℝ) (ρ j : ℝ → ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, A x * ρ x τ) +
    ∫ t in τ₀..τ, ∫ x in (0 : ℝ)..1,
      (B x * j x t - mftLagrangian D σ (ρ x t) (deriv (fun y ↦ ρ y t) x) (j x t))

theorem macroRingTiltedObjective_def (D σ A B : ℝ → ℝ) (τ₀ τ : ℝ) (ρ j : ℝ → ℝ → ℝ) :
    macroRingTiltedObjective D σ A B τ₀ τ ρ j =
      (∫ x in (0 : ℝ)..1, A x * ρ x τ) +
        ∫ t in τ₀..τ, ∫ x in (0 : ℝ)..1,
          (B x * j x t - mftLagrangian D σ (ρ x t) (deriv (fun y ↦ ρ y t) x) (j x t)) := rfl

/-- Instantaneous slice objective `∫_{0..1} ((B(x) + A'(x)) j̃(x) - mftLagrangian ...) dx` obtained
after periodic integration by parts (`main.tex` line 1471). -/
def macroRingSliceObjective (D σ ρTilde A B jTilde : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    ((B x + deriv A x) * jTilde x - mftLagrangian D σ (ρTilde x) (deriv ρTilde x) (jTilde x))

theorem macroRingSliceObjective_def (D σ ρTilde A B jTilde : ℝ → ℝ) :
    macroRingSliceObjective D σ ρTilde A B jTilde =
      ∫ x in (0 : ℝ)..1,
        ((B x + deriv A x) * jTilde x -
          mftLagrangian D σ (ρTilde x) (deriv ρTilde x) (jTilde x)) := rfl

/-- Optimal macroscopic slice current `j̃*(x) = σ(ρ̃(x)) (A'(x) + B(x)) - D(ρ̃(x)) ρ̃'(x)`
maximizing `macroRingSliceObjective` (`main.tex` line 1475). -/
def macroRingOptCurrent (D σ ρTilde A B : ℝ → ℝ) (x : ℝ) : ℝ :=
  σ (ρTilde x) * (deriv A x + B x) - D (ρTilde x) * deriv ρTilde x

theorem macroRingOptCurrent_def (D σ ρTilde A B : ℝ → ℝ) (x : ℝ) :
    macroRingOptCurrent D σ ρTilde A B x =
      σ (ρTilde x) * (deriv A x + B x) - D (ρTilde x) * deriv ρTilde x := rfl

@[simp, grind =]
theorem macroRingOptCurrent_apply (D σ ρTilde A B : ℝ → ℝ) (x : ℝ) :
    macroRingOptCurrent D σ ρTilde A B x =
      σ (ρTilde x) * (deriv A x + B x) - D (ρTilde x) * deriv ρTilde x := rfl

/-- Macroscopic ring CGF growth rate (`\label{dGdtau-macro}`, `main.tex` line 1477):
`∫_{0..1} (σ(ρ̃(x)) (A'(x) + B(x))^2 / 2 - (A'(x) + B(x)) D(ρ̃(x)) ρ̃'(x)) dx`. -/
def macroRingCGFRate (D σ ρTilde A B : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    (σ (ρTilde x) * (deriv A x + B x) ^ 2 / 2 -
      (deriv A x + B x) * D (ρTilde x) * deriv ρTilde x)

theorem macroRingCGFRate_def (D σ ρTilde A B : ℝ → ℝ) :
    macroRingCGFRate D σ ρTilde A B =
      ∫ x in (0 : ℝ)..1,
        (σ (ρTilde x) * (deriv A x + B x) ^ 2 / 2 -
          (deriv A x + B x) * D (ρTilde x) * deriv ρTilde x) := rfl

/-- Periodic integration-by-parts reduction (`main.tex` lines 1470–1471): when `ρt(x) = -j̃'(x)` on
`[0, 1]` and `A, j̃` satisfy `1`-periodic boundary conditions `A 0 = A 1`, `j̃ 0 = j̃ 1`, the
time-slice variation `(∫ A ρt) + ∫ (B j̃ - mftLagrangian)` equals `macroRingSliceObjective`. -/
theorem macroRingSlice_ibp_periodic {D σ ρTilde A B jTilde ρt : ℝ → ℝ}
    (hA_per : A 0 = A 1) (hj_per : jTilde 0 = jTilde 1)
    (hcont : ∀ x ∈ Icc (0 : ℝ) 1, ρt x = -deriv jTilde x)
    (hA : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt A (deriv A x) x)
    (hj : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt jTilde (deriv jTilde x) x)
    (hA' : ContinuousOn (deriv A) (Icc 0 1)) (hj' : ContinuousOn (deriv jTilde) (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1))
    (hLag : ContinuousOn
      (fun x ↦ mftLagrangian D σ (ρTilde x) (deriv ρTilde x) (jTilde x)) (Icc 0 1)) :
    (∫ x in (0 : ℝ)..1, A x * ρt x) +
        (∫ x in (0 : ℝ)..1,
          (B x * jTilde x - mftLagrangian D σ (ρTilde x) (deriv ρTilde x) (jTilde x))) =
      macroRingSliceObjective D σ ρTilde A B jTilde := by
  have hA_c : ContinuousOn A (Icc 0 1) := fun x hx ↦ (hA x hx).continuousAt.continuousWithinAt
  have hj_c : ContinuousOn jTilde (Icc 0 1) := fun x hx ↦ (hj x hx).continuousAt.continuousWithinAt
  have h1 : (∫ x in (0 : ℝ)..1, A x * ρt x) = ∫ x in (0 : ℝ)..1, deriv A x * jTilde x := by
    have hc : (∫ x in (0 : ℝ)..1, A x * ρt x) = -∫ x in (0 : ℝ)..1, A x * deriv jTilde x := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      intro x hx; dsimp only; rw [hcont x hx]; ring
    rw [hc, ibp_unit_periodic hA_per hj_per hA hj hA' hj', neg_neg]
  have i1 : IntervalIntegrable (fun x ↦ deriv A x * jTilde x) volume 0 1 :=
    int_unit ((hA'.mul hj_c).congr fun _ _ ↦ rfl)
  have i2 : IntervalIntegrable
      (fun x ↦ B x * jTilde x - mftLagrangian D σ (ρTilde x) (deriv ρTilde x) (jTilde x))
      volume 0 1 :=
    int_unit (((hB.mul hj_c).sub hLag).congr fun _ _ ↦ rfl)
  rw [h1, ← intervalIntegral.integral_add i1 i2, macroRingSliceObjective_def]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

/-- Full time-derivative reduction of `macroRingTiltedObjective` (`main.tex` lines 1467–1471): along
any `1`-periodic trajectory solving `∂_t ρ(x, τ) = -∂_x j(x, τ)`, `d/dτ macroRingTiltedObjective` at
`τ` equals `macroRingSliceObjective D σ (ρ · τ) A B (j · τ)`. -/
theorem hasDerivAt_macroRingTiltedObjective_periodic {D σ A B : ℝ → ℝ} {τ₀ τ δ : ℝ} (hδ : 0 < δ)
    {ρ ρt j : ℝ → ℝ → ℝ} (hA_per : A 0 = A 1) (hj_per : j 0 τ = j 1 τ)
    (hcont : ∀ x ∈ Icc (0 : ℝ) 1, ρt x τ = -deriv (fun y ↦ j y τ) x)
    (hA : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt A (deriv A x) x)
    (hj : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun y ↦ j y τ) (deriv (fun y ↦ j y τ) x) x)
    (hA' : ContinuousOn (deriv A) (Icc 0 1))
    (hj' : ContinuousOn (deriv (fun y ↦ j y τ)) (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1))
    (hρ_c : ContinuousOn (Function.uncurry ρ) (Icc (0 : ℝ) 1 ×ˢ Icc (τ - δ) (τ + δ)))
    (hρt_c : ContinuousOn (Function.uncurry ρt) (Icc (0 : ℝ) 1 ×ˢ Icc (τ - δ) (τ + δ)))
    (hρ_d : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (τ - δ) (τ + δ), HasDerivAt (ρ x) (ρt x t) t)
    (hSlice_c : ContinuousOn (Function.uncurry fun x t ↦
      B x * j x t - mftLagrangian D σ (ρ x t) (deriv (fun y ↦ ρ y t) x) (j x t))
      (Icc (0 : ℝ) 1 ×ˢ Icc (min τ₀ (τ - δ)) (max τ₀ (τ + δ)))) :
    HasDerivAt (fun s ↦ macroRingTiltedObjective D σ A B τ₀ s ρ j)
      (macroRingSliceObjective D σ (fun x ↦ ρ x τ) A B (fun x ↦ j x τ)) τ := by
  have hA_c : ContinuousOn A (Icc 0 1) := fun x hx ↦ (hA x hx).continuousAt.continuousWithinAt
  have hd_term1 : HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, A x * ρ x s)
      (∫ x in (0 : ℝ)..1, A x * ρt x τ) τ :=
    hasDerivAt_param_unit hδ
      (((hA_c.comp continuousOn_fst
        fun (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (τ - δ) (τ + δ)) ↦ hp.1).mul hρ_c).congr
        fun ⟨_, _⟩ _ ↦ rfl)
      (((hA_c.comp continuousOn_fst
        fun (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (τ - δ) (τ + δ)) ↦ hp.1).mul hρt_c).congr
        fun ⟨_, _⟩ _ ↦ rfl)
      (fun x hx t ht ↦ ((hρ_d x hx t ht).const_mul (A x)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl))
  let S : ℝ → ℝ := fun s ↦ ∫ x in (0 : ℝ)..1,
    (B x * j x s - mftLagrangian D σ (ρ x s) (deriv (fun y ↦ ρ y s) x) (j x s))
  have hS_c : ContinuousOn S (Icc (min τ₀ (τ - δ)) (max τ₀ (τ + δ))) :=
    intervalIntegral.continuousOn_integral_of_continuousOn hSlice_c
      continuousOn_const continuousOn_const
      (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
  have hmem_nhds : Icc (min τ₀ (τ - δ)) (max τ₀ (τ + δ)) ∈ 𝓝 τ :=
    Icc_mem_nhds (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  have huIcc : uIcc τ₀ τ ⊆ Icc (min τ₀ (τ - δ)) (max τ₀ (τ + δ)) := by
    rw [uIcc]
    exact Icc_subset_Icc
      (le_inf (min_le_left _ _) ((min_le_right _ _).trans (by linarith)))
      (sup_le (le_max_left _ _) ((by linarith : τ ≤ τ + δ).trans (le_max_right _ _)))
  have hS_meas : StronglyMeasurableAtFilter S (𝓝 τ) volume :=
    (hS_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ
      ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith),
        lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
  have hd_term2 : HasDerivAt (fun s ↦ ∫ t in τ₀..s, S t) (S τ) τ :=
    intervalIntegral.integral_hasDerivAt_right
      ((hS_c.mono huIcc).intervalIntegrable) hS_meas (hS_c.continuousAt hmem_nhds)
  have hLag_τ : ContinuousOn
      (fun x ↦ mftLagrangian D σ (ρ x τ) (deriv (fun y ↦ ρ y τ) x) (j x τ)) (Icc 0 1) := by
    have hτ_m : τ ∈ Icc (min τ₀ (τ - δ)) (max τ₀ (τ + δ)) :=
      ⟨(min_le_right _ _).trans (by linarith), (by linarith : τ ≤ τ + δ).trans (le_max_right _ _)⟩
    have hsl : ContinuousOn (fun x ↦
        B x * j x τ - mftLagrangian D σ (ρ x τ) (deriv (fun y ↦ ρ y τ) x) (j x τ)) (Icc 0 1) :=
      (hSlice_c.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hτ_m⟩).congr
        fun _ _ ↦ rfl
    have hj_c : ContinuousOn (fun x ↦ j x τ) (Icc 0 1) :=
      fun x hx ↦ (hj x hx).continuousAt.continuousWithinAt
    exact ((hB.mul hj_c).sub hsl).congr fun x _ ↦ by dsimp; ring
  exact ((hd_term1.add hd_term2).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (macroRingSlice_ibp_periodic hA_per hj_per hcont hA hj hA' hj' hB hLag_τ)

/-- Pointwise completion of the square in `macroRingSliceObjective` (`main.tex` lines 1475–1477). -/
theorem macroRingSliceIntegrand_eq_sub_sq (D σ ρTilde A B : ℝ → ℝ) {x : ℝ}
    (hσ : σ (ρTilde x) ≠ 0) (jx : ℝ) :
    (B x + deriv A x) * jx - mftLagrangian D σ (ρTilde x) (deriv ρTilde x) jx =
      (σ (ρTilde x) * (deriv A x + B x) ^ 2 / 2 -
        (deriv A x + B x) * D (ρTilde x) * deriv ρTilde x) -
        (jx - macroRingOptCurrent D σ ρTilde A B x) ^ 2 / (2 * σ (ρTilde x)) := by
  rw [mftLagrangian_def, macroRingOptCurrent_apply]
  field_simp [hσ]; ring

/-- Variational maximization over `j̃` (`\label{dGdtau-macro}`, `main.tex` lines 1471–1478): when
`0 < σ(ρ̃(x))` on `[0, 1]`, `macroRingSliceObjective ≤ macroRingCGFRate`, with equality for
continuous `j̃` iff `j̃(x) = macroRingOptCurrent D σ ρ̃ A B x` for every `x ∈ [0, 1]`. -/
theorem macroRingSliceObjective_le_and_eq_iff {D σ ρTilde A B jTilde : ℝ → ℝ}
    (hσ_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < σ (ρTilde x))
    (hσ_c : ContinuousOn (fun x ↦ σ (ρTilde x)) (Icc 0 1))
    (hDρ_c : ContinuousOn (fun x ↦ D (ρTilde x) * deriv ρTilde x) (Icc 0 1))
    (hA'_c : ContinuousOn (deriv A) (Icc 0 1))
    (hB_c : ContinuousOn B (Icc 0 1))
    (hj_c : ContinuousOn jTilde (Icc 0 1)) :
    macroRingSliceObjective D σ ρTilde A B jTilde ≤ macroRingCGFRate D σ ρTilde A B ∧
      (macroRingSliceObjective D σ ρTilde A B jTilde = macroRingCGFRate D σ ρTilde A B ↔
        ∀ x ∈ Icc (0 : ℝ) 1, jTilde x = macroRingOptCurrent D σ ρTilde A B x) := by
  have h2σ : ∀ x ∈ Icc (0 : ℝ) 1, 2 * σ (ρTilde x) ≠ 0 :=
    fun x hx ↦ mul_ne_zero two_ne_zero (hσ_pos x hx).ne'
  have hOpt_c : ContinuousOn (macroRingOptCurrent D σ ρTilde A B) (Icc 0 1) :=
    ((hσ_c.mul (hA'_c.add hB_c)).sub hDρ_c).congr fun x _ ↦ rfl
  let rem : ℝ → ℝ := fun x ↦
    (jTilde x - macroRingOptCurrent D σ ρTilde A B x) ^ 2 / (2 * σ (ρTilde x))
  have hrem_c : ContinuousOn rem (Icc 0 1) :=
    (((hj_c.sub hOpt_c).pow 2).div (continuousOn_const.mul hσ_c) h2σ).congr fun _ _ ↦ rfl
  have hMain_c : ContinuousOn (fun x ↦ σ (ρTilde x) * (deriv A x + B x) ^ 2 / 2 -
      (deriv A x + B x) * D (ρTilde x) * deriv ρTilde x) (Icc 0 1) :=
    (((hσ_c.mul ((hA'_c.add hB_c).pow 2)).div_const 2).sub
      (((hA'_c.add hB_c).mul hDρ_c).congr fun x _ ↦ by dsimp; ring)).congr fun _ _ ↦ rfl
  have hdecomp : macroRingSliceObjective D σ ρTilde A B jTilde =
      macroRingCGFRate D σ ρTilde A B - ∫ x in (0 : ℝ)..1, rem x := by
    rw [macroRingSliceObjective_def, macroRingCGFRate_def,
      ← intervalIntegral.integral_sub (int_unit hMain_c) (int_unit hrem_c)]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    intro x hx; dsimp only [rem]
    exact macroRingSliceIntegrand_eq_sub_sq D σ ρTilde A B (hσ_pos x hx).ne' (jTilde x)
  have hrem_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ rem x := fun x hx ↦
    div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (hσ_pos x hx).le)
  have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..1, rem x :=
    intervalIntegral.integral_nonneg zero_le_one hrem_nn
  refine ⟨by linarith, ⟨fun heq x hx ↦ ?_, fun hopt ↦ ?_⟩⟩
  · have hzero := eq_zero_on_Icc_of_nonneg_integral_zero hrem_c hrem_nn (by linarith) x hx
    dsimp [rem] at hzero
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hzero).resolve_right (h2σ x hx)))
  · have h0 : ∫ x in (0 : ℝ)..1, rem x = 0 := intervalIntegral.integral_zero_ae
      (Eventually.of_forall fun x hx ↦ by
        rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
        dsimp [rem]; rw [hopt x ⟨hx.1.le, hx.2⟩]; simp)
    linarith

/-- Functional-derivative pairing for `\label{rhotilde}` (`main.tex` line 1473): perturbing `A` in
direction `η` yields directional derivative `∫_{0..1} η(x) ρ̃(x) dx`. -/
theorem hasDerivAt_macroRingTerminalTilt {A ρTilde η : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hρ : ContinuousOn ρTilde (Icc 0 1))
    (hη : ContinuousOn η (Icc 0 1)) :
    HasDerivAt (fun ε : ℝ ↦ ∫ x in (0 : ℝ)..1, (A x + ε * η x) * ρTilde x)
      (∫ x in (0 : ℝ)..1, η x * ρTilde x) 0 := by
  have i1 : IntervalIntegrable (fun x ↦ A x * ρTilde x) volume 0 1 :=
    int_unit ((hA.mul hρ).congr fun _ _ ↦ rfl)
  have i2 : IntervalIntegrable (fun x ↦ η x * ρTilde x) volume 0 1 :=
    int_unit ((hη.mul hρ).congr fun _ _ ↦ rfl)
  have hlin : ∀ ε : ℝ, (∫ x in (0 : ℝ)..1, (A x + ε * η x) * ρTilde x) =
      (∫ x in (0 : ℝ)..1, A x * ρTilde x) + ε * ∫ x in (0 : ℝ)..1, η x * ρTilde x := fun ε ↦ by
    have hc : (fun x ↦ (A x + ε * η x) * ρTilde x) =
        fun x ↦ A x * ρTilde x + ε * (η x * ρTilde x) := funext fun x ↦ by ring
    rw [hc, intervalIntegral.integral_add i1 (i2.const_mul ε), intervalIntegral.integral_const_mul]
  have hd : HasDerivAt
      (fun ε : ℝ ↦ (∫ x in (0 : ℝ)..1, A x * ρTilde x) + ε * ∫ x in (0 : ℝ)..1, η x * ρTilde x)
      (∫ x in (0 : ℝ)..1, η x * ρTilde x) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).mul_const (∫ x in (0 : ℝ)..1, η x * ρTilde x)).const_add
      (∫ x in (0 : ℝ)..1, A x * ρTilde x)).congr_deriv (one_mul _)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall hlin)

/-! ### Section 12.2: Microscopic Ring Geometry, Random Walk MGF PDE, and Diffusive Matching -/

/-- Periodic right-neighbor site `(i + 1) mod L` on a ring of `L` sites. -/
def ringNext (L : ℕ) [NeZero L] (i : Fin L) : Fin L :=
  ⟨(i.1 + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩

theorem ringNext_def (L : ℕ) [NeZero L] (i : Fin L) :
    ringNext L i = ⟨(i.1 + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := rfl

/-- Periodic left-neighbor site `(i + L - 1) mod L` on a ring of `L` sites. -/
def ringPrev (L : ℕ) [NeZero L] (i : Fin L) : Fin L :=
  ⟨(i.1 + L - 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩

theorem ringPrev_def (L : ℕ) [NeZero L] (i : Fin L) :
    ringPrev L i = ⟨(i.1 + L - 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := rfl

@[simp]
theorem ringPrev_ringNext (L : ℕ) [NeZero L] (i : Fin L) :
    ringPrev L (ringNext L i) = i := by
  ext; dsimp [ringNext, ringPrev]
  have hL : 0 < L := NeZero.pos L
  rcases Nat.eq_or_lt_of_le (show i.1 + 1 ≤ L by omega) with h | h
  · have hlt : L - 1 < L := Nat.sub_lt hL Nat.one_pos
    rw [h, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hlt]
    omega
  · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + L - 1 = i.1 + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

@[simp]
theorem ringNext_ringPrev (L : ℕ) [NeZero L] (i : Fin L) :
    ringNext L (ringPrev L i) = i := by
  ext; dsimp [ringNext, ringPrev]
  have hL : 0 < L := NeZero.pos L
  rcases Nat.eq_zero_or_pos i.1 with hi | hi
  · have hlt : L - 1 < L := Nat.sub_lt hL Nat.one_pos
    rw [hi, zero_add, Nat.mod_eq_of_lt hlt, show L - 1 + 1 = L by omega, Nat.mod_self]
  · have hlt : i.1 - 1 < L := Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2
    rw [show i.1 + L - 1 = (i.1 - 1) + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hlt, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]

/-- Periodic lattice shift equivalence `i ↦ (i + 1) mod L` on `Fin L`. -/
def ringShiftEquiv (L : ℕ) [NeZero L] : Fin L ≃ Fin L where
  toFun := ringNext L
  invFun := ringPrev L
  left_inv := ringPrev_ringNext L
  right_inv := ringNext_ringPrev L

/-- On a ring of `L ≥ 2` sites, `ringNext L i ≠ i` for every site `i`. -/
theorem ringNext_ne_self {L : ℕ} [NeZero L] (hL : 2 ≤ L) (i : Fin L) :
    ringNext L i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [ringNext] at hv
  rcases Nat.eq_or_lt_of_le (show i.1 + 1 ≤ L by omega) with heq | hlt
  · rw [heq, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega

/-- Joint microscopic state `(n, Q)` of independent random walkers on a ring of `L` sites, recording
occupation numbers `n : Fin L → ℕ` and integrated bond currents `Q : Fin L → ℤ` (`main.tex` lines
1486–1490). -/
abbrev RWRingJointState (L : ℕ) : Type := (Fin L → ℕ) × (Fin L → ℤ)

/-- Forward particle hop across bond `(i, ringNext L i)` (`n_i → n_i - 1`, `n_{i+1} → n_{i+1} + 1`,
`Q_i → Q_i + 1`). -/
def rwRingHopFwd (L : ℕ) [NeZero L] (i : Fin L) (s : RWRingJointState L) : RWRingJointState L :=
  let n₁ := Function.update s.1 i (s.1 i - 1)
  (Function.update n₁ (ringNext L i) (n₁ (ringNext L i) + 1),
    Function.update s.2 i (s.2 i + 1))

/-- Backward particle hop across bond `(i, ringNext L i)` (`n_{i+1} → n_{i+1} - 1`,
`n_i → n_i + 1`, `Q_i → Q_i - 1`). -/
def rwRingHopBwd (L : ℕ) [NeZero L] (i : Fin L) (s : RWRingJointState L) : RWRingJointState L :=
  let n₁ := Function.update s.1 (ringNext L i) (s.1 (ringNext L i) - 1)
  (Function.update n₁ i (n₁ i + 1), Function.update s.2 i (s.2 i - 1))

/-- Continuous-time Markov generator of independent random walkers on a ring of `L` sites acting on
joint `(n, Q)` observables (`main.tex` lines 1486–1490). -/
def rwRingGenObs (L : ℕ) [NeZero L] (F : RWRingJointState L → ℝ) (s : RWRingJointState L) : ℝ :=
  ∑ i : Fin L, ((s.1 i : ℝ) * (F (rwRingHopFwd L i s) - F s) +
    (s.1 (ringNext L i) : ℝ) * (F (rwRingHopBwd L i s) - F s))

theorem rwRingGenObs_def (L : ℕ) [NeZero L] (F : RWRingJointState L → ℝ)
    (s : RWRingJointState L) :
    rwRingGenObs L F s =
      ∑ i : Fin L, ((s.1 i : ℝ) * (F (rwRingHopFwd L i s) - F s) +
        (s.1 (ringNext L i) : ℝ) * (F (rwRingHopBwd L i s) - F s)) := rfl

@[simp]
theorem rwRingGenObs_const (L : ℕ) [NeZero L] (c : ℝ) (s : RWRingJointState L) :
    rwRingGenObs L (fun _ ↦ c) s = 0 := by
  simp [rwRingGenObs_def]

private lemma sum_weighted_update_sub_one {L : ℕ} (α : Fin L → ℝ) (n : Fin L → ℕ) {i : Fin L}
    (hi : 0 < n i) :
    (∑ k : Fin L, α k * ((Function.update n i (n i - 1) k : ℕ) : ℝ)) =
      (∑ k : Fin L, α k * (n k : ℝ)) - α i := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ
    (fun k ↦ α k * ((Function.update n i (n i - 1) k : ℕ) : ℝ)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun k ↦ α k * (n k : ℝ)) (Finset.mem_univ i)
  have heq : ∑ k ∈ Finset.univ.erase i, α k * ((Function.update n i (n i - 1) k : ℕ) : ℝ) =
      ∑ k ∈ Finset.univ.erase i, α k * (n k : ℝ) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hcast : ((n i - 1 : ℕ) : ℝ) = (n i : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ n i by omega)
  simp only [Function.update_self, hcast] at h1
  linarith

private lemma sum_weighted_update_add_one {L : ℕ} (α : Fin L → ℝ) (n : Fin L → ℕ) (j : Fin L) :
    (∑ k : Fin L, α k * ((Function.update n j (n j + 1) k : ℕ) : ℝ)) =
      (∑ k : Fin L, α k * (n k : ℝ)) + α j := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ
    (fun k ↦ α k * ((Function.update n j (n j + 1) k : ℕ) : ℝ)) (Finset.mem_univ j)
  have h2 := Finset.add_sum_erase Finset.univ (fun k ↦ α k * (n k : ℝ)) (Finset.mem_univ j)
  have heq : ∑ k ∈ Finset.univ.erase j, α k * ((Function.update n j (n j + 1) k : ℕ) : ℝ) =
      ∑ k ∈ Finset.univ.erase j, α k * (n k : ℝ) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  simp only [Function.update_self, Nat.cast_add, Nat.cast_one] at h1
  linarith

private lemma sum_weighted_int_update {L : ℕ} (β : Fin L → ℝ) (Q : Fin L → ℤ) (i : Fin L)
    (d : ℤ) :
    (∑ k : Fin L, β k * ((Function.update Q i (Q i + d) k : ℤ) : ℝ)) =
      (∑ k : Fin L, β k * (Q k : ℝ)) + β i * (d : ℝ) := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ
    (fun k ↦ β k * ((Function.update Q i (Q i + d) k : ℤ) : ℝ)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun k ↦ β k * (Q k : ℝ)) (Finset.mem_univ i)
  have heq : ∑ k ∈ Finset.univ.erase i, β k * ((Function.update Q i (Q i + d) k : ℤ) : ℝ) =
      ∑ k ∈ Finset.univ.erase i, β k * (Q k : ℝ) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  simp only [Function.update_self, Int.cast_add] at h1
  linarith

/-- Total particle number `∑ k, n_k` is conserved by `rwRingGenObs`. -/
theorem rwRingGenObs_totalParticles (L : ℕ) [NeZero L] (s : RWRingJointState L) :
    rwRingGenObs L (fun st ↦ ∑ k : Fin L, (st.1 k : ℝ)) s = 0 := by
  rw [rwRingGenObs_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hfwd : (s.1 i : ℝ) * ((∑ k : Fin L, ((rwRingHopFwd L i s).1 k : ℝ)) -
      ∑ k : Fin L, (s.1 k : ℝ)) = 0 := by
    rcases Nat.eq_zero_or_pos (s.1 i) with h0 | hp
    · simp [h0]
    · have h1 := sum_weighted_update_sub_one (fun _ ↦ (1 : ℝ)) s.1 hp
      have h2 := sum_weighted_update_add_one (fun _ ↦ (1 : ℝ))
        (Function.update s.1 i (s.1 i - 1)) (ringNext L i)
      simp only [one_mul] at h1 h2
      have hsum : (∑ k : Fin L, ((rwRingHopFwd L i s).1 k : ℝ)) = ∑ k : Fin L, (s.1 k : ℝ) := by
        dsimp [rwRingHopFwd]; linarith
      rw [hsum]; ring
  have hbwd : (s.1 (ringNext L i) : ℝ) * ((∑ k : Fin L, ((rwRingHopBwd L i s).1 k : ℝ)) -
      ∑ k : Fin L, (s.1 k : ℝ)) = 0 := by
    rcases Nat.eq_zero_or_pos (s.1 (ringNext L i)) with h0 | hp
    · simp [h0]
    · have h1 := sum_weighted_update_sub_one (fun _ ↦ (1 : ℝ)) s.1 hp
      have h2 := sum_weighted_update_add_one (fun _ ↦ (1 : ℝ))
        (Function.update s.1 (ringNext L i) (s.1 (ringNext L i) - 1)) i
      simp only [one_mul] at h1 h2
      have hsum : (∑ k : Fin L, ((rwRingHopBwd L i s).1 k : ℝ)) = ∑ k : Fin L, (s.1 k : ℝ) := by
        dsimp [rwRingHopBwd]; linarith
      rw [hsum]; ring
  linarith

/-- Joint `(n, Q)` exponential tilt observable `exp(∑_i (α_i n_i + β_i Q_i))` (`main.tex` line
1488). -/
def rwRingTiltExp {L : ℕ} (α β : Fin L → ℝ) (s : RWRingJointState L) : ℝ :=
  Real.exp (∑ i : Fin L, (α i * (s.1 i : ℝ) + β i * (s.2 i : ℝ)))

theorem rwRingTiltExp_def {L : ℕ} (α β : Fin L → ℝ) (s : RWRingJointState L) :
    rwRingTiltExp α β s = Real.exp (∑ i : Fin L, (α i * (s.1 i : ℝ) + β i * (s.2 i : ℝ))) := rfl

/-- Exact action of `rwRingGenObs` on `rwRingTiltExp` (`main.tex` line 1493):
`(ℒ Ψ_s) = (∑_i n_i (e^{α_{i+1} - α_i + β_i} + e^{α_{i-1} - α_i - β_{i-1}} - 2)) Ψ_s`. -/
theorem rwRingGenObs_tiltExp (L : ℕ) [NeZero L] (α β : Fin L → ℝ) (s : RWRingJointState L) :
    rwRingGenObs L (rwRingTiltExp α β) s =
      (∑ i : Fin L, (s.1 i : ℝ) *
        (Real.exp (α (ringNext L i) - α i + β i) +
          Real.exp (α (ringPrev L i) - α i - β (ringPrev L i)) - 2)) *
        rwRingTiltExp α β s := by
  have hfwd : ∀ i : Fin L, (s.1 i : ℝ) * (rwRingTiltExp α β (rwRingHopFwd L i s) -
      rwRingTiltExp α β s) =
      (s.1 i : ℝ) * (Real.exp (α (ringNext L i) - α i + β i) - 1) * rwRingTiltExp α β s :=
    fun i ↦ by
      rcases Nat.eq_zero_or_pos (s.1 i) with h0 | hp
      · simp [h0]
      · have hn : ∑ k : Fin L, α k * (((rwRingHopFwd L i s).1 k : ℕ) : ℝ) =
            (∑ k : Fin L, α k * (s.1 k : ℝ)) - α i + α (ringNext L i) := by
          dsimp [rwRingHopFwd]
          rw [sum_weighted_update_add_one, sum_weighted_update_sub_one α s.1 hp]
        have hQ : ∑ k : Fin L, β k * (((rwRingHopFwd L i s).2 k : ℤ) : ℝ) =
            (∑ k : Fin L, β k * (s.2 k : ℝ)) + β i := by
          dsimp [rwRingHopFwd]
          simpa using sum_weighted_int_update β s.2 i 1
        have hexp : rwRingTiltExp α β (rwRingHopFwd L i s) =
            Real.exp (α (ringNext L i) - α i + β i) * rwRingTiltExp α β s := by
          rw [rwRingTiltExp_def, rwRingTiltExp_def, Finset.sum_add_distrib, hn, hQ,
            Finset.sum_add_distrib, ← Real.exp_add]
          congr 1; ring
        rw [hexp]; ring
  have hbwd : ∀ i : Fin L, (s.1 (ringNext L i) : ℝ) *
      (rwRingTiltExp α β (rwRingHopBwd L i s) - rwRingTiltExp α β s) =
      (s.1 (ringNext L i) : ℝ) * (Real.exp (α i - α (ringNext L i) - β i) - 1) *
        rwRingTiltExp α β s := fun i ↦ by
    rcases Nat.eq_zero_or_pos (s.1 (ringNext L i)) with h0 | hp
    · simp [h0]
    · have hn : ∑ k : Fin L, α k * (((rwRingHopBwd L i s).1 k : ℕ) : ℝ) =
          (∑ k : Fin L, α k * (s.1 k : ℝ)) - α (ringNext L i) + α i := by
        dsimp [rwRingHopBwd]
        rw [sum_weighted_update_add_one, sum_weighted_update_sub_one α s.1 hp]
      have hQ : ∑ k : Fin L, β k * (((rwRingHopBwd L i s).2 k : ℤ) : ℝ) =
          (∑ k : Fin L, β k * (s.2 k : ℝ)) - β i := by
        dsimp [rwRingHopBwd]
        have h := sum_weighted_int_update β s.2 i (-1)
        rw [show s.2 i + (-1 : ℤ) = s.2 i - 1 by omega] at h
        simpa [sub_eq_add_neg] using h
      have hexp : rwRingTiltExp α β (rwRingHopBwd L i s) =
          Real.exp (α i - α (ringNext L i) - β i) * rwRingTiltExp α β s := by
        rw [rwRingTiltExp_def, rwRingTiltExp_def, Finset.sum_add_distrib, hn, hQ,
          Finset.sum_add_distrib, ← Real.exp_add]
        congr 1; ring
      rw [hexp]; ring
  rw [rwRingGenObs_def]
  simp_rw [hfwd, hbwd, Finset.sum_add_distrib]
  have hreidx : (∑ i : Fin L, (s.1 (ringNext L i) : ℝ) *
      (Real.exp (α i - α (ringNext L i) - β i) - 1) * rwRingTiltExp α β s) =
      ∑ j : Fin L, (s.1 j : ℝ) *
        (Real.exp (α (ringPrev L j) - α j - β (ringPrev L j)) - 1) * rwRingTiltExp α β s := by
    rw [← Equiv.sum_comp (ringShiftEquiv L)
      (fun j ↦ (s.1 j : ℝ) * (Real.exp (α (ringPrev L j) - α j - β (ringPrev L j)) - 1) *
        rwRingTiltExp α β s)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (s.1 (ringNext L i) : ℝ) * _ * _ =
      (s.1 (ringNext L i) : ℝ) * (Real.exp (α (ringPrev L (ringNext L i)) -
        α (ringNext L i) - β (ringPrev L (ringNext L i))) - 1) * rwRingTiltExp α β s
    rw [ringPrev_ringNext]
  rw [hreidx, ← Finset.sum_add_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Joint `(n, Q)` moment generating function
`Ψ(α, β) = ∑_{s ∈ S} p(s) exp(∑_i (α_i n_i + β_i Q_i))` over a finite-support state ensemble
`(S, p)` (`main.tex` line 1488). -/
def rwRingMGF {L : ℕ} (S : Finset (RWRingJointState L)) (p : RWRingJointState L → ℝ)
    (α β : Fin L → ℝ) : ℝ :=
  ∑ s ∈ S, p s * rwRingTiltExp α β s

theorem rwRingMGF_def {L : ℕ} (S : Finset (RWRingJointState L)) (p : RWRingJointState L → ℝ)
    (α β : Fin L → ℝ) :
    rwRingMGF S p α β = ∑ s ∈ S, p s * rwRingTiltExp α β s := rfl

/-- Coordinate partial derivative `∂_{α_i} Ψ(α, β) = ∑_{s ∈ S} p(s) n_i exp(...)`. -/
theorem hasDerivAt_rwRingMGF_alpha {L : ℕ} (S : Finset (RWRingJointState L))
    (p : RWRingJointState L → ℝ) (α β : Fin L → ℝ) (i : Fin L) :
    HasDerivAt (fun a : ℝ ↦ rwRingMGF S p (Function.update α i a) β)
      (∑ s ∈ S, p s * ((s.1 i : ℝ) * rwRingTiltExp α β s)) (α i) := by
  classical
  have hsingle : ∀ s : RWRingJointState L,
      HasDerivAt (fun a : ℝ ↦ p s * rwRingTiltExp (Function.update α i a) β s)
        (p s * ((s.1 i : ℝ) * rwRingTiltExp α β s)) (α i) := fun s ↦ by
    let rest : ℝ := β i * (s.2 i : ℝ) +
      ∑ k ∈ Finset.univ.erase i, (α k * (s.1 k : ℝ) + β k * (s.2 k : ℝ))
    have hsum : ∀ a : ℝ,
        (∑ k : Fin L, (Function.update α i a k * (s.1 k : ℝ) + β k * (s.2 k : ℝ))) =
          a * (s.1 i : ℝ) + rest := fun a ↦ by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun k ↦ Function.update α i a k * (s.1 k : ℝ) + β k * (s.2 k : ℝ)) (Finset.mem_univ i)
      have heq : ∑ k ∈ Finset.univ.erase i,
          (Function.update α i a k * (s.1 k : ℝ) + β k * (s.2 k : ℝ)) =
          ∑ k ∈ Finset.univ.erase i, (α k * (s.1 k : ℝ) + β k * (s.2 k : ℝ)) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      simp only [Function.update_self, heq] at h1
      dsimp [rest]; linarith
    have hexp_d : HasDerivAt (fun a : ℝ ↦ p s * Real.exp (a * (s.1 i : ℝ) + rest))
        (p s * ((s.1 i : ℝ) * rwRingTiltExp α β s)) (α i) := by
      have hl : HasDerivAt (fun a : ℝ ↦ a * (s.1 i : ℝ) + rest) (s.1 i : ℝ) (α i) :=
        (((hasDerivAt_id (α i)).mul_const (s.1 i : ℝ)).add_const rest).congr_deriv (by ring)
      refine (hl.exp.const_mul (p s)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      have hα := hsum (α i)
      rw [Function.update_eq_self] at hα
      rw [rwRingTiltExp_def, hα]; ring
    exact hexp_d.congr_of_eventuallyEq (Eventually.of_forall fun a ↦ by
      dsimp; rw [rwRingTiltExp_def, hsum a])
  exact (HasDerivAt.fun_sum fun s _ ↦ hsingle s).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

/-- Closed first-order partial-differential operator identity for `Ψ` (`\label{psit}`, `main.tex`
lines 1493–1497): the ensemble expectation of `rwRingGenObs L (rwRingTiltExp α β)` equals
`∑_i (e^{α_{i+1}-α_i+β_i} + e^{α_{i-1}-α_i-β_{i-1}} - 2) ∂_{α_i} Ψ`. -/
theorem rwRingMGF_gen_eq_diff_op (L : ℕ) [NeZero L] (S : Finset (RWRingJointState L))
    (p : RWRingJointState L → ℝ) (α β : Fin L → ℝ) :
    (∑ s ∈ S, p s * rwRingGenObs L (rwRingTiltExp α β) s) =
      ∑ i : Fin L, (Real.exp (α (ringNext L i) - α i + β i) +
        Real.exp (α (ringPrev L i) - α i - β (ringPrev L i)) - 2) *
          deriv (fun a : ℝ ↦ rwRingMGF S p (Function.update α i a) β) (α i) := by
  simp_rw [(hasDerivAt_rwRingMGF_alpha S p α β _).deriv, rwRingGenObs_tiltExp, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Scaled microscopic random-walk coefficient `e^{A(x+h)-A(x)+h B(x)} + e^{A(x-h)-A(x)-h B(x-h)}
- 2` under `\label{scaling}` (`h = 1 / L`, `x = i / L`, `main.tex` lines 1495–1503). -/
def microRingRWKernel (A B : ℝ → ℝ) (x h : ℝ) : ℝ :=
  Real.exp (A (x + h) - A x + h * B x) + Real.exp (A (x - h) - A x - h * B (x - h)) - 2

theorem microRingRWKernel_def (A B : ℝ → ℝ) (x h : ℝ) :
    microRingRWKernel A B x h =
      Real.exp (A (x + h) - A x + h * B x) +
        Real.exp (A (x - h) - A x - h * B (x - h)) - 2 := rfl

/-- Diffusive scaling limit (`\label{scaling}` → `\label{dGdtau-micro}`, `main.tex` lines
1501–1510): as `h = 1 / L → 0` (`h ≠ 0`), `h⁻² * microRingRWKernel A B x h` converges to
`(A'(x) + B(x))^2 + (A''(x) + B'(x))`. -/
theorem tendsto_inv_sq_mul_microRingRWKernel {A B : ℝ → ℝ} (hA : ContDiff ℝ 2 A)
    (hB : ContDiff ℝ 1 B) (x : ℝ) :
    Tendsto (fun h : ℝ ↦ h⁻¹ ^ 2 * microRingRWKernel A B x h) (𝓝[≠] 0)
      (𝓝 ((deriv A x + B x) ^ 2 + (deriv (deriv A) x + deriv B x))) := by
  have hA1_cd : ContDiff ℝ 1 (deriv A) := (contDiff_succ_iff_deriv.mp hA).2.2
  have hA_d : Differentiable ℝ A := hA.differentiable (by decide)
  have hA'_d : Differentiable ℝ (deriv A) := hA1_cd.differentiable one_ne_zero
  have hB_d : Differentiable ℝ B := hB.differentiable one_ne_zero
  have hB'_c : Continuous (deriv B) := (contDiff_one_iff_deriv.mp hB).2
  let u₁ : ℝ → ℝ := fun h ↦ A (x + h) - A x + h * B x
  let u₁' : ℝ → ℝ := fun h ↦ deriv A (x + h) + B x
  let u₂ : ℝ → ℝ := fun h ↦ A (x - h) - A x - h * B (x - h)
  let u₂' : ℝ → ℝ := fun h ↦ -deriv A (x - h) - B (x - h) + h * deriv B (x - h)
  let f' : ℝ → ℝ := fun h ↦ u₁' h * Real.exp (u₁ h) + u₂' h * Real.exp (u₂ h)
  have hu₁ : ∀ h : ℝ, HasDerivAt u₁ (u₁' h) h := fun h ↦ by
    have hl : HasDerivAt (fun r ↦ x + r) 1 h := (hasDerivAt_const h x).add (hasDerivAt_id h)
      |>.congr_deriv (zero_add 1)
    have hAh : HasDerivAt (fun r ↦ A (x + r)) (deriv A (x + h)) h :=
      ((hA_d (x + h)).hasDerivAt.comp h hl).congr_deriv (mul_one _)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact ((hAh.sub_const (A x)).add ((hasDerivAt_id h).mul_const (B x))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [u₁']; ring)
  have hu₂ : ∀ h : ℝ, HasDerivAt u₂ (u₂' h) h := fun h ↦ by
    have hl : HasDerivAt (fun r ↦ x - r) (-1) h := (hasDerivAt_const h x).sub (hasDerivAt_id h)
      |>.congr_deriv (zero_sub 1)
    have hAh : HasDerivAt (fun r ↦ A (x - r)) (-deriv A (x - h)) h :=
      ((hA_d (x - h)).hasDerivAt.comp h hl).congr_deriv (by ring)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hBh : HasDerivAt (fun r ↦ B (x - r)) (-deriv B (x - h)) h :=
      ((hB_d (x - h)).hasDerivAt.comp h hl).congr_deriv (by ring)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact ((hAh.sub_const (A x)).sub ((hasDerivAt_id h).mul hBh)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [u₂']; ring)
  have hdf : ∀ h : ℝ, HasDerivAt (microRingRWKernel A B x) (f' h) h := fun h ↦
    ((((hu₁ h).exp).add ((hu₂ h).exp)).sub_const 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
      |>.congr_deriv (by dsimp [f']; ring)
  have hu₁'0 : HasDerivAt u₁' (deriv (deriv A) x) 0 := by
    have hl : HasDerivAt (fun r : ℝ ↦ x + r) 1 0 :=
      (hasDerivAt_const (0 : ℝ) x).add (hasDerivAt_id 0) |>.congr_deriv (zero_add 1)
    have hA'0 : HasDerivAt (fun r ↦ deriv A (x + r)) (deriv (deriv A) x) 0 :=
      ((hA'_d (x + 0)).hasDerivAt.comp 0 hl).congr_deriv (by simp)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact (hA'0.add_const (B x)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hmul_zero : HasDerivAt (fun h : ℝ ↦ h * deriv B (x - h)) (deriv B x) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hc : ContinuousAt (fun h : ℝ ↦ deriv B (x - h)) 0 :=
      (hB'_c.comp (continuous_const.sub continuous_id)).continuousAt
    have ht : Tendsto (fun h : ℝ ↦ deriv B (x - h)) (𝓝[≠] 0) (𝓝 (deriv B x)) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun h : ℝ ↦ deriv B (x - h)) =ᶠ[𝓝[≠] 0]
        slope (fun h : ℝ ↦ h * deriv B (x - h)) 0 := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      rw [slope_def_field]; simp only [zero_mul, sub_zero]
      field_simp [hh]
    exact ht.congr' hev
  have hu₂'0 : HasDerivAt u₂' (deriv (deriv A) x + 2 * deriv B x) 0 := by
    have hl : HasDerivAt (fun r : ℝ ↦ x - r) (-1) 0 :=
      (hasDerivAt_const (0 : ℝ) x).sub (hasDerivAt_id 0) |>.congr_deriv (zero_sub 1)
    have hA'0 : HasDerivAt (fun r ↦ -deriv A (x - r)) (deriv (deriv A) x) 0 :=
      (((hA'_d (x - 0)).hasDerivAt.comp 0 hl).neg).congr_deriv (by simp)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hB0 : HasDerivAt (fun r ↦ B (x - r)) (-deriv B x) 0 :=
      ((hB_d (x - 0)).hasDerivAt.comp 0 hl).congr_deriv (by simp)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact ((hA'0.sub hB0).add hmul_zero).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      |>.congr_deriv (by ring)
  have hd2 : HasDerivAt f' (2 * ((deriv A x + B x) ^ 2 + (deriv (deriv A) x + deriv B x))) 0 := by
    have ht1 : HasDerivAt (fun h ↦ u₁' h * Real.exp (u₁ h))
        (deriv (deriv A) x + (deriv A x + B x) ^ 2) 0 :=
      (hu₁'0.mul (hu₁ 0).exp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        |>.congr_deriv (by dsimp [u₁, u₁']; simp; ring)
    have ht2 : HasDerivAt (fun h ↦ u₂' h * Real.exp (u₂ h))
        (deriv (deriv A) x + 2 * deriv B x + (deriv A x + B x) ^ 2) 0 :=
      (hu₂'0.mul (hu₂ 0).exp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        |>.congr_deriv (by dsimp [u₂, u₂']; simp; ring)
    exact (ht1.add ht2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      |>.congr_deriv (by ring)
  have hf0 : microRingRWKernel A B x 0 = 0 := by simp [microRingRWKernel_def]; norm_num
  have hf'0 : f' 0 = 0 := by dsimp [f', u₁, u₁', u₂, u₂']; simp
  have hlim := tendsto_inv_sq_mul_of_deriv2_zero hf0 hdf hf'0 hd2
  simpa using hlim

/-- Rescaled continuum random-walk ring CGF rate (`L^2` times `\label{dGdtau-micro}`, `main.tex`
line 1509): `∫_{0..1} ((A'(x) + B(x))^2 + (A''(x) + B'(x))) ρ̃(x) dx`. -/
def microRingRWRate (ρTilde A B : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    ((deriv A x + B x) ^ 2 + (deriv (deriv A) x + deriv B x)) * ρTilde x

theorem microRingRWRate_def (ρTilde A B : ℝ → ℝ) :
    microRingRWRate ρTilde A B =
      ∫ x in (0 : ℝ)..1,
        ((deriv A x + B x) ^ 2 + (deriv (deriv A) x + deriv B x)) * ρTilde x := rfl

/-- Exact periodic integration-by-parts matching (`main.tex` lines 1518–1520): for `1`-periodic
fields, `macroRingCGFRate rwDiffusivity rwMobility ρTilde A B = microRingRWRate ρTilde A B`. -/
theorem macroRingCGFRate_rw_eq_microRingRWRate {ρTilde A B : ℝ → ℝ}
    (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 1 B) (hρ : ContDiff ℝ 1 ρTilde)
    (hAB_per : deriv A 0 + B 0 = deriv A 1 + B 1) (hρ_per : ρTilde 0 = ρTilde 1) :
    macroRingCGFRate rwDiffusivity rwMobility ρTilde A B = microRingRWRate ρTilde A B := by
  have hA1_cd : ContDiff ℝ 1 (deriv A) := (contDiff_succ_iff_deriv.mp hA).2.2
  have hA'_d : Differentiable ℝ (deriv A) := hA1_cd.differentiable one_ne_zero
  have hA''_c : Continuous (deriv (deriv A)) := (contDiff_one_iff_deriv.mp hA1_cd).2
  have hB_d : Differentiable ℝ B := hB.differentiable one_ne_zero
  have hB'_c : Continuous (deriv B) := (contDiff_one_iff_deriv.mp hB).2
  have hρ_d : Differentiable ℝ ρTilde := hρ.differentiable one_ne_zero
  have hρ'_c : Continuous (deriv ρTilde) := (contDiff_one_iff_deriv.mp hρ).2
  have hibp : ∫ x in (0 : ℝ)..1, (deriv A x + B x) * deriv ρTilde x =
      -∫ x in (0 : ℝ)..1, (deriv (deriv A) x + deriv B x) * ρTilde x :=
    ibp_unit_periodic (u := fun x ↦ deriv A x + B x) (v := ρTilde) hAB_per hρ_per
      (fun x _ ↦ ((hA'_d x).hasDerivAt.add (hB_d x).hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl))
      (fun x _ ↦ (hρ_d x).hasDerivAt)
      ((hA''_c.add hB'_c).continuousOn.congr fun _ _ ↦ rfl) hρ'_c.continuousOn
  have i1 : IntervalIntegrable (fun x ↦ (deriv A x + B x) ^ 2 * ρTilde x) volume 0 1 :=
    int_unit ((((hA1_cd.continuous.add hB.continuous).pow 2).mul
      hρ.continuous).continuousOn.congr fun _ _ ↦ rfl)
  have i2l : IntervalIntegrable (fun x ↦ (deriv A x + B x) * deriv ρTilde x) volume 0 1 :=
    int_unit (((hA1_cd.continuous.add hB.continuous).mul hρ'_c).continuousOn.congr
      fun _ _ ↦ rfl)
  have i2r : IntervalIntegrable (fun x ↦ (deriv (deriv A) x + deriv B x) * ρTilde x)
      volume 0 1 :=
    int_unit (((hA''_c.add hB'_c).mul hρ.continuous).continuousOn.congr fun _ _ ↦ rfl)
  have hlhs : macroRingCGFRate rwDiffusivity rwMobility ρTilde A B =
      (∫ x in (0 : ℝ)..1, (deriv A x + B x) ^ 2 * ρTilde x) -
        ∫ x in (0 : ℝ)..1, (deriv A x + B x) * deriv ρTilde x := by
    rw [macroRingCGFRate_def, ← intervalIntegral.integral_sub i1 i2l]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp; ring
  have hrhs : microRingRWRate ρTilde A B =
      (∫ x in (0 : ℝ)..1, (deriv A x + B x) ^ 2 * ρTilde x) +
        ∫ x in (0 : ℝ)..1, (deriv (deriv A) x + deriv B x) * ρTilde x := by
    rw [microRingRWRate_def, ← intervalIntegral.integral_add i1 i2r]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  linarith [hlhs, hrhs, hibp]

/-- Converse uniqueness of the transport coefficients (`main.tex` lines 1518–1520): if arbitrary
continuous `D` and `C^1` `σ` make `macroRingCGFRate D σ ρTilde A B = microRingRWRate ρTilde A B`
hold for smooth `1`-periodic profiles `ρTilde > 0` and fields `A, B`, then `σ r = 2 r` and
`D r = 1` for every `r > 0`. -/
theorem rw_transport_unique_of_macroRingCGFRate_eq {D σ : ℝ → ℝ}
    (hD : Continuous D) (hσ : ContDiff ℝ 1 σ)
    (hmatch : ∀ ρTilde A B : ℝ → ℝ, ContDiff ℝ 2 A → ContDiff ℝ 1 B → ContDiff ℝ 1 ρTilde →
      (∀ x, 0 < ρTilde x) → Function.Periodic A 1 → Function.Periodic B 1 →
      Function.Periodic ρTilde 1 →
      macroRingCGFRate D σ ρTilde A B = microRingRWRate ρTilde A B)
    {r : ℝ} (hr : 0 < r) :
    D r = rwDiffusivity r ∧ σ r = rwMobility r := by
  have hσ_eq : σ r = rwMobility r := by
    have hm := hmatch (fun _ ↦ r) (fun _ ↦ 0) (fun _ ↦ 1)
      contDiff_const contDiff_const contDiff_const (fun _ ↦ hr)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [macroRingCGFRate_def, microRingRWRate_def] at hm
    simp only [deriv_const', zero_add, one_pow, mul_zero, sub_zero, zero_add, one_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    rw [rwMobility_apply]; linarith
  refine ⟨?_, hσ_eq⟩
  let s : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi * x)
  let c : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
  have hs_cd : ContDiff ℝ 1 s := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hc_cd : ContDiff ℝ 1 c := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hs_per : Function.Periodic s 1 := fun x ↦ by
    dsimp [s]; rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
  have hc_per : Function.Periodic c 1 := fun x ↦ by
    dsimp [c]; rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  have hds : ∀ x : ℝ, deriv s x = 2 * Real.pi * c x := fun x ↦ by
    have hl : HasDerivAt (fun y ↦ 2 * Real.pi * y) (2 * Real.pi) x :=
      ((hasDerivAt_id x).const_mul (2 * Real.pi)).congr_deriv (mul_one _)
    exact (((Real.hasDerivAt_sin _).comp x hl).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [c]; ring)).deriv
  have hdc : ∀ x : ℝ, deriv c x = -(2 * Real.pi * s x) := fun x ↦ by
    have hl : HasDerivAt (fun y ↦ 2 * Real.pi * y) (2 * Real.pi) x :=
      ((hasDerivAt_id x).const_mul (2 * Real.pi)).congr_deriv (mul_one _)
    exact (((Real.hasDerivAt_cos _).comp x hl).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [s]; ring)).deriv
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hσ_d : Differentiable ℝ σ := hσ.differentiable one_ne_zero
  have hσ'_c : Continuous (deriv σ) := (contDiff_one_iff_deriv.mp hσ).2
  let F : ℝ → ℝ → ℝ := fun x ε ↦
    σ (r + ε * s x) * (c x) ^ 2 / 2 - 2 * Real.pi * ε * D (r + ε * s x) * (c x) ^ 2
  have hband_eq : ∀ ε ∈ Ioo (-δ) δ,
      (∫ x in (0 : ℝ)..1, F x ε) =
        ∫ x in (0 : ℝ)..1, ((c x) ^ 2 - 2 * Real.pi * s x) * (r + ε * s x) := fun ε hε ↦ by
    have hpos_ρ : ∀ x : ℝ, 0 < r + ε * s x := fun x ↦ by
      have habs : |ε * s x| ≤ |ε| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_sin_le_one _)
      have h1 := neg_abs_le (ε * s x)
      have h2 : |ε| < r / 2 := abs_lt.mpr hε
      linarith
    have hm := hmatch (fun x ↦ r + ε * s x) (fun _ ↦ 0) c
      contDiff_const hc_cd (contDiff_const.add (contDiff_const.mul hs_cd)) hpos_ρ
      (fun _ ↦ rfl) hc_per (fun x ↦ by dsimp; rw [hs_per x])
    rw [macroRingCGFRate_def, microRingRWRate_def] at hm
    have hl : (∫ x in (0 : ℝ)..1, F x ε) =
        ∫ x in (0 : ℝ)..1, (σ (r + ε * s x) * (deriv (fun _ : ℝ ↦ (0 : ℝ)) x + c x) ^ 2 / 2 -
          (deriv (fun _ : ℝ ↦ (0 : ℝ)) x + c x) * D (r + ε * s x) *
            deriv (fun y ↦ r + ε * s y) x) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hdρ : deriv (fun y ↦ r + ε * s y) x = ε * (2 * Real.pi * c x) := by
        have hsx : HasDerivAt s (2 * Real.pi * c x) x := (hds x) ▸ (hs_cd.differentiable
          one_ne_zero x).hasDerivAt
        exact (((hasDerivAt_const x r).add (hsx.const_mul ε)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)).deriv
      simp only [deriv_const', zero_add, hdρ]; dsimp [F]; ring
    have hr_int : (∫ x in (0 : ℝ)..1,
        ((deriv (fun _ : ℝ ↦ (0 : ℝ)) x + c x) ^ 2 +
          (deriv (deriv fun _ : ℝ ↦ (0 : ℝ)) x + deriv c x)) * (r + ε * s x)) =
        ∫ x in (0 : ℝ)..1, ((c x) ^ 2 - 2 * Real.pi * s x) * (r + ε * s x) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [deriv_const', zero_add, hdc x]; ring
    linarith [hm, hl, hr_int]
  have hslope_lhs : Tendsto (fun ε : ℝ ↦ ((∫ x in (0 : ℝ)..1, F x ε) -
      ∫ x in (0 : ℝ)..1, F x 0) / ε) (𝓝[≠] 0) (𝓝 (-Real.pi * D r)) := by
    let G₁ : ℝ → ℝ → ℝ := fun x ε ↦ σ (r + ε * s x) * (c x) ^ 2 / 2
    let G₁' : ℝ → ℝ → ℝ := fun x ε ↦ deriv σ (r + ε * s x) * s x * (c x) ^ 2 / 2
    let rect : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 - δ / 2) (0 + δ / 2)
    have harg : Continuous (fun p : ℝ × ℝ ↦ r + p.2 * s p.1) :=
      continuous_const.add (continuous_snd.mul (hs_cd.continuous.comp continuous_fst))
    have hdG₁ : HasDerivAt (fun ε ↦ ∫ x in (0 : ℝ)..1, G₁ x ε)
        (∫ x in (0 : ℝ)..1, G₁' x 0) 0 :=
      hasDerivAt_param_unit (half_pos hδ)
        ((((hσ.continuous.comp harg).mul ((hc_cd.continuous.comp continuous_fst).pow 2)).div_const
          2).continuousOn.congr fun ⟨_, _⟩ _ ↦ rfl)
        (((((hσ'_c.comp harg).mul (hs_cd.continuous.comp continuous_fst)).mul
          ((hc_cd.continuous.comp continuous_fst).pow 2)).div_const 2).continuousOn.congr
          fun ⟨_, _⟩ _ ↦ rfl)
        (fun x _ ε _ ↦ by
          have hl : HasDerivAt (fun u : ℝ ↦ r + u * s x) (s x) ε :=
            ((hasDerivAt_const ε r).add ((hasDerivAt_id ε).mul_const (s x))).congr_of_eventuallyEq
              (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
          exact ((((hσ_d _).hasDerivAt.comp ε hl).mul_const ((c x) ^ 2)).div_const 2)
            |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
    have hG₁'_zero : ∫ x in (0 : ℝ)..1, G₁' x 0 = 0 := by
      have heq : (fun x ↦ G₁' x 0) = fun x ↦
          (deriv σ r / 2) * (Real.sin (2 * Real.pi * x) * (Real.cos (2 * Real.pi * x)) ^ 2) :=
        funext fun x ↦ by dsimp [G₁', s, c]; simp only [zero_mul, add_zero]; ring
      rw [heq, intervalIntegral.integral_const_mul, integral_sin_cos_sq_two_pi, mul_zero]
    have hsl1 : Tendsto (fun ε : ℝ ↦ ((∫ x in (0 : ℝ)..1, G₁ x ε) -
        ∫ x in (0 : ℝ)..1, G₁ x 0) / ε) (𝓝[≠] 0) (𝓝 0) := by
      rw [hG₁'_zero] at hdG₁
      refine (hasDerivAt_iff_tendsto_slope.mp hdG₁).congr fun ε ↦ ?_
      rw [slope_def_field]; ring
    let H₂ : ℝ → ℝ := fun ε ↦ ∫ x in (0 : ℝ)..1, 2 * Real.pi * D (r + ε * s x) * (c x) ^ 2
    have hH₂_int : Continuous
        (Function.uncurry fun ε x ↦ 2 * Real.pi * D (r + ε * s x) * (c x) ^ 2) := by
      have harg2 : Continuous (fun p : ℝ × ℝ ↦ r + p.1 * s p.2) :=
        continuous_const.add (continuous_fst.mul (hs_cd.continuous.comp continuous_snd))
      have hprod : Continuous (fun p : ℝ × ℝ ↦
          (2 * Real.pi) * D (r + p.1 * s p.2) * (c p.2) ^ 2) :=
        ((continuous_const.mul (hD.comp harg2)).mul ((hc_cd.continuous.comp continuous_snd).pow 2))
      exact hprod
    have hH₂_c : Continuous H₂ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hH₂_int 0 1
    have hH₂0 : H₂ 0 = Real.pi * D r := by
      have heq : (fun x : ℝ ↦ 2 * Real.pi * D (r + (0 : ℝ) * s x) * (c x) ^ 2) =
          fun x ↦ (2 * Real.pi * D r) * (Real.cos (2 * Real.pi * x)) ^ 2 :=
        funext fun x ↦ by dsimp [c]; simp
      rw [show H₂ 0 = ∫ x in (0 : ℝ)..1, 2 * Real.pi * D (r + (0 : ℝ) * s x) * (c x) ^ 2 from rfl,
        heq, intervalIntegral.integral_const_mul, integral_sin_sq_and_cos_sq_unit.2]; ring
    have ht_comb : Tendsto (fun ε : ℝ ↦ ((∫ x in (0 : ℝ)..1, G₁ x ε) -
        ∫ x in (0 : ℝ)..1, G₁ x 0) / ε - H₂ ε) (𝓝[≠] 0) (𝓝 (-Real.pi * D r)) := by
      simpa [hH₂0] using hsl1.sub (hH₂_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hev_lhs : (fun ε : ℝ ↦ ((∫ x in (0 : ℝ)..1, G₁ x ε) -
          ∫ x in (0 : ℝ)..1, G₁ x 0) / ε - H₂ ε) =ᶠ[𝓝[≠] 0]
        fun ε ↦ ((∫ x in (0 : ℝ)..1, F x ε) - ∫ x in (0 : ℝ)..1, F x 0) / ε := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
      have iG : IntervalIntegrable (fun x ↦ G₁ x ε) volume 0 1 :=
        (((hσ.continuous.comp (continuous_const.add (continuous_const.mul hs_cd.continuous))
          |>.mul (hc_cd.continuous.pow 2)).div_const 2).continuousOn.congr
          fun _ _ ↦ rfl).intervalIntegrable
      have iD : IntervalIntegrable
          (fun x ↦ 2 * Real.pi * D (r + ε * s x) * (c x) ^ 2) volume 0 1 :=
        ((((continuous_const.mul (hD.comp (continuous_const.add
          (continuous_const.mul hs_cd.continuous)))).mul
          (hc_cd.continuous.pow 2))).continuousOn.congr fun _ _ ↦ rfl).intervalIntegrable
      have hFε : (∫ x in (0 : ℝ)..1, F x ε) = (∫ x in (0 : ℝ)..1, G₁ x ε) - ε * H₂ ε := by
        have hc : (fun x ↦ F x ε) =
            fun x ↦ G₁ x ε - ε * (2 * Real.pi * D (r + ε * s x) * (c x) ^ 2) :=
          funext fun x ↦ by dsimp [F, G₁]; ring
        rw [hc, intervalIntegral.integral_sub iG (iD.const_mul ε),
          intervalIntegral.integral_const_mul]
      have hF0 : (∫ x in (0 : ℝ)..1, F x 0) = ∫ x in (0 : ℝ)..1, G₁ x 0 :=
        intervalIntegral.integral_congr fun x _ ↦ by dsimp [F, G₁]; ring
      rw [hFε, hF0]; field_simp [hε]; ring
    exact ht_comb.congr' hev_lhs
  have hslope_rhs : Tendsto (fun ε : ℝ ↦
      ((∫ x in (0 : ℝ)..1, ((c x) ^ 2 - 2 * Real.pi * s x) * (r + ε * s x)) -
        ∫ x in (0 : ℝ)..1, ((c x) ^ 2 - 2 * Real.pi * s x) * r) / ε) (𝓝[≠] 0) (𝓝 (-Real.pi)) := by
    let K : ℝ := ∫ x in (0 : ℝ)..1, ((c x) ^ 2 - 2 * Real.pi * s x) * s x
    have hK : K = -Real.pi := by
      have hc : (fun x ↦ ((c x) ^ 2 - 2 * Real.pi * s x) * s x) =
          fun x ↦ Real.sin (2 * Real.pi * x) * (Real.cos (2 * Real.pi * x)) ^ 2 -
            (2 * Real.pi) * (Real.sin (2 * Real.pi * x)) ^ 2 :=
        funext fun x ↦ by dsimp [s, c]; ring
      have i1 : IntervalIntegrable
          (fun x ↦ Real.sin (2 * Real.pi * x) * (Real.cos (2 * Real.pi * x)) ^ 2) volume 0 1 :=
        ((hs_cd.continuous.mul (hc_cd.continuous.pow 2)).continuousOn.congr
          fun _ _ ↦ rfl).intervalIntegrable
      have i2 : IntervalIntegrable
          (fun x ↦ (2 * Real.pi) * (Real.sin (2 * Real.pi * x)) ^ 2) volume 0 1 :=
        (((hs_cd.continuous.pow 2).const_mul (2 * Real.pi)).continuousOn.congr
          fun _ _ ↦ rfl).intervalIntegrable
      dsimp [K]
      rw [hc, intervalIntegral.integral_sub i1 i2, integral_sin_cos_sq_two_pi,
        intervalIntegral.integral_const_mul, integral_sin_sq_and_cos_sq_unit.1]; ring
    have hlin : ∀ ε : ℝ,
        (∫ x in (0 : ℝ)..1, ((c x) ^ 2 - 2 * Real.pi * s x) * (r + ε * s x)) =
          (∫ x in (0 : ℝ)..1, ((c x) ^ 2 - 2 * Real.pi * s x) * r) + ε * K := fun ε ↦ by
      have hc : (fun x ↦ ((c x) ^ 2 - 2 * Real.pi * s x) * (r + ε * s x)) =
          fun x ↦ ((c x) ^ 2 - 2 * Real.pi * s x) * r +
            ε * (((c x) ^ 2 - 2 * Real.pi * s x) * s x) := funext fun x ↦ by ring
      have ir : IntervalIntegrable (fun x ↦ ((c x) ^ 2 - 2 * Real.pi * s x) * r) volume 0 1 :=
        ((((hc_cd.continuous.pow 2).sub (hs_cd.continuous.const_mul (2 * Real.pi)))
          |>.mul_const r).continuousOn.congr fun _ _ ↦ rfl).intervalIntegrable
      have ik : IntervalIntegrable (fun x ↦ ((c x) ^ 2 - 2 * Real.pi * s x) * s x) volume 0 1 :=
        ((((hc_cd.continuous.pow 2).sub (hs_cd.continuous.const_mul (2 * Real.pi)))
          |>.mul hs_cd.continuous).continuousOn.congr fun _ _ ↦ rfl).intervalIntegrable
      rw [hc, intervalIntegral.integral_add ir (ik.const_mul ε),
        intervalIntegral.integral_const_mul]
    have hev_rhs : (fun _ : ℝ ↦ -Real.pi) =ᶠ[𝓝[≠] 0] fun ε ↦
        ((∫ x in (0 : ℝ)..1, ((c x) ^ 2 - 2 * Real.pi * s x) * (r + ε * s x)) -
          ∫ x in (0 : ℝ)..1, ((c x) ^ 2 - 2 * Real.pi * s x) * r) / ε := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
      rw [hlin ε, add_sub_cancel_left, mul_div_cancel_left₀ K hε, hK]
    exact (tendsto_const_nhds (x := -Real.pi)).congr' hev_rhs
  have heq_sl : (fun ε : ℝ ↦ ((∫ x in (0 : ℝ)..1, F x ε) - ∫ x in (0 : ℝ)..1, F x 0) / ε) =ᶠ[𝓝[≠] 0]
      fun ε ↦ ((∫ x in (0 : ℝ)..1, ((c x) ^ 2 - 2 * Real.pi * s x) * (r + ε * s x)) -
        ∫ x in (0 : ℝ)..1, ((c x) ^ 2 - 2 * Real.pi * s x) * r) / ε := by
    have h0 := hband_eq 0 ⟨by linarith, hδ⟩
    simp only [zero_mul, add_zero] at h0
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)] with ε hε
    rw [hband_eq ε hε, h0]
  have hlim_eq := tendsto_nhds_unique (hslope_lhs.congr' heq_sl) hslope_rhs
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [rwDiffusivity_apply]
  exact mul_left_cancel₀ (neg_ne_zero.mpr hpi_ne) (by linarith)

/-! ### Section 12.2 Remark: SSEP on a Ring -/

/-- Joint microscopic state `(c, Q)` of the SSEP on a ring of `L` sites (`c : Fin L → Bool`
hard-core occupations, `Q : Fin L → ℤ` integrated bond currents, `main.tex` lines 1523–1530). -/
abbrev SSEPRingJointState (L : ℕ) : Type := (Fin L → Bool) × (Fin L → ℤ)

/-- Forward SSEP hop across bond `(i, ringNext L i)` (`(true, false) ↦ (false, true)`,
`Q_i ↦ Q_i + 1`). -/
def ssepRingHopFwd (L : ℕ) [NeZero L] (i : Fin L) (s : SSEPRingJointState L) :
    SSEPRingJointState L :=
  (Function.update (Function.update s.1 i false) (ringNext L i) true,
    Function.update s.2 i (s.2 i + 1))

/-- Backward SSEP hop across bond `(i, ringNext L i)` (`(false, true) ↦ (true, false)`,
`Q_i ↦ Q_i - 1`). -/
def ssepRingHopBwd (L : ℕ) [NeZero L] (i : Fin L) (s : SSEPRingJointState L) :
    SSEPRingJointState L :=
  (Function.update (Function.update s.1 (ringNext L i) false) i true,
    Function.update s.2 i (s.2 i - 1))

/-- Continuous-time Markov generator of the SSEP on a ring of `L` sites acting on joint `(c, Q)`
observables (`main.tex` lines 1523–1528). -/
def ssepRingGenObs (L : ℕ) [NeZero L] (F : SSEPRingJointState L → ℝ)
    (s : SSEPRingJointState L) : ℝ :=
  ∑ i : Fin L, (occInd (s.1 i) * (1 - occInd (s.1 (ringNext L i))) *
      (F (ssepRingHopFwd L i s) - F s) +
    occInd (s.1 (ringNext L i)) * (1 - occInd (s.1 i)) *
      (F (ssepRingHopBwd L i s) - F s))

/-- Joint `(c, Q)` exponential tilt `exp(∑_i (α_i n_i + β_i Q_i))` for the SSEP on a ring. -/
def ssepRingTiltExp {L : ℕ} (α β : Fin L → ℝ) (s : SSEPRingJointState L) : ℝ :=
  Real.exp (∑ i : Fin L, (α i * occInd (s.1 i) + β i * (s.2 i : ℝ)))

theorem ssepRingTiltExp_def {L : ℕ} (α β : Fin L → ℝ) (s : SSEPRingJointState L) :
    ssepRingTiltExp α β s =
      Real.exp (∑ i : Fin L, (α i * occInd (s.1 i) + β i * (s.2 i : ℝ))) := rfl

/-- Joint `(c, Q)` moment generating function `Ψ(α, β)` for the SSEP on a ring. -/
def ssepRingMGF {L : ℕ} (S : Finset (SSEPRingJointState L)) (p : SSEPRingJointState L → ℝ)
    (α β : Fin L → ℝ) : ℝ :=
  ∑ s ∈ S, p s * ssepRingTiltExp α β s

theorem ssepRingMGF_def {L : ℕ} (S : Finset (SSEPRingJointState L))
    (p : SSEPRingJointState L → ℝ) (α β : Fin L → ℝ) :
    ssepRingMGF S p α β = ∑ s ∈ S, p s * ssepRingTiltExp α β s := rfl

private lemma sum_occInd_two_updates {L : ℕ} (α : Fin L → ℝ) (c : Fin L → Bool) {u v : Fin L}
    (huv : u ≠ v) (hu : c u = true) (hv : c v = false) :
    (∑ k : Fin L, α k * occInd (Function.update (Function.update c u false) v true k)) =
      (∑ k : Fin L, α k * occInd (c k)) - α u + α v := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ
    (fun k ↦ α k * occInd (Function.update (Function.update c u false) v true k))
    (Finset.mem_univ v)
  have h2 := Finset.add_sum_erase (Finset.univ.erase v)
    (fun k ↦ α k * occInd (Function.update (Function.update c u false) v true k))
    (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)
  have h3 := Finset.add_sum_erase Finset.univ (fun k ↦ α k * occInd (c k)) (Finset.mem_univ v)
  have h4 := Finset.add_sum_erase (Finset.univ.erase v) (fun k ↦ α k * occInd (c k))
    (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)
  have hrest : ∑ k ∈ (Finset.univ.erase v).erase u,
      α k * occInd (Function.update (Function.update c u false) v true k) =
      ∑ k ∈ (Finset.univ.erase v).erase u, α k * occInd (c k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hku : k ≠ u := (Finset.mem_erase.mp hk).1
      have hkv : k ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [Function.update_of_ne hkv, Function.update_of_ne hku]
  simp only [Function.update_self, Function.update_of_ne huv, hu, hv, occInd_true,
    occInd_false, mul_one, mul_zero, zero_add] at h1 h2 h3 h4
  linarith

private lemma deriv_ssepRingMGF_alpha {L : ℕ} (S : Finset (SSEPRingJointState L))
    (p : SSEPRingJointState L → ℝ) (α β : Fin L → ℝ) (i : Fin L) :
    deriv (fun a : ℝ ↦ ssepRingMGF S p (Function.update α i a) β) (α i) =
      ∑ s ∈ S, p s * (occInd (s.1 i) * ssepRingTiltExp α β s) := by
  classical
  have hd : HasDerivAt (fun a : ℝ ↦ ssepRingMGF S p (Function.update α i a) β)
      (∑ s ∈ S, p s * (occInd (s.1 i) * ssepRingTiltExp α β s)) (α i) := by
    refine (HasDerivAt.fun_sum fun s _ ↦ ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    let rest : ℝ := β i * (s.2 i : ℝ) +
      ∑ k ∈ Finset.univ.erase i, (α k * occInd (s.1 k) + β k * (s.2 k : ℝ))
    have hsum : ∀ a : ℝ,
        (∑ k : Fin L, (Function.update α i a k * occInd (s.1 k) + β k * (s.2 k : ℝ))) =
          a * occInd (s.1 i) + rest := fun a ↦ by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun k ↦ Function.update α i a k * occInd (s.1 k) + β k * (s.2 k : ℝ)) (Finset.mem_univ i)
      have heq : ∑ k ∈ Finset.univ.erase i,
          (Function.update α i a k * occInd (s.1 k) + β k * (s.2 k : ℝ)) =
          ∑ k ∈ Finset.univ.erase i, (α k * occInd (s.1 k) + β k * (s.2 k : ℝ)) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      simp only [Function.update_self, heq] at h1
      dsimp [rest]; linarith
    have hl : HasDerivAt (fun a : ℝ ↦ a * occInd (s.1 i) + rest) (occInd (s.1 i)) (α i) :=
      (((hasDerivAt_id (α i)).mul_const (occInd (s.1 i))).add_const rest).congr_deriv (by ring)
    have hexp_d : HasDerivAt (fun a : ℝ ↦ p s * Real.exp (a * occInd (s.1 i) + rest))
        (p s * (occInd (s.1 i) * ssepRingTiltExp α β s)) (α i) := by
      refine (hl.exp.const_mul (p s)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      have hα := hsum (α i)
      rw [Function.update_eq_self] at hα
      rw [ssepRingTiltExp_def, hα]; ring
    exact hexp_d.congr_of_eventuallyEq
      (Eventually.of_forall fun a ↦ by dsimp; rw [ssepRingTiltExp_def, hsum a])
  exact hd.deriv

private lemma deriv2_ssepRingMGF_alpha {L : ℕ} (S : Finset (SSEPRingJointState L))
    (p : SSEPRingJointState L → ℝ) (α β : Fin L → ℝ) {i j : Fin L} (hij : i ≠ j) :
    deriv (fun a : ℝ ↦ deriv (fun b : ℝ ↦
      ssepRingMGF S p (Function.update (Function.update α i a) j b) β) (α j)) (α i) =
      ∑ s ∈ S, p s * (occInd (s.1 i) * occInd (s.1 j) * ssepRingTiltExp α β s) := by
  classical
  have hinner : ∀ a : ℝ, deriv (fun b : ℝ ↦
      ssepRingMGF S p (Function.update (Function.update α i a) j b) β) (α j) =
      ∑ s ∈ S, (p s * occInd (s.1 j)) * ssepRingTiltExp (Function.update α i a) β s := fun a ↦ by
    have haj : Function.update α i a j = α j := Function.update_of_ne hij.symm a α
    have h1 := deriv_ssepRingMGF_alpha S p (Function.update α i a) β j
    rw [haj] at h1
    rw [h1]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [hinner, ← ssepRingMGF_def, deriv_ssepRingMGF_alpha]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Exact second-order partial-differential equation for the SSEP ring MGF (`main.tex` lines
1525–1528): on a ring of `L ≥ 2` sites, the generator expectation of `ssepRingTiltExp` equals
`∑_i [(e^{α_{i+1}-α_i+β_i} - 1)(∂_{α_i} - ∂^2_{α_i, α_{i+1}}) Ψ +
      (e^{-α_{i+1}+α_i-β_i} - 1)(∂_{α_{i+1}} - ∂^2_{α_i, α_{i+1}}) Ψ]`. -/
theorem ssepRingMGF_gen_eq_diff_op {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (S : Finset (SSEPRingJointState L)) (p : SSEPRingJointState L → ℝ) (α β : Fin L → ℝ) :
    (∑ s ∈ S, p s * ssepRingGenObs L (ssepRingTiltExp α β) s) =
      ∑ i : Fin L,
        ((Real.exp (α (ringNext L i) - α i + β i) - 1) *
          (deriv (fun a : ℝ ↦ ssepRingMGF S p (Function.update α i a) β) (α i) -
            deriv (fun a : ℝ ↦ deriv (fun b : ℝ ↦
              ssepRingMGF S p (Function.update (Function.update α i a) (ringNext L i) b) β)
              (α (ringNext L i))) (α i)) +
        (Real.exp (-(α (ringNext L i)) + α i - β i) - 1) *
          (deriv (fun b : ℝ ↦ ssepRingMGF S p (Function.update α (ringNext L i) b) β)
              (α (ringNext L i)) -
            deriv (fun a : ℝ ↦ deriv (fun b : ℝ ↦
              ssepRingMGF S p (Function.update (Function.update α i a) (ringNext L i) b) β)
              (α (ringNext L i))) (α i))) := by
  have hstate : ∀ (s : SSEPRingJointState L) (i : Fin L),
      occInd (s.1 i) * (1 - occInd (s.1 (ringNext L i))) *
        (ssepRingTiltExp α β (ssepRingHopFwd L i s) - ssepRingTiltExp α β s) +
      occInd (s.1 (ringNext L i)) * (1 - occInd (s.1 i)) *
        (ssepRingTiltExp α β (ssepRingHopBwd L i s) - ssepRingTiltExp α β s) =
      (Real.exp (α (ringNext L i) - α i + β i) - 1) *
        (occInd (s.1 i) - occInd (s.1 i) * occInd (s.1 (ringNext L i))) * ssepRingTiltExp α β s +
      (Real.exp (-(α (ringNext L i)) + α i - β i) - 1) *
        (occInd (s.1 (ringNext L i)) - occInd (s.1 i) * occInd (s.1 (ringNext L i))) *
        ssepRingTiltExp α β s := fun s i ↦ by
    have hne : i ≠ ringNext L i := (ringNext_ne_self hL i).symm
    cases hi : s.1 i <;> cases hj : s.1 (ringNext L i)
    · simp [occInd_false]
    · have hb : ssepRingTiltExp α β (ssepRingHopBwd L i s) =
          Real.exp (-(α (ringNext L i)) + α i - β i) * ssepRingTiltExp α β s := by
        have hn := sum_occInd_two_updates α s.1 hne.symm hj hi
        have hQ : ∑ k : Fin L, β k * (((ssepRingHopBwd L i s).2 k : ℤ) : ℝ) =
            (∑ k : Fin L, β k * (s.2 k : ℝ)) - β i := by
          dsimp [ssepRingHopBwd]
          have h := sum_weighted_int_update β s.2 i (-1)
          rw [show s.2 i + (-1 : ℤ) = s.2 i - 1 by omega] at h
          simpa [sub_eq_add_neg] using h
        rw [ssepRingTiltExp_def, ssepRingTiltExp_def, Finset.sum_add_distrib,
          show (ssepRingHopBwd L i s).1 =
            Function.update (Function.update s.1 (ringNext L i) false) i true from rfl,
          hn, hQ, Finset.sum_add_distrib, ← Real.exp_add]
        congr 1; ring
      rw [hb]; simp [occInd_true, occInd_false]; ring
    · have hf : ssepRingTiltExp α β (ssepRingHopFwd L i s) =
          Real.exp (α (ringNext L i) - α i + β i) * ssepRingTiltExp α β s := by
        have hn := sum_occInd_two_updates α s.1 hne hi hj
        have hQ : ∑ k : Fin L, β k * (((ssepRingHopFwd L i s).2 k : ℤ) : ℝ) =
            (∑ k : Fin L, β k * (s.2 k : ℝ)) + β i := by
          dsimp [ssepRingHopFwd]
          simpa using sum_weighted_int_update β s.2 i 1
        rw [ssepRingTiltExp_def, ssepRingTiltExp_def, Finset.sum_add_distrib,
          show (ssepRingHopFwd L i s).1 =
            Function.update (Function.update s.1 i false) (ringNext L i) true from rfl,
          hn, hQ, Finset.sum_add_distrib, ← Real.exp_add]
        congr 1; ring
      rw [hf]; simp [occInd_true, occInd_false]; ring
    · simp [occInd_true]
  have hd_eq : ∀ i : Fin L,
      deriv (fun a : ℝ ↦ deriv (fun b : ℝ ↦
        ssepRingMGF S p (Function.update (Function.update α i a) (ringNext L i) b) β)
        (α (ringNext L i))) (α i) =
      ∑ s ∈ S, p s * (occInd (s.1 i) * occInd (s.1 (ringNext L i)) * ssepRingTiltExp α β s) :=
    fun i ↦ deriv2_ssepRingMGF_alpha S p α β (ringNext_ne_self hL i).symm
  simp_rw [ssepRingGenObs, hstate, deriv_ssepRingMGF_alpha, hd_eq, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Microscopic SSEP bond rate kernel under local product profile `ρTilde` and diffusive tilt
`α_i = A(x)`, `α_{i+1} = A(x + h)`, `β_i = h B(x)` (`main.tex` lines 1525–1530). -/
def microRingSSEPKernel (A B ρTilde : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (Real.exp (A (x + h) - A x + h * B x) - 1) * (ρTilde x * (1 - ρTilde (x + h))) +
    (Real.exp (-(A (x + h) - A x + h * B x)) - 1) * (ρTilde (x + h) * (1 - ρTilde x))

theorem microRingSSEPKernel_def (A B ρTilde : ℝ → ℝ) (x h : ℝ) :
    microRingSSEPKernel A B ρTilde x h =
      (Real.exp (A (x + h) - A x + h * B x) - 1) * (ρTilde x * (1 - ρTilde (x + h))) +
        (Real.exp (-(A (x + h) - A x + h * B x)) - 1) *
          (ρTilde (x + h) * (1 - ρTilde x)) := rfl

/-- Diffusive scaling limit for the SSEP on a ring (`main.tex` lines 1529–1530): as `h = 1 / L → 0`
(`h ≠ 0`), `h⁻² * microRingSSEPKernel A B ρTilde x h` converges pointwise to the SSEP macroscopic
integrand `ssepMobility (ρTilde x) * (A'(x) + B(x))^2 / 2 -
(A'(x) + B(x)) * ssepDiffusivity (ρTilde x) * ρTilde'(x)`. -/
theorem tendsto_inv_sq_mul_microRingSSEPKernel {A B ρTilde : ℝ → ℝ} {x : ℝ}
    (hA : HasDerivAt A (deriv A x) x) (hρ : HasDerivAt ρTilde (deriv ρTilde x) x) :
    Tendsto (fun h : ℝ ↦ h⁻¹ ^ 2 * microRingSSEPKernel A B ρTilde x h) (𝓝[≠] 0)
      (𝓝 (ssepMobility (ρTilde x) * (deriv A x + B x) ^ 2 / 2 -
        (deriv A x + B x) * ssepDiffusivity (ρTilde x) * deriv ρTilde x)) := by
  let u : ℝ → ℝ := fun h ↦ A (x + h) - A x + h * B x
  have hu0 : HasDerivAt u (deriv A x + B x) 0 := by
    have hl : HasDerivAt (fun h : ℝ ↦ x + h) 1 0 :=
      (hasDerivAt_const (0 : ℝ) x).add (hasDerivAt_id 0) |>.congr_deriv (zero_add 1)
    have hA0 : HasDerivAt (fun h : ℝ ↦ A (x + h)) (deriv A x) 0 :=
      ((by simpa using hA : HasDerivAt A (deriv A x) (x + 0)).comp 0 hl).congr_deriv (mul_one _)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact ((hA0.sub_const (A x)).add ((hasDerivAt_id (0 : ℝ)).mul_const (B x)))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  have hsinh : Tendsto (fun h : ℝ ↦ (Real.exp (u h) - Real.exp (-(u h))) / (2 * h)) (𝓝[≠] 0)
      (𝓝 (deriv A x + B x)) := by
    have hd : HasDerivAt (fun h : ℝ ↦ (Real.exp (u h) - Real.exp (-(u h))) / 2)
        (deriv A x + B x) 0 :=
      (((hu0.exp).sub (hu0.neg.exp)).div_const 2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
        |>.congr_deriv (by dsimp [u]; simp; ring)
    refine (hasDerivAt_iff_tendsto_slope.mp hd).congr fun h ↦ ?_
    rw [slope_def_field]; dsimp [u]; simp [div_div, mul_comm]
  have hhalf : Tendsto (fun h : ℝ ↦ (Real.exp (u h / 2) - Real.exp (-(u h / 2))) / h) (𝓝[≠] 0)
      (𝓝 (deriv A x + B x)) := by
    have hd : HasDerivAt (fun h : ℝ ↦ Real.exp (u h / 2) - Real.exp (-(u h / 2)))
        (deriv A x + B x) 0 :=
      ((((hu0.div_const 2).exp).sub ((hu0.div_const 2).neg.exp)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl))
        |>.congr_deriv (by dsimp [u]; simp)
    refine (hasDerivAt_iff_tendsto_slope.mp hd).congr fun h ↦ ?_
    rw [slope_def_field]; dsimp [u]; simp [div_eq_inv_mul]
  have hρ_sl : Tendsto (fun h : ℝ ↦ (ρTilde x - ρTilde (x + h)) / h) (𝓝[≠] 0)
      (𝓝 (-deriv ρTilde x)) := by
    have hl : HasDerivAt (fun h : ℝ ↦ x + h) 1 0 :=
      (hasDerivAt_const (0 : ℝ) x).add (hasDerivAt_id 0) |>.congr_deriv (zero_add 1)
    have hd : HasDerivAt (fun h : ℝ ↦ ρTilde x - ρTilde (x + h)) (-deriv ρTilde x) 0 :=
      ((hasDerivAt_const (0 : ℝ) (ρTilde x)).sub
        (((by simpa using hρ : HasDerivAt ρTilde (deriv ρTilde x) (x + 0)).comp 0 hl)
          |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))).congr_deriv (by ring)
    refine (hasDerivAt_iff_tendsto_slope.mp hd).congr fun h ↦ ?_
    rw [slope_def_field]; simp [div_eq_inv_mul]
  have hρ_sum : Tendsto (fun h : ℝ ↦ ρTilde x + ρTilde (x + h) - 2 * ρTilde x * ρTilde (x + h))
      (𝓝[≠] 0) (𝓝 (ssepMobility (ρTilde x))) := by
    have hc : ContinuousAt (fun h : ℝ ↦ ρTilde (x + h)) 0 :=
      (by simpa using hρ.continuousAt : ContinuousAt ρTilde (x + 0)).comp
        (continuous_const.add continuous_id).continuousAt
    have ht : Tendsto (fun h : ℝ ↦ ρTilde x + ρTilde (x + h) - 2 * ρTilde x * ρTilde (x + h))
        (𝓝 0) (𝓝 (ρTilde x + ρTilde (x + 0) - 2 * ρTilde x * ρTilde (x + 0))) :=
      (tendsto_const_nhds.add hc.tendsto).sub (tendsto_const_nhds.mul hc.tendsto)
    have htarget_ρ : ρTilde x + ρTilde (x + 0) - 2 * ρTilde x * ρTilde (x + 0) =
        ssepMobility (ρTilde x) := by simp [ssepMobility_apply]; ring
    rw [htarget_ρ] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hcomb := ((hsinh.mul hρ_sl).add (((hhalf.pow 2).div_const 2).mul hρ_sum))
  have htarget : (deriv A x + B x) * (-deriv ρTilde x) +
      (deriv A x + B x) ^ 2 / 2 * ssepMobility (ρTilde x) =
      ssepMobility (ρTilde x) * (deriv A x + B x) ^ 2 / 2 -
        (deriv A x + B x) * ssepDiffusivity (ρTilde x) * deriv ρTilde x := by
    rw [ssepDiffusivity_apply]; ring
  rw [← htarget]
  have hev_ssep : (fun h : ℝ ↦ ((Real.exp (u h) - Real.exp (-(u h))) / (2 * h)) *
        ((ρTilde x - ρTilde (x + h)) / h) +
        (((Real.exp (u h / 2) - Real.exp (-(u h / 2))) / h) ^ 2 / 2) *
          (ρTilde x + ρTilde (x + h) - 2 * ρTilde x * ρTilde (x + h))) =ᶠ[𝓝[≠] 0]
      fun h ↦ h⁻¹ ^ 2 * microRingSSEPKernel A B ρTilde x h := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hexp_sq : (Real.exp (u h / 2) - Real.exp (-(u h / 2))) ^ 2 =
        Real.exp (u h) + Real.exp (-(u h)) - 2 := by
      calc (Real.exp (u h / 2) - Real.exp (-(u h / 2))) ^ 2
          = Real.exp (u h / 2) * Real.exp (u h / 2) -
              2 * (Real.exp (u h / 2) * Real.exp (-(u h / 2))) +
              Real.exp (-(u h / 2)) * Real.exp (-(u h / 2)) := by ring
        _ = Real.exp (u h) + Real.exp (-(u h)) - 2 := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              have h1 : u h / 2 + u h / 2 = u h := by ring
              have h2 : u h / 2 + -(u h / 2) = 0 := by ring
              have h3 : -(u h / 2) + -(u h / 2) = -(u h) := by ring
              rw [h1, h2, h3, Real.exp_zero]; ring
    dsimp only [microRingSSEPKernel]
    have hd : u h = A (x + h) - A x + h * B x := rfl
    rw [← hd]
    field_simp [hh]
    linear_combination hexp_sq * (ρTilde x + ρTilde (x + h) - 2 * ρTilde x * ρTilde (x + h))
  exact hcomb.congr' hev_ssep

end

end Papers.arxiv_2505_15618

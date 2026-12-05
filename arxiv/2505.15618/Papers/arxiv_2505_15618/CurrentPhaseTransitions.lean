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
public import Papers.arxiv_2505_15618.CurrentRateFluctuation
public import Papers.arxiv_2505_15618.SSEPTransport

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamical Phase Transitions in the Current Large Deviation Function (`arXiv:2505.15618v1`)

Formalization of Section 17 of Bernard Derrida, *Lecture notes on large deviations in
non-equilibrium diffusive systems* (`arXiv:2505.15618v1`, SciPost Phys. Lect. Notes 106 (2025),
DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0) under standard Lean axioms.

## Main declarations

- Competing stationary branches and convex-envelope lowering (`main.tex` lines 1837–1840):
  `twoBranchMin`, `not_differentiableAt_twoBranchMin_of_crossing`,
  `twoBranchMin_quad_crossing_witness`, `currentRate_le_chord_of_convex_le`.
- Travelling-wave MFT ansatz on the unit ring (`main.tex` lines 1844–1850):
  `ringWaveDensity`, `ringWaveCurrent`, `periodic_ringWaveDensity`, `periodic_ringWaveCurrent`,
  `integral_ringWaveDensity_eq`, `satisfiesContinuity1D_ringWave`,
  `hasMeanMacroCurrent_ringWaveCurrent_of_int_mul`, `ringWaveSliceAction`,
  `mftSlice_ringWave_eq_ringWaveSliceAction`, `inv_mul_mftAction_ringWave_eq`.
- Second-order perturbative expansion, optimal wave speed, and instability criterion (`main.tex`
  lines 1851–1866): `ringWaveQuadCoeff`, `ringOptimalWaveSpeed`, `ringInstabilityDiscr`,
  `ringInstabilityDiscrPrinted`, `ringWaveQuadCoeff_optimalSpeed_eq`,
  `ringWaveQuadCoeff_optimalSpeed_le`, `ringWaveSliceAction_zero_and_derivs`,
  `ringWaveSliceAction_lt_flat_of_quadCoeff_neg`, `ringWaveSliceAction_gt_flat_of_quadCoeff_pos`,
  `ringWaveSliceAction_lt_flat_of_discr_neg`, `ringInstabilityDiscr_pos_of_deriv2_nonpos`,
  `ringInstabilityDiscr_ssep_pos`, `ringInstabilityDiscr_kmp_neg_witness`,
  `ringInstabilityDiscrPrinted_counterexample`, `ringFlatCGF`, `ringFlatCGF_legendre_and_derivs`.

## Source correspondence

- `main.tex` (`arXiv:2505.15618v1`):
  - Section 17 (first-order branch crossings, convex envelope, ring travelling-wave
    perturbation, SSEP stability, and flat-profile ring cumulant Remark, lines 1834–1870).

## Formalization Notes

- `main.tex` (`arXiv:2505.15618v1`), Section 17, line 1855: the instability criterion is printed as
  `8 π^2 σ(ρ̄) D(ρ̄) - q^2 σ''(ρ̄) < 0`, omitting the square on `D(ρ̄)` present in the `O(ε^2)` MFT
  action numerator `8 π^2 σ(ρ̄) D(ρ̄)^2 - q^2 σ''(ρ̄)` on line 1852 (`ringInstabilityDiscr`). For
  `D(ρ) = 5`, `σ(ρ) = 2 ρ^2`, `ρ̄ = 1`, `q = 19`, the printed inequality holds (`80 π^2 - 1444 < 0`)
  whereas `ringInstabilityDiscr = 400 π^2 - 1444 > 0`, so for every wave speed `v` all sufficiently
  small non-zero sinusoidal travelling waves strictly increase `ringWaveSliceAction` above the flat
  profile action `q^2 / (2 σ(ρ̄))` (`ringInstabilityDiscrPrinted_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

private lemma exists_pos_band_unit {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1))
    (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < G x 0) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ ε ∈ Icc (-δ) δ, 0 < G x ε := by
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}
  obtain ⟨U, hU_open, hU_eq⟩ := continuousOn_iff'.mp hG (Ioi 0) isOpen_Ioi
  have hsub : K ⊆ U := fun ⟨x, ε⟩ ⟨hx, hε⟩ ↦ by
    have hε0 : ε = 0 := mem_singleton_iff.mp hε
    exact (Set.ext_iff.mp hU_eq (x, ε) |>.mp
      ⟨by simpa [Function.uncurry, hε0] using hpos x hx, hx, by simp [hε0]⟩).1
  obtain ⟨r, hr, hthick⟩ := (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open
    hU_open hsub
  refine ⟨min (1 / 2) (r / 2), by positivity, (min_le_left _ _).trans (by norm_num),
    fun x hx ε hε ↦ ((Set.ext_iff.mp hU_eq (x, ε)).mpr ⟨hthick (Metric.mem_thickening_iff.mpr
      ⟨(x, 0), ⟨hx, rfl⟩, ?_⟩), hx, by
        constructor <;> linarith [hε.1, hε.2, min_le_left (1 / 2 : ℝ) (r / 2)]⟩).1⟩
  rw [Prod.dist_eq, dist_self, Real.dist_0_eq_abs, max_eq_right (abs_nonneg ε)]
  linarith [abs_le.mpr hε, min_le_right (1 / 2 : ℝ) (r / 2)]

private lemma hasDerivAt_param_unit {F Ft : ℝ → ℝ → ℝ} {t₀ δ : ℝ} (hδ : 0 < δ)
    (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc (0 : ℝ) 1 ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivAt (F x) (Ft x t) t) :
    HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..1, F x t) (∫ x in (0 : ℝ)..1, Ft x t₀) t₀ :=
  (intervalIntegral.hasDerivAt_integral_of_continuousOn hδ hF hFt hderiv
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    (Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    (hasDerivAt_const t₀ (0 : ℝ)) (hasDerivAt_const t₀ (1 : ℝ))).congr_deriv (by ring)

private lemma integral_sin_two_pi : ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * x) = 0 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y ↦ -Real.cos (2 * Real.pi * y) / (2 * Real.pi))
      (Real.sin (2 * Real.pi * x)) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun y ↦ 2 * Real.pi * y) (2 * Real.pi) x :=
      ((hasDerivAt_id x).const_mul (2 * Real.pi)).congr_deriv (mul_one _)
    have hc := ((Real.hasDerivAt_cos (2 * Real.pi * x)).comp x hlin).neg.div_const (2 * Real.pi)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    refine hc.congr_deriv ?_
    have hne : 2 * Real.pi ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
    field_simp [hne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  simp [Real.cos_two_pi]

private lemma integral_cos_two_pi : ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) = 0 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y ↦ Real.sin (2 * Real.pi * y) / (2 * Real.pi))
      (Real.cos (2 * Real.pi * x)) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun y ↦ 2 * Real.pi * y) (2 * Real.pi) x :=
      ((hasDerivAt_id x).const_mul (2 * Real.pi)).congr_deriv (mul_one _)
    have hs := ((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x hlin).div_const (2 * Real.pi)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    refine hs.congr_deriv ?_
    have hne : 2 * Real.pi ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
    field_simp [hne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  simp [Real.sin_two_pi]

private lemma integral_sin_mul_cos_two_pi :
    ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x) = 0 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ (Real.sin (2 * Real.pi * y)) ^ 2 / (4 * Real.pi))
        (Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x)) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun y ↦ 2 * Real.pi * y) (2 * Real.pi) x :=
      ((hasDerivAt_id x).const_mul (2 * Real.pi)).congr_deriv (mul_one _)
    have hs := (((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x hlin).pow 2).div_const (4 * Real.pi)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    refine hs.congr_deriv ?_
    simp only [Function.comp_apply]
    have hne : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hne]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1)]
  simp [Real.sin_two_pi]

private lemma integral_sin_sq_and_cos_sq_two_pi :
    (∫ x in (0 : ℝ)..1, (Real.sin (2 * Real.pi * x)) ^ 2) = 1 / 2 ∧
      (∫ x in (0 : ℝ)..1, (Real.cos (2 * Real.pi * x)) ^ 2) = 1 / 2 := by
  have hs_int : IntervalIntegrable (fun x ↦ (Real.sin (2 * Real.pi * x)) ^ 2) volume 0 1 :=
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).continuousOn.congr
      fun _ _ ↦ rfl).intervalIntegrable
  have hc_int : IntervalIntegrable (fun x ↦ (Real.cos (2 * Real.pi * x)) ^ 2) volume 0 1 :=
    (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).continuousOn.congr
      fun _ _ ↦ rfl).intervalIntegrable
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

/-! ### Section 17.1: Competing Stationary Branches and Convex-Hull Lowering -/

/-- Minimum of two competing current rate branches `I₁(q)` and `I₂(q)` (`main.tex` line 1837). -/
def twoBranchMin (I₁ I₂ : ℝ → ℝ) (q : ℝ) : ℝ := min (I₁ q) (I₂ q)

theorem twoBranchMin_def :
    twoBranchMin = fun (I₁ I₂ : ℝ → ℝ) (q : ℝ) ↦ min (I₁ q) (I₂ q) := rfl

@[simp, grind =]
theorem twoBranchMin_apply (I₁ I₂ : ℝ → ℝ) (q : ℝ) :
    twoBranchMin I₁ I₂ q = min (I₁ q) (I₂ q) := rfl

/-- First-order dynamical phase transition from crossing branches (`main.tex` line 1837): if two
differentiable candidate rate branches `I₁, I₂` cross at `q₀` (`I₁ q₀ = I₂ q₀`) with distinct
slopes `s₁ ≠ s₂`, then `twoBranchMin I₁ I₂` is non-differentiable (has a slope kink) at `q₀`. -/
theorem not_differentiableAt_twoBranchMin_of_crossing {I₁ I₂ : ℝ → ℝ} {q₀ s₁ s₂ : ℝ}
    (heq : I₁ q₀ = I₂ q₀) (hd₁ : HasDerivAt I₁ s₁ q₀) (hd₂ : HasDerivAt I₂ s₂ q₀)
    (hne : s₁ ≠ s₂) : ¬ DifferentiableAt ℝ (twoBranchMin I₁ I₂) q₀ := by
  intro hdiff
  have hd := hdiff.hasDerivAt
  have hmin₁ : IsLocalMin (fun q ↦ I₁ q - twoBranchMin I₁ I₂ q) q₀ :=
    Eventually.of_forall fun q ↦ by
      simp only [twoBranchMin_apply, heq, min_self, sub_self]
      linarith [min_le_left (I₁ q) (I₂ q)]
  have hmin₂ : IsLocalMin (fun q ↦ I₂ q - twoBranchMin I₁ I₂ q) q₀ :=
    Eventually.of_forall fun q ↦ by
      simp only [twoBranchMin_apply, heq, min_self, sub_self]
      linarith [min_le_right (I₁ q) (I₂ q)]
  have h1 : s₁ - deriv (twoBranchMin I₁ I₂) q₀ = 0 := hmin₁.hasDerivAt_eq_zero (hd₁.sub hd)
  have h2 : s₂ - deriv (twoBranchMin I₁ I₂) q₀ = 0 := hmin₂.hasDerivAt_eq_zero (hd₂.sub hd)
  exact hne (by linarith)

/-- Concrete strictly convex crossing witness (`I₁(q) = (q + 1)^2 / 2`, `I₂(q) = (q + 5)^2 / 18`):
the two branches cross at `q = 1` with `I₁(1) = I₂(1) = 2` and distinct derivatives `2` and `2 / 3`,
producing a non-differentiable first-order transition in `twoBranchMin I₁ I₂` at `q = 1`. -/
theorem twoBranchMin_quad_crossing_witness :
    let I₁ : ℝ → ℝ := fun q ↦ (q + 1) ^ 2 / 2
    let I₂ : ℝ → ℝ := fun q ↦ (q + 5) ^ 2 / 18
    I₁ 1 = 2 ∧ I₂ 1 = 2 ∧
      (∀ q ∈ Icc (-2 : ℝ) 1, twoBranchMin I₁ I₂ q = I₁ q) ∧
      (∀ q : ℝ, 1 ≤ q → twoBranchMin I₁ I₂ q = I₂ q) ∧
      ¬ DifferentiableAt ℝ (twoBranchMin I₁ I₂) 1 := by
  intro I₁ I₂
  have hd₁ : HasDerivAt I₁ 2 1 :=
    ((((hasDerivAt_id (1 : ℝ)).add_const 1).pow 2).div_const 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by norm_num)
  have hd₂ : HasDerivAt I₂ (2 / 3) 1 :=
    ((((hasDerivAt_id (1 : ℝ)).add_const 5).pow 2).div_const 18).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by norm_num)
  refine ⟨by dsimp [I₁]; norm_num, by dsimp [I₂]; norm_num, fun q hq ↦ ?_, fun q hq ↦ ?_,
    not_differentiableAt_twoBranchMin_of_crossing (by dsimp [I₁, I₂]; norm_num) hd₁ hd₂
      (by norm_num)⟩
  · rw [twoBranchMin_apply, min_eq_left]
    dsimp [I₁, I₂]; nlinarith [hq.1, hq.2]
  · rw [twoBranchMin_apply, min_eq_right]
    dsimp [I₁, I₂]
    have hsq : 0 ≤ (q - 1) * (q + 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- Convex-envelope lowering (`main.tex` line 1839): if the true current rate `I` is convex on `ℝ`
and bounded above by a parametric branch `J` (`∀ q, I q ≤ J q`), then along every chord
`q = (1 - θ) q₁ + θ q₂` (`0 ≤ θ ≤ 1`), `I q ≤ (1 - θ) J q₁ + θ J q₂`, strictly lowering `J q`
whenever `J` fails convexity on `[q₁, q₂]`. -/
theorem currentRate_le_chord_of_convex_le {I J : ℝ → ℝ} (hconv : ConvexOn ℝ univ I)
    (hle : ∀ q : ℝ, I q ≤ J q) {q₁ q₂ θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    I ((1 - θ) * q₁ + θ * q₂) ≤ (1 - θ) * J q₁ + θ * J q₂ ∧
      ((1 - θ) * J q₁ + θ * J q₂ < J ((1 - θ) * q₁ + θ * q₂) →
        I ((1 - θ) * q₁ + θ * q₂) < J ((1 - θ) * q₁ + θ * q₂)) := by
  have hc := @hconv.2 q₁ trivial q₂ trivial (1 - θ) θ (sub_nonneg.mpr hθ1) hθ0 (by ring)
  simp only [smul_eq_mul] at hc
  have h1 : I ((1 - θ) * q₁ + θ * q₂) ≤ (1 - θ) * J q₁ + θ * J q₂ :=
    hc.trans (add_le_add (mul_le_mul_of_nonneg_left (hle q₁) (sub_nonneg.mpr hθ1))
      (mul_le_mul_of_nonneg_left (hle q₂) hθ0))
  exact ⟨h1, fun hlt ↦ h1.trans_lt hlt⟩

/-! ### Section 17.2: Travelling-Wave Perturbation on the Periodic Ring -/

/-- Travelling-wave density perturbation `ρ(x, t) = ρBar + ε sin(2π(x - v t))` on the unit ring
(`main.tex` line 1845). -/
def ringWaveDensity (ρBar ε v x t : ℝ) : ℝ :=
  ρBar + ε * Real.sin (2 * Real.pi * (x - v * t))

theorem ringWaveDensity_def :
    ringWaveDensity = fun (ρBar ε v x t : ℝ) ↦
      ρBar + ε * Real.sin (2 * Real.pi * (x - v * t)) := rfl

@[simp, grind =]
theorem ringWaveDensity_apply (ρBar ε v x t : ℝ) :
    ringWaveDensity ρBar ε v x t = ρBar + ε * Real.sin (2 * Real.pi * (x - v * t)) := rfl

/-- Associated travelling-wave current `j(x, t) = q + ε v sin(2π(x - v t))` solving the continuity
equation (`main.tex` line 1849). -/
def ringWaveCurrent (q ε v x t : ℝ) : ℝ :=
  q + ε * v * Real.sin (2 * Real.pi * (x - v * t))

theorem ringWaveCurrent_def :
    ringWaveCurrent = fun (q ε v x t : ℝ) ↦
      q + ε * v * Real.sin (2 * Real.pi * (x - v * t)) := rfl

@[simp, grind =]
theorem ringWaveCurrent_apply (q ε v x t : ℝ) :
    ringWaveCurrent q ε v x t = q + ε * v * Real.sin (2 * Real.pi * (x - v * t)) := rfl

/-- `ringWaveDensity` is `1`-periodic in the spatial coordinate `x` for every `t`. -/
theorem periodic_ringWaveDensity (ρBar ε v t : ℝ) :
    Function.Periodic (fun x ↦ ringWaveDensity ρBar ε v x t) 1 := fun x ↦ by
  simp only [ringWaveDensity_apply,
    show 2 * Real.pi * (x + 1 - v * t) = 2 * Real.pi * (x - v * t) + 2 * Real.pi by ring,
    Real.sin_add_two_pi]

/-- `ringWaveCurrent` is `1`-periodic in the spatial coordinate `x` for every `t`. -/
theorem periodic_ringWaveCurrent (q ε v t : ℝ) :
    Function.Periodic (fun x ↦ ringWaveCurrent q ε v x t) 1 := fun x ↦ by
  simp only [ringWaveCurrent_apply,
    show 2 * Real.pi * (x + 1 - v * t) = 2 * Real.pi * (x - v * t) + 2 * Real.pi by ring,
    Real.sin_add_two_pi]

/-- Total ring particle mass `∫_{0..1} ρ(x, t) dx = ρBar` is conserved at every time `t`. -/
theorem integral_ringWaveDensity_eq (ρBar ε v t : ℝ) :
    ∫ x in (0 : ℝ)..1, ringWaveDensity ρBar ε v x t = ρBar := by
  have hshift : (fun x : ℝ ↦ ringWaveDensity ρBar ε v x t) =
      fun x ↦ ringWaveDensity ρBar ε v (x - v * t) 0 := funext fun x ↦ by simp
  have hper : Function.Periodic (fun z ↦ ringWaveDensity ρBar ε v z 0) 1 :=
    periodic_ringWaveDensity ρBar ε v 0
  rw [hshift, intervalIntegral.integral_comp_sub_right (fun z ↦ ringWaveDensity ρBar ε v z 0)
    (v * t), show (0 : ℝ) - v * t = -(v * t) by ring,
    show (1 : ℝ) - v * t = -(v * t) + 1 by ring, hper.intervalIntegral_add_eq (-(v * t)) 0,
    zero_add]
  have h0 : (fun z : ℝ ↦ ringWaveDensity ρBar ε v z 0) =
      fun z ↦ ρBar + ε * Real.sin (2 * Real.pi * z) := funext fun z ↦ by simp
  have hsin_int : IntervalIntegrable (fun z ↦ ε * Real.sin (2 * Real.pi * z)) volume 0 1 :=
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).const_mul ε)
      |>.continuousOn.congr fun _ _ ↦ rfl).intervalIntegrable
  rw [h0, intervalIntegral.integral_add intervalIntegrable_const hsin_int,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_sin_two_pi]
  simp

private lemma hasDerivAt_ringWaveDensity_x (ρBar ε v x t : ℝ) :
    HasDerivAt (fun y ↦ ringWaveDensity ρBar ε v y t)
      (2 * Real.pi * ε * Real.cos (2 * Real.pi * (x - v * t))) x := by
  have hlin : HasDerivAt (fun y ↦ 2 * Real.pi * (y - v * t)) (2 * Real.pi) x :=
    (((hasDerivAt_id x).sub_const (v * t)).const_mul (2 * Real.pi)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (mul_one _)
  exact ((hasDerivAt_const x ρBar).add
    (((Real.hasDerivAt_sin _).comp x hlin).const_mul ε)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)

private lemma deriv_ringWaveDensity_x (ρBar ε v x t : ℝ) :
    deriv (fun y ↦ ringWaveDensity ρBar ε v y t) x =
      2 * Real.pi * ε * Real.cos (2 * Real.pi * (x - v * t)) :=
  (hasDerivAt_ringWaveDensity_x ρBar ε v x t).deriv

/-- `(ringWaveDensity ρBar ε v, ringWaveCurrent q ε v)` satisfies the continuity equation
`∂_t ρ = -∂_x j` everywhere (`main.tex` lines 1845–1849). -/
theorem satisfiesContinuity1D_ringWave (ρBar q ε v τ₀ τ₁ : ℝ) :
    SatisfiesContinuity1D (ringWaveDensity ρBar ε v) (ringWaveCurrent q ε v) τ₀ τ₁ := by
  intro x _ t _
  have hdt : HasDerivAt (fun s ↦ ringWaveDensity ρBar ε v x s)
      (-2 * Real.pi * ε * v * Real.cos (2 * Real.pi * (x - v * t))) t := by
    have hlin : HasDerivAt (fun s ↦ 2 * Real.pi * (x - v * s)) (-(2 * Real.pi * v)) t :=
      (((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul v)).const_mul (2 * Real.pi))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    exact ((hasDerivAt_const t ρBar).add
      (((Real.hasDerivAt_sin _).comp t hlin).const_mul ε)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  have hdx : HasDerivAt (fun y ↦ ringWaveCurrent q ε v y t)
      (2 * Real.pi * ε * v * Real.cos (2 * Real.pi * (x - v * t))) x := by
    have hlin : HasDerivAt (fun y ↦ 2 * Real.pi * (y - v * t)) (2 * Real.pi) x :=
      (((hasDerivAt_id x).sub_const (v * t)).const_mul (2 * Real.pi)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (mul_one _)
    exact ((hasDerivAt_const x q).add
      (((Real.hasDerivAt_sin _).comp x hlin).const_mul (ε * v))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  rw [hdt.deriv, hdx.deriv]; ring

/-- Whenever `v * τ = m` for an integer `m : ℤ` (a whole number of wave periods, or any `τ` when
`v = 0`), `ringWaveCurrent q ε v` satisfies the mean current constraint `∫_{0..τ} j(x, t) dt = q τ`.
-/
theorem hasMeanMacroCurrent_ringWaveCurrent_of_int_mul (q ε v τ : ℝ) {m : ℤ}
    (hm : v * τ = (m : ℝ)) : HasMeanMacroCurrent (ringWaveCurrent q ε v) τ q := by
  intro x _
  rcases eq_or_ne v 0 with rfl | hv
  · simp [ringWaveCurrent_apply]; ring
  · have hd : ∀ t ∈ uIcc (0 : ℝ) τ, HasDerivAt
        (fun s ↦ q * s + ε * Real.cos (2 * Real.pi * (x - v * s)) / (2 * Real.pi))
        (ringWaveCurrent q ε v x t) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s ↦ 2 * Real.pi * (x - v * s)) (-(2 * Real.pi * v)) t :=
        (((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul v)).const_mul (2 * Real.pi))
          |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
      have hc := (((Real.hasDerivAt_cos _).comp t hlin).const_mul ε).div_const (2 * Real.pi)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      refine (((hasDerivAt_id t).const_mul q).add hc).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      rw [ringWaveCurrent_apply]
      have hne : 2 * Real.pi ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
      field_simp [hne]
    have hint : IntervalIntegrable (fun s ↦ ringWaveCurrent q ε v x s) volume 0 τ :=
      (continuous_const.add (((Real.continuous_sin.comp
        (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))))
        |>.const_mul (ε * v)))).intervalIntegrable 0 τ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have hcos : Real.cos (2 * Real.pi * (x - v * τ)) = Real.cos (2 * Real.pi * x) := by
      rw [hm, show 2 * Real.pi * (x - (m : ℝ)) = 2 * Real.pi * x - (m : ℝ) * (2 * Real.pi) by ring,
        Real.cos_sub_int_mul_two_pi]
    simp [hcos]

/-- Time-slice MFT action on the unit ring evaluated on the travelling-wave ansatz `(ρ, j)`. -/
def ringWaveSliceAction (D σ : ℝ → ℝ) (ρBar q v ε : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    mftLagrangian D σ (ringWaveDensity ρBar ε v x 0)
      (deriv (fun y ↦ ringWaveDensity ρBar ε v y 0) x) (ringWaveCurrent q ε v x 0)

theorem ringWaveSliceAction_def :
    ringWaveSliceAction = fun (D σ : ℝ → ℝ) (ρBar q v ε : ℝ) ↦
      ∫ x in (0 : ℝ)..1,
        mftLagrangian D σ (ringWaveDensity ρBar ε v x 0)
          (deriv (fun y ↦ ringWaveDensity ρBar ε v y 0) x) (ringWaveCurrent q ε v x 0) := rfl

@[simp, grind =]
theorem ringWaveSliceAction_apply (D σ : ℝ → ℝ) (ρBar q v ε : ℝ) :
    ringWaveSliceAction D σ ρBar q v ε =
      ∫ x in (0 : ℝ)..1,
        mftLagrangian D σ (ringWaveDensity ρBar ε v x 0)
          (deriv (fun y ↦ ringWaveDensity ρBar ε v y 0) x) (ringWaveCurrent q ε v x 0) := rfl

/-- By `1`-periodicity on the ring, the spatial MFT Lagrangian integral of the travelling wave is
strictly independent of time `t`. -/
theorem mftSlice_ringWave_eq_ringWaveSliceAction (D σ : ℝ → ℝ) (ρBar q v ε t : ℝ) :
    (∫ x in (0 : ℝ)..1,
      mftLagrangian D σ (ringWaveDensity ρBar ε v x t)
        (deriv (fun y ↦ ringWaveDensity ρBar ε v y t) x) (ringWaveCurrent q ε v x t)) =
      ringWaveSliceAction D σ ρBar q v ε := by
  let g : ℝ → ℝ := fun z ↦
    mftLagrangian D σ (ringWaveDensity ρBar ε v z 0)
      (deriv (fun y ↦ ringWaveDensity ρBar ε v y 0) z) (ringWaveCurrent q ε v z 0)
  have hshift : (fun x : ℝ ↦ mftLagrangian D σ (ringWaveDensity ρBar ε v x t)
      (deriv (fun y ↦ ringWaveDensity ρBar ε v y t) x) (ringWaveCurrent q ε v x t)) =
      fun x ↦ g (x - v * t) := funext fun x ↦ by
    dsimp only [g]
    rw [deriv_ringWaveDensity_x, deriv_ringWaveDensity_x]
    simp
  have hper : Function.Periodic g 1 := fun z ↦ by
    dsimp only [g]
    have hp1 := periodic_ringWaveDensity ρBar ε v 0 z
    have hp2 := periodic_ringWaveCurrent q ε v 0 z
    dsimp only at hp1 hp2
    rw [deriv_ringWaveDensity_x, deriv_ringWaveDensity_x, hp1, hp2]
    simp only [mul_zero, sub_zero,
      show 2 * Real.pi * (z + 1) = 2 * Real.pi * z + 2 * Real.pi by ring, Real.cos_add_two_pi]
  rw [hshift, intervalIntegral.integral_comp_sub_right g (v * t),
    show (0 : ℝ) - v * t = -(v * t) by ring, show (1 : ℝ) - v * t = -(v * t) + 1 by ring,
    hper.intervalIntegral_add_eq (-(v * t)) 0, zero_add, ringWaveSliceAction_apply]

/-- For every horizon `τ > 0`, the time-averaged MFT action `(1 / τ) * mftAction D σ 0 τ` on the
travelling wave equals `ringWaveSliceAction D σ ρBar q v ε`. -/
theorem inv_mul_mftAction_ringWave_eq (D σ : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) (ρBar q v ε : ℝ) :
    τ⁻¹ * mftAction D σ 0 τ (ringWaveDensity ρBar ε v) (ringWaveCurrent q ε v) =
      ringWaveSliceAction D σ ρBar q v ε := by
  rw [mftAction_def]
  dsimp only
  rw [intervalIntegral.integral_congr
      fun t _ ↦ mftSlice_ringWave_eq_ringWaveSliceAction D σ ρBar q v ε t,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← mul_assoc, inv_mul_cancel₀ hτ.ne',
    one_mul]

/-! ### Section 17.3: Second-Order Perturbative Expansion, Instability, and Erratum -/

/-- Exact `O(ε^2)` coefficient of `ringWaveSliceAction` (`main.tex` line 1852):
`(σ(ρBar) v - q σ'(ρBar))^2 / (4 σ(ρBar)^3) + (8 π^2 σ(ρBar) D(ρBar)^2 - q^2 σ''(ρBar)) /
(8 σ(ρBar)^2)`. -/
def ringWaveQuadCoeff (D σ : ℝ → ℝ) (ρBar q v : ℝ) : ℝ :=
  (σ ρBar * v - q * deriv σ ρBar) ^ 2 / (4 * (σ ρBar) ^ 3) +
    (8 * Real.pi ^ 2 * σ ρBar * (D ρBar) ^ 2 - q ^ 2 * deriv (deriv σ) ρBar) / (8 * (σ ρBar) ^ 2)

theorem ringWaveQuadCoeff_def :
    ringWaveQuadCoeff = fun (D σ : ℝ → ℝ) (ρBar q v : ℝ) ↦
      (σ ρBar * v - q * deriv σ ρBar) ^ 2 / (4 * (σ ρBar) ^ 3) +
        (8 * Real.pi ^ 2 * σ ρBar * (D ρBar) ^ 2 - q ^ 2 * deriv (deriv σ) ρBar) /
          (8 * (σ ρBar) ^ 2) := rfl

@[simp, grind =]
theorem ringWaveQuadCoeff_apply (D σ : ℝ → ℝ) (ρBar q v : ℝ) :
    ringWaveQuadCoeff D σ ρBar q v =
      (σ ρBar * v - q * deriv σ ρBar) ^ 2 / (4 * (σ ρBar) ^ 3) +
        (8 * Real.pi ^ 2 * σ ρBar * (D ρBar) ^ 2 - q ^ 2 * deriv (deriv σ) ρBar) /
          (8 * (σ ρBar) ^ 2) := rfl

/-- Optimal travelling-wave speed `v = q σ'(ρBar) / σ(ρBar)` minimizing `ringWaveQuadCoeff`
(`main.tex` line 1853). -/
def ringOptimalWaveSpeed (σ : ℝ → ℝ) (ρBar q : ℝ) : ℝ :=
  q * deriv σ ρBar / σ ρBar

theorem ringOptimalWaveSpeed_def :
    ringOptimalWaveSpeed = fun (σ : ℝ → ℝ) (ρBar q : ℝ) ↦ q * deriv σ ρBar / σ ρBar := rfl

@[simp, grind =]
theorem ringOptimalWaveSpeed_apply (σ : ℝ → ℝ) (ρBar q : ℝ) :
    ringOptimalWaveSpeed σ ρBar q = q * deriv σ ρBar / σ ρBar := rfl

/-- True ring dynamical-instability discriminant `8 π^2 σ(ρBar) D(ρBar)^2 - q^2 σ''(ρBar)` from the
`O(ε^2)` MFT expansion (`main.tex` line 1852). -/
def ringInstabilityDiscr (D σ : ℝ → ℝ) (ρBar q : ℝ) : ℝ :=
  8 * Real.pi ^ 2 * σ ρBar * (D ρBar) ^ 2 - q ^ 2 * deriv (deriv σ) ρBar

theorem ringInstabilityDiscr_def :
    ringInstabilityDiscr = fun (D σ : ℝ → ℝ) (ρBar q : ℝ) ↦
      8 * Real.pi ^ 2 * σ ρBar * (D ρBar) ^ 2 - q ^ 2 * deriv (deriv σ) ρBar := rfl

@[simp, grind =]
theorem ringInstabilityDiscr_apply (D σ : ℝ → ℝ) (ρBar q : ℝ) :
    ringInstabilityDiscr D σ ρBar q =
      8 * Real.pi ^ 2 * σ ρBar * (D ρBar) ^ 2 - q ^ 2 * deriv (deriv σ) ρBar := rfl

/-- Printed discriminant `8 π^2 σ(ρBar) D(ρBar) - q^2 σ''(ρBar)` in `\label{trans}` (`main.tex`
line 1855), omitting the square on `D(ρBar)`. -/
def ringInstabilityDiscrPrinted (D σ : ℝ → ℝ) (ρBar q : ℝ) : ℝ :=
  8 * Real.pi ^ 2 * σ ρBar * D ρBar - q ^ 2 * deriv (deriv σ) ρBar

theorem ringInstabilityDiscrPrinted_def :
    ringInstabilityDiscrPrinted = fun (D σ : ℝ → ℝ) (ρBar q : ℝ) ↦
      8 * Real.pi ^ 2 * σ ρBar * D ρBar - q ^ 2 * deriv (deriv σ) ρBar := rfl

@[simp, grind =]
theorem ringInstabilityDiscrPrinted_apply (D σ : ℝ → ℝ) (ρBar q : ℝ) :
    ringInstabilityDiscrPrinted D σ ρBar q =
      8 * Real.pi ^ 2 * σ ρBar * D ρBar - q ^ 2 * deriv (deriv σ) ρBar := rfl

/-- Evaluating `ringWaveQuadCoeff` at `v = ringOptimalWaveSpeed σ ρBar q` cancels the first square
and yields `ringInstabilityDiscr D σ ρBar q / (8 σ(ρBar)^2)`. -/
theorem ringWaveQuadCoeff_optimalSpeed_eq (D σ : ℝ → ℝ) {ρBar : ℝ} (hσ : σ ρBar ≠ 0) (q : ℝ) :
    ringWaveQuadCoeff D σ ρBar q (ringOptimalWaveSpeed σ ρBar q) =
      ringInstabilityDiscr D σ ρBar q / (8 * (σ ρBar) ^ 2) := by
  rw [ringWaveQuadCoeff_apply, ringOptimalWaveSpeed_apply, ringInstabilityDiscr_apply]
  have hsub : σ ρBar * (q * deriv σ ρBar / σ ρBar) - q * deriv σ ρBar = 0 := by
    field_simp [hσ]; ring
  rw [hsub]; ring

/-- When `0 < σ ρBar`, `ringOptimalWaveSpeed σ ρBar q` uniquely minimizes `ringWaveQuadCoeff` over
all wave speeds `v : ℝ`. -/
theorem ringWaveQuadCoeff_optimalSpeed_le (D σ : ℝ → ℝ) {ρBar : ℝ} (hσ : 0 < σ ρBar) (q v : ℝ) :
    ringWaveQuadCoeff D σ ρBar q (ringOptimalWaveSpeed σ ρBar q) ≤
      ringWaveQuadCoeff D σ ρBar q v := by
  rw [ringWaveQuadCoeff_optimalSpeed_eq D σ hσ.ne' q, ringWaveQuadCoeff_apply,
    ringInstabilityDiscr_apply]
  have hnonneg : 0 ≤ (σ ρBar * v - q * deriv σ ρBar) ^ 2 / (4 * (σ ρBar) ^ 3) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- Exact value, vanishing first derivative, and second derivative `2 * ringWaveQuadCoeff` of
`ringWaveSliceAction D σ ρBar q v` at `ε = 0`, establishing `main.tex` line 1852. -/
theorem ringWaveSliceAction_zero_and_derivs {D σ : ℝ → ℝ} (hD : ContDiff ℝ 2 D)
    (hσ : ContDiff ℝ 2 σ) {ρBar : ℝ} (hσ0 : 0 < σ ρBar) (q v : ℝ) :
    ringWaveSliceAction D σ ρBar q v 0 = q ^ 2 / (2 * σ ρBar) ∧
      HasDerivAt (ringWaveSliceAction D σ ρBar q v) 0 0 ∧
      deriv (ringWaveSliceAction D σ ρBar q v) 0 = 0 ∧
      HasDerivAt (deriv (ringWaveSliceAction D σ ρBar q v))
        (2 * ringWaveQuadCoeff D σ ρBar q v) 0 ∧
      deriv (deriv (ringWaveSliceAction D σ ρBar q v)) 0 =
        2 * ringWaveQuadCoeff D σ ρBar q v := by
  have hD1_cd : ContDiff ℝ 1 (deriv D) := (contDiff_succ_iff_deriv.mp hD).2.2
  have hD_d : Differentiable ℝ D := hD.differentiable (by decide)
  have hD'_d : Differentiable ℝ (deriv D) := hD1_cd.differentiable one_ne_zero
  have hD''_c : Continuous (deriv (deriv D)) := (contDiff_one_iff_deriv.mp hD1_cd).2
  have hσ1_cd : ContDiff ℝ 1 (deriv σ) := (contDiff_succ_iff_deriv.mp hσ).2.2
  have hσ_d : Differentiable ℝ σ := hσ.differentiable (by decide)
  have hσ'_d : Differentiable ℝ (deriv σ) := hσ1_cd.differentiable one_ne_zero
  have hσ''_c : Continuous (deriv (deriv σ)) := (contDiff_one_iff_deriv.mp hσ1_cd).2
  let s : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi * x)
  let c : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
  have hs_c : Continuous s := Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hc_c : Continuous c := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  let U : ℝ → ℝ → ℝ := fun x ε ↦ σ (ρBar + ε * s x)
  have hU_c : ContinuousOn (Function.uncurry U) (Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1) :=
    (hσ.continuous.comp (continuous_const.add
      (continuous_snd.mul (hs_c.comp continuous_fst)))).continuousOn
  obtain ⟨δ, hδ, _, hU_pos⟩ := exists_pos_band_unit hU_c
    (fun x _ ↦ by simpa [U] using hσ0)
  let N : ℝ → ℝ → ℝ := fun x ε ↦ q + ε * (v * s x + 2 * Real.pi * c x * D (ρBar + ε * s x))
  let N₁ : ℝ → ℝ → ℝ := fun x ε ↦ v * s x + 2 * Real.pi * c x * D (ρBar + ε * s x) +
    ε * (2 * Real.pi * c x * s x * deriv D (ρBar + ε * s x))
  let N₂ : ℝ → ℝ → ℝ := fun x ε ↦ 4 * Real.pi * c x * s x * deriv D (ρBar + ε * s x) +
    2 * Real.pi * ε * c x * (s x) ^ 2 * deriv (deriv D) (ρBar + ε * s x)
  let B : ℝ → ℝ → ℝ := fun x ε ↦ (2 * U x ε)⁻¹
  let B₁ : ℝ → ℝ → ℝ := fun x ε ↦ -(deriv σ (ρBar + ε * s x) * s x) / (2 * (U x ε) ^ 2)
  let B₂ : ℝ → ℝ → ℝ := fun x ε ↦
    (2 * (deriv σ (ρBar + ε * s x)) ^ 2 - U x ε * deriv (deriv σ) (ρBar + ε * s x)) *
      (s x) ^ 2 / (2 * (U x ε) ^ 3)
  let L : ℝ → ℝ → ℝ := fun x ε ↦ (N x ε) ^ 2 * B x ε
  let L₁ : ℝ → ℝ → ℝ := fun x ε ↦ 2 * N x ε * N₁ x ε * B x ε + (N x ε) ^ 2 * B₁ x ε
  let L₂ : ℝ → ℝ → ℝ := fun x ε ↦
    (2 * (N₁ x ε) ^ 2 + 2 * N x ε * N₂ x ε) * B x ε +
      4 * N x ε * N₁ x ε * B₁ x ε + (N x ε) ^ 2 * B₂ x ε
  have hact_eq : ∀ ε : ℝ, ringWaveSliceAction D σ ρBar q v ε = ∫ x in (0 : ℝ)..1, L x ε :=
    fun ε ↦ by
      rw [ringWaveSliceAction_apply]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [deriv_ringWaveDensity_x, mftLagrangian_def]
      dsimp [L, N, B, U, s, c]
      simp only [mul_zero, sub_zero]
      ring
  have hval0 : ringWaveSliceAction D σ ρBar q v 0 = q ^ 2 / (2 * σ ρBar) := by
    rw [hact_eq 0]
    have h0 : (fun x : ℝ ↦ L x 0) = fun _ ↦ q ^ 2 / (2 * σ ρBar) := funext fun x ↦ by
      dsimp [L, N, B, U]; simp [div_eq_mul_inv]
    rw [h0, intervalIntegral.integral_const]; simp
  let rect : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 - δ) (0 + δ)
  have hrect_pos : ∀ p ∈ rect, 0 < U p.1 p.2 := fun p hp ↦
    hU_pos p.1 hp.1 p.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have harg_c : Continuous (fun p : ℝ × ℝ ↦ ρBar + p.2 * s p.1) :=
    continuous_const.add (continuous_snd.mul (hs_c.comp continuous_fst))
  have hU_rc : ContinuousOn (Function.uncurry U) rect := (hσ.continuous.comp harg_c).continuousOn
  have hN_rc : ContinuousOn (Function.uncurry N) rect :=
    (continuous_const.add (continuous_snd.mul ((hs_c.comp continuous_fst |>.const_mul v).add
      (((hc_c.comp continuous_fst).const_mul (2 * Real.pi)).mul
        (hD.continuous.comp harg_c))))).continuousOn
  have hN₁_rc : ContinuousOn (Function.uncurry N₁) rect :=
    (((hs_c.comp continuous_fst |>.const_mul v).add
      (((hc_c.comp continuous_fst).const_mul (2 * Real.pi)).mul (hD.continuous.comp harg_c))).add
      (continuous_snd.mul ((((hc_c.comp continuous_fst).const_mul (2 * Real.pi)).mul
        (hs_c.comp continuous_fst)).mul (hD1_cd.continuous.comp harg_c)))).continuousOn
  have hN₂_rc : ContinuousOn (Function.uncurry N₂) rect :=
    (((((hc_c.comp continuous_fst).const_mul (4 * Real.pi)).mul (hs_c.comp continuous_fst)).mul
      (hD1_cd.continuous.comp harg_c)).add
      ((((continuous_snd.const_mul (2 * Real.pi)).mul (hc_c.comp continuous_fst)).mul
        ((hs_c.comp continuous_fst).pow 2)).mul (hD''_c.comp harg_c))).continuousOn
  have hB_rc : ContinuousOn (Function.uncurry B) rect :=
    (continuousOn_const.mul hU_rc).inv₀ fun p hp ↦ mul_ne_zero two_ne_zero (hrect_pos p hp).ne'
  have hB₁_rc : ContinuousOn (Function.uncurry B₁) rect :=
    ((((hσ1_cd.continuous.comp harg_c).mul (hs_c.comp continuous_fst)).neg).continuousOn.div
      (continuousOn_const.mul (hU_rc.pow 2))
      fun p hp ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hrect_pos p hp).ne'))
  have hB₂_rc : ContinuousOn (Function.uncurry B₂) rect :=
    (((((continuous_const.mul ((hσ1_cd.continuous.comp harg_c).pow 2)).sub
      ((hσ.continuous.comp harg_c).mul (hσ''_c.comp harg_c))).mul
      ((hs_c.comp continuous_fst).pow 2)).continuousOn).div
      (continuousOn_const.mul (hU_rc.pow 3))
      fun p hp ↦ mul_ne_zero two_ne_zero (pow_ne_zero 3 (hrect_pos p hp).ne'))
  have hL_rc : ContinuousOn (Function.uncurry L) rect :=
    ((hN_rc.pow 2).mul hB_rc).congr fun ⟨_, _⟩ _ ↦ rfl
  have hL₁_rc : ContinuousOn (Function.uncurry L₁) rect :=
    ((((continuousOn_const.mul hN_rc).mul hN₁_rc).mul hB_rc).add
      ((hN_rc.pow 2).mul hB₁_rc)).congr fun ⟨_, _⟩ _ ↦ rfl
  have hL₂_rc : ContinuousOn (Function.uncurry L₂) rect :=
    (((((continuousOn_const.mul (hN₁_rc.pow 2)).add
      ((continuousOn_const.mul hN_rc).mul hN₂_rc)).mul hB_rc).add
      (((continuousOn_const.mul hN_rc).mul hN₁_rc).mul hB₁_rc)).add
      ((hN_rc.pow 2).mul hB₂_rc)).congr fun ⟨_, _⟩ _ ↦ rfl
  have hdN : ∀ x, ∀ ε, HasDerivAt (N x) (N₁ x ε) ε := fun x ε ↦ by
    have hlin : HasDerivAt (fun r ↦ ρBar + r * s x) (s x) ε :=
      ((hasDerivAt_const ε ρBar).add ((hasDerivAt_id ε).mul_const (s x))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    have hDε := ((hD_d _).hasDerivAt.comp ε hlin).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    have hinner := ((hasDerivAt_const ε (v * s x)).add
      (hDε.const_mul (2 * Real.pi * c x))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    exact ((hasDerivAt_const ε q).add ((hasDerivAt_id ε).mul hinner)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [N₁]; ring)
  have hdN₁ : ∀ x, ∀ ε, HasDerivAt (N₁ x) (N₂ x ε) ε := fun x ε ↦ by
    have hlin : HasDerivAt (fun r ↦ ρBar + r * s x) (s x) ε :=
      ((hasDerivAt_const ε ρBar).add ((hasDerivAt_id ε).mul_const (s x))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    have hDε := ((hD_d _).hasDerivAt.comp ε hlin).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    have hD'ε := ((hD'_d _).hasDerivAt.comp ε hlin).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    have ht1 := ((hasDerivAt_const ε (v * s x)).add
      (hDε.const_mul (2 * Real.pi * c x))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    have ht2 := ((hasDerivAt_id ε).mul
      (hD'ε.const_mul (2 * Real.pi * c x * s x))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    exact (ht1.add ht2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      |>.congr_deriv (by dsimp [N₂]; ring)
  have hdB : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ε ∈ Icc (0 - δ) (0 + δ), HasDerivAt (B x) (B₁ x ε) ε :=
    fun x hx ε hε ↦ by
      have hp : 0 < U x ε := hrect_pos (x, ε) ⟨hx, hε⟩
      have hlin : HasDerivAt (fun r ↦ ρBar + r * s x) (s x) ε :=
        ((hasDerivAt_const ε ρBar).add ((hasDerivAt_id ε).mul_const (s x))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
      have hUε := (((hσ_d _).hasDerivAt.comp ε hlin).const_mul 2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      refine (hUε.inv (mul_ne_zero two_ne_zero hp.ne')).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      dsimp [B₁, U]; have hne := hp.ne'; field_simp [hne]
  have hdB₁ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ε ∈ Icc (0 - δ) (0 + δ), HasDerivAt (B₁ x) (B₂ x ε) ε :=
    fun x hx ε hε ↦ by
      have hp : 0 < U x ε := hrect_pos (x, ε) ⟨hx, hε⟩
      have hlin : HasDerivAt (fun r ↦ ρBar + r * s x) (s x) ε :=
        ((hasDerivAt_const ε ρBar).add ((hasDerivAt_id ε).mul_const (s x))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
      have hUε := ((hσ_d _).hasDerivAt.comp ε hlin).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      have hσ'ε := ((hσ'_d _).hasDerivAt.comp ε hlin).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      have hnum := (hσ'ε.mul_const (s x)).neg.congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      have hden := ((hUε.pow 2).const_mul 2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      refine (hnum.div hden (mul_ne_zero two_ne_zero (pow_ne_zero 2 hp.ne'))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      dsimp [B₂, U]; have hne := hp.ne'; field_simp [hne]; ring
  have hdL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ε ∈ Icc (0 - δ) (0 + δ), HasDerivAt (L x) (L₁ x ε) ε :=
    fun x hx ε hε ↦ (((hdN x ε).pow 2).mul (hdB x hx ε hε)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [L₁]; ring)
  have hdL₁ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ε ∈ Icc (0 - δ) (0 + δ), HasDerivAt (L₁ x) (L₂ x ε) ε :=
    fun x hx ε hε ↦ by
      have htA : HasDerivAt (fun r ↦ 2 * N x r * N₁ x r)
          (2 * (N₁ x ε) ^ 2 + 2 * N x ε * N₂ x ε) ε :=
        (((hdN x ε).const_mul 2).mul (hdN₁ x ε)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by dsimp) |>.congr_deriv (by ring)
      have htB : HasDerivAt (fun r ↦ (N x r) ^ 2) (2 * N x ε * N₁ x ε) ε :=
        ((hdN x ε).pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
          |>.congr_deriv (by ring)
      exact ((htA.mul (hdB x hx ε hε)).add (htB.mul (hdB₁ x hx ε hε))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [L₂]; ring)
  have hderiv1_band : ∀ ε ∈ Ioo (-δ / 2) (δ / 2),
      HasDerivAt (ringWaveSliceAction D σ ρBar q v) (∫ x in (0 : ℝ)..1, L₁ x ε) ε := by
    intro ε hε
    have hsub : Icc (ε - δ / 2) (ε + δ / 2) ⊆ Icc (0 - δ) (0 + δ) :=
      Icc_subset_Icc (by linarith [hε.1]) (by linarith [hε.2])
    have hh := hasDerivAt_param_unit (half_pos hδ)
      (hL_rc.mono (prod_mono Subset.rfl hsub))
      (hL₁_rc.mono (prod_mono Subset.rfl hsub))
      (fun x hx r hr ↦ hdL x hx r (hsub hr))
    exact hh.congr_of_eventuallyEq (Eventually.of_forall hact_eq)
  have hd1_eval : (∫ x in (0 : ℝ)..1, L₁ x 0) = 0 := by
    have h0 : (fun x : ℝ ↦ L₁ x 0) = fun x ↦
        (q * v / σ ρBar - q ^ 2 * deriv σ ρBar / (2 * (σ ρBar) ^ 2)) * s x +
          (2 * Real.pi * q * D ρBar / σ ρBar) * c x := funext fun x ↦ by
      dsimp [L₁, N, N₁, B, B₁, U]
      have hne := hσ0.ne'
      simp only [zero_mul, add_zero]
      field_simp [hne]; ring
    rw [h0, intervalIntegral.integral_add ((hs_c.const_mul _).intervalIntegrable 0 1)
      ((hc_c.const_mul _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    dsimp [s, c]
    rw [integral_sin_two_pi, integral_cos_two_pi]; ring
  have hd1_has : HasDerivAt (ringWaveSliceAction D σ ρBar q v) 0 0 :=
    (hderiv1_band 0 ⟨by linarith, by linarith⟩).congr_deriv hd1_eval
  have hd2_raw := hasDerivAt_param_unit hδ hL₁_rc hL₂_rc hdL₁
  have hderiv_ev : deriv (ringWaveSliceAction D σ ρBar q v) =ᶠ[𝓝 0]
      fun ε ↦ ∫ x in (0 : ℝ)..1, L₁ x ε := by
    filter_upwards [Ioo_mem_nhds (by linarith : -δ / 2 < 0) (half_pos hδ)] with ε hε
    exact (hderiv1_band ε hε).deriv
  have hd2_eval : (∫ x in (0 : ℝ)..1, L₂ x 0) = 2 * ringWaveQuadCoeff D σ ρBar q v := by
    let cs2 : ℝ := v ^ 2 / σ ρBar - 2 * q * v * deriv σ ρBar / (σ ρBar) ^ 2 +
      q ^ 2 * (2 * (deriv σ ρBar) ^ 2 - σ ρBar * deriv (deriv σ) ρBar) / (2 * (σ ρBar) ^ 3)
    let cc2 : ℝ := 4 * Real.pi ^ 2 * (D ρBar) ^ 2 / σ ρBar
    let csc : ℝ := (4 * Real.pi * v * D ρBar + 4 * Real.pi * q * deriv D ρBar) / σ ρBar -
      4 * Real.pi * q * D ρBar * deriv σ ρBar / (σ ρBar) ^ 2
    have h0 : (fun x : ℝ ↦ L₂ x 0) = fun x ↦
        cs2 * (s x) ^ 2 + cc2 * (c x) ^ 2 + csc * (s x * c x) := funext fun x ↦ by
      dsimp [L₂, N, N₁, N₂, B, B₁, B₂, U, cs2, cc2, csc]
      have hne := hσ0.ne'
      simp only [zero_mul, mul_zero, add_zero]
      field_simp [hne]; ring
    have is2 : IntervalIntegrable (fun x ↦ cs2 * (s x) ^ 2) volume 0 1 :=
      (((hs_c.pow 2).const_mul cs2).continuousOn.congr fun _ _ ↦ rfl).intervalIntegrable
    have ic2 : IntervalIntegrable (fun x ↦ cc2 * (c x) ^ 2) volume 0 1 :=
      (((hc_c.pow 2).const_mul cc2).continuousOn.congr fun _ _ ↦ rfl).intervalIntegrable
    have isc : IntervalIntegrable (fun x ↦ csc * (s x * c x)) volume 0 1 :=
      (((hs_c.mul hc_c).const_mul csc).continuousOn.congr fun _ _ ↦ rfl).intervalIntegrable
    rw [h0, intervalIntegral.integral_add (is2.add ic2) isc,
      intervalIntegral.integral_add is2 ic2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    dsimp [s, c]
    rw [integral_sin_sq_and_cos_sq_two_pi.1, integral_sin_sq_and_cos_sq_two_pi.2,
      integral_sin_mul_cos_two_pi]
    dsimp [cs2, cc2]
    have hne := hσ0.ne'
    field_simp [hne]; ring
  have hd2_zero : HasDerivAt (deriv (ringWaveSliceAction D σ ρBar q v))
      (2 * ringWaveQuadCoeff D σ ρBar q v) 0 :=
    (hd2_raw.congr_of_eventuallyEq hderiv_ev).congr_deriv hd2_eval
  exact ⟨hval0, hd1_has, hd1_has.deriv, hd2_zero, hd2_zero.deriv⟩

private lemma eventually_lt_zero_of_deriv2_neg {g : ℝ → ℝ} {d₂ : ℝ}
    (hd1 : HasDerivAt g 0 0) (hd2 : HasDerivAt (deriv g) d₂ 0) (hneg : d₂ < 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), g ε < g 0 := by
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd2).eventually (gt_mem_nhds hneg)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hslope
  have hquot : ∀ z : ℝ, z ≠ 0 → |z| < r → deriv g z / z < 0 := fun z hz hzr ↦ by
    have hm : z ∈ Metric.ball (0 : ℝ) r ∩ {0}ᶜ := ⟨by simpa [Real.dist_eq] using hzr, hz⟩
    simpa [slope_def_field, hd1.deriv] using hball hm
  have hdiff : ∀ z : ℝ, |z| < r → DifferentiableAt ℝ g z := fun z hzr ↦ by
    rcases eq_or_ne z 0 with rfl | hz
    · exact hd1.differentiableAt
    · by_contra hnd
      have h0 := hquot z hz hzr
      rw [deriv_zero_of_not_differentiableAt hnd, zero_div] at h0
      exact lt_irrefl 0 h0
  filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr))
    self_mem_nhdsWithin] with ε ⟨hε_ball, hε_ne⟩
  have hε_abs : |ε| < r := by simpa [Real.dist_eq] using hε_ball
  rcases lt_or_gt_of_ne (hε_ne : ε ≠ 0) with hlt | hgt
  · obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope g hlt
      (fun z hz ↦ (hdiff z (by rw [abs_lt]; rw [abs_of_neg hlt] at hε_abs; constructor <;>
        linarith [hz.1, hz.2])).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hdiff z (by rw [abs_lt]; rw [abs_of_neg hlt] at hε_abs; constructor <;>
        linarith [hz.1, hz.2])).differentiableWithinAt)
    have hξ_neg : ξ < 0 := hξ.2
    have hξ_abs : |ξ| < r := by
      rw [abs_of_neg hξ_neg]; rw [abs_of_neg hlt] at hε_abs; linarith [hξ.1]
    have hqξ := hquot ξ hξ_neg.ne hξ_abs
    have hd_pos : 0 < deriv g ξ := by
      by_contra hnp; push Not at hnp
      have : 0 ≤ deriv g ξ / ξ := div_nonneg_of_nonpos hnp hξ_neg.le
      linarith
    have hdiff_val : g 0 - g ε = deriv g ξ * (0 - ε) := by
      rw [hmvt]; field_simp [sub_ne_zero.mpr hlt.ne']
    nlinarith
  · obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope g hgt
      (fun z hz ↦ (hdiff z (by rw [abs_lt]; rw [abs_of_pos hgt] at hε_abs; constructor <;>
        linarith [hz.1, hz.2])).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hdiff z (by rw [abs_lt]; rw [abs_of_pos hgt] at hε_abs; constructor <;>
        linarith [hz.1, hz.2])).differentiableWithinAt)
    have hξ_pos : 0 < ξ := hξ.1
    have hξ_abs : |ξ| < r := by
      rw [abs_of_pos hξ_pos]; rw [abs_of_pos hgt] at hε_abs; linarith [hξ.2]
    have hqξ := hquot ξ hξ_pos.ne' hξ_abs
    have hd_neg : deriv g ξ < 0 := ((div_neg_iff.mp hqξ).resolve_left
      (not_and_of_not_right _ (not_lt.mpr hξ_pos.le))).1
    have hdiff_val : g ε - g 0 = deriv g ξ * (ε - 0) := by
      rw [hmvt]; field_simp [sub_ne_zero.mpr hgt.ne']
    nlinarith

/-- Strict local decrease test from negative `ringWaveQuadCoeff`: whenever
`ringWaveQuadCoeff D σ ρBar q v < 0`, all sufficiently small non-zero amplitudes `ε ≠ 0` yield
`ringWaveSliceAction D σ ρBar q v ε < q^2 / (2 * σ ρBar)`. -/
theorem ringWaveSliceAction_lt_flat_of_quadCoeff_neg {D σ : ℝ → ℝ} (hD : ContDiff ℝ 2 D)
    (hσ : ContDiff ℝ 2 σ) {ρBar : ℝ} (hσ0 : 0 < σ ρBar) {q v : ℝ}
    (hneg : ringWaveQuadCoeff D σ ρBar q v < 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ringWaveSliceAction D σ ρBar q v ε < q ^ 2 / (2 * σ ρBar) := by
  obtain ⟨hg0, hd1, _, hd2, _⟩ := ringWaveSliceAction_zero_and_derivs hD hσ hσ0 q v
  rw [← hg0]
  exact eventually_lt_zero_of_deriv2_neg hd1 hd2 (by linarith)

/-- Strict local increase test from positive `ringWaveQuadCoeff`: whenever
`0 < ringWaveQuadCoeff D σ ρBar q v`, all sufficiently small non-zero amplitudes `ε ≠ 0` yield
`q^2 / (2 * σ ρBar) < ringWaveSliceAction D σ ρBar q v ε`. -/
theorem ringWaveSliceAction_gt_flat_of_quadCoeff_pos {D σ : ℝ → ℝ} (hD : ContDiff ℝ 2 D)
    (hσ : ContDiff ℝ 2 σ) {ρBar : ℝ} (hσ0 : 0 < σ ρBar) {q v : ℝ}
    (hpos : 0 < ringWaveQuadCoeff D σ ρBar q v) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), q ^ 2 / (2 * σ ρBar) < ringWaveSliceAction D σ ρBar q v ε := by
  obtain ⟨hg0, hd1, _, hd2, _⟩ := ringWaveSliceAction_zero_and_derivs hD hσ hσ0 q v
  let ng : ℝ → ℝ := fun ε ↦ -ringWaveSliceAction D σ ρBar q v ε
  have hd1_n : HasDerivAt ng 0 0 := (hd1.neg).congr_deriv neg_zero
  have hd2_n : HasDerivAt (deriv ng) (-(2 * ringWaveQuadCoeff D σ ρBar q v)) 0 := by
    have heq : deriv ng = fun ε ↦ -deriv (ringWaveSliceAction D σ ρBar q v) ε :=
      funext fun ε ↦ deriv.neg
    rw [heq]; exact hd2.neg
  have hev := eventually_lt_zero_of_deriv2_neg hd1_n hd2_n (by linarith)
  exact hev.mono fun ε hε ↦ by dsimp only [ng] at hε; linarith [hg0]

/-- Dynamical travelling-wave instability theorem (`main.tex` lines 1853–1860, repaired with
`D(ρBar)^2`): if `ringInstabilityDiscr D σ ρBar q < 0`, then at `v = ringOptimalWaveSpeed σ ρBar q`
all sufficiently small `ε ≠ 0` yield `ringWaveSliceAction` strictly smaller than the flat-profile
action `q^2 / (2 * σ ρBar)`. -/
theorem ringWaveSliceAction_lt_flat_of_discr_neg {D σ : ℝ → ℝ} (hD : ContDiff ℝ 2 D)
    (hσ : ContDiff ℝ 2 σ) {ρBar : ℝ} (hσ0 : 0 < σ ρBar) {q : ℝ}
    (hdiscr : ringInstabilityDiscr D σ ρBar q < 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      ringWaveSliceAction D σ ρBar q (ringOptimalWaveSpeed σ ρBar q) ε <
        q ^ 2 / (2 * σ ρBar) := by
  refine ringWaveSliceAction_lt_flat_of_quadCoeff_neg hD hσ hσ0 ?_
  rw [ringWaveQuadCoeff_optimalSpeed_eq D σ hσ0.ne' q]
  exact div_neg_of_neg_of_pos hdiscr (by positivity)

/-- Concave-mobility stability (`main.tex` line 1860): whenever `0 < σ ρBar`, `D ρBar ≠ 0`, and
`deriv (deriv σ) ρBar ≤ 0`, `ringInstabilityDiscr D σ ρBar q > 0` for all `q : ℝ`. -/
theorem ringInstabilityDiscr_pos_of_deriv2_nonpos {D σ : ℝ → ℝ} {ρBar : ℝ}
    (hσ0 : 0 < σ ρBar) (hD0 : D ρBar ≠ 0) (hconc : deriv (deriv σ) ρBar ≤ 0) (q : ℝ) :
    0 < ringInstabilityDiscr D σ ρBar q := by
  rw [ringInstabilityDiscr_apply]
  have h1 : 0 < 8 * Real.pi ^ 2 * σ ρBar * (D ρBar) ^ 2 :=
    mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hσ0)
      (sq_pos_of_ne_zero hD0)
  have h2 : q ^ 2 * deriv (deriv σ) ρBar ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg q) hconc
  linarith

/-- Specialization to SSEP (`D = 1`, `σ(ρ) = 2 ρ (1 - ρ)`): for every `ρBar ∈ (0, 1)` and `q : ℝ`,
`ringInstabilityDiscr ssepDiffusivity ssepMobility ρBar q > 0` (`main.tex` line 1860). -/
theorem ringInstabilityDiscr_ssep_pos {ρBar : ℝ} (hρ : ρBar ∈ Ioo (0 : ℝ) 1) (q : ℝ) :
    0 < ringInstabilityDiscr ssepDiffusivity ssepMobility ρBar q := by
  have hσ0 : 0 < ssepMobility ρBar := by rw [ssepMobility_apply]; nlinarith [hρ.1, hρ.2]
  have hd1 : deriv ssepMobility = fun r ↦ 2 - 4 * r := by
    ext r
    have h : HasDerivAt ssepMobility (2 - 4 * r) r :=
      (((hasDerivAt_id r).const_mul 2).sub ((hasDerivAt_pow 2 r).const_mul 2))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
          dsimp [Pi.sub_apply]; ring)
        |>.congr_deriv (by ring)
    exact h.deriv
  have hd2 : deriv (deriv ssepMobility) ρBar = -4 := by
    rw [hd1]
    exact (((hasDerivAt_const ρBar (2 : ℝ)).sub ((hasDerivAt_id ρBar).const_mul 4))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)).deriv
  exact ringInstabilityDiscr_pos_of_deriv2_nonpos hσ0 (by simp [ssepDiffusivity_apply])
    (by linarith) q

/-- Non-vacuity witness for KMP on the ring (`D = 1`, `σ(ρ) = 2 ρ^2`): at `ρBar = 1` and `q = 9`,
`ringInstabilityDiscr < 0` and small travelling waves at `v = ringOptimalWaveSpeed = 18` strictly
lower `ringWaveSliceAction` below `81 / 4`. -/
theorem ringInstabilityDiscr_kmp_neg_witness :
    let D : ℝ → ℝ := fun _ ↦ 1
    let σ : ℝ → ℝ := fun r ↦ 2 * r ^ 2
    ringInstabilityDiscr D σ 1 9 < 0 ∧
      ringOptimalWaveSpeed σ 1 9 = 18 ∧
      (∀ᶠ ε in 𝓝[≠] (0 : ℝ), ringWaveSliceAction D σ 1 9 18 ε < 81 / 4) := by
  intro D σ
  have hd1 : deriv σ = fun r ↦ 4 * r := funext fun r ↦
    (((hasDerivAt_pow 2 r).const_mul 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)).deriv
  have hd2 : deriv (deriv σ) 1 = 4 := by
    rw [hd1]
    exact (((hasDerivAt_id (1 : ℝ)).const_mul 4).congr_deriv (by ring)).deriv
  have hdiscr : ringInstabilityDiscr D σ 1 9 < 0 := by
    rw [ringInstabilityDiscr_apply, hd2]; dsimp [D, σ]
    nlinarith [Real.pi_le_four, Real.pi_pos]
  have hv : ringOptimalWaveSpeed σ 1 9 = 18 := by
    rw [ringOptimalWaveSpeed_apply, hd1]; dsimp [σ]; norm_num
  have hlt : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      ringWaveSliceAction D σ 1 9 (ringOptimalWaveSpeed σ 1 9) ε < 9 ^ 2 / (2 * σ 1) :=
    ringWaveSliceAction_lt_flat_of_discr_neg
      (hD := contDiff_const) (hσ := contDiff_const.mul (contDiff_id.pow 2))
      (ρBar := 1) (by dsimp [σ]; norm_num) hdiscr
  rw [hv, show (9 : ℝ) ^ 2 / (2 * σ 1) = 81 / 4 by dsimp [σ]; norm_num] at hlt
  exact ⟨hdiscr, hv, hlt⟩

/-- **Source Erratum (`\label{trans}`, `main.tex:1855`)**: for `D(ρ) = 5`, `σ(ρ) = 2 ρ^2`,
`ρBar = 1`, and `q = 19`, the printed inequality `ringInstabilityDiscrPrinted D σ 1 19 < 0` holds,
yet `ringInstabilityDiscr D σ 1 19 > 0` and for **every** wave speed `v : ℝ`, all sufficiently small
non-zero amplitudes `ε ≠ 0` strictly increase `ringWaveSliceAction` above the flat-profile value
`361 / 4`. -/
theorem ringInstabilityDiscrPrinted_counterexample :
    let D : ℝ → ℝ := fun _ ↦ 5
    let σ : ℝ → ℝ := fun r ↦ 2 * r ^ 2
    ringInstabilityDiscrPrinted D σ 1 19 < 0 ∧
      0 < ringInstabilityDiscr D σ 1 19 ∧
      ∀ v : ℝ, ∀ᶠ ε in 𝓝[≠] (0 : ℝ), 361 / 4 < ringWaveSliceAction D σ 1 19 v ε := by
  intro D σ
  have hd1 : deriv σ = fun r ↦ 4 * r := funext fun r ↦
    (((hasDerivAt_pow 2 r).const_mul 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)).deriv
  have hd2 : deriv (deriv σ) 1 = 4 := by
    rw [hd1]
    exact (((hasDerivAt_id (1 : ℝ)).const_mul 4).congr_deriv (by ring)).deriv
  have hprinted : ringInstabilityDiscrPrinted D σ 1 19 < 0 := by
    rw [ringInstabilityDiscrPrinted_apply, hd2]; dsimp [D, σ]
    nlinarith [Real.pi_le_four, Real.pi_pos]
  have htrue : 0 < ringInstabilityDiscr D σ 1 19 := by
    rw [ringInstabilityDiscr_apply, hd2]; dsimp [D, σ]
    nlinarith [Real.two_le_pi, Real.pi_pos]
  refine ⟨hprinted, htrue, fun v ↦ ?_⟩
  have hσ0 : (0 : ℝ) < σ 1 := by dsimp [σ]; norm_num
  have hpos_v : 0 < ringWaveQuadCoeff D σ 1 19 v :=
    (div_pos htrue (by positivity)).trans_le
      ((ringWaveQuadCoeff_optimalSpeed_eq D σ hσ0.ne' 19).symm.trans_le
        (ringWaveQuadCoeff_optimalSpeed_le D σ hσ0 19 v))
  have hgt : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), 19 ^ 2 / (2 * σ 1) < ringWaveSliceAction D σ 1 19 v ε :=
    ringWaveSliceAction_gt_flat_of_quadCoeff_pos
      (hD := contDiff_const) (hσ := contDiff_const.mul (contDiff_id.pow 2)) hσ0 hpos_v
  rw [show (19 : ℝ) ^ 2 / (2 * σ 1) = 361 / 4 by dsimp [σ]; norm_num] at hgt
  exact hgt

/-- Flat-profile ring cumulant generating function `μ(λ) = σ(ρBar) λ^2 / 2` (`main.tex` line 1865).
-/
def ringFlatCGF (σ : ℝ → ℝ) (ρBar lam : ℝ) : ℝ :=
  σ ρBar * lam ^ 2 / 2

theorem ringFlatCGF_def :
    ringFlatCGF = fun (σ : ℝ → ℝ) (ρBar lam : ℝ) ↦ σ ρBar * lam ^ 2 / 2 := rfl

@[simp, grind =]
theorem ringFlatCGF_apply (σ : ℝ → ℝ) (ρBar lam : ℝ) :
    ringFlatCGF σ ρBar lam = σ ρBar * lam ^ 2 / 2 := rfl

/-- Legendre duality and cumulants of `ringFlatCGF` (`main.tex` line 1865): when `0 < σ ρBar`,
`lam * q - q^2 / (2 σ(ρBar)) ≤ ringFlatCGF σ ρBar lam` with equality at `q = σ(ρBar) lam`, its first
two derivatives at `0` are `0` and `σ(ρBar)`, and its third derivative vanishes identically. -/
theorem ringFlatCGF_legendre_and_derivs (σ : ℝ → ℝ) {ρBar : ℝ} (hσ0 : 0 < σ ρBar) (lam q : ℝ) :
    lam * q - q ^ 2 / (2 * σ ρBar) ≤ ringFlatCGF σ ρBar lam ∧
      lam * (σ ρBar * lam) - (σ ρBar * lam) ^ 2 / (2 * σ ρBar) = ringFlatCGF σ ρBar lam ∧
      deriv (ringFlatCGF σ ρBar) 0 = 0 ∧
      deriv (deriv (ringFlatCGF σ ρBar)) 0 = σ ρBar ∧
      deriv (deriv (deriv (ringFlatCGF σ ρBar))) 0 = 0 := by
  have hne := hσ0.ne'
  have hd1 : deriv (ringFlatCGF σ ρBar) = fun l ↦ σ ρBar * l := funext fun l ↦ by
    have h : HasDerivAt (ringFlatCGF σ ρBar) (σ ρBar * l) l :=
      (((hasDerivAt_pow 2 l).const_mul (σ ρBar)).div_const 2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    exact h.deriv
  have hd2 : deriv (deriv (ringFlatCGF σ ρBar)) = fun _ ↦ σ ρBar := funext fun l ↦ by
    rw [hd1]
    exact (((hasDerivAt_id l).const_mul (σ ρBar)).congr_deriv (mul_one _)).deriv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ringFlatCGF_apply]
    have hdiff : σ ρBar * lam ^ 2 / 2 - (lam * q - q ^ 2 / (2 * σ ρBar)) =
        (q - σ ρBar * lam) ^ 2 / (2 * σ ρBar) := by field_simp [hne]; ring
    have hnn : 0 ≤ (q - σ ρBar * lam) ^ 2 / (2 * σ ρBar) := div_nonneg (sq_nonneg _) (by positivity)
    linarith
  · rw [ringFlatCGF_apply]; field_simp [hne]; ring
  · rw [hd1]; simp
  · rw [hd2]
  · rw [hd2, deriv_const']

end

end Papers.arxiv_2505_15618

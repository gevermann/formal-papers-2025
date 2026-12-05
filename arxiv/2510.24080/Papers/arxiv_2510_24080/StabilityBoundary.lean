module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel, "Integrable nonlinear
   oscillators with polynomial invariants: construction, Poincare geometry, and an analytic
   stability boundary", arXiv:2510.24080, https://arxiv.org/abs/2510.24080v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2510_24080.PoincareCurve

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Stability Boundary, Subcritical Boundedness, and Supercritical Blow-Up

Formalization under standard Lean axioms of the Courant–Snyder autonomous reduction, subcritical
global existence, uniqueness, and uniform boundedness, sharp homoclinic and saddle boundary orbits,
supercritical finite-time blow-up, and numerical benchmark trajectories from Section 3 of Johannes
Hagel, *Integrable nonlinear oscillators with polynomial invariants: construction, Poincaré
geometry, and an analytic stability boundary* (`arXiv:2510.24080v1`).

## Main declarations

- **Courant–Snyder phase-time diffeomorphism and autonomous planar reduction**:
  `Papers.arxiv_2510_24080.courantPhase`, `Papers.arxiv_2510_24080.courantTime`,
  `Papers.arxiv_2510_24080.autonomousQuadField`, `Papers.arxiv_2510_24080.autonomousQuadEnergy`,
  `Papers.arxiv_2510_24080.courantState`, `Papers.arxiv_2510_24080.invCourantState`,
  smooth bijectivity and linear growth bounds (`hasDerivAt_courantPhase`,
  `strictMono_courantPhase`, `abs_courantPhase_bounds`, `bijective_courantPhase`,
  `hasDerivAt_courantTime`), and bidirectional trajectory equivalence with conserved energy
  `v^2 + K u^2 + (2/3) u^3 = hagelInvariant ω A B C z_0 p_0 t_0`.
- **Oscillator initial-value problem predicates and uniqueness**:
  `Papers.arxiv_2510_24080.IsGlobalQuadOscillatorSol`,
  `Papers.arxiv_2510_24080.IsForwardQuadOscillatorSolOn`,
  `Papers.arxiv_2510_24080.IsGlobalForwardQuadOscillatorSol`, together with half-open,
  forward-ray, and two-sided global uniqueness.
- **Subcritical global boundedness and boundary orbits**:
  `Papers.arxiv_2510_24080.existsUnique_global_bounded_of_subcritical`,
  `Papers.arxiv_2510_24080.subcritical_global_bounded_zero_C`,
  `Papers.arxiv_2510_24080.subcritical_global_bounded_nonneg`,
  `Papers.arxiv_2510_24080.subcritical_global_bounded_shiftedZero`,
  `Papers.arxiv_2510_24080.global_bounded_at_saddleAmplitude`, and
  `Papers.arxiv_2510_24080.global_bounded_at_criticalAmplitude`.
- **Supercritical escape, finite-time blow-up, benchmarks, and errata witnesses**:
  `Papers.arxiv_2510_24080.supercritical_escape_and_blowup`,
  `Papers.arxiv_2510_24080.left_of_saddle_escape_and_blowup`,
  `Papers.arxiv_2510_24080.supercritical_escape_zero_C`,
  `Papers.arxiv_2510_24080.below_saddle_escape_zero_C`,
  `Papers.arxiv_2510_24080.supercritical_escape_shiftedZero`,
  `Papers.arxiv_2510_24080.benchmark_140_z12_global_bounded`,
  `Papers.arxiv_2510_24080.benchmark_140_z14_escapes`,
  `Papers.arxiv_2510_24080.counterexample_negative_z0_escapes`, and
  `Papers.arxiv_2510_24080.counterexample_nonzero_C_escapes`.

## Source correspondence

- Section 3, equations (3.1)–(3.4) and Theorem 1 (`arXiv:2510.24080v1`):
  `subcritical_global_bounded_zero_C`, `subcritical_global_bounded_nonneg`,
  `subcritical_global_bounded_shiftedZero`, `supercritical_escape_zero_C`,
  `supercritical_escape_shiftedZero`.
- Section 3, Figures 3–4 analytical stability curve and benchmark trajectories (`A = 1.3`,
  `B = 0.9`, `C = 0`, `ω = 1.4`, `z_0 = 1.2` vs. `z_0 = 1.4`):
  `benchmark_140_z12_global_bounded` and `benchmark_140_z14_escapes`.

## Formalization Notes

Theorem 1 in Section 3 of `arXiv:2510.24080v1` states that for `p(0) = 0`, `z(0) = z_0` the motion
is bounded as long as `z_0 < z_{crit}(ω)` and leaves the bounded domain above this threshold. Two
implicit domain conditions are needed for the `z_0 < z_{crit}(ω)` boundedness clause:
1. **Lower saddle bound `saddleAmplitude ω A R < z_0` (`-2 z_{crit}(ω) < z_0`)**: the numerical
   scan in Section 3 tests positive amplitudes `z_0 ≥ 0`, where `saddleAmplitude ω A R < 0 ≤ z_0`
   holds automatically. For negative initial amplitudes strictly below `saddleAmplitude ω A R`,
   `z_0 < z_{crit}(ω)` holds and the initial invariant `I_0` is strictly below `I_{0,crit}`, yet
   `z_0` lies on the unbounded left branch of `{z | V(z) ≤ I_0}` rather than inside the compact
   trapping well around `0`, and the trajectory diverges to `-∞` in finite time
   (`counterexample_negative_z0_escapes` at `A = 1.3, B = 0.9, C = 0, ω = 1.4, z_0 = -3`).
2. **Phase-aligned initial time (`C = 0, 0 ≤ B` at `t = 0`, or `t_0 = shiftedStroboscopicTime ω φ 0`
   for general `B, C`)**: when `C ≠ 0`, `t = 0` is not a peak of `A + R cos(2 ω t - φ)`, so
   `I(z_0, 0, 0)` exceeds the stroboscopic cubic with `R = √(B^2 + C^2)`. Consequently, an initial
   amplitude satisfying `0 < z_0 < z_{crit}(ω)` can already have `I(z_0, 0, 0) > I_{0,crit}` and
   blow up to `-∞` in finite time (`counterexample_nonzero_C_escapes` at
   `A = 1.3, B = 0, C = 0.9, ω = 1.4, z_0 = 1`), whereas starting at the phase-aligned peak
   `shiftedStroboscopicTime ω φ 0` yields global boundedness across the full open interval
   `(saddleAmplitude ω A R, criticalAmplitude ω A R)` (`subcritical_global_bounded_shiftedZero`).
-/

@[expose] public section

namespace Papers.arxiv_2510_24080

/-! ### 1. Courant–Snyder Phase-Time Reparametrization and Autonomous Planar Field -/

/-- Courant–Snyder phase-time integral `τ(t) = ∫_{t_0}^t α_2(s)⁻¹ ds`. -/
noncomputable def courantPhase (ω A B C t₀ t : ℝ) : ℝ :=
  ∫ s in t₀..t, (quadEnvelope ω A B C s)⁻¹

theorem courantPhase_def (ω A B C t₀ : ℝ) :
    courantPhase ω A B C t₀ = fun t ↦ ∫ s in t₀..t, (quadEnvelope ω A B C s)⁻¹ := rfl

@[simp, grind =] theorem courantPhase_apply (ω A B C t₀ t : ℝ) :
    courantPhase ω A B C t₀ t = ∫ s in t₀..t, (quadEnvelope ω A B C s)⁻¹ := rfl

theorem courantPhase_self (ω A B C t₀ : ℝ) : courantPhase ω A B C t₀ t₀ = 0 := by
  simp [courantPhase_apply]

/-- Time derivative `(courantPhase ω A B C t₀)'(t) = (quadEnvelope ω A B C t)⁻¹` when `R < A`. -/
theorem hasDerivAt_courantPhase {ω A B C : ℝ} (hA : modAmplitude B C < A) (t₀ t : ℝ) :
    HasDerivAt (courantPhase ω A B C t₀) (quadEnvelope ω A B C t)⁻¹ t := by
  have hcont : Continuous (fun s ↦ (quadEnvelope ω A B C s)⁻¹) :=
    (continuous_quadEnvelope ω A B C).inv₀ fun s ↦ (quadEnvelope_pos hA s).ne'
  rw [courantPhase_def]
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable t₀ t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

/-- Explicit `deriv` formula for `courantPhase ω A B C t₀` when `R < A`. -/
theorem deriv_courantPhase {ω A B C : ℝ} (hA : modAmplitude B C < A) (t₀ t : ℝ) :
    deriv (courantPhase ω A B C t₀) t = (quadEnvelope ω A B C t)⁻¹ :=
  (hasDerivAt_courantPhase hA t₀ t).deriv

/-- Continuity of `courantPhase ω A B C t₀` when `R < A`. -/
theorem continuous_courantPhase {ω A B C : ℝ} (hA : modAmplitude B C < A) (t₀ : ℝ) :
    Continuous (courantPhase ω A B C t₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_courantPhase (ω := ω) hA t₀ t).continuousAt

/-- Strict monotonicity of `courantPhase ω A B C t₀` when `R < A`. -/
theorem strictMono_courantPhase {ω A B C : ℝ} (hA : modAmplitude B C < A) (t₀ : ℝ) :
    StrictMono (courantPhase ω A B C t₀) := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [deriv_courantPhase hA]
  exact inv_pos.mpr (quadEnvelope_pos hA t)

/-- Two-point linear growth bounds on increments of `courantPhase` when `R < A`. -/
theorem courantPhase_sub_bounds {ω A B C : ℝ} (hA : modAmplitude B C < A) (t₀ : ℝ)
    {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    (t₂ - t₁) / (A + modAmplitude B C) ≤
        courantPhase ω A B C t₀ t₂ - courantPhase ω A B C t₀ t₁ ∧
      courantPhase ω A B C t₀ t₂ - courantPhase ω A B C t₀ t₁ ≤
        (t₂ - t₁) / (A - modAmplitude B C) := by
  rcases hle.eq_or_lt with rfl | hlt
  · simp
  · set R := modAmplitude B C
    have hAR_pos : 0 < A + R := by linarith [modAmplitude_nonneg B C]
    have hAmR_pos : 0 < A - R := by linarith
    obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope (courantPhase ω A B C t₀)
      (fun s ↦ (quadEnvelope ω A B C s)⁻¹) hlt
      (continuous_courantPhase hA t₀).continuousOn
      fun s _ ↦ hasDerivAt_courantPhase (ω := ω) hA t₀ s
    have hα_pos : 0 < quadEnvelope ω A B C c := quadEnvelope_pos hA c
    have hlow : (A + R)⁻¹ ≤ (quadEnvelope ω A B C c)⁻¹ :=
      (inv_le_inv₀ hAR_pos hα_pos).mpr (quadEnvelope_le_add_modAmplitude ω A B C c)
    have hhigh : (quadEnvelope ω A B C c)⁻¹ ≤ (A - R)⁻¹ :=
      (inv_le_inv₀ hα_pos hAmR_pos).mpr (sub_modAmplitude_le_quadEnvelope ω A B C c)
    have hdiff : courantPhase ω A B C t₀ t₂ - courantPhase ω A B C t₀ t₁ =
        (quadEnvelope ω A B C c)⁻¹ * (t₂ - t₁) := by
      rw [hc_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [hdiff]
    exact ⟨by simpa [div_eq_inv_mul] using mul_le_mul_of_nonneg_right hlow (sub_pos.mpr hlt).le,
      by simpa [div_eq_inv_mul] using mul_le_mul_of_nonneg_right hhigh (sub_pos.mpr hlt).le⟩

/-- Bilateral linear growth bounds on `|courantPhase ω A B C t₀ t|` when `R < A`. -/
theorem abs_courantPhase_bounds {ω A B C : ℝ} (hA : modAmplitude B C < A) (t₀ t : ℝ) :
    |t - t₀| / (A + modAmplitude B C) ≤ |courantPhase ω A B C t₀ t| ∧
      |courantPhase ω A B C t₀ t| ≤ |t - t₀| / (A - modAmplitude B C) := by
  rcases le_total t₀ t with hle | hle
  · obtain ⟨h1, h2⟩ := courantPhase_sub_bounds (ω := ω) hA t₀ hle
    rw [courantPhase_self, sub_zero] at h1 h2
    have hφ_nonneg : 0 ≤ courantPhase ω A B C t₀ t :=
      (courantPhase_self ω A B C t₀) ▸ (strictMono_courantPhase hA t₀).monotone hle
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hφ_nonneg]
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := courantPhase_sub_bounds (ω := ω) hA t₀ hle
    rw [courantPhase_self, zero_sub] at h1 h2
    have hφ_nonpos : courantPhase ω A B C t₀ t ≤ 0 :=
      (courantPhase_self ω A B C t₀) ▸ (strictMono_courantPhase hA t₀).monotone hle
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonpos hφ_nonpos]
    exact ⟨h1, h2⟩

/-- Global bijectivity of `courantPhase ω A B C t₀ : ℝ → ℝ` when `R < A`. -/
theorem bijective_courantPhase {ω A B C : ℝ} (hA : modAmplitude B C < A) (t₀ : ℝ) :
    Function.Bijective (courantPhase ω A B C t₀) := by
  refine ⟨(strictMono_courantPhase hA t₀).injective, fun τ ↦ ?_⟩
  set R := modAmplitude B C
  have hAR_pos : 0 < A + R := by linarith [modAmplitude_nonneg B C]
  let L := (A + R) * (|τ| + 1)
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hlow_bound := (courantPhase_sub_bounds (ω := ω) hA t₀ (show t₀ - L ≤ t₀ by linarith)).1
  rw [courantPhase_self, zero_sub, show t₀ - (t₀ - L) = L by ring,
    show L / (A + R) = |τ| + 1 by dsimp [L]; field_simp [hAR_pos.ne']] at hlow_bound
  have hhigh_bound := (courantPhase_sub_bounds (ω := ω) hA t₀ (show t₀ ≤ t₀ + L by linarith)).1
  rw [courantPhase_self, sub_zero, show t₀ + L - t₀ = L by ring,
    show L / (A + R) = |τ| + 1 by dsimp [L]; field_simp [hAR_pos.ne']] at hhigh_bound
  have hτ_in : τ ∈ Set.Icc (courantPhase ω A B C t₀ (t₀ - L))
      (courantPhase ω A B C t₀ (t₀ + L)) :=
    ⟨by linarith [(abs_le.mp (le_refl |τ|)).1], by linarith [(abs_le.mp (le_refl |τ|)).2]⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : t₀ - L ≤ t₀ + L)
    (continuous_courantPhase hA t₀).continuousOn hτ_in
  exact ⟨t, ht⟩

/-- Inverse Courant–Snyder time map `t(τ)` associated with `courantPhase ω A B C t₀`. -/
noncomputable def courantTime (ω A B C t₀ : ℝ) : ℝ → ℝ :=
  Function.invFun (courantPhase ω A B C t₀)

theorem courantTime_def (ω A B C t₀ : ℝ) :
    courantTime ω A B C t₀ = Function.invFun (courantPhase ω A B C t₀) := rfl

@[simp, grind =] theorem courantTime_apply (ω A B C t₀ τ : ℝ) :
    courantTime ω A B C t₀ τ = Function.invFun (courantPhase ω A B C t₀) τ := rfl

/-- Left-inverse identity `courantTime (courantPhase t) = t` when `R < A`. -/
theorem courantTime_courantPhase {ω A B C : ℝ} (hA : modAmplitude B C < A) (t₀ t : ℝ) :
    courantTime ω A B C t₀ (courantPhase ω A B C t₀ t) = t :=
  Function.leftInverse_invFun (bijective_courantPhase hA t₀).injective t

/-- Right-inverse identity `courantPhase (courantTime τ) = τ` when `R < A`. -/
theorem courantPhase_courantTime {ω A B C : ℝ} (hA : modAmplitude B C < A) (t₀ τ : ℝ) :
    courantPhase ω A B C t₀ (courantTime ω A B C t₀ τ) = τ :=
  Function.rightInverse_invFun (bijective_courantPhase hA t₀).surjective τ

/-- Anchor evaluation `courantTime ω A B C t₀ 0 = t₀` when `R < A`. -/
theorem courantTime_zero {ω A B C : ℝ} (hA : modAmplitude B C < A) (t₀ : ℝ) :
    courantTime ω A B C t₀ 0 = t₀ := by
  simpa using courantTime_courantPhase hA t₀ t₀

/-- Strict monotonicity of `courantTime ω A B C t₀` when `R < A`. -/
theorem strictMono_courantTime {ω A B C : ℝ} (hA : modAmplitude B C < A) (t₀ : ℝ) :
    StrictMono (courantTime ω A B C t₀) := by
  intro τ₁ τ₂ hlt
  by_contra hge; push Not at hge
  have hle := (strictMono_courantPhase (ω := ω) hA t₀).monotone hge
  rw [courantPhase_courantTime hA, courantPhase_courantTime hA] at hle
  linarith

/-- Global continuity of `courantTime ω A B C t₀` when `R < A`. -/
theorem continuous_courantTime {ω A B C : ℝ} (hA : modAmplitude B C < A) (t₀ : ℝ) :
    Continuous (courantTime ω A B C t₀) := by
  set R := modAmplitude B C
  have hAR_pos : 0 < A + R := by linarith [modAmplitude_nonneg B C]
  refine (LipschitzWith.of_dist_le_mul (K := ⟨A + R, hAR_pos.le⟩) fun τ₁ τ₂ ↦ ?_).continuous
  simp only [Real.dist_eq]
  change |courantTime ω A B C t₀ τ₁ - courantTime ω A B C t₀ τ₂| ≤ (A + R) * |τ₁ - τ₂|
  rcases le_total τ₁ τ₂ with hle | hle
  · have ht := (strictMono_courantTime (ω := ω) hA t₀).monotone hle
    have hb := (courantPhase_sub_bounds (ω := ω) hA t₀ ht).1
    rw [courantPhase_courantTime hA, courantPhase_courantTime hA, div_le_iff₀ hAR_pos] at hb
    rw [abs_sub_comm (courantTime ω A B C t₀ τ₁), abs_sub_comm τ₁,
      abs_of_nonneg (sub_nonneg.mpr ht), abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  · have ht := (strictMono_courantTime (ω := ω) hA t₀).monotone hle
    have hb := (courantPhase_sub_bounds (ω := ω) hA t₀ ht).1
    rw [courantPhase_courantTime hA, courantPhase_courantTime hA, div_le_iff₀ hAR_pos] at hb
    rw [abs_of_nonneg (sub_nonneg.mpr ht), abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith

/-- Smooth inverse-function derivative `(courantTime ω A B C t₀)'(τ) = α_2(courantTime ... τ)`. -/
theorem hasDerivAt_courantTime {ω A B C : ℝ} (hA : modAmplitude B C < A) (t₀ τ : ℝ) :
    HasDerivAt (courantTime ω A B C t₀)
      (quadEnvelope ω A B C (courantTime ω A B C t₀ τ)) τ := by
  have hd := HasDerivAt.of_local_left_inverse
    (continuous_courantTime hA t₀).continuousAt
    (hasDerivAt_courantPhase hA t₀ (courantTime ω A B C t₀ τ))
    (inv_ne_zero (quadEnvelope_pos hA _).ne')
    (Filter.Eventually.of_forall (courantPhase_courantTime hA t₀))
  rwa [inv_inv] at hd

/-- Autonomous planar polynomial vector field `(u, v) ↦ (v, -K u - u^2)` of the normalized
oscillator. -/
def autonomousQuadField (K : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (x.2, -K * x.1 - x.1 ^ 2)

theorem autonomousQuadField_def (K : ℝ) :
    autonomousQuadField K = fun x : ℝ × ℝ ↦ (x.2, -K * x.1 - x.1 ^ 2) := rfl

@[simp, grind =] theorem autonomousQuadField_apply (K : ℝ) (x : ℝ × ℝ) :
    autonomousQuadField K x = (x.2, -K * x.1 - x.1 ^ 2) := rfl

/-- Smoothness (`C^∞`) of `autonomousQuadField K` on `ℝ × ℝ`. -/
theorem contDiff_autonomousQuadField (K : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (autonomousQuadField K) := by
  rw [autonomousQuadField_def]
  exact contDiff_snd.prodMk (((contDiff_const.mul contDiff_fst).sub (contDiff_fst.pow 2)))

/-- Local Lipschitz regularity of `autonomousQuadField K` on `Set.univ`. -/
theorem locallyLipschitzOn_autonomousQuadField (K : ℝ) :
    LocallyLipschitzOn Set.univ (autonomousQuadField K) :=
  ((contDiff_autonomousQuadField K).of_le (by simp)).locallyLipschitz.locallyLipschitzOn

/-- Local Lipschitz regularity of the time-reversed field `-autonomousQuadField K` on `Set.univ`. -/
theorem locallyLipschitzOn_neg_autonomousQuadField (K : ℝ) :
    LocallyLipschitzOn Set.univ (fun x : ℝ × ℝ ↦ -autonomousQuadField K x) :=
  (((contDiff_autonomousQuadField K).neg).of_le (by simp)).locallyLipschitz.locallyLipschitzOn

/-- Conserved autonomous cubic Hamiltonian `E(u, v) = v^2 + K u^2 + (2/3) u^3`. -/
noncomputable def autonomousQuadEnergy (K : ℝ) (x : ℝ × ℝ) : ℝ :=
  x.2 ^ 2 + K * x.1 ^ 2 + (2 / 3 : ℝ) * x.1 ^ 3

theorem autonomousQuadEnergy_def (K : ℝ) :
    autonomousQuadEnergy K = fun x : ℝ × ℝ ↦ x.2 ^ 2 + K * x.1 ^ 2 + (2 / 3 : ℝ) * x.1 ^ 3 := rfl

@[simp, grind =] theorem autonomousQuadEnergy_apply (K : ℝ) (x : ℝ × ℝ) :
    autonomousQuadEnergy K x = x.2 ^ 2 + K * x.1 ^ 2 + (2 / 3 : ℝ) * x.1 ^ 3 := rfl

private lemma hasDerivWithinAt_autonomousQuadEnergy {K : ℝ} {x : ℝ → ℝ × ℝ} {S : Set ℝ} {τ : ℝ}
    (hx : HasDerivWithinAt x (autonomousQuadField K (x τ)) S τ) :
    HasDerivWithinAt (fun s ↦ autonomousQuadEnergy K (x s)) 0 S τ := by
  have hu : HasDerivWithinAt (fun s ↦ (x s).1) (x τ).2 S τ := hx.fst
  have hv : HasDerivWithinAt (fun s ↦ (x s).2) (-K * (x τ).1 - (x τ).1 ^ 2) S τ := hx.snd
  refine (((hv.fun_pow 2).fun_add ((hu.fun_pow 2).const_mul K)).fun_add
    ((hu.fun_pow 3).const_mul (2 / 3 : ℝ))).congr_deriv ?_
  ring

private lemma hasDerivWithinAt_autonomousQuadEnergy_neg {K : ℝ} {x : ℝ → ℝ × ℝ} {S : Set ℝ}
    {τ : ℝ} (hx : HasDerivWithinAt x (-autonomousQuadField K (x τ)) S τ) :
    HasDerivWithinAt (fun s ↦ autonomousQuadEnergy K (x s)) 0 S τ := by
  have hu : HasDerivWithinAt (fun s ↦ (x s).1) (-(x τ).2) S τ := hx.fst
  have hv0 : HasDerivWithinAt (fun s ↦ (x s).2) (-autonomousQuadField K (x τ)).2 S τ := hx.snd
  have hv : HasDerivWithinAt (fun s ↦ (x s).2) (K * (x τ).1 + (x τ).1 ^ 2) S τ :=
    hv0.congr_deriv (by simp [autonomousQuadField_apply]; ring)
  refine (((hv.fun_pow 2).fun_add ((hu.fun_pow 2).const_mul K)).fun_add
    ((hu.fun_pow 3).const_mul (2 / 3 : ℝ))).congr_deriv ?_
  ring

/-- Conservation of `autonomousQuadEnergy K` along solutions of `autonomousQuadField K` on any
convex time set `S`. -/
theorem autonomousQuadEnergy_eq_on_convex {K : ℝ} {x : ℝ → ℝ × ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (hx : ∀ τ ∈ S, HasDerivWithinAt x (autonomousQuadField K (x τ)) S τ)
    {τ τ₀ : ℝ} (hτ : τ ∈ S) (hτ₀ : τ₀ ∈ S) :
    autonomousQuadEnergy K (x τ) = autonomousQuadEnergy K (x τ₀) := by
  have hzero : ∀ s ∈ S, HasDerivWithinAt (fun r ↦ autonomousQuadEnergy K (x r)) 0 S s :=
    fun s hs ↦ hasDerivWithinAt_autonomousQuadEnergy (hx s hs)
  have hnorm := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hzero (C := 0)
    (fun _ _ ↦ by simp) hτ₀ hτ
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm

private lemma autonomousQuadEnergy_eq_on_convex_neg {K : ℝ} {x : ℝ → ℝ × ℝ} {S : Set ℝ}
    (hS : Convex ℝ S)
    (hx : ∀ τ ∈ S, HasDerivWithinAt x (-autonomousQuadField K (x τ)) S τ)
    {τ τ₀ : ℝ} (hτ : τ ∈ S) (hτ₀ : τ₀ ∈ S) :
    autonomousQuadEnergy K (x τ) = autonomousQuadEnergy K (x τ₀) := by
  have hzero : ∀ s ∈ S, HasDerivWithinAt (fun r ↦ autonomousQuadEnergy K (x r)) 0 S s :=
    fun s hs ↦ hasDerivWithinAt_autonomousQuadEnergy_neg (hx s hs)
  have hnorm := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hzero (C := 0)
    (fun _ _ ↦ by simp) hτ₀ hτ
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm

/-- Normalized Courant–Snyder phase-space coordinates `(u, v)` associated with `(z, p)` at time
`t`. -/
noncomputable def courantState (ω A B C t z p : ℝ) : ℝ × ℝ :=
  (z / Real.sqrt (quadEnvelope ω A B C t),
    Real.sqrt (quadEnvelope ω A B C t) * p -
      deriv (quadEnvelope ω A B C) t / (2 * Real.sqrt (quadEnvelope ω A B C t)) * z)

theorem courantState_def (ω A B C t z : ℝ) :
    courantState ω A B C t z = fun p ↦
      (z / Real.sqrt (quadEnvelope ω A B C t),
        Real.sqrt (quadEnvelope ω A B C t) * p -
          deriv (quadEnvelope ω A B C) t / (2 * Real.sqrt (quadEnvelope ω A B C t)) * z) := rfl

@[simp, grind =] theorem courantState_apply (ω A B C t z p : ℝ) :
    courantState ω A B C t z p =
      (z / Real.sqrt (quadEnvelope ω A B C t),
        Real.sqrt (quadEnvelope ω A B C t) * p -
          deriv (quadEnvelope ω A B C) t / (2 * Real.sqrt (quadEnvelope ω A B C t)) * z) := rfl

/-- Inverse Courant–Snyder transformation mapping normalized coordinates `(u, v)` at time `t` back
to physical position and velocity `(z, p)`. -/
noncomputable def invCourantState (ω A B C t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt (quadEnvelope ω A B C t) * x.1,
    (x.2 + deriv (quadEnvelope ω A B C) t / 2 * x.1) / Real.sqrt (quadEnvelope ω A B C t))

theorem invCourantState_def (ω A B C t : ℝ) :
    invCourantState ω A B C t = fun x : ℝ × ℝ ↦
      (Real.sqrt (quadEnvelope ω A B C t) * x.1,
        (x.2 + deriv (quadEnvelope ω A B C) t / 2 * x.1) /
          Real.sqrt (quadEnvelope ω A B C t)) := rfl

@[simp, grind =] theorem invCourantState_apply (ω A B C t : ℝ) (x : ℝ × ℝ) :
    invCourantState ω A B C t x =
      (Real.sqrt (quadEnvelope ω A B C t) * x.1,
        (x.2 + deriv (quadEnvelope ω A B C) t / 2 * x.1) /
          Real.sqrt (quadEnvelope ω A B C t)) := rfl

/-- Exact left-inverse identity `invCourantState (courantState z p) = (z, p)` when `R < A`. -/
theorem invCourantState_courantState {ω A B C : ℝ} (hA : modAmplitude B C < A) (t z p : ℝ) :
    invCourantState ω A B C t (courantState ω A B C t z p) = (z, p) := by
  have hs_ne : Real.sqrt (quadEnvelope ω A B C t) ≠ 0 :=
    (Real.sqrt_pos.mpr (quadEnvelope_pos hA t)).ne'
  ext
  · simp only [invCourantState_apply, courantState_apply]; field_simp [hs_ne]
  · simp only [invCourantState_apply, courantState_apply]; field_simp [hs_ne]; ring

/-- Exact right-inverse identity `courantState (invCourantState x) = x` when `R < A`. -/
theorem courantState_invCourantState {ω A B C : ℝ} (hA : modAmplitude B C < A)
    (t : ℝ) (x : ℝ × ℝ) :
    courantState ω A B C t (invCourantState ω A B C t x).1 (invCourantState ω A B C t x).2 = x := by
  have hs_ne : Real.sqrt (quadEnvelope ω A B C t) ≠ 0 :=
    (Real.sqrt_pos.mpr (quadEnvelope_pos hA t)).ne'
  ext
  · simp only [invCourantState_apply, courantState_apply]; field_simp [hs_ne]
  · simp only [invCourantState_apply, courantState_apply]; field_simp [hs_ne]; ring

/-- Exact energy identity equating `autonomousQuadEnergy` of `courantState` with `hagelInvariant`
when `R < A`. -/
theorem autonomousQuadEnergy_courantState_eq_hagelInvariant {ω A B C : ℝ}
    (hA : modAmplitude B C < A) (t z p : ℝ) :
    autonomousQuadEnergy (ω ^ 2 * (A ^ 2 - modAmplitude B C ^ 2))
        (courantState ω A B C t z p) =
      hagelInvariant ω A B C z p t := by
  rw [autonomousQuadEnergy_apply, courantState_apply, sq_modAmplitude,
    hagelInvariant_eq_sq_add_cubic hA]

/-! ### 2. Second-Order Oscillator IVP Predicates and Trajectory Bridges -/

/-- Two-sided global `C²` solution predicate for `z'' + ω^2 z + g(t) z^2 = 0` on `ℝ` with initial
data `z(t_0) = z_0`, `z'(t_0) = p_0`. -/
def IsGlobalQuadOscillatorSol (ω A B C t₀ z₀ p₀ : ℝ) (z : ℝ → ℝ) : Prop :=
  Differentiable ℝ z ∧ Differentiable ℝ (deriv z) ∧ z t₀ = z₀ ∧ deriv z t₀ = p₀ ∧
    ∀ t : ℝ, deriv (deriv z) t + ω ^ 2 * z t + quadCoupling ω A B C t * z t ^ 2 = 0

theorem isGlobalQuadOscillatorSol_def (ω A B C t₀ z₀ p₀ : ℝ) (z : ℝ → ℝ) :
    IsGlobalQuadOscillatorSol ω A B C t₀ z₀ p₀ z =
      (Differentiable ℝ z ∧ Differentiable ℝ (deriv z) ∧ z t₀ = z₀ ∧ deriv z t₀ = p₀ ∧
        ∀ t : ℝ, deriv (deriv z) t + ω ^ 2 * z t + quadCoupling ω A B C t * z t ^ 2 = 0) := rfl

@[grind =] theorem isGlobalQuadOscillatorSol_iff {ω A B C t₀ z₀ p₀ : ℝ} {z : ℝ → ℝ} :
    IsGlobalQuadOscillatorSol ω A B C t₀ z₀ p₀ z ↔
      Differentiable ℝ z ∧ Differentiable ℝ (deriv z) ∧ z t₀ = z₀ ∧ deriv z t₀ = p₀ ∧
        ∀ t : ℝ, deriv (deriv z) t + ω ^ 2 * z t + quadCoupling ω A B C t * z t ^ 2 = 0 := Iff.rfl

/-- Half-open forward solution predicate on `[t_0, T)` for the first-order phase system
`z' = p`, `p' = -ω^2 z - g(t) z^2`. -/
def IsForwardQuadOscillatorSolOn (ω A B C t₀ T z₀ p₀ : ℝ) (z p : ℝ → ℝ) : Prop :=
  t₀ < T ∧ z t₀ = z₀ ∧ p t₀ = p₀ ∧
    (∀ t ∈ Set.Ico t₀ T, HasDerivWithinAt z (p t) (Set.Ico t₀ T) t) ∧
    (∀ t ∈ Set.Ico t₀ T,
      HasDerivWithinAt p (-ω ^ 2 * z t - quadCoupling ω A B C t * z t ^ 2) (Set.Ico t₀ T) t)

theorem isForwardQuadOscillatorSolOn_def (ω A B C t₀ T z₀ p₀ : ℝ) (z p : ℝ → ℝ) :
    IsForwardQuadOscillatorSolOn ω A B C t₀ T z₀ p₀ z p =
      (t₀ < T ∧ z t₀ = z₀ ∧ p t₀ = p₀ ∧
        (∀ t ∈ Set.Ico t₀ T, HasDerivWithinAt z (p t) (Set.Ico t₀ T) t) ∧
        (∀ t ∈ Set.Ico t₀ T,
          HasDerivWithinAt p (-ω ^ 2 * z t - quadCoupling ω A B C t * z t ^ 2)
            (Set.Ico t₀ T) t)) := rfl

@[grind =] theorem isForwardQuadOscillatorSolOn_iff {ω A B C t₀ T z₀ p₀ : ℝ} {z p : ℝ → ℝ} :
    IsForwardQuadOscillatorSolOn ω A B C t₀ T z₀ p₀ z p ↔
      t₀ < T ∧ z t₀ = z₀ ∧ p t₀ = p₀ ∧
        (∀ t ∈ Set.Ico t₀ T, HasDerivWithinAt z (p t) (Set.Ico t₀ T) t) ∧
        (∀ t ∈ Set.Ico t₀ T,
          HasDerivWithinAt p (-ω ^ 2 * z t - quadCoupling ω A B C t * z t ^ 2)
            (Set.Ico t₀ T) t) := Iff.rfl

/-- Global forward-ray solution predicate on `[t_0, ∞)` for the first-order phase system
`z' = p`, `p' = -ω^2 z - g(t) z^2`. -/
def IsGlobalForwardQuadOscillatorSol (ω A B C t₀ z₀ p₀ : ℝ) (z p : ℝ → ℝ) : Prop :=
  z t₀ = z₀ ∧ p t₀ = p₀ ∧
    (∀ t ∈ Set.Ici t₀, HasDerivWithinAt z (p t) (Set.Ici t₀) t) ∧
    (∀ t ∈ Set.Ici t₀,
      HasDerivWithinAt p (-ω ^ 2 * z t - quadCoupling ω A B C t * z t ^ 2) (Set.Ici t₀) t)

theorem isGlobalForwardQuadOscillatorSol_def (ω A B C t₀ z₀ p₀ : ℝ) (z p : ℝ → ℝ) :
    IsGlobalForwardQuadOscillatorSol ω A B C t₀ z₀ p₀ z p =
      (z t₀ = z₀ ∧ p t₀ = p₀ ∧
        (∀ t ∈ Set.Ici t₀, HasDerivWithinAt z (p t) (Set.Ici t₀) t) ∧
        (∀ t ∈ Set.Ici t₀,
          HasDerivWithinAt p (-ω ^ 2 * z t - quadCoupling ω A B C t * z t ^ 2)
            (Set.Ici t₀) t)) := rfl

@[grind =] theorem isGlobalForwardQuadOscillatorSol_iff {ω A B C t₀ z₀ p₀ : ℝ} {z p : ℝ → ℝ} :
    IsGlobalForwardQuadOscillatorSol ω A B C t₀ z₀ p₀ z p ↔
      z t₀ = z₀ ∧ p t₀ = p₀ ∧
        (∀ t ∈ Set.Ici t₀, HasDerivWithinAt z (p t) (Set.Ici t₀) t) ∧
        (∀ t ∈ Set.Ici t₀,
          HasDerivWithinAt p (-ω ^ 2 * z t - quadCoupling ω A B C t * z t ^ 2)
            (Set.Ici t₀) t) := Iff.rfl

/-- Every two-sided global `C²` solution restricts to a global forward-ray solution on `[t_0, ∞)`
with `p = deriv z`. -/
theorem IsGlobalQuadOscillatorSol.to_isGlobalForward {ω A B C t₀ z₀ p₀ : ℝ} {z : ℝ → ℝ}
    (hz : IsGlobalQuadOscillatorSol ω A B C t₀ z₀ p₀ z) :
    IsGlobalForwardQuadOscillatorSol ω A B C t₀ z₀ p₀ z (deriv z) := by
  rcases hz with ⟨hdiff, hdiff', hz0, hp0, hode⟩
  refine ⟨hz0, hp0, fun t _ ↦ (hdiff t).hasDerivAt.hasDerivWithinAt, fun t _ ↦ ?_⟩
  have hdd : deriv (deriv z) t = -ω ^ 2 * z t - quadCoupling ω A B C t * z t ^ 2 := by
    linarith [hode t]
  exact (hdd ▸ (hdiff' t).hasDerivAt).hasDerivWithinAt

private lemma hasDerivWithinAt_courantState_time {ω A B C : ℝ} (hA : modAmplitude B C < A)
    {z p : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (p t) I t)
    (hp : HasDerivWithinAt p (-ω ^ 2 * z t - quadCoupling ω A B C t * z t ^ 2) I t) :
    HasDerivWithinAt (fun s ↦ courantState ω A B C s (z s) (p s))
      ((quadEnvelope ω A B C t)⁻¹ •
        autonomousQuadField (ω ^ 2 * (A ^ 2 - modAmplitude B C ^ 2))
          (courantState ω A B C t (z t) (p t))) I t := by
  set α := quadEnvelope ω A B C t
  have hα_pos : 0 < α := quadEnvelope_pos hA t
  have hs_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
  have hs_ne : Real.sqrt α ≠ 0 := hs_pos.ne'
  have hs_sq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα_pos.le
  have hα_d : HasDerivWithinAt (quadEnvelope ω A B C) (deriv (quadEnvelope ω A B C) t) I t := by
    rw [deriv_quadEnvelope]; exact (hasDerivAt_quadEnvelope ω A B C t).hasDerivWithinAt
  have hα2_d : HasDerivWithinAt (deriv (quadEnvelope ω A B C))
      (deriv (deriv (quadEnvelope ω A B C)) t) I t := by
    rw [deriv_deriv_quadEnvelope]; exact (hasDerivAt_deriv_quadEnvelope ω A B C t).hasDerivWithinAt
  have hs_d := (hasDerivAt_sqrt_quadEnvelope hα_pos).hasDerivWithinAt (s := I)
  have hu_d : HasDerivWithinAt (fun s ↦ z s / Real.sqrt (quadEnvelope ω A B C s))
      ((quadEnvelope ω A B C t)⁻¹ * (courantState ω A B C t (z t) (p t)).2) I t := by
    refine (hz.div hs_d hs_ne).congr_deriv ?_
    simp only [courantState_apply]
    change (p t * Real.sqrt α - z t * (deriv (quadEnvelope ω A B C) t / (2 * Real.sqrt α))) /
        Real.sqrt α ^ 2 =
      α⁻¹ * (Real.sqrt α * p t - deriv (quadEnvelope ω A B C) t / (2 * Real.sqrt α) * z t)
    rw [hs_sq]; field_simp [hs_ne, hα_pos.ne']
  have hv_eq : (fun s ↦ (courantState ω A B C s (z s) (p s)).2) =
      fun s ↦ (2 * quadEnvelope ω A B C s * p s - deriv (quadEnvelope ω A B C) s * z s) /
        (2 * Real.sqrt (quadEnvelope ω A B C s)) := by
    ext s
    have hsn : Real.sqrt (quadEnvelope ω A B C s) ≠ 0 :=
      (Real.sqrt_pos.mpr (quadEnvelope_pos hA s)).ne'
    simp only [courantState_apply]
    field_simp [hsn]
    rw [Real.sq_sqrt (quadEnvelope_pos hA s).le]
    ring
  have hnum_d := ((hα_d.const_mul 2).fun_mul hp).fun_sub (hα2_d.fun_mul hz)
  have hden_d := hs_d.const_mul 2
  have hv_d : HasDerivWithinAt (fun s ↦ (courantState ω A B C s (z s) (p s)).2)
      ((quadEnvelope ω A B C t)⁻¹ *
        (-(ω ^ 2 * (A ^ 2 - modAmplitude B C ^ 2)) * (z t / Real.sqrt α) -
          (z t / Real.sqrt α) ^ 2)) I t := by
    rw [hv_eq]
    refine (hnum_d.div hden_d (mul_ne_zero two_ne_zero hs_ne)).congr_deriv ?_
    have herm := quadEnvelope_ermakov_identity ω A B C t
    have hpow : α ^ 2 * Real.sqrt α * quadCoupling ω A B C t = 1 := by
      have h1 : α * quadCoupling ω A B C t * Real.sqrt α ^ 3 = 1 := by
        rw [quadEnvelope_mul_quadCoupling hα_pos, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast (α ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hα_pos.le,
          ← Real.rpow_add hα_pos]
        norm_num
      have h3 : Real.sqrt α ^ 3 = Real.sqrt α * α := by
        rw [show Real.sqrt α ^ 3 = Real.sqrt α * Real.sqrt α ^ 2 by ring, hs_sq]
      rw [h3] at h1
      linarith [show α * quadCoupling ω A B C t * (Real.sqrt α * α) =
        α ^ 2 * Real.sqrt α * quadCoupling ω A B C t by ring]
    have hpow' : quadCoupling ω A B C t = (α ^ 2 * Real.sqrt α)⁻¹ :=
      eq_inv_of_mul_eq_one_right hpow
    rw [sq_modAmplitude, hpow']
    change (((2 * deriv (quadEnvelope ω A B C) t * p t +
        2 * α * (-ω ^ 2 * z t - (α ^ 2 * Real.sqrt α)⁻¹ * z t ^ 2)) -
        (deriv (deriv (quadEnvelope ω A B C)) t * z t + deriv (quadEnvelope ω A B C) t * p t)) *
        (2 * Real.sqrt α) -
        (2 * α * p t - deriv (quadEnvelope ω A B C) t * z t) *
          (2 * (deriv (quadEnvelope ω A B C) t / (2 * Real.sqrt α)))) /
        (2 * Real.sqrt α) ^ 2 =
      α⁻¹ * (-(ω ^ 2 * (A ^ 2 - (B ^ 2 + C ^ 2))) * (z t / Real.sqrt α) - (z t / Real.sqrt α) ^ 2)
    have hdd : α * deriv (deriv (quadEnvelope ω A B C)) t =
        2 * ω ^ 2 * (A ^ 2 - (B ^ 2 + C ^ 2)) +
          (1 / 2 : ℝ) * deriv (quadEnvelope ω A B C) t ^ 2 - 2 * ω ^ 2 * α ^ 2 := by
      linarith
    field_simp [hs_ne, hα_pos.ne']
    ring_nf
    simp only [hs_sq]
    linear_combination -2 * z t * α * hdd
  convert hu_d.prodMk hv_d using 1
  · rfl
  · rw [autonomousQuadField_apply, Prod.smul_mk, smul_eq_mul]
    rfl

private lemma hasDerivWithinAt_invCourantState_time {ω A B C t₀ : ℝ}
    (hA : modAmplitude B C < A) {x : ℝ → ℝ × ℝ} {I J : Set ℝ} {t : ℝ}
    (hmaps : Set.MapsTo (courantPhase ω A B C t₀) I J)
    (hx : HasDerivWithinAt x
      (autonomousQuadField (ω ^ 2 * (A ^ 2 - modAmplitude B C ^ 2))
        (x (courantPhase ω A B C t₀ t))) J (courantPhase ω A B C t₀ t)) :
    let zp := fun s ↦ invCourantState ω A B C s (x (courantPhase ω A B C t₀ s))
    HasDerivWithinAt (fun s ↦ (zp s).1) (zp t).2 I t ∧
      HasDerivWithinAt (fun s ↦ (zp s).2)
        (-ω ^ 2 * (zp t).1 - quadCoupling ω A B C t * (zp t).1 ^ 2) I t := by
  intro zp
  set φ := courantPhase ω A B C t₀
  set τ := φ t
  set α := quadEnvelope ω A B C t
  have hα_pos : 0 < α := quadEnvelope_pos hA t
  have hs_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα_pos).ne'
  have hs_sq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα_pos.le
  have hφ_d : HasDerivWithinAt φ α⁻¹ I t := (hasDerivAt_courantPhase hA t₀ t).hasDerivWithinAt
  have hx_comp : HasDerivWithinAt (fun s ↦ x (φ s))
      (α⁻¹ • autonomousQuadField (ω ^ 2 * (A ^ 2 - modAmplitude B C ^ 2)) (x τ)) I t := by
    simpa only [Function.comp_def] using hx.scomp t hφ_d hmaps
  have hu_d0 : HasDerivWithinAt (fun s ↦ (x (φ s)).1)
      (α⁻¹ • autonomousQuadField (ω ^ 2 * (A ^ 2 - modAmplitude B C ^ 2)) (x τ)).1 I t :=
    hx_comp.fst
  have hv_d0 : HasDerivWithinAt (fun s ↦ (x (φ s)).2)
      (α⁻¹ • autonomousQuadField (ω ^ 2 * (A ^ 2 - modAmplitude B C ^ 2)) (x τ)).2 I t :=
    hx_comp.snd
  have hu_d : HasDerivWithinAt (fun s ↦ (x (φ s)).1) (α⁻¹ * (x τ).2) I t :=
    hu_d0.congr_deriv (by simp [autonomousQuadField_apply, smul_eq_mul])
  have hv_d : HasDerivWithinAt (fun s ↦ (x (φ s)).2)
      (α⁻¹ * (-(ω ^ 2 * (A ^ 2 - modAmplitude B C ^ 2)) * (x τ).1 - (x τ).1 ^ 2)) I t :=
    hv_d0.congr_deriv (by simp [autonomousQuadField_apply, smul_eq_mul])
  have hs_d := (hasDerivAt_sqrt_quadEnvelope hα_pos).hasDerivWithinAt (s := I)
  have hα2_d : HasDerivWithinAt (deriv (quadEnvelope ω A B C))
      (deriv (deriv (quadEnvelope ω A B C)) t) I t := by
    rw [deriv_deriv_quadEnvelope]; exact (hasDerivAt_deriv_quadEnvelope ω A B C t).hasDerivWithinAt
  refine ⟨?_, ?_⟩
  · refine (hs_d.fun_mul hu_d).congr_deriv ?_
    simp only [zp, invCourantState_apply]
    change deriv (quadEnvelope ω A B C) t / (2 * Real.sqrt α) * (x τ).1 +
        Real.sqrt α * (α⁻¹ * (x τ).2) =
      ((x τ).2 + deriv (quadEnvelope ω A B C) t / 2 * (x τ).1) / Real.sqrt α
    field_simp [hs_ne, hα_pos.ne']
    rw [mul_assoc, hs_sq]; ring
  · have hnum_d := hv_d.fun_add ((hα2_d.div_const 2).fun_mul hu_d)
    refine (hnum_d.div hs_d hs_ne).congr_deriv ?_
    have herm := quadEnvelope_ermakov_identity ω A B C t
    have hpow : α ^ 2 * Real.sqrt α * quadCoupling ω A B C t = 1 := by
      have h1 : α * quadCoupling ω A B C t * Real.sqrt α ^ 3 = 1 := by
        rw [quadEnvelope_mul_quadCoupling hα_pos, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast (α ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hα_pos.le,
          ← Real.rpow_add hα_pos]
        norm_num
      have h3 : Real.sqrt α ^ 3 = Real.sqrt α * α := by
        rw [show Real.sqrt α ^ 3 = Real.sqrt α * Real.sqrt α ^ 2 by ring, hs_sq]
      rw [h3] at h1
      linarith [show α * quadCoupling ω A B C t * (Real.sqrt α * α) =
        α ^ 2 * Real.sqrt α * quadCoupling ω A B C t by ring]
    have hpow' : quadCoupling ω A B C t = (α ^ 2 * Real.sqrt α)⁻¹ :=
      eq_inv_of_mul_eq_one_right hpow
    simp only [zp, invCourantState_apply]
    rw [sq_modAmplitude, hpow']
    change ((α⁻¹ * (-(ω ^ 2 * (A ^ 2 - (B ^ 2 + C ^ 2))) * (x τ).1 - (x τ).1 ^ 2) +
        (deriv (deriv (quadEnvelope ω A B C)) t / 2 * (x τ).1 +
          deriv (quadEnvelope ω A B C) t / 2 * (α⁻¹ * (x τ).2))) * Real.sqrt α -
        ((x τ).2 + deriv (quadEnvelope ω A B C) t / 2 * (x τ).1) *
          (deriv (quadEnvelope ω A B C) t / (2 * Real.sqrt α))) / Real.sqrt α ^ 2 =
      -ω ^ 2 * (Real.sqrt α * (x τ).1) - (α ^ 2 * Real.sqrt α)⁻¹ * (Real.sqrt α * (x τ).1) ^ 2
    have hdd : α * deriv (deriv (quadEnvelope ω A B C)) t =
        2 * ω ^ 2 * (A ^ 2 - (B ^ 2 + C ^ 2)) +
          (1 / 2 : ℝ) * deriv (quadEnvelope ω A B C) t ^ 2 - 2 * ω ^ 2 * α ^ 2 := by
      linarith
    field_simp [hs_ne, hα_pos.ne']
    ring_nf
    rw [show Real.sqrt α ^ 4 = (Real.sqrt α ^ 2) ^ 2 by ring]
    simp only [hs_sq]
    linear_combination 2 * α ^ 2 * (x τ).1 * hdd

/-- Forward Courant–Snyder reduction on `[t_0, T)`: any solution `(z, p)` on `[t_0, T)` maps via
`courantTime` to a solution of `autonomousQuadField K` on `[0, courantPhase ω A B C t₀ T)`. -/
theorem IsForwardQuadOscillatorSolOn.to_autonomous {ω A B C t₀ T z₀ p₀ : ℝ} {z p : ℝ → ℝ}
    (hA : modAmplitude B C < A) (hsol : IsForwardQuadOscillatorSolOn ω A B C t₀ T z₀ p₀ z p) :
    ODE.IsForwardODESolIco (autonomousQuadField (ω ^ 2 * (A ^ 2 - modAmplitude B C ^ 2))) Set.univ
      (courantState ω A B C t₀ z₀ p₀) (courantPhase ω A B C t₀ T)
      (fun τ ↦ courantState ω A B C (courantTime ω A B C t₀ τ)
        (z (courantTime ω A B C t₀ τ)) (p (courantTime ω A B C t₀ τ))) := by
  rcases hsol with ⟨hT, hz0, hp0, hz, hp⟩
  set φ := courantPhase ω A B C t₀
  set ψ := courantTime ω A B C t₀
  have hS_pos : 0 < φ T := (courantPhase_self ω A B C t₀) ▸ strictMono_courantPhase hA t₀ hT
  have hmaps : Set.MapsTo ψ (Set.Ico 0 (φ T)) (Set.Ico t₀ T) := fun τ ⟨h0, hlt⟩ ↦
    ⟨(courantTime_zero hA t₀) ▸ (strictMono_courantTime hA t₀).monotone h0,
      (courantTime_courantPhase hA t₀ T) ▸ strictMono_courantTime hA t₀ hlt⟩
  rw [ODE.isForwardODESolIco_iff]
  refine ⟨hS_pos, ?_, fun _ _ ↦ trivial, fun τ hτ ↦ ?_⟩
  · dsimp only [ψ]; rw [courantTime_zero hA t₀, hz0, hp0]
  have hd_t := hasDerivWithinAt_courantState_time hA (hz (ψ τ) (hmaps hτ)) (hp (ψ τ) (hmaps hτ))
  have hψ_d : HasDerivWithinAt ψ (quadEnvelope ω A B C (ψ τ)) (Set.Ico 0 (φ T)) τ :=
    (hasDerivAt_courantTime hA t₀ τ).hasDerivWithinAt
  have hcomp := hd_t.scomp τ hψ_d hmaps
  have hα_ne : quadEnvelope ω A B C (ψ τ) ≠ 0 := (quadEnvelope_pos hA (ψ τ)).ne'
  simpa only [Function.comp_def, smul_smul, mul_inv_cancel₀ hα_ne, one_smul] using hcomp

/-- Inverse Courant–Snyder lift on `[0, S)`: any solution `x` of `autonomousQuadField K` on `[0, S)`
starting at `courantState ω A B C t₀ z₀ p₀` lifts to `IsForwardQuadOscillatorSolOn` on
`[t_0, courantTime ω A B C t₀ S)`. -/
theorem isForwardQuadOscillatorSolOn_of_autonomous {ω A B C t₀ S z₀ p₀ : ℝ} {x : ℝ → ℝ × ℝ}
    (hA : modAmplitude B C < A)
    (hx : ODE.IsForwardODESolIco (autonomousQuadField (ω ^ 2 * (A ^ 2 - modAmplitude B C ^ 2)))
      Set.univ (courantState ω A B C t₀ z₀ p₀) S x) :
    let zp := fun t ↦ invCourantState ω A B C t (x (courantPhase ω A B C t₀ t))
    IsForwardQuadOscillatorSolOn ω A B C t₀ (courantTime ω A B C t₀ S) z₀ p₀
      (fun t ↦ (zp t).1) (fun t ↦ (zp t).2) := by
  intro zp
  rw [ODE.isForwardODESolIco_iff] at hx
  rcases hx with ⟨hS_pos, hx0, _, hx_d⟩
  set φ := courantPhase ω A B C t₀
  set ψ := courantTime ω A B C t₀
  have hT : t₀ < ψ S := (courantTime_zero hA t₀) ▸ strictMono_courantTime hA t₀ hS_pos
  have hmaps : Set.MapsTo φ (Set.Ico t₀ (ψ S)) (Set.Ico 0 S) := fun t ⟨ht0, hlt⟩ ↦
    ⟨(courantPhase_self ω A B C t₀) ▸ (strictMono_courantPhase hA t₀).monotone ht0,
      (courantPhase_courantTime hA t₀ S) ▸ strictMono_courantPhase hA t₀ hlt⟩
  have hinit : zp t₀ = (z₀, p₀) := by
    dsimp only [zp, φ]
    rw [courantPhase_self, hx0, invCourantState_courantState hA]
  refine ⟨hT, congrArg Prod.fst hinit, congrArg Prod.snd hinit,
    fun t ht ↦ (hasDerivWithinAt_invCourantState_time hA hmaps (hx_d (φ t) (hmaps ht))).1,
    fun t ht ↦ (hasDerivWithinAt_invCourantState_time hA hmaps (hx_d (φ t) (hmaps ht))).2⟩

/-- Forward-ray Courant–Snyder reduction on `[t_0, ∞)` to `[0, ∞)`. -/
theorem IsGlobalForwardQuadOscillatorSol.to_autonomous {ω A B C t₀ z₀ p₀ : ℝ} {z p : ℝ → ℝ}
    (hA : modAmplitude B C < A) (hsol : IsGlobalForwardQuadOscillatorSol ω A B C t₀ z₀ p₀ z p) :
    ODE.IsGlobalForwardODESol (autonomousQuadField (ω ^ 2 * (A ^ 2 - modAmplitude B C ^ 2)))
      Set.univ (courantState ω A B C t₀ z₀ p₀)
      (fun τ ↦ courantState ω A B C (courantTime ω A B C t₀ τ)
        (z (courantTime ω A B C t₀ τ)) (p (courantTime ω A B C t₀ τ))) := by
  rcases hsol with ⟨hz0, hp0, hz, hp⟩
  set ψ := courantTime ω A B C t₀
  have hmaps : Set.MapsTo ψ (Set.Ici 0) (Set.Ici t₀) := fun τ h0 ↦
    (courantTime_zero hA t₀) ▸ (strictMono_courantTime hA t₀).monotone h0
  rw [ODE.isGlobalForwardODESol_iff]
  refine ⟨?_, fun _ _ ↦ trivial, fun τ hτ ↦ ?_⟩
  · dsimp only [ψ]; rw [courantTime_zero hA t₀, hz0, hp0]
  have hd_t := hasDerivWithinAt_courantState_time hA (hz (ψ τ) (hmaps hτ)) (hp (ψ τ) (hmaps hτ))
  have hψ_d : HasDerivWithinAt ψ (quadEnvelope ω A B C (ψ τ)) (Set.Ici 0) τ :=
    (hasDerivAt_courantTime hA t₀ τ).hasDerivWithinAt
  have hcomp := hd_t.scomp τ hψ_d hmaps
  have hα_ne : quadEnvelope ω A B C (ψ τ) ≠ 0 := (quadEnvelope_pos hA (ψ τ)).ne'
  simpa only [Function.comp_def, smul_smul, mul_inv_cancel₀ hα_ne, one_smul] using hcomp

/-- Inverse Courant–Snyder lift on `[0, ∞)` to `[t_0, ∞)`. -/
theorem isGlobalForwardQuadOscillatorSol_of_autonomous {ω A B C t₀ z₀ p₀ : ℝ} {x : ℝ → ℝ × ℝ}
    (hA : modAmplitude B C < A)
    (hx : ODE.IsGlobalForwardODESol (autonomousQuadField (ω ^ 2 * (A ^ 2 - modAmplitude B C ^ 2)))
      Set.univ (courantState ω A B C t₀ z₀ p₀) x) :
    let zp := fun t ↦ invCourantState ω A B C t (x (courantPhase ω A B C t₀ t))
    IsGlobalForwardQuadOscillatorSol ω A B C t₀ z₀ p₀ (fun t ↦ (zp t).1) (fun t ↦ (zp t).2) := by
  intro zp
  rw [ODE.isGlobalForwardODESol_iff] at hx
  rcases hx with ⟨hx0, _, hx_d⟩
  set φ := courantPhase ω A B C t₀
  have hmaps : Set.MapsTo φ (Set.Ici t₀) (Set.Ici 0) := fun t ht0 ↦
    (courantPhase_self ω A B C t₀) ▸ (strictMono_courantPhase hA t₀).monotone ht0
  have hinit : zp t₀ = (z₀, p₀) := by
    dsimp only [zp, φ]
    rw [courantPhase_self, hx0, invCourantState_courantState hA]
  refine ⟨congrArg Prod.fst hinit, congrArg Prod.snd hinit,
    fun t ht ↦ (hasDerivWithinAt_invCourantState_time hA hmaps (hx_d (φ t) (hmaps ht))).1,
    fun t ht ↦ (hasDerivWithinAt_invCourantState_time hA hmaps (hx_d (φ t) (hmaps ht))).2⟩

/-- Lift of a global two-sided autonomous solution `x : ℝ → ℝ × ℝ` to `IsGlobalQuadOscillatorSol`
on `ℝ`, together with explicit formula for `deriv z`. -/
theorem isGlobalQuadOscillatorSol_of_autonomous {ω A B C t₀ z₀ p₀ : ℝ} {x : ℝ → ℝ × ℝ}
    (hA : modAmplitude B C < A)
    (hx0 : x 0 = courantState ω A B C t₀ z₀ p₀)
    (hx : ∀ τ : ℝ,
      HasDerivAt x (autonomousQuadField (ω ^ 2 * (A ^ 2 - modAmplitude B C ^ 2)) (x τ)) τ) :
    let zp := fun t ↦ invCourantState ω A B C t (x (courantPhase ω A B C t₀ t))
    IsGlobalQuadOscillatorSol ω A B C t₀ z₀ p₀ (fun t ↦ (zp t).1) ∧
      ∀ t : ℝ, deriv (fun s ↦ (zp s).1) t = (zp t).2 := by
  intro zp
  have hmaps : Set.MapsTo (courantPhase ω A B C t₀) Set.univ Set.univ := fun _ _ ↦ trivial
  have hzp_d : ∀ t : ℝ, HasDerivAt (fun s ↦ (zp s).1) (zp t).2 t ∧
      HasDerivAt (fun s ↦ (zp s).2)
        (-ω ^ 2 * (zp t).1 - quadCoupling ω A B C t * (zp t).1 ^ 2) t := fun t ↦ by
    have hw := hasDerivWithinAt_invCourantState_time hA hmaps
      ((hx (courantPhase ω A B C t₀ t)).hasDerivWithinAt)
    exact ⟨hasDerivWithinAt_univ.mp hw.1, hasDerivWithinAt_univ.mp hw.2⟩
  have hderiv_eq : deriv (fun s ↦ (zp s).1) = fun s ↦ (zp s).2 :=
    funext fun t ↦ (hzp_d t).1.deriv
  have hinit : zp t₀ = (z₀, p₀) := by
    simp only [zp, courantPhase_self, hx0, invCourantState_courantState hA]
  refine ⟨⟨fun t ↦ (hzp_d t).1.differentiableAt, ?_, congrArg Prod.fst hinit, ?_, fun t ↦ ?_⟩,
    fun t ↦ congrFun hderiv_eq t⟩
  · rw [hderiv_eq]; exact fun t ↦ (hzp_d t).2.differentiableAt
  · rw [hderiv_eq]; exact congrArg Prod.snd hinit
  · rw [hderiv_eq, (hzp_d t).2.deriv]; ring

/-- Uniqueness of forward solutions on `[t_0, T)` when `R < A`. -/
theorem IsForwardQuadOscillatorSolOn.eqOn {ω A B C t₀ T z₀ p₀ : ℝ} {z₁ p₁ z₂ p₂ : ℝ → ℝ}
    (hA : modAmplitude B C < A)
    (h₁ : IsForwardQuadOscillatorSolOn ω A B C t₀ T z₀ p₀ z₁ p₁)
    (h₂ : IsForwardQuadOscillatorSolOn ω A B C t₀ T z₀ p₀ z₂ p₂) :
    Set.EqOn z₁ z₂ (Set.Ico t₀ T) ∧ Set.EqOn p₁ p₂ (Set.Ico t₀ T) := by
  have heq := ODE.eqOn_Ico_of_locallyLipschitzOn
    (locallyLipschitzOn_autonomousQuadField _) (h₁.to_autonomous hA) (h₂.to_autonomous hA)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hτ : courantPhase ω A B C t₀ t ∈ Set.Ico 0 (courantPhase ω A B C t₀ T) :=
      ⟨(courantPhase_self ω A B C t₀) ▸ (strictMono_courantPhase hA t₀).monotone ht.1,
        strictMono_courantPhase hA t₀ ht.2⟩
    have hpt := heq hτ
    simp only [courantTime_courantPhase hA] at hpt
    have hinv := congrArg (invCourantState ω A B C t) hpt
    rw [invCourantState_courantState hA, invCourantState_courantState hA] at hinv
    exact congrArg Prod.fst hinv
  · have hτ : courantPhase ω A B C t₀ t ∈ Set.Ico 0 (courantPhase ω A B C t₀ T) :=
      ⟨(courantPhase_self ω A B C t₀) ▸ (strictMono_courantPhase hA t₀).monotone ht.1,
        strictMono_courantPhase hA t₀ ht.2⟩
    have hpt := heq hτ
    simp only [courantTime_courantPhase hA] at hpt
    have hinv := congrArg (invCourantState ω A B C t) hpt
    rw [invCourantState_courantState hA, invCourantState_courantState hA] at hinv
    exact congrArg Prod.snd hinv

/-- Uniqueness of forward-ray solutions on `[t_0, ∞)` when `R < A`. -/
theorem IsGlobalForwardQuadOscillatorSol.eqOn {ω A B C t₀ z₀ p₀ : ℝ} {z₁ p₁ z₂ p₂ : ℝ → ℝ}
    (hA : modAmplitude B C < A)
    (h₁ : IsGlobalForwardQuadOscillatorSol ω A B C t₀ z₀ p₀ z₁ p₁)
    (h₂ : IsGlobalForwardQuadOscillatorSol ω A B C t₀ z₀ p₀ z₂ p₂) :
    Set.EqOn z₁ z₂ (Set.Ici t₀) ∧ Set.EqOn p₁ p₂ (Set.Ici t₀) := by
  have heq := ODE.eqOn_Ici_of_locallyLipschitzOn
    (locallyLipschitzOn_autonomousQuadField _) (h₁.to_autonomous hA) (h₂.to_autonomous hA)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hτ : courantPhase ω A B C t₀ t ∈ Set.Ici 0 :=
      (courantPhase_self ω A B C t₀) ▸ (strictMono_courantPhase hA t₀).monotone ht
    have hpt := heq hτ
    simp only [courantTime_courantPhase hA] at hpt
    have hinv := congrArg (invCourantState ω A B C t) hpt
    rw [invCourantState_courantState hA, invCourantState_courantState hA] at hinv
    exact congrArg Prod.fst hinv
  · have hτ : courantPhase ω A B C t₀ t ∈ Set.Ici 0 :=
      (courantPhase_self ω A B C t₀) ▸ (strictMono_courantPhase hA t₀).monotone ht
    have hpt := heq hτ
    simp only [courantTime_courantPhase hA] at hpt
    have hinv := congrArg (invCourantState ω A B C t) hpt
    rw [invCourantState_courantState hA, invCourantState_courantState hA] at hinv
    exact congrArg Prod.snd hinv

/-- Uniqueness of global two-sided `C²` solutions on `ℝ` when `R < A`. -/
theorem IsGlobalQuadOscillatorSol.eq {ω A B C t₀ z₀ p₀ : ℝ} {z₁ z₂ : ℝ → ℝ}
    (hA : modAmplitude B C < A)
    (h₁ : IsGlobalQuadOscillatorSol ω A B C t₀ z₀ p₀ z₁)
    (h₂ : IsGlobalQuadOscillatorSol ω A B C t₀ z₀ p₀ z₂) : z₁ = z₂ := by
  let K := ω ^ 2 * (A ^ 2 - modAmplitude B C ^ 2)
  let ψ := courantTime ω A B C t₀
  let x₁ := fun τ ↦ courantState ω A B C (ψ τ) (z₁ (ψ τ)) (deriv z₁ (ψ τ))
  let x₂ := fun τ ↦ courantState ω A B C (ψ τ) (z₂ (ψ τ)) (deriv z₂ (ψ τ))
  have hx_deriv : ∀ {z : ℝ → ℝ}, IsGlobalQuadOscillatorSol ω A B C t₀ z₀ p₀ z →
      ∀ τ : ℝ, HasDerivAt (fun s ↦ courantState ω A B C (ψ s) (z (ψ s)) (deriv z (ψ s)))
        (autonomousQuadField K (courantState ω A B C (ψ τ) (z (ψ τ)) (deriv z (ψ τ)))) τ := by
    intro z ⟨hdz, hdz', _, _, hode⟩ τ
    have hdd : deriv (deriv z) (ψ τ) =
        -ω ^ 2 * z (ψ τ) - quadCoupling ω A B C (ψ τ) * z (ψ τ) ^ 2 := by linarith [hode (ψ τ)]
    have hd_t := hasDerivWithinAt_courantState_time hA (I := Set.univ)
      (hdz (ψ τ)).hasDerivAt.hasDerivWithinAt
      (hdd ▸ (hdz' (ψ τ)).hasDerivAt).hasDerivWithinAt
    have hψ_d : HasDerivAt ψ (quadEnvelope ω A B C (ψ τ)) τ := hasDerivAt_courantTime hA t₀ τ
    have hcomp := (hasDerivWithinAt_univ.mp hd_t).scomp τ hψ_d
    have hα_ne : quadEnvelope ω A B C (ψ τ) ≠ 0 := (quadEnvelope_pos hA (ψ τ)).ne'
    simpa only [Function.comp_def, smul_smul, mul_inv_cancel₀ hα_ne, one_smul] using hcomp
  have heq_pos := ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_autonomousQuadField K)
    (h₁.to_isGlobalForward.to_autonomous hA) (h₂.to_isGlobalForward.to_autonomous hA)
  have hneg_sol : ∀ {x : ℝ → ℝ × ℝ}, x 0 = courantState ω A B C t₀ z₀ p₀ →
      (∀ τ : ℝ, HasDerivAt x (autonomousQuadField K (x τ)) τ) →
      ODE.IsGlobalForwardODESol (fun y ↦ -autonomousQuadField K y) Set.univ
        (courantState ω A B C t₀ z₀ p₀) (fun τ ↦ x (-τ)) := by
    intro x hx0 hxd
    rw [ODE.isGlobalForwardODESol_iff]
    refine ⟨by simpa using hx0, fun _ _ ↦ trivial, fun τ _ ↦ ?_⟩
    have hcomp : HasDerivAt (fun s ↦ x (-s)) (-autonomousQuadField K (x (-τ))) τ :=
      (HasDerivAt.scomp τ (hxd (-τ)) (hasDerivAt_id' τ).neg).congr_deriv
        (Prod.ext (by simp [autonomousQuadField_apply]) (by simp [autonomousQuadField_apply]))
    exact hcomp.hasDerivWithinAt
  have heq_neg := ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_neg_autonomousQuadField K)
    (hneg_sol (by dsimp only [x₁, ψ]; rw [courantTime_zero hA t₀, h₁.2.2.1, h₁.2.2.2.1])
      (hx_deriv h₁))
    (hneg_sol (by dsimp only [x₂, ψ]; rw [courantTime_zero hA t₀, h₂.2.2.1, h₂.2.2.2.1])
      (hx_deriv h₂))
  funext t
  set τ := courantPhase ω A B C t₀ t
  have hx_eq : x₁ τ = x₂ τ := by
    rcases le_total 0 τ with h0 | h0
    · exact heq_pos h0
    · have hneg := heq_neg (neg_nonneg.mpr h0)
      simpa only [neg_neg] using hneg
  simp only [x₁, x₂, ψ, τ, courantTime_courantPhase hA] at hx_eq
  have hinv := congrArg (invCourantState ω A B C t) hx_eq
  rw [invCourantState_courantState hA, invCourantState_courantState hA] at hinv
  exact congrArg Prod.fst hinv

/-! ### 3. Subcritical Global Existence, Uniform Boundedness, and Boundary Orbits -/

private lemma stroboscopicCubic_nonneg_of_sad_le {ω A R z : ℝ} (hω : 0 < ω) (hR : 0 ≤ R)
    (hRA : R < A) (hsad : saddleAmplitude ω A R ≤ z) : 0 ≤ stroboscopicCubic ω A R z := by
  have hAR : 0 < A + R := by linarith
  rw [stroboscopicCubic_eq_mul_sq hAR]
  have hc : 0 ≤ (2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ)) * z ^ 2 := by
    positivity [Real.rpow_pos_of_pos hAR (-(3 / 2 : ℝ))]
  exact mul_nonneg hc (by linarith [saddleAmplitude_neg hω hR hRA])

private lemma autonomousQuadEnergy_eq_stroboscopicCubic_sqrt {ω A R : ℝ}
    (hAR : 0 < A + R) (x : ℝ × ℝ) :
    autonomousQuadEnergy (ω ^ 2 * (A ^ 2 - R ^ 2)) x =
      x.2 ^ 2 + stroboscopicCubic ω A R (Real.sqrt (A + R) * x.1) := by
  rw [autonomousQuadEnergy_apply, stroboscopicCubic_sqrt_mul hAR]; ring

/-- Subcritical compact trapping and global existence for the autonomous planar field `u' = v`,
`v' = -K u - u^2`. -/
theorem exists_global_autonomous_of_subcritical {ω A R E₀ : ℝ} {x₀ : ℝ × ℝ}
    (hω : 0 < ω) (hR : 0 ≤ R) (hRA : R < A)
    (hE₀ : E₀ = autonomousQuadEnergy (ω ^ 2 * (A ^ 2 - R ^ 2)) x₀)
    (hE_lt : E₀ < criticalIntegral ω A R)
    (hsad : saddleAmplitude ω A R ≤ Real.sqrt (A + R) * x₀.1) :
    ∃ x : ℝ → ℝ × ℝ, x 0 = x₀ ∧
      (∀ τ : ℝ, HasDerivAt x (autonomousQuadField (ω ^ 2 * (A ^ 2 - R ^ 2)) (x τ)) τ) ∧
      ∃ z_left z_right : ℝ,
        saddleAmplitude ω A R < z_left ∧ z_left ≤ 0 ∧
        0 ≤ z_right ∧ z_right < criticalAmplitude ω A R ∧
        stroboscopicCubic ω A R z_left = E₀ ∧ stroboscopicCubic ω A R z_right = E₀ ∧
        (∀ τ : ℝ, Real.sqrt (A + R) * (x τ).1 ∈ Set.Icc z_left z_right) ∧
        (∀ τ : ℝ, |(x τ).2| ≤ Real.sqrt E₀) := by
  have hAR : 0 < A + R := by linarith
  set K := ω ^ 2 * (A ^ 2 - R ^ 2)
  have hE_nonneg : 0 ≤ E₀ := by
    rw [hE₀, autonomousQuadEnergy_eq_stroboscopicCubic_sqrt hAR]
    exact add_nonneg (sq_nonneg _) (stroboscopicCubic_nonneg_of_sad_le hω hR hRA hsad)
  obtain ⟨z_left, z_right, hzl_gt, hzl_le0, hzr_ge0, hzr_lt, hzl_eq, hzr_eq, hcomp_eq, _,
      _⟩ := exists_compact_well_of_lt_criticalIntegral hω hR hRA hE_nonneg hE_lt
  have hs_pos : 0 < Real.sqrt (A + R) := Real.sqrt_pos.mpr hAR
  let u_min := z_left / Real.sqrt (A + R)
  let u_max := z_right / Real.sqrt (A + R)
  let V_max := Real.sqrt E₀
  let Cbox : Set (ℝ × ℝ) := Set.Icc u_min u_max ×ˢ Set.Icc (-V_max) V_max
  have hC_comp : IsCompact Cbox := isCompact_Icc.prod isCompact_Icc
  have hconf : ∀ {y : ℝ → ℝ × ℝ} {S : Set ℝ}, Convex ℝ S → (0 : ℝ) ∈ S → y 0 = x₀ →
      (∀ τ ∈ S, autonomousQuadEnergy K (y τ) = autonomousQuadEnergy K (y 0)) →
      ContinuousOn y S →
      ∀ τ ∈ S, Real.sqrt (A + R) * (y τ).1 ∈ Set.Icc z_left z_right ∧ |(y τ).2| ≤ V_max := by
    intro y S hS h0S hy0 hE_const hy_cont τ hτ
    have hV_le : ∀ s ∈ S, stroboscopicCubic ω A R (Real.sqrt (A + R) * (y s).1) ≤ E₀ := by
      intro s hs
      have hEs := hE_const s hs
      rw [hy0, ← hE₀] at hEs
      rw [autonomousQuadEnergy_eq_stroboscopicCubic_sqrt hAR] at hEs
      linarith [sq_nonneg (y s).2]
    have hconn : IsConnected (S) := ⟨⟨0, h0S⟩, hS.isPreconnected⟩
    have hcont_z : ContinuousOn (fun s ↦ Real.sqrt (A + R) * (y s).1) S :=
      continuous_const.continuousOn.mul (continuous_fst.comp_continuousOn hy_cont)
    have himg_in_adm : (fun s ↦ Real.sqrt (A + R) * (y s).1) '' S ⊆
        {z : ℝ | stroboscopicCubic ω A R z ≤ E₀} := by
      rintro _ ⟨s, hs, rfl⟩; exact hV_le s hs
    have hx₀_mem : Real.sqrt (A + R) * (y 0).1 ∈ Set.Icc z_left z_right := by
      have hx₀_Ioo := mem_Ioo_of_stroboscopicCubic_le_on hR hRA hE_lt hS.isPreconnected hcont_z
        hV_le h0S (by simpa [hy0] using hsad) 0 h0S
      have hV0 := hV_le 0 h0S
      rw [hy0] at hV0 hx₀_Ioo ⊢
      by_cases h0 : Real.sqrt (A + R) * x₀.1 ≤ 0
      · refine ⟨?_, h0.trans hzr_ge0⟩
        by_contra hlt; push Not at hlt
        have hgt := strictAntiOn_stroboscopicCubic_Icc hR hRA
          ⟨hx₀_Ioo.1.le, h0⟩ ⟨hzl_gt.le, hzl_le0⟩ hlt
        linarith [hzl_eq]
      · push Not at h0
        refine ⟨hzl_le0.trans h0.le, ?_⟩
        by_contra hgt; push Not at hgt
        have hgt' := strictMonoOn_stroboscopicCubic_Ici hω hR hRA
          hzr_ge0 (hzr_ge0.trans hgt.le) hgt
        linarith [hzr_eq]
    have h0_mem_comp : Real.sqrt (A + R) * (y 0).1 ∈
        connectedComponentIn {z : ℝ | stroboscopicCubic ω A R z ≤ E₀} 0 := by
      rw [hcomp_eq]; exact hx₀_mem
    have hsub_comp : (fun s ↦ Real.sqrt (A + R) * (y s).1) '' S ⊆
        connectedComponentIn {z : ℝ | stroboscopicCubic ω A R z ≤ E₀} 0 :=
      (hS.isPreconnected.image _ hcont_z).subset_connectedComponentIn ⟨0, h0S, rfl⟩ himg_in_adm
        |>.trans_eq (connectedComponentIn_eq h0_mem_comp).symm
    have hz_mem : Real.sqrt (A + R) * (y τ).1 ∈ Set.Icc z_left z_right := by
      rw [← hcomp_eq]; exact hsub_comp ⟨τ, hτ, rfl⟩
    have hv_sq : (y τ).2 ^ 2 ≤ E₀ := by
      have hEs := hE_const τ hτ
      rw [hy0, ← hE₀, autonomousQuadEnergy_eq_stroboscopicCubic_sqrt hAR] at hEs
      linarith [stroboscopicCubic_nonneg_of_sad_le hω hR hRA (hzl_gt.le.trans hz_mem.1)]
    have hv_abs : |(y τ).2| ≤ V_max := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hv_sq
    exact ⟨hz_mem, hv_abs⟩
  have hmem_box : ∀ {y : ℝ → ℝ × ℝ} {S : Set ℝ}, Convex ℝ S → (0 : ℝ) ∈ S → y 0 = x₀ →
      (∀ τ ∈ S, autonomousQuadEnergy K (y τ) = autonomousQuadEnergy K (y 0)) →
      ContinuousOn y S → ∀ τ ∈ S, y τ ∈ Cbox := by
    intro y S hS h0S hy0 hEc hyc τ hτ
    obtain ⟨hz, hv⟩ := hconf hS h0S hy0 hEc hyc τ hτ
    refine ⟨⟨(div_le_iff₀ hs_pos).mpr (by linarith [hz.1]),
      (le_div_iff₀ hs_pos).mpr (by linarith [hz.2])⟩, abs_le.mp hv⟩
  have hx₀_in_box : x₀ ∈ Cbox := by
    have := hconf (convex_singleton (0 : ℝ)) (Set.mem_singleton (0 : ℝ)) rfl (fun _ _ ↦ rfl)
      continuousOn_const 0 (Set.mem_singleton 0)
    refine ⟨⟨(div_le_iff₀ hs_pos).mpr (by linarith [this.1.1]),
      (le_div_iff₀ hs_pos).mpr (by linarith [this.1.2])⟩, abs_le.mp this.2⟩
  obtain ⟨xf, hxf_sol, _, _⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
    (locallyLipschitzOn_autonomousQuadField K) hC_comp (Set.subset_univ Cbox) hx₀_in_box
    fun T hT y hy τ hτ ↦ hmem_box (convex_Icc 0 T) ⟨le_rfl, hT⟩ hy.apply_zero
      (fun s hs ↦ autonomousQuadEnergy_eq_on_convex (convex_Icc 0 T)
        (fun r hr ↦ hy.hasDerivWithinAt hr) hs ⟨le_rfl, hT⟩)
      hy.continuousOn τ hτ
  obtain ⟨xb, hxb_sol, _, _⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
    (locallyLipschitzOn_neg_autonomousQuadField K) hC_comp (Set.subset_univ Cbox) hx₀_in_box
    fun T hT y hy τ hτ ↦ hmem_box (convex_Icc 0 T) ⟨le_rfl, hT⟩ hy.apply_zero
      (fun s hs ↦ autonomousQuadEnergy_eq_on_convex_neg (convex_Icc 0 T)
        (fun r hr ↦ hy.hasDerivWithinAt hr) hs ⟨le_rfl, hT⟩)
      hy.continuousOn τ hτ
  let x : ℝ → ℝ × ℝ := fun τ ↦ if 0 ≤ τ then xf τ else xb (-τ)
  have hx0 : x 0 = x₀ := by simp [x, hxf_sol.apply_zero]
  have hx_deriv : ∀ τ : ℝ, HasDerivAt x (autonomousQuadField K (x τ)) τ := by
    intro τ
    rcases lt_trichotomy τ 0 with hneg | rfl | hpos
    · have hev : x =ᶠ[nhds τ] fun s ↦ xb (-s) := by
        filter_upwards [Iio_mem_nhds hneg] with s hs
        simp [x, not_le.mpr hs]
      have hxb_d : HasDerivAt xb (-autonomousQuadField K (xb (-τ))) (-τ) :=
        hxb_sol.hasDerivAt (neg_pos.mpr hneg)
      have hneg_d : HasDerivAt (fun s : ℝ ↦ -s) (-1) τ := (hasDerivAt_id' τ).neg
      have hcomp : HasDerivAt (fun s ↦ xb (-s)) (autonomousQuadField K (xb (-τ))) τ :=
        (HasDerivAt.scomp τ hxb_d hneg_d).congr_deriv (by simp; ring)
      rw [show x τ = xb (-τ) by simp [x, not_le.mpr hneg]]
      exact hcomp.congr_of_eventuallyEq hev
    · have hright : HasDerivWithinAt x (autonomousQuadField K (x 0)) (Set.Ici 0) 0 := by
        have hxf_r := hxf_sol.hasDerivWithinAt (le_rfl : (0 : ℝ) ≤ 0)
        rw [show x 0 = xf 0 by simp [x]]
        exact hxf_r.congr (fun s hs ↦ by simp [x, Set.mem_Ici.mp hs]) (by simp [x])
      have hleft : HasDerivWithinAt x (autonomousQuadField K (x 0)) (Set.Iic 0) 0 := by
        have hxb_r : HasDerivWithinAt xb (-autonomousQuadField K (xb (-0))) (Set.Ici 0) (-0) := by
          simpa using hxb_sol.hasDerivWithinAt (le_rfl : (0 : ℝ) ≤ 0)
        have hmaps : Set.MapsTo (fun s : ℝ ↦ -s) (Set.Iic 0) (Set.Ici 0) :=
          fun s hs ↦ neg_nonneg.mpr hs
        have hneg_d : HasDerivWithinAt (fun s : ℝ ↦ -s) (-1) (Set.Iic 0) 0 :=
          (hasDerivAt_id' (0 : ℝ)).neg.hasDerivWithinAt
        have hcomp :
            HasDerivWithinAt (fun s ↦ xb (-s)) (autonomousQuadField K (xb 0)) (Set.Iic 0) 0 :=
          (HasDerivWithinAt.scomp 0 hxb_r hneg_d hmaps).congr_deriv
            (Prod.ext (by simp [autonomousQuadField_apply])
              (by simp [autonomousQuadField_apply]; ring))
        have heq : Set.EqOn (fun s ↦ xb (-s)) x (Set.Iic 0) := fun s hs ↦ by
          rcases (Set.mem_Iic.mp hs).eq_or_lt with rfl | hlt
          · simp [x, hxb_sol.apply_zero, hxf_sol.apply_zero]
          · simp [x, not_le.mpr hlt]
        exact (hcomp.congr heq.symm
          (by simp [x, hxb_sol.apply_zero, hxf_sol.apply_zero])).congr_deriv
          (by simp [x, hxb_sol.apply_zero, hxf_sol.apply_zero])
      exact hasDerivWithinAt_univ.mp ((Set.Iic_union_Ici (a := (0 : ℝ))) ▸ hleft.union hright)
    · have hev : x =ᶠ[nhds τ] xf := by
        filter_upwards [Ioi_mem_nhds hpos] with s hs
        simp [x, (Set.mem_Ioi.mp hs).le]
      rw [show x τ = xf τ by simp [x, hpos.le]]
      exact (hxf_sol.hasDerivAt hpos).congr_of_eventuallyEq hev
  refine ⟨x, hx0, hx_deriv, z_left, z_right, hzl_gt, hzl_le0, hzr_ge0, hzr_lt, hzl_eq, hzr_eq,
    fun τ ↦ ?_, fun τ ↦ ?_⟩
  · rcases le_total 0 τ with h0 | h0
    · have hmem : xf τ ∈ Cbox := hmem_box (convex_Ici 0) (le_rfl : (0 : ℝ) ≤ 0) hxf_sol.apply_zero
        (fun s hs ↦ autonomousQuadEnergy_eq_on_convex (convex_Ici 0)
          (fun r hr ↦ hxf_sol.hasDerivWithinAt hr) hs (le_rfl : (0 : ℝ) ≤ 0))
        hxf_sol.continuousOn τ h0
      rw [show x τ = xf τ by simp [x, h0]]
      exact ⟨by linarith [(div_le_iff₀ hs_pos).mp hmem.1.1],
        by linarith [(le_div_iff₀ hs_pos).mp hmem.1.2]⟩
    · have hmem : xb (-τ) ∈ Cbox :=
        hmem_box (convex_Ici 0) (le_rfl : (0 : ℝ) ≤ 0) hxb_sol.apply_zero
          (fun s hs ↦ autonomousQuadEnergy_eq_on_convex_neg (convex_Ici 0)
            (fun r hr ↦ hxb_sol.hasDerivWithinAt hr) hs (le_rfl : (0 : ℝ) ≤ 0))
          hxb_sol.continuousOn (-τ) (neg_nonneg.mpr h0)
      rcases h0.eq_or_lt with rfl | hlt
      · rw [show x 0 = x₀ by simp [x, hxf_sol.apply_zero]]
        exact ⟨by linarith [(div_le_iff₀ hs_pos).mp hx₀_in_box.1.1],
          by linarith [(le_div_iff₀ hs_pos).mp hx₀_in_box.1.2]⟩
      · rw [show x τ = xb (-τ) by simp [x, not_le.mpr hlt]]
        exact ⟨by linarith [(div_le_iff₀ hs_pos).mp hmem.1.1],
          by linarith [(le_div_iff₀ hs_pos).mp hmem.1.2]⟩
  · rcases le_total 0 τ with h0 | h0
    · have hmem : xf τ ∈ Cbox := hmem_box (convex_Ici 0) (le_rfl : (0 : ℝ) ≤ 0) hxf_sol.apply_zero
        (fun s hs ↦ autonomousQuadEnergy_eq_on_convex (convex_Ici 0)
          (fun r hr ↦ hxf_sol.hasDerivWithinAt hr) hs (le_rfl : (0 : ℝ) ≤ 0))
        hxf_sol.continuousOn τ h0
      simpa [x, h0] using abs_le.mpr hmem.2
    · have hmem : xb (-τ) ∈ Cbox :=
        hmem_box (convex_Ici 0) (le_rfl : (0 : ℝ) ≤ 0) hxb_sol.apply_zero
          (fun s hs ↦ autonomousQuadEnergy_eq_on_convex_neg (convex_Ici 0)
            (fun r hr ↦ hxb_sol.hasDerivWithinAt hr) hs (le_rfl : (0 : ℝ) ≤ 0))
          hxb_sol.continuousOn (-τ) (neg_nonneg.mpr h0)
      rcases h0.eq_or_lt with rfl | hlt
      · simpa [x, hxf_sol.apply_zero, hxb_sol.apply_zero] using abs_le.mpr hx₀_in_box.2
      · simpa [x, not_le.mpr hlt] using abs_le.mpr hmem.2

end Papers.arxiv_2510_24080


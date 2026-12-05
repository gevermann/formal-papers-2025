module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Ernesto Alvarez, Mariano Rodriguez
   Ricard, "The Krylov-Bogoliuvob-Mitropolsky averaging method for polynomial dynamical
   systems", arXiv:2504.00268, https://arxiv.org/abs/2504.00268. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PeriodicPoincare
public import Papers.arxiv_2504_00268.KBMAveraging
public import Papers.arxiv_2504_00268.PoincareOscillator

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polar-to-Cartesian Periodic Orbit Lifting and Isolation

Lifts $2\pi$-periodic polar trajectories of the perturbed planar oscillator `\eqref{varsigma2}` to
$T$-periodic $C^2$ Cartesian solutions via the strictly monotone time-reparametrization map,
establishes the reverse Cartesian-to-polar projection for isolation and nonexistence of periodic
orbits in an annulus, and proves quantitative period, frequency, and sinusoidal approximation
estimates for `arXiv:2504.00268`.

All proofs use standard Lean axioms only.

## Main declarations

* `Papers.«arxiv-2504.00268».polarTimeMap`: time-reparametrization integral
  $t(\phi) = \int_0^\phi (1 - \Delta(\rho(s)\cos s, -\rho(s)\sin s)\cos s / \rho(s))^{-1}\,ds$.
* `Papers.«arxiv-2504.00268».lift_periodic_polar_to_cartesian`: lifts a $2\pi$-periodic polar
  ODE solution to a $T$-periodic $C^2$ solution of $\varsigma'' + \varsigma = \Delta(\varsigma,
  \varsigma')$ with $\varsigma(0) = 0$ and $\varsigma'(0) > 0$.
* `Papers.«arxiv-2504.00268».strictMono_iterate_fixed_point`: any periodic point of a strictly
  increasing real map is already a fixed point.
* `Papers.«arxiv-2504.00268».cartesian_annulus_continuousOn`: converts polar joint continuity of
  $\Delta$ on $[a, b]$ ($a > 0$) into Cartesian continuity on the annulus.
* `Papers.«arxiv-2504.00268».periodic_cartesian_exists_pos_crossing`: every periodic solution
  staying in $[l, u]$ crosses the positive horizontal axis $\varsigma > 0, \varsigma' = 0$.
* `Papers.«arxiv-2504.00268».cartesian_periodic_to_poincare_fixed`: projects any periodic
  Cartesian solution in the annulus onto a fixed point of the polar Poincaré return map and
  establishes uniqueness up to time translation.
* `Papers.«arxiv-2504.00268».oscillator_period_approx_general`,
  `Papers.«arxiv-2504.00268».oscillator_period_freq_approx_zero_quad`,
  `Papers.«arxiv-2504.00268».oscillator_sinusoidal_approx`: quantitative $O(\varepsilon^2)$
  general period estimate, $O(\varepsilon^3)$ period/frequency theorem when $\mathcal{G}_2 = 0$,
  and $O(\varepsilon)$ sinusoidal waveform approximation.

## Source correspondence

- `Template.tex` (`arXiv:2504.00268`):
  - Section 2 (`\label{varsigma2}`, `\label{3rdLC}`): polar-to-Cartesian lifting, period/frequency
    asymptotics, sinusoidal approximation, and annulus isolation.
-/

public section

open Filter Function intervalIntegral Matrix Metric Real Set Topology
open scoped NNReal

namespace Papers.arxiv_2504_00268

/-! ### 1. Polar Time Reparametrization and Lifting -/

/-- Polar-to-time reparametrization integral
$t(\phi) = \int_0^\phi (1 - \Delta(\rho(s)\cos s, -\rho(s)\sin s)\cos s / \rho(s))^{-1}\,ds$. -/
noncomputable def polarTimeMap (Δ : ℝ → ℝ → ℝ) (ρ : ℝ → ℝ) (φ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..φ, (1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s)⁻¹

theorem polarTimeMap_def (Δ : ℝ → ℝ → ℝ) (ρ : ℝ → ℝ) :
    polarTimeMap Δ ρ = fun φ ↦
      ∫ s in (0 : ℝ)..φ, (1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s)⁻¹ := by
  rfl

@[simp] theorem polarTimeMap_apply (Δ : ℝ → ℝ → ℝ) (ρ : ℝ → ℝ) (φ : ℝ) :
    polarTimeMap Δ ρ φ =
      ∫ s in (0 : ℝ)..φ, (1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s)⁻¹ := by
  rfl

theorem polarTimeMap_zero (Δ : ℝ → ℝ → ℝ) (ρ : ℝ → ℝ) :
    polarTimeMap Δ ρ 0 = 0 := by
  simp [polarTimeMap_apply]

private lemma continuous_polarTimeIntegrand {Δ : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ}
    (hρ_cont : Continuous ρ) (hρ_pos : ∀ s, 0 < ρ s)
    (hΔ_cont : Continuous fun s ↦ Δ (ρ s * cos s) (-ρ s * sin s))
    (hden_ne : ∀ s, 1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s ≠ 0) :
    Continuous fun s ↦ (1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s)⁻¹ :=
  Continuous.inv₀
    (continuous_const.sub ((hΔ_cont.mul continuous_cos).div hρ_cont fun s ↦ (hρ_pos s).ne'))
    hden_ne

/-- Derivative of `polarTimeMap Δ ρ` when the polar angular denominator is continuous and bounded
away from zero. -/
theorem hasDerivAt_polarTimeMap {Δ : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ}
    (hρ_cont : Continuous ρ) (hρ_pos : ∀ s, 0 < ρ s)
    (hΔ_cont : Continuous fun s ↦ Δ (ρ s * cos s) (-ρ s * sin s))
    (hden_ne : ∀ s, 1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s ≠ 0) (φ : ℝ) :
    HasDerivAt (polarTimeMap Δ ρ)
      (1 - Δ (ρ φ * cos φ) (-ρ φ * sin φ) * cos φ / ρ φ)⁻¹ φ :=
  have hcont := continuous_polarTimeIntegrand hρ_cont hρ_pos hΔ_cont hden_ne
  intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 φ)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

/-- Shift periodicity `polarTimeMap Δ ρ (φ + 2π) = polarTimeMap Δ ρ φ + polarTimeMap Δ ρ (2π)`
for a `2π`-periodic radius profile `ρ`. -/
theorem polarTimeMap_add_two_pi {Δ : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ}
    (hρ_per : Function.Periodic ρ (2 * π))
    (hρ_cont : Continuous ρ) (hρ_pos : ∀ s, 0 < ρ s)
    (hΔ_cont : Continuous fun s ↦ Δ (ρ s * cos s) (-ρ s * sin s))
    (hden_ne : ∀ s, 1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s ≠ 0) (φ : ℝ) :
    polarTimeMap Δ ρ (φ + 2 * π) = polarTimeMap Δ ρ φ + polarTimeMap Δ ρ (2 * π) := by
  let f : ℝ → ℝ := fun s ↦ (1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s)⁻¹
  have hf_cont : Continuous f := continuous_polarTimeIntegrand hρ_cont hρ_pos hΔ_cont hden_ne
  have hf_per : Function.Periodic f (2 * π) := fun s ↦ by
    dsimp only [f]; rw [hρ_per s, cos_add_two_pi, sin_add_two_pi]
  have hsplit : ∫ s in (0 : ℝ)..(φ + 2 * π), f s =
      (∫ s in (0 : ℝ)..φ, f s) + ∫ s in φ..(φ + 2 * π), f s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 φ) (hf_cont.intervalIntegrable φ (φ + 2 * π))).symm
  have hper_int : ∫ s in φ..(φ + 2 * π), f s = ∫ s in (0 : ℝ)..(2 * π), f s := by
    simpa only [zero_add] using hf_per.intervalIntegral_add_eq φ 0
  simpa only [polarTimeMap_apply, f] using hsplit.trans (by rw [hper_int])

/-- Strict monotonicity, derivative bounds, and surjectivity of `polarTimeMap Δ ρ` when the polar
angular denominator lies in `[1/2, 3/2]`. -/
theorem polarTimeMap_strictMono_surjective {Δ : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ}
    (hρ_cont : Continuous ρ) (hρ_pos : ∀ s, 0 < ρ s)
    (hΔ_cont : Continuous fun s ↦ Δ (ρ s * cos s) (-ρ s * sin s))
    (hden_mem : ∀ s, 1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s ∈ Icc (1 / 2) (3 / 2)) :
    StrictMono (polarTimeMap Δ ρ) ∧ Function.Surjective (polarTimeMap Δ ρ) ∧
      ∀ a b, a ≤ b → (2 / 3) * (b - a) ≤ polarTimeMap Δ ρ b - polarTimeMap Δ ρ a ∧
        polarTimeMap Δ ρ b - polarTimeMap Δ ρ a ≤ 2 * (b - a) := by
  have hden_ne : ∀ s, 1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s ≠ 0 :=
    fun s ↦ by linarith [(hden_mem s).1]
  have hcont := continuous_polarTimeIntegrand hρ_cont hρ_pos hΔ_cont hden_ne
  have hderiv := hasDerivAt_polarTimeMap hρ_cont hρ_pos hΔ_cont hden_ne
  have hbounds : ∀ a b, a ≤ b →
      (2 / 3) * (b - a) ≤ polarTimeMap Δ ρ b - polarTimeMap Δ ρ a ∧
      polarTimeMap Δ ρ b - polarTimeMap Δ ρ a ≤ 2 * (b - a) := by
    intro a b hab
    have hftc : polarTimeMap Δ ρ b - polarTimeMap Δ ρ a =
        ∫ s in a..b, (1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s)⁻¹ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        (hcont.intervalIntegrable a b)).symm
    rw [hftc]
    constructor
    · have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
        (f := fun _ : ℝ ↦ (2 / 3 : ℝ)) hab
        (continuous_const.intervalIntegrable a b) (hcont.intervalIntegrable a b)
        fun s _ ↦ by
          have hpos : 0 < 1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s := by
            linarith [(hden_mem s).1]
          rw [le_inv_comm₀ (by norm_num) hpos]; linarith [(hden_mem s).2]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
    · have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
        (g := fun _ : ℝ ↦ (2 : ℝ)) hab
        (hcont.intervalIntegrable a b) (continuous_const.intervalIntegrable a b)
        fun s _ ↦ by
          have hpos : 0 < 1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s := by
            linarith [(hden_mem s).1]
          rw [inv_le_comm₀ hpos two_pos]; linarith [(hden_mem s).1]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
  have hstrict : StrictMono (polarTimeMap Δ ρ) := fun a b hab ↦ by
    linarith [(hbounds a b hab.le).1]
  have hcont_t : Continuous (polarTimeMap Δ ρ) :=
    continuous_iff_continuousAt.mpr fun φ ↦ (hderiv φ).continuousAt
  have hsurj : Function.Surjective (polarTimeMap Δ ρ) := fun y ↦ by
    set M := max (2 * |y|) 1
    have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_right _ _)
    have hpos : y ≤ polarTimeMap Δ ρ M := by
      have hb := (hbounds 0 M hM0).1; rw [polarTimeMap_zero, sub_zero, sub_zero] at hb
      linarith [le_max_left (2 * |y|) (1 : ℝ), le_abs_self y]
    have hneg : polarTimeMap Δ ρ (-M) ≤ y := by
      have hb := (hbounds (-M) 0 (by linarith)).1; rw [polarTimeMap_zero, zero_sub, zero_sub] at hb
      linarith [le_max_left (2 * |y|) (1 : ℝ), neg_le_abs y]
    obtain ⟨φ, -, hφ⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont_t.continuousOn
      ⟨hneg, hpos⟩
    exact ⟨φ, hφ⟩
  exact ⟨hstrict, hsurj, hbounds⟩

/-- Polar-to-Cartesian lifting theorem: any `2π`-periodic solution `ρ` of
`polarClampedField Δ (l/2) (2u)` staying in `[l/2, 2u]` lifts to a `T`-periodic `C²` solution
`ς` of `ς'' = -ς + Δ(ς, ς')` with `ς 0 = 0`, `ς' 0 = ρ (-π/2) > 0`, and polar radius `ρ ∘ φ`. -/
theorem lift_periodic_polar_to_cartesian {Δ : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ} {l u : ℝ}
    (hl : 0 < l)
    (hρ_sol : ODE.IsNonautPeriodicODESol (2 * π) (polarClampedField Δ (l / 2) (2 * u)) ρ)
    (hρ_mem : ∀ s, ρ s ∈ Icc (l / 2) (2 * u))
    (hΔ_cont : Continuous fun s ↦ Δ (ρ s * cos s) (-ρ s * sin s))
    (hden_mem : ∀ s, 1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s ∈ Icc (1 / 2) (3 / 2)) :
    let T := polarTimeMap Δ ρ (2 * π)
    let t₀ := polarTimeMap Δ ρ (-(π / 2))
    0 < T ∧
    ∃ φ : ℝ → ℝ, ∃ ς ς' : ℝ → ℝ,
      StrictMono φ ∧
      (∀ t, polarTimeMap Δ ρ (φ t) = t) ∧
      (∀ s, φ (polarTimeMap Δ ρ s) = s) ∧
      (∀ t, φ (t + T) = φ t + 2 * π) ∧
      (∀ t, HasDerivAt φ
        (1 - Δ (ρ (φ t) * cos (φ t)) (-ρ (φ t) * sin (φ t)) * cos (φ t) / ρ (φ t)) t) ∧
      (∀ t, ς t = ρ (φ (t + t₀)) * cos (φ (t + t₀))) ∧
      (∀ t, ς' t = -ρ (φ (t + t₀)) * sin (φ (t + t₀))) ∧
      ς 0 = 0 ∧ ς' 0 = ρ (-(π / 2)) ∧
      (∀ t, HasDerivAt ς (ς' t) t) ∧
      (∀ t, HasDerivAt ς' (-ς t + Δ (ς t) (ς' t)) t) ∧
      Function.Periodic ς T ∧ Function.Periodic ς' T ∧
      (∀ t, Real.sqrt (ς t ^ 2 + ς' t ^ 2) = ρ (φ (t + t₀))) ∧
      (∃ t₁ t₂, ς t₁ ≠ ς t₂) := by
  intro T t₀
  have hρ_cont : Continuous ρ := hρ_sol.continuous
  have hρ_pos : ∀ s, 0 < ρ s := fun s ↦ (by linarith : 0 < l / 2).trans_le (hρ_mem s).1
  have hden_ne : ∀ s, 1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s ≠ 0 :=
    fun s ↦ by linarith [(hden_mem s).1]
  obtain ⟨ht_strict, ht_surj, ht_bounds⟩ :=
    polarTimeMap_strictMono_surjective hρ_cont hρ_pos hΔ_cont hden_mem
  have hT_pos : 0 < T := by
    have hb := (ht_bounds 0 (2 * π) (by positivity)).1
    rw [polarTimeMap_zero, sub_zero, sub_zero] at hb; dsimp only [T]; linarith [pi_pos]
  let e : ℝ ≃o ℝ := ht_strict.orderIsoOfSurjective (polarTimeMap Δ ρ) ht_surj
  let φ : ℝ → ℝ := e.symm
  have hφ_right : ∀ t, polarTimeMap Δ ρ (φ t) = t := fun t ↦ e.apply_symm_apply t
  have hφ_left : ∀ s, φ (polarTimeMap Δ ρ s) = s := fun s ↦ e.symm_apply_apply s
  have hφ_shift : ∀ t, φ (t + T) = φ t + 2 * π := fun t ↦ by
    apply ht_strict.injective
    rw [hφ_right, polarTimeMap_add_two_pi hρ_sol.1 hρ_cont hρ_pos hΔ_cont hden_ne, hφ_right]
  have ht_deriv := hasDerivAt_polarTimeMap hρ_cont hρ_pos hΔ_cont hden_ne
  have hφ_deriv : ∀ t, HasDerivAt φ
      (1 - Δ (ρ (φ t) * cos (φ t)) (-ρ (φ t) * sin (φ t)) * cos (φ t) / ρ (φ t)) t := by
    intro t
    have hinv := (ht_deriv (φ t)).of_local_left_inverse e.symm.continuous.continuousAt
      (inv_ne_zero (hden_ne (φ t))) (Filter.Eventually.of_forall hφ_right)
    simpa only [inv_inv] using hinv
  let ς : ℝ → ℝ := fun t ↦ ρ (φ (t + t₀)) * cos (φ (t + t₀))
  let ς' : ℝ → ℝ := fun t ↦ -ρ (φ (t + t₀)) * sin (φ (t + t₀))
  have hφ_shift_d : ∀ t, HasDerivAt (fun τ ↦ φ (τ + t₀))
      (1 - Δ (ρ (φ (t + t₀)) * cos (φ (t + t₀))) (-ρ (φ (t + t₀)) * sin (φ (t + t₀))) *
        cos (φ (t + t₀)) / ρ (φ (t + t₀))) t := fun t ↦ by
    simpa only [Function.comp_def, mul_one] using
      (hφ_deriv (t + t₀)).comp t ((hasDerivAt_id' t).add_const t₀)
  have hr_d : ∀ t, HasDerivAt (fun τ ↦ ρ (φ (τ + t₀)))
      (-Δ (ρ (φ (t + t₀)) * cos (φ (t + t₀))) (-ρ (φ (t + t₀)) * sin (φ (t + t₀))) *
        sin (φ (t + t₀))) t := fun t ↦ by
    set s := φ (t + t₀)
    have hρ_s := hρ_sol.2 s
    rw [polarClampedField_of_mem Δ (hρ_mem s) s] at hρ_s
    refine (hρ_s.comp t (hφ_shift_d t)).congr_deriv ?_
    exact div_mul_cancel₀ _ (hden_ne s)
  have hς_deriv : ∀ t, HasDerivAt ς (ς' t) t := fun t ↦ by
    set s := φ (t + t₀)
    have hne : ρ s ≠ 0 := (hρ_pos s).ne'
    refine ((hr_d t).mul ((hasDerivAt_cos s).comp t (hφ_shift_d t))).congr_deriv ?_
    dsimp only [ς', Function.comp_def]
    change -Δ (ρ s * cos s) (-ρ s * sin s) * sin s * cos s +
      ρ s * (-sin s * (1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s)) = -ρ s * sin s
    field_simp [hne]; ring
  have hς'_deriv : ∀ t, HasDerivAt ς' (-ς t + Δ (ς t) (ς' t)) t := fun t ↦ by
    set s := φ (t + t₀)
    set d := Δ (ρ s * cos s) (-ρ s * sin s)
    have hne : ρ s ≠ 0 := (hρ_pos s).ne'
    refine (((hr_d t).neg).mul ((hasDerivAt_sin s).comp t (hφ_shift_d t))).congr_deriv ?_
    dsimp only [ς, ς', Function.comp_def, Pi.neg_apply]
    change -(-d * sin s) * sin s +
      -ρ s * (cos s * (1 - d * cos s / ρ s)) = -(ρ s * cos s) + d
    have htrig := sin_sq_add_cos_sq s
    field_simp [hne]
    linear_combination d * htrig
  have hς_per : Function.Periodic ς T := fun t ↦ by
    dsimp only [ς]; rw [show t + T + t₀ = (t + t₀) + T by ring, hφ_shift, hρ_sol.1, cos_add_two_pi]
  have hς'_per : Function.Periodic ς' T := fun t ↦ by
    dsimp only [ς']; rw [show t + T + t₀ = (t + t₀) + T by ring, hφ_shift, hρ_sol.1, sin_add_two_pi]
  have hς_0 : ς 0 = 0 := by
    dsimp only [ς, t₀]; rw [zero_add, hφ_left, cos_neg, cos_pi_div_two, mul_zero]
  have hς'_0 : ς' 0 = ρ (-(π / 2)) := by
    dsimp only [ς', t₀]; rw [zero_add, hφ_left, sin_neg, sin_pi_div_two]; ring
  have hrad : ∀ t, Real.sqrt (ς t ^ 2 + ς' t ^ 2) = ρ (φ (t + t₀)) := fun t ↦ by
    dsimp only [ς, ς']
    have hsq : (ρ (φ (t + t₀)) * cos (φ (t + t₀))) ^ 2 +
        (-ρ (φ (t + t₀)) * sin (φ (t + t₀))) ^ 2 = ρ (φ (t + t₀)) ^ 2 := by
      linear_combination ρ (φ (t + t₀)) ^ 2 * sin_sq_add_cos_sq (φ (t + t₀))
    rw [hsq, Real.sqrt_sq (hρ_pos _).le]
  have hnonconst : ∃ t₁ t₂, ς t₁ ≠ ς t₂ := by
    refine ⟨0, -t₀, ?_⟩
    have hφ0 : φ 0 = 0 := by simpa only [polarTimeMap_zero] using hφ_left 0
    rw [hς_0]; dsimp only [ς]
    rw [neg_add_cancel, hφ0, cos_zero, mul_one]
    exact (hρ_pos 0).ne
  exact ⟨hT_pos, φ, ς, ς', e.symm.strictMono, hφ_right, hφ_left, hφ_shift, hφ_deriv,
    fun _ ↦ rfl, fun _ ↦ rfl, hς_0, hς'_0, hς_deriv, hς'_deriv, hς_per, hς'_per, hrad, hnonconst⟩

/-! ### 2. Strictly Monotone Maps and Annulus Continuity -/

/-- For a strictly increasing map `f : ℝ → ℝ`, any periodic point (`f^[k] x = x` with `0 < k`)
is already a fixed point `f x = x`. -/
theorem strictMono_iterate_fixed_point {f : ℝ → ℝ} (hf : StrictMono f) {k : ℕ} (hk : 0 < k)
    {x : ℝ} (hfix : f^[k] x = x) : f x = x := by
  have hlt : ∀ n : ℕ, 0 < n → ∀ y, f y < y → f^[n] y < y := by
    intro n hn y hy
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm
      · simpa using hy
      · rw [Function.iterate_succ_apply']; exact (hf (ih (Nat.pos_of_ne_zero hm))).trans hy
  have hgt : ∀ n : ℕ, 0 < n → ∀ y, y < f y → y < f^[n] y := by
    intro n hn y hy
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm
      · simpa using hy
      · rw [Function.iterate_succ_apply']; exact hy.trans (hf (ih (Nat.pos_of_ne_zero hm)))
  rcases lt_trichotomy (f x) x with h | h | h
  · exact ((hlt k hk x h).ne hfix).elim
  · exact h
  · exact ((hgt k hk x h).ne' hfix).elim

/-- Continuity of `Δ` on a Cartesian annulus `{q | √(q.1² + q.2²) ∈ [a, b]}` (`a > 0`) follows
from polar joint continuity on `ℝ × [a, b]`. -/
theorem cartesian_annulus_continuousOn {Δ : ℝ → ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hΔ_polar : ContinuousOn (fun p : ℝ × ℝ ↦ Δ (p.2 * cos p.1) (-p.2 * sin p.1))
      (univ ×ˢ Icc a b)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ Δ q.1 q.2)
      {q : ℝ × ℝ | Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ∈ Icc a b} := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ∈ Icc a b}
  have hchart : ∀ (U : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ), IsOpen U → ContinuousOn ψ U →
      (∀ q ∈ U ∩ S, Real.sqrt (q.1 ^ 2 + q.2 ^ 2) * cos (ψ q) = q.1 ∧
        -Real.sqrt (q.1 ^ 2 + q.2 ^ 2) * sin (ψ q) = q.2) →
      ∀ q ∈ U ∩ S, ContinuousWithinAt (fun q : ℝ × ℝ ↦ Δ q.1 q.2) S q := by
    intro U ψ hU hψ_cont hψ_eq q hq
    let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ (ψ p, Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
    have hg_cont : ContinuousWithinAt g S q := ContinuousWithinAt.prodMk
      ((hψ_cont q hq.1).mono_of_mem_nhdsWithin (nhdsWithin_le_nhds (hU.mem_nhds hq.1)))
      ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.continuousWithinAt
    have hcomp := (hΔ_polar (g q) ⟨mem_univ _, hq.2⟩).comp hg_cont fun p hp ↦ ⟨mem_univ _, hp⟩
    have hev : (fun p : ℝ × ℝ ↦ Δ p.1 p.2) =ᶠ[𝓝[S] q]
        (fun p : ℝ × ℝ ↦ Δ ((g p).2 * cos (g p).1) (-(g p).2 * sin (g p).1)) := by
      filter_upwards [inter_mem (nhdsWithin_le_nhds (hU.mem_nhds hq.1)) self_mem_nhdsWithin]
        with p hp
      dsimp only [g]; rw [(hψ_eq p hp).1, (hψ_eq p hp).2]
    exact hcomp.congr_of_eventuallyEq hev (by
      dsimp only [Function.comp_def, g]; rw [(hψ_eq q hq).1, (hψ_eq q hq).2])
  have hsqrt_div : ∀ {x y : ℝ}, 0 < x →
      Real.sqrt (x ^ 2 + y ^ 2) / Real.sqrt (1 + (y / x) ^ 2) = x := by
    intro x y hx
    have h1 : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 := by field_simp [hx.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < x ^ 2 + y ^ 2)).ne', hx.ne']
  intro q hq
  have hr_pos : 0 < Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := ha.trans_le hq.1
  have hne : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
    by_contra h; push Not at h; rw [h.1, h.2] at hr_pos; simp at hr_pos
  rcases hne with h1 | h2
  · rcases lt_or_gt_of_ne h1 with hlt | hgt
    · refine hchart {p : ℝ × ℝ | p.1 < 0} (fun p ↦ π - arctan (p.2 / p.1))
        (isOpen_lt continuous_fst continuous_const)
        (continuousOn_const.sub (continuous_arctan.comp_continuousOn
          (continuousOn_snd.div continuousOn_fst fun p hp ↦ ne_of_lt hp))) ?_ q ⟨hlt, hq⟩
      intro p hp
      have hp1 : p.1 < 0 := hp.1
      have hsq : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / Real.sqrt (1 + (p.2 / p.1) ^ 2) = -p.1 := by
        simpa [neg_sq, div_neg] using hsqrt_div (x := -p.1) (y := p.2) (neg_pos.mpr hp1)
      refine ⟨by rw [cos_pi_sub, cos_arctan, mul_neg, ← mul_div_assoc, mul_one, hsq, neg_neg], ?_⟩
      rw [sin_pi_sub, sin_arctan]
      calc -Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * (p.2 / p.1 / Real.sqrt (1 + (p.2 / p.1) ^ 2))
        _ = -(Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / Real.sqrt (1 + (p.2 / p.1) ^ 2)) * (p.2 / p.1) := by
            ring
        _ = -(-p.1) * (p.2 / p.1) := by rw [hsq]
        _ = p.2 := by field_simp [hp1.ne]
    · refine hchart {p : ℝ × ℝ | 0 < p.1} (fun p ↦ -arctan (p.2 / p.1))
        (isOpen_lt continuous_const continuous_fst)
        (continuous_arctan.comp_continuousOn
          (continuousOn_snd.div continuousOn_fst fun p hp ↦ ne_of_gt hp)).neg ?_ q ⟨hgt, hq⟩
      intro p hp
      have hp1 : 0 < p.1 := hp.1
      have hsq := hsqrt_div (x := p.1) (y := p.2) hp1
      refine ⟨by rw [cos_neg, cos_arctan, ← mul_div_assoc, mul_one, hsq], ?_⟩
      rw [sin_neg, sin_arctan]
      calc -Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * -(p.2 / p.1 / Real.sqrt (1 + (p.2 / p.1) ^ 2))
        _ = (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / Real.sqrt (1 + (p.2 / p.1) ^ 2)) * (p.2 / p.1) := by
            ring
        _ = p.1 * (p.2 / p.1) := by rw [hsq]
        _ = p.2 := by field_simp [hp1.ne']
  · rcases lt_or_gt_of_ne h2 with hlt | hgt
    · refine hchart {p : ℝ × ℝ | p.2 < 0} (fun p ↦ π / 2 - arctan (p.1 / (-p.2)))
        (isOpen_lt continuous_snd continuous_const)
        (continuousOn_const.sub (continuous_arctan.comp_continuousOn
          (continuousOn_fst.div continuousOn_snd.neg fun p hp ↦ (neg_pos.mpr hp).ne')))
        ?_ q ⟨hlt, hq⟩
      intro p hp
      have hp2 : p.2 < 0 := hp.1
      have hpos : 0 < -p.2 := neg_pos.mpr hp2
      have hsq : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / Real.sqrt (1 + (p.1 / (-p.2)) ^ 2) = -p.2 := by
        have := hsqrt_div (x := -p.2) (y := p.1) hpos; rwa [neg_sq, add_comm] at this
      refine ⟨?_, by rw [sin_pi_div_two_sub, cos_arctan, neg_mul, ← mul_div_assoc, mul_one, hsq,
        neg_neg]⟩
      rw [cos_pi_div_two_sub, sin_arctan]
      calc Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * (p.1 / -p.2 / Real.sqrt (1 + (p.1 / -p.2) ^ 2))
        _ = (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / Real.sqrt (1 + (p.1 / -p.2) ^ 2)) * (p.1 / -p.2) := by
            ring
        _ = (-p.2) * (p.1 / -p.2) := by rw [hsq]
        _ = p.1 := by field_simp [hp2.ne]
    · refine hchart {p : ℝ × ℝ | 0 < p.2} (fun p ↦ arctan (p.1 / p.2) - π / 2)
        (isOpen_lt continuous_const continuous_snd)
        ((continuous_arctan.comp_continuousOn
          (continuousOn_fst.div continuousOn_snd fun p hp ↦ ne_of_gt hp)).sub continuousOn_const)
        ?_ q ⟨hgt, hq⟩
      intro p hp
      have hp2 : 0 < p.2 := hp.1
      have hsq : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / Real.sqrt (1 + (p.1 / p.2) ^ 2) = p.2 := by
        have := hsqrt_div (x := p.2) (y := p.1) hp2; rwa [add_comm] at this
      refine ⟨?_, ?_⟩
      · rw [cos_sub_pi_div_two, sin_arctan]
        calc Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * (p.1 / p.2 / Real.sqrt (1 + (p.1 / p.2) ^ 2))
          _ = (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / Real.sqrt (1 + (p.1 / p.2) ^ 2)) * (p.1 / p.2) := by
              ring
          _ = p.2 * (p.1 / p.2) := by rw [hsq]
          _ = p.1 := by field_simp [hp2.ne']
      · rw [sin_sub_pi_div_two, cos_arctan]
        calc -Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * -(1 / Real.sqrt (1 + (p.1 / p.2) ^ 2))
          _ = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / Real.sqrt (1 + (p.1 / p.2) ^ 2) := by ring
          _ = p.2 := hsq

/-! ### 3. Reverse Cartesian-to-Polar Projection and Annulus Isolation -/

/-- Any `T'`-periodic (`T' > 0`) `C²` solution of `ς'' = -ς + Δ(ς, ς')` whose polar radius stays
in `[l, u]` (with `|Δ| ≤ l/2` on `[l, u]`) achieves a positive horizontal crossing
`ς t₀ > 0, ς' t₀ = 0`. -/
theorem periodic_cartesian_exists_pos_crossing {Δ : ℝ → ℝ → ℝ} {ς ς' : ℝ → ℝ} {l u T' : ℝ}
    (hl : 0 < l) (hT' : 0 < T')
    (hς_per : Function.Periodic ς T')
    (hς_d : ∀ t, HasDerivAt ς (ς' t) t)
    (hς'_d : ∀ t, HasDerivAt ς' (-ς t + Δ (ς t) (ς' t)) t)
    (hrad : ∀ t, Real.sqrt (ς t ^ 2 + ς' t ^ 2) ∈ Icc l u)
    (hΔ_bd : ∀ φ, ∀ r ∈ Icc l u, |Δ (r * cos φ) (-r * sin φ)| ≤ l / 2) :
    ∃ t₀ : ℝ, 0 < ς t₀ ∧ ς' t₀ = 0 := by
  have hς_cont : Continuous ς := continuous_iff_continuousAt.mpr fun t ↦ (hς_d t).continuousAt
  obtain ⟨t₀, -, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT'.le)
    hς_cont.continuousOn
  have hmax : ∀ t, ς t ≤ ς t₀ := fun t ↦ by
    set k : ℤ := ⌊t / T'⌋
    have hfl : (k : ℝ) * T' ≤ t := (le_div_iff₀ hT').mp (Int.floor_le _)
    have hlt : t < ((k : ℝ) + 1) * T' := (div_lt_iff₀ hT').mp (Int.lt_floor_add_one _)
    have hper : ς (t - (k : ℝ) * T') = ς t := by
      have h := hς_per.int_mul k (t - (k : ℝ) * T'); rw [sub_add_cancel] at h; exact h.symm
    rw [← hper]; exact ht₀_max ⟨by linarith, by linarith⟩
  have hmax_loc : IsLocalMax ς t₀ := Filter.Eventually.of_forall hmax
  have hς'0 : ς' t₀ = 0 := hmax_loc.hasDerivAt_eq_zero (hς_d t₀)
  have habs_ge : l ≤ |ς t₀| := by
    have h := (hrad t₀).1
    rwa [hς'0, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs] at h
  have hς_pos : 0 < ς t₀ := by
    by_contra hle; push Not at hle
    have hneg : ς t₀ ≤ -l := by rw [abs_of_nonpos hle] at habs_ge; linarith
    have hΔ_le : |Δ (ς t₀) 0| ≤ l / 2 := by
      have hmem : (-ς t₀) ∈ Icc l u := by
        have h := hrad t₀
        rwa [hς'0, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_nonpos hle] at h
      simpa [cos_pi, sin_pi] using hΔ_bd π (-ς t₀) hmem
    have hdd_pos : 0 < -ς t₀ + Δ (ς t₀) (ς' t₀) := by rw [hς'0]; linarith [(abs_le.mp hΔ_le).1]
    have hlim : Tendsto (fun δ : ℝ ↦ δ⁻¹ • (ς' (t₀ + δ) - ς' t₀)) (𝓝[>] 0)
        (𝓝 (-ς t₀ + Δ (ς t₀) (ς' t₀))) :=
      (hasDerivAt_iff_tendsto_slope_zero.mp (hς'_d t₀)).mono_left
        (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ hx.ne')
    have hpos_slope := hlim.eventually (Ioi_mem_nhds hdd_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_slope
    obtain ⟨δ, hδ_pos, hδ_prop⟩ := hpos_slope
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope ς ς'
      (by linarith : t₀ < t₀ + δ / 2) hς_cont.continuousOn (fun t _ ↦ hς_d t)
    have hc_pos : 0 < ς' c := by
      have hsub : 0 < c - t₀ := sub_pos.mpr hc_mem.1
      have h1 := hδ_prop (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hsub]; linarith [hc_mem.2]) hsub
      rw [add_sub_cancel, hς'0, sub_zero, smul_eq_mul] at h1
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr hsub)).mp h1
    have hdiv : 0 < (ς (t₀ + δ / 2) - ς t₀) / (t₀ + δ / 2 - t₀) := hc_eq ▸ hc_pos
    linarith [(div_pos_iff_of_pos_right (by linarith : 0 < t₀ + δ / 2 - t₀)).mp hdiv,
      hmax (t₀ + δ / 2)]
  exact ⟨t₀, hς_pos, hς'0⟩

/-- Global polar representation of any `C²` solution `(ς, ς')` of `ς'' = -ς + Δ(ς, ς')` staying in
the annulus `[l/2, 2u]` with `ς t₀ > 0, ς' t₀ = 0`: constructs a strictly increasing `C¹` angle
`θ` (`θ t₀ = 0`, `θ' ≥ 1/2`) and a global solution `ρ` of `polarClampedField Δ (l/2) (2u)` with
`ς t = ρ (θ t) * cos (θ t)` and `ς' t = -ρ (θ t) * sin (θ t)`. -/
theorem cartesian_sol_to_polar_ode {Δ : ℝ → ℝ → ℝ} {ς ς' : ℝ → ℝ} {l u t₀ : ℝ}
    (hl : 0 < l)
    (hς_d : ∀ t, HasDerivAt ς (ς' t) t)
    (hς'_d : ∀ t, HasDerivAt ς' (-ς t + Δ (ς t) (ς' t)) t)
    (hrad : ∀ t, Real.sqrt (ς t ^ 2 + ς' t ^ 2) ∈ Icc (l / 2) (2 * u))
    (ht₀_pos : 0 < ς t₀) (ht₀_zero : ς' t₀ = 0)
    (hΔ_polar : ContinuousOn (fun p : ℝ × ℝ ↦ Δ (p.2 * cos p.1) (-p.2 * sin p.1))
      (univ ×ˢ Icc (l / 2) (2 * u)))
    (hden_mem : ∀ φ, ∀ r ∈ Icc (l / 2) (2 * u),
      1 - Δ (r * cos φ) (-r * sin φ) * cos φ / r ∈ Icc (1 / 2) (3 / 2)) :
    ∃ θ ρ : ℝ → ℝ,
      θ t₀ = 0 ∧ StrictMono θ ∧ Function.Surjective θ ∧
      (∀ t, HasDerivAt θ (1 - Δ (ς t) (ς' t) * ς t / (ς t ^ 2 + ς' t ^ 2)) t) ∧
      (∀ t, ς t = Real.sqrt (ς t ^ 2 + ς' t ^ 2) * cos (θ t) ∧
        ς' t = -Real.sqrt (ς t ^ 2 + ς' t ^ 2) * sin (θ t)) ∧
      (∀ t, ρ (θ t) = Real.sqrt (ς t ^ 2 + ς' t ^ 2)) ∧
      (∀ φ, ρ φ ∈ Icc (l / 2) (2 * u)) ∧
      (∀ φ, HasDerivAt ρ (polarClampedField Δ (l / 2) (2 * u) φ (ρ φ)) φ) := by
  have hl' : 0 < l / 2 := by linarith
  have hς_cont : Continuous ς := continuous_iff_continuousAt.mpr fun t ↦ (hς_d t).continuousAt
  have hς'_cont : Continuous ς' := continuous_iff_continuousAt.mpr fun t ↦ (hς'_d t).continuousAt
  let R : ℝ → ℝ := fun t ↦ Real.sqrt (ς t ^ 2 + ς' t ^ 2)
  have hR_pos : ∀ t, 0 < R t := fun t ↦ hl'.trans_le (hrad t).1
  have hR_sq : ∀ t, R t ^ 2 = ς t ^ 2 + ς' t ^ 2 := fun t ↦ Real.sq_sqrt (by positivity)
  have hR_sq_pos : ∀ t, 0 < ς t ^ 2 + ς' t ^ 2 := fun t ↦ by
    rw [← hR_sq t]; exact sq_pos_of_pos (hR_pos t)
  have hΔ_cont : Continuous fun t ↦ Δ (ς t) (ς' t) :=
    (cartesian_annulus_continuousOn hl' hΔ_polar).comp_continuous (hς_cont.prodMk hς'_cont) hrad
  let ω : ℝ → ℝ := fun t ↦ 1 - Δ (ς t) (ς' t) * ς t / (ς t ^ 2 + ς' t ^ 2)
  have hω_cont : Continuous ω := continuous_const.sub
    ((hΔ_cont.mul hς_cont).div ((hς_cont.pow 2).add (hς'_cont.pow 2)) fun t ↦ (hR_sq_pos t).ne')
  let θ : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, ω s
  have hθ_0 : θ t₀ = 0 := by simp [θ]
  have hθ_d : ∀ t, HasDerivAt θ (ω t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hω_cont.intervalIntegrable t₀ t)
      (hω_cont.stronglyMeasurableAtFilter _ _) hω_cont.continuousAt
  let A : ℝ → ℝ := fun t ↦ ς t * sin (θ t) + ς' t * cos (θ t)
  let c : ℝ → ℝ := fun t ↦ Δ (ς t) (ς' t) * ς' t / (ς t ^ 2 + ς' t ^ 2)
  have hc_cont : Continuous c :=
    (hΔ_cont.mul hς'_cont).div ((hς_cont.pow 2).add (hς'_cont.pow 2)) fun t ↦ (hR_sq_pos t).ne'
  have hA_d : ∀ t, HasDerivAt A (c t * A t) t := fun t ↦ by
    refine (((hς_d t).mul ((hasDerivAt_sin (θ t)).comp t (hθ_d t))).add
      ((hς'_d t).mul ((hasDerivAt_cos (θ t)).comp t (hθ_d t)))).congr_deriv ?_
    dsimp only [A, c, ω, Function.comp_def]; field_simp [(hR_sq_pos t).ne']; ring
  have hA_zero : ∀ t, A t = 0 := by
    let F : ℝ → ℝ := fun t ↦ A t * Real.exp (-(∫ s in t₀..t, c s))
    have hF_d : ∀ t, HasDerivAt F 0 t := fun t ↦ by
      have hint : HasDerivAt (fun τ ↦ -(∫ s in t₀..τ, c s)) (-c t) t :=
        (intervalIntegral.integral_hasDerivAt_right (hc_cont.intervalIntegrable t₀ t)
          (hc_cont.stronglyMeasurableAtFilter _ _) hc_cont.continuousAt).neg
      refine ((hA_d t).mul hint.exp).congr_deriv ?_; ring
    have hF_const := is_const_of_deriv_eq_zero (fun t ↦ (hF_d t).differentiableAt)
      (fun t ↦ (hF_d t).deriv)
    intro t
    have hFt : F t = 0 := (hF_const t t₀).trans (by
      dsimp only [F, A]; rw [hθ_0, sin_zero, ht₀_zero]; simp)
    exact (mul_eq_zero.mp hFt).resolve_right (Real.exp_pos _).ne'
  let B : ℝ → ℝ := fun t ↦ ς t * cos (θ t) - ς' t * sin (θ t)
  have hB_sq : ∀ t, B t ^ 2 = R t ^ 2 := fun t ↦ by
    have h1 : B t ^ 2 + A t ^ 2 = ς t ^ 2 + ς' t ^ 2 := by
      dsimp only [B, A]; linear_combination (ς t ^ 2 + ς' t ^ 2) * sin_sq_add_cos_sq (θ t)
    rwa [hA_zero t, zero_pow two_ne_zero, add_zero, ← hR_sq t] at h1
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun t ↦ (hθ_d t).continuousAt
  have hB_cont : Continuous B :=
    (hς_cont.mul (continuous_cos.comp hθ_cont)).sub (hς'_cont.mul (continuous_sin.comp hθ_cont))
  have hB_pos : ∀ t, 0 < B t := by
    have hBt0 : 0 < B t₀ := by dsimp only [B]; rw [hθ_0, cos_zero, sin_zero]; linarith
    intro t; by_contra hle; push Not at hle
    rcases le_total t₀ t with hord | hord
    · obtain ⟨s, -, hs⟩ := intermediate_value_Icc' hord hB_cont.continuousOn ⟨hle, hBt0.le⟩
      have h0 := hB_sq s; rw [hs, zero_pow two_ne_zero] at h0
      exact (sq_pos_of_pos (hR_pos s)).ne h0
    · obtain ⟨s, -, hs⟩ := intermediate_value_Icc hord hB_cont.continuousOn ⟨hle, hBt0.le⟩
      have h0 := hB_sq s; rw [hs, zero_pow two_ne_zero] at h0
      exact (sq_pos_of_pos (hR_pos s)).ne h0
  have hB_eq : ∀ t, B t = R t := fun t ↦ by
    have h1 := congrArg Real.sqrt (hB_sq t)
    rwa [Real.sqrt_sq (hB_pos t).le, Real.sqrt_sq (hR_pos t).le] at h1
  have hpolar : ∀ t, ς t = R t * cos (θ t) ∧ ς' t = -R t * sin (θ t) := fun t ↦ by
    have hA0 := hA_zero t; have hB0 := hB_eq t; have htrig := sin_sq_add_cos_sq (θ t)
    dsimp only [A, B] at hA0 hB0
    exact ⟨by linear_combination cos (θ t) * hB0 + sin (θ t) * hA0 - ς t * htrig,
      by linear_combination -sin (θ t) * hB0 + cos (θ t) * hA0 - ς' t * htrig⟩
  have hω_mem : ∀ t, ω t ∈ Icc (1 / 2) (3 / 2) := fun t ↦ by
    have h := hden_mem (θ t) (R t) (hrad t)
    rw [← (hpolar t).1, ← (hpolar t).2] at h
    have heq : Δ (ς t) (ς' t) * ς t / (ς t ^ 2 + ς' t ^ 2) = Δ (ς t) (ς' t) * cos (θ t) / R t := by
      rw [← hR_sq t]
      calc Δ (ς t) (ς' t) * ς t / R t ^ 2
        _ = Δ (ς t) (ς' t) * (R t * cos (θ t)) / R t ^ 2 := by rw [(hpolar t).1]
        _ = Δ (ς t) (ς' t) * cos (θ t) / R t := by field_simp [(hR_pos t).ne']
    simpa only [ω, heq] using h
  have hθ_bounds : ∀ a b, a ≤ b → (1 / 2) * (b - a) ≤ θ b - θ a := fun a b hab ↦ by
    have hftc : θ b - θ a = ∫ s in a..b, ω s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hθ_d s)
        (hω_cont.intervalIntegrable a b)).symm
    have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (f := fun _ : ℝ ↦ (1 / 2 : ℝ)) (g := ω) hab
      (continuous_const.intervalIntegrable a b) (hω_cont.intervalIntegrable a b)
      fun s _ ↦ (hω_mem s).1
    rw [intervalIntegral.integral_const, smul_eq_mul, ← hftc] at hle
    linarith
  have hθ_strict : StrictMono θ := fun a b hab ↦ by linarith [hθ_bounds a b hab.le]
  have hθ_surj : Function.Surjective θ := fun y ↦ by
    set M := max (3 * |y|) 1
    have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_right _ _)
    have hhi : y ≤ θ (t₀ + M) := by
      have hb := hθ_bounds t₀ (t₀ + M) (by linarith); rw [hθ_0, sub_zero, add_sub_cancel_left] at hb
      linarith [le_max_left (3 * |y|) (1 : ℝ), le_abs_self y]
    have hlo : θ (t₀ - M) ≤ y := by
      have hb := hθ_bounds (t₀ - M) t₀ (by linarith); rw [hθ_0, zero_sub] at hb
      linarith [le_max_left (3 * |y|) (1 : ℝ), neg_le_abs y]
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith : t₀ - M ≤ t₀ + M)
      hθ_cont.continuousOn ⟨hlo, hhi⟩
    exact ⟨t, ht⟩
  let e : ℝ ≃o ℝ := hθ_strict.orderIsoOfSurjective θ hθ_surj
  let tinv : ℝ → ℝ := e.symm
  let ρ : ℝ → ℝ := fun φ ↦ R (tinv φ)
  have hρ_eq : ∀ t, ρ (θ t) = R t := fun t ↦ by
    change R (e.symm (e t)) = R t; rw [e.symm_apply_apply]
  have hρ_mem : ∀ φ, ρ φ ∈ Icc (l / 2) (2 * u) := fun φ ↦ hrad (tinv φ)
  have hR_d : ∀ t, HasDerivAt R (-Δ (ς t) (ς' t) * sin (θ t)) t := fun t ↦ by
    have hsq_d : HasDerivAt (fun τ ↦ ς τ ^ 2 + ς' τ ^ 2)
        (2 * ς t * ς' t + 2 * ς' t * (-ς t + Δ (ς t) (ς' t))) t :=
      (((hς_d t).pow 2).add ((hς'_d t).pow 2)).congr_deriv (by ring)
    refine ((Real.hasDerivAt_sqrt (hR_sq_pos t).ne').comp t hsq_d).congr_deriv ?_
    change 1 / (2 * R t) * (2 * ς t * ς' t + 2 * ς' t * (-ς t + Δ (ς t) (ς' t))) =
      -Δ (ς t) (ς' t) * sin (θ t)
    have h2 : ς' t = -R t * sin (θ t) := (hpolar t).2
    calc 1 / (2 * R t) * (2 * ς t * ς' t + 2 * ς' t * (-ς t + Δ (ς t) (ς' t)))
      _ = ς' t * Δ (ς t) (ς' t) / R t := by field_simp [(hR_pos t).ne']; ring
      _ = (-R t * sin (θ t)) * Δ (ς t) (ς' t) / R t := by rw [h2]
      _ = -Δ (ς t) (ς' t) * sin (θ t) := by field_simp [(hR_pos t).ne']
  have htinv_d : ∀ φ, HasDerivAt tinv (ω (tinv φ))⁻¹ φ := fun φ ↦
    (hθ_d (tinv φ)).of_local_left_inverse e.symm.continuous.continuousAt
      (by linarith [(hω_mem (tinv φ)).1])
      (Filter.Eventually.of_forall fun s ↦ e.apply_symm_apply s)
  have hρ_d : ∀ φ, HasDerivAt ρ (polarClampedField Δ (l / 2) (2 * u) φ (ρ φ)) φ := fun φ ↦ by
    refine ((hR_d (tinv φ)).comp φ (htinv_d φ)).congr_deriv ?_
    rw [polarClampedField_of_mem Δ (hρ_mem φ) φ]
    set t := tinv φ
    have hθt : θ t = φ := e.apply_symm_apply φ
    have h1 := (hpolar t).1; rw [hθt] at h1
    have h2 := (hpolar t).2; rw [hθt] at h2
    have hRt : ρ φ = R t := rfl
    have hω_eq : ω t = 1 - Δ (R t * cos φ) (-R t * sin φ) * cos φ / R t := by
      dsimp only [ω]; rw [← hR_sq t]
      calc 1 - Δ (ς t) (ς' t) * ς t / R t ^ 2
        _ = 1 - Δ (R t * cos φ) (-R t * sin φ) * (R t * cos φ) / R t ^ 2 := by rw [h1, h2]
        _ = 1 - Δ (R t * cos φ) (-R t * sin φ) * cos φ / R t := by field_simp [(hR_pos t).ne']
    rw [hθt, hω_eq, h1, h2, hRt]
    exact (div_eq_mul_inv _ _).symm
  exact ⟨θ, ρ, hθ_0, hθ_strict, hθ_surj, hθ_d, hpolar, hρ_eq, hρ_mem, hρ_d⟩

/-- Any `T'`-periodic (`T' > 0`) `C²` solution `(ς₁, ς₁')` of `ς₁'' = -ς₁ + Δ(ς₁, ς₁')` staying in
`[l/2, 2u]` with a positive horizontal crossing `ς₁ t₀ > 0, ς₁' t₀ = 0` gives a fixed point
`r = ς₁ t₀` of `ODE.poincareReturnMap (polarClampedField Δ (l/2) (2u)) 0 (2π)`. Moreover, if `ς`
is the lifted periodic solution from a `2π`-periodic polar solution `ρStar` with `ρStar 0 = ς₁ t₀`,
then `ς₁` is a time-translate of `ς`. -/
theorem cartesian_periodic_to_poincare_fixed {Δ : ℝ → ℝ → ℝ} {ς₁ ς₁' : ℝ → ℝ} {l u T' t₀ : ℝ}
    {L : ℝ≥0}
    (hl : 0 < l) (hT' : 0 < T')
    (hg_cont : ∀ r, ContinuousOn (fun φ ↦ polarClampedField Δ (l / 2) (2 * u) φ r)
      (Icc 0 (2 * π)))
    (hg_lip : ∀ φ ∈ Icc (0 : ℝ) (2 * π),
      LipschitzWith L (polarClampedField Δ (l / 2) (2 * u) φ))
    (hς₁_per : Function.Periodic ς₁ T')
    (hς₁_d : ∀ t, HasDerivAt ς₁ (ς₁' t) t)
    (hς₁'_d : ∀ t, HasDerivAt ς₁' (-ς₁ t + Δ (ς₁ t) (ς₁' t)) t)
    (hrad : ∀ t, Real.sqrt (ς₁ t ^ 2 + ς₁' t ^ 2) ∈ Icc (l / 2) (2 * u))
    (ht₀_pos : 0 < ς₁ t₀) (ht₀_zero : ς₁' t₀ = 0)
    (hΔ_polar : ContinuousOn (fun p : ℝ × ℝ ↦ Δ (p.2 * cos p.1) (-p.2 * sin p.1))
      (univ ×ˢ Icc (l / 2) (2 * u)))
    (hden_mem : ∀ φ, ∀ r ∈ Icc (l / 2) (2 * u),
      1 - Δ (r * cos φ) (-r * sin φ) * cos φ / r ∈ Icc (1 / 2) (3 / 2)) :
    ODE.poincareReturnMap (polarClampedField Δ (l / 2) (2 * u)) 0 (2 * π) (ς₁ t₀) = ς₁ t₀ ∧
    ∀ {ρStar ς ς' φ : ℝ → ℝ},
      ODE.IsNonautPeriodicODESol (2 * π) (polarClampedField Δ (l / 2) (2 * u)) ρStar →
      (∀ s, ρStar s ∈ Icc (l / 2) (2 * u)) →
      ρStar 0 = ς₁ t₀ →
      (∀ t, polarTimeMap Δ ρStar (φ t) = t) →
      (∀ t, ς t = ρStar (φ (t + polarTimeMap Δ ρStar (-(π / 2)))) *
        cos (φ (t + polarTimeMap Δ ρStar (-(π / 2))))) →
      (∀ t, ς' t = -ρStar (φ (t + polarTimeMap Δ ρStar (-(π / 2)))) *
        sin (φ (t + polarTimeMap Δ ρStar (-(π / 2))))) →
      ∃ s₀ : ℝ, ∀ t, ς₁ t = ς (t + s₀) ∧ ς₁' t = ς' (t + s₀) := by
  let g := polarClampedField Δ (l / 2) (2 * u)
  let P := ODE.poincareReturnMap g 0 (2 * π)
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  have hP_mono : StrictMono P := strictMono_poincareReturnMap_of_lipschitz hg_cont hg_lip
  obtain ⟨θ, ρ, hθ_0, hθ_strict, -, hθ_d, hpolar, hρ_eq, hρ_mem, hρ_d⟩ :=
    cartesian_sol_to_polar_ode hl hς₁_d hς₁'_d hrad ht₀_pos ht₀_zero hΔ_polar hden_mem
  have hρ_0 : ρ 0 = ς₁ t₀ := by
    rw [← hθ_0, hρ_eq, ht₀_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq ht₀_pos.le]
  have hρ_cont : Continuous ρ := continuous_iff_continuousAt.mpr fun s ↦ (hρ_d s).continuousAt
  have hς₁'_per : Function.Periodic ς₁' T' := fun t ↦ by
    have h1 : HasDerivAt (fun τ ↦ ς₁ (τ + T')) (ς₁' (t + T')) t := by
      simpa only [Function.comp_def, mul_one] using
        (hς₁_d (t + T')).comp t ((hasDerivAt_id' t).add_const T')
    rw [show (fun τ ↦ ς₁ (τ + T')) = ς₁ from funext hς₁_per] at h1
    exact h1.unique (hς₁_d t)
  have hg_per_int : ∀ m : ℤ, ∀ x r, g (x + (m : ℝ) * (2 * π)) r = g x r := fun m x r ↦ by
    have hp : Function.Periodic (fun s ↦ g s r) (2 * π) := fun s ↦
      polarClampedField_periodic Δ (l / 2) (2 * u) s r
    exact hp.int_mul m x
  have hiter : ∀ n : ℕ, ρ ((n : ℝ) * (2 * π)) = P^[n] (ρ 0) := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← ih]
      have hy_cont : ContinuousOn (fun s ↦ ρ (s + (m : ℝ) * (2 * π))) (Icc 0 (2 * π)) :=
        (hρ_cont.comp (continuous_id'.add continuous_const)).continuousOn
      have hpeq := ODE.poincareReturnMap_eq_of_sol (t₀ := 0) (ω := 2 * π) h2pi
        (by simpa only [zero_add] using hg_cont) (by simpa only [zero_add] using hg_lip)
        (y := fun s ↦ ρ (s + (m : ℝ) * (2 * π)))
        (by simpa only [zero_add] using hy_cont)
        (fun s _ ↦ by
          have h1 : HasDerivAt (fun τ ↦ ρ (τ + (m : ℝ) * (2 * π)))
              (g (s + (m : ℝ) * (2 * π)) (ρ (s + (m : ℝ) * (2 * π)))) s := by
            simpa only [Function.comp_def, mul_one] using
              (hρ_d (s + (m : ℝ) * (2 * π))).comp s ((hasDerivAt_id' s).add_const _)
          have hper : g (s + (m : ℝ) * (2 * π)) (ρ (s + (m : ℝ) * (2 * π))) =
              g s (ρ (s + (m : ℝ) * (2 * π))) := by
            simpa only [Int.cast_natCast] using hg_per_int (m : ℤ) s (ρ (s + (m : ℝ) * (2 * π)))
          rwa [hper] at h1)
      simp only [zero_add] at hpeq
      change P (ρ ((m : ℝ) * (2 * π))) = ρ (2 * π + (m : ℝ) * (2 * π)) at hpeq
      rw [hpeq, Nat.cast_succ]; congr 1; ring
  have hθ_T'_pos : 0 < θ (t₀ + T') := by rw [← hθ_0]; exact hθ_strict (by linarith)
  have hcos_T' : cos (θ (t₀ + T')) = 1 := by
    have h1 := (hpolar (t₀ + T')).1
    rw [hς₁_per t₀, hς₁'_per t₀, ht₀_zero, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq ht₀_pos.le] at h1
    exact mul_left_cancel₀ ht₀_pos.ne' (by linarith)
  obtain ⟨k_int, hk_eq⟩ := (Real.cos_eq_one_iff _).mp hcos_T'
  have hk_pos : 0 < k_int := by
    by_contra hle; push Not at hle
    have : (k_int : ℝ) * (2 * π) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle) h2pi
    linarith [hk_eq]
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk_pos.le
  have hρ_T' : ρ ((k : ℝ) * (2 * π)) = ς₁ t₀ := by
    have h1 : (k : ℝ) * (2 * π) = θ (t₀ + T') := by simpa using hk_eq
    rw [h1, hρ_eq, hς₁_per t₀, hς₁'_per t₀, ht₀_zero, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq ht₀_pos.le]
  have hfix : P (ς₁ t₀) = ς₁ t₀ :=
    strictMono_iterate_fixed_point hP_mono (Int.natCast_pos.mp hk_pos)
      (by rw [← hρ_0, ← hiter k, hρ_T', hρ_0])
  refine ⟨hfix, ?_⟩
  intro ρStar ς ς' φ hρStar_sol hρStar_mem hρStar_0 hφ_right hς_eq hς'_eq
  have hρStar_cont : Continuous ρStar := hρStar_sol.continuous
  have huniq_shift : ∀ m : ℤ, ρ ((m : ℝ) * (2 * π)) = ρStar ((m : ℝ) * (2 * π)) →
      EqOn (fun s ↦ ρ (s + (m : ℝ) * (2 * π))) (fun s ↦ ρStar (s + (m : ℝ) * (2 * π)))
        (Icc 0 (2 * π)) := by
    intro m hm
    obtain ⟨sol, -, -, -, -, huniq⟩ := ODE.poincareReturnMap_spec (t₀ := 0) (ω := 2 * π) h2pi
      (by simpa only [zero_add] using hg_cont) (by simpa only [zero_add] using hg_lip)
      (ρStar ((m : ℝ) * (2 * π)))
    have h1 : EqOn (fun s ↦ ρ (s + (m : ℝ) * (2 * π))) sol (Icc 0 (2 * π)) := by
      simpa only [zero_add] using huniq (fun s ↦ ρ (s + (m : ℝ) * (2 * π)))
        (by fun_prop) (by simpa only [zero_add] using hm) fun s _ ↦ by
        have hd : HasDerivAt (fun τ ↦ ρ (τ + (m : ℝ) * (2 * π)))
            (g (s + (m : ℝ) * (2 * π)) (ρ (s + (m : ℝ) * (2 * π)))) s := by
          simpa only [Function.comp_def, mul_one] using
            (hρ_d (s + (m : ℝ) * (2 * π))).comp s ((hasDerivAt_id' s).add_const _)
        rwa [hg_per_int m s _] at hd
    have h2 : EqOn (fun s ↦ ρStar (s + (m : ℝ) * (2 * π))) sol (Icc 0 (2 * π)) := by
      simpa only [zero_add] using huniq (fun s ↦ ρStar (s + (m : ℝ) * (2 * π)))
        (by fun_prop) (by simp) fun s _ ↦ by
        have hd : HasDerivAt (fun τ ↦ ρStar (τ + (m : ℝ) * (2 * π)))
            (g (s + (m : ℝ) * (2 * π)) (ρStar (s + (m : ℝ) * (2 * π)))) s := by
          simpa only [Function.comp_def, mul_one] using
            (hρStar_sol.2 (s + (m : ℝ) * (2 * π))).comp s ((hasDerivAt_id' s).add_const _)
        rwa [hg_per_int m s _] at hd
    exact h1.trans h2.symm
  have hρ_eq_pos : ∀ n : ℕ, ρ ((n : ℝ) * (2 * π)) = ρStar ((n : ℝ) * (2 * π)) := by
    intro n; induction n with
    | zero => simpa using hρ_0.trans hρStar_0.symm
    | succ m ih =>
      have heq := huniq_shift (m : ℤ) (by simpa using ih) (right_mem_Icc.mpr h2pi)
      have hcast : 2 * π + ((m : ℤ) : ℝ) * (2 * π) = ((m + 1 : ℕ) : ℝ) * (2 * π) := by
        push_cast; ring
      simpa only [hcast] using heq
  have hρ_eq_neg : ∀ n : ℕ, ρ (-((n : ℝ) * (2 * π))) = ρStar (-((n : ℝ) * (2 * π))) := by
    intro n; induction n with
    | zero => simpa using hρ_0.trans hρStar_0.symm
    | succ m ih =>
      set shift : ℝ := -((m + 1 : ℕ) : ℝ) * (2 * π)
      have hsh : shift = ((-(m + 1 : ℤ) : ℤ) : ℝ) * (2 * π) := by
        dsimp only [shift]; push_cast; ring
      have hright : ρ (2 * π + shift) = ρStar (2 * π + shift) := by
        have hcast : 2 * π + shift = -((m : ℝ) * (2 * π)) := by dsimp only [shift]; push_cast; ring
        rw [hcast]; exact ih
      have hgr := ODE.norm_sol_sub_le_of_perturbed_right (v₁ := g) (v₂ := g) (s := fun _ ↦ univ)
        (a := 0) (b := 2 * π) (L := L) (δ := 0)
        (x := fun τ ↦ ρ (τ + shift)) (y := fun τ ↦ ρStar (τ + shift))
        (by fun_prop)
        (fun s _ ↦ by
          have hd : HasDerivAt (fun τ ↦ ρ (τ + shift)) (g (s + shift) (ρ (s + shift))) s := by
            simpa only [Function.comp_def, mul_one] using
              (hρ_d (s + shift)).comp s ((hasDerivAt_id' s).add_const _)
          rw [hsh, hg_per_int] at hd; rwa [← hsh] at hd)
        (fun _ _ ↦ mem_univ _)
        (by fun_prop)
        (fun s _ ↦ by
          have hd : HasDerivAt (fun τ ↦ ρStar (τ + shift))
              (g (s + shift) (ρStar (s + shift))) s := by
            simpa only [Function.comp_def, mul_one] using
              (hρStar_sol.2 (s + shift)).comp s ((hasDerivAt_id' s).add_const _)
          rw [hsh, hg_per_int] at hd; rwa [← hsh] at hd)
        (fun _ _ ↦ mem_univ _)
        (fun s hs u _ w _ ↦ (hg_lip s (Ioo_subset_Icc_self hs)).norm_sub_le u w)
        (fun _ _ ↦ by simp) 0 (left_mem_Icc.mpr h2pi)
      rw [hright, sub_self, norm_zero, gronwallBound_ε0_δ0] at hgr
      have h0 : ρ (0 + shift) = ρStar (0 + shift) := sub_eq_zero.mp (norm_le_zero_iff.mp hgr)
      simpa only [zero_add, shift, neg_mul] using h0
  have hρ_eq_all : ∀ s, ρ s = ρStar s := fun s ↦ by
    set m : ℤ := ⌊s / (2 * π)⌋
    have hfl : (m : ℝ) * (2 * π) ≤ s := (le_div_iff₀ (by positivity)).mp (Int.floor_le _)
    have hlt : s < ((m : ℝ) + 1) * (2 * π) :=
      (div_lt_iff₀ (by positivity)).mp (Int.lt_floor_add_one _)
    have hm_eq : ρ ((m : ℝ) * (2 * π)) = ρStar ((m : ℝ) * (2 * π)) := by
      cases m with
      | ofNat n => simpa using hρ_eq_pos n
      | negSucc n =>
        have hc : ((Int.negSucc n : ℤ) : ℝ) * (2 * π) = -(((n + 1 : ℕ) : ℝ) * (2 * π)) := by
          push_cast; ring
        rw [hc]; exact hρ_eq_neg (n + 1)
    have hmem : s - (m : ℝ) * (2 * π) ∈ Icc 0 (2 * π) := ⟨by linarith, by linarith⟩
    simpa only [sub_add_cancel] using huniq_shift m hm_eq hmem
  have hρStar_pos : ∀ s, 0 < ρStar s := fun s ↦ (by linarith : 0 < l / 2).trans_le (hρStar_mem s).1
  have hΔStar_cont : Continuous fun s ↦ Δ (ρStar s * cos s) (-ρStar s * sin s) :=
    hΔ_polar.comp_continuous (continuous_id.prodMk hρStar_cont) fun s ↦ ⟨mem_univ _, hρStar_mem s⟩
  have hdenStar_ne : ∀ s,
      1 - Δ (ρStar s * cos s) (-ρStar s * sin s) * cos s / ρStar s ≠ 0 :=
    fun s ↦ by linarith [(hden_mem s (ρStar s) (hρStar_mem s)).1]
  have htmap_eq : ∀ t, polarTimeMap Δ ρStar (θ t) = t - t₀ := by
    let F : ℝ → ℝ := fun t ↦ polarTimeMap Δ ρStar (θ t) - (t - t₀)
    have hF_d : ∀ t, HasDerivAt F 0 t := fun t ↦ by
      have h1 := (hasDerivAt_polarTimeMap hρStar_cont hρStar_pos hΔStar_cont hdenStar_ne (θ t)).comp
        t (hθ_d t)
      refine (h1.sub ((hasDerivAt_id' t).sub_const t₀)).congr_deriv ?_
      have hρ_t : ρStar (θ t) = Real.sqrt (ς₁ t ^ 2 + ς₁' t ^ 2) := by rw [← hρ_eq_all, hρ_eq]
      have hR_pos : 0 < Real.sqrt (ς₁ t ^ 2 + ς₁' t ^ 2) :=
        (by linarith : 0 < l / 2).trans_le (hrad t).1
      have hD_eq : 1 - Δ (ρStar (θ t) * cos (θ t)) (-ρStar (θ t) * sin (θ t)) * cos (θ t) /
          ρStar (θ t) = 1 - Δ (ς₁ t) (ς₁' t) * ς₁ t / (ς₁ t ^ 2 + ς₁' t ^ 2) := by
        rw [hρ_t, ← (hpolar t).1, ← (hpolar t).2]
        have hsq : Real.sqrt (ς₁ t ^ 2 + ς₁' t ^ 2) ^ 2 = ς₁ t ^ 2 + ς₁' t ^ 2 :=
          Real.sq_sqrt (by positivity)
        calc 1 - Δ (ς₁ t) (ς₁' t) * cos (θ t) / Real.sqrt (ς₁ t ^ 2 + ς₁' t ^ 2)
          _ = 1 - Δ (ς₁ t) (ς₁' t) * (Real.sqrt (ς₁ t ^ 2 + ς₁' t ^ 2) * cos (θ t)) /
                Real.sqrt (ς₁ t ^ 2 + ς₁' t ^ 2) ^ 2 := by field_simp [hR_pos.ne']
          _ = 1 - Δ (ς₁ t) (ς₁' t) * ς₁ t / (ς₁ t ^ 2 + ς₁' t ^ 2) := by
              rw [← (hpolar t).1, hsq]
      rw [hD_eq, inv_mul_cancel₀ (by rw [← hD_eq]; exact hdenStar_ne (θ t)), sub_self]
    have hF_const := is_const_of_deriv_eq_zero (fun t ↦ (hF_d t).differentiableAt)
      (fun t ↦ (hF_d t).deriv)
    intro t
    have h := hF_const t t₀
    dsimp only [F] at h; rw [hθ_0, polarTimeMap_zero, sub_self, sub_zero] at h; linarith
  have hθ_eq_φ : ∀ t, θ t = φ (t - t₀) := fun t ↦ by
    obtain ⟨ht_strict, -, -⟩ := polarTimeMap_strictMono_surjective hρStar_cont hρStar_pos
      hΔStar_cont fun s ↦ hden_mem s (ρStar s) (hρStar_mem s)
    exact ht_strict.injective (by rw [htmap_eq t, hφ_right])
  refine ⟨-t₀ - polarTimeMap Δ ρStar (-(π / 2)), fun t ↦ ?_⟩
  have harg : t + (-t₀ - polarTimeMap Δ ρStar (-(π / 2))) + polarTimeMap Δ ρStar (-(π / 2)) =
      t - t₀ := by ring
  rw [hς_eq, hς'_eq, harg, ← hθ_eq_φ t, ← hρ_eq_all, hρ_eq]
  exact hpolar t

/-! ### 4. Quantitative Period, Frequency, and Sinusoidal Approximation -/

/-- General $O(\varepsilon^2)$ period estimate `|polarTimeMap Δ ρ (2π) - 2π| ≤ C_T * ε²` for any
polar trajectory `ρ` of `oscillatorPert` staying in `[l/2, 2u]` within `C₁ * ε` of `ρ 0`. -/
theorem oscillator_period_approx_general {l u τ δ K_Q K_R K_S C_E B₀_c C₁ : ℝ}
    {G₂ : Fin 3 → ℝ} {G₃ : Fin 4 → ℝ} {E : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ}
    (hl : 0 < l) (hlu : l < u) (hKQ : 0 ≤ K_Q) (hKR : 0 ≤ K_R) (hKS : 0 ≤ K_S) (hCE : 0 ≤ C_E)
    (hC1 : 0 ≤ C₁)
    (hε_pos : 0 < Real.sqrt |τ|) (hε_one : Real.sqrt |τ| ≤ 1)
    (hQb : ∀ φ, |(1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))| ≤ K_Q)
    (hRb : ∀ φ, |(1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ))| ≤ K_R)
    (hSb : |Real.sign τ / Real.sqrt δ| ≤ K_S)
    (hE_bound : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
      |E (s * cos φ) (-s * sin φ)| ≤ C_E * Real.sqrt |τ| ^ 3)
    (hΔ_bd : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
      |oscillatorPert G₂ G₃ E τ δ (s * cos φ) (-s * sin φ)| ≤ B₀_c * Real.sqrt |τ|)
    (hden_mem : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
      1 - oscillatorPert G₂ G₃ E τ δ (s * cos φ) (-s * sin φ) * cos φ / s ∈ Icc (1 / 2) (3 / 2))
    (hρ_cont : Continuous ρ)
    (hΔ_cont : Continuous fun s ↦ oscillatorPert G₂ G₃ E τ δ (ρ s * cos s) (-ρ s * sin s))
    (hρ_mem : ∀ s ∈ Icc 0 (2 * π), ρ s ∈ Icc (l / 2) (2 * u))
    (hρ_close : ∀ s ∈ Icc 0 (2 * π), |ρ s - ρ 0| ≤ C₁ * Real.sqrt |τ|) :
    let ε := Real.sqrt |τ|
    let K_e := (2 * u) * K_S + (2 * u) ^ 3 * K_R + C_E
    let K_T := C₁ * K_Q + K_e / (l / 2) + 2 * B₀_c ^ 2 / (l / 2) ^ 2
    |polarTimeMap (oscillatorPert G₂ G₃ E τ δ) ρ (2 * π) - 2 * π| ≤ (2 * π * K_T) * ε ^ 2 := by
  intro ε K_e K_T
  let Δ := oscillatorPert G₂ G₃ E τ δ
  let Q : ℝ → ℝ := fun φ ↦ (1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))
  have hl' : 0 < l / 2 := by linarith
  have hu0 : 0 < u := hl.trans hlu
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  have hKe_nn : 0 ≤ K_e := by dsimp only [K_e]; positivity
  have hI0 : ∫ s in (0 : ℝ)..(2 * π), (ε * ρ 0 * Q s * cos s) = 0 := by
    have heq : (fun s ↦ ε * ρ 0 * Q s * cos s) =
        fun s ↦ (ε * ρ 0 / δ) *
          ((G₂ ⬝ᵥ monomialVec 2 (1 * cos s) ((-Real.sqrt δ) * sin s)) * cos s) := by
      ext s; dsimp only [Q]; simp only [one_mul]; ring
    rw [heq, integral_const_mul, integral_monomialVec_two_cos_eq_zero, mul_zero]
  have hf_cont : ContinuousOn
      (fun s ↦ (1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s)⁻¹) (Icc 0 (2 * π)) :=
    ContinuousOn.inv₀ (continuousOn_const.sub ((hΔ_cont.continuousOn.mul
      continuous_cos.continuousOn).div hρ_cont.continuousOn fun s hs ↦
      (hl'.trans_le (hρ_mem s hs).1).ne'))
      fun s hs ↦ by linarith [(hden_mem s (ρ s) (hρ_mem s hs)).1]
  have hg_cont : Continuous fun s ↦ (1 : ℝ) + ε * ρ 0 * Q s * cos s :=
    continuous_const.add ((continuous_const.mul (continuous_quadPolar G₂ δ)).mul continuous_cos)
  have hI1 : ∫ s in (0 : ℝ)..(2 * π), ((1 : ℝ) + ε * ρ 0 * Q s * cos s) = 2 * π := by
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume 0 (2 * π) :=
      continuous_const.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun s ↦ ε * ρ 0 * Q s * cos s) MeasureTheory.volume 0 (2 * π) :=
      ((continuous_const.mul (continuous_quadPolar G₂ δ)).mul continuous_cos).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const, hI0]
    simp
  have hdiff : polarTimeMap Δ ρ (2 * π) - 2 * π =
      ∫ s in (0 : ℝ)..(2 * π),
        ((1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s)⁻¹ -
          (1 + ε * ρ 0 * Q s * cos s)) := by
    rw [polarTimeMap_apply, intervalIntegral.integral_sub (hf_cont.intervalIntegrable_of_Icc h2pi)
      (hg_cont.intervalIntegrable _ _), hI1]
  rw [hdiff]
  have hpt : ∀ s ∈ Icc 0 (2 * π),
      |(1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s)⁻¹ -
        (1 + ε * ρ 0 * Q s * cos s)| ≤ K_T * ε ^ 2 := by
    intro s hs
    have hρm := hρ_mem s hs
    have hρ_pos : 0 < ρ s := hl'.trans_le hρm.1
    set d := Δ (ρ s * cos s) (-ρ s * sin s)
    set D := 1 - d * cos s / ρ s
    have hD_ge : 1 / 2 ≤ D := (hden_mem s (ρ s) hρm).1
    have hD_pos : 0 < D := by linarith
    set e := ε ^ 2 * (-(Real.sign τ / Real.sqrt δ) * ρ s * sin s +
        ρ s ^ 3 * ((1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos s) (-Real.sqrt δ * sin s)))) +
      E (ρ s * cos s) (-ρ s * sin s)
    have he_le : |e| ≤ K_e * ε ^ 2 :=
      abs_oscillatorPert_tail_le hl hlu hKS hCE hε_one hRb hSb hE_bound s hρm
    have hd_eq : d = ε * ρ s ^ 2 * Q s + e := by
      dsimp only [d, Δ]; rw [oscillatorPert_polar_eq]; dsimp only [ε, Q, e]; ring
    have hsplit : D⁻¹ - (1 + ε * ρ 0 * Q s * cos s) =
        ε * (ρ s - ρ 0) * Q s * cos s + (e * cos s) / ρ s +
          (d ^ 2 * cos s ^ 2) / (ρ s ^ 2 * D) := by
      have hdecomp := polar_recip_decomp (d := d) (c := cos s) (r := ρ s) hρ_pos.ne' hD_pos.ne'
      dsimp only [D]; rw [hdecomp, hd_eq]; field_simp [hρ_pos.ne']; ring
    rw [hsplit]
    have ht1 : |ε * (ρ s - ρ 0) * Q s * cos s| ≤ C₁ * K_Q * ε ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε_pos]
      have h1 : |Q s| * |cos s| ≤ K_Q :=
        (mul_le_mul (hQb s) (abs_cos_le_one s) (abs_nonneg _) hKQ).trans (by linarith)
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left (hρ_close s hs) hε_pos.le) h1
        (by positivity) (by positivity)
      linarith [show ε * (C₁ * ε) * K_Q = C₁ * K_Q * ε ^ 2 by ring,
        show ε * |ρ s - ρ 0| * |Q s| * |cos s| = ε * |ρ s - ρ 0| * (|Q s| * |cos s|) by ring]
    have ht2 : |(e * cos s) / ρ s| ≤ (K_e / (l / 2)) * ε ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos hρ_pos]
      have hnum : |e| * |cos s| ≤ K_e * ε ^ 2 :=
        (mul_le_mul he_le (abs_cos_le_one s) (abs_nonneg _) (by positivity)).trans
          (by linarith [mul_nonneg hKe_nn (sq_nonneg ε)])
      have hdiv := (div_le_div_of_nonneg_right hnum hρ_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hl' hρm.1)
      linarith [show K_e * ε ^ 2 / (l / 2) = (K_e / (l / 2)) * ε ^ 2 by ring]
    have ht3 : |(d ^ 2 * cos s ^ 2) / (ρ s ^ 2 * D)| ≤ (2 * B₀_c ^ 2 / (l / 2) ^ 2) * ε ^ 2 := by
      rw [abs_div, abs_mul, abs_pow, abs_pow, abs_mul, abs_pow, abs_of_pos hρ_pos,
        abs_of_pos hD_pos]
      have hc2 : |cos s| ^ 2 ≤ 1 := by nlinarith [abs_cos_le_one s, abs_nonneg (cos s)]
      have hd2 : |d| ^ 2 ≤ (B₀_c * ε) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd s (ρ s) hρm) 2
      have hnum : |d| ^ 2 * |cos s| ^ 2 ≤ (B₀_c * ε) ^ 2 :=
        (mul_le_mul hd2 hc2 (sq_nonneg _) (by positivity)).trans
          (by linarith [sq_nonneg (B₀_c * ε)])
      have hden : (l / 2) ^ 2 * (1 / 2) ≤ ρ s ^ 2 * D :=
        mul_le_mul (pow_le_pow_left₀ hl'.le hρm.1 2) hD_ge (by norm_num) (sq_nonneg _)
      have hdiv := (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden)
      linarith [show (B₀_c * ε) ^ 2 / ((l / 2) ^ 2 * (1 / 2)) =
        (2 * B₀_c ^ 2 / (l / 2) ^ 2) * ε ^ 2 by ring]
    have htri :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
    dsimp only [K_T]; linarith only [htri]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
    (f := fun s ↦ (1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s)⁻¹ -
      (1 + ε * ρ 0 * Q s * cos s)) (C := K_T * ε ^ 2) (fun s (hs : s ∈ uIoc (0 : ℝ) (2 * π)) ↦ by
      rw [uIoc_of_le h2pi] at hs; simpa only [Real.norm_eq_abs] using hpt s ⟨hs.1.le, hs.2⟩)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h2pi] at hnorm
  linarith [show K_T * ε ^ 2 * (2 * π) = (2 * π * K_T) * ε ^ 2 by ring]

/-- Sharp $O(\varepsilon^3)$ period and frequency expansion when the quadratic nonlinearity vanishes
(`G₂ = 0`): proves
`|T - 2π (1 + (τ / (2√δ)) (q₃ / p₃))| ≤ C_T3 * ε³` and
`|2π / T - kbmPhaseFreq τ δ p₃ q₃| ≤ C_ω3 * ε³`. -/
theorem oscillator_period_freq_approx_zero_quad
    {l u τ δ K_R K_S C_E C_rho M_q m_p : ℝ}
    {G₃ : Fin 4 → ℝ} {E : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ}
    (hl : 0 < l) (hlu : l < u) (hδ : 0 < δ)
    (hKR : 0 ≤ K_R) (hKS : 0 ≤ K_S) (hCE : 0 ≤ C_E) (hCrho : 0 ≤ C_rho)
    (hMq : 0 ≤ M_q) (hmp : 0 < m_p)
    (hε_pos : 0 < Real.sqrt |τ|) (hε_one : Real.sqrt |τ| ≤ 1)
    (hp3_lo : m_p ≤ |p3Integral G₃ δ|) (hq3_hi : |q3Integral G₃ δ| ≤ M_q)
    (hsign : Real.sign τ = Real.sign (p3Integral G₃ δ))
    (hRb : ∀ φ, |(1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ))| ≤ K_R)
    (hSb : |Real.sign τ / Real.sqrt δ| ≤ K_S)
    (hE_bound : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
      |E (s * cos φ) (-s * sin φ)| ≤ C_E * Real.sqrt |τ| ^ 3)
    (hden_mem : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
      1 - oscillatorPert 0 G₃ E τ δ (s * cos φ) (-s * sin φ) * cos φ / s ∈ Icc (1 / 2) (3 / 2))
    (hρ_cont : Continuous ρ)
    (hΔ_cont : Continuous fun s ↦ oscillatorPert 0 G₃ E τ δ (ρ s * cos s) (-ρ s * sin s))
    (hρ_mem : ∀ s ∈ Icc 0 (2 * π), ρ s ∈ Icc (l / 2) (2 * u))
    (hr₀_le : kbmSteadyRadius δ (p3Integral G₃ δ) ≤ u)
    (hρ_r₀ : ∀ s ∈ Icc 0 (2 * π),
      |ρ s - kbmSteadyRadius δ (p3Integral G₃ δ)| ≤ C_rho * Real.sqrt |τ|)
    (hT_ge : π ≤ polarTimeMap (oscillatorPert 0 G₃ E τ δ) ρ (2 * π)) :
    let ε := Real.sqrt |τ|
    let T := polarTimeMap (oscillatorPert 0 G₃ E τ δ) ρ (2 * π)
    let K_e := (2 * u) * K_S + (2 * u) ^ 3 * K_R + C_E
    let K_T3 := 3 * u * C_rho * K_R + C_E / (l / 2) + 2 * K_e ^ 2 / (l / 2) ^ 2
    let A_α := (K_S / 2) * (M_q / m_p)
    let C_T3 := 2 * π * K_T3
    let C_ω3 := 2 * A_α ^ 2 + (C_T3 / π) * (1 + A_α)
    |T - 2 * π * (1 + (τ / (2 * Real.sqrt δ)) * (q3Integral G₃ δ / p3Integral G₃ δ))| ≤
        C_T3 * ε ^ 3 ∧
    |2 * π / T - kbmPhaseFreq τ δ (p3Integral G₃ δ) (q3Integral G₃ δ)| ≤ C_ω3 * ε ^ 3 := by
  intro ε T K_e K_T3 A_α C_T3 C_ω3
  let Δ := oscillatorPert 0 G₃ E τ δ
  let R : ℝ → ℝ := fun φ ↦ (1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ))
  set r₀ := kbmSteadyRadius δ (p3Integral G₃ δ)
  have hl' : 0 < l / 2 := by linarith
  have hu0 : 0 < u := hl.trans hlu
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  have hsδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hp3_ne : p3Integral G₃ δ ≠ 0 := abs_pos.mp (hmp.trans_le hp3_lo)
  have hr₀_nn : 0 ≤ r₀ := by dsimp only [r₀]; rw [kbmSteadyRadius_apply]; exact Real.sqrt_nonneg _
  have hr₀_sq : r₀ ^ 2 = Real.sqrt δ / (2 * |p3Integral G₃ δ|) := by
    dsimp only [r₀]; rw [kbmSteadyRadius_apply]; exact Real.sq_sqrt (by positivity)
  have hε_sq : ε ^ 2 = |τ| := Real.sq_sqrt (abs_nonneg τ)
  have hKe_nn : 0 ≤ K_e := by dsimp only [K_e]; positivity
  have hKT3_nn : 0 ≤ K_T3 := by dsimp only [K_T3]; positivity
  have hCT3_nn : 0 ≤ C_T3 := by dsimp only [C_T3]; positivity
  have hAα_nn : 0 ≤ A_α := by dsimp only [A_α]; positivity
  have hsign_ratio : |τ| / |p3Integral G₃ δ| = τ / p3Integral G₃ δ := by
    have hs_ne : Real.sign (p3Integral G₃ δ) ≠ 0 := by
      rcases lt_or_gt_of_ne hp3_ne with h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    calc |τ| / |p3Integral G₃ δ|
      _ = (Real.sign (p3Integral G₃ δ) * |τ|) /
            (Real.sign (p3Integral G₃ δ) * |p3Integral G₃ δ|) := (mul_div_mul_left _ _ hs_ne).symm
      _ = (Real.sign τ * |τ|) / (Real.sign (p3Integral G₃ δ) * |p3Integral G₃ δ|) := by rw [hsign]
      _ = τ / p3Integral G₃ δ := by rw [sign_mul_abs, sign_mul_abs]
  have hlead_val : 2 * π * ε ^ 2 * r₀ ^ 2 * (q3Integral G₃ δ / δ) =
      2 * π * ((τ / (2 * Real.sqrt δ)) * (q3Integral G₃ δ / p3Integral G₃ δ)) := by
    rw [hε_sq, hr₀_sq]
    have hsq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
    calc 2 * π * |τ| * (Real.sqrt δ / (2 * |p3Integral G₃ δ|)) * (q3Integral G₃ δ / δ)
      _ = 2 * π * ((|τ| / |p3Integral G₃ δ|) * (Real.sqrt δ / (2 * δ)) * q3Integral G₃ δ) := by
          field_simp [hδ.ne', hp3_ne, abs_ne_zero.mpr hp3_ne]
      _ = 2 * π * ((τ / p3Integral G₃ δ) * (Real.sqrt δ / (2 * Real.sqrt δ ^ 2)) *
            q3Integral G₃ δ) := by rw [hsign_ratio, hsq]
      _ = 2 * π * ((τ / (2 * Real.sqrt δ)) * (q3Integral G₃ δ / p3Integral G₃ δ)) := by
          field_simp [hsδ_pos.ne', hp3_ne]
  let I_t : ℝ → ℝ := fun s ↦
    1 + ε ^ 2 * (-(Real.sign τ / Real.sqrt δ) * sin s * cos s + r₀ ^ 2 * R s * cos s)
  have hI_cont : Continuous I_t := continuous_const.add (continuous_const.mul
    (((continuous_const.mul continuous_sin).mul continuous_cos).add
      ((continuous_const.mul (continuous_cubicPolar G₃ δ)).mul continuous_cos)))
  have hI_int : ∫ s in (0 : ℝ)..(2 * π), I_t s =
      2 * π * (1 + (τ / (2 * Real.sqrt δ)) * (q3Integral G₃ δ / p3Integral G₃ δ)) := by
    have hsc : ∫ s in (0 : ℝ)..(2 * π), sin s * cos s = 0 := by
      have hderiv : ∀ s, HasDerivAt (fun x ↦ sin x ^ 2 / 2) (sin s * cos s) s := fun s ↦
        (((hasDerivAt_sin s).pow 2).div_const 2).congr_deriv (by push_cast; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        ((continuous_sin.mul continuous_cos).intervalIntegrable _ _)]
      simp [sin_two_pi]
    have hR_int : ∫ s in (0 : ℝ)..(2 * π), R s * cos s = 2 * π * (q3Integral G₃ δ / δ) := by
      have heq : (fun s ↦ R s * cos s) =
          fun s ↦ (1 / δ) * ((G₃ ⬝ᵥ monomialVec 3 (cos s) (-Real.sqrt δ * sin s)) * cos s) := by
        ext s; dsimp only [R]; ring
      rw [heq, integral_const_mul, q3Integral_apply]; field_simp [pi_ne_zero, hδ.ne']
    have hc_a : Continuous fun s ↦ -(Real.sign τ / Real.sqrt δ) * sin s * cos s :=
      (continuous_const.mul continuous_sin).mul continuous_cos
    have hc_b : Continuous fun s ↦ r₀ ^ 2 * R s * cos s :=
      (continuous_const.mul (continuous_cubicPolar G₃ δ)).mul continuous_cos
    have h1 : ∫ s in (0 : ℝ)..(2 * π), (-(Real.sign τ / Real.sqrt δ) * sin s * cos s) = 0 := by
      rw [show (fun s ↦ -(Real.sign τ / Real.sqrt δ) * sin s * cos s) =
        fun s ↦ (-(Real.sign τ / Real.sqrt δ)) * (sin s * cos s) by ext s; ring,
        integral_const_mul, hsc, mul_zero]
    have h2 : ∫ s in (0 : ℝ)..(2 * π), (r₀ ^ 2 * R s * cos s) =
        r₀ ^ 2 * (2 * π * (q3Integral G₃ δ / δ)) := by
      rw [show (fun s ↦ r₀ ^ 2 * R s * cos s) = fun s ↦ r₀ ^ 2 * (R s * cos s) by ext s; ring,
        integral_const_mul, hR_int]
    have h3 : ∫ s in (0 : ℝ)..(2 * π),
        ε ^ 2 * (-(Real.sign τ / Real.sqrt δ) * sin s * cos s + r₀ ^ 2 * R s * cos s) =
        2 * π * ((τ / (2 * Real.sqrt δ)) * (q3Integral G₃ δ / p3Integral G₃ δ)) := by
      rw [integral_const_mul,
        intervalIntegral.integral_add (hc_a.intervalIntegrable _ _) (hc_b.intervalIntegrable _ _),
        h1, h2, zero_add]
      linarith only [hlead_val, show ε ^ 2 * (r₀ ^ 2 * (2 * π * (q3Integral G₃ δ / δ))) =
        2 * π * ε ^ 2 * r₀ ^ 2 * (q3Integral G₃ δ / δ) by ring]
    have hi_one : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume 0 (2 * π) :=
      continuous_const.intervalIntegrable _ _
    have hi_rem : IntervalIntegrable
        (fun s ↦ ε ^ 2 * (-(Real.sign τ / Real.sqrt δ) * sin s * cos s + r₀ ^ 2 * R s * cos s))
        MeasureTheory.volume 0 (2 * π) :=
      (continuous_const.mul (hc_a.add hc_b)).intervalIntegrable _ _
    dsimp only [I_t]
    rw [intervalIntegral.integral_add hi_one hi_rem, intervalIntegral.integral_const, h3]
    simp only [sub_zero, smul_eq_mul, mul_one]; ring
  have hf_cont : ContinuousOn
      (fun s ↦ (1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s)⁻¹) (Icc 0 (2 * π)) :=
    ContinuousOn.inv₀ (continuousOn_const.sub ((hΔ_cont.continuousOn.mul
      continuous_cos.continuousOn).div hρ_cont.continuousOn fun s hs ↦
      (hl'.trans_le (hρ_mem s hs).1).ne'))
      fun s hs ↦ by linarith [(hden_mem s (ρ s) (hρ_mem s hs)).1]
  have hT_diff : T - 2 * π * (1 + (τ / (2 * Real.sqrt δ)) *
        (q3Integral G₃ δ / p3Integral G₃ δ)) =
      ∫ s in (0 : ℝ)..(2 * π),
        ((1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s)⁻¹ - I_t s) := by
    rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable_of_Icc h2pi)
      (hI_cont.intervalIntegrable _ _), hI_int]; rfl
  have hε4 : ε ^ 4 ≤ ε ^ 3 := by
    calc ε ^ 4 = ε ^ 3 * ε := by ring
      _ ≤ ε ^ 3 * 1 := mul_le_mul_of_nonneg_left hε_one (pow_nonneg hε_pos.le 3)
      _ = ε ^ 3 := mul_one _
  have hpt : ∀ s ∈ Icc 0 (2 * π),
      |(1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s)⁻¹ - I_t s| ≤ K_T3 * ε ^ 3 := by
    intro s hs
    have hρm := hρ_mem s hs
    have hρ_pos : 0 < ρ s := hl'.trans_le hρm.1
    set d := Δ (ρ s * cos s) (-ρ s * sin s)
    set D := 1 - d * cos s / ρ s
    have hD_ge : 1 / 2 ≤ D := (hden_mem s (ρ s) hρm).1
    have hD_pos : 0 < D := by linarith only [hD_ge]
    have hd_eq : d = ε ^ 2 * (-(Real.sign τ / Real.sqrt δ) * ρ s * sin s + ρ s ^ 3 * R s) +
        E (ρ s * cos s) (-ρ s * sin s) := by
      dsimp only [d, Δ]; rw [oscillatorPert_polar_eq]
      simp only [zero_dotProduct, mul_zero, zero_add]; rfl
    have hd_le : |d| ≤ K_e * ε ^ 2 := by
      rw [hd_eq]; exact abs_oscillatorPert_tail_le hl hlu hKS hCE hε_one hRb hSb hE_bound s hρm
    have hsplit : D⁻¹ - I_t s =
        ε ^ 2 * (ρ s ^ 2 - r₀ ^ 2) * R s * cos s +
        (E (ρ s * cos s) (-ρ s * sin s) * cos s) / ρ s +
        (d ^ 2 * cos s ^ 2) / (ρ s ^ 2 * D) := by
      have hdecomp := polar_recip_decomp (d := d) (c := cos s) (r := ρ s) hρ_pos.ne' hD_pos.ne'
      dsimp only [D, I_t]; rw [hdecomp, hd_eq]; field_simp [hρ_pos.ne']; ring
    rw [hsplit]
    have ht1 : |ε ^ 2 * (ρ s ^ 2 - r₀ ^ 2) * R s * cos s| ≤ 3 * u * C_rho * K_R * ε ^ 3 := by
      rw [show ρ s ^ 2 - r₀ ^ 2 = (ρ s + r₀) * (ρ s - r₀) by ring, abs_mul, abs_mul, abs_mul,
        abs_mul, abs_of_nonneg (sq_nonneg ε),
        abs_of_pos (by linarith only [hρ_pos, hr₀_nn] : 0 < ρ s + r₀)]
      have hrc : |R s| * |cos s| ≤ K_R :=
        (mul_le_mul (hRb s) (abs_cos_le_one s) (abs_nonneg _) hKR).trans (by linarith only [hKR])
      have h1 : (ρ s + r₀) * |ρ s - r₀| ≤ (3 * u) * (C_rho * ε) :=
        mul_le_mul (by linarith only [hρm.2, hr₀_le]) (hρ_r₀ s hs) (abs_nonneg _)
          (by linarith only [hu0])
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)) hrc
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg (sq_nonneg ε)
          (mul_nonneg (by linarith only [hu0]) (mul_nonneg hCrho hε_pos.le)))
      linarith only [h2,
        show ε ^ 2 * (ρ s + r₀) * |ρ s - r₀| * |R s| * |cos s| =
          ε ^ 2 * ((ρ s + r₀) * |ρ s - r₀|) * (|R s| * |cos s|) by ring,
        show ε ^ 2 * (3 * u * (C_rho * ε)) * K_R = 3 * u * C_rho * K_R * ε ^ 3 by ring]
    have ht2 : |(E (ρ s * cos s) (-ρ s * sin s) * cos s) / ρ s| ≤ (C_E / (l / 2)) * ε ^ 3 := by
      rw [abs_div, abs_mul, abs_of_pos hρ_pos]
      have hce3 : 0 ≤ C_E * ε ^ 3 := mul_nonneg hCE (pow_nonneg hε_pos.le 3)
      have hnum : |E (ρ s * cos s) (-ρ s * sin s)| * |cos s| ≤ C_E * ε ^ 3 :=
        (mul_le_mul (hE_bound s (ρ s) hρm) (abs_cos_le_one s) (abs_nonneg _) hce3).trans
          (by linarith only [hce3])
      have hdiv := (div_le_div_of_nonneg_right hnum hρ_pos.le).trans
        (div_le_div_of_nonneg_left hce3 hl' hρm.1)
      linarith only [hdiv, show C_E * ε ^ 3 / (l / 2) = (C_E / (l / 2)) * ε ^ 3 by ring]
    have ht3 : |(d ^ 2 * cos s ^ 2) / (ρ s ^ 2 * D)| ≤ (2 * K_e ^ 2 / (l / 2) ^ 2) * ε ^ 3 := by
      rw [abs_div, abs_mul, abs_pow, abs_pow, abs_mul, abs_pow, abs_of_pos hρ_pos,
        abs_of_pos hD_pos]
      have hc2 : |cos s| ^ 2 ≤ 1 := by nlinarith only [abs_cos_le_one s, abs_nonneg (cos s)]
      have hd2 : |d| ^ 2 ≤ (K_e * ε ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd_le 2
      have hnum : |d| ^ 2 * |cos s| ^ 2 ≤ (K_e * ε ^ 2) ^ 2 :=
        (mul_le_mul hd2 hc2 (sq_nonneg _) (sq_nonneg _)).trans
          (by linarith only [sq_nonneg (K_e * ε ^ 2)])
      have hden : (l / 2) ^ 2 * (1 / 2) ≤ ρ s ^ 2 * D :=
        mul_le_mul (pow_le_pow_left₀ hl'.le hρm.1 2) hD_ge (by norm_num) (sq_nonneg _)
      have hdiv := (div_le_div_of_nonneg_right hnum (mul_nonneg (sq_nonneg _) hD_pos.le)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (sq_pos_of_pos hl') (by norm_num)) hden)
      calc |d| ^ 2 * |cos s| ^ 2 / (ρ s ^ 2 * D)
        _ ≤ (K_e * ε ^ 2) ^ 2 / ((l / 2) ^ 2 * (1 / 2)) := hdiv
        _ = (2 * K_e ^ 2 / (l / 2) ^ 2) * ε ^ 4 := by ring
        _ ≤ (2 * K_e ^ 2 / (l / 2) ^ 2) * ε ^ 3 :=
            mul_le_mul_of_nonneg_left hε4 (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg K_e))
              (sq_nonneg _))
    have htri :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
    dsimp only [K_T3]; linarith only [htri]
  have hT_bd : |T - 2 * π * (1 + (τ / (2 * Real.sqrt δ)) *
        (q3Integral G₃ δ / p3Integral G₃ δ))| ≤ C_T3 * ε ^ 3 := by
    rw [hT_diff]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
      (f := fun s ↦ (1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s)⁻¹ - I_t s)
      (C := K_T3 * ε ^ 3) (fun s (hs : s ∈ uIoc (0 : ℝ) (2 * π)) ↦ by
        rw [uIoc_of_le h2pi] at hs; simpa only [Real.norm_eq_abs] using hpt s ⟨hs.1.le, hs.2⟩)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h2pi] at hnorm
    dsimp only [C_T3]; linarith only [hnorm,
      show K_T3 * ε ^ 3 * (2 * π) = (2 * π * K_T3) * ε ^ 3 by ring]
  refine ⟨hT_bd, ?_⟩
  set α := (τ / (2 * Real.sqrt δ)) * (q3Integral G₃ δ / p3Integral G₃ δ)
  have hα_bd : |α| ≤ A_α * ε ^ 2 := by
    dsimp only [α, A_α]
    rw [abs_mul, abs_div, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt δ), ← hε_sq]
    have h1 : 1 / Real.sqrt δ ≤ K_S := by
      have hτ0 : τ ≠ 0 := by
        intro h0; rw [h0, abs_zero, Real.sqrt_zero] at hε_pos; exact lt_irrefl 0 hε_pos
      have hsign_abs : |Real.sign τ| = 1 := by
        rcases lt_or_gt_of_ne hτ0 with h | h
        · rw [Real.sign_of_neg h]; norm_num
        · rw [Real.sign_of_pos h]; norm_num
      rwa [abs_div, hsign_abs, abs_of_pos hsδ_pos] at hSb
    have h2 : |q3Integral G₃ δ| / |p3Integral G₃ δ| ≤ M_q / m_p :=
      (div_le_div_of_nonneg_right hq3_hi (abs_nonneg _)).trans
        (div_le_div_of_nonneg_left hMq hmp hp3_lo)
    have h3 : ε ^ 2 / (2 * Real.sqrt δ) ≤ (K_S / 2) * ε ^ 2 := by
      have : 1 / (2 * Real.sqrt δ) ≤ K_S / 2 := by
        rw [show 1 / (2 * Real.sqrt δ) = (1 / Real.sqrt δ) / 2 by ring]
        exact div_le_div_of_nonneg_right h1 two_pos.le
      calc ε ^ 2 / (2 * Real.sqrt δ) = (1 / (2 * Real.sqrt δ)) * ε ^ 2 := by ring
        _ ≤ (K_S / 2) * ε ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg ε)
    have hm := mul_le_mul h3 h2 (by positivity) (by positivity)
    linarith [show (K_S / 2) * ε ^ 2 * (M_q / m_p) = K_S / 2 * (M_q / m_p) * ε ^ 2 by ring]
  have hT_pos : 0 < T := pi_pos.trans_le hT_ge
  rw [kbmPhaseFreq_apply]
  have halg : 2 * π / T - (1 - α) =
      (2 * π * α ^ 2 - (T - 2 * π * (1 + α)) * (1 - α)) / T := by
    field_simp [hT_pos.ne']; ring
  rw [halg, abs_div, abs_of_pos hT_pos]
  have hterm1 : |2 * π * α ^ 2| ≤ 2 * π * A_α ^ 2 * ε ^ 3 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π), abs_pow]
    calc 2 * π * |α| ^ 2 ≤ 2 * π * (A_α * ε ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hα_bd 2) h2pi
      _ = 2 * π * A_α ^ 2 * ε ^ 4 := by ring
      _ ≤ 2 * π * A_α ^ 2 * ε ^ 3 :=
          mul_le_mul_of_nonneg_left hε4 (mul_nonneg h2pi (sq_nonneg A_α))
  have h1α : |1 - α| ≤ 1 + A_α := by
    have hε2_1 : ε ^ 2 ≤ 1 := by nlinarith only [hε_pos, hε_one]
    have hα1 : |α| ≤ A_α := hα_bd.trans (by nlinarith only [hAα_nn, hε2_1])
    linarith only [hα1, abs_sub (1 : ℝ) α, abs_one (α := ℝ)]
  have hterm2 : |(T - 2 * π * (1 + α)) * (1 - α)| ≤ C_T3 * (1 + A_α) * ε ^ 3 := by
    rw [abs_mul]
    have hm := mul_le_mul hT_bd h1α (abs_nonneg _) (mul_nonneg hCT3_nn (pow_nonneg hε_pos.le 3))
    linarith only [hm, show C_T3 * ε ^ 3 * (1 + A_α) = C_T3 * (1 + A_α) * ε ^ 3 by ring]
  have hnum : |2 * π * α ^ 2 - (T - 2 * π * (1 + α)) * (1 - α)| ≤
      (2 * π * A_α ^ 2 + C_T3 * (1 + A_α)) * ε ^ 3 := by
    have htri := (abs_sub (2 * π * α ^ 2) ((T - 2 * π * (1 + α)) * (1 - α))).trans
      (add_le_add hterm1 hterm2)
    linarith only [htri]
  have hnn_rhs : 0 ≤ (2 * π * A_α ^ 2 + C_T3 * (1 + A_α)) * ε ^ 3 :=
    mul_nonneg (add_nonneg (mul_nonneg h2pi (sq_nonneg A_α))
      (mul_nonneg hCT3_nn (by linarith only [hAα_nn]))) (pow_nonneg hε_pos.le 3)
  have hdiv := (div_le_div_of_nonneg_right hnum hT_pos.le).trans
    (div_le_div_of_nonneg_left hnn_rhs pi_pos hT_ge)
  refine hdiv.trans_eq ?_
  dsimp only [C_ω3]; field_simp [pi_ne_zero]

/-- Sinusoidal waveform approximation on `[0, T_max]` for the lifted periodic solution `(ς, ς')`
and any frequency `ω` satisfying `|ω - 1| ≤ M_ω * ε²`. -/
theorem oscillator_sinusoidal_approx
    {Δ : ℝ → ℝ → ℝ} {ρ φ ς ς' : ℝ → ℝ} {l u r₀ B₀_c C_rad T_max M_ω ε : ℝ}
    (hl : 0 < l) (hr₀_nn : 0 ≤ r₀) (hr₀_le : r₀ ≤ u)
    (hB0 : 0 ≤ B₀_c) (hMω : 0 ≤ M_ω)
    (hε_pos : 0 < ε) (hε_one : ε ≤ 1)
    (hρ_cont : Continuous ρ)
    (hρ_mem : ∀ s, ρ s ∈ Icc (l / 2) (2 * u))
    (hρ_r₀ : ∀ s, |ρ s - r₀| ≤ C_rad * ε)
    (hΔ_cont : Continuous fun s ↦ Δ (ρ s * cos s) (-ρ s * sin s))
    (hΔ_bd : ∀ s, |Δ (ρ s * cos s) (-ρ s * sin s)| ≤ B₀_c * ε)
    (hden_mem : ∀ s, 1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s ∈ Icc (1 / 2) (3 / 2))
    (hφ_right : ∀ t, polarTimeMap Δ ρ (φ t) = t)
    (hς_eq : ∀ t, ς t = ρ (φ (t + polarTimeMap Δ ρ (-(π / 2)))) *
      cos (φ (t + polarTimeMap Δ ρ (-(π / 2)))))
    (hς'_eq : ∀ t, ς' t = -ρ (φ (t + polarTimeMap Δ ρ (-(π / 2)))) *
      sin (φ (t + polarTimeMap Δ ρ (-(π / 2)))))
    {ω : ℝ} (hω : |ω - 1| ≤ M_ω * ε ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 T_max) :
    let C_approx := C_rad + u * ((3 * B₀_c / (l / 2) + M_ω) * T_max + M_ω)
    |ς t - r₀ * sin (ω * t)| ≤ C_approx * ε ∧
    |ς' t - r₀ * ω * cos (ω * t)| ≤ C_approx * ε := by
  intro C_approx
  have hl' : 0 < l / 2 := by linarith
  have hρ_pos : ∀ s, 0 < ρ s := fun s ↦ hl'.trans_le (hρ_mem s).1
  have hden_ne : ∀ s, 1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s ≠ 0 :=
    fun s ↦ by linarith [(hden_mem s).1]
  obtain ⟨ht_strict, -, ht_bounds⟩ :=
    polarTimeMap_strictMono_surjective hρ_cont hρ_pos hΔ_cont hden_mem
  set t₀ := polarTimeMap Δ ρ (-(π / 2))
  set θ := φ (t + t₀)
  have hθ_ge : -(π / 2) ≤ θ := by
    by_contra hlt; push Not at hlt
    have h1 := ht_strict hlt; rw [hφ_right] at h1; linarith [ht.1]
  have hθ_len : θ + π / 2 ≤ (3 / 2) * T_max := by
    have hb := (ht_bounds (-(π / 2)) θ hθ_ge).1; rw [hφ_right] at hb; dsimp only [t₀] at hb
    linarith [ht.2]
  have hinv_diff : ∀ s,
      |(1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s)⁻¹ - 1| ≤
        (2 * B₀_c / (l / 2)) * ε := fun s ↦ by
    set d := Δ (ρ s * cos s) (-ρ s * sin s)
    set D := 1 - d * cos s / ρ s
    have hD_ge : 1 / 2 ≤ D := (hden_mem s).1
    have hD_pos : 0 < D := by linarith
    have heq : D⁻¹ - 1 = (d * cos s / ρ s) / D := by
      have hne : D ≠ 0 := hD_pos.ne'
      rw [← sub_eq_zero]
      have h1 : D⁻¹ - 1 - (d * cos s / ρ s) / D = (1 - D - d * cos s / ρ s) / D := by
        field_simp [hne]
      rw [h1]; dsimp only [D]; ring
    rw [heq, abs_div, abs_of_pos hD_pos, abs_div, abs_mul, abs_of_pos (hρ_pos s)]
    have h1 : |d| * |cos s| ≤ B₀_c * ε :=
      (mul_le_mul (hΔ_bd s) (abs_cos_le_one s) (abs_nonneg _) (by positivity)).trans
        (by linarith [mul_nonneg hB0 hε_pos.le])
    have h2 : |d| * |cos s| / ρ s ≤ (B₀_c * ε) / (l / 2) :=
      (div_le_div_of_nonneg_right h1 (hρ_pos s).le).trans
        (div_le_div_of_nonneg_left (by positivity) hl' (hρ_mem s).1)
    have h3 := (div_le_div_of_nonneg_right h2 hD_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 1 / 2) hD_ge)
    linarith [show B₀_c * ε / (l / 2) / (1 / 2) = (2 * B₀_c / (l / 2)) * ε by ring]
  have hθ_t_diff : |θ - (t - π / 2)| ≤ (3 * B₀_c / (l / 2)) * T_max * ε := by
    have hcont := continuous_polarTimeIntegrand hρ_cont hρ_pos hΔ_cont hden_ne
    have hftc : t = ∫ s in (-(π / 2))..θ,
        (1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s)⁻¹ := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_polarTimeMap hρ_cont hρ_pos hΔ_cont hden_ne s)
        (hcont.intervalIntegrable (-(π / 2)) θ)
      rw [hφ_right] at h; linarith
    have hsub : t - (θ + π / 2) = ∫ s in (-(π / 2))..θ,
        ((1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s)⁻¹ - 1) := by
      rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, ← hftc]
      simp only [smul_eq_mul, mul_one]; ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(π / 2)) (b := θ)
      (f := fun s ↦ (1 - Δ (ρ s * cos s) (-ρ s * sin s) * cos s / ρ s)⁻¹ - 1)
      (C := (2 * B₀_c / (l / 2)) * ε) fun s _ ↦ by
        simpa only [Real.norm_eq_abs] using hinv_diff s
    rw [Real.norm_eq_abs, ← hsub, abs_of_nonneg (by linarith : 0 ≤ θ - -(π / 2))] at hnorm
    rw [show θ - (t - π / 2) = -(t - (θ + π / 2)) by ring, abs_neg]
    calc |t - (θ + π / 2)| ≤ (2 * B₀_c / (l / 2)) * ε * (θ - -(π / 2)) := hnorm
      _ ≤ (2 * B₀_c / (l / 2)) * ε * ((3 / 2) * T_max) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (3 * B₀_c / (l / 2)) * T_max * ε := by ring
  have hω_le : |ω - 1| ≤ M_ω * ε := hω.trans (mul_le_mul_of_nonneg_left (by nlinarith) hMω)
  have hphase : |θ - (ω * t - π / 2)| ≤ (3 * B₀_c / (l / 2) + M_ω) * T_max * ε := by
    rw [show θ - (ω * t - π / 2) = (θ - (t - π / 2)) - (ω - 1) * t by ring]
    have h2 : |(ω - 1) * t| ≤ M_ω * T_max * ε := by
      rw [abs_mul, abs_of_nonneg ht.1]
      linarith [mul_le_mul hω_le ht.2 ht.1 (by positivity),
        show M_ω * ε * T_max = M_ω * T_max * ε by ring]
    linarith [(abs_sub _ _).trans (add_le_add hθ_t_diff h2)]
  have hcos_lip : |cos θ - cos (ω * t - π / 2)| ≤ |θ - (ω * t - π / 2)| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      Real.lipschitzWith_cos.dist_le_mul θ (ω * t - π / 2)
  have hsin_lip : |sin θ - sin (ω * t - π / 2)| ≤ |θ - (ω * t - π / 2)| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      Real.lipschitzWith_sin.dist_le_mul θ (ω * t - π / 2)
  have hrad_bd : |ρ θ - r₀| ≤ C_rad * ε := hρ_r₀ θ
  have hCrad_nn : 0 ≤ C_rad * ε := (abs_nonneg _).trans hrad_bd
  have hu_nn : 0 ≤ u := hr₀_nn.trans hr₀_le
  constructor
  · rw [hς_eq t, ← cos_sub_pi_div_two (ω * t),
      show ρ θ * cos θ - r₀ * cos (ω * t - π / 2) =
        (ρ θ - r₀) * cos θ + r₀ * (cos θ - cos (ω * t - π / 2)) by ring]
    have h1 : |(ρ θ - r₀) * cos θ| ≤ C_rad * ε := by
      rw [abs_mul]; exact (mul_le_mul hrad_bd (abs_cos_le_one θ) (abs_nonneg _) hCrad_nn).trans
        (by linarith)
    have h2 : |r₀ * (cos θ - cos (ω * t - π / 2))| ≤
        u * ((3 * B₀_c / (l / 2) + M_ω) * T_max) * ε := by
      rw [abs_mul, abs_of_nonneg hr₀_nn]
      linarith [mul_le_mul hr₀_le (hcos_lip.trans hphase) (abs_nonneg _) hu_nn,
        show u * ((3 * B₀_c / (l / 2) + M_ω) * T_max * ε) =
          u * ((3 * B₀_c / (l / 2) + M_ω) * T_max) * ε by ring]
    have hm_nn : 0 ≤ u * M_ω * ε := by positivity
    dsimp only [C_approx]; linarith [(abs_add_le _ _).trans (add_le_add h1 h2)]
  · rw [hς'_eq t]
    have hsin_id : cos (ω * t) = -sin (ω * t - π / 2) := by rw [sin_sub_pi_div_two, neg_neg]
    rw [show -ρ θ * sin θ - r₀ * ω * cos (ω * t) =
      -(ρ θ - r₀) * sin θ - r₀ * (sin θ - sin (ω * t - π / 2)) -
        r₀ * (ω - 1) * cos (ω * t) by rw [hsin_id]; ring]
    have h1 : |-(ρ θ - r₀) * sin θ| ≤ C_rad * ε := by
      rw [abs_mul, abs_neg]; exact (mul_le_mul hrad_bd (abs_sin_le_one θ) (abs_nonneg _)
        hCrad_nn).trans (by linarith)
    have h2 : |r₀ * (sin θ - sin (ω * t - π / 2))| ≤
        u * ((3 * B₀_c / (l / 2) + M_ω) * T_max) * ε := by
      rw [abs_mul, abs_of_nonneg hr₀_nn]
      linarith [mul_le_mul hr₀_le (hsin_lip.trans hphase) (abs_nonneg _) hu_nn,
        show u * ((3 * B₀_c / (l / 2) + M_ω) * T_max * ε) =
          u * ((3 * B₀_c / (l / 2) + M_ω) * T_max) * ε by ring]
    have h3 : |r₀ * (ω - 1) * cos (ω * t)| ≤ u * M_ω * ε := by
      rw [abs_mul, abs_mul, abs_of_nonneg hr₀_nn]
      have ha := mul_le_mul hr₀_le hω_le (abs_nonneg _) hu_nn
      linarith [mul_le_mul ha (abs_cos_le_one (ω * t)) (abs_nonneg _) (by positivity),
        show u * (M_ω * ε) * 1 = u * M_ω * ε by ring]
    dsimp only [C_approx]
    linarith [(abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)]

end Papers.arxiv_2504_00268

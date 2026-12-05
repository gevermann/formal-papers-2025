module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Korman, Yi Li, "Nonlinear
   oscillators at resonance with periodic forcing", arXiv:2512.14940,
   https://arxiv.org/abs/2512.14940v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14940.NecessityAndUnboundedness
public import Papers.arxiv_2512_14940.LazerLeachExistence
public import Papers.arxiv_2512_14940.KormanLiExistence
public import Papers.arxiv_2512_14940.NonSufficiencyCounterexample

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Joint-Hypothesis Non-Vacuity Witnesses for Forced Resonant Oscillators

This module provides unconditional, non-degenerate, standard-Lean-axioms joint-hypothesis
non-vacuity witnesses for every headline theorem and proposition in the formalization of
Philip Korman and Yi Li, *"Nonlinear oscillators at resonance with periodic forcing"*
(`arXiv:2512.14940v1`, *Quarterly of Applied Mathematics* 2025, Vol. 83, No. 3, 573–579).

Concrete nonlinearities used across the witnesses:
- `f(z) = (1 + z^2)⁻¹`, whose Liénard primitive `F(z) = ∫_0^z (1 + s^2)⁻¹ ds` equals
  `Real.arctan z` (strictly increasing, `1`-Lipschitz, with finite limits `±π/2` at `±∞`),
- `g = Real.arctan` (smooth, `1`-Lipschitz, `HasFiniteLimitsBetween Real.arctan (-π/2) (π/2)`),
- `g = Real.sin` (bounded with `inf = -1 < 1 = sup` and no limits at `±∞`, illustrating the
  oscillating-nonlinearity generalization of Propositions 4 and 6).

## Main declarations

- `Papers.arxiv_2512_14940.hasFiniteLimitsBetween_arctan`
- `Papers.arxiv_2512_14940.hasFiniteLimitsBetween_lienardPrimitive_inv_one_add_sq`
- `Papers.arxiv_2512_14940.prop_necessary_condition_witness`
- `Papers.arxiv_2512_14940.prop_necessary_condition_bdd_witness`
- `Papers.arxiv_2512_14940.thm_lazer_leach_witness`
- `Papers.arxiv_2512_14940.thm_lazer_korman_li_witness`
- `Papers.arxiv_2512_14940.prop_condition_not_sufficient_witness`
- `Papers.arxiv_2512_14940.lemma_interval_energy_bound_witness`
- `Papers.arxiv_2512_14940.prop_unbounded_solutions_limits_witness`
- `Papers.arxiv_2512_14940.prop_unbounded_solutions_sup_inf_witness`
- `Papers.arxiv_2512_14940.prop_poincare_map_divergence_witness`
- `Papers.arxiv_2512_14940.prop_alonso_ortega_discrete_witness`

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory PaperLib Set Topology

namespace Papers.arxiv_2512_14940

/-! ### 1. Private Analytic Helpers for Concrete Nonlinearities and Forcings -/

private lemma continuous_inv_one_add_sq : Continuous (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) :=
  Continuous.inv₀ (continuous_const.add (continuous_id.pow 2)) fun z ↦ by positivity

private lemma lienardPrimitive_inv_one_add_sq (z : ℝ) :
    ODE.lienardPrimitive (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) z = Real.arctan z := by
  rw [ODE.lienardPrimitive_apply]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Real.arctan) (f' := fun s : ℝ ↦ (1 + s ^ 2)⁻¹)
    (fun s _ ↦ by simpa [one_div] using Real.hasDerivAt_arctan s)
    (continuous_inv_one_add_sq.intervalIntegrable 0 z)
  rw [hftc, Real.arctan_zero, sub_zero]

private lemma lipschitz_arctan (x₁ x₂ : ℝ) :
    |Real.arctan x₁ - Real.arctan x₂| ≤ 1 * |x₁ - x₂| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
    (f := Real.arctan) (f' := fun z : ℝ ↦ (1 + z ^ 2)⁻¹) (C := 1)
    (fun z _ ↦ HasDerivAt.hasDerivWithinAt
      (by simpa [one_div] using Real.hasDerivAt_arctan z))
    (fun z _ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1 + z ^ 2)⁻¹)]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg z]))
    convex_univ (mem_univ x₂) (mem_univ x₁)
  simpa [Real.norm_eq_abs] using h

private lemma lipschitz_sin (x₁ x₂ : ℝ) :
    |Real.sin x₁ - Real.sin x₂| ≤ 1 * |x₁ - x₂| := by
  simpa only [one_mul] using Real.abs_sin_sub_sin_le x₁ x₂

private lemma bddBelow_range_arctan : BddBelow (Set.range Real.arctan) :=
  ⟨-(Real.pi / 2), by rintro _ ⟨z, rfl⟩; exact le_of_lt (Real.neg_pi_div_two_lt_arctan z)⟩

private lemma bddAbove_range_arctan : BddAbove (Set.range Real.arctan) :=
  ⟨Real.pi / 2, by rintro _ ⟨z, rfl⟩; exact le_of_lt (Real.arctan_lt_pi_div_two z)⟩

private lemma bddBelow_range_sin : BddBelow (Set.range Real.sin) :=
  ⟨-1, by rintro _ ⟨z, rfl⟩; exact Real.neg_one_le_sin z⟩

private lemma bddAbove_range_sin : BddAbove (Set.range Real.sin) :=
  ⟨1, by rintro _ ⟨z, rfl⟩; exact Real.sin_le_one z⟩

private lemma sInf_range_sin : sInf (Set.range Real.sin) = -1 := by
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) ?_)
  · simp
  · rintro _ ⟨z, rfl⟩
    exact Real.neg_one_le_sin z

private lemma sSup_range_sin : sSup (Set.range Real.sin) = 1 := by
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨z, rfl⟩
    exact Real.sin_le_one z
  · simp

private lemma fourierCosCoeff_cos_one : ODE.fourierCosCoeff Real.cos 1 = Real.pi := by
  rw [ODE.fourierCosCoeff_apply]
  have hrew : (fun t : ℝ ↦ Real.cos t * Real.cos (((1 : ℕ) : ℝ) * t)) =
      fun t : ℝ ↦ Real.cos (((1 : ℕ) : ℝ) * t - 0) ^ 2 := by
    ext t
    simp [sq]
  rw [hrew]
  exact integral_cos_sub_sq_two_pi (n := 1) (le_refl 1) 0

private lemma fourierSinCoeff_cos_one : ODE.fourierSinCoeff Real.cos 1 = 0 := by
  rw [ODE.fourierSinCoeff_apply]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s : ℝ ↦ -(Real.cos s ^ 2 / 2))
        (Real.cos t * Real.sin (((1 : ℕ) : ℝ) * t)) t := by
    intro t _
    have h1 := (Real.hasDerivAt_cos t).pow 2
    refine ((h1.div_const 2).neg).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, Nat.reduceSub, pow_one]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [Real.cos_two_pi, Real.cos_zero]

private lemma fourierAmp_cos_one : ODE.fourierAmp Real.cos 1 = Real.pi := by
  rw [ODE.fourierAmp_apply, fourierCosCoeff_cos_one, fourierSinCoeff_cos_one]
  rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq (le_of_lt Real.pi_pos)]

private lemma fourierCosCoeff_five_mul_cos_one :
    ODE.fourierCosCoeff (fun t : ℝ ↦ 5 * Real.cos t) 1 = 5 * Real.pi := by
  rw [ODE.fourierCosCoeff_apply]
  have hrew : (fun t : ℝ ↦ (5 * Real.cos t) * Real.cos (((1 : ℕ) : ℝ) * t)) =
      fun t : ℝ ↦ 5 * (Real.cos t * Real.cos (((1 : ℕ) : ℝ) * t)) := by
    ext t; ring
  rw [hrew, intervalIntegral.integral_const_mul, ← ODE.fourierCosCoeff_apply,
    fourierCosCoeff_cos_one]

private lemma five_pi_le_fourierAmp_five_mul_cos :
    5 * Real.pi ≤ ODE.fourierAmp (fun t : ℝ ↦ 5 * Real.cos t) 1 := by
  rw [ODE.fourierAmp_apply]
  have h1 : ODE.fourierCosCoeff (fun t : ℝ ↦ 5 * Real.cos t) 1 ^ 2 ≤
      ODE.fourierCosCoeff (fun t : ℝ ↦ 5 * Real.cos t) 1 ^ 2 +
        ODE.fourierSinCoeff (fun t : ℝ ↦ 5 * Real.cos t) 1 ^ 2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  calc 5 * Real.pi
    _ = ODE.fourierCosCoeff (fun t : ℝ ↦ 5 * Real.cos t) 1 :=
        fourierCosCoeff_five_mul_cos_one.symm
    _ ≤ |ODE.fourierCosCoeff (fun t : ℝ ↦ 5 * Real.cos t) 1| := le_abs_self _
    _ = Real.sqrt (ODE.fourierCosCoeff (fun t : ℝ ↦ 5 * Real.cos t) 1 ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (ODE.fourierCosCoeff (fun t : ℝ ↦ 5 * Real.cos t) 1 ^ 2 +
          ODE.fourierSinCoeff (fun t : ℝ ↦ 5 * Real.cos t) 1 ^ 2) :=
        Real.sqrt_le_sqrt h1

private lemma isPeriodicResonantSol_cos_of_forcing (f g : ℝ → ℝ) :
    ODE.IsPeriodicResonantSol f g 1
      (fun t : ℝ ↦ -f (Real.cos t) * Real.sin t + g (Real.cos t)) Real.cos := by
  have hderiv_cos : deriv Real.cos = fun t : ℝ ↦ -Real.sin t :=
    funext fun t ↦ (Real.hasDerivAt_cos t).deriv
  refine (ODE.isPeriodicResonantSol_iff f g 1 _ Real.cos).mpr ⟨⟨?_, ?_⟩, Real.cos_add_two_pi⟩
  · intro t
    rw [hderiv_cos]
    exact Real.hasDerivAt_cos t
  · intro t
    rw [hderiv_cos]
    refine (Real.hasDerivAt_sin t).neg.congr_deriv ?_
    simp only [Nat.cast_one, one_pow, one_mul]
    ring

/-! ### 2. Asymptotic Limit Witnesses for `arctan` and Its Liénard Primitive -/

/-- `Real.arctan` has finite limits `-(π / 2)` at `-∞` and `π / 2` at `+∞` and lies strictly
between them everywhere on `ℝ`. -/
theorem hasFiniteLimitsBetween_arctan :
    HasFiniteLimitsBetween Real.arctan (-(Real.pi / 2)) (Real.pi / 2) := by
  refine ⟨?_, ?_, fun z ↦ ⟨Real.neg_pi_div_two_lt_arctan z, Real.arctan_lt_pi_div_two z⟩⟩
  · exact Real.tendsto_arctan_atBot.mono_right (nhdsWithin_le_nhds)
  · exact Real.tendsto_arctan_atTop.mono_right (nhdsWithin_le_nhds)

/-- The Liénard primitive of `z ↦ (1 + z^2)⁻¹` equals `Real.arctan`, so it satisfies the standing
asymptotic limit condition with limits `-(π / 2)` and `π / 2`. -/
theorem hasFiniteLimitsBetween_lienardPrimitive_inv_one_add_sq :
    HasFiniteLimitsBetween (ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹))
      (-(Real.pi / 2)) (Real.pi / 2) := by
  have hEq : ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) = Real.arctan :=
    funext lienardPrimitive_inv_one_add_sq
  rw [hEq]
  exact hasFiniteLimitsBetween_arctan

private lemma sInf_range_lienardPrimitive_inv_one_add_sq :
    sInf (Set.range (ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹))) = -(Real.pi / 2) := by
  have hEq : ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) = Real.arctan :=
    funext lienardPrimitive_inv_one_add_sq
  rw [hEq]
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) ?_)
  · exact ge_of_tendsto hasFiniteLimitsBetween_arctan.1
      (Filter.Eventually.of_forall fun z ↦ csInf_le bddBelow_range_arctan ⟨z, rfl⟩)
  · rintro _ ⟨z, rfl⟩
    exact le_of_lt (Real.neg_pi_div_two_lt_arctan z)

private lemma sSup_range_lienardPrimitive_inv_one_add_sq :
    sSup (Set.range (ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹))) = Real.pi / 2 := by
  have hEq : ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) = Real.arctan :=
    funext lienardPrimitive_inv_one_add_sq
  rw [hEq]
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨z, rfl⟩
    exact le_of_lt (Real.arctan_lt_pi_div_two z)
  · exact le_of_tendsto hasFiniteLimitsBetween_arctan.2.1
      (Filter.Eventually.of_forall fun z ↦ le_csSup bddAbove_range_arctan ⟨z, rfl⟩)

/-! ### 3. Joint-Hypothesis Non-Vacuity Witnesses for Headline Results -/

/-- Joint-hypothesis witness for `prop_necessary_condition`: with `f(z) = (1 + z^2)⁻¹`,
`g = Real.arctan`, and `n = 1`, `x = Real.cos` is an explicit `2π`-periodic resonant solution
whose forcing strictly satisfies the asymptotic necessary Fourier amplitude bound. -/
theorem prop_necessary_condition_witness :
    ODE.IsPeriodicResonantSol (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) Real.arctan 1
      (fun t : ℝ ↦ -(1 + Real.cos t ^ 2)⁻¹ * Real.sin t + Real.arctan (Real.cos t)) Real.cos ∧
    ODE.fourierAmp
        (fun t : ℝ ↦ -(1 + Real.cos t ^ 2)⁻¹ * Real.sin t + Real.arctan (Real.cos t)) 1 <
      2 * (1 : ℝ) * (Real.pi / 2 - -(Real.pi / 2)) + 2 * (Real.pi / 2 - -(Real.pi / 2)) := by
  have hx : ODE.IsPeriodicResonantSol (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) Real.arctan 1
      (fun t : ℝ ↦ -(1 + Real.cos t ^ 2)⁻¹ * Real.sin t + Real.arctan (Real.cos t)) Real.cos :=
    isPeriodicResonantSol_cos_of_forcing (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) Real.arctan
  have he : Continuous
      (fun t : ℝ ↦ -(1 + Real.cos t ^ 2)⁻¹ * Real.sin t + Real.arctan (Real.cos t)) :=
    ((continuous_inv_one_add_sq.comp Real.continuous_cos).neg.mul Real.continuous_sin).add
      (Real.continuous_arctan.comp Real.continuous_cos)
  have hnec := prop_necessary_condition (le_refl 1) continuous_inv_one_add_sq Real.continuous_arctan
    he hasFiniteLimitsBetween_lienardPrimitive_inv_one_add_sq hasFiniteLimitsBetween_arctan hx
  exact ⟨hx, by simpa only [Nat.cast_one] using hnec⟩

/-- Joint-hypothesis witness for `prop_necessary_condition_bdd`: with `f(z) = (1 + z^2)⁻¹`,
oscillating `g = Real.sin` (having no limits at `±∞`), and `n = 1`, `x = Real.cos` is an explicit
`2π`-periodic resonant solution whose forcing strictly satisfies the `sup`/`inf` necessary bound. -/
theorem prop_necessary_condition_bdd_witness :
    ODE.IsPeriodicResonantSol (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) Real.sin 1
      (fun t : ℝ ↦ -(1 + Real.cos t ^ 2)⁻¹ * Real.sin t + Real.sin (Real.cos t)) Real.cos ∧
    ODE.fourierAmp
        (fun t : ℝ ↦ -(1 + Real.cos t ^ 2)⁻¹ * Real.sin t + Real.sin (Real.cos t)) 1 <
      2 * (1 : ℝ) * (sSup (Set.range (ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹))) -
        sInf (Set.range (ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹)))) +
      2 * (sSup (Set.range Real.sin) - sInf (Set.range Real.sin)) := by
  have hx : ODE.IsPeriodicResonantSol (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) Real.sin 1
      (fun t : ℝ ↦ -(1 + Real.cos t ^ 2)⁻¹ * Real.sin t + Real.sin (Real.cos t)) Real.cos :=
    isPeriodicResonantSol_cos_of_forcing (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) Real.sin
  have he : Continuous
      (fun t : ℝ ↦ -(1 + Real.cos t ^ 2)⁻¹ * Real.sin t + Real.sin (Real.cos t)) :=
    ((continuous_inv_one_add_sq.comp Real.continuous_cos).neg.mul Real.continuous_sin).add
      (Real.continuous_sin.comp Real.continuous_cos)
  have hF_eq : ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) = Real.arctan :=
    funext lienardPrimitive_inv_one_add_sq
  have hF_lo : BddBelow (Set.range (ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹))) := by
    rw [hF_eq]; exact bddBelow_range_arctan
  have hF_hi : BddAbove (Set.range (ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹))) := by
    rw [hF_eq]; exact bddAbove_range_arctan
  have hnonconst : sInf (Set.range Real.sin) < sSup (Set.range Real.sin) := by
    rw [sInf_range_sin, sSup_range_sin]; norm_num
  have hnec := prop_necessary_condition_bdd (le_refl 1) continuous_inv_one_add_sq
    Real.continuous_sin he hF_lo hF_hi bddBelow_range_sin bddAbove_range_sin (Or.inr hnonconst) hx
  exact ⟨hx, by simpa only [Nat.cast_one] using hnec⟩

/-- Joint-hypothesis witness for `thm_lazer_leach`: for `g = Real.arctan`, `n = 1`, and
`e = Real.cos`, the resonant forcing amplitude equals `π < 2π`, yielding existence of a
`2π`-periodic solution of `x'' + arctan(x) + x = cos t`. -/
theorem thm_lazer_leach_witness :
    ODE.fourierAmp Real.cos 1 < 2 * (Real.pi / 2 - -(Real.pi / 2)) ∧
    ∃ x : ℝ → ℝ, ODE.IsPeriodicResonantSol 0 Real.arctan 1 Real.cos x := by
  have hamp : ODE.fourierAmp Real.cos 1 < 2 * (Real.pi / 2 - -(Real.pi / 2)) := by
    rw [fourierAmp_cos_one]
    linarith [Real.pi_pos]
  exact ⟨hamp, (thm_lazer_leach (le_refl 1) Real.continuous_arctan Real.continuous_cos
    Real.cos_add_two_pi hasFiniteLimitsBetween_arctan).mpr hamp⟩

/-- Joint-hypothesis witness for `thm_lazer_korman_li`: for `f(z) = (1 + z^2)⁻¹`, `n = 1`, and
`e = Real.cos`, the resonant forcing amplitude equals `π < 2π`, yielding existence of a
`2π`-periodic solution of `x'' + (1 + x^2)⁻¹ x' + x = cos t`. -/
theorem thm_lazer_korman_li_witness :
    ODE.fourierAmp Real.cos 1 < 2 * (1 : ℝ) * (Real.pi / 2 - -(Real.pi / 2)) ∧
    ∃ x : ℝ → ℝ, ODE.IsPeriodicResonantSol (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) 0 1 Real.cos x := by
  have hamp : ODE.fourierAmp Real.cos 1 < 2 * (1 : ℝ) * (Real.pi / 2 - -(Real.pi / 2)) := by
    rw [fourierAmp_cos_one]
    linarith [Real.pi_pos]
  have hamp' : ODE.fourierAmp Real.cos 1 <
      2 * ((1 : ℕ) : ℝ) * (Real.pi / 2 - -(Real.pi / 2)) := by
    simpa only [Nat.cast_one] using hamp
  exact ⟨hamp, (thm_lazer_korman_li (le_refl 1) continuous_inv_one_add_sq Real.continuous_cos
    Real.cos_add_two_pi hasFiniteLimitsBetween_lienardPrimitive_inv_one_add_sq).mpr hamp'⟩

/-- Joint-hypothesis witness for `prop_condition_not_sufficient`: with `f(z) = (1 + z^2)⁻¹` and
`g = Real.arctan`, there exist a resonant mode `n ≥ 1` and a continuous `2π`-periodic forcing `e`
strictly satisfying the combined necessary bound for which no `2π`-periodic solution exists. -/
theorem prop_condition_not_sufficient_witness :
    ∃ (n : ℕ) (e : ℝ → ℝ), 1 ≤ n ∧ Continuous e ∧ Function.Periodic e (2 * Real.pi) ∧
      ODE.fourierAmp e n <
        2 * (n : ℝ) * (Real.pi / 2 - -(Real.pi / 2)) + 2 * (Real.pi / 2 - -(Real.pi / 2)) ∧
      ¬ ∃ x : ℝ → ℝ,
        ODE.IsPeriodicResonantSol (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) Real.arctan n e x :=
  prop_condition_not_sufficient continuous_inv_one_add_sq Real.continuous_arctan
    hasFiniteLimitsBetween_lienardPrimitive_inv_one_add_sq hasFiniteLimitsBetween_arctan

/-- Joint-hypothesis witness for `lemma_interval_energy_bound`: for `f(z) = (1 + z^2)⁻¹ ≥ 0`,
`g = Real.arctan`, `n = 1`, `e = Real.cos`, and initial energy bound `c₀ = 1`, there exists a
uniform a priori bound `c` for `x(t)^2 + x'(t)^2` on `[0, 2π]`. -/
theorem lemma_interval_energy_bound_witness :
    ∃ c : ℝ, ∀ x : ℝ → ℝ,
      ODE.IsResonantOscillatorSol (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) Real.arctan 1 Real.cos x →
      x 0 ^ 2 + (1 : ℝ) ^ 2 * deriv x 0 ^ 2 ≤ 1 →
      ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), x t ^ 2 + (1 : ℝ) ^ 2 * deriv x t ^ 2 ≤ c := by
  have h := lemma_interval_energy_bound (f := fun z : ℝ ↦ (1 + z ^ 2)⁻¹)
    (g := Real.arctan) (e := Real.cos) (n := 1) (α := 0) (le_refl 1)
    Real.continuous_cos hasFiniteLimitsBetween_arctan (fun z ↦ by positivity) 1
  simpa only [Nat.cast_one] using h

/-- Joint-hypothesis witness for `prop_unbounded_solutions_limits`: for `f(z) = (1 + z^2)⁻¹`,
`g = Real.arctan`, `n = 1`, and `e(t) = 5 cos t` (whose resonant Fourier amplitude is at least
`5π ≥ 4π`), a global classical solution exists and diverges in phase space as `t → ±∞`. -/
theorem prop_unbounded_solutions_limits_witness :
    ∃ x : ℝ → ℝ,
      ODE.IsResonantOscillatorSol (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) Real.arctan 1
        (fun t ↦ 5 * Real.cos t) x ∧
      Tendsto (fun t : ℝ ↦ x t ^ 2 + deriv x t ^ 2) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ x t ^ 2 + deriv x t ^ 2) atBot atTop := by
  have he : Continuous (fun t : ℝ ↦ 5 * Real.cos t) := continuous_const.mul Real.continuous_cos
  have he_per : Function.Periodic (fun t : ℝ ↦ 5 * Real.cos t) (2 * Real.pi) := fun t ↦ by
    simp [Real.cos_add_two_pi]
  have hF_lip : ∀ x₁ x₂ : ℝ,
      |ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) x₁ -
        ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) x₂| ≤ 1 * |x₁ - x₂| :=
    fun x₁ x₂ ↦ by simpa only [lienardPrimitive_inv_one_add_sq] using lipschitz_arctan x₁ x₂
  obtain ⟨x, ⟨hx_sol, -, -⟩, -⟩ :=
    ODE.exists_unique_isResonantOscillatorSol_of_lipschitz (n := 1)
      continuous_inv_one_add_sq Real.continuous_arctan he zero_le_one zero_le_one
      hF_lip lipschitz_arctan 0 0
  have hamp : 2 * ((1 : ℕ) : ℝ) * (Real.pi / 2 - -(Real.pi / 2)) +
      2 * (Real.pi / 2 - -(Real.pi / 2)) ≤ ODE.fourierAmp (fun t : ℝ ↦ 5 * Real.cos t) 1 := by
    have h5 := five_pi_le_fourierAmp_five_mul_cos
    push_cast
    linarith [Real.pi_pos]
  have hdiv := prop_unbounded_solutions_limits (le_refl 1) continuous_inv_one_add_sq
    Real.continuous_arctan he he_per hasFiniteLimitsBetween_lienardPrimitive_inv_one_add_sq
    hasFiniteLimitsBetween_arctan hamp hx_sol
  exact ⟨x, hx_sol, hdiv.1, hdiv.2⟩

/-- Joint-hypothesis witness for `prop_unbounded_solutions_sup_inf`: for `f(z) = (1 + z^2)⁻¹`,
oscillating `g = Real.sin`, `n = 1`, and `e(t) = 5 cos t` (whose resonant Fourier amplitude is at
least `5π ≥ 2π + 4`), a global classical solution exists and diverges in phase space as `t → ±∞`. -/
theorem prop_unbounded_solutions_sup_inf_witness :
    ∃ x : ℝ → ℝ,
      ODE.IsResonantOscillatorSol (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) Real.sin 1
        (fun t ↦ 5 * Real.cos t) x ∧
      Tendsto (fun t : ℝ ↦ x t ^ 2 + deriv x t ^ 2) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ x t ^ 2 + deriv x t ^ 2) atBot atTop := by
  have he : Continuous (fun t : ℝ ↦ 5 * Real.cos t) := continuous_const.mul Real.continuous_cos
  have he_per : Function.Periodic (fun t : ℝ ↦ 5 * Real.cos t) (2 * Real.pi) := fun t ↦ by
    simp [Real.cos_add_two_pi]
  have hF_eq : ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) = Real.arctan :=
    funext lienardPrimitive_inv_one_add_sq
  have hF_lo : BddBelow (Set.range (ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹))) := by
    rw [hF_eq]; exact bddBelow_range_arctan
  have hF_hi : BddAbove (Set.range (ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹))) := by
    rw [hF_eq]; exact bddAbove_range_arctan
  have hF_lip : ∀ x₁ x₂ : ℝ,
      |ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) x₁ -
        ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) x₂| ≤ 1 * |x₁ - x₂| :=
    fun x₁ x₂ ↦ by simpa only [lienardPrimitive_inv_one_add_sq] using lipschitz_arctan x₁ x₂
  obtain ⟨x, ⟨hx_sol, -, -⟩, -⟩ :=
    ODE.exists_unique_isResonantOscillatorSol_of_lipschitz (n := 1)
      continuous_inv_one_add_sq Real.continuous_sin he zero_le_one zero_le_one
      hF_lip lipschitz_sin 0 0
  have hnonconst : sInf (Set.range Real.sin) < sSup (Set.range Real.sin) := by
    rw [sInf_range_sin, sSup_range_sin]; norm_num
  have hamp : 2 * ((1 : ℕ) : ℝ) *
      (sSup (Set.range (ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹))) -
        sInf (Set.range (ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹)))) +
      2 * (sSup (Set.range Real.sin) - sInf (Set.range Real.sin)) ≤
      ODE.fourierAmp (fun t : ℝ ↦ 5 * Real.cos t) 1 := by
    rw [sSup_range_lienardPrimitive_inv_one_add_sq, sInf_range_lienardPrimitive_inv_one_add_sq,
      sSup_range_sin, sInf_range_sin]
    have h5 := five_pi_le_fourierAmp_five_mul_cos
    push_cast
    linarith [Real.pi_gt_three]
  have hdiv := prop_unbounded_solutions_sup_inf (le_refl 1) continuous_inv_one_add_sq
    Real.continuous_sin he he_per hF_lo hF_hi bddBelow_range_sin bddAbove_range_sin
    (Or.inr hnonconst) hamp hx_sol
  exact ⟨x, hx_sol, hdiv.1, hdiv.2⟩

/-- Joint-hypothesis witness for `prop_poincare_map_divergence_of_lipschitz`: for
`f(z) = (1 + z^2)⁻¹`, `g = Real.arctan`, `n = 1`, `e(t) = 5 cos t`, and initial state `(0, 0)`,
the Euclidean norm of the stroboscopic Poincaré iterates diverges to `+∞`. -/
theorem prop_poincare_map_divergence_witness :
    Tendsto (fun k : ℕ ↦
      Real.sqrt (((ODE.resonantPoincareMap (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) Real.arctan 1
          (fun t ↦ 5 * Real.cos t))^[k] (0, 0)).1 ^ 2 +
        ((ODE.resonantPoincareMap (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) Real.arctan 1
          (fun t ↦ 5 * Real.cos t))^[k] (0, 0)).2 ^ 2)) atTop atTop := by
  have he : Continuous (fun t : ℝ ↦ 5 * Real.cos t) := continuous_const.mul Real.continuous_cos
  have hF_lip : ∀ x₁ x₂ : ℝ,
      |ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) x₁ -
        ODE.lienardPrimitive (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) x₂| ≤ 1 * |x₁ - x₂| :=
    fun x₁ x₂ ↦ by simpa only [lienardPrimitive_inv_one_add_sq] using lipschitz_arctan x₁ x₂
  have hamp : 2 * ((1 : ℕ) : ℝ) * (Real.pi / 2 - -(Real.pi / 2)) +
      2 * (Real.pi / 2 - -(Real.pi / 2)) ≤ ODE.fourierAmp (fun t : ℝ ↦ 5 * Real.cos t) 1 := by
    have h5 := five_pi_le_fourierAmp_five_mul_cos
    push_cast
    linarith [Real.pi_pos]
  exact prop_poincare_map_divergence_of_lipschitz (le_refl 1) continuous_inv_one_add_sq
    Real.continuous_arctan he zero_le_one zero_le_one hF_lip lipschitz_arctan
    hasFiniteLimitsBetween_lienardPrimitive_inv_one_add_sq hasFiniteLimitsBetween_arctan hamp (0, 0)

/-- Joint-hypothesis witness for `prop_alonso_ortega_discrete`: the unit horizontal translation
`G(p) = (p.1 + 1, p.2)` strictly increases `V(p) = p.1` everywhere on `ℝ × ℝ`, so the Euclidean
norm of its iterates from `(0, 0)` diverges to `+∞`. -/
theorem prop_alonso_ortega_discrete_witness :
    Tendsto (fun k : ℕ ↦
      Real.sqrt ((((fun p : ℝ × ℝ ↦ (p.1 + 1, p.2))^[k] (0, 0)).1) ^ 2 +
        (((fun p : ℝ × ℝ ↦ (p.1 + 1, p.2))^[k] (0, 0)).2) ^ 2)) atTop atTop :=
  prop_alonso_ortega_discrete (G := fun p : ℝ × ℝ ↦ (p.1 + 1, p.2)) (V := fun p : ℝ × ℝ ↦ p.1)
    ((continuous_fst.add continuous_const).prodMk continuous_snd)
    continuous_fst (fun p ↦ by simp) (0, 0)

end Papers.arxiv_2512_14940

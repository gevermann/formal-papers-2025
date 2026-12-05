module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingyang Liu,
   "Stability of parabolic equations in non-cylindrical domains", arXiv:2511.05783,
   https://arxiv.org/abs/2511.05783.
   Original paper copyright (c) 2025 Lingyang Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Papers.arxiv_2511_05783.Definitions

import Papers.arxiv_2511_05783.DegenerateEstimates
import Papers.arxiv_2511_05783.EigenmodeSharpness
import Papers.arxiv_2511_05783.HeatKernelComparison
import Papers.arxiv_2511_05783.MaximumPrinciple
import Papers.arxiv_2511_05783.NondegenerateEstimates
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Stability Classifications and Comparison Corollaries

This module assembles the complete $L^\infty$-stability classifications for both the
nondegenerate (`α = 0`, `Theorem \ref{cor2}`) and degenerate (`0 < α < 1`, `Theorem \ref{t1.2}`)
moving-boundary parabolic systems from Section 1 of Lingyang Liu,
*"Stability of parabolic equations in non-cylindrical domains"* (`arXiv:2511.05783`), together
with uniform $L^\infty$ decay via a Barenblatt self-similar super-solution, the positive effect of
degeneracy at `γ = 1 / 2` (`Remark 1.3`), strictness of the stability hierarchy (`Remark 1.1`),
and comparison bounds for general moving boundaries (`Remark 1.4`).

## Main declarations

- `Papers.arxiv_2511_05783.barenblattSupersol`,
  `Papers.arxiv_2511_05783.systemSolution_isLInftyStable`: self-similar fundamental
  super-solution `w(ξ, t) = A (t + 1)^{-1/(2-α)} exp(-ξ^{2-α} / ((2 - α)^2 (t + 1)))` and
  unconditional uniform `L∞` convergence `IsLInftyStable α L₀ k γ` for all `0 ≤ α < 1` and
  `γ ∈ ℝ`.
- `Papers.arxiv_2511_05783.general_boundary_supNorm_le_of_upper`: spatial `L∞` comparison bound
  for a general moving boundary `x = S(t)` (`Remark 1.4`).
- `Papers.arxiv_2511_05783.nondegenerate_stability_classification`: complete characterization of
  exponential, subexponential, and polynomial `L∞` stability for `α = 0` (`Theorem \ref{cor2}`).
- `Papers.arxiv_2511_05783.degenerate_stability_classification`: complete characterization of
  exponential, subexponential, critical polynomial, and supercritical `L∞` stability for
  `0 < α < 1` (`Theorem \ref{t1.2}`).
- `Papers.arxiv_2511_05783.degeneracy_improves_critical_half_stability`: at `γ = 1 / 2`,
  `α = 0` is not subexponentially stable whereas every `0 < α < 1` is subexponentially stable
  (`Remark 1.3`).
- `Papers.arxiv_2511_05783.stability_hierarchy_strict`: polynomial `L∞` stability does not
  imply subexponential `L∞` stability (`Remark 1.1`).

## Source correspondence

- `Manuscript.tex`, Section 1:
  - Remark 1.1 (lines 340–342): `stability_hierarchy_strict`.
  - Theorem 1.1 (`\label{cor2}`, lines 355–362): `nondegenerate_stability_classification`.
  - Theorem 1.2 (`\label{t1.2}`, lines 369–371): `degenerate_stability_classification`.
  - Remark 1.3 (lines 373–375): `degeneracy_improves_critical_half_stability`.
  - Remark 1.4 (lines 377–379): `general_boundary_supNorm_le_of_upper`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal Interval

namespace Papers.arxiv_2511_05783

/-! ### Barenblatt Self-Similar Super-Solution and Uniform `L∞` Stability (`IsLInftyStable`) -/

/-- Self-similar Barenblatt fundamental super-solution
`w(ξ, t) = A (t + 1)^{-1/(2-α)} exp(-ξ^{2-α} / ((2 - α)^2 (t + 1)))` of `w_t - (ξ^α w_ξ)_ξ = 0`
on `(0, ∞) × (0, ∞)`. -/
@[expose] noncomputable def barenblattSupersol (α A ξ t : ℝ) : ℝ :=
  A * (t + 1) ^ (-(1 / (2 - α))) * Real.exp (-(ξ ^ (2 - α)) / ((2 - α) ^ 2 * (t + 1)))

theorem barenblattSupersol_def (α A : ℝ) :
    barenblattSupersol α A = fun ξ t ↦
      A * (t + 1) ^ (-(1 / (2 - α))) * Real.exp (-(ξ ^ (2 - α)) / ((2 - α) ^ 2 * (t + 1))) :=
  rfl

@[simp]
theorem barenblattSupersol_apply (α A ξ t : ℝ) :
    barenblattSupersol α A ξ t =
      A * (t + 1) ^ (-(1 / (2 - α))) * Real.exp (-(ξ ^ (2 - α)) / ((2 - α) ^ 2 * (t + 1))) :=
  rfl

private theorem barenblattSupersol_nonneg {α A ξ t : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) :
    0 ≤ barenblattSupersol α A ξ t :=
  mul_nonneg (mul_nonneg hA (rpow_nonneg (by linarith) _)) (Real.exp_pos _).le

private theorem barenblattSupersol_le_decay {α A ξ t : ℝ}
    (hA : 0 ≤ A) (hξ : 0 ≤ ξ) (ht : 0 ≤ t) :
    barenblattSupersol α A ξ t ≤ A * (t + 1) ^ (-(1 / (2 - α))) := by
  rw [barenblattSupersol_apply]
  have hexp_le : Real.exp (-(ξ ^ (2 - α)) / ((2 - α) ^ 2 * (t + 1))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (rpow_nonneg hξ _)) (by positivity)
  exact mul_le_of_le_one_right (mul_nonneg hA (rpow_nonneg (by linarith) _)) hexp_le

private theorem barenblattSupersol_continuousOn {α A t₁ T : ℝ} {l : ℝ → ℝ}
    (hα1 : α < 1) (ht₁ : 0 ≤ t₁) :
    ContinuousOn (fun p : ℝ × ℝ ↦ barenblattSupersol α A p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ T ∧ p.1 ∈ Icc 0 (l p.2)} := by
  have h2α : 0 < 2 - α := by linarith
  intro p hp
  have ht_pos : 0 < p.2 + 1 := by linarith [ht₁, hp.1.1]
  have hden_ne : (2 - α) ^ 2 * (p.2 + 1) ≠ 0 := by positivity
  have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ A * (q.2 + 1) ^ (-(1 / (2 - α)))) p :=
    continuousAt_const.mul
      ((continuousAt_snd.add continuousAt_const).rpow_const (Or.inl ht_pos.ne'))
  have hnum : Continuous (fun q : ℝ × ℝ ↦ -(q.1 ^ (2 - α))) :=
    ((Real.continuous_rpow_const h2α.le).comp continuous_fst).neg
  have h2 : ContinuousAt
      (fun q : ℝ × ℝ ↦ Real.exp (-(q.1 ^ (2 - α)) / ((2 - α) ^ 2 * (q.2 + 1)))) p :=
    Real.continuous_exp.continuousAt.comp
      (hnum.continuousAt.div
        (continuousAt_const.mul (continuousAt_snd.add continuousAt_const)) hden_ne)
  exact (h1.mul h2).continuousWithinAt

private theorem barenblattSupersol_pde {α A ξ t : ℝ}
    (hα1 : α < 1) (hξ : 0 < ξ) (ht : 0 < t) :
    ContDiffAt ℝ 2 (fun ζ ↦ barenblattSupersol α A ζ t) ξ ∧
    DifferentiableAt ℝ (fun s ↦ barenblattSupersol α A ξ s) t ∧
    deriv (fun s ↦ barenblattSupersol α A ξ s) t -
      deriv (fun ζ ↦ ζ ^ α * deriv (fun w ↦ barenblattSupersol α A w t) ζ) ξ = 0 := by
  have h2α : 0 < 2 - α := by linarith
  have ht1 : 0 < t + 1 := by linarith
  have hden_ne : (2 - α) ^ 2 * (t + 1) ≠ 0 := by positivity
  let p_exp : ℝ := 1 / (2 - α)
  let c_exp : ℝ := 1 / (2 - α) ^ 2
  have hc2 : ContDiffAt ℝ 2 (fun ζ ↦ barenblattSupersol α A ζ t) ξ := by
    have hrpow : ContDiffAt ℝ 2 (fun ζ : ℝ ↦ ζ ^ (2 - α)) ξ :=
      Real.contDiffAt_rpow_const (Or.inl hξ.ne')
    have hinner : ContDiffAt ℝ 2
        (fun ζ : ℝ ↦ -(ζ ^ (2 - α)) / ((2 - α) ^ 2 * (t + 1))) ξ :=
      hrpow.neg.div_const _
    exact contDiffAt_const.mul hinner.exp
  have hzt_has : HasDerivAt (fun s ↦ -(ξ ^ (2 - α)) / ((2 - α) ^ 2 * (s + 1)))
      (c_exp * ξ ^ (2 - α) * (t + 1) ^ (-2 : ℝ)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (2 - α) ^ 2 * (s + 1)) ((2 - α) ^ 2) t := by
      simpa using ((hasDerivAt_id t).add_const 1).const_mul ((2 - α) ^ 2)
    have h2 := (h1.inv hden_ne).const_mul (-(ξ ^ (2 - α)))
    refine h2.congr_deriv ?_
    dsimp [c_exp]
    have hpow2 : ((t + 1) ^ 2)⁻¹ = (t + 1) ^ (-2 : ℝ) := by
      rw [← rpow_natCast (t + 1) 2, rpow_neg ht1.le]; norm_num
    calc -(ξ ^ (2 - α)) * (-((2 - α) ^ 2) / ((2 - α) ^ 2 * (t + 1)) ^ 2)
        = (1 / (2 - α) ^ 2) * ξ ^ (2 - α) * ((t + 1) ^ 2)⁻¹ := by
            field_simp [h2α.ne', ht1.ne']
      _ = (1 / (2 - α) ^ 2) * ξ ^ (2 - α) * (t + 1) ^ (-2 : ℝ) := by rw [hpow2]
  have hpre_has : HasDerivAt (fun s : ℝ ↦ A * (s + 1) ^ (-p_exp))
      (-p_exp * A * (t + 1) ^ (-p_exp - 1)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := by simpa using (hasDerivAt_id t).add_const 1
    refine ((h1.rpow_const (p := -p_exp) (Or.inl ht1.ne')).const_mul A).congr_deriv ?_
    ring
  have hwt_has : HasDerivAt (fun s ↦ barenblattSupersol α A ξ s)
      ((-p_exp + c_exp * ξ ^ (2 - α) * (t + 1)⁻¹) * (t + 1)⁻¹ *
        barenblattSupersol α A ξ t) t := by
    have h1 := hpre_has.mul hzt_has.exp
    refine h1.congr_deriv ?_
    dsimp [barenblattSupersol, p_exp, c_exp]
    have hp1 : (t + 1) ^ (-p_exp - 1) = (t + 1) ^ (-p_exp) * (t + 1)⁻¹ := by
      rw [sub_eq_add_neg, rpow_add ht1, rpow_neg_one]
    have hp2 : (t + 1) ^ (-2 : ℝ) = (t + 1)⁻¹ * (t + 1)⁻¹ := by
      rw [show (-2 : ℝ) = -1 + -1 by norm_num, rpow_add ht1, rpow_neg_one]
    rw [hp1, hp2]
    ring
  have hwx_fn : (fun ζ ↦ ζ ^ α * deriv (fun w ↦ barenblattSupersol α A w t) ζ) =ᶠ[𝓝 ξ]
      fun ζ ↦ (-c_exp * (2 - α) * (t + 1)⁻¹) * (ζ * barenblattSupersol α A ζ t) := by
    filter_upwards [Ioi_mem_nhds hξ] with ζ hζ
    have hζ_rpow : HasDerivAt (fun w : ℝ ↦ w ^ (2 - α)) ((2 - α) * ζ ^ (2 - α - 1)) ζ :=
      Real.hasDerivAt_rpow_const (Or.inl hζ.ne')
    have hinner : HasDerivAt (fun w : ℝ ↦ -(w ^ (2 - α)) / ((2 - α) ^ 2 * (t + 1)))
        (-c_exp * (2 - α) * ζ ^ (1 - α) * (t + 1)⁻¹) ζ := by
      refine (hζ_rpow.neg.div_const ((2 - α) ^ 2 * (t + 1))).congr_deriv ?_
      dsimp [c_exp]
      rw [show 2 - α - 1 = 1 - α by ring]
      field_simp [h2α.ne', ht1.ne']
    have hw_ζ : HasDerivAt (fun w ↦ barenblattSupersol α A w t)
        (barenblattSupersol α A ζ t * (-c_exp * (2 - α) * ζ ^ (1 - α) * (t + 1)⁻¹)) ζ := by
      simpa [barenblattSupersol, mul_assoc] using
        (hinner.exp.const_mul (A * (t + 1) ^ (-(1 / (2 - α)))))
    have hζ_pow : ζ ^ α * ζ ^ (1 - α) = ζ := by
      rw [← rpow_add hζ, show α + (1 - α) = 1 by ring, rpow_one]
    rw [hw_ζ.deriv]
    calc ζ ^ α * (barenblattSupersol α A ζ t * (-c_exp * (2 - α) * ζ ^ (1 - α) * (t + 1)⁻¹))
        = (-c_exp * (2 - α) * (t + 1)⁻¹) *
            ((ζ ^ α * ζ ^ (1 - α)) * barenblattSupersol α A ζ t) := by ring
      _ = (-c_exp * (2 - α) * (t + 1)⁻¹) * (ζ * barenblattSupersol α A ζ t) := by rw [hζ_pow]
  have hw_ξ : HasDerivAt (fun ζ ↦ barenblattSupersol α A ζ t)
      (barenblattSupersol α A ξ t * (-c_exp * (2 - α) * ξ ^ (1 - α) * (t + 1)⁻¹)) ξ := by
    have hξ_rpow : HasDerivAt (fun w : ℝ ↦ w ^ (2 - α)) ((2 - α) * ξ ^ (2 - α - 1)) ξ :=
      Real.hasDerivAt_rpow_const (Or.inl hξ.ne')
    have hinner : HasDerivAt (fun w : ℝ ↦ -(w ^ (2 - α)) / ((2 - α) ^ 2 * (t + 1)))
        (-c_exp * (2 - α) * ξ ^ (1 - α) * (t + 1)⁻¹) ξ := by
      refine (hξ_rpow.neg.div_const ((2 - α) ^ 2 * (t + 1))).congr_deriv ?_
      dsimp [c_exp]
      rw [show 2 - α - 1 = 1 - α by ring]
      field_simp [h2α.ne', ht1.ne']
    simpa [barenblattSupersol, mul_assoc] using
      (hinner.exp.const_mul (A * (t + 1) ^ (-(1 / (2 - α)))))
  have hwxx_has : HasDerivAt (fun ζ ↦ ζ ^ α * deriv (fun w ↦ barenblattSupersol α A w t) ζ)
      ((-c_exp * (2 - α) + c_exp ^ 2 * (2 - α) ^ 2 * ξ ^ (2 - α) * (t + 1)⁻¹) * (t + 1)⁻¹ *
        barenblattSupersol α A ξ t) ξ := by
    have hprod := ((hasDerivAt_id ξ).mul hw_ξ).const_mul (-c_exp * (2 - α) * (t + 1)⁻¹)
    refine (hprod.congr_of_eventuallyEq hwx_fn).congr_deriv ?_
    have hξ_pow : ξ * ξ ^ (1 - α) = ξ ^ (2 - α) := by
      calc ξ * ξ ^ (1 - α) = ξ ^ (1 : ℝ) * ξ ^ (1 - α) := by rw [rpow_one]
        _ = ξ ^ (1 + (1 - α)) := (rpow_add hξ _ _).symm
        _ = ξ ^ (2 - α) := by congr 1; ring
    calc (-c_exp * (2 - α) * (t + 1)⁻¹) *
            (1 * barenblattSupersol α A ξ t +
              ξ * (barenblattSupersol α A ξ t * (-c_exp * (2 - α) * ξ ^ (1 - α) * (t + 1)⁻¹)))
        = (-c_exp * (2 - α) + c_exp ^ 2 * (2 - α) ^ 2 * (ξ * ξ ^ (1 - α)) * (t + 1)⁻¹) *
            (t + 1)⁻¹ * barenblattSupersol α A ξ t := by ring
      _ = (-c_exp * (2 - α) + c_exp ^ 2 * (2 - α) ^ 2 * ξ ^ (2 - α) * (t + 1)⁻¹) *
            (t + 1)⁻¹ * barenblattSupersol α A ξ t := by rw [hξ_pow]
  refine ⟨hc2, hwt_has.differentiableAt, ?_⟩
  rw [hwt_has.deriv, hwxx_has.deriv]
  have hrel1 : -c_exp * (2 - α) = -p_exp := by
    dsimp [c_exp, p_exp]; field_simp [h2α.ne']
  have hrel2 : c_exp ^ 2 * (2 - α) ^ 2 = c_exp := by
    dsimp [c_exp]; field_simp [h2α.ne']
  rw [hrel1, hrel2]
  ring

/-- **Uniform `L∞` convergence (`IsLInftyStable`) for all `0 ≤ α < 1`, `0 < L₀`, `0 < k`,
and `γ ∈ ℝ`**: for `γ ≤ 0` this follows from exponential stability, while for `γ > 0`
comparison against `barenblattSupersol` yields `O(t^{-1/(2-α)})` decay to `0`. -/
theorem systemSolution_isLInftyStable {α L₀ k γ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) :
    IsLInftyStable α L₀ k γ := by
  rcases le_or_gt γ 0 with hγ | hγ
  · rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · exact (nondegenerate_exponential_stable hL₀ hk hγ).toIsSubexponentiallyStable
        |>.toIsPolynomiallyStable.toIsLInftyStable
    · exact (degenerate_exponential_stable hα_pos hα1 hL₀ hk hγ).toIsSubexponentiallyStable
        |>.toIsPolynomiallyStable.toIsLInftyStable
  · have h2α : 0 < 2 - α := by linarith
    have h1α : 0 < 1 - α := by linarith
    let l := movingBoundary L₀ k γ
    let I₂ := ∫ t in (1 : ℝ)..2, (l t) ^ (α - 2)
    have hI₂_pos : 0 < I₂ := by
      have hp_cont : ContinuousOn (fun t ↦ (l t) ^ (α - 2)) (Icc 1 2) := by
        intro t ht
        have hlt : 0 < l t := movingBoundary_pos hL₀ hk (by linarith [ht.1])
        exact ((differentiableAt_movingBoundary hk (by linarith [ht.1])).rpow_const
          (Or.inl hlt.ne')).continuousAt.continuousWithinAt
      obtain ⟨tmin, htmin_mem, htmin⟩ :=
        isCompact_Icc.exists_isMinOn ⟨1, ⟨le_rfl, one_le_two⟩⟩ hp_cont
      have hm_pos : 0 < (l tmin) ^ (α - 2) :=
        rpow_pos_of_pos (movingBoundary_pos hL₀ hk (by linarith [htmin_mem.1])) _
      have hle := intervalIntegral.integral_mono_on one_le_two
        (intervalIntegrable_const (μ := volume))
        (hp_cont.intervalIntegrable_of_Icc one_le_two) fun t ht ↦ htmin ht
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
      dsimp [I₂]; linarith
    set C₂ := Real.sqrt ((l 1)⁻¹) * ((1 - α) * I₂) ^ (-(1 / 2 : ℝ))
    have hC₂_nonneg : 0 ≤ C₂ := mul_nonneg (Real.sqrt_nonneg _) (rpow_nonneg (by positivity) _)
    intro y₀ y hsol
    have hM₂ : spatialSupNorm l y 2 ≤ C₂ * ‖y₀‖ := by
      have h1 := systemSolution_pullback_linfty_bound (α := α) (L₀ := L₀) (k := k) (γ := γ)
        (t₁ := 1) (T := 2) (β := fun _ ↦ 0) hL₀ hk zero_lt_one one_lt_two hα0 hα1 hsol
        continuousOn_const (fun _ _ ↦ differentiableAt_const _)
        (fun t ht ↦ by
          rw [deriv_const]
          have h1kt : 0 < 1 + k * t := by nlinarith [ht.1]
          have hlt : 0 < l t := movingBoundary_pos hL₀ hk (by linarith [ht.1])
          have hq_nonpos : -k * γ * (1 + k * t)⁻¹ ≤ 0 := by
            have : 0 < k * γ * (1 + k * t)⁻¹ := by positivity
            linarith
          have hrhs_nonneg : 0 ≤ ((1 - α) ^ 2 / 4) * (l t) ^ (α - 2) := by
            have : 0 ≤ (l t) ^ (α - 2) := rpow_nonneg hlt.le _
            positivity
          dsimp [l] at hrhs_nonneg
          linarith)
      simpa [C₂, I₂, l, mul_assoc, mul_left_comm, mul_comm] using h1
    set A := C₂ * ‖y₀‖ * (3 : ℝ) ^ (1 / (2 - α)) *
      Real.exp ((l 2) ^ (2 - α) / ((2 - α) ^ 2 * 3))
    have hA_nonneg : 0 ≤ A := by positivity
    have hbound_T : ∀ T ≥ (3 : ℝ), spatialSupNorm l y T ≤ A * (T + 1) ^ (-(1 / (2 - α))) := by
      intro T hT
      have h2T : (2 : ℝ) < T := by linarith
      have hl2_pos : 0 < l 2 := movingBoundary_pos hL₀ hk (by norm_num)
      have hlT_pos : 0 < l T := movingBoundary_pos hL₀ hk (by linarith)
      have hsign : ∀ s : ℝ, s = 1 ∨ s = -1 →
          ∀ x ∈ Icc 0 (l T), s * y x T ≤ barenblattSupersol α A x T := by
        intro s hs
        have hle := noncylindrical_le_of_parabolicBoundary_le (l := l)
          (a := fun x _ ↦ x ^ α) (b := fun _ _ ↦ 0)
          (u := fun x t ↦ s * y x t - barenblattSupersol α A x t) (M := 0)
          h2T
          (fun t ht ↦ (differentiableAt_movingBoundary hk
            (by linarith [ht.1])).continuousAt.continuousWithinAt)
          (fun t ht ↦ movingBoundary_pos hL₀ hk (by linarith [ht.1]))
          ((continuousOn_const.mul (hsol.1 2 T zero_lt_two h2T.le)).sub
            (barenblattSupersol_continuousOn hα1 (by norm_num)))
          (fun p _ hx ↦ rpow_pos_of_pos hx.1 α)
          (fun p _ hx ↦ continuousAt_id.rpow_const (Or.inl hx.1.ne'))
          (fun p ht hx ↦ by
            obtain ⟨hc2_y, htd_y, _, heq_y⟩ := hsol.2.2.1 p ⟨by linarith [ht.1], hx⟩
            obtain ⟨hc2_w, htd_w, heq_w⟩ :=
              barenblattSupersol_pde (t := p.2) hα1 hx.1 (by linarith [ht.1])
            refine ⟨(contDiffAt_const.mul hc2_y).sub hc2_w, (htd_y.const_mul s).sub htd_w, ?_⟩
            have hd_t : deriv (fun r ↦ s * y p.1 r - barenblattSupersol α A p.1 r) p.2 =
                s * deriv (fun r ↦ y p.1 r) p.2 -
                  deriv (fun r ↦ barenblattSupersol α A p.1 r) p.2 :=
              ((htd_y.hasDerivAt.const_mul s).sub htd_w.hasDerivAt).deriv
            have hev_dx : deriv (fun ξ ↦ s * y ξ p.2 - barenblattSupersol α A ξ p.2) =ᶠ[𝓝 p.1]
                fun ξ ↦ s * deriv (fun ζ ↦ y ζ p.2) ξ -
                  deriv (fun ζ ↦ barenblattSupersol α A ζ p.2) ξ := by
              filter_upwards [Ioo_mem_nhds hx.1 hx.2] with ξ hξ
              obtain ⟨hc2_y', _, _, _⟩ := hsol.2.2.1 (ξ, p.2) ⟨by linarith [ht.1], hξ⟩
              obtain ⟨hc2_w', _, _⟩ :=
                barenblattSupersol_pde (t := p.2) hα1 hξ.1 (by linarith [ht.1])
              exact (((hc2_y'.differentiableAt two_ne_zero).hasDerivAt.const_mul s).sub
                (hc2_w'.differentiableAt two_ne_zero).hasDerivAt).deriv
            have hev_ax :
                (fun x ↦ x ^ α * deriv (fun ξ ↦ s * y ξ p.2 - barenblattSupersol α A ξ p.2) x)
                  =ᶠ[𝓝 p.1]
                fun x ↦ s * (x ^ α * deriv (fun ζ ↦ y ζ p.2) x) -
                  x ^ α * deriv (fun ζ ↦ barenblattSupersol α A ζ p.2) x := by
              filter_upwards [hev_dx] with ξ hξ; rw [hξ]; ring
            have hx_rpow : DifferentiableAt ℝ (fun x : ℝ ↦ x ^ α) p.1 :=
              (differentiableAt_id : DifferentiableAt ℝ id p.1).rpow_const (Or.inl hx.1.ne')
            have hd_a1 : DifferentiableAt ℝ (fun x ↦ x ^ α * deriv (fun ζ ↦ y ζ p.2) x) p.1 :=
              hx_rpow.mul ((hc2_y.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero)
            have hd_a2 : DifferentiableAt ℝ
                (fun x ↦ x ^ α * deriv (fun ζ ↦ barenblattSupersol α A ζ p.2) x) p.1 :=
              hx_rpow.mul ((hc2_w.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero)
            have hd_sub : deriv (fun x ↦ s * (x ^ α * deriv (fun ζ ↦ y ζ p.2) x) -
                x ^ α * deriv (fun ζ ↦ barenblattSupersol α A ζ p.2) x) p.1 =
                s * deriv (fun x ↦ x ^ α * deriv (fun ζ ↦ y ζ p.2) x) p.1 -
                  deriv (fun x ↦ x ^ α * deriv (fun ζ ↦ barenblattSupersol α A ζ p.2) x) p.1 :=
              ((hd_a1.hasDerivAt.const_mul s).sub hd_a2.hasDerivAt).deriv
            rw [hd_t, hev_ax.deriv_eq, hd_sub, hev_dx.self_of_nhds, zero_mul, add_zero]
            linear_combination s * heq_y - heq_w)
          (fun x hx ↦ by
            have hy_abs : |y x 2| ≤ C₂ * ‖y₀‖ := by
              rcases hx.1.eq_or_lt with rfl | hx0
              · rw [(hsol.2.1 2 zero_lt_two).1, abs_zero]
                exact mul_nonneg hC₂_nonneg (norm_nonneg _)
              · rcases hx.2.eq_or_lt with hxl | hxl
                · rw [hxl, (hsol.2.1 2 zero_lt_two).2, abs_zero]
                  exact mul_nonneg hC₂_nonneg (norm_nonneg _)
                · have hbdd : BddAbove (range fun ξ : Ioo 0 (l 2) ↦ |y ξ.1 2|) := by
                    have hcont2 : ContinuousOn (fun ξ ↦ |y ξ 2|) (Icc 0 (l 2)) :=
                      ((hsol.1 2 2 zero_lt_two le_rfl).comp
                        (continuous_id.prodMk continuous_const).continuousOn
                        fun ξ hξ ↦ ⟨⟨le_rfl, le_rfl⟩, hξ⟩).abs
                    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont2
                    exact ⟨B, by
                      rintro _ ⟨ξ, rfl⟩
                      exact hB (mem_image_of_mem _ (Ioo_subset_Icc_self ξ.2))⟩
                  exact (le_ciSup hbdd ⟨x, ⟨hx0, hxl⟩⟩).trans hM₂
            have hs_le : s * y x 2 ≤ |y x 2| := by
              rcases hs with rfl | rfl
              · simpa using le_abs_self (y x 2)
              · simpa using neg_le_abs (y x 2)
            have hw2_ge : C₂ * ‖y₀‖ ≤ barenblattSupersol α A x 2 := by
              rw [barenblattSupersol_apply]
              have hxrpow : x ^ (2 - α) ≤ (l 2) ^ (2 - α) :=
                rpow_le_rpow hx.1 hx.2 h2α.le
              have hexp_ge : Real.exp (-((l 2) ^ (2 - α)) / ((2 - α) ^ 2 * (2 + 1))) ≤
                  Real.exp (-(x ^ (2 - α)) / ((2 - α) ^ 2 * (2 + 1))) := by
                rw [Real.exp_le_exp]
                exact div_le_div_of_nonneg_right (neg_le_neg hxrpow) (by positivity)
              have h3_cancel : (3 : ℝ) ^ (1 / (2 - α)) * (2 + 1 : ℝ) ^ (-(1 / (2 - α))) = 1 := by
                rw [show (2 + 1 : ℝ) = 3 by norm_num, ← rpow_add zero_lt_three,
                  add_neg_cancel, rpow_zero]
              have hexp_cancel : Real.exp ((l 2) ^ (2 - α) / ((2 - α) ^ 2 * 3)) *
                  Real.exp (-((l 2) ^ (2 - α)) / ((2 - α) ^ 2 * (2 + 1))) = 1 := by
                rw [← Real.exp_add]
                convert Real.exp_zero using 2; ring
              calc C₂ * ‖y₀‖
                  = C₂ * ‖y₀‖ *
                      ((3 : ℝ) ^ (1 / (2 - α)) * (2 + 1 : ℝ) ^ (-(1 / (2 - α)))) *
                      (Real.exp ((l 2) ^ (2 - α) / ((2 - α) ^ 2 * 3)) *
                        Real.exp (-((l 2) ^ (2 - α)) / ((2 - α) ^ 2 * (2 + 1)))) := by
                    rw [h3_cancel, hexp_cancel, mul_one, mul_one]
                _ = A * (2 + 1 : ℝ) ^ (-(1 / (2 - α))) *
                      Real.exp (-((l 2) ^ (2 - α)) / ((2 - α) ^ 2 * (2 + 1))) := by
                    dsimp [A]; ring
                _ ≤ A * (2 + 1 : ℝ) ^ (-(1 / (2 - α))) *
                      Real.exp (-(x ^ (2 - α)) / ((2 - α) ^ 2 * (2 + 1))) :=
                    mul_le_mul_of_nonneg_left hexp_ge
                      (mul_nonneg hA_nonneg (rpow_nonneg (by norm_num) _))
            linarith)
          (fun t ht ↦ by
            have ht0 : 0 < t := by linarith [ht.1]
            rw [(hsol.2.1 t ht0).1, (hsol.2.1 t ht0).2]
            simp only [mul_zero, zero_sub]
            exact ⟨neg_nonpos.mpr (barenblattSupersol_nonneg hA_nonneg ht0.le),
              neg_nonpos.mpr (barenblattSupersol_nonneg hA_nonneg ht0.le)⟩)
        intro x hx
        linarith [hle T ⟨h2T.le, le_rfl⟩ x hx]
      have hne : Nonempty (Ioo 0 (l T)) := ⟨⟨l T / 2, half_pos hlT_pos, half_lt_self hlT_pos⟩⟩
      refine ciSup_le fun x ↦ ?_
      have hx_cc : x.1 ∈ Icc 0 (l T) := Ioo_subset_Icc_self x.2
      have hp1 := hsign 1 (Or.inl rfl) x.1 hx_cc
      have hn1 := hsign (-1) (Or.inr rfl) x.1 hx_cc
      rw [one_mul] at hp1
      rw [neg_one_mul] at hn1
      have habs : |y x.1 T| ≤ barenblattSupersol α A x.1 T := abs_le.mpr ⟨by linarith, by linarith⟩
      exact habs.trans (barenblattSupersol_le_decay hA_nonneg x.2.1.le (by linarith))
    have hupper : Tendsto (fun T : ℝ ↦ A * (T + 1) ^ (-(1 / (2 - α)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ ↦ T + 1) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      simpa using ((tendsto_rpow_neg_atTop (inv_pos.mpr h2α)).comp h1).const_mul A
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun T ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with T hT
    exact hbound_T T hT

/-! ### General Moving-Boundary Comparison (`Remark 1.4`) -/

/-- **General moving-boundary comparison (`Remark 1.4`)**: if a moving boundary `S(t)` satisfies
`0 < S(t) ≤ l₂(t)` on `[t₁, T]`, `y` solves `y_t - (x^α y_x)_x = 0` on `(0, S(t))` with
homogeneous lateral boundary conditions `y(0, t) = y(S(t), t) = 0`, and `y₂` solves the same
equation on `(0, l₂(t))` with `y₂ ≥ 0` on its parabolic boundary and `|y(x, t₁)| ≤ y₂(x, t₁)`
on `[0, S(t₁)]`, then `sup_{x ∈ (0, S(t))} |y(x, t)| ≤ sup_{x ∈ (0, l₂(t))} |y₂(x, t)|` for
all `t ∈ [t₁, T]`. -/
theorem general_boundary_supNorm_le_of_upper {α t₁ T : ℝ} {S l₂ : ℝ → ℝ} {y y₂ : ℝ → ℝ → ℝ}
    (ht₁T : t₁ < T)
    (hS_cont : ContinuousOn S (Icc t₁ T))
    (hl_cont : ContinuousOn l₂ (Icc t₁ T))
    (hS_pos : ∀ t ∈ Icc t₁ T, 0 < S t)
    (hSl : ∀ t ∈ Icc t₁ T, S t ≤ l₂ t)
    (hy₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ y₂ p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ T ∧ p.1 ∈ Icc 0 (l₂ p.2)})
    (hy_cont : ContinuousOn (fun p : ℝ × ℝ ↦ y p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ T ∧ p.1 ∈ Icc 0 (S p.2)})
    (hy₂pde : ∀ p : ℝ × ℝ, p.2 ∈ Ioo t₁ T → p.1 ∈ Ioo 0 (l₂ p.2) →
      ContDiffAt ℝ 2 (fun x ↦ y₂ x p.2) p.1 ∧
      DifferentiableAt ℝ (fun t ↦ y₂ p.1 t) p.2 ∧
      deriv (fun t ↦ y₂ p.1 t) p.2 - deriv (fun x ↦ x ^ α * deriv (fun ξ ↦ y₂ ξ p.2) x) p.1 = 0)
    (hypde : ∀ p : ℝ × ℝ, p.2 ∈ Ioo t₁ T → p.1 ∈ Ioo 0 (S p.2) →
      ContDiffAt ℝ 2 (fun x ↦ y x p.2) p.1 ∧
      DifferentiableAt ℝ (fun t ↦ y p.1 t) p.2 ∧
      deriv (fun t ↦ y p.1 t) p.2 - deriv (fun x ↦ x ^ α * deriv (fun ξ ↦ y ξ p.2) x) p.1 = 0)
    (hy₂_init_nonneg : ∀ x ∈ Icc 0 (l₂ t₁), 0 ≤ y₂ x t₁)
    (hy₂_lat_nonneg : ∀ t ∈ Icc t₁ T, 0 ≤ y₂ 0 t ∧ 0 ≤ y₂ (l₂ t) t)
    (hy_lat_zero : ∀ t ∈ Icc t₁ T, y 0 t = 0 ∧ y (S t) t = 0)
    (hinit_dom : ∀ x ∈ Icc 0 (S t₁), |y x t₁| ≤ y₂ x t₁) :
    ∀ t ∈ Icc t₁ T, spatialSupNorm S y t ≤ spatialSupNorm l₂ y₂ t := by
  have hcmp := noncylindrical_narrower_comparison (α := α) (t₁ := t₁) (T := T)
    (L := S) (l := l₂) ht₁T hS_cont hl_cont hS_pos hSl hy₂_cont hy_cont
    hy₂pde hypde hy₂_init_nonneg hy₂_lat_nonneg hy_lat_zero hinit_dom
  intro t ht
  have hSt : 0 < S t := hS_pos t ht
  have hlt : 0 < l₂ t := lt_of_lt_of_le hSt (hSl t ht)
  have hne : Nonempty (Ioo 0 (S t)) := ⟨⟨S t / 2, half_pos hSt, half_lt_self hSt⟩⟩
  have hbdd : BddAbove (range fun ξ : Ioo 0 (l₂ t) ↦ |y₂ ξ.1 t|) := by
    have hcont_t : ContinuousOn (fun ξ ↦ |y₂ ξ t|) (Icc 0 (l₂ t)) :=
      (hy₂_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun ξ hξ ↦ ⟨ht, hξ⟩).abs
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont_t
    exact ⟨B, by rintro _ ⟨ξ, rfl⟩; exact hB (mem_image_of_mem _ (Ioo_subset_Icc_self ξ.2))⟩
  refine ciSup_le fun x ↦ ?_
  have hx_wide : x.1 ∈ Ioo 0 (l₂ t) := ⟨x.2.1, x.2.2.trans_le (hSl t ht)⟩
  have hpt := hcmp t ht x.1 (Ioo_subset_Icc_self x.2)
  exact hpt.trans ((le_abs_self _).trans (le_ciSup hbdd ⟨x.1, hx_wide⟩))

/-! ### Main Stability Classification Theorems (`Theorem \ref{cor2}`, `Theorem \ref{t1.2}`) -/

/-- **Theorem 1.1**: complete $L^\infty$-stability characterization for the
nondegenerate moving-boundary parabolic system `\eqref{e1}` (`α = 0`, `0 < L₀`, `0 < k`):
- `(i)` exponentially stable in the `L∞` sense for `γ ≤ 0`;
- `(ii)` subexponentially stable in the `L∞` sense for `0 < γ < 1 / 2`;
- `(iii)` only polynomially stable in the `L∞` sense for `γ ≥ 1 / 2` (polynomially stable,
  and neither subexponentially nor exponentially stable). -/
theorem nondegenerate_stability_classification {L₀ k : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k) :
    (∀ γ ≤ (0 : ℝ), IsExponentiallyStable 0 L₀ k γ) ∧
    (∀ γ ∈ Ioo (0 : ℝ) (1 / 2), IsSubexponentiallyStable 0 L₀ k γ) ∧
    (∀ γ ≥ (1 / 2 : ℝ),
      IsPolynomiallyStable 0 L₀ k γ ∧
      ¬ IsSubexponentiallyStable 0 L₀ k γ ∧
      ¬ IsExponentiallyStable 0 L₀ k γ) := by
  refine ⟨fun γ hγ ↦ nondegenerate_exponential_stable hL₀ hk hγ,
    fun γ hγ ↦ nondegenerate_subexponential_stable hL₀ hk hγ.1 hγ.2,
    fun γ hγ ↦ ?_⟩
  rcases hγ.eq_or_lt with rfl | hgt
  · refine ⟨nondegenerate_polynomial_stable_at_half hL₀ hk, ?_, ?_⟩
    · simpa [show (2 : ℝ) - 0 = 2 by norm_num] using
        degenerate_not_subexponential_stable_crit (α := 0) le_rfl zero_lt_one hL₀ hk
    · simpa [show (2 : ℝ) - 0 = 2 by norm_num] using
        degenerate_not_exponential_stable_crit (α := 0) le_rfl zero_lt_one hL₀ hk
  · refine ⟨nondegenerate_polynomial_stable_gt_half hL₀ hk hgt, ?_, ?_⟩
    · exact degenerate_not_subexponential_stable_gt_crit (α := 0) le_rfl zero_lt_one hL₀ hk
        (by simpa [show (2 : ℝ) - 0 = 2 by norm_num] using hgt)
    · exact degenerate_not_exponential_stable_gt_crit (α := 0) le_rfl zero_lt_one hL₀ hk
        (by simpa [show (2 : ℝ) - 0 = 2 by norm_num] using hgt)

/-- **Theorem 1.2**: complete $L^\infty$-stability characterization for the
degenerate moving-boundary parabolic system `\eqref{e1}` (`0 < α < 1`, `0 < L₀`, `0 < k`):
- exponentially stable for `γ ≤ 0`;
- subexponentially stable for `0 < γ < 1 / (2 - α)`;
- only polynomially stable for `γ = 1 / (2 - α)`;
- `L∞`-stable (`IsLInftyStable`), but neither exponentially nor subexponentially stable, for
  `γ > 1 / (2 - α)`. -/
theorem degenerate_stability_classification {α L₀ k : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) :
    (∀ γ ≤ (0 : ℝ), IsExponentiallyStable α L₀ k γ) ∧
    (∀ γ ∈ Ioo (0 : ℝ) (1 / (2 - α)), IsSubexponentiallyStable α L₀ k γ) ∧
    (IsPolynomiallyStable α L₀ k (1 / (2 - α)) ∧
      ¬ IsSubexponentiallyStable α L₀ k (1 / (2 - α)) ∧
      ¬ IsExponentiallyStable α L₀ k (1 / (2 - α))) ∧
    (∀ γ > 1 / (2 - α),
      IsLInftyStable α L₀ k γ ∧
      ¬ IsExponentiallyStable α L₀ k γ ∧
      ¬ IsSubexponentiallyStable α L₀ k γ) := by
  refine ⟨fun γ hγ ↦ degenerate_exponential_stable hα0 hα1 hL₀ hk hγ,
    fun γ hγ ↦ degenerate_subexponential_stable hα0 hα1 hL₀ hk hγ.1 hγ.2,
    ⟨degenerate_polynomial_stable_at_crit hα0 hα1 hL₀ hk,
      degenerate_not_subexponential_stable_crit hα0.le hα1 hL₀ hk,
      degenerate_not_exponential_stable_crit hα0.le hα1 hL₀ hk⟩,
    fun γ hγ ↦ ⟨systemSolution_isLInftyStable hα0.le hα1 hL₀ hk,
      degenerate_not_exponential_stable_gt_crit hα0.le hα1 hL₀ hk hγ,
      degenerate_not_subexponential_stable_gt_crit hα0.le hα1 hL₀ hk hγ⟩⟩

/-! ### Positive Effect of Degeneracy (`Remark 1.3`) and Strictness of Hierarchy (`Remark 1.1`) -/

/-- **Remark 1.3**: at the critical exponent `γ = 1 / 2`, the nondegenerate system (`α = 0`) is
only polynomially stable (not subexponentially stable), whereas for every `0 < α < 1` the
degenerate system IS subexponentially stable because `1 / 2 < 1 / (2 - α)`. -/
theorem degeneracy_improves_critical_half_stability {L₀ k : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k) :
    ¬ IsSubexponentiallyStable 0 L₀ k (1 / 2) ∧
    ∀ α ∈ Ioo (0 : ℝ) 1, IsSubexponentiallyStable α L₀ k (1 / 2) := by
  refine ⟨?_, fun α hα ↦ ?_⟩
  · simpa [show (2 : ℝ) - 0 = 2 by norm_num] using
      degenerate_not_subexponential_stable_crit (α := 0) le_rfl zero_lt_one hL₀ hk
  · have hhalf_lt : (1 / 2 : ℝ) < 1 / (2 - α) := by
      have h2α : 0 < 2 - α := by linarith [hα.2]
      rw [div_lt_div_iff₀ zero_lt_two h2α]
      linarith [hα.1]
    exact degenerate_subexponential_stable hα.1 hα.2 hL₀ hk (by norm_num) hhalf_lt

/-- **Remark 1.1 (strictness)**: polynomial `L∞` stability does not imply subexponential `L∞`
stability, witnessed by `α = 0` and `γ = 1 / 2`. -/
theorem stability_hierarchy_strict {L₀ k : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k) :
    IsPolynomiallyStable 0 L₀ k (1 / 2) ∧ ¬ IsSubexponentiallyStable 0 L₀ k (1 / 2) := by
  refine ⟨nondegenerate_polynomial_stable_at_half hL₀ hk, ?_⟩
  simpa [show (2 : ℝ) - 0 = 2 by norm_num] using
    degenerate_not_subexponential_stable_crit (α := 0) le_rfl zero_lt_one hL₀ hk

end Papers.arxiv_2511_05783

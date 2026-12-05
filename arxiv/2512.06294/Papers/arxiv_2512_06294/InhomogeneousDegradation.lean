module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Arthur Theuer, Zhou Fang,
   Ankit Gupta, Mustafa Khammash, "Interpretable Neural Approximation of Stochastic Reaction
   Dynamics with Guaranteed Reliability", arXiv:2512.06294 (v1),
   https://arxiv.org/abs/2512.06294. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06294.JumpCalculus
public import Papers.arxiv_2512_06294.PureDegradationProcess

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact Time-Inhomogeneous Doob h-Transform for Pure Degradation

Concrete, non-degenerate realization of `IsInhomogeneousReactionProcess` on `[0, T]` obtained via
the exact analytical Doob `h`-transform of `pureDegradationNetwork` (`S → ∅`) for the bounded
strictly positive observable `doobTestObs y = (1 / 2)^(y 0)`, together with closed-form expected
output, exact Doob propensity matching, and uniform pathwise likelihood-ratio bounds under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2512_06294.doobTestObs`, `doobPureDeathExpectedOutput`: observable
  `y ↦ (1 / 2)^(y 0)` and exact closed-form expected output `(1 - (1 / 2) e^{-θ t})^(x 0)`.
* `Papers.arxiv_2512_06294.doobRate`, `doobCumHazard`, `doobDeathTime`: time-dependent hazard
  rate `θ / (1 - (1 / 2) e^{-θ (T - s)})`, cumulative hazard, and exact inverse death-time map.
* `Papers.arxiv_2512_06294.doobPureDeathPropensity`, `doobPureDeathPropensity_eq_doobTransform`:
  state- and time-dependent tilted propensity matching the exact Doob `h`-transform
  `λ_0(y) Π_{ζ_0} U(y, f, T - s)`.
* `Papers.arxiv_2512_06294.doobPureDeathCount`, `doobPureDeathState`,
  `isInhomogeneousReactionProcess_doobPureDegradation`: genuine `IsInhomogeneousReactionProcess`
  realization on `PureDeathSample` under `pureDegradationMeasure 1`.
* `Papers.arxiv_2512_06294.pathwiseLikelihoodRatio_doobPureDeath_bounds`,
  `pathwiseLikelihoodRatioLeft_doobPureDeath_bounds`: uniform bounds `0 < L ≤ exp (θ * T * x 0)`
  on `[0, T]`.

## Source correspondence

* `main_out.tex` (`arXiv:2512.06294v1`):
  Equations (`eq:x_is_methods`), (`eq:is_for_training`), and the pure degradation running example
  (lines 711–735).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06294

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

section DoobHazard

/-- Strictly positive, bounded, non-constant test observable `f(y) = (1 / 2)^(y 0)` for the exact
Doob `h`-transform of the pure degradation network. -/
noncomputable def doobTestObs (y : Fin 1 → ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (y 0)

/-- Definitional expansion of `doobTestObs`. -/
theorem doobTestObs_def (y : Fin 1 → ℕ) :
    doobTestObs y = (1 / 2 : ℝ) ^ (y 0) := by rfl

/-- Pointwise evaluation rule for `doobTestObs`. -/
@[simp]
theorem doobTestObs_apply (y : Fin 1 → ℕ) :
    doobTestObs y = (1 / 2 : ℝ) ^ (y 0) := by rfl

/-- `doobTestObs` is strictly positive at every state. -/
theorem doobTestObs_pos (y : Fin 1 → ℕ) : 0 < doobTestObs y := by
  rw [doobTestObs_apply]
  positivity

/-- `doobTestObs` is bounded above by `1` at every state. -/
theorem doobTestObs_le_one (y : Fin 1 → ℕ) : doobTestObs y ≤ 1 := by
  rw [doobTestObs_apply]
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Exact closed-form expected output `U(x, doobTestObs, t) = (1 - (1 / 2) e^{-θ t})^(x 0)` for the
pure degradation network. -/
theorem doobPureDeathExpectedOutput {θ : ℝ} (hθ : 0 < θ) (x : Fin 1 → ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    expectedOutput (pureDegradationMeasure θ) pureDegradationState x doobTestObs t =
      (1 - (1 / 2 : ℝ) * Real.exp (-(θ * t))) ^ (x 0) := by
  rw [expectedOutput_pureDegradation hθ x doobTestObs ht]
  have hbin := add_pow ((1 / 2 : ℝ) * Real.exp (-(θ * t))) (1 - Real.exp (-(θ * t))) (x 0)
  have hsum_eq : (1 / 2 : ℝ) * Real.exp (-(θ * t)) + (1 - Real.exp (-(θ * t))) =
      1 - (1 / 2 : ℝ) * Real.exp (-(θ * t)) := by ring
  rw [hsum_eq] at hbin
  rw [hbin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [doobTestObs_apply, mul_pow]
  ring

/-- Time-dependent per-molecule hazard rate `r(s) = θ / (1 - (1 / 2) e^{-θ (T - s)})` of the exact
Doob `h`-transform for `doobTestObs` on `[0, T]`. -/
noncomputable def doobRate (θ T s : ℝ) : ℝ :=
  θ / (1 - (1 / 2 : ℝ) * Real.exp (-(θ * (T - s))))

/-- Definitional expansion of `doobRate`. -/
theorem doobRate_def (θ T s : ℝ) :
    doobRate θ T s = θ / (1 - (1 / 2 : ℝ) * Real.exp (-(θ * (T - s)))) := by rfl

/-- Uniform bounds `θ ≤ doobRate θ T s ≤ 2 * θ` for all `s ≤ T` when `θ > 0`. -/
theorem doobRate_bounds {θ T s : ℝ} (hθ : 0 < θ) (hs : s ≤ T) :
    θ ≤ doobRate θ T s ∧ doobRate θ T s ≤ 2 * θ := by
  rw [doobRate_def]
  have hexp_pos : 0 < Real.exp (-(θ * (T - s))) := Real.exp_pos _
  have hexp_le : Real.exp (-(θ * (T - s))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hden_ge : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) * Real.exp (-(θ * (T - s))) := by linarith
  have hden_pos : 0 < 1 - (1 / 2 : ℝ) * Real.exp (-(θ * (T - s))) := by linarith
  have hden_le : 1 - (1 / 2 : ℝ) * Real.exp (-(θ * (T - s))) ≤ 1 := by linarith
  exact ⟨(le_div_iff₀ hden_pos).mpr (by nlinarith), (div_le_iff₀ hden_pos).mpr (by nlinarith)⟩

/-- `doobRate θ T` is genuinely time-varying on `[0, T]` whenever `θ > 0` and `T > 0`. -/
theorem doobRate_zero_lt_self {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) :
    doobRate θ T 0 < doobRate θ T T := by
  rw [doobRate_def, doobRate_def]
  have hexp_lt : Real.exp (-(θ * (T - 0))) < 1 := by
    rw [sub_zero, Real.exp_lt_one_iff]
    nlinarith
  have hden0 : (1 / 2 : ℝ) < 1 - (1 / 2 : ℝ) * Real.exp (-(θ * (T - 0))) := by linarith
  have hdenT : 1 - (1 / 2 : ℝ) * Real.exp (-(θ * (T - T))) = 1 / 2 := by
    rw [sub_self, mul_zero, neg_zero, Real.exp_zero]
    norm_num
  rw [hdenT]
  exact div_lt_div_of_pos_left hθ (by positivity) hden0

/-- Continuity of `s ↦ doobRate θ T s` on `(-∞, T]` when `θ > 0`. -/
theorem continuousOn_doobRate_Iic {θ T : ℝ} (hθ : 0 < θ) :
    ContinuousOn (doobRate θ T) (Set.Iic T) := by
  have hfun : doobRate θ T = fun s ↦ θ / (1 - (1 / 2 : ℝ) * Real.exp (-(θ * (T - s)))) :=
    funext fun s ↦ doobRate_def θ T s
  rw [hfun]
  refine ContinuousOn.div continuousOn_const ?_ fun s hs ↦ ?_
  · exact continuousOn_const.sub (continuousOn_const.mul
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_const.sub continuous_id)).neg)
        |>.continuousOn))
  · have hexp_le : Real.exp (-(θ * (T - s))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Iic.mp hs])
    linarith

/-- Cumulative per-molecule hazard `A(t) = ∫_0^t doobRate θ T s ds` on `(-∞, T]`, extended
linearly with slope `θ` for `t > T`. -/
noncomputable def doobCumHazard (θ T t : ℝ) : ℝ :=
  if t ≤ T then
    Real.log ((Real.exp (θ * T) - 1 / 2) / (Real.exp (θ * (T - t)) - 1 / 2))
  else
    Real.log (2 * Real.exp (θ * T) - 1) + θ * (t - T)

/-- Definitional expansion of `doobCumHazard`. -/
theorem doobCumHazard_def (θ T t : ℝ) :
    doobCumHazard θ T t =
      if t ≤ T then
        Real.log ((Real.exp (θ * T) - 1 / 2) / (Real.exp (θ * (T - t)) - 1 / 2))
      else
        Real.log (2 * Real.exp (θ * T) - 1) + θ * (t - T) := by rfl

/-- `doobCumHazard θ T` vanishes at `t = 0` when `θ > 0` and `T > 0`. -/
theorem doobCumHazard_zero {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) :
    doobCumHazard θ T 0 = 0 := by
  rw [doobCumHazard_def, ite_eq_left_iff.mpr fun h ↦ (h hT.le).elim, sub_zero]
  have hpos : 0 < Real.exp (θ * T) - 1 / 2 := by
    have h1 : 1 < Real.exp (θ * T) := Real.one_lt_exp_iff.mpr (mul_pos hθ hT)
    linarith
  rw [div_self hpos.ne', Real.log_one]

/-- Value of `doobCumHazard θ T` at the terminal horizon `T`. -/
theorem doobCumHazard_self (θ T : ℝ) :
    doobCumHazard θ T T = Real.log (2 * Real.exp (θ * T) - 1) := by
  rw [doobCumHazard_def, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, sub_self, mul_zero,
    Real.exp_zero]
  congr 1
  ring

/-- `doobCumHazard θ T T` is strictly positive when `θ > 0` and `T > 0`. -/
theorem doobCumHazard_self_pos {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) :
    0 < doobCumHazard θ T T := by
  rw [doobCumHazard_self]
  refine Real.log_pos ?_
  have h1 : 1 < Real.exp (θ * T) := Real.one_lt_exp_iff.mpr (mul_pos hθ hT)
  linarith

/-- `doobCumHazard θ T` is strictly increasing on `ℝ` when `θ > 0` and `T > 0`. -/
theorem strictMono_doobCumHazard {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) :
    StrictMono (doobCumHazard θ T) := by
  have hnum_pos : 0 < Real.exp (θ * T) - 1 / 2 := by
    have h1 : 1 < Real.exp (θ * T) := Real.one_lt_exp_iff.mpr (mul_pos hθ hT)
    linarith
  intro t₁ t₂ hlt
  by_cases h₂ : t₂ ≤ T
  · have h₁ : t₁ ≤ T := hlt.le.trans h₂
    rw [doobCumHazard_def, doobCumHazard_def,
      ite_eq_left_iff.mpr fun h ↦ (h h₁).elim, ite_eq_left_iff.mpr fun h ↦ (h h₂).elim]
    have hd₂ : 0 < Real.exp (θ * (T - t₂)) - 1 / 2 := by
      have : (1 : ℝ) ≤ Real.exp (θ * (T - t₂)) := Real.one_le_exp (by nlinarith)
      linarith
    have hd_lt : Real.exp (θ * (T - t₂)) - 1 / 2 < Real.exp (θ * (T - t₁)) - 1 / 2 := by
      have : Real.exp (θ * (T - t₂)) < Real.exp (θ * (T - t₁)) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      linarith
    exact Real.log_lt_log (div_pos hnum_pos (hd₂.trans hd_lt))
      (div_lt_div_of_pos_left hnum_pos hd₂ hd_lt)
  · by_cases h₁ : t₁ ≤ T
    · have hle_T : doobCumHazard θ T t₁ ≤ doobCumHazard θ T T := by
        rcases h₁.eq_or_lt with rfl | h₁lt
        · exact le_rfl
        · rw [doobCumHazard_def, doobCumHazard_self, ite_eq_left_iff.mpr fun h ↦ (h h₁).elim]
          have hd₁ : (1 / 2 : ℝ) < Real.exp (θ * (T - t₁)) - 1 / 2 := by
            have : (1 : ℝ) < Real.exp (θ * (T - t₁)) := Real.one_lt_exp_iff.mpr (by nlinarith)
            linarith
          have hdiv : (Real.exp (θ * T) - 1 / 2) / (Real.exp (θ * (T - t₁)) - 1 / 2) <
              2 * Real.exp (θ * T) - 1 := by
            rw [div_lt_iff₀ (by linarith)]
            nlinarith
          exact (Real.log_lt_log (div_pos hnum_pos (by linarith)) hdiv).le
      have hT_lt : doobCumHazard θ T T < doobCumHazard θ T t₂ := by
        rw [doobCumHazard_self, doobCumHazard_def, ite_eq_right_iff.mpr fun h ↦ (h₂ h).elim]
        have : T < t₂ := not_le.mp h₂
        nlinarith
      exact hle_T.trans_lt hT_lt
    · rw [doobCumHazard_def, doobCumHazard_def,
        ite_eq_right_iff.mpr fun h ↦ (h₁ h).elim, ite_eq_right_iff.mpr fun h ↦ (h₂ h).elim]
      nlinarith

/-- Derivative of the unbranched cumulative hazard formula on `(-∞, T]` equals `doobRate θ T`. -/
private lemma hasDerivAt_doobCumHazard_raw {θ T s : ℝ} (hθ : 0 < θ) (hT : 0 < T) (hs : s ≤ T) :
    HasDerivAt
      (fun r ↦ Real.log ((Real.exp (θ * T) - 1 / 2) / (Real.exp (θ * (T - r)) - 1 / 2)))
      (doobRate θ T s) s := by
  have hnum_pos : 0 < Real.exp (θ * T) - 1 / 2 := by
    have : (1 : ℝ) < Real.exp (θ * T) := Real.one_lt_exp_iff.mpr (mul_pos hθ hT)
    linarith
  have hden_pos : 0 < Real.exp (θ * (T - s)) - 1 / 2 := by
    have : (1 : ℝ) ≤ Real.exp (θ * (T - s)) := Real.one_le_exp (by nlinarith)
    linarith
  have hlin : HasDerivAt (fun r ↦ θ * (T - r)) (-θ) s := by
    have h1 : HasDerivAt (fun r ↦ T - r) (-1) s := by
      simpa using (hasDerivAt_const s T).fun_sub (hasDerivAt_id s)
    simpa using h1.const_mul θ
  have hden : HasDerivAt (fun r ↦ Real.exp (θ * (T - r)) - 1 / 2)
      (Real.exp (θ * (T - s)) * (-θ)) s := by
    simpa using hlin.exp.sub_const (1 / 2 : ℝ)
  have hquot : HasDerivAt
      (fun r ↦ (Real.exp (θ * T) - 1 / 2) / (Real.exp (θ * (T - r)) - 1 / 2))
      (-(Real.exp (θ * T) - 1 / 2) * (Real.exp (θ * (T - s)) * (-θ)) /
        (Real.exp (θ * (T - s)) - 1 / 2) ^ 2) s := by
    have hq := (hasDerivAt_const s (Real.exp (θ * T) - 1 / 2)).fun_div hden hden_pos.ne'
    refine hq.congr_deriv ?_
    ring
  have hlog := hquot.log (div_pos hnum_pos hden_pos).ne'
  refine hlog.congr_deriv ?_
  rw [doobRate_def]
  have hexp_mul : Real.exp (θ * (T - s)) * Real.exp (-(θ * (T - s))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hden2 : 1 - (1 / 2 : ℝ) * Real.exp (-(θ * (T - s))) ≠ 0 := by
    have : Real.exp (-(θ * (T - s))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hrel : Real.exp (θ * (T - s)) * (1 - (1 / 2 : ℝ) * Real.exp (-(θ * (T - s)))) =
      Real.exp (θ * (T - s)) - 1 / 2 := by
    calc
      Real.exp (θ * (T - s)) * (1 - (1 / 2 : ℝ) * Real.exp (-(θ * (T - s))))
        = Real.exp (θ * (T - s)) - (1 / 2 : ℝ) *
            (Real.exp (θ * (T - s)) * Real.exp (-(θ * (T - s)))) := by ring
      _ = Real.exp (θ * (T - s)) - 1 / 2 := by rw [hexp_mul, mul_one]
  let a : ℝ := Real.exp (θ * T) - 1 / 2
  let b : ℝ := Real.exp (θ * (T - s)) - 1 / 2
  calc
    (-a * (Real.exp (θ * (T - s)) * -θ) / b ^ 2) / (a / b)
      = θ * Real.exp (θ * (T - s)) / b := by
        field_simp [show a ≠ 0 from hnum_pos.ne', show b ≠ 0 from hden_pos.ne']
    _ = θ * Real.exp (θ * (T - s)) /
          (Real.exp (θ * (T - s)) * (1 - (1 / 2 : ℝ) * Real.exp (-(θ * (T - s))))) := by
        rw [show b = Real.exp (θ * (T - s)) * (1 - (1 / 2 : ℝ) * Real.exp (-(θ * (T - s))))
          from hrel.symm]
    _ = θ / (1 - (1 / 2 : ℝ) * Real.exp (-(θ * (T - s)))) :=
        mul_div_mul_right _ _ (Real.exp_pos _).ne' |> fun h ↦ by
          rw [mul_comm (Real.exp _)]
          exact h

/-- Borel measurability of `doobCumHazard θ T`. -/
theorem measurable_doobCumHazard (θ T : ℝ) : Measurable (doobCumHazard θ T) := by
  have hfun : doobCumHazard θ T = fun t ↦
      if t ≤ T then
        Real.log ((Real.exp (θ * T) - 1 / 2) / (Real.exp (θ * (T - t)) - 1 / 2))
      else
        Real.log (2 * Real.exp (θ * T) - 1) + θ * (t - T) :=
    funext fun t ↦ doobCumHazard_def θ T t
  rw [hfun]
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ ?_
  · exact Real.measurable_log.comp (measurable_const.div
      ((Real.measurable_exp.comp
        (measurable_const.mul (measurable_const.sub measurable_id))).sub measurable_const))
  · exact measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const))

/-- Exact inverse death-time transformation `A⁻¹(u)` mapping an `Exp(1)` random variable `u` to the
Doob-tilted death time in `[0, ∞)`. -/
noncomputable def doobDeathTime (θ T u : ℝ) : ℝ :=
  if u ≤ Real.log (2 * Real.exp (θ * T) - 1) then
    T - Real.log (1 / 2 + (Real.exp (θ * T) - 1 / 2) * Real.exp (-u)) / θ
  else
    T + (u - Real.log (2 * Real.exp (θ * T) - 1)) / θ

/-- Definitional expansion of `doobDeathTime`. -/
theorem doobDeathTime_def (θ T u : ℝ) :
    doobDeathTime θ T u =
      if u ≤ Real.log (2 * Real.exp (θ * T) - 1) then
        T - Real.log (1 / 2 + (Real.exp (θ * T) - 1 / 2) * Real.exp (-u)) / θ
      else
        T + (u - Real.log (2 * Real.exp (θ * T) - 1)) / θ := by rfl

/-- Left inverse identity `doobDeathTime θ T (doobCumHazard θ T t) = t` for all `t : ℝ`. -/
theorem doobDeathTime_comp_cumHazard {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) (t : ℝ) :
    doobDeathTime θ T (doobCumHazard θ T t) = t := by
  have hnum_pos : 0 < Real.exp (θ * T) - 1 / 2 := by
    have : (1 : ℝ) < Real.exp (θ * T) := Real.one_lt_exp_iff.mpr (mul_pos hθ hT)
    linarith
  by_cases ht : t ≤ T
  · have hu_le : doobCumHazard θ T t ≤ Real.log (2 * Real.exp (θ * T) - 1) := by
      rw [← doobCumHazard_self]
      exact (strictMono_doobCumHazard hθ hT).monotone ht
    rw [doobDeathTime_def, ite_eq_left_iff.mpr fun h ↦ (h hu_le).elim,
      doobCumHazard_def, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
    have hden_pos : 0 < Real.exp (θ * (T - t)) - 1 / 2 := by
      have : (1 : ℝ) ≤ Real.exp (θ * (T - t)) := Real.one_le_exp (by nlinarith)
      linarith
    have hexp_neg : Real.exp (-Real.log ((Real.exp (θ * T) - 1 / 2) /
        (Real.exp (θ * (T - t)) - 1 / 2))) =
        (Real.exp (θ * (T - t)) - 1 / 2) / (Real.exp (θ * T) - 1 / 2) := by
      rw [Real.exp_neg, Real.exp_log (div_pos hnum_pos hden_pos), inv_div]
    rw [hexp_neg, mul_div_cancel₀ _ hnum_pos.ne']
    have hsimp : (1 / 2 : ℝ) + (Real.exp (θ * (T - t)) - 1 / 2) = Real.exp (θ * (T - t)) := by
      ring
    rw [hsimp, Real.log_exp, mul_div_cancel_left₀ _ hθ.ne']
    ring
  · have hu_gt : ¬ doobCumHazard θ T t ≤ Real.log (2 * Real.exp (θ * T) - 1) := by
      rw [← doobCumHazard_self, not_le]
      exact strictMono_doobCumHazard hθ hT (not_le.mp ht)
    rw [doobDeathTime_def, ite_eq_right_iff.mpr fun h ↦ (hu_gt h).elim,
      doobCumHazard_def, ite_eq_right_iff.mpr fun h ↦ (ht h).elim]
    field_simp [hθ.ne']
    ring

/-- Right inverse identity `doobCumHazard θ T (doobDeathTime θ T u) = u` for all `u : ℝ`. -/
theorem doobCumHazard_comp_deathTime {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) (u : ℝ) :
    doobCumHazard θ T (doobDeathTime θ T u) = u := by
  have hnum_pos : 0 < Real.exp (θ * T) - 1 / 2 := by
    have : (1 : ℝ) < Real.exp (θ * T) := Real.one_lt_exp_iff.mpr (mul_pos hθ hT)
    linarith
  have htwo_pos : 0 < 2 * Real.exp (θ * T) - 1 := by linarith
  by_cases hu : u ≤ Real.log (2 * Real.exp (θ * T) - 1)
  · have harg_ge : 1 ≤ 1 / 2 + (Real.exp (θ * T) - 1 / 2) * Real.exp (-u) := by
      have hexp_le : Real.exp u ≤ 2 * Real.exp (θ * T) - 1 := by
        have := Real.exp_le_exp.mpr hu
        rwa [Real.exp_log htwo_pos] at this
      have hprod : (1 / 2 : ℝ) * Real.exp u ≤ Real.exp (θ * T) - 1 / 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-u)).le
      have h1 : Real.exp u * Real.exp (-u) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith
    have hlog_nn : 0 ≤ Real.log (1 / 2 + (Real.exp (θ * T) - 1 / 2) * Real.exp (-u)) :=
      Real.log_nonneg harg_ge
    have ht_le : doobDeathTime θ T u ≤ T := by
      rw [doobDeathTime_def, ite_eq_left_iff.mpr fun h ↦ (h hu).elim]
      have : 0 ≤ Real.log (1 / 2 + (Real.exp (θ * T) - 1 / 2) * Real.exp (-u)) / θ :=
        div_nonneg hlog_nn hθ.le
      linarith
    rw [doobCumHazard_def, ite_eq_left_iff.mpr fun h ↦ (h ht_le).elim,
      doobDeathTime_def, ite_eq_left_iff.mpr fun h ↦ (h hu).elim]
    have hsub :
        θ * (T - (T - Real.log (1 / 2 + (Real.exp (θ * T) - 1 / 2) * Real.exp (-u)) / θ)) =
          Real.log (1 / 2 + (Real.exp (θ * T) - 1 / 2) * Real.exp (-u)) := by
      field_simp [hθ.ne']
      ring
    rw [hsub, Real.exp_log (by linarith)]
    have hden : 1 / 2 + (Real.exp (θ * T) - 1 / 2) * Real.exp (-u) - 1 / 2 =
        (Real.exp (θ * T) - 1 / 2) * Real.exp (-u) := by ring
    rw [hden, div_mul_eq_div_div, div_self hnum_pos.ne', one_div, ← Real.exp_neg, neg_neg,
      Real.log_exp]
  · have ht_gt : ¬ doobDeathTime θ T u ≤ T := by
      rw [doobDeathTime_def, ite_eq_right_iff.mpr fun h ↦ (hu h).elim, not_le]
      have hgt : Real.log (2 * Real.exp (θ * T) - 1) < u := not_le.mp hu
      have : 0 < (u - Real.log (2 * Real.exp (θ * T) - 1)) / θ := div_pos (by linarith) hθ
      linarith
    rw [doobCumHazard_def, ite_eq_right_iff.mpr fun h ↦ (ht_gt h).elim,
      doobDeathTime_def, ite_eq_right_iff.mpr fun h ↦ (hu h).elim]
    field_simp [hθ.ne']
    ring

/-- `doobDeathTime θ T` is strictly increasing on `ℝ` when `θ > 0` and `T > 0`. -/
theorem strictMono_doobDeathTime {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) :
    StrictMono (doobDeathTime θ T) := by
  intro u₁ u₂ hlt
  by_contra hnot
  have hle : doobDeathTime θ T u₂ ≤ doobDeathTime θ T u₁ := not_lt.mp hnot
  have hA := (strictMono_doobCumHazard hθ hT).monotone hle
  rw [doobCumHazard_comp_deathTime hθ hT u₂, doobCumHazard_comp_deathTime hθ hT u₁] at hA
  linarith

/-- `doobDeathTime θ T 0 = 0` when `θ > 0` and `T > 0`. -/
theorem doobDeathTime_zero {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) :
    doobDeathTime θ T 0 = 0 := by
  calc
    doobDeathTime θ T 0 = doobDeathTime θ T (doobCumHazard θ T 0) := by
      rw [doobCumHazard_zero hθ hT]
    _ = 0 := doobDeathTime_comp_cumHazard hθ hT 0

/-- Positivity equivalence `0 < doobDeathTime θ T u ↔ 0 < u`. -/
theorem doobDeathTime_pos_iff {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) (u : ℝ) :
    0 < doobDeathTime θ T u ↔ 0 < u := by
  conv_lhs => rw [← doobDeathTime_zero hθ hT]
  exact (strictMono_doobDeathTime hθ hT).lt_iff_lt

/-- Order equivalence `doobDeathTime θ T u ≤ t ↔ u ≤ doobCumHazard θ T t`. -/
theorem doobDeathTime_le_iff {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) (u t : ℝ) :
    doobDeathTime θ T u ≤ t ↔ u ≤ doobCumHazard θ T t := by
  conv_lhs => rw [← doobDeathTime_comp_cumHazard hθ hT t]
  exact (strictMono_doobDeathTime hθ hT).le_iff_le

/-- Strict order equivalence `t < doobDeathTime θ T u ↔ doobCumHazard θ T t < u`. -/
theorem lt_doobDeathTime_iff {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) (t u : ℝ) :
    t < doobDeathTime θ T u ↔ doobCumHazard θ T t < u := by
  conv_lhs => rw [← doobDeathTime_comp_cumHazard hθ hT t]
  exact (strictMono_doobDeathTime hθ hT).lt_iff_lt

/-- Borel measurability of `doobDeathTime θ T`. -/
theorem measurable_doobDeathTime (θ T : ℝ) : Measurable (doobDeathTime θ T) := by
  have hfun : doobDeathTime θ T = fun u ↦
      if u ≤ Real.log (2 * Real.exp (θ * T) - 1) then
        T - Real.log (1 / 2 + (Real.exp (θ * T) - 1 / 2) * Real.exp (-u)) / θ
      else
        T + (u - Real.log (2 * Real.exp (θ * T) - 1)) / θ :=
    funext fun u ↦ doobDeathTime_def θ T u
  rw [hfun]
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ ?_
  · exact measurable_const.sub ((Real.measurable_log.comp
      (measurable_const.add
        (measurable_const.mul (Real.measurable_exp.comp measurable_neg)))).div_const θ)
  · exact measurable_const.add ((measurable_id.sub measurable_const).div_const θ)

end DoobHazard

section DoobProcess

/-- State- and time-dependent tilted propensity `q_0(y, s) = doobRate θ T s * y_0` of the exact
Doob `h`-transform for `pureDegradationNetwork` and `doobTestObs`. -/
noncomputable def doobPureDeathPropensity (θ T : ℝ) (_ : Fin 1) (y : Fin 1 → ℕ) (s : ℝ) : ℝ :=
  doobRate θ T s * (y 0 : ℝ)

/-- Definitional expansion of `doobPureDeathPropensity`. -/
theorem doobPureDeathPropensity_def (θ T : ℝ) (k : Fin 1) (y : Fin 1 → ℕ) (s : ℝ) :
    doobPureDeathPropensity θ T k y s = doobRate θ T s * (y 0 : ℝ) := by rfl

/-- Pointwise evaluation rule for `doobPureDeathPropensity`. -/
@[simp]
theorem doobPureDeathPropensity_apply (θ T : ℝ) (k : Fin 1) (y : Fin 1 → ℕ) (s : ℝ) :
    doobPureDeathPropensity θ T k y s = doobRate θ T s * (y 0 : ℝ) := by rfl

/-- Exact Doob `h`-transform propensity match: on `s ≤ T`, `doobPureDeathPropensity θ T k y s`
equals `λ_k(y) Π_{ζ_k} U(y, doobTestObs, T - s)`. -/
theorem doobPureDeathPropensity_eq_doobTransform {θ : ℝ} (hθ : 0 < θ) (k : Fin 1)
    (y : Fin 1 → ℕ) {s T : ℝ} (hs : s ≤ T) :
    doobPureDeathPropensity θ T k y s =
      (pureDegradationNetwork θ hθ.le).propensity k y *
        shiftRatio ((pureDegradationNetwork θ hθ.le).stoich k)
          (fun z ↦ backwardExpectedOutput (pureDegradationMeasure θ)
            pureDegradationState z doobTestObs s T) y := by
  rw [doobPureDeathPropensity_apply, pureDegradationNetwork_propensity, shiftRatio_apply,
    ← StochasticReactionNetwork.jumpTarget_apply, pureDegradationNetwork_jumpTarget_apply,
    backwardExpectedOutput_apply, backwardExpectedOutput_apply,
    doobPureDeathExpectedOutput hθ _ (sub_nonneg.mpr hs),
    doobPureDeathExpectedOutput hθ y (sub_nonneg.mpr hs)]
  rcases eq_or_ne (y 0) 0 with hy0 | hy0
  · simp [hy0]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hy0
    let c : ℝ := 1 - (1 / 2 : ℝ) * Real.exp (-(θ * (T - s)))
    have hc_pos : 0 < c := by
      have : Real.exp (-(θ * (T - s))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      dsimp only [c]
      linarith
    rw [hm, Nat.succ_eq_add_one, Nat.add_sub_cancel, doobRate_def]
    change θ / c * ((m + 1 : ℕ) : ℝ) = θ * ((m + 1 : ℕ) : ℝ) * (c ^ m / c ^ (m + 1))
    rw [pow_succ, div_mul_eq_div_div, div_self (pow_pos hc_pos m).ne']
    ring

/-- Time-inhomogeneous reaction counting process on `PureDeathSample` obtained by mapping i.i.d.
unit exponential lifetimes through `doobDeathTime θ T`. -/
noncomputable def doobPureDeathCount (θ T : ℝ) (k : Fin 1) (t : ℝ)
    (ω : PureDeathSample) : ℕ :=
  pureDegradationCount k t (ω.1, fun j ↦ doobDeathTime θ T (ω.2 j))

/-- Definitional expansion of `doobPureDeathCount`. -/
theorem doobPureDeathCount_def (θ T : ℝ) (k : Fin 1) (t : ℝ) (ω : PureDeathSample) :
    doobPureDeathCount θ T k t ω =
      pureDegradationCount k t (ω.1, fun j ↦ doobDeathTime θ T (ω.2 j)) := by rfl

/-- Time-inhomogeneous abundance process `X_η^{IS}(t, ω) = ω.1 0 - R_η^{IS}(t, ω)` for the exact
Doob `h`-transform of pure degradation. -/
noncomputable def doobPureDeathState (θ T : ℝ) (t : ℝ) (ω : PureDeathSample) : Fin 1 → ℕ :=
  pureDegradationState t (ω.1, fun j ↦ doobDeathTime θ T (ω.2 j))

/-- Definitional expansion of `doobPureDeathState`. -/
theorem doobPureDeathState_def (θ T : ℝ) (t : ℝ) (ω : PureDeathSample) :
    doobPureDeathState θ T t ω =
      pureDegradationState t (ω.1, fun j ↦ doobDeathTime θ T (ω.2 j)) := by rfl

/-- Coordinate evaluation rule for `doobPureDeathState`. -/
@[simp]
theorem doobPureDeathState_apply (θ T : ℝ) (t : ℝ) (ω : PureDeathSample) (i : Fin 1) :
    doobPureDeathState θ T t ω i = ω.1 0 - doobPureDeathCount θ T 0 t ω := by
  rw [doobPureDeathState_def, pureDegradationState_apply, doobPureDeathCount_def]

/-- Exact time-change identity relating `doobPureDeathCount` to the unit-rate `pureDegradationCount`
evaluated at `doobCumHazard θ T t`. -/
theorem doobPureDeathCount_eq_timeChange {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T)
    (k : Fin 1) (t : ℝ) (ω : PureDeathSample) :
    doobPureDeathCount θ T k t ω = pureDegradationCount k (doobCumHazard θ T t) ω := by
  classical
  rw [doobPureDeathCount_def, pureDegradationCount_def, pureDegradationCount_def]
  have hle_iff : doobCumHazard θ T t ≤ 0 ↔ t ≤ 0 := by
    conv_lhs => rw [← doobCumHazard_zero hθ hT]
    exact (strictMono_doobCumHazard hθ hT).le_iff_le
  by_cases ht : t ≤ 0
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim,
      ite_eq_left_iff.mpr fun h ↦ (h (hle_iff.mpr ht)).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim,
      ite_eq_right_iff.mpr fun h ↦ (ht (hle_iff.mp h)).elim]
    congr 1
    refine Finset.filter_congr fun j _ ↦ ?_
    rw [doobDeathTime_pos_iff hθ hT, doobDeathTime_le_iff hθ hT]

/-- Exact time-change identity relating `doobPureDeathState` to the unit-rate `pureDegradationState`
evaluated at `doobCumHazard θ T t`. -/
theorem doobPureDeathState_eq_timeChange {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T)
    (t : ℝ) (ω : PureDeathSample) :
    doobPureDeathState θ T t ω = pureDegradationState (doobCumHazard θ T t) ω := by
  ext i
  rw [doobPureDeathState_apply, pureDegradationState_apply,
    doobPureDeathCount_eq_timeChange hθ hT 0 t ω]

private lemma measurable_doobSampleMap (θ T : ℝ) :
    Measurable fun ω : PureDeathSample ↦ (ω.1, fun j ↦ doobDeathTime θ T (ω.2 j)) :=
  measurable_fst.prodMk
    (Measurable.of_eval fun j ↦
      (measurable_doobDeathTime θ T).comp ((measurable_pi_apply j).comp measurable_snd))

/-- Joint measurability of `(t, ω) ↦ doobPureDeathCount θ T k t ω`. -/
theorem measurable_uncurry_doobPureDeathCount (θ T : ℝ) (k : Fin 1) :
    Measurable (Function.uncurry (doobPureDeathCount θ T k)) :=
  (measurable_uncurry_pureDegradationCount k).comp
    (measurable_id.prodMap (measurable_doobSampleMap θ T))

/-- Joint measurability of `(t, ω) ↦ doobPureDeathState θ T t ω`. -/
theorem measurable_uncurry_doobPureDeathState (θ T : ℝ) :
    Measurable (Function.uncurry (doobPureDeathState θ T)) :=
  measurable_uncurry_pureDegradationState.comp
    (measurable_id.prodMap (measurable_doobSampleMap θ T))

private lemma isGoodDeathSample_doobMap {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T)
    {x : Fin 1 → ℕ} {ω : PureDeathSample} (hω : IsGoodDeathSample x ω) :
    IsGoodDeathSample x (ω.1, fun j ↦ doobDeathTime θ T (ω.2 j)) := by
  rw [isGoodDeathSample_iff] at hω ⊢
  refine ⟨hω.1, fun j hj ↦ (doobDeathTime_pos_iff hθ hT (ω.2 j)).mpr (hω.2.1 j hj), ?_⟩
  intro i hi j hj hij
  exact (strictMono_doobDeathTime hθ hT).injective.ne (hω.2.2 hi hj hij)

/-- Every good death sample path `ω` starting at `x` yields an orderly `IsReactionTrajectoryOn`
for the exact Doob-tilted propensity `doobPureDeathPropensity θ T` on `[0, T]`. -/
theorem isReactionTrajectoryOn_doobPureDeath_of_good {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T)
    {x : Fin 1 → ℕ} {ω : PureDeathSample} (hω : IsGoodDeathSample x ω) :
    IsReactionTrajectoryOn (pureDegradationNetwork θ hθ.le) T (doobPureDeathPropensity θ T) x
      (doobPureDeathState θ T · ω) (fun k t ↦ doobPureDeathCount θ T k t ω) := by
  have hbase := (isReactionTrajectory_of_good hθ (isGoodDeathSample_doobMap hθ hT hω)).toOn T
  refine
    { state_nonpos := hbase.state_nonpos
      count_nonpos := hbase.count_nonpos
      count_mono := hbase.count_mono
      count_right_continuous := hbase.count_right_continuous
      unit_disjoint_jumps := hbase.unit_disjoint_jumps
      rtc_eq := hbase.rtc_eq
      jump_propensity_pos := fun k s hs0 hsT hjump ↦ ?_ }
  have hpos : 0 < θ * (rtcPreJumpState (pureDegradationNetwork θ hθ.le) x
      (fun m r ↦ doobPureDeathCount θ T m r ω) s 0 : ℝ) := by
    simpa [pureDegradationNetwork_propensity, doobPureDeathCount_def] using
      hbase.jump_propensity_pos k s hs0 hsT hjump
  have hstate_pos :
      0 < (rtcPreJumpState (pureDegradationNetwork θ hθ.le) x
        (fun m r ↦ doobPureDeathCount θ T m r ω) s 0 : ℝ) := by
    by_contra hle
    have : θ * (rtcPreJumpState (pureDegradationNetwork θ hθ.le) x
        (fun m r ↦ doobPureDeathCount θ T m r ω) s 0 : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hθ.le (not_lt.mp hle)
    linarith
  rw [doobPureDeathPropensity_apply]
  exact mul_pos (hθ.trans_le (doobRate_bounds hθ hsT).1) hstate_pos

end DoobProcess

section InhomogeneousProcessVerification

private lemma measurable_doobRate (θ T : ℝ) : Measurable (doobRate θ T) := by
  have hfun : doobRate θ T = fun s ↦ θ / (1 - (1 / 2 : ℝ) * Real.exp (-(θ * (T - s)))) :=
    funext fun s ↦ doobRate_def θ T s
  rw [hfun]
  exact measurable_const.div (measurable_const.sub (measurable_const.mul
    (Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub measurable_id)).neg)))

private lemma map_withDensity_doobRate_eq_volume {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) :
    ((volume.restrict (Set.Ioc 0 T)).withDensity
        (fun s ↦ ENNReal.ofReal (doobRate θ T s))).map (doobCumHazard θ T) =
      volume.restrict (Set.Ioc 0 (doobCumHazard θ T T)) := by
  let A := doobCumHazard θ T
  let invA := doobDeathTime θ T
  let r := doobRate θ T
  have hr_cont : ContinuousOn r (Set.Icc 0 T) :=
    (continuousOn_doobRate_Iic hθ).mono Set.Icc_subset_Iic_self
  have hr_int_sub : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ T →
      ∫⁻ s in Set.Ioc u v, ENNReal.ofReal (r s) = ENNReal.ofReal (A v - A u) := by
    intro u v hu huv hv
    have hsub : Set.Icc u v ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hu hv
    have hint : IntegrableOn r (Set.Ioc u v) volume :=
      (hr_cont.mono hsub).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun s hs ↦ hθ.le.trans (doobRate_bounds hθ (hs.2.trans hv)).1)),
      ← intervalIntegral.integral_of_le huv]
    let F : ℝ → ℝ := fun s ↦
      Real.log ((Real.exp (θ * T) - 1 / 2) / (Real.exp (θ * (T - s)) - 1 / 2))
    have hF_deriv : ∀ s ∈ Set.uIcc u v, HasDerivAt F (r s) s := by
      intro s hs
      rw [Set.uIcc_of_le huv] at hs
      exact hasDerivAt_doobCumHazard_raw hθ hT (hs.2.trans hv)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      ((hr_cont.mono hsub).intervalIntegrable_of_Icc huv)]
    have hFu : F u = A u := by
      dsimp only [F, A]; rw [doobCumHazard_def, ite_eq_left_iff.mpr fun h ↦ (h (huv.trans hv)).elim]
    have hFv : F v = A v := by
      dsimp only [F, A]; rw [doobCumHazard_def, ite_eq_left_iff.mpr fun h ↦ (h hv).elim]
    rw [hFu, hFv]
  have hfin_lhs : IsFiniteMeasure
      (((volume.restrict (Set.Ioc 0 T)).withDensity (fun s ↦ ENNReal.ofReal (r s))).map A) := by
    have : IsFiniteMeasure
        ((volume.restrict (Set.Ioc 0 T)).withDensity (fun s ↦ ENNReal.ofReal (r s))) := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        hr_int_sub le_rfl hT.le le_rfl]
      exact ENNReal.ofReal_lt_top
    exact Measure.isFiniteMeasure_map _ A
  have hfin_rhs : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (A T))) :=
    ⟨by simp [Real.volume_Ioc]⟩
  refine Measure.ext_of_Ioc_finite _ _ ?_ fun a b hab ↦ ?_
  · rw [Measure.map_apply (measurable_doobCumHazard θ T) MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      hr_int_sub le_rfl hT.le le_rfl]
    dsimp only [A]
    rw [doobCumHazard_zero hθ hT, sub_zero, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  · rw [Measure.map_apply (measurable_doobCumHazard θ T) measurableSet_Ioc,
      withDensity_apply _ ((measurable_doobCumHazard θ T) measurableSet_Ioc),
      Measure.restrict_restrict ((measurable_doobCumHazard θ T) measurableSet_Ioc),
      Measure.restrict_apply measurableSet_Ioc]
    let a' := max a 0
    let b' := min b (A T)
    have hinter : Set.Ioc a b ∩ Set.Ioc 0 (A T) = Set.Ioc a' b' := by
      ext u; simp [a', b', and_assoc, and_left_comm]
    have hpre : A ⁻¹' Set.Ioc a b ∩ Set.Ioc 0 T = Set.Ioc (invA a') (invA b') := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
      have h0 : 0 = invA 0 := (doobDeathTime_zero hθ hT).symm
      have hT_eq : T = invA (A T) := (doobDeathTime_comp_cumHazard hθ hT T).symm
      have hinv_max : invA a' = max (invA a) (invA 0) :=
        (strictMono_doobDeathTime hθ hT).monotone.map_max
      have hinv_min : invA b' = min (invA b) (invA (A T)) :=
        (strictMono_doobDeathTime hθ hT).monotone.map_min
      have hlt_a : invA a < s ↔ a < A s := by
        dsimp only [A, invA]
        conv_rhs => rw [← doobCumHazard_comp_deathTime hθ hT a]
        exact (strictMono_doobCumHazard hθ hT).lt_iff_lt.symm
      have hle_b : s ≤ invA b ↔ A s ≤ b := by
        dsimp only [A, invA]
        conv_rhs => rw [← doobCumHazard_comp_deathTime hθ hT b]
        exact (strictMono_doobCumHazard hθ hT).le_iff_le.symm
      rw [hinv_max, hinv_min, ← h0, ← hT_eq, max_lt_iff, le_min_iff, hlt_a, hle_b]
      tauto
    rw [hpre, hinter]
    by_cases hlt : a' < b'
    · have ha'0 : 0 ≤ invA a' := by
        rw [← doobDeathTime_zero hθ hT]
        exact (strictMono_doobDeathTime hθ hT).monotone (le_max_right a 0)
      have hb'T : invA b' ≤ T := by
        rw [← doobDeathTime_comp_cumHazard hθ hT T]
        exact (strictMono_doobDeathTime hθ hT).monotone (min_le_right b (A T))
      have hinv_le : invA a' ≤ invA b' := (strictMono_doobDeathTime hθ hT).monotone hlt.le
      rw [hr_int_sub ha'0 hinv_le hb'T]
      dsimp only [A, invA]
      rw [doobCumHazard_comp_deathTime hθ hT b', doobCumHazard_comp_deathTime hθ hT a',
        Real.volume_Ioc]
    · have hge : b' ≤ a' := not_lt.mp hlt
      have hinv_ge : invA b' ≤ invA a' := (strictMono_doobDeathTime hθ hT).monotone hge
      simp [Set.Ioc_eq_empty_of_le hge, Set.Ioc_eq_empty_of_le hinv_ge]

/-- Exact time-inhomogeneous Doob `h`-transform realization of `pureDegradationNetwork` on `[0, T]`
for `doobTestObs y = (1 / 2)^(y 0)` satisfies `IsInhomogeneousReactionProcess`. -/
theorem isInhomogeneousReactionProcess_doobPureDegradation {θ T : ℝ}
    (hθ : 0 < θ) (hT : 0 < T) :
    IsInhomogeneousReactionProcess (pureDegradationNetwork θ hθ.le) T
      (doobPureDeathPropensity θ T) (pureDegradationMeasure 1)
      (doobPureDeathState θ T) (doobPureDeathCount θ T) where
  isProbabilityMeasure x := isProbabilityMeasure_pureDegradationMeasure zero_lt_one x
  measurable_state := measurable_uncurry_doobPureDeathState θ T
  measurable_count := measurable_uncurry_doobPureDeathCount θ T
  propensity_nonneg _ y s hs :=
    mul_nonneg (hθ.le.trans (doobRate_bounds hθ hs.2).1) (Nat.cast_nonneg (y 0))
  propensity_eq_zero_of_neg k y s i _ hneg := by
    rw [Subsingleton.elim i 0, pureDegradationNetwork_stoich_apply] at hneg
    have hy0 : y 0 = 0 := by omega
    simp [doobPureDeathPropensity_apply, hy0]
  integrableOn_propensity _ y :=
    ((continuousOn_doobRate_Iic hθ |>.mono Set.Icc_subset_Iic_self).mul
      continuousOn_const).integrableOn_Icc
  ae_trajectory x :=
    (ae_isGoodDeathSample zero_lt_one x).mono fun _ hω ↦
      isReactionTrajectoryOn_doobPureDeath_of_good hθ hT hω
  integral_compensated_eq_zero x k H hH hm hIntCount hIntComp := by
    have : IsProbabilityMeasure (pureDegradationMeasure 1 x) :=
      isProbabilityMeasure_pureDegradationMeasure zero_lt_one x
    let A := doobCumHazard θ T
    let invA := doobDeathTime θ T
    let ν_T : Measure ℝ := volume.restrict (Set.Ioc 0 T)
    let ν_A : Measure ℝ := volume.restrict (Set.Ioc 0 (A T))
    let μ_w : Measure ℝ := ν_T.withDensity (fun s ↦ ENNReal.ofReal (doobRate θ T s))
    have hAT_pos : 0 < A T := doobCumHazard_self_pos hθ hT
    have hmap_eq : μ_w.map A = ν_A := map_withDensity_doobRate_eq_volume hθ hT
    have hfin_νT : IsFiniteMeasure ν_T := ⟨by simp [ν_T, Real.volume_Ioc]⟩
    have hfin_νA : IsFiniteMeasure ν_A := ⟨by simp [ν_A, Real.volume_Ioc]⟩
    have hfin_μw : IsFiniteMeasure μ_w := by
      refine ⟨?_⟩
      have h1 : μ_w Set.univ = ν_A Set.univ := by
        rw [← hmap_eq, Measure.map_apply (measurable_doobCumHazard θ T) MeasurableSet.univ,
          Set.preimage_univ]
      rw [h1]
      exact measure_lt_top ν_A Set.univ
    let e : ℝ ≃ᵐ ℝ :=
      { toFun := A
        invFun := invA
        left_inv := doobDeathTime_comp_cumHazard hθ hT
        right_inv := doobCumHazard_comp_deathTime hθ hT
        measurable_toFun := measurable_doobCumHazard θ T
        measurable_invFun := measurable_doobDeathTime θ T }
    have hmp_e : MeasurePreserving e μ_w ν_A := ⟨e.measurable, hmap_eq⟩
    have hmp_inv : MeasurePreserving e.symm ν_A μ_w := hmp_e.symm e
    let Htilde : ℝ → PureDeathSample → ℝ := fun u ω ↦ H (invA u) ω
    have hHtilde_past :
        IsStrictlyPastDependent pureDegradationState pureDegradationCount Htilde := by
      rw [isStrictlyPastDependent_def] at hH ⊢
      intro u ω₁ ω₂ hu hpast
      have hs_pos : 0 < invA u := (doobDeathTime_pos_iff hθ hT u).mpr hu
      refine hH hs_pos fun r hr ↦ ?_
      have hAr_lt : A r < u := by
        have := strictMono_doobCumHazard hθ hT hr
        rwa [doobCumHazard_comp_deathTime hθ hT u] at this
      have hp := hpast (A r) hAr_lt
      refine ⟨?_, fun m ↦ ?_⟩
      · rw [doobPureDeathState_eq_timeChange hθ hT r ω₁,
          doobPureDeathState_eq_timeChange hθ hT r ω₂, hp.1]
      · rw [doobPureDeathCount_eq_timeChange hθ hT m r ω₁,
          doobPureDeathCount_eq_timeChange hθ hT m r ω₂, hp.2 m]
    have hm_Htilde : AEStronglyMeasurable (Function.uncurry Htilde)
        (ν_A.prod (pureDegradationMeasure 1 x)) := by
      have hac : μ_w.prod (pureDegradationMeasure 1 x) ≪ ν_T.prod (pureDegradationMeasure 1 x) :=
        Measure.AbsolutelyContinuous.prod (withDensity_absolutelyContinuous ν_T _)
          Measure.AbsolutelyContinuous.rfl
      have hm_w : AEStronglyMeasurable (Function.uncurry H)
          (μ_w.prod (pureDegradationMeasure 1 x)) := hm.mono_ac hac
      have hmp_prod : MeasurePreserving (Prod.map e.symm id)
          (ν_A.prod (pureDegradationMeasure 1 x)) (μ_w.prod (pureDegradationMeasure 1 x)) :=
        hmp_inv.prod (MeasurePreserving.id _)
      exact hm_w.comp_measurePreserving hmp_prod
    have hcount_eq : ∀ {ω : PureDeathSample}, IsGoodDeathSample x ω → ∀ (Φ : ℝ → ℝ),
        countingIntegral (pureDegradationCount k · ω) (fun u ↦ Φ (invA u)) 0 (A T) =
          countingIntegral (doobPureDeathCount θ T k · ω) Φ 0 T := by
      intro ω hω Φ
      rw [countingIntegral_eq_sum_of_good hω k _ (A T),
        show countingIntegral (doobPureDeathCount θ T k · ω) Φ 0 T =
          ∑ j ∈ Finset.range (x 0),
            if invA (ω.2 j) ∈ Set.Ioc 0 T then Φ (invA (ω.2 j)) else 0 from
          countingIntegral_eq_sum_of_good (isGoodDeathSample_doobMap hθ hT hω) k Φ T]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmem : invA (ω.2 j) ∈ Set.Ioc 0 T ↔ ω.2 j ∈ Set.Ioc 0 (A T) := by
        simp only [Set.mem_Ioc, invA, A, doobDeathTime_pos_iff hθ hT, doobDeathTime_le_iff hθ hT]
      by_cases hj : ω.2 j ∈ Set.Ioc 0 (A T)
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim,
          ite_eq_left_iff.mpr fun h ↦ (h (hmem.mpr hj)).elim]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hj (hmem.mp h)).elim]
    have hae_slice : ∀ᵐ ω ∂(pureDegradationMeasure 1 x),
        AEStronglyMeasurable (fun u ↦ Htilde u ω) ν_A :=
      hm_Htilde.prodMk_right
    have hr_meas : Measurable (fun s ↦ ENNReal.ofReal (doobRate θ T s)) :=
      ENNReal.measurable_ofReal.comp (measurable_doobRate θ T)
    have hcomp_eq : ∀ {ω : PureDeathSample},
        AEStronglyMeasurable (fun u ↦ Htilde u ω) ν_A → ∀ (g : ℝ → ℝ), Continuous g →
        (∫ u in (0 : ℝ)..A T,
            (pureDegradationNetwork 1 zero_le_one).propensity k (pureDegradationState u ω) *
              g (Htilde u ω)) =
          ∫ s in (0 : ℝ)..T,
            doobPureDeathPropensity θ T k (doobPureDeathState θ T s ω) s * g (H s ω) := by
      intro ω hm_ω g hg
      rw [intervalIntegral.integral_of_le hAT_pos.le, intervalIntegral.integral_of_le hT.le]
      change (∫ u, (pureDegradationNetwork 1 zero_le_one).propensity k
          (pureDegradationState u ω) * g (Htilde u ω) ∂ν_A) =
        ∫ s, doobPureDeathPropensity θ T k (doobPureDeathState θ T s ω) s * g (H s ω) ∂ν_T
      have hst_meas : Measurable (fun u : ℝ ↦ (pureDegradationState u ω 0 : ℝ)) :=
        Measurable.of_discrete.comp ((measurable_pi_apply 0).comp
          (measurable_uncurry_pureDegradationState.comp (measurable_id.prodMk measurable_const)))
      have hφ_sm : AEStronglyMeasurable
          (fun u : ℝ ↦ (pureDegradationNetwork 1 zero_le_one).propensity k
            (pureDegradationState u ω) * g (Htilde u ω)) (μ_w.map A) := by
        rw [hmap_eq]
        have hfun : (fun u : ℝ ↦ (pureDegradationNetwork 1 zero_le_one).propensity k
              (pureDegradationState u ω) * g (Htilde u ω)) =
            (fun u : ℝ ↦ (pureDegradationState u ω 0 : ℝ)) * fun u : ℝ ↦ g (Htilde u ω) := by
          ext u; simp [pureDegradationNetwork_propensity]
        rw [hfun]
        exact hst_meas.aestronglyMeasurable.mul (hg.comp_aestronglyMeasurable hm_ω)
      rw [← hmap_eq, integral_map (measurable_doobCumHazard θ T).aemeasurable hφ_sm,
        integral_withDensity_eq_integral_toReal_smul hr_meas
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae ?_
      change ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun s hs ↦ ?_
      dsimp only
      have hr_nn : 0 ≤ doobRate θ T s := hθ.le.trans (doobRate_bounds hθ hs.2).1
      rw [ENNReal.toReal_ofReal hr_nn, smul_eq_mul, pureDegradationNetwork_propensity,
        doobPureDeathPropensity_apply, one_mul,
        ← doobPureDeathState_eq_timeChange hθ hT s ω]
      dsimp only [Htilde, invA]
      rw [doobDeathTime_comp_cumHazard hθ hT s]
      ring
    have hIntCount' : Integrable
        (fun ω ↦ countingIntegral (pureDegradationCount k · ω) (fun u ↦ |Htilde u ω|) 0 (A T))
        (pureDegradationMeasure 1 x) := by
      refine hIntCount.congr ?_
      filter_upwards [ae_isGoodDeathSample zero_lt_one x] with ω hω
      exact (hcount_eq hω (fun s ↦ |H s ω|)).symm
    have hIntComp' : Integrable
        (fun ω ↦ ∫ u in (0 : ℝ)..A T,
          (pureDegradationNetwork 1 zero_le_one).propensity k (pureDegradationState u ω) *
            |Htilde u ω|)
        (pureDegradationMeasure 1 x) := by
      refine hIntComp.congr ?_
      filter_upwards [hae_slice] with ω hω
      exact (hcomp_eq hω abs continuous_abs).symm
    have hzero := (isReactionProcess_pureDegradation zero_lt_one).integral_compensated_eq_zero
      x k (A T) hAT_pos.le Htilde hHtilde_past hm_Htilde hIntCount' hIntComp'
    calc
      (∫ ω, compensatedIntegral (doobPureDeathCount θ T k · ω)
            (fun s ↦ doobPureDeathPropensity θ T k (doobPureDeathState θ T s ω) s)
            (H · ω) 0 T ∂(pureDegradationMeasure 1 x))
        = ∫ ω, compensatedIntegral (pureDegradationCount k · ω)
            (fun u ↦ (pureDegradationNetwork 1 zero_le_one).propensity k
              (pureDegradationState u ω)) (Htilde · ω) 0 (A T) ∂(pureDegradationMeasure 1 x) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_isGoodDeathSample zero_lt_one x, hae_slice] with ω hω hω_sm
          rw [compensatedIntegral_apply, compensatedIntegral_apply,
            hcount_eq hω (H · ω), hcomp_eq hω_sm (fun y ↦ y) continuous_id]
      _ = 0 := hzero

end InhomogeneousProcessVerification

section LikelihoodRatioBounds

private lemma integral_propensity_diff_doob_le {θ T : ℝ} (hθ : 0 < θ) {x : Fin 1 → ℕ}
    {X : ℝ → (Fin 1 → ℕ)} {R : Fin 1 → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn (pureDegradationNetwork θ hθ.le) T
      (doobPureDeathPropensity θ T) x X R)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    -(∫ s in (0 : ℝ)..t,
        ((pureDegradationNetwork θ hθ.le).propensity 0 (X s) -
          doobPureDeathPropensity θ T 0 (X s) s)) ≤
      θ * T * (x 0 : ℝ) := by
  rw [← intervalIntegral.integral_neg]
  have hcont_sub : ∀ y : Fin 1 → ℕ,
      IntervalIntegrable
        (fun s ↦ -((pureDegradationNetwork θ hθ.le).propensity 0 y -
          doobPureDeathPropensity θ T 0 y s)) volume 0 t := by
    intro y
    refine ContinuousOn.intervalIntegrable_of_Icc ht0 ?_
    have hfun : (fun s ↦ -((pureDegradationNetwork θ hθ.le).propensity 0 y -
          doobPureDeathPropensity θ T 0 y s)) =
        fun s ↦ (doobRate θ T s - θ) * (y 0 : ℝ) := by
      ext s; simp only [pureDegradationNetwork_propensity, doobPureDeathPropensity_apply]; ring
    rw [hfun]
    exact (((continuousOn_doobRate_Iic hθ).mono
      (Set.Icc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr htT))).sub continuousOn_const).mul
      continuousOn_const
  have hint : IntervalIntegrable
      (fun s ↦ -((pureDegradationNetwork θ hθ.le).propensity 0 (X s) -
        doobPureDeathPropensity θ T 0 (X s) s)) volume 0 t :=
    htraj.intervalIntegrable_comp_state le_rfl ht0 htT hcont_sub
  have hmono :
      (∫ s in (0 : ℝ)..t,
          -((pureDegradationNetwork θ hθ.le).propensity 0 (X s) -
            doobPureDeathPropensity θ T 0 (X s) s)) ≤
        ∫ _ in (0 : ℝ)..t, θ * (x 0 : ℝ) := by
    refine intervalIntegral.integral_mono_on ht0 hint intervalIntegrable_const fun s hs ↦ ?_
    rw [pureDegradationNetwork_propensity, doobPureDeathPropensity_apply]
    have hrb := doobRate_bounds hθ (hs.2.trans htT)
    have hrtc := htraj.rtc_eq s hs.1 (hs.2.trans htT) 0
    rw [Fin.sum_univ_one, pureDegradationNetwork_stoich_apply] at hrtc
    have hXle : (X s 0 : ℝ) ≤ (x 0 : ℝ) := by
      have : X s 0 ≤ x 0 := by omega
      exact_mod_cast this
    calc
      -(θ * (X s 0 : ℝ) - doobRate θ T s * (X s 0 : ℝ))
        = (doobRate θ T s - θ) * (X s 0 : ℝ) := by ring
      _ ≤ θ * (x 0 : ℝ) :=
        mul_le_mul (by linarith) hXle (Nat.cast_nonneg _) hθ.le
  calc
    (∫ s in (0 : ℝ)..t,
        -((pureDegradationNetwork θ hθ.le).propensity 0 (X s) -
          doobPureDeathPropensity θ T 0 (X s) s))
      ≤ ∫ _ in (0 : ℝ)..t, θ * (x 0 : ℝ) := hmono
    _ = t * (θ * (x 0 : ℝ)) := by simp; ring
    _ ≤ θ * T * (x 0 : ℝ) := by
      have hnn : 0 ≤ θ * (x 0 : ℝ) := mul_nonneg hθ.le (Nat.cast_nonneg _)
      nlinarith

private lemma log_propensity_ratio_doob_nonpos {θ T : ℝ} (hθ : 0 < θ) {x : Fin 1 → ℕ}
    {X : ℝ → (Fin 1 → ℕ)} {R : Fin 1 → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn (pureDegradationNetwork θ hθ.le) T
      (doobPureDeathPropensity θ T) x X R)
    {s : ℝ} (hs0 : 0 < s) (hsT : s ≤ T) (hjump : 0 < countingJump (R 0) s) :
    (countingJump (R 0) s : ℝ) *
      Real.log ((pureDegradationNetwork θ hθ.le).propensity 0
        (rtcPreJumpState (pureDegradationNetwork θ hθ.le) x R s) /
        doobPureDeathPropensity θ T 0
          (rtcPreJumpState (pureDegradationNetwork θ hθ.le) x R s) s) ≤ 0 := by
  have hpos := htraj.jump_propensity_pos 0 s hs0 hsT hjump
  rw [doobPureDeathPropensity_apply] at hpos ⊢
  rw [pureDegradationNetwork_propensity]
  have hrb := doobRate_bounds hθ hsT
  have hpre_pos :
      0 < (rtcPreJumpState (pureDegradationNetwork θ hθ.le) x R s 0 : ℝ) := by
    by_contra hle
    have : doobRate θ T s * (rtcPreJumpState (pureDegradationNetwork θ hθ.le) x R s 0 : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hθ.le.trans hrb.1) (not_lt.mp hle)
    linarith
  rw [mul_div_mul_right _ _ hpre_pos.ne']
  have hlog : Real.log (θ / doobRate θ T s) ≤ 0 :=
    Real.log_nonpos (div_pos hθ (hθ.trans_le hrb.1)).le
      ((div_le_one (hθ.trans_le hrb.1)).mpr hrb.1)
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hlog

/-- Uniform likelihood-ratio bounds `0 < pathwiseLikelihoodRatio ≤ exp (θ * T * x 0)` on `[0, T]`
for any trajectory of the exact Doob `h`-transform of pure degradation. -/
theorem pathwiseLikelihoodRatio_doobPureDeath_bounds {θ T : ℝ} (hθ : 0 < θ) {x : Fin 1 → ℕ}
    {X : ℝ → (Fin 1 → ℕ)} {R : Fin 1 → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn (pureDegradationNetwork θ hθ.le) T
      (doobPureDeathPropensity θ T) x X R)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    0 < pathwiseLikelihoodRatio (pureDegradationNetwork θ hθ.le) (doobPureDeathPropensity θ T)
        x X R 0 t ∧
      pathwiseLikelihoodRatio (pureDegradationNetwork θ hθ.le) (doobPureDeathPropensity θ T)
        x X R 0 t ≤ Real.exp (θ * T * (x 0 : ℝ)) := by
  rw [pathwiseLikelihoodRatio_apply]
  refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr ?_⟩
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  have hcnt : countingIntegral (R 0)
      (fun s ↦ Real.log ((pureDegradationNetwork θ hθ.le).propensity 0
        (rtcPreJumpState (pureDegradationNetwork θ hθ.le) x R s) /
        doobPureDeathPropensity θ T 0
          (rtcPreJumpState (pureDegradationNetwork θ hθ.le) x R s) s)) 0 t ≤ 0 := by
    rw [countingIntegral_eq_sum_toFinset (htraj.count_mono 0)]
    refine Finset.sum_nonpos fun s hs ↦ ?_
    rw [Set.Finite.mem_toFinset] at hs
    exact log_propensity_ratio_doob_nonpos hθ htraj hs.1.1 (hs.1.2.trans htT) hs.2
  linarith [integral_propensity_diff_doob_le hθ htraj ht0 htT]

/-- Uniform left-limit likelihood-ratio bounds `0 < pathwiseLikelihoodRatioLeft ≤ exp (θ * T * x 0)`
on `[0, T]` for any trajectory of the exact Doob `h`-transform of pure degradation. -/
theorem pathwiseLikelihoodRatioLeft_doobPureDeath_bounds {θ T : ℝ} (hθ : 0 < θ) {x : Fin 1 → ℕ}
    {X : ℝ → (Fin 1 → ℕ)} {R : Fin 1 → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn (pureDegradationNetwork θ hθ.le) T
      (doobPureDeathPropensity θ T) x X R)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    0 < pathwiseLikelihoodRatioLeft (pureDegradationNetwork θ hθ.le) (doobPureDeathPropensity θ T)
        x X R 0 t ∧
      pathwiseLikelihoodRatioLeft (pureDegradationNetwork θ hθ.le) (doobPureDeathPropensity θ T)
        x X R 0 t ≤ Real.exp (θ * T * (x 0 : ℝ)) := by
  rw [pathwiseLikelihoodRatioLeft_apply]
  refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr ?_⟩
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  have hcnt : countingIntegralLeft (R 0)
      (fun s ↦ Real.log ((pureDegradationNetwork θ hθ.le).propensity 0
        (rtcPreJumpState (pureDegradationNetwork θ hθ.le) x R s) /
        doobPureDeathPropensity θ T 0
          (rtcPreJumpState (pureDegradationNetwork θ hθ.le) x R s) s)) 0 t ≤ 0 := by
    rw [countingIntegralLeft_eq_sum_toFinset (htraj.count_mono 0)]
    refine Finset.sum_nonpos fun s hs ↦ ?_
    rw [Set.Finite.mem_toFinset] at hs
    exact log_propensity_ratio_doob_nonpos hθ htraj hs.1.1 (hs.1.2.le.trans htT) hs.2
  linarith [integral_propensity_diff_doob_le hθ htraj ht0 htT]

end LikelihoodRatioBounds

end Papers.arxiv_2512_06294

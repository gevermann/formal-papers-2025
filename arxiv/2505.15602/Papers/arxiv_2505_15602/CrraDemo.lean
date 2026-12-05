module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Cheridito, Jean-Loup Dupret,
   Donatien Hainaut, "Deep Learning for Continuous-Time Stochastic Control with Jumps",
   arXiv:2505.15602 (v3), https://arxiv.org/abs/2505.15602. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Papers.arxiv_2505_15602.ConsumptionInvestmentHjb

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Closed-Form `n = 1` CRRA Witness

Closed-form `n = 1` analytical realization (`crraDemoA`, `crraDemoWealth`) proving joint
non-vacuity of the discounted CRRA verification theorem (`crraJump_n1_verification_witness`) on the
full `C²` test domain `𝒟`, with `δ = 1 - γ = 1 / 2` corresponding to relative risk aversion
`γ = 1 / 2`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `crraDemoA`, `crraDemoA_def`, `crraDemoA_apply`, `crraDemoA_sq`, `crraDemoA_gt_one`,
  `crraDemoA_one`, `hasDerivAt_crraDemoA`, `differentiableAt_crraDemoA`,
  `deriv_crraDemoA_div_crraDemoA`, `crraDemoWealth`, `crraDemoWealth_def`, `crraDemoWealth_apply`.
* `crraJump_n1_verification_witness`.

## Source correspondence

* `GPI2.tex` (`arXiv:2505.15602v3`):
  * Section 5.2 and Appendix D.1 (`\label{optcv}`, lines 1028–1074).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_15602

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Gradient Matrix RealInnerProductSpace

section CrraDemoWitness

/-- Exact closed-form ODE solution `A(t) = √((3 exp(2(1 - t)) - 1) / 2)` for the `n = 1`
CRRA parameter set `T = 1`, `ρ = 1`, `δ = 1 - γ = 1 / 2` (RRA `γ = 1 / 2`), `r = 4`, `μ = ![4]`,
`σ = ![0]`, `Σ = 0`, `λ = ![0]`. -/
def crraDemoA (t : ℝ) : ℝ := Real.sqrt ((3 * Real.exp (2 * (1 - t)) - 1) / 2)

theorem crraDemoA_def :
    crraDemoA = fun t ↦ Real.sqrt ((3 * Real.exp (2 * (1 - t)) - 1) / 2) := by rfl

@[simp, grind =]
theorem crraDemoA_apply (t : ℝ) :
    crraDemoA t = Real.sqrt ((3 * Real.exp (2 * (1 - t)) - 1) / 2) := by rfl

private lemma crraDemoA_inner_pos {t : ℝ} (ht : t < 3 / 2) :
    0 < (3 * Real.exp (2 * (1 - t)) - 1) / 2 := by
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_neg1 : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (Real.exp_pos 1) hexp1
  have hexp_gt : Real.exp (-1) < Real.exp (2 * (1 - t)) := Real.exp_lt_exp.mpr (by linarith)
  linarith

theorem crraDemoA_sq {t : ℝ} (ht : t < 3 / 2) :
    crraDemoA t ^ 2 = (3 * Real.exp (2 * (1 - t)) - 1) / 2 :=
  Real.sq_sqrt (crraDemoA_inner_pos ht).le

theorem crraDemoA_gt_one {t : ℝ} (ht : t < 1) : 1 < crraDemoA t := by
  have h1 : 1 < Real.exp (2 * (1 - t)) := Real.one_lt_exp_iff.mpr (by linarith)
  exact Real.lt_sqrt_of_sq_lt (by linarith)

theorem crraDemoA_one : crraDemoA 1 = 1 := by norm_num [crraDemoA]

theorem hasDerivAt_crraDemoA {t : ℝ} (ht : t ≤ 1) :
    HasDerivAt crraDemoA ((-3 * Real.exp (2 * (1 - t))) / (2 * crraDemoA t)) t := by
  have hB : HasDerivAt (fun s : ℝ ↦ (3 * Real.exp (2 * (1 - s)) - 1) / 2)
      (-3 * Real.exp (2 * (1 - t))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s)) (-2) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).const_mul 2
    convert ((h1.exp.const_mul 3).sub_const 1).div_const 2 using 1; ring
  exact hB.sqrt (crraDemoA_inner_pos (by linarith)).ne'

theorem differentiableAt_crraDemoA {t : ℝ} (ht : t ≤ 1) : DifferentiableAt ℝ crraDemoA t :=
  (hasDerivAt_crraDemoA ht).differentiableAt

theorem deriv_crraDemoA_div_crraDemoA {t : ℝ} (ht : t ≤ 1) :
    deriv crraDemoA t / crraDemoA t = -1 - 1 / (2 * crraDemoA t ^ 2) := by
  have hsq : crraDemoA t ^ 2 = (3 * Real.exp (2 * (1 - t)) - 1) / 2 :=
    crraDemoA_sq (by linarith)
  have hpos : 0 < crraDemoA t := Real.sqrt_pos.mpr (crraDemoA_inner_pos (by linarith))
  have hexp : (-3 : ℝ) * Real.exp (2 * (1 - t)) = -(2 * crraDemoA t ^ 2 + 1) := by linarith
  rw [(hasDerivAt_crraDemoA ht).deriv, hexp]
  field_simp [hpos.ne']; ring

private lemma contDiffAt_crraDemoA {t : ℝ} (ht : t ≤ 1) : ContDiffAt ℝ 2 crraDemoA t := by
  have hB : ContDiff ℝ 2 (fun s : ℝ ↦ (3 * Real.exp (2 * (1 - s)) - 1) / 2) :=
    ((contDiff_const.mul ((contDiff_const.mul (contDiff_const.sub contDiff_id)).exp)).sub
      contDiff_const).div_const 2
  exact hB.contDiffAt.sqrt (crraDemoA_inner_pos (by linarith)).ne'

/-- Exact optimal wealth trajectory `y(s) = exp(6s) (A(s) / A(0))²` for `crraDemoA` with
`r = 4`, `δ = 1 - γ = 1 / 2`, and `y(0) = 1`. -/
def crraDemoWealth (s : ℝ) : ℝ := Real.exp (6 * s) * (crraDemoA s / crraDemoA 0) ^ 2

theorem crraDemoWealth_def :
    crraDemoWealth = fun s ↦ Real.exp (6 * s) * (crraDemoA s / crraDemoA 0) ^ 2 := by rfl

@[simp, grind =]
theorem crraDemoWealth_apply (s : ℝ) :
    crraDemoWealth s = Real.exp (6 * s) * (crraDemoA s / crraDemoA 0) ^ 2 := by rfl

private lemma crraDemoWealth_formula {s : ℝ} (hs : s < 3 / 2) :
    crraDemoWealth s =
      (3 * Real.exp 2 * Real.exp (4 * s) - Real.exp (6 * s)) / (3 * Real.exp 2 - 1) := by
  have hden : (3 * Real.exp 2 - 1 : ℝ) ≠ 0 := by
    linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)]
  have h0sq : crraDemoA 0 ^ 2 = (3 * Real.exp 2 - 1) / 2 := by
    simpa using crraDemoA_sq (t := 0) (by norm_num)
  rw [crraDemoWealth, div_pow, crraDemoA_sq hs, h0sq]
  have hexp : Real.exp (6 * s) * Real.exp (2 * (1 - s)) = Real.exp 2 * Real.exp (4 * s) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  field_simp [hden]
  rw [mul_sub, mul_one, ← mul_assoc, mul_comm (Real.exp (6 * s)) 3, mul_assoc, hexp,
    show (4 * s : ℝ) = s * 4 by ring]
  ring

private lemma hasDerivAt_crraDemoWealth {s : ℝ} (hs : s ≤ 1) :
    HasDerivAt crraDemoWealth
      ((4 - crraJumpOptimalConsumption crraDemoA (1 / 2) s) * crraDemoWealth s) s := by
  have hev : crraDemoWealth =ᶠ[𝓝 s]
      fun τ ↦ (3 * Real.exp 2 * Real.exp (4 * τ) - Real.exp (6 * τ)) / (3 * Real.exp 2 - 1) :=
    Filter.eventually_of_mem (Iio_mem_nhds (by linarith : s < 3 / 2))
      fun _ hτ ↦ crraDemoWealth_formula hτ
  have h0_pos : 0 < crraDemoA 0 := Real.sqrt_pos.mpr (crraDemoA_inner_pos (by norm_num))
  have hs_pos : 0 < crraDemoA s := Real.sqrt_pos.mpr (crraDemoA_inner_pos (by linarith))
  have hden : 3 * Real.exp 2 - 1 = 2 * crraDemoA 0 ^ 2 := by
    have h0sq : crraDemoA 0 ^ 2 = (3 * Real.exp 2 - 1) / 2 := by
      simpa using crraDemoA_sq (t := 0) (by norm_num)
    rw [h0sq]; ring
  have hcstar : crraJumpOptimalConsumption crraDemoA (1 / 2) s = (crraDemoA s ^ 2)⁻¹ := by
    rw [crraJumpOptimalConsumption_apply, show (1 / ((1 / 2 : ℝ) - 1)) = (-2 : ℝ) by norm_num,
      Real.rpow_neg hs_pos.le, Real.rpow_two]
  have h1 : HasDerivAt (fun τ : ℝ ↦ 3 * Real.exp 2 * Real.exp (4 * τ))
      (12 * Real.exp 2 * Real.exp (4 * s)) s :=
    (((hasDerivAt_id' s).const_mul 4).exp.const_mul (3 * Real.exp 2)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (6 * τ)) (6 * Real.exp (6 * s)) s :=
    (((hasDerivAt_id' s).const_mul 6).exp).congr_deriv (by ring)
  have hder : HasDerivAt (fun τ ↦
        (3 * Real.exp 2 * Real.exp (4 * τ) - Real.exp (6 * τ)) / (3 * Real.exp 2 - 1))
      ((12 * Real.exp 2 * Real.exp (4 * s) - 6 * Real.exp (6 * s)) / (3 * Real.exp 2 - 1)) s :=
    ((h1.sub h2).div_const (3 * Real.exp 2 - 1)).congr_deriv (by ring)
  have hpow : (crraDemoA s ^ 2)⁻¹ * crraDemoWealth s = Real.exp (6 * s) / crraDemoA 0 ^ 2 := by
    rw [crraDemoWealth, div_pow]; field_simp [hs_pos.ne', h0_pos.ne']
  have hrhs : (4 - crraJumpOptimalConsumption crraDemoA (1 / 2) s) * crraDemoWealth s =
      (12 * Real.exp 2 * Real.exp (4 * s) - 6 * Real.exp (6 * s)) / (3 * Real.exp 2 - 1) := by
    rw [hcstar, sub_mul, hpow, crraDemoWealth_formula (by linarith), hden]
    field_simp [h0_pos.ne']; ring
  exact (hder.congr_of_eventuallyEq hev).congr_deriv hrhs.symm

private lemma crraDemo_running_integrand_eq {s : ℝ} (hs : s ≤ 1) :
    Real.exp (-1 * (s - 0)) * crraJumpUtility (1 / 2)
        (crraJumpOptimalConsumption crraDemoA (1 / 2) s * crraDemoWealth s) =
      2 * Real.exp (2 * s) / crraDemoA 0 := by
  have h0_pos : 0 < crraDemoA 0 := Real.sqrt_pos.mpr (crraDemoA_inner_pos (by norm_num))
  have hs_pos : 0 < crraDemoA s := Real.sqrt_pos.mpr (crraDemoA_inner_pos (by linarith))
  have hprod : crraJumpOptimalConsumption crraDemoA (1 / 2) s * crraDemoWealth s =
      (Real.exp (3 * s) / crraDemoA 0) ^ (2 : ℝ) := by
    rw [crraJumpOptimalConsumption_apply, show (1 / ((1 / 2 : ℝ) - 1)) = (-2 : ℝ) by norm_num,
      Real.rpow_neg hs_pos.le, Real.rpow_two, Real.rpow_two, crraDemoWealth, div_pow, div_pow,
      show (Real.exp (3 * s)) ^ 2 = Real.exp (6 * s) by
        rw [← Real.exp_nat_mul]; congr 1; ring]
    field_simp [hs_pos.ne', h0_pos.ne']
  have hbase_pos : 0 ≤ Real.exp (3 * s) / crraDemoA 0 :=
    (div_pos (Real.exp_pos _) h0_pos).le
  rw [crraJumpUtility_apply, hprod, ← Real.rpow_mul hbase_pos, show (2 : ℝ) * (1 / 2) = 1 by
    norm_num, Real.rpow_one]
  have hexp : Real.exp (-1 * (s - 0)) * Real.exp (3 * s) = Real.exp (2 * s) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    Real.exp (-1 * (s - 0)) * (Real.exp (3 * s) / crraDemoA 0 / (1 / 2)) =
        2 * (Real.exp (-1 * (s - 0)) * Real.exp (3 * s)) / crraDemoA 0 := by ring
    _ = 2 * Real.exp (2 * s) / crraDemoA 0 := by rw [hexp]

private lemma crraDemo_running_intervalIntegrable :
    IntervalIntegrable (fun s ↦ Real.exp (-1 * (s - 0)) * crraJumpUtility (1 / 2)
      (crraJumpOptimalConsumption crraDemoA (1 / 2) s * crraDemoWealth s)) volume 0 1 := by
  have hcont : Continuous (fun s : ℝ ↦ 2 * Real.exp (2 * s) / crraDemoA 0) := by fun_prop
  refine (hcont.intervalIntegrable 0 1).congr_ae ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun s hs ↦ ?_)
  rw [Set.uIoc_of_le zero_le_one] at hs
  exact (crraDemo_running_integrand_eq hs.2).symm

private lemma crraJump_n1_reward_calc :
    let P : Measure Unit := Measure.dirac ()
    let YHat : ℝ → Unit → ℝ := fun s _ ↦ crraDemoWealth s
    let cHat : ℝ → Unit → ℝ := fun s _ ↦ crraJumpOptimalConsumption crraDemoA (1 / 2) s
    crraJumpReward P 1 1 (1 / 2) YHat cHat 0 =
      crraJumpValueAnsatz crraDemoA (1 / 2) 0 1 := by
  intro P YHat cHat
  have h0_pos : 0 < crraDemoA 0 := Real.sqrt_pos.mpr (crraDemoA_inner_pos (by norm_num))
  have hrun_eq : (∫ s in (0 : ℝ)..1, Real.exp (-1 * (s - 0)) * crraJumpUtility (1 / 2)
      (cHat s () * crraDemoWealth s)) = (Real.exp 2 - 1) / crraDemoA 0 := by
    have hcongr : Set.EqOn (fun s ↦ Real.exp (-1 * (s - 0)) * crraJumpUtility (1 / 2)
        (cHat s () * crraDemoWealth s)) (fun s ↦ 2 * Real.exp (2 * s) / crraDemoA 0)
        (Set.uIcc 0 1) := fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      exact crraDemo_running_integrand_eq hs.2
    have hder : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun τ ↦ Real.exp (2 * τ) / crraDemoA 0)
        (2 * Real.exp (2 * s) / crraDemoA 0) s := fun s _ ↦
      ((((hasDerivAt_id' s).const_mul 2).exp.div_const (crraDemoA 0))).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun s ↦ 2 * Real.exp (2 * s) / crraDemoA 0) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
    simp only [mul_one, mul_zero, Real.exp_zero]; ring
  have hterm_val : crraJumpUtility (1 / 2) (crraDemoWealth 1) = 2 * Real.exp 3 / crraDemoA 0 := by
    have hw1 : crraDemoWealth 1 = (Real.exp 3 / crraDemoA 0) ^ (2 : ℝ) := by
      rw [crraDemoWealth, crraDemoA_one, Real.rpow_two, one_div, inv_pow, div_pow,
        show (Real.exp 3) ^ 2 = Real.exp 6 by rw [← Real.exp_nat_mul]; congr 1; ring]
      simp [mul_one, div_eq_mul_inv]
    have hbase : 0 ≤ Real.exp 3 / crraDemoA 0 := (div_pos (Real.exp_pos 3) h0_pos).le
    rw [crraJumpUtility_apply, hw1, ← Real.rpow_mul hbase, show (2 : ℝ) * (1 / 2) = 1 by
      norm_num, Real.rpow_one]
    ring
  have hterm_disc : Real.exp (-1 * (1 - 0)) * crraJumpUtility (1 / 2) (crraDemoWealth 1) =
      2 * Real.exp 2 / crraDemoA 0 := by
    rw [hterm_val]
    have hexp : Real.exp (-1 * (1 - 0)) * Real.exp 3 = Real.exp 2 := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp (-1 * (1 - 0)) * (2 * Real.exp 3 / crraDemoA 0) =
          2 * (Real.exp (-1 * (1 - 0)) * Real.exp 3) / crraDemoA 0 := by ring
      _ = 2 * Real.exp 2 / crraDemoA 0 := by rw [hexp]
  rw [crraJumpReward_apply, integral_dirac, show (fun s ↦ Real.exp (-1 * (s - 0)) *
      crraJumpUtility (1 / 2) (cHat s () * YHat s ())) = fun s ↦ Real.exp (-1 * (s - 0)) *
      crraJumpUtility (1 / 2) (cHat s () * crraDemoWealth s) from rfl, hrun_eq,
    show YHat 1 () = crraDemoWealth 1 from rfl, hterm_disc, crraJumpValueAnsatz_apply,
    Real.one_rpow]
  have hsq : 3 * Real.exp 2 - 1 = 2 * crraDemoA 0 ^ 2 := by
    have h0sq : crraDemoA 0 ^ 2 = (3 * Real.exp 2 - 1) / 2 := by
      simpa using crraDemoA_sq (t := 0) (by norm_num)
    rw [h0sq]; ring
  calc
    (Real.exp 2 - 1) / crraDemoA 0 + 2 * Real.exp 2 / crraDemoA 0 =
        (3 * Real.exp 2 - 1) / crraDemoA 0 := by ring
    _ = (2 * crraDemoA 0 ^ 2) / crraDemoA 0 := by rw [hsq]
    _ = crraDemoA 0 * (1 / (1 / 2)) := by field_simp [h0_pos.ne']

/-- Exact closed-form `n = 1` verification witness for `crraJump_verification_theorem`: for
`T = 1`, `ρ = 1`, `δ = 1 - γ = 1 / 2` (RRA `γ = 1 / 2`), `r = 4`, `μ = ![4]`, `σ = ![0]`,
`Σ = 0`, `λ = ![0]`, `x₀ = 1`, the trajectory `XHat s () = (crraDemoWealth s) • e₀` is
admissible on the full `C²` test class `𝒟` and action set `crraJumpActionSet 1`, and attains
`crraJumpReward = crraJumpValueAnsatz crraDemoA (1 / 2) 0 1 = jumpCtrlValueFunction`. -/
theorem crraJump_n1_verification_witness :
    let e₀ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let P : Measure Unit := Measure.dirac ()
    let μZ : Measure ℝ := Measure.dirac (0 : ℝ)
    let μ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![4]
    let ψ : Fin 1 → ℝ → ℝ := fun _ z ↦ Real.exp z - 1
    let pStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    let XHat : ℝ → Unit → EuclideanSpace ℝ (Fin 1) := fun s _ ↦ crraDemoWealth s • e₀
    let cHat : ℝ → Unit → ℝ := fun s _ ↦ crraJumpOptimalConsumption crraDemoA (1 / 2) s
    let 𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) :=
      {w | ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ crraJumpDomain, ContDiffAt ℝ 2 w p}
    crraJumpDiscAnsatz 1 crraDemoA (1 / 2) ∈ 𝒟 ∧
    IsAdmissibleJumpControl P (crraJumpMeasure μZ 0) 1 crraJumpDomain (crraJumpActionSet 1) 𝒟
      (crraJumpRunReward 1 (1 / 2)) (crraJumpTermReward 1 (1 / 2) 1) (crraJumpDrift 4 μ)
      (crraJumpVol 0 0) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) XHat
      (fun s _ ↦ (crraJumpOptimalConsumption crraDemoA (1 / 2) s, pStar)) 0 e₀ ∧
    crraJumpReward P 1 1 (1 / 2) (fun s ω ↦ XHat s ω 0) cHat 0 =
      crraJumpValueAnsatz crraDemoA (1 / 2) 0 1 ∧
    crraJumpValueAnsatz crraDemoA (1 / 2) 0 1 =
      jumpCtrlValueFunction P (crraJumpMeasure μZ 0) 1 crraJumpDomain (crraJumpActionSet 1) 𝒟
        (crraJumpRunReward 1 (1 / 2)) (crraJumpTermReward 1 (1 / 2) 1) (crraJumpDrift 4 μ)
        (crraJumpVol 0 0) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) 0 e₀ := by
  intro e₀ P μZ μ ψ pStar XHat cHat 𝒟
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have hX0 : (fun s (ω : Unit) ↦ XHat s ω 0) = fun s _ ↦ crraDemoWealth s := by
    ext s _; simp [XHat, he₀0]
  have hy_pos : ∀ s ≤ (1 : ℝ), 0 < crraDemoWealth s := fun s hs ↦
    mul_pos (Real.exp_pos _) (sq_pos_of_pos (div_pos
      (Real.sqrt_pos.mpr (crraDemoA_inner_pos (by linarith)))
      (Real.sqrt_pos.mpr (crraDemoA_inner_pos (by norm_num)))))
  have hy_0 : crraDemoWealth 0 = 1 := by
    have h0 : crraDemoA 0 ≠ 0 := (Real.sqrt_pos.mpr (crraDemoA_inner_pos (by norm_num))).ne'
    rw [crraDemoWealth_apply, div_self h0]; norm_num
  have hvD : crraJumpDiscAnsatz 1 crraDemoA (1 / 2) ∈ 𝒟 := fun ⟨t, q⟩ ⟨ht, hq⟩ ↦ by
    rw [mem_crraJumpDomain_iff] at hq
    rw [crraJumpDiscAnsatz_def]
    simp_rw [crraJumpValueAnsatz_apply]
    have hexp : ContDiffAt ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-1 * p.1))
        (t, q) := (contDiff_const.mul contDiff_fst).exp.contDiffAt
    have hA : ContDiffAt ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ crraDemoA p.1) (t, q) :=
      (contDiffAt_crraDemoA ht.2).comp (t, q) contDiffAt_fst
    have hpow : ContDiffAt ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (p.2 0) ^ (1 / 2 : ℝ) /
        (1 / 2 : ℝ)) (t, q) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffAt.comp (t, q)
        contDiffAt_snd).rpow_const_of_ne (show q 0 ≠ 0 from hq.ne')).div_const _
    exact hexp.mul (hA.mul hpow)
  have hmeas0 : crraJumpMeasure μZ (0 : EuclideanSpace ℝ (Fin 1)) = 0 :=
    crraJumpMeasure_zero μZ
  have hc_pos : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      0 < crraJumpOptimalConsumption crraDemoA (1 / 2) s := fun _ hs ↦
    crraJumpOptimalConsumption_pos (zero_lt_one.trans (crraDemoA_gt_one hs.2))
  have hp_pos : ∀ i : Fin 1, 0 < pStar i := fun i ↦ by
    fin_cases i; norm_num [pStar]
  have hμ0 : ⟪pStar, μ - (4 : ℝ) • crraJumpOnes 1⟫_ℝ = 0 := by
    simp [PiLp.inner_apply, pStar, μ]
  have hdyn : SolvesJumpDiffusionDynkin P (crraJumpMeasure μZ 0) 1 crraJumpDomain
      (crraJumpActionSet 1) 𝒟 (crraJumpDrift 4 μ)
      (crraJumpVol (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ _ _ ↦ 1) (crraJumpAmp ψ) XHat (fun s _ ↦ (cHat s (), pStar)) 0 e₀ := by
    have hX_pos : ∀ s ≤ (1 : ℝ), XHat s () ∈ crraJumpDomain := fun s hs ↦
      mem_crraJumpDomain_iff.2 (by
        dsimp only [XHat]
        rw [PiLp.smul_apply, smul_eq_mul, he₀0, mul_one]
        exact hy_pos s hs)
    refine (solvesJumpDiffusionDynkin_iff ..).2
      ⟨.of_forall fun _ ↦ by simp only [XHat, hy_0, one_smul],
      .of_forall fun _ s hs ↦ ⟨hX_pos s hs.2.le,
        mem_crraJumpActionSet_iff.2 ⟨hc_pos s hs, hp_pos⟩⟩,
      .of_forall fun _ ↦ hX_pos 1 le_rfl,
      fun w hw ↦ ?_⟩
    let vVec : ℝ → ℝ × EuclideanSpace ℝ (Fin 1) :=
      fun s ↦ ((1 : ℝ), ((4 - cHat s ()) * crraDemoWealth s) • e₀)
    have hgen_formula : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        jumpCtrlGenerator (crraJumpMeasure μZ 0) (crraJumpDrift 4 μ)
          (crraJumpVol (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ _ _ ↦ 1) (crraJumpAmp ψ) w s (XHat s ()) (cHat s (), pStar) =
        fderiv ℝ w (s, XHat s ()) (vVec s) := by
      intro s hs
      have hxs : XHat s () ∈ crraJumpDomain := hX_pos s hs.2
      have hw2 : ContDiffAt ℝ 2 w (s, XHat s ()) := hw (s, XHat s ()) ⟨hs, hxs⟩
      have hdiff : DifferentiableAt ℝ w (s, XHat s ()) := hw2.differentiableAt (by decide)
      have hdt : jumpCtrlTimeDeriv w s (XHat s ()) = fderiv ℝ w (s, XHat s ()) ((1 : ℝ), 0) := by
        rw [jumpCtrlTimeDeriv_apply, ← fderiv_apply_one_eq_deriv, TauCeti.fderiv_slice_left hdiff]
        rfl
      have hgrad : ⟪crraJumpDrift 4 μ s (XHat s ()) (cHat s (), pStar),
            jumpCtrlSpaceGrad w s (XHat s ())⟫_ℝ =
          fderiv ℝ w (s, XHat s ()) (0, ((4 - cHat s ()) * crraDemoWealth s) • e₀) := by
        rw [jumpCtrlSpaceGrad_apply, real_inner_comm, inner_gradient_left,
          TauCeti.fderiv_slice_right hdiff, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inr_apply, crraJumpDrift_apply]
        simp [XHat, hμ0, e₀]
      have hjmp : jumpCtrlJumpIntegral (crraJumpMeasure μZ 0) (crraJumpAmp ψ) w s (XHat s ())
          (cHat s (), pStar) = 0 := by
        rw [jumpCtrlJumpIntegral_apply, hmeas0, integral_zero_measure]
      have hvol : Matrix.trace ((crraJumpVol (0 : EuclideanSpace ℝ (Fin 1))
          (0 : Matrix (Fin 1) (Fin 1) ℝ) s (XHat s ()) (cHat s (), pStar) *
          (crraJumpVol (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ)
            s (XHat s ()) (cHat s (), pStar))ᵀ) *
          jumpCtrlSpaceHessian w s (XHat s ())) = 0 := by
        rw [crraJumpVol_zero_sigma]; simp
      rw [jumpCtrlGenerator_apply, jumpCtrlDiffusionOp_apply, hvol, mul_zero, add_zero, hjmp,
        mul_zero, add_zero, hdt, hgrad, ← map_add]
      congr 1; simp [vVec]
    have hder : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ ↦ w (τ, XHat τ ()))
        (jumpCtrlGenerator (crraJumpMeasure μZ 0) (crraJumpDrift 4 μ)
          (crraJumpVol (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ _ _ ↦ 1) (crraJumpAmp ψ) w s (XHat s ()) (cHat s (), pStar)) s := by
      intro s hs
      have hxs : XHat s () ∈ crraJumpDomain := hX_pos s hs.2
      have hdiff : DifferentiableAt ℝ w (s, XHat s ()) :=
        (hw (s, XHat s ()) ⟨hs, hxs⟩).differentiableAt (by decide)
      have hX_der : HasDerivAt (fun τ ↦ XHat τ ())
          (((4 - cHat s ()) * crraDemoWealth s) • e₀) s := by
        simpa [XHat, cHat] using (hasDerivAt_crraDemoWealth hs.2).smul_const e₀
      rw [hgen_formula s hs]
      exact hdiff.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hX_der)
    have hcont : ContinuousOn (fun s ↦ jumpCtrlGenerator (crraJumpMeasure μZ 0)
        (crraJumpDrift 4 μ)
        (crraJumpVol (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ _ _ ↦ 1) (crraJumpAmp ψ) w s (XHat s ()) (cHat s (), pStar))
        (Set.Icc (0 : ℝ) 1) := by
      intro s hs
      have hxs : XHat s () ∈ crraJumpDomain := hX_pos s hs.2
      have hw_cont : ContinuousAt (fderiv ℝ w) (s, XHat s ()) :=
        (hw (s, XHat s ()) ⟨hs, hxs⟩).continuousAt_fderiv (by norm_num)
      have hX_cont : ContinuousAt (fun τ ↦ (τ, XHat τ ())) s :=
        continuousAt_id.prodMk
          ((hasDerivAt_crraDemoWealth hs.2).continuousAt.smul continuousAt_const)
      have hc_cont : ContinuousAt (fun τ ↦ cHat τ ()) s := by
        have hA_pos : 0 < crraDemoA s :=
          Real.sqrt_pos.mpr (crraDemoA_inner_pos (by linarith [hs.2]))
        dsimp only [cHat]
        simp_rw [crraJumpOptimalConsumption_apply]
        exact ((hasDerivAt_crraDemoA hs.2).continuousAt).rpow_const (Or.inl hA_pos.ne')
      have hv_cont : ContinuousAt vVec s :=
        continuousAt_const.prodMk
          (((continuousAt_const.sub hc_cont).mul (hasDerivAt_crraDemoWealth hs.2).continuousAt).smul
            continuousAt_const)
      have hf_cont : ContinuousWithinAt (fun τ ↦ fderiv ℝ w (τ, XHat τ ()) (vVec τ))
          (Set.Icc (0 : ℝ) 1) s :=
        ((ContinuousAt.comp' (f := fun τ ↦ (τ, XHat τ ())) hw_cont hX_cont).clm_apply
          hv_cont).continuousWithinAt
      exact hf_cont.congr (fun τ hτ ↦ hgen_formula τ hτ) (hgen_formula s hs)
    have hint_gen : IntervalIntegrable (fun s ↦ jumpCtrlGenerator (crraJumpMeasure μZ 0)
        (crraJumpDrift 4 μ)
        (crraJumpVol (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ _ _ ↦ 1) (crraJumpAmp ψ) w s (XHat s ()) (cHat s (), pStar)) volume 0 1 :=
      hcont.intervalIntegrable_of_Icc zero_le_one
    have hftc : (∫ s in (0 : ℝ)..1, jumpCtrlGenerator (crraJumpMeasure μZ 0)
        (crraJumpDrift 4 μ)
        (crraJumpVol (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ _ _ ↦ 1) (crraJumpAmp ψ) w s (XHat s ()) (cHat s (), pStar)) =
        w (1, XHat 1 ()) - w (0, XHat 0 ()) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hs; exact hder s hs) hint_gen
    refine ⟨.of_forall fun _ ↦ hint_gen, integrable_dirac eNorm_lt_top,
      integrable_dirac eNorm_lt_top, ?_⟩
    rw [integral_dirac, integral_dirac, hftc]
    simp only [XHat, hy_0, one_smul, add_sub_cancel]
  have hrun_int : IntervalIntegrable (fun s ↦ crraJumpRunReward 1 (1 / 2) s (XHat s ())
      (cHat s (), pStar)) volume 0 1 := by
    refine crraDemo_running_intervalIntegrable.congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun s _ ↦ ?_)
    dsimp only; rw [crraJumpRunReward_apply]; simp [XHat, cHat, e₀]
  have hAdmHat : IsAdmissibleJumpControl P (crraJumpMeasure μZ 0) 1 crraJumpDomain
      (crraJumpActionSet 1) 𝒟 (crraJumpRunReward 1 (1 / 2)) (crraJumpTermReward 1 (1 / 2) 1)
      (crraJumpDrift 4 μ) (crraJumpVol 0 0) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) XHat
      (fun s _ ↦ (cHat s (), pStar)) 0 e₀ :=
    (isAdmissibleJumpControl_iff ..).2 ⟨hdyn, .of_forall fun _ ↦ hrun_int,
      integrable_dirac eNorm_lt_top, integrable_dirac eNorm_lt_top⟩
  have hver := crraJump_verification_theorem_of_zero_lam μZ 1 1 4 (by norm_num) (by norm_num) μ
    (0 : EuclideanSpace ℝ (Fin 1))
    (Matrix.PosSemidef.zero : (0 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef) ψ crraDemoA hvD
    (fun s hs ↦ ⟨differentiableAt_crraDemoA hs.2.le, zero_lt_one.trans (crraDemoA_gt_one hs.2)⟩)
    crraDemoA_one pStar hp_pos
    (by ext i; fin_cases i; simp [crraJumpPortfolioFocVec_apply, μ])
    (fun s hs ↦ by
      have hsig0 : crraJumpMatVec
          (crraJumpCovMatrix (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ))
          pStar = 0 := by
        ext i; simp [crraJumpMatVec_apply]
      have hA_pos : 0 < crraDemoA s := zero_lt_one.trans (crraDemoA_gt_one hs.2)
      have hrpow : crraDemoA s ^ (1 / ((1 / 2 : ℝ) - 1)) = (crraDemoA s ^ 2)⁻¹ := by
        rw [show (1 / ((1 / 2 : ℝ) - 1)) = (-2 : ℝ) by norm_num, Real.rpow_neg hA_pos.le,
          Real.rpow_two]
      rw [hμ0, hsig0, inner_zero_right, deriv_crraDemoA_div_crraDemoA hs.2.le, hrpow]
      ring)
    (t := 0) (by norm_num) (x := e₀) hAdmHat
  have hcalc := crraJump_n1_reward_calc
  have hval : crraJumpValueAnsatz crraDemoA (1 / 2) 0 1 =
      jumpCtrlValueFunction P (crraJumpMeasure μZ 0) 1 crraJumpDomain (crraJumpActionSet 1) 𝒟
        (crraJumpRunReward 1 (1 / 2)) (crraJumpTermReward 1 (1 / 2) 1) (crraJumpDrift 4 μ)
        (crraJumpVol 0 0) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) 0 e₀ := by
    simpa [e₀] using hver.2.2
  rw [hX0]
  exact ⟨hvD, hAdmHat, hcalc, hval⟩

end CrraDemoWitness

end Papers.arxiv_2505_15602

end

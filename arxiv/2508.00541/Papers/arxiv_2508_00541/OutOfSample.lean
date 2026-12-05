module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panayotis P. Papavassilopoulos, Grani A.
   Hanasusanto, Yijie Wang, "A Distributionally Robust Optimization Approach to Quick Response
   Models under Demand Uncertainty", arXiv:2508.00541, https://arxiv.org/abs/2508.00541.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.QuadraticEmpiricalConcentration
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2508_00541.Wasserstein

import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Finite-Sample Wasserstein Concentration and Out-of-Sample Guarantee

This module formalizes the finite-sample empirical type-2 Wasserstein confidence radius and the
out-of-sample performance guarantee for the data-driven second-order cone program (SOCP) in
`arXiv:2508.00541`:

1. **Two-regime empirical $W_2$ confidence radius (`wassersteinRadiusThreshold`)**: for light-tailed
   market-size distributions on `Set.Icc yl yu` satisfying `∫ y, Real.exp (|y| ^ α) ∂P ≤ A` with
   `α > 2` and `A > 0`, `wassersteinBall2_concentration` proves that
   `P ∈ wassersteinBall2 yl yu yHat ε` holds with probability at least `1 - η` whenever
   `ε ≥ wassersteinRadiusThreshold c₁ c₂ α N η` (`η ∈ (0, 1]`), with small-deviation exponent
   `1 / 4` (`(log (c₁ / η) / (c₂ * N)) ^ (1 / 4)`) when `N ≥ log (c₁ / η) / c₂` and large-deviation
   exponent `1 / α` otherwise, together with the bounded-support specialization
   `wassersteinBall2_concentration_of_bounded`.
2. **Sharpness counterexample for the printed `1 / 2` exponent**:
   `not_printedWassersteinRadiusThreshold_halfDiracZeroOne` proves that on the symmetric two-point
   distribution `MeasureTheory.halfDiracZeroOne` supported on `[0, 1]`, no constants `c₁, c₂ > 0`
   can achieve confidence `1 - η` under the printed small-deviation exponent `1 / 2`.
3. **Finite-sample out-of-sample performance guarantee**: `wasserstein_out_of_sample_guarantee`
   (and its bounded-support form `wasserstein_out_of_sample_guarantee_of_bounded`) proves that when
   `ε ≥ wassersteinRadiusThreshold c₁ c₂ α N η`, with probability at least `1 - η` under
   `P^{\otimes N}`, the SOCP admits an optimal primal-dual solution and every SOCP-optimal policy
   `(xHat, qHat)` achieves true out-of-sample expected profit `expectedProfit p c_m c δ xHat qHat P`
   at least the SOCP optimal value `wassersteinSOCPValue p c_m c δ yl yu ε yHat`, accompanied by a
   non-degenerate intended-domain witness `exists_out_of_sample_witness`.

All declarations live in `namespace Papers.arxiv_2508_00541` under standard Lean axioms.

## Main declarations

- **Confidence radius thresholds**: `wassersteinRadiusThreshold`,
  `wassersteinRadiusThreshold_def`, `wassersteinRadiusThreshold_apply`,
  `wassersteinRadiusThreshold_pos`, `printedWassersteinRadiusThreshold`,
  `printedWassersteinRadiusThreshold_def`, `printedWassersteinRadiusThreshold_apply`.
- **Empirical Wasserstein ball concentration and `1 / 2`-rate refutation**:
  `tail_bound_le_of_ge_wassersteinRadiusThreshold`, `wassersteinBall2_concentration_of_lintegral`,
  `wassersteinBall2_concentration`, `wassersteinBall2_concentration_of_bounded`,
  `not_printedWassersteinRadiusThreshold_halfDiracZeroOne`.
- **SOCP optimal value and out-of-sample performance guarantee**: `wassersteinSOCPValue`,
  `wassersteinSOCPValue_def`, `IsWassersteinSOCPOptimal`, `isWassersteinSOCPOptimal_def`,
  `isWassersteinSOCPOptimal_iff`, `exists_isWassersteinSOCPOptimal`,
  `wassersteinSOCPValue_le_expectedProfit_of_mem_ball`, `wasserstein_out_of_sample_guarantee`,
  `wasserstein_out_of_sample_guarantee_of_bounded`, `exists_out_of_sample_witness`.

## Source correspondence

In `main.tex` (`arXiv:2508.00541`):
- `\label{eq:eps_Wass}` (citing Theorem 18 in Kuhn et al., 2019): `wassersteinRadiusThreshold`,
  `wassersteinBall2_concentration_of_lintegral`, `wassersteinBall2_concentration`,
  `wassersteinBall2_concentration_of_bounded`.
- Section 3.2 out-of-sample Proposition (immediately following `\eqref{eq:eps_Wass}`):
  `wassersteinSOCPValue`, `IsWassersteinSOCPOptimal`, `exists_isWassersteinSOCPOptimal`,
  `wassersteinSOCPValue_le_expectedProfit_of_mem_ball`, `wasserstein_out_of_sample_guarantee`,
  `wasserstein_out_of_sample_guarantee_of_bounded`.

## Formalization Notes

In `\eqref{eq:eps_Wass}`, the small-deviation regime `N ≥ log (c₁ / η) / c₂` prints exponent
`1 / 2` (`(log (c₁ / η) / (c₂ * N)) ^ (1 / 2)`), corresponding to an `exp (-c₂ * N * ε ^ 2)` tail
rate. Because market size `Y` is one-dimensional (`d = 1`) and the Wasserstein order is `p = 2 >
d / 2`, the empirical `2`-Wasserstein concentration rate in Fournier–Guillin (2015, Theorem 2) and
Kuhn et al. (2019, Theorem 18) has small-deviation tail `exp (-c₂ * N * ε ^ (2 * p)) =
exp (-c₂ * N * ε ^ 4)`, giving threshold exponent `1 / 4` (`wassersteinRadiusThreshold`).
`not_printedWassersteinRadiusThreshold_halfDiracZeroOne` refutes the printed `1 / 2` exponent on
`MeasureTheory.halfDiracZeroOne` supported on `[0, 1]`. See `README.md#formalization-notes`
for full details.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2508_00541

/-! ### 1. Two-Regime Empirical Wasserstein Confidence Radius -/

/-- Two-regime type-2 Wasserstein confidence radius threshold `ε_N(η)` in one dimension (`d = 1`,
`p = 2`), with small-deviation exponent `1 / 4` when `N ≥ log (c₁ / η) / c₂` and large-deviation
exponent `1 / α` when `N < log (c₁ / η) / c₂`. -/
noncomputable def wassersteinRadiusThreshold (c₁ c₂ α : ℝ) (N : ℕ) (η : ℝ) : ℝ :=
  if (N : ℝ) ≥ Real.log (c₁ / η) / c₂ then
    (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ ((1 : ℝ) / 4)
  else
    (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ ((1 : ℝ) / α)

/-- Unapplied definitional equation for `wassersteinRadiusThreshold`. -/
theorem wassersteinRadiusThreshold_def (c₁ c₂ α : ℝ) (N : ℕ) :
    wassersteinRadiusThreshold c₁ c₂ α N =
      fun η ↦ if (N : ℝ) ≥ Real.log (c₁ / η) / c₂ then
        (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ ((1 : ℝ) / 4)
      else
        (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ ((1 : ℝ) / α) := by rfl

/-- Evaluation formula for `wassersteinRadiusThreshold`. -/
@[simp, grind =]
theorem wassersteinRadiusThreshold_apply (c₁ c₂ α : ℝ) (N : ℕ) (η : ℝ) :
    wassersteinRadiusThreshold c₁ c₂ α N η =
      if (N : ℝ) ≥ Real.log (c₁ / η) / c₂ then
        (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ ((1 : ℝ) / 4)
      else
        (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ ((1 : ℝ) / α) := by rfl

/-- Literal printed threshold formula with small-deviation exponent `1 / 2` in place of `1 / 4`,
used to state the sharpness refutation `not_printedWassersteinRadiusThreshold_halfDiracZeroOne`. -/
noncomputable def printedWassersteinRadiusThreshold (c₁ c₂ α : ℝ) (N : ℕ) (η : ℝ) : ℝ :=
  if (N : ℝ) ≥ Real.log (c₁ / η) / c₂ then
    (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ ((1 : ℝ) / 2)
  else
    (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ ((1 : ℝ) / α)

/-- Unapplied definitional equation for `printedWassersteinRadiusThreshold`. -/
theorem printedWassersteinRadiusThreshold_def (c₁ c₂ α : ℝ) (N : ℕ) :
    printedWassersteinRadiusThreshold c₁ c₂ α N =
      fun η ↦ if (N : ℝ) ≥ Real.log (c₁ / η) / c₂ then
        (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ ((1 : ℝ) / 2)
      else
        (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ ((1 : ℝ) / α) := by rfl

/-- Evaluation formula for `printedWassersteinRadiusThreshold`. -/
@[simp, grind =]
theorem printedWassersteinRadiusThreshold_apply (c₁ c₂ α : ℝ) (N : ℕ) (η : ℝ) :
    printedWassersteinRadiusThreshold c₁ c₂ α N η =
      if (N : ℝ) ≥ Real.log (c₁ / η) / c₂ then
        (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ ((1 : ℝ) / 2)
      else
        (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ ((1 : ℝ) / α) := by rfl

/-- Strict positivity of `wassersteinRadiusThreshold` when `1 < c₁`, `0 < c₂`, `1 ≤ N`, and
`η ∈ Set.Ioc 0 1`. -/
theorem wassersteinRadiusThreshold_pos {c₁ c₂ α : ℝ} {N : ℕ} {η : ℝ}
    (hc₁ : 1 < c₁) (hc₂ : 0 < c₂) (hN : 1 ≤ N) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    0 < wassersteinRadiusThreshold c₁ c₂ α N η := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hlog_pos : 0 < Real.log (c₁ / η) := Real.log_pos ((one_lt_div hη0).2 (hη1.trans_lt hc₁))
  have harg_pos : 0 < Real.log (c₁ / η) / (c₂ * (N : ℝ)) := by positivity
  rw [wassersteinRadiusThreshold_apply]
  split_ifs
  · exact Real.rpow_pos_of_pos harg_pos _
  · exact Real.rpow_pos_of_pos harg_pos _

/-- Inverting the two-regime empirical $W_2$ tail bound: whenever `1 ≤ c₁`, `0 < c₂`, `2 < α`,
`1 ≤ N`, `η ∈ Set.Ioc 0 1`, `0 < ε`, and `ε ≥ wassersteinRadiusThreshold c₁ c₂ α N η`, the
two-regime exponential tail bound `c₁ * Real.exp (-c₂ * N * if ε ≤ 1 then ε ^ 4 else ε ^ α)` is
at most `η`. -/
theorem tail_bound_le_of_ge_wassersteinRadiusThreshold {c₁ c₂ α : ℝ} {N : ℕ} {η ε : ℝ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 0 < c₂) (hα : 2 < α) (hN : 1 ≤ N) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hε : wassersteinRadiusThreshold c₁ c₂ α N η ≤ ε) :
    c₁ * Real.exp (-c₂ * (N : ℝ) * if ε ≤ 1 then ε ^ 4 else ε ^ α) ≤ η := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hc₁_pos : 0 < c₁ := by linarith
  have hdiv_ge_one : 1 ≤ c₁ / η := (one_le_div hη0).2 (hη1.trans hc₁)
  have hlog_nn : 0 ≤ Real.log (c₁ / η) := Real.log_nonneg hdiv_ge_one
  have hcN_pos : 0 < c₂ * (N : ℝ) := by positivity
  have harg_nn : 0 ≤ Real.log (c₁ / η) / (c₂ * (N : ℝ)) := by positivity
  rw [wassersteinRadiusThreshold_apply] at hε
  have hexp_ge : Real.log (c₁ / η) ≤ c₂ * (N : ℝ) * (if ε ≤ 1 then ε ^ 4 else ε ^ α) := by
    split_ifs at hε with hcond
    · have harg_le_one : Real.log (c₁ / η) / (c₂ * (N : ℝ)) ≤ 1 := by
        rw [div_le_one hcN_pos]
        have h1 : Real.log (c₁ / η) ≤ (N : ℝ) * c₂ := (div_le_iff₀ hc₂).1 hcond
        linarith
      split_ifs with hε1
      · have hpow : Real.log (c₁ / η) / (c₂ * (N : ℝ)) ≤ ε ^ 4 := by
          calc Real.log (c₁ / η) / (c₂ * (N : ℝ))
              = ((Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ ((1 : ℝ) / 4)) ^ (4 : ℝ) := by
                rw [← Real.rpow_mul harg_nn, one_div_mul_cancel (by norm_num), Real.rpow_one]
            _ ≤ ε ^ (4 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg harg_nn _) hε (by norm_num)
            _ = ε ^ 4 := by norm_num
        exact ((div_le_iff₀ hcN_pos).1 hpow).trans_eq (mul_comm _ _)
      · push Not at hε1
        have h1_le_εα : 1 ≤ ε ^ α := Real.one_le_rpow hε1.le (by linarith)
        exact ((div_le_iff₀ hcN_pos).1 (harg_le_one.trans h1_le_εα)).trans_eq (mul_comm _ _)
    · push Not at hcond
      have harg_gt_one : 1 < Real.log (c₁ / η) / (c₂ * (N : ℝ)) := by
        rw [one_lt_div hcN_pos]
        have h1 : (N : ℝ) * c₂ < Real.log (c₁ / η) := (lt_div_iff₀ hc₂).1 hcond
        linarith
      have hε_gt_one : 1 < ε := by
        have h1 : (1 : ℝ) < (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ ((1 : ℝ) / α) :=
          Real.one_lt_rpow harg_gt_one (by positivity)
        exact h1.trans_le hε
      split_ifs with hε1
      · linarith
      · have hpow : Real.log (c₁ / η) / (c₂ * (N : ℝ)) ≤ ε ^ α := by
          calc Real.log (c₁ / η) / (c₂ * (N : ℝ))
              = ((Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ ((1 : ℝ) / α)) ^ α := by
                rw [← Real.rpow_mul harg_nn, one_div_mul_cancel (by linarith), Real.rpow_one]
            _ ≤ ε ^ α := Real.rpow_le_rpow (Real.rpow_nonneg harg_nn _) hε (by linarith)
        exact ((div_le_iff₀ hcN_pos).1 hpow).trans_eq (mul_comm _ _)
  have hexp_le : Real.exp (-c₂ * (N : ℝ) * (if ε ≤ 1 then ε ^ 4 else ε ^ α)) ≤ η / c₁ := by
    calc Real.exp (-c₂ * (N : ℝ) * (if ε ≤ 1 then ε ^ 4 else ε ^ α))
        ≤ Real.exp (-Real.log (c₁ / η)) := Real.exp_le_exp.2 (by linarith)
      _ = (Real.exp (Real.log (c₁ / η)))⁻¹ := Real.exp_neg _
      _ = (c₁ / η)⁻¹ := by rw [Real.exp_log (div_pos hc₁_pos hη0)]
      _ = η / c₁ := inv_div c₁ η
  calc c₁ * Real.exp (-c₂ * (N : ℝ) * (if ε ≤ 1 then ε ^ 4 else ε ^ α))
      ≤ c₁ * (η / c₁) := mul_le_mul_of_nonneg_left hexp_le hc₁_pos.le
    _ = η := mul_div_cancel₀ η hc₁_pos.ne'

/-! ### 2. Measurability, Empirical Wasserstein Concentration, and `1 / 2`-Rate Refutation -/

private lemma wassersteinEDist_two_uniformProbMeasure_le_ofReal_dist {N : ℕ}
    (x y : Fin N → ℝ) :
    TauCeti.wassersteinEDist 2 (MeasureTheory.uniformProbMeasure x)
      (MeasureTheory.uniformProbMeasure y) ≤ ENNReal.ofReal (dist x y) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hxy : x = y := Subsingleton.elim x y
    subst hxy
    rw [TauCeti.wassersteinEDist_self, dist_self, ENNReal.ofReal_zero]
  · have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    let w : Fin N → ℝ := fun _ ↦ (Fintype.card (Fin N) : ℝ)⁻¹
    have hw : MeasureTheory.IsWeightVec w := MeasureTheory.isWeightVec_uniform
    have hdiag := MeasureTheory.isDiscreteCoupling_diag hw.nonneg
    have hrpow := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
      (p := 2) two_ne_zero ENNReal.ofNat_ne_top x y hdiag
    rw [ENNReal.toReal_ofNat] at hrpow
    have hsum_le :
        (∑ i : Fin N, ∑ j : Fin N,
          ENNReal.ofReal (if i = j then w i else 0) * edist (x i) (y j) ^ (2 : ℝ)) ≤
        ENNReal.ofReal (dist x y) ^ (2 : ℝ) := by
      have hrow : ∀ i : Fin N,
          (∑ j : Fin N, ENNReal.ofReal (if i = j then w i else 0) * edist (x i) (y j) ^ (2 : ℝ)) ≤
          ENNReal.ofReal (w i) * ENNReal.ofReal (dist x y) ^ (2 : ℝ) := fun i ↦ by
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          refine mul_le_mul_right (ENNReal.rpow_le_rpow ?_ zero_le_two) _
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal (dist_le_pi_dist x y i)
        · intro j _ hji
          simp [hji.symm]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      calc (∑ i : Fin N, ∑ j : Fin N,
            ENNReal.ofReal (if i = j then w i else 0) * edist (x i) (y j) ^ (2 : ℝ))
          ≤ ∑ i : Fin N, ENNReal.ofReal (w i) * ENNReal.ofReal (dist x y) ^ (2 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hrow i
        _ = (∑ i : Fin N, ENNReal.ofReal (w i)) * ENNReal.ofReal (dist x y) ^ (2 : ℝ) := by
            rw [Finset.sum_mul]
        _ = ENNReal.ofReal (dist x y) ^ (2 : ℝ) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw.nonneg i), hw.sum_eq_one,
              ENNReal.ofReal_one, one_mul]
    have hle_sq : TauCeti.wassersteinEDist 2 (MeasureTheory.uniformProbMeasure x)
        (MeasureTheory.uniformProbMeasure y) ^ (2 : ℝ) ≤ ENNReal.ofReal (dist x y) ^ (2 : ℝ) := by
      rw [MeasureTheory.uniformProbMeasure_def, MeasureTheory.uniformProbMeasure_def]
      exact hrpow.trans hsum_le
    calc TauCeti.wassersteinEDist 2 (MeasureTheory.uniformProbMeasure x)
          (MeasureTheory.uniformProbMeasure y)
        = (TauCeti.wassersteinEDist 2 (MeasureTheory.uniformProbMeasure x)
            (MeasureTheory.uniformProbMeasure y) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
      _ ≤ (ENNReal.ofReal (dist x y) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
          ENNReal.rpow_le_rpow hle_sq (by norm_num)
      _ = ENNReal.ofReal (dist x y) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]

private lemma continuous_wassersteinEDist_two_uniformProbMeasure (N : ℕ)
    (P : MeasureTheory.Measure ℝ) :
    Continuous (fun d : Fin N → ℝ ↦
      TauCeti.wassersteinEDist 2 P (MeasureTheory.uniformProbMeasure d)) := by
  refine continuous_of_le_add_edist 1 ENNReal.one_ne_top fun x y ↦ ?_
  rw [one_mul, edist_dist]
  refine (TauCeti.wassersteinEDist_triangle measurable_edist (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    P (MeasureTheory.uniformProbMeasure y) (MeasureTheory.uniformProbMeasure x)).trans ?_
  exact add_le_add_right
    ((wassersteinEDist_two_uniformProbMeasure_le_ofReal_dist y x).trans_eq (by rw [dist_comm])) _

private lemma measurableSet_wassersteinBall2_mem (N : ℕ) (yl yu ε : ℝ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P] :
    MeasurableSet {yHat : Fin N → ℝ | P ∈ wassersteinBall2 yl yu yHat ε} := by
  have heq : {yHat : Fin N → ℝ | P ∈ wassersteinBall2 yl yu yHat ε} =
      {yHat : Fin N → ℝ | P (Set.Icc yl yu)ᶜ = 0} ∩
        ((fun yHat : Fin N → ℝ ↦
          TauCeti.wassersteinEDist 2 P (MeasureTheory.uniformProbMeasure yHat)) ⁻¹'
            Set.Iic (ENNReal.ofReal ε)) := by
    ext yHat
    simp only [Set.mem_ofPred_eq, mem_wassersteinBall2_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Iic]
    exact ⟨fun ⟨_, hsupp, hw⟩ ↦ ⟨hsupp, hw⟩, fun ⟨hsupp, hw⟩ ↦ ⟨inferInstance, hsupp, hw⟩⟩
  rw [heq]
  exact MeasurableSet.inter (by by_cases h : P (Set.Icc yl yu)ᶜ = 0 <;> simp [h])
    (isClosed_Iic.preimage (continuous_wassersteinEDist_two_uniformProbMeasure N P)).measurableSet

/-- **Empirical type-2 Wasserstein ball concentration (Lebesgue light-tail form).** Given `α > 2`
and `A > 0`, there exist constants `c₁ > 0` and `c₂ > 0` depending only on `α` and `A` such that
`0 < wassersteinRadiusThreshold c₁ c₂ α N η` for all `η ∈ (0, 1]` and `N ≥ 1`, and for every
interval `[yl, yu]` and every Borel probability measure `P` supported on `Set.Icc yl yu` satisfying
`∫⁻ y, ENNReal.ofReal (Real.exp (|y| ^ α)) ∂P ≤ ENNReal.ofReal A`, the containment
`P ∈ wassersteinBall2 yl yu yHat ε` holds with `P^{\otimes N}`-probability at least `1 - η`
whenever `ε ≥ wassersteinRadiusThreshold c₁ c₂ α N η`. -/
theorem wassersteinBall2_concentration_of_lintegral {α A : ℝ} (hα : 2 < α) (hA : 0 < A) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ N ≥ 1, 0 < wassersteinRadiusThreshold c₁ c₂ α N η) ∧
      ∀ (yl yu : ℝ) (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P],
        P (Set.Icc yl yu)ᶜ = 0 →
        ∫⁻ y, ENNReal.ofReal (Real.exp (|y| ^ α)) ∂P ≤ ENNReal.ofReal A →
        ∀ N ≥ 1, ∀ η ∈ Set.Ioc (0 : ℝ) 1,
          ∀ ε ≥ wassersteinRadiusThreshold c₁ c₂ α N η,
            1 - η ≤ (MeasureTheory.Measure.pi fun _ : Fin N ↦ P).real
              {yHat : Fin N → ℝ | P ∈ wassersteinBall2 yl yu yHat ε} := by
  obtain ⟨c₁₀, hc₁₀, c₂, hc₂, hfg⟩ :=
    MeasureTheory.wassersteinEDist_two_empirical_exp_rpow_tail hα hA
  let c₁ : ℝ := max c₁₀ 2
  have hc₁_gt_one : 1 < c₁ := lt_of_lt_of_le (by norm_num) (le_max_right c₁₀ 2)
  have hc₁_pos : 0 < c₁ := by linarith
  refine ⟨c₁, hc₁_pos, c₂, hc₂,
    fun η hη N hN ↦ wassersteinRadiusThreshold_pos hc₁_gt_one hc₂ hN hη.1 hη.2,
    fun yl yu P hprob hsupp hlight N hN η hη ε hε ↦ ?_⟩
  have hε_pos : 0 < ε :=
    (wassersteinRadiusThreshold_pos hc₁_gt_one hc₂ hN hη.1 hη.2).trans_le hε
  let P_N := MeasureTheory.Measure.pi fun _ : Fin N ↦ P
  let S : Set (Fin N → ℝ) := {yHat | P ∈ wassersteinBall2 yl yu yHat ε}
  have hS_meas : MeasurableSet S := measurableSet_wassersteinBall2_mem N yl yu ε P
  have hcompl_eq : Sᶜ =
      {yHat : Fin N → ℝ | ENNReal.ofReal ε <
        TauCeti.wassersteinEDist 2 P (MeasureTheory.uniformProbMeasure yHat)} := by
    ext yHat
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, mem_wassersteinBall2_iff, hprob, hsupp,
      true_and, not_le]
  have htail : P_N.real Sᶜ ≤ η := by
    rw [hcompl_eq]
    calc P_N.real {yHat : Fin N → ℝ | ENNReal.ofReal ε <
            TauCeti.wassersteinEDist 2 P (MeasureTheory.uniformProbMeasure yHat)}
        ≤ c₁₀ * Real.exp (-c₂ * (N : ℝ) * if ε ≤ 1 then ε ^ 4 else ε ^ α) :=
          hfg P hlight N hN ε hε_pos
      _ ≤ c₁ * Real.exp (-c₂ * (N : ℝ) * if ε ≤ 1 then ε ^ 4 else ε ^ α) :=
          mul_le_mul_of_nonneg_right (le_max_left c₁₀ 2) (Real.exp_pos _).le
      _ ≤ η := tail_bound_le_of_ge_wassersteinRadiusThreshold hc₁_gt_one.le hc₂ hα hN hη.1 hη.2 hε
  have hsum := MeasureTheory.measureReal_add_measureReal_compl (μ := P_N) hS_meas
  rw [MeasureTheory.measureReal_def P_N Set.univ, MeasureTheory.measure_univ,
    ENNReal.toReal_one] at hsum
  linarith

/-- **Empirical type-2 Wasserstein ball concentration under stretched-exponential moments.**
Given `α > 2` and `A > 0`, there exist constants `c₁ > 0` and `c₂ > 0` depending only on `α` and
`A` such that for every support interval `[yl, yu]`, every Borel probability measure `P` supported
on `Set.Icc yl yu` with `MeasureTheory.Integrable (fun y ↦ Real.exp (|y| ^ α)) P` and
`∫ y, Real.exp (|y| ^ α) ∂P ≤ A`, every `N ≥ 1`, every `η ∈ Set.Ioc 0 1`, and every
`ε ≥ wassersteinRadiusThreshold c₁ c₂ α N η`, the containment `P ∈ wassersteinBall2 yl yu yHat ε`
holds with `P^{\otimes N}`-probability at least `1 - η`. -/
theorem wassersteinBall2_concentration {α A : ℝ} (hα : 2 < α) (hA : 0 < A) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ N ≥ 1, 0 < wassersteinRadiusThreshold c₁ c₂ α N η) ∧
      ∀ (yl yu : ℝ) (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P],
        P (Set.Icc yl yu)ᶜ = 0 →
        MeasureTheory.Integrable (fun y ↦ Real.exp (|y| ^ α)) P →
        (∫ y, Real.exp (|y| ^ α) ∂P ≤ A) →
        ∀ N ≥ 1, ∀ η ∈ Set.Ioc (0 : ℝ) 1,
          ∀ ε ≥ wassersteinRadiusThreshold c₁ c₂ α N η,
            1 - η ≤ (MeasureTheory.Measure.pi fun _ : Fin N ↦ P).real
              {yHat : Fin N → ℝ | P ∈ wassersteinBall2 yl yu yHat ε} := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hpos, hconc⟩ := wassersteinBall2_concentration_of_lintegral hα hA
  refine ⟨c₁, hc₁, c₂, hc₂, hpos, fun yl yu P hprob hsupp hint hle N hN η hη ε hε ↦ ?_⟩
  have hlight : ∫⁻ y, ENNReal.ofReal (Real.exp (|y| ^ α)) ∂P ≤ ENNReal.ofReal A := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hle
  exact hconc yl yu P hsupp hlight N hN η hη ε hε

/-- **Bounded-support specialization of `wassersteinBall2_concentration`.** Any Borel probability
measure `P` supported on `Set.Icc yl yu` automatically satisfies the stretched-exponential moment
bound with `α = 3` and `A = Real.exp (max |yl| |yu| ^ (3 : ℝ))`, yielding empirical type-2
Wasserstein ball concentration with constants `c₁, c₂ > 0` depending only on `yl` and `yu`. -/
theorem wassersteinBall2_concentration_of_bounded (yl yu : ℝ) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ N ≥ 1, 0 < wassersteinRadiusThreshold c₁ c₂ 3 N η) ∧
      ∀ (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P],
        P (Set.Icc yl yu)ᶜ = 0 →
        ∀ N ≥ 1, ∀ η ∈ Set.Ioc (0 : ℝ) 1,
          ∀ ε ≥ wassersteinRadiusThreshold c₁ c₂ 3 N η,
            1 - η ≤ (MeasureTheory.Measure.pi fun _ : Fin N ↦ P).real
              {yHat : Fin N → ℝ | P ∈ wassersteinBall2 yl yu yHat ε} := by
  let M : ℝ := max |yl| |yu|
  let A : ℝ := Real.exp (M ^ (3 : ℝ))
  obtain ⟨c₁, hc₁, c₂, hc₂, hpos, hconc⟩ :=
    wassersteinBall2_concentration_of_lintegral (α := 3) (A := A) (by norm_num) (Real.exp_pos _)
  refine ⟨c₁, hc₁, c₂, hc₂, hpos, fun P _ hsupp N hN η hη ε hε ↦ ?_⟩
  have hae : ∀ᵐ y ∂P, y ∈ Set.Icc yl yu := MeasureTheory.ae_iff.2 hsupp
  have hlight : ∫⁻ y, ENNReal.ofReal (Real.exp (|y| ^ (3 : ℝ))) ∂P ≤ ENNReal.ofReal A := by
    calc ∫⁻ y, ENNReal.ofReal (Real.exp (|y| ^ (3 : ℝ))) ∂P
        ≤ ∫⁻ _y, ENNReal.ofReal A ∂P := MeasureTheory.lintegral_mono_ae (hae.mono fun y hy ↦ by
          have hyM : |y| ≤ M := abs_le.2 ⟨by linarith [le_max_left |yl| |yu|, neg_abs_le yl, hy.1],
            by linarith [le_max_right |yl| |yu|, le_abs_self yu, hy.2]⟩
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
            (Real.rpow_le_rpow (abs_nonneg y) hyM (by norm_num))))
      _ = ENNReal.ofReal A := by
          rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
  exact hconc yl yu P hsupp hlight N hN η hη ε hε

/-- **Counterexample refuting the `1 / 2` small-deviation empirical type-2 Wasserstein exponent.**
On the symmetric two-point law `P = MeasureTheory.halfDiracZeroOne` supported on `[0, 1]` (with
`α = 3 > 2` and `A = Real.exp 1`), there do not exist constants `c₁ > 0` and `c₂ > 0` such that
`1 - η ≤ P^{\otimes N} {yHat | P ∈ wassersteinBall2 0 1 yHat ε}` holds for all `N ≥ 1`,
`η ∈ (0, 1]`, and `ε > printedWassersteinRadiusThreshold c₁ c₂ 3 N η`. -/
theorem not_printedWassersteinRadiusThreshold_halfDiracZeroOne :
    let P := MeasureTheory.halfDiracZeroOne
    let α : ℝ := 3
    let A : ℝ := Real.exp 1
    2 < α ∧ 0 < A ∧ P (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      MeasureTheory.Integrable (fun y ↦ Real.exp (|y| ^ α)) P ∧
      ∫ y, Real.exp (|y| ^ α) ∂P ≤ A ∧
      ¬ ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
        ∀ N ≥ 1, ∀ η ∈ Set.Ioc (0 : ℝ) 1,
          ∀ ε > printedWassersteinRadiusThreshold c₁ c₂ α N η,
            1 - η ≤ (MeasureTheory.Measure.pi fun _ : Fin N ↦ P).real
              {yHat : Fin N → ℝ | P ∈ wassersteinBall2 0 1 yHat ε} := by
  dsimp only
  let P := MeasureTheory.halfDiracZeroOne
  have hprob : MeasureTheory.IsProbabilityMeasure P :=
    MeasureTheory.instIsProbabilityMeasureHalfDiracZeroOne
  have hsupp : P (Set.Icc (0 : ℝ) 1)ᶜ = 0 := MeasureTheory.halfDiracZeroOne_Icc_compl_eq_zero
  have hae : ∀ᵐ y ∂P, y ∈ Set.Icc (0 : ℝ) 1 := MeasureTheory.ae_iff.2 hsupp
  have hm : Measurable fun y : ℝ ↦ Real.exp (|y| ^ (3 : ℝ)) :=
    Real.continuous_exp.measurable.comp (continuous_abs.measurable.pow_const 3)
  have hint : MeasureTheory.Integrable (fun y ↦ Real.exp (|y| ^ (3 : ℝ))) P := by
    refine MeasureTheory.Integrable.of_bound hm.aestronglyMeasurable (Real.exp 1) ?_
    filter_upwards [hae] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hy1 : |y| ≤ 1 := abs_le.2 ⟨by linarith [hy.1], hy.2⟩
    exact Real.exp_le_exp.2 ((Real.rpow_le_rpow (abs_nonneg y) hy1 (by norm_num)).trans_eq
      (Real.one_rpow 3))
  have hint_le : ∫ y, Real.exp (|y| ^ (3 : ℝ)) ∂P ≤ Real.exp 1 := by
    calc ∫ y, Real.exp (|y| ^ (3 : ℝ)) ∂P
        ≤ ∫ _y, Real.exp 1 ∂P := MeasureTheory.integral_mono_ae hint
          (MeasureTheory.integrable_const _) (hae.mono fun y hy ↦ by
            have hy1 : |y| ≤ 1 := abs_le.2 ⟨by linarith [hy.1], hy.2⟩
            exact Real.exp_le_exp.2 ((Real.rpow_le_rpow (abs_nonneg y) hy1 (by norm_num)).trans_eq
              (Real.one_rpow 3)))
      _ = Real.exp 1 := by simp [P]
  refine ⟨by norm_num, Real.exp_pos 1, hsupp, hint, hint_le, ?_⟩
  rintro ⟨c₁, hc₁, c₂, hc₂, hbound⟩
  apply MeasureTheory.not_wassersteinEDist_two_empirical_sqrtN_rate
  refine ⟨max c₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right c₁ 1), c₂ / 2, half_pos hc₂, ?_⟩
  intro N hN ε hε
  let P_N := MeasureTheory.Measure.pi fun _ : Fin N ↦ P
  have _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  by_cases hε1 : 1 < ε
  · let Good : Set (Fin N → ℝ) := {yHat | ∀ i : Fin N, yHat i ∈ Set.Icc (0 : ℝ) 1}
    have hGood_ae : ∀ᵐ yHat ∂P_N, yHat ∈ Good :=
      Filter.eventually_all.2 fun i ↦
        (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ P) i).quasiMeasurePreserving.ae hae
    have hGood_compl : P_N.real Goodᶜ = 0 := by
      rw [MeasureTheory.measureReal_eq_zero_iff]
      exact MeasureTheory.ae_iff.1 hGood_ae
    have hsub : {yHat : Fin N → ℝ | ENNReal.ofReal ε <
        TauCeti.wassersteinEDist 2 P (MeasureTheory.uniformProbMeasure yHat)} ⊆ Goodᶜ := by
      intro yHat hyHat hgood
      let ν := MeasureTheory.uniformProbMeasure yHat
      have _ : MeasureTheory.IsProbabilityMeasure ν :=
        MeasureTheory.isProbabilityMeasure_uniformProbMeasure yHat
      have hν_ae : ∀ᵐ z ∂ν, z ∈ Set.Icc (0 : ℝ) 1 := by
        rw [MeasureTheory.ae_iff]
        dsimp only [ν]
        rw [MeasureTheory.uniformProbMeasure_def,
          MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hnot : yHat i ∉ {a : ℝ | a ∉ Set.Icc (0 : ℝ) 1} := fun h ↦ h (hgood i)
        rw [Set.indicator_of_notMem hnot, mul_zero]
      have hprod_ae : ∀ᵐ z : ℝ × ℝ ∂P.prod ν, edist z.1 z.2 ≤ 1 := by
        have hfst : ∀ᵐ z : ℝ × ℝ ∂P.prod ν, z.1 ∈ Set.Icc (0 : ℝ) 1 :=
          MeasureTheory.ae_of_ae_map measurable_fst.aemeasurable
            (by simpa [MeasureTheory.Measure.map_fst_prod] using hae)
        have hsnd : ∀ᵐ z : ℝ × ℝ ∂P.prod ν, z.2 ∈ Set.Icc (0 : ℝ) 1 :=
          MeasureTheory.ae_of_ae_map measurable_snd.aemeasurable
            (by simpa [MeasureTheory.Measure.map_snd_prod] using hν_ae)
        filter_upwards [hfst, hsnd] with z hz₁ hz₂
        rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith [hz₁.1, hz₂.2],
          by linarith [hz₁.2, hz₂.1]⟩)
      have hw_le : TauCeti.wassersteinEDist 2 P ν ≤ 1 := by
        refine (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod P ν) 2).trans ?_
        rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          measurable_edist.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat, eNorm_eq_self, one_div]
        have hlint : ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ (2 : ℝ) ∂P.prod ν ≤ 1 := by
          calc ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ (2 : ℝ) ∂P.prod ν
              ≤ ∫⁻ _z : ℝ × ℝ, 1 ∂P.prod ν := MeasureTheory.lintegral_mono_ae
                (hprod_ae.mono fun z hz ↦ (ENNReal.rpow_le_rpow hz zero_le_two).trans_eq
                  (ENNReal.one_rpow _))
            _ = 1 := by simp
        exact (ENNReal.rpow_le_rpow hlint (by norm_num)).trans_eq (ENNReal.one_rpow _)
      have hlt_one : (1 : ℝ≥0∞) < ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff hε).2 hε1
      exact not_lt_of_ge hw_le (hlt_one.trans hyHat)
    have hzero : P_N.real {yHat : Fin N → ℝ | ENNReal.ofReal ε <
        TauCeti.wassersteinEDist 2 P (MeasureTheory.uniformProbMeasure yHat)} = 0 :=
      le_antisymm ((MeasureTheory.measureReal_mono (μ := P_N) hsub
        (MeasureTheory.measure_ne_top P_N _)).trans_eq hGood_compl)
        MeasureTheory.measureReal_nonneg
    rw [hzero]
    positivity
  · push Not at hε1
    let η : ℝ := c₁ * Real.exp (-(c₂ / 2) * (N : ℝ) * ε ^ 2)
    have hη_pos : 0 < η := by positivity
    by_cases hη1 : η ≤ 1
    · have hlog_eq : Real.log (c₁ / η) = (c₂ / 2) * (N : ℝ) * ε ^ 2 := by
        have hdiv : c₁ / η = Real.exp ((c₂ / 2) * (N : ℝ) * ε ^ 2) := by
          dsimp only [η]
          rw [div_mul_eq_div_div, div_self hc₁.ne', one_div, ← Real.exp_neg]
          ring_nf
        rw [hdiv, Real.log_exp]
      have hcond : (N : ℝ) ≥ Real.log (c₁ / η) / c₂ := by
        rw [hlog_eq]
        have hε_sq : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
        have hdiv : (c₂ / 2) * (N : ℝ) * ε ^ 2 / c₂ = (N : ℝ) * ε ^ 2 / 2 := by
          field_simp [hc₂.ne']
        rw [hdiv]
        nlinarith
      have hthresh : printedWassersteinRadiusThreshold c₁ c₂ 3 N η < ε := by
        rw [printedWassersteinRadiusThreshold_apply, ite_eq_left hcond, hlog_eq]
        have hdiv : (c₂ / 2) * (N : ℝ) * ε ^ 2 / (c₂ * (N : ℝ)) = ε ^ 2 / 2 := by
          field_simp [hc₂.ne', hN_pos.ne']
        rw [hdiv, ← Real.sqrt_eq_rpow]
        have hsq : Real.sqrt (ε ^ 2 / 2) < Real.sqrt (ε ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) (by linarith [sq_pos_of_pos hε])
        rwa [Real.sqrt_sq hε.le] at hsq
      have hball := hbound N hN η ⟨hη_pos, hη1⟩ ε hthresh
      let S : Set (Fin N → ℝ) := {yHat | P ∈ wassersteinBall2 0 1 yHat ε}
      have hS_meas : MeasurableSet S := measurableSet_wassersteinBall2_mem N 0 1 ε P
      have hcompl_eq : Sᶜ =
          {yHat : Fin N → ℝ | ENNReal.ofReal ε <
            TauCeti.wassersteinEDist 2 P (MeasureTheory.uniformProbMeasure yHat)} := by
        ext yHat
        simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, mem_wassersteinBall2_iff, hprob, hsupp,
          true_and, not_le]
      have hsum := MeasureTheory.measureReal_add_measureReal_compl (μ := P_N) hS_meas
      rw [MeasureTheory.measureReal_def P_N Set.univ, MeasureTheory.measure_univ,
        ENNReal.toReal_one] at hsum
      have hle_η : P_N.real Sᶜ ≤ η := by linarith
      rw [← hcompl_eq]
      exact hle_η.trans (mul_le_mul_of_nonneg_right (le_max_left c₁ 1) (Real.exp_pos _).le)
    · push Not at hη1
      have hprob_le : P_N.real {yHat : Fin N → ℝ | ENNReal.ofReal ε <
          TauCeti.wassersteinEDist 2 P (MeasureTheory.uniformProbMeasure yHat)} ≤ 1 := by
        rw [MeasureTheory.measureReal_def, ← ENNReal.toReal_one]
        exact (ENNReal.toReal_le_toReal (MeasureTheory.measure_ne_top P_N _)
          ENNReal.one_ne_top).2 MeasureTheory.prob_le_one
      exact hprob_le.trans (hη1.le.trans
        (mul_le_mul_of_nonneg_right (le_max_left c₁ 1) (Real.exp_pos _).le))

/-! ### 3. Out-of-Sample Performance Guarantee for the Wasserstein SOCP -/

/-- Optimal value `sSup` of the type-2 Wasserstein second-order cone program over
`intervalPolicySet yl yu`. -/
noncomputable def wassersteinSOCPValue {N : ℕ} (p c_m c δ yl yu ε : ℝ) (yHat : Fin N → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ xq ∈ intervalPolicySet yl yu,
    ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
      wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
      v = wassersteinSOCPObj ε lam γ}

/-- Unapplied definitional equation for `wassersteinSOCPValue`. -/
theorem wassersteinSOCPValue_def {N : ℕ} (p c_m c δ yl yu ε : ℝ) :
    wassersteinSOCPValue p c_m c δ yl yu ε =
      fun yHat : Fin N → ℝ ↦
        sSup {v : ℝ | ∃ xq ∈ intervalPolicySet yl yu,
          ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
            wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
            v = wassersteinSOCPObj ε lam γ} := by rfl

/-- Predicate asserting that `(x, q)` is an optimal stage-1 policy of the type-2 Wasserstein
second-order cone program over `intervalPolicySet yl yu`, witnessed by optimal dual multipliers
`(lam, γ, θ, η, φ, ψ)` attaining `IsGreatest`. -/
def IsWassersteinSOCPOptimal {N : ℕ} (p c_m c δ yl yu ε : ℝ) (yHat : Fin N → ℝ)
    (x q : ℝ) : Prop :=
  (x, q) ∈ intervalPolicySet yl yu ∧
    ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
      wassersteinSOCPConstraints p c_m c δ yl yu yHat x q lam γ θ η φ ψ ∧
      IsGreatest
        {v : ℝ | ∃ xq' ∈ intervalPolicySet yl yu,
          ∃ (lam' : ℝ) (γ' θ' η' φ' ψ' : Fin N → ℝ),
            wassersteinSOCPConstraints p c_m c δ yl yu yHat xq'.1 xq'.2 lam' γ' θ' η' φ' ψ' ∧
            v = wassersteinSOCPObj ε lam' γ'}
        (wassersteinSOCPObj ε lam γ)

/-- Definitional equation for `IsWassersteinSOCPOptimal`. -/
theorem isWassersteinSOCPOptimal_def {N : ℕ} (p c_m c δ yl yu ε : ℝ) (yHat : Fin N → ℝ)
    (x q : ℝ) :
    IsWassersteinSOCPOptimal p c_m c δ yl yu ε yHat x q =
      ((x, q) ∈ intervalPolicySet yl yu ∧
        ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
          wassersteinSOCPConstraints p c_m c δ yl yu yHat x q lam γ θ η φ ψ ∧
          IsGreatest
            {v : ℝ | ∃ xq' ∈ intervalPolicySet yl yu,
              ∃ (lam' : ℝ) (γ' θ' η' φ' ψ' : Fin N → ℝ),
                wassersteinSOCPConstraints p c_m c δ yl yu yHat xq'.1 xq'.2 lam' γ' θ' η' φ' ψ' ∧
                v = wassersteinSOCPObj ε lam' γ'}
            (wassersteinSOCPObj ε lam γ)) := by rfl

/-- Logical characterization of `IsWassersteinSOCPOptimal`. -/
@[simp, grind =]
theorem isWassersteinSOCPOptimal_iff {N : ℕ} {p c_m c δ yl yu ε : ℝ} {yHat : Fin N → ℝ}
    {x q : ℝ} :
    IsWassersteinSOCPOptimal p c_m c δ yl yu ε yHat x q ↔
      (x, q) ∈ intervalPolicySet yl yu ∧
        ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
          wassersteinSOCPConstraints p c_m c δ yl yu yHat x q lam γ θ η φ ψ ∧
          IsGreatest
            {v : ℝ | ∃ xq' ∈ intervalPolicySet yl yu,
              ∃ (lam' : ℝ) (γ' θ' η' φ' ψ' : Fin N → ℝ),
                wassersteinSOCPConstraints p c_m c δ yl yu yHat xq'.1 xq'.2 lam' γ' θ' η' φ' ψ' ∧
                v = wassersteinSOCPObj ε lam' γ'}
            (wassersteinSOCPObj ε lam γ) := by rfl

/-- Existence of an SOCP-optimal policy `(xHat, qHat)` for every sample `yHat` in `[yl, yu]`
when `0 < N`, `yl ≤ yu`, `0 ≤ c + δ ≤ p`, and `0 < ε`. -/
theorem exists_isWassersteinSOCPOptimal {N : ℕ} (hN : 0 < N)
    {yl yu : ℝ} (hy : yl ≤ yu) {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu)
    {p c_m c δ ε : ℝ} (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (hε : 0 < ε) :
    ∃ xHat qHat : ℝ, IsWassersteinSOCPOptimal p c_m c δ yl yu ε yHat xHat qHat := by
  obtain ⟨_, _, _, xq, hxq, lam, γ, θ, η, φ, ψ, hcons, _, _, hgreat⟩ :=
    wasserstein_dro_equiv_socp hN hy hyHat hcδ hp_c hε
  exact ⟨xq.1, xq.2, hxq, lam, γ, θ, η, φ, ψ, hcons, hgreat⟩

/-- Samplewise out-of-sample bound: whenever `P ∈ wassersteinBall2 yl yu yHat ε` and `(xHat, qHat)`
is SOCP-optimal, the true expected profit `expectedProfit p c_m c δ xHat qHat P` is at least the
SOCP optimal value `wassersteinSOCPValue p c_m c δ yl yu ε yHat`. -/
theorem wassersteinSOCPValue_le_expectedProfit_of_mem_ball {N : ℕ} (hN : 0 < N)
    {yl yu : ℝ} (hy : yl ≤ yu) {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu)
    {p c_m c δ ε xHat qHat : ℝ} (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (hε : 0 ≤ ε)
    (hopt : IsWassersteinSOCPOptimal p c_m c δ yl yu ε yHat xHat qHat)
    {P : MeasureTheory.Measure ℝ} (hP : P ∈ wassersteinBall2 yl yu yHat ε) :
    wassersteinSOCPValue p c_m c δ yl yu ε yHat ≤ expectedProfit p c_m c δ xHat qHat P := by
  obtain ⟨hxq, lam, γ, θ, η, φ, ψ, hcons, hgreat⟩ := hopt
  have hqx : qHat ≤ xHat := (mem_intervalPolicySet_iff.mp hxq).2.2
  rw [wassersteinSOCPValue, hgreat.csSup_eq]
  exact wassersteinSOCPObj_le_expectedProfit hN hy hyHat hcδ hp_c hε hqx hcons hP

/-- **Finite-sample out-of-sample performance guarantee for the type-2 Wasserstein SOCP.** Given
`α > 2` and `A > 0`, there exist constants `c₁ > 0` and `c₂ > 0` depending only on `α` and `A` such
that for every support interval `[yl, yu]` (`yl ≤ yu`), every cost-price profile satisfying
`0 ≤ c + δ ≤ p`, every light-tailed demand-generating distribution `P` supported on `Set.Icc yl yu`
with `MeasureTheory.Integrable (fun y ↦ Real.exp (|y| ^ α)) P` and
`∫ y, Real.exp (|y| ^ α) ∂P ≤ A`, every sample size `N ≥ 1`, every confidence level
`η ∈ Set.Ioc 0 1`, and every radius `ε ≥ wassersteinRadiusThreshold c₁ c₂ α N η`, with
`P^{\otimes N}`-probability at least `1 - η`, the Wasserstein second-order cone program admits an
optimal policy and every SOCP-optimal policy `(xHat, qHat)` satisfies
`expectedProfit p c_m c δ xHat qHat P ≥ wassersteinSOCPValue p c_m c δ yl yu ε yHat`. -/
theorem wasserstein_out_of_sample_guarantee {α A : ℝ} (hα : 2 < α) (hA : 0 < A) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ N ≥ 1, 0 < wassersteinRadiusThreshold c₁ c₂ α N η) ∧
      ∀ {yl yu p c_m c δ : ℝ}, yl ≤ yu → 0 ≤ c + δ → c + δ ≤ p →
        ∀ (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P],
          P (Set.Icc yl yu)ᶜ = 0 →
          MeasureTheory.Integrable (fun y ↦ Real.exp (|y| ^ α)) P →
          (∫ y, Real.exp (|y| ^ α) ∂P ≤ A) →
          ∀ N ≥ 1, ∀ η ∈ Set.Ioc (0 : ℝ) 1,
            ∀ ε ≥ wassersteinRadiusThreshold c₁ c₂ α N η,
              1 - η ≤ (MeasureTheory.Measure.pi fun _ : Fin N ↦ P).real
                {yHat : Fin N → ℝ |
                  (∃ xHat qHat : ℝ, IsWassersteinSOCPOptimal p c_m c δ yl yu ε yHat xHat qHat) ∧
                  ∀ xHat qHat : ℝ, IsWassersteinSOCPOptimal p c_m c δ yl yu ε yHat xHat qHat →
                    wassersteinSOCPValue p c_m c δ yl yu ε yHat ≤
                      expectedProfit p c_m c δ xHat qHat P} := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hpos, hconc⟩ := wassersteinBall2_concentration hα hA
  refine ⟨c₁, hc₁, c₂, hc₂, hpos,
    fun {yl yu p c_m c δ} hy hcδ hp_c P hprob hsupp hint hle N hN η hη ε hε ↦ ?_⟩
  have hN_pos : 0 < N := by omega
  have hε_pos : 0 < ε := (hpos η hη N hN).trans_le hε
  let P_N := MeasureTheory.Measure.pi fun _ : Fin N ↦ P
  let BallEv : Set (Fin N → ℝ) := {yHat | P ∈ wassersteinBall2 yl yu yHat ε}
  let Good : Set (Fin N → ℝ) := {yHat | ∀ i : Fin N, yHat i ∈ Set.Icc yl yu}
  have hae : ∀ᵐ y ∂P, y ∈ Set.Icc yl yu := MeasureTheory.ae_iff.2 hsupp
  have hGood_ae : ∀ᵐ yHat ∂P_N, yHat ∈ Good :=
    Filter.eventually_all.2 fun i ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ P) i).quasiMeasurePreserving.ae hae
  have hGood_compl : P_N.real Goodᶜ = 0 := by
    rw [MeasureTheory.measureReal_eq_zero_iff]
    exact MeasureTheory.ae_iff.1 hGood_ae
  have hBall_eq : P_N.real BallEv = P_N.real (BallEv ∩ Good) := by
    have hunion : BallEv = (BallEv ∩ Good) ∪ (BallEv \ Good) :=
      (Set.inter_union_sdiff BallEv Good).symm
    have hdiff_zero : P_N.real (BallEv \ Good) = 0 :=
      le_antisymm ((MeasureTheory.measureReal_mono (μ := P_N) (Set.sdiff_subset_compl BallEv Good)
        (MeasureTheory.measure_ne_top P_N _)).trans_eq hGood_compl)
        MeasureTheory.measureReal_nonneg
    refine le_antisymm ?_
      (MeasureTheory.measureReal_mono (μ := P_N) Set.inter_subset_left
        (MeasureTheory.measure_ne_top P_N _))
    calc P_N.real BallEv
        = P_N.real ((BallEv ∩ Good) ∪ (BallEv \ Good)) := by rw [← hunion]
      _ ≤ P_N.real (BallEv ∩ Good) + P_N.real (BallEv \ Good) :=
          MeasureTheory.measureReal_union_le _ _
      _ = P_N.real (BallEv ∩ Good) := by rw [hdiff_zero, add_zero]
  have hsub : BallEv ∩ Good ⊆
      {yHat : Fin N → ℝ |
        (∃ xHat qHat : ℝ, IsWassersteinSOCPOptimal p c_m c δ yl yu ε yHat xHat qHat) ∧
        ∀ xHat qHat : ℝ, IsWassersteinSOCPOptimal p c_m c δ yl yu ε yHat xHat qHat →
          wassersteinSOCPValue p c_m c δ yl yu ε yHat ≤
            expectedProfit p c_m c δ xHat qHat P} := by
    rintro yHat ⟨hball, hgood⟩
    exact ⟨exists_isWassersteinSOCPOptimal hN_pos hy hgood hcδ hp_c hε_pos,
      fun xHat qHat hopt ↦
        wassersteinSOCPValue_le_expectedProfit_of_mem_ball hN_pos hy hgood hcδ hp_c hε_pos.le
          hopt hball⟩
  calc 1 - η
      ≤ P_N.real BallEv := hconc yl yu P hsupp hint hle N hN η hη ε hε
    _ = P_N.real (BallEv ∩ Good) := hBall_eq
    _ ≤ P_N.real {yHat : Fin N → ℝ |
          (∃ xHat qHat : ℝ, IsWassersteinSOCPOptimal p c_m c δ yl yu ε yHat xHat qHat) ∧
          ∀ xHat qHat : ℝ, IsWassersteinSOCPOptimal p c_m c δ yl yu ε yHat xHat qHat →
            wassersteinSOCPValue p c_m c δ yl yu ε yHat ≤
              expectedProfit p c_m c δ xHat qHat P} :=
        MeasureTheory.measureReal_mono (μ := P_N) hsub (MeasureTheory.measure_ne_top P_N _)

/-- **Bounded-support out-of-sample performance guarantee.** For any bounded interval
`Set.Icc yl yu` (`yl ≤ yu`), there exist constants `c₁, c₂ > 0` depending only on `yl` and `yu`
such that for every cost-price profile satisfying `0 ≤ c + δ ≤ p` and every Borel probability
measure `P` supported on `Set.Icc yl yu` (`P (Set.Icc yl yu)ᶜ = 0`), setting
`ε ≥ wassersteinRadiusThreshold c₁ c₂ 3 N η` ensures the out-of-sample guarantee
`wassersteinSOCPValue ≤ expectedProfit` with probability at least `1 - η`. -/
theorem wasserstein_out_of_sample_guarantee_of_bounded {yl yu : ℝ} (hy : yl ≤ yu) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ N ≥ 1, 0 < wassersteinRadiusThreshold c₁ c₂ 3 N η) ∧
      ∀ {p c_m c δ : ℝ}, 0 ≤ c + δ → c + δ ≤ p →
        ∀ (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P],
          P (Set.Icc yl yu)ᶜ = 0 →
          ∀ N ≥ 1, ∀ η ∈ Set.Ioc (0 : ℝ) 1,
            ∀ ε ≥ wassersteinRadiusThreshold c₁ c₂ 3 N η,
              1 - η ≤ (MeasureTheory.Measure.pi fun _ : Fin N ↦ P).real
                {yHat : Fin N → ℝ |
                  (∃ xHat qHat : ℝ, IsWassersteinSOCPOptimal p c_m c δ yl yu ε yHat xHat qHat) ∧
                  ∀ xHat qHat : ℝ, IsWassersteinSOCPOptimal p c_m c δ yl yu ε yHat xHat qHat →
                    wassersteinSOCPValue p c_m c δ yl yu ε yHat ≤
                      expectedProfit p c_m c δ xHat qHat P} := by
  let M : ℝ := max |yl| |yu|
  let A : ℝ := Real.exp (M ^ (3 : ℝ))
  obtain ⟨c₁, hc₁, c₂, hc₂, hpos, hguar⟩ :=
    wasserstein_out_of_sample_guarantee (α := 3) (A := A) (by norm_num) (Real.exp_pos _)
  refine ⟨c₁, hc₁, c₂, hc₂, hpos, fun {p c_m c δ} hcδ hp_c P _ hsupp N hN η hη ε hε ↦ ?_⟩
  have hae : ∀ᵐ y ∂P, y ∈ Set.Icc yl yu := MeasureTheory.ae_iff.2 hsupp
  have hm : Measurable fun y : ℝ ↦ Real.exp (|y| ^ (3 : ℝ)) :=
    Real.continuous_exp.measurable.comp (continuous_abs.measurable.pow_const 3)
  have hint : MeasureTheory.Integrable (fun y ↦ Real.exp (|y| ^ (3 : ℝ))) P := by
    refine MeasureTheory.Integrable.of_bound hm.aestronglyMeasurable A ?_
    filter_upwards [hae] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hyM : |y| ≤ M := abs_le.2 ⟨by linarith [le_max_left |yl| |yu|, neg_abs_le yl, hy.1],
      by linarith [le_max_right |yl| |yu|, le_abs_self yu, hy.2]⟩
    exact Real.exp_le_exp.2 (Real.rpow_le_rpow (abs_nonneg y) hyM (by norm_num))
  have hint_le : ∫ y, Real.exp (|y| ^ (3 : ℝ)) ∂P ≤ A := by
    calc ∫ y, Real.exp (|y| ^ (3 : ℝ)) ∂P
        ≤ ∫ _y, A ∂P := MeasureTheory.integral_mono_ae hint (MeasureTheory.integrable_const _)
          (hae.mono fun y hy ↦ by
            have hyM : |y| ≤ M := abs_le.2
              ⟨by linarith [le_max_left |yl| |yu|, neg_abs_le yl, hy.1],
                by linarith [le_max_right |yl| |yu|, le_abs_self yu, hy.2]⟩
            exact Real.exp_le_exp.2 (Real.rpow_le_rpow (abs_nonneg y) hyM (by norm_num)))
      _ = A := by simp
  exact hguar hy hcδ hp_c P hsupp hint hint_le N hN η hη ε hε

/-- **Intended-domain non-vacuity witness for empirical type-2 Wasserstein concentration and the
out-of-sample performance guarantee.** On `yl = 0`, `yu = 1`, `p = 3 / 5`, `c_m = 1 / 10`,
`c = 1 / 10`, `δ = 1 / 10`, `P = MeasureTheory.halfDiracZeroOne` (a non-degenerate two-point law
supported on `[0, 1]`), `α = 3`, `A = Real.exp 1`, `N = 2`, and `η = 1 / 2`, all standing
assumptions hold jointly, `0 < ε := wassersteinRadiusThreshold c₁ c₂ α N η`, and the out-of-sample
guarantee event holds with probability at least `1 / 2 > 0`. -/
theorem exists_out_of_sample_witness :
    let yl : ℝ := 0
    let yu : ℝ := 1
    let p : ℝ := 3 / 5
    let c_m : ℝ := 1 / 10
    let c : ℝ := 1 / 10
    let δ : ℝ := 1 / 10
    let P := MeasureTheory.halfDiracZeroOne
    let α : ℝ := 3
    let A : ℝ := Real.exp 1
    let N : ℕ := 2
    let η : ℝ := 1 / 2
    yl < yu ∧ p ∈ Set.Ioo 0 1 ∧ 0 < c_m ∧ 0 < c ∧ 0 < δ ∧ c + δ + c_m < p ∧
      2 < α ∧ 0 < A ∧ P (Set.Icc yl yu)ᶜ = 0 ∧
      MeasureTheory.Integrable (fun y ↦ Real.exp (|y| ^ α)) P ∧
      ∫ y, Real.exp (|y| ^ α) ∂P ≤ A ∧
      ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
        let ε := wassersteinRadiusThreshold c₁ c₂ α N η
        0 < ε ∧
        1 - η ≤ (MeasureTheory.Measure.pi fun _ : Fin N ↦ P).real
          {yHat : Fin N → ℝ |
            (∃ xHat qHat : ℝ, IsWassersteinSOCPOptimal p c_m c δ yl yu ε yHat xHat qHat) ∧
            ∀ xHat qHat : ℝ, IsWassersteinSOCPOptimal p c_m c δ yl yu ε yHat xHat qHat →
              wassersteinSOCPValue p c_m c δ yl yu ε yHat ≤
                expectedProfit p c_m c δ xHat qHat P} := by
  dsimp only
  let P := MeasureTheory.halfDiracZeroOne
  have hsupp : P (Set.Icc (0 : ℝ) 1)ᶜ = 0 := MeasureTheory.halfDiracZeroOne_Icc_compl_eq_zero
  have hae : ∀ᵐ y ∂P, y ∈ Set.Icc (0 : ℝ) 1 := MeasureTheory.ae_iff.2 hsupp
  have hm : Measurable fun y : ℝ ↦ Real.exp (|y| ^ (3 : ℝ)) :=
    Real.continuous_exp.measurable.comp (continuous_abs.measurable.pow_const 3)
  have hint : MeasureTheory.Integrable (fun y ↦ Real.exp (|y| ^ (3 : ℝ))) P := by
    refine MeasureTheory.Integrable.of_bound hm.aestronglyMeasurable (Real.exp 1) ?_
    filter_upwards [hae] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hy1 : |y| ≤ 1 := abs_le.2 ⟨by linarith [hy.1], hy.2⟩
    exact Real.exp_le_exp.2 ((Real.rpow_le_rpow (abs_nonneg y) hy1 (by norm_num)).trans_eq
      (Real.one_rpow 3))
  have hint_le : ∫ y, Real.exp (|y| ^ (3 : ℝ)) ∂P ≤ Real.exp 1 := by
    calc ∫ y, Real.exp (|y| ^ (3 : ℝ)) ∂P
        ≤ ∫ _y, Real.exp 1 ∂P := MeasureTheory.integral_mono_ae hint
          (MeasureTheory.integrable_const _) (hae.mono fun y hy ↦ by
            have hy1 : |y| ≤ 1 := abs_le.2 ⟨by linarith [hy.1], hy.2⟩
            exact Real.exp_le_exp.2 ((Real.rpow_le_rpow (abs_nonneg y) hy1 (by norm_num)).trans_eq
              (Real.one_rpow 3)))
      _ = Real.exp 1 := by simp [P]
  obtain ⟨c₁, hc₁, c₂, hc₂, hpos, hguar⟩ :=
    wasserstein_out_of_sample_guarantee (α := 3) (A := Real.exp 1) (by norm_num) (Real.exp_pos 1)
  have hη : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, Real.exp_pos 1, hsupp, hint, hint_le, c₁, hc₁, c₂, hc₂,
    hpos (1 / 2) hη 2 (by decide),
    hguar (yl := 0) (yu := 1) (p := 3 / 5) (c_m := 1 / 10) (c := 1 / 10) (δ := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) P hsupp hint hint_le 2 (by decide)
      (1 / 2) hη _ le_rfl⟩

end Papers.arxiv_2508_00541

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyao Cui, Qunsong Zeng, Minze Chen,
   Zhanwei Wang, Tianqi Mao, Dezhi Zheng, Kaibin Huang, "Rydberg Atomic Receivers for Multi-Band
   Communications and Sensing", arXiv:2505.24168 (v3), https://arxiv.org/abs/2505.24168. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_24168/README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SimplexResource
public import Papers.arxiv_2505_24168.TransferFunction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Multi-Band Rydberg Gain Decoupling, Simplex Attention Bijection, and Sensitivity Maximization

Gain decoupling via effective Rabi frequency, Rabi sum-square, and simplex Rabi attentions,
steady-state Rydberg occupation proportionality, signal-to-noise ratio monotonicity, global
optimization of normalized global gain, steepest-slope equivalence, and experimental contour
invariance from Sections IV-A, IV-B, VI-A, and Appendix C of Mingyao Cui, Qunsong Zeng, Minze Chen,
Zhanwei Wang, Tianqi Mao, Dezhi Zheng, and Kaibin Huang, *Rydberg Atomic Receivers for Multi-Band
Communications and Sensing* (`arXiv:2505.24168v3`, `manuscript_arxiv.tex`), proved under standard
Lean axioms:

1. **Rabi Sum-Square, Effective Rabi Frequency, Simplex Attentions, and Steady-State Occupation**:
   `rabiSumSquare`, `effectiveRabiFreq`, `rabiAttention`, `reconstructRabiFreq`,
   `rabiAttention_mem_simplexBudgetSet`, `reconstructRabiFreq_rabiAttention`,
   `rabiSumSquare_reconstructRabiFreq`, `rabiAttention_reconstructRabiFreq`,
   `reconstructRabiFreq_eq_effective`, and `steadyState_rfDiag_eq_mul_rabiAttention`.
2. **Decoupling of Band-Specific Gain, SNR Reformulation, and Attention Tradeoff**:
   `dcBiasFromSumSquare`, `globalGain`, `bandGain_eq_decoupled`, `decoupledBandSNR`,
   `bandSNR_eq_decoupledBandSNR`, `strictMonoOn_decoupledBandSNR_normGlobalGain`,
   `strictMonoOn_decoupledBandSNR_attention`, and `rabiAttention_tradeoff`.
3. **Global Maximization of Normalized Global Gain and Steepest-Slope Insight**:
   `normalizedGlobalGainObj`, `normalizedGlobalGainObj_eq`, `xOfSumSquare`, `sumSquareOfX`,
   `auxSensitivityG`, `hasDerivAt_auxSensitivityG`,
   `exists_auxSensitivityG_deriv_typo_counterexample`, `optimalSensitivityX`,
   `optimalRabiSumSquare`, `theorem2_optimalRabiSumSquare`, `optimalEffectiveRabiFreq`,
   `theorem2_optimalEffectiveRabiFreq`, `optimalDcBias`, `optimalGlobalGain`,
   `hasDerivAt_halfSqrtDcBiasExp`, `normalizedGlobalGainObj_eq_deriv_exp_sq`,
   `normalizedGlobalGainObj_eq_deriv_sqrt_dcBias_sq`, `rabiSumSquare_laserRabiFreq`,
   `weightedReferenceFieldPower_eq`, and `optimalEffectiveRabiFreq_sq_eq`.
4. **Section VI-A Chain-Rule Factorization and Reference-Power Contours**:
   `hasDerivAt_dcBiasFromSumSquare`, `hasDerivAt_rabiSumSquare_coord`,
   `probeLaserPowerPartial_eq_chainRule`, `probeLaserPowerPartial_sq_eq_deriv_sumSq_mul_attention`,
   `bandGain_sq_eq_deriv_sumSq_mul_attention`, and
   `dcBiasCurrent_contour_const_of_weighted_power_eq`.

## Main declarations

- `Papers.arxiv_2505_24168.rabiSumSquare`, `Papers.arxiv_2505_24168.effectiveRabiFreq`,
  `Papers.arxiv_2505_24168.effectiveRabiFreq_sq`, `Papers.arxiv_2505_24168.rabiAttention`,
  `Papers.arxiv_2505_24168.rabiAttention_eq_div_effectiveRabiFreq_sq`,
  `Papers.arxiv_2505_24168.reconstructRabiFreq`,
  `Papers.arxiv_2505_24168.reconstructRabiFreq_eq_effective`,
  `Papers.arxiv_2505_24168.rabiAttention_mem_simplexBudgetSet`,
  `Papers.arxiv_2505_24168.reconstructRabiFreq_rabiAttention`,
  `Papers.arxiv_2505_24168.rabiSumSquare_reconstructRabiFreq`,
  `Papers.arxiv_2505_24168.rabiAttention_reconstructRabiFreq`,
  `Papers.arxiv_2505_24168.steadyState_rfDiag_eq_mul_rabiAttention`
- `Papers.arxiv_2505_24168.dcBiasFromSumSquare`,
  `Papers.arxiv_2505_24168.dcBiasCurrent_eq_dcBiasFromSumSquare`,
  `Papers.arxiv_2505_24168.globalGain`, `Papers.arxiv_2505_24168.bandGain_eq_decoupled`,
  `Papers.arxiv_2505_24168.decoupledBandSNR`,
  `Papers.arxiv_2505_24168.bandSNR_eq_decoupledBandSNR`,
  `Papers.arxiv_2505_24168.strictMonoOn_decoupledBandSNR_normGlobalGain`,
  `Papers.arxiv_2505_24168.strictMonoOn_decoupledBandSNR_attention`,
  `Papers.arxiv_2505_24168.rabiAttention_tradeoff`
- `Papers.arxiv_2505_24168.normalizedGlobalGainObj`,
  `Papers.arxiv_2505_24168.auxSensitivityG`,
  `Papers.arxiv_2505_24168.hasDerivAt_auxSensitivityG`,
  `Papers.arxiv_2505_24168.exists_auxSensitivityG_deriv_typo_counterexample`,
  `Papers.arxiv_2505_24168.optimalSensitivityX`,
  `Papers.arxiv_2505_24168.optimalRabiSumSquare`,
  `Papers.arxiv_2505_24168.theorem2_optimalRabiSumSquare`,
  `Papers.arxiv_2505_24168.optimalEffectiveRabiFreq`,
  `Papers.arxiv_2505_24168.optimalEffectiveRabiFreq_sq`,
  `Papers.arxiv_2505_24168.optimalEffectiveRabiFreq_pos`,
  `Papers.arxiv_2505_24168.theorem2_optimalEffectiveRabiFreq`,
  `Papers.arxiv_2505_24168.optimalDcBias`, `Papers.arxiv_2505_24168.optimalGlobalGain`,
  `Papers.arxiv_2505_24168.hasDerivAt_halfSqrtDcBiasExp`,
  `Papers.arxiv_2505_24168.normalizedGlobalGainObj_eq_deriv_exp_sq`,
  `Papers.arxiv_2505_24168.normalizedGlobalGainObj_eq_deriv_sqrt_dcBias_sq`,
  `Papers.arxiv_2505_24168.weightedReferenceFieldPower_eq`,
  `Papers.arxiv_2505_24168.optimalEffectiveRabiFreq_sq_eq`
- `Papers.arxiv_2505_24168.probeLaserPowerPartial_sq_eq_deriv_sumSq_mul_attention`,
  `Papers.arxiv_2505_24168.bandGain_sq_eq_deriv_sumSq_mul_attention`,
  `Papers.arxiv_2505_24168.dcBiasCurrent_contour_const_of_weighted_power_eq`

## Source correspondence

- Section IV-A.1, Definition 1 (`manuscript_arxiv.tex:612-622`), Remark 2
  (`manuscript_arxiv.tex:625-633`), coordinate bijection (`manuscript_arxiv.tex:638`), Eqs.,,, and
  Remark 3 (`manuscript_arxiv.tex:636-675`): `rabiSumSquare`, `effectiveRabiFreq`,
  `effectiveRabiFreq_sq`, `rabiAttention`, `rabiAttention_eq_div_effectiveRabiFreq_sq`,
  `reconstructRabiFreq`, `reconstructRabiFreq_eq_effective`, `rabiAttention_mem_simplexBudgetSet`,
  `reconstructRabiFreq_rabiAttention`, `rabiSumSquare_reconstructRabiFreq`,
  `rabiAttention_reconstructRabiFreq`, `steadyState_rfDiag_eq_mul_rabiAttention`,
  `dcBiasFromSumSquare`, `dcBiasPower_eq_dcBiasFromSumSquare`,
  `dcBiasCurrent_eq_dcBiasFromSumSquare`, `globalGain`, `bandGain_eq_decoupled`,
  `rabiAttention_tradeoff`.
- Section IV-A.2, Eq. (`\label{eq:SNR2}`, `manuscript_arxiv.tex:691-693`): `decoupledBandSNR`,
  `bandSNR_eq_decoupledBandSNR`, `strictMonoOn_decoupledBandSNR_normGlobalGain`,
  `strictMonoOn_decoupledBandSNR_attention`.
- Section IV-B, Eqs.,, Theorem 2 (`\label{eq:A}`,
  `manuscript_arxiv.tex:709-720`), Eq. (`\label{eq:insight_effective}`,
  `manuscript_arxiv.tex:738-741`), and weighted reference-power constraint
  (`manuscript_arxiv.tex:750`): `normalizedGlobalGainObj`, `normalizedGlobalGainObj_eq`,
  `optimalRabiSumSquare`, `theorem2_optimalRabiSumSquare`, `optimalEffectiveRabiFreq`,
  `optimalEffectiveRabiFreq_sq`, `optimalEffectiveRabiFreq_pos`,
  `theorem2_optimalEffectiveRabiFreq`, `optimalDcBias`, `optimalGlobalGain`,
  `hasDerivAt_halfSqrtDcBiasExp`, `normalizedGlobalGainObj_eq_deriv_exp_sq`,
  `normalizedGlobalGainObj_eq_deriv_sqrt_dcBias_sq`, `rabiSumSquare_laserRabiFreq`,
  `weightedReferenceFieldPower_eq`, `optimalEffectiveRabiFreq_sq_eq`.
- Section VI-A, chain-rule gain factorization and weighted reference-power contours
  (`manuscript_arxiv.tex:882-896`): `hasDerivAt_dcBiasFromSumSquare`,
  `hasDerivAt_rabiSumSquare_coord`, `probeLaserPowerPartial_eq_chainRule`,
  `probeLaserPowerPartial_sq_eq_deriv_sumSq_mul_attention`,
  `bandGain_sq_eq_deriv_sumSq_mul_attention`,
  `dcBiasCurrent_contour_const_of_weighted_power_eq`.
- Appendix C (`\label{app:proof_sumsquare}`, `manuscript_arxiv.tex:1271-1290`): `xOfSumSquare`,
  `sumSquareOfX`, `auxSensitivityG`, `auxSensitivityG_comp_xOfSumSquare`,
  `hasDerivAt_auxSensitivityG`, `exists_auxSensitivityG_deriv_typo_counterexample`,
  `optimalSensitivityX`, `optimalSensitivityX_mem_Ioo`, `optimalRabiSumSquare_eq_sumSquareOfX`.

## Formalization notes

- In Appendix C (`\label{app:proof_sumsquare}`, `manuscript_arxiv.tex:1278`,
  `arXiv:2505.24168v3`), the displayed derivative of $g(x) = \Gamma^{-6} e^{-\chi_0 x} x (1 - x)^3$
  prints factor $(1 - x^2)$ instead of the product-rule factor $(1 - x)^2$ (and typesets
  $\chi_o x^2$ for $\chi_0 x^2$). Theorem `hasDerivAt_auxSensitivityG` establishes the exact
  derivative with $(1 - x)^2$, and `exists_auxSensitivityG_deriv_typo_counterexample` exhibits the
  numerical discrepancy at $\chi_0 = 1$, $\Gamma = 1$, $x = 1 / 2$. Because both $(1 - x)^2 > 0$
  and $(1 - x^2) > 0$ on $x \in (0, 1)$, the critical point `optimalSensitivityX` and Theorem 2's
  global maximizers `optimalRabiSumSquare` and `optimalEffectiveRabiFreq` remain valid.
- In Section IV of `manuscript_arxiv.tex`, Eqs. (`\label{eq:laserpower2}`, line 642),
  (`\label{eq:objective}`, line 713), and (`\label{eq:insight_effective}`, line 740) retain a
  residual notation typo writing $P_{\mathrm{in}}$ in place of the equivalent input photocurrent
  $I_{\mathrm{in}} = q \eta P_{\mathrm{in}} / (\hbar \omega_{\mathrm{p}})$ inside
  $I_{\mathrm{r}} = I(\boldsymbol{\Omega}_{\mathrm{r}})$ and $\varrho_0^2 / I_{\mathrm{r}}$
  (witnessed by `exists_dcBiasCurrent_pin_vs_iin_counterexample` in `TransferFunction.lean`).
  Accordingly, `dcBiasFromSumSquare`, `globalGain`, `normalizedGlobalGainObj`, `optimalDcBias`, and
  `optimalGlobalGain` are parameterized by `Iin` consistently with `dcBiasCurrent` and
  `\eqref{eq:SNR2}` (line 692); see `Papers/arxiv_2505_24168/README.md` `## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2505_24168

open Set
open scoped BigOperators

/-! ### Rabi Sum-Square, Effective Rabi Frequency, Simplex Attentions, and Bijection -/

/-- Sum of squared reference Rabi frequencies `∑ n : Fin N, Ωr n ^ 2`. -/
noncomputable def rabiSumSquare {N : ℕ} (Ωr : Fin N → ℝ) : ℝ := ∑ n : Fin N, Ωr n ^ 2
/-- Definitional unfolding of `rabiSumSquare`. -/
theorem rabiSumSquare_def {N : ℕ} (Ωr : Fin N → ℝ) :
    rabiSumSquare Ωr = ∑ n : Fin N, Ωr n ^ 2 := by rfl
/-- Nonnegativity of `rabiSumSquare Ωr`. -/
theorem rabiSumSquare_nonneg {N : ℕ} (Ωr : Fin N → ℝ) : 0 ≤ rabiSumSquare Ωr :=
  Finset.sum_nonneg fun n _ ↦ sq_nonneg (Ωr n)
/-- Strict positivity of `rabiSumSquare Ωr` whenever `rabiSumSquare Ωr ≠ 0`. -/
theorem rabiSumSquare_pos_of_ne_zero {N : ℕ} {Ωr : Fin N → ℝ} (hA : rabiSumSquare Ωr ≠ 0) :
    0 < rabiSumSquare Ωr := lt_of_le_of_ne (rabiSumSquare_nonneg Ωr) (Ne.symm hA)

/-- Effective Rabi frequency `√(rabiSumSquare Ωr)` of the reference Rabi vector `Ωr`. -/
noncomputable def effectiveRabiFreq {N : ℕ} (Ωr : Fin N → ℝ) : ℝ :=
  Real.sqrt (rabiSumSquare Ωr)
/-- Definitional unfolding of `effectiveRabiFreq`. -/
theorem effectiveRabiFreq_def {N : ℕ} (Ωr : Fin N → ℝ) :
    effectiveRabiFreq Ωr = Real.sqrt (rabiSumSquare Ωr) := by rfl
/-- Nonnegativity of `effectiveRabiFreq Ωr`. -/
theorem effectiveRabiFreq_nonneg {N : ℕ} (Ωr : Fin N → ℝ) : 0 ≤ effectiveRabiFreq Ωr :=
  Real.sqrt_nonneg _
/-- Strict positivity of `effectiveRabiFreq Ωr` whenever `rabiSumSquare Ωr ≠ 0`. -/
theorem effectiveRabiFreq_pos_of_ne_zero {N : ℕ} {Ωr : Fin N → ℝ} (hA : rabiSumSquare Ωr ≠ 0) :
    0 < effectiveRabiFreq Ωr :=
  Real.sqrt_pos.mpr (rabiSumSquare_pos_of_ne_zero hA)
/-- Squaring `effectiveRabiFreq Ωr` recovers `rabiSumSquare Ωr`. -/
theorem effectiveRabiFreq_sq {N : ℕ} (Ωr : Fin N → ℝ) :
    effectiveRabiFreq Ωr ^ 2 = rabiSumSquare Ωr :=
  Real.sq_sqrt (rabiSumSquare_nonneg Ωr)

/-- Band-`n` Rabi attention weight `Ωr n ^ 2 / rabiSumSquare Ωr`. -/
noncomputable def rabiAttention {N : ℕ} (Ωr : Fin N → ℝ) (n : Fin N) : ℝ :=
  Ωr n ^ 2 / rabiSumSquare Ωr
/-- Function-level unfolding of `rabiAttention`. -/
theorem rabiAttention_def {N : ℕ} (Ωr : Fin N → ℝ) :
    rabiAttention Ωr = fun n ↦ Ωr n ^ 2 / rabiSumSquare Ωr := by rfl
/-- Coordinatewise evaluation of `rabiAttention`. -/
@[simp, grind =]
theorem rabiAttention_apply {N : ℕ} (Ωr : Fin N → ℝ) (n : Fin N) :
    rabiAttention Ωr n = Ωr n ^ 2 / rabiSumSquare Ωr := by rfl

/-- Band-`n` Rabi attention expressed as `Ωr n ^ 2 / effectiveRabiFreq Ωr ^ 2`. -/
theorem rabiAttention_eq_div_effectiveRabiFreq_sq {N : ℕ} (Ωr : Fin N → ℝ) (n : Fin N) :
    rabiAttention Ωr n = Ωr n ^ 2 / effectiveRabiFreq Ωr ^ 2 := by
  rw [rabiAttention_apply, effectiveRabiFreq_sq]

/-- Inverse coordinate map reconstructing `Ωr n = √(A * α n)` from Rabi sum-square `A` and simplex
attention vector `α`. -/
noncomputable def reconstructRabiFreq {N : ℕ} (A : ℝ) (α : Fin N → ℝ) (n : Fin N) : ℝ :=
  Real.sqrt (A * α n)
/-- Function-level unfolding of `reconstructRabiFreq`. -/
theorem reconstructRabiFreq_def {N : ℕ} (A : ℝ) (α : Fin N → ℝ) :
    reconstructRabiFreq A α = fun n ↦ Real.sqrt (A * α n) := by rfl
/-- Coordinatewise evaluation of `reconstructRabiFreq`. -/
@[simp, grind =]
theorem reconstructRabiFreq_apply {N : ℕ} (A : ℝ) (α : Fin N → ℝ) (n : Fin N) :
    reconstructRabiFreq A α n = Real.sqrt (A * α n) := by rfl

/-- For `0 ≤ Ωeff`, `reconstructRabiFreq (Ωeff ^ 2) α n` equals `Ωeff * √(α n)`. -/
theorem reconstructRabiFreq_eq_effective {N : ℕ} {Ωeff : ℝ} (hΩeff : 0 ≤ Ωeff)
    (α : Fin N → ℝ) (n : Fin N) :
    reconstructRabiFreq (Ωeff ^ 2) α n = Ωeff * Real.sqrt (α n) := by
  rw [reconstructRabiFreq_apply, Real.sqrt_mul (sq_nonneg Ωeff), Real.sqrt_sq hΩeff]

/-- When `rabiSumSquare Ωr ≠ 0`, `rabiAttention Ωr` lies in the unit probability simplex
`Optimization.simplexBudgetSet Finset.univ 1`. -/
theorem rabiAttention_mem_simplexBudgetSet {N : ℕ} {Ωr : Fin N → ℝ}
    (hA : rabiSumSquare Ωr ≠ 0) :
    rabiAttention Ωr ∈ Optimization.simplexBudgetSet Finset.univ 1 := by
  rw [Optimization.mem_simplexBudgetSet_iff]
  refine ⟨fun n _ ↦ div_nonneg (sq_nonneg (Ωr n)) (rabiSumSquare_nonneg Ωr), ?_⟩
  simp only [rabiAttention_apply, ← Finset.sum_div]; rw [← rabiSumSquare_def, div_self hA]

/-- Left inverse of `(rabiSumSquare, rabiAttention)` on nonnegative Rabi vectors with nonzero
sum-square. -/
theorem reconstructRabiFreq_rabiAttention {N : ℕ} {Ωr : Fin N → ℝ}
    (hΩr : ∀ n, 0 ≤ Ωr n) (hA : rabiSumSquare Ωr ≠ 0) :
    reconstructRabiFreq (rabiSumSquare Ωr) (rabiAttention Ωr) = Ωr := by
  ext n; rw [reconstructRabiFreq_apply, rabiAttention_apply, mul_div_cancel₀ _ hA,
    Real.sqrt_sq (hΩr n)]

/-- `rabiSumSquare` of `reconstructRabiFreq A α` recovers `A` for `0 ≤ A` and
`α ∈ Optimization.simplexBudgetSet Finset.univ 1`. -/
theorem rabiSumSquare_reconstructRabiFreq {N : ℕ} {A : ℝ} (hA : 0 ≤ A)
    {α : Fin N → ℝ} (hα : α ∈ Optimization.simplexBudgetSet Finset.univ 1) :
    rabiSumSquare (reconstructRabiFreq A α) = A := by
  rw [Optimization.mem_simplexBudgetSet_iff] at hα; rw [rabiSumSquare_def]
  have hsq : ∀ n : Fin N, reconstructRabiFreq A α n ^ 2 = A * α n := fun n ↦ by
    rw [reconstructRabiFreq_apply, Real.sq_sqrt (mul_nonneg hA (hα.1 n (Finset.mem_univ n)))]
  simp_rw [hsq, ← Finset.mul_sum, hα.2, mul_one]

/-- `rabiAttention` of `reconstructRabiFreq A α` recovers `α` for `0 < A` and
`α ∈ Optimization.simplexBudgetSet Finset.univ 1`. -/
theorem rabiAttention_reconstructRabiFreq {N : ℕ} {A : ℝ} (hA : 0 < A)
    {α : Fin N → ℝ} (hα : α ∈ Optimization.simplexBudgetSet Finset.univ 1) :
    rabiAttention (reconstructRabiFreq A α) = α := by
  have hα' := Optimization.mem_simplexBudgetSet_iff.mp hα
  ext n; rw [rabiAttention_apply, rabiSumSquare_reconstructRabiFreq hA.le hα,
    reconstructRabiFreq_apply, Real.sq_sqrt (mul_nonneg hA.le (hα'.1 n (Finset.mem_univ n))),
    mul_div_cancel_left₀ _ hA.ne']

/-- Steady-state diagonal population of Rydberg level `rfLevelIndex n` is proportional to the
band-`n` Rabi attention `rabiAttention Ωr n`, with normalization factor depending on `Ωp`, `Ωc`,
`γ₂`, and `effectiveRabiFreq Ωr`. -/
theorem steadyState_rfDiag_eq_mul_rabiAttention {N : ℕ} {Ωp : ℝ} (hΩp : 0 < Ωp) (Ωc γ₂ : ℝ)
    {Ωr : Fin N → ℝ} (hΩr : rabiSumSquare Ωr ≠ 0) (n : Fin N) :
    steadyStateRho Ωp Ωc γ₂ Ωr (rfLevelIndex n) (rfLevelIndex n) =
      ((Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) /
        ((γ₂ ^ 2 + 2 * Ωp ^ 2) * effectiveRabiFreq Ωr ^ 2 +
          2 * Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2)) * rabiAttention Ωr n : ℝ) : ℂ) := by
  have hD_pos :
      0 < (γ₂ ^ 2 + 2 * Ωp ^ 2) * rabiSumSquare Ωr + 2 * Ωp ^ 2 * (Ωc ^ 2 + Ωp ^ 2) := by
    rw [rabiSumSquare_def, ← steadyStateDenom_def]
    exact steadyStateDenom_pos hΩp Ωc γ₂ Ωr
  have hD_comm :
      (γ₂ ^ 2 + 2 * Ωp ^ 2) * rabiSumSquare Ωr + 2 * Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) ≠ 0 := by
    linarith
  rw [steadyStateRho_rf_rf, steadyStateDenom_def, ← rabiSumSquare_def, effectiveRabiFreq_sq,
    rabiAttention_apply]
  congr 1
  field_simp [hΩr, hD_pos.ne', hD_comm]
  ring

/-! ### Decoupling of Band-Specific Gain, SNR Reformulation, and Attention Tradeoff -/

/-- Direct-current photocurrent bias `Iin * exp (-(χ₀ * A / (A + Γ ^ 2)))` expressed as a function
of the Rabi sum-square `A`. -/
noncomputable def dcBiasFromSumSquare (Iin χ₀ Γ A : ℝ) : ℝ :=
  Iin * Real.exp (-(χ₀ * A / (A + Γ ^ 2)))
/-- Definitional unfolding of `dcBiasFromSumSquare`. -/
theorem dcBiasFromSumSquare_def (Iin χ₀ Γ A : ℝ) :
    dcBiasFromSumSquare Iin χ₀ Γ A = Iin * Real.exp (-(χ₀ * A / (A + Γ ^ 2))) := by rfl

/-- Strict positivity of `dcBiasFromSumSquare Iin χ₀ Γ A` for `0 < Iin`. -/
theorem dcBiasFromSumSquare_pos {Iin : ℝ} (hIin : 0 < Iin) (χ₀ Γ A : ℝ) :
    0 < dcBiasFromSumSquare Iin χ₀ Γ A :=
  mul_pos hIin (Real.exp_pos _)

/-- `dcBiasPower Pin χ₀ Γ Ωr` depends on `Ωr` solely through `rabiSumSquare Ωr`. -/
theorem dcBiasPower_eq_dcBiasFromSumSquare {N : ℕ} (Pin χ₀ Γ : ℝ) (Ωr : Fin N → ℝ) :
    dcBiasPower Pin χ₀ Γ Ωr = dcBiasFromSumSquare Pin χ₀ Γ (rabiSumSquare Ωr) := by
  rw [dcBiasPower_def, probeLaserPower_def, dcBiasFromSumSquare_def, rabiSumSquare_def]

/-- `dcBiasCurrent Iin χ₀ Γ Ωr` depends on `Ωr` solely through `rabiSumSquare Ωr`. -/
theorem dcBiasCurrent_eq_dcBiasFromSumSquare {N : ℕ} (Iin χ₀ Γ : ℝ) (Ωr : Fin N → ℝ) :
    dcBiasCurrent Iin χ₀ Γ Ωr = dcBiasFromSumSquare Iin χ₀ Γ (rabiSumSquare Ωr) :=
  dcBiasPower_eq_dcBiasFromSumSquare Iin χ₀ Γ Ωr

/-- Band-independent global atomic amplification gain
`(2 * χ₀ * Γ ^ 2 / ħ) * dcBiasFromSumSquare Iin χ₀ Γ A * (√A / (A + Γ ^ 2) ^ 2)`. -/
noncomputable def globalGain (Iin χ₀ Γ ħ A : ℝ) : ℝ :=
  (2 * χ₀ * Γ ^ 2 / ħ) * dcBiasFromSumSquare Iin χ₀ Γ A * (Real.sqrt A / (A + Γ ^ 2) ^ 2)
/-- Definitional unfolding of `globalGain`. -/
theorem globalGain_def (Iin χ₀ Γ ħ A : ℝ) :
    globalGain Iin χ₀ Γ ħ A =
      (2 * χ₀ * Γ ^ 2 / ħ) * dcBiasFromSumSquare Iin χ₀ Γ A * (Real.sqrt A / (A + Γ ^ 2) ^ 2) := by
  rfl

/-- Strict positivity of `globalGain Iin χ₀ Γ ħ A` when `0 < Iin`, `0 < χ₀`, `0 < Γ`, `0 < ħ`, and
`0 < A`. -/
theorem globalGain_pos {Iin χ₀ Γ ħ A : ℝ}
    (hIin : 0 < Iin) (hχ₀ : 0 < χ₀) (hΓ : 0 < Γ) (hħ : 0 < ħ) (hA : 0 < A) :
    0 < globalGain Iin χ₀ Γ ħ A := by
  rw [globalGain_def]
  have h1 : 0 < 2 * χ₀ * Γ ^ 2 / ħ :=
    div_pos (mul_pos (mul_pos zero_lt_two hχ₀) (pow_pos hΓ 2)) hħ
  have h3 : 0 < Real.sqrt A / (A + Γ ^ 2) ^ 2 :=
    div_pos (Real.sqrt_pos.mpr hA) (pow_pos (add_pos hA (pow_pos hΓ 2)) 2)
  exact mul_pos (mul_pos h1 (dcBiasFromSumSquare_pos hIin χ₀ Γ A)) h3

/-- Multiplicative decoupling of the band-`n` gain factor into the global gain `globalGain`, the
square-root Rabi attention `√(rabiAttention Ωr n)`, and the dipole moment `μ n`. -/
theorem bandGain_eq_decoupled {N : ℕ} (Iin χ₀ Γ ħ : ℝ) (μ : Fin N → ℝ)
    {Ωr : Fin N → ℝ} (hΩr : ∀ n, 0 ≤ Ωr n) (hA : rabiSumSquare Ωr ≠ 0) (n : Fin N) :
    bandGain Iin χ₀ Γ ħ μ Ωr n =
      globalGain Iin χ₀ Γ ħ (rabiSumSquare Ωr) * Real.sqrt (rabiAttention Ωr n) * μ n := by
  have hA_pos : 0 < rabiSumSquare Ωr := rabiSumSquare_pos_of_ne_zero hA
  have hsqrt : Real.sqrt (rabiSumSquare Ωr) * Real.sqrt (rabiAttention Ωr n) = Ωr n := by
    rw [rabiAttention_apply, ← Real.sqrt_mul hA_pos.le, mul_div_cancel₀ _ hA, Real.sqrt_sq (hΩr n)]
  rw [bandGain_def, probeLaserPower_def, globalGain_def, dcBiasFromSumSquare_def,
    ← rabiSumSquare_def]
  calc Iin * Real.exp (-(χ₀ * rabiSumSquare Ωr / (rabiSumSquare Ωr + Γ ^ 2))) *
        (2 * χ₀ * Γ ^ 2 * Ωr n / (rabiSumSquare Ωr + Γ ^ 2) ^ 2) * (μ n / ħ)
      = (2 * χ₀ * Γ ^ 2 / ħ) *
          (Iin * Real.exp (-(χ₀ * rabiSumSquare Ωr / (rabiSumSquare Ωr + Γ ^ 2)))) *
          ((Real.sqrt (rabiSumSquare Ωr) * Real.sqrt (rabiAttention Ωr n)) /
            (rabiSumSquare Ωr + Γ ^ 2) ^ 2) * μ n := by rw [hsqrt]; ring
    _ = _ := by ring

/-- Band-`n` SNR `αn * μn ^ 2 * ‖Es‖ ^ 2 / (αn * μn ^ 2 * B * Sn + (Ir / ρg ^ 2) * q * B)` in
decoupled global-gain and Rabi-attention coordinates. -/
noncomputable def decoupledBandSNR (αn μn : ℝ) (Es : ℂ) (B q Sn Ir ρg : ℝ) : ℝ :=
  αn * μn ^ 2 * ‖Es‖ ^ 2 / (αn * μn ^ 2 * B * Sn + (Ir / ρg ^ 2) * q * B)
/-- Definitional unfolding of `decoupledBandSNR`. -/
theorem decoupledBandSNR_def (αn μn : ℝ) (Es : ℂ) (B q Sn Ir ρg : ℝ) :
    decoupledBandSNR αn μn Es B q Sn Ir ρg =
      αn * μn ^ 2 * ‖Es‖ ^ 2 / (αn * μn ^ 2 * B * Sn + (Ir / ρg ^ 2) * q * B) := by rfl

/-- Equivalence of `bandSNR` with `decoupledBandSNR` for nonnegative reference Rabi vectors with
nonzero sum-square and nonzero physical coupling constants. -/
theorem bandSNR_eq_decoupledBandSNR {N : ℕ} {Ωr : Fin N → ℝ}
    (hΩr : ∀ m, 0 ≤ Ωr m) (hA : rabiSumSquare Ωr ≠ 0) {Iin χ₀ Γ ħ : ℝ}
    (hIin : 0 < Iin) (hχ₀ : χ₀ ≠ 0) (hΓ : Γ ≠ 0) (hħ : ħ ≠ 0)
    (μ : Fin N → ℝ) (n : Fin N) (Es : ℂ) (B q Sn : ℝ) :
    bandSNR (bandGain Iin χ₀ Γ ħ μ Ωr n) Es B q Sn (dcBiasCurrent Iin χ₀ Γ Ωr) =
      decoupledBandSNR (rabiAttention Ωr n) (μ n) Es B q Sn
        (dcBiasFromSumSquare Iin χ₀ Γ (rabiSumSquare Ωr))
        (globalGain Iin χ₀ Γ ħ (rabiSumSquare Ωr)) := by
  set A : ℝ := rabiSumSquare Ωr
  set ρg : ℝ := globalGain Iin χ₀ Γ ħ A
  set Ir : ℝ := dcBiasFromSumSquare Iin χ₀ Γ A
  have hA_pos : 0 < A := rabiSumSquare_pos_of_ne_zero hA
  have hden_pos : 0 < A + Γ ^ 2 := add_pos hA_pos (sq_pos_of_ne_zero hΓ)
  have hρg_ne : ρg ≠ 0 := by
    dsimp only [ρg]; rw [globalGain_def]
    exact mul_ne_zero
      (mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hχ₀) (pow_ne_zero 2 hΓ)) hħ)
        (dcBiasFromSumSquare_pos hIin χ₀ Γ A).ne')
      (div_ne_zero (Real.sqrt_pos.mpr hA_pos).ne' (pow_ne_zero 2 hden_pos.ne'))
  have hρg2 : ρg ^ 2 ≠ 0 := pow_ne_zero 2 hρg_ne
  have hα_nn : 0 ≤ rabiAttention Ωr n := div_nonneg (sq_nonneg (Ωr n)) hA_pos.le
  rw [bandGain_eq_decoupled Iin χ₀ Γ ħ μ hΩr hA n, dcBiasCurrent_eq_dcBiasFromSumSquare,
    bandSNR_def, decoupledBandSNR_def]
  change (ρg * Real.sqrt (rabiAttention Ωr n) * μ n) ^ 2 * ‖Es‖ ^ 2 /
      ((ρg * Real.sqrt (rabiAttention Ωr n) * μ n) ^ 2 * B * Sn + q * Ir * B) =
    rabiAttention Ωr n * μ n ^ 2 * ‖Es‖ ^ 2 /
      (rabiAttention Ωr n * μ n ^ 2 * B * Sn + (Ir / ρg ^ 2) * q * B)
  have hsq : (ρg * Real.sqrt (rabiAttention Ωr n) * μ n) ^ 2 =
      ρg ^ 2 * (rabiAttention Ωr n * μ n ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hα_nn]; ring
  have hnum : (ρg * Real.sqrt (rabiAttention Ωr n) * μ n) ^ 2 * ‖Es‖ ^ 2 =
      ρg ^ 2 * (rabiAttention Ωr n * μ n ^ 2 * ‖Es‖ ^ 2) := by rw [hsq]; ring
  have hden : (ρg * Real.sqrt (rabiAttention Ωr n) * μ n) ^ 2 * B * Sn + q * Ir * B =
      ρg ^ 2 * (rabiAttention Ωr n * μ n ^ 2 * B * Sn + (Ir / ρg ^ 2) * q * B) := by
    rw [hsq]; field_simp [hρg2]
  rw [hnum, hden, mul_div_mul_left _ _ hρg2]

/-- Strict monotonicity of the decoupled band SNR with respect to the normalized global gain
`g = ρg ^ 2 / Ir` on `(0, ∞)`. -/
theorem strictMonoOn_decoupledBandSNR_normGlobalGain {αn μn : ℝ}
    (hαn : 0 < αn) (hμn : μn ≠ 0) {Es : ℂ} (hEs : Es ≠ 0) {B q Sn : ℝ}
    (hB : 0 < B) (hq : 0 < q) (hSn : 0 ≤ Sn) :
    StrictMonoOn
      (fun g : ℝ ↦ αn * μn ^ 2 * ‖Es‖ ^ 2 / (αn * μn ^ 2 * B * Sn + (1 / g) * q * B))
      (Set.Ioi 0) := by
  intro g₁ hg₁ g₂ hg₂ hlt
  have hg₁_pos : 0 < g₁ := hg₁
  have hg₂_pos : 0 < g₂ := hg₂
  have hnum_pos : 0 < αn * μn ^ 2 * ‖Es‖ ^ 2 :=
    mul_pos (mul_pos hαn (sq_pos_of_ne_zero hμn)) (pow_pos (norm_pos_iff.mpr hEs) 2)
  have hterm_lt : (1 / g₂) * (q * B) < (1 / g₁) * (q * B) :=
    mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt hg₁_pos hlt) (mul_pos hq hB)
  have hden₂_pos : 0 < αn * μn ^ 2 * B * Sn + (1 / g₂) * q * B :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (mul_nonneg hαn.le (sq_nonneg μn)) hB.le) hSn)
      (mul_pos (mul_pos (one_div_pos.mpr hg₂_pos) hq) hB)
  exact div_lt_div_of_pos_left hnum_pos hden₂_pos (by linarith)

/-- Strict monotonicity of `decoupledBandSNR` with respect to the band's Rabi attention `αn` on
`[0, ∞)` when intrinsic shot noise is positive. -/
theorem strictMonoOn_decoupledBandSNR_attention {μn : ℝ} (hμn : μn ≠ 0) {Es : ℂ}
    (hEs : Es ≠ 0) {B q Sn Ir ρg : ℝ} (hB : 0 < B) (hq : 0 < q) (hSn : 0 ≤ Sn)
    (hIr : 0 < Ir) (hρg : ρg ≠ 0) :
    StrictMonoOn (fun αn : ℝ ↦ decoupledBandSNR αn μn Es B q Sn Ir ρg) (Set.Ici 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have hα₁_nn : 0 ≤ α₁ := hα₁
  have hα₂_nn : 0 ≤ α₂ := hα₂
  simp only [decoupledBandSNR_def]
  set c : ℝ := μn ^ 2 * ‖Es‖ ^ 2
  set d : ℝ := μn ^ 2 * B * Sn
  set e : ℝ := (Ir / ρg ^ 2) * q * B
  have hc_pos : 0 < c := mul_pos (sq_pos_of_ne_zero hμn) (pow_pos (norm_pos_iff.mpr hEs) 2)
  have hd_nn : 0 ≤ d := mul_nonneg (mul_nonneg (sq_nonneg μn) hB.le) hSn
  have he_pos : 0 < e := mul_pos (mul_pos (div_pos hIr (sq_pos_of_ne_zero hρg)) hq) hB
  have hD₁ : 0 < α₁ * d + e := add_pos_of_nonneg_of_pos (mul_nonneg hα₁_nn hd_nn) he_pos
  have hD₂ : 0 < α₂ * d + e := add_pos_of_nonneg_of_pos (mul_nonneg hα₂_nn hd_nn) he_pos
  have hrew : ∀ α : ℝ, α * μn ^ 2 * ‖Es‖ ^ 2 / (α * μn ^ 2 * B * Sn + e) =
      (α * c) / (α * d + e) := fun α ↦ by
    congr 1 <;> [dsimp only [c]; dsimp only [d]] <;> ring
  rw [hrew α₁, hrew α₂, div_lt_div_iff₀ hD₁ hD₂]
  have hdiff : (α₂ * c) * (α₁ * d + e) - (α₁ * c) * (α₂ * d + e) = c * e * (α₂ - α₁) := by ring
  linarith [mul_pos (mul_pos hc_pos he_pos) (sub_pos.mpr hlt)]

/-- Simplex conservation tradeoff across bands: strictly increasing band `n`'s Rabi attention
`α n < α' n` within `Optimization.simplexBudgetSet Finset.univ 1` forces a strict decrease
`α' m < α m` on at least one other band `m ≠ n`. -/
theorem rabiAttention_tradeoff {N : ℕ} {α α' : Fin N → ℝ}
    (hα : α ∈ Optimization.simplexBudgetSet Finset.univ 1)
    (hα' : α' ∈ Optimization.simplexBudgetSet Finset.univ 1)
    {n : Fin N} (hlt : α n < α' n) :
    ∃ m ≠ n, α' m < α m := by
  rw [Optimization.mem_simplexBudgetSet_iff] at hα hα'
  by_contra hno; push Not at hno
  have hle : ∀ m ∈ (Finset.univ : Finset (Fin N)), α m ≤ α' m := fun m _ ↦
    if hmn : m = n then hmn ▸ hlt.le else hno m hmn
  have hsum_lt : ∑ m : Fin N, α m < ∑ m : Fin N, α' m :=
    Finset.sum_lt_sum hle ⟨n, Finset.mem_univ n, hlt⟩
  rw [hα.2, hα'.2] at hsum_lt; exact lt_irrefl 1 hsum_lt

/-! ### Global Maximization of Normalized Global Gain -/

/-- Normalized global-gain sensitivity objective
`globalGain Iin χ₀ Γ ħ A ^ 2 / dcBiasFromSumSquare Iin χ₀ Γ A`. -/
noncomputable def normalizedGlobalGainObj (Iin χ₀ Γ ħ A : ℝ) : ℝ :=
  globalGain Iin χ₀ Γ ħ A ^ 2 / dcBiasFromSumSquare Iin χ₀ Γ A
/-- Definitional unfolding of `normalizedGlobalGainObj`. -/
theorem normalizedGlobalGainObj_def (Iin χ₀ Γ ħ A : ℝ) :
    normalizedGlobalGainObj Iin χ₀ Γ ħ A =
      globalGain Iin χ₀ Γ ħ A ^ 2 / dcBiasFromSumSquare Iin χ₀ Γ A := by rfl

/-- Explicit rational-exponential formula for `normalizedGlobalGainObj` when `0 < Iin` and
`0 ≤ A`. -/
theorem normalizedGlobalGainObj_eq {Iin : ℝ} (hIin : 0 < Iin) (χ₀ Γ ħ : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    normalizedGlobalGainObj Iin χ₀ Γ ħ A =
      (4 * χ₀ ^ 2 * Γ ^ 4 * Iin / ħ ^ 2) *
        Real.exp (-(χ₀ * A / (A + Γ ^ 2))) * (A / (A + Γ ^ 2) ^ 4) := by
  rw [normalizedGlobalGainObj_def, globalGain_def]
  set Ir : ℝ := dcBiasFromSumSquare Iin χ₀ Γ A
  have hIr_ne : Ir ≠ 0 := (dcBiasFromSumSquare_pos hIin χ₀ Γ A).ne'
  have hsq : ((2 * χ₀ * Γ ^ 2 / ħ) * Ir * (Real.sqrt A / (A + Γ ^ 2) ^ 2)) ^ 2 / Ir =
      (2 * χ₀ * Γ ^ 2 / ħ) ^ 2 * Ir * (A / (A + Γ ^ 2) ^ 4) := by
    rw [mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt hA, ← pow_mul]
    field_simp [hIr_ne]
  rw [hsq]; dsimp only [Ir]; rw [dcBiasFromSumSquare_def, div_pow]; ring

/-- Normalized saturation coordinate `x = A / (A + Γ ^ 2)` mapping `(0, ∞)` onto `(0, 1)`. -/
noncomputable def xOfSumSquare (Γ A : ℝ) : ℝ := A / (A + Γ ^ 2)
/-- Definitional unfolding of `xOfSumSquare`. -/
theorem xOfSumSquare_def (Γ A : ℝ) : xOfSumSquare Γ A = A / (A + Γ ^ 2) := by rfl

/-- Inverse coordinate map `A = (x / (1 - x)) * Γ ^ 2` mapping `(0, 1)` onto `(0, ∞)`. -/
noncomputable def sumSquareOfX (Γ x : ℝ) : ℝ := (x / (1 - x)) * Γ ^ 2
/-- Definitional unfolding of `sumSquareOfX`. -/
theorem sumSquareOfX_def (Γ x : ℝ) : sumSquareOfX Γ x = (x / (1 - x)) * Γ ^ 2 := by rfl

/-- For `0 < Γ` and `0 < A`, `xOfSumSquare Γ A ∈ Set.Ioo 0 1`. -/
theorem xOfSumSquare_mem_Ioo {Γ A : ℝ} (hΓ : 0 < Γ) (hA : 0 < A) :
    xOfSumSquare Γ A ∈ Set.Ioo 0 1 := by
  rw [xOfSumSquare_def]
  have hden : 0 < A + Γ ^ 2 := add_pos hA (pow_pos hΓ 2)
  exact ⟨div_pos hA hden, (div_lt_one hden).mpr (lt_add_of_pos_right A (pow_pos hΓ 2))⟩

/-- For `0 < Γ` and `x ∈ Set.Ioo 0 1`, `0 < sumSquareOfX Γ x`. -/
theorem sumSquareOfX_pos {Γ x : ℝ} (hΓ : 0 < Γ) (hx : x ∈ Set.Ioo 0 1) :
    0 < sumSquareOfX Γ x :=
  mul_pos (div_pos hx.1 (sub_pos.mpr hx.2)) (pow_pos hΓ 2)

/-- Left inverse `sumSquareOfX Γ (xOfSumSquare Γ A) = A` for `0 < Γ` and `0 ≤ A`. -/
theorem sumSquareOfX_xOfSumSquare {Γ A : ℝ} (hΓ : 0 < Γ) (hA : 0 ≤ A) :
    sumSquareOfX Γ (xOfSumSquare Γ A) = A := by
  rw [sumSquareOfX_def, xOfSumSquare_def]
  have hΓ2 : Γ ^ 2 ≠ 0 := (pow_pos hΓ 2).ne'
  have hden : A + Γ ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos hA (pow_pos hΓ 2)).ne'
  have hsub : 1 - A / (A + Γ ^ 2) = Γ ^ 2 / (A + Γ ^ 2) := by field_simp [hden]; ring
  rw [hsub]; field_simp [hden, hΓ2]

/-- Right inverse `xOfSumSquare Γ (sumSquareOfX Γ x) = x` for `0 < Γ` and `x < 1`. -/
theorem xOfSumSquare_sumSquareOfX {Γ x : ℝ} (hΓ : 0 < Γ) (hx : x < 1) :
    xOfSumSquare Γ (sumSquareOfX Γ x) = x := by
  rw [xOfSumSquare_def, sumSquareOfX_def]
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'
  have hΓ2 : Γ ^ 2 ≠ 0 := (pow_pos hΓ 2).ne'
  have hden : x / (1 - x) * Γ ^ 2 + Γ ^ 2 = Γ ^ 2 / (1 - x) := by field_simp [h1x]; ring
  rw [hden]; field_simp [h1x, hΓ2]

/-- Strict monotonicity of `xOfSumSquare Γ` on `[0, ∞)` for `0 < Γ`. -/
theorem strictMonoOn_xOfSumSquare {Γ : ℝ} (hΓ : 0 < Γ) :
    StrictMonoOn (xOfSumSquare Γ) (Set.Ici 0) := by
  intro A₁ hA₁ A₂ hA₂ hlt
  have hΓ2 : 0 < Γ ^ 2 := pow_pos hΓ 2
  have hD₁ : 0 < A₁ + Γ ^ 2 := add_pos_of_nonneg_of_pos hA₁ hΓ2
  have hD₂ : 0 < A₂ + Γ ^ 2 := add_pos_of_nonneg_of_pos hA₂ hΓ2
  rw [xOfSumSquare_def, xOfSumSquare_def, div_lt_div_iff₀ hD₁ hD₂]
  have hdiff : A₂ * (A₁ + Γ ^ 2) - A₁ * (A₂ + Γ ^ 2) = (A₂ - A₁) * Γ ^ 2 := by ring
  linarith [mul_pos (sub_pos.mpr hlt) hΓ2]

/-- Transformed sensitivity profile `g(x) = (1 / Γ ^ 6) * exp (-χ₀ * x) * x * (1 - x) ^ 3`. -/
noncomputable def auxSensitivityG (χ₀ Γ x : ℝ) : ℝ :=
  (1 / Γ ^ 6) * Real.exp (-χ₀ * x) * x * (1 - x) ^ 3
/-- Definitional unfolding of `auxSensitivityG`. -/
theorem auxSensitivityG_def (χ₀ Γ x : ℝ) :
    auxSensitivityG χ₀ Γ x = (1 / Γ ^ 6) * Real.exp (-χ₀ * x) * x * (1 - x) ^ 3 := by rfl

/-- Composition identity `auxSensitivityG χ₀ Γ (xOfSumSquare Γ A) = exp(...) * (A / (A + Γ^2)^4)`
for `0 < Γ` and `0 ≤ A`. -/
theorem auxSensitivityG_comp_xOfSumSquare {Γ : ℝ} (hΓ : 0 < Γ) (χ₀ : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    auxSensitivityG χ₀ Γ (xOfSumSquare Γ A) =
      Real.exp (-(χ₀ * A / (A + Γ ^ 2))) * (A / (A + Γ ^ 2) ^ 4) := by
  rw [auxSensitivityG_def, xOfSumSquare_def]
  have hden : A + Γ ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos hA (pow_pos hΓ 2)).ne'
  have hsub : 1 - A / (A + Γ ^ 2) = Γ ^ 2 / (A + Γ ^ 2) := by field_simp [hden]; ring
  rw [hsub, show -χ₀ * (A / (A + Γ ^ 2)) = -(χ₀ * A / (A + Γ ^ 2)) by ring]
  field_simp [hΓ.ne', hden]

/-- Exact derivative `(1 / Γ ^ 6) * exp (-χ₀ * x) * (1 - x) ^ 2 * (χ₀ * x ^ 2 - (χ₀ + 4) * x + 1)`
of `auxSensitivityG χ₀ Γ` at any `x : ℝ`. -/
theorem hasDerivAt_auxSensitivityG (χ₀ Γ x : ℝ) :
    HasDerivAt (auxSensitivityG χ₀ Γ)
      ((1 / Γ ^ 6) * Real.exp (-χ₀ * x) * (1 - x) ^ 2 * (χ₀ * x ^ 2 - (χ₀ + 4) * x + 1)) x := by
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-χ₀ * u)) (-χ₀ * Real.exp (-χ₀ * x)) x :=
    ((Real.hasDerivAt_exp (-χ₀ * x)).comp x ((hasDerivAt_id x).const_mul (-χ₀))).congr_deriv
      (by ring)
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
  have hpow : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 3) (3 * (1 - x) ^ 2 * (-1)) x :=
    ((hasDerivAt_pow 3 (1 - x)).comp x hsub).congr_deriv (by ring)
  have hpoly := (hasDerivAt_id x).fun_mul hpow
  have hprod := (hexp.const_mul (1 / Γ ^ 6)).fun_mul hpoly
  have hfun : auxSensitivityG χ₀ Γ =
      fun u : ℝ ↦ ((1 / Γ ^ 6) * Real.exp (-χ₀ * u)) * (u * (1 - u) ^ 3) := by
    ext u; rw [auxSensitivityG_def]; ring
  rw [hfun]; exact hprod.congr_deriv (by dsimp only [id]; ring)

/-- Concrete witness (`χ₀ = 1`, `Γ = 1`, `x = 1 / 2`) confirming the exact derivative of
`auxSensitivityG 1 1` at `1 / 2` and showing that it differs from the expression with `(1 - x ^ 2)`
in place of `(1 - x) ^ 2`. -/
theorem exists_auxSensitivityG_deriv_typo_counterexample :
    HasDerivAt (auxSensitivityG 1 1)
      ((1 / 1 ^ 6) * Real.exp (-1 * (1 / 2)) * (1 - (1 / 2 : ℝ)) ^ 2 *
        (1 * (1 / 2 : ℝ) ^ 2 - (1 + 4) * (1 / 2) + 1))
      (1 / 2) ∧
    (1 / 1 ^ 6) * Real.exp (-1 * (1 / 2)) * (1 - (1 / 2 : ℝ)) ^ 2 *
        (1 * (1 / 2 : ℝ) ^ 2 - (1 + 4) * (1 / 2) + 1) ≠
      (1 / 1 ^ 6) * Real.exp (-1 * (1 / 2)) * (1 - (1 / 2 : ℝ) ^ 2) *
        (1 * (1 / 2 : ℝ) ^ 2 - (1 + 4) * (1 / 2) + 1) := by
  refine ⟨hasDerivAt_auxSensitivityG 1 1 (1 / 2), fun heq ↦ ?_⟩
  linarith [Real.exp_pos (-1 * (1 / 2 : ℝ))]

/-- Optimal transformed coordinate `x★ = (χ₀ + 4 - √(χ₀ ^ 2 + 4 * χ₀ + 16)) / (2 * χ₀)`. -/
noncomputable def optimalSensitivityX (χ₀ : ℝ) : ℝ :=
  (χ₀ + 4 - Real.sqrt (χ₀ ^ 2 + 4 * χ₀ + 16)) / (2 * χ₀)
/-- Definitional unfolding of `optimalSensitivityX`. -/
theorem optimalSensitivityX_def (χ₀ : ℝ) :
    optimalSensitivityX χ₀ = (χ₀ + 4 - Real.sqrt (χ₀ ^ 2 + 4 * χ₀ + 16)) / (2 * χ₀) := by rfl

private lemma sensitivityQuad_factor {χ₀ : ℝ} (hχ₀ : 0 < χ₀) :
    let s : ℝ := Real.sqrt (χ₀ ^ 2 + 4 * χ₀ + 16)
    let xPlus : ℝ := (χ₀ + 4 + s) / (2 * χ₀)
    1 < xPlus ∧
      ∀ x : ℝ, χ₀ * x ^ 2 - (χ₀ + 4) * x + 1 =
        χ₀ * (x - optimalSensitivityX χ₀) * (x - xPlus) := by
  intro s xPlus
  have hdisc_eq : χ₀ ^ 2 + 4 * χ₀ + 16 = (χ₀ + 2) ^ 2 + 12 := by ring
  have hdisc_pos : 0 < χ₀ ^ 2 + 4 * χ₀ + 16 := by rw [hdisc_eq]; positivity
  have hs_sq : s ^ 2 = χ₀ ^ 2 + 4 * χ₀ + 16 := Real.sq_sqrt hdisc_pos.le
  have hs_gt : χ₀ + 2 < s := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg (χ₀ + 2))
      (by linarith : (χ₀ + 2) ^ 2 < χ₀ ^ 2 + 4 * χ₀ + 16)
    rwa [Real.sqrt_sq (by linarith : 0 ≤ χ₀ + 2)] at h1
  have hxPlus_gt : 1 < xPlus := by dsimp only [xPlus]; rw [one_lt_div (by positivity)]; linarith
  refine ⟨hxPlus_gt, fun x ↦ ?_⟩
  have hopt_s : optimalSensitivityX χ₀ = (χ₀ + 4 - s) / (2 * χ₀) := rfl
  dsimp only [xPlus]; rw [hopt_s]
  field_simp [(by positivity : 2 * χ₀ ≠ 0)]; linear_combination hs_sq

/-- For `0 < χ₀`, `optimalSensitivityX χ₀` lies strictly inside `(0, 1)`. -/
theorem optimalSensitivityX_mem_Ioo {χ₀ : ℝ} (hχ₀ : 0 < χ₀) :
    optimalSensitivityX χ₀ ∈ Set.Ioo 0 1 := by
  obtain ⟨hxPlus_gt, hfac⟩ := sensitivityQuad_factor hχ₀
  set xPlus : ℝ := (χ₀ + 4 + Real.sqrt (χ₀ ^ 2 + 4 * χ₀ + 16)) / (2 * χ₀)
  have hc0 : 0 < χ₀ * xPlus := mul_pos hχ₀ (zero_lt_one.trans hxPlus_gt)
  have hc1 : 0 < χ₀ * (xPlus - 1) := mul_pos hχ₀ (sub_pos.mpr hxPlus_gt)
  have hprod0 : (χ₀ * xPlus) * optimalSensitivityX χ₀ = 1 := by linear_combination -hfac 0
  have hprod1 : (χ₀ * (xPlus - 1)) * (1 - optimalSensitivityX χ₀) = 3 := by
    linear_combination hfac 1
  exact ⟨by nlinarith, by nlinarith⟩

/-- Optimal reference Rabi sum-square
`((χ₀ + 4 - √(χ₀ ^ 2 + 4 * χ₀ + 16)) / (χ₀ - 4 + √(χ₀ ^ 2 + 4 * χ₀ + 16))) * Γ ^ 2`. -/
noncomputable def optimalRabiSumSquare (χ₀ Γ : ℝ) : ℝ :=
  ((χ₀ + 4 - Real.sqrt (χ₀ ^ 2 + 4 * χ₀ + 16)) /
    (χ₀ - 4 + Real.sqrt (χ₀ ^ 2 + 4 * χ₀ + 16))) * Γ ^ 2
/-- Definitional unfolding of `optimalRabiSumSquare`. -/
theorem optimalRabiSumSquare_def (χ₀ Γ : ℝ) :
    optimalRabiSumSquare χ₀ Γ =
      ((χ₀ + 4 - Real.sqrt (χ₀ ^ 2 + 4 * χ₀ + 16)) /
        (χ₀ - 4 + Real.sqrt (χ₀ ^ 2 + 4 * χ₀ + 16))) * Γ ^ 2 := by rfl

/-- `optimalRabiSumSquare χ₀ Γ` equals `sumSquareOfX Γ (optimalSensitivityX χ₀)` for `0 < χ₀`. -/
theorem optimalRabiSumSquare_eq_sumSquareOfX {χ₀ : ℝ} (hχ₀ : 0 < χ₀) (Γ : ℝ) :
    optimalRabiSumSquare χ₀ Γ = sumSquareOfX Γ (optimalSensitivityX χ₀) := by
  have hx := optimalSensitivityX_mem_Ioo hχ₀
  set s : ℝ := Real.sqrt (χ₀ ^ 2 + 4 * χ₀ + 16)
  have h2χ₀ : 2 * χ₀ ≠ 0 := by positivity
  have hopt_s : optimalSensitivityX χ₀ = (χ₀ + 4 - s) / (2 * χ₀) := rfl
  have hsub : 1 - optimalSensitivityX χ₀ = (χ₀ - 4 + s) / (2 * χ₀) := by
    rw [hopt_s]; field_simp [h2χ₀]; ring
  have hden_pos : 0 < χ₀ - 4 + s := by
    have hmul : 2 * χ₀ * (1 - optimalSensitivityX χ₀) = χ₀ - 4 + s := by
      rw [hsub]; field_simp [h2χ₀]
    linarith [mul_pos (mul_pos zero_lt_two hχ₀) (sub_pos.mpr hx.2)]
  have horig : optimalRabiSumSquare χ₀ Γ = ((χ₀ + 4 - s) / (χ₀ - 4 + s)) * Γ ^ 2 := rfl
  rw [horig, sumSquareOfX_def, hsub, hopt_s]; field_simp [h2χ₀, hden_pos.ne']

/-- Strict positivity of `optimalRabiSumSquare χ₀ Γ` for `0 < χ₀` and `0 < Γ`. -/
theorem optimalRabiSumSquare_pos {χ₀ Γ : ℝ} (hχ₀ : 0 < χ₀) (hΓ : 0 < Γ) :
    0 < optimalRabiSumSquare χ₀ Γ := by
  rw [optimalRabiSumSquare_eq_sumSquareOfX hχ₀ Γ]
  exact sumSquareOfX_pos hΓ (optimalSensitivityX_mem_Ioo hχ₀)

private lemma strictMono_and_anti_auxSensitivityG {χ₀ Γ : ℝ} (hχ₀ : 0 < χ₀) (hΓ : 0 < Γ) :
    StrictMonoOn (auxSensitivityG χ₀ Γ) (Set.Icc 0 (optimalSensitivityX χ₀)) ∧
      StrictAntiOn (auxSensitivityG χ₀ Γ) (Set.Icc (optimalSensitivityX χ₀) 1) := by
  obtain ⟨hxPlus_gt, hfac⟩ := sensitivityQuad_factor hχ₀
  have hxStar := optimalSensitivityX_mem_Ioo hχ₀
  have hcont : Continuous (auxSensitivityG χ₀ Γ) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_auxSensitivityG χ₀ Γ x).continuousAt
  have hpref : ∀ x : ℝ, x < 1 → 0 < (1 / Γ ^ 6) * Real.exp (-χ₀ * x) * (1 - x) ^ 2 := fun x hx1 ↦
    mul_pos (mul_pos (one_div_pos.mpr (pow_pos hΓ 6)) (Real.exp_pos _))
      (pow_pos (sub_pos.mpr hx1) 2)
  refine ⟨strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun x hx ↦ ?_,
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun x hx ↦ ?_⟩
  · rw [interior_Icc] at hx; rw [(hasDerivAt_auxSensitivityG χ₀ Γ x).deriv, hfac x]
    have hx1 : x < 1 := hx.2.trans hxStar.2
    have hpos12 := mul_pos_of_neg_of_neg (sub_neg.mpr hx.2) (sub_neg.mpr (hx1.trans hxPlus_gt))
    exact mul_pos (hpref x hx1) (by linarith [mul_pos hχ₀ hpos12])
  · rw [interior_Icc] at hx; rw [(hasDerivAt_auxSensitivityG χ₀ Γ x).deriv, hfac x]
    have hq_neg := mul_neg_of_pos_of_neg (mul_pos hχ₀ (sub_pos.mpr hx.1))
      (sub_neg.mpr (hx.2.trans hxPlus_gt))
    exact mul_neg_of_pos_of_neg (hpref x hx.2) hq_neg

/-- Global maximization and unimodality of the normalized global gain `normalizedGlobalGainObj`:
for `0 < Iin`, `0 < χ₀`, `0 < Γ`, and `0 < ħ`, `normalizedGlobalGainObj Iin χ₀ Γ ħ` is strictly
increasing on `(0, optimalRabiSumSquare χ₀ Γ]`, strictly decreasing on
`[optimalRabiSumSquare χ₀ Γ, ∞)`, and uniquely maximized on `(0, ∞)` at
`optimalRabiSumSquare χ₀ Γ`. -/
theorem theorem2_optimalRabiSumSquare {Iin χ₀ Γ ħ : ℝ}
    (hIin : 0 < Iin) (hχ₀ : 0 < χ₀) (hΓ : 0 < Γ) (hħ : 0 < ħ) :
    StrictMonoOn (normalizedGlobalGainObj Iin χ₀ Γ ħ) (Set.Ioc 0 (optimalRabiSumSquare χ₀ Γ)) ∧
    StrictAntiOn (normalizedGlobalGainObj Iin χ₀ Γ ħ) (Set.Ici (optimalRabiSumSquare χ₀ Γ)) ∧
    IsMaxOn (normalizedGlobalGainObj Iin χ₀ Γ ħ) (Set.Ioi 0) (optimalRabiSumSquare χ₀ Γ) ∧
    ∀ A ∈ Set.Ioi 0, IsMaxOn (normalizedGlobalGainObj Iin χ₀ Γ ħ) (Set.Ioi 0) A →
      A = optimalRabiSumSquare χ₀ Γ := by
  set Astar : ℝ := optimalRabiSumSquare χ₀ Γ
  set xstar : ℝ := optimalSensitivityX χ₀
  have hxstar := optimalSensitivityX_mem_Ioo hχ₀
  have hAstar_pos : 0 < Astar := optimalRabiSumSquare_pos hχ₀ hΓ
  have hx_Astar : xOfSumSquare Γ Astar = xstar := by
    dsimp only [Astar, xstar]
    rw [optimalRabiSumSquare_eq_sumSquareOfX hχ₀ Γ, xOfSumSquare_sumSquareOfX hΓ hxstar.2]
  set C : ℝ := 4 * χ₀ ^ 2 * Γ ^ 4 * Iin / ħ ^ 2
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hobj_eq : ∀ {A : ℝ}, 0 ≤ A →
      normalizedGlobalGainObj Iin χ₀ Γ ħ A =
        C * auxSensitivityG χ₀ Γ (xOfSumSquare Γ A) := fun {A} hA ↦ by
    rw [normalizedGlobalGainObj_eq hIin χ₀ Γ ħ hA, auxSensitivityG_comp_xOfSumSquare hΓ χ₀ hA,
      mul_assoc]
  obtain ⟨hg_mono, hg_anti⟩ := strictMono_and_anti_auxSensitivityG hχ₀ hΓ
  have hx_mono := strictMonoOn_xOfSumSquare hΓ
  have hmono : StrictMonoOn (normalizedGlobalGainObj Iin χ₀ Γ ħ) (Set.Ioc 0 Astar) := by
    intro A₁ hA₁ A₂ hA₂ hlt
    have hx₁_mem : xOfSumSquare Γ A₁ ∈ Set.Icc 0 xstar :=
      ⟨(xOfSumSquare_mem_Ioo hΓ hA₁.1).1.le,
        hx_Astar ▸ hx_mono.monotoneOn hA₁.1.le hAstar_pos.le hA₁.2⟩
    have hx₂_mem : xOfSumSquare Γ A₂ ∈ Set.Icc 0 xstar :=
      ⟨(xOfSumSquare_mem_Ioo hΓ hA₂.1).1.le,
        hx_Astar ▸ hx_mono.monotoneOn hA₂.1.le hAstar_pos.le hA₂.2⟩
    rw [hobj_eq hA₁.1.le, hobj_eq hA₂.1.le]
    exact mul_lt_mul_of_pos_left (hg_mono hx₁_mem hx₂_mem (hx_mono hA₁.1.le hA₂.1.le hlt)) hC_pos
  have hanti : StrictAntiOn (normalizedGlobalGainObj Iin χ₀ Γ ħ) (Set.Ici Astar) := by
    intro A₁ hA₁ A₂ hA₂ hlt
    have hA₁_pos : 0 < A₁ := lt_of_lt_of_le hAstar_pos hA₁
    have hA₂_pos : 0 < A₂ := hA₁_pos.trans hlt
    have hx₁_mem : xOfSumSquare Γ A₁ ∈ Set.Icc xstar 1 :=
      ⟨hx_Astar ▸ hx_mono.monotoneOn hAstar_pos.le hA₁_pos.le hA₁,
        (xOfSumSquare_mem_Ioo hΓ hA₁_pos).2.le⟩
    have hx₂_mem : xOfSumSquare Γ A₂ ∈ Set.Icc xstar 1 :=
      ⟨hx_Astar ▸ hx_mono.monotoneOn hAstar_pos.le hA₂_pos.le hA₂,
        (xOfSumSquare_mem_Ioo hΓ hA₂_pos).2.le⟩
    rw [hobj_eq hA₁_pos.le, hobj_eq hA₂_pos.le]
    exact mul_lt_mul_of_pos_left
      (hg_anti hx₁_mem hx₂_mem (hx_mono hA₁_pos.le hA₂_pos.le hlt)) hC_pos
  have hmax : IsMaxOn (normalizedGlobalGainObj Iin χ₀ Γ ħ) (Set.Ioi 0) Astar := fun A hA ↦ by
    change normalizedGlobalGainObj Iin χ₀ Γ ħ A ≤ normalizedGlobalGainObj Iin χ₀ Γ ħ Astar
    rcases lt_trichotomy A Astar with hlt | rfl | hgt
    · exact (hmono ⟨hA, hlt.le⟩ ⟨hAstar_pos, le_rfl⟩ hlt).le
    · exact le_rfl
    · exact (hanti le_rfl hgt.le hgt).le
  refine ⟨hmono, hanti, hmax, fun A hA hA_max ↦ ?_⟩
  have hge : normalizedGlobalGainObj Iin χ₀ Γ ħ Astar ≤
      normalizedGlobalGainObj Iin χ₀ Γ ħ A := hA_max hAstar_pos
  rcases lt_trichotomy A Astar with hlt | heq | hgt
  · linarith [hmono ⟨hA, hlt.le⟩ ⟨hAstar_pos, le_rfl⟩ hlt]
  · exact heq
  · linarith [hanti le_rfl hgt.le hgt]

/-- Sensitivity-optimal effective Rabi frequency
`√((χ₀ + 4 - √(χ₀ ^ 2 + 4 * χ₀ + 16)) / (χ₀ - 4 + √(χ₀ ^ 2 + 4 * χ₀ + 16))) * Γ`. -/
noncomputable def optimalEffectiveRabiFreq (χ₀ Γ : ℝ) : ℝ :=
  Real.sqrt
      ((χ₀ + 4 - Real.sqrt (χ₀ ^ 2 + 4 * χ₀ + 16)) /
        (χ₀ - 4 + Real.sqrt (χ₀ ^ 2 + 4 * χ₀ + 16))) *
    Γ
/-- Definitional unfolding of `optimalEffectiveRabiFreq`. -/
theorem optimalEffectiveRabiFreq_def (χ₀ Γ : ℝ) :
    optimalEffectiveRabiFreq χ₀ Γ =
      Real.sqrt
          ((χ₀ + 4 - Real.sqrt (χ₀ ^ 2 + 4 * χ₀ + 16)) /
            (χ₀ - 4 + Real.sqrt (χ₀ ^ 2 + 4 * χ₀ + 16))) *
        Γ := by rfl

/-- Squaring `optimalEffectiveRabiFreq χ₀ Γ` recovers `optimalRabiSumSquare χ₀ Γ`. -/
theorem optimalEffectiveRabiFreq_sq (χ₀ Γ : ℝ) :
    optimalEffectiveRabiFreq χ₀ Γ ^ 2 = optimalRabiSumSquare χ₀ Γ := by
  set s : ℝ := Real.sqrt (χ₀ ^ 2 + 4 * χ₀ + 16)
  have hdisc : 0 ≤ χ₀ ^ 2 + 4 * χ₀ + 16 := by
    rw [show χ₀ ^ 2 + 4 * χ₀ + 16 = (χ₀ + 2) ^ 2 + 12 by ring]; positivity
  have hs_sq : s ^ 2 = χ₀ ^ 2 + 4 * χ₀ + 16 := Real.sq_sqrt hdisc
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have h2s_ge : χ₀ + 8 ≤ 2 * s := by
    by_cases hle : χ₀ + 8 ≤ 0
    · linarith
    · have h2s_sq : (χ₀ + 8) ^ 2 ≤ (2 * s) ^ 2 := by
        rw [mul_pow, hs_sq]; linarith [sq_nonneg χ₀]
      exact (sq_le_sq₀ (le_of_not_ge hle) (by positivity)).mp h2s_sq
  have hprod : 0 ≤ (χ₀ + 4 - s) * (χ₀ - 4 + s) := by
    have heq : (χ₀ + 4 - s) * (χ₀ - 4 + s) = 4 * (2 * s - (χ₀ + 8)) := by
      linear_combination -hs_sq
    rw [heq]; linarith
  have hratio : 0 ≤ (χ₀ + 4 - s) / (χ₀ - 4 + s) := by
    rcases lt_trichotomy (χ₀ - 4 + s) 0 with hb_neg | hb_zero | hb_pos
    · exact div_nonneg_of_nonpos (by nlinarith) hb_neg.le
    · rw [hb_zero, div_zero]
    · exact div_nonneg (by nlinarith) hb_pos.le
  rw [optimalEffectiveRabiFreq_def, mul_pow, Real.sq_sqrt hratio, optimalRabiSumSquare_def]

/-- Strict positivity of `optimalEffectiveRabiFreq χ₀ Γ` for `0 < χ₀` and `0 < Γ`. -/
theorem optimalEffectiveRabiFreq_pos {χ₀ Γ : ℝ} (hχ₀ : 0 < χ₀) (hΓ : 0 < Γ) :
    0 < optimalEffectiveRabiFreq χ₀ Γ := by
  by_contra hle; push Not at hle
  have hnn : 0 ≤ optimalEffectiveRabiFreq χ₀ Γ := by
    rw [optimalEffectiveRabiFreq_def]
    exact mul_nonneg (Real.sqrt_nonneg _) hΓ.le
  have h0 : optimalEffectiveRabiFreq χ₀ Γ = 0 := le_antisymm hle hnn
  have hsq := optimalEffectiveRabiFreq_sq χ₀ Γ
  rw [h0, zero_pow two_ne_zero] at hsq
  exact (optimalRabiSumSquare_pos hχ₀ hΓ).ne hsq

/-- Global maximization and unimodality directly in the effective Rabi frequency `Ωeff`: for
`0 < Iin`, `0 < χ₀`, `0 < Γ`, and `0 < ħ`, `Ωeff ↦ normalizedGlobalGainObj Iin χ₀ Γ ħ (Ωeff ^ 2)`
is strictly increasing on `(0, optimalEffectiveRabiFreq χ₀ Γ]`, strictly decreasing on
`[optimalEffectiveRabiFreq χ₀ Γ, ∞)`, and uniquely maximized on `(0, ∞)` at
`optimalEffectiveRabiFreq χ₀ Γ`. -/
theorem theorem2_optimalEffectiveRabiFreq {Iin χ₀ Γ ħ : ℝ}
    (hIin : 0 < Iin) (hχ₀ : 0 < χ₀) (hΓ : 0 < Γ) (hħ : 0 < ħ) :
    StrictMonoOn (fun Ωeff : ℝ ↦ normalizedGlobalGainObj Iin χ₀ Γ ħ (Ωeff ^ 2))
      (Set.Ioc 0 (optimalEffectiveRabiFreq χ₀ Γ)) ∧
    StrictAntiOn (fun Ωeff : ℝ ↦ normalizedGlobalGainObj Iin χ₀ Γ ħ (Ωeff ^ 2))
      (Set.Ici (optimalEffectiveRabiFreq χ₀ Γ)) ∧
    IsMaxOn (fun Ωeff : ℝ ↦ normalizedGlobalGainObj Iin χ₀ Γ ħ (Ωeff ^ 2))
      (Set.Ioi 0) (optimalEffectiveRabiFreq χ₀ Γ) ∧
    ∀ Ωeff ∈ Set.Ioi 0,
      IsMaxOn (fun w : ℝ ↦ normalizedGlobalGainObj Iin χ₀ Γ ħ (w ^ 2)) (Set.Ioi 0) Ωeff →
        Ωeff = optimalEffectiveRabiFreq χ₀ Γ := by
  obtain ⟨hmonoA, hantiA, hmaxA, huniqA⟩ := theorem2_optimalRabiSumSquare hIin hχ₀ hΓ hħ
  set Ωstar : ℝ := optimalEffectiveRabiFreq χ₀ Γ
  have hΩstar_pos : 0 < Ωstar := optimalEffectiveRabiFreq_pos hχ₀ hΓ
  have hΩstar_sq : Ωstar ^ 2 = optimalRabiSumSquare χ₀ Γ := optimalEffectiveRabiFreq_sq χ₀ Γ
  refine ⟨fun w₁ hw₁ w₂ hw₂ hlt ↦ ?_, fun w₁ hw₁ w₂ hw₂ hlt ↦ ?_, fun w hw ↦ ?_,
    fun w hw hw_max ↦ ?_⟩
  · have h1 : w₁ ^ 2 ∈ Set.Ioc 0 (optimalRabiSumSquare χ₀ Γ) :=
      ⟨sq_pos_of_pos hw₁.1, hΩstar_sq ▸ pow_le_pow_left₀ hw₁.1.le hw₁.2 2⟩
    have h2 : w₂ ^ 2 ∈ Set.Ioc 0 (optimalRabiSumSquare χ₀ Γ) :=
      ⟨sq_pos_of_pos hw₂.1, hΩstar_sq ▸ pow_le_pow_left₀ hw₂.1.le hw₂.2 2⟩
    exact hmonoA h1 h2 (pow_lt_pow_left₀ hlt hw₁.1.le two_ne_zero)
  · have hw₁_pos : 0 < w₁ := lt_of_lt_of_le hΩstar_pos hw₁
    have h1 : w₁ ^ 2 ∈ Set.Ici (optimalRabiSumSquare χ₀ Γ) :=
      hΩstar_sq ▸ pow_le_pow_left₀ hΩstar_pos.le hw₁ 2
    have h2 : w₂ ^ 2 ∈ Set.Ici (optimalRabiSumSquare χ₀ Γ) :=
      hΩstar_sq ▸ pow_le_pow_left₀ hΩstar_pos.le (hw₁.trans hlt.le) 2
    exact hantiA h1 h2 (pow_lt_pow_left₀ hlt hw₁_pos.le two_ne_zero)
  · change normalizedGlobalGainObj Iin χ₀ Γ ħ (w ^ 2) ≤
      normalizedGlobalGainObj Iin χ₀ Γ ħ (Ωstar ^ 2)
    rw [hΩstar_sq]
    exact hmaxA (sq_pos_of_pos hw)
  · have hw2_max : IsMaxOn (normalizedGlobalGainObj Iin χ₀ Γ ħ) (Set.Ioi 0) (w ^ 2) := by
      intro A hA
      have hsA : Real.sqrt A ∈ Set.Ioi 0 := Real.sqrt_pos.mpr hA
      have hle := hw_max hsA
      change normalizedGlobalGainObj Iin χ₀ Γ ħ (Real.sqrt A ^ 2) ≤
        normalizedGlobalGainObj Iin χ₀ Γ ħ (w ^ 2) at hle
      rwa [Real.sq_sqrt hA.le] at hle
    have heq : w ^ 2 = Ωstar ^ 2 :=
      (huniqA (w ^ 2) (sq_pos_of_pos hw) hw2_max).trans hΩstar_sq.symm
    exact (sq_eq_sq₀ hw.le hΩstar_pos.le).mp heq

/-- Direct-current photocurrent bias `dcBiasFromSumSquare Iin χ₀ Γ (optimalRabiSumSquare χ₀ Γ)` at
the sensitivity-optimal Rabi sum-square. -/
noncomputable def optimalDcBias (Iin χ₀ Γ : ℝ) : ℝ :=
  dcBiasFromSumSquare Iin χ₀ Γ (optimalRabiSumSquare χ₀ Γ)
/-- Definitional unfolding of `optimalDcBias`. -/
theorem optimalDcBias_def (Iin χ₀ Γ : ℝ) :
    optimalDcBias Iin χ₀ Γ = dcBiasFromSumSquare Iin χ₀ Γ (optimalRabiSumSquare χ₀ Γ) := by rfl

/-- Strict positivity of `optimalDcBias Iin χ₀ Γ` for `0 < Iin`. -/
theorem optimalDcBias_pos {Iin : ℝ} (hIin : 0 < Iin) (χ₀ Γ : ℝ) :
    0 < optimalDcBias Iin χ₀ Γ :=
  dcBiasFromSumSquare_pos hIin χ₀ Γ (optimalRabiSumSquare χ₀ Γ)

/-- Global atomic amplification gain `globalGain Iin χ₀ Γ ħ (optimalRabiSumSquare χ₀ Γ)` at the
sensitivity-optimal Rabi sum-square. -/
noncomputable def optimalGlobalGain (Iin χ₀ Γ ħ : ℝ) : ℝ :=
  globalGain Iin χ₀ Γ ħ (optimalRabiSumSquare χ₀ Γ)
/-- Definitional unfolding of `optimalGlobalGain`. -/
theorem optimalGlobalGain_def (Iin χ₀ Γ ħ : ℝ) :
    optimalGlobalGain Iin χ₀ Γ ħ = globalGain Iin χ₀ Γ ħ (optimalRabiSumSquare χ₀ Γ) := by rfl

/-- Strict positivity of `optimalGlobalGain Iin χ₀ Γ ħ` for positive physical parameters. -/
theorem optimalGlobalGain_pos {Iin χ₀ Γ ħ : ℝ}
    (hIin : 0 < Iin) (hχ₀ : 0 < χ₀) (hΓ : 0 < Γ) (hħ : 0 < ħ) :
    0 < optimalGlobalGain Iin χ₀ Γ ħ :=
  globalGain_pos hIin hχ₀ hΓ hħ (optimalRabiSumSquare_pos hχ₀ hΓ)

/-- Exact derivative of the half-exponent attenuation curve
`w ↦ exp (-(χ₀ * w ^ 2 / (2 * (w ^ 2 + Γ ^ 2))))` for `0 < Γ`. -/
theorem hasDerivAt_halfSqrtDcBiasExp (χ₀ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ) (Ωeff : ℝ) :
    HasDerivAt (fun w : ℝ ↦ Real.exp (-(χ₀ * w ^ 2 / (2 * (w ^ 2 + Γ ^ 2)))))
      (-(Real.exp (-(χ₀ * Ωeff ^ 2 / (2 * (Ωeff ^ 2 + Γ ^ 2)))) *
        (χ₀ * Γ ^ 2 * Ωeff / (Ωeff ^ 2 + Γ ^ 2) ^ 2))) Ωeff := by
  have hden : 2 * (Ωeff ^ 2 + Γ ^ 2) ≠ 0 := by positivity
  have hden0 : Ωeff ^ 2 + Γ ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun w : ℝ ↦ χ₀ * w ^ 2) (χ₀ * (2 * Ωeff)) Ωeff := by
    simpa using (hasDerivAt_pow 2 Ωeff).const_mul χ₀
  have hdenD : HasDerivAt (fun w : ℝ ↦ 2 * (w ^ 2 + Γ ^ 2)) (2 * (2 * Ωeff)) Ωeff := by
    simpa using ((hasDerivAt_pow 2 Ωeff).add_const (Γ ^ 2)).const_mul 2
  have hquot : HasDerivAt (fun w : ℝ ↦ -(χ₀ * w ^ 2 / (2 * (w ^ 2 + Γ ^ 2))))
      (-(χ₀ * Γ ^ 2 * Ωeff / (Ωeff ^ 2 + Γ ^ 2) ^ 2)) Ωeff := by
    refine (hnum.fun_div hdenD hden).fun_neg.congr_deriv ?_
    field_simp [hden, hden0]
    ring
  have hexp := (Real.hasDerivAt_exp _).comp Ωeff hquot
  exact hexp.congr_deriv (by ring)

private lemma exp_neg_div_eq_half_sq (χ₀ Γ w : ℝ) (hden : w ^ 2 + Γ ^ 2 ≠ 0) :
    Real.exp (-(χ₀ * w ^ 2 / (w ^ 2 + Γ ^ 2))) =
      (Real.exp (-(χ₀ * w ^ 2 / (2 * (w ^ 2 + Γ ^ 2))))) ^ 2 := by
  rw [← Real.exp_nat_mul]; congr 1; simp only [Nat.cast_ofNat]; field_simp [hden]

/-- Equivalence of `normalizedGlobalGainObj Iin χ₀ Γ ħ (Ωeff ^ 2)` with `(4 * Iin / ħ ^ 2)` times
the squared derivative of `w ↦ exp (-(χ₀ * w ^ 2 / (2 * (w ^ 2 + Γ ^ 2))))`. -/
theorem normalizedGlobalGainObj_eq_deriv_exp_sq {Iin : ℝ} (hIin : 0 < Iin) (χ₀ : ℝ)
    {Γ ħ : ℝ} (hΓ : 0 < Γ) (hħ : 0 < ħ) (Ωeff : ℝ) :
    normalizedGlobalGainObj Iin χ₀ Γ ħ (Ωeff ^ 2) =
      (4 * Iin / ħ ^ 2) *
        (deriv (fun w : ℝ ↦ Real.exp (-(χ₀ * w ^ 2 / (2 * (w ^ 2 + Γ ^ 2))))) Ωeff) ^ 2 := by
  rw [normalizedGlobalGainObj_eq hIin χ₀ Γ ħ (sq_nonneg Ωeff),
    (hasDerivAt_halfSqrtDcBiasExp χ₀ hΓ Ωeff).deriv]
  have hden : Ωeff ^ 2 + Γ ^ 2 ≠ 0 := by positivity
  rw [exp_neg_div_eq_half_sq χ₀ Γ Ωeff hden]
  field_simp [hħ.ne', hden]

/-- Steepest-slope identity: `normalizedGlobalGainObj Iin χ₀ Γ ħ (Ωeff ^ 2)` equals `(4 / ħ ^ 2)`
times the squared derivative of `w ↦ √(dcBiasFromSumSquare Iin χ₀ Γ (w ^ 2))`. -/
theorem normalizedGlobalGainObj_eq_deriv_sqrt_dcBias_sq {Iin : ℝ} (hIin : 0 < Iin) (χ₀ : ℝ)
    {Γ ħ : ℝ} (hΓ : 0 < Γ) (hħ : 0 < ħ) (Ωeff : ℝ) :
    normalizedGlobalGainObj Iin χ₀ Γ ħ (Ωeff ^ 2) =
      (4 / ħ ^ 2) *
        (deriv (fun w : ℝ ↦ Real.sqrt (dcBiasFromSumSquare Iin χ₀ Γ (w ^ 2))) Ωeff) ^ 2 := by
  have hsqrt_fun :
      (fun w : ℝ ↦ Real.sqrt (dcBiasFromSumSquare Iin χ₀ Γ (w ^ 2))) =
        fun w : ℝ ↦ Real.sqrt Iin * Real.exp (-(χ₀ * w ^ 2 / (2 * (w ^ 2 + Γ ^ 2)))) := by
    ext w
    rw [dcBiasFromSumSquare_def]
    have hdenw : w ^ 2 + Γ ^ 2 ≠ 0 := by positivity
    rw [exp_neg_div_eq_half_sq χ₀ Γ w hdenw, Real.sqrt_mul hIin.le,
      Real.sqrt_sq (Real.exp_pos _).le]
  have hd := ((hasDerivAt_halfSqrtDcBiasExp χ₀ hΓ Ωeff).const_mul (Real.sqrt Iin)).deriv
  rw [normalizedGlobalGainObj_eq_deriv_exp_sq hIin χ₀ hΓ hħ Ωeff, hsqrt_fun, hd,
    (hasDerivAt_halfSqrtDcBiasExp χ₀ hΓ Ωeff).deriv, mul_pow, Real.sq_sqrt hIin.le]
  ring

/-- Algebraic expansion of `rabiSumSquare` for reference fields `laserRabiFreq (μ n) ħ (Er n)` as
the dipole-weighted reference power sum `∑ n, (μ n ^ 2 / ħ ^ 2) * ‖Er n‖ ^ 2`. -/
theorem rabiSumSquare_laserRabiFreq {N : ℕ} (μ : Fin N → ℝ) (ħ : ℝ) (Er : Fin N → ℂ) :
    rabiSumSquare (fun n ↦ laserRabiFreq (μ n) ħ (Er n)) =
      ∑ n : Fin N, (μ n ^ 2 / ħ ^ 2) * ‖Er n‖ ^ 2 := by
  rw [rabiSumSquare_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [laserRabiFreq_def, mul_pow, div_pow]

/-- Nonnegativity of `laserRabiFreq (μ n) ħ (Er n)` and equivalence between achieving the optimal
Rabi sum-square `optimalRabiSumSquare χ₀ Γ` and satisfying the weighted reference-field power law
`∑ n, (μ n ^ 2 / ħ ^ 2) * ‖Er n‖ ^ 2 = optimalRabiSumSquare χ₀ Γ` when `0 ≤ μ n` and `0 < ħ`. -/
theorem weightedReferenceFieldPower_eq {N : ℕ} {μ : Fin N → ℝ} {ħ : ℝ}
    (hμ : ∀ n, 0 ≤ μ n) (hħ : 0 < ħ) (Er : Fin N → ℂ) (χ₀ Γ : ℝ) :
    (∀ n, 0 ≤ laserRabiFreq (μ n) ħ (Er n)) ∧
    (rabiSumSquare (fun n ↦ laserRabiFreq (μ n) ħ (Er n)) = optimalRabiSumSquare χ₀ Γ ↔
      ∑ n : Fin N, (μ n ^ 2 / ħ ^ 2) * ‖Er n‖ ^ 2 = optimalRabiSumSquare χ₀ Γ) := by
  refine ⟨fun n ↦ ?_, by rw [rabiSumSquare_laserRabiFreq]⟩
  rw [laserRabiFreq_def]
  exact mul_nonneg (div_nonneg (hμ n) hħ.le) (norm_nonneg (Er n))

/-- Equivalence between achieving `optimalEffectiveRabiFreq χ₀ Γ` and satisfying the weighted
reference-field power law `∑ n, (μ n ^ 2 / ħ ^ 2) * ‖Er n‖ ^ 2 = optimalEffectiveRabiFreq χ₀ Γ ^ 2`
for `0 ≤ Γ`. -/
theorem optimalEffectiveRabiFreq_sq_eq {N : ℕ} (μ : Fin N → ℝ) (ħ : ℝ) (Er : Fin N → ℂ)
    (χ₀ : ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    effectiveRabiFreq (fun n ↦ laserRabiFreq (μ n) ħ (Er n)) =
        optimalEffectiveRabiFreq χ₀ Γ ↔
      ∑ n : Fin N, (μ n ^ 2 / ħ ^ 2) * ‖Er n‖ ^ 2 = optimalEffectiveRabiFreq χ₀ Γ ^ 2 := by
  have hopt_nn : 0 ≤ optimalEffectiveRabiFreq χ₀ Γ := by
    rw [optimalEffectiveRabiFreq_def]
    exact mul_nonneg (Real.sqrt_nonneg _) hΓ
  rw [← rabiSumSquare_laserRabiFreq, ← effectiveRabiFreq_sq]
  exact (sq_eq_sq₀ (effectiveRabiFreq_nonneg _) hopt_nn).symm

/-! ### Section VI-A Chain-Rule Gain Factorization and Linear Contours -/

/-- Exact derivative of `dcBiasFromSumSquare Iin χ₀ Γ` with respect to the Rabi sum-square `A` for
`0 < Γ` and `0 ≤ A`. -/
theorem hasDerivAt_dcBiasFromSumSquare (Iin χ₀ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ) {A : ℝ} (hA : 0 ≤ A) :
    HasDerivAt (dcBiasFromSumSquare Iin χ₀ Γ)
      (-(dcBiasFromSumSquare Iin χ₀ Γ A * (χ₀ * Γ ^ 2 / (A + Γ ^ 2) ^ 2))) A := by
  have hden : A + Γ ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos hA (pow_pos hΓ 2)).ne'
  have hnum : HasDerivAt (fun u : ℝ ↦ χ₀ * u) χ₀ A := by
    simpa using (hasDerivAt_id A).const_mul χ₀
  have hdenD : HasDerivAt (fun u : ℝ ↦ u + Γ ^ 2) 1 A := (hasDerivAt_id A).add_const (Γ ^ 2)
  have hquot : HasDerivAt (fun u : ℝ ↦ -(χ₀ * u / (u + Γ ^ 2)))
      (-(χ₀ * Γ ^ 2 / (A + Γ ^ 2) ^ 2)) A := by
    refine (hnum.fun_div hdenD hden).fun_neg.congr_deriv ?_
    field_simp [hden]
    ring
  have hcomp := ((Real.hasDerivAt_exp _).comp A hquot).const_mul Iin
  exact hcomp.congr_deriv (by rw [dcBiasFromSumSquare_def]; ring)

/-- Exact coordinate derivative `2 * Ωr n` of `rabiSumSquare` along band `n`. -/
theorem hasDerivAt_rabiSumSquare_coord {N : ℕ} (Ωr : Fin N → ℝ) (n : Fin N) :
    HasDerivAt (fun x : ℝ ↦ rabiSumSquare (Function.update Ωr n x)) (2 * Ωr n) (Ωr n) := by
  have hsplit : (fun x : ℝ ↦ rabiSumSquare (Function.update Ωr n x)) =
      fun x : ℝ ↦ x ^ 2 + ∑ m ∈ Finset.univ.erase n, Ωr m ^ 2 := by
    ext x
    rw [rabiSumSquare_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ n), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun m hm ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  rw [hsplit]
  simpa using (hasDerivAt_pow 2 (Ωr n)).add_const (∑ m ∈ Finset.univ.erase n, Ωr m ^ 2)

/-- Chain-rule decomposition of `probeLaserPowerPartial Iin χ₀ Γ Ωr n` through the Rabi
sum-square coordinate `rabiSumSquare Ωr` for `0 < Γ`. -/
theorem probeLaserPowerPartial_eq_chainRule {N : ℕ} (Iin χ₀ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ)
    (Ωr : Fin N → ℝ) (n : Fin N) :
    probeLaserPowerPartial Iin χ₀ Γ Ωr n =
      deriv (dcBiasFromSumSquare Iin χ₀ Γ) (rabiSumSquare Ωr) *
        deriv (fun x : ℝ ↦ rabiSumSquare (Function.update Ωr n x)) (Ωr n) := by
  have hcomp : HasDerivAt (fun x : ℝ ↦ dcBiasCurrent Iin χ₀ Γ (Function.update Ωr n x))
      (-(dcBiasFromSumSquare Iin χ₀ Γ (rabiSumSquare Ωr) *
          (χ₀ * Γ ^ 2 / (rabiSumSquare Ωr + Γ ^ 2) ^ 2)) * (2 * Ωr n)) (Ωr n) := by
    have hfun : (fun x : ℝ ↦ dcBiasCurrent Iin χ₀ Γ (Function.update Ωr n x)) =
        fun x : ℝ ↦ dcBiasFromSumSquare Iin χ₀ Γ (rabiSumSquare (Function.update Ωr n x)) := by
      ext x; exact dcBiasCurrent_eq_dcBiasFromSumSquare Iin χ₀ Γ (Function.update Ωr n x)
    have houter : HasDerivAt (dcBiasFromSumSquare Iin χ₀ Γ)
        (-(dcBiasFromSumSquare Iin χ₀ Γ (rabiSumSquare Ωr) *
          (χ₀ * Γ ^ 2 / (rabiSumSquare Ωr + Γ ^ 2) ^ 2)))
        (rabiSumSquare (Function.update Ωr n (Ωr n))) := by
      rw [Function.update_eq_self]
      exact hasDerivAt_dcBiasFromSumSquare Iin χ₀ hΓ (rabiSumSquare_nonneg Ωr)
    have hcomp' := houter.comp (Ωr n) (hasDerivAt_rabiSumSquare_coord Ωr n)
    rw [hfun]
    exact hcomp'
  have hdirect : HasDerivAt (fun x : ℝ ↦ dcBiasCurrent Iin χ₀ Γ (Function.update Ωr n x))
      (probeLaserPowerPartial Iin χ₀ Γ Ωr n) (Ωr n) := by
    have hfun : (fun x : ℝ ↦ dcBiasCurrent Iin χ₀ Γ (Function.update Ωr n x)) =
        fun x : ℝ ↦ probeLaserPower Iin χ₀ Γ (Function.update Ωr n x) := by
      ext x; rw [dcBiasCurrent_def, dcBiasPower_def]
    rw [hfun]
    exact hasDerivAt_probeLaserPower_coord Iin χ₀ hΓ Ωr n
  have heq : probeLaserPowerPartial Iin χ₀ Γ Ωr n =
      -(dcBiasFromSumSquare Iin χ₀ Γ (rabiSumSquare Ωr) *
          (χ₀ * Γ ^ 2 / (rabiSumSquare Ωr + Γ ^ 2) ^ 2)) * (2 * Ωr n) :=
    hdirect.unique hcomp
  rw [heq, (hasDerivAt_dcBiasFromSumSquare Iin χ₀ hΓ (rabiSumSquare_nonneg Ωr)).deriv,
    (hasDerivAt_rabiSumSquare_coord Ωr n).deriv]

/-- Chain-rule factorization of the squared partial derivative
`probeLaserPowerPartial Iin χ₀ Γ Ωr n ^ 2` into the effective-Rabi derivative squared times
`rabiAttention Ωr n` for `0 < Γ` and `rabiSumSquare Ωr ≠ 0`. -/
theorem probeLaserPowerPartial_sq_eq_deriv_sumSq_mul_attention {N : ℕ} (Iin χ₀ : ℝ) {Γ : ℝ}
    (hΓ : 0 < Γ) {Ωr : Fin N → ℝ} (hA : rabiSumSquare Ωr ≠ 0) (n : Fin N) :
    probeLaserPowerPartial Iin χ₀ Γ Ωr n ^ 2 =
      (2 * deriv (dcBiasFromSumSquare Iin χ₀ Γ) (rabiSumSquare Ωr) * effectiveRabiFreq Ωr) ^ 2 *
        rabiAttention Ωr n := by
  rw [probeLaserPowerPartial_eq_chainRule Iin χ₀ hΓ Ωr n,
    (hasDerivAt_rabiSumSquare_coord Ωr n).deriv, mul_pow, mul_pow, mul_pow,
    effectiveRabiFreq_sq, rabiAttention_apply]
  field_simp [hA]

/-- Squared band gain proportionality to `rabiAttention Ωr n` via the chain rule in
`rabiSumSquare Ωr` for `0 < Γ` and `rabiSumSquare Ωr ≠ 0`. -/
theorem bandGain_sq_eq_deriv_sumSq_mul_attention {N : ℕ} (Iin χ₀ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ)
    (ħ : ℝ) (μ : Fin N → ℝ) {Ωr : Fin N → ℝ} (hA : rabiSumSquare Ωr ≠ 0) (n : Fin N) :
    bandGain Iin χ₀ Γ ħ μ Ωr n ^ 2 =
      (μ n / ħ) ^ 2 *
        (2 * deriv (dcBiasFromSumSquare Iin χ₀ Γ) (rabiSumSquare Ωr) * effectiveRabiFreq Ωr) ^ 2 *
        rabiAttention Ωr n := by
  have hbg : bandGain Iin χ₀ Γ ħ μ Ωr n =
      -probeLaserPowerPartial Iin χ₀ Γ Ωr n * (μ n / ħ) := by
    rw [bandGain_def, probeLaserPowerPartial_def]; ring
  rw [hbg, mul_pow, neg_sq, probeLaserPowerPartial_sq_eq_deriv_sumSq_mul_attention Iin χ₀ hΓ hA n]
  ring

/-- Linear contour invariance of `dcBiasCurrent`: if `∀ n, Ωr n ^ 2 = c n * Pr n` and
`∑ n, c n * Pr n = W`, then `dcBiasCurrent Iin χ₀ Γ Ωr = dcBiasFromSumSquare Iin χ₀ Γ W`. -/
theorem dcBiasCurrent_contour_const_of_weighted_power_eq {N : ℕ} (Iin χ₀ Γ : ℝ)
    {Ωr c Pr : Fin N → ℝ} {W : ℝ} (hpow : ∀ n, Ωr n ^ 2 = c n * Pr n)
    (hW : ∑ n : Fin N, c n * Pr n = W) :
    dcBiasCurrent Iin χ₀ Γ Ωr = dcBiasFromSumSquare Iin χ₀ Γ W := by
  rw [dcBiasCurrent_eq_dcBiasFromSumSquare, rabiSumSquare_def]
  simp_rw [hpow, hW]

end Papers.arxiv_2505_24168

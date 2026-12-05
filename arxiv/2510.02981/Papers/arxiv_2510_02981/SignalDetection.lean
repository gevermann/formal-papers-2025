module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxin Li, Guangyue Lu, Yinghui Ye, Zehui
   Xiong, Liqin Shi, "Symbol Timing Synchronization and Signal Detection for Ambient Backscatter
   Communication", arXiv:2510.02981 (v1), https://arxiv.org/abs/2510.02981. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Gamma.PDF
public import TauCeti.Probability.Distributions.Gamma.Sum

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# STO Compensation, Energy Statistic, and Detection Thresholds in AmBC

This module formalizes the symbol-timing-offset (STO) compensation rule, energy detection (ED)
test statistic, exact Gamma and two-Gamma convolution laws, and both the Gaussian-approximation
and exact maximum-likelihood Gamma detection thresholds from
*Symbol Timing Synchronization and Signal Detection for Ambient Backscatter Communication*
(`arXiv:2510.02981v1`), under standard Lean axioms.

## Main declarations

* `edWindowIndex`, `edSymbolOfSample`, `signalWindow`, `stoShiftedStream` — integer-indexed
  received-signal streams shifted by STO $\tau \in \mathbb{Z}$, with window-partition lemmas.
* `stoCompensate`, `stoCompensatePrinted` — STO compensation $y^{\mathrm{comp}}(n) =
  y^{\mathrm{STO}}(n - \hat{\tau})$ recovering the ideal stream when $\hat{\tau} = \tau$, paired
  with the literal printed sign $y^{\mathrm{STO}}(n + \hat{\tau})$ and counterexample witness.
* `energyStatistic`, `hasLaw_energyStatistic_gammaMeasure`, `integral_energyStatistic_eq`,
  `variance_energyStatistic_eq` — test statistic $\Gamma = \sum_{n=1}^N |y(n)|^2$, exact
  $\mathrm{Gamma}(N, P_b^{-1})$ law, mean $N P_b$, and variance $N P_b^2$.
* `mixedEnergyLaw`, `hasLaw_energyStatistic_mismatched` — two-Gamma convolution law
  $\mathrm{Gamma}(N - m, P_{\mathrm{curr}}^{-1}) * \mathrm{Gamma}(m, P_{\mathrm{adj}}^{-1})$.
* `edThreshold`, `edOptimalThreshold` — Gaussian-approximation and exact ML Gamma thresholds,
  symmetry, positivity, mean-separation bounds, quadratic/Gamma equal-density characterizations,
  and punctured diagonal limit at $P_0 = P_1$.

## Source correspondence (`arXiv:2510.02981v1`)

* **Section II-A & Fig. 2**: `stoShiftedStream`, `edWindowIndex`,
  `symbolIndex_stoShiftedStream_neg`, `symbolIndex_stoShiftedStream_nonneg`.
* **Section III-C, Eq. (15)**: `stoCompensate`, `stoCompensatePrinted`,
  `stoCompensate_stoShiftedStream`, `stoCompensate_exact`,
  `stoCompensatePrinted_doubles_offset_counterexample`.
* **Section III-C, test statistic & Eq. (16)**: `energyStatistic`,
  `hasLaw_energyStatistic_gammaMeasure`, `edThreshold`, `edOptimalThreshold`,
  `edThreshold_iff_gaussianEqualDensity`, `tendsto_edThreshold_diag`,
  `edThreshold_self_discrepancy`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped MeasureTheory Topology

namespace Papers.arxiv_2510_02981

/-! ### Private analytic and measure-theoretic helpers -/

private lemma log_div_sub_pos {P₀ P₁ : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hne : P₀ ≠ P₁) :
    0 < Real.log (P₁ / P₀) / (P₁ - P₀) := by
  rcases hne.lt_or_gt with hlt | hgt
  · exact div_pos (Real.log_pos ((one_lt_div hP₀).2 hlt)) (sub_pos.2 hlt)
  · exact div_pos_of_neg_of_neg (Real.log_neg (div_pos hP₁ hP₀) ((div_lt_one hP₀).2 hgt))
      (sub_neg.2 hgt)

private lemma log_div_lt_sub_div {x : ℝ} (hx1 : 1 < x) : Real.log x < (x ^ 2 - 1) / (2 * x) := by
  let f : ℝ → ℝ := fun t ↦ (t ^ 2 - 1) / (2 * t) - Real.log t
  have hcont : ContinuousOn f (Icc 1 x) := fun t ht ↦ by
    have ht0 : t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht.1).ne'
    exact ((((continuousAt_id.pow 2).sub continuousAt_const).div
      (continuousAt_const.mul continuousAt_id) (mul_ne_zero two_ne_zero ht0)).sub
      (Real.continuousAt_log ht0)).continuousWithinAt
  have hderiv : ∀ t ∈ Ioo 1 x, HasDerivAt f ((t - 1) ^ 2 / (2 * t ^ 2)) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht.1.le).ne'
    have hd1 := ((hasDerivAt_pow 2 t).sub_const 1).div ((hasDerivAt_id' t).const_mul 2)
      (mul_ne_zero two_ne_zero ht0)
    refine (hd1.sub (Real.hasDerivAt_log ht0)).congr_deriv ?_; field_simp; ring
  obtain ⟨c, hc, hce⟩ :=
    exists_hasDerivAt_eq_slope f (f' := fun t ↦ (t - 1) ^ 2 / (2 * t ^ 2)) hx1 hcont hderiv
  have hc0 : 0 < c := lt_trans zero_lt_one hc.1
  have hpos : 0 < (c - 1) ^ 2 / (2 * c ^ 2) :=
    div_pos (sq_pos_of_pos (sub_pos.2 hc.1)) (by positivity)
  rw [hce, div_pos_iff_of_pos_right (sub_pos.2 hx1)] at hpos
  have hf1 : f 1 = 0 := by norm_num [f]
  linarith

private lemma two_mul_sub_div_add_lt_log {x : ℝ} (hx1 : 1 < x) :
    2 * (x - 1) / (x + 1) < Real.log x := by
  let f : ℝ → ℝ := fun t ↦ Real.log t - 2 * (t - 1) / (t + 1)
  have hcont : ContinuousOn f (Icc 1 x) := fun t ht ↦ by
    have ht0 : t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht.1).ne'
    have ht1 : t + 1 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (lt_of_lt_of_le zero_lt_one ht.1) zero_le_one).ne'
    exact ((Real.continuousAt_log ht0).sub ((continuousAt_const.mul
      (continuousAt_id.sub continuousAt_const)).div (continuousAt_id.add continuousAt_const)
      ht1)).continuousWithinAt
  have hderiv : ∀ t ∈ Ioo 1 x, HasDerivAt f ((t - 1) ^ 2 / (t * (t + 1) ^ 2)) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht.1.le).ne'
    have ht1 : t + 1 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (lt_of_lt_of_le zero_lt_one ht.1.le) zero_le_one).ne'
    have hd2 := (((hasDerivAt_id' t).sub_const 1).const_mul 2).div
      ((hasDerivAt_id' t).add_const 1) ht1
    refine ((Real.hasDerivAt_log ht0).sub hd2).congr_deriv ?_; field_simp; ring
  obtain ⟨c, hc, hce⟩ :=
    exists_hasDerivAt_eq_slope f (f' := fun t ↦ (t - 1) ^ 2 / (t * (t + 1) ^ 2)) hx1 hcont hderiv
  have hc0 : 0 < c := lt_trans zero_lt_one hc.1
  have hpos : 0 < (c - 1) ^ 2 / (c * (c + 1) ^ 2) :=
    div_pos (sq_pos_of_pos (sub_pos.2 hc.1)) (by positivity)
  rw [hce, div_pos_iff_of_pos_right (sub_pos.2 hx1)] at hpos
  have hf1 : f 1 = 0 := by norm_num [f]
  linarith

private lemma gammaPDFReal_eq_mul_exp {N : ℕ} {P γ : ℝ} (hP : 0 < P) (hγ : 0 < γ) :
    gammaPDFReal (N : ℝ) P⁻¹ γ = (γ ^ ((N : ℝ) - 1) / Real.Gamma (N : ℝ)) *
      Real.exp (-((N : ℝ) * Real.log P) - γ / P) := by
  have hpow : P⁻¹ ^ (N : ℝ) = Real.exp (-((N : ℝ) * Real.log P)) := by
    rw [Real.rpow_def_of_pos (inv_pos.2 hP), Real.log_inv]; ring_nf
  have hcomb : Real.exp (-((N : ℝ) * Real.log P) - γ / P) =
      Real.exp (-((N : ℝ) * Real.log P)) * Real.exp (-(P⁻¹ * γ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hγ.le, hcomb, ← hpow]; ring

private lemma gamma_conv_moments {a b r₁ r₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    let μ := gammaMeasure a r₁ ∗ gammaMeasure b r₂
    ∫ x, x ∂μ = a / r₁ + b / r₂ ∧ Var[id; μ] = a / r₁ ^ 2 + b / r₂ ^ 2 ∧ MemLp id 2 μ := by
  intro μ
  let μ₁ := gammaMeasure a r₁; let μ₂ := gammaMeasure b r₂
  let _ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_gammaMeasure ha hr₁
  let _ : IsProbabilityMeasure μ₂ := isProbabilityMeasure_gammaMeasure hb hr₂
  have hfst : HasLaw Prod.fst μ₁ (μ₁.prod μ₂) := measurePreserving_fst.hasLaw
  have hsnd : HasLaw Prod.snd μ₂ (μ₁.prod μ₂) := measurePreserving_snd.hasLaw
  have hindep := indepFun_prod (μ := μ₁) (ν := μ₂) measurable_id measurable_id
  have hsum := hindep.hasLaw_fun_add hfst hsnd
  have hmem₁ := hfst.memLp (TauCeti.Probability.memLp_id_gammaMeasure ha hr₁)
  have hmem₂ := hsnd.memLp (TauCeti.Probability.memLp_id_gammaMeasure hb hr₂)
  have hpi : (fun z : ℝ × ℝ ↦ z.1 + z.2) = Prod.fst + Prod.snd := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsum.integral_eq,
      integral_add (hmem₁.integrable one_le_two) (hmem₂.integrable one_le_two), hfst.integral_eq,
      hsnd.integral_eq, TauCeti.Probability.integral_id_gammaMeasure ha hr₁,
      TauCeti.Probability.integral_id_gammaMeasure hb hr₂]
  · rw [← hsum.variance_eq, hpi, hindep.variance_add hmem₁ hmem₂, hfst.variance_eq,
      hsnd.variance_eq, TauCeti.Probability.variance_id_gammaMeasure ha hr₁,
      TauCeti.Probability.variance_id_gammaMeasure hb hr₂]
  · dsimp only [μ]; rw [← hsum.map_eq]
    exact (memLp_map_measure_iff (by fun_prop) hsum.aemeasurable).2 (hmem₁.add hmem₂)

/-! ### STO Compensation and Sampling Window Geometry -/

/-- Physical sample index `k * N + n + 1` for the `n`-th sample of symbol `k`. -/
def edWindowIndex (N : ℕ) (k : ℤ) (n : Fin N) : ℤ := k * (N : ℤ) + (n.1 : ℤ) + 1
/-- Definitional unfolding of `edWindowIndex`. -/
theorem edWindowIndex_def (N : ℕ) (k : ℤ) (n : Fin N) :
    edWindowIndex N k n = k * (N : ℤ) + (n.1 : ℤ) + 1 := rfl

/-- Symbol index `⌊(m - 1) / N⌋` occupying physical sample position `m : ℤ`. -/
def edSymbolOfSample (N : ℕ) (m : ℤ) : ℤ := (m - 1) / (N : ℤ)
/-- Definitional unfolding of `edSymbolOfSample`. -/
theorem edSymbolOfSample_def (N : ℕ) (m : ℤ) :
    edSymbolOfSample N m = (m - 1) / (N : ℤ) := rfl

/-- Every index `edWindowIndex N k n` belongs to symbol `k` when `0 < N`. -/
@[simp] theorem edSymbolOfSample_edWindowIndex {N : ℕ} (hN : 0 < N) (k : ℤ) (n : Fin N) :
    edSymbolOfSample N (edWindowIndex N k n) = k := by
  have hN0 : (0 : ℤ) < N := Int.natCast_pos.mpr hN
  rw [edSymbolOfSample_def, edWindowIndex_def,
    show k * (N : ℤ) + (n.1 : ℤ) + 1 - 1 = (n.1 : ℤ) + (N : ℤ) * k by ring,
    Int.add_mul_ediv_left _ _ hN0.ne',
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg n.1) (Int.ofNat_lt.mpr n.2), zero_add]

/-- Extracts the `N`-sample window for symbol `k` from a `ℤ`-indexed signal stream. -/
def signalWindow {N : ℕ} (y : ℤ → ℂ) (k : ℤ) (n : Fin N) : ℂ := y (edWindowIndex N k n)
/-- Definitional unfolding of `signalWindow`. -/
theorem signalWindow_def {N : ℕ} (y : ℤ → ℂ) (k : ℤ) :
    signalWindow y k = fun n ↦ y (edWindowIndex N k n) := rfl
@[simp, grind =] theorem signalWindow_apply {N : ℕ} (y : ℤ → ℂ) (k : ℤ) (n : Fin N) :
    signalWindow y k n = y (edWindowIndex N k n) := rfl

/-- Ideal received stream shifted by STO `τ : ℤ` (`y^{STO}(n) = y^{ideal}(n + τ)`). -/
def stoShiftedStream (yIdeal : ℤ → ℂ) (τ : ℤ) (n : ℤ) : ℂ := yIdeal (n + τ)
/-- Definitional unfolding of `stoShiftedStream`. -/
theorem stoShiftedStream_def (yIdeal : ℤ → ℂ) (τ : ℤ) :
    stoShiftedStream yIdeal τ = fun n ↦ yIdeal (n + τ) := rfl
@[simp, grind =] theorem stoShiftedStream_apply (yIdeal : ℤ → ℂ) (τ n : ℤ) :
    stoShiftedStream yIdeal τ n = yIdeal (n + τ) := rfl

@[simp] theorem stoShiftedStream_zero (yIdeal : ℤ → ℂ) : stoShiftedStream yIdeal 0 = yIdeal := by
  ext n; simp

/-- Under sampling advance `-(N : ℤ) ≤ τ < 0`, the first `-τ` samples fall inside `k - 1`. -/
theorem symbolIndex_stoShiftedStream_neg {N : ℕ} (hN : 0 < N) {τ : ℤ}
    (hτ_lo : -(N : ℤ) ≤ τ) (hτ_hi : τ < 0) (k : ℤ) (n : Fin N) :
    edSymbolOfSample N (edWindowIndex N k n + τ) = if (n.1 : ℤ) < -τ then k - 1 else k := by
  have hN0 : (0 : ℤ) < N := Int.natCast_pos.mpr hN
  rw [edSymbolOfSample_def, edWindowIndex_def]
  split_ifs with h
  · rw [show k * (N : ℤ) + (n.1 : ℤ) + 1 + τ - 1 =
      ((N : ℤ) + (n.1 : ℤ) + τ) + (N : ℤ) * (k - 1) by ring, Int.add_mul_ediv_left _ _ hN0.ne',
      Int.ediv_eq_zero_of_lt (by linarith [Int.natCast_nonneg n.1]) (by linarith), zero_add]
  · push Not at h
    rw [show k * (N : ℤ) + (n.1 : ℤ) + 1 + τ - 1 = ((n.1 : ℤ) + τ) + (N : ℤ) * k by ring,
      Int.add_mul_ediv_left _ _ hN0.ne',
      Int.ediv_eq_zero_of_lt (by linarith) (by linarith [Int.ofNat_lt.mpr n.2]), zero_add]

/-- Under sampling delay `0 ≤ τ ≤ N`, the first `N - τ` samples fall inside `k`, rest `k + 1`. -/
theorem symbolIndex_stoShiftedStream_nonneg {N : ℕ} (hN : 0 < N) {τ : ℤ}
    (hτ_lo : 0 ≤ τ) (hτ_hi : τ ≤ (N : ℤ)) (k : ℤ) (n : Fin N) :
    edSymbolOfSample N (edWindowIndex N k n + τ) =
      if (n.1 : ℤ) < (N : ℤ) - τ then k else k + 1 := by
  have hN0 : (0 : ℤ) < N := Int.natCast_pos.mpr hN
  rw [edSymbolOfSample_def, edWindowIndex_def]
  split_ifs with h
  · rw [show k * (N : ℤ) + (n.1 : ℤ) + 1 + τ - 1 = ((n.1 : ℤ) + τ) + (N : ℤ) * k by ring,
      Int.add_mul_ediv_left _ _ hN0.ne',
      Int.ediv_eq_zero_of_lt (by linarith [Int.natCast_nonneg n.1]) (by linarith), zero_add]
  · push Not at h
    rw [show k * (N : ℤ) + (n.1 : ℤ) + 1 + τ - 1 =
      ((n.1 : ℤ) + τ - (N : ℤ)) + (N : ℤ) * (k + 1) by ring, Int.add_mul_ediv_left _ _ hN0.ne',
      Int.ediv_eq_zero_of_lt (by linarith) (by linarith [Int.ofNat_lt.mpr n.2]), zero_add]

/-- STO compensation subtracting the estimated offset `τHat`, matching `ε = τ - τHat`. -/
def stoCompensate (ySTO : ℤ → ℂ) (τHat : ℤ) (n : ℤ) : ℂ := ySTO (n - τHat)
/-- Definitional unfolding of `stoCompensate`. -/
theorem stoCompensate_def (ySTO : ℤ → ℂ) (τHat : ℤ) :
    stoCompensate ySTO τHat = fun n ↦ ySTO (n - τHat) := rfl
@[simp, grind =] theorem stoCompensate_apply (ySTO : ℤ → ℂ) (τHat n : ℤ) :
    stoCompensate ySTO τHat n = ySTO (n - τHat) := rfl

/-- Literal printed STO compensation formula shifting by `+ τHat`. -/
def stoCompensatePrinted (ySTO : ℤ → ℂ) (τHat : ℤ) (n : ℤ) : ℂ := ySTO (n + τHat)
/-- Definitional unfolding of `stoCompensatePrinted`. -/
theorem stoCompensatePrinted_def (ySTO : ℤ → ℂ) (τHat : ℤ) :
    stoCompensatePrinted ySTO τHat = fun n ↦ ySTO (n + τHat) := rfl
@[simp, grind =] theorem stoCompensatePrinted_apply (ySTO : ℤ → ℂ) (τHat n : ℤ) :
    stoCompensatePrinted ySTO τHat n = ySTO (n + τHat) := rfl

/-- `stoCompensate` coincides with `stoCompensatePrinted` at `-τHat`. -/
theorem stoCompensate_eq_stoCompensatePrinted_neg (ySTO : ℤ → ℂ) (τHat : ℤ) :
    stoCompensate ySTO τHat = stoCompensatePrinted ySTO (-τHat) := by
  ext n; simp [sub_eq_add_neg]

/-- Compensating an STO-shifted stream leaves residual timing offset `ε = τ - τHat`. -/
@[simp] theorem stoCompensate_stoShiftedStream (yIdeal : ℤ → ℂ) (τ τHat : ℤ) :
    stoCompensate (stoShiftedStream yIdeal τ) τHat = stoShiftedStream yIdeal (τ - τHat) := by
  ext n; simp only [stoCompensate_apply, stoShiftedStream_apply]; congr 1; ring

/-- Exact STO estimation (`τHat = τ`) recovers the ideal signal stream identically. -/
theorem stoCompensate_exact (yIdeal : ℤ → ℂ) (τ : ℤ) :
    stoCompensate (stoShiftedStream yIdeal τ) τ = yIdeal := by simp

/-- Applying `stoCompensatePrinted` to `stoShiftedStream yIdeal τ` yields offset `τ + τHat`. -/
theorem stoCompensatePrinted_stoShiftedStream (yIdeal : ℤ → ℂ) (τ τHat : ℤ) :
    stoCompensatePrinted (stoShiftedStream yIdeal τ) τHat =
      stoShiftedStream yIdeal (τ + τHat) := by
  ext n; simp only [stoCompensatePrinted_apply, stoShiftedStream_apply]; congr 1; ring

/-- Source discrepancy witness: exact estimation `τHat = τ ≠ 0` (`2 * |τ| ≤ N`) recovers the ideal
window under `stoCompensate` while `stoCompensatePrinted` suffers adjacent-symbol interference. -/
theorem stoCompensatePrinted_doubles_offset_counterexample {N : ℕ} (hN : 0 < N) {τ : ℤ}
    (hτ_ne : τ ≠ 0) (hτ_bd : 2 * τ.natAbs ≤ N) :
    let h : ℂ := 1; let ζ : ℂ := 1; let g : ℂ := 1
    let B : ℤ → Bool := fun k ↦ decide (k ≠ 0)
    let yIdeal : ℤ → ℂ := fun m ↦ h + ζ * g * (if B (edSymbolOfSample N m) then 1 else 0)
    let ySTO : ℤ → ℂ := stoShiftedStream yIdeal τ
    signalWindow (N := N) (stoCompensate ySTO τ) 0 = signalWindow (N := N) yIdeal 0 ∧
      ∃ n : Fin N, signalWindow (N := N) (stoCompensatePrinted ySTO τ) 0 n ≠
        signalWindow (N := N) yIdeal 0 n := by
  intro h ζ g B yIdeal ySTO; refine ⟨by simp [ySTO], ?_⟩
  rcases lt_or_gt_of_ne hτ_ne with hτ_neg | hτ_pos
  · refine ⟨⟨0, hN⟩, ?_⟩
    have hlt_neg : -(N : ℤ) ≤ 2 * τ := by
      have : (τ.natAbs : ℤ) = -τ := Int.ofNat_natAbs_of_nonpos hτ_neg.le; omega
    have hsym := symbolIndex_stoShiftedStream_neg hN hlt_neg (by omega) 0 ⟨0, hN⟩
    have hidx : edSymbolOfSample N (edWindowIndex N 0 ⟨0, hN⟩ + 2 * τ) = -1 := by
      rw [ite_eq_left (by omega : ((0 : ℕ) : ℤ) < -(2 * τ))] at hsym; linarith [hsym]
    simp only [signalWindow_apply, stoCompensatePrinted_apply, ySTO, stoShiftedStream_apply,
      add_assoc, ← two_mul, yIdeal, hidx, edSymbolOfSample_edWindowIndex hN 0 ⟨0, hN⟩]
    norm_num [B, h, ζ, g]
  · have hm_lt : N - 1 < N := Nat.sub_lt hN zero_lt_one; refine ⟨⟨N - 1, hm_lt⟩, ?_⟩
    have h2τ_le : 2 * τ ≤ (N : ℤ) := by
      have : (τ.natAbs : ℤ) = τ := Int.natAbs_of_nonneg hτ_pos.le; omega
    have hsym := symbolIndex_stoShiftedStream_nonneg hN (by omega) h2τ_le 0 ⟨N - 1, hm_lt⟩
    have hidx : edSymbolOfSample N (edWindowIndex N 0 ⟨N - 1, hm_lt⟩ + 2 * τ) = 1 := by
      rw [ite_eq_right (by omega : ¬(((N - 1 : ℕ) : ℤ) < (N : ℤ) - 2 * τ))] at hsym
      linarith [hsym]
    simp only [signalWindow_apply, stoCompensatePrinted_apply, ySTO, stoShiftedStream_apply,
      add_assoc, ← two_mul, yIdeal, hidx, edSymbolOfSample_edWindowIndex hN 0 ⟨N - 1, hm_lt⟩]
    norm_num [B, h, ζ, g]

/-! ### Energy Detection Statistic and Exact Gamma / Convolution Laws -/

/-- The energy detection test statistic `Γ = ∑_{n : Fin N} ‖y n‖ ^ 2`. -/
def energyStatistic {N : ℕ} (y : Fin N → ℂ) : ℝ := ∑ n : Fin N, ‖y n‖ ^ 2
/-- Definitional unfolding of `energyStatistic`. -/
@[simp, grind =] theorem energyStatistic_def {N : ℕ} (y : Fin N → ℂ) :
    energyStatistic y = ∑ n : Fin N, ‖y n‖ ^ 2 := rfl

/-- Nonnegativity of `energyStatistic`. -/
theorem energyStatistic_nonneg {N : ℕ} (y : Fin N → ℂ) : 0 ≤ energyStatistic y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Measurability of `energyStatistic`. -/
@[fun_prop] theorem measurable_energyStatistic {N : ℕ} :
    Measurable (energyStatistic (N := N)) := by unfold energyStatistic; fun_prop

/-- Exact STO compensation recovers the ideal window's energy statistic identically. -/
theorem energyStatistic_stoCompensate_exact {N : ℕ} (yIdeal : ℤ → ℂ) (τ k : ℤ) :
    energyStatistic (signalWindow (stoCompensate (stoShiftedStream yIdeal τ) τ) k : Fin N → ℂ) =
      energyStatistic (signalWindow yIdeal k : Fin N → ℂ) := by
  rw [stoCompensate_exact]

/-- Under ideal or compensated synchronization (`0 < N`, `0 < P_b`), `energyStatistic` has law
`gammaMeasure N P_b⁻¹`. -/
theorem hasLaw_energyStatistic_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 0 < N) {P_b : ℝ} (hPb : 0 < P_b) {y : Fin N → Ω → ℂ} (hindep : iIndepFun y P)
    (hlaw : ∀ n : Fin N, HasLaw (fun ω ↦ ‖y n ω‖ ^ 2) (expMeasure P_b⁻¹) P) :
    HasLaw (fun ω ↦ energyStatistic (fun n ↦ y n ω)) (gammaMeasure (N : ℝ) P_b⁻¹) P := by
  have hindep_sq : iIndepFun (fun n ω ↦ ‖y n ω‖ ^ 2) P :=
    hindep.comp (fun _ z ↦ ‖z‖ ^ 2) (fun _ ↦ by fun_prop)
  have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hsum := hindep_sq.hasLaw_sum_gammaMeasure (s := Finset.univ) (inv_pos.mpr hPb)
    Finset.univ_nonempty (fun _ _ ↦ zero_lt_one) fun n _ ↦ by simpa only [expMeasure] using hlaw n
  simpa only [energyStatistic_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using hsum

/-- Exact expectation `N * P_b` of the energy statistic. -/
theorem integral_energyStatistic_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 0 < N) {P_b : ℝ} (hPb : 0 < P_b) {y : Fin N → Ω → ℂ} (hindep : iIndepFun y P)
    (hlaw : ∀ n : Fin N, HasLaw (fun ω ↦ ‖y n ω‖ ^ 2) (expMeasure P_b⁻¹) P) :
    ∫ ω, energyStatistic (fun n ↦ y n ω) ∂P = (N : ℝ) * P_b := by
  rw [(hasLaw_energyStatistic_gammaMeasure hN hPb hindep hlaw).integral_eq,
    TauCeti.Probability.integral_id_gammaMeasure (Nat.cast_pos.mpr hN) (inv_pos.mpr hPb),
    div_inv_eq_mul]

/-- Exact variance `N * P_b ^ 2` of the energy statistic. -/
theorem variance_energyStatistic_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 0 < N) {P_b : ℝ} (hPb : 0 < P_b) {y : Fin N → Ω → ℂ} (hindep : iIndepFun y P)
    (hlaw : ∀ n : Fin N, HasLaw (fun ω ↦ ‖y n ω‖ ^ 2) (expMeasure P_b⁻¹) P) :
    Var[fun ω ↦ energyStatistic (fun n ↦ y n ω); P] = (N : ℝ) * P_b ^ 2 := by
  rw [(hasLaw_energyStatistic_gammaMeasure hN hPb hindep hlaw).variance_eq,
    TauCeti.Probability.variance_id_gammaMeasure (Nat.cast_pos.mpr hN) (inv_pos.mpr hPb),
    inv_pow, div_inv_eq_mul]

/-- Tail probability of the energy statistic above `T` via `regularizedGamma`. -/
theorem measureReal_gt_energyStatistic_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 0 < N) {P_b : ℝ} (hPb : 0 < P_b) {y : Fin N → Ω → ℂ} (hindep : iIndepFun y P)
    (hlaw : ∀ n : Fin N, HasLaw (fun ω ↦ ‖y n ω‖ ^ 2) (expMeasure P_b⁻¹) P) (T : ℝ) :
    P.real {ω | T < energyStatistic (fun n ↦ y n ω)} =
      1 - TauCeti.regularizedGamma (N : ℝ) (T / P_b) := by
  have hmem := (hasLaw_energyStatistic_gammaMeasure hN hPb hindep hlaw).measureReal_eq
    (p := (T < ·)) measurableSet_Ioi
  rw [show {x : ℝ | T < x} = Ioi T from rfl] at hmem
  rw [hmem, TauCeti.Probability.measureReal_Ioi_gammaMeasure (Nat.cast_pos.mpr hN)
    (inv_pos.mpr hPb) T, inv_mul_eq_div]

/-- Lower cumulative probability of the energy statistic at or below `T` via `regularizedGamma`. -/
theorem measureReal_le_energyStatistic_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 0 < N) {P_b : ℝ} (hPb : 0 < P_b) {y : Fin N → Ω → ℂ} (hindep : iIndepFun y P)
    (hlaw : ∀ n : Fin N, HasLaw (fun ω ↦ ‖y n ω‖ ^ 2) (expMeasure P_b⁻¹) P) (T : ℝ) :
    P.real {ω | energyStatistic (fun n ↦ y n ω) ≤ T} =
      TauCeti.regularizedGamma (N : ℝ) (T / P_b) := by
  have hmem := TauCeti.Probability.measureReal_le_of_hasLaw_gammaMeasure
    (Nat.cast_pos.mpr hN) (inv_pos.mpr hPb)
    (hasLaw_energyStatistic_gammaMeasure hN hPb hindep hlaw) T
  rwa [inv_mul_eq_div] at hmem

/-- Exact two-Gamma convolution law when `m` out of `N` samples come from an adjacent symbol
with variance `P_adj` and `N - m` from the current symbol with `P_curr`. -/
def mixedEnergyLaw (N m : ℕ) (P_curr P_adj : ℝ) : Measure ℝ :=
  if m = 0 then gammaMeasure (N : ℝ) P_curr⁻¹
  else if N ≤ m then gammaMeasure (N : ℝ) P_adj⁻¹
  else gammaMeasure ((N - m : ℕ) : ℝ) P_curr⁻¹ ∗ gammaMeasure (m : ℝ) P_adj⁻¹
/-- Definitional unfolding of `mixedEnergyLaw`. -/
theorem mixedEnergyLaw_def (N m : ℕ) (P_curr P_adj : ℝ) :
    mixedEnergyLaw N m P_curr P_adj =
      if m = 0 then gammaMeasure (N : ℝ) P_curr⁻¹
      else if N ≤ m then gammaMeasure (N : ℝ) P_adj⁻¹
      else gammaMeasure ((N - m : ℕ) : ℝ) P_curr⁻¹ ∗ gammaMeasure (m : ℝ) P_adj⁻¹ := rfl

@[simp] theorem mixedEnergyLaw_zero (N : ℕ) (P_curr P_adj : ℝ) :
    mixedEnergyLaw N 0 P_curr P_adj = gammaMeasure (N : ℝ) P_curr⁻¹ := by simp [mixedEnergyLaw]

@[simp] theorem mixedEnergyLaw_of_le {N m : ℕ} (hm0 : m ≠ 0) (hmN : N ≤ m) (P_curr P_adj : ℝ) :
    mixedEnergyLaw N m P_curr P_adj = gammaMeasure (N : ℝ) P_adj⁻¹ := by
  simp [mixedEnergyLaw, hm0, hmN]

/-- Interior `0 < m < N` decomposition of `mixedEnergyLaw` as a Gamma convolution. -/
theorem mixedEnergyLaw_of_lt {N m : ℕ} (hm0 : 0 < m) (hmN : m < N) (P_curr P_adj : ℝ) :
    mixedEnergyLaw N m P_curr P_adj =
      gammaMeasure ((N - m : ℕ) : ℝ) P_curr⁻¹ ∗ gammaMeasure (m : ℝ) P_adj⁻¹ := by
  rw [mixedEnergyLaw, ite_eq_right hm0.ne', ite_eq_right (not_le.2 hmN)]

/-- When `P_curr = P_adj = P > 0`, `mixedEnergyLaw` collapses to `gammaMeasure N P⁻¹`. -/
@[simp] theorem mixedEnergyLaw_self (N m : ℕ) {P : ℝ} (hP : 0 < P) :
    mixedEnergyLaw N m P P = gammaMeasure (N : ℝ) P⁻¹ := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · by_cases hmN : N ≤ m
    · simp [hm0, hmN]
    · have hmlt := not_le.1 hmN
      rw [mixedEnergyLaw_of_lt (Nat.pos_of_ne_zero hm0) hmlt,
        TauCeti.Probability.gammaMeasure_conv_gammaMeasure
          (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmlt)) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))
          (inv_pos.2 hP), ← Nat.cast_add, Nat.sub_add_cancel hmlt.le]

/-- Complementary symmetry of `mixedEnergyLaw` for `0 < N`, `m ≤ N`, and `0 < P_curr, P_adj`. -/
theorem mixedEnergyLaw_swap {N m : ℕ} (hN : 0 < N) (hmN : m ≤ N) {P_curr P_adj : ℝ}
    (hPc : 0 < P_curr) (hPa : 0 < P_adj) :
    mixedEnergyLaw N m P_curr P_adj = mixedEnergyLaw N (N - m) P_adj P_curr := by
  by_cases hm0 : m = 0
  · subst hm0; simp [hN.ne']
  · rcases eq_or_lt_of_le hmN with rfl | hmlt
    · simp [hm0]
    · have hm_pos := Nat.pos_of_ne_zero hm0; have hNm_pos := Nat.sub_pos_of_lt hmlt
      let _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hNm_pos) (inv_pos.2 hPc)
      let _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hm_pos) (inv_pos.2 hPa)
      rw [mixedEnergyLaw_of_lt hm_pos hmlt, mixedEnergyLaw_of_lt hNm_pos (Nat.sub_lt hN hm_pos),
        Nat.sub_sub_self hmN, Measure.conv_comm]

/-- `mixedEnergyLaw N m P_curr P_adj` is a probability measure when `0 < N`, `0 < P_curr, P_adj`. -/
theorem isProbabilityMeasure_mixedEnergyLaw {N m : ℕ} (hN : 0 < N) {P_curr P_adj : ℝ}
    (hPc : 0 < P_curr) (hPa : 0 < P_adj) :
    IsProbabilityMeasure (mixedEnergyLaw N m P_curr P_adj) := by
  by_cases hm0 : m = 0
  · subst hm0; rw [mixedEnergyLaw_zero]
    exact isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hN) (inv_pos.mpr hPc)
  · by_cases hmN : N ≤ m
    · rw [mixedEnergyLaw_of_le hm0 hmN]
      exact isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hN) (inv_pos.mpr hPa)
    · rw [mixedEnergyLaw_of_lt (Nat.pos_of_ne_zero hm0) (not_le.1 hmN)]
      let _ := isProbabilityMeasure_gammaMeasure
        (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (not_le.1 hmN))) (inv_pos.mpr hPc)
      let _ := isProbabilityMeasure_gammaMeasure
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) (inv_pos.mpr hPa)
      infer_instance

/-- When `m` (`0 < m < N`) independent sample indices `S : Finset (Fin N)` carry `P_adj` and
`N - m` carry `P_curr`, `energyStatistic` has law `mixedEnergyLaw N S.card P_curr P_adj`. -/
theorem hasLaw_energyStatistic_mismatched {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {P_curr P_adj : ℝ} (hPc : 0 < P_curr) (hPa : 0 < P_adj)
    {y : Fin N → Ω → ℂ} (hindep : iIndepFun y P) {S : Finset (Fin N)}
    (hS_pos : 0 < S.card) (hS_lt : S.card < N)
    (hlaw_curr : ∀ n ∉ S, HasLaw (fun ω ↦ ‖y n ω‖ ^ 2) (expMeasure P_curr⁻¹) P)
    (hlaw_adj : ∀ n ∈ S, HasLaw (fun ω ↦ ‖y n ω‖ ^ 2) (expMeasure P_adj⁻¹) P) :
    HasLaw (fun ω ↦ energyStatistic (fun n ↦ y n ω))
      (mixedEnergyLaw N S.card P_curr P_adj) P := by
  have hindep_sq : iIndepFun (fun n ω ↦ ‖y n ω‖ ^ 2) P :=
    hindep.comp (fun _ z ↦ ‖z‖ ^ 2) (fun _ ↦ by fun_prop)
  have hSc_card : (Sᶜ : Finset (Fin N)).card = N - S.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hsum_curr := hindep_sq.hasLaw_sum_gammaMeasure (s := (Sᶜ : Finset (Fin N)))
    (inv_pos.mpr hPc) (Finset.card_pos.mp (hSc_card ▸ Nat.sub_pos_of_lt hS_lt))
    (fun _ _ ↦ zero_lt_one)
    fun n hn ↦ by simpa only [expMeasure] using hlaw_curr n (Finset.mem_compl.1 hn)
  have hsum_adj := hindep_sq.hasLaw_sum_gammaMeasure (s := S) (inv_pos.mpr hPa)
    (Finset.card_pos.mp hS_pos) (fun _ _ ↦ zero_lt_one)
    fun n hn ↦ by simpa only [expMeasure] using hlaw_adj n hn
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hSc_card] at hsum_curr hsum_adj
  have hae_sq : ∀ n : Fin N, AEMeasurable (fun ω ↦ ‖y n ω‖ ^ 2) P := fun n ↦
    if hn : n ∈ S then (hlaw_adj n hn).aemeasurable else (hlaw_curr n hn).aemeasurable
  have hindep_sums : IndepFun (fun ω ↦ ∑ n ∈ (Sᶜ : Finset (Fin N)), ‖y n ω‖ ^ 2)
      (fun ω ↦ ∑ n ∈ S, ‖y n ω‖ ^ 2) P := by
    refine (hindep_sq.indepFun_finset₀ (Sᶜ : Finset (Fin N)) S disjoint_compl_left hae_sq).comp
      (φ := fun g : (Sᶜ : Finset (Fin N)) → ℝ ↦ ∑ n, g n)
      (ψ := fun g : S → ℝ ↦ ∑ n : S, g n) (by fun_prop) (by fun_prop) |>.congr ?_ ?_
    · filter_upwards with ω
      simpa [Function.comp_apply] using
        (Finset.sum_attach (Sᶜ : Finset (Fin N)) (fun n ↦ ‖y n ω‖ ^ 2))
    · filter_upwards with ω
      simpa [Function.comp_apply] using (Finset.sum_attach S (fun n ↦ ‖y n ω‖ ^ 2))
  let _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hS_lt))
    (inv_pos.mpr hPc)
  let _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hS_pos) (inv_pos.mpr hPa)
  rw [mixedEnergyLaw_of_lt hS_pos hS_lt]
  refine (hindep_sums.hasLaw_fun_add hsum_curr hsum_adj).congr (ae_of_all _ fun ω ↦ ?_)
  exact (Finset.sum_compl_add_sum S (fun n ↦ ‖y n ω‖ ^ 2)).symm

/-- Exact expectation `(N - m) * P_curr + m * P_adj` of `mixedEnergyLaw N m P_curr P_adj`. -/
theorem integral_id_mixedEnergyLaw {N m : ℕ} (hN : 0 < N) (hmN : m ≤ N) {P_curr P_adj : ℝ}
    (hPc : 0 < P_curr) (hPa : 0 < P_adj) :
    ∫ x, x ∂(mixedEnergyLaw N m P_curr P_adj) =
      ((N - m : ℕ) : ℝ) * P_curr + (m : ℝ) * P_adj := by
  by_cases hm0 : m = 0
  · subst hm0; simp [TauCeti.Probability.integral_id_gammaMeasure (Nat.cast_pos.mpr hN)
      (inv_pos.2 hPc), div_inv_eq_mul]
  · rcases eq_or_lt_of_le hmN with rfl | hmlt
    · simp [hm0, TauCeti.Probability.integral_id_gammaMeasure (Nat.cast_pos.mpr hN)
        (inv_pos.2 hPa), div_inv_eq_mul]
    · have hm_pos := Nat.pos_of_ne_zero hm0
      rw [mixedEnergyLaw_of_lt hm_pos hmlt, (gamma_conv_moments (Nat.cast_pos.mpr
        (Nat.sub_pos_of_lt hmlt)) (Nat.cast_pos.mpr hm_pos) (inv_pos.2 hPc) (inv_pos.2 hPa)).1,
        div_inv_eq_mul, div_inv_eq_mul]

/-- Exact variance `(N - m) * P_curr ^ 2 + m * P_adj ^ 2` of `mixedEnergyLaw N m P_curr P_adj`. -/
theorem variance_id_mixedEnergyLaw {N m : ℕ} (hN : 0 < N) (hmN : m ≤ N) {P_curr P_adj : ℝ}
    (hPc : 0 < P_curr) (hPa : 0 < P_adj) :
    Var[id; mixedEnergyLaw N m P_curr P_adj] =
      ((N - m : ℕ) : ℝ) * P_curr ^ 2 + (m : ℝ) * P_adj ^ 2 := by
  by_cases hm0 : m = 0
  · subst hm0; simp [TauCeti.Probability.variance_id_gammaMeasure (Nat.cast_pos.mpr hN)
      (inv_pos.2 hPc), inv_pow, div_inv_eq_mul]
  · rcases eq_or_lt_of_le hmN with rfl | hmlt
    · simp [hm0, TauCeti.Probability.variance_id_gammaMeasure (Nat.cast_pos.mpr hN)
        (inv_pos.2 hPa), inv_pow, div_inv_eq_mul]
    · have hm_pos := Nat.pos_of_ne_zero hm0
      rw [mixedEnergyLaw_of_lt hm_pos hmlt, (gamma_conv_moments (Nat.cast_pos.mpr
        (Nat.sub_pos_of_lt hmlt)) (Nat.cast_pos.mpr hm_pos) (inv_pos.2 hPc) (inv_pos.2 hPa)).2.1,
        inv_pow, inv_pow, div_inv_eq_mul, div_inv_eq_mul]

/-- The identity function belongs to `L²` of `mixedEnergyLaw N m P_curr P_adj`. -/
theorem memLp_id_mixedEnergyLaw {N m : ℕ} (hN : 0 < N) (hmN : m ≤ N) {P_curr P_adj : ℝ}
    (hPc : 0 < P_curr) (hPa : 0 < P_adj) : MemLp id 2 (mixedEnergyLaw N m P_curr P_adj) := by
  by_cases hm0 : m = 0
  · subst hm0; rw [mixedEnergyLaw_zero]
    exact TauCeti.Probability.memLp_id_gammaMeasure (Nat.cast_pos.mpr hN) (inv_pos.2 hPc)
  · rcases eq_or_lt_of_le hmN with rfl | hmlt
    · rw [mixedEnergyLaw_of_le hm0 le_rfl]
      exact TauCeti.Probability.memLp_id_gammaMeasure (Nat.cast_pos.mpr hN) (inv_pos.2 hPa)
    · have hm_pos := Nat.pos_of_ne_zero hm0
      rw [mixedEnergyLaw_of_lt hm_pos hmlt]
      exact (gamma_conv_moments (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmlt))
        (Nat.cast_pos.mpr hm_pos) (inv_pos.2 hPc) (inv_pos.2 hPa)).2.2

/-! ### Detection Thresholds: Gaussian Approximation and Exact Gamma ML Optimality -/

/-- Energy detection threshold derived via Gaussian approximation. -/
def edThreshold (N : ℕ) (P₀ P₁ : ℝ) : ℝ :=
  (N : ℝ) * P₀ * P₁ / (P₀ + P₁) *
    (1 + Real.sqrt (1 + 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) * Real.log (P₁ / P₀)))
/-- Definitional unfolding of `edThreshold`. -/
@[simp, grind =] theorem edThreshold_def (N : ℕ) (P₀ P₁ : ℝ) :
    edThreshold N P₀ P₁ = (N : ℝ) * P₀ * P₁ / (P₀ + P₁) *
      (1 + Real.sqrt (1 + 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) * Real.log (P₁ / P₀))) := rfl

/-- Exact Gamma equal-density (maximum-likelihood / equal-prior minimum-BER) threshold. -/
def edOptimalThreshold (N : ℕ) (P₀ P₁ : ℝ) : ℝ :=
  if P₀ = P₁ then (N : ℝ) * P₀ else (N : ℝ) * P₀ * P₁ / (P₁ - P₀) * Real.log (P₁ / P₀)
/-- Definitional unfolding of `edOptimalThreshold`. -/
theorem edOptimalThreshold_def (N : ℕ) (P₀ P₁ : ℝ) :
    edOptimalThreshold N P₀ P₁ =
      if P₀ = P₁ then (N : ℝ) * P₀
      else (N : ℝ) * P₀ * P₁ / (P₁ - P₀) * Real.log (P₁ / P₀) := rfl
@[simp, grind =] theorem edOptimalThreshold_of_ne {N : ℕ} {P₀ P₁ : ℝ} (hne : P₀ ≠ P₁) :
    edOptimalThreshold N P₀ P₁ = (N : ℝ) * P₀ * P₁ / (P₁ - P₀) * Real.log (P₁ / P₀) :=
  ite_eq_right hne

/-- `edThreshold` is symmetric in `P₀` and `P₁`. -/
theorem edThreshold_symm {N : ℕ} {P₀ P₁ : ℝ} :
    edThreshold N P₀ P₁ = edThreshold N P₁ P₀ := by
  rw [edThreshold_def, edThreshold_def]
  have hlog : Real.log (P₀ / P₁) = -Real.log (P₁ / P₀) := by rw [← inv_div P₁ P₀, Real.log_inv]
  have hrad : 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) * Real.log (P₁ / P₀) =
      2 * (P₁ + P₀) / ((N : ℝ) * (P₀ - P₁)) * Real.log (P₀ / P₁) := by
    rw [hlog, show P₀ - P₁ = -(P₁ - P₀) by ring]
    by_cases hN0 : (N : ℝ) = 0
    · simp [hN0]
    · by_cases hP : P₁ - P₀ = 0
      · simp [hP]
      · field_simp; ring
  rw [hrad, show (N : ℝ) * P₀ * P₁ / (P₀ + P₁) = (N : ℝ) * P₁ * P₀ / (P₁ + P₀) by ring]

/-- `edOptimalThreshold` is symmetric in `P₀` and `P₁`. -/
theorem edOptimalThreshold_symm {N : ℕ} {P₀ P₁ : ℝ} :
    edOptimalThreshold N P₀ P₁ = edOptimalThreshold N P₁ P₀ := by
  by_cases hne : P₀ = P₁
  · subst hne; simp [edOptimalThreshold]
  · rw [edOptimalThreshold_of_ne hne, edOptimalThreshold_of_ne (Ne.symm hne),
      show Real.log (P₀ / P₁) = -Real.log (P₁ / P₀) by rw [← inv_div P₁ P₀, Real.log_inv],
      show P₀ - P₁ = -(P₁ - P₀) by ring]
    have hne' : P₁ - P₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne); field_simp

/-- Radicand inside `edThreshold` strictly exceeds `1` for `0 < N`, `0 < P₀, P₁`, `P₀ ≠ P₁`. -/
theorem one_lt_edThreshold_radicand {N : ℕ} (hN : 0 < N) {P₀ P₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hne : P₀ ≠ P₁) :
    1 < 1 + 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) * Real.log (P₁ / P₀) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hne' : P₁ - P₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have heq : 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) * Real.log (P₁ / P₀) =
      (2 * (P₀ + P₁) / (N : ℝ)) * (Real.log (P₁ / P₀) / (P₁ - P₀)) := by field_simp
  linarith [heq ▸ mul_pos (div_pos (by positivity) hN0) (log_div_sub_pos hP₀ hP₁ hne)]

/-- `edThreshold N P₀ P₁` is strictly positive whenever `0 < N`, `0 < P₀`, `0 < P₁`. -/
theorem edThreshold_pos {N : ℕ} (hN : 0 < N) {P₀ P₁ : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) :
    0 < edThreshold N P₀ P₁ := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq := Real.sqrt_nonneg (1 + 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) * Real.log (P₁ / P₀))
  rw [edThreshold_def]; exact mul_pos (by positivity) (by linarith)

/-- `edOptimalThreshold N P₀ P₁` is strictly positive whenever `0 < N`, `0 < P₀`, `0 < P₁`. -/
theorem edOptimalThreshold_pos {N : ℕ} (hN : 0 < N) {P₀ P₁ : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) :
    0 < edOptimalThreshold N P₀ P₁ := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases hne : P₀ = P₁
  · subst hne; simp [edOptimalThreshold, mul_pos hN0 hP₀]
  · rw [edOptimalThreshold_of_ne hne]
    have hne' : P₁ - P₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    rw [show (N : ℝ) * P₀ * P₁ / (P₁ - P₀) * Real.log (P₁ / P₀) =
      ((N : ℝ) * P₀ * P₁) * (Real.log (P₁ / P₀) / (P₁ - P₀)) by field_simp]
    exact mul_pos (by positivity) (log_div_sub_pos hP₀ hP₁ hne)

/-- For `0 < N` and `0 < P₀ < P₁`, `edThreshold` always exceeds the `B = 0` mean `N * P₀`. -/
theorem mul_lt_edThreshold {N : ℕ} (hN : 0 < N) {P₀ P₁ : ℝ} (hP₀ : 0 < P₀) (hlt : P₀ < P₁) :
    (N : ℝ) * P₀ < edThreshold N P₀ P₁ := by
  have hP₁ : 0 < P₁ := hP₀.trans hlt; have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt : 1 < Real.sqrt (1 + 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) * Real.log (P₁ / P₀)) :=
    Real.lt_sqrt_of_sq_lt (by simpa using one_lt_edThreshold_radicand hN hP₀ hP₁ hlt.ne)
  calc (N : ℝ) * P₀ < ((N : ℝ) * P₀) * (2 * P₁ / (P₀ + P₁)) :=
        lt_mul_of_one_lt_right (mul_pos hN0 hP₀) ((one_lt_div (add_pos hP₀ hP₁)).2 (by linarith))
    _ = ((N : ℝ) * P₀ * P₁ / (P₀ + P₁)) * 2 := by ring
    _ < edThreshold N P₀ P₁ := by
        rw [edThreshold_def]; exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- Necessary and sufficient condition for `edThreshold N P₀ P₁ < N * P₁` when `0 < N` and
`0 < P₀ < P₁`: `2 * Real.log (P₁ / P₀) < (N : ℝ) * (P₁ / P₀ - 1) ^ 2`. -/
theorem edThreshold_lt_mul_iff {N : ℕ} (hN : 0 < N) {P₀ P₁ : ℝ} (hP₀ : 0 < P₀) (hlt : P₀ < P₁) :
    edThreshold N P₀ P₁ < (N : ℝ) * P₁ ↔
      2 * Real.log (P₁ / P₀) < (N : ℝ) * (P₁ / P₀ - 1) ^ 2 := by
  have hP₁ : 0 < P₁ := hP₀.trans hlt; have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hPsum : 0 < P₀ + P₁ := add_pos hP₀ hP₁; have hPsub : 0 < P₁ - P₀ := sub_pos.2 hlt
  have hcoeff : 0 < (N : ℝ) * P₀ * P₁ / (P₀ + P₁) := by positivity
  rw [edThreshold_def]
  have hrhs : (N : ℝ) * P₁ = ((N : ℝ) * P₀ * P₁ / (P₀ + P₁)) * (1 + P₁ / P₀) := by
    field_simp [hP₀.ne', hPsum.ne']
  have h1 : (N : ℝ) * P₀ * P₁ / (P₀ + P₁) *
      (1 + Real.sqrt (1 + 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) * Real.log (P₁ / P₀))) <
      (N : ℝ) * P₁ ↔
      Real.sqrt (1 + 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) * Real.log (P₁ / P₀)) < P₁ / P₀ := by
    conv_lhs => rw [hrhs, mul_lt_mul_iff_right₀ hcoeff]
    constructor <;> intro h <;> linarith
  rw [h1, Real.sqrt_lt' (div_pos hP₁ hP₀)]
  have hdiff : (P₁ / P₀) ^ 2 - 1 = (P₁ - P₀) * (P₀ + P₁) / P₀ ^ 2 := by field_simp [hP₀.ne']; ring
  rw [show 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) * Real.log (P₁ / P₀) =
    (2 * (P₀ + P₁) * Real.log (P₁ / P₀)) / ((N : ℝ) * (P₁ - P₀)) by ring]
  have h2 : 1 + (2 * (P₀ + P₁) * Real.log (P₁ / P₀)) / ((N : ℝ) * (P₁ - P₀)) < (P₁ / P₀) ^ 2 ↔
      (2 * (P₀ + P₁) * Real.log (P₁ / P₀)) / ((N : ℝ) * (P₁ - P₀)) <
        (P₁ - P₀) * (P₀ + P₁) / P₀ ^ 2 := by rw [← hdiff]; constructor <;> intro h <;> linarith
  rw [h2, div_lt_div_iff₀ (mul_pos hN0 hPsub) (sq_pos_of_pos hP₀),
    show (P₁ / P₀ - 1) ^ 2 = (P₁ - P₀) ^ 2 / P₀ ^ 2 by field_simp [hP₀.ne'],
    ← mul_div_assoc, lt_div_iff₀ (sq_pos_of_pos hP₀),
    show 2 * (P₀ + P₁) * Real.log (P₁ / P₀) * P₀ ^ 2 =
      (P₀ + P₁) * (2 * Real.log (P₁ / P₀) * P₀ ^ 2) by ring,
    show (P₁ - P₀) * (P₀ + P₁) * ((N : ℝ) * (P₁ - P₀)) =
      (P₀ + P₁) * ((N : ℝ) * (P₁ - P₀) ^ 2) by ring, mul_lt_mul_iff_right₀ hPsum]

/-- Gaussian equal-density quadratic characterization of `edThreshold` for `0 < γ`. -/
theorem edThreshold_iff_gaussianEqualDensity {N : ℕ} (hN : 0 < N) {P₀ P₁ γ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hne : P₀ ≠ P₁) (hγ : 0 < γ) :
    γ = edThreshold N P₀ P₁ ↔
      (γ - (N : ℝ) * P₀) ^ 2 / ((N : ℝ) * P₀ ^ 2) -
        (γ - (N : ℝ) * P₁) ^ 2 / ((N : ℝ) * P₁ ^ 2) = 2 * Real.log (P₁ / P₀) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hPsum : 0 < P₀ + P₁ := add_pos hP₀ hP₁
  have hPsub : P₁ - P₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hrad := one_lt_edThreshold_radicand hN hP₀ hP₁ hne
  set R := Real.sqrt (1 + 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) * Real.log (P₁ / P₀))
  have hR_gt : 1 < R := Real.lt_sqrt_of_sq_lt (by simpa using hrad)
  have hR_sq : R ^ 2 = 1 + 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) * Real.log (P₁ / P₀) :=
    Real.sq_sqrt (zero_le_one.trans hrad.le)
  have hTmul : (P₀ + P₁) * edThreshold N P₀ P₁ = (N : ℝ) * P₀ * P₁ * (1 + R) := by
    change (P₀ + P₁) * ((N : ℝ) * P₀ * P₁ / (P₀ + P₁) * (1 + R)) = _; field_simp [hPsum.ne']
  have hquad : ((γ - (N : ℝ) * P₀) ^ 2 / ((N : ℝ) * P₀ ^ 2) -
        (γ - (N : ℝ) * P₁) ^ 2 / ((N : ℝ) * P₁ ^ 2) = 2 * Real.log (P₁ / P₀)) ↔
        ((P₀ + P₁) * γ - (N : ℝ) * P₀ * P₁) ^ 2 = ((N : ℝ) * P₀ * P₁ * R) ^ 2 := by
    have hmul_pos : 0 < (N : ℝ) * P₀ ^ 2 * P₁ ^ 2 := by positivity
    have hlhs : ((γ - (N : ℝ) * P₀) ^ 2 / ((N : ℝ) * P₀ ^ 2) -
        (γ - (N : ℝ) * P₁) ^ 2 / ((N : ℝ) * P₁ ^ 2)) * ((N : ℝ) * P₀ ^ 2 * P₁ ^ 2) =
        (P₁ - P₀) * ((P₀ + P₁) * γ ^ 2 - 2 * (N : ℝ) * P₀ * P₁ * γ) := by
      field_simp [hN0.ne', hP₀.ne', hP₁.ne']; ring
    have hrhs : (2 * Real.log (P₁ / P₀)) * ((N : ℝ) * P₀ ^ 2 * P₁ ^ 2) =
        (P₁ - P₀) * (2 * (N : ℝ) * P₀ ^ 2 * P₁ ^ 2 * Real.log (P₁ / P₀) / (P₁ - P₀)) := by
      field_simp [hPsub]
    have hrhs_sq :
        (2 * (N : ℝ) * P₀ ^ 2 * P₁ ^ 2 * Real.log (P₁ / P₀) / (P₁ - P₀)) * (P₀ + P₁) +
          ((N : ℝ) * P₀ * P₁) ^ 2 = ((N : ℝ) * P₀ * P₁ * R) ^ 2 := by
      rw [mul_pow (M := ℝ) _ R 2, mul_pow, hR_sq]; field_simp [hN0.ne', hPsub]; ring
    rw [← mul_left_inj' hmul_pos.ne', hlhs, hrhs, mul_right_inj' hPsub, ← mul_right_inj' hPsum.ne']
    have hcomp : ((P₀ + P₁) * γ ^ 2 - 2 * (N : ℝ) * P₀ * P₁ * γ) * (P₀ + P₁) +
        ((N : ℝ) * P₀ * P₁) ^ 2 = ((P₀ + P₁) * γ - (N : ℝ) * P₀ * P₁) ^ 2 := by ring
    constructor
    · intro h
      have h' : ((P₀ + P₁) * γ ^ 2 - 2 * (N : ℝ) * P₀ * P₁ * γ) * (P₀ + P₁) =
          (2 * (N : ℝ) * P₀ ^ 2 * P₁ ^ 2 * Real.log (P₁ / P₀) / (P₁ - P₀)) * (P₀ + P₁) := by
        linarith
      linarith [hcomp, hrhs_sq]
    · intro h; nlinarith [hcomp, hrhs_sq]
  rw [hquad, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro rfl; left; linarith
  · rintro (hpos | hneg)
    · exact mul_left_cancel₀ hPsum.ne' (by linarith)
    · exfalso
      have hmul := lt_mul_of_one_lt_right (by positivity : 0 < (N : ℝ) * P₀ * P₁) hR_gt
      linarith [mul_pos hPsum hγ]

/-- Normalized threshold `edThreshold N P₀ P₁ / N` converges to `2 * P₀ * P₁ / (P₀ + P₁)`. -/
theorem tendsto_edThreshold_div_atTop {P₀ P₁ : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hne : P₀ ≠ P₁) :
    Tendsto (fun N : ℕ ↦ edThreshold N P₀ P₁ / (N : ℝ)) atTop
      (𝓝 (2 * P₀ * P₁ / (P₀ + P₁))) := by
  have hconst : Tendsto (fun N : ℕ ↦
      1 + (2 * (P₀ + P₁) * Real.log (P₁ / P₀) / (P₁ - P₀)) / (N : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      tendsto_natCast_atTop_atTop :
        Tendsto (fun N : ℕ ↦ (2 * (P₀ + P₁) * Real.log (P₁ / P₀) / (P₁ - P₀)) / (N : ℝ))
          atTop (𝓝 0))
  have hterm : Tendsto (fun N : ℕ ↦
      1 + 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) * Real.log (P₁ / P₀)) atTop (𝓝 1) :=
    hconst.congr fun N ↦ by
      by_cases hN0 : (N : ℝ) = 0
      · simp [hN0]
      · field_simp [sub_ne_zero.mpr (Ne.symm hne)]
  have hsqrt : Tendsto (fun N : ℕ ↦
      Real.sqrt (1 + 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) * Real.log (P₁ / P₀))) atTop (𝓝 1) := by
    simpa only [Real.sqrt_one] using hterm.sqrt
  have hmul : Tendsto (fun N : ℕ ↦ P₀ * P₁ / (P₀ + P₁) *
      (1 + Real.sqrt (1 + 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) * Real.log (P₁ / P₀))))
      atTop (𝓝 (2 * P₀ * P₁ / (P₀ + P₁))) := by
    convert tendsto_const_nhds.mul (tendsto_const_nhds.add hsqrt) using 2; ring
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  rw [edThreshold_def]; field_simp [(Nat.cast_pos.mpr hN).ne']

/-- For fixed `0 < P₀ < P₁`, `edThreshold N P₀ P₁ < N * P₁` holds for all sufficiently large `N`. -/
theorem eventually_edThreshold_lt_mul {P₀ P₁ : ℝ} (hP₀ : 0 < P₀) (hlt : P₀ < P₁) :
    ∀ᶠ N : ℕ in atTop, edThreshold N P₀ P₁ < (N : ℝ) * P₁ := by
  have hP₁ : 0 < P₁ := hP₀.trans hlt
  have hharm : 2 * P₀ * P₁ / (P₀ + P₁) < P₁ := (div_lt_iff₀ (add_pos hP₀ hP₁)).2 (by nlinarith)
  filter_upwards [(tendsto_edThreshold_div_atTop hP₀ hP₁ hlt.ne).eventually (gt_mem_nhds hharm),
    eventually_gt_atTop 0] with N hNlt hNpos
  linarith [(div_lt_iff₀ (Nat.cast_pos.mpr hNpos)).1 hNlt]

/-- For `0 < N` and `0 < P₀ < P₁`, `edOptimalThreshold` lies strictly in `(N * P₀, N * P₁)`. -/
theorem edOptimalThreshold_mem_Ioo {N : ℕ} (hN : 0 < N) {P₀ P₁ : ℝ}
    (hP₀ : 0 < P₀) (hlt : P₀ < P₁) :
    edOptimalThreshold N P₀ P₁ ∈ Ioo ((N : ℝ) * P₀) ((N : ℝ) * P₁) := by
  have hP₁ : 0 < P₁ := hP₀.trans hlt; have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hPsub : 0 < P₁ - P₀ := sub_pos.2 hlt
  have hlog_ub : Real.log (P₁ / P₀) < (P₁ - P₀) / P₀ := by
    have h := Real.log_lt_sub_one_of_pos (div_pos hP₁ hP₀) ((one_lt_div hP₀).2 hlt).ne'
    convert h using 1; field_simp [hP₀.ne']
  have hlog_lb : (P₁ - P₀) / P₁ < Real.log (P₁ / P₀) := by
    have h := Real.log_lt_sub_one_of_pos (div_pos hP₀ hP₁) ((div_lt_one hP₁).2 hlt).ne
    have hinv : Real.log (P₀ / P₁) = -Real.log (P₁ / P₀) := by rw [← inv_div P₁ P₀, Real.log_inv]
    have heq : (P₁ - P₀) / P₁ = 1 - P₀ / P₁ := by field_simp [hP₁.ne']
    linarith
  rw [edOptimalThreshold_of_ne hlt.ne]
  constructor
  · have hmul := mul_lt_mul_of_pos_left hlog_lb (by positivity : 0 < (N : ℝ) * P₀ * P₁ / (P₁ - P₀))
    convert hmul using 1; field_simp [hP₁.ne', hPsub.ne']
  · have hmul := mul_lt_mul_of_pos_left hlog_ub (by positivity : 0 < (N : ℝ) * P₀ * P₁ / (P₁ - P₀))
    convert hmul using 1; field_simp [hP₀.ne', hPsub.ne']

/-- Harmonic mean `< edOptimalThreshold 1 P₀ P₁ <` arithmetic mean for `0 < P₀ < P₁`. -/
theorem harmonicMean_lt_edOptimalThreshold_one_lt_arithMean {P₀ P₁ : ℝ}
    (hP₀ : 0 < P₀) (hlt : P₀ < P₁) :
    2 * P₀ * P₁ / (P₀ + P₁) < edOptimalThreshold 1 P₀ P₁ ∧
      edOptimalThreshold 1 P₀ P₁ < (P₀ + P₁) / 2 := by
  have hP₁ : 0 < P₁ := hP₀.trans hlt; have hx1 : 1 < P₁ / P₀ := (one_lt_div hP₀).2 hlt
  have hPsub : 0 < P₁ - P₀ := sub_pos.2 hlt; have hPsum : 0 < P₀ + P₁ := add_pos hP₀ hP₁
  rw [edOptimalThreshold_of_ne hlt.ne, Nat.cast_one, one_mul]
  constructor
  · have hlow' : 2 * (P₁ - P₀) / (P₀ + P₁) < Real.log (P₁ / P₀) := by
      convert two_mul_sub_div_add_lt_log hx1 using 1; field_simp [hP₀.ne', hPsum.ne']; ring
    have hmul := mul_lt_mul_of_pos_left hlow' (by positivity : 0 < P₀ * P₁ / (P₁ - P₀))
    convert hmul using 1; field_simp [hPsub.ne', hPsum.ne']
  · have hhi' : Real.log (P₁ / P₀) < (P₁ ^ 2 - P₀ ^ 2) / (2 * P₀ * P₁) := by
      convert log_div_lt_sub_div hx1 using 1; field_simp [hP₀.ne', hP₁.ne']
    have hmul := mul_lt_mul_of_pos_left hhi' (by positivity : 0 < P₀ * P₁ / (P₁ - P₀))
    convert hmul using 1; field_simp [hPsub.ne', hP₀.ne', hP₁.ne']; ring

/-- Exact Gamma density comparison: `gammaPDFReal N P₀⁻¹ γ < gammaPDFReal N P₁⁻¹ γ` iff
`edOptimalThreshold N P₀ P₁ < γ` for `0 < N`, `0 < P₀ < P₁`, `γ > 0`. -/
theorem gammaPDFReal_lt_gammaPDFReal_iff {N : ℕ} (hN : 0 < N) {P₀ P₁ γ : ℝ}
    (hP₀ : 0 < P₀) (hlt : P₀ < P₁) (hγ : 0 < γ) :
    gammaPDFReal (N : ℝ) P₀⁻¹ γ < gammaPDFReal (N : ℝ) P₁⁻¹ γ ↔
      edOptimalThreshold N P₀ P₁ < γ := by
  have hP₁ : 0 < P₁ := hP₀.trans hlt
  have hC : 0 < γ ^ ((N : ℝ) - 1) / Real.Gamma (N : ℝ) :=
    div_pos (Real.rpow_pos_of_pos hγ _) (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hN))
  rw [gammaPDFReal_eq_mul_exp hP₀ hγ, gammaPDFReal_eq_mul_exp hP₁ hγ,
    mul_lt_mul_iff_right₀ hC, Real.exp_lt_exp, edOptimalThreshold_of_ne hlt.ne]
  have hsub : 0 < P₁ - P₀ := sub_pos.2 hlt
  have hlog : Real.log P₁ - Real.log P₀ = Real.log (P₁ / P₀) := (Real.log_div hP₁.ne' hP₀.ne').symm
  have hdiv : γ * ((P₁ - P₀) / (P₀ * P₁)) = γ / P₀ - γ / P₁ := by field_simp [hP₀.ne', hP₁.ne']
  constructor
  · intro h
    have h2 := mul_lt_mul_of_pos_right (by rw [← hlog]; linarith :
      (N : ℝ) * Real.log (P₁ / P₀) < γ * ((P₁ - P₀) / (P₀ * P₁)))
      (by positivity : 0 < P₀ * P₁ / (P₁ - P₀))
    convert h2 using 1
    · ring
    · field_simp [hP₀.ne', hP₁.ne', hsub.ne']
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (by positivity : 0 < (P₁ - P₀) / (P₀ * P₁))
    have hlhs : (N : ℝ) * P₀ * P₁ / (P₁ - P₀) * Real.log (P₁ / P₀) * ((P₁ - P₀) / (P₀ * P₁)) =
        (N : ℝ) * Real.log (P₁ / P₀) := by field_simp [hP₀.ne', hP₁.ne', hsub.ne']
    rw [hlhs, hdiv, ← hlog] at h1; linarith

/-- Exact Gamma equal-density characterization: the two Gamma densities coincide at `γ > 0` iff
`γ = edOptimalThreshold N P₀ P₁`. -/
theorem gammaPDFReal_eq_iff_eq_edOptimalThreshold {N : ℕ} (hN : 0 < N) {P₀ P₁ γ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hne : P₀ ≠ P₁) (hγ : 0 < γ) :
    gammaPDFReal (N : ℝ) P₀⁻¹ γ = gammaPDFReal (N : ℝ) P₁⁻¹ γ ↔
      γ = edOptimalThreshold N P₀ P₁ := by
  suffices key : ∀ {A B : ℝ}, 0 < A → A < B →
      (gammaPDFReal (N : ℝ) A⁻¹ γ = gammaPDFReal (N : ℝ) B⁻¹ γ ↔ γ = edOptimalThreshold N A B) by
    rcases hne.lt_or_gt with hlt | hgt
    · exact key hP₀ hlt
    · rw [eq_comm, key hP₁ hgt, edOptimalThreshold_symm]
  intro A B hA hlt
  have hB : 0 < B := hA.trans hlt
  have hC : 0 < γ ^ ((N : ℝ) - 1) / Real.Gamma (N : ℝ) :=
    div_pos (Real.rpow_pos_of_pos hγ _) (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hN))
  rw [gammaPDFReal_eq_mul_exp hA hγ, gammaPDFReal_eq_mul_exp hB hγ,
    mul_right_inj' hC.ne', Real.exp_eq_exp, edOptimalThreshold_of_ne hlt.ne]
  have hsub : B - A ≠ 0 := (sub_pos.2 hlt).ne'
  have hlog : Real.log B - Real.log A = Real.log (B / A) := (Real.log_div hB.ne' hA.ne').symm
  have hdiv : γ * ((B - A) / (A * B)) = γ / A - γ / B := by field_simp [hA.ne', hB.ne']
  constructor
  · intro h
    have h1 : (N : ℝ) * Real.log (B / A) = γ * ((B - A) / (A * B)) := by rw [← hlog]; linarith
    have h2 := congrArg (· * (A * B / (B - A))) h1
    field_simp [hA.ne', hB.ne', hsub] at h2 ⊢; linarith
  · intro h; rw [h, ← hlog]; field_simp [hA.ne', hB.ne', hsub]; ring

/-- On `(0, edOptimalThreshold N P₀ P₁)`, the `B = 1` density lies below the `B = 0` density. -/
theorem gammaPDFReal_lt_of_lt_edOptimalThreshold {N : ℕ} (hN : 0 < N) {P₀ P₁ γ : ℝ}
    (hP₀ : 0 < P₀) (hlt : P₀ < P₁) (hγ : 0 < γ) (hγ_lt : γ < edOptimalThreshold N P₀ P₁) :
    gammaPDFReal (N : ℝ) P₁⁻¹ γ < gammaPDFReal (N : ℝ) P₀⁻¹ γ := by
  have hne := (gammaPDFReal_eq_iff_eq_edOptimalThreshold hN hP₀ (hP₀.trans hlt) hlt.ne hγ).not.2
    hγ_lt.ne
  have hnlt := (gammaPDFReal_lt_gammaPDFReal_iff hN hP₀ hlt hγ).not.2 (not_lt.2 hγ_lt.le)
  exact lt_of_le_of_ne (le_of_not_gt hnlt) (Ne.symm hne)

/-- Punctured limit of `edThreshold N P₀ P₁` as `P₁ → P₀`. -/
theorem tendsto_edThreshold_diag {N : ℕ} (hN : 0 < N) {P₀ : ℝ} (hP₀ : 0 < P₀) :
    Tendsto (fun P₁ ↦ edThreshold N P₀ P₁) (𝓝[≠] P₀)
      (𝓝 ((N : ℝ) * P₀ / 2 * (1 + Real.sqrt (1 + 4 / (N : ℝ))))) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsl := (Real.hasDerivAt_log hP₀.ne').tendsto_slope
  have hP₁_id : Tendsto (fun P₁ : ℝ ↦ P₁) (𝓝[≠] P₀) (𝓝 P₀) := continuousWithinAt_id
  have hcoeff : Tendsto (fun P₁ : ℝ ↦ (N : ℝ) * P₀ * P₁ / (P₀ + P₁)) (𝓝[≠] P₀)
      (𝓝 ((N : ℝ) * P₀ / 2)) := by
    convert (tendsto_const_nhds.mul hP₁_id).div (tendsto_const_nhds.add hP₁_id)
      (by linarith) using 2; field_simp [hP₀.ne']; ring
  have hrad : Tendsto (fun P₁ : ℝ ↦ 1 + 2 * (P₀ + P₁) / (N : ℝ) * slope Real.log P₀ P₁)
      (𝓝[≠] P₀) (𝓝 (1 + 4 / (N : ℝ))) := by
    convert tendsto_const_nhds.add
      (((tendsto_const_nhds.mul (tendsto_const_nhds.add hP₁_id)).div_const (N : ℝ)).mul hsl)
      using 2; field_simp [hP₀.ne']; ring
  refine (hcoeff.mul (tendsto_const_nhds.add hrad.sqrt)).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hP₀), self_mem_nhdsWithin] with P₁ hP₁ hne
  rw [edThreshold_def]; congr 2
  rw [slope_def_field, Real.log_div hP₁.ne' hP₀.ne']; field_simp [sub_ne_zero.2 hne, hN0.ne']

/-- Diagonal `0 / 0` indeterminacy and punctured-limit behavior of `edThreshold` at `P₀ = P₁`. -/
theorem edThreshold_self_discrepancy {N : ℕ} (hN : 0 < N) {P₀ : ℝ} (hP₀ : 0 < P₀) :
    (P₀ - P₀ = 0 ∧ Real.log (P₀ / P₀) = 0) ∧
      (edThreshold N P₀ P₀ = (N : ℝ) * P₀ ∧
        (N : ℝ) * P₀ < (N : ℝ) * P₀ / 2 * (1 + Real.sqrt (1 + 4 / (N : ℝ)))) ∧
      (let h : ℂ := 1; let ζ : ℂ := -2; let g : ℂ := 1; let σsSq : ℝ := 1; let σwSq : ℝ := 1
       let p0 : ℝ := ‖h‖ ^ 2 * σsSq + σwSq; let p1 : ℝ := ‖h + ζ * g‖ ^ 2 * σsSq + σwSq
       h ≠ 0 ∧ ζ ≠ 0 ∧ g ≠ 0 ∧ p0 = p1 ∧ p0 = 2) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨⟨sub_self P₀, by simp [div_self hP₀.ne']⟩, ?_, ?_⟩
  · constructor
    · rw [edThreshold_def, sub_self, mul_zero, div_zero, zero_mul, add_zero, Real.sqrt_one]
      field_simp [hP₀.ne']
    · have hsq : 1 < Real.sqrt (1 + 4 / (N : ℝ)) := Real.lt_sqrt_of_sq_lt (by
        simpa using (by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hN0] :
          (1 : ℝ) < 1 + 4 / (N : ℝ)))
      nlinarith [mul_pos hN0 hP₀]
  · intro h ζ g σsSq σwSq p0 p1
    have hp0 : p0 = 2 := by dsimp [p0, h, σsSq, σwSq]; norm_num
    have hp1 : p1 = 2 := by dsimp [p1, h, ζ, g, σsSq, σwSq]; norm_num
    exact ⟨one_ne_zero, by norm_num [ζ], one_ne_zero, hp0.trans hp1.symm, hp0⟩

end Papers.arxiv_2510_02981

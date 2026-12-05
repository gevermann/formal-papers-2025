module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Azize, Yulian Wu, Junya Honda,
   Francesco Orabona, Shinji Ito, Debabrota Basu, "Optimal Regret of Bernoulli Bandits under
   Global Differential Privacy", arXiv:2505.05613 (v1), https://arxiv.org/abs/2505.05613v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2505_05613.TransportDivergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Variational Calculus, Continuity, and Confidence-Set Solvability for Private Transport Divergence

First- and second-argument derivative formulas and uniform bounds for the private KL–TV transport
divergence $\mathrm{d}_\epsilon(\mu, \mu')$ (`arXiv:2505.05613v1`), global piecewise extension on
$\mathbb{R} \times [0, 1]$, joint continuity on $[0, 1]^2$, Lipschitz continuity, strict
monotonicity, level-set inversion, finite-increment perturbation estimates, and maximum attainment
and measurability of the DP-KLUCB index.

## Main declarations
- `Papers.arxiv_2505_05613.privateTransportDivPiecewise`,
  `Papers.arxiv_2505_05613.privateTransportDiv_of_ge_one`,
  `Papers.arxiv_2505_05613.privateTransportDiv_of_le_zero`,
  `Papers.arxiv_2505_05613.privateTransportDiv_eq_privateTransportDivPiecewise`.
- `Papers.arxiv_2505_05613.privateTransportDivDerivFirst`,
  `Papers.arxiv_2505_05613.hasDerivAt_privateTransportDiv_first`,
  `Papers.arxiv_2505_05613.abs_deriv_privateTransportDiv_first_le`,
  `Papers.arxiv_2505_05613.abs_privateTransportDiv_sub_le`,
  `Papers.arxiv_2505_05613.strictAntiOn_privateTransportDiv_first`,
  `Papers.arxiv_2505_05613.strictMonoOn_privateTransportDiv_first`,
  `Papers.arxiv_2505_05613.exists_privateTransportDiv_eq_of_mem_Icc`,
  `Papers.arxiv_2505_05613.add_div_le_of_privateTransportDiv_le_sub`.
- `Papers.arxiv_2505_05613.continuousOn_privateTransportDiv`,
  `Papers.arxiv_2505_05613.continuousOn_privateTransportDiv_second`,
  `Papers.arxiv_2505_05613.continuous_privateTransportDiv_unitClip`,
  `Papers.arxiv_2505_05613.measurable_privateTransportDiv_unitClip`.
- `Papers.arxiv_2505_05613.privateTransportDivDerivSecond`,
  `Papers.arxiv_2505_05613.hasDerivAt_privateTransportDiv_second`,
  `Papers.arxiv_2505_05613.hasDerivWithinAt_privateTransportDiv_second_Ico`,
  `Papers.arxiv_2505_05613.deriv_privateTransportDiv_second_le`,
  `Papers.arxiv_2505_05613.monotoneOn_privateTransportDiv_second`,
  `Papers.arxiv_2505_05613.privateTransportDiv_sub_div_le`,
  `Papers.arxiv_2505_05613.le_of_privateTransportDiv_sub_le`.
- `Papers.arxiv_2505_05613.klucbSet`,
  `Papers.arxiv_2505_05613.exists_isGreatest_klucbSet`, `Papers.arxiv_2505_05613.klucbScore`,
  `Papers.arxiv_2505_05613.isGreatest_klucbScore`,
  `Papers.arxiv_2505_05613.monotone_klucbScore`,
  `Papers.arxiv_2505_05613.measurable_klucbScore`,
  `Papers.arxiv_2505_05613.measurable_klucbScore_uncurry`.

## Source correspondence
- `appendix/ub_proof.tex`, lines 5–109 (Appendix F, Lemma 22, extended globally to `ℝ × [0,
  1]`): `privateTransportDiv_of_ge_one`,
  `privateTransportDiv_of_le_zero`, `privateTransportDivPiecewise`,
  `privateTransportDiv_eq_privateTransportDivPiecewise`.
- `appendix/ub_proof.tex`, lines 112–175 (Appendix F, Lemma 23) and
  lines 409–416, 595–601: `hasDerivAt_binaryKLDiv_left`, `privateTransportDivDerivFirst`,
  `hasDerivAt_privateTransportDiv_first`, `hasDerivWithinAt_privateTransportDiv_first`,
  `abs_privateTransportDivDerivFirst_le`, `abs_deriv_privateTransportDiv_first_le`,
  `abs_derivWithin_privateTransportDiv_first_le`, `abs_privateTransportDiv_sub_le`,
  `strictAntiOn_privateTransportDiv_first`, `strictMonoOn_privateTransportDiv_first`,
  `exists_privateTransportDiv_eq_of_mem_Icc`, `privateTransportDiv_le_iff_le_of_mem_Icc`,
  `privateTransportDiv_lt_iff_lt_of_mem_Icc`, `add_div_le_of_privateTransportDiv_le_sub`.
- `appendix/ub_proof.tex`, lines 177–215 (Appendix F, Lemma 24) and
  lines 302, 376–386, 506, 535–542: `hasDerivAt_binaryKLDiv_right`,
  `privateTransportDivDerivSecond`, `hasDerivAt_privateTransportDiv_second`,
  `hasDerivWithinAt_privateTransportDiv_second_Ico`,
  `deriv_privateTransportDiv_second_le_deriv_binaryKLDiv`, `deriv_privateTransportDiv_second_le`,
  `derivWithin_privateTransportDiv_second_le`, `monotoneOn_privateTransportDiv_second`,
  `antitoneOn_privateTransportDiv_second`, `privateTransportDiv_sub_div_le`,
  `le_of_privateTransportDiv_sub_le`.
- `sections/upper_bound.tex`, lines 88–101 and
  `appendix/ub_proof.tex`, lines 690–803:
  `continuousOn_privateTransportDiv`, `continuousOn_privateTransportDiv_second`,
  `continuous_privateTransportDiv_unitClip`, `measurable_privateTransportDiv_unitClip`,
  `klucbSet`, `exists_isGreatest_klucbSet`, `klucbScore`, `isGreatest_klucbScore`,
  `le_klucbScore_iff`, `klucbScore_lt_iff`, `monotone_klucbScore`, `measurable_klucbScore`,
  `measurable_klucbScore_uncurry`.

## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2505_05613
open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Global Piecewise Identity on `ℝ × Set.Icc 0 1` -/

/-- Nonnegativity `0 ≤ lowPrivacyThreshold μ' ε` for `μ' ∈ Set.Icc 0 1`. -/
theorem lowPrivacyThreshold_nonneg {μ' : ℝ} (hμ' : μ' ∈ Set.Icc 0 1) (ε : ℝ) :
    0 ≤ lowPrivacyThreshold μ' ε := by
  rw [lowPrivacyThreshold_def]; exact div_nonneg hμ'.1 (lowPrivacyDenom_pos hμ' ε).le
/-- Upper bound `highPrivacyThreshold μ' ε ≤ 1` for `μ' ∈ Set.Icc 0 1`. -/
theorem highPrivacyThreshold_le_one {μ' : ℝ} (hμ' : μ' ∈ Set.Icc 0 1) (ε : ℝ) :
    highPrivacyThreshold μ' ε ≤ 1 := by
  have h := lowPrivacyThreshold_nonneg ⟨sub_nonneg.mpr hμ'.2, sub_le_self 1 hμ'.1⟩ ε
  rw [lowPrivacyThreshold_one_sub hμ' ε] at h; linarith
/-- For `0 ≤ ε`, `1 ≤ μ`, and `μ' ∈ Set.Icc 0 1`, the transport infimum restricts to `[μ', 1]` and
satisfies `privateTransportDiv ε μ μ' = privateTransportDiv ε 1 μ' + ε * (μ - 1)`. -/
theorem privateTransportDiv_of_ge_one {ε μ μ' : ℝ} (hε : 0 ≤ ε) (hμ : 1 ≤ μ)
    (hμ' : μ' ∈ Set.Icc 0 1) :
    privateTransportDiv ε μ μ' = privateTransportDiv ε 1 μ' + ε * (μ - 1) := by
  have h_rhs_nn : 0 ≤ privateTransportDiv ε 1 μ' + ε * (μ - 1) :=
    add_nonneg (privateTransportDiv_nonneg ε 1 μ') (mul_nonneg hε (sub_nonneg.mpr hμ))
  rw [← ENNReal.ofReal_eq_ofReal_iff (privateTransportDiv_nonneg ε μ μ') h_rhs_nn,
    ENNReal.ofReal_add (privateTransportDiv_nonneg ε 1 μ') (mul_nonneg hε (sub_nonneg.mpr hμ)),
    ofReal_privateTransportDiv ε μ hμ', ofReal_privateTransportDiv ε 1 hμ',
    min_eq_right (hμ'.2.trans hμ), max_eq_left (hμ'.2.trans hμ), min_eq_right hμ'.2,
    max_eq_left hμ'.2]
  set c := ENNReal.ofReal (ε * (μ - 1))
  have h_split (z : ℝ) (hz : z ≤ 1) :
      ENNReal.ofReal (ε * |z - μ|) + bernoulliKL z μ' =
        (ENNReal.ofReal (ε * |z - 1|) + bernoulliKL z μ') + c := by
    have h1 : |z - μ| = |z - 1| + (μ - 1) := by
      rw [abs_sub_comm z μ, abs_sub_comm z 1, abs_of_nonneg (sub_nonneg.mpr (hz.trans hμ)),
        abs_of_nonneg (sub_nonneg.mpr hz)]; ring
    rw [h1, mul_add, ENNReal.ofReal_add (mul_nonneg hε (abs_nonneg _))
      (mul_nonneg hε (sub_nonneg.mpr hμ)), add_right_comm]
  refine le_antisymm ?_ (le_iInf₂ fun z hz ↦ ?_)
  · rw [← tsub_le_iff_right]; refine le_iInf₂ fun z hz ↦ tsub_le_iff_right.mpr ?_
    rw [← h_split z hz.2]
    exact biInf_le (fun w ↦ ENNReal.ofReal (ε * |w - μ|) + bernoulliKL w μ') ⟨hz.1, hz.2.trans hμ⟩
  · by_cases hz1 : z ≤ 1
    · rw [h_split z hz1]; gcongr
      exact biInf_le (fun w ↦ ENNReal.ofReal (ε * |w - 1|) + bernoulliKL w μ') ⟨hz.1, hz1⟩
    · have hz_not : z ∉ Set.Icc 0 1 := fun h ↦ hz1 h.2
      simp [bernoulliKL_def, hz_not]
/-- For `0 ≤ ε`, `μ ≤ 0`, and `μ' ∈ Set.Icc 0 1`,
`privateTransportDiv ε μ μ' = privateTransportDiv ε 0 μ' - ε * μ`. -/
theorem privateTransportDiv_of_le_zero {ε μ μ' : ℝ} (hε : 0 ≤ ε) (hμ : μ ≤ 0)
    (hμ' : μ' ∈ Set.Icc 0 1) :
    privateTransportDiv ε μ μ' = privateTransportDiv ε 0 μ' - ε * μ := by
  have h := privateTransportDiv_of_ge_one hε (by linarith : 1 ≤ 1 - μ)
    ⟨sub_nonneg.mpr hμ'.2, sub_le_self 1 hμ'.1⟩
  rw [privateTransportDiv_one_sub,
    show privateTransportDiv ε 1 (1 - μ') = privateTransportDiv ε 0 μ' by
      simpa using privateTransportDiv_one_sub ε 0 μ'] at h; linarith
/-- Three-branch closed-form extension of `privateTransportDiv ε μ μ'` to all `μ : ℝ`. -/
noncomputable def privateTransportDivPiecewise (ε μ μ' : ℝ) : ℝ :=
  if μ ≤ lowPrivacyThreshold μ' ε then
    binaryKLDiv (lowPrivacyThreshold μ' ε) μ' + ε * (lowPrivacyThreshold μ' ε - μ)
  else if highPrivacyThreshold μ' ε ≤ μ then
    binaryKLDiv (highPrivacyThreshold μ' ε) μ' + ε * (μ - highPrivacyThreshold μ' ε)
  else binaryKLDiv μ μ'
/-- Definitional unfolding of `privateTransportDivPiecewise`. -/
theorem privateTransportDivPiecewise_def (ε μ μ' : ℝ) :
    privateTransportDivPiecewise ε μ μ' =
      if μ ≤ lowPrivacyThreshold μ' ε then
        binaryKLDiv (lowPrivacyThreshold μ' ε) μ' + ε * (lowPrivacyThreshold μ' ε - μ)
      else if highPrivacyThreshold μ' ε ≤ μ then
        binaryKLDiv (highPrivacyThreshold μ' ε) μ' + ε * (μ - highPrivacyThreshold μ' ε)
      else binaryKLDiv μ μ' := rfl
/-- Global agreement of `privateTransportDiv ε μ μ'` with `privateTransportDivPiecewise ε μ μ'`
for all `0 ≤ ε`, `μ : ℝ`, and `μ' ∈ Set.Icc 0 1`. -/
theorem privateTransportDiv_eq_privateTransportDivPiecewise {ε : ℝ} (hε : 0 ≤ ε) (μ : ℝ)
    {μ' : ℝ} (hμ' : μ' ∈ Set.Icc 0 1) :
    privateTransportDiv ε μ μ' = privateTransportDivPiecewise ε μ μ' := by
  by_cases hμ0 : μ < 0
  · have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hz₀ : 0 ≤ lowPrivacyThreshold μ' ε := lowPrivacyThreshold_nonneg hμ' ε
    rw [privateTransportDiv_of_le_zero hε hμ0.le hμ', privateTransportDiv_eq_piecewise hε h0 hμ',
      privateTransportDivPiecewise_def]
    split_ifs <;> linarith
  · by_cases hμ1 : 1 < μ
    · have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
      have hz₁ : highPrivacyThreshold μ' ε ≤ 1 := highPrivacyThreshold_le_one hμ' ε
      rw [privateTransportDiv_of_ge_one hε hμ1.le hμ', privateTransportDiv_eq_piecewise hε h1 hμ',
        privateTransportDivPiecewise_def]
      by_cases hμ'1 : μ' = 1
      · subst hμ'1
        simp only [lowPrivacyThreshold_one_left, highPrivacyThreshold_one_left, binaryKLDiv_self]
        split_ifs <;> linarith
      · have hz₀_lt : lowPrivacyThreshold μ' ε < 1 :=
          (lowPrivacyThreshold_le_self hμ' hε).trans_lt (lt_of_le_of_ne hμ'.2 hμ'1)
        split_ifs <;> linarith
    · rw [privateTransportDivPiecewise_def]
      exact privateTransportDiv_eq_piecewise hε ⟨not_lt.mp hμ0, not_lt.mp hμ1⟩ hμ'

/-! ### 2. First-Argument Derivative, Lipschitz Continuity, Monotonicity & Inversion -/

private lemma mul_log_div_eq_sub {x y : ℝ} (hy : y ≠ 0) :
    x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
  by_cases hx : x = 0 <;> [simp [hx]; (rw [Real.log_div hx hy]; ring)]
private lemma binaryKLDiv_eq_neg_binEntropy_sub (z : ℝ) {y : ℝ} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    binaryKLDiv z y = -Real.binEntropy z - z * Real.log y - (1 - z) * Real.log (1 - y) := by
  rw [binaryKLDiv_def, mul_log_div_eq_sub hy0, mul_log_div_eq_sub (sub_ne_zero.mpr (Ne.symm hy1)),
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]; ring
/-- First-argument derivative of `binaryKLDiv` at `μ ∈ Set.Ioo 0 1` for `μ' ∈ Set.Ioo 0 1`. -/
theorem hasDerivAt_binaryKLDiv_left {μ μ' : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (hμ' : μ' ∈ Set.Ioo 0 1) :
    HasDerivAt (fun z : ℝ ↦ binaryKLDiv z μ')
      (Real.log (μ * (1 - μ') / (μ' * (1 - μ)))) μ := by
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ.2; have h1μ' : 0 < 1 - μ' := sub_pos.mpr hμ'.2
  have h_eq : (fun z : ℝ ↦ binaryKLDiv z μ') =
      fun z : ℝ ↦ z * Real.log z + (1 - z) * Real.log (1 - z) -
        z * Real.log μ' - (1 - z) * Real.log (1 - μ') := by
    ext z; rw [binaryKLDiv_eq_neg_binEntropy_sub z hμ'.1.ne' hμ'.2.ne,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]; ring
  rw [h_eq]
  have hd1 : HasDerivAt (fun z : ℝ ↦ z * Real.log z) (1 * Real.log μ + μ * μ⁻¹) μ :=
    (hasDerivAt_id μ).mul (Real.hasDerivAt_log hμ.1.ne')
  have hd_sub : HasDerivAt (fun z : ℝ ↦ 1 - z) (0 - 1) μ :=
    (hasDerivAt_const μ 1).sub (hasDerivAt_id μ)
  have hd2 : HasDerivAt (fun z : ℝ ↦ (1 - z) * Real.log (1 - z))
      ((0 - 1) * Real.log (1 - μ) + (1 - μ) * ((1 - μ)⁻¹ * (0 - 1))) μ :=
    hd_sub.mul ((Real.hasDerivAt_log h1μ.ne').comp μ hd_sub)
  have hd3 : HasDerivAt (fun z : ℝ ↦ z * Real.log μ') (1 * Real.log μ') μ :=
    (hasDerivAt_id μ).mul_const (Real.log μ')
  have hd4 : HasDerivAt (fun z : ℝ ↦ (1 - z) * Real.log (1 - μ'))
      ((0 - 1) * Real.log (1 - μ')) μ := hd_sub.mul_const (Real.log (1 - μ'))
  convert ((hd1.add hd2).sub hd3).sub hd4 using 1
  rw [mul_inv_cancel₀ hμ.1.ne', ← mul_assoc, mul_inv_cancel₀ h1μ.ne',
    Real.log_div (mul_pos hμ.1 h1μ').ne' (mul_pos hμ'.1 h1μ).ne',
    Real.log_mul hμ.1.ne' h1μ'.ne', Real.log_mul hμ'.1.ne' h1μ.ne']; ring
/-- First-argument derivative expression for `privateTransportDiv ε μ μ'`. -/
noncomputable def privateTransportDivDerivFirst (ε μ μ' : ℝ) : ℝ :=
  if μ ≤ lowPrivacyThreshold μ' ε then -ε
  else if highPrivacyThreshold μ' ε ≤ μ then ε
  else Real.log (μ * (1 - μ') / (μ' * (1 - μ)))
/-- Definitional unfolding of `privateTransportDivDerivFirst`. -/
theorem privateTransportDivDerivFirst_def (ε μ μ' : ℝ) :
    privateTransportDivDerivFirst ε μ μ' =
      if μ ≤ lowPrivacyThreshold μ' ε then -ε
      else if highPrivacyThreshold μ' ε ≤ μ then ε
      else Real.log (μ * (1 - μ') / (μ' * (1 - μ))) := rfl
/-- Everywhere differentiability of `w ↦ privateTransportDivPiecewise ε w μ'` on `ℝ` for
`0 ≤ ε` and `μ' ∈ Set.Ioo 0 1`. -/
theorem hasDerivAt_privateTransportDivPiecewise {ε : ℝ} (hε : 0 ≤ ε) (μ : ℝ) {μ' : ℝ}
    (hμ' : μ' ∈ Set.Ioo 0 1) :
    HasDerivAt (fun w : ℝ ↦ privateTransportDivPiecewise ε w μ')
      (privateTransportDivDerivFirst ε μ μ') μ := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · have h0 (w : ℝ) : privateTransportDivPiecewise 0 w μ' = 0 := by
      rw [privateTransportDivPiecewise_def, lowPrivacyThreshold_zero, highPrivacyThreshold_zero,
        binaryKLDiv_self]; split_ifs <;> linarith
    have hd0 : privateTransportDivDerivFirst 0 μ μ' = 0 := by
      rw [privateTransportDivDerivFirst_def, lowPrivacyThreshold_zero, highPrivacyThreshold_zero]
      split_ifs <;> linarith
    rw [funext h0, hd0]; exact hasDerivAt_const μ 0
  · set z₀ := lowPrivacyThreshold μ' ε with hz₀_def; set z₁ := highPrivacyThreshold μ' ε
    have hz₀_Ioo : z₀ ∈ Set.Ioo 0 1 := lowPrivacyThreshold_mem_Ioo hμ' ε
    have hz₁_Ioo : z₁ ∈ Set.Ioo 0 1 := highPrivacyThreshold_mem_Ioo hμ' ε
    have hz₀_lt_z₁ : z₀ < z₁ :=
      (lowPrivacyThreshold_lt_self hμ' hε_pos).trans (self_lt_highPrivacyThreshold hμ' hε_pos)
    have hd_left (x : ℝ) :
        HasDerivAt (fun w : ℝ ↦ binaryKLDiv z₀ μ' + ε * (z₀ - w)) (-ε) x := by
      have hs : HasDerivAt (fun w : ℝ ↦ z₀ - w) (0 - 1) x :=
        (hasDerivAt_const x z₀).sub (hasDerivAt_id x)
      have hm : HasDerivAt (fun w : ℝ ↦ binaryKLDiv z₀ μ' + ε * (z₀ - w)) (ε * (0 - 1)) x :=
        (hs.const_mul ε).const_add (binaryKLDiv z₀ μ')
      simpa using hm
    have hd_right (x : ℝ) :
        HasDerivAt (fun w : ℝ ↦ binaryKLDiv z₁ μ' + ε * (w - z₁)) ε x := by
      have hs : HasDerivAt (fun w : ℝ ↦ w - z₁) (1 - 0) x :=
        (hasDerivAt_id x).sub (hasDerivAt_const x z₁)
      have hm : HasDerivAt (fun w : ℝ ↦ binaryKLDiv z₁ μ' + ε * (w - z₁)) (ε * (1 - 0)) x :=
        (hs.const_mul ε).const_add (binaryKLDiv z₁ μ')
      simpa using hm
    rcases lt_trichotomy μ z₀ with hlt₀ | rfl | hgt₀
    · have hdv : privateTransportDivDerivFirst ε μ μ' = -ε := by
        rw [privateTransportDivDerivFirst_def]; split_ifs <;> first | rfl | linarith
      rw [hdv]; refine (hd_left μ).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt₀] with w (hw : w < z₀)
      rw [privateTransportDivPiecewise_def]; split_ifs <;> first | rfl | linarith
    · have hdv : privateTransportDivDerivFirst ε z₀ μ' = -ε := by
        rw [privateTransportDivDerivFirst_def]; split_ifs <;> first | rfl | linarith
      rw [hdv, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := z₀)]
      refine HasDerivWithinAt.union ?_ ?_
      · refine (hd_left z₀).hasDerivWithinAt.congr (fun w (hw : w ≤ z₀) ↦ ?_) ?_
        · rw [privateTransportDivPiecewise_def, ← hz₀_def]; simp only [hw, ↓reduceIte]
        · rw [privateTransportDivPiecewise_def, ← hz₀_def]; simp only [le_rfl, ↓reduceIte]
      · have h_kl : HasDerivAt (fun w : ℝ ↦ binaryKLDiv w μ') (-ε) z₀ := by
          have h := hasDerivAt_binaryKLDiv_left hz₀_Ioo hμ'
          rwa [log_lowPrivacyThreshold_ratio hμ' ε] at h
        refine (h_kl.hasDerivWithinAt (s := Set.Ici z₀)).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Ico_mem_nhdsGE hz₀_lt_z₁] with w hw
          rw [privateTransportDivPiecewise_def]; split_ifs with h1 h2
          · rw [le_antisymm h1 hw.1]; ring
          · exact False.elim (hw.2.not_ge h2)
          · rfl
        · rw [privateTransportDivPiecewise_def]; split_ifs <;> linarith
    · rcases lt_trichotomy μ z₁ with hlt₁ | rfl | hgt₁
      · have hdv : privateTransportDivDerivFirst ε μ μ' =
            Real.log (μ * (1 - μ') / (μ' * (1 - μ))) := by
          rw [privateTransportDivDerivFirst_def]; split_ifs <;> first | rfl | linarith
        rw [hdv]
        refine (hasDerivAt_binaryKLDiv_left ⟨hz₀_Ioo.1.trans hgt₀, hlt₁.trans hz₁_Ioo.2⟩
          hμ').congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hgt₀ hlt₁] with w hw
        rw [privateTransportDivPiecewise_def]; split_ifs <;> first | rfl | linarith [hw.1, hw.2]
      · have hdv : privateTransportDivDerivFirst ε z₁ μ' = ε := by
          rw [privateTransportDivDerivFirst_def]; split_ifs <;> first | rfl | linarith
        rw [hdv, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := z₁)]
        refine HasDerivWithinAt.union ?_ ?_
        · have h_kl : HasDerivAt (fun w : ℝ ↦ binaryKLDiv w μ') ε z₁ := by
            have h := hasDerivAt_binaryKLDiv_left hz₁_Ioo hμ'
            rwa [log_highPrivacyThreshold_ratio hμ' ε] at h
          refine (h_kl.hasDerivWithinAt (s := Set.Iic z₁)).congr_of_eventuallyEq ?_ ?_
          · filter_upwards [Ioc_mem_nhdsLE hgt₀] with w hw
            rw [privateTransportDivPiecewise_def]; split_ifs with h1 h2
            · exact False.elim (hw.1.not_ge h1)
            · rw [le_antisymm hw.2 h2]; ring
            · rfl
          · rw [privateTransportDivPiecewise_def]; split_ifs <;> linarith
        · refine (hd_right z₁).hasDerivWithinAt.congr (fun w (hw : z₁ ≤ w) ↦ ?_) ?_
          · rw [privateTransportDivPiecewise_def]; split_ifs <;> first | rfl | linarith
          · rw [privateTransportDivPiecewise_def]; split_ifs <;> first | rfl | linarith
      · have hdv : privateTransportDivDerivFirst ε μ μ' = ε := by
          rw [privateTransportDivDerivFirst_def]; split_ifs <;> first | rfl | linarith
        rw [hdv]; refine (hd_right μ).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hgt₁] with w (hw : z₁ < w)
        rw [privateTransportDivPiecewise_def]; split_ifs <;> first | rfl | linarith
/-- First-argument `HasDerivAt` formula for `privateTransportDiv` at all `μ : ℝ` when `0 ≤ ε` and
`μ' ∈ Set.Ioo 0 1`. -/
theorem hasDerivAt_privateTransportDiv_first {ε : ℝ} (hε : 0 ≤ ε) (μ : ℝ) {μ' : ℝ}
    (hμ' : μ' ∈ Set.Ioo 0 1) :
    HasDerivAt (fun w : ℝ ↦ privateTransportDiv ε w μ')
      (privateTransportDivDerivFirst ε μ μ') μ := by
  rw [funext fun w ↦ privateTransportDiv_eq_privateTransportDivPiecewise hε w ⟨hμ'.1.le, hμ'.2.le⟩]
  exact hasDerivAt_privateTransportDivPiecewise hε μ hμ'
/-- First-argument `HasDerivWithinAt` formula on `Set.Icc 0 1` for `0 ≤ ε` and `μ' ∈ Ioo 0 1`. -/
theorem hasDerivWithinAt_privateTransportDiv_first {ε : ℝ} (hε : 0 ≤ ε) (μ : ℝ) {μ' : ℝ}
    (hμ' : μ' ∈ Set.Ioo 0 1) :
    HasDerivWithinAt (fun w : ℝ ↦ privateTransportDiv ε w μ')
      (privateTransportDivDerivFirst ε μ μ') (Set.Icc 0 1) μ :=
  (hasDerivAt_privateTransportDiv_first hε μ hμ').hasDerivWithinAt
/-- Explicit formula for `deriv (fun w ↦ privateTransportDiv ε w μ') μ` on `μ' ∈ Set.Ioo 0 1`. -/
theorem deriv_privateTransportDiv_first {ε : ℝ} (hε : 0 ≤ ε) (μ : ℝ) {μ' : ℝ}
    (hμ' : μ' ∈ Set.Ioo 0 1) :
    deriv (fun w : ℝ ↦ privateTransportDiv ε w μ') μ =
      privateTransportDivDerivFirst ε μ μ' :=
  (hasDerivAt_privateTransportDiv_first hε μ hμ').deriv
/-- Sign and magnitude bounds `-ε ≤ privateTransportDivDerivFirst ε μ μ' ≤ 0` for `μ ≤ μ'` and
`μ' ∈ Set.Ioo 0 1`. -/
theorem privateTransportDivDerivFirst_bounds_of_le {ε μ μ' : ℝ} (hε : 0 ≤ ε) (hμ : μ ≤ μ')
    (hμ' : μ' ∈ Set.Ioo 0 1) :
    -ε ≤ privateTransportDivDerivFirst ε μ μ' ∧ privateTransportDivDerivFirst ε μ μ' ≤ 0 := by
  have hμ'_Icc : μ' ∈ Set.Icc 0 1 := ⟨hμ'.1.le, hμ'.2.le⟩
  rw [privateTransportDivDerivFirst_def]; split_ifs with h1 h2
  · exact ⟨le_rfl, neg_nonpos.mpr hε⟩
  · have hz₁_eq : highPrivacyThreshold μ' ε = μ' := by
      linarith [self_le_highPrivacyThreshold hμ'_Icc hε]
    have hε0 : ε = 0 := by
      have hlog := log_highPrivacyThreshold_ratio hμ' ε
      rw [hz₁_eq, mul_div_mul_comm, div_self hμ'.1.ne', div_self (sub_pos.mpr hμ'.2).ne',
        mul_one, Real.log_one] at hlog; exact hlog.symm
    simp [hε0]
  · have hz₀ : lowPrivacyThreshold μ' ε < μ := not_le.mp h1
    have hμ_pos : 0 < μ := (lowPrivacyThreshold_pos hμ' ε).trans hz₀
    have h1μ : 0 < 1 - μ := sub_pos.mpr (hμ.trans_lt hμ'.2)
    have h1μ' : 0 < 1 - μ' := sub_pos.mpr hμ'.2
    have hz₀_Ioo : lowPrivacyThreshold μ' ε ∈ Set.Ioo 0 1 := lowPrivacyThreshold_mem_Ioo hμ' ε
    have h1z₀ : 0 < 1 - lowPrivacyThreshold μ' ε := sub_pos.mpr hz₀_Ioo.2
    refine ⟨?_, Real.log_nonpos (div_nonneg (mul_nonneg hμ_pos.le h1μ'.le)
      (mul_nonneg hμ'.1.le h1μ.le)) ((div_le_one (mul_pos hμ'.1 h1μ)).mpr (by linarith))⟩
    rw [← log_lowPrivacyThreshold_ratio hμ' ε]
    refine Real.log_le_log (div_pos (mul_pos hz₀_Ioo.1 h1μ') (mul_pos hμ'.1 h1z₀)) ?_
    rw [div_le_div_iff₀ (mul_pos hμ'.1 h1z₀) (mul_pos hμ'.1 h1μ)]
    nlinarith [mul_nonneg (mul_nonneg hμ'.1.le h1μ'.le) (sub_nonneg.mpr hz₀.le)]
/-- Sign and magnitude bounds `0 ≤ privateTransportDivDerivFirst ε μ μ' ≤ ε` for `μ' ≤ μ` and
`μ' ∈ Set.Ioo 0 1`. -/
theorem privateTransportDivDerivFirst_bounds_of_ge {ε μ μ' : ℝ} (hε : 0 ≤ ε) (hμ : μ' ≤ μ)
    (hμ' : μ' ∈ Set.Ioo 0 1) :
    0 ≤ privateTransportDivDerivFirst ε μ μ' ∧ privateTransportDivDerivFirst ε μ μ' ≤ ε := by
  have hμ'_Icc : μ' ∈ Set.Icc 0 1 := ⟨hμ'.1.le, hμ'.2.le⟩
  rw [privateTransportDivDerivFirst_def]; split_ifs with h1 h2
  · have hz₀_eq : lowPrivacyThreshold μ' ε = μ' :=
      le_antisymm (lowPrivacyThreshold_le_self hμ'_Icc hε) (hμ.trans h1)
    have hε0 : ε = 0 := by
      have hlog := log_lowPrivacyThreshold_ratio hμ' ε
      rw [hz₀_eq, mul_div_mul_comm, div_self hμ'.1.ne', div_self (sub_pos.mpr hμ'.2).ne',
        mul_one, Real.log_one] at hlog; linarith
    simp [hε0]
  · exact ⟨hε, le_rfl⟩
  · have hz₁ : μ < highPrivacyThreshold μ' ε := not_le.mp h2
    have hμ_pos : 0 < μ := hμ'.1.trans_le hμ
    have hz₁_Ioo : highPrivacyThreshold μ' ε ∈ Set.Ioo 0 1 := highPrivacyThreshold_mem_Ioo hμ' ε
    have h1μ : 0 < 1 - μ := sub_pos.mpr (hz₁.trans hz₁_Ioo.2)
    have h1μ' : 0 < 1 - μ' := sub_pos.mpr hμ'.2
    have h1z₁ : 0 < 1 - highPrivacyThreshold μ' ε := sub_pos.mpr hz₁_Ioo.2
    refine ⟨Real.log_nonneg ((one_le_div (mul_pos hμ'.1 h1μ)).mpr (by linarith)), ?_⟩
    rw [← log_highPrivacyThreshold_ratio hμ' ε]
    refine Real.log_le_log (div_pos (mul_pos hμ_pos h1μ') (mul_pos hμ'.1 h1μ)) ?_
    rw [div_le_div_iff₀ (mul_pos hμ'.1 h1μ) (mul_pos hμ'.1 h1z₁)]
    nlinarith [mul_nonneg (mul_nonneg hμ'.1.le h1μ'.le) (sub_nonneg.mpr hz₁.le)]
/-- Uniform magnitude bound `|privateTransportDivDerivFirst ε μ μ'| ≤ ε` for `0 ≤ ε`, `μ : ℝ`,
and `μ' ∈ Set.Ioo 0 1`. -/
theorem abs_privateTransportDivDerivFirst_le {ε : ℝ} (hε : 0 ≤ ε) (μ : ℝ) {μ' : ℝ}
    (hμ' : μ' ∈ Set.Ioo 0 1) :
    |privateTransportDivDerivFirst ε μ μ'| ≤ ε := by
  rw [abs_le]; rcases le_total μ μ' with hle | hge
  · obtain ⟨h1, h2⟩ := privateTransportDivDerivFirst_bounds_of_le hε hle hμ'
    exact ⟨h1, h2.trans hε⟩
  · obtain ⟨h1, h2⟩ := privateTransportDivDerivFirst_bounds_of_ge hε hge hμ'
    exact ⟨(neg_nonpos.mpr hε).trans h1, h2⟩
/-- Vanishing of the first-argument derivative along `μ = μ'` for `μ' ∈ Set.Icc 0 1`. -/
theorem deriv_privateTransportDiv_first_self (ε : ℝ) {μ' : ℝ} (hμ' : μ' ∈ Set.Icc 0 1) :
    deriv (fun w : ℝ ↦ privateTransportDiv ε w μ') μ' = 0 := by
  refine IsLocalMin.deriv_eq_zero ?_
  filter_upwards with w; rw [privateTransportDiv_self hμ']; exact privateTransportDiv_nonneg ε w μ'
private lemma abs_deriv_mul_abs_sub_le {ε : ℝ} (hε : 0 ≤ ε) (c μ : ℝ) :
    |deriv (fun w : ℝ ↦ ε * |w - c|) μ| ≤ ε := by
  rcases lt_trichotomy μ c with hlt | rfl | hgt
  · have hs : HasDerivAt (fun w : ℝ ↦ c - w) (0 - 1) μ :=
      (hasDerivAt_const μ c).sub (hasDerivAt_id μ)
    have hm : HasDerivAt (fun w : ℝ ↦ ε * (c - w)) (ε * (0 - 1)) μ := hs.const_mul ε
    have hlin : HasDerivAt (fun w : ℝ ↦ ε * (c - w)) (-ε) μ := by simpa using hm
    have hd : HasDerivAt (fun w : ℝ ↦ ε * |w - c|) (-ε) μ := by
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with w (hw : w < c)
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hw)]
    rw [hd.deriv, abs_neg, abs_of_nonneg hε]
  · have hmin : IsLocalMin (fun w : ℝ ↦ ε * |w - μ|) μ := by
      filter_upwards with w; simp [mul_nonneg hε (abs_nonneg _)]
    rw [hmin.deriv_eq_zero, abs_zero]; exact hε
  · have hs : HasDerivAt (fun w : ℝ ↦ w - c) (1 - 0) μ :=
      (hasDerivAt_id μ).sub (hasDerivAt_const μ c)
    have hm : HasDerivAt (fun w : ℝ ↦ ε * (w - c)) (ε * (1 - 0)) μ := hs.const_mul ε
    have hlin : HasDerivAt (fun w : ℝ ↦ ε * (w - c)) ε μ := by simpa using hm
    have hd : HasDerivAt (fun w : ℝ ↦ ε * |w - c|) ε μ := by
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with w (hw : c < w)
      rw [abs_of_pos (sub_pos.mpr hw)]
    rw [hd.deriv, abs_of_nonneg hε]
/-- Uniform bound `|deriv (fun w ↦ privateTransportDiv ε w μ') μ| ≤ ε` for all `0 ≤ ε`, `μ : ℝ`,
and `μ' ∈ Set.Icc 0 1`. -/
theorem abs_deriv_privateTransportDiv_first_le {ε : ℝ} (hε : 0 ≤ ε) (μ : ℝ) {μ' : ℝ}
    (hμ' : μ' ∈ Set.Icc 0 1) :
    |deriv (fun w : ℝ ↦ privateTransportDiv ε w μ') μ| ≤ ε := by
  by_cases hμ'0 : μ' = 0
  · subst hμ'0; simpa [privateTransportDiv_zero_right hε] using abs_deriv_mul_abs_sub_le hε 0 μ
  · by_cases hμ'1 : μ' = 1
    · subst hμ'1
      have hfn : (fun w ↦ privateTransportDiv ε w 1) = fun w ↦ ε * |w - 1| :=
        funext fun w ↦ by rw [privateTransportDiv_one_right hε w, abs_sub_comm]
      rw [hfn]; exact abs_deriv_mul_abs_sub_le hε 1 μ
    · have hμ'_Ioo : μ' ∈ Set.Ioo 0 1 :=
        ⟨lt_of_le_of_ne hμ'.1 (Ne.symm hμ'0), lt_of_le_of_ne hμ'.2 hμ'1⟩
      rw [deriv_privateTransportDiv_first hε μ hμ'_Ioo]
      exact abs_privateTransportDivDerivFirst_le hε μ hμ'_Ioo
/-- Uniform bound `|derivWithin (fun w ↦ privateTransportDiv ε w μ') (Set.Icc 0 1) μ| ≤ ε` for all
`0 ≤ ε` and `μ, μ' ∈ Set.Icc 0 1`. -/
theorem abs_derivWithin_privateTransportDiv_first_le {ε μ μ' : ℝ} (hε : 0 ≤ ε)
    (hμ : μ ∈ Set.Icc 0 1) (hμ' : μ' ∈ Set.Icc 0 1) :
    |derivWithin (fun w : ℝ ↦ privateTransportDiv ε w μ') (Set.Icc 0 1) μ| ≤ ε := by
  have h_uniq : UniqueDiffWithinAt ℝ (Set.Icc 0 1) μ := uniqueDiffOn_Icc zero_lt_one μ hμ
  by_cases hμ'0 : μ' = 0
  · subst hμ'0
    have hlin : HasDerivWithinAt (fun w : ℝ ↦ ε * w) ε (Set.Icc 0 1) μ := by
      simpa using ((hasDerivAt_id μ).const_mul ε).hasDerivWithinAt
    have hd : HasDerivWithinAt (fun w : ℝ ↦ privateTransportDiv ε w 0) ε (Set.Icc 0 1) μ :=
      hlin.congr (fun w hw ↦ by rw [privateTransportDiv_zero_right hε w, abs_of_nonneg hw.1])
        (by rw [privateTransportDiv_zero_right hε μ, abs_of_nonneg hμ.1])
    rw [hd.derivWithin h_uniq, abs_of_nonneg hε]
  · by_cases hμ'1 : μ' = 1
    · subst hμ'1
      have hs : HasDerivAt (fun w : ℝ ↦ 1 - w) (0 - 1) μ :=
        (hasDerivAt_const μ 1).sub (hasDerivAt_id μ)
      have hm : HasDerivAt (fun w : ℝ ↦ ε * (1 - w)) (ε * (0 - 1)) μ := hs.const_mul ε
      have hlin : HasDerivWithinAt (fun w : ℝ ↦ ε * (1 - w)) (-ε) (Set.Icc 0 1) μ := by
        simpa using hm.hasDerivWithinAt
      have hd : HasDerivWithinAt (fun w : ℝ ↦ privateTransportDiv ε w 1) (-ε) (Set.Icc 0 1) μ :=
        hlin.congr (fun w hw ↦ by
          rw [privateTransportDiv_one_right hε w, abs_of_nonneg (sub_nonneg.mpr hw.2)])
          (by rw [privateTransportDiv_one_right hε μ, abs_of_nonneg (sub_nonneg.mpr hμ.2)])
      rw [hd.derivWithin h_uniq, abs_neg, abs_of_nonneg hε]
    · have hμ'_Ioo : μ' ∈ Set.Ioo 0 1 :=
        ⟨lt_of_le_of_ne hμ'.1 (Ne.symm hμ'0), lt_of_le_of_ne hμ'.2 hμ'1⟩
      rw [(hasDerivWithinAt_privateTransportDiv_first hε μ hμ'_Ioo).derivWithin h_uniq]
      exact abs_privateTransportDivDerivFirst_le hε μ hμ'_Ioo
/-- Global `ε`-Lipschitz bound `|privateTransportDiv ε μ₁ μ' - privateTransportDiv ε μ₂ μ'| ≤
ε * |μ₁ - μ₂|` for `0 ≤ ε`, `μ₁ μ₂ : ℝ`, and `μ' ∈ Set.Icc 0 1`. -/
theorem abs_privateTransportDiv_sub_le {ε : ℝ} (hε : 0 ≤ ε) (μ₁ μ₂ : ℝ) {μ' : ℝ}
    (hμ' : μ' ∈ Set.Icc 0 1) :
    |privateTransportDiv ε μ₁ μ' - privateTransportDiv ε μ₂ μ'| ≤ ε * |μ₁ - μ₂| := by
  by_cases hμ'0 : μ' = 0
  · subst hμ'0
    rw [privateTransportDiv_zero_right hε μ₁, privateTransportDiv_zero_right hε μ₂, ← mul_sub,
      abs_mul, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub μ₁ μ₂) hε
  · by_cases hμ'1 : μ' = 1
    · subst hμ'1
      rw [privateTransportDiv_one_right hε μ₁, privateTransportDiv_one_right hε μ₂, ← mul_sub,
        abs_mul, abs_of_nonneg hε]
      refine mul_le_mul_of_nonneg_left ?_ hε
      simpa [sub_sub_sub_cancel_left, abs_sub_comm] using
        abs_abs_sub_abs_le_abs_sub (1 - μ₁) (1 - μ₂)
    · have hμ'_Ioo : μ' ∈ Set.Ioo 0 1 :=
        ⟨lt_of_le_of_ne hμ'.1 (Ne.symm hμ'0), lt_of_le_of_ne hμ'.2 hμ'1⟩
      simpa only [Real.norm_eq_abs] using
        convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun μ _ ↦ (hasDerivAt_privateTransportDiv_first hε μ hμ'_Ioo).hasDerivWithinAt)
          (fun μ _ ↦ by
            rw [Real.norm_eq_abs]; exact abs_privateTransportDivDerivFirst_le hε μ hμ'_Ioo)
          (Set.mem_univ μ₂) (Set.mem_univ μ₁)
/-- Continuity of `μ ↦ privateTransportDiv ε μ μ'` on all of `ℝ` for `0 ≤ ε` and
`μ' ∈ Set.Icc 0 1`. -/
theorem continuous_privateTransportDiv_first {ε : ℝ} (hε : 0 ≤ ε) {μ' : ℝ}
    (hμ' : μ' ∈ Set.Icc 0 1) :
    Continuous (fun μ : ℝ ↦ privateTransportDiv ε μ μ') := by
  by_cases hμ'0 : μ' = 0
  · subst hμ'0; rw [funext (privateTransportDiv_zero_right hε)]
    exact continuous_const.mul continuous_abs
  · by_cases hμ'1 : μ' = 1
    · subst hμ'1; rw [funext (privateTransportDiv_one_right hε)]
      exact continuous_const.mul (continuous_const.sub continuous_id).abs
    · have hμ'_Ioo : μ' ∈ Set.Ioo 0 1 :=
        ⟨lt_of_le_of_ne hμ'.1 (Ne.symm hμ'0), lt_of_le_of_ne hμ'.2 hμ'1⟩
      exact Differentiable.continuous fun μ ↦
        (hasDerivAt_privateTransportDiv_first hε μ hμ'_Ioo).differentiableAt
/-- Strict antitonicity of `μ ↦ privateTransportDiv ε μ μ'` on `Set.Iic μ'` for `0 < ε` and
`μ' ∈ Set.Icc 0 1`. -/
theorem strictAntiOn_privateTransportDiv_first_Iic {ε μ' : ℝ} (hε : 0 < ε)
    (hμ' : μ' ∈ Set.Icc 0 1) :
    StrictAntiOn (fun μ : ℝ ↦ privateTransportDiv ε μ μ') (Set.Iic μ') := by
  by_cases hμ'0 : μ' = 0
  · subst hμ'0; intro a (ha : a ≤ 0) b (hb : b ≤ 0) hab; dsimp only
    rw [privateTransportDiv_zero_right hε.le a, privateTransportDiv_zero_right hε.le b,
      abs_of_nonpos ha, abs_of_nonpos hb]; nlinarith
  · by_cases hμ'1 : μ' = 1
    · subst hμ'1; intro a (ha : a ≤ 1) b (hb : b ≤ 1) hab; dsimp only
      rw [privateTransportDiv_one_right hε.le a, privateTransportDiv_one_right hε.le b,
        abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonneg (sub_nonneg.mpr hb)]; nlinarith
    · have hμ'_Ioo : μ' ∈ Set.Ioo 0 1 :=
        ⟨lt_of_le_of_ne hμ'.1 (Ne.symm hμ'0), lt_of_le_of_ne hμ'.2 hμ'1⟩
      refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun μ ↦
        privateTransportDivDerivFirst ε μ μ') (convex_Iic μ')
        (continuous_privateTransportDiv_first hε.le hμ').continuousOn
        (fun μ _ ↦ (hasDerivAt_privateTransportDiv_first hε.le μ hμ'_Ioo).hasDerivWithinAt)
        fun μ hμ ↦ ?_
      rw [interior_Iic] at hμ; have hμ_lt : μ < μ' := hμ
      rw [privateTransportDivDerivFirst_def]; split_ifs with h1 h2
      · exact neg_lt_zero.mpr hε
      · exact False.elim (h2.not_gt (hμ_lt.trans (self_lt_highPrivacyThreshold hμ'_Ioo hε)))
      · have hμ_pos : 0 < μ := (lowPrivacyThreshold_pos hμ'_Ioo ε).trans (not_le.mp h1)
        have h1μ : 0 < 1 - μ := sub_pos.mpr (hμ_lt.trans hμ'_Ioo.2)
        have h1μ' : 0 < 1 - μ' := sub_pos.mpr hμ'_Ioo.2
        refine Real.log_neg (div_pos (mul_pos hμ_pos h1μ') (mul_pos hμ'_Ioo.1 h1μ)) ?_
        rw [div_lt_one (mul_pos hμ'_Ioo.1 h1μ)]; linarith
/-- Strict antitonicity of `μ ↦ privateTransportDiv ε μ μ'` on `Set.Icc 0 μ'` for `0 < ε` and
`μ' ∈ Set.Icc 0 1`. -/
theorem strictAntiOn_privateTransportDiv_first {ε μ' : ℝ} (hε : 0 < ε) (hμ' : μ' ∈ Set.Icc 0 1) :
    StrictAntiOn (fun μ : ℝ ↦ privateTransportDiv ε μ μ') (Set.Icc 0 μ') :=
  (strictAntiOn_privateTransportDiv_first_Iic hε hμ').mono Set.Icc_subset_Iic_self
/-- Antitonicity of `μ ↦ privateTransportDiv ε μ μ'` on `Set.Icc 0 μ'` for `0 ≤ ε` and
`μ' ∈ Set.Icc 0 1`. -/
theorem antitoneOn_privateTransportDiv_first {ε μ' : ℝ} (hε : 0 ≤ ε) (hμ' : μ' ∈ Set.Icc 0 1) :
    AntitoneOn (fun μ : ℝ ↦ privateTransportDiv ε μ μ') (Set.Icc 0 μ') := by
  rcases eq_or_lt_of_le hε with rfl | hpos
  · intro a _ b _ _; simp [privateTransportDiv_zero_left _ hμ']
  · exact (strictAntiOn_privateTransportDiv_first hpos hμ').antitoneOn
/-- Strict monotonicity of `μ ↦ privateTransportDiv ε μ μ'` on `Set.Ici μ'` for `0 < ε` and
`μ' ∈ Set.Icc 0 1`. -/
theorem strictMonoOn_privateTransportDiv_first_Ici {ε μ' : ℝ} (hε : 0 < ε)
    (hμ' : μ' ∈ Set.Icc 0 1) :
    StrictMonoOn (fun μ : ℝ ↦ privateTransportDiv ε μ μ') (Set.Ici μ') := by
  intro a (ha : μ' ≤ a) b (hb : μ' ≤ b) hab; dsimp only
  rw [← privateTransportDiv_one_sub ε a μ', ← privateTransportDiv_one_sub ε b μ']
  exact strictAntiOn_privateTransportDiv_first_Iic hε
    ⟨sub_nonneg.mpr hμ'.2, sub_le_self 1 hμ'.1⟩
    (sub_le_sub_left hb 1) (sub_le_sub_left ha 1) (sub_lt_sub_left hab 1)
/-- Strict monotonicity of `μ ↦ privateTransportDiv ε μ μ'` on `Set.Icc μ' 1` for `0 < ε` and
`μ' ∈ Set.Icc 0 1`. -/
theorem strictMonoOn_privateTransportDiv_first {ε μ' : ℝ} (hε : 0 < ε) (hμ' : μ' ∈ Set.Icc 0 1) :
    StrictMonoOn (fun μ : ℝ ↦ privateTransportDiv ε μ μ') (Set.Icc μ' 1) :=
  (strictMonoOn_privateTransportDiv_first_Ici hε hμ').mono Set.Icc_subset_Ici_self
/-- Monotonicity of `μ ↦ privateTransportDiv ε μ μ'` on `Set.Icc μ' 1` for `0 ≤ ε` and
`μ' ∈ Set.Icc 0 1`. -/
theorem monotoneOn_privateTransportDiv_first {ε μ' : ℝ} (hε : 0 ≤ ε) (hμ' : μ' ∈ Set.Icc 0 1) :
    MonotoneOn (fun μ : ℝ ↦ privateTransportDiv ε μ μ') (Set.Icc μ' 1) := by
  rcases eq_or_lt_of_le hε with rfl | hpos
  · intro a _ b _ _; simp [privateTransportDiv_zero_left _ hμ']
  · exact (strictMonoOn_privateTransportDiv_first hpos hμ').monotoneOn
/-- Intermediate-value solvability on `[0, μ']`: for `0 ≤ ε`, `μ' ∈ Set.Icc 0 1`, and
`x ∈ Set.Icc 0 (privateTransportDiv ε 0 μ')`, there exists `c ∈ Set.Icc 0 μ'` such that
`privateTransportDiv ε c μ' = x`. -/
theorem exists_privateTransportDiv_eq_of_mem_Icc {ε μ' x : ℝ} (hε : 0 ≤ ε)
    (hμ' : μ' ∈ Set.Icc 0 1) (hx : x ∈ Set.Icc 0 (privateTransportDiv ε 0 μ')) :
    ∃ c ∈ Set.Icc 0 μ', privateTransportDiv ε c μ' = x := by
  have h_iv := intermediate_value_Icc' hμ'.1
    (continuous_privateTransportDiv_first hε hμ').continuousOn
  rw [privateTransportDiv_self hμ'] at h_iv; exact h_iv hx
/-- Level-set equivalence on `[0, μ']`: for `0 < ε`, `μ' ≤ 1`, and `u, c ∈ Set.Icc 0 μ'`,
`privateTransportDiv ε c μ' ≤ privateTransportDiv ε u μ' ↔ u ≤ c`. -/
theorem privateTransportDiv_le_iff_le_of_mem_Icc {ε μ' u c : ℝ} (hε : 0 < ε) (hμ' : μ' ≤ 1)
    (hu : u ∈ Set.Icc 0 μ') (hc : c ∈ Set.Icc 0 μ') :
    privateTransportDiv ε c μ' ≤ privateTransportDiv ε u μ' ↔ u ≤ c :=
  (strictAntiOn_privateTransportDiv_first hε ⟨hu.1.trans hu.2, hμ'⟩).le_iff_ge hc hu
/-- Strict level-set equivalence on `[0, μ']`: for `0 < ε`, `μ' ≤ 1`, and `u, c ∈ Set.Icc 0 μ'`,
`privateTransportDiv ε c μ' < privateTransportDiv ε u μ' ↔ u < c`. -/
theorem privateTransportDiv_lt_iff_lt_of_mem_Icc {ε μ' u c : ℝ} (hε : 0 < ε) (hμ' : μ' ≤ 1)
    (hu : u ∈ Set.Icc 0 μ') (hc : c ∈ Set.Icc 0 μ') :
    privateTransportDiv ε c μ' < privateTransportDiv ε u μ' ↔ u < c :=
  (strictAntiOn_privateTransportDiv_first hε ⟨hu.1.trans hu.2, hμ'⟩).lt_iff_gt hc hu
/-- Sublevel shift bound: if `0 < ε`, `μ' ∈ Set.Icc 0 1`, `μ_i ≤ μ'`, `0 ≤ δ'`, and
`privateTransportDiv ε u μ' ≤ privateTransportDiv ε μ_i μ' - δ'`, then `μ_i + δ' / ε ≤ u`. -/
theorem add_div_le_of_privateTransportDiv_le_sub {ε μ_i u μ' δ' : ℝ} (hε : 0 < ε)
    (hμ' : μ' ∈ Set.Icc 0 1) (hμ_i : μ_i ≤ μ') (hδ' : 0 ≤ δ')
    (hle : privateTransportDiv ε u μ' ≤ privateTransportDiv ε μ_i μ' - δ') :
    μ_i + δ' / ε ≤ u := by
  have h_order : μ_i ≤ u := by
    by_contra hlt; push Not at hlt
    have h_gt := strictAntiOn_privateTransportDiv_first_Iic hε hμ' (hlt.le.trans hμ_i) hμ_i hlt
    linarith
  have h_lip := abs_privateTransportDiv_sub_le hε.le μ_i u hμ'
  rw [abs_sub_comm μ_i u, abs_of_nonneg (sub_nonneg.mpr h_order)] at h_lip
  have h_le : δ' ≤ ε * (u - μ_i) := by
    linarith [le_abs_self (privateTransportDiv ε μ_i μ' - privateTransportDiv ε u μ')]
  rw [← le_sub_iff_add_le', div_le_iff₀ hε]; linarith

/-! ### 3. Joint Continuity on `Set.Icc 0 1 ×ˢ Set.Icc 0 1` -/

private lemma tendsto_ite_of_tendsto {α β : Type*} [TopologicalSpace β] {l : Filter α}
    (P : α → Prop) [DecidablePred P] {f g : α → β} {b : β}
    (hf : Tendsto f l (𝓝 b)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun a ↦ if P a then f a else g a) l (𝓝 b) :=
  tendsto_def.mpr fun s hs ↦ by
    filter_upwards [tendsto_def.mp hf s hs, tendsto_def.mp hg s hs] with a hfa hga
    simp only [Set.mem_preimage] at hfa hga ⊢; split_ifs <;> assumption
private lemma continuousWithinAt_ite_le {X : Type*} [TopologicalSpace X] {s : Set X}
    {u v f g : X → ℝ} {x₀ : X} (hu : ContinuousWithinAt u s x₀)
    (hv : ContinuousWithinAt v s x₀) (hf : ContinuousWithinAt f s x₀)
    (hg : ContinuousWithinAt g s x₀) (heq : u x₀ = v x₀ → f x₀ = g x₀) :
    ContinuousWithinAt (fun x ↦ if u x ≤ v x then f x else g x) s x₀ := by
  rcases lt_trichotomy (u x₀) (v x₀) with hlt | h0 | hgt
  · refine hf.congr_of_eventuallyEq ?_ (by simp [hlt.le])
    filter_upwards [(hv.sub hu).eventually (eventually_gt_nhds (sub_pos.mpr hlt))] with x hx
    have hle : u x ≤ v x := by dsimp at hx; linarith
    simp [hle]
  · have hfg : f x₀ = g x₀ := heq h0
    have h_at : (if u x₀ ≤ v x₀ then f x₀ else g x₀) = f x₀ := by simp [h0.le]
    rw [ContinuousWithinAt, h_at]
    exact tendsto_ite_of_tendsto _ hf (hfg.symm ▸ hg)
  · refine hg.congr_of_eventuallyEq ?_ (by simp [hgt.not_ge])
    filter_upwards [(hu.sub hv).eventually (eventually_gt_nhds (sub_pos.mpr hgt))] with x hx
    have hnot : ¬ u x ≤ v x := by dsimp at hx; linarith
    simp [hnot]
private lemma continuousOn_lowPrivacyThreshold (ε : ℝ) :
    ContinuousOn (fun y : ℝ ↦ lowPrivacyThreshold y ε) (Set.Icc 0 1) := by
  rw [funext fun y ↦ lowPrivacyThreshold_def y ε]
  exact continuousOn_id.div
    (continuousOn_id.add ((continuousOn_const.sub continuousOn_id).mul continuousOn_const))
    fun y hy ↦ (lowPrivacyDenom_pos hy ε).ne'
private lemma continuousOn_highPrivacyThreshold (ε : ℝ) :
    ContinuousOn (fun y : ℝ ↦ highPrivacyThreshold y ε) (Set.Icc 0 1) := by
  rw [funext fun y ↦ highPrivacyThreshold_def y ε]
  exact (continuousOn_id.mul continuousOn_const).div
    ((continuousOn_id.mul continuousOn_const).add (continuousOn_const.sub continuousOn_id))
    fun y hy ↦ (highPrivacyDenom_pos hy ε).ne'
private noncomputable def fLowBranch (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  ε * (1 - p.1) - Real.log (p.2 + (1 - p.2) * Real.exp ε)
private noncomputable def fHighBranch (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  ε * p.1 - Real.log (p.2 * Real.exp ε + (1 - p.2))
private noncomputable def gInnerBranch (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  if highPrivacyThreshold p.2 ε ≤ p.1 then fHighBranch ε p else binaryKLDiv p.1 p.2
private lemma continuousOn_fLowBranch (ε : ℝ) :
    ContinuousOn (fLowBranch ε) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
  (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)).sub
    ((continuousOn_snd.add
      ((continuousOn_const.sub continuousOn_snd).mul continuousOn_const)).log
      fun _ hp ↦ (lowPrivacyDenom_pos hp.2 ε).ne')
private lemma continuousOn_fHighBranch (ε : ℝ) :
    ContinuousOn (fHighBranch ε) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
  (continuousOn_const.mul continuousOn_fst).sub
    (((continuousOn_snd.mul continuousOn_const).add
      (continuousOn_const.sub continuousOn_snd)).log
      fun _ hp ↦ (highPrivacyDenom_pos hp.2 ε).ne')
private lemma privateTransportDiv_eq_smooth_branches {ε : ℝ} (hε : 0 ≤ ε) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1) :
    privateTransportDiv ε p.1 p.2 =
      if p.1 ≤ lowPrivacyThreshold p.2 ε then fLowBranch ε p else gInnerBranch ε p := by
  rcases hp with ⟨hx, hy⟩
  dsimp only [fLowBranch, gInnerBranch, fHighBranch]
  by_cases hy0 : p.2 = 0
  · rw [hy0, privateTransportDiv_zero_right hε p.1, abs_of_nonneg hx.1,
      lowPrivacyThreshold_zero_left, highPrivacyThreshold_zero_left]
    split_ifs with h1 h2
    · have hp1 : p.1 = 0 := le_antisymm h1 hx.1
      simp [hp1, Real.log_exp]
    · simp
    · exact False.elim (h2 hx.1)
  · by_cases hy1 : p.2 = 1
    · rw [hy1, privateTransportDiv_one_right hε p.1, abs_of_nonneg (sub_nonneg.mpr hx.2),
        lowPrivacyThreshold_one_left]
      simp [hx.2]
    · have hy_Ioo : p.2 ∈ Set.Ioo 0 1 :=
        ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), lt_of_le_of_ne hy.2 hy1⟩
      rw [privateTransportDiv_eq_piecewise hε hx hy]
      have h_low := binaryKLDiv_lowPrivacyThreshold_add hy_Ioo ε
      have h_high := binaryKLDiv_highPrivacyThreshold_sub hy_Ioo ε
      split_ifs <;> linarith
/-- Joint continuity of `(x, y) ↦ privateTransportDiv ε x y` on `Set.Icc 0 1 ×ˢ Set.Icc 0 1`
for `0 ≤ ε`. -/
theorem continuousOn_privateTransportDiv {ε : ℝ} (hε : 0 ≤ ε) :
    ContinuousOn (fun p : ℝ × ℝ ↦ privateTransportDiv ε p.1 p.2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  intro p₀ hp₀
  have hcLow := (continuousOn_fLowBranch ε).continuousWithinAt hp₀
  have hcHigh := (continuousOn_fHighBranch ε).continuousWithinAt hp₀
  have hc_z0 : ContinuousWithinAt (fun p : ℝ × ℝ ↦ lowPrivacyThreshold p.2 ε)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) p₀ :=
    ((continuousOn_lowPrivacyThreshold ε).continuousWithinAt hp₀.2).comp
      continuous_snd.continuousWithinAt fun _ hp ↦ hp.2
  have hc_z1 : ContinuousWithinAt (fun p : ℝ × ℝ ↦ highPrivacyThreshold p.2 ε)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) p₀ :=
    ((continuousOn_highPrivacyThreshold ε).continuousWithinAt hp₀.2).comp
      continuous_snd.continuousWithinAt fun _ hp ↦ hp.2
  by_cases hdiag : p₀.1 = p₀.2
  · rw [ContinuousWithinAt, hdiag, privateTransportDiv_self hp₀.2]
    have h_ub : Tendsto (fun p : ℝ × ℝ ↦ ε * |p.2 - p.1|)
        (𝓝[Set.Icc 0 1 ×ˢ Set.Icc 0 1] p₀) (𝓝 0) := by
      have h0 : ε * |p₀.2 - p₀.1| = 0 := by simp [hdiag]
      rw [← h0]
      exact ((continuous_const.mul (continuous_snd.sub continuous_fst).abs).tendsto
        p₀).mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub
      (Eventually.of_forall fun p ↦ privateTransportDiv_nonneg ε p.1 p.2)
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun p hp ↦
        privateTransportDiv_le_mul_abs_sub hε p.1 hp.2))
  · by_cases hy0 : p₀.2 = 0
    · have hx_pos : 0 < p₀.1 := lt_of_le_of_ne hp₀.1.1 fun h ↦ hdiag (h.symm.trans hy0.symm)
      have h_gt0 : highPrivacyThreshold p₀.2 ε < p₀.1 := by simpa [hy0] using hx_pos
      have h_ev := ((continuousOn_fst.continuousWithinAt hp₀).sub hc_z1).eventually
        (eventually_gt_nhds (sub_pos.mpr h_gt0))
      refine hcHigh.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, h_ev] with p hp hgt
        have hgt' : highPrivacyThreshold p.2 ε < p.1 := by dsimp at hgt; linarith
        have hz_ord := (lowPrivacyThreshold_le_self hp.2 hε).trans
          (self_le_highPrivacyThreshold hp.2 hε)
        rw [privateTransportDiv_eq_smooth_branches hε hp]; dsimp only [gInnerBranch]
        split_ifs <;> first | rfl | linarith
      · have hz_ord := (lowPrivacyThreshold_le_self hp₀.2 hε).trans
          (self_le_highPrivacyThreshold hp₀.2 hε)
        rw [privateTransportDiv_eq_smooth_branches hε hp₀]; dsimp only [gInnerBranch]
        split_ifs <;> first | rfl | linarith
    · by_cases hy1 : p₀.2 = 1
      · have hx_lt : p₀.1 < 1 := lt_of_le_of_ne hp₀.1.2 fun h ↦ hdiag (h.trans hy1.symm)
        have h_lt1 : p₀.1 < lowPrivacyThreshold p₀.2 ε := by simpa [hy1] using hx_lt
        have h_ev := (hc_z0.sub (continuousOn_fst.continuousWithinAt hp₀)).eventually
          (eventually_gt_nhds (sub_pos.mpr h_lt1))
        refine hcLow.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin, h_ev] with p hp hlt
          have hlt' : p.1 < lowPrivacyThreshold p.2 ε := by dsimp at hlt; linarith
          rw [privateTransportDiv_eq_smooth_branches hε hp]
          split_ifs <;> first | rfl | linarith
        · rw [privateTransportDiv_eq_smooth_branches hε hp₀]
          split_ifs <;> first | rfl | linarith
      · have hy_Ioo : p₀.2 ∈ Set.Ioo 0 1 :=
          ⟨lt_of_le_of_ne hp₀.2.1 (Ne.symm hy0), lt_of_le_of_ne hp₀.2.2 hy1⟩
        have hcMid : ContinuousWithinAt (fun p : ℝ × ℝ ↦ binaryKLDiv p.1 p.2)
            (Set.Icc 0 1 ×ˢ Set.Icc 0 1) p₀ :=
          (InformationTheory.continuousOn_binaryKLDiv_prod.continuousAt
            (IsOpen.mem_nhds (isOpen_univ.prod isOpen_Ioo) ⟨trivial, hy_Ioo⟩)).continuousWithinAt
        have hgInner : ContinuousWithinAt (gInnerBranch ε) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) p₀ :=
          continuousWithinAt_ite_le hc_z1 (continuousOn_fst.continuousWithinAt hp₀)
            hcHigh hcMid fun heq ↦ by
              have h_high := binaryKLDiv_highPrivacyThreshold_sub hy_Ioo ε
              dsimp only [fHighBranch]; rw [heq] at h_high; linarith
        have hgOuter : ContinuousWithinAt
            (fun p ↦ if p.1 ≤ lowPrivacyThreshold p.2 ε then fLowBranch ε p else gInnerBranch ε p)
            (Set.Icc 0 1 ×ˢ Set.Icc 0 1) p₀ :=
          continuousWithinAt_ite_le (continuousOn_fst.continuousWithinAt hp₀) hc_z0
            hcLow hgInner fun heq ↦ by
              have h_low := binaryKLDiv_lowPrivacyThreshold_add hy_Ioo ε
              have h_high := binaryKLDiv_highPrivacyThreshold_sub hy_Ioo ε
              dsimp only [fLowBranch, gInnerBranch, fHighBranch]
              split_ifs with hz1_le
              · have hz_ord := (lowPrivacyThreshold_le_self hp₀.2 hε).trans
                  (self_le_highPrivacyThreshold hp₀.2 hε)
                have heq_z : highPrivacyThreshold p₀.2 ε = p₀.1 :=
                  le_antisymm hz1_le (heq ▸ hz_ord)
                rw [heq_z] at h_high; rw [← heq] at h_low; linarith
              · rw [← heq] at h_low; linarith
        refine hgOuter.congr_of_eventuallyEq ?_ (privateTransportDiv_eq_smooth_branches hε hp₀)
        filter_upwards [self_mem_nhdsWithin] with p hp
        exact privateTransportDiv_eq_smooth_branches hε hp
private lemma continuousOn_slice_right {D : ℝ → ℝ → ℝ}
    (hD : ContinuousOn (fun p : ℝ × ℝ ↦ D p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    ContinuousOn (fun μ : ℝ ↦ D u μ) (Set.Icc 0 1) := by
  have hf : ContinuousOn (fun μ : ℝ ↦ (u, μ)) (Set.Icc 0 1) :=
    (continuous_const.prodMk continuous_id').continuousOn
  exact hD.comp hf fun _ hμ ↦ ⟨hu, hμ⟩
/-- Continuity of `μ ↦ privateTransportDiv ε u μ` on `Set.Icc 0 1` for `0 ≤ ε` and
`u ∈ Set.Icc 0 1`. -/
theorem continuousOn_privateTransportDiv_second {ε u : ℝ} (hε : 0 ≤ ε) (hu : u ∈ Set.Icc 0 1) :
    ContinuousOn (fun μ : ℝ ↦ privateTransportDiv ε u μ) (Set.Icc 0 1) :=
  continuousOn_slice_right (continuousOn_privateTransportDiv hε) hu

/-! ### 4. Second-Argument Derivative, Monotonicity & Right Perturbation -/

/-- Strict monotonicity of `y ↦ lowPrivacyThreshold y ε` on `Set.Icc 0 1`. -/
theorem strictMonoOn_lowPrivacyThreshold (ε : ℝ) :
    StrictMonoOn (fun y : ℝ ↦ lowPrivacyThreshold y ε) (Set.Icc 0 1) := by
  intro a ha b hb hab; dsimp only
  rw [lowPrivacyThreshold_def, lowPrivacyThreshold_def,
    div_lt_div_iff₀ (lowPrivacyDenom_pos ha ε) (lowPrivacyDenom_pos hb ε)]
  linarith [mul_pos (sub_pos.mpr hab) (Real.exp_pos ε)]
/-- Second-argument derivative of `binaryKLDiv` at `μ' ∈ Set.Ioo 0 1` for any `z : ℝ`. -/
theorem hasDerivAt_binaryKLDiv_right (z : ℝ) {μ' : ℝ} (hμ' : μ' ∈ Set.Ioo 0 1) :
    HasDerivAt (fun y : ℝ ↦ binaryKLDiv z y) ((μ' - z) / (μ' * (1 - μ'))) μ' := by
  have h1μ' : 0 < 1 - μ' := sub_pos.mpr hμ'.2
  have h_ev : (fun y : ℝ ↦ binaryKLDiv z y) =ᶠ[𝓝 μ']
      fun y : ℝ ↦ -Real.binEntropy z - z * Real.log y - (1 - z) * Real.log (1 - y) := by
    filter_upwards [Ioo_mem_nhds hμ'.1 hμ'.2] with y hy
    exact binaryKLDiv_eq_neg_binEntropy_sub z hy.1.ne' hy.2.ne
  have hd1 : HasDerivAt (fun y : ℝ ↦ z * Real.log y) (z * (μ')⁻¹) μ' :=
    (Real.hasDerivAt_log hμ'.1.ne').const_mul z
  have hd_sub : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) μ' :=
    (hasDerivAt_const μ' 1).sub (hasDerivAt_id μ')
  have hd2 : HasDerivAt (fun y : ℝ ↦ (1 - z) * Real.log (1 - y))
      ((1 - z) * ((1 - μ')⁻¹ * (0 - 1))) μ' :=
    ((Real.hasDerivAt_log h1μ'.ne').comp μ' hd_sub).const_mul (1 - z)
  refine (((hasDerivAt_const μ' (-Real.binEntropy z)).sub hd1).sub hd2).congr_of_eventuallyEq
    h_ev |> fun h ↦ ?_
  convert h using 1; have := hμ'.1.ne'; have := h1μ'.ne'; field_simp; ring
/-- Explicit formula for `deriv (fun y ↦ binaryKLDiv z y) μ'` at `μ' ∈ Set.Ioo 0 1`. -/
theorem deriv_binaryKLDiv_right (z : ℝ) {μ' : ℝ} (hμ' : μ' ∈ Set.Ioo 0 1) :
    deriv (fun y : ℝ ↦ binaryKLDiv z y) μ' = (μ' - z) / (μ' * (1 - μ')) :=
  (hasDerivAt_binaryKLDiv_right z hμ').deriv
/-- Second-argument derivative expression for `privateTransportDiv ε μ μ'` on `0 ≤ μ ≤ μ' < 1`,
remaining nonsingular at the origin `μ = μ' = 0`. -/
noncomputable def privateTransportDivDerivSecond (ε μ μ' : ℝ) : ℝ :=
  if μ ≤ lowPrivacyThreshold μ' ε then
    (Real.exp ε - 1) / (μ' + (1 - μ') * Real.exp ε)
  else (μ' - μ) / (μ' * (1 - μ'))
/-- Definitional unfolding of `privateTransportDivDerivSecond`. -/
theorem privateTransportDivDerivSecond_def (ε μ μ' : ℝ) :
    privateTransportDivDerivSecond ε μ μ' =
      if μ ≤ lowPrivacyThreshold μ' ε then
        (Real.exp ε - 1) / (μ' + (1 - μ') * Real.exp ε)
      else (μ' - μ) / (μ' * (1 - μ')) := rfl
/-- Interior quotient representation of `privateTransportDivDerivSecond ε μ μ'` for
`μ' ∈ Set.Ioo 0 1`. -/
theorem privateTransportDivDerivSecond_eq_div (ε μ : ℝ) {μ' : ℝ} (hμ' : μ' ∈ Set.Ioo 0 1) :
    privateTransportDivDerivSecond ε μ μ' =
      (μ' - max μ (lowPrivacyThreshold μ' ε)) / (μ' * (1 - μ')) := by
  rw [privateTransportDivDerivSecond_def]; split_ifs with hle
  · rw [max_eq_right hle, lowPrivacyThreshold_def]
    set D := μ' + (1 - μ') * Real.exp ε
    have hD : D ≠ 0 := (lowPrivacyDenom_pos ⟨hμ'.1.le, hμ'.2.le⟩ ε).ne'
    rw [div_eq_div_iff hD (mul_pos hμ'.1 (sub_pos.mpr hμ'.2)).ne']
    calc (Real.exp ε - 1) * (μ' * (1 - μ')) = μ' * D - μ' := by dsimp [D]; ring
      _ = (μ' - μ' / D) * D := by rw [sub_mul, div_mul_cancel₀ μ' hD]
  · rw [max_eq_left (le_of_not_ge hle)]
private lemma hasDerivAt_highPrivacySecondBranch (ε μ : ℝ) {μ' : ℝ} (hμ' : μ' ∈ Set.Icc 0 1) :
    HasDerivAt (fun y : ℝ ↦ ε * (1 - μ) - Real.log (y + (1 - y) * Real.exp ε))
      ((Real.exp ε - 1) / (μ' + (1 - μ') * Real.exp ε)) μ' := by
  have hD : 0 < μ' + (1 - μ') * Real.exp ε := lowPrivacyDenom_pos hμ' ε
  have hd_denom : HasDerivAt (fun y : ℝ ↦ y + (1 - y) * Real.exp ε)
      (1 + (0 - 1) * Real.exp ε) μ' :=
    (hasDerivAt_id μ').add
      (((hasDerivAt_const μ' 1).sub (hasDerivAt_id μ')).mul_const (Real.exp ε))
  convert (hasDerivAt_const μ' (ε * (1 - μ))).sub (hd_denom.log hD.ne') using 1; ring
/-- Second-argument `HasDerivAt` formula for `privateTransportDiv ε μ y` at `μ' ∈ Set.Ioo 0 1`
when `0 ≤ ε` and `0 ≤ μ ≤ μ'`. -/
theorem hasDerivAt_privateTransportDiv_second {ε μ μ' : ℝ} (hε : 0 ≤ ε) (hμ₀ : 0 ≤ μ)
    (hμ : μ ≤ μ') (hμ' : μ' ∈ Set.Ioo 0 1) :
    HasDerivAt (fun y : ℝ ↦ privateTransportDiv ε μ y)
      (privateTransportDivDerivSecond ε μ μ') μ' := by
  have hμ'_Icc : μ' ∈ Set.Icc 0 1 := ⟨hμ'.1.le, hμ'.2.le⟩
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · rw [privateTransportDivDerivSecond_eq_div 0 μ hμ', lowPrivacyThreshold_zero, max_eq_right hμ,
      sub_self, zero_div]
    refine (hasDerivAt_const μ' (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hμ'.1 hμ'.2] with y hy
    exact privateTransportDiv_zero_left μ ⟨hy.1.le, hy.2.le⟩
  · set z₀ := lowPrivacyThreshold μ' ε with hz₀_def
    have hcont_low : ContinuousAt (fun y : ℝ ↦ lowPrivacyThreshold y ε) μ' :=
      (continuousOn_lowPrivacyThreshold ε).continuousAt (Icc_mem_nhds hμ'.1 hμ'.2)
    have hcont_high : ContinuousAt (fun y : ℝ ↦ highPrivacyThreshold y ε) μ' :=
      (continuousOn_highPrivacyThreshold ε).continuousAt (Icc_mem_nhds hμ'.1 hμ'.2)
    rcases lt_trichotomy μ z₀ with hlt | heq | hgt
    · have hdv : privateTransportDivDerivSecond ε μ μ' =
          (Real.exp ε - 1) / (μ' + (1 - μ') * Real.exp ε) := by
        rw [privateTransportDivDerivSecond_def]; split_ifs <;> first | rfl | linarith
      rw [hdv]; refine (hasDerivAt_highPrivacySecondBranch ε μ hμ'_Icc).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hμ'.1 hμ'.2,
        hcont_low.eventually (eventually_gt_nhds hlt)] with y hy hμ_lt_low
      have hy_Icc : y ∈ Set.Icc 0 1 := ⟨hy.1.le, hy.2.le⟩
      have hμ_le_y : μ ≤ y := hμ_lt_low.le.trans (lowPrivacyThreshold_le_self hy_Icc hε_pos.le)
      rw [privateTransportDiv_eq_of_le hε_pos.le hμ₀ hμ_le_y hy_Icc]
      split_ifs <;> linarith [binaryKLDiv_lowPrivacyThreshold_add hy ε]
    · rw [heq, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := μ')]
      have hz₀_lt_μ' : z₀ < μ' := lowPrivacyThreshold_lt_self hμ' hε_pos
      refine HasDerivWithinAt.union ?_ ?_
      · rw [privateTransportDivDerivSecond_eq_div ε z₀ hμ', max_self]
        refine ((hasDerivAt_binaryKLDiv_right z₀ hμ').hasDerivWithinAt
          (s := Set.Iic μ')).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds hμ'.1 hμ'.2),
            Ioc_mem_nhdsLE hz₀_lt_μ'] with y hy1 hy2
          have hy1_Icc : y ∈ Set.Icc 0 1 := ⟨hy1.1.le, hy1.2.le⟩
          have hz_le : lowPrivacyThreshold y ε ≤ z₀ := by
            rcases eq_or_lt_of_le hy2.2 with rfl | hlt_y
            · exact le_rfl
            · exact (strictMonoOn_lowPrivacyThreshold ε hy1_Icc hμ'_Icc hlt_y).le
          rw [privateTransportDiv_eq_of_le hε_pos.le (heq ▸ hμ₀) hy2.1.le hy1_Icc]
          simp only [hz_le, ↓reduceIte]
        · rw [privateTransportDiv_eq_of_le hε_pos.le (heq ▸ hμ₀) hz₀_lt_μ'.le hμ'_Icc, ← hz₀_def]
          simp only [le_rfl, ↓reduceIte]
      · have hdv : privateTransportDivDerivSecond ε z₀ μ' =
            (Real.exp ε - 1) / (μ' + (1 - μ') * Real.exp ε) := by
          rw [privateTransportDivDerivSecond_def, ← hz₀_def]; simp only [le_rfl, ↓reduceIte]
        rw [hdv]
        refine ((hasDerivAt_highPrivacySecondBranch ε z₀ hμ'_Icc).hasDerivWithinAt
          (s := Set.Ici μ')).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds hμ'.1 hμ'.2),
            self_mem_nhdsWithin] with y hy1 (hy2 : μ' ≤ y)
          have hy1_Icc : y ∈ Set.Icc 0 1 := ⟨hy1.1.le, hy1.2.le⟩
          have hz₀_le_low : z₀ ≤ lowPrivacyThreshold y ε := by
            rcases eq_or_lt_of_le hy2 with rfl | hlt_y
            · exact le_rfl
            · exact (strictMonoOn_lowPrivacyThreshold ε hμ'_Icc hy1_Icc hlt_y).le
          rw [privateTransportDiv_eq_of_le hε_pos.le (heq ▸ hμ₀) (hz₀_lt_μ'.le.trans hy2) hy1_Icc]
          split_ifs with hcase
          · have h_add := binaryKLDiv_lowPrivacyThreshold_add hy1 ε
            rw [le_antisymm hcase hz₀_le_low] at h_add; linarith
          · linarith [binaryKLDiv_lowPrivacyThreshold_add hy1 ε]
        · rw [privateTransportDiv_eq_of_le hε_pos.le (heq ▸ hμ₀) hz₀_lt_μ'.le hμ'_Icc, ← hz₀_def]
          simp only [le_rfl, ↓reduceIte]
          linarith [binaryKLDiv_lowPrivacyThreshold_add hμ' ε]
    · have hdv : privateTransportDivDerivSecond ε μ μ' = (μ' - μ) / (μ' * (1 - μ')) := by
        rw [privateTransportDivDerivSecond_def, ← hz₀_def]; simp only [hgt.not_ge, ↓reduceIte]
      rw [hdv]
      have hlt_high : μ < highPrivacyThreshold μ' ε :=
        hμ.trans_lt (self_lt_highPrivacyThreshold hμ' hε_pos)
      refine (hasDerivAt_binaryKLDiv_right μ hμ').congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hμ'.1 hμ'.2, hcont_low.eventually (eventually_lt_nhds hgt),
        hcont_high.eventually (eventually_gt_nhds hlt_high)] with y hy hlow hhigh
      have hy_Icc : y ∈ Set.Icc 0 1 := ⟨hy.1.le, hy.2.le⟩
      rcases le_total μ y with hle | hge
      · rw [privateTransportDiv_eq_of_le hε_pos.le hμ₀ hle hy_Icc]
        simp only [hlow.le, ↓reduceIte]
      · rw [privateTransportDiv_eq_of_ge hε_pos.le hge (hμ.trans hμ'.2.le) hy_Icc]
        simp only [hhigh.le, ↓reduceIte]
/-- Explicit formula for `deriv (fun y ↦ privateTransportDiv ε μ y) μ'` when `0 ≤ ε`,
`0 ≤ μ ≤ μ'`, and `μ' ∈ Set.Ioo 0 1`. -/
theorem deriv_privateTransportDiv_second {ε μ μ' : ℝ} (hε : 0 ≤ ε) (hμ₀ : 0 ≤ μ) (hμ : μ ≤ μ')
    (hμ' : μ' ∈ Set.Ioo 0 1) :
    deriv (fun y : ℝ ↦ privateTransportDiv ε μ y) μ' =
      privateTransportDivDerivSecond ε μ μ' :=
  (hasDerivAt_privateTransportDiv_second hε hμ₀ hμ hμ').deriv
/-- Right-sided `HasDerivWithinAt` formula on `Set.Ico μ 1` for all `0 ≤ ε` and `0 ≤ μ ≤ μ' < 1`
(including the boundary point `μ = μ' = 0`). -/
theorem hasDerivWithinAt_privateTransportDiv_second_Ico {ε μ μ' : ℝ} (hε : 0 ≤ ε) (hμ₀ : 0 ≤ μ)
    (hμ : μ ≤ μ') (hμ' : μ' < 1) :
    HasDerivWithinAt (fun y : ℝ ↦ privateTransportDiv ε μ y)
      (privateTransportDivDerivSecond ε μ μ') (Set.Ico μ 1) μ' := by
  by_cases hμ'0 : μ' = 0
  · subst hμ'0; obtain rfl : μ = 0 := le_antisymm hμ hμ₀
    have hdv : privateTransportDivDerivSecond ε 0 0 =
        (Real.exp ε - 1) / (0 + (1 - 0) * Real.exp ε) := by
      rw [privateTransportDivDerivSecond_def, lowPrivacyThreshold_zero_left]
      simp only [le_rfl, ↓reduceIte]
    rw [hdv]
    refine ((hasDerivAt_highPrivacySecondBranch ε 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt
      (s := Set.Ico 0 1)).congr (fun y hy ↦ ?_) (by simp [Real.log_exp])
    have hp : ((0 : ℝ), y) ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1 :=
      ⟨⟨le_rfl, zero_le_one⟩, ⟨hy.1, hy.2.le⟩⟩
    have hbr := privateTransportDiv_eq_smooth_branches hε hp
    dsimp only [fLowBranch] at hbr
    have hz0 := lowPrivacyThreshold_nonneg ⟨hy.1, hy.2.le⟩ ε
    simpa only [hz0, ↓reduceIte] using hbr
  · exact (hasDerivAt_privateTransportDiv_second hε hμ₀ hμ
      ⟨lt_of_le_of_ne (hμ₀.trans hμ) (Ne.symm hμ'0), hμ'⟩).hasDerivWithinAt
/-- Nonnegativity `0 ≤ privateTransportDivDerivSecond ε μ μ'` for `0 ≤ ε` and `0 ≤ μ ≤ μ' < 1`. -/
theorem privateTransportDivDerivSecond_nonneg {ε μ μ' : ℝ} (hε : 0 ≤ ε) (hμ₀ : 0 ≤ μ)
    (hμ : μ ≤ μ') (hμ' : μ' < 1) :
    0 ≤ privateTransportDivDerivSecond ε μ μ' := by
  have hμ'_Icc : μ' ∈ Set.Icc 0 1 := ⟨hμ₀.trans hμ, hμ'.le⟩
  rw [privateTransportDivDerivSecond_def]; split_ifs with hle
  · exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp hε)) (lowPrivacyDenom_pos hμ'_Icc ε).le
  · have hμ_pos : 0 < μ := (lowPrivacyThreshold_nonneg hμ'_Icc ε).trans_lt (not_le.mp hle)
    exact div_nonneg (sub_nonneg.mpr hμ) (mul_pos (hμ_pos.trans_le hμ) (sub_pos.mpr hμ')).le
/-- Upper bound `privateTransportDivDerivSecond ε μ μ' ≤ 1 / (1 - μ')` for `0 ≤ μ ≤ μ' < 1`. -/
theorem privateTransportDivDerivSecond_le (ε : ℝ) {μ μ' : ℝ} (hμ₀ : 0 ≤ μ) (hμ : μ ≤ μ')
    (hμ' : μ' < 1) :
    privateTransportDivDerivSecond ε μ μ' ≤ 1 / (1 - μ') := by
  have hμ'_Icc : μ' ∈ Set.Icc 0 1 := ⟨hμ₀.trans hμ, hμ'.le⟩
  have h1μ' : 0 < 1 - μ' := sub_pos.mpr hμ'
  rw [privateTransportDivDerivSecond_def]; split_ifs with hle
  · rw [div_le_div_iff₀ (lowPrivacyDenom_pos hμ'_Icc ε) h1μ']; linarith
  · have hμ_pos : 0 < μ := (lowPrivacyThreshold_nonneg hμ'_Icc ε).trans_lt (not_le.mp hle)
    have hμ'_pos : 0 < μ' := hμ_pos.trans_le hμ
    rw [show 1 / (1 - μ') = μ' / (μ' * (1 - μ')) by
      have := hμ'_pos.ne'; have := h1μ'.ne'; field_simp]
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hμ'_pos h1μ').le
/-- Comparison `deriv (fun y ↦ privateTransportDiv ε μ y) μ' ≤ deriv (fun y ↦ binaryKLDiv μ y) μ'`
for `0 ≤ ε`, `0 ≤ μ ≤ μ'`, and `μ' ∈ Set.Ioo 0 1`. -/
theorem deriv_privateTransportDiv_second_le_deriv_binaryKLDiv {ε μ μ' : ℝ} (hε : 0 ≤ ε)
    (hμ₀ : 0 ≤ μ) (hμ : μ ≤ μ') (hμ' : μ' ∈ Set.Ioo 0 1) :
    deriv (fun y : ℝ ↦ privateTransportDiv ε μ y) μ' ≤
      deriv (fun y : ℝ ↦ binaryKLDiv μ y) μ' := by
  rw [deriv_privateTransportDiv_second hε hμ₀ hμ hμ',
    privateTransportDivDerivSecond_eq_div ε μ hμ', deriv_binaryKLDiv_right μ hμ']
  exact div_le_div_of_nonneg_right (sub_le_sub_left (le_max_left μ _) μ')
    (mul_pos hμ'.1 (sub_pos.mpr hμ'.2)).le
/-- Right-derivative upper bound `derivWithin (fun y ↦ privateTransportDiv ε μ y) (Set.Ico μ 1) μ' ≤
1 / (1 - μ')` for all `0 ≤ ε` and `0 ≤ μ ≤ μ' < 1`. -/
theorem derivWithin_privateTransportDiv_second_le {ε μ μ' : ℝ} (hε : 0 ≤ ε) (hμ₀ : 0 ≤ μ)
    (hμ : μ ≤ μ') (hμ' : μ' < 1) :
    derivWithin (fun y : ℝ ↦ privateTransportDiv ε μ y) (Set.Ico μ 1) μ' ≤ 1 / (1 - μ') := by
  have h_uniq : UniqueDiffWithinAt ℝ (Set.Ico μ 1) μ' := uniqueDiffOn_Ico μ 1 μ' ⟨hμ, hμ'⟩
  rw [(hasDerivWithinAt_privateTransportDiv_second_Ico hε hμ₀ hμ hμ').derivWithin h_uniq]
  exact privateTransportDivDerivSecond_le ε hμ₀ hμ hμ'
/-- Second-argument derivative bound `deriv (fun y ↦ privateTransportDiv ε μ y) μ' ≤ 1 / (1 - μ')`
for all `0 ≤ ε` and `0 ≤ μ ≤ μ' < 1`. -/
theorem deriv_privateTransportDiv_second_le {ε μ μ' : ℝ} (hε : 0 ≤ ε) (hμ₀ : 0 ≤ μ)
    (hμ : μ ≤ μ') (hμ' : μ' < 1) :
    deriv (fun y : ℝ ↦ privateTransportDiv ε μ y) μ' ≤ 1 / (1 - μ') := by
  by_cases hμ'0 : μ' = 0
  · subst hμ'0; obtain rfl : μ = 0 := le_antisymm hμ hμ₀
    have hd0 : deriv (fun y : ℝ ↦ privateTransportDiv ε 0 y) 0 = 0 := by
      refine IsLocalMin.deriv_eq_zero ?_
      filter_upwards with y; rw [privateTransportDiv_self ⟨le_rfl, zero_le_one⟩]
      exact privateTransportDiv_nonneg ε 0 y
    rw [hd0]; norm_num
  · rw [deriv_privateTransportDiv_second hε hμ₀ hμ
      ⟨lt_of_le_of_ne (hμ₀.trans hμ) (Ne.symm hμ'0), hμ'⟩]
    exact privateTransportDivDerivSecond_le ε hμ₀ hμ hμ'
/-- Monotonicity of `y ↦ privateTransportDiv ε μ y` on `Set.Icc μ 1` for `0 ≤ ε` and
`μ ∈ Set.Icc 0 1`. -/
theorem monotoneOn_privateTransportDiv_second {ε μ : ℝ} (hε : 0 ≤ ε) (hμ : μ ∈ Set.Icc 0 1) :
    MonotoneOn (fun y : ℝ ↦ privateTransportDiv ε μ y) (Set.Icc μ 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y ↦
    privateTransportDivDerivSecond ε μ y) (convex_Icc μ 1)
    ((continuousOn_privateTransportDiv_second hε hμ).mono (Set.Icc_subset_Icc_left hμ.1))
    (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · rw [interior_Icc] at hy
    exact (hasDerivAt_privateTransportDiv_second hε hμ.1 hy.1.le
      ⟨hμ.1.trans_lt hy.1, hy.2⟩).hasDerivWithinAt
  · rw [interior_Icc] at hy
    exact privateTransportDivDerivSecond_nonneg hε hμ.1 hy.1.le hy.2
/-- Pointwise monotonicity `privateTransportDiv ε μ y₁ ≤ privateTransportDiv ε μ y₂` for `0 ≤ ε`
and `0 ≤ μ ≤ y₁ ≤ y₂ ≤ 1`. -/
theorem privateTransportDiv_le_privateTransportDiv_second {ε μ y₁ y₂ : ℝ} (hε : 0 ≤ ε)
    (hμ₀ : 0 ≤ μ) (hμy₁ : μ ≤ y₁) (hy₁₂ : y₁ ≤ y₂) (hy₂ : y₂ ≤ 1) :
    privateTransportDiv ε μ y₁ ≤ privateTransportDiv ε μ y₂ :=
  monotoneOn_privateTransportDiv_second hε ⟨hμ₀, (hμy₁.trans hy₁₂).trans hy₂⟩
    ⟨hμy₁, hy₁₂.trans hy₂⟩ ⟨hμy₁.trans hy₁₂, hy₂⟩ hy₁₂
/-- Antitonicity of `y ↦ privateTransportDiv ε μ y` on `Set.Icc 0 μ` for `0 ≤ ε` and
`μ ∈ Set.Icc 0 1`. -/
theorem antitoneOn_privateTransportDiv_second {ε μ : ℝ} (hε : 0 ≤ ε) (hμ : μ ∈ Set.Icc 0 1) :
    AntitoneOn (fun y : ℝ ↦ privateTransportDiv ε μ y) (Set.Icc 0 μ) := by
  intro y₁ hy₁ y₂ hy₂ hy₁₂; dsimp only
  rw [← privateTransportDiv_one_sub ε μ y₁, ← privateTransportDiv_one_sub ε μ y₂]
  exact monotoneOn_privateTransportDiv_second hε ⟨sub_nonneg.mpr hμ.2, sub_le_self 1 hμ.1⟩
    ⟨sub_le_sub_left hy₂.2 1, sub_le_self 1 hy₂.1⟩
    ⟨sub_le_sub_left hy₁.2 1, sub_le_self 1 hy₁.1⟩ (sub_le_sub_left hy₁₂ 1)
/-- Pointwise antitonicity `privateTransportDiv ε μ y₂ ≤ privateTransportDiv ε μ y₁` for `0 ≤ ε`
and `0 ≤ y₁ ≤ y₂ ≤ μ ≤ 1`. -/
theorem privateTransportDiv_le_privateTransportDiv_second_of_le {ε μ y₁ y₂ : ℝ} (hε : 0 ≤ ε)
    (hy₁₀ : 0 ≤ y₁) (hy₁₂ : y₁ ≤ y₂) (hy₂μ : y₂ ≤ μ) (hμ₁ : μ ≤ 1) :
    privateTransportDiv ε μ y₂ ≤ privateTransportDiv ε μ y₁ :=
  antitoneOn_privateTransportDiv_second hε ⟨(hy₁₀.trans hy₁₂).trans hy₂μ, hμ₁⟩
    ⟨hy₁₀, hy₁₂.trans hy₂μ⟩ ⟨hy₁₀.trans hy₁₂, hy₂μ⟩ hy₁₂
/-- Finite-increment lower bound on `[μStar - δ, μStar]` when `0 ≤ u ≤ μStar - δ`:
`privateTransportDiv ε u μStar - δ / (1 - μStar) ≤ privateTransportDiv ε u (μStar - δ)`. -/
theorem privateTransportDiv_sub_div_le_of_le {ε u μStar δ : ℝ} (hε : 0 ≤ ε) (hu₀ : 0 ≤ u)
    (hu : u ≤ μStar - δ) (hδ : 0 ≤ δ) (hμStar : μStar < 1) :
    privateTransportDiv ε u μStar - δ / (1 - μStar) ≤
      privateTransportDiv ε u (μStar - δ) := by
  have hle : μStar - δ ≤ μStar := sub_le_self μStar hδ
  have h1μStar : 0 < 1 - μStar := sub_pos.mpr hμStar
  have hsub : Set.Icc (μStar - δ) μStar ⊆ Set.Ico u 1 :=
    fun y hy ↦ ⟨hu.trans hy.1, hy.2.trans_lt hμStar⟩
  have hdiff : ∀ y ∈ Set.Icc (μStar - δ) μStar,
      HasDerivWithinAt (fun w : ℝ ↦ privateTransportDiv ε u w)
        (privateTransportDivDerivSecond ε u y) (Set.Icc (μStar - δ) μStar) y :=
    fun y hy ↦ (hasDerivWithinAt_privateTransportDiv_second_Ico hε hu₀ (hu.trans hy.1)
      (hy.2.trans_lt hμStar)).mono hsub
  have hbound : ∀ y ∈ Set.Icc (μStar - δ) μStar,
      ‖privateTransportDivDerivSecond ε u y‖ ≤ 1 / (1 - μStar) := by
    intro y hy
    rw [Real.norm_eq_abs, abs_of_nonneg
      (privateTransportDivDerivSecond_nonneg hε hu₀ (hu.trans hy.1) (hy.2.trans_lt hμStar))]
    exact (privateTransportDivDerivSecond_le ε hu₀ (hu.trans hy.1) (hy.2.trans_lt hμStar)).trans
      (one_div_le_one_div_of_le h1μStar (sub_le_sub_left hy.2 1))
  have hmvt := (convex_Icc (μStar - δ) μStar).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff hbound ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
  simp only [Real.norm_eq_abs, sub_sub_cancel, abs_of_nonneg hδ, one_div_mul_eq_div] at hmvt
  linarith [le_abs_self (privateTransportDiv ε u μStar - privateTransportDiv ε u (μStar - δ))]
/-- Global finite-increment lower bound across all `u ∈ Set.Icc 0 1`: for `0 ≤ ε`, `0 ≤ δ ≤ μStar`,
and `μStar < 1`,
`privateTransportDiv ε u μStar - δ / (1 - μStar) ≤ privateTransportDiv ε u (μStar - δ)`. -/
theorem privateTransportDiv_sub_div_le {ε u μStar δ : ℝ} (hε : 0 ≤ ε) (hu : u ∈ Set.Icc 0 1)
    (hδ : 0 ≤ δ) (hδμ : δ ≤ μStar) (hμStar : μStar < 1) :
    privateTransportDiv ε u μStar - δ / (1 - μStar) ≤
      privateTransportDiv ε u (μStar - δ) := by
  have h1μStar : 0 < 1 - μStar := sub_pos.mpr hμStar
  rcases le_or_gt u (μStar - δ) with hle | hgt
  · exact privateTransportDiv_sub_div_le_of_le hε hu.1 hle hδ hμStar
  · rcases le_or_gt μStar u with hge | hmid
    · have h_anti := privateTransportDiv_le_privateTransportDiv_second_of_le hε
        (sub_nonneg.mpr hδμ) (sub_le_self μStar hδ) hge hu.2
      linarith [div_nonneg hδ h1μStar.le]
    · have h_zero := privateTransportDiv_sub_div_le_of_le hε hu.1
        (show u ≤ μStar - (μStar - u) by linarith) (sub_nonneg.mpr hmid.le) hμStar
      rw [sub_sub_cancel, privateTransportDiv_self hu] at h_zero
      have h_div : (μStar - u) / (1 - μStar) ≤ δ / (1 - μStar) :=
        div_le_div_of_nonneg_right (by linarith) h1μStar.le
      linarith [privateTransportDiv_nonneg ε u (μStar - δ)]
/-- Post-convergence sublevel implication: for `0 < ε`, `u ∈ Set.Icc 0 1`, `0 ≤ δ ≤ μStar < 1`,
`μ_i ≤ μStar`, and `0 ≤ η`, if
`privateTransportDiv ε u (μStar - δ) ≤ privateTransportDiv ε μ_i μStar - δ / (1 - μStar) - η`,
then `μ_i + η / ε ≤ u`. -/
theorem le_of_privateTransportDiv_sub_le {ε μ_i u μStar δ η : ℝ} (hε : 0 < ε)
    (hu : u ∈ Set.Icc 0 1) (hδ : 0 ≤ δ) (hδμ : δ ≤ μStar) (hμStar : μStar < 1)
    (hμ_i : μ_i ≤ μStar) (hη : 0 ≤ η)
    (hle : privateTransportDiv ε u (μStar - δ) ≤
      privateTransportDiv ε μ_i μStar - δ / (1 - μStar) - η) :
    μ_i + η / ε ≤ u := by
  have h_pert := privateTransportDiv_sub_div_le hε.le hu hδ hδμ hμStar
  exact add_div_le_of_privateTransportDiv_le_sub hε ⟨hδ.trans hδμ, hμStar.le⟩ hμ_i hη (by linarith)

/-! ### 5. DP-KLUCB Confidence-Set Calculus -/

/-- Confidence set `{μ ∈ Set.Icc 0 1 | privateTransportDiv ε u μ ≤ B}` defining the DP-KLUCB
index. -/
def klucbSet (ε u B : ℝ) : Set ℝ := {μ ∈ Set.Icc 0 1 | privateTransportDiv ε u μ ≤ B}
/-- Definitional unfolding of `klucbSet`. -/
theorem klucbSet_def (ε u B : ℝ) :
    klucbSet ε u B = {μ ∈ Set.Icc 0 1 | privateTransportDiv ε u μ ≤ B} := rfl
/-- Self-membership `u ∈ klucbSet ε u B` whenever `u ∈ Set.Icc 0 1` and `0 ≤ B`. -/
theorem self_mem_klucbSet (ε : ℝ) {u B : ℝ} (hu : u ∈ Set.Icc 0 1) (hB : 0 ≤ B) :
    u ∈ klucbSet ε u B := ⟨hu, (privateTransportDiv_self hu).trans_le hB⟩
/-- Compactness of `klucbSet ε u B` for `0 ≤ ε` and `u ∈ Set.Icc 0 1`. -/
theorem isCompact_klucbSet {ε u : ℝ} (hε : 0 ≤ ε) (hu : u ∈ Set.Icc 0 1) (B : ℝ) :
    IsCompact (klucbSet ε u B) := by
  have hclosed : IsClosed (klucbSet ε u B) := by
    have heq : klucbSet ε u B =
        Set.Icc 0 1 ∩ (fun μ ↦ privateTransportDiv ε u μ) ⁻¹' Set.Iic B := rfl
    rw [heq]
    exact (continuousOn_privateTransportDiv_second hε hu).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  exact isCompact_Icc.of_isClosed_subset hclosed fun _ h ↦ h.1
/-- Maximum attainment for the DP-KLUCB confidence set: for `0 ≤ ε`, `u ∈ Set.Icc 0 1`, and
`0 ≤ B`, `klucbSet ε u B` has a greatest element. -/
theorem exists_isGreatest_klucbSet {ε u B : ℝ} (hε : 0 ≤ ε) (hu : u ∈ Set.Icc 0 1)
    (hB : 0 ≤ B) :
    ∃ μMax, IsGreatest (klucbSet ε u B) μMax :=
  (isCompact_klucbSet hε hu B).exists_isGreatest ⟨u, self_mem_klucbSet ε hu hB⟩
/-- DP-KLUCB index $\sup \{\mu \in [0, 1] : \mathrm{d}_\epsilon([x]_0^1, \mu) \le B\}$. -/
noncomputable def klucbScore (ε x B : ℝ) : ℝ := sSup (klucbSet ε (unitClip x) B)
/-- Definitional unfolding of `klucbScore`. -/
theorem klucbScore_def (ε x B : ℝ) : klucbScore ε x B = sSup (klucbSet ε (unitClip x) B) := rfl
/-- On `u ∈ Set.Icc 0 1`, `klucbScore ε u B = sSup (klucbSet ε u B)`. -/
theorem klucbScore_of_mem_Icc (ε : ℝ) {u : ℝ} (hu : u ∈ Set.Icc 0 1) (B : ℝ) :
    klucbScore ε u B = sSup (klucbSet ε u B) := by rw [klucbScore_def, unitClip_of_mem_Icc hu]
/-- Attainment of the supremum `IsGreatest (klucbSet ε (unitClip x) B) (klucbScore ε x B)` for
`0 ≤ ε`, `x : ℝ`, and `0 ≤ B`. -/
theorem isGreatest_klucbScore {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    IsGreatest (klucbSet ε (unitClip x) B) (klucbScore ε x B) := by
  obtain ⟨μMax, hMax⟩ := exists_isGreatest_klucbSet hε (unitClip_mem_Icc x) hB
  rwa [klucbScore_def, hMax.csSup_eq]
/-- Membership `klucbScore ε x B ∈ Set.Icc 0 1` for `0 ≤ ε`, `x : ℝ`, and `0 ≤ B`. -/
theorem klucbScore_mem_Icc {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    klucbScore ε x B ∈ Set.Icc 0 1 := (isGreatest_klucbScore hε x hB).1.1
/-- Optimism relative to the clipped estimate: `unitClip x ≤ klucbScore ε x B` for `0 ≤ ε` and
`0 ≤ B`. -/
theorem unitClip_le_klucbScore {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    unitClip x ≤ klucbScore ε x B :=
  (isGreatest_klucbScore hε x hB).2 (self_mem_klucbSet ε (unitClip_mem_Icc x) hB)
/-- Feasibility `privateTransportDiv ε (unitClip x) (klucbScore ε x B) ≤ B` at the attained
maximizer for `0 ≤ ε` and `0 ≤ B`. -/
theorem privateTransportDiv_klucbScore_le {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    privateTransportDiv ε (unitClip x) (klucbScore ε x B) ≤ B :=
  (isGreatest_klucbScore hε x hB).1.2
/-- Exact superlevel characterization of `klucbScore`: for `0 ≤ ε`, `x : ℝ`, `0 ≤ B`, and
`y ∈ Set.Icc 0 1`, `y ≤ klucbScore ε x B ↔ y ≤ unitClip x ∨
privateTransportDiv ε (unitClip x) y ≤ B`. -/
theorem le_klucbScore_iff {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) {B y : ℝ} (hB : 0 ≤ B)
    (hy : y ∈ Set.Icc 0 1) :
    y ≤ klucbScore ε x B ↔ y ≤ unitClip x ∨ privateTransportDiv ε (unitClip x) y ≤ B := by
  have hG := isGreatest_klucbScore hε x hB
  refine ⟨fun hle ↦ ?_, fun h ↦ ?_⟩
  · rcases le_or_gt y (unitClip x) with hyu | huy
    · exact Or.inl hyu
    · exact Or.inr ((privateTransportDiv_le_privateTransportDiv_second hε (unitClip_nonneg x)
        huy.le hle hG.1.1.2).trans hG.1.2)
  · rcases h with hyu | hdiv
    · exact hyu.trans (unitClip_le_klucbScore hε x hB)
    · exact hG.2 ⟨hy, hdiv⟩
/-- Exact strict sublevel characterization of `klucbScore`: for `0 ≤ ε`, `x : ℝ`, `0 ≤ B`, and
`y ∈ Set.Icc 0 1`, `klucbScore ε x B < y ↔ unitClip x < y ∧
B < privateTransportDiv ε (unitClip x) y`. -/
theorem klucbScore_lt_iff {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) {B y : ℝ} (hB : 0 ≤ B)
    (hy : y ∈ Set.Icc 0 1) :
    klucbScore ε x B < y ↔ unitClip x < y ∧ B < privateTransportDiv ε (unitClip x) y := by
  rw [← not_le, le_klucbScore_iff hε x hB hy, not_or, not_le, not_le]
private lemma continuous_comp_unitClip {D : ℝ → ℝ → ℝ}
    (hD : ContinuousOn (fun p : ℝ × ℝ ↦ D p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) :
    Continuous (fun p : ℝ × ℝ ↦ D (unitClip p.1) (unitClip p.2)) := by
  have hg : Continuous (fun p : ℝ × ℝ ↦ (unitClip p.1, unitClip p.2)) :=
    (continuous_unitClip.comp continuous_fst).prodMk (continuous_unitClip.comp continuous_snd)
  exact hD.comp_continuous hg fun p ↦ ⟨unitClip_mem_Icc p.1, unitClip_mem_Icc p.2⟩
/-- Joint continuity of `(x, y) ↦ privateTransportDiv ε (unitClip x) (unitClip y)` on `ℝ × ℝ`
for `0 ≤ ε`. -/
theorem continuous_privateTransportDiv_unitClip {ε : ℝ} (hε : 0 ≤ ε) :
    Continuous (fun p : ℝ × ℝ ↦ privateTransportDiv ε (unitClip p.1) (unitClip p.2)) :=
  continuous_comp_unitClip (continuousOn_privateTransportDiv hε)
/-- Joint Borel measurability of `(x, y) ↦ privateTransportDiv ε (unitClip x) (unitClip y)` on
`ℝ × ℝ` for `0 ≤ ε`. -/
theorem measurable_privateTransportDiv_unitClip {ε : ℝ} (hε : 0 ≤ ε) :
    Measurable (fun p : ℝ × ℝ ↦ privateTransportDiv ε (unitClip p.1) (unitClip p.2)) :=
  (continuous_privateTransportDiv_unitClip hε).measurable
/-- Vanishing `klucbScore ε x B = 0` when `B < 0`. -/
theorem klucbScore_eq_zero_of_neg (ε x : ℝ) {B : ℝ} (hB : B < 0) : klucbScore ε x B = 0 := by
  have hempty : klucbSet ε (unitClip x) B = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦
      hB.not_ge ((privateTransportDiv_nonneg ε (unitClip x) μ).trans hμ.2)
  simp [klucbScore_def, hempty]
/-- Monotonicity of `x ↦ klucbScore ε x B` on `ℝ` for `0 ≤ ε` and all `B : ℝ`. -/
theorem monotone_klucbScore {ε : ℝ} (hε : 0 ≤ ε) (B : ℝ) :
    Monotone (fun x : ℝ ↦ klucbScore ε x B) := by
  by_cases hB : 0 ≤ B
  · intro x₁ x₂ hx
    have hG₁ := isGreatest_klucbScore hε x₁ hB
    have hG₂ := isGreatest_klucbScore hε x₂ hB
    have hu : unitClip x₁ ≤ unitClip x₂ := monotone_unitClip hx
    rcases le_or_gt (klucbScore ε x₁ B) (unitClip x₂) with hle | hgt
    · exact hle.trans (unitClip_le_klucbScore hε x₂ hB)
    · refine hG₂.2 ⟨hG₁.1.1, ?_⟩
      exact (antitoneOn_privateTransportDiv_first hε hG₁.1.1 ⟨unitClip_nonneg x₁, hu.trans hgt.le⟩
        ⟨unitClip_nonneg x₂, hgt.le⟩ hu).trans hG₁.1.2
  · intro x₁ x₂ _
    simp [klucbScore_eq_zero_of_neg ε _ (not_le.mp hB)]
/-- Borel measurability of `x ↦ klucbScore ε x B` on `ℝ` for `0 ≤ ε` and all `B : ℝ`. -/
theorem measurable_klucbScore {ε : ℝ} (hε : 0 ≤ ε) (B : ℝ) :
    Measurable (fun x : ℝ ↦ klucbScore ε x B) :=
  (monotone_klucbScore hε B).measurable
private lemma continuous_first_unitClip_fst {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun p : ℝ × ℝ ↦ g (unitClip p.1)) :=
  hg.comp (continuous_unitClip.comp continuous_fst)
/-- Joint Borel measurability of `(x, B) ↦ klucbScore ε x B` on `ℝ × ℝ` for `0 ≤ ε`. -/
theorem measurable_klucbScore_uncurry {ε : ℝ} (hε : 0 ≤ ε) :
    Measurable (fun p : ℝ × ℝ ↦ klucbScore ε p.1 p.2) := by
  refine measurable_of_Iio fun a ↦ ?_
  have hmem (p : ℝ × ℝ) : klucbScore ε p.1 p.2 ∈ Set.Icc 0 1 := by
    rcases lt_or_ge p.2 0 with hneg | hnn
    · rw [klucbScore_eq_zero_of_neg ε p.1 hneg]; exact ⟨le_rfl, zero_le_one⟩
    · exact klucbScore_mem_Icc hε p.1 hnn
  by_cases ha0 : a ≤ 0
  · convert MeasurableSet.empty
    exact Set.eq_empty_iff_forall_notMem.mpr fun p (hp : klucbScore ε p.1 p.2 < a) ↦
      (hp.trans_le ha0).not_ge (hmem p).1
  · by_cases ha1 : 1 < a
    · convert MeasurableSet.univ
      exact Set.eq_univ_iff_forall.mpr fun p ↦ (hmem p).2.trans_lt ha1
    · have ha_Icc : a ∈ Set.Icc 0 1 := ⟨(not_le.mp ha0).le, not_lt.mp ha1⟩
      have ha_pos : 0 < a := not_le.mp ha0
      have hset : (fun p : ℝ × ℝ ↦ klucbScore ε p.1 p.2) ⁻¹' Set.Iio a =
          {p : ℝ × ℝ | p.2 < 0} ∪ ({p : ℝ × ℝ | 0 ≤ p.2} ∩
            ({p : ℝ × ℝ | unitClip p.1 < a} ∩
              {p : ℝ × ℝ | p.2 < privateTransportDiv ε (unitClip p.1) a})) := by
        ext p; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_inter_iff,
          Set.mem_ofPred]
        rcases lt_or_ge p.2 0 with hneg | hnn
        · simp [klucbScore_eq_zero_of_neg ε p.1 hneg, ha_pos, hneg, not_le_of_gt hneg]
        · simp [not_lt_of_ge hnn, hnn, klucbScore_lt_iff hε p.1 hnn ha_Icc]
      rw [hset]
      exact (isOpen_lt continuous_snd continuous_const).measurableSet.union
        ((isClosed_le continuous_const continuous_snd).measurableSet.inter
          ((isOpen_lt (continuous_unitClip.comp continuous_fst)
            continuous_const).measurableSet.inter
            (isOpen_lt continuous_snd (continuous_first_unitClip_fst
              (continuous_privateTransportDiv_first hε ha_Icc))).measurableSet))
/-- Monotonicity of `klucbScore ε x B` in the bonus threshold `B` for `0 ≤ ε` and `0 ≤ B₁ ≤ B₂`. -/
theorem klucbScore_mono_right {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁)
    (hB : B₁ ≤ B₂) :
    klucbScore ε x B₁ ≤ klucbScore ε x B₂ :=
  (isGreatest_klucbScore hε x (hB₁.trans hB)).2
    ⟨(klucbScore_mem_Icc hε x hB₁), (privateTransportDiv_klucbScore_le hε x hB₁).trans hB⟩

end Papers.arxiv_2505_05613

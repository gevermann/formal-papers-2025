module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Steven D Miller,
"The Kelly Criterion And Utility Function Optimisation For Stochastic Binary Games:
Submartingale And Supermartingale Regimes", arXiv:2502.16859 (v1),
https://arxiv.org/abs/2502.16859. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2502_16859.BinaryGame
public import Papers.arxiv_2502_16859.KellyUtility

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.BorelCantelli

/-!
# Filtration, Martingale Regimes, and Critical-Fraction Oscillation

This module formalizes the pre-trial natural filtration, conditional expectation identities,
conditional Jensen lower bound, submartingale/supermartingale/martingale regime classifications,
and critical-fraction oscillation theorem from Section 3 (Remark 3.10(3), lines 494–498) and
Section 4 (Theorem 4.1, lines 627–724) of Steven D Miller, *The Kelly Criterion And Utility
Function Optimisation For Stochastic Binary Games: Submartingale And Supermartingale Regimes*
(`arXiv:2502.16859v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Pre-trial filtration, adaptedness, and step independence**:
  `logKellyWealth`, `kellyFiltration`, `measurable_of_lt_kellyFiltration`,
  `stronglyAdapted_kellyWealth`, `stronglyAdapted_kellyBet`, `stronglyAdapted_logKellyWealth`,
  `indep_kellyFiltration_step`, `condExp_comp_kellyFiltration_step`.
- **One-step conditional expectations and conditional Jensen lower bound**:
  `integrable_logKellyWealth`, `condExp_kellyWealth_succ`, `condExp_kellyWealth_sub_eq`,
  `condExp_logKellyWealth_succ`, `condExp_logKellyWealth_sub_eq`,
  `kellyWealth_mul_exp_kellyUtility_le_condExp`, `ae_pos_condExp_kellyWealth_succ`,
  `condExp_logKellyWealth_succ_le_log_condExp`, `logKellyWealth_add_kellyUtility_le_log_condExp`.
- **Submartingale, supermartingale, and martingale regimes**:
  `kellyWealth_le_condExp_succ`, `submartingale_kellyWealth`,
  `submartingale_kellyWealth_of_mem_Ioo_criticalFraction`, `submartingale_logKellyWealth`,
  `submartingale_logKellyWealth_of_mem_Icc_criticalFraction`, `supermartingale_logKellyWealth`,
  `supermartingale_logKellyWealth_of_mem_Ioo_criticalFraction`, `martingale_logKellyWealth`,
  `martingale_logKellyWealth_criticalFraction`, `martingale_logKellyWealth_zero`,
  `supermartingale_kellyWealth_of_le_half`, `martingale_kellyWealth_of_fair`,
  `martingale_kellyWealth_zero`, `not_supermartingale_kellyWealth_of_pos`,
  `errata_thm_4_1_not_supermartingale_kellyWealth`,
  `nine_tenths_mem_Ioo_criticalFraction_three_fifths`,
  `errata_thm_4_1_not_supermartingale_three_fifths`,
  `errata_thm_4_1_not_martingale_kellyWealth_criticalFraction`,
  `errata_thm_4_1_not_martingale_three_fifths`.
- **Critical-fraction oscillation between `0` and `∞`**:
  `ae_not_exists_tendsto_logKellyWealth_criticalFraction`,
  `ae_not_bddAbove_and_not_bddBelow_logKellyWealth_criticalFraction`,
  `ae_frequently_gt_and_frequently_lt_kellyWealth_criticalFraction`,
  `ae_limsup_eq_top_and_liminf_eq_zero_kellyWealth_criticalFraction`.

## Source correspondence

- **Section 4 filtration & Theorem 4.1 proof eqs. `(4.7)`–`(4.13)`**
  (`KELLYBINARYFINAL.tex:627-691`): `kellyFiltration`, `stronglyAdapted_kellyWealth`,
  `stronglyAdapted_kellyBet`, `logKellyWealth`, `stronglyAdapted_logKellyWealth`,
  `indep_kellyFiltration_step`, `condExp_kellyWealth_succ`, `condExp_logKellyWealth_succ`,
  `condExp_logKellyWealth_succ_le_log_condExp`, `logKellyWealth_add_kellyUtility_le_log_condExp`,
  `kellyWealth_mul_exp_kellyUtility_le_condExp`.
- **Theorem 4.1(1) (`(4.4)`, `KELLYBINARYFINAL.tex:647-650, 692-701`)**:
  `kellyWealth_le_condExp_succ`, `submartingale_kellyWealth`,
  `submartingale_kellyWealth_of_mem_Ioo_criticalFraction`, `submartingale_logKellyWealth`,
  `submartingale_logKellyWealth_of_mem_Icc_criticalFraction`.
- **Theorem 4.1(2)–(3) (`(4.5)`–`(4.6)`, `KELLYBINARYFINAL.tex:651-659, 702-724`)**:
  `supermartingale_logKellyWealth`, `supermartingale_logKellyWealth_of_mem_Ioo_criticalFraction`,
  `martingale_logKellyWealth`, `martingale_logKellyWealth_criticalFraction`,
  `martingale_logKellyWealth_zero` (log-wealth regimes), `supermartingale_kellyWealth_of_le_half`,
  `martingale_kellyWealth_of_fair`, `martingale_kellyWealth_zero` (arithmetic-wealth regimes), and
  `errata_thm_4_1_not_supermartingale_kellyWealth`,
  `errata_thm_4_1_not_martingale_kellyWealth_criticalFraction`.
- **Remark 3.10(3) (`KELLYBINARYFINAL.tex:494-498`)**:
  `ae_not_bddAbove_and_not_bddBelow_logKellyWealth_criticalFraction`,
  `ae_frequently_gt_and_frequently_lt_kellyWealth_criticalFraction`,
  `ae_limsup_eq_top_and_liminf_eq_zero_kellyWealth_criticalFraction`.
-/

@[expose] public section

namespace Papers.arxiv_2502_16859

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Logarithmic wealth, pre-trial filtration, adaptedness, and step independence -/

section LogWealthPointwise

variable {Ω : Type*}

/-- Logarithmic wealth process `Real.log (kellyWealth W₀ F Z n ω)` after `n` binary trials. -/
noncomputable def logKellyWealth (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.log (kellyWealth W₀ F Z n ω)

lemma logKellyWealth_def (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    logKellyWealth W₀ F Z n ω = Real.log (kellyWealth W₀ F Z n ω) :=
  rfl

@[simp, grind =]
lemma logKellyWealth_zero (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) (ω : Ω) :
    logKellyWealth W₀ F Z 0 ω = Real.log W₀ := by
  simp [logKellyWealth_def]

/-- Pointwise additive recursion for `logKellyWealth` when `0 < W₀`, `|F| < 1`, and the first
`n + 1` outcomes lie in `{1, -1}`. -/
theorem logKellyWealth_succ {W₀ F : ℝ} {Z : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hW₀ : 0 < W₀) (hF : |F| < 1) (hZ : ∀ i < n + 1, Z i ω = 1 ∨ Z i ω = -1) :
    logKellyWealth W₀ F Z (n + 1) ω =
      logKellyWealth W₀ F Z n ω + Real.log (1 + F * Z n ω) := by
  obtain ⟨hF1, hF2⟩ := abs_lt.mp hF
  have hWn : 0 < kellyWealth W₀ F Z n ω :=
    kellyWealth_pos hW₀ hF fun i hi ↦ hZ i (Nat.lt_succ_of_lt hi)
  have hstep : 0 < 1 + F * Z n ω := by
    rcases hZ n (Nat.lt_succ_self n) with h1 | hneg1
    · rw [h1]; linarith
    · rw [hneg1]; linarith
  rw [logKellyWealth_def, kellyWealth_succ_mul, Real.log_mul hWn.ne' hstep.ne',
    ← logKellyWealth_def]

/-- Pointwise sum representation of `logKellyWealth` over `0, ..., n - 1` when `0 < W₀`, `|F| < 1`,
and the first `n` outcomes lie in `{1, -1}`. -/
theorem logKellyWealth_eq_add_sum {W₀ F : ℝ} {Z : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hW₀ : 0 < W₀) (hF : |F| < 1) (hZ : ∀ i < n, Z i ω = 1 ∨ Z i ω = -1) :
    logKellyWealth W₀ F Z n ω =
      Real.log W₀ + ∑ i ∈ Finset.range n, Real.log (1 + F * Z i ω) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [logKellyWealth_succ hW₀ hF hZ, ih fun i hi ↦ hZ i (Nat.lt_succ_of_lt hi),
      Finset.sum_range_succ, add_assoc]

/-- Pointwise norm bound on `logKellyWealth` when `0 < W₀`, `|F| < 1`, and the first `n` outcomes
lie in `{1, -1}`. -/
theorem norm_logKellyWealth_le {W₀ F : ℝ} {Z : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hW₀ : 0 < W₀) (hF : |F| < 1) (hZ : ∀ i < n, Z i ω = 1 ∨ Z i ω = -1) :
    ‖logKellyWealth W₀ F Z n ω‖ ≤
      |Real.log W₀| + n * max |Real.log (1 + F)| |Real.log (1 - F)| := by
  rw [logKellyWealth_eq_add_sum hW₀ hF hZ, Real.norm_eq_abs]
  have hsum : |∑ i ∈ Finset.range n, Real.log (1 + F * Z i ω)| ≤
      n * max |Real.log (1 + F)| |Real.log (1 - F)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ i ∈ Finset.range n, |Real.log (1 + F * Z i ω)|
        ≤ ∑ _i ∈ Finset.range n, max |Real.log (1 + F)| |Real.log (1 - F)| := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rcases hZ i (Finset.mem_range.mp hi) with h1 | hneg1
          · simp [h1]
          · rw [hneg1, mul_neg_one, ← sub_eq_add_neg]
            exact le_max_right _ _
      _ = n * max |Real.log (1 + F)| |Real.log (1 - F)| := by simp
  linarith [abs_add_le (Real.log W₀) (∑ i ∈ Finset.range n, Real.log (1 + F * Z i ω))]

/-- Exponential recovery `exp (logKellyWealth W₀ F Z n ω) = kellyWealth W₀ F Z n ω` when `0 < W₀`,
`|F| < 1`, and the first `n` outcomes lie in `{1, -1}`. -/
theorem exp_logKellyWealth {W₀ F : ℝ} {Z : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hW₀ : 0 < W₀) (hF : |F| < 1) (hZ : ∀ i < n, Z i ω = 1 ∨ Z i ω = -1) :
    Real.exp (logKellyWealth W₀ F Z n ω) = kellyWealth W₀ F Z n ω :=
  Real.exp_log (kellyWealth_pos hW₀ hF hZ)

end LogWealthPointwise

section FiltrationAndAdapted

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Pre-trial natural filtration of a measurable trial sequence `Z : ℕ → Ω → ℝ`, whose time-`n`
σ-algebra `⨆ i < n, MeasurableSpace.comap (Z i) inferInstance` is generated by the outcomes
`Z 0, ..., Z (n - 1)` observed prior to trial `n`. -/
def kellyFiltration (Z : ℕ → Ω → ℝ) (hZm : ∀ i, Measurable (Z i)) : Filtration ℕ mΩ where
  seq n := ⨆ i < n, MeasurableSpace.comap (Z i) inferInstance
  mono' _ _ hmn := biSup_mono fun _ hi ↦ hi.trans_le hmn
  le' _ := iSup₂_le fun i _ ↦ (hZm i).comap_le

lemma kellyFiltration_def (Z : ℕ → Ω → ℝ) (hZm : ∀ i, Measurable (Z i)) (n : ℕ) :
    kellyFiltration Z hZm n = ⨆ i < n, MeasurableSpace.comap (Z i) inferInstance :=
  rfl

@[simp, grind =]
lemma kellyFiltration_zero (Z : ℕ → Ω → ℝ) (hZm : ∀ i, Measurable (Z i)) :
    kellyFiltration Z hZm 0 = ⊥ := by
  simp [kellyFiltration_def]

/-- Every outcome `Z i` with `i < n` is measurable with respect to `kellyFiltration Z hZm n`. -/
theorem measurable_of_lt_kellyFiltration {Z : ℕ → Ω → ℝ} (hZm : ∀ i, Measurable (Z i))
    {i n : ℕ} (hi : i < n) :
    Measurable[kellyFiltration Z hZm n, inferInstance] (Z i) := by
  rw [kellyFiltration_def]
  exact (comap_measurable (Z i)).mono (le_iSup₂_of_le i hi le_rfl) le_rfl

/-- The proportional-betting wealth process `kellyWealth W₀ F Z` is strongly adapted to the
pre-trial filtration `kellyFiltration Z hZm`. -/
theorem stronglyAdapted_kellyWealth (W₀ F : ℝ) {Z : ℕ → Ω → ℝ} (hZm : ∀ i, Measurable (Z i)) :
    StronglyAdapted (kellyFiltration Z hZm) (kellyWealth W₀ F Z) := by
  intro n
  induction n with
  | zero =>
    rw [funext (kellyWealth_zero W₀ F Z)]
    exact stronglyMeasurable_const
  | succ m ih =>
    rw [funext (kellyWealth_succ_mul W₀ F Z m)]
    have hWm : StronglyMeasurable[kellyFiltration Z hZm (m + 1)] (kellyWealth W₀ F Z m) :=
      ih.mono ((kellyFiltration Z hZm).mono (Nat.le_succ m))
    have hZm_sm : StronglyMeasurable[kellyFiltration Z hZm (m + 1)] (Z m) :=
      (measurable_of_lt_kellyFiltration hZm (Nat.lt_succ_self m)).stronglyMeasurable
    exact hWm.mul (stronglyMeasurable_const.add (hZm_sm.const_mul F))

/-- The bet-size process `kellyBet W₀ F Z` is strongly adapted to `kellyFiltration Z hZm`. -/
theorem stronglyAdapted_kellyBet (W₀ F : ℝ) {Z : ℕ → Ω → ℝ} (hZm : ∀ i, Measurable (Z i)) :
    StronglyAdapted (kellyFiltration Z hZm) (kellyBet W₀ F Z) := by
  intro n
  rw [funext (kellyBet_def W₀ F Z n)]
  exact (stronglyAdapted_kellyWealth W₀ F hZm n).const_mul F

/-- The logarithmic wealth process `logKellyWealth W₀ F Z` is strongly adapted to
`kellyFiltration Z hZm`. -/
theorem stronglyAdapted_logKellyWealth (W₀ F : ℝ) {Z : ℕ → Ω → ℝ} (hZm : ∀ i, Measurable (Z i)) :
    StronglyAdapted (kellyFiltration Z hZm) (logKellyWealth W₀ F Z) := by
  intro n
  rw [funext (logKellyWealth_def W₀ F Z n)]
  exact (Real.measurable_log.comp
    (stronglyAdapted_kellyWealth W₀ F hZm n).measurable).stronglyMeasurable

end FiltrationAndAdapted

section StepIndependence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ}

/-- Under mutually independent trial outcomes `Z`, the pre-trial σ-algebra
`kellyFiltration Z hZm n` is independent of the `n`-th outcome σ-algebra
`MeasurableSpace.comap (Z n) inferInstance`. -/
theorem indep_kellyFiltration_step (hZm : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (n : ℕ) :
    Indep (kellyFiltration Z hZm n) (MeasurableSpace.comap (Z n) inferInstance) P := by
  have hdisj : Disjoint {i : ℕ | i < n} ({n} : Set ℕ) := by simp
  have h := indep_iSup_of_disjoint (fun i ↦ (hZm i).comap_le) hindep hdisj
  simpa only [kellyFiltration_def, Set.mem_ofPred_eq, iSup_singleton] using h

/-- Under mutually independent trial outcomes `Z`, the conditional expectation of any measurable
function of `Z n` given `kellyFiltration Z hZm n` equals its unconditional expectation almost
everywhere. -/
theorem condExp_comp_kellyFiltration_step (hZm : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (n : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    P[fun ω ↦ φ (Z n ω) | kellyFiltration Z hZm n] =ᵐ[P] fun _ ↦ P[fun ω ↦ φ (Z n ω)] := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact condExp_indep_eq (hZm n).comap_le ((kellyFiltration Z hZm).le n)
    (hφ.comp (comap_measurable (Z n))).stronglyMeasurable
    (indep_kellyFiltration_step hZm hindep n).symm

end StepIndependence

/-! ### Conditional expectations of arithmetic and logarithmic wealth, and Jensen lower bound -/

private lemma one_add_mul_two_mul_sub_one_pos {F : ℝ} (hF : |F| < 1) (p : unitInterval) :
    0 < 1 + F * (2 * (p : ℝ) - 1) := by
  obtain ⟨hF1, hF2⟩ := abs_lt.mp hF
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hid : 1 + F * (2 * (p : ℝ) - 1) = (p : ℝ) * (1 + F) + (1 - (p : ℝ)) * (1 - F) := by ring
  rw [hid]
  rcases eq_or_lt_of_le hp0 with hp_zero | hp_pos
  · rw [← hp_zero]; linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos hp_pos (by linarith)) (mul_nonneg hp1 (by linarith))

private lemma kellyUtility_le_log_one_add_drift {F : ℝ} (hF : |F| < 1) (p : unitInterval) :
    kellyUtility F p ≤ Real.log (1 + F * (2 * (p : ℝ) - 1)) := by
  obtain ⟨hF1, hF2⟩ := abs_lt.mp hF
  set D := 1 + F * (2 * (p : ℝ) - 1)
  have hD : 0 < D := one_add_mul_two_mul_sub_one_pos hF p
  have h1 : 0 < 1 + F := by linarith
  have h2 : 0 < 1 - F := by linarith
  have hlog1 : Real.log (1 + F) - Real.log D ≤ (1 + F) / D - 1 := by
    rw [← Real.log_div h1.ne' hD.ne']
    exact Real.log_le_sub_one_of_pos (div_pos h1 hD)
  have hlog2 : Real.log (1 - F) - Real.log D ≤ (1 - F) / D - 1 := by
    rw [← Real.log_div h2.ne' hD.ne']
    exact Real.log_le_sub_one_of_pos (div_pos h2 hD)
  have hid : (p : ℝ) * ((1 + F) / D - 1) + (1 - (p : ℝ)) * ((1 - F) / D - 1) = 0 := by
    have hD_eq : (p : ℝ) * (1 + F) + (1 - (p : ℝ)) * (1 - F) = D := by
      dsimp only [D]; ring
    field_simp [hD.ne']
    linarith
  have hdiff : kellyUtility F p - Real.log D =
      (p : ℝ) * (Real.log (1 + F) - Real.log D) +
        (1 - (p : ℝ)) * (Real.log (1 - F) - Real.log D) := by
    rw [kellyUtility_def]; ring
  linarith [mul_le_mul_of_nonneg_left hlog1 p.2.1,
    mul_le_mul_of_nonneg_left hlog2 (sub_nonneg.mpr p.2.2)]

private lemma exp_kellyUtility_le_one_add_drift {F : ℝ} (hF : |F| < 1) (p : unitInterval) :
    Real.exp (kellyUtility F p) ≤ 1 + F * (2 * (p : ℝ) - 1) := by
  calc
    Real.exp (kellyUtility F p)
      ≤ Real.exp (Real.log (1 + F * (2 * (p : ℝ) - 1))) :=
        Real.exp_le_exp.mpr (kellyUtility_le_log_one_add_drift hF p)
    _ = 1 + F * (2 * (p : ℝ) - 1) :=
        Real.exp_log (one_add_mul_two_mul_sub_one_pos hF p)

section ConditionalExpectationsAndJensen

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} {p : unitInterval}

private lemma integrable_comp_of_hasLaw_bernoulli_pm_one {X : Ω → ℝ}
    (hX : HasLaw X Ber((1 : ℝ), (-1 : ℝ), p) P) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Integrable (fun ω ↦ φ (X ω)) P := by
  have hint : Integrable φ (P.map X) := by
    rw [hX.map_eq]
    exact integrable_bernoulliMeasure (1 : ℝ) (-1 : ℝ) p φ
  exact (integrable_map_measure hφ.aestronglyMeasurable hX.aemeasurable).mp hint

private lemma integral_comp_of_hasLaw_bernoulli_pm_one {X : Ω → ℝ}
    (hX : HasLaw X Ber((1 : ℝ), (-1 : ℝ), p) P) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    P[fun ω ↦ φ (X ω)] = (p : ℝ) * φ 1 + (1 - (p : ℝ)) * φ (-1) := by
  calc
    P[fun ω ↦ φ (X ω)] = ∫ x, φ x ∂Ber((1 : ℝ), (-1 : ℝ), p) :=
      hX.integral_comp (f := φ) hφ.aestronglyMeasurable
    _ = (p : ℝ) * φ 1 + (1 - (p : ℝ)) * φ (-1) := by
      rw [integral_bernoulliMeasure]
      simp [smul_eq_mul]

/-- Under `{1, -1}` Bernoulli marginals with `0 < W₀` and `|F| < 1`, the logarithmic wealth
`logKellyWealth W₀ F Z n` is integrable. -/
theorem integrable_logKellyWealth {W₀ F : ℝ}
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) (n : ℕ) :
    Integrable (logKellyWealth W₀ F Z n) P := by
  have : IsProbabilityMeasure P := (hZ 0).isProbabilityMeasure
  have hae_meas : AEMeasurable (logKellyWealth W₀ F Z n) P :=
    Real.measurable_log.comp_aemeasurable
      (aemeasurable_kellyWealth (fun i ↦ (hZ i).aemeasurable) W₀ F n)
  refine Integrable.of_bound hae_meas.aestronglyMeasurable
    (|Real.log W₀| + n * max |Real.log (1 + F)| |Real.log (1 - F)|) ?_
  filter_upwards [ae_forall_lt_eq_one_or_neg_one hZ n] with ω hω
  exact norm_logKellyWealth_le hW₀ hF hω

/-- Almost-everywhere additive recursion for `logKellyWealth` when `0 < W₀` and `|F| < 1`. -/
theorem ae_logKellyWealth_succ {W₀ F : ℝ}
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) (n : ℕ) :
    logKellyWealth W₀ F Z (n + 1) =ᵐ[P]
      fun ω ↦ logKellyWealth W₀ F Z n ω + Real.log (1 + F * Z n ω) := by
  filter_upwards [ae_forall_lt_eq_one_or_neg_one hZ (n + 1)] with ω hω
  exact logKellyWealth_succ hW₀ hF hω

/-- Exact one-step conditional expectation of arithmetic wealth:
`P[W(n + 1) | ℱ n] = W(n) * (1 + F * (2 * p - 1))` almost everywhere. -/
theorem condExp_kellyWealth_succ (hZm : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ F : ℝ) (n : ℕ) :
    P[kellyWealth W₀ F Z (n + 1) | kellyFiltration Z hZm n] =ᵐ[P]
      fun ω ↦ kellyWealth W₀ F Z n ω * (1 + F * (2 * (p : ℝ) - 1)) := by
  have hmul_eq : kellyWealth W₀ F Z (n + 1) =
      kellyWealth W₀ F Z n * fun ω ↦ 1 + F * Z n ω :=
    funext (kellyWealth_succ_mul W₀ F Z n)
  have hφ : Measurable fun x : ℝ ↦ 1 + F * x := by fun_prop
  have hg_int : Integrable (fun ω ↦ 1 + F * Z n ω) P :=
    integrable_comp_of_hasLaw_bernoulli_pm_one (hZ n) hφ
  have hfg_int : Integrable (kellyWealth W₀ F Z n * fun ω ↦ 1 + F * Z n ω) P :=
    hmul_eq ▸ integrable_kellyWealth hZ W₀ F (n + 1)
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (stronglyAdapted_kellyWealth W₀ F hZm n) hfg_int hg_int
  have hstep := condExp_comp_kellyFiltration_step hZm hindep n hφ
  have hint_eq : P[fun ω ↦ 1 + F * Z n ω] = 1 + F * (2 * (p : ℝ) - 1) := by
    rw [integral_comp_of_hasLaw_bernoulli_pm_one (hZ n) hφ]
    ring
  rw [hmul_eq]
  filter_upwards [hpull, hstep] with ω h1 h2
  simp only [Pi.mul_apply] at h1
  rw [h1, h2, hint_eq]

/-- Exact one-step conditional drift of arithmetic wealth:
`P[W(n + 1) - W(n) | ℱ n] = F * (2 * p - 1) * W(n)` almost everywhere. -/
theorem condExp_kellyWealth_sub_eq (hZm : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ F : ℝ) (n : ℕ) :
    P[kellyWealth W₀ F Z (n + 1) - kellyWealth W₀ F Z n | kellyFiltration Z hZm n] =ᵐ[P]
      fun ω ↦ F * (2 * (p : ℝ) - 1) * kellyWealth W₀ F Z n ω := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsub := condExp_sub (integrable_kellyWealth hZ W₀ F (n + 1))
    (integrable_kellyWealth hZ W₀ F n) (kellyFiltration Z hZm n)
  have hself : P[kellyWealth W₀ F Z n | kellyFiltration Z hZm n] = kellyWealth W₀ F Z n :=
    condExp_of_stronglyMeasurable ((kellyFiltration Z hZm).le n)
      (stronglyAdapted_kellyWealth W₀ F hZm n) (integrable_kellyWealth hZ W₀ F n)
  filter_upwards [hsub, condExp_kellyWealth_succ hZm hindep hZ W₀ F n] with ω h1 h2
  simp only [Pi.sub_apply, hself] at h1
  rw [h1, h2]
  ring

/-- Exact one-step conditional expectation of logarithmic wealth when `0 < W₀` and `|F| < 1`:
`P[log W(n + 1) | ℱ n] = log W(n) + kellyUtility F p` almost everywhere. -/
theorem condExp_logKellyWealth_succ {W₀ F : ℝ} (hZm : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) (n : ℕ) :
    P[logKellyWealth W₀ F Z (n + 1) | kellyFiltration Z hZm n] =ᵐ[P]
      fun ω ↦ logKellyWealth W₀ F Z n ω + kellyUtility F p := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hφ : Measurable fun x : ℝ ↦ Real.log (1 + F * x) := by fun_prop
  have hg_int : Integrable (fun ω ↦ Real.log (1 + F * Z n ω)) P :=
    integrable_comp_of_hasLaw_bernoulli_pm_one (hZ n) hφ
  have hf_int : Integrable (logKellyWealth W₀ F Z n) P :=
    integrable_logKellyWealth hZ hW₀ hF n
  have hcongr := condExp_congr_ae (m := kellyFiltration Z hZm n)
    (ae_logKellyWealth_succ hZ hW₀ hF n)
  have hadd := condExp_add hf_int hg_int (kellyFiltration Z hZm n)
  have hself : P[logKellyWealth W₀ F Z n | kellyFiltration Z hZm n] = logKellyWealth W₀ F Z n :=
    condExp_of_stronglyMeasurable ((kellyFiltration Z hZm).le n)
      (stronglyAdapted_logKellyWealth W₀ F hZm n) hf_int
  have hstep := condExp_comp_kellyFiltration_step hZm hindep n hφ
  have hint_eq : P[fun ω ↦ Real.log (1 + F * Z n ω)] = kellyUtility F p := by
    rw [integral_comp_of_hasLaw_bernoulli_pm_one (hZ n) hφ, kellyUtility_def]
    congr 2 <;> congr 1 <;> ring
  refine hcongr.trans ?_
  filter_upwards [hadd, hstep] with ω h1 h2
  change (P[logKellyWealth W₀ F Z n + fun ω' ↦ Real.log (1 + F * Z n ω') |
      kellyFiltration Z hZm n]) ω = logKellyWealth W₀ F Z n ω + kellyUtility F p
  rw [h1, Pi.add_apply, hself, h2, hint_eq]

/-- Exact one-step conditional increment of logarithmic wealth when `0 < W₀` and `|F| < 1`:
`P[log W(n + 1) - log W(n) | ℱ n] = kellyUtility F p` almost everywhere. -/
theorem condExp_logKellyWealth_sub_eq {W₀ F : ℝ} (hZm : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) (n : ℕ) :
    P[logKellyWealth W₀ F Z (n + 1) - logKellyWealth W₀ F Z n | kellyFiltration Z hZm n] =ᵐ[P]
      fun _ ↦ kellyUtility F p := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsub := condExp_sub (integrable_logKellyWealth hZ hW₀ hF (n + 1))
    (integrable_logKellyWealth hZ hW₀ hF n) (kellyFiltration Z hZm n)
  have hself : P[logKellyWealth W₀ F Z n | kellyFiltration Z hZm n] = logKellyWealth W₀ F Z n :=
    condExp_of_stronglyMeasurable ((kellyFiltration Z hZm).le n)
      (stronglyAdapted_logKellyWealth W₀ F hZm n) (integrable_logKellyWealth hZ hW₀ hF n)
  filter_upwards [hsub, condExp_logKellyWealth_succ hZm hindep hZ hW₀ hF n] with ω h1 h2
  simp only [Pi.sub_apply, hself] at h1
  rw [h1, h2, add_sub_cancel_left]

/-- Conditional Jensen lower bound in multiplicative form: when `0 ≤ W₀` and `|F| < 1`,
`W(n) * exp (kellyUtility F p) ≤ P[W(n + 1) | ℱ n]` almost everywhere. -/
theorem kellyWealth_mul_exp_kellyUtility_le_condExp {W₀ F : ℝ} (hZm : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 ≤ W₀) (hF : |F| < 1) (n : ℕ) :
    (fun ω ↦ kellyWealth W₀ F Z n ω * Real.exp (kellyUtility F p)) ≤ᵐ[P]
      P[kellyWealth W₀ F Z (n + 1) | kellyFiltration Z hZm n] := by
  filter_upwards [ae_kellyWealth_nonneg hZ hW₀ hF.le n,
    condExp_kellyWealth_succ hZm hindep hZ W₀ F n] with ω hWn hce
  rw [hce]
  exact mul_le_mul_of_nonneg_left (exp_kellyUtility_le_one_add_drift hF p) hWn

/-- When `0 < W₀` and `|F| < 1`, the conditional expectation
`P[kellyWealth W₀ F Z (n + 1) | kellyFiltration Z hZm n]` is almost surely strictly positive. -/
theorem ae_pos_condExp_kellyWealth_succ {W₀ F : ℝ} (hZm : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) (n : ℕ) :
    ∀ᵐ ω ∂P, 0 < P[kellyWealth W₀ F Z (n + 1) | kellyFiltration Z hZm n] ω := by
  filter_upwards [ae_kellyWealth_pos hZ hW₀ hF n,
    condExp_kellyWealth_succ hZm hindep hZ W₀ F n] with ω hWn hce
  rw [hce]
  exact mul_pos hWn (one_add_mul_two_mul_sub_one_pos hF p)

/-- Conditional Jensen inequality for logarithmic wealth: when `0 < W₀` and `|F| < 1`,
`log W(n) + kellyUtility F p ≤ log (P[W(n + 1) | ℱ n])` almost everywhere. -/
theorem logKellyWealth_add_kellyUtility_le_log_condExp {W₀ F : ℝ} (hZm : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) (n : ℕ) :
    ∀ᵐ ω ∂P, logKellyWealth W₀ F Z n ω + kellyUtility F p ≤
      Real.log (P[kellyWealth W₀ F Z (n + 1) | kellyFiltration Z hZm n] ω) := by
  have hdrift_pos := one_add_mul_two_mul_sub_one_pos hF p
  filter_upwards [ae_kellyWealth_pos hZ hW₀ hF n,
    condExp_kellyWealth_succ hZm hindep hZ W₀ F n] with ω hWn hce
  rw [hce, Real.log_mul hWn.ne' hdrift_pos.ne', ← logKellyWealth_def]
  exact add_le_add_right (kellyUtility_le_log_one_add_drift hF p) _

/-- Conditional Jensen inequality in expectation-of-log form: when `0 < W₀` and `|F| < 1`,
`P[log W(n + 1) | ℱ n] ≤ log (P[W(n + 1) | ℱ n])` almost everywhere. -/
theorem condExp_logKellyWealth_succ_le_log_condExp {W₀ F : ℝ} (hZm : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) (n : ℕ) :
    ∀ᵐ ω ∂P, P[logKellyWealth W₀ F Z (n + 1) | kellyFiltration Z hZm n] ω ≤
      Real.log (P[kellyWealth W₀ F Z (n + 1) | kellyFiltration Z hZm n] ω) := by
  filter_upwards [condExp_logKellyWealth_succ hZm hindep hZ hW₀ hF n,
    logKellyWealth_add_kellyUtility_le_log_condExp hZm hindep hZ hW₀ hF n] with ω h1 h2
  rwa [h1]

end ConditionalExpectationsAndJensen

/-! ### Submartingale, supermartingale, and martingale regimes -/

section MartingaleRegimes

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} {p : unitInterval}

/-- One-step submartingale inequality `W(n) ≤ P[W(n + 1) | ℱ n]` almost everywhere for nonnegative
initial wealth `0 ≤ W₀`, betting fraction `F ∈ [0, 1]`, and win probability `1 / 2 ≤ p`. -/
theorem kellyWealth_le_condExp_succ {W₀ F : ℝ} (hZm : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 ≤ W₀) (hF : F ∈ Set.Icc 0 1) (hp : 1 / 2 ≤ (p : ℝ)) (n : ℕ) :
    kellyWealth W₀ F Z n ≤ᵐ[P] P[kellyWealth W₀ F Z (n + 1) | kellyFiltration Z hZm n] := by
  have habs : |F| ≤ 1 := abs_le.mpr ⟨by linarith [hF.1], hF.2⟩
  have hdrift : 1 ≤ 1 + F * (2 * (p : ℝ) - 1) :=
    le_add_of_nonneg_right (mul_nonneg hF.1 (by linarith))
  filter_upwards [ae_kellyWealth_nonneg hZ hW₀ habs n,
    condExp_kellyWealth_succ hZm hindep hZ W₀ F n] with ω hWn hce
  rw [hce]
  exact le_mul_of_one_le_right hWn hdrift

/-- Arithmetic wealth `kellyWealth W₀ F Z` is a submartingale with respect to
`kellyFiltration Z hZm` whenever `0 ≤ W₀`, `F ∈ [0, 1]`, and `1 / 2 ≤ p`. -/
theorem submartingale_kellyWealth {W₀ F : ℝ} (hZm : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 ≤ W₀) (hF : F ∈ Set.Icc 0 1) (hp : 1 / 2 ≤ (p : ℝ)) :
    Submartingale (kellyWealth W₀ F Z) (kellyFiltration Z hZm) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact submartingale_nat (stronglyAdapted_kellyWealth W₀ F hZm)
    (integrable_kellyWealth hZ W₀ F)
    (kellyWealth_le_condExp_succ hZm hindep hZ hW₀ hF hp)

/-- In a favorable binary game (`1 / 2 < p < 1`) with `0 ≤ W₀` and betting fraction in the
positive-utility interval `F ∈ (0, criticalFraction p)`, `kellyWealth W₀ F Z` is a submartingale. -/
theorem submartingale_kellyWealth_of_mem_Ioo_criticalFraction {W₀ F : ℝ}
    (hZm : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 ≤ W₀) (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hF : F ∈ Set.Ioo 0 (criticalFraction p)) :
    Submartingale (kellyWealth W₀ F Z) (kellyFiltration Z hZm) P :=
  submartingale_kellyWealth hZm hindep hZ hW₀
    ⟨hF.1.le, (hF.2.trans (criticalFraction_lt_one hp hp1)).le⟩ hp.le

/-- Logarithmic wealth `logKellyWealth W₀ F Z` is a submartingale whenever `0 < W₀`, `|F| < 1`,
and `0 ≤ kellyUtility F p`. -/
theorem submartingale_logKellyWealth {W₀ F : ℝ} (hZm : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) (hU : 0 ≤ kellyUtility F p) :
    Submartingale (logKellyWealth W₀ F Z) (kellyFiltration Z hZm) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine submartingale_nat (stronglyAdapted_logKellyWealth W₀ F hZm)
    (integrable_logKellyWealth hZ hW₀ hF) fun n ↦ ?_
  filter_upwards [condExp_logKellyWealth_succ hZm hindep hZ hW₀ hF n] with ω hce
  rw [hce]
  linarith

/-- In a favorable binary game (`1 / 2 < p < 1`) with `0 < W₀` and `F ∈ [0, criticalFraction p]`,
`logKellyWealth W₀ F Z` is a submartingale. -/
theorem submartingale_logKellyWealth_of_mem_Icc_criticalFraction {W₀ F : ℝ}
    (hZm : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hF : F ∈ Set.Icc 0 (criticalFraction p)) :
    Submartingale (logKellyWealth W₀ F Z) (kellyFiltration Z hZm) P := by
  have hc1 : criticalFraction (p : ℝ) < 1 := criticalFraction_lt_one hp hp1
  have hF_Ico : F ∈ Set.Ico 0 1 := ⟨hF.1, hF.2.trans_lt hc1⟩
  exact submartingale_logKellyWealth hZm hindep hZ hW₀
    (abs_lt.mpr ⟨by linarith [hF_Ico.1], hF_Ico.2⟩)
    ((kellyUtility_nonneg_iff hp hp1 hF_Ico).mpr hF)

/-- Logarithmic wealth `logKellyWealth W₀ F Z` is a supermartingale whenever `0 < W₀`, `|F| < 1`,
and `kellyUtility F p ≤ 0`. -/
theorem supermartingale_logKellyWealth {W₀ F : ℝ} (hZm : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) (hU : kellyUtility F p ≤ 0) :
    Supermartingale (logKellyWealth W₀ F Z) (kellyFiltration Z hZm) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine supermartingale_nat (stronglyAdapted_logKellyWealth W₀ F hZm)
    (integrable_logKellyWealth hZ hW₀ hF) fun n ↦ ?_
  filter_upwards [condExp_logKellyWealth_succ hZm hindep hZ hW₀ hF n] with ω hce
  rw [hce]
  linarith

/-- In a favorable binary game (`1 / 2 < p < 1`) with `0 < W₀` and overbetting fraction
`F ∈ (criticalFraction p, 1)`, `logKellyWealth W₀ F Z` is a supermartingale. -/
theorem supermartingale_logKellyWealth_of_mem_Ioo_criticalFraction {W₀ F : ℝ}
    (hZm : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hF : F ∈ Set.Ioo (criticalFraction p) 1) :
    Supermartingale (logKellyWealth W₀ F Z) (kellyFiltration Z hZm) P := by
  have hc0 : 0 < criticalFraction (p : ℝ) := criticalFraction_pos hp hp1
  have hF_Ico : F ∈ Set.Ico 0 1 := ⟨(hc0.trans hF.1).le, hF.2⟩
  exact supermartingale_logKellyWealth hZm hindep hZ hW₀
    (abs_lt.mpr ⟨by linarith [hF_Ico.1], hF_Ico.2⟩)
    ((kellyUtility_neg_iff hp hp1 hF_Ico).mpr hF).le

/-- Logarithmic wealth `logKellyWealth W₀ F Z` is a martingale whenever `0 < W₀`, `|F| < 1`, and
`kellyUtility F p = 0`. -/
theorem martingale_logKellyWealth {W₀ F : ℝ} (hZm : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) (hU : kellyUtility F p = 0) :
    Martingale (logKellyWealth W₀ F Z) (kellyFiltration Z hZm) P :=
  martingale_iff.mpr
    ⟨supermartingale_logKellyWealth hZm hindep hZ hW₀ hF hU.le,
      submartingale_logKellyWealth hZm hindep hZ hW₀ hF hU.ge⟩

/-- At the critical zero-growth fraction `F = criticalFraction p` in a favorable binary game
(`1 / 2 < p < 1`) with `0 < W₀`, `logKellyWealth W₀ (criticalFraction p) Z` is a martingale. -/
theorem martingale_logKellyWealth_criticalFraction {W₀ : ℝ} (hZm : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    Martingale (logKellyWealth W₀ (criticalFraction p) Z) (kellyFiltration Z hZm) P :=
  martingale_logKellyWealth hZm hindep hZ hW₀
    (abs_lt.mpr ⟨by linarith [criticalFraction_pos hp hp1], criticalFraction_lt_one hp hp1⟩)
    (kellyUtility_criticalFraction hp hp1)

/-- At zero betting fraction `F = 0` with `0 < W₀`, `logKellyWealth W₀ 0 Z` is a martingale. -/
theorem martingale_logKellyWealth_zero {W₀ : ℝ} (hZm : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) :
    Martingale (logKellyWealth W₀ 0 Z) (kellyFiltration Z hZm) P :=
  martingale_logKellyWealth hZm hindep hZ hW₀ (by norm_num) (kellyUtility_zero p)

/-- Arithmetic wealth `kellyWealth W₀ F Z` is a supermartingale whenever `0 ≤ W₀`, `F ∈ [0, 1]`,
and `p ≤ 1 / 2`. -/
theorem supermartingale_kellyWealth_of_le_half {W₀ F : ℝ} (hZm : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 ≤ W₀) (hF : F ∈ Set.Icc 0 1) (hp : (p : ℝ) ≤ 1 / 2) :
    Supermartingale (kellyWealth W₀ F Z) (kellyFiltration Z hZm) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have habs : |F| ≤ 1 := abs_le.mpr ⟨by linarith [hF.1], hF.2⟩
  have hdrift : 1 + F * (2 * (p : ℝ) - 1) ≤ 1 :=
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hF.1 (by linarith))
  refine supermartingale_nat (stronglyAdapted_kellyWealth W₀ F hZm)
    (integrable_kellyWealth hZ W₀ F) fun n ↦ ?_
  filter_upwards [ae_kellyWealth_nonneg hZ hW₀ habs n,
    condExp_kellyWealth_succ hZm hindep hZ W₀ F n] with ω hWn hce
  rw [hce]
  exact mul_le_of_le_one_right hWn hdrift

/-- In a fair binary game (`p = 1 / 2`), arithmetic wealth `kellyWealth W₀ F Z` is a martingale for
every initial wealth `W₀` and betting fraction `F`. -/
theorem martingale_kellyWealth_of_fair (hZm : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (hp : (p : ℝ) = 1 / 2) (W₀ F : ℝ) :
    Martingale (kellyWealth W₀ F Z) (kellyFiltration Z hZm) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine martingale_nat (stronglyAdapted_kellyWealth W₀ F hZm)
    (integrable_kellyWealth hZ W₀ F) fun n ↦ ?_
  filter_upwards [condExp_kellyWealth_succ hZm hindep hZ W₀ F n] with ω hce
  rw [hce, hp]
  ring

/-- At zero betting fraction `F = 0`, arithmetic wealth `kellyWealth W₀ 0 Z` is a martingale for
every initial wealth `W₀` and win probability `p`. -/
theorem martingale_kellyWealth_zero (hZm : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ : ℝ) :
    Martingale (kellyWealth W₀ 0 Z) (kellyFiltration Z hZm) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine martingale_nat (stronglyAdapted_kellyWealth W₀ 0 hZm)
    (integrable_kellyWealth hZ W₀ 0) fun n ↦ ?_
  filter_upwards [condExp_kellyWealth_succ hZm hindep hZ W₀ 0 n] with ω hce
  rw [hce]
  ring

/-- Whenever `0 < W₀`, `0 < F`, and `1 / 2 < p`, arithmetic wealth `kellyWealth W₀ F Z` has
strictly increasing first-step expectation and therefore is not a supermartingale. -/
theorem not_supermartingale_kellyWealth_of_pos {W₀ F : ℝ} (hZm : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : 0 < F) (hp : 1 / 2 < (p : ℝ)) :
    ¬ Supermartingale (kellyWealth W₀ F Z) (kellyFiltration Z hZm) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  intro hsup
  have hle : ∫ ω in Set.univ, kellyWealth W₀ F Z 1 ω ∂P ≤
      ∫ ω in Set.univ, kellyWealth W₀ F Z 0 ω ∂P :=
    hsup.setIntegral_le (Nat.zero_le 1) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hle
  have h0 : P[kellyWealth W₀ F Z 0] = W₀ := by
    rw [funext (kellyWealth_zero W₀ F Z), integral_const, probReal_univ, one_smul]
  have h1 : P[kellyWealth W₀ F Z 1] = W₀ * (1 + F * (2 * (p : ℝ) - 1)) := by
    rw [← integral_condExp ((kellyFiltration Z hZm).le 0),
      integral_congr_ae (condExp_kellyWealth_succ hZm hindep hZ W₀ F 0)]
    simp only [kellyWealth_zero, integral_const, probReal_univ, one_smul]
  rw [h0, h1] at hle
  have hpos : 0 < W₀ * (F * (2 * (p : ℝ) - 1)) :=
    mul_pos hW₀ (mul_pos hF (by linarith))
  linarith

end MartingaleRegimes

section ErrataCounterexamples

private lemma criticalFraction_nonneg (x : ℝ) : 0 ≤ criticalFraction x := by
  by_cases h : 1 / 2 < x ∧ x < 1
  · exact (criticalFraction_pos h.1 h.2).le
  · rw [criticalFraction_of_not_mem_Ioo h]

/-- On the canonical binary game `(ℕ → ℝ, bernoulliGameMeasure p)` with `0 < W₀`, `1 / 2 < p`, and
`F ∈ (criticalFraction p, 1]`, arithmetic wealth `kellyWealth W₀ F bernoulliOutcome` is not a
supermartingale. -/
theorem errata_thm_4_1_not_supermartingale_kellyWealth {W₀ F : ℝ} {p : unitInterval}
    (hW₀ : 0 < W₀) (hp : 1 / 2 < (p : ℝ)) (hF : F ∈ Set.Ioc (criticalFraction p) 1) :
    ¬ Supermartingale (kellyWealth W₀ F bernoulliOutcome)
        (kellyFiltration bernoulliOutcome measurable_bernoulliOutcome)
        (bernoulliGameMeasure p) :=
  not_supermartingale_kellyWealth_of_pos measurable_bernoulliOutcome
    (iIndepFun_bernoulliOutcome p) (hasLaw_bernoulliOutcome p) hW₀
    (lt_of_le_of_lt (criticalFraction_nonneg p) hF.1) hp

/-- At win probability `p = 3 / 5`, the betting fraction `F = 9 / 10` lies strictly inside the
overbetting interval `(criticalFraction (3 / 5), 1)`. -/
theorem nine_tenths_mem_Ioo_criticalFraction_three_fifths :
    (9 / 10 : ℝ) ∈ Set.Ioo (criticalFraction (3 / 5)) 1 := by
  have hc_lt : criticalFraction (3 / 5) < 2 * kellyFraction (3 / 5) :=
    criticalFraction_lt_two_mul_kellyFraction (by norm_num) (by norm_num)
  have hk_eq : 2 * kellyFraction (3 / 5) = 2 / 5 := by
    rw [kellyFraction_eq_two_mul_sub_one]; norm_num
  exact ⟨by linarith, by norm_num⟩

/-- Concrete counterexample at `W₀ = 1`, `p = 3 / 5`, and
`F = 9 / 10 ∈ (criticalFraction (3 / 5), 1)` showing that arithmetic wealth is not a
supermartingale in the overbetting regime. -/
theorem errata_thm_4_1_not_supermartingale_three_fifths :
    (9 / 10 : ℝ) ∈ Set.Ioo (criticalFraction (3 / 5)) 1 ∧
      ¬ Supermartingale (kellyWealth 1 (9 / 10) bernoulliOutcome)
          (kellyFiltration bernoulliOutcome measurable_bernoulliOutcome)
          (bernoulliGameMeasure ⟨3 / 5, by norm_num⟩) := by
  have hmem := nine_tenths_mem_Ioo_criticalFraction_three_fifths
  refine ⟨hmem, errata_thm_4_1_not_supermartingale_kellyWealth (p := ⟨3 / 5, by norm_num⟩)
    zero_lt_one (by norm_num) ⟨hmem.1, hmem.2.le⟩⟩

/-- On the canonical binary game `(ℕ → ℝ, bernoulliGameMeasure p)` with `0 < W₀` and
`1 / 2 < p < 1`, arithmetic wealth at the critical fraction `F = criticalFraction p` is not a
martingale. -/
theorem errata_thm_4_1_not_martingale_kellyWealth_criticalFraction {W₀ : ℝ} {p : unitInterval}
    (hW₀ : 0 < W₀) (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ¬ Martingale (kellyWealth W₀ (criticalFraction p) bernoulliOutcome)
        (kellyFiltration bernoulliOutcome measurable_bernoulliOutcome)
        (bernoulliGameMeasure p) := by
  intro hmart
  exact not_supermartingale_kellyWealth_of_pos measurable_bernoulliOutcome
    (iIndepFun_bernoulliOutcome p) (hasLaw_bernoulliOutcome p) hW₀
    (criticalFraction_pos hp hp1) hp hmart.supermartingale

/-- Concrete counterexample at `W₀ = 1` and `p = 3 / 5` showing that arithmetic wealth at
`criticalFraction (3 / 5)` is not a martingale. -/
theorem errata_thm_4_1_not_martingale_three_fifths :
    ¬ Martingale (kellyWealth 1 (criticalFraction (3 / 5)) bernoulliOutcome)
        (kellyFiltration bernoulliOutcome measurable_bernoulliOutcome)
        (bernoulliGameMeasure ⟨3 / 5, by norm_num⟩) :=
  errata_thm_4_1_not_martingale_kellyWealth_criticalFraction (p := ⟨3 / 5, by norm_num⟩)
    zero_lt_one (by norm_num) (by norm_num)

end ErrataCounterexamples

/-! ### Critical-fraction oscillation between `0` and `∞` -/

private lemma frequently_gt_of_not_bddAbove_range {u : ℕ → ℝ}
    (hu : ¬ BddAbove (Set.range u)) (L : ℝ) :
    ∃ᶠ N in atTop, L < u N := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  push Not at hnot
  rw [Filter.eventually_atTop] at hnot
  obtain ⟨N₀, hN₀⟩ := hnot
  obtain ⟨B₀, hB₀⟩ := ((Set.finite_lt_nat N₀).image u).bddAbove
  refine hu ⟨max B₀ L, ?_⟩
  rintro _ ⟨N, rfl⟩
  rcases lt_or_ge N N₀ with hlt | hge
  · exact (hB₀ ⟨N, hlt, rfl⟩).trans (le_max_left _ _)
  · exact (hN₀ N hge).trans (le_max_right _ _)

private lemma frequently_lt_of_not_bddBelow_range {u : ℕ → ℝ}
    (hu : ¬ BddBelow (Set.range u)) (L : ℝ) :
    ∃ᶠ N in atTop, u N < L := by
  have hneg : ¬ BddAbove (Set.range fun N ↦ -u N) := by
    rintro ⟨B, hB⟩
    refine hu ⟨-B, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact neg_le.mp (hB ⟨N, rfl⟩)
  exact (frequently_gt_of_not_bddAbove_range hneg (-L)).mono fun N hN ↦ neg_lt_neg_iff.mp hN

private lemma limsup_ereal_eq_top_of_frequently_gt {u : ℕ → ℝ}
    (hfreq : ∀ M : ℝ, ∃ᶠ N in atTop, M < u N) :
    Filter.limsup (fun N ↦ (u N : EReal)) atTop = ⊤ := by
  have hle : ∀ M : ℝ, (M : EReal) ≤ Filter.limsup (fun N ↦ (u N : EReal)) atTop := fun M ↦
    le_limsup_of_frequently_le' ((hfreq M).mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h.le)
  generalize hy : Filter.limsup (fun N ↦ (u N : EReal)) atTop = y at hle
  induction y using EReal.rec with
  | bot => exact False.elim (not_le_of_gt (EReal.bot_lt_coe 0) (hle 0))
  | coe r =>
    have hr : r + 1 ≤ r := EReal.coe_le_coe_iff.mp (hle (r + 1))
    linarith
  | top => rfl

private lemma liminf_ereal_eq_zero_of_nonneg_of_frequently_lt {u : ℕ → ℝ}
    (hnonneg : ∀ N, 0 ≤ u N) (hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ N in atTop, u N < ε) :
    Filter.liminf (fun N ↦ (u N : EReal)) atTop = 0 := by
  apply le_antisymm
  · have hle : ∀ ε : ℝ, 0 < ε → Filter.liminf (fun N ↦ (u N : EReal)) atTop ≤ (ε : EReal) :=
      fun ε hε ↦ liminf_le_of_frequently_le'
        ((hfreq ε hε).mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h.le)
    generalize hz : Filter.liminf (fun N ↦ (u N : EReal)) atTop = z at hle
    induction z using EReal.rec with
    | bot => exact bot_le
    | coe r =>
      have hr : r ≤ 0 := by
        by_contra! hpos
        have hhalf : r ≤ r / 2 := EReal.coe_le_coe_iff.mp (hle (r / 2) (half_pos hpos))
        linarith
      exact EReal.coe_le_coe_iff.mpr hr
    | top => exact False.elim (not_lt_of_ge (hle 1 zero_lt_one) (EReal.coe_lt_top 1))
  · exact le_liminf_of_le (by isBoundedDefault)
      (Eventually.of_forall fun N ↦ EReal.coe_nonneg.mpr (hnonneg N))

section CriticalOscillation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} {p : unitInterval}

/-- At the critical zero-growth fraction `F = criticalFraction p` (`1 / 2 < p < 1`, `0 < W₀`),
logarithmic wealth `logKellyWealth W₀ (criticalFraction p) Z` almost surely has step sizes bounded
away from zero and therefore converges to no finite real limit. -/
theorem ae_not_exists_tendsto_logKellyWealth_criticalFraction {W₀ : ℝ}
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∀ᵐ ω ∂P, ¬ ∃ c : ℝ,
      Tendsto (fun N ↦ logKellyWealth W₀ (criticalFraction p) Z N ω) atTop (𝓝 c) := by
  have hc0 : 0 < criticalFraction (p : ℝ) := criticalFraction_pos hp hp1
  have hc1 : criticalFraction (p : ℝ) < 1 := criticalFraction_lt_one hp hp1
  have habs : |criticalFraction (p : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, hc1⟩
  have hlog_pos : 0 < Real.log (1 + criticalFraction (p : ℝ)) := Real.log_pos (by linarith)
  have hlog_neg : Real.log (1 - criticalFraction (p : ℝ)) < 0 :=
    Real.log_neg (by linarith) (by linarith)
  set δ := min (Real.log (1 + criticalFraction (p : ℝ)))
    (-Real.log (1 - criticalFraction (p : ℝ)))
  have hδ_pos : 0 < δ := lt_min hlog_pos (neg_pos.mpr hlog_neg)
  filter_upwards [ae_forall_eq_one_or_neg_one hZ] with ω hω ⟨c, hc⟩
  have hdiff_tendsto : Tendsto
      (fun N ↦ |logKellyWealth W₀ (criticalFraction p) Z (N + 1) ω -
        logKellyWealth W₀ (criticalFraction p) Z N ω|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, abs_zero] using
      ((hc.comp (tendsto_add_atTop_nat 1)).sub hc).abs
  obtain ⟨N, hN⟩ := (hdiff_tendsto.eventually (gt_mem_nhds hδ_pos)).exists
  have hstep : logKellyWealth W₀ (criticalFraction p) Z (N + 1) ω -
      logKellyWealth W₀ (criticalFraction p) Z N ω =
      Real.log (1 + criticalFraction (p : ℝ) * Z N ω) := by
    rw [logKellyWealth_succ hW₀ habs (fun i _ ↦ hω i), add_sub_cancel_left]
  have hge : δ ≤ |logKellyWealth W₀ (criticalFraction p) Z (N + 1) ω -
      logKellyWealth W₀ (criticalFraction p) Z N ω| := by
    rw [hstep]
    rcases hω N with h1 | hneg1
    · rw [h1, mul_one, abs_of_pos hlog_pos]
      exact min_le_left _ _
    · rw [hneg1, mul_neg_one, ← sub_eq_add_neg, abs_of_neg hlog_neg]
      exact min_le_right _ _
  exact not_lt_of_ge hge hN

/-- At the critical zero-growth fraction `F = criticalFraction p` (`1 / 2 < p < 1`, `0 < W₀`),
`logKellyWealth W₀ (criticalFraction p) Z · ω` is almost surely neither bounded above nor bounded
below. -/
theorem ae_not_bddAbove_and_not_bddBelow_logKellyWealth_criticalFraction {W₀ : ℝ}
    (hZm : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∀ᵐ ω ∂P,
      ¬ BddAbove (Set.range fun N ↦ logKellyWealth W₀ (criticalFraction p) Z N ω) ∧
        ¬ BddBelow (Set.range fun N ↦ logKellyWealth W₀ (criticalFraction p) Z N ω) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hc0 : 0 < criticalFraction (p : ℝ) := criticalFraction_pos hp hp1
  have hc1 : criticalFraction (p : ℝ) < 1 := criticalFraction_lt_one hp hp1
  have habs : |criticalFraction (p : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, hc1⟩
  have hlog_pos : 0 < Real.log (1 + criticalFraction (p : ℝ)) := Real.log_pos (by linarith)
  have hlog_neg : Real.log (1 - criticalFraction (p : ℝ)) < 0 :=
    Real.log_neg (by linarith) (by linarith)
  let R : ℝ≥0 := ⟨max (Real.log (1 + criticalFraction (p : ℝ)))
    (-Real.log (1 - criticalFraction (p : ℝ))), le_max_of_le_left hlog_pos.le⟩
  have hbdd : ∀ᵐ ω ∂P, ∀ i,
      |logKellyWealth W₀ (criticalFraction p) Z (i + 1) ω -
        logKellyWealth W₀ (criticalFraction p) Z i ω| ≤ R := by
    filter_upwards [ae_forall_eq_one_or_neg_one hZ] with ω hω i
    rw [logKellyWealth_succ hW₀ habs (fun j _ ↦ hω j), add_sub_cancel_left]
    rcases hω i with h1 | hneg1
    · rw [h1, mul_one, abs_of_pos hlog_pos]
      exact le_max_left _ _
    · rw [hneg1, mul_neg_one, ← sub_eq_add_neg, abs_of_neg hlog_neg]
      exact le_max_right _ _
  have hbdd_neg : ∀ᵐ ω ∂P, ∀ i,
      |(-logKellyWealth W₀ (criticalFraction p) Z) (i + 1) ω -
        (-logKellyWealth W₀ (criticalFraction p) Z) i ω| ≤ R := by
    filter_upwards [hbdd] with ω hω i
    simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hω i
  have hmart := martingale_logKellyWealth_criticalFraction hZm hindep hZ hW₀ hp hp1
  filter_upwards [hmart.submartingale.bddAbove_iff_exists_tendsto hbdd,
    hmart.neg.submartingale.bddAbove_iff_exists_tendsto hbdd_neg,
    ae_not_exists_tendsto_logKellyWealth_criticalFraction hZ hW₀ hp hp1]
    with ω hup hdown hnot_conv
  refine ⟨fun hba ↦ hnot_conv (hup.mp hba), fun ⟨B, hB⟩ ↦ ?_⟩
  have hba_neg : BddAbove (Set.range fun N ↦ (-logKellyWealth W₀ (criticalFraction p) Z) N ω) := by
    refine ⟨-B, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact neg_le_neg (hB ⟨N, rfl⟩)
  obtain ⟨c, hc⟩ := hdown.mp hba_neg
  refine hnot_conv ⟨-c, ?_⟩
  simpa only [Pi.neg_apply, neg_neg] using hc.neg

/-- At the critical zero-growth fraction `F = criticalFraction p` (`1 / 2 < p < 1`, `0 < W₀`),
arithmetic wealth `kellyWealth W₀ (criticalFraction p) Z N ω` almost surely exceeds every threshold
`M : ℝ` infinitely often and falls below every positive threshold `ε > 0` infinitely often. -/
theorem ae_frequently_gt_and_frequently_lt_kellyWealth_criticalFraction {W₀ : ℝ}
    (hZm : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∀ᵐ ω ∂P,
      (∀ M : ℝ, ∃ᶠ N in atTop, M < kellyWealth W₀ (criticalFraction p) Z N ω) ∧
        (∀ ε : ℝ, 0 < ε → ∃ᶠ N in atTop, kellyWealth W₀ (criticalFraction p) Z N ω < ε) := by
  have habs : |criticalFraction (p : ℝ)| < 1 :=
    abs_lt.mpr ⟨by linarith [criticalFraction_pos hp hp1], criticalFraction_lt_one hp hp1⟩
  filter_upwards [ae_forall_eq_one_or_neg_one hZ,
    ae_not_bddAbove_and_not_bddBelow_logKellyWealth_criticalFraction hZm hindep hZ hW₀ hp hp1]
    with ω hω ⟨hnot_above, hnot_below⟩
  have hexp : ∀ N, kellyWealth W₀ (criticalFraction p) Z N ω =
      Real.exp (logKellyWealth W₀ (criticalFraction p) Z N ω) :=
    fun N ↦ (exp_logKellyWealth hW₀ habs fun i _ ↦ hω i).symm
  refine ⟨fun M ↦ ?_, fun ε hε ↦ ?_⟩
  · refine (frequently_gt_of_not_bddAbove_range hnot_above M).mono fun N hN ↦ ?_
    rw [hexp N]
    linarith [Real.add_one_le_exp M, Real.exp_lt_exp.mpr hN]
  · refine (frequently_lt_of_not_bddBelow_range hnot_below (Real.log ε)).mono fun N hN ↦ ?_
    rw [hexp N, ← Real.exp_log hε]
    exact Real.exp_lt_exp.mpr hN

/-- At the critical zero-growth fraction `F = criticalFraction p` (`1 / 2 < p < 1`, `0 < W₀`),
arithmetic wealth almost surely oscillates between `0` and `∞`:
`limsup W(N) = ⊤` and `liminf W(N) = 0` in `EReal`. -/
theorem ae_limsup_eq_top_and_liminf_eq_zero_kellyWealth_criticalFraction {W₀ : ℝ}
    (hZm : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∀ᵐ ω ∂P,
      Filter.limsup (fun N ↦ (kellyWealth W₀ (criticalFraction p) Z N ω : EReal)) atTop = ⊤ ∧
        Filter.liminf (fun N ↦ (kellyWealth W₀ (criticalFraction p) Z N ω : EReal)) atTop = 0 := by
  have habs : |criticalFraction (p : ℝ)| < 1 :=
    abs_lt.mpr ⟨by linarith [criticalFraction_pos hp hp1], criticalFraction_lt_one hp hp1⟩
  filter_upwards [ae_forall_eq_one_or_neg_one hZ,
    ae_frequently_gt_and_frequently_lt_kellyWealth_criticalFraction hZm hindep hZ hW₀ hp hp1]
    with ω hω ⟨hfreq_gt, hfreq_lt⟩
  have hnonneg : ∀ N, 0 ≤ kellyWealth W₀ (criticalFraction p) Z N ω :=
    fun N ↦ (kellyWealth_pos hW₀ habs fun i _ ↦ hω i).le
  exact ⟨limsup_ereal_eq_top_of_frequently_gt hfreq_gt,
    liminf_ereal_eq_zero_of_nonneg_of_frequently_lt hnonneg hfreq_lt⟩

end CriticalOscillation

end Papers.arxiv_2502_16859

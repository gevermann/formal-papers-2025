module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Chen, Jiameng Lyu, Shilin Yuan, Yuan Zhou, "Learning When to Restart: Nonstationary Newsvendor
from Uncensored to Censored Demand", arXiv:2509.18709 (v1), https://arxiv.org/abs/2509.18709.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions and Structural API for Nonstationary Newsvendor

Core definitions and APIs for the nonstationary newsvendor problem and its general nonstationary
stochastic optimization extension (`arXiv:2509.18709v1`).

## Main declarations

* `switchCount`, `tvVariation`, `eq_of_switchCount_eq_zero`, `probTvDist_le_tvVariation`,
  `abs_cdf_sub_le_probTvDist`, `abs_cdf_sub_le_tvVariation`,
  `abs_avgCdfInterval_sub_le_tvVariation`.
* `empMeasureInterval`, `avgMeasureInterval`, `empCdfInterval`, `avgCdfInterval`,
  `empObjInterval`, `avgObjInterval`, `empGradInterval`, `avgGradInterval`,
  `ksSupInterval`, `empKsDiff`, `empKsDiffOn`, `detectThreshold`,
  `goodEvent`, `dynamicRegret`.
* `newsvendorLoss`, `newsvendorCost`, `newsvendorGrad`, `newsvendorSubgrad`, `IsGlobalMinSep`,
  `newsvendorCost_sub_eq_integral_grad`, `newsvendorCost_sub_le_mul_grad`,
  `IsGlobalMinSep.alpha_mul_xBar_le_one`, `IsGlobalMinSep.hasDerivAt_newsvendorCost`,
  `IsGlobalMinSep.strongConvexOn_newsvendorCost`, `IsGlobalMinSep.exists_unique_minimizer`,
  `IsGlobalMinSep.pl_inequality`, `isGlobalMinSep_uniformOn_Icc`.
* `IsBoundedProblem`, `IsOptOracle`, `HasCdfLipObj`, `HasPLCondition`, `IsGradOptOracle`,
  `HasCdfLipGrad`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.18709v1`):
* `\label{sec: Problem Formulation}`, `\label{eq:regret}`, `\label{def:S}`, `\label{def:V}` —
  `newsvendorLoss`, `newsvendorCost`, `dynamicRegret`, `switchCount`, `tvVariation`.
* `\label{sec:uncensored}`, `\label{alg:saa-uncensored-nvp}`, `\label{def:global-separation}` —
  `empCdfInterval`, `avgCdfInterval`, `ksSupInterval`, `empKsDiff`, `detectThreshold`,
  `goodEvent`, `IsGlobalMinSep`, `IsGlobalMinSep.strongConvexOn_newsvendorCost`,
  `IsGlobalMinSep.pl_inequality`.
* `\label{sec:censored}`, `\label{alg:saacensored}` —
  `newsvendorGrad`, `newsvendorSubgrad`, `empKsDiffOn`, `newsvendorCost_sub_le_mul_grad`.
* `\label{sec:extension}`, `\label{ass:bounded}`, `\label{ass:opt-oracle}`,
  `\label{ass:DKW-to-error}`, `\label{ass:pl}`, `\label{ass:opt-oracle2}`,
  `\label{ass:DKW-to-error2}` — `empObjInterval`, `avgObjInterval`, `empGradInterval`,
  `avgGradInterval`, `IsBoundedProblem`, `IsOptOracle`, `HasCdfLipObj`, `HasPLCondition`,
  `IsGradOptOracle`, `HasCdfLipGrad`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_18709

/-! ### 1. Nonstationarity Measures -/

section Nonstationarity

/-- Number of distribution switches of `G` across the discrete interval `(a, b]`. -/
def switchCount (G : ℕ → Measure ℝ) (a b : ℕ) : ℕ := by
  classical exact ∑ t ∈ Finset.Ioc a b, if G t = G (t - 1) then 0 else 1
theorem switchCount_def (G : ℕ → Measure ℝ) (a b : ℕ) :
    switchCount G a b =
      ∑ t ∈ Finset.Ioc a b, @ite _ (G t = G (t - 1)) (Classical.propDecidable _) 0 1 := rfl
@[simp, grind =] theorem switchCount_self (G : ℕ → Measure ℝ) (a : ℕ) : switchCount G a a = 0 := by
  simp [switchCount_def]
/-- Monotonicity of `switchCount` under interval inclusion `[a₁, b₁] ⊆ [a₂, b₂]`. -/
theorem switchCount_mono {G : ℕ → Measure ℝ} {a₁ b₁ a₂ b₂ : ℕ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    switchCount G a₁ b₁ ≤ switchCount G a₂ b₂ :=
  Finset.sum_le_sum_of_subset (Finset.Ioc_subset_Ioc ha hb)
/-- Additivity of `switchCount` across an interior split point `a ≤ b ≤ c`. -/
theorem switchCount_add_split {G : ℕ → Measure ℝ} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    switchCount G a b + switchCount G b c = switchCount G a c := by
  simp only [switchCount_def]
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
    Finset.Ioc_union_Ioc_eq_Ioc hab hbc]
/-- If `switchCount G a b = 0`, then `G` is constant on the closed interval `[a, b]`. -/
theorem eq_of_switchCount_eq_zero {G : ℕ → Measure ℝ} {a b s t : ℕ}
    (h0 : switchCount G a b = 0) (has : a ≤ s) (hsb : s ≤ b) (hat : a ≤ t) (htb : t ≤ b) :
    G s = G t := by
  have hstep : ∀ k ∈ Finset.Ioc a b, G k = G (k - 1) := fun k hk ↦ by
    rw [switchCount_def, Finset.sum_eq_zero_iff] at h0
    have h1 := h0 k hk; by_contra hne; simp only [hne, ↓reduceIte, one_ne_zero] at h1
  have hbase : ∀ u, a ≤ u → u ≤ b → G u = G a := fun u hau hub ↦ by
    induction u, hau using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      exact (hstep (m + 1) (Finset.mem_Ioc.mpr ⟨Nat.lt_succ_of_le hm, hub⟩)).trans
        (ih (Nat.le_of_succ_le hub))
  exact (hbase s has hsb).trans (hbase t hat htb).symm

/-- Cumulative normalized total-variation shift of `G` across `(a, b]`. -/
def tvVariation (G : ℕ → Measure ℝ) (a b : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ioc a b, probTvDist (G t) (G (t - 1))
theorem tvVariation_def (G : ℕ → Measure ℝ) (a b : ℕ) :
    tvVariation G a b = ∑ t ∈ Finset.Ioc a b, probTvDist (G t) (G (t - 1)) := rfl
@[simp, grind =] theorem tvVariation_self (G : ℕ → Measure ℝ) (a : ℕ) : tvVariation G a a = 0 := by
  simp [tvVariation_def]
/-- Nonnegativity of `tvVariation`. -/
theorem tvVariation_nonneg (G : ℕ → Measure ℝ) (a b : ℕ) : 0 ≤ tvVariation G a b :=
  Finset.sum_nonneg fun _ _ ↦ probTvDist_nonneg _ _
/-- Monotonicity of `tvVariation` under interval inclusion `[a₁, b₁] ⊆ [a₂, b₂]`. -/
theorem tvVariation_mono {G : ℕ → Measure ℝ} {a₁ b₁ a₂ b₂ : ℕ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    tvVariation G a₁ b₁ ≤ tvVariation G a₂ b₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc ha hb)
    fun _ _ _ ↦ probTvDist_nonneg _ _
/-- Additivity of `tvVariation` across an interior split point `a ≤ b ≤ c`. -/
theorem tvVariation_add_split {G : ℕ → Measure ℝ} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    tvVariation G a b + tvVariation G b c = tvVariation G a c := by
  simp only [tvVariation_def]
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
    Finset.Ioc_union_Ioc_eq_Ioc hab hbc]
private lemma probTvDist_le_tvVariation_of_le {G : ℕ → Measure ℝ} {s t : ℕ} (hst : s ≤ t)
    (hG : ∀ k ∈ Finset.Icc s t, IsProbabilityMeasure (G k)) :
    probTvDist (G s) (G t) ≤ tvVariation G s t := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have _ : IsProbabilityMeasure (G m) := hG m (Finset.mem_Icc.mpr ⟨hm, Nat.le_succ m⟩)
    have hih := ih fun k hk ↦ hG k (Finset.Icc_subset_Icc_right (Nat.le_succ m) hk)
    have htri := probTvDist_triangle (G s) (G m) (G (m + 1))
    have hsplit := tvVariation_add_split (G := G) hm (Nat.le_succ m)
    have hlast : tvVariation G m (m + 1) = probTvDist (G (m + 1)) (G m) := by
      simp [tvVariation_def, Nat.Ioc_succ_singleton]
    rw [probTvDist_comm (G m) (G (m + 1))] at htri; linarith
/-- Pairwise total-variation distance between any two distributions on `[a, b]` is bounded by
`tvVariation G a b`. -/
theorem probTvDist_le_tvVariation {G : ℕ → Measure ℝ} {a b s t : ℕ}
    (hG : ∀ k ∈ Finset.Icc a b, IsProbabilityMeasure (G k))
    (has : a ≤ s) (hsb : s ≤ b) (hat : a ≤ t) (htb : t ≤ b) :
    probTvDist (G s) (G t) ≤ tvVariation G a b := by
  rcases le_total s t with hst | hts
  · exact (probTvDist_le_tvVariation_of_le hst
      (fun k hk ↦ hG k (Finset.Icc_subset_Icc has htb hk))).trans (tvVariation_mono has htb)
  · rw [probTvDist_comm]
    exact (probTvDist_le_tvVariation_of_le hts
      (fun k hk ↦ hG k (Finset.Icc_subset_Icc hat hsb hk))).trans (tvVariation_mono hat hsb)
/-- Pointwise CDF difference between two Borel probability measures is bounded by `probTvDist`. -/
theorem abs_cdf_sub_le_probTvDist (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (y : ℝ) : |cdf μ y - cdf ν y| ≤ probTvDist μ ν := by
  rw [cdf_eq_real, cdf_eq_real]; exact abs_measureReal_sub_le_probTvDist μ ν measurableSet_Iic
/-- Pointwise CDF difference between any two periods in `[a, b]` is bounded by
`tvVariation G a b`. -/
theorem abs_cdf_sub_le_tvVariation {G : ℕ → Measure ℝ} {a b s t : ℕ}
    (hG : ∀ k ∈ Finset.Icc a b, IsProbabilityMeasure (G k))
    (has : a ≤ s) (hsb : s ≤ b) (hat : a ≤ t) (htb : t ≤ b) (y : ℝ) :
    |cdf (G s) y - cdf (G t) y| ≤ tvVariation G a b := by
  have _ : IsProbabilityMeasure (G s) := hG s (Finset.mem_Icc.mpr ⟨has, hsb⟩)
  have _ : IsProbabilityMeasure (G t) := hG t (Finset.mem_Icc.mpr ⟨hat, htb⟩)
  exact (abs_cdf_sub_le_probTvDist (G s) (G t) y).trans
    (probTvDist_le_tvVariation hG has hsb hat htb)

end Nonstationarity

/-! ### 2. Interval Empirical and Population Measures, CDFs, Objectives, and Gradients -/

section IntervalMeasures

/-- Empirical measure of samples `(D k)_{k ∈ [s, t]}` normalized by `t - s + 1`. -/
def empMeasureInterval (D : ℕ → ℝ) (s t : ℕ) : Measure ℝ :=
  (((t - s + 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ k ∈ Finset.Icc s t, Measure.dirac (D k)
theorem empMeasureInterval_def (D : ℕ → ℝ) (s t : ℕ) :
    empMeasureInterval D s t =
      (((t - s + 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ k ∈ Finset.Icc s t, Measure.dirac (D k) := rfl
/-- Average distribution `(t - s + 1)⁻¹ ∑_{k=s}^t G_k` across the interval `[s, t]`. -/
def avgMeasureInterval (G : ℕ → Measure ℝ) (s t : ℕ) : Measure ℝ :=
  (((t - s + 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ k ∈ Finset.Icc s t, G k
theorem avgMeasureInterval_def (G : ℕ → Measure ℝ) (s t : ℕ) :
    avgMeasureInterval G s t = (((t - s + 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ k ∈ Finset.Icc s t, G k := rfl
private lemma card_Icc_eq_sub_add_one {s t : ℕ} (hst : s ≤ t) :
    (Finset.Icc s t).card = t - s + 1 := by rw [Nat.card_Icc]; omega
/-- For `s ≤ t`, `empMeasureInterval D s t` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_empMeasureInterval (D : ℕ → ℝ) {s t : ℕ} (hst : s ≤ t) :
    IsProbabilityMeasure (empMeasureInterval D s t) := by
  refine ⟨?_⟩; rw [empMeasureInterval_def]
  simp only [smul_apply, smul_eq_mul, sum_apply, measure_univ, Finset.sum_const, nsmul_eq_mul,
    mul_one, card_Icc_eq_sub_add_one hst]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    (ENNReal.natCast_ne_top _)
/-- For `s ≤ t`, if every `G k` (`k ∈ [s, t]`) is a probability measure, then so is
`avgMeasureInterval G s t`. -/
theorem isProbabilityMeasure_avgMeasureInterval {G : ℕ → Measure ℝ} {s t : ℕ} (hst : s ≤ t)
    (hG : ∀ k ∈ Finset.Icc s t, IsProbabilityMeasure (G k)) :
    IsProbabilityMeasure (avgMeasureInterval G s t) := by
  refine ⟨?_⟩; rw [avgMeasureInterval_def, smul_apply, smul_eq_mul, sum_apply]
  have hsum : ∑ k ∈ Finset.Icc s t, G k Set.univ = ((t - s + 1 : ℕ) : ℝ≥0∞) :=
    (Finset.sum_congr rfl fun k hk ↦ (hG k hk).measure_univ).trans
      (by simp [card_Icc_eq_sub_add_one hst])
  rw [hsum]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    (ENNReal.natCast_ne_top _)
private lemma empMeasureInterval_compl_eq_zero {D : ℕ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    {s t : ℕ} (hD : ∀ k ∈ Finset.Icc s t, D k ∈ S) : empMeasureInterval D s t Sᶜ = 0 := by
  rw [empMeasureInterval_def, smul_apply, smul_eq_mul, sum_apply]
  rw [Finset.sum_eq_zero fun k hk ↦ by rw [Measure.dirac_apply' _ hS.compl]; simp [hD k hk],
    mul_zero]
private lemma avgMeasureInterval_compl_eq_zero {G : ℕ → Measure ℝ} {S : Set ℝ} {s t : ℕ}
    (hG : ∀ k ∈ Finset.Icc s t, G k Sᶜ = 0) : avgMeasureInterval G s t Sᶜ = 0 := by
  rw [avgMeasureInterval_def, smul_apply, smul_eq_mul, sum_apply, Finset.sum_eq_zero hG, mul_zero]
/-- Interval empirical CDF `(t - s + 1)⁻¹ ∑_{k=s}^t 1_{D_k ≤ y}`. -/
def empCdfInterval (D : ℕ → ℝ) (s t : ℕ) (y : ℝ) : ℝ :=
  ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, if D k ≤ y then 1 else 0
theorem empCdfInterval_def (D : ℕ → ℝ) (s t : ℕ) (y : ℝ) :
    empCdfInterval D s t y =
      ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, if D k ≤ y then 1 else 0 := rfl
/-- Interval average population CDF `(t - s + 1)⁻¹ ∑_{k=s}^t G_k(y)`. -/
def avgCdfInterval (G : ℕ → Measure ℝ) (s t : ℕ) (y : ℝ) : ℝ :=
  ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, cdf (G k) y
theorem avgCdfInterval_def (G : ℕ → Measure ℝ) (s t : ℕ) (y : ℝ) :
    avgCdfInterval G s t y = ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, cdf (G k) y := rfl
private lemma empCdfInterval_bounds (D : ℕ → ℝ) (s t : ℕ) (y : ℝ) :
    0 ≤ empCdfInterval D s t y ∧ empCdfInterval D s t y ≤ 1 := by
  refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num), ?_⟩
  rw [empCdfInterval_def]
  rcases le_or_gt s t with hst | hts
  · have hsum : (∑ k ∈ Finset.Icc s t, if D k ≤ y then (1 : ℝ) else 0) ≤ ((t - s + 1 : ℕ) : ℝ) :=
      (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by split_ifs <;> norm_num).trans_eq
        (by simp [card_Icc_eq_sub_add_one hst])
    have hpos : (0 : ℝ) < ((t - s + 1 : ℕ) : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq
      (inv_mul_cancel₀ hpos.ne')
  · simp [Finset.Icc_eq_empty_of_lt hts]
private lemma avgCdfInterval_bounds (G : ℕ → Measure ℝ) (s t : ℕ) (y : ℝ) :
    0 ≤ avgCdfInterval G s t y ∧ avgCdfInterval G s t y ≤ 1 := by
  refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ cdf_nonneg _ _), ?_⟩
  rw [avgCdfInterval_def]
  rcases le_or_gt s t with hst | hts
  · have hsum : (∑ k ∈ Finset.Icc s t, cdf (G k) y) ≤ ((t - s + 1 : ℕ) : ℝ) :=
      (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ cdf_le_one _ _).trans_eq
        (by simp [card_Icc_eq_sub_add_one hst])
    have hpos : (0 : ℝ) < ((t - s + 1 : ℕ) : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq
      (inv_mul_cancel₀ hpos.ne')
  · simp [Finset.Icc_eq_empty_of_lt hts]
@[simp, grind =] theorem avgCdfInterval_self (G : ℕ → Measure ℝ) (t : ℕ) (y : ℝ) :
    avgCdfInterval G t t y = cdf (G t) y := by simp [avgCdfInterval_def]
/-- For any two intervals `[s₁, t₁], [s₂, t₂] ⊆ [a, b]`, the difference of their average CDFs is
bounded uniformly by `tvVariation G a b`. -/
theorem abs_avgCdfInterval_sub_le_tvVariation {G : ℕ → Measure ℝ} {a b s₁ t₁ s₂ t₂ : ℕ}
    (hG : ∀ k ∈ Finset.Icc a b, IsProbabilityMeasure (G k))
    (ha₁ : a ≤ s₁) (h₁ : s₁ ≤ t₁) (hb₁ : t₁ ≤ b)
    (ha₂ : a ≤ s₂) (h₂ : s₂ ≤ t₂) (hb₂ : t₂ ≤ b) (y : ℝ) :
    |avgCdfInterval G s₁ t₁ y - avgCdfInterval G s₂ t₂ y| ≤ tvVariation G a b := by
  have hn₁ : (0 : ℝ) < ((t₁ - s₁ + 1 : ℕ) : ℝ) := by positivity
  have hn₂ : (0 : ℝ) < ((t₂ - s₂ + 1 : ℕ) : ℝ) := by positivity
  have hc₁ : ((Finset.Icc s₁ t₁).card : ℝ) = ((t₁ - s₁ + 1 : ℕ) : ℝ) := by
    rw [card_Icc_eq_sub_add_one h₁]
  have hc₂ : ((Finset.Icc s₂ t₂).card : ℝ) = ((t₂ - s₂ + 1 : ℕ) : ℝ) := by
    rw [card_Icc_eq_sub_add_one h₂]
  have hdbl : ∑ i ∈ Finset.Icc s₁ t₁, ∑ j ∈ Finset.Icc s₂ t₂, (cdf (G i) y - cdf (G j) y) =
      ((t₂ - s₂ + 1 : ℕ) : ℝ) * (∑ i ∈ Finset.Icc s₁ t₁, cdf (G i) y) -
        ((t₁ - s₁ + 1 : ℕ) : ℝ) * (∑ j ∈ Finset.Icc s₂ t₂, cdf (G j) y) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc₁, hc₂, ← Finset.mul_sum]
  have hrew : avgCdfInterval G s₁ t₁ y - avgCdfInterval G s₂ t₂ y =
      (((t₁ - s₁ + 1 : ℕ) : ℝ) * ((t₂ - s₂ + 1 : ℕ) : ℝ))⁻¹ *
        ∑ i ∈ Finset.Icc s₁ t₁, ∑ j ∈ Finset.Icc s₂ t₂, (cdf (G i) y - cdf (G j) y) := by
    rw [hdbl, avgCdfInterval_def, avgCdfInterval_def]; field_simp [hn₁.ne', hn₂.ne']
  rw [hrew, abs_mul, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg hn₁.le hn₂.le))]
  have hsum : |∑ i ∈ Finset.Icc s₁ t₁, ∑ j ∈ Finset.Icc s₂ t₂, (cdf (G i) y - cdf (G j) y)| ≤
      (((t₁ - s₁ + 1 : ℕ) : ℝ) * ((t₂ - s₂ + 1 : ℕ) : ℝ)) * tvVariation G a b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ ↦ ∑ _j ∈ Finset.Icc s₂ t₂, tvVariation G a b)
      fun i hi ↦ Finset.sum_le_sum (g := fun _ ↦ tvVariation G a b) fun j hj ↦ ?_).trans_eq
      (by simp only [Finset.sum_const, nsmul_eq_mul, hc₁, hc₂, mul_assoc])
    exact abs_cdf_sub_le_tvVariation hG (ha₁.trans (Finset.mem_Icc.mp hi).1)
      ((Finset.mem_Icc.mp hi).2.trans hb₁) (ha₂.trans (Finset.mem_Icc.mp hj).1)
      ((Finset.mem_Icc.mp hj).2.trans hb₂) y
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (mul_nonneg hn₁.le hn₂.le))).trans_eq
    (inv_mul_cancel_left₀ (mul_ne_zero hn₁.ne' hn₂.ne') _)
/-- The CDF of `empMeasureInterval D s t` coincides with `empCdfInterval D s t` for `s ≤ t`. -/
theorem cdf_empMeasureInterval (D : ℕ → ℝ) {s t : ℕ} (hst : s ≤ t) (y : ℝ) :
    cdf (empMeasureInterval D s t) y = empCdfInterval D s t y := by
  have _ : IsProbabilityMeasure (empMeasureInterval D s t) :=
    isProbabilityMeasure_empMeasureInterval D hst
  rw [cdf_eq_real, measureReal_def, empMeasureInterval_def, empCdfInterval_def,
    smul_apply, smul_eq_mul, sum_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum fun k _ ↦ by
      rw [Measure.dirac_apply' _ measurableSet_Iic]; by_cases hk : D k ≤ y <;> simp [hk]]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Measure.dirac_apply' _ measurableSet_Iic]; by_cases hk : D k ≤ y <;> simp [hk]
/-- `empCdfInterval D s t y` equals `cdf (empMeasureInterval D s t) y` for `s ≤ t`. -/
theorem empCdfInterval_eq_cdf_empMeasureInterval (D : ℕ → ℝ) {s t : ℕ} (hst : s ≤ t) (y : ℝ) :
    empCdfInterval D s t y = cdf (empMeasureInterval D s t) y :=
  (cdf_empMeasureInterval D hst y).symm
/-- The CDF of `avgMeasureInterval G s t` coincides with `avgCdfInterval G s t` for `s ≤ t`. -/
theorem cdf_avgMeasureInterval {G : ℕ → Measure ℝ} {s t : ℕ} (hst : s ≤ t)
    (hG : ∀ k ∈ Finset.Icc s t, IsProbabilityMeasure (G k)) (y : ℝ) :
    cdf (avgMeasureInterval G s t) y = avgCdfInterval G s t y := by
  have _ : IsProbabilityMeasure (avgMeasureInterval G s t) :=
    isProbabilityMeasure_avgMeasureInterval hst hG
  rw [cdf_eq_real, measureReal_def, avgMeasureInterval_def, avgCdfInterval_def,
    smul_apply, smul_eq_mul, sum_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum fun k hk ↦ by
      have _ : IsProbabilityMeasure (G k) := hG k hk; exact measure_ne_top (G k) _]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have _ : IsProbabilityMeasure (G k) := hG k hk; rw [cdf_eq_real, measureReal_def]
/-- `avgCdfInterval G s t y` equals `cdf (avgMeasureInterval G s t) y` for `s ≤ t`. -/
theorem avgCdfInterval_eq_cdf_avgMeasureInterval {G : ℕ → Measure ℝ} {s t : ℕ} (hst : s ≤ t)
    (hG : ∀ k ∈ Finset.Icc s t, IsProbabilityMeasure (G k)) (y : ℝ) :
    avgCdfInterval G s t y = cdf (avgMeasureInterval G s t) y :=
  (cdf_avgMeasureInterval hst hG y).symm
/-- Bochner integration against `empMeasureInterval D s t` evaluates to the sample average over
`Finset.Icc s t`. -/
theorem integral_empMeasureInterval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) (D : ℕ → ℝ) (s t : ℕ) :
    ∫ d, f d ∂(empMeasureInterval D s t) =
      ((t - s + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.Icc s t, f (D k) := by
  rw [empMeasureInterval_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure fun k _ ↦ integrable_dirac (by simp)]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ integral_dirac f (D k))
/-- Bochner integration against `avgMeasureInterval G s t` evaluates to the interval average of
integrals whenever `f` is integrable against each `G k` (`k ∈ [s, t]`). -/
theorem integral_avgMeasureInterval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {G : ℕ → Measure ℝ} {s t : ℕ}
    (hf : ∀ k ∈ Finset.Icc s t, Integrable f (G k)) :
    ∫ d, f d ∂(avgMeasureInterval G s t) =
      ((t - s + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.Icc s t, ∫ d, f d ∂(G k) := by
  rw [avgMeasureInterval_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure hf]
/-- Interval empirical objective `(t - s + 1)⁻¹ ∑_{k=s}^t F(x, D_k)`. -/
def empObjInterval {E : Type*} (F : E → ℝ → ℝ) (D : ℕ → ℝ) (s t : ℕ) (x : E) : ℝ :=
  ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, F x (D k)
theorem empObjInterval_def {E : Type*} (F : E → ℝ → ℝ) (D : ℕ → ℝ) (s t : ℕ) (x : E) :
    empObjInterval F D s t x = ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, F x (D k) := rfl
/-- `empObjInterval` equals the Bochner integral of `F x` against `empMeasureInterval D s t`. -/
theorem empObjInterval_eq_integral_empMeasureInterval {E : Type*} (F : E → ℝ → ℝ) (D : ℕ → ℝ)
    (s t : ℕ) (x : E) : empObjInterval F D s t x = ∫ d, F x d ∂(empMeasureInterval D s t) := by
  rw [integral_empMeasureInterval, smul_eq_mul, empObjInterval_def]
/-- Interval average population objective `(t - s + 1)⁻¹ ∑_{k=s}^t ∫ F(x, d) dG_k`. -/
def avgObjInterval {E : Type*} (F : E → ℝ → ℝ) (G : ℕ → Measure ℝ) (s t : ℕ) (x : E) : ℝ :=
  ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, ∫ d, F x d ∂(G k)
theorem avgObjInterval_def {E : Type*} (F : E → ℝ → ℝ) (G : ℕ → Measure ℝ) (s t : ℕ) (x : E) :
    avgObjInterval F G s t x =
      ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, ∫ d, F x d ∂(G k) := rfl
@[simp, grind =] theorem avgObjInterval_self {E : Type*} (F : E → ℝ → ℝ) (G : ℕ → Measure ℝ)
    (t : ℕ) (x : E) : avgObjInterval F G t t x = ∫ d, F x d ∂(G t) := by simp [avgObjInterval_def]
/-- `avgObjInterval` equals the Bochner integral of `F x` against `avgMeasureInterval G s t`. -/
theorem avgObjInterval_eq_integral_avgMeasureInterval {E : Type*} {F : E → ℝ → ℝ}
    {G : ℕ → Measure ℝ} {s t : ℕ} {x : E} (hF : ∀ k ∈ Finset.Icc s t, Integrable (F x) (G k)) :
    avgObjInterval F G s t x = ∫ d, F x d ∂(avgMeasureInterval G s t) := by
  rw [integral_avgMeasureInterval hF, smul_eq_mul, avgObjInterval_def]
/-- Interval empirical gradient `(t - s + 1)⁻¹ • ∑_{k=s}^t gradF x (D k)`. -/
def empGradInterval {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gradF : E → ℝ → E) (D : ℕ → ℝ) (s t : ℕ) (x : E) : E :=
  ((t - s + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.Icc s t, gradF x (D k)
theorem empGradInterval_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gradF : E → ℝ → E) (D : ℕ → ℝ) (s t : ℕ) (x : E) :
    empGradInterval gradF D s t x =
      ((t - s + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.Icc s t, gradF x (D k) := rfl
/-- `empGradInterval` equals the Bochner integral of `gradF x` against `empMeasureInterval`. -/
theorem empGradInterval_eq_integral_empMeasureInterval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (gradF : E → ℝ → E) (D : ℕ → ℝ) (s t : ℕ) (x : E) :
    empGradInterval gradF D s t x = ∫ d, gradF x d ∂(empMeasureInterval D s t) := by
  rw [integral_empMeasureInterval, empGradInterval_def]
/-- Interval average population gradient `(t - s + 1)⁻¹ • ∑_{k=s}^t ∫ gradF x d dG_k`. -/
def avgGradInterval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (gradF : E → ℝ → E) (G : ℕ → Measure ℝ) (s t : ℕ) (x : E) : E :=
  ((t - s + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.Icc s t, ∫ d, gradF x d ∂(G k)
theorem avgGradInterval_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (gradF : E → ℝ → E) (G : ℕ → Measure ℝ) (s t : ℕ) (x : E) :
    avgGradInterval gradF G s t x =
      ((t - s + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.Icc s t, ∫ d, gradF x d ∂(G k) := rfl
@[simp, grind =] theorem avgGradInterval_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (gradF : E → ℝ → E) (G : ℕ → Measure ℝ) (t : ℕ) (x : E) :
    avgGradInterval gradF G t t x = ∫ d, gradF x d ∂(G t) := by simp [avgGradInterval_def]
/-- `avgGradInterval` equals the Bochner integral of `gradF x` against `avgMeasureInterval`. -/
theorem avgGradInterval_eq_integral_avgMeasureInterval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {gradF : E → ℝ → E} {G : ℕ → Measure ℝ} {s t : ℕ} {x : E}
    (hg : ∀ k ∈ Finset.Icc s t, Integrable (gradF x) (G k)) :
    avgGradInterval gradF G s t x = ∫ d, gradF x d ∂(avgMeasureInterval G s t) := by
  rw [integral_avgMeasureInterval hg, avgGradInterval_def]
end IntervalMeasures

section KSAndRegret

/-- Uniform Kolmogorov-Smirnov deviation between empirical and average CDFs on `[s, t]`. -/
def ksSupInterval (D : ℕ → ℝ) (G : ℕ → Measure ℝ) (s t : ℕ) : ℝ :=
  sSup (Set.range fun y : ℝ ↦ |empCdfInterval D s t y - avgCdfInterval G s t y|)
theorem ksSupInterval_def (D : ℕ → ℝ) (G : ℕ → Measure ℝ) (s t : ℕ) :
    ksSupInterval D G s t =
      sSup (Set.range fun y : ℝ ↦ |empCdfInterval D s t y - avgCdfInterval G s t y|) := rfl
private lemma abs_empCdf_sub_avgCdf_le_one (D : ℕ → ℝ) (G : ℕ → Measure ℝ) (s t : ℕ) (y : ℝ) :
    |empCdfInterval D s t y - avgCdfInterval G s t y| ≤ 1 :=
  abs_sub_le_iff.mpr
    ⟨by linarith [(empCdfInterval_bounds D s t y).2, (avgCdfInterval_bounds G s t y).1],
     by linarith [(avgCdfInterval_bounds G s t y).2, (empCdfInterval_bounds D s t y).1]⟩
/-- Pointwise empirical-to-population CDF error is bounded by `ksSupInterval D G s t`. -/
theorem abs_empCdf_sub_avgCdf_le_ksSupInterval (D : ℕ → ℝ) (G : ℕ → Measure ℝ) (s t : ℕ) (y : ℝ) :
    |empCdfInterval D s t y - avgCdfInterval G s t y| ≤ ksSupInterval D G s t :=
  le_csSup ⟨1, by rintro _ ⟨z, rfl⟩; exact abs_empCdf_sub_avgCdf_le_one D G s t z⟩ ⟨y, rfl⟩
/-- Least-upper-bound characterization of `ksSupInterval D G s t ≤ c`. -/
theorem ksSupInterval_le_iff {D : ℕ → ℝ} {G : ℕ → Measure ℝ} {s t : ℕ} {c : ℝ} :
    ksSupInterval D G s t ≤ c ↔
      ∀ y : ℝ, |empCdfInterval D s t y - avgCdfInterval G s t y| ≤ c :=
  ⟨fun h y ↦ (abs_empCdf_sub_avgCdf_le_ksSupInterval D G s t y).trans h,
   fun h ↦ csSup_le (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ hy ▸ h y⟩
/-- Nonnegativity of `ksSupInterval`. -/
theorem ksSupInterval_nonneg (D : ℕ → ℝ) (G : ℕ → Measure ℝ) (s t : ℕ) :
    0 ≤ ksSupInterval D G s t :=
  (abs_nonneg _).trans (abs_empCdf_sub_avgCdf_le_ksSupInterval D G s t 0)
/-- `ksSupInterval D G s t` is always at most `1`. -/
theorem ksSupInterval_le_one (D : ℕ → ℝ) (G : ℕ → Measure ℝ) (s t : ℕ) :
    ksSupInterval D G s t ≤ 1 := ksSupInterval_le_iff.mpr (abs_empCdf_sub_avgCdf_le_one D G s t)
/-- For `s ≤ t` and probability measures `G k`, `ksSupInterval` equals `kolmogorovSmirnovDist`. -/
theorem ksSupInterval_eq_kolmogorovSmirnovDist (D : ℕ → ℝ) {G : ℕ → Measure ℝ} {s t : ℕ}
    (hst : s ≤ t) (hG : ∀ k ∈ Finset.Icc s t, IsProbabilityMeasure (G k)) :
    ksSupInterval D G s t =
      kolmogorovSmirnovDist (empMeasureInterval D s t) (avgMeasureInterval G s t) := by
  rw [ksSupInterval_def, kolmogorovSmirnovDist_def]
  simp_rw [cdf_empMeasureInterval D hst, cdf_avgMeasureInterval hst hG]
/-- Two-interval empirical Kolmogorov-Smirnov discrepancy across all `y : ℝ`. -/
def empKsDiff (D : ℕ → ℝ) (s₁ t₁ s₂ t₂ : ℕ) : ℝ :=
  sSup (Set.range fun y : ℝ ↦ |empCdfInterval D s₁ t₁ y - empCdfInterval D s₂ t₂ y|)
theorem empKsDiff_def (D : ℕ → ℝ) (s₁ t₁ s₂ t₂ : ℕ) :
    empKsDiff D s₁ t₁ s₂ t₂ =
      sSup (Set.range fun y : ℝ ↦ |empCdfInterval D s₁ t₁ y - empCdfInterval D s₂ t₂ y|) := rfl
private lemma abs_empCdf_sub_empCdf_le_one (D : ℕ → ℝ) (s₁ t₁ s₂ t₂ : ℕ) (y : ℝ) :
    |empCdfInterval D s₁ t₁ y - empCdfInterval D s₂ t₂ y| ≤ 1 :=
  abs_sub_le_iff.mpr
    ⟨by linarith [(empCdfInterval_bounds D s₁ t₁ y).2, (empCdfInterval_bounds D s₂ t₂ y).1],
     by linarith [(empCdfInterval_bounds D s₂ t₂ y).2, (empCdfInterval_bounds D s₁ t₁ y).1]⟩
/-- Pointwise two-interval empirical CDF difference is bounded by `empKsDiff`. -/
theorem abs_empCdf_sub_le_empKsDiff (D : ℕ → ℝ) (s₁ t₁ s₂ t₂ : ℕ) (y : ℝ) :
    |empCdfInterval D s₁ t₁ y - empCdfInterval D s₂ t₂ y| ≤ empKsDiff D s₁ t₁ s₂ t₂ :=
  le_csSup ⟨1, by rintro _ ⟨z, rfl⟩; exact abs_empCdf_sub_empCdf_le_one D s₁ t₁ s₂ t₂ z⟩ ⟨y, rfl⟩
/-- Least-upper-bound characterization of `empKsDiff D s₁ t₁ s₂ t₂ ≤ c`. -/
theorem empKsDiff_le_iff {D : ℕ → ℝ} {s₁ t₁ s₂ t₂ : ℕ} {c : ℝ} :
    empKsDiff D s₁ t₁ s₂ t₂ ≤ c ↔
      ∀ y : ℝ, |empCdfInterval D s₁ t₁ y - empCdfInterval D s₂ t₂ y| ≤ c :=
  ⟨fun h y ↦ (abs_empCdf_sub_le_empKsDiff D s₁ t₁ s₂ t₂ y).trans h,
   fun h ↦ csSup_le (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ hy ▸ h y⟩
/-- Nonnegativity of `empKsDiff`. -/
theorem empKsDiff_nonneg (D : ℕ → ℝ) (s₁ t₁ s₂ t₂ : ℕ) : 0 ≤ empKsDiff D s₁ t₁ s₂ t₂ :=
  (abs_nonneg _).trans (abs_empCdf_sub_le_empKsDiff D s₁ t₁ s₂ t₂ 0)
@[simp, grind =] theorem empKsDiff_self (D : ℕ → ℝ) (s t : ℕ) : empKsDiff D s t s t = 0 :=
  le_antisymm (empKsDiff_le_iff.mpr fun _ ↦ by simp) (empKsDiff_nonneg D s t s t)
/-- For `s₁ ≤ t₁` and `s₂ ≤ t₂`, `empKsDiff` equals `kolmogorovSmirnovDist` of the empirical
interval measures. -/
theorem empKsDiff_eq_kolmogorovSmirnovDist (D : ℕ → ℝ) {s₁ t₁ s₂ t₂ : ℕ}
    (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂) :
    empKsDiff D s₁ t₁ s₂ t₂ =
      kolmogorovSmirnovDist (empMeasureInterval D s₁ t₁) (empMeasureInterval D s₂ t₂) := by
  rw [empKsDiff_def, kolmogorovSmirnovDist_def]
  simp_rw [cdf_empMeasureInterval D h₁, cdf_empMeasureInterval D h₂]
/-- Restricted two-interval empirical Kolmogorov-Smirnov discrepancy over `[0, u]`. -/
def empKsDiffOn (D : ℕ → ℝ) (u : ℝ) (s₁ t₁ s₂ t₂ : ℕ) : ℝ :=
  sSup ((fun y : ℝ ↦ |empCdfInterval D s₁ t₁ y - empCdfInterval D s₂ t₂ y|) '' Set.Icc 0 u)
theorem empKsDiffOn_def (D : ℕ → ℝ) (u : ℝ) (s₁ t₁ s₂ t₂ : ℕ) :
    empKsDiffOn D u s₁ t₁ s₂ t₂ =
      sSup ((fun y : ℝ ↦ |empCdfInterval D s₁ t₁ y - empCdfInterval D s₂ t₂ y|) '' Set.Icc 0 u) :=
  rfl
/-- Pointwise empirical CDF difference at `y ∈ [0, u]` is bounded by `empKsDiffOn`. -/
theorem abs_empCdf_sub_le_empKsDiffOn (D : ℕ → ℝ) {u y : ℝ} (hy : y ∈ Set.Icc 0 u)
    (s₁ t₁ s₂ t₂ : ℕ) :
    |empCdfInterval D s₁ t₁ y - empCdfInterval D s₂ t₂ y| ≤ empKsDiffOn D u s₁ t₁ s₂ t₂ :=
  le_csSup ⟨1, by rintro _ ⟨z, _, rfl⟩; exact abs_empCdf_sub_empCdf_le_one D s₁ t₁ s₂ t₂ z⟩
    ⟨y, hy, rfl⟩
/-- Least-upper-bound characterization of `empKsDiffOn D u s₁ t₁ s₂ t₂ ≤ c` when `0 ≤ u`. -/
theorem empKsDiffOn_le_iff {D : ℕ → ℝ} {u c : ℝ} (hu : 0 ≤ u) {s₁ t₁ s₂ t₂ : ℕ} :
    empKsDiffOn D u s₁ t₁ s₂ t₂ ≤ c ↔
      ∀ y ∈ Set.Icc 0 u, |empCdfInterval D s₁ t₁ y - empCdfInterval D s₂ t₂ y| ≤ c :=
  ⟨fun h _ hy ↦ (abs_empCdf_sub_le_empKsDiffOn D hy s₁ t₁ s₂ t₂).trans h,
   fun h ↦ csSup_le ((Set.nonempty_Icc.mpr hu).image _) fun _ ⟨y, hy, hr⟩ ↦ hr ▸ h y hy⟩
/-- Nonnegativity of `empKsDiffOn`. -/
theorem empKsDiffOn_nonneg (D : ℕ → ℝ) (u : ℝ) (s₁ t₁ s₂ t₂ : ℕ) :
    0 ≤ empKsDiffOn D u s₁ t₁ s₂ t₂ := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
/-- The restricted empirical KS discrepancy on `[0, u]` is at most the unrestricted `empKsDiff`. -/
theorem empKsDiffOn_le_empKsDiff (D : ℕ → ℝ) (u : ℝ) (s₁ t₁ s₂ t₂ : ℕ) :
    empKsDiffOn D u s₁ t₁ s₂ t₂ ≤ empKsDiff D s₁ t₁ s₂ t₂ := by
  rcases le_or_gt 0 u with hu | hu
  · exact (empKsDiffOn_le_iff hu).mpr fun y _ ↦ abs_empCdf_sub_le_empKsDiff D s₁ t₁ s₂ t₂ y
  · rw [empKsDiffOn_def, Set.Icc_eq_empty_of_lt hu, Set.image_empty, Real.sSup_empty]
    exact empKsDiff_nonneg D s₁ t₁ s₂ t₂
/-- Triangle inequality bounding `empKsDiff` by concentration radii plus `tvVariation G a b`. -/
theorem empKsDiff_le_ksSup_add_ksSup_add_tvVariation {D : ℕ → ℝ} {G : ℕ → Measure ℝ}
    {a b s₁ t₁ s₂ t₂ : ℕ} (hG : ∀ k ∈ Finset.Icc a b, IsProbabilityMeasure (G k))
    (ha₁ : a ≤ s₁) (h₁ : s₁ ≤ t₁) (hb₁ : t₁ ≤ b)
    (ha₂ : a ≤ s₂) (h₂ : s₂ ≤ t₂) (hb₂ : t₂ ≤ b) :
    empKsDiff D s₁ t₁ s₂ t₂ ≤
      ksSupInterval D G s₁ t₁ + ksSupInterval D G s₂ t₂ + tvVariation G a b := by
  rw [empKsDiff_le_iff]; intro y
  have h1 := abs_empCdf_sub_avgCdf_le_ksSupInterval D G s₁ t₁ y
  have h2 := abs_empCdf_sub_avgCdf_le_ksSupInterval D G s₂ t₂ y
  have h3 := abs_avgCdfInterval_sub_le_tvVariation hG ha₁ h₁ hb₁ ha₂ h₂ hb₂ y
  have htri1 := abs_sub_le (empCdfInterval D s₁ t₁ y) (avgCdfInterval G s₁ t₁ y)
    (empCdfInterval D s₂ t₂ y)
  have htri2 := abs_sub_le (avgCdfInterval G s₁ t₁ y) (avgCdfInterval G s₂ t₂ y)
    (empCdfInterval D s₂ t₂ y)
  rw [abs_sub_comm (avgCdfInterval G s₂ t₂ y)] at htri2; linarith
/-- Two-sample nonstationarity detection threshold
`2 * √(log (2 * T^2 / δ) / n₁) + 2 * √(log (2 * T^2 / δ) / n₂)`. -/
def detectThreshold (T : ℕ) (δ : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  2 * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / (n₁ : ℝ)) +
    2 * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / (n₂ : ℝ))
theorem detectThreshold_def (T : ℕ) (δ : ℝ) (n₁ n₂ : ℕ) :
    detectThreshold T δ n₁ n₂ =
      2 * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / (n₁ : ℝ)) +
        2 * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / (n₂ : ℝ)) := rfl
/-- High-probability DKW concentration event across all subintervals `[s, t] ⊆ [0, T)`. -/
def goodEvent {Ω : Type*} (T : ℕ) (δ : ℝ) (G : ℕ → Measure ℝ) (D : ℕ → Ω → ℝ) : Set Ω :=
  {ω | ∀ s t, s ≤ t → t < T →
    ksSupInterval (fun k ↦ D k ω) G s t ≤
      Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - s + 1 : ℕ) : ℝ))}
theorem goodEvent_def {Ω : Type*} (T : ℕ) (δ : ℝ) (G : ℕ → Measure ℝ) (D : ℕ → Ω → ℝ) :
    goodEvent T δ G D =
      {ω | ∀ s t, s ≤ t → t < T →
        ksSupInterval (fun k ↦ D k ω) G s t ≤
          Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - s + 1 : ℕ) : ℝ))} := rfl
@[simp, grind =] theorem mem_goodEvent_iff {Ω : Type*} {T : ℕ} {δ : ℝ} {G : ℕ → Measure ℝ}
    {D : ℕ → Ω → ℝ} {ω : Ω} :
    ω ∈ goodEvent T δ G D ↔
      ∀ s t, s ≤ t → t < T →
        ksSupInterval (fun k ↦ D k ω) G s t ≤
          Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - s + 1 : ℕ) : ℝ)) := Iff.rfl
/-- Cumulative dynamic regret `∑_{t < T} (f t (x t) - f t (xStar t))`. -/
def dynamicRegret {E : Type*} (f : ℕ → E → ℝ) (x xStar : ℕ → E) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, (f t (x t) - f t (xStar t))
theorem dynamicRegret_def {E : Type*} (f : ℕ → E → ℝ) (x xStar : ℕ → E) (T : ℕ) :
    dynamicRegret f x xStar T = ∑ t ∈ Finset.range T, (f t (x t) - f t (xStar t)) := rfl
@[simp, grind =] theorem dynamicRegret_zero {E : Type*} (f : ℕ → E → ℝ) (x xStar : ℕ → E) :
    dynamicRegret f x xStar 0 = 0 := by simp [dynamicRegret_def]

end KSAndRegret

/-! ### 3. Newsvendor Cost, Gradient, Convexity, and Global Minimal Separation -/

section Newsvendor

/-- Piecewise-linear newsvendor loss `h * (x - d)₊ + b * (d - x)₊`. -/
def newsvendorLoss (h b x d : ℝ) : ℝ := h * max (x - d) 0 + b * max (d - x) 0
theorem newsvendorLoss_def (h b x d : ℝ) :
    newsvendorLoss h b x d = h * max (x - d) 0 + b * max (d - x) 0 := rfl

/-- Expected newsvendor cost `∫ newsvendorLoss h b x d ∂μ`. -/
def newsvendorCost (h b : ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ := ∫ d, newsvendorLoss h b x d ∂μ
theorem newsvendorCost_def (h b : ℝ) (μ : Measure ℝ) (x : ℝ) :
    newsvendorCost h b μ x = ∫ d, newsvendorLoss h b x d ∂μ := rfl

/-- Population newsvendor gradient `(h + b) * cdf μ x - b`. -/
def newsvendorGrad (h b : ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ := (h + b) * cdf μ x - b
theorem newsvendorGrad_def (h b : ℝ) (μ : Measure ℝ) (x : ℝ) :
    newsvendorGrad h b μ x = (h + b) * cdf μ x - b := rfl

/-- Sample newsvendor subgradient `(h + b) * 1_{d ≤ x} - b`. -/
def newsvendorSubgrad (h b x d : ℝ) : ℝ := (h + b) * (if d ≤ x then 1 else 0) - b
theorem newsvendorSubgrad_def (h b x d : ℝ) :
    newsvendorSubgrad h b x d = (h + b) * (if d ≤ x then 1 else 0) - b := rfl

/-- Nonnegativity of `newsvendorLoss` for nonnegative unit costs `h, b ≥ 0`. -/
theorem newsvendorLoss_nonneg {h b : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (x d : ℝ) :
    0 ≤ newsvendorLoss h b x d := by rw [newsvendorLoss_def]; positivity

/-- Boundedness of `newsvendorLoss` on `[0, xBar] × [0, xBar]`. -/
theorem newsvendorLoss_le_of_mem_Icc {h b xBar x d : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hx : x ∈ Set.Icc 0 xBar) (hd : d ∈ Set.Icc 0 xBar) :
    newsvendorLoss h b x d ≤ (h + b) * xBar := by
  rw [newsvendorLoss_def]
  rcases le_total d x with hdx | hxd
  · rw [max_eq_left (sub_nonneg.mpr hdx), max_eq_right (sub_nonpos.mpr hdx), mul_zero, add_zero]
    nlinarith [hx.2, hd.1]
  · rw [max_eq_right (sub_nonpos.mpr hxd), max_eq_left (sub_nonneg.mpr hxd), mul_zero, zero_add]
    nlinarith [hd.2, hx.1]

/-- Lipschitz continuity of `newsvendorLoss h b · d` with constant `h + b`. -/
theorem abs_newsvendorLoss_sub_le {h b : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (x₁ x₂ d : ℝ) :
    |newsvendorLoss h b x₁ d - newsvendorLoss h b x₂ d| ≤ (h + b) * |x₁ - x₂| := by
  have hm1 : |max (x₁ - d) 0 - max (x₂ - d) 0| ≤ |x₁ - x₂| := by
    simpa [Real.dist_eq] using
      (((LipschitzWith.id.sub (LipschitzWith.const d)).max_const 0).dist_le_mul x₁ x₂)
  have hm2 : |max (d - x₁) 0 - max (d - x₂) 0| ≤ |x₁ - x₂| := by
    simpa [Real.dist_eq] using
      ((((LipschitzWith.const d).sub LipschitzWith.id).max_const 0).dist_le_mul x₁ x₂)
  rw [newsvendorLoss_def, newsvendorLoss_def,
    show h * max (x₁ - d) 0 + b * max (d - x₁) 0 - (h * max (x₂ - d) 0 + b * max (d - x₂) 0) =
      h * (max (x₁ - d) 0 - max (x₂ - d) 0) + b * (max (d - x₁) 0 - max (d - x₂) 0) by ring]
  refine ((abs_add_le _ _).trans ?_).trans_eq (by ring : h * |x₁ - x₂| + b * |x₁ - x₂| = _)
  rw [abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left hm1 hh) (mul_le_mul_of_nonneg_left hm2 hb)

/-- Integrability of `newsvendorLoss h b x` against any probability measure on `[0, xBar]`. -/
theorem integrable_newsvendorLoss {h b xBar : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc 0 xBar)ᶜ = 0) (x : ℝ) : Integrable (newsvendorLoss h b x) μ := by
  have hcont : Continuous (newsvendorLoss h b x) := by unfold newsvendorLoss; fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  have hae : ∀ᵐ d ∂μ, d ∈ Set.Icc 0 xBar := by rwa [ae_iff]
  exact Integrable.of_bound hcont.aestronglyMeasurable M (hae.mono fun d hd ↦ hM d hd)

/-- Integrability of `newsvendorSubgrad h b x` against any probability measure. -/
theorem integrable_newsvendorSubgrad (h b x : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (newsvendorSubgrad h b x) μ := by
  have hmeas : Measurable (newsvendorSubgrad h b x) := by
    rw [show newsvendorSubgrad h b x =
        fun d ↦ (h + b) * (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) d - b by
      ext d; by_cases hd : d ≤ x <;> simp [newsvendorSubgrad_def, hd]]
    exact (measurable_const.mul (measurable_const.indicator measurableSet_Iic)).sub measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable (|h + b| + |b|) (ae_of_all _ fun d ↦ ?_)
  rw [Real.norm_eq_abs, newsvendorSubgrad_def]
  by_cases hd : d ≤ x <;> simp only [hd, ↓reduceIte, mul_one, mul_zero, zero_sub, abs_neg]
  · exact abs_sub _ _
  · linarith [abs_nonneg (h + b)]

/-- Expectation of `newsvendorSubgrad h b x` under `μ` equals `newsvendorGrad h b μ x`. -/
theorem integral_newsvendorSubgrad (h b x : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫ d, newsvendorSubgrad h b x d ∂μ = newsvendorGrad h b μ x := by
  have heq : ∀ d, newsvendorSubgrad h b x d =
      (h + b) * (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) d - b := fun d ↦ by
    by_cases hd : d ≤ x <;> simp [newsvendorSubgrad_def, hd]
  simp_rw [heq]
  rw [integral_sub (((integrable_const (1 : ℝ)).indicator measurableSet_Iic).const_mul (h + b))
      (integrable_const b), integral_const_mul,
    integral_indicator_const _ measurableSet_Iic, integral_const, probReal_univ, smul_eq_mul,
    smul_eq_mul, mul_one, one_mul, ← cdf_eq_real, newsvendorGrad_def]

/-- Empirical interval gradient of `newsvendorSubgrad` equals `(h + b) * empCdfInterval - b`. -/
theorem empGradInterval_newsvendorSubgrad (h b : ℝ) (D : ℕ → ℝ) {s t : ℕ} (hst : s ≤ t) (x : ℝ) :
    empGradInterval (newsvendorSubgrad h b) D s t x = (h + b) * empCdfInterval D s t x - b := by
  have _ : IsProbabilityMeasure (empMeasureInterval D s t) :=
    isProbabilityMeasure_empMeasureInterval D hst
  rw [empGradInterval_eq_integral_empMeasureInterval, integral_newsvendorSubgrad,
    newsvendorGrad_def, cdf_empMeasureInterval D hst]

/-- Average interval gradient of `newsvendorSubgrad` equals `(h + b) * avgCdfInterval - b`. -/
theorem avgGradInterval_newsvendorSubgrad (h b : ℝ) {G : ℕ → Measure ℝ} {s t : ℕ} (hst : s ≤ t)
    (hG : ∀ k ∈ Finset.Icc s t, IsProbabilityMeasure (G k)) (x : ℝ) :
    avgGradInterval (newsvendorSubgrad h b) G s t x = (h + b) * avgCdfInterval G s t x - b := by
  have _ : IsProbabilityMeasure (avgMeasureInterval G s t) :=
    isProbabilityMeasure_avgMeasureInterval hst hG
  rw [avgGradInterval_eq_integral_avgMeasureInterval fun k hk ↦ by
        have _ : IsProbabilityMeasure (G k) := hG k hk
        exact integrable_newsvendorSubgrad h b x (G k),
    integral_newsvendorSubgrad, newsvendorGrad_def, cdf_avgMeasureInterval hst hG]

private lemma intervalIntegral_indicator_Ici_of_le {y x : ℝ} (hyx : y ≤ x) (d : ℝ) :
    ∫ u in y..x, (if d ≤ u then (1 : ℝ) else 0) = max (x - d) 0 - max (y - d) 0 := by
  rw [show (fun u ↦ if d ≤ u then (1 : ℝ) else 0) = (Set.Ici d).indicator (fun _ ↦ (1 : ℝ)) by
      ext u; by_cases h : d ≤ u <;> simp [h],
    intervalIntegral.integral_of_le hyx, setIntegral_indicator measurableSet_Ici,
    setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  have hmeas : volume (Set.Ioc y x ∩ Set.Ici d) = volume (Set.Ioc (max y d) x) := by
    rcases le_or_gt d y with hdy | hyd
    · rw [max_eq_left hdy]; congr 1; ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, and_iff_left_iff_imp]
      exact fun hu ↦ hdy.trans hu.1.le
    · rcases le_or_gt d x with hdx | hxd
      · rw [max_eq_right hyd.le, show Set.Ioc y x ∩ Set.Ici d = Set.Icc d x by
          ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
          exact ⟨fun ⟨⟨_, hux⟩, hdu⟩ ↦ ⟨hdu, hux⟩,
            fun ⟨hdu, hux⟩ ↦ ⟨⟨hyd.trans_le hdu, hux⟩, hdu⟩⟩,
          Real.volume_Icc, Real.volume_Ioc]
      · rw [max_eq_right hyd.le, Set.Ioc_eq_empty (not_lt.mpr hxd.le),
          show Set.Ioc y x ∩ Set.Ici d = ∅ by
            ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici,
              Set.mem_empty_iff_false, iff_false, not_and, not_le]
            exact fun hu ↦ hu.2.trans_lt hxd]
  rw [hmeas, Real.volume_Ioc, ENNReal.toReal_ofReal']
  rcases le_total y d with hyd | hdy
  · rcases le_total d x with hdx | hxd <;>
      [rw [max_eq_right hyd, max_eq_left (sub_nonneg.mpr hdx), max_eq_right (sub_nonpos.mpr hyd),
        sub_zero];
       rw [max_eq_right hyd, max_eq_right (sub_nonpos.mpr hxd), max_eq_right (sub_nonpos.mpr hyd),
        sub_zero]]
  · rw [max_eq_left hdy, max_eq_left (sub_nonneg.mpr hyx),
      max_eq_left (sub_nonneg.mpr (hdy.trans hyx)), max_eq_left (sub_nonneg.mpr hdy)]; ring

private lemma newsvendorLoss_sub_eq_intervalIntegral (h b x y d : ℝ) :
    newsvendorLoss h b x d - newsvendorLoss h b y d = ∫ u in y..x, newsvendorSubgrad h b u d := by
  have hrew : ∀ z : ℝ, newsvendorLoss h b z d = (h + b) * max (z - d) 0 - b * (z - d) := fun z ↦ by
    rw [newsvendorLoss_def]; rcases le_total d z with hdz | hzd
    · rw [max_eq_left (sub_nonneg.mpr hdz), max_eq_right (sub_nonpos.mpr hdz)]; ring
    · rw [max_eq_right (sub_nonpos.mpr hzd), max_eq_left (sub_nonneg.mpr hzd)]; ring
  have hbase : ∀ a c : ℝ, a ≤ c →
      newsvendorLoss h b c d - newsvendorLoss h b a d = ∫ u in a..c, newsvendorSubgrad h b u d :=
    fun a c hac ↦ by
      have hint1 : IntervalIntegrable (fun u : ℝ ↦ if d ≤ u then (1 : ℝ) else 0) volume a c :=
        Monotone.intervalIntegrable fun u₁ u₂ hu ↦ by
          by_cases h1 : d ≤ u₁ <;> [simp [h1, h1.trans hu]; (split_ifs <;> norm_num)]
      have hcalc : ∫ u in a..c, newsvendorSubgrad h b u d =
          (h + b) * (∫ u in a..c, if d ≤ u then (1 : ℝ) else 0) - b * (c - a) := by
        simp_rw [newsvendorSubgrad_def]
        rw [intervalIntegral.integral_sub (hint1.const_mul (h + b)) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hcalc, intervalIntegral_indicator_Ici_of_le hac d, hrew c, hrew a]; ring
  rcases le_total y x with hyx | hxy
  · exact hbase y x hyx
  · rw [intervalIntegral.integral_symm, ← hbase x y hxy]; ring

/-- Exact Fubini identity: for any probability measure `μ` supported on `[0, xBar]`,
`newsvendorCost h b μ x - newsvendorCost h b μ y = ∫ u in y..x, newsvendorGrad h b μ u`. -/
theorem newsvendorCost_sub_eq_integral_grad {h b xBar : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Set.Icc 0 xBar)ᶜ = 0) (x y : ℝ) :
    newsvendorCost h b μ x - newsvendorCost h b μ y = ∫ u in y..x, newsvendorGrad h b μ u := by
  have _ : IsFiniteMeasure (volume.restrict (Set.uIoc y x)) := ⟨by simp⟩
  have hint_ind : Integrable (Function.uncurry fun u d : ℝ ↦ if d ≤ u then (1 : ℝ) else 0)
      ((volume.restrict (Set.uIoc y x)).prod μ) := by
    have hmeas : Measurable (Function.uncurry fun u d : ℝ ↦ if d ≤ u then (1 : ℝ) else 0) := by
      rw [show (Function.uncurry fun u d : ℝ ↦ if d ≤ u then (1 : ℝ) else 0) =
          {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun _ ↦ (1 : ℝ)) by
        ext ⟨u, d⟩; by_cases hdu : d ≤ u <;> simp [hdu]]
      exact measurable_const.indicator (isClosed_le continuous_snd continuous_fst).measurableSet
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ⟨u, d⟩ ↦ ?_)
    by_cases hdu : d ≤ u <;> simp [hdu]
  have hint_prod : Integrable (Function.uncurry fun u d ↦ newsvendorSubgrad h b u d)
      ((volume.restrict (Set.uIoc y x)).prod μ) :=
    (hint_ind.const_mul (h + b)).sub (integrable_const b)
  rw [newsvendorCost_def, newsvendorCost_def,
    ← integral_sub (integrable_newsvendorLoss hsupp x) (integrable_newsvendorLoss hsupp y)]
  simp_rw [newsvendorLoss_sub_eq_intervalIntegral]
  rw [← MeasureTheory.intervalIntegral_integral_swap hint_prod]
  simp_rw [integral_newsvendorSubgrad]

private lemma monotone_newsvendorGrad {h b : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (μ : Measure ℝ) :
    Monotone (newsvendorGrad h b μ) := fun _ _ hxy ↦
  sub_le_sub_right (mul_le_mul_of_nonneg_left (monotone_cdf μ hxy) (by linarith)) b

/-- First-order convexity inequality for `newsvendorCost`:
`newsvendorCost h b μ x - newsvendorCost h b μ y ≤ (x - y) * newsvendorGrad h b μ x`. -/
theorem newsvendorCost_sub_le_mul_grad {h b xBar : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Set.Icc 0 xBar)ᶜ = 0)
    (hh : 0 ≤ h) (hb : 0 ≤ b) (x y : ℝ) :
    newsvendorCost h b μ x - newsvendorCost h b μ y ≤ (x - y) * newsvendorGrad h b μ x := by
  rw [newsvendorCost_sub_eq_integral_grad hsupp x y]
  have hmono := monotone_newsvendorGrad hh hb μ
  rcases le_total y x with hyx | hxy
  · exact (intervalIntegral.integral_mono_on hyx hmono.intervalIntegrable intervalIntegrable_const
      fun u hu ↦ hmono hu.2).trans_eq (by simp)
  · rw [intervalIntegral.integral_symm]
    have hge : (y - x) * newsvendorGrad h b μ x ≤ ∫ u in x..y, newsvendorGrad h b μ u :=
      (by simp : (y - x) * newsvendorGrad h b μ x = ∫ _u in x..y, newsvendorGrad h b μ x).trans_le
        (intervalIntegral.integral_mono_on hxy intervalIntegrable_const hmono.intervalIntegrable
          fun u hu ↦ hmono hu.1)
    linarith

/-- Domain-bounded first-order suboptimality bound on `[0, xBar]`:
`newsvendorCost h b μ x - newsvendorCost h b μ y ≤ xBar * |newsvendorGrad h b μ x|`. -/
theorem newsvendorCost_sub_le_xBar_mul_abs_grad {h b xBar : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Set.Icc 0 xBar)ᶜ = 0)
    (hh : 0 ≤ h) (hb : 0 ≤ b) {x y : ℝ} (hx : x ∈ Set.Icc 0 xBar) (hy : y ∈ Set.Icc 0 xBar) :
    newsvendorCost h b μ x - newsvendorCost h b μ y ≤ xBar * |newsvendorGrad h b μ x| := by
  have hxy : |x - y| ≤ xBar := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  exact (newsvendorCost_sub_le_mul_grad hsupp hh hb x y).trans <|
    (le_abs_self _).trans <| (abs_mul _ _).le.trans <|
      mul_le_mul_of_nonneg_right hxy (abs_nonneg _)

/-- The `α`-global minimal separation condition on `[0, xBar]`: `μ` is supported on `[0, xBar]`
with globally continuous CDF differentiable within `[0, xBar]` and derivative within `[0, xBar]`
bounded below by `α > 0` throughout `[0, xBar]`. -/
def IsGlobalMinSep (α xBar : ℝ) (μ : Measure ℝ) : Prop :=
  0 < α ∧ 0 < xBar ∧ μ (Set.Icc 0 xBar)ᶜ = 0 ∧ Continuous (cdf μ) ∧
    ∀ x ∈ Set.Icc 0 xBar,
      DifferentiableWithinAt ℝ (cdf μ) (Set.Icc 0 xBar) x ∧
        α ≤ derivWithin (cdf μ) (Set.Icc 0 xBar) x

theorem isGlobalMinSep_def (α xBar : ℝ) (μ : Measure ℝ) :
    IsGlobalMinSep α xBar μ =
      (0 < α ∧ 0 < xBar ∧ μ (Set.Icc 0 xBar)ᶜ = 0 ∧ Continuous (cdf μ) ∧
        ∀ x ∈ Set.Icc 0 xBar,
          DifferentiableWithinAt ℝ (cdf μ) (Set.Icc 0 xBar) x ∧
            α ≤ derivWithin (cdf μ) (Set.Icc 0 xBar) x) := rfl

@[simp, grind =] theorem isGlobalMinSep_iff {α xBar : ℝ} {μ : Measure ℝ} :
    IsGlobalMinSep α xBar μ ↔
      0 < α ∧ 0 < xBar ∧ μ (Set.Icc 0 xBar)ᶜ = 0 ∧ Continuous (cdf μ) ∧
        ∀ x ∈ Set.Icc 0 xBar,
          DifferentiableWithinAt ℝ (cdf μ) (Set.Icc 0 xBar) x ∧
            α ≤ derivWithin (cdf μ) (Set.Icc 0 xBar) x := Iff.rfl

namespace IsGlobalMinSep

private lemma cdf_zero_and_xBar {α xBar : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsep : IsGlobalMinSep α xBar μ) : cdf μ 0 = 0 ∧ cdf μ xBar = 1 := by
  refine ⟨?_, ?_⟩
  · have hneg : ∀ y < (0 : ℝ), cdf μ y = 0 := fun y hy ↦ by
      rw [cdf_eq_real, measureReal_eq_zero_iff]
      refine measure_mono_null (fun d hd ↦ ?_) hsep.2.2.1
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
      exact Or.inl (lt_of_le_of_lt hd hy)
    obtain ⟨u, _, hu_lt, hu_lim⟩ := exists_seq_strictMono_tendsto (0 : ℝ)
    have hlim : Tendsto (fun n ↦ cdf μ (u n)) atTop (𝓝 (cdf μ 0)) :=
      (hsep.2.2.2.1.tendsto 0).comp hu_lim
    rw [show (fun n ↦ cdf μ (u n)) = fun _ ↦ (0 : ℝ) from funext fun n ↦ hneg (u n) (hu_lt n)]
      at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · rw [cdf_eq_real]
    have hcompl : μ (Set.Iic xBar)ᶜ = 0 := by
      refine measure_mono_null (fun d hd ↦ ?_) hsep.2.2.1
      simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hd
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]; exact Or.inr hd
    rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Iic).mp hcompl, ENNReal.toReal_one]

private lemma monotoneOn_cdf_sub {α xBar : ℝ} {μ : Measure ℝ} (hsep : IsGlobalMinSep α xBar μ) :
    MonotoneOn (fun x ↦ cdf μ x - α * x) (Set.Icc 0 xBar) := by
  have hcont : ContinuousOn (fun x ↦ cdf μ x - α * x) (Set.Icc 0 xBar) :=
    hsep.2.2.2.1.continuousOn.sub (continuous_const.mul continuous_id).continuousOn
  have hdiff : DifferentiableOn ℝ (fun x ↦ cdf μ x - α * x) (interior (Set.Icc 0 xBar)) := by
    intro x hx; rw [interior_Icc] at hx
    have hd := (hsep.2.2.2.2 x (Set.Ioo_subset_Icc_self hx)).1.differentiableAt
      (Icc_mem_nhds hx.1 hx.2)
    exact (hd.fun_sub (differentiableAt_id.const_mul α)).differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 xBar) hcont hdiff fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hmem : Set.Icc 0 xBar ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hd := (hsep.2.2.2.2 x (Set.Ioo_subset_Icc_self hx)).1.differentiableAt hmem
  have hlin : HasDerivAt (fun y : ℝ ↦ α * y) α x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul α
  rw [(hd.hasDerivAt.fun_sub hlin).deriv, ← derivWithin_of_mem_nhds hmem]
  exact sub_nonneg.mpr (hsep.2.2.2.2 x (Set.Ioo_subset_Icc_self hx)).2

/-- Under `IsGlobalMinSep α xBar μ`, the separation parameter satisfies `α * xBar ≤ 1`. -/
theorem alpha_mul_xBar_le_one {α xBar : ℝ} {μ : Measure ℝ} (hsep : IsGlobalMinSep α xBar μ) :
    α * xBar ≤ 1 := by
  have hmono := hsep.monotoneOn_cdf_sub
    (Set.left_mem_Icc.mpr hsep.2.1.le) (Set.right_mem_Icc.mpr hsep.2.1.le) hsep.2.1.le
  linarith [cdf_nonneg μ 0, cdf_le_one μ xBar]

/-- Under `IsGlobalMinSep`, `newsvendorCost h b μ` has derivative `newsvendorGrad h b μ x`. -/
theorem hasDerivAt_newsvendorCost {α xBar h b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsep : IsGlobalMinSep α xBar μ) (x : ℝ) :
    HasDerivAt (newsvendorCost h b μ) (newsvendorGrad h b μ x) x := by
  have hg_cont : Continuous (newsvendorGrad h b μ) :=
    (continuous_const.mul hsep.2.2.2.1).sub continuous_const
  have hftc : HasDerivAt
      (fun y ↦ newsvendorCost h b μ 0 + ∫ u in (0 : ℝ)..y, newsvendorGrad h b μ u)
      (newsvendorGrad h b μ x) x := by
    convert (hasDerivAt_const x (newsvendorCost h b μ 0)).fun_add
      (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 x)
        hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt) using 1
    ring
  refine hftc.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  dsimp only; linarith [newsvendorCost_sub_eq_integral_grad (h := h) (b := b) hsep.2.2.1 y 0]

private lemma quadratic_lower_bound {α xBar h b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsep : IsGlobalMinSep α xBar μ) (hh : 0 ≤ h) (hb : 0 ≤ b)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 xBar) (hy : y ∈ Set.Icc 0 xBar) :
    newsvendorCost h b μ x + (y - x) * newsvendorGrad h b μ x +
        α * (h + b) / 2 * (y - x) ^ 2 ≤ newsvendorCost h b μ y := by
  have hsub := newsvendorCost_sub_eq_integral_grad (h := h) (b := b) hsep.2.2.1 y x
  let q : ℝ → ℝ := fun t ↦ (t - x) * newsvendorGrad h b μ x + α * (h + b) / 2 * (t - x) ^ 2
  have hcont_aff : Continuous (fun u : ℝ ↦ newsvendorGrad h b μ x + α * (h + b) * (u - x)) :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have hlin_int : ∀ a c : ℝ,
      ∫ u in a..c, (newsvendorGrad h b μ x + α * (h + b) * (u - x)) = q c - q a := fun a c ↦ by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := q) (fun u _ ↦ ?_)
      (hcont_aff.intervalIntegrable a c)
    have hsub_u : HasDerivAt (fun t : ℝ ↦ t - x) 1 u := (hasDerivAt_id' u).sub_const x
    have hd1 : HasDerivAt (fun t : ℝ ↦ (t - x) * newsvendorGrad h b μ x)
        (newsvendorGrad h b μ x) u := by
      simpa only [one_mul] using hsub_u.mul_const (newsvendorGrad h b μ x)
    have hp : HasDerivAt (fun t : ℝ ↦ (t - x) ^ 2) (2 * (u - x)) u := by
      simpa using hsub_u.fun_pow 2
    exact hd1.fun_add ((hp.const_mul (α * (h + b) / 2)).congr_deriv (by ring))
  have hqx : q x = 0 := by simp [q]
  have hg_cont : Continuous (newsvendorGrad h b μ) :=
    (continuous_const.mul hsep.2.2.2.1).sub continuous_const
  have hmono := hsep.monotoneOn_cdf_sub
  rcases le_total x y with hxy | hyx
  · have hle : ∫ u in x..y, (newsvendorGrad h b μ x + α * (h + b) * (u - x)) ≤
        ∫ u in x..y, newsvendorGrad h b μ u := by
      refine intervalIntegral.integral_mono_on hxy (hcont_aff.intervalIntegrable x y)
        (hg_cont.intervalIntegrable x y) fun u hu ↦ ?_
      have hm := hmono hx ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩ hu.1
      simp only [newsvendorGrad_def]; nlinarith
    rw [hlin_int x y, hqx, sub_zero] at hle; dsimp only [q] at hle; linarith
  · have hle : ∫ u in y..x, newsvendorGrad h b μ u ≤
        ∫ u in y..x, (newsvendorGrad h b μ x + α * (h + b) * (u - x)) := by
      refine intervalIntegral.integral_mono_on hyx (hg_cont.intervalIntegrable y x)
        (hcont_aff.intervalIntegrable y x) fun u hu ↦ ?_
      have hm := hmono ⟨hy.1.trans hu.1, hu.2.trans hx.2⟩ hx hu.2
      simp only [newsvendorGrad_def]; nlinarith
    rw [hlin_int y x, hqx, zero_sub] at hle
    have hsymm : ∫ u in x..y, newsvendorGrad h b μ u = -∫ u in y..x, newsvendorGrad h b μ u :=
      intervalIntegral.integral_symm y x
    dsimp only [q] at hle; linarith

/-- Under `IsGlobalMinSep α xBar μ`, `newsvendorCost h b μ` is `α * (h + b)`-strongly convex on
`[0, xBar]`. -/
theorem strongConvexOn_newsvendorCost {α xBar h b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsep : IsGlobalMinSep α xBar μ) (hh : 0 ≤ h) (hb : 0 ≤ b) :
    StrongConvexOn (Set.Icc 0 xBar) (α * (h + b)) (newsvendorCost h b μ) := by
  refine ⟨convex_Icc 0 xBar, fun x hx y hy a c ha hc hac ↦ ?_⟩
  set z : ℝ := a • x + c • y
  have hz : z ∈ Set.Icc 0 xBar := convex_Icc 0 xBar hx hy ha hc hac
  have hzx := hsep.quadratic_lower_bound hh hb hz hx
  have hzy := hsep.quadratic_lower_bound hh hb hz hy
  have hc_eq : c = 1 - a := by linarith
  have hcomb : a * (newsvendorCost h b μ z + (x - z) * newsvendorGrad h b μ z +
        α * (h + b) / 2 * (x - z) ^ 2) +
      c * (newsvendorCost h b μ z + (y - z) * newsvendorGrad h b μ z +
        α * (h + b) / 2 * (y - z) ^ 2) =
      newsvendorCost h b μ z + a * c * (α * (h + b) / 2 * (x - y) ^ 2) := by
    simp only [z, smul_eq_mul, hc_eq]; ring
  have h1 := add_le_add (mul_le_mul_of_nonneg_left hzx ha) (mul_le_mul_of_nonneg_left hzy hc)
  rw [hcomb] at h1; simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]; linarith

/-- Under `IsGlobalMinSep α xBar μ` and `0 < h + b`, a point `xStar ∈ [0, xBar]` minimizes
`newsvendorCost h b μ` on `[0, xBar]` if and only if `newsvendorGrad h b μ xStar = 0`. -/
theorem isMinOn_iff_newsvendorGrad_eq_zero {α xBar h b : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsep : IsGlobalMinSep α xBar μ)
    (hh : 0 ≤ h) (hb : 0 ≤ b) (hhb : 0 < h + b) {xStar : ℝ} (hxStar : xStar ∈ Set.Icc 0 xBar) :
    IsMinOn (newsvendorCost h b μ) (Set.Icc 0 xBar) xStar ↔ newsvendorGrad h b μ xStar = 0 := by
  obtain ⟨hcdf0, hcdf1⟩ := hsep.cdf_zero_and_xBar
  have hα : 0 < α := hsep.1
  refine ⟨fun hmin ↦ ?_, fun hg y hy ↦ ?_⟩
  · have hg_cont : ContinuousOn (newsvendorGrad h b μ) (Set.Icc 0 xBar) :=
      ((continuous_const.mul hsep.2.2.2.1).sub continuous_const).continuousOn
    have hg0 : newsvendorGrad h b μ 0 = -b := by rw [newsvendorGrad_def, hcdf0]; ring
    have hg1 : newsvendorGrad h b μ xBar = h := by rw [newsvendorGrad_def, hcdf1]; ring
    obtain ⟨x₀, hx₀, hg₀⟩ := intermediate_value_Icc hsep.2.1.le hg_cont
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
    have hq := hsep.quadratic_lower_bound hh hb hx₀ hxStar
    rw [hg₀, mul_zero, add_zero] at hq
    have hle : newsvendorCost h b μ xStar ≤ newsvendorCost h b μ x₀ := hmin hx₀
    have hpos : 0 < α * (h + b) / 2 := by positivity
    have heq : xStar = x₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith)
      (sq_nonneg _)))
    rwa [heq]
  · change newsvendorCost h b μ xStar ≤ newsvendorCost h b μ y
    have hq := hsep.quadratic_lower_bound hh hb hxStar hy
    rw [hg, mul_zero, add_zero] at hq
    have hnn : 0 ≤ α * (h + b) / 2 * (y - xStar) ^ 2 := by positivity
    linarith

/-- Under `IsGlobalMinSep α xBar μ` and `0 < h + b`, `newsvendorCost h b μ` admits a unique
minimizer on `[0, xBar]`. -/
theorem exists_unique_minimizer {α xBar h b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsep : IsGlobalMinSep α xBar μ) (hh : 0 ≤ h) (hb : 0 ≤ b) (hhb : 0 < h + b) :
    ∃! xStar, xStar ∈ Set.Icc 0 xBar ∧ IsMinOn (newsvendorCost h b μ) (Set.Icc 0 xBar) xStar := by
  obtain ⟨hcdf0, hcdf1⟩ := hsep.cdf_zero_and_xBar
  have hg_cont : ContinuousOn (newsvendorGrad h b μ) (Set.Icc 0 xBar) :=
    ((continuous_const.mul hsep.2.2.2.1).sub continuous_const).continuousOn
  have hg0 : newsvendorGrad h b μ 0 = -b := by rw [newsvendorGrad_def, hcdf0]; ring
  have hg1 : newsvendorGrad h b μ xBar = h := by rw [newsvendorGrad_def, hcdf1]; ring
  obtain ⟨xStar, hxStar, hgStar⟩ := intermediate_value_Icc hsep.2.1.le hg_cont
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
  refine ⟨xStar, ⟨hxStar, (hsep.isMinOn_iff_newsvendorGrad_eq_zero hh hb hhb hxStar).mpr hgStar⟩,
    fun y ⟨hy, hymin⟩ ↦ ?_⟩
  have hα : 0 < α := hsep.1
  have hq := hsep.quadratic_lower_bound hh hb hxStar hy
  rw [hgStar, mul_zero, add_zero] at hq
  have hle : newsvendorCost h b μ y ≤ newsvendorCost h b μ xStar := hymin hxStar
  have hpos : 0 < α * (h + b) / 2 := by positivity
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))

/-- Polyak-Łojasiewicz inequality under `IsGlobalMinSep`:
`newsvendorCost h b μ x - newsvendorCost h b μ xStar ≤
  (2 * α * (h + b))⁻¹ * (newsvendorGrad h b μ x) ^ 2`. -/
theorem pl_inequality {α xBar h b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsep : IsGlobalMinSep α xBar μ) (hh : 0 ≤ h) (hb : 0 ≤ b)
    {x xStar : ℝ} (hx : x ∈ Set.Icc 0 xBar) (hxStar : xStar ∈ Set.Icc 0 xBar) :
    newsvendorCost h b μ x - newsvendorCost h b μ xStar ≤
      (2 * α * (h + b))⁻¹ * (newsvendorGrad h b μ x) ^ 2 := by
  rcases eq_or_lt_of_le (add_nonneg hh hb) with hhb0 | hhb
  · have hh0 : h = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [newsvendorCost_def, newsvendorLoss_def, newsvendorGrad_def, hh0, hb0]
  · have hq := hsep.quadratic_lower_bound hh hb hx hxStar
    set c : ℝ := α * (h + b)
    have hc : 0 < c := mul_pos hsep.1 hhb
    rw [show 2 * α * (h + b) = 2 * c by simp only [c]; ring]
    have hsq : 0 ≤ (2 * c)⁻¹ * (newsvendorGrad h b μ x - c * (x - xStar)) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg _)
    have hid : (2 * c)⁻¹ * (newsvendorGrad h b μ x - c * (x - xStar)) ^ 2 =
        (2 * c)⁻¹ * (newsvendorGrad h b μ x) ^ 2 -
          ((x - xStar) * newsvendorGrad h b μ x - c / 2 * (x - xStar) ^ 2) := by
      have hne : c ≠ 0 := hc.ne'; field_simp [hne]; ring
    linarith

end IsGlobalMinSep

/-- Concrete non-vacuity witness for `IsGlobalMinSep`: the uniform probability measure on
`[0, xBar]` (`0 < xBar`) satisfies `IsGlobalMinSep xBar⁻¹ xBar`. -/
theorem isGlobalMinSep_uniformOn_Icc {xBar : ℝ} (hxBar : 0 < xBar) :
    IsProbabilityMeasure ((ENNReal.ofReal xBar)⁻¹ • volume.restrict (Set.Icc 0 xBar)) ∧
      IsGlobalMinSep xBar⁻¹ xBar ((ENNReal.ofReal xBar)⁻¹ • volume.restrict (Set.Icc 0 xBar)) := by
  set μ : Measure ℝ := (ENNReal.ofReal xBar)⁻¹ • volume.restrict (Set.Icc 0 xBar)
  have hvol : volume (Set.Icc 0 xBar) = ENNReal.ofReal xBar := by rw [Real.volume_Icc, sub_zero]
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩; simp only [μ, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hvol]
    exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top
  have hsupp : μ (Set.Icc 0 xBar)ᶜ = 0 := by
    simp [μ, Measure.restrict_apply measurableSet_Icc.compl]
  have hcdf : ∀ x : ℝ, cdf μ x = max 0 (min x xBar) / xBar := fun x ↦ by
    rw [cdf_eq_real, measureReal_def]
    simp only [μ, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iic,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hxBar.le]
    have hinter : Set.Iic x ∩ Set.Icc 0 xBar = Set.Icc 0 (min x xBar) := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]; tauto
    rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal', div_eq_inv_mul, max_comm]
  refine ⟨hprob, inv_pos.mpr hxBar, hxBar, hsupp, ?_, fun x hx ↦ ?_⟩
  · rw [show (cdf μ : ℝ → ℝ) = fun x ↦ max 0 (min x xBar) / xBar from funext hcdf]; fun_prop
  · have hEqOn : Set.EqOn (cdf μ) (fun y ↦ y / xBar) (Set.Icc 0 xBar) := fun y hy ↦ by
      rw [hcdf y, min_eq_left hy.2, max_eq_right hy.1]
    have hd : HasDerivWithinAt (fun y : ℝ ↦ y / xBar) xBar⁻¹ (Set.Icc 0 xBar) x := by
      simpa only [one_div] using ((hasDerivAt_id' x).div_const xBar).hasDerivWithinAt
    have hd' := hd.congr hEqOn (hEqOn hx)
    exact ⟨hd'.differentiableWithinAt,
      le_of_eq (hd'.derivWithin (uniqueDiffOn_Icc hxBar x hx)).symm⟩

end Newsvendor

/-! ### 4. General Stochastic Optimization Assumptions -/

section GeneralAssumptions

/-- Boundedness assumption for the general nonstationary stochastic optimization problem. -/
def IsBoundedProblem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) (F : E → ℝ → ℝ) (G : ℕ → Measure ℝ) (T : ℕ) (diamX Cf : ℝ) : Prop :=
  X.Nonempty ∧ Convex ℝ X ∧ IsCompact X ∧ 0 ≤ diamX ∧ (∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ diamX) ∧
    0 ≤ Cf ∧ ∀ t < T, IsProbabilityMeasure (G t) ∧
      ∀ x ∈ X, Integrable (F x) (G t) ∧ |∫ d, F x d ∂(G t)| ≤ Cf
theorem isBoundedProblem_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) (F : E → ℝ → ℝ) (G : ℕ → Measure ℝ) (T : ℕ) (diamX Cf : ℝ) :
    IsBoundedProblem X F G T diamX Cf =
      (X.Nonempty ∧ Convex ℝ X ∧ IsCompact X ∧ 0 ≤ diamX ∧ (∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ diamX) ∧
        0 ≤ Cf ∧ ∀ t < T, IsProbabilityMeasure (G t) ∧
          ∀ x ∈ X, Integrable (F x) (G t) ∧ |∫ d, F x d ∂(G t)| ≤ Cf) := rfl
@[simp, grind =] theorem isBoundedProblem_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {F : E → ℝ → ℝ} {G : ℕ → Measure ℝ} {T : ℕ} {diamX Cf : ℝ} :
    IsBoundedProblem X F G T diamX Cf ↔
      X.Nonempty ∧ Convex ℝ X ∧ IsCompact X ∧ 0 ≤ diamX ∧ (∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ diamX) ∧
        0 ≤ Cf ∧ ∀ t < T, IsProbabilityMeasure (G t) ∧
          ∀ x ∈ X, Integrable (F x) (G t) ∧ |∫ d, F x d ∂(G t)| ≤ Cf := Iff.rfl

/-- Approximate empirical risk minimization oracle on `(X, S, F)`. -/
def IsOptOracle {E : Type*} (X : Set E) (S : Set ℝ) (F : E → ℝ → ℝ)
    (oracle : (ℕ → ℝ) → ℕ → ℕ → ℝ → E) : Prop :=
  ∀ (D : ℕ → ℝ) (s t : ℕ) (ε : ℝ), s ≤ t → (∀ k ∈ Finset.Icc s t, D k ∈ S) → 0 < ε →
    oracle D s t ε ∈ X ∧
      ∀ x ∈ X, empObjInterval F D s t (oracle D s t ε) - empObjInterval F D s t x ≤ ε
theorem isOptOracle_def {E : Type*} (X : Set E) (S : Set ℝ) (F : E → ℝ → ℝ)
    (oracle : (ℕ → ℝ) → ℕ → ℕ → ℝ → E) :
    IsOptOracle X S F oracle =
      (∀ (D : ℕ → ℝ) (s t : ℕ) (ε : ℝ), s ≤ t → (∀ k ∈ Finset.Icc s t, D k ∈ S) → 0 < ε →
        oracle D s t ε ∈ X ∧
          ∀ x ∈ X, empObjInterval F D s t (oracle D s t ε) - empObjInterval F D s t x ≤ ε) := rfl
@[simp, grind =] theorem isOptOracle_iff {E : Type*} {X : Set E} {S : Set ℝ} {F : E → ℝ → ℝ}
    {oracle : (ℕ → ℝ) → ℕ → ℕ → ℝ → E} :
    IsOptOracle X S F oracle ↔
      ∀ (D : ℕ → ℝ) (s t : ℕ) (ε : ℝ), s ≤ t → (∀ k ∈ Finset.Icc s t, D k ∈ S) → 0 < ε →
        oracle D s t ε ∈ X ∧
          ∀ x ∈ X, empObjInterval F D s t (oracle D s t ε) - empObjInterval F D s t x ≤ ε := Iff.rfl

/-- Objective CDF-Lipschitz sensitivity against `kolmogorovSmirnovDist`. -/
def HasCdfLipObj {E : Type*} (X : Set E) (S : Set ℝ) (F : E → ℝ → ℝ) (LF : ℝ) : Prop :=
  0 ≤ LF ∧ ∀ (μ ν : Measure ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    μ Sᶜ = 0 → ν Sᶜ = 0 → ∀ x ∈ X,
      Integrable (F x) μ ∧ Integrable (F x) ν ∧
        |∫ d, F x d ∂μ - ∫ d, F x d ∂ν| ≤ LF * kolmogorovSmirnovDist μ ν
theorem hasCdfLipObj_def {E : Type*} (X : Set E) (S : Set ℝ) (F : E → ℝ → ℝ) (LF : ℝ) :
    HasCdfLipObj X S F LF =
      (0 ≤ LF ∧ ∀ (μ ν : Measure ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        μ Sᶜ = 0 → ν Sᶜ = 0 → ∀ x ∈ X,
          Integrable (F x) μ ∧ Integrable (F x) ν ∧
            |∫ d, F x d ∂μ - ∫ d, F x d ∂ν| ≤ LF * kolmogorovSmirnovDist μ ν) := rfl
@[simp, grind =] theorem hasCdfLipObj_iff {E : Type*} {X : Set E} {S : Set ℝ} {F : E → ℝ → ℝ}
    {LF : ℝ} :
    HasCdfLipObj X S F LF ↔
      0 ≤ LF ∧ ∀ (μ ν : Measure ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        μ Sᶜ = 0 → ν Sᶜ = 0 → ∀ x ∈ X,
          Integrable (F x) μ ∧ Integrable (F x) ν ∧
            |∫ d, F x d ∂μ - ∫ d, F x d ∂ν| ≤ LF * kolmogorovSmirnovDist μ ν := Iff.rfl

private lemma kolmogorovSmirnovDist_avgMeasureInterval_le_tvVariation {G : ℕ → Measure ℝ}
    {a b s₁ t₁ s₂ t₂ : ℕ} (hG : ∀ k ∈ Finset.Icc a b, IsProbabilityMeasure (G k))
    (ha₁ : a ≤ s₁) (h₁ : s₁ ≤ t₁) (hb₁ : t₁ ≤ b)
    (ha₂ : a ≤ s₂) (h₂ : s₂ ≤ t₂) (hb₂ : t₂ ≤ b) :
    kolmogorovSmirnovDist (avgMeasureInterval G s₁ t₁) (avgMeasureInterval G s₂ t₂) ≤
      tvVariation G a b := by
  rw [kolmogorovSmirnovDist_le_iff]; intro y
  rw [cdf_avgMeasureInterval h₁ (fun k hk ↦ hG k (Finset.Icc_subset_Icc ha₁ hb₁ hk)),
    cdf_avgMeasureInterval h₂ (fun k hk ↦ hG k (Finset.Icc_subset_Icc ha₂ hb₂ hk))]
  exact abs_avgCdfInterval_sub_le_tvVariation hG ha₁ h₁ hb₁ ha₂ h₂ hb₂ y

/-- Applying `HasCdfLipObj` to two empirical interval objectives yields a bound by
`LF * empKsDiff`. -/
theorem HasCdfLipObj.abs_empObjInterval_sub_empObjInterval_le {E : Type*} {X : Set E} {S : Set ℝ}
    {F : E → ℝ → ℝ} {LF : ℝ} (hL : HasCdfLipObj X S F LF) (hS : MeasurableSet S)
    {D : ℕ → ℝ} {s₁ t₁ s₂ t₂ : ℕ} (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂)
    (hD₁ : ∀ k ∈ Finset.Icc s₁ t₁, D k ∈ S) (hD₂ : ∀ k ∈ Finset.Icc s₂ t₂, D k ∈ S)
    {x : E} (hx : x ∈ X) :
    |empObjInterval F D s₁ t₁ x - empObjInterval F D s₂ t₂ x| ≤ LF * empKsDiff D s₁ t₁ s₂ t₂ := by
  rw [empObjInterval_eq_integral_empMeasureInterval, empObjInterval_eq_integral_empMeasureInterval,
    empKsDiff_eq_kolmogorovSmirnovDist D h₁ h₂]
  exact (hL.2 _ _ (isProbabilityMeasure_empMeasureInterval D h₁)
    (isProbabilityMeasure_empMeasureInterval D h₂)
    (empMeasureInterval_compl_eq_zero hS hD₁) (empMeasureInterval_compl_eq_zero hS hD₂) x hx).2.2

/-- Applying `HasCdfLipObj` to empirical and average population interval objectives yields a bound
by `LF * ksSupInterval`. -/
theorem HasCdfLipObj.abs_empObjInterval_sub_avgObjInterval_le {E : Type*} {X : Set E} {S : Set ℝ}
    {F : E → ℝ → ℝ} {LF : ℝ} (hL : HasCdfLipObj X S F LF) (hS : MeasurableSet S)
    {D : ℕ → ℝ} {G : ℕ → Measure ℝ} {s t : ℕ} (hst : s ≤ t) (hD : ∀ k ∈ Finset.Icc s t, D k ∈ S)
    (hG : ∀ k ∈ Finset.Icc s t, IsProbabilityMeasure (G k))
    (hGsupp : ∀ k ∈ Finset.Icc s t, G k Sᶜ = 0) {x : E} (hx : x ∈ X) :
    |empObjInterval F D s t x - avgObjInterval F G s t x| ≤ LF * ksSupInterval D G s t := by
  have hint : ∀ k ∈ Finset.Icc s t, Integrable (F x) (G k) := fun k hk ↦
    (hL.2 (G k) (G k) (hG k hk) (hG k hk) (hGsupp k hk) (hGsupp k hk) x hx).1
  rw [empObjInterval_eq_integral_empMeasureInterval,
    avgObjInterval_eq_integral_avgMeasureInterval hint,
    ksSupInterval_eq_kolmogorovSmirnovDist D hst hG]
  exact (hL.2 _ _ (isProbabilityMeasure_empMeasureInterval D hst)
    (isProbabilityMeasure_avgMeasureInterval hst hG)
    (empMeasureInterval_compl_eq_zero hS hD) (avgMeasureInterval_compl_eq_zero hGsupp) x hx).2.2

/-- Applying `HasCdfLipObj` to two average population interval objectives inside `[a, b]` yields a
bound by `LF * tvVariation G a b`. -/
theorem HasCdfLipObj.abs_avgObjInterval_sub_avgObjInterval_le {E : Type*} {X : Set E} {S : Set ℝ}
    {F : E → ℝ → ℝ} {LF : ℝ} (hL : HasCdfLipObj X S F LF) {G : ℕ → Measure ℝ}
    {a b s₁ t₁ s₂ t₂ : ℕ} (hG : ∀ k ∈ Finset.Icc a b, IsProbabilityMeasure (G k))
    (hGsupp : ∀ k ∈ Finset.Icc a b, G k Sᶜ = 0)
    (ha₁ : a ≤ s₁) (h₁ : s₁ ≤ t₁) (hb₁ : t₁ ≤ b)
    (ha₂ : a ≤ s₂) (h₂ : s₂ ≤ t₂) (hb₂ : t₂ ≤ b) {x : E} (hx : x ∈ X) :
    |avgObjInterval F G s₁ t₁ x - avgObjInterval F G s₂ t₂ x| ≤ LF * tvVariation G a b := by
  have hG₁ := fun k hk ↦ hG k (Finset.Icc_subset_Icc ha₁ hb₁ hk)
  have hG₂ := fun k hk ↦ hG k (Finset.Icc_subset_Icc ha₂ hb₂ hk)
  have hS₁ := fun k hk ↦ hGsupp k (Finset.Icc_subset_Icc ha₁ hb₁ hk)
  have hS₂ := fun k hk ↦ hGsupp k (Finset.Icc_subset_Icc ha₂ hb₂ hk)
  rw [avgObjInterval_eq_integral_avgMeasureInterval
      (fun k hk ↦ (hL.2 _ _ (hG₁ k hk) (hG₁ k hk) (hS₁ k hk) (hS₁ k hk) x hx).1),
    avgObjInterval_eq_integral_avgMeasureInterval
      (fun k hk ↦ (hL.2 _ _ (hG₂ k hk) (hG₂ k hk) (hS₂ k hk) (hS₂ k hk) x hx).1)]
  exact (hL.2 _ _ (isProbabilityMeasure_avgMeasureInterval h₁ hG₁)
    (isProbabilityMeasure_avgMeasureInterval h₂ hG₂)
    (avgMeasureInterval_compl_eq_zero hS₁) (avgMeasureInterval_compl_eq_zero hS₂) x hx).2.2.trans
    (mul_le_mul_of_nonneg_left
      (kolmogorovSmirnovDist_avgMeasureInterval_le_tvVariation hG ha₁ h₁ hb₁ ha₂ h₂ hb₂) hL.1)

/-- Differentiability and Polyak-Łojasiewicz condition over a real Hilbert space `E`. -/
def HasPLCondition {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (X : Set E) (F : E → ℝ → ℝ) (gradF : E → ℝ → E) (G : ℕ → Measure ℝ) (T : ℕ) (μPL : ℝ) : Prop :=
  0 < μPL ∧ ∀ t < T, ∀ x ∈ X,
    Integrable (gradF x) (G t) ∧
      HasGradientAt (fun y ↦ ∫ d, F y d ∂(G t)) (∫ d, gradF x d ∂(G t)) x ∧
      ∀ xStar ∈ X, (∫ d, F x d ∂(G t)) - (∫ d, F xStar d ∂(G t)) ≤
        μPL * ‖∫ d, gradF x d ∂(G t)‖ ^ 2
theorem hasPLCondition_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (X : Set E) (F : E → ℝ → ℝ) (gradF : E → ℝ → E) (G : ℕ → Measure ℝ)
    (T : ℕ) (μPL : ℝ) :
    HasPLCondition X F gradF G T μPL =
      (0 < μPL ∧ ∀ t < T, ∀ x ∈ X,
        Integrable (gradF x) (G t) ∧
          HasGradientAt (fun y ↦ ∫ d, F y d ∂(G t)) (∫ d, gradF x d ∂(G t)) x ∧
          ∀ xStar ∈ X, (∫ d, F x d ∂(G t)) - (∫ d, F xStar d ∂(G t)) ≤
            μPL * ‖∫ d, gradF x d ∂(G t)‖ ^ 2) := rfl
@[simp, grind =] theorem hasPLCondition_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} {F : E → ℝ → ℝ} {gradF : E → ℝ → E}
    {G : ℕ → Measure ℝ} {T : ℕ} {μPL : ℝ} :
    HasPLCondition X F gradF G T μPL ↔
      0 < μPL ∧ ∀ t < T, ∀ x ∈ X,
        Integrable (gradF x) (G t) ∧
          HasGradientAt (fun y ↦ ∫ d, F y d ∂(G t)) (∫ d, gradF x d ∂(G t)) x ∧
          ∀ xStar ∈ X, (∫ d, F x d ∂(G t)) - (∫ d, F xStar d ∂(G t)) ≤
            μPL * ‖∫ d, gradF x d ∂(G t)‖ ^ 2 := Iff.rfl

/-- Approximate empirical gradient-norm minimization oracle on `(X, S, gradF)`. -/
def IsGradOptOracle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) (S : Set ℝ) (gradF : E → ℝ → E) (oracle : (ℕ → ℝ) → ℕ → ℕ → ℝ → E) : Prop :=
  ∀ (D : ℕ → ℝ) (s t : ℕ) (ε : ℝ), s ≤ t → (∀ k ∈ Finset.Icc s t, D k ∈ S) → 0 < ε →
    oracle D s t ε ∈ X ∧ ‖empGradInterval gradF D s t (oracle D s t ε)‖ ≤ ε
theorem isGradOptOracle_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) (S : Set ℝ) (gradF : E → ℝ → E) (oracle : (ℕ → ℝ) → ℕ → ℕ → ℝ → E) :
    IsGradOptOracle X S gradF oracle =
      (∀ (D : ℕ → ℝ) (s t : ℕ) (ε : ℝ), s ≤ t → (∀ k ∈ Finset.Icc s t, D k ∈ S) → 0 < ε →
        oracle D s t ε ∈ X ∧ ‖empGradInterval gradF D s t (oracle D s t ε)‖ ≤ ε) := rfl
@[simp, grind =] theorem isGradOptOracle_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {S : Set ℝ} {gradF : E → ℝ → E} {oracle : (ℕ → ℝ) → ℕ → ℕ → ℝ → E} :
    IsGradOptOracle X S gradF oracle ↔
      ∀ (D : ℕ → ℝ) (s t : ℕ) (ε : ℝ), s ≤ t → (∀ k ∈ Finset.Icc s t, D k ∈ S) → 0 < ε →
        oracle D s t ε ∈ X ∧ ‖empGradInterval gradF D s t (oracle D s t ε)‖ ≤ ε := Iff.rfl

/-- Gradient CDF-Lipschitz sensitivity against `kolmogorovSmirnovDist`. -/
def HasCdfLipGrad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) (S : Set ℝ) (gradF : E → ℝ → E) (Lg : ℝ) : Prop :=
  0 ≤ Lg ∧ ∀ (μ ν : Measure ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    μ Sᶜ = 0 → ν Sᶜ = 0 → ∀ x ∈ X,
      Integrable (gradF x) μ ∧ Integrable (gradF x) ν ∧
        ‖∫ d, gradF x d ∂μ - ∫ d, gradF x d ∂ν‖ ≤ Lg * kolmogorovSmirnovDist μ ν
theorem hasCdfLipGrad_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) (S : Set ℝ) (gradF : E → ℝ → E) (Lg : ℝ) :
    HasCdfLipGrad X S gradF Lg =
      (0 ≤ Lg ∧ ∀ (μ ν : Measure ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        μ Sᶜ = 0 → ν Sᶜ = 0 → ∀ x ∈ X,
          Integrable (gradF x) μ ∧ Integrable (gradF x) ν ∧
            ‖∫ d, gradF x d ∂μ - ∫ d, gradF x d ∂ν‖ ≤ Lg * kolmogorovSmirnovDist μ ν) := rfl
@[simp, grind =] theorem hasCdfLipGrad_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {S : Set ℝ} {gradF : E → ℝ → E} {Lg : ℝ} :
    HasCdfLipGrad X S gradF Lg ↔
      0 ≤ Lg ∧ ∀ (μ ν : Measure ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        μ Sᶜ = 0 → ν Sᶜ = 0 → ∀ x ∈ X,
          Integrable (gradF x) μ ∧ Integrable (gradF x) ν ∧
            ‖∫ d, gradF x d ∂μ - ∫ d, gradF x d ∂ν‖ ≤ Lg * kolmogorovSmirnovDist μ ν := Iff.rfl

/-- Applying `HasCdfLipGrad` to two empirical interval gradients yields a bound by
`Lg * empKsDiff`. -/
theorem HasCdfLipGrad.norm_empGradInterval_sub_empGradInterval_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {X : Set E} {S : Set ℝ}
    {gradF : E → ℝ → E} {Lg : ℝ} (hL : HasCdfLipGrad X S gradF Lg) (hS : MeasurableSet S)
    {D : ℕ → ℝ} {s₁ t₁ s₂ t₂ : ℕ} (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂)
    (hD₁ : ∀ k ∈ Finset.Icc s₁ t₁, D k ∈ S) (hD₂ : ∀ k ∈ Finset.Icc s₂ t₂, D k ∈ S)
    {x : E} (hx : x ∈ X) :
    ‖empGradInterval gradF D s₁ t₁ x - empGradInterval gradF D s₂ t₂ x‖ ≤
      Lg * empKsDiff D s₁ t₁ s₂ t₂ := by
  rw [empGradInterval_eq_integral_empMeasureInterval,
    empGradInterval_eq_integral_empMeasureInterval, empKsDiff_eq_kolmogorovSmirnovDist D h₁ h₂]
  exact (hL.2 _ _ (isProbabilityMeasure_empMeasureInterval D h₁)
    (isProbabilityMeasure_empMeasureInterval D h₂)
    (empMeasureInterval_compl_eq_zero hS hD₁) (empMeasureInterval_compl_eq_zero hS hD₂) x hx).2.2

/-- Applying `HasCdfLipGrad` to empirical and average population interval gradients yields a bound
by `Lg * ksSupInterval`. -/
theorem HasCdfLipGrad.norm_empGradInterval_sub_avgGradInterval_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {X : Set E} {S : Set ℝ}
    {gradF : E → ℝ → E} {Lg : ℝ} (hL : HasCdfLipGrad X S gradF Lg) (hS : MeasurableSet S)
    {D : ℕ → ℝ} {G : ℕ → Measure ℝ} {s t : ℕ} (hst : s ≤ t) (hD : ∀ k ∈ Finset.Icc s t, D k ∈ S)
    (hG : ∀ k ∈ Finset.Icc s t, IsProbabilityMeasure (G k))
    (hGsupp : ∀ k ∈ Finset.Icc s t, G k Sᶜ = 0) {x : E} (hx : x ∈ X) :
    ‖empGradInterval gradF D s t x - avgGradInterval gradF G s t x‖ ≤
      Lg * ksSupInterval D G s t := by
  have hint : ∀ k ∈ Finset.Icc s t, Integrable (gradF x) (G k) := fun k hk ↦
    (hL.2 (G k) (G k) (hG k hk) (hG k hk) (hGsupp k hk) (hGsupp k hk) x hx).1
  rw [empGradInterval_eq_integral_empMeasureInterval,
    avgGradInterval_eq_integral_avgMeasureInterval hint,
    ksSupInterval_eq_kolmogorovSmirnovDist D hst hG]
  exact (hL.2 _ _ (isProbabilityMeasure_empMeasureInterval D hst)
    (isProbabilityMeasure_avgMeasureInterval hst hG)
    (empMeasureInterval_compl_eq_zero hS hD) (avgMeasureInterval_compl_eq_zero hGsupp) x hx).2.2

/-- Applying `HasCdfLipGrad` to two average population interval gradients inside `[a, b]` yields a
bound by `Lg * tvVariation G a b`. -/
theorem HasCdfLipGrad.norm_avgGradInterval_sub_avgGradInterval_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} {S : Set ℝ} {gradF : E → ℝ → E} {Lg : ℝ}
    (hL : HasCdfLipGrad X S gradF Lg) {G : ℕ → Measure ℝ}
    {a b s₁ t₁ s₂ t₂ : ℕ} (hG : ∀ k ∈ Finset.Icc a b, IsProbabilityMeasure (G k))
    (hGsupp : ∀ k ∈ Finset.Icc a b, G k Sᶜ = 0)
    (ha₁ : a ≤ s₁) (h₁ : s₁ ≤ t₁) (hb₁ : t₁ ≤ b)
    (ha₂ : a ≤ s₂) (h₂ : s₂ ≤ t₂) (hb₂ : t₂ ≤ b) {x : E} (hx : x ∈ X) :
    ‖avgGradInterval gradF G s₁ t₁ x - avgGradInterval gradF G s₂ t₂ x‖ ≤
      Lg * tvVariation G a b := by
  have hG₁ := fun k hk ↦ hG k (Finset.Icc_subset_Icc ha₁ hb₁ hk)
  have hG₂ := fun k hk ↦ hG k (Finset.Icc_subset_Icc ha₂ hb₂ hk)
  have hS₁ := fun k hk ↦ hGsupp k (Finset.Icc_subset_Icc ha₁ hb₁ hk)
  have hS₂ := fun k hk ↦ hGsupp k (Finset.Icc_subset_Icc ha₂ hb₂ hk)
  rw [avgGradInterval_eq_integral_avgMeasureInterval
      (fun k hk ↦ (hL.2 _ _ (hG₁ k hk) (hG₁ k hk) (hS₁ k hk) (hS₁ k hk) x hx).1),
    avgGradInterval_eq_integral_avgMeasureInterval
      (fun k hk ↦ (hL.2 _ _ (hG₂ k hk) (hG₂ k hk) (hS₂ k hk) (hS₂ k hk) x hx).1)]
  exact (hL.2 _ _ (isProbabilityMeasure_avgMeasureInterval h₁ hG₁)
    (isProbabilityMeasure_avgMeasureInterval h₂ hG₂)
    (avgMeasureInterval_compl_eq_zero hS₁) (avgMeasureInterval_compl_eq_zero hS₂) x hx).2.2.trans
    (mul_le_mul_of_nonneg_left
      (kolmogorovSmirnovDist_avgMeasureInterval_le_tvVariation hG ha₁ h₁ hb₁ ha₂ h₂ hb₂) hL.1)

end GeneralAssumptions

end Papers.arxiv_2509_18709

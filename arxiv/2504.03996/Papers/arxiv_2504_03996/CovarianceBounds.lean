module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Burer, Karthik Natarajan, Rick
   Willemsen, "On the Semidefinite Representability of Continuous Quadratic Submodular
   Minimization With Applications to Pricing and Moment Problems", arXiv:2504.03996v3,
   https://arxiv.org/abs/2504.03996. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2504_03996.TightRelaxation

import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.DualityGap
import PaperLib.Optimization.Conic.SemidefiniteCone
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Multivariate Covariance Bounds and Exact Bivariate Extremal Distributions

This module formalizes Sections 4.1–4.2 (`\label{sec:cov}`, `main1.tex:1150–1436`) of Burer,
Natarajan, and Willemsen (`arXiv:2504.03996v3`):

1. **Moment problem**: `covarianceProblemFeasible` and `covarianceProblemOptVal`
   maximizing `𝔼_ℙ[ξᵀ A ξ]` over Borel probability measures on `[0, 1]^n` with `(μ, σ)`.
2. **Lemma 3**: `nonempty_covarianceProblemFeasible_iff_sq` and
   `nonempty_covarianceProblemFeasible_iff` (`0 ≤ σ i ≤ √(μ i * (1 - μ i))` for all `i`).
3. **Proposition 9**: `covarianceSDPFeasible`, `covarianceSDPOptVal`,
   `covarianceProblemOptVal_le_sdpOptVal`, `covarianceProblemOptVal_eq_sdpOptVal`, and
   unconditional `n ≤ 3` exactness `covarianceProblemOptVal_eq_sdpOptVal_of_le_three`.
4. **Proposition 10 (`\label{n=2}`, Eq. `\label{cauchy1}`)**: `expected_prod_le_cauchy_schwarz`,
   `expected_prod_le_min_bounds`, `bivariateCrossMomentOptVal_eq`, and
   `bivariateCrossMomentSDPOptVal_eq` (`v* = v*_SDP = min(μ₀, μ₁, μ₀ μ₁ + σ₀ σ₁)`).
-/

@[expose] public section

namespace Papers.arxiv_2504_03996

open MeasureTheory
open scoped BigOperators Matrix

section DefinitionsAndFeasibility

/-- Feasible set of Borel probability measures on `[0, 1]^n` with mean vector `μ` and standard
deviation vector `σ` (`Eq. \ref{momb}`). -/
def covarianceProblemFeasible (n : ℕ) (μ σ : Fin n → ℝ) : Set (Measure (Fin n → ℝ)) :=
  {ℙ | IsProbabilityMeasure ℙ ∧ ℙ (unitBox n)ᶜ = 0 ∧ (∀ i, 0 ≤ σ i) ∧
    (∀ i, ∫ ξ, ξ i ∂ℙ = μ i) ∧ (∀ i, ∫ ξ, ξ i ^ 2 ∂ℙ = μ i ^ 2 + σ i ^ 2)}

theorem mem_covarianceProblemFeasible_iff {n : ℕ} {μ σ : Fin n → ℝ}
    {ℙ : Measure (Fin n → ℝ)} :
    ℙ ∈ covarianceProblemFeasible n μ σ ↔
      IsProbabilityMeasure ℙ ∧ ℙ (unitBox n)ᶜ = 0 ∧ (∀ i, 0 ≤ σ i) ∧
        (∀ i, ∫ ξ, ξ i ∂ℙ = μ i) ∧ (∀ i, ∫ ξ, ξ i ^ 2 ∂ℙ = μ i ^ 2 + σ i ^ 2) :=
  Iff.rfl

/-- Optimal value `sup { 𝔼_ℙ[ξᵀ A ξ] : ℙ ∈ covarianceProblemFeasible n μ σ }` (`\eqref{momb}`). -/
noncomputable def covarianceProblemOptVal (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (μ σ : Fin n → ℝ) : ℝ :=
  sSup ((fun ℙ ↦ ∫ ξ, quadFun A 0 0 ξ ∂ℙ) '' covarianceProblemFeasible n μ σ)

private lemma integrable_of_unitBox_null {n : ℕ} {ℙ : Measure (Fin n → ℝ)}
    [IsFiniteMeasure ℙ] (hℙ : ℙ (unitBox n)ᶜ = 0)
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) : Integrable g ℙ := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hℙ)]
  exact hg.continuousOn.integrableOn_compact (isCompact_unitBox n)

private lemma integrable_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact h1.congr (Filter.Eventually.of_forall fun x ↦ by simp [Finset.sum_insert ha])

private lemma integral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hint := integrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hint, hs]

private lemma dirac_compl_eq_zero {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) {x : α} (hx : x ∈ s) : (Measure.dirac x) sᶜ = 0 := by
  rw [Measure.dirac_apply' x hs.compl, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]

private lemma isProb_twoPoint {α : Type*} [MeasurableSpace α] {w1 w2 : ℝ}
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hsum : w1 + w2 = 1) (x1 x2 : α) :
    IsProbabilityMeasure (ENNReal.ofReal w1 • Measure.dirac x1 +
      ENNReal.ofReal w2 • Measure.dirac x2) := ⟨by
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hw1 hw2, hsum, ENNReal.ofReal_one]⟩

private lemma compl_twoPoint_eq_zero {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) (w1 w2 : ℝ) {x1 x2 : α} (hx1 : x1 ∈ s) (hx2 : x2 ∈ s) :
    (ENNReal.ofReal w1 • Measure.dirac x1 + ENNReal.ofReal w2 • Measure.dirac x2) sᶜ = 0 := by
  simp only [add_apply, smul_apply, smul_eq_mul, dirac_compl_eq_zero hs hx1,
    dirac_compl_eq_zero hs hx2, mul_zero, add_zero]

private lemma integral_twoPoint {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {w1 w2 : ℝ} (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (x1 x2 : α) (g : α → ℝ) :
    ∫ x, g x ∂(ENNReal.ofReal w1 • Measure.dirac x1 + ENNReal.ofReal w2 • Measure.dirac x2) =
      w1 * g x1 + w2 * g x2 := by
  rw [integral_add_measure
      (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top)
      (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hw1, ENNReal.toReal_ofReal hw2, smul_eq_mul, smul_eq_mul]

private lemma integral_threePoint {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {w1 w2 w3 : ℝ} (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (x1 x2 x3 : α) (g : α → ℝ) :
    ∫ x, g x ∂(ENNReal.ofReal w1 • Measure.dirac x1 +
        ENNReal.ofReal w2 • Measure.dirac x2 + ENNReal.ofReal w3 • Measure.dirac x3) =
      w1 * g x1 + w2 * g x2 + w3 * g x3 := by
  rw [integral_add_measure
      (Integrable.add_measure
        (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top)
        (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top))
      (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top),
    integral_twoPoint hw1 hw2, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hw3, smul_eq_mul]

private lemma sqrt_ratio_balance {p : ℝ} (hp0 : 0 < p) (hp1 : 0 < 1 - p) :
    (1 - p) * Real.sqrt (p / (1 - p)) = p * Real.sqrt ((1 - p) / p) := by
  rw [Real.sqrt_div hp0.le (1 - p), Real.sqrt_div hp1.le p]
  have hs1 : Real.sqrt (1 - p) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
  have hs2 : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
  calc (1 - p) * (Real.sqrt p / Real.sqrt (1 - p))
      = Real.sqrt (1 - p) ^ 2 * (Real.sqrt p / Real.sqrt (1 - p)) := by rw [Real.sq_sqrt hp1.le]
    _ = Real.sqrt p ^ 2 * (Real.sqrt (1 - p) / Real.sqrt p) := by field_simp
    _ = p * (Real.sqrt (1 - p) / Real.sqrt p) := by rw [Real.sq_sqrt hp0.le]

private lemma p_lo_le_p_hi {μ_i σ_i : ℝ} (hvar : σ_i ^ 2 ≤ μ_i * (1 - μ_i)) :
    σ_i ^ 2 / ((1 - μ_i) ^ 2 + σ_i ^ 2) ≤ μ_i ^ 2 / (μ_i ^ 2 + σ_i ^ 2) := by
  by_cases hσ0 : σ_i = 0
  · subst hσ0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_div]
    positivity
  · have hσ_pos : 0 < σ_i ^ 2 := sq_pos_of_ne_zero hσ0
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq2 : σ_i ^ 4 ≤ (μ_i * (1 - μ_i)) ^ 2 := by nlinarith [sq_nonneg σ_i]
    nlinarith [show σ_i ^ 2 * σ_i ^ 2 = σ_i ^ 4 by ring,
      show μ_i ^ 2 * (1 - μ_i) ^ 2 = (μ_i * (1 - μ_i)) ^ 2 by ring]

private lemma twoPoint_marginals_props {μ_i σ_i p : ℝ} (hσ_pos : 0 < σ_i)
    (hvar : σ_i ^ 2 ≤ μ_i * (1 - μ_i))
    (hp_lo : σ_i ^ 2 / ((1 - μ_i) ^ 2 + σ_i ^ 2) ≤ p)
    (hp_hi : p ≤ μ_i ^ 2 / (μ_i ^ 2 + σ_i ^ 2)) :
    0 < p ∧ p < 1 ∧
      μ_i - σ_i * Real.sqrt (p / (1 - p)) ∈ Set.Icc (0 : ℝ) 1 ∧
      μ_i + σ_i * Real.sqrt ((1 - p) / p) ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 - p) * (μ_i - σ_i * Real.sqrt (p / (1 - p))) +
        p * (μ_i + σ_i * Real.sqrt ((1 - p) / p)) = μ_i ∧
      (1 - p) * (μ_i - σ_i * Real.sqrt (p / (1 - p))) ^ 2 +
        p * (μ_i + σ_i * Real.sqrt ((1 - p) / p)) ^ 2 = μ_i ^ 2 + σ_i ^ 2 := by
  have hμ0 : 0 < μ_i := by nlinarith [sq_pos_of_pos hσ_pos]
  have hμ1 : 0 < 1 - μ_i := by nlinarith [sq_pos_of_pos hσ_pos]
  have hd1 : 0 < (1 - μ_i) ^ 2 + σ_i ^ 2 := by positivity
  have hd2 : 0 < μ_i ^ 2 + σ_i ^ 2 := by positivity
  have hp_pos : 0 < p := lt_of_lt_of_le (div_pos (sq_pos_of_pos hσ_pos) hd1) hp_lo
  have hp_lt1 : p < 1 :=
    lt_of_le_of_lt hp_hi ((div_lt_one hd2).mpr (by linarith [sq_pos_of_pos hσ_pos]))
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have ha_mem : μ_i - σ_i * Real.sqrt (p / (1 - p)) ∈ Set.Icc (0 : ℝ) 1 := by
    have hnn : 0 ≤ σ_i * Real.sqrt (p / (1 - p)) := by positivity
    refine ⟨?_, by linarith⟩
    have hsq : (σ_i * Real.sqrt (p / (1 - p))) ^ 2 ≤ μ_i ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hp_pos.le hp1_pos.le), ← mul_div_assoc]
      have hp_mul : p * (μ_i ^ 2 + σ_i ^ 2) ≤ μ_i ^ 2 := (le_div_iff₀ hd2).mp hp_hi
      exact (div_le_iff₀ hp1_pos).mpr (by nlinarith)
    nlinarith
  have hb_mem : μ_i + σ_i * Real.sqrt ((1 - p) / p) ∈ Set.Icc (0 : ℝ) 1 := by
    have hnn : 0 ≤ σ_i * Real.sqrt ((1 - p) / p) := by positivity
    refine ⟨by positivity, ?_⟩
    have hsq : (σ_i * Real.sqrt ((1 - p) / p)) ^ 2 ≤ (1 - μ_i) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hp1_pos.le hp_pos.le), ← mul_div_assoc]
      have hp_mul : σ_i ^ 2 ≤ p * ((1 - μ_i) ^ 2 + σ_i ^ 2) := (div_le_iff₀ hd1).mp hp_lo
      exact (div_le_iff₀ hp_pos).mpr (by nlinarith)
    nlinarith
  have hsq1 : (1 - p) * Real.sqrt (p / (1 - p)) ^ 2 = p := by
    rw [Real.sq_sqrt (div_nonneg hp_pos.le hp1_pos.le)]; exact mul_div_cancel₀ p hp1_pos.ne'
  have hsq2 : p * Real.sqrt ((1 - p) / p) ^ 2 = 1 - p := by
    rw [Real.sq_sqrt (div_nonneg hp1_pos.le hp_pos.le)]; exact mul_div_cancel₀ (1 - p) hp_pos.ne'
  refine ⟨hp_pos, hp_lt1, ha_mem, hb_mem, by nlinarith [sqrt_ratio_balance hp_pos hp1_pos], ?_⟩
  have hcalc : (1 - p) * (μ_i - σ_i * Real.sqrt (p / (1 - p))) ^ 2 +
      p * (μ_i + σ_i * Real.sqrt ((1 - p) / p)) ^ 2 =
      ((1 - p) + p) * μ_i ^ 2 +
        2 * μ_i * σ_i * (p * Real.sqrt ((1 - p) / p) - (1 - p) * Real.sqrt (p / (1 - p))) +
        σ_i ^ 2 * ((1 - p) * Real.sqrt (p / (1 - p)) ^ 2 + p * Real.sqrt ((1 - p) / p) ^ 2) := by
    ring
  rw [hcalc, sqrt_ratio_balance hp_pos hp1_pos, hsq1, hsq2]; ring

private lemma oneDim_twoPoint_exists {μ_i σ_i : ℝ} (hσ : 0 ≤ σ_i)
    (hvar : σ_i ^ 2 ≤ μ_i * (1 - μ_i)) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Set.Icc 0 1)ᶜ = 0 ∧
      (∫ t, t ∂ν = μ_i) ∧ (∫ t, t ^ 2 ∂ν = μ_i ^ 2 + σ_i ^ 2) := by
  have hμ0 : 0 ≤ μ_i := by nlinarith [sq_nonneg σ_i]
  have hμ1 : μ_i ≤ 1 := by nlinarith [sq_nonneg σ_i]
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · refine ⟨Measure.dirac μ_i, inferInstance, dirac_compl_eq_zero isClosed_Icc.measurableSet
      ⟨hμ0, hμ1⟩, integral_dirac (fun t : ℝ ↦ t) μ_i, ?_⟩
    rw [integral_dirac (fun t : ℝ ↦ t ^ 2) μ_i]; ring
  · set p : ℝ := σ_i ^ 2 / ((1 - μ_i) ^ 2 + σ_i ^ 2)
    obtain ⟨hp_pos, hp_lt1, ha_mem, hb_mem, hmean_alg, hsec_alg⟩ :=
      twoPoint_marginals_props hσ_pos hvar le_rfl (p_lo_le_p_hi hvar)
    have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
    refine ⟨ENNReal.ofReal (1 - p) • Measure.dirac (μ_i - σ_i * Real.sqrt (p / (1 - p))) +
        ENNReal.ofReal p • Measure.dirac (μ_i + σ_i * Real.sqrt ((1 - p) / p)),
      isProb_twoPoint hp1_pos.le hp_pos.le (sub_add_cancel 1 p) _ _,
      compl_twoPoint_eq_zero isClosed_Icc.measurableSet _ _ ha_mem hb_mem, ?_, ?_⟩
    · rw [integral_twoPoint hp1_pos.le hp_pos.le]; exact hmean_alg
    · rw [integral_twoPoint hp1_pos.le hp_pos.le]; exact hsec_alg

private lemma pi_mem_covarianceProblemFeasible {n : ℕ} {μ σ : Fin n → ℝ}
    {ν : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    (hσ : ∀ i, 0 ≤ σ i) (hnull : ∀ i, ν i (Set.Icc 0 1)ᶜ = 0)
    (hmean : ∀ i, ∫ t, t ∂(ν i) = μ i) (hsec : ∀ i, ∫ t, t ^ 2 ∂(ν i) = μ i ^ 2 + σ i ^ 2) :
    Measure.pi ν ∈ covarianceProblemFeasible n μ σ := by
  have hbox : unitBox n = Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 := by
    ext ξ
    simp only [mem_unitBox_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, forall_and]
  have hIcc_meas : MeasurableSet (Set.Icc (0 : ℝ) 1) := isClosed_Icc.measurableSet
  have hℙ_univ : (Measure.pi ν) (unitBox n) = 1 := by
    rw [hbox, Measure.pi_pi]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hi := measure_add_measure_compl hIcc_meas (μ := ν i)
    rwa [hnull i, add_zero, measure_univ] at hi
  have hℙ_null : (Measure.pi ν) (unitBox n)ᶜ = 0 := by
    rw [measure_compl (isCompact_unitBox n).isClosed.measurableSet
      (measure_ne_top (Measure.pi ν) _), hℙ_univ, measure_univ, tsub_self]
  have hmap_eq : ∀ i, (Measure.pi ν).map (Function.eval i) = ν i := fun i ↦ by
    have hmap := Measure.pi_map_eval ν i
    have hprod1 : (∏ j ∈ Finset.univ.erase i, ν j Set.univ) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ measure_univ
    rwa [hprod1, one_smul] at hmap
  refine ⟨inferInstance, hℙ_null, hσ, fun i ↦ ?_, fun i ↦ ?_⟩
  · have h1 : ∫ y : ℝ, y ∂((Measure.pi ν).map (Function.eval i)) =
        ∫ ξ : Fin n → ℝ, ξ i ∂(Measure.pi ν) :=
      integral_map (measurable_pi_apply i).aemeasurable continuous_id.aestronglyMeasurable
    rw [hmap_eq i, hmean i] at h1; exact h1.symm
  · have h2 : ∫ y : ℝ, y ^ 2 ∂((Measure.pi ν).map (Function.eval i)) =
        ∫ ξ : Fin n → ℝ, ξ i ^ 2 ∂(Measure.pi ν) :=
      integral_map (measurable_pi_apply i).aemeasurable (continuous_pow 2).aestronglyMeasurable
    rw [hmap_eq i, hsec i] at h2; exact h2.symm

/-- **Lemma 3 (`\label{momfeas}`, `main1.tex:1207–1226`, variance form)**: Feasibility of
`\eqref{momb}` holds iff `0 ≤ σ i` and `σ i ^ 2 ≤ μ i * (1 - μ i)` for all `i`. -/
theorem nonempty_covarianceProblemFeasible_iff_sq {n : ℕ} {μ σ : Fin n → ℝ} :
    (covarianceProblemFeasible n μ σ).Nonempty ↔
      ∀ i : Fin n, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i) := by
  constructor
  · rintro ⟨ℙ, hprob, hnull, hσ, hmean, hsec⟩ i
    refine ⟨hσ i, ?_⟩
    have hint1 : Integrable (fun ξ : Fin n → ℝ ↦ ξ i) ℙ :=
      integrable_of_unitBox_null hnull (continuous_apply i)
    have hint2 : Integrable (fun ξ : Fin n → ℝ ↦ ξ i ^ 2) ℙ :=
      integrable_of_unitBox_null hnull ((continuous_apply i).pow 2)
    have hnonneg : (0 : ℝ) ≤ ∫ ξ, (ξ i - ξ i ^ 2) ∂ℙ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_iff.mpr hnull] with ξ hξ
      change 0 ≤ ξ i - ξ i ^ 2
      have hi := (mem_unitBox_iff.mp hξ) i
      have hprod : 0 ≤ ξ i * (1 - ξ i) := mul_nonneg hi.1 (sub_nonneg.mpr hi.2)
      linarith [show ξ i * (1 - ξ i) = ξ i - ξ i ^ 2 by ring]
    rw [integral_sub hint1 hint2, hmean i, hsec i] at hnonneg; linarith
  · intro hcond
    choose ν hν_prob hν_null hν_mean hν_sec using
      fun i ↦ oneDim_twoPoint_exists (hcond i).1 (hcond i).2
    exact ⟨Measure.pi ν,
      pi_mem_covarianceProblemFeasible (fun i ↦ (hcond i).1) hν_null hν_mean hν_sec⟩

/-- **Lemma 3 (`\label{momfeas}`, Section 4.1)**: The covariance moment problem `\eqref{momb}` is
feasible if and only if `0 ≤ μ i ≤ 1` and `0 ≤ σ i ≤ √(μ i * (1 - μ i))` for all `i`. -/
theorem nonempty_covarianceProblemFeasible_iff {n : ℕ} {μ σ : Fin n → ℝ} :
    (covarianceProblemFeasible n μ σ).Nonempty ↔
      ∀ i : Fin n, 0 ≤ μ i ∧ μ i ≤ 1 ∧ 0 ≤ σ i ∧ σ i ≤ Real.sqrt (μ i * (1 - μ i)) := by
  rw [nonempty_covarianceProblemFeasible_iff_sq]
  refine forall_congr' fun i ↦ ⟨?_, ?_⟩
  · rintro ⟨hσ, hvar⟩
    refine ⟨by nlinarith [sq_nonneg (σ i)], by nlinarith [sq_nonneg (σ i)], hσ, ?_⟩
    rw [← Real.sqrt_sq hσ]; exact Real.sqrt_le_sqrt hvar
  · rintro ⟨hμ0, hμ1, hσ, hle⟩
    have hsq := pow_le_pow_left₀ hσ hle 2
    rw [Real.sq_sqrt (mul_nonneg hμ0 (sub_nonneg.mpr hμ1))] at hsq
    exact ⟨hσ, hsq⟩

end DefinitionsAndFeasibility

section SDPRelaxation

/-- Feasible set `{ S ∈ 𝕊ⁿ : diag(S) = diag(μ μᵀ + σ σᵀ), S ≤ e μᵀ, [[1, μᵀ], [μ, S]] ⪰ 0 }`
of the semidefinite relaxation `\eqref{primal1momsdp3}` of `\eqref{momb}`. -/
def covarianceSDPFeasible (n : ℕ) (μ σ : Fin n → ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Smat | Smat.IsSymm ∧ (∀ i, Smat i i = μ i ^ 2 + σ i ^ 2) ∧
    (∀ i j, Smat i j ≤ μ j) ∧ (borderedMatrix μ Smat).PosSemidef}

/-- Optimal value `sup { A • S : S ∈ covarianceSDPFeasible n μ σ }` of `\eqref{primal1momsdp3}`. -/
noncomputable def covarianceSDPOptVal (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (μ σ : Fin n → ℝ) : ℝ :=
  sSup ((fun Smat ↦ frobInner A Smat) '' covarianceSDPFeasible n μ σ)

private lemma fromBlocks_quadForm {n : ℕ} (a : ℝ) (r : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (v : Unit ⊕ Fin n → ℝ) :
    star v ⬝ᵥ (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ a)
      (Matrix.replicateRow Unit r) (Matrix.replicateCol Unit r) M *ᵥ v) =
      a * v (Sum.inl ()) ^ 2 + 2 * v (Sum.inl ()) * (∑ i, r i * v (Sum.inr i)) +
        ∑ i, ∑ j, M i j * v (Sum.inr i) * v (Sum.inr j) := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.of_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply, mul_add,
    Finset.sum_add_distrib]
  simp_rw [Finset.mul_sum]
  have h1 : (∑ i, v (Sum.inl default) * (r i * v (Sum.inr i))) +
      (∑ i, v (Sum.inr i) * (r i * v (Sum.inl default))) =
      ∑ i, 2 * v (Sum.inl ()) * (r i * v (Sum.inr i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ i, ∑ j, v (Sum.inr i) * (M i j * v (Sum.inr j))) =
      ∑ i, ∑ j, M i j * v (Sum.inr i) * v (Sum.inr j) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h2]
  linarith [h1,
    show v (Sum.inl default) * (a * v (Sum.inl default)) = a * v (Sum.inl ()) ^ 2 by ring]

private lemma fromBlocks_trace_mul_bordered {n : ℕ} (a : ℝ) (r : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (Smat : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ a)
      (Matrix.replicateRow Unit r) (Matrix.replicateCol Unit r) M * borderedMatrix μ Smat) =
      a + 2 * (∑ i, r i * μ i) + ∑ i, ∑ j, M i j * Smat j i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton, borderedMatrix_apply₁₁,
    borderedMatrix_apply₁₂, borderedMatrix_apply₂₁, borderedMatrix_apply₂₂,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.replicateRow_apply,
    Matrix.replicateCol_apply, Finset.sum_add_distrib, mul_one]
  ring

private lemma bddAbove_covarianceSDP_image (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (μ σ : Fin n → ℝ) :
    BddAbove ((fun Smat ↦ frobInner A Smat) '' covarianceSDPFeasible n μ σ) := by
  refine ⟨∑ i : Fin n, ∑ j : Fin n,
    |A i j| * (|μ j| + |μ i ^ 2 + σ i ^ 2| + |μ j ^ 2 + σ j ^ 2| + 1), ?_⟩
  rintro _ ⟨Smat, ⟨hsym, hdiag, hrlt, hpsd⟩, rfl⟩
  dsimp only; rw [frobInner_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hlow : -(Smat i i + Smat j j) ≤ 2 * Smat i j := by
    by_cases hij : i = j
    · subst hij; have h0 : 0 ≤ Smat i i := by rw [hdiag i]; positivity
      linarith
    · let v : Unit ⊕ Fin n → ℝ :=
        Sum.elim (fun _ ↦ 0) (fun k ↦ if k = i then 1 else if k = j then 1 else 0)
      have hq := hpsd.dotProduct_mulVec_nonneg v
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Finset.univ_unique, Finset.sum_singleton, v, Sum.elim_inl, Sum.elim_inr,
        borderedMatrix_apply₁₂, borderedMatrix_apply₂₂,
        mul_zero, zero_mul, zero_add] at hq
      have h1 : ∀ k, (∑ l, Smat k l * (if l = i then (1 : ℝ) else if l = j then 1 else 0)) =
          Smat k i + Smat k j := fun k ↦ by
        rw [Fintype.sum_eq_add i j hij]
        · simp [Ne.symm hij]
        · rintro l ⟨hli, hlj⟩; simp [hli, hlj]
      simp_rw [h1] at hq
      rw [Fintype.sum_eq_add i j hij] at hq
      · simp only [ite_true, hij, Ne.symm hij, ite_false, one_mul, ← hsym.apply j i] at hq
        linarith
      · rintro k ⟨hki, hkj⟩; simp [hki, hkj]
  have habs : |Smat i j| ≤ |μ j| + |μ i ^ 2 + σ i ^ 2| + |μ j ^ 2 + σ j ^ 2| + 1 := by
    rw [abs_le]; have hhi := hrlt i j; rw [hdiag i, hdiag j] at hlow
    have h1 : 0 ≤ μ i ^ 2 + σ i ^ 2 := by positivity
    have h2 : 0 ≤ μ j ^ 2 + σ j ^ 2 := by positivity
    rw [abs_of_nonneg h1, abs_of_nonneg h2]
    exact ⟨by linarith [abs_nonneg (μ j)], by linarith [le_abs_self (μ j)]⟩
  calc A i j * Smat i j ≤ |A i j| * |Smat i j| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ |A i j| * (|μ j| + |μ i ^ 2 + σ i ^ 2| + |μ j ^ 2 + σ j ^ 2| + 1) :=
      mul_le_mul_of_nonneg_left habs (abs_nonneg _)

private lemma exists_sdp_of_feasible_measure {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {μ σ : Fin n → ℝ} {ℙ : Measure (Fin n → ℝ)} (hℙ : ℙ ∈ covarianceProblemFeasible n μ σ) :
    ∃ Smat ∈ covarianceSDPFeasible n μ σ, ∫ ξ, quadFun A 0 0 ξ ∂ℙ = frobInner A Smat := by
  rcases hℙ with ⟨hprob, hnull, _, hmean, hsec⟩
  let Smat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ∫ ξ, ξ i * ξ j ∂ℙ
  have hint1 : ∀ i, Integrable (fun ξ : Fin n → ℝ ↦ ξ i) ℙ := fun i ↦
    integrable_of_unitBox_null hnull (continuous_apply i)
  have hint2 : ∀ i j, Integrable (fun ξ : Fin n → ℝ ↦ ξ i * ξ j) ℙ := fun i j ↦
    integrable_of_unitBox_null hnull ((continuous_apply i).mul (continuous_apply j))
  have hS_symm : Smat.IsSymm := by
    ext i j; simp only [Smat, Matrix.transpose_apply, Matrix.of_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ mul_comm _ _)
  refine ⟨Smat, ⟨hS_symm, fun i ↦ ?_, fun i j ↦ ?_, ?_⟩, ?_⟩
  · simp only [Smat, Matrix.of_apply, ← sq]; exact hsec i
  · simp only [Smat, Matrix.of_apply, ← hmean j]
    refine integral_mono_ae (hint2 i j) (hint1 j) ?_
    filter_upwards [ae_iff.mpr hnull] with ξ hξ
    have hi := (mem_unitBox_iff.mp hξ) i; have hj := (mem_unitBox_iff.mp hξ) j; nlinarith
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isSymm_borderedMatrix_iff.mpr hS_symm, fun z ↦ ?_⟩
    set t : ℝ := z (Sum.inl ()); set v : Fin n → ℝ := fun i ↦ z (Sum.inr i)
    have hnonneg : (0 : ℝ) ≤ ∫ ξ, (t + ∑ i, v i * ξ i) ^ 2 ∂ℙ := integral_nonneg fun _ ↦ sq_nonneg _
    have hg_expand : ∀ ξ : Fin n → ℝ, (t + ∑ i, v i * ξ i) ^ 2 =
        ((fun _ : Fin n → ℝ ↦ t ^ 2) + (fun ξ : Fin n → ℝ ↦ ∑ i, (2 * t * v i) * ξ i) +
          fun ξ : Fin n → ℝ ↦ ∑ i, ∑ j, (v i * v j) * (ξ i * ξ j)) ξ := by
      intro ξ; simp only [Pi.add_apply]
      have hsq : (∑ i, v i * ξ i) ^ 2 = ∑ i, ∑ j, (v i * v j) * (ξ i * ξ j) := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hlin : 2 * t * (∑ i, v i * ξ i) = ∑ i, (2 * t * v i) * ξ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith [show (t + ∑ i, v i * ξ i) ^ 2 =
        t ^ 2 + 2 * t * (∑ i, v i * ξ i) + (∑ i, v i * ξ i) ^ 2 by ring]
    have hint_lin := integrable_finset_sum Finset.univ fun i _ ↦ (hint1 i).const_mul (2 * t * v i)
    have hint_quad := integrable_finset_sum Finset.univ fun i _ ↦
      integrable_finset_sum Finset.univ fun j _ ↦ (hint2 i j).const_mul (v i * v j)
    simp_rw [hg_expand] at hnonneg
    simp only [Pi.add_apply] at hnonneg
    have hint01 : Integrable (fun ξ : Fin n → ℝ ↦ t ^ 2 + ∑ i, (2 * t * v i) * ξ i) ℙ :=
      (integrable_const (t ^ 2)).add hint_lin
    rw [integral_add hint01 hint_quad,
      integral_add (integrable_const (t ^ 2)) hint_lin, integral_const, probReal_univ, one_smul,
      integral_finset_sum Finset.univ fun i _ ↦ (hint1 i).const_mul (2 * t * v i),
      integral_finset_sum Finset.univ fun i _ ↦
        integrable_finset_sum Finset.univ fun j _ ↦ (hint2 i j).const_mul (v i * v j)] at hnonneg
    have h1 : (∑ i, ∫ ξ, (2 * t * v i) * ξ i ∂ℙ) = ∑ i, (2 * t * v i) * μ i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, hmean i]
    have h2 : (∑ i, ∑ j, ∫ ξ, (v i * v j) * (ξ i * ξ j) ∂ℙ) =
        ∑ i, ∑ j, (v i * v j) * Smat i j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_const_mul]; rfl
    have hsum_inner : (∑ i, ∫ ξ, (∑ j, (v i * v j) * (ξ i * ξ j)) ∂ℙ) =
        ∑ i, ∑ j, ∫ ξ, (v i * v j) * (ξ i * ξ j) ∂ℙ :=
      Finset.sum_congr rfl fun i _ ↦
        integral_finset_sum Finset.univ fun j _ ↦ (hint2 i j).const_mul (v i * v j)
    rw [hsum_inner, h1, h2] at hnonneg
    have hbord : borderedMatrix μ Smat = Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ (1 : ℝ))
        (Matrix.replicateRow Unit μ) (Matrix.replicateCol Unit μ) Smat := by
      ext a b; rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | j <;> simp
    have hquad_eq : star z ⬝ᵥ (borderedMatrix μ Smat *ᵥ z) =
        t ^ 2 + (∑ i, (2 * t * v i) * μ i) + ∑ i, ∑ j, (v i * v j) * Smat i j := by
      rw [hbord, fromBlocks_quadForm]
      simp only [t, v, Finset.mul_sum]
      have ha : (∑ i, 2 * z (Sum.inl ()) * (μ i * z (Sum.inr i))) =
          ∑ x, 2 * z (Sum.inl ()) * z (Sum.inr x) * μ x :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      have hb : (∑ x, ∑ x_1, Smat x x_1 * z (Sum.inr x) * z (Sum.inr x_1)) =
          ∑ x, ∑ x_1, z (Sum.inr x) * z (Sum.inr x_1) * Smat x x_1 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [ha, hb]; ring
    linarith
  · have hq : ∀ ξ : Fin n → ℝ, quadFun A 0 0 ξ = ∑ i, ∑ j, A i j * (ξ i * ξ j) := fun ξ ↦ by
      rw [quadFun_apply_sum]; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hq]
    rw [integral_finset_sum Finset.univ fun i _ ↦
        integrable_finset_sum Finset.univ fun j _ ↦ (hint2 i j).const_mul (A i j),
      frobInner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum Finset.univ fun j _ ↦ (hint2 i j).const_mul (A i j)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; rfl

private lemma bddAbove_covarianceProblem_image (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (μ σ : Fin n → ℝ) :
    BddAbove ((fun ℙ ↦ ∫ ξ, quadFun A 0 0 ξ ∂ℙ) '' covarianceProblemFeasible n μ σ) := by
  obtain ⟨B, hB⟩ := bddAbove_covarianceSDP_image n A μ σ
  refine ⟨B, ?_⟩
  rintro _ ⟨ℙ, hℙ, rfl⟩
  dsimp only
  obtain ⟨Smat, hS, heq⟩ := exists_sdp_of_feasible_measure A hℙ
  rw [heq]; exact hB ⟨Smat, hS, rfl⟩

/-- **Weak duality for Proposition 9**: Every feasible distribution in
`\eqref{momb}` gives a feasible matrix in `\eqref{primal1momsdp3}` with the same value. -/
theorem covarianceProblemOptVal_le_sdpOptVal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {μ σ : Fin n → ℝ} (hne : (covarianceProblemFeasible n μ σ).Nonempty) :
    covarianceProblemOptVal n A μ σ ≤ covarianceSDPOptVal n A μ σ := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨ℙ, hℙ, rfl⟩
  dsimp only
  obtain ⟨Smat, hS, heq⟩ := exists_sdp_of_feasible_measure A hℙ
  rw [heq]; exact le_csSup (bddAbove_covarianceSDP_image n A μ σ) ⟨Smat, hS, rfl⟩

private lemma exists_sdp_dual_certificate_of_quadFun_nonneg {n : ℕ}
    (htight : QSMBSDPTightAt n)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY_symm : Y.IsSymm) (hY_sub : IsSubmodularMatrix Y)
    (yv : Fin n → ℝ) (y₀ : ℝ) (hnonneg : ∀ ξ ∈ unitBox n, 0 ≤ quadFun Y yv y₀ ξ) :
    ∃ Z : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ Z i j) ∧
      (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ y₀)
        (Matrix.replicateRow Unit fun j ↦ (yv j - ∑ i, Z i j) / 2)
        (Matrix.replicateCol Unit fun i ↦ (yv i - ∑ j, Z j i) / 2)
        (Y + (1 / 2 : ℝ) • (Z + Zᵀ))).PosSemidef := by
  have hopt_nn : 0 ≤ qsmbOptVal Y yv y₀ := by
    refine le_csInf ((nonempty_unitBox n).image _) ?_
    rintro _ ⟨ξ, hξ, rfl⟩; exact hnonneg ξ hξ
  rw [← htight hY_symm hY_sub yv y₀] at hopt_nn
  let E := WithLp 2 (Matrix.SymmFrobenius (Unit ⊕ Fin n) × EuclideanSpace ℝ (Fin n × Fin n))
  let Fsp := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n × Fin n))
  let K : ProperCone ℝ E :=
    (ProperCone.psdCone (Unit ⊕ Fin n)).prodLp (ProperCone.nonnegOrthant (Fin n × Fin n))
  let Alin : E →ₗ[ℝ] Fsp :=
    { toFun := fun p ↦ WithLp.toLp 2
        (p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inl ()),
          WithLp.toLp 2 fun ij : Fin n × Fin n ↦
            p.ofLp.1.toMatrix (Sum.inr ij.1) (Sum.inr ij.2) -
              p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inr ij.2) + p.ofLp.2.ofLp ij)
      map_add' := fun p q ↦ by
        apply WithLp.ofLp_injective; apply Prod.ext
        · change (p.ofLp.1 + q.ofLp.1).toMatrix (Sum.inl ()) (Sum.inl ()) =
            p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inl ()) +
              q.ofLp.1.toMatrix (Sum.inl ()) (Sum.inl ())
          rw [map_add, Matrix.add_apply]
        · ext ij
          change (p.ofLp.1 + q.ofLp.1).toMatrix (Sum.inr ij.1) (Sum.inr ij.2) -
              (p.ofLp.1 + q.ofLp.1).toMatrix (Sum.inl ()) (Sum.inr ij.2) +
              (p.ofLp.2.ofLp ij + q.ofLp.2.ofLp ij) =
            (p.ofLp.1.toMatrix (Sum.inr ij.1) (Sum.inr ij.2) -
              p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inr ij.2) + p.ofLp.2.ofLp ij) +
            (q.ofLp.1.toMatrix (Sum.inr ij.1) (Sum.inr ij.2) -
              q.ofLp.1.toMatrix (Sum.inl ()) (Sum.inr ij.2) + q.ofLp.2.ofLp ij)
          rw [map_add, Matrix.add_apply, Matrix.add_apply]
          ring
      map_smul' := fun r p ↦ by
        apply WithLp.ofLp_injective; apply Prod.ext
        · change (r • p.ofLp.1).toMatrix (Sum.inl ()) (Sum.inl ()) =
            r * p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inl ())
          rw [map_smul, Matrix.smul_apply, smul_eq_mul]
        · ext ij
          change (r • p.ofLp.1).toMatrix (Sum.inr ij.1) (Sum.inr ij.2) -
              (r • p.ofLp.1).toMatrix (Sum.inl ()) (Sum.inr ij.2) + r * p.ofLp.2.ofLp ij =
            r * (p.ofLp.1.toMatrix (Sum.inr ij.1) (Sum.inr ij.2) -
              p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inr ij.2) + p.ofLp.2.ofLp ij)
          rw [map_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
          ring }
  let A : E →L[ℝ] Fsp := Alin.toContinuousLinearMap
  let b : Fsp := WithLp.toLp 2 (1, 0)
  let Cmat : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ (0 : ℝ))
      (Matrix.replicateRow Unit fun j ↦ yv j / 2)
      (Matrix.replicateCol Unit fun i ↦ yv i / 2) Y
  have hCmat_symm : Cmat.IsSymm := by
    ext p q
    rcases p with ⟨⟨⟩⟩ | i <;> rcases q with ⟨⟨⟩⟩ | j <;>
      simp only [Cmat, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply]
    exact hY_symm.apply i j
  let c_obj : E := WithLp.toLp 2 (Matrix.SymmFrobenius.ofIsSymm Cmat hCmat_symm, 0)
  have hP : K.HasPrimalSlater A b := by
    let xbar : Fin n → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let Xbar : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.vecMulVec xbar xbar + (1 / 8 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
    let Mbar : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ := borderedMatrix xbar Xbar
    have hMbar_symm : Mbar.IsSymm := by
      rw [isSymm_borderedMatrix_iff]
      ext i j; simp [Xbar, Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm]; ring
    have hMbar_pd : Mbar.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hMbar_symm, fun v hv ↦ ?_⟩
      have hbord : Mbar = Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ (1 : ℝ))
          (Matrix.replicateRow Unit xbar) (Matrix.replicateCol Unit xbar) Xbar := by
        ext p q; rcases p with ⟨⟨⟩⟩ | i <;> rcases q with ⟨⟨⟩⟩ | j <;> simp [Mbar]
      rw [hbord, fromBlocks_quadForm]
      have hdiag : (∑ i, ∑ j, Xbar i j * v (Sum.inr i) * v (Sum.inr j)) =
          (∑ i, xbar i * v (Sum.inr i)) ^ 2 + (1 / 8 : ℝ) * ∑ i, v (Sum.inr i) ^ 2 := by
        simp only [Xbar, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
        have h1 : (∑ i, ∑ j, xbar i * xbar j * v (Sum.inr i) * v (Sum.inr j)) =
            (∑ i, xbar i * v (Sum.inr i)) ^ 2 := by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have h2 : (∑ i, ∑ j, (1 / 8 : ℝ) * (if i = j then 1 else 0) *
            v (Sum.inr i) * v (Sum.inr j)) = (1 / 8 : ℝ) * ∑ i, v (Sum.inr i) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have heq : (∑ j, (1 / 8 : ℝ) * (if i = j then 1 else 0) * v (Sum.inr i) * v (Sum.inr j)) =
              ∑ j, if j = i then (1 / 8 : ℝ) * v (Sum.inr i) ^ 2 else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by
              by_cases hij : j = i
              · subst hij; simp; ring
              · simp [hij, Ne.symm hij]
          rw [heq, Finset.sum_ite_eq']; simp
        rw [h1, h2]
      rw [hdiag]
      by_cases hu0 : ∀ i, v (Sum.inr i) = 0
      · have ht_ne : v (Sum.inl ()) ≠ 0 := fun ht0 ↦ hv (by
          ext p; rcases p with ⟨⟨⟩⟩ | i <;> [exact ht0; exact hu0 i])
        have hsum0 : (∑ i, xbar i * v (Sum.inr i)) = 0 := by
          simp only [hu0, mul_zero, Finset.sum_const_zero]
        have hsum_sq0 : (∑ i, v (Sum.inr i) ^ 2) = 0 := by
          simp only [hu0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            Finset.sum_const_zero]
        rw [hsum0, hsum_sq0]
        simp only [mul_zero, add_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
        exact sq_pos_of_ne_zero ht_ne
      · push Not at hu0; obtain ⟨i₀, hi₀⟩ := hu0
        have hsum_pos : 0 < ∑ i, v (Sum.inr i) ^ 2 := Finset.sum_pos'
          (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
        linarith [sq_nonneg (v (Sum.inl ()) + ∑ i, xbar i * v (Sum.inr i))]
    let Sbar : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 fun ij : Fin n × Fin n ↦
      xbar ij.2 - Xbar ij.1 ij.2
    refine ⟨WithLp.toLp 2 (Matrix.SymmFrobenius.ofIsSymm Mbar hMbar_symm, Sbar), ?_, ?_⟩
    · rw [ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_psdCone_iff,
        ProperCone.mem_interior_nonnegOrthant_iff]
      refine ⟨by simpa using hMbar_pd, fun ij ↦ ?_⟩
      simp only [Sbar, Xbar, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, xbar]
      by_cases h : ij.1 = ij.2 <;> simp [h] <;> norm_num
    · apply WithLp.ofLp_injective; ext <;> simp [A, Alin, b, Mbar, Sbar]
  have hprimal_ge : ((-y₀ : ℝ) : EReal) ≤ K.primalOptVal A b c_obj := by
    rw [ProperCone.le_primalOptVal_iff]
    rintro p ⟨hpK, hpA⟩
    rw [ProperCone.mem_prodLp_iff, ProperCone.mem_psdCone_iff,
      ProperCone.mem_nonnegOrthant_iff] at hpK
    have hp00 : p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inl ()) = 1 :=
      congrArg (fun q : Fsp ↦ q.ofLp.1) hpA
    let x : Fin n → ℝ := fun i ↦ p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inr i)
    let X : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ p.ofLp.1.toMatrix (Sum.inr i) (Sum.inr j)
    have hp_eq_bord : p.ofLp.1.toMatrix = borderedMatrix x X := by
      ext a b; rcases a with _ | i <;> rcases b with _ | j
      · simp only [borderedMatrix_apply₁₁]; exact hp00
      · simp only [borderedMatrix_apply₁₂, x]
      · simp only [borderedMatrix_apply₂₁, x]
        exact (p.ofLp.1.isSymm_toMatrix.apply _ _).symm
      · rfl
    have hxX_feas : (x, X) ∈ qsmbSDPFeasible n := by
      refine ⟨fun i j ↦ ?_, by rw [← hp_eq_bord]; exact hpK.1⟩
      have hji : p.ofLp.1.toMatrix (Sum.inr j) (Sum.inr i) -
          p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inr i) + p.ofLp.2.ofLp (j, i) = 0 := by
        have h := congrFun (congrArg WithLp.ofLp (congrArg (fun q : Fsp ↦ q.ofLp.2) hpA)) (j, i)
        simp only [A, LinearMap.coe_toContinuousLinearMap', Alin, LinearMap.coe_mk, AddHom.coe_mk,
          b] at h
        exact h
      have hsym_ij : p.ofLp.1.toMatrix (Sum.inr j) (Sum.inr i) =
          p.ofLp.1.toMatrix (Sum.inr i) (Sum.inr j) :=
        p.ofLp.1.isSymm_toMatrix.apply (Sum.inr i) (Sum.inr j)
      have hS_nn : 0 ≤ p.ofLp.2.ofLp (j, i) := hpK.2 (j, i)
      change p.ofLp.1.toMatrix (Sum.inr i) (Sum.inr j) ≤
        p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inr i)
      linarith
    have hcost_eq : inner ℝ c_obj p = sdpObj Y yv y₀ (x, X) - y₀ := by
      dsimp [c_obj]; rw [WithLp.prod_inner_apply]
      simp only [inner_zero_left, add_zero, Matrix.SymmFrobenius.inner_eq_sum,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, hp_eq_bord, Fintype.sum_sum_type,
        Finset.univ_unique, Finset.sum_singleton, Cmat, borderedMatrix_apply₁₁,
        borderedMatrix_apply₁₂, borderedMatrix_apply₂₁, borderedMatrix_apply₂₂,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.replicateRow_apply,
        Matrix.replicateCol_apply, zero_mul, zero_add, frobInner_eq_sum, dotProduct]
      have h1 : (∑ j : Fin n, yv j / 2 * x j) + (∑ i : Fin n, yv i / 2 * x i) =
          ∑ i : Fin n, yv i * x i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [Finset.sum_add_distrib]; linarith
    have hle_opt : qsmbSDPOptVal Y yv y₀ ≤ sdpObj Y yv y₀ (x, X) :=
      csInf_le ((isCompact_qsmbSDPFeasible n).image (continuous_sdpObj Y yv y₀)).bddBelow
        ⟨_, hxX_feas, rfl⟩
    rw [EReal.coe_le_coe_iff]; linarith
  obtain ⟨w, hwOpt, hwEq⟩ :=
    hP.exists_isDualOptimal_of_bot_lt_primalOptVal ((EReal.bot_lt_coe (-y₀)).trans_le hprimal_ge)
  have hw_feas := (ProperCone.isDualOptimal_iff_dualOptVal_eq.mp hwOpt).1
  rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_prodLp, ProperCone.innerDual_psdCone,
    (ProperCone.isSelfDual_nonnegOrthant (Fin n × Fin n)).innerDual_eq,
    ProperCone.mem_prodLp_iff, ProperCone.mem_psdCone_iff,
    ProperCone.mem_nonnegOrthant_iff] at hw_feas
  have hw_val : -y₀ ≤ w.ofLp.1 := by
    have hle : ((-y₀ : ℝ) : EReal) ≤ (inner ℝ b w : EReal) := hwEq ▸ hprimal_ge
    rw [EReal.coe_le_coe_iff] at hle
    have hb_eq : inner ℝ b w = w.ofLp.1 := by
      dsimp [b]; rw [WithLp.prod_inner_apply]
      simp only [inner_zero_left, add_zero, WithLp.ofLp_fst,
        RCLike.inner_apply, conj_trivial, mul_one]
    linarith
  have hAdj_rel : ∀ p : E,
      inner ℝ p (A.adjoint w) =
        w.ofLp.1 * p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inl ()) +
          ∑ ij : Fin n × Fin n, w.ofLp.2.ofLp ij *
            (p.ofLp.1.toMatrix (Sum.inr ij.1) (Sum.inr ij.2) -
              p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inr ij.2) + p.ofLp.2.ofLp ij) := by
    intro p; rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [A, LinearMap.coe_toContinuousLinearMap', Alin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [WithLp.prod_inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
  let Z : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ -w.ofLp.2.ofLp (i, j)
  refine ⟨Z, fun i j ↦ ?_, ?_⟩
  · let e_ij : E :=
      WithLp.toLp 2 (0, WithLp.toLp 2 fun ab : Fin n × Fin n ↦ if ab = (i, j) then 1 else 0)
    have hpos : 0 ≤ inner ℝ e_ij (c_obj - A.adjoint w) := by
      have h : 0 ≤ (c_obj - A.adjoint w).ofLp.2.ofLp (i, j) := hw_feas.2 (i, j)
      have heq : inner ℝ e_ij (c_obj - A.adjoint w) =
          (c_obj - A.adjoint w).ofLp.2.ofLp (i, j) := by
        dsimp [e_ij]; rw [WithLp.prod_inner_apply, PiLp.inner_apply]
        simp only [inner_zero_left, zero_add, WithLp.ofLp_snd, RCLike.inner_apply, conj_trivial,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rwa [heq]
    have hc0 : inner ℝ e_ij c_obj = 0 := by
      dsimp [e_ij, c_obj]; rw [WithLp.prod_inner_apply]
      simp only [inner_zero_left, inner_zero_right, add_zero]
    have hAw : inner ℝ e_ij (A.adjoint w) = w.ofLp.2.ofLp (i, j) := by
      rw [hAdj_rel]
      simp only [e_ij, map_zero, Matrix.zero_apply, mul_zero, zero_add, sub_self,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [inner_sub_right, hc0, hAw] at hpos; dsimp [Z]
    change 0 ≤ -w.ofLp.2.ofLp (i, j); linarith
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext p q
      rcases p with ⟨⟨⟩⟩ | i <;> rcases q with ⟨⟨⟩⟩ | j <;>
        simp only [one_div, smul_add, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, star_trivial]
      rw [hY_symm.apply i j]; ring
    · let Vmat : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ := Matrix.vecMulVec v v
      have hVsym : Vmat.IsSymm := by ext a b; simp [Vmat, Matrix.vecMulVec_apply, mul_comm]
      let pV : E := WithLp.toLp 2 (Matrix.SymmFrobenius.ofIsSymm Vmat hVsym, 0)
      have hquad_pos : 0 ≤ inner ℝ pV (c_obj - A.adjoint w) := by
        have h := hw_feas.1.dotProduct_mulVec_nonneg v
        have heq : inner ℝ pV (c_obj - A.adjoint w) =
            star v ⬝ᵥ ((WithLp.fst (c_obj - A.adjoint w)).toMatrix *ᵥ v) := by
          rw [WithLp.prod_inner_apply]
          simp only [pV, WithLp.ofLp_fst, inner_zero_left, add_zero,
            Matrix.SymmFrobenius.inner_eq_sum, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Vmat,
            Matrix.vecMulVec_apply, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rwa [heq]
      have hcV : inner ℝ pV c_obj =
          (∑ j : Fin n, yv j * (v (Sum.inl ()) * v (Sum.inr j))) +
            ∑ i : Fin n, ∑ j : Fin n, Y i j * (v (Sum.inr i) * v (Sum.inr j)) := by
        rw [WithLp.prod_inner_apply]
        simp only [pV, c_obj, inner_zero_right, add_zero,
          Matrix.SymmFrobenius.inner_eq_sum, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Vmat,
          Matrix.vecMulVec_apply, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
          Cmat, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.replicateRow_apply,
          Matrix.replicateCol_apply, mul_zero, zero_add]
        have h1 : (∑ j : Fin n, v (Sum.inl default) * v (Sum.inr j) * (yv j / 2)) +
            (∑ i : Fin n, v (Sum.inr i) * v (Sum.inl default) * (yv i / 2)) =
            ∑ j : Fin n, yv j * (v (Sum.inl ()) * v (Sum.inr j)) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have h2 : (∑ i : Fin n, (v (Sum.inr i) * v (Sum.inl default) * (yv i / 2) +
            ∑ j : Fin n, v (Sum.inr i) * v (Sum.inr j) * Y i j)) =
            (∑ i : Fin n, v (Sum.inr i) * v (Sum.inl default) * (yv i / 2)) +
              ∑ i : Fin n, ∑ j : Fin n, Y i j * (v (Sum.inr i) * v (Sum.inr j)) := by
          rw [Finset.sum_add_distrib]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h2]; linarith
      have hAwV : inner ℝ pV (A.adjoint w) =
          w.ofLp.1 * (v (Sum.inl ()) * v (Sum.inl ())) -
            ∑ i : Fin n, ∑ j : Fin n, Z i j *
              (v (Sum.inr i) * v (Sum.inr j) - v (Sum.inl ()) * v (Sum.inr j)) := by
        rw [hAdj_rel]
        simp only [pV, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Vmat,
          Matrix.vecMulVec_apply, Fintype.sum_prod_type]
        have h0 : ∀ a b, (0 : EuclideanSpace ℝ (Fin n × Fin n)).ofLp (a, b) = 0 := fun _ _ ↦ rfl
        simp_rw [h0, add_zero]
        have hZ_sum : (∑ i : Fin n, ∑ j : Fin n, w.ofLp.2.ofLp (i, j) *
            (v (Sum.inr i) * v (Sum.inr j) - v (Sum.inl ()) * v (Sum.inr j))) =
            -∑ i : Fin n, ∑ j : Fin n, Z i j *
              (v (Sum.inr i) * v (Sum.inr j) - v (Sum.inl ()) * v (Sum.inr j)) := by
          simp only [Z, neg_mul, Finset.sum_neg_distrib, neg_neg]
        rw [hZ_sum]; ring
      have hquad_V : inner ℝ pV (c_obj - A.adjoint w) =
          star v ⬝ᵥ (Matrix.fromBlocks
            (Matrix.of fun _ _ : Unit ↦ -w.ofLp.1)
            (Matrix.replicateRow Unit fun j ↦ (yv j - ∑ i, Z i j) / 2)
            (Matrix.replicateCol Unit fun i ↦ (yv i - ∑ j, Z j i) / 2)
            (Y + (1 / 2 : ℝ) • (Z + Zᵀ)) *ᵥ v) := by
        rw [inner_sub_right, hcV, hAwV, fromBlocks_quadForm]
        have hlin_c :
            2 * v (Sum.inl ()) * (∑ j : Fin n, (yv j - ∑ i, Z i j) / 2 * v (Sum.inr j)) =
              (∑ j : Fin n, yv j * (v (Sum.inl ()) * v (Sum.inr j))) -
                ∑ i : Fin n, ∑ j : Fin n, Z i j * (v (Sum.inl ()) * v (Sum.inr j)) := by
          rw [Finset.mul_sum]
          have h1 : (∑ j : Fin n, 2 * v (Sum.inl ()) * ((yv j - ∑ i, Z i j) / 2 * v (Sum.inr j))) =
              (∑ j : Fin n, yv j * (v (Sum.inl ()) * v (Sum.inr j))) -
                ∑ j : Fin n, ∑ i : Fin n, Z i j * (v (Sum.inl ()) * v (Sum.inr j)) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hmul : 2 * v (Sum.inl ()) * ((yv j - ∑ i, Z i j) / 2 * v (Sum.inr j)) =
                (yv j - ∑ i, Z i j) * (v (Sum.inl ()) * v (Sum.inr j)) := by ring
            rw [hmul, sub_mul, Finset.sum_mul]
          rw [h1]; congr 1; rw [Finset.sum_comm]
        rw [hlin_c]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
          add_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hY_assoc : (∑ i : Fin n, ∑ j : Fin n, Y i j * (v (Sum.inr i) * v (Sum.inr j))) =
            ∑ i : Fin n, ∑ j : Fin n, Y i j * v (Sum.inr i) * v (Sum.inr j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        have hZ_quad : (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (Z i j + Z j i) *
              v (Sum.inr i) * v (Sum.inr j)) =
            ∑ i : Fin n, ∑ j : Fin n, Z i j * (v (Sum.inr i) * v (Sum.inr j)) := by
          have hswap1 : (∑ i : Fin n, ∑ j : Fin n, Z j i * (v (Sum.inr i) * v (Sum.inr j))) =
              ∑ i : Fin n, ∑ j : Fin n, Z i j * (v (Sum.inr i) * v (Sum.inr j)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          calc (∑ i : Fin n, ∑ j : Fin n,
                  (1 / 2 : ℝ) * (Z i j + Z j i) * v (Sum.inr i) * v (Sum.inr j))
              = (1 / 2 : ℝ) * ((∑ i, ∑ j, Z i j * (v (Sum.inr i) * v (Sum.inr j))) +
                  ∑ i, ∑ j, Z j i * (v (Sum.inr i) * v (Sum.inr j))) := by
                simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = ∑ i : Fin n, ∑ j : Fin n, Z i j * (v (Sum.inr i) * v (Sum.inr j)) := by
                rw [hswap1, ← two_mul, ← mul_assoc]; norm_num
        rw [hY_assoc, hZ_quad]
        linarith [show w.ofLp.1 * (v (Sum.inl ()) * v (Sum.inl ())) =
          w.ofLp.1 * v (Sum.inl ()) ^ 2 by ring]
      rw [fromBlocks_quadForm]
      rw [hquad_V, fromBlocks_quadForm] at hquad_pos
      linarith [mul_nonneg (show 0 ≤ y₀ + w.ofLp.1 by linarith) (sq_nonneg (v (Sum.inl ())))]

private lemma exists_separating_quadFun_of_gt_covarianceProblemOptVal {n : ℕ}
    (A Asym : Matrix (Fin n) (Fin n) ℝ) {μ σ : Fin n → ℝ}
    (hfeas : ∀ i : Fin n, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i))
    (hquad_eq : ∀ ξ : Fin n → ℝ, quadFun A 0 0 ξ = quadFun Asym 0 0 ξ)
    {γ : ℝ} (hγ : covarianceProblemOptVal n A μ σ < γ) :
    ∃ (y₀ : ℝ) (yv zv : Fin n → ℝ) (α c : ℝ), α < 0 ∧
      y₀ + (∑ i, yv i * μ i) + (∑ i, zv i * (μ i ^ 2 + σ i ^ 2)) + α * γ < c ∧
      ∀ ξ ∈ unitBox n,
        c < y₀ + (∑ i, yv i * ξ i) + (∑ i, zv i * ξ i ^ 2) + α * quadFun Asym 0 0 ξ := by
  have hne := nonempty_covarianceProblemFeasible_iff_sq.mpr hfeas
  let φ : (Fin n → ℝ) → (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) × ℝ :=
    fun ξ ↦ ((1, ξ, fun i ↦ ξ i ^ 2), quadFun Asym 0 0 ξ)
  have hφ_cont : Continuous φ :=
    (continuous_const.prodMk ((continuous_pi fun i ↦ continuous_apply i).prodMk
      (continuous_pi fun i ↦ (continuous_apply i).pow 2))).prodMk (continuous_quadFun Asym 0 0)
  let pt : (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) × ℝ := ((1, μ, fun i ↦ μ i ^ 2 + σ i ^ 2), γ)
  have hbox_meas : MeasurableSet (unitBox n) := (isCompact_unitBox n).isClosed.measurableSet
  have hpt_not_mem : pt ∉ convexHull ℝ (φ '' unitBox n) := by
    intro hmem
    rw [mem_convexHull_iff_exists_fintype] at hmem
    rcases hmem with ⟨ι, _, w, z, hw0, hw1, hzS, hsum⟩
    classical
    choose ξ hξ_box hξ_eq using fun k ↦ hzS k
    let ℙ : Measure (Fin n → ℝ) := ∑ k : ι, ENNReal.ofReal (w k) • Measure.dirac (ξ k)
    have hprob : IsProbabilityMeasure ℙ := ⟨by
      simp [ℙ, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hw0 k, hw1]⟩
    have hnull : ℙ (unitBox n)ᶜ = 0 := by
      simp [ℙ, fun k ↦ dirac_compl_eq_zero hbox_meas (hξ_box k)]
    have hint_comb : ∀ g : (Fin n → ℝ) → ℝ, ∫ x, g x ∂ℙ = ∑ k : ι, w k * g (ξ k) := fun g ↦ by
      have h_ind : ∀ s : Finset ι,
          Integrable g (∑ k ∈ s, ENNReal.ofReal (w k) • Measure.dirac (ξ k)) ∧
            ∫ x, g x ∂(∑ k ∈ s, ENNReal.ofReal (w k) • Measure.dirac (ξ k)) =
              ∑ k ∈ s, w k * g (ξ k) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have ha_int : Integrable g (ENNReal.ofReal (w a) • Measure.dirac (ξ a)) :=
            Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          refine ⟨ha_int.add_measure ih.1, ?_⟩
          rw [integral_add_measure ha_int ih.1, integral_smul_measure, integral_dirac,
            ENNReal.toReal_ofReal (hw0 a), smul_eq_mul, ih.2]
      exact (h_ind Finset.univ).2
    have hsum_proj : ∀ (proj : (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ),
        (∀ r u v, proj (r • u + v) = r * proj u + proj v) → proj 0 = 0 →
        proj pt = ∑ k : ι, w k * proj (z k) := fun proj hlin h0 ↦ by
      rw [← hsum]
      have h_ind : ∀ s : Finset ι, proj (∑ k ∈ s, w k • z k) = ∑ k ∈ s, w k * proj (z k) :=
        fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp [h0]
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin, ih]
      exact h_ind Finset.univ
    have hℙ_feas : ℙ ∈ covarianceProblemFeasible n μ σ := by
      refine ⟨hprob, hnull, fun i ↦ (hfeas i).1, fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [hint_comb]
        have h1 := hsum_proj (fun q ↦ q.1.2.1 i) (fun _ _ _ ↦ rfl) rfl
        have hz1 : ∀ k, (z k).1.2.1 i = ξ k i := fun k ↦ by rw [← hξ_eq k]
        simp_rw [hz1] at h1; exact h1.symm
      · rw [hint_comb]
        have h2 := hsum_proj (fun q ↦ q.1.2.2 i) (fun _ _ _ ↦ rfl) rfl
        have hz2 : ∀ k, (z k).1.2.2 i = ξ k i ^ 2 := fun k ↦ by rw [← hξ_eq k]
        simp_rw [hz2] at h2; exact h2.symm
    have hval_eq : ∫ x, quadFun A 0 0 x ∂ℙ = γ := by
      simp_rw [hquad_eq]; rw [hint_comb]
      have h3 := hsum_proj (fun q ↦ q.2) (fun _ _ _ ↦ rfl) rfl
      have hz3 : ∀ k, (z k).2 = quadFun Asym 0 0 (ξ k) := fun k ↦ by rw [← hξ_eq k]
      simp_rw [hz3] at h3; exact h3.symm
    have hle : ∫ x, quadFun A 0 0 x ∂ℙ ≤ covarianceProblemOptVal n A μ σ :=
      le_csSup (bddAbove_covarianceProblem_image n A μ σ) ⟨ℙ, hℙ_feas, rfl⟩
    linarith
  obtain ⟨f, c, hf_pt, hf_C⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      ((isCompact_unitBox n).image hφ_cont).convexHull.isClosed hpt_not_mem
  let y₀ : ℝ := f ((1, 0, 0), 0)
  let yv : Fin n → ℝ := fun i ↦ f ((0, Pi.single i 1, 0), 0)
  let zv : Fin n → ℝ := fun i ↦ f ((0, 0, Pi.single i 1), 0)
  let α : ℝ := f ((0, 0, 0), 1)
  have hf_eval : ∀ (a0 : ℝ) (a1 a2 : Fin n → ℝ) (r : ℝ),
      f ((a0, a1, a2), r) = y₀ * a0 + (∑ i, yv i * a1 i) + (∑ i, zv i * a2 i) + α * r := by
    intro a0 a1 a2 r
    have hsum1 : ∀ s : Finset (Fin n),
        (∑ i ∈ s, a1 i • (((0 : ℝ), Pi.single i (1 : ℝ), (0 : Fin n → ℝ)), (0 : ℝ))) =
          ((0, ∑ i ∈ s, a1 i • Pi.single i (1 : ℝ), 0), 0) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert k s hk ih => rw [Finset.sum_insert hk, ih, Finset.sum_insert hk]; ext <;> simp
    have hsum2 : ∀ s : Finset (Fin n),
        (∑ i ∈ s, a2 i • (((0 : ℝ), (0 : Fin n → ℝ), Pi.single i (1 : ℝ)), (0 : ℝ))) =
          ((0, 0, ∑ i ∈ s, a2 i • Pi.single i (1 : ℝ)), 0) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert k s hk ih => rw [Finset.sum_insert hk, ih, Finset.sum_insert hk]; ext <;> simp
    have hdecomp : ((a0, a1, a2), r) =
        a0 • (((1 : ℝ), (0 : Fin n → ℝ), (0 : Fin n → ℝ)), (0 : ℝ)) +
          (∑ i : Fin n, a1 i • (((0 : ℝ), Pi.single i (1 : ℝ), (0 : Fin n → ℝ)), (0 : ℝ))) +
          (∑ i : Fin n, a2 i • (((0 : ℝ), (0 : Fin n → ℝ), Pi.single i (1 : ℝ)), (0 : ℝ))) +
          r • (((0 : ℝ), (0 : Fin n → ℝ), (0 : Fin n → ℝ)), (1 : ℝ)) := by
      rw [hsum1 Finset.univ, hsum2 Finset.univ]
      ext <;> simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp, map_add, map_add, map_add, map_smul, map_smul, map_sum, map_sum]
    simp_rw [map_smul, smul_eq_mul, mul_comm (a1 _) _, mul_comm (a2 _) _]
    dsimp [y₀, yv, zv, α]; ring
  have hpt_ineq :
      y₀ + (∑ i, yv i * μ i) + (∑ i, zv i * (μ i ^ 2 + σ i ^ 2)) + α * γ < c := by
    have h := hf_pt; dsimp [pt] at h; rw [hf_eval] at h; linarith
  have hbox_ineq : ∀ ξ ∈ unitBox n,
      c < y₀ + (∑ i, yv i * ξ i) + (∑ i, zv i * ξ i ^ 2) + α * quadFun Asym 0 0 ξ := by
    intro ξ hξ; have h := hf_C (φ ξ) (subset_convexHull ℝ _ ⟨ξ, hξ, rfl⟩)
    dsimp [φ] at h; rw [hf_eval] at h; linarith
  obtain ⟨ℙ₀, hprob₀, hnull₀, _, hmean₀, hsec₀⟩ := hne
  have hint1 : ∀ i, Integrable (fun ξ : Fin n → ℝ ↦ ξ i) ℙ₀ := fun i ↦
    integrable_of_unitBox_null hnull₀ (continuous_apply i)
  have hint2 : ∀ i, Integrable (fun ξ : Fin n → ℝ ↦ ξ i ^ 2) ℙ₀ := fun i ↦
    integrable_of_unitBox_null hnull₀ ((continuous_apply i).pow 2)
  have hintq := integrable_of_unitBox_null hnull₀ (continuous_quadFun Asym 0 0)
  have hs1_int := integrable_finset_sum Finset.univ fun i _ ↦ (hint1 i).const_mul (yv i)
  have hs2_int := integrable_finset_sum Finset.univ fun i _ ↦ (hint2 i).const_mul (zv i)
  have h01_int : Integrable (fun ξ : Fin n → ℝ ↦ y₀ + ∑ i, yv i * ξ i) ℙ₀ :=
    ((integrable_const y₀).add hs1_int).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h012_int : Integrable (fun ξ : Fin n → ℝ ↦
      y₀ + (∑ i, yv i * ξ i) + ∑ i, zv i * ξ i ^ 2) ℙ₀ :=
    (h01_int.add hs2_int).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hle_int : ∫ _ : Fin n → ℝ, c ∂ℙ₀ ≤
      ∫ ξ, ((y₀ + (∑ i, yv i * ξ i) + (∑ i, zv i * ξ i ^ 2)) + α * quadFun Asym 0 0 ξ) ∂ℙ₀ := by
    refine integral_mono_ae (integrable_const c)
      ((h012_int.add (hintq.const_mul α)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)) ?_
    filter_upwards [ae_iff.mpr hnull₀] with ξ hξ; exact (hbox_ineq ξ hξ).le
  rw [integral_const, probReal_univ, one_smul,
    integral_add h012_int (hintq.const_mul α),
    integral_add h01_int hs2_int,
    integral_add (integrable_const y₀) hs1_int,
    integral_const, probReal_univ, one_smul,
    integral_finset_sum Finset.univ fun i _ ↦ (hint1 i).const_mul (yv i),
    integral_finset_sum Finset.univ fun i _ ↦ (hint2 i).const_mul (zv i),
    integral_const_mul] at hle_int
  have h1 : (∑ i, ∫ ξ, yv i * ξ i ∂ℙ₀) = ∑ i, yv i * μ i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, hmean₀ i]
  have h2 : (∑ i, ∫ ξ, zv i * ξ i ^ 2 ∂ℙ₀) = ∑ i, zv i * (μ i ^ 2 + σ i ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, hsec₀ i]
  rw [h1, h2] at hle_int
  have hval₀_le : ∫ ξ, quadFun Asym 0 0 ξ ∂ℙ₀ ≤ covarianceProblemOptVal n A μ σ := by
    simp_rw [← hquad_eq]
    exact le_csSup (bddAbove_covarianceProblem_image n A μ σ)
      ⟨ℙ₀, ⟨hprob₀, hnull₀, fun i ↦ (hfeas i).1, hmean₀, hsec₀⟩, rfl⟩
  exact ⟨y₀, yv, zv, α, c, by nlinarith, hpt_ineq, hbox_ineq⟩

/-- **Proposition 9 (`\label{prop:tight}`, `main1.tex:1232–1326`)**: When `0 ≤ σ_i` and
`σ_i² ≤ μ_i (1 - μ_i)` for all `i` and `-A` is submodular, `\eqref{momb}` equals
`\eqref{primal1momsdp3}` whenever `QSMBSDPTightAt n` holds. -/
theorem covarianceProblemOptVal_eq_sdpOptVal {n : ℕ} (htight : QSMBSDPTightAt n)
    (A : Matrix (Fin n) (Fin n) ℝ)
    {μ σ : Fin n → ℝ} (hfeas : ∀ i : Fin n, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i))
    (hsub : IsSubmodularMatrix (-A)) :
    covarianceProblemOptVal n A μ σ = covarianceSDPOptVal n A μ σ := by
  have hne := nonempty_covarianceProblemFeasible_iff_sq.mpr hfeas
  refine le_antisymm (covarianceProblemOptVal_le_sdpOptVal A hne) ?_
  let Asym : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (A + Aᵀ)
  have hAsym_symm : Asym.IsSymm := by ext i j; simp [Asym, Matrix.transpose_apply]; ring
  have hAsym_sub : IsSubmodularMatrix (-Asym) := fun i j hij ↦ by
    have h1 := hsub i j hij; have h2 := hsub j i (Ne.symm hij)
    simp only [Matrix.neg_apply] at h1 h2
    simp only [Asym, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul]
    linarith
  have hsym_pair : ∀ (f : Fin n → Fin n → ℝ), (∀ i j, f j i = f i j) →
      (∑ i, ∑ j, Asym i j * f i j) = ∑ i, ∑ j, A i j * f i j := fun f hf ↦ by
    have hsplit : (∑ i, ∑ j, Asym i j * f i j) =
        (∑ i, ∑ j, (1 / 2 : ℝ) * A i j * f i j) + ∑ i, ∑ j, (1 / 2 : ℝ) * A j i * f i j := by
      simp only [Asym, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hswap : (∑ i, ∑ j, (1 / 2 : ℝ) * A j i * f i j) =
        ∑ i, ∑ j, (1 / 2 : ℝ) * A i j * f i j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by rw [hf i j]
    rw [hsplit, hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hquad_eq : ∀ ξ : Fin n → ℝ, quadFun A 0 0 ξ = quadFun Asym 0 0 ξ := fun ξ ↦ by
    simp only [quadFun_apply_sum, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      mul_assoc]
    exact (hsym_pair (fun i j ↦ ξ i * ξ j) (fun _ _ ↦ mul_comm _ _)).symm
  have hfrob_eq : ∀ Smat : Matrix (Fin n) (Fin n) ℝ, Smat.IsSymm →
      frobInner A Smat = frobInner Asym Smat := fun Smat hS ↦ by
    simp only [frobInner_eq_sum]; exact (hsym_pair (fun i j ↦ Smat i j) hS.apply).symm
  set vstar : ℝ := covarianceProblemOptVal n A μ σ
  have hsdp_ne : (covarianceSDPFeasible n μ σ).Nonempty := by
    obtain ⟨ℙ₀, hℙ₀⟩ := hne; obtain ⟨S₀, hS₀, _⟩ := exists_sdp_of_feasible_measure A hℙ₀
    exact ⟨S₀, hS₀⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ csSup_le (hsdp_ne.image _) ?_
  rintro _ ⟨Smat, hS_feas, rfl⟩
  dsimp only
  obtain ⟨y₀, yv, zv, α, c, hα_neg, hpt_ineq, hbox_ineq⟩ :=
    exists_separating_quadFun_of_gt_covarianceProblemOptVal
      A Asym hfeas hquad_eq (γ := vstar + ε) (by linarith)
  let rpos : ℝ := -α
  have hrpos : 0 < rpos := neg_pos.mpr hα_neg
  let y₀' : ℝ := (y₀ - c) / rpos
  let y' : Fin n → ℝ := fun i ↦ yv i / rpos
  let z' : Fin n → ℝ := fun i ↦ zv i / rpos
  let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal z' - Asym
  have hY_symm : Y.IsSymm := by
    ext i j; simp only [Y, Matrix.transpose_apply, Matrix.sub_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, hAsym_symm.apply i j]
  have hY_sub : IsSubmodularMatrix Y := fun i j hij ↦ by
    simp only [Y, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, zero_sub]
    exact hAsym_sub i j hij
  have hY_nn : ∀ ξ ∈ unitBox n, 0 ≤ quadFun Y y' y₀' ξ := by
    intro ξ hξ; have hb := hbox_ineq ξ hξ
    have hq_exp : quadFun Y y' y₀' ξ =
        (y₀ - c + (∑ i, yv i * ξ i) + (∑ i, zv i * ξ i ^ 2) + α * quadFun Asym 0 0 ξ) / rpos := by
      simp only [quadFun_apply_sum, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        Y, y₀', y', z', rpos, Matrix.sub_apply, Matrix.diagonal_apply]
      have hdiag : (∑ i, ∑ j, (if i = j then zv i / (-α) else 0) * ξ i * ξ j) =
          (∑ i, zv i * ξ i ^ 2) / (-α) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have heq : (∑ j, (if i = j then zv i / (-α) else 0) * ξ i * ξ j) =
            ∑ j, if j = i then zv i * ξ i ^ 2 / (-α) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            by_cases hij : j = i
            · subst hij; simp; ring
            · simp [hij, Ne.symm hij]
        rw [heq, Finset.sum_ite_eq']; simp
      have hy : (∑ i, yv i / (-α) * ξ i) = (∑ i, yv i * ξ i) / (-α) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hα_ne : α ≠ 0 := hα_neg.ne
      simp only [sub_mul, Finset.sum_sub_distrib, hdiag, hy]; field_simp; ring
    rw [hq_exp]; exact div_nonneg (by linarith) hrpos.le
  obtain ⟨Z, hZ_nn, hB_psd⟩ :=
    exists_sdp_dual_certificate_of_quadFun_nonneg htight hY_symm hY_sub y' y₀' hY_nn
  let B : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ := Matrix.fromBlocks
    (Matrix.of fun _ _ : Unit ↦ y₀')
    (Matrix.replicateRow Unit fun j ↦ (y' j - ∑ i, Z i j) / 2)
    (Matrix.replicateCol Unit fun i ↦ (y' i - ∑ j, Z j i) / 2)
    (Y + (1 / 2 : ℝ) • (Z + Zᵀ))
  have htr_nn : 0 ≤ Matrix.trace (B * borderedMatrix μ Smat) :=
    hB_psd.trace_mul_nonneg hS_feas.2.2.2
  have htr_calc : Matrix.trace (B * borderedMatrix μ Smat) =
      y₀' + (∑ i, y' i * μ i) + (∑ i, z' i * (μ i ^ 2 + σ i ^ 2)) - frobInner Asym Smat +
        ∑ i, ∑ j, Z i j * (Smat i j - μ j) := by
    rw [fromBlocks_trace_mul_bordered]
    simp only [Y, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul, frobInner_eq_sum, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hdiag_sum : (∑ i : Fin n, ∑ j : Fin n,
        (if i = j then z' i else 0) * Smat j i) = ∑ i : Fin n, z' i * (μ i ^ 2 + σ i ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq : (∑ j : Fin n, (if i = j then z' i else 0) * Smat j i) =
          ∑ j : Fin n, if j = i then z' i * Smat i i else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          by_cases hij : j = i
          · subst hij; simp
          · simp [hij, Ne.symm hij]
      rw [heq, Finset.sum_ite_eq']; simp [hS_feas.2.1 i]
    have hAsym_sum : (∑ i : Fin n, ∑ j : Fin n, Asym i j * Smat j i) =
        ∑ i : Fin n, ∑ j : Fin n, Asym i j * Smat i j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hS_feas.1.apply j i]
    have hZ_sum : (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (Z i j + Z j i) * Smat j i) =
        ∑ i : Fin n, ∑ j : Fin n, Z i j * Smat i j := by
      have hswap : (∑ i : Fin n, ∑ j : Fin n, Z j i * Smat j i) =
          ∑ i : Fin n, ∑ j : Fin n, Z i j * Smat i j := by rw [Finset.sum_comm]
      have hsym_s : (∑ i : Fin n, ∑ j : Fin n, Z i j * Smat j i) =
          ∑ i : Fin n, ∑ j : Fin n, Z i j * Smat i j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hS_feas.1.apply j i]
      have hexp : (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (Z i j + Z j i) * Smat j i) =
          (1 / 2 : ℝ) * ((∑ i, ∑ j, Z i j * Smat j i) + (∑ i, ∑ j, Z j i * Smat j i)) := by
        simp only [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, hswap, hsym_s]; ring
    have hZ_lin : 2 * (∑ j : Fin n, (y' j - ∑ i, Z i j) / 2 * μ j) =
        (∑ i : Fin n, y' i * μ i) - ∑ i : Fin n, ∑ j : Fin n, Z i j * μ j := by
      rw [Finset.mul_sum]
      have heq : (∑ j : Fin n, 2 * ((y' j - ∑ i, Z i j) / 2 * μ j)) =
          (∑ j : Fin n, y' j * μ j) - ∑ j : Fin n, ∑ i : Fin n, Z i j * μ j := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmul : 2 * ((y' j - ∑ i, Z i j) / 2 * μ j) = (y' j - ∑ i, Z i j) * μ j := by ring
        rw [hmul, sub_mul, Finset.sum_mul]
      rw [heq]; congr 1; rw [Finset.sum_comm]
    rw [hdiag_sum, hAsym_sum, hZ_sum, hZ_lin]
    linarith [show (∑ i : Fin n, ∑ j : Fin n, Z i j * (Smat i j - μ j)) =
      (∑ i : Fin n, ∑ j : Fin n, Z i j * Smat i j) - ∑ i : Fin n, ∑ j : Fin n, Z i j * μ j by
        simp only [mul_sub, Finset.sum_sub_distrib]]
  have hZ_rlt : ∑ i : Fin n, ∑ j : Fin n, Z i j * (Smat i j - μ j) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hZ_nn i j) (sub_nonpos.mpr (hS_feas.2.2.1 i j))
  have hobj_lt : y₀' + (∑ i, y' i * μ i) + (∑ i, z' i * (μ i ^ 2 + σ i ^ 2)) < vstar + ε := by
    have heq : y₀' + (∑ i, y' i * μ i) + (∑ i, z' i * (μ i ^ 2 + σ i ^ 2)) =
        (y₀ - c + (∑ i, yv i * μ i) + (∑ i, zv i * (μ i ^ 2 + σ i ^ 2))) / rpos := by
      dsimp [y₀', y', z']
      have hy : (∑ i, yv i / rpos * μ i) = (∑ i, yv i * μ i) / rpos := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hz : (∑ i, zv i / rpos * (μ i ^ 2 + σ i ^ 2)) =
          (∑ i, zv i * (μ i ^ 2 + σ i ^ 2)) / rpos := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hy, hz]; ring
    rw [heq, div_lt_iff₀ hrpos]; dsimp [rpos]; nlinarith
  rw [hfrob_eq Smat hS_feas.1]; linarith

/-- **Proposition 9 (`\label{prop:tight}`, `n ≤ 3`, `main1.tex:1232–1326`)**: Unconditional
SDP exactness `v* = v*_SDP` for `n ≤ 3` via Theorem 1. -/
theorem covarianceProblemOptVal_eq_sdpOptVal_of_le_three {n : ℕ} (hn : n ≤ 3)
    (A : Matrix (Fin n) (Fin n) ℝ) {μ σ : Fin n → ℝ}
    (hfeas : ∀ i : Fin n, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i))
    (hsub : IsSubmodularMatrix (-A)) :
    covarianceProblemOptVal n A μ σ = covarianceSDPOptVal n A μ σ :=
  covarianceProblemOptVal_eq_sdpOptVal (qsmb_sdp_tight_of_le_three hn) A hfeas hsub

end SDPRelaxation

section BivariateClosedForm

/-- Cauchy–Schwarz upper bound `𝔼_ℙ[ξ₀ ξ₁] ≤ μ₀ μ₁ + σ₀ σ₁` for bivariate feasible measures
(`Eq. \ref{cauchy1}`, Proposition 10 `\label{n=2}`). -/
theorem expected_prod_le_cauchy_schwarz {μ σ : Fin 2 → ℝ} {ℙ : Measure (Fin 2 → ℝ)}
    (hℙ : ℙ ∈ covarianceProblemFeasible 2 μ σ) :
    ∫ ξ, ξ 0 * ξ 1 ∂ℙ ≤ μ 0 * μ 1 + σ 0 * σ 1 := by
  rcases hℙ with ⟨hprob, hnull, hσ, hmean, hsec⟩
  have hint0 : Integrable (fun ξ : Fin 2 → ℝ ↦ ξ 0) ℙ :=
    integrable_of_unitBox_null hnull (continuous_apply 0)
  have hint1 : Integrable (fun ξ : Fin 2 → ℝ ↦ ξ 1) ℙ :=
    integrable_of_unitBox_null hnull (continuous_apply 1)
  have hint00 : Integrable (fun ξ : Fin 2 → ℝ ↦ ξ 0 ^ 2) ℙ :=
    integrable_of_unitBox_null hnull ((continuous_apply 0).pow 2)
  have hint11 : Integrable (fun ξ : Fin 2 → ℝ ↦ ξ 1 ^ 2) ℙ :=
    integrable_of_unitBox_null hnull ((continuous_apply 1).pow 2)
  have hint01 : Integrable (fun ξ : Fin 2 → ℝ ↦ ξ 0 * ξ 1) ℙ :=
    integrable_of_unitBox_null hnull ((continuous_apply 0).mul (continuous_apply 1))
  set c : ℝ := ∫ ξ, ξ 0 * ξ 1 ∂ℙ
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * σ 0 ^ 2 - 2 * t * (c - μ 0 * μ 1) + σ 1 ^ 2 := by
    intro t
    have hnn : (0 : ℝ) ≤ ∫ ξ, (t * (ξ 0 - μ 0) - (ξ 1 - μ 1)) ^ 2 ∂ℙ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ ξ : Fin 2 → ℝ, (t * (ξ 0 - μ 0) - (ξ 1 - μ 1)) ^ 2 =
        (t ^ 2 * ξ 0 ^ 2 + (-2 * t) * (ξ 0 * ξ 1) + ξ 1 ^ 2 +
          (-2 * t ^ 2 * μ 0 + 2 * t * μ 1) * ξ 0 + (2 * t * μ 0 - 2 * μ 1) * ξ 1) +
          (t * μ 0 - μ 1) ^ 2 := fun _ ↦ by ring
    have hi12 : Integrable (fun ξ : Fin 2 → ℝ ↦
        t ^ 2 * ξ 0 ^ 2 + (-2 * t) * (ξ 0 * ξ 1)) ℙ :=
      (hint00.const_mul _).add (hint01.const_mul _)
    have hi123 : Integrable (fun ξ : Fin 2 → ℝ ↦
        t ^ 2 * ξ 0 ^ 2 + (-2 * t) * (ξ 0 * ξ 1) + ξ 1 ^ 2) ℙ :=
      hi12.add hint11
    have hi1234 : Integrable (fun ξ : Fin 2 → ℝ ↦
        t ^ 2 * ξ 0 ^ 2 + (-2 * t) * (ξ 0 * ξ 1) + ξ 1 ^ 2 +
          (-2 * t ^ 2 * μ 0 + 2 * t * μ 1) * ξ 0) ℙ :=
      hi123.add (hint0.const_mul _)
    have hi12345 : Integrable (fun ξ : Fin 2 → ℝ ↦
        t ^ 2 * ξ 0 ^ 2 + (-2 * t) * (ξ 0 * ξ 1) + ξ 1 ^ 2 +
          (-2 * t ^ 2 * μ 0 + 2 * t * μ 1) * ξ 0 + (2 * t * μ 0 - 2 * μ 1) * ξ 1) ℙ :=
      hi1234.add (hint1.const_mul _)
    simp_rw [hexp] at hnn
    rw [integral_add hi12345 (integrable_const _), integral_add hi1234 (hint1.const_mul _),
      integral_add hi123 (hint0.const_mul _), integral_add hi12 hint11,
      integral_add (hint00.const_mul _) (hint01.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul, hsec 0, hsec 1, hmean 0, hmean 1] at hnn
    linarith
  have hzero_case : ∀ {s0 s1 : ℝ}, s0 = 0 →
      (∀ t : ℝ, 0 ≤ t ^ 2 * s0 ^ 2 - 2 * t * (c - μ 0 * μ 1) + s1 ^ 2) → c = μ 0 * μ 1 := by
    intro s0 s1 hs0 hq; by_contra hne
    have h := hq ((s1 ^ 2 + 1) / (2 * (c - μ 0 * μ 1)))
    rw [hs0] at h
    have hden : 2 * (c - μ 0 * μ 1) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne)
    have hmul : 2 * ((s1 ^ 2 + 1) / (2 * (c - μ 0 * μ 1))) * (c - μ 0 * μ 1) = s1 ^ 2 + 1 := by
      field_simp
    linarith
  rcases eq_or_lt_of_le (hσ 0) with h0 | hσ0_pos
  · rw [hzero_case h0.symm hquad, ← h0]; simp
  · rcases eq_or_lt_of_le (hσ 1) with h1 | hσ1_pos
    · have hquad' : ∀ t : ℝ, 0 ≤ t ^ 2 * σ 1 ^ 2 - 2 * t * (c - μ 0 * μ 1) + σ 0 ^ 2 := by
        intro t; by_cases ht : t = 0
        · subst ht; simp [sq_nonneg]
        · have hm := mul_nonneg (sq_nonneg t) (hquad t⁻¹)
          have heq : t ^ 2 * (t⁻¹ ^ 2 * σ 0 ^ 2 - 2 * t⁻¹ * (c - μ 0 * μ 1) + σ 1 ^ 2) =
              t ^ 2 * σ 1 ^ 2 - 2 * t * (c - μ 0 * μ 1) + σ 0 ^ 2 := by field_simp; ring
          linarith
      rw [hzero_case h1.symm hquad', ← h1]; simp
    · have h := hquad (σ 1 / σ 0)
      have hm1 : (σ 1 / σ 0) ^ 2 * σ 0 ^ 2 = σ 1 ^ 2 := by field_simp
      have hm2 : 2 * (σ 1 / σ 0) * (c - μ 0 * μ 1) = 2 * σ 1 * (c - μ 0 * μ 1) / σ 0 := by ring
      rw [hm1, hm2] at h
      have hdiv_le : 2 * σ 1 * (c - μ 0 * μ 1) / σ 0 ≤ 2 * σ 1 ^ 2 := by linarith
      have hdiv : σ 1 * (c - μ 0 * μ 1) ≤ σ 1 * (σ 0 * σ 1) := by
        have h' := (div_le_iff₀ hσ0_pos).mp hdiv_le
        linarith [show σ 1 ^ 2 * σ 0 = σ 1 * (σ 0 * σ 1) by ring]
      linarith [le_of_mul_le_mul_left hdiv hσ1_pos]

/-- Bivariate bound `𝔼_ℙ[ξ₀ ξ₁] ≤ min(μ₀, μ₁, μ₀ μ₁ + σ₀ σ₁)` (`Eq. \ref{cauchy1}`, Prop. 10). -/
theorem expected_prod_le_min_bounds {μ σ : Fin 2 → ℝ} {ℙ : Measure (Fin 2 → ℝ)}
    (hℙ : ℙ ∈ covarianceProblemFeasible 2 μ σ) :
    ∫ ξ, ξ 0 * ξ 1 ∂ℙ ≤ min (μ 0) (min (μ 1) (μ 0 * μ 1 + σ 0 * σ 1)) := by
  rcases hℙ with ⟨hprob, hnull, hσ, hmean, hsec⟩
  have hint0 := integrable_of_unitBox_null hnull (continuous_apply 0)
  have hint1 := integrable_of_unitBox_null hnull (continuous_apply 1)
  have hint01 := integrable_of_unitBox_null hnull ((continuous_apply 0).mul (continuous_apply 1))
  refine le_min ?_ (le_min ?_ (expected_prod_le_cauchy_schwarz ⟨hprob, hnull, hσ, hmean, hsec⟩))
  · rw [← hmean 0]; refine integral_mono_ae hint01 hint0 ?_
    filter_upwards [ae_iff.mpr hnull] with ξ hξ
    have h0 := (mem_unitBox_iff.mp hξ) 0; have h1 := (mem_unitBox_iff.mp hξ) 1; nlinarith
  · rw [← hmean 1]; refine integral_mono_ae hint01 hint1 ?_
    filter_upwards [ae_iff.mpr hnull] with ξ hξ
    have h0 := (mem_unitBox_iff.mp hξ) 0; have h1 := (mem_unitBox_iff.mp hξ) 1; nlinarith

private lemma bivariate_case2_left_attainment {μ σ : Fin 2 → ℝ}
    (hσ0 : 0 < σ 0) (hvar0 : σ 0 ^ 2 ≤ μ 0 * (1 - μ 0))
    (hσ1 : 0 < σ 1) (hvar1 : σ 1 ^ 2 ≤ μ 1 * (1 - μ 1))
    (hgap : μ 0 ^ 2 / (μ 0 ^ 2 + σ 0 ^ 2) < σ 1 ^ 2 / ((1 - μ 1) ^ 2 + σ 1 ^ 2)) :
    ∃ ℙ ∈ covarianceProblemFeasible 2 μ σ,
      ∫ ξ, ξ 0 * ξ 1 ∂ℙ = min (μ 0) (min (μ 1) (μ 0 * μ 1 + σ 0 * σ 1)) := by
  have hμ0_pos : 0 < μ 0 := by nlinarith [sq_pos_of_pos hσ0]
  have hμ0_lt1 : 0 < 1 - μ 0 := by nlinarith [sq_pos_of_pos hσ0]
  have hμ1_pos : 0 < μ 1 := by nlinarith [sq_pos_of_pos hσ1]
  have hμ1_lt1 : 0 < 1 - μ 1 := by nlinarith [sq_pos_of_pos hσ1]
  let d0 : ℝ := μ 0 ^ 2 + σ 0 ^ 2; let d1 : ℝ := (1 - μ 1) ^ 2 + σ 1 ^ 2
  have hd0 : 0 < d0 := by positivity
  have hd1 : 0 < d1 := by positivity
  let p_hi0 : ℝ := μ 0 ^ 2 / d0; let p_lo1 : ℝ := σ 1 ^ 2 / d1
  let w1 : ℝ := 1 - p_lo1; let w2 : ℝ := p_lo1 - p_hi0; let w3 : ℝ := p_hi0
  have hw1_eq : w1 = (1 - μ 1) ^ 2 / d1 := by dsimp [w1, p_lo1, d1]; field_simp; ring
  have hw1_pos : 0 < w1 := by rw [hw1_eq]; exact div_pos (sq_pos_of_pos hμ1_lt1) hd1
  have hw2_pos : 0 < w2 := sub_pos.mpr hgap
  have hw3_pos : 0 < w3 := div_pos (sq_pos_of_pos hμ0_pos) hd0
  let y1 : ℝ := (μ 1 - μ 1 ^ 2 - σ 1 ^ 2) / (1 - μ 1); let x3 : ℝ := μ 0 + σ 0 ^ 2 / μ 0
  have hy1_mem : y1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hμ1_lt1.le, (div_le_one hμ1_lt1).mpr
      (by nlinarith [sq_pos_of_pos hσ1, sq_nonneg (1 - μ 1)])⟩
  have hx3_mem : x3 ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by dsimp [x3]; positivity, ?_⟩
    have hx3_eq : x3 = d0 / μ 0 := by dsimp [x3, d0]; field_simp
    rw [hx3_eq, div_le_one hμ0_pos]; dsimp [d0]; linarith
  let pt1 : Fin 2 → ℝ := ![0, y1]; let pt2 : Fin 2 → ℝ := ![0, 1]; let pt3 : Fin 2 → ℝ := ![x3, 1]
  have hbox_meas : MeasurableSet (unitBox 2) := (isCompact_unitBox 2).isClosed.measurableSet
  have hpt1_box : pt1 ∈ unitBox 2 :=
    mem_unitBox_iff.mpr fun i ↦ by fin_cases i <;> simp [pt1, hy1_mem.1, hy1_mem.2]
  have hpt2_box : pt2 ∈ unitBox 2 := mem_unitBox_iff.mpr fun i ↦ by fin_cases i <;> simp [pt2]
  have hpt3_box : pt3 ∈ unitBox 2 :=
    mem_unitBox_iff.mpr fun i ↦ by fin_cases i <;> simp [pt3, hx3_mem.1, hx3_mem.2]
  let ℙ : Measure (Fin 2 → ℝ) :=
    ENNReal.ofReal w1 • Measure.dirac pt1 +
      ENNReal.ofReal w2 • Measure.dirac pt2 + ENNReal.ofReal w3 • Measure.dirac pt3
  have hw3_x3 : w3 * x3 = μ 0 := by dsimp [w3, p_hi0, d0, x3]; field_simp
  have hw23 : w2 + w3 = p_lo1 := by dsimp [w2, w3]; ring
  refine ⟨ℙ, ⟨⟨?_⟩, ?_, fun i ↦ by fin_cases i <;> simp [hσ0.le, hσ1.le],
    fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · simp only [ℙ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hw1_pos.le hw2_pos.le,
      ← ENNReal.ofReal_add (add_pos hw1_pos hw2_pos).le hw3_pos.le,
      show w1 + w2 + w3 = 1 by dsimp [w1, w2, w3]; ring, ENNReal.ofReal_one]
  · simp only [ℙ, add_apply, smul_apply, smul_eq_mul, dirac_compl_eq_zero hbox_meas hpt1_box,
      dirac_compl_eq_zero hbox_meas hpt2_box, dirac_compl_eq_zero hbox_meas hpt3_box,
      mul_zero, add_zero]
  · fin_cases i
    · rw [integral_threePoint hw1_pos.le hw2_pos.le hw3_pos.le]; simp [pt1, pt2, pt3, hw3_x3]
    · rw [integral_threePoint hw1_pos.le hw2_pos.le hw3_pos.le]
      change w1 * y1 + w2 * 1 + w3 * 1 = μ 1
      rw [show w1 * y1 + w2 * 1 + w3 * 1 = w1 * y1 + (w2 + w3) by ring, hw23, hw1_eq]
      dsimp [y1, p_lo1, d1]; field_simp; ring
  · fin_cases i
    · rw [integral_threePoint hw1_pos.le hw2_pos.le hw3_pos.le]
      change w1 * 0 ^ 2 + w2 * 0 ^ 2 + w3 * x3 ^ 2 = μ 0 ^ 2 + σ 0 ^ 2
      rw [show w1 * 0 ^ 2 + w2 * 0 ^ 2 + w3 * x3 ^ 2 = (w3 * x3) * x3 by ring, hw3_x3]
      dsimp [x3]; field_simp
    · rw [integral_threePoint hw1_pos.le hw2_pos.le hw3_pos.le]
      change w1 * y1 ^ 2 + w2 * 1 ^ 2 + w3 * 1 ^ 2 = μ 1 ^ 2 + σ 1 ^ 2
      rw [show w1 * y1 ^ 2 + w2 * 1 ^ 2 + w3 * 1 ^ 2 = w1 * y1 ^ 2 + (w2 + w3) by ring,
        hw23, hw1_eq]
      dsimp [y1, p_lo1, d1]; field_simp; ring
  · rw [integral_threePoint hw1_pos.le hw2_pos.le hw3_pos.le]
    have hgap_mul : μ 0 ^ 2 * d1 < σ 1 ^ 2 * d0 := (div_lt_div_iff₀ hd0 hd1).mp hgap
    have hlt1 : μ 0 < μ 0 * μ 1 + σ 0 * σ 1 := by
      have hsq : (μ 0 * (1 - μ 1)) ^ 2 < (σ 0 * σ 1) ^ 2 := by dsimp [d0, d1] at hgap_mul; nlinarith
      nlinarith [mul_nonneg hμ0_pos.le hμ1_lt1.le, mul_nonneg hσ0.le hσ1.le]
    have hlt2 : μ 0 < μ 1 := by
      have h1 := mul_le_mul hvar0 hvar1 (sq_nonneg _) (mul_nonneg hμ0_pos.le hμ0_lt1.le)
      have h2 : μ 0 ^ 2 * (1 - μ 1) ^ 2 < σ 0 ^ 2 * σ 1 ^ 2 := by
        dsimp [d0, d1] at hgap_mul; nlinarith
      nlinarith [sq_nonneg (μ 1 - μ 0)]
    have hev : w1 * (pt1 0 * pt1 1) + w2 * (pt2 0 * pt2 1) + w3 * (pt3 0 * pt3 1) = μ 0 := by
      simp [pt1, pt2, pt3, hw3_x3]
    rw [hev, min_eq_left (le_min hlt2.le hlt1.le)]

private lemma prod_add_std_le_of_p_le {μa σa μb σb : ℝ}
    (hμa : 0 < μa) (hμb : 0 < 1 - μb) (hσa : 0 < σa) (hσb : 0 < σb)
    (hp : σb ^ 2 / ((1 - μb) ^ 2 + σb ^ 2) ≤ μa ^ 2 / (μa ^ 2 + σa ^ 2)) :
    μa * μb + σa * σb ≤ μa := by
  have hmul := (div_le_div_iff₀ (by positivity) (by positivity)).mp hp
  nlinarith [mul_nonneg hμa.le hμb.le, mul_nonneg hσa.le hσb.le]

private lemma exists_bivariate_extremal_measure {μ σ : Fin 2 → ℝ}
    (h0 : 0 ≤ σ 0 ∧ σ 0 ^ 2 ≤ μ 0 * (1 - μ 0))
    (h1 : 0 ≤ σ 1 ∧ σ 1 ^ 2 ≤ μ 1 * (1 - μ 1)) :
    ∃ ℙ ∈ covarianceProblemFeasible 2 μ σ,
      ∫ ξ, ξ 0 * ξ 1 ∂ℙ = min (μ 0) (min (μ 1) (μ 0 * μ 1 + σ 0 * σ 1)) := by
  have hμ0_nn : 0 ≤ μ 0 := by nlinarith [sq_nonneg (σ 0)]
  have hμ0_le1 : μ 0 ≤ 1 := by nlinarith [sq_nonneg (σ 0)]
  have hμ1_nn : 0 ≤ μ 1 := by nlinarith [sq_nonneg (σ 1)]
  have hμ1_le1 : μ 1 ≤ 1 := by nlinarith [sq_nonneg (σ 1)]
  by_cases hzero : σ 0 = 0 ∨ σ 1 = 0
  · have hcond : ∀ i : Fin 2, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i) := fun i ↦ by
      fin_cases i <;> assumption
    choose ν hν_prob hν_null hν_mean hν_sec using
      fun i ↦ oneDim_twoPoint_exists (hcond i).1 (hcond i).2
    refine ⟨Measure.pi ν,
      pi_mem_covarianceProblemFeasible (fun i ↦ (hcond i).1) hν_null hν_mean hν_sec, ?_⟩
    have hprod : ∫ ξ, ξ 0 * ξ 1 ∂(Measure.pi ν) = μ 0 * μ 1 := by
      simpa [Fin.prod_univ_two, hν_mean 0, hν_mean 1] using
        integral_fintype_prod_eq_prod (fun (_ : Fin 2) (t : ℝ) ↦ t) (μ := ν)
    have hσ_prod : σ 0 * σ 1 = 0 := by rcases hzero with h | h <;> simp [h]
    rw [hprod, hσ_prod, add_zero, min_eq_right (mul_le_of_le_one_left hμ1_nn hμ0_le1),
      min_eq_right (mul_le_of_le_one_right hμ0_nn hμ1_le1)]
  · push Not at hzero
    have hσ0_pos : 0 < σ 0 := lt_of_le_of_ne h0.1 (Ne.symm hzero.1)
    have hσ1_pos : 0 < σ 1 := lt_of_le_of_ne h1.1 (Ne.symm hzero.2)
    have hμ0_pos : 0 < μ 0 := by nlinarith [sq_pos_of_pos hσ0_pos]
    have hμ0_lt1 : 0 < 1 - μ 0 := by nlinarith [sq_pos_of_pos hσ0_pos]
    have hμ1_pos : 0 < μ 1 := by nlinarith [sq_pos_of_pos hσ1_pos]
    have hμ1_lt1 : 0 < 1 - μ 1 := by nlinarith [sq_pos_of_pos hσ1_pos]
    set p_lo0 : ℝ := σ 0 ^ 2 / ((1 - μ 0) ^ 2 + σ 0 ^ 2)
    set p_hi0 : ℝ := μ 0 ^ 2 / (μ 0 ^ 2 + σ 0 ^ 2)
    set p_lo1 : ℝ := σ 1 ^ 2 / ((1 - μ 1) ^ 2 + σ 1 ^ 2)
    set p_hi1 : ℝ := μ 1 ^ 2 / (μ 1 ^ 2 + σ 1 ^ 2)
    have hbox_meas : MeasurableSet (unitBox 2) := (isCompact_unitBox 2).isClosed.measurableSet
    by_cases hoverlap : max p_lo0 p_lo1 ≤ min p_hi0 p_hi1
    · set p : ℝ := max p_lo0 p_lo1
      obtain ⟨hp_pos, hp_lt1, ha0, hb0, hm0, hs0⟩ := twoPoint_marginals_props hσ0_pos h0.2
        (show p_lo0 ≤ p from le_max_left _ _) (le_trans hoverlap (min_le_left _ _))
      obtain ⟨_, _, ha1, hb1, hm1, hs1⟩ := twoPoint_marginals_props hσ1_pos h1.2
        (show p_lo1 ≤ p from le_max_right _ _) (le_trans hoverlap (min_le_right _ _))
      have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
      let a : Fin 2 → ℝ :=
        ![μ 0 - σ 0 * Real.sqrt (p / (1 - p)), μ 1 - σ 1 * Real.sqrt (p / (1 - p))]
      let b : Fin 2 → ℝ :=
        ![μ 0 + σ 0 * Real.sqrt ((1 - p) / p), μ 1 + σ 1 * Real.sqrt ((1 - p) / p)]
      have ha_box : a ∈ unitBox 2 :=
        mem_unitBox_iff.mpr fun i ↦ by fin_cases i <;> [exact ha0; exact ha1]
      have hb_box : b ∈ unitBox 2 :=
        mem_unitBox_iff.mpr fun i ↦ by fin_cases i <;> [exact hb0; exact hb1]
      have hsq_prod : (1 - p) * (Real.sqrt (p / (1 - p)) * Real.sqrt (p / (1 - p))) +
          p * (Real.sqrt ((1 - p) / p) * Real.sqrt ((1 - p) / p)) = 1 := by
        rw [← sq, Real.sq_sqrt (div_nonneg hp_pos.le hp1_pos.le),
          ← sq, Real.sq_sqrt (div_nonneg hp1_pos.le hp_pos.le),
          mul_div_cancel₀ p hp1_pos.ne', mul_div_cancel₀ (1 - p) hp_pos.ne']; ring
      refine ⟨ENNReal.ofReal (1 - p) • Measure.dirac a + ENNReal.ofReal p • Measure.dirac b,
        ⟨isProb_twoPoint hp1_pos.le hp_pos.le (sub_add_cancel 1 p) a b,
          compl_twoPoint_eq_zero hbox_meas _ _ ha_box hb_box,
          fun i ↦ by fin_cases i <;> simp [h0.1, h1.1],
          fun i ↦ by rw [integral_twoPoint hp1_pos.le hp_pos.le]; fin_cases i <;> assumption,
          fun i ↦ by rw [integral_twoPoint hp1_pos.le hp_pos.le]; fin_cases i <;> assumption⟩, ?_⟩
      rw [integral_twoPoint hp1_pos.le hp_pos.le]
      simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcalc : (1 - p) * ((μ 0 - σ 0 * Real.sqrt (p / (1 - p))) *
          (μ 1 - σ 1 * Real.sqrt (p / (1 - p)))) +
          p * ((μ 0 + σ 0 * Real.sqrt ((1 - p) / p)) *
          (μ 1 + σ 1 * Real.sqrt ((1 - p) / p))) =
          ((1 - p) + p) * (μ 0 * μ 1) +
            (μ 0 * σ 1 + μ 1 * σ 0) *
              (p * Real.sqrt ((1 - p) / p) - (1 - p) * Real.sqrt (p / (1 - p))) +
            σ 0 * σ 1 * ((1 - p) * (Real.sqrt (p / (1 - p)) * Real.sqrt (p / (1 - p))) +
              p * (Real.sqrt ((1 - p) / p) * Real.sqrt ((1 - p) / p))) := by ring
      rw [hcalc, sqrt_ratio_balance hp_pos hp1_pos, hsq_prod]
      have hle0 := prod_add_std_le_of_p_le hμ0_pos hμ1_lt1 hσ0_pos hσ1_pos
        (le_trans (le_max_right p_lo0 p_lo1) (le_trans hoverlap (min_le_left p_hi0 p_hi1)))
      have hle1 : μ 0 * μ 1 + σ 0 * σ 1 ≤ μ 1 := by
        have h := prod_add_std_le_of_p_le hμ1_pos hμ0_lt1 hσ1_pos hσ0_pos
          (le_trans (le_max_left p_lo0 p_lo1) (le_trans hoverlap (min_le_right p_hi0 p_hi1)))
        linarith [mul_comm (μ 1) (μ 0), mul_comm (σ 1) (σ 0)]
      have hval_simp : ((1 - p) + p) * (μ 0 * μ 1) + (μ 0 * σ 1 + μ 1 * σ 0) *
          (p * Real.sqrt ((1 - p) / p) - p * Real.sqrt ((1 - p) / p)) + σ 0 * σ 1 * 1 =
          μ 0 * μ 1 + σ 0 * σ 1 := by ring
      rw [hval_simp, min_eq_right hle1, min_eq_right hle0]
    · push Not at hoverlap
      have hcases : p_hi0 < p_lo1 ∨ p_hi1 < p_lo0 := by
        rcases lt_or_ge p_hi0 p_lo1 with hlt | hge
        · exact Or.inl hlt
        · refine Or.inr ?_; by_contra hnot; push Not at hnot
          exact not_lt_of_ge (max_le (le_min (p_lo_le_p_hi h0.2) hnot)
            (le_min hge (p_lo_le_p_hi h1.2))) hoverlap
      rcases hcases with hleft | hright
      · exact bivariate_case2_left_attainment hσ0_pos h0.2 hσ1_pos h1.2 hleft
      · let μ' : Fin 2 → ℝ := ![μ 1, μ 0]; let σ' : Fin 2 → ℝ := ![σ 1, σ 0]
        obtain ⟨ℙ', ⟨hprob', hnull', _, hmean', hsec'⟩, hval'⟩ :=
          bivariate_case2_left_attainment (μ := μ') (σ := σ') hσ1_pos h1.2 hσ0_pos h0.2 hright
        let sw : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 1, x 0]
        have hsw_meas : Measurable sw := by fun_prop
        have hℙ_null : (ℙ'.map sw) (unitBox 2)ᶜ = 0 := by
          rw [Measure.map_apply hsw_meas hbox_meas.compl]
          refine measure_mono_null (fun x hx ↦ ?_) hnull'
          simp only [Set.mem_preimage, Set.mem_compl_iff, mem_unitBox_iff, not_forall] at hx ⊢
          rcases hx with ⟨i, hi⟩; fin_cases i <;> [exact ⟨1, hi⟩; exact ⟨0, hi⟩]
        refine ⟨ℙ'.map sw, ⟨⟨by rw [Measure.map_apply hsw_meas MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩, hℙ_null,
          fun i ↦ by fin_cases i <;> simp [h0.1, h1.1], fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
        · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
          · rw [integral_map hsw_meas.aemeasurable
              (f := fun x : Fin 2 → ℝ ↦ x 0) (continuous_apply 0).aestronglyMeasurable]
            simpa [sw, μ'] using hmean' 1
          · rw [integral_map hsw_meas.aemeasurable
              (f := fun x : Fin 2 → ℝ ↦ x 1) (continuous_apply 1).aestronglyMeasurable]
            simpa [sw, μ'] using hmean' 0
        · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
          · rw [integral_map hsw_meas.aemeasurable
              (f := fun x : Fin 2 → ℝ ↦ x 0 ^ 2) ((continuous_apply 0).pow 2).aestronglyMeasurable]
            simpa [sw, μ', σ'] using hsec' 1
          · rw [integral_map hsw_meas.aemeasurable
              (f := fun x : Fin 2 → ℝ ↦ x 1 ^ 2) ((continuous_apply 1).pow 2).aestronglyMeasurable]
            simpa [sw, μ', σ'] using hsec' 0
        · rw [integral_map hsw_meas.aemeasurable
            (f := fun x : Fin 2 → ℝ ↦ x 0 * x 1)
            ((continuous_apply 0).mul (continuous_apply 1)).aestronglyMeasurable]
          have hcomm : (fun x : Fin 2 → ℝ ↦ sw x 0 * sw x 1) = fun x ↦ x 0 * x 1 :=
            funext fun x ↦ mul_comm (x 1) (x 0)
          rw [hcomm, hval']
          simp only [μ', σ', Matrix.cons_val_zero, Matrix.cons_val_one,
            mul_comm (μ 1) (μ 0), mul_comm (σ 1) (σ 0)]
          exact min_left_comm (μ 1) (μ 0) (μ 0 * μ 1 + σ 0 * σ 1)

/-- **Proposition 10 (`\label{n=2}`, Section 4.2, `main1.tex:1336–1431`)**: For `n = 2` and
`A = (1 / 2 : ℝ) • !![(0 : ℝ), 1; 1, 0]` (`Eq. \ref{equ:Adim2}`), the tight upper bound on
`𝔼_ℙ[ξ₀ ξ₁]` (`Eq. \ref{cauchy1}`) is `min (μ 0) (min (μ 1) (μ 0 * μ 1 + σ 0 * σ 1))`. -/
theorem bivariateCrossMomentOptVal_eq {μ σ : Fin 2 → ℝ}
    (h0 : 0 ≤ σ 0 ∧ σ 0 ^ 2 ≤ μ 0 * (1 - μ 0))
    (h1 : 0 ≤ σ 1 ∧ σ 1 ^ 2 ≤ μ 1 * (1 - μ 1)) :
    covarianceProblemOptVal 2 ((1 / 2 : ℝ) • !![(0 : ℝ), 1; 1, 0]) μ σ =
      min (μ 0) (min (μ 1) (μ 0 * μ 1 + σ 0 * σ 1)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • !![(0 : ℝ), 1; 1, 0]
  have hquad : ∀ ξ : Fin 2 → ℝ, quadFun A 0 0 ξ = ξ 0 * ξ 1 := fun ξ ↦ by
    simp [A, quadFun_apply_sum, Fin.sum_univ_two]; ring
  have hne : (covarianceProblemFeasible 2 μ σ).Nonempty :=
    nonempty_covarianceProblemFeasible_iff_sq.mpr fun i ↦ by fin_cases i <;> assumption
  have hobj_eq : ((fun ℙ ↦ ∫ ξ, quadFun A 0 0 ξ ∂ℙ) '' covarianceProblemFeasible 2 μ σ) =
      ((fun ℙ ↦ ∫ ξ, ξ 0 * ξ 1 ∂ℙ) '' covarianceProblemFeasible 2 μ σ) := by
    ext r; constructor <;> rintro ⟨ℙ, hℙ, rfl⟩ <;> exact ⟨ℙ, hℙ, by simp_rw [hquad]⟩
  change sSup ((fun ℙ ↦ ∫ ξ, quadFun A 0 0 ξ ∂ℙ) '' covarianceProblemFeasible 2 μ σ) = _
  rw [hobj_eq]
  refine le_antisymm (csSup_le (hne.image _) ?_) ?_
  · rintro _ ⟨ℙ, hℙ, rfl⟩; exact expected_prod_le_min_bounds hℙ
  · obtain ⟨ℙstar, hℙstar, hval⟩ := exists_bivariate_extremal_measure h0 h1
    rw [← hval]
    have hbnd : BddAbove ((fun ℙ ↦ ∫ ξ, ξ 0 * ξ 1 ∂ℙ) '' covarianceProblemFeasible 2 μ σ) := by
      rw [← hobj_eq]; exact bddAbove_covarianceProblem_image 2 A μ σ
    exact le_csSup hbnd ⟨ℙstar, hℙstar, rfl⟩

/-- **Proposition 10 (`\label{n=2}`, `Eq. \ref{cauchy1}`, `main1.tex:1336–1431`)**: The `n = 2`
SDP relaxation equals `v* = min (μ 0) (min (μ 1) (μ 0 * μ 1 + σ 0 * σ 1))`. -/
theorem bivariateCrossMomentSDPOptVal_eq {μ σ : Fin 2 → ℝ}
    (h0 : 0 ≤ σ 0 ∧ σ 0 ^ 2 ≤ μ 0 * (1 - μ 0)) (h1 : 0 ≤ σ 1 ∧ σ 1 ^ 2 ≤ μ 1 * (1 - μ 1)) :
    covarianceSDPOptVal 2 ((1 / 2 : ℝ) • !![(0 : ℝ), 1; 1, 0]) μ σ =
      min (μ 0) (min (μ 1) (μ 0 * μ 1 + σ 0 * σ 1)) := by
  have hsub : IsSubmodularMatrix (-((1 / 2 : ℝ) • !![(0 : ℝ), 1; 1, 0])) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  rw [← covarianceProblemOptVal_eq_sdpOptVal_of_le_three (by decide) _
    (fun i ↦ by fin_cases i <;> assumption) hsub]
  exact bivariateCrossMomentOptVal_eq h0 h1

end BivariateClosedForm

end Papers.arxiv_2504_03996

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saba Kublashvili, "Probabilistic
   Neuro-Symbolic Reasoning for Sparse Historical Data: A Framework Integrating Bayesian
   Inference, Causal Models, and Game-Theoretic Allocation", arXiv:2512.01723 (v1),
   https://arxiv.org/abs/2512.01723. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SinkhornScaling.Taylor
public import PaperLib.NumericalAnalysis.Transformer.Attention
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monte Carlo Convergence and Scaled Dot-Product Attention

This module formalizes the Monte Carlo uncertainty-quantification convergence guarantees and the
scaled dot-product attention mechanism of Kublashvili (arXiv:2512.01723v1, §§4.4, 4.6, and 7.3)
on canonical `Mathlib` and `PaperLib` probability, matrix, and transformer carriers, using only
standard Lean axioms.

## Source correspondence

- **§4.6 & §7.3** (Monte Carlo Estimator and Moments): `monteCarloEstimator`,
  `integral_monteCarloEstimator`, `memLp_monteCarloEstimator`, `variance_monteCarloEstimator`.
- **Theorem 4.1** (Monte Carlo Convergence — Chebyshev Bound and `N = 1000, σ = 0.1, ε = 0.01`
  numerical specialization): `monteCarlo_chebyshev_bound`, `monteCarlo_chebyshev_bound_real`,
  `monteCarlo_chebyshev_numerical`.
- **Theorem 7.4** (Monte Carlo Convergence — Lindeberg–Lévy Central Limit Theorem):
  `monteCarlo_clt`, together with the non-vacuity witness `exists_iid_monteCarlo_witness` on the
  i.i.d. Gaussian product probability space `Measure.infinitePi`.
- **§4.4** (Scaled Dot-Product Attention on canonical `NeuralNetwork.scaledDotProductAttention`,
  `NeuralNetwork.fullMask`, and `Matrix.rowSoftmax`):
  `scaledDotProductAttention_fullMask_eq_rowSoftmax_mul`,
  `attentionWeights_fullMask_eq_rowSoftmax`,
  `scaledDotProductAttention_fullMask_const_value`.
-/

public section

open scoped BigOperators Matrix NNReal Topology
open MeasureTheory

namespace Papers.arxiv_2512_01723

/-! ### Monte Carlo Estimator and Moment Identities -/

/-- Sample-mean Monte Carlo estimator `(1 / N) * ∑ i < N, X i ω` for a sequence of real-valued
random variables `X`. -/
noncomputable def monteCarloEstimator {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, X i ω

/-- Definitional equality for `monteCarloEstimator`. -/
theorem monteCarloEstimator_def {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) :
    monteCarloEstimator X N = fun ω ↦ (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, X i ω := by
  rfl

/-- Pointwise evaluation of `monteCarloEstimator`. -/
@[simp]
theorem monteCarloEstimator_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    monteCarloEstimator X N ω = (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, X i ω := by
  rfl

/-- Unbiasedness of the Monte Carlo estimator for identically distributed integrable samples with
sample size `N ≥ 1`. -/
theorem integral_monteCarloEstimator {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hX0 : Integrable (X 0) P)
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) P P) :
    ∫ ω, monteCarloEstimator X N ω ∂P = ∫ ω, X 0 ω ∂P := by
  have hint : ∀ i, Integrable (X i) P := fun i ↦ (hident i).integrable_iff.mpr hX0
  have hint_sum : ∀ k, Integrable (fun ω ↦ ∑ i ∈ Finset.range k, X i ω) P := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (hint k)
  have hsum : ∀ n, (∫ ω, ∑ i ∈ Finset.range n, X i ω ∂P) = (n : ℝ) * ∫ ω, X 0 ω ∂P := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      rw [integral_add (hint_sum k) (hint k), ih, (hident k).integral_eq]
      push_cast
      ring
  simp_rw [monteCarloEstimator_apply]
  rw [integral_const_mul, hsum N]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [one_div, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]

/-- The Monte Carlo estimator belongs to `L²(P)` whenever the identically distributed samples
belong to `L²(P)`. -/
theorem memLp_monteCarloEstimator {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (N : ℕ) (hX0 : MemLp (X 0) 2 P)
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) P P) :
    MemLp (monteCarloEstimator X N) 2 P := by
  have hmem : ∀ i, MemLp (X i) 2 P := fun i ↦ (hident i).memLp_iff.mpr hX0
  have hsum : MemLp (fun ω ↦ ∑ i ∈ Finset.range N, X i ω) 2 P := by
    induction N with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (hmem k)
  simpa [monteCarloEstimator_def] using hsum.const_mul (1 / (N : ℝ))

/-- Variance reduction of the Monte Carlo estimator: for `N ≥ 1` independent identically
distributed square-integrable samples, `Var[μ̂_N] = Var[X 0] / N`. -/
theorem variance_monteCarloEstimator {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hX0 : MemLp (X 0) 2 P)
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) P P) :
    ProbabilityTheory.variance (monteCarloEstimator X N) P =
      ProbabilityTheory.variance (X 0) P / (N : ℝ) := by
  have hmem : ∀ i, MemLp (X i) 2 P := fun i ↦ (hident i).memLp_iff.mpr hX0
  rw [monteCarloEstimator_def, ProbabilityTheory.variance_const_mul,
    ProbabilityTheory.variance_fun_sum' fun i _ ↦ hmem i]
  have hinner : ∀ i ∈ Finset.range N,
      (∑ j ∈ Finset.range N, ProbabilityTheory.covariance (X i) (X j) P) =
        ProbabilityTheory.variance (X 0) P := by
    intro i hi
    rw [Finset.sum_eq_single i]
    · rw [ProbabilityTheory.covariance_self (hmem i).aestronglyMeasurable.aemeasurable,
        (hident i).variance_eq]
    · intro j _ hji
      exact (hindep.indepFun hji.symm).covariance_eq_zero (hmem i) (hmem j)
    · intro hni
      exact False.elim (hni hi)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN0]

/-! ### Chebyshev Convergence Bounds for the Monte Carlo Estimator -/

/-- Chebyshev tail bound for the Monte Carlo estimator in `ℝ≥0∞`:
`P(|μ̂_N - μ| > ε) ≤ ENNReal.ofReal (σ² / (N * ε²))`. -/
theorem monteCarlo_chebyshev_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {N : ℕ} {μ σ ε : ℝ}
    (hN : 1 ≤ N) (hε : 0 < ε) (hX0 : MemLp (X 0) 2 P)
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) P P)
    (hμ : ∫ ω, X 0 ω ∂P = μ)
    (hσ : ProbabilityTheory.variance (X 0) P = σ ^ 2) :
    P {ω | ε < |monteCarloEstimator X N ω - μ|} ≤
      ENNReal.ofReal (σ ^ 2 / ((N : ℝ) * ε ^ 2)) := by
  have hmem := memLp_monteCarloEstimator N hX0 hident
  have hint := integral_monteCarloEstimator hN (hX0.integrable one_le_two) hident
  have hvar := variance_monteCarloEstimator hN hX0 hindep hident
  calc
    P {ω | ε < |monteCarloEstimator X N ω - μ|}
      ≤ P {ω | ε ≤ |monteCarloEstimator X N ω - ∫ ω', monteCarloEstimator X N ω' ∂P|} := by
        refine measure_mono fun ω hω ↦ ?_
        change ε ≤ |monteCarloEstimator X N ω - ∫ ω', monteCarloEstimator X N ω' ∂P|
        rw [hint, hμ]
        exact le_of_lt hω
    _ ≤ ENNReal.ofReal (ProbabilityTheory.variance (monteCarloEstimator X N) P / ε ^ 2) :=
        ProbabilityTheory.meas_ge_le_variance_div_sq hmem hε
    _ = ENNReal.ofReal (σ ^ 2 / ((N : ℝ) * ε ^ 2)) := by
        rw [hvar, hσ, div_div]

/-- Real-valued Chebyshev tail bound for the Monte Carlo estimator:
`P.real(|μ̂_N - μ| > ε) ≤ σ² / (N * ε²)`. -/
theorem monteCarlo_chebyshev_bound_real {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {N : ℕ} {μ σ ε : ℝ}
    (hN : 1 ≤ N) (hε : 0 < ε) (hX0 : MemLp (X 0) 2 P)
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) P P)
    (hμ : ∫ ω, X 0 ω ∂P = μ)
    (hσ : ProbabilityTheory.variance (X 0) P = σ ^ 2) :
    P.real {ω | ε < |monteCarloEstimator X N ω - μ|} ≤ σ ^ 2 / ((N : ℝ) * ε ^ 2) := by
  have h := monteCarlo_chebyshev_bound hN hε hX0 hindep hident hμ hσ
  rw [Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Numerical Chebyshev tail bound for `N = 1000`, standard deviation `σ = 0.1`, and error
tolerance `ε = 0.01`: `P.real(|μ̂_1000 - μ| > 0.01) ≤ 0.1`. -/
theorem monteCarlo_chebyshev_numerical {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ}
    (hX0 : MemLp (X 0) 2 P)
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) P P)
    (hμ : ∫ ω, X 0 ω ∂P = μ)
    (hσ : ProbabilityTheory.variance (X 0) P = (0.1 : ℝ) ^ 2) :
    P.real {ω | (0.01 : ℝ) < |monteCarloEstimator X 1000 ω - μ|} ≤ 0.1 := by
  have h := monteCarlo_chebyshev_bound_real (N := 1000) (σ := 0.1) (ε := 0.01)
    (by omega) (by norm_num) hX0 hindep hident hμ hσ
  exact h.trans_eq (by norm_num)

/-! ### Lindeberg–Lévy Central Limit Theorem for the Monte Carlo Estimator -/

private lemma scaled_monteCarlo_eq_weighted_sum {Ω : Type*} (X : ℕ → Ω → ℝ) (μ σ : ℝ)
    (hσ : σ ≠ 0) (N : ℕ) (ω : Ω) :
    (∑ j ∈ Finset.range N, (if N = 0 then (0 : ℝ) else σ / Real.sqrt (N : ℝ)) *
      ((X j ω - μ) / σ)) =
      Real.sqrt (N : ℝ) * (monteCarloEstimator X N ω - μ) := by
  by_cases hN : N = 0
  · subst hN
    simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := hsqrt_pos.ne'
    have hsqrt_sq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
    simp only [hN, ↓reduceIte, monteCarloEstimator_apply]
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have hN_ne : (N : ℝ) ≠ 0 := hNpos.ne'
    field_simp [hσ, hsqrt_ne, hN_ne]
    rw [hsqrt_sq]

/-- Lindeberg–Lévy central limit theorem for the Monte Carlo estimator: for i.i.d.
square-integrable samples with mean `μ` and variance `σ²` (`0 ≤ σ`), the rescaled errors
`√N * (μ̂_N - μ)` converge in distribution to `N(0, σ²)`. -/
theorem monteCarlo_clt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {μ σ : ℝ}
    (hσ_nonneg : 0 ≤ σ) (hX0 : MemLp (X 0) 2 P)
    (hμ : ∫ ω, X 0 ω ∂P = μ)
    (hvar : ProbabilityTheory.variance (X 0) P = σ ^ 2)
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) P P)
    (hZ : ProbabilityTheory.HasLaw Z
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P') :
    MeasureTheory.TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) * (monteCarloEstimator X N ω - μ))
      Filter.atTop Z (fun _ ↦ P) P' := by
  rcases hσ_nonneg.lt_or_eq with hσ_pos | hσ_zero
  · let Y : ℕ → Ω → ℝ := fun j ω ↦ (X j ω - μ) / σ
    let c : ℕ → ℕ → ℝ := fun n _ ↦ if n = 0 then 0 else σ / Real.sqrt (n : ℝ)
    have hY0_int : ∫ ω, Y 0 ω ∂P = 0 := by
      dsimp only [Y]
      rw [integral_div, integral_sub (hX0.integrable one_le_two) (integrable_const μ),
        integral_const, probReal_univ, one_smul, hμ, sub_self, zero_div]
    have hY0_sq : ∫ ω, Y 0 ω ^ 2 ∂P = 1 := by
      dsimp only [Y]
      simp_rw [div_pow]
      rw [integral_div]
      have hvar_int : ∫ ω, (X 0 ω - μ) ^ 2 ∂P = σ ^ 2 := by
        rw [← hμ, ← ProbabilityTheory.variance_eq_integral hX0.aestronglyMeasurable.aemeasurable,
          hvar]
      rw [hvar_int, div_self (pow_ne_zero 2 hσ_pos.ne')]
    have hindep_Y : ProbabilityTheory.iIndepFun Y P :=
      hindep.comp (fun _ x ↦ (x - μ) / σ) (fun _ ↦ by fun_prop)
    have hident_Y : ∀ j, ProbabilityTheory.IdentDistrib (Y j) (Y 0) P P := fun j ↦
      (hident j).comp (u := fun x ↦ (x - μ) / σ) (by fun_prop)
    have hc_sq : Filter.Tendsto (fun n ↦ ∑ j ∈ Finset.range n, c n j ^ 2)
        Filter.atTop (𝓝 ((⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hN : n ≠ 0 := by omega
      have hNpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [c, hN, ↓reduceIte, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        div_pow, Real.sq_sqrt hNpos.le]
      field_simp [hNpos.ne']
    have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∀ j < n, |c n j| ≤ ε := by
      intro ε hε
      refine Filter.eventually_atTop.mpr ⟨Nat.ceil ((σ / ε) ^ 2) + 1, fun n hn j _ ↦ ?_⟩
      have hN : n ≠ 0 := by omega
      have hNpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hNpos
      have hsq_le : (σ / ε) ^ 2 ≤ (n : ℝ) := by
        have hceil : (σ / ε) ^ 2 ≤ (Nat.ceil ((σ / ε) ^ 2) : ℝ) := Nat.le_ceil _
        have hcast : (Nat.ceil ((σ / ε) ^ 2) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show Nat.ceil ((σ / ε) ^ 2) ≤ n by omega)
        exact hceil.trans hcast
      have hdiv_le : σ / ε ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (div_nonneg hσ_pos.le hε.le)]
        exact Real.sqrt_le_sqrt hsq_le
      simp only [c, hN, ↓reduceIte, abs_of_pos (div_pos hσ_pos hsqrt_pos)]
      exact (div_le_iff₀ hsqrt_pos).mpr
        ((div_le_iff₀ hε).mp hdiv_le |>.trans_eq (mul_comm _ _))
    have hclt := ProbabilityTheory.tendstoInDistribution_sum_mul_of_identDistrib
      (k := fun n ↦ n) (c := c) (v := ⟨σ ^ 2, sq_nonneg σ⟩)
      hY0_int hY0_sq hindep_Y hident_Y hc_sq hc_max hZ
    have hfun_eq :
        (fun N ω ↦ ∑ j ∈ Finset.range N, c N j * Y j ω) =
          (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) * (monteCarloEstimator X N ω - μ)) := by
      funext N ω
      exact scaled_monteCarlo_eq_weighted_sum X μ σ hσ_pos.ne' N ω
    rwa [hfun_eq] at hclt
  · subst hσ_zero
    have hXi_ae : ∀ i : ℕ, ∀ᵐ ω ∂P, X i ω = μ := by
      intro i
      have hmem_i : MemLp (X i) 2 P := (hident i).memLp_iff.mpr hX0
      have hvar_i : ProbabilityTheory.variance (X i) P = 0 := by
        rw [(hident i).variance_eq, hvar]
        norm_num
      have hint_i : ∫ ω, X i ω ∂P = μ := by
        rw [(hident i).integral_eq, hμ]
      simpa [hint_i] using ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hmem_i hvar_i
    have hall_ae : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω = μ := ae_all_iff.mpr hXi_ae
    have hS_ae : ∀ N : ℕ,
        (fun ω ↦ Real.sqrt (N : ℝ) * (monteCarloEstimator X N ω - μ)) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      intro N
      filter_upwards [hall_ae] with ω hω
      by_cases hN : N = 0
      · subst hN
        simp
      · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
        simp only [monteCarloEstimator_apply]
        have hsum : (∑ i ∈ Finset.range N, X i ω) = (N : ℝ) * μ := by
          rw [Finset.sum_congr rfl fun i _ ↦ hω i, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
        rw [hsum, one_div, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul, sub_self, mul_zero]
    have hS_law : ∀ N : ℕ,
        ProbabilityTheory.HasLaw
          (fun ω ↦ Real.sqrt (N : ℝ) * (monteCarloEstimator X N ω - μ))
          (Measure.dirac (0 : ℝ)) P := fun N ↦
      ProbabilityTheory.hasLaw_dirac_of_ae_eq (hS_ae N)
    have hZ_dirac : P'.map Z = Measure.dirac 0 := by
      have hzero : (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = (0 : ℝ≥0) := by
        ext
        norm_num
      rw [hZ.map_eq]
      change ProbabilityTheory.gaussianReal 0 (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = Measure.dirac 0
      rw [hzero, ProbabilityTheory.gaussianReal_zero_var]
    refine MeasureTheory.tendstoInDistribution_of_identDistrib (0 : ℕ) ?_ ?_
    · intro j
      exact ⟨(hS_law 0).aemeasurable, (hS_law j).aemeasurable,
        by rw [(hS_law 0).map_eq, (hS_law j).map_eq]⟩
    · exact ⟨(hS_law 0).aemeasurable, hZ.aemeasurable,
        by rw [(hS_law 0).map_eq, hZ_dirac]⟩

/-- Non-vacuity witness on the i.i.d. Gaussian product space `Measure.infinitePi`: there exists
a probability space with i.i.d. square-integrable samples of mean `0` and variance `0.1²`
jointly satisfying all hypotheses and conclusions of both the numerical Chebyshev bound and the
Monte Carlo central limit theorem. -/
theorem exists_iid_monteCarlo_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ) (Z : ℝ → ℝ) (P' : Measure ℝ) (_ : IsProbabilityMeasure P'),
      MemLp (X 0) 2 P ∧
      ProbabilityTheory.iIndepFun X P ∧
      (∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) P P) ∧
      (∫ ω, X 0 ω ∂P = 0) ∧
      (ProbabilityTheory.variance (X 0) P = (0.1 : ℝ) ^ 2) ∧
      ProbabilityTheory.HasLaw Z
        (ProbabilityTheory.gaussianReal 0 ⟨(0.1 : ℝ) ^ 2, sq_nonneg 0.1⟩) P' ∧
      P.real {ω | (0.01 : ℝ) < |monteCarloEstimator X 1000 ω - 0|} ≤ 0.1 ∧
      MeasureTheory.TendstoInDistribution
        (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) * (monteCarloEstimator X N ω - 0))
        Filter.atTop Z (fun _ ↦ P) P' := by
  let v : ℝ≥0 := ⟨(0.1 : ℝ) ^ 2, sq_nonneg 0.1⟩
  let μ₀ : Measure ℝ := ProbabilityTheory.gaussianReal 0 v
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hmp : ∀ i : ℕ, MeasurePreserving (X i) P μ₀ := fun i ↦
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) i
  have hX0_mem : MemLp (X 0) 2 P :=
    (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := v) 2).comp_measurePreserving (hmp 0)
  have hindep : ProbabilityTheory.iIndepFun X P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x)
      (fun _ ↦ measurable_id)
  have hident : ∀ i : ℕ, ProbabilityTheory.IdentDistrib (X i) (X 0) P P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [(hmp i).map_eq, (hmp 0).map_eq]⟩
  have hμ : ∫ ω, X 0 ω ∂P = 0 := by
    have hmap : P.map (X 0) = μ₀ := (hmp 0).map_eq
    have hcomp := integral_map (measurable_pi_apply 0).aemeasurable
      (f := id) aestronglyMeasurable_id (μ := P)
    rw [hmap] at hcomp
    simpa [μ₀, ProbabilityTheory.integral_id_gaussianReal] using hcomp.symm
  have hvar : ProbabilityTheory.variance (X 0) P = (0.1 : ℝ) ^ 2 := by
    have hv := (hmp 0).variance_fun_comp (f := id) aemeasurable_id
    dsimp only [μ₀] at hv
    rw [ProbabilityTheory.variance_id_gaussianReal] at hv
    exact hv
  have hZ : ProbabilityTheory.HasLaw (id : ℝ → ℝ) μ₀ μ₀ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, id, μ₀, inferInstance,
    hX0_mem, hindep, hident, hμ, hvar, hZ, ?_, ?_⟩
  · exact monteCarlo_chebyshev_numerical hX0_mem hindep hident hμ hvar
  · exact monteCarlo_clt (by norm_num) hX0_mem hμ hvar hindep hident hZ

/-! ### Scaled Dot-Product Attention -/

/-- Under the full attention mask, the canonical `NeuralNetwork.attentionWeights` of query matrix
`Q` and key matrix `K` coincide entrywise with
`Matrix.rowSoftmax ((√d_k)⁻¹ • (Matrix.of Q * (Matrix.of K)ᵀ))`. -/
theorem attentionWeights_fullMask_eq_rowSoftmax {n m dk : ℕ}
    (Q : Fin n → Fin dk → ℝ) (K : Fin m → Fin dk → ℝ) (i : Fin n) (j : Fin m) :
    NeuralNetwork.attentionWeights (NeuralNetwork.fullMask n m) Q K i j =
      Matrix.rowSoftmax ((Real.sqrt (dk : ℝ))⁻¹ • (Matrix.of Q * (Matrix.of K)ᵀ)) i j := by
  rw [NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask i j),
    NeuralNetwork.fullMask_def, Matrix.rowSoftmax_apply]
  congr 1
  ext r
  rw [NeuralNetwork.attentionScore_def, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    div_eq_inv_mul]
  congr 1

/-- Matrix-equation form of scaled dot-product attention (§4.4): under the full attention mask,
`NeuralNetwork.scaledDotProductAttention` equals
`Matrix.rowSoftmax ((√d_k)⁻¹ • (Matrix.of Q * (Matrix.of K)ᵀ)) * Matrix.of V`. -/
theorem scaledDotProductAttention_fullMask_eq_rowSoftmax_mul {n m dk dv : ℕ}
    (Q : Fin n → Fin dk → ℝ) (K : Fin m → Fin dk → ℝ) (V : Fin m → Fin dv → ℝ) :
    Matrix.of (NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask n m) Q K V) =
      Matrix.rowSoftmax ((Real.sqrt (dk : ℝ))⁻¹ • (Matrix.of Q * (Matrix.of K)ᵀ)) *
        Matrix.of V := by
  ext i a
  rw [Matrix.of_apply, NeuralNetwork.scaledDotProductAttention_apply, NeuralNetwork.fullMask_def,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [attentionWeights_fullMask_eq_rowSoftmax, Matrix.of_apply]

/-- Convex-combination property of canonical scaled dot-product attention: when every row of the
value matrix `V` equals a constant vector `v₀` and `0 < m`, every output row equals `v₀`. -/
theorem scaledDotProductAttention_fullMask_const_value {n m dk dv : ℕ} (hm : 0 < m)
    (Q : Fin n → Fin dk → ℝ) (K : Fin m → Fin dk → ℝ)
    (v₀ : Fin dv → ℝ) (i : Fin n) (a : Fin dv) :
    NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask n m) Q K
      (fun _ ↦ v₀) i a = v₀ a := by
  rw [NeuralNetwork.scaledDotProductAttention_apply, ← Finset.sum_mul,
    NeuralNetwork.sum_attentionWeights_eq_one Q K (NeuralNetwork.fullMask_nonempty hm i), one_mul]

end Papers.arxiv_2512_01723

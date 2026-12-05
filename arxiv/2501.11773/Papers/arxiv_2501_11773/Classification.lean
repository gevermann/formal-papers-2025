module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katharine Fisher, Youssef Marzouk, "Can
   Bayesian Neural Networks Make Confident Predictions?", arXiv:2501.11773 (v1),
   https://arxiv.org/abs/2501.11773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.CDF
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Papers.arxiv_2501_11773.Defs
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Extension to Classification

This module formalizes Appendix A (`\label{A}`) of Fisher and Marzouk (`arXiv:2501.11773v1`),
extending the discretized interior-prior Bayesian neural network predictive distribution from
regression to binary and multi-class classification:

* **General predictive mixture** (Appendix A, Eqs. (12)–(15)): `probit`, `condClassProb`, and
  `posteriorClassProb`, establishing that integrating any `[0, 1]`-valued link function `s_k`
  against `posteriorPredictiveMeasure` yields a valid predictive class probability in `[0, 1]`.
* **Binary classification and Gaussian–probit convolution** (Appendix A.1, Eqs. (16)–(17)):
  `probitApprox` approximating the logistic sigmoid by `Φ(√(π / 8) ξ)`, the exact Gaussian
  expectation identity `integral_probit_mul_gaussianReal`
  (`∫ z, Φ(α z) d𝒩(μ, v)(z) = Φ(α μ / √(1 + α² v))`), and the resulting closed-form predictive
  probability `binaryProbitPredictive_eq`.
* **Multi-class classification, softmax–sigmoid identity, and mean-field approximation**
  (Appendix A.2, Eq. (18)): reuses `Finset.softmax` from
  `PaperLib.Analysis.GibbsMeasuresAs.LogSumExp`,
  proves the exact algebraic identity `softmax_eq_inv_sigmoid_sum` rewriting `softmax(z)_k` in
  terms of pairwise logistic sigmoids `1 / sigmoid(z_k - z_r)`, constructs the concrete conditional
  bivariate Gaussian law `multiclassPairLaw` of `(w^{(k)⊤} x̃_L, w^{(r)⊤} x̃_L)` together with
  multi-class marginal evidence `multiclassEvidence` and posterior weights
  `multiclassPosteriorWeight`, and proves that the mean-field predictive formula
  `multiclassMeanFieldApprox` takes values in `(0, 1]` and recovers exact `Finset.softmax` in the
  zero-variance limit.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2501_11773

/-! ### Standard Normal Probit and General Classification Predictive Mixture -/

/-- Standard normal cumulative distribution function `Φ(x) = ℙ(Z ≤ x)` for `Z ~ 𝒩(0, 1)`. -/
def probit (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

theorem probit_def (x : ℝ) :
    probit x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := (rfl)

theorem probit_pos (x : ℝ) : 0 < probit x :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

theorem probit_lt_one (x : ℝ) : probit x < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

theorem probit_nonneg (x : ℝ) : 0 ≤ probit x :=
  (probit_pos x).le

theorem probit_le_one (x : ℝ) : probit x ≤ 1 :=
  (probit_lt_one x).le

theorem probit_mem_Icc (x : ℝ) : probit x ∈ Set.Icc 0 1 :=
  ⟨probit_nonneg x, probit_le_one x⟩

@[simp]
theorem probit_neg (x : ℝ) : probit (-x) = 1 - probit x :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg x

@[simp]
theorem probit_zero : probit 0 = 1 / 2 :=
  TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

theorem strictMono_probit : StrictMono probit :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

theorem measurable_probit : Measurable probit :=
  (ProbabilityTheory.monotone_cdf (ProbabilityTheory.gaussianReal 0 1)).measurable

/-- Conditional class probability `∫ s_k(z) d𝒩(μ, v)(z)` for a link function `s_k : ℝ → ℝ`
integrated against a one-dimensional Gaussian distribution `𝒩(μ, v)`. -/
def condClassProb (s_k : ℝ → ℝ) (μ : ℝ) (v : ℝ≥0) : ℝ :=
  ∫ z, s_k z ∂(ProbabilityTheory.gaussianReal μ v)

theorem condClassProb_def (s_k : ℝ → ℝ) (μ : ℝ) (v : ℝ≥0) :
    condClassProb s_k μ v = ∫ z, s_k z ∂(ProbabilityTheory.gaussianReal μ v) := (rfl)

theorem condClassProb_nonneg {s_k : ℝ → ℝ} (hs : ∀ z, 0 ≤ s_k z) (μ : ℝ) (v : ℝ≥0) :
    0 ≤ condClassProb s_k μ v :=
  MeasureTheory.integral_nonneg hs

theorem condClassProb_le_one {s_k : ℝ → ℝ} (hs_meas : Measurable s_k)
    (hs_bounds : ∀ z, s_k z ∈ Set.Icc 0 1) (μ : ℝ) (v : ℝ≥0) :
    condClassProb s_k μ v ≤ 1 := by
  rw [condClassProb_def]
  have hint : Integrable s_k (ProbabilityTheory.gaussianReal μ v) :=
    Integrable.of_mem_Icc 0 1 hs_meas.aemeasurable
      (Filter.Eventually.of_forall hs_bounds)
  calc
    ∫ z, s_k z ∂(ProbabilityTheory.gaussianReal μ v)
      ≤ ∫ _, (1 : ℝ) ∂(ProbabilityTheory.gaussianReal μ v) :=
        MeasureTheory.integral_mono hint (integrable_const 1) fun z => (hs_bounds z).2
    _ = 1 := by simp

theorem condClassProb_mem_Icc {s_k : ℝ → ℝ} (hs_meas : Measurable s_k)
    (hs_bounds : ∀ z, s_k z ∈ Set.Icc 0 1) (μ : ℝ) (v : ℝ≥0) :
    condClassProb s_k μ v ∈ Set.Icc 0 1 :=
  ⟨condClassProb_nonneg (fun z => (hs_bounds z).1) μ v,
    condClassProb_le_one hs_meas hs_bounds μ v⟩

/-- Posterior mixture class probability `∑_{j=1}^J ℙ(Θ^(j) | X_1, Y) ∫ s_k(z) π(z | ...) dz`
under a discretized interior-parameter prior. -/
def posteriorClassProb {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) (γ : ℝ)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ)
    (x_tilde₀ : Fin (arch.d 0) → ℝ) (s_k : ℝ → ℝ) : ℝ :=
  ∑ j : Fin J,
    posteriorWeight prior γ X₁ Y j *
      condClassProb s_k
        (condPredMean (arch.d (Fin.last L)) γ
          (forwardBatch arch (prior.candidates j) X₁) Y
          (forwardFeatures arch (prior.candidates j) x_tilde₀))
        (condPredVar (arch.d (Fin.last L)) γ
          (forwardBatch arch (prior.candidates j) X₁)
          (forwardFeatures arch (prior.candidates j) x_tilde₀)).toNNReal

theorem posteriorClassProb_def {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) (γ : ℝ)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ)
    (x_tilde₀ : Fin (arch.d 0) → ℝ) (s_k : ℝ → ℝ) :
    posteriorClassProb prior γ X₁ Y x_tilde₀ s_k =
      ∑ j : Fin J,
        posteriorWeight prior γ X₁ Y j *
          condClassProb s_k
            (condPredMean (arch.d (Fin.last L)) γ
              (forwardBatch arch (prior.candidates j) X₁) Y
              (forwardFeatures arch (prior.candidates j) x_tilde₀))
            (condPredVar (arch.d (Fin.last L)) γ
              (forwardBatch arch (prior.candidates j) X₁)
              (forwardFeatures arch (prior.candidates j) x_tilde₀)).toNNReal := (rfl)

theorem posteriorClassProb_eq_integral {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) {γ : ℝ} (hγ : γ ≠ 0)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ)
    (x_tilde₀ : Fin (arch.d 0) → ℝ) {s_k : ℝ → ℝ}
    (hs_meas : Measurable s_k) (hs_bounds : ∀ z, s_k z ∈ Set.Icc 0 1) :
    posteriorClassProb prior γ X₁ Y x_tilde₀ s_k =
      ∫ z, s_k z ∂(posteriorPredictiveMeasure prior hγ X₁ Y x_tilde₀) := by
  rw [posteriorPredictiveMeasure_def, TauCeti.Probability.integral_gaussianMixtureMeasure]
  · simp [posteriorClassProb_def, condClassProb_def, smul_eq_mul]
  · rw [TauCeti.Probability.integrable_gaussianMixtureMeasure_iff]
    intro j _
    exact Integrable.of_mem_Icc 0 1 hs_meas.aemeasurable
      (Filter.Eventually.of_forall hs_bounds)

theorem posteriorClassProb_mem_Icc {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) {γ : ℝ} (hγ : γ ≠ 0)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ)
    (x_tilde₀ : Fin (arch.d 0) → ℝ) {s_k : ℝ → ℝ}
    (hs_meas : Measurable s_k) (hs_bounds : ∀ z, s_k z ∈ Set.Icc 0 1) :
    posteriorClassProb prior γ X₁ Y x_tilde₀ s_k ∈ Set.Icc 0 1 := by
  rw [posteriorClassProb_def]
  refine ⟨Finset.sum_nonneg fun j _ => ?_, ?_⟩
  · exact mul_nonneg (posteriorWeight_nonneg prior hγ X₁ Y j)
      (condClassProb_nonneg (fun z => (hs_bounds z).1) _ _)
  · calc
      ∑ j : Fin J,
          posteriorWeight prior γ X₁ Y j *
            condClassProb s_k
              (condPredMean (arch.d (Fin.last L)) γ
                (forwardBatch arch (prior.candidates j) X₁) Y
                (forwardFeatures arch (prior.candidates j) x_tilde₀))
              (condPredVar (arch.d (Fin.last L)) γ
                (forwardBatch arch (prior.candidates j) X₁)
                (forwardFeatures arch (prior.candidates j) x_tilde₀)).toNNReal
        ≤ ∑ j : Fin J, posteriorWeight prior γ X₁ Y j * 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left
            (condClassProb_le_one hs_meas hs_bounds _ _)
            (posteriorWeight_nonneg prior hγ X₁ Y j)
      _ = 1 := by
          simp [sum_posteriorWeight_eq_one prior hγ X₁ Y]

/-! ### Binary Classification and Exact Gaussian–Probit Convolution -/

/-- MacKay–Spiegelhalter–Lauritzen probit approximation `Φ(√(π / 8) ξ)` to the logistic
sigmoid `σ(ξ) = (1 + exp(-ξ))⁻¹`. -/
def probitApprox (ξ : ℝ) : ℝ :=
  probit (Real.sqrt (Real.pi / 8) * ξ)

theorem probitApprox_def (ξ : ℝ) :
    probitApprox ξ = probit (Real.sqrt (Real.pi / 8) * ξ) := (rfl)

theorem probitApprox_pos (ξ : ℝ) : 0 < probitApprox ξ :=
  probit_pos _

theorem probitApprox_lt_one (ξ : ℝ) : probitApprox ξ < 1 :=
  probit_lt_one _

theorem probitApprox_mem_Icc (ξ : ℝ) : probitApprox ξ ∈ Set.Icc 0 1 :=
  probit_mem_Icc _

theorem measurable_probitApprox : Measurable probitApprox :=
  measurable_probit.comp (measurable_const.mul measurable_id)

@[simp]
theorem probitApprox_neg (ξ : ℝ) : probitApprox (-ξ) = 1 - probitApprox ξ := by
  rw [probitApprox_def, probitApprox_def, mul_neg, probit_neg]

@[simp]
theorem probitApprox_zero : probitApprox 0 = 1 / 2 := by
  rw [probitApprox_def, mul_zero, probit_zero]

/-- Exact Gaussian–probit convolution identity: for any `α μ : ℝ` and `v : ℝ≥0`,
`∫ z, Φ(α z) d𝒩(μ, v)(z) = Φ(α μ / √(1 + α² v))`. -/
theorem integral_probit_mul_gaussianReal (α μ : ℝ) (v : ℝ≥0) :
    ∫ z, probit (α * z) ∂(ProbabilityTheory.gaussianReal μ v) =
      probit (α * μ / Real.sqrt (1 + α ^ 2 * (v : ℝ))) := by
  let γ₀ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let γμv : Measure ℝ := ProbabilityTheory.gaussianReal μ v
  let E : Set (ℝ × ℝ) := {p | p.1 ≤ α * p.2}
  have hE : MeasurableSet E :=
    measurableSet_le measurable_fst (measurable_const.mul measurable_snd)
  have hslice : ∀ z : ℝ, (fun x : ℝ => (x, z)) ⁻¹' E = Set.Iic (α * z) := fun z => by
    ext u
    simp [E]
  have hstep1 : ∫ z, probit (α * z) ∂γμv = (γ₀.prod γμv).real E := by
    have hfun : (fun z => probit (α * z)) = fun z => (γ₀ (Set.Iic (α * z))).toReal := by
      ext z
      rw [probit_def, ProbabilityTheory.cdf_eq_real]
      rfl
    have hmeas : Measurable fun z : ℝ => γ₀ (Set.Iic (α * z)) := by
      have heq : (fun z : ℝ => γ₀ (Set.Iic (α * z))) =
          fun z => ENNReal.ofReal (probit (α * z)) := by
        ext z
        have hval : probit (α * z) = (γ₀ (Set.Iic (α * z))).toReal := by
          rw [probit_def, ProbabilityTheory.cdf_eq_real]
          rfl
        rw [hval, ENNReal.ofReal_toReal (measure_lt_top γ₀ _).ne]
      rw [heq]
      exact ENNReal.measurable_ofReal.comp
        (measurable_probit.comp (measurable_const.mul measurable_id))
    rw [hfun, MeasureTheory.integral_toReal hmeas.aemeasurable
      (Filter.Eventually.of_forall fun z => measure_lt_top γ₀ _)]
    have hprod : (γ₀.prod γμv) E = ∫⁻ z, γ₀ (Set.Iic (α * z)) ∂γμv := by
      rw [MeasureTheory.Measure.prod_apply_symm hE]
      simp_rw [hslice]
    rw [Measure.real, hprod]
  let φ : ℝ → ℝ := fun w => μ + Real.sqrt (v : ℝ) * w
  have hφ_meas : Measurable φ :=
    measurable_const.add (measurable_const.mul measurable_id)
  have hmap_φ : γ₀.map φ = γμv := by
    have h := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 μ (Real.sqrt (v : ℝ))
    have hmean : μ + Real.sqrt (v : ℝ) * 0 = μ := by ring
    have hvar : (⟨Real.sqrt (v : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) * 1 = v := by
      ext
      simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [hmean] at h
    exact h.trans (congrArg (ProbabilityTheory.gaussianReal μ) hvar)
  have hprod_map : (γ₀.prod γ₀).map (Prod.map id φ) = γ₀.prod γμv := by
    refine (MeasureTheory.Measure.prod_eq fun s t hs ht => ?_).symm
    have hpre_prod : (Prod.map id φ) ⁻¹' (s ×ˢ t) = s ×ˢ (φ ⁻¹' t) := by
      ext p
      simp
    rw [Measure.map_apply (measurable_id.prodMap hφ_meas) (hs.prod ht),
      hpre_prod, Measure.prod_prod, ← Measure.map_apply hφ_meas ht, hmap_φ]
  have hpos_arg : 0 < 1 + α ^ 2 * (v : ℝ) := by positivity
  let s : ℝ := Real.sqrt (1 + α ^ 2 * (v : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos_arg
  have hs_sq : s ^ 2 = 1 + α ^ 2 * (v : ℝ) := Real.sq_sqrt hpos_arg.le
  let a : ℝ := 1 / s
  let b : ℝ := -(α * Real.sqrt (v : ℝ)) / s
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hv_sq : Real.sqrt (v : ℝ) ^ 2 = (v : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg v)
    have hs_ne : s ≠ 0 := hs_pos.ne'
    calc
      a ^ 2 + b ^ 2
        = (1 + α ^ 2 * Real.sqrt (v : ℝ) ^ 2) / s ^ 2 := by
            simp only [a, b]
            field_simp [hs_ne]
      _ = (1 + α ^ 2 * (v : ℝ)) / (1 + α ^ 2 * (v : ℝ)) := by rw [hv_sq, hs_sq]
      _ = 1 := div_self hpos_arg.ne'
  let ψ : ℝ × ℝ → ℝ := fun p => a * p.1 + b * p.2
  have hψ_meas : Measurable ψ :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  have hmap_ψ : (γ₀.prod γ₀).map ψ = γ₀ :=
    TauCeti.Probability.gaussianReal_map_linear_combination a b hab
  have hpre : (Prod.map id φ) ⁻¹' E = ψ ⁻¹' (Set.Iic (α * μ / s)) := by
    ext p
    change p.1 ≤ α * (μ + Real.sqrt (v : ℝ) * p.2) ↔
      1 / s * p.1 + -(α * Real.sqrt (v : ℝ)) / s * p.2 ≤ α * μ / s
    rw [← div_le_div_iff_of_pos_right hs_pos]
    have halg : p.1 / s - α * (μ + Real.sqrt (v : ℝ) * p.2) / s =
        1 / s * p.1 + -(α * Real.sqrt (v : ℝ)) / s * p.2 - α * μ / s := by ring
    constructor <;> intro h <;> linarith
  calc
    ∫ z, probit (α * z) ∂γμv
      = (γ₀.prod γμv).real E := hstep1
    _ = ((γ₀.prod γ₀).map (Prod.map id φ)).real E := by rw [hprod_map]
    _ = (γ₀.prod γ₀).real ((Prod.map id φ) ⁻¹' E) := by
        simp [Measure.real, Measure.map_apply (measurable_id.prodMap hφ_meas) hE]
    _ = (γ₀.prod γ₀).real (ψ ⁻¹' (Set.Iic (α * μ / s))) := by rw [hpre]
    _ = ((γ₀.prod γ₀).map ψ).real (Set.Iic (α * μ / s)) := by
        simp [Measure.real, Measure.map_apply hψ_meas measurableSet_Iic]
    _ = γ₀.real (Set.Iic (α * μ / s)) := by rw [hmap_ψ]
    _ = probit (α * μ / s) := by
        rw [probit_def, ProbabilityTheory.cdf_eq_real]

/-- Exact single-component binary probit predictive integral:
`∫ z, Φ(√(π / 8) z) d𝒩(μ_j, v_j)(z) = Φ(μ_j / √(8 / π + v_j))`. -/
theorem integral_probitApprox_condPredMeasure {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (Y : Fin n → ℝ) (x_tilde : Fin p → ℝ) :
    ∫ z, probitApprox z ∂(condPredMeasure p γ X_L Y x_tilde) =
      probit
        (condPredMean p γ X_L Y x_tilde /
          Real.sqrt (8 / Real.pi + condPredVar p γ X_L x_tilde)) := by
  rw [condPredMeasure_def]
  have hconv :
      ∫ z, probitApprox z
          ∂(ProbabilityTheory.gaussianReal (condPredMean p γ X_L Y x_tilde)
            (condPredVar p γ X_L x_tilde).toNNReal) =
        probit
          (Real.sqrt (Real.pi / 8) * condPredMean p γ X_L Y x_tilde /
            Real.sqrt
              (1 + (Real.sqrt (Real.pi / 8)) ^ 2 *
                ((condPredVar p γ X_L x_tilde).toNNReal : ℝ))) := by
    simpa [probitApprox_def] using
      integral_probit_mul_gaussianReal (Real.sqrt (Real.pi / 8))
        (condPredMean p γ X_L Y x_tilde) (condPredVar p γ X_L x_tilde).toNNReal
  rw [hconv]
  congr 1
  have hv_nonneg : 0 ≤ condPredVar p γ X_L x_tilde := (condPredVar_pos p hγ X_L x_tilde).le
  have hcoe : ((condPredVar p γ X_L x_tilde).toNNReal : ℝ) = condPredVar p γ X_L x_tilde :=
    Real.coe_toNNReal _ hv_nonneg
  have hpi_div_nonneg : 0 ≤ Real.pi / 8 := by positivity
  have hpi_div_pos : 0 < Real.pi / 8 := by positivity
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq_pi : (Real.sqrt (Real.pi / 8)) ^ 2 = Real.pi / 8 := Real.sq_sqrt hpi_div_nonneg
  have hsqrt_prod :
      Real.sqrt (1 + (Real.pi / 8) * condPredVar p γ X_L x_tilde) =
        Real.sqrt (Real.pi / 8) * Real.sqrt (8 / Real.pi + condPredVar p γ X_L x_tilde) := by
    rw [← Real.sqrt_mul hpi_div_nonneg]
    congr 1
    field_simp [hpi_ne]
  rw [hcoe, hsq_pi, hsqrt_prod, mul_div_mul_left _ _ (Real.sqrt_pos.mpr hpi_div_pos).ne']

/-- Exact closed-form binary classification predictive probability under the MacKay–Spiegelhalter
probit link approximation `s(ξ) ≈ Φ(√(π / 8) ξ)`. -/
theorem binaryProbitPredictive_eq {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) {γ : ℝ} (hγ : γ ≠ 0)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ)
    (x_tilde₀ : Fin (arch.d 0) → ℝ) :
    posteriorClassProb prior γ X₁ Y x_tilde₀ probitApprox =
      ∑ j : Fin J,
        posteriorWeight prior γ X₁ Y j *
          probit
            (condPredMean (arch.d (Fin.last L)) γ
                (forwardBatch arch (prior.candidates j) X₁) Y
                (forwardFeatures arch (prior.candidates j) x_tilde₀) /
              Real.sqrt
                (8 / Real.pi +
                  condPredVar (arch.d (Fin.last L)) γ
                    (forwardBatch arch (prior.candidates j) X₁)
                    (forwardFeatures arch (prior.candidates j) x_tilde₀))) := by
  rw [posteriorClassProb_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [condClassProb_def, ← condPredMeasure_def]
  exact integral_probitApprox_condPredMeasure (arch.d (Fin.last L)) hγ
    (forwardBatch arch (prior.candidates j) X₁) Y
    (forwardFeatures arch (prior.candidates j) x_tilde₀)

/-! ### Multi-Class Classification, Softmax–Sigmoid Identity, and Mean-Field Approximation -/

/-- Exact algebraic identity expressing multi-class `Finset.softmax` in terms of pairwise logistic
sigmoids: `(Finset.univ : Finset (Fin K)).softmax z k =
(2 - K + ∑_{r ≠ k} 1 / sigmoid(z_k - z_r))⁻¹` (Appendix A.2, line 298). -/
theorem softmax_eq_inv_sigmoid_sum {K : ℕ} (z : Fin K → ℝ) (k : Fin K) :
    (Finset.univ : Finset (Fin K)).softmax z k =
      (2 - (K : ℝ) + ∑ r ∈ Finset.univ.erase k, (Real.sigmoid (z k - z r))⁻¹)⁻¹ := by
  have hterm : ∀ r : Fin K,
      (Real.sigmoid (z k - z r))⁻¹ = 1 + Real.exp (z r) / Real.exp (z k) := by
    intro r
    rw [Real.sigmoid_def, inv_inv, neg_sub, Real.exp_sub]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div]
  have hK1 : 1 ≤ K := Nat.succ_le_of_lt (Fin.pos k)
  rw [Nat.cast_sub hK1, Nat.cast_one]
  have hexp_ne : Real.exp (z k) ≠ 0 := (Real.exp_pos (z k)).ne'
  have hsum_split :
      Real.exp (z k) + ∑ r ∈ Finset.univ.erase k, Real.exp (z r) =
        ∑ r : Fin K, Real.exp (z r) :=
    Finset.add_sum_erase Finset.univ (fun r => Real.exp (z r)) (Finset.mem_univ k)
  have hinner :
      2 - (K : ℝ) + ((K : ℝ) - 1 + (∑ r ∈ Finset.univ.erase k, Real.exp (z r)) / Real.exp (z k)) =
        (∑ r : Fin K, Real.exp (z r)) / Real.exp (z k) := by
    calc
      2 - (K : ℝ) + ((K : ℝ) - 1 + (∑ r ∈ Finset.univ.erase k, Real.exp (z r)) / Real.exp (z k))
        = 1 + (∑ r ∈ Finset.univ.erase k, Real.exp (z r)) / Real.exp (z k) := by ring
      _ = (Real.exp (z k) + ∑ r ∈ Finset.univ.erase k, Real.exp (z r)) / Real.exp (z k) := by
            field_simp [hexp_ne]
      _ = (∑ r : Fin K, Real.exp (z r)) / Real.exp (z k) := by rw [hsum_split]
  rw [hinner, inv_div, Finset.softmax_apply]

/-- Conditional bivariate Gaussian distribution `π(k, r)` of the class-`k` and class-`r` readout
logits `(w^{(k)⊤} x̃_L, w^{(r)⊤} x̃_L)` conditioned on `(X_1, Y, Θ^(j))` under independent column
priors `w^{(r)} ~ 𝒩(0, p⁻¹ I_p)` and multi-class targets `Y_mc ∈ ℝ^{K × n}` (Appendix A.2,
lines 299–301, obtained from Eq. (6)). -/
def multiclassPairLaw {n K : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ)
    (Y_mc : Fin K → Fin n → ℝ) (x_tilde : Fin p → ℝ) (k r : Fin K) : Measure (ℝ × ℝ) :=
  (ProbabilityTheory.gaussianReal (condPredMean p γ X_L (Y_mc k) x_tilde)
    ((condPredVar p γ X_L x_tilde - γ ^ 2).toNNReal)).prod
  (ProbabilityTheory.gaussianReal (condPredMean p γ X_L (Y_mc r) x_tilde)
    ((condPredVar p γ X_L x_tilde - γ ^ 2).toNNReal))

theorem multiclassPairLaw_def {n K : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ)
    (Y_mc : Fin K → Fin n → ℝ) (x_tilde : Fin p → ℝ) (k r : Fin K) :
    multiclassPairLaw p γ X_L Y_mc x_tilde k r =
      (ProbabilityTheory.gaussianReal (condPredMean p γ X_L (Y_mc k) x_tilde)
        ((condPredVar p γ X_L x_tilde - γ ^ 2).toNNReal)).prod
      (ProbabilityTheory.gaussianReal (condPredMean p γ X_L (Y_mc r) x_tilde)
        ((condPredVar p γ X_L x_tilde - γ ^ 2).toNNReal)) := (rfl)

theorem isProbabilityMeasure_multiclassPairLaw {n K : ℕ} (p : ℕ) (γ : ℝ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (Y_mc : Fin K → Fin n → ℝ)
    (x_tilde : Fin p → ℝ) (k r : Fin K) :
    IsProbabilityMeasure (multiclassPairLaw p γ X_L Y_mc x_tilde k r) := by
  rw [multiclassPairLaw_def]
  infer_instance

/-- Single-component mean-field multi-class predictive class probability
`(2 - K + ∑_{r ≠ k} 1 / 𝔼_{π(k, r)}[sigmoid(z_k - z_r)])⁻¹` (Appendix A.2, line 299). -/
def multiclassMeanFieldComponent {n K : ℕ} (p : ℕ) (γ : ℝ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (Y_mc : Fin K → Fin n → ℝ)
    (x_tilde : Fin p → ℝ) (k : Fin K) : ℝ :=
  (2 - (K : ℝ) +
    ∑ r ∈ Finset.univ.erase k,
      (∫ q, Real.sigmoid (q.1 - q.2) ∂(multiclassPairLaw p γ X_L Y_mc x_tilde k r))⁻¹)⁻¹

theorem multiclassMeanFieldComponent_def {n K : ℕ} (p : ℕ) (γ : ℝ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (Y_mc : Fin K → Fin n → ℝ)
    (x_tilde : Fin p → ℝ) (k : Fin K) :
    multiclassMeanFieldComponent p γ X_L Y_mc x_tilde k =
      (2 - (K : ℝ) +
        ∑ r ∈ Finset.univ.erase k,
          (∫ q, Real.sigmoid (q.1 - q.2) ∂(multiclassPairLaw p γ X_L Y_mc x_tilde k r))⁻¹)⁻¹ :=
  (rfl)

private lemma integral_sigmoid_sub_pos_and_le_one (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] :
    0 < ∫ q, Real.sigmoid (q.1 - q.2) ∂μ ∧ ∫ q, Real.sigmoid (q.1 - q.2) ∂μ ≤ 1 := by
  have hmeas : Measurable fun q : ℝ × ℝ => Real.sigmoid (q.1 - q.2) := by
    simp only [Real.sigmoid_def]
    fun_prop
  have hint : Integrable (fun q : ℝ × ℝ => Real.sigmoid (q.1 - q.2)) μ :=
    Integrable.of_mem_Icc 0 1 hmeas.aemeasurable
      (Filter.Eventually.of_forall fun q =>
        ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩)
  refine ⟨?_, ?_⟩
  · exact (MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun q => Real.sigmoid_nonneg _) hint).mpr (by
        have hsupp : Function.support (fun q : ℝ × ℝ => Real.sigmoid (q.1 - q.2)) = Set.univ :=
          Set.eq_univ_of_forall fun q => (Real.sigmoid_pos _).ne'
        rw [hsupp]
        simp)
  · calc
      ∫ q, Real.sigmoid (q.1 - q.2) ∂μ ≤ ∫ _, (1 : ℝ) ∂μ :=
        MeasureTheory.integral_mono hint (integrable_const 1) fun q => Real.sigmoid_le_one _
      _ = 1 := by simp

/-- Every single-component mean-field multi-class probability lies strictly in `(0, 1]`. -/
theorem multiclassMeanFieldComponent_pos_and_le_one {n K : ℕ} (p : ℕ) (γ : ℝ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (Y_mc : Fin K → Fin n → ℝ)
    (x_tilde : Fin p → ℝ) (k : Fin K) :
    0 < multiclassMeanFieldComponent p γ X_L Y_mc x_tilde k ∧
      multiclassMeanFieldComponent p γ X_L Y_mc x_tilde k ≤ 1 := by
  rw [multiclassMeanFieldComponent_def]
  have hterm_ge_one : ∀ r ∈ Finset.univ.erase k,
      1 ≤ (∫ q, Real.sigmoid (q.1 - q.2) ∂(multiclassPairLaw p γ X_L Y_mc x_tilde k r))⁻¹ := by
    intro r _
    have := isProbabilityMeasure_multiclassPairLaw p γ X_L Y_mc x_tilde k r
    obtain ⟨hpos, hle⟩ :=
      integral_sigmoid_sub_pos_and_le_one (multiclassPairLaw p γ X_L Y_mc x_tilde k r)
    exact one_le_inv₀ hpos |>.mpr hle
  have hsum_ge :
      (K : ℝ) - 1 ≤ ∑ r ∈ Finset.univ.erase k,
        (∫ q, Real.sigmoid (q.1 - q.2) ∂(multiclassPairLaw p γ X_L Y_mc x_tilde k r))⁻¹ := by
    have hK1 : 1 ≤ K := Nat.succ_le_of_lt (Fin.pos k)
    calc
      (K : ℝ) - 1 = ∑ _r ∈ Finset.univ.erase k, (1 : ℝ) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hK1, Nat.cast_one]
      _ ≤ ∑ r ∈ Finset.univ.erase k,
            (∫ q, Real.sigmoid (q.1 - q.2) ∂(multiclassPairLaw p γ X_L Y_mc x_tilde k r))⁻¹ :=
        Finset.sum_le_sum hterm_ge_one
  have hden_ge :
      1 ≤ 2 - (K : ℝ) + ∑ r ∈ Finset.univ.erase k,
        (∫ q, Real.sigmoid (q.1 - q.2) ∂(multiclassPairLaw p γ X_L Y_mc x_tilde k r))⁻¹ := by
    linarith
  have hden_pos :
      0 < 2 - (K : ℝ) + ∑ r ∈ Finset.univ.erase k,
        (∫ q, Real.sigmoid (q.1 - q.2) ∂(multiclassPairLaw p γ X_L Y_mc x_tilde k r))⁻¹ := by
    linarith
  exact ⟨inv_pos.mpr hden_pos, inv_le_one_of_one_le₀ hden_ge⟩

/-- Zero-variance recovery: at `x_tilde = 0` (where the logit variance vanishes and each class
logit concentrates at `0`), `multiclassMeanFieldComponent` equals exact uniform `Finset.softmax`. -/
theorem multiclassMeanFieldComponent_zero_x_tilde {n K : ℕ} (p : ℕ) (γ : ℝ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (Y_mc : Fin K → Fin n → ℝ) (k : Fin K) :
    multiclassMeanFieldComponent p γ X_L Y_mc 0 k =
      (Finset.univ : Finset (Fin K)).softmax 0 k := by
  have hmean : ∀ r : Fin K, condPredMean p γ X_L (Y_mc r) 0 = 0 := fun r => by
    simp [condPredMean_def]
  have hvar : (condPredVar p γ X_L 0 - γ ^ 2).toNNReal = 0 := by
    simp [condPredVar_def]
  have hpair : ∀ r : Fin K,
      multiclassPairLaw p γ X_L Y_mc 0 k r = Measure.dirac ((0 : ℝ), (0 : ℝ)) := by
    intro r
    rw [multiclassPairLaw_def, hmean k, hmean r, hvar, ProbabilityTheory.gaussianReal_zero_var,
      Measure.dirac_prod_dirac]
  rw [multiclassMeanFieldComponent_def, softmax_eq_inv_sigmoid_sum 0 k]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hpair r, integral_dirac]
  simp

/-- Multi-class marginal likelihood `∏_{r=1}^K ℒ(X_L; Y^{(r)})` under independent column priors
`w^{(r)} ~ 𝒩(0, p⁻¹ I_p)` across the `K` target columns `Y_mc : Fin K → Fin n → ℝ`. -/
def multiclassMarginalLikelihood {n K : ℕ} (p : ℕ) (γ : ℝ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (Y_mc : Fin K → Fin n → ℝ) : ℝ :=
  ∏ r : Fin K, marginalLikelihood p γ X_L (Y_mc r)

theorem multiclassMarginalLikelihood_def {n K : ℕ} (p : ℕ) (γ : ℝ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (Y_mc : Fin K → Fin n → ℝ) :
    multiclassMarginalLikelihood p γ X_L Y_mc =
      ∏ r : Fin K, marginalLikelihood p γ X_L (Y_mc r) := (rfl)

theorem multiclassMarginalLikelihood_pos {n K : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (Y_mc : Fin K → Fin n → ℝ) :
    0 < multiclassMarginalLikelihood p γ X_L Y_mc :=
  Finset.prod_pos fun r _ => marginalLikelihood_pos p hγ X_L (Y_mc r)

/-- Multi-class marginal data evidence `∑_{j=1}^J ρ_j ∏_{r=1}^K ℒ(X_L(Θ^(j)); Y^{(r)})`. -/
def multiclassEvidence {L J n K : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) (γ : ℝ)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y_mc : Fin K → Fin n → ℝ) : ℝ :=
  ∑ j : Fin J,
    (prior.weights.weights j : ℝ) *
      multiclassMarginalLikelihood (arch.d (Fin.last L)) γ
        (forwardBatch arch (prior.candidates j) X₁) Y_mc

theorem multiclassEvidence_def {L J n K : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) (γ : ℝ)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y_mc : Fin K → Fin n → ℝ) :
    multiclassEvidence prior γ X₁ Y_mc =
      ∑ j : Fin J,
        (prior.weights.weights j : ℝ) *
          multiclassMarginalLikelihood (arch.d (Fin.last L)) γ
            (forwardBatch arch (prior.candidates j) X₁) Y_mc := (rfl)

theorem multiclassEvidence_pos {L J n K : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) {γ : ℝ} (hγ : γ ≠ 0)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y_mc : Fin K → Fin n → ℝ) :
    0 < multiclassEvidence prior γ X₁ Y_mc := by
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin J, 0 < prior.weights.weights j := by
    by_contra h
    push Not at h
    have hzero : ∀ j : Fin J, prior.weights.weights j = 0 :=
      fun j => le_antisymm (h j) bot_le
    have hsum := prior.weights.total_of_fintype
    simp [hzero] at hsum
  rw [multiclassEvidence_def]
  refine Finset.sum_pos' (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · exact mul_nonneg (NNReal.coe_nonneg _)
      (multiclassMarginalLikelihood_pos _ hγ _ Y_mc).le
  · exact mul_pos (NNReal.coe_pos.mpr hj₀)
      (multiclassMarginalLikelihood_pos _ hγ _ Y_mc)

/-- Multi-class posterior weight `ℙ(Θ^(j) | X_1, Y)` over `J` interior parameter candidates. -/
def multiclassPosteriorWeight {L J n K : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) (γ : ℝ)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y_mc : Fin K → Fin n → ℝ) (j : Fin J) : ℝ :=
  ((prior.weights.weights j : ℝ) *
      multiclassMarginalLikelihood (arch.d (Fin.last L)) γ
        (forwardBatch arch (prior.candidates j) X₁) Y_mc) /
    multiclassEvidence prior γ X₁ Y_mc

theorem multiclassPosteriorWeight_def {L J n K : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) (γ : ℝ)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y_mc : Fin K → Fin n → ℝ) (j : Fin J) :
    multiclassPosteriorWeight prior γ X₁ Y_mc j =
      ((prior.weights.weights j : ℝ) *
          multiclassMarginalLikelihood (arch.d (Fin.last L)) γ
            (forwardBatch arch (prior.candidates j) X₁) Y_mc) /
        multiclassEvidence prior γ X₁ Y_mc := (rfl)

theorem multiclassPosteriorWeight_nonneg {L J n K : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) {γ : ℝ} (hγ : γ ≠ 0)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y_mc : Fin K → Fin n → ℝ) (j : Fin J) :
    0 ≤ multiclassPosteriorWeight prior γ X₁ Y_mc j :=
  div_nonneg
    (mul_nonneg (NNReal.coe_nonneg _) (multiclassMarginalLikelihood_pos _ hγ _ Y_mc).le)
    (multiclassEvidence_pos prior hγ X₁ Y_mc).le

theorem sum_multiclassPosteriorWeight_eq_one {L J n K : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) {γ : ℝ} (hγ : γ ≠ 0)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y_mc : Fin K → Fin n → ℝ) :
    ∑ j : Fin J, multiclassPosteriorWeight prior γ X₁ Y_mc j = 1 := by
  simp_rw [multiclassPosteriorWeight_def, ← Finset.sum_div, ← multiclassEvidence_def]
  exact div_self (multiclassEvidence_pos prior hγ X₁ Y_mc).ne'

/-- Posterior-weighted multi-class mean-field predictive class probability approximation
`∑_{j=1}^J ℙ(Θ^(j) | X_1, Y) (2 - K + ∑_{r ≠ k} 1 / 𝔼_{π_j(k,r)}[sigmoid(z_k - z_r)])⁻¹`
evaluated at test input `x_tilde₀` (Appendix A.2, lines 299–301). -/
def multiclassMeanFieldApprox {L J n K : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) (γ : ℝ)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y_mc : Fin K → Fin n → ℝ)
    (x_tilde₀ : Fin (arch.d 0) → ℝ) (k : Fin K) : ℝ :=
  ∑ j : Fin J,
    multiclassPosteriorWeight prior γ X₁ Y_mc j *
      multiclassMeanFieldComponent (arch.d (Fin.last L)) γ
        (forwardBatch arch (prior.candidates j) X₁) Y_mc
        (forwardFeatures arch (prior.candidates j) x_tilde₀) k

theorem multiclassMeanFieldApprox_def {L J n K : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) (γ : ℝ)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y_mc : Fin K → Fin n → ℝ)
    (x_tilde₀ : Fin (arch.d 0) → ℝ) (k : Fin K) :
    multiclassMeanFieldApprox prior γ X₁ Y_mc x_tilde₀ k =
      ∑ j : Fin J,
        multiclassPosteriorWeight prior γ X₁ Y_mc j *
          multiclassMeanFieldComponent (arch.d (Fin.last L)) γ
            (forwardBatch arch (prior.candidates j) X₁) Y_mc
            (forwardFeatures arch (prior.candidates j) x_tilde₀) k := (rfl)

/-- For any `γ ≠ 0`, the posterior-weighted multi-class mean-field predictive probability lies
strictly in `(0, 1]`. -/
theorem multiclassMeanFieldApprox_mem_Ioc {L J n K : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) {γ : ℝ} (hγ : γ ≠ 0)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y_mc : Fin K → Fin n → ℝ)
    (x_tilde₀ : Fin (arch.d 0) → ℝ) (k : Fin K) :
    multiclassMeanFieldApprox prior γ X₁ Y_mc x_tilde₀ k ∈ Set.Ioc 0 1 := by
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin J, 0 < prior.weights.weights j := by
    by_contra h
    push Not at h
    have hzero : ∀ j : Fin J, prior.weights.weights j = 0 :=
      fun j => le_antisymm (h j) bot_le
    have hsum := prior.weights.total_of_fintype
    simp [hzero] at hsum
  have hw₀_pos : 0 < multiclassPosteriorWeight prior γ X₁ Y_mc j₀ := by
    rw [multiclassPosteriorWeight_def]
    exact div_pos
      (mul_pos (NNReal.coe_pos.mpr hj₀) (multiclassMarginalLikelihood_pos _ hγ _ Y_mc))
      (multiclassEvidence_pos prior hγ X₁ Y_mc)
  rw [multiclassMeanFieldApprox_def]
  refine ⟨?_, ?_⟩
  · refine Finset.sum_pos' (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · exact mul_nonneg (multiclassPosteriorWeight_nonneg prior hγ X₁ Y_mc j)
        (multiclassMeanFieldComponent_pos_and_le_one _ γ _ Y_mc _ k).1.le
    · exact mul_pos hw₀_pos (multiclassMeanFieldComponent_pos_and_le_one _ γ _ Y_mc _ k).1
  · calc
      ∑ j : Fin J,
          multiclassPosteriorWeight prior γ X₁ Y_mc j *
            multiclassMeanFieldComponent (arch.d (Fin.last L)) γ
              (forwardBatch arch (prior.candidates j) X₁) Y_mc
              (forwardFeatures arch (prior.candidates j) x_tilde₀) k
        ≤ ∑ j : Fin J, multiclassPosteriorWeight prior γ X₁ Y_mc j * 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left
            (multiclassMeanFieldComponent_pos_and_le_one _ γ _ Y_mc _ k).2
            (multiclassPosteriorWeight_nonneg prior hγ X₁ Y_mc j)
      _ = 1 := by simp [sum_multiclassPosteriorWeight_eq_one prior hγ X₁ Y_mc]

end Papers.arxiv_2501_11773

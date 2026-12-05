module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua A. McGinnis, Xinbo Li, Toshiyuki
   Ogawa, Yoichiro Mori, "Isochronal Phase Reduction and Speed Correction of a Pulse in a
   Stochastic Kinematic Model", arXiv:2508.09455 (v1), https://arxiv.org/abs/2508.09455v1, DOI:
   https://doi.org/10.1137/25m1787720. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.BrownianMotion.Basic

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Reduced Phase Process Laws, Truncation Error, and Empirical Velocity Statistics

Exact Gaussian laws, mean, and variance of the reduced isochronal stochastic phase process `π_*`,
spectral truncation error bounds and the cross-term discrepancy counterexample, finite-horizon
empirical drift velocity laws, discretization-drift baseline subtraction, Monte Carlo sample
complexity, and ordinary least-squares quadratic drift estimation `a σ²`.

## Main declarations

* **Reduced phase process**: `reducedPhaseDrift`, `reducedPhaseVarCoeffSq`,
  `reducedPhaseVarCoeffSq_nonneg`, `reducedPhaseProcess`, `reducedPhaseProcess_zero_ae`,
  `hasLaw_reducedPhaseProcess`, `integral_reducedPhaseProcess`, `variance_reducedPhaseProcess`.
* **Spectral truncation and SDE error bounds**: `exists_nat_tsum_tail_lt`,
  `abs_drift_truncation_error_le`, `abs_drift_truncation_error_lt`,
  `abs_diffusion_truncation_error_lt`, `reducedPhase_coeff_truncation_bounds`,
  `line997_printed_cross_bound_false`.
* **Empirical velocity, baseline subtraction, and sample complexity**: `empiricalDriftVelocity`,
  `baselineCorrectedVelocity`, `baselineCorrectedVelocity_cancel_discretizationDrift`,
  `sampleAverageVelocity`, `sampleComplexity_var_lt_iff`,
  `hasLaw_empiricalDriftVelocity_reducedPhaseProcess`,
  `integral_empiricalDriftVelocity_reducedPhaseProcess`,
  `variance_empiricalDriftVelocity_reducedPhaseProcess`,
  `sqrt_variance_empiricalDriftVelocity_reducedPhaseProcess`, `hasLaw_sampleAverageVelocity`,
  `integral_sampleAverageVelocity`, `variance_sampleAverageVelocity`,
  `variance_sampleAverageVelocity_lt_sq_iff`.
* **Least-squares quadratic drift estimation**: `quadraticFitError`,
  `leastSquaresQuadraticCoeff`, `quadraticFitError_eq_min_add_sq`,
  `quadraticFitError_leastSquares_le`, `quadraticFitError_eq_leastSquares_iff`,
  `leastSquaresQuadraticCoeff_exact`, `scalarExperimentSigmaGrid`,
  `exists_scalarExperimentSigmaGrid_ne_zero`,
  `quadraticFitError_scalarExperimentSigmaGrid_min_iff`,
  `leastSquaresQuadraticCoeff_scalarExperimentSigmaGrid_exact`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2508.09455v1`): direction truncation
(lines 908–912), `\label{Stats}` (976–992),
truncation remarks (996–999), empirical drift & sample complexity (1046–1057), predicted standard
deviation (1141–1142), and `\label{The Sigma}` & least-squares `a σ²` fit (1063–1066, 1131–1133).

## Formalization Notes
* On `main.tex` line 997, `\lim_{m\to\infty}\lim_{T\to\infty}
  |\nu(T_S, n) - \mu(T, m)| < \sigma` mixes `\nu` with `\mu` instead of `\nu(T, m)` (cf. line 998);
  see `reducedPhase_coeff_truncation_bounds` and `line997_printed_cross_bound_false`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2508_09455

open MeasureTheory Filter Finset ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory

private lemma hasLaw_finsetSum_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Finset ι} {X : ι → Ω → ℝ} {m : ι → ℝ} {v : ι → ℝ≥0}
    (hLaw : ∀ i ∈ s, HasLaw (X i) (gaussianReal (m i) (v i)) P)
    (hInd : iIndepFun (s.restrict X) P) :
    HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i)) P where
  aemeasurable := Finset.aemeasurable_fun_sum s fun i hi ↦ (hLaw i hi).aemeasurable
  map_eq := Measure.ext_of_charFun <| funext fun z ↦ by
    rw [hInd.charFun_map_fun_finsetSum_eq_prod (fun i hi ↦ (hLaw i hi).aemeasurable),
      Finset.prod_apply, charFun_gaussianReal, Finset.prod_congr rfl fun i hi ↦ by
        rw [(hLaw i hi).map_eq, charFun_gaussianReal], ← Complex.exp_sum]
    congr 1
    simp only [Complex.ofReal_sum, NNReal.coe_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.sum_div]

private lemma iIndepFun_restrict_of_comp {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ι → Ω → ℝ} (c : ι → ℝ) (s : Finset ι) (hind : iIndepFun W P) :
    iIndepFun (s.restrict (fun i ω ↦ c i * W i ω)) P :=
  (hind.comp (fun i x ↦ c i * x) (fun _ ↦ by fun_prop)).restrict s

/-! ### 1. Reduced stochastic phase process -/

/-- Approximate reduced phase drift coefficient `S(T_s) = (1/2) ∑_{k = 0}^{n₂} R_k(T_s)`. -/
def reducedPhaseDrift (R : ℕ → ℝ) (n₂ : ℕ) : ℝ := (1 / 2) * ∑ k ∈ Finset.range (n₂ + 1), R k

theorem reducedPhaseDrift_def (R : ℕ → ℝ) (n₂ : ℕ) :
    reducedPhaseDrift R n₂ = (1 / 2) * ∑ k ∈ Finset.range (n₂ + 1), R k := rfl

/-- Squared diffusion norm `ν^2 = ∑_{k = 0}^n (S_{2k}^2 + S_{2k+1}^2)`. -/
def reducedPhaseVarCoeffSq (S_coeff : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((S_coeff (2 * k)) ^ 2 + (S_coeff (2 * k + 1)) ^ 2)

theorem reducedPhaseVarCoeffSq_def (S_coeff : ℕ → ℝ) (n : ℕ) :
    reducedPhaseVarCoeffSq S_coeff n =
      ∑ k ∈ Finset.range (n + 1), ((S_coeff (2 * k)) ^ 2 + (S_coeff (2 * k + 1)) ^ 2) := rfl

/-- Nonnegativity of the squared diffusion norm `reducedPhaseVarCoeffSq`. -/
theorem reducedPhaseVarCoeffSq_nonneg (S_coeff : ℕ → ℝ) (n : ℕ) :
    0 ≤ reducedPhaseVarCoeffSq S_coeff n :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Integrated reduced isochronal stochastic phase process `π_*(t)`. -/
def reducedPhaseProcess {Ω : Type*} (θ₀ σ S : ℝ) (S_coeff : ℕ → ℝ) (n : ℕ)
    (W : ℕ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  θ₀ + σ ^ 2 * S * (t : ℝ) + σ * ∑ k ∈ Finset.range (n + 1),
    (S_coeff (2 * k) * W (2 * k) t ω + S_coeff (2 * k + 1) * W (2 * k + 1) t ω)

theorem reducedPhaseProcess_def {Ω : Type*} (θ₀ σ S : ℝ) (S_coeff : ℕ → ℝ) (n : ℕ)
    (W : ℕ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    reducedPhaseProcess θ₀ σ S S_coeff n W t ω = θ₀ + σ ^ 2 * S * (t : ℝ) +
      σ * ∑ k ∈ Finset.range (n + 1),
        (S_coeff (2 * k) * W (2 * k) t ω + S_coeff (2 * k + 1) * W (2 * k + 1) t ω) := rfl

private lemma reducedPhaseSum_eq_range {Ω : Type*} (σ : ℝ) (S_coeff : ℕ → ℝ) (n : ℕ)
    (W : ℕ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    σ * (∑ k ∈ Finset.range (n + 1),
        (S_coeff (2 * k) * W (2 * k) t ω + S_coeff (2 * k + 1) * W (2 * k + 1) t ω)) =
      ∑ j ∈ Finset.range (2 * (n + 1)), (σ * S_coeff j) * W j t ω := by
  induction n with
  | zero => rw [show 2 * (0 + 1) = 0 + 1 + 1 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih,
      show 2 * (n + 1 + 1) = 2 * (n + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]; ring

private lemma sum_sq_reducedPhaseCoeff (σ : ℝ) (S_coeff : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (2 * (n + 1)), (σ * S_coeff j) ^ 2) =
      σ ^ 2 * reducedPhaseVarCoeffSq S_coeff n := by
  rw [reducedPhaseVarCoeffSq_def]
  induction n with
  | zero => rw [show 2 * (0 + 1) = 0 + 1 + 1 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
  | succ n ih => rw [show 2 * (n + 1 + 1) = 2 * (n + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ _ (n + 1)]; ring

/-- At `t = 0`, `reducedPhaseProcess` equals the initial phase `θ₀` almost surely. -/
@[simp]
theorem reducedPhaseProcess_zero_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ₀ σ S : ℝ) (S_coeff : ℕ → ℝ) (n : ℕ) {W : ℕ → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsPreBrownianReal (W j) P) :
    reducedPhaseProcess θ₀ σ S S_coeff n W 0 =ᵐ[P] Function.const Ω θ₀ := by
  filter_upwards [ae_ball_iff (Finset.countable_toSet _) |>.2
    fun j (_ : j ∈ Finset.range (2 * (n + 1))) ↦ (hW j).eval_zero_ae_eq_zero] with ω hω
  rw [reducedPhaseProcess_def, reducedPhaseSum_eq_range]
  simp only [NNReal.coe_zero, mul_zero, add_zero, Function.const_apply]
  rw [Finset.sum_eq_zero fun j hj ↦ by rw [hω j hj, mul_zero], add_zero]

section ReducedPhaseLaws
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Exact Gaussian law `𝒩(θ₀ + σ^2 S t, σ^2 ν^2 t)` of `reducedPhaseProcess` at time `t`. -/
theorem hasLaw_reducedPhaseProcess (θ₀ σ S : ℝ) (S_coeff : ℕ → ℝ) (n : ℕ)
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsPreBrownianReal (W j) P) {t : ℝ≥0}
    (hind : iIndepFun (fun j ω ↦ W j t ω) P) :
    HasLaw (reducedPhaseProcess θ₀ σ S S_coeff n W t)
      (gaussianReal (θ₀ + σ ^ 2 * S * (t : ℝ))
        (NNReal.mk (σ ^ 2 * reducedPhaseVarCoeffSq S_coeff n * (t : ℝ))
          (mul_nonneg (mul_nonneg (sq_nonneg σ) (reducedPhaseVarCoeffSq_nonneg S_coeff n))
            t.coe_nonneg))) P := by
  rw [show reducedPhaseProcess θ₀ σ S S_coeff n W t = fun ω ↦ (θ₀ + σ ^ 2 * S * (t : ℝ)) +
      ∑ j ∈ Finset.range (2 * (n + 1)), (σ * S_coeff j) * W j t ω by
    ext ω; rw [reducedPhaseProcess_def, reducedPhaseSum_eq_range]]
  have hLawTerm (j : ℕ) (_ : j ∈ Finset.range (2 * (n + 1))) :
      HasLaw (fun ω ↦ (σ * S_coeff j) * W j t ω)
        (gaussianReal 0 (NNReal.mk ((σ * S_coeff j) ^ 2) (sq_nonneg _) * t)) P := by
    simpa using gaussianReal_const_mul ((hW j).hasLaw_eval t) (σ * S_coeff j)
  convert gaussianReal_const_add (hasLaw_finsetSum_gaussianReal hLawTerm
    (iIndepFun_restrict_of_comp (fun j ↦ σ * S_coeff j) (Finset.range (2 * (n + 1))) hind))
    (θ₀ + σ ^ 2 * S * (t : ℝ)) using 2
  · simp
  · ext; push_cast; rw [← Finset.sum_mul, sum_sq_reducedPhaseCoeff]

/-- Exact expectation `𝔼[π_*(t)] = σ^2 S t + θ₀` of the reduced stochastic phase process. -/
theorem integral_reducedPhaseProcess (θ₀ σ S : ℝ) (S_coeff : ℕ → ℝ) (n : ℕ)
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsPreBrownianReal (W j) P) (t : ℝ≥0) :
    ∫ ω, reducedPhaseProcess θ₀ σ S S_coeff n W t ω ∂P = σ ^ 2 * S * (t : ℝ) + θ₀ := by
  rw [show (fun ω ↦ reducedPhaseProcess θ₀ σ S S_coeff n W t ω) = fun ω ↦
    (θ₀ + σ ^ 2 * S * (t : ℝ)) + ∑ j ∈ Finset.range (2 * (n + 1)), (σ * S_coeff j) * W j t ω from
      funext fun ω ↦ by rw [reducedPhaseProcess_def, reducedPhaseSum_eq_range],
    integral_add (integrable_const _)
      (integrable_finsetSum _ fun j _ ↦ ((hW j).integrable_eval t).const_mul _),
    integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun j _ ↦ ((hW j).integrable_eval t).const_mul _,
    Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, (hW j).integral_eval t, mul_zero]]
  ring

/-- Exact variance `Var[π_*(t)] = t σ^2 ν^2` of `reducedPhaseProcess`. -/
theorem variance_reducedPhaseProcess (θ₀ σ S : ℝ) (S_coeff : ℕ → ℝ) (n : ℕ)
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsPreBrownianReal (W j) P) {t : ℝ≥0}
    (hind : iIndepFun (fun j ω ↦ W j t ω) P) :
    variance (reducedPhaseProcess θ₀ σ S S_coeff n W t) P =
      (t : ℝ) * σ ^ 2 * reducedPhaseVarCoeffSq S_coeff n := by
  rw [(hasLaw_reducedPhaseProcess θ₀ σ S S_coeff n hW hind).variance_eq, variance_id_gaussianReal]
  simp only [NNReal.coe_mk]; ring

end ReducedPhaseLaws

/-! ### 2. Spectral tail truncation, `O(σ³)` SDE error bounds, and cross-term counterexample -/

private lemma tendsto_tsum_nat_add_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun N : ℕ ↦ ∑' k : ℕ, f (k + N)) atTop (𝓝 0) := by
  rw [show (fun N : ℕ ↦ ∑' k : ℕ, f (k + N)) =
    fun N : ℕ ↦ (∑' k : ℕ, f k) - ∑ k ∈ Finset.range N, f k from
      funext fun N ↦ by linarith [hf.sum_add_tsum_nat_add N], ← sub_self (∑' k : ℕ, f k)]
  exact tendsto_const_nhds.sub hf.hasSum.tendsto_sum_nat

/-- Existence of a truncation cutoff `n : ℕ` with both `ℓ¹` and `ℓ²` tails `< δ`. -/
theorem exists_nat_tsum_tail_lt {a : ℕ → ℝ} (ha_nonneg : ∀ k, 0 ≤ a k)
    (ha : Summable a) (ha_sq : Summable (fun k ↦ (a k) ^ 2)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 0 ≤ ∑' k : ℕ, a (k + n + 1) ∧
      ∑' k : ℕ, a (k + n + 1) < δ ∧ ∑' k : ℕ, (a (k + n + 1)) ^ 2 < δ := by
  obtain ⟨n, hn1, hn2⟩ := (((tendsto_tsum_nat_add_zero ha).comp
    (tendsto_add_atTop_nat 1)).eventually (Iio_mem_nhds hδ) |>.and
    (((tendsto_tsum_nat_add_zero ha_sq).comp
      (tendsto_add_atTop_nat 1)).eventually (Iio_mem_nhds hδ))).exists
  exact ⟨n, tsum_nonneg fun k ↦ ha_nonneg (k + n + 1),
    by simpa [add_assoc] using hn1, by simpa [add_assoc] using hn2⟩

/-- Cubic `O(|σ|³)` bound on the SDE drift discrepancy when `|μ_trunc - μ_exact| ≤ |σ|`. -/
theorem abs_drift_truncation_error_le {μ_trunc μ_exact σ : ℝ} (hμ : |μ_trunc - μ_exact| ≤ |σ|) :
    |σ ^ 2 * μ_trunc - σ ^ 2 * μ_exact| ≤ |σ| ^ 3 := by
  rw [← mul_sub, abs_mul, abs_pow]
  exact (mul_le_mul_of_nonneg_left hμ (sq_nonneg |σ|)).trans_eq (by ring)

/-- Strict `σ³` bound on the SDE drift discrepancy when `|μ_trunc - μ_exact| < σ`. -/
theorem abs_drift_truncation_error_lt {μ_trunc μ_exact σ : ℝ} (hμ : |μ_trunc - μ_exact| < σ) :
    |σ ^ 2 * μ_trunc - σ ^ 2 * μ_exact| < σ ^ 3 := by
  have hσ : 0 < σ := (abs_nonneg _).trans_lt hμ
  rw [← mul_sub, abs_mul, abs_of_pos (sq_pos_of_pos hσ)]
  exact (mul_lt_mul_of_pos_left hμ (sq_pos_of_pos hσ)).trans_eq (by ring)

/-- Strict `σ²` bound on the SDE diffusion discrepancy when `|ν_trunc - ν_exact| < σ`. -/
theorem abs_diffusion_truncation_error_lt {ν_trunc ν_exact σ : ℝ} (hν : |ν_trunc - ν_exact| < σ) :
    |σ * ν_trunc - σ * ν_exact| < σ ^ 2 := by
  have hσ : 0 < σ := (abs_nonneg _).trans_lt hν
  rw [← mul_sub, abs_mul, abs_of_pos hσ]
  exact (mul_lt_mul_of_pos_left hν hσ).trans_eq (by ring)

/-- Repaired truncation error bounds on the drift, diffusion amplitude, and variance rate. -/
theorem reducedPhase_coeff_truncation_bounds {μ_trunc μ_exact ν_trunc ν_exact σ : ℝ}
    (hμ : |μ_trunc - μ_exact| < σ) (hν : |ν_trunc - ν_exact| < σ) :
    |σ ^ 2 * μ_trunc - σ ^ 2 * μ_exact| ≤ |σ| ^ 3 ∧
      |σ ^ 2 * μ_trunc - σ ^ 2 * μ_exact| < σ ^ 3 ∧
      |σ * ν_trunc - σ * ν_exact| < σ ^ 2 ∧
      |σ ^ 2 * ν_trunc ^ 2 - σ ^ 2 * ν_exact ^ 2| ≤ |ν_trunc + ν_exact| * σ ^ 3 := by
  have hσ : 0 < σ := (abs_nonneg _).trans_lt hμ
  refine ⟨abs_drift_truncation_error_le (hμ.le.trans (le_abs_self σ)),
    abs_drift_truncation_error_lt hμ, abs_diffusion_truncation_error_lt hν, ?_⟩
  rw [show σ ^ 2 * ν_trunc ^ 2 - σ ^ 2 * ν_exact ^ 2 =
      (ν_trunc + ν_exact) * (σ ^ 2 * (ν_trunc - ν_exact)) by ring,
    abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hσ)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hν.le (sq_nonneg σ))
    (abs_nonneg _)).trans_eq (by ring)

/-- Refutation of `|ν(T_s, n) - μ(T, m)| < σ` (line 997 of `main.tex`, `arXiv:2508.09455v1`)
instantiated directly on `reducedPhaseDrift` and `reducedPhaseVarCoeffSq` at zero truncation error
(`R ≡ 0`, `S_coeff 0 = 2`, `S_coeff (k + 1) = 0`, `n = 0`, `σ = 1 / 2`). -/
theorem line997_printed_cross_bound_false :
    let R : ℕ → ℝ := fun _ ↦ 0
    let S_coeff : ℕ → ℝ := fun k ↦ if k = 0 then 2 else 0
    let μ_val := reducedPhaseDrift R 0
    let ν_val := Real.sqrt (reducedPhaseVarCoeffSq S_coeff 0)
    let σ : ℝ := 1 / 2
    0 < σ ∧ μ_val = 0 ∧ ν_val = 2 ∧
      |μ_val - μ_val| < σ ∧ |ν_val - ν_val| < σ ∧ ¬ |ν_val - μ_val| < σ := by
  dsimp only
  have hμ : reducedPhaseDrift (fun _ ↦ 0) 0 = 0 := by simp [reducedPhaseDrift_def]
  have hν : Real.sqrt (reducedPhaseVarCoeffSq (fun k ↦ if k = 0 then 2 else 0) 0) = 2 := by
    rw [reducedPhaseVarCoeffSq_def]
    simp only [Finset.sum_range_one, mul_zero, ↓reduceIte, zero_add, one_ne_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq (by norm_num)
  rw [hμ, hν]
  exact ⟨by norm_num, rfl, rfl, by norm_num, by norm_num, by norm_num⟩

/-! ### 3. Empirical drift velocity, baseline subtraction, and sample complexity -/

/-- Empirical finite-horizon drift velocity `q(T) = (θ(T) - θ(0)) / T`. -/
def empiricalDriftVelocity {Ω : Type*} (θ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  (θ T ω - θ 0 ω) / (T : ℝ)

theorem empiricalDriftVelocity_def {Ω : Type*} (θ : ℝ≥0 → Ω → ℝ) :
    empiricalDriftVelocity θ = fun T ω ↦ (θ T ω - θ 0 ω) / (T : ℝ) := rfl

@[simp, grind =]
theorem empiricalDriftVelocity_apply {Ω : Type*} (θ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    empiricalDriftVelocity θ T ω = (θ T ω - θ 0 ω) / (T : ℝ) := rfl

/-- Baseline-corrected empirical drift velocity `q_σ(T) - q₀`. -/
def baselineCorrectedVelocity {Ω : Type*} (q : Ω → ℝ) (q₀ : ℝ) (ω : Ω) : ℝ := q ω - q₀

theorem baselineCorrectedVelocity_def {Ω : Type*} (q : Ω → ℝ) (q₀ : ℝ) (ω : Ω) :
    baselineCorrectedVelocity q q₀ ω = q ω - q₀ := rfl

@[simp]
theorem baselineCorrectedVelocity_zero {Ω : Type*} (q : Ω → ℝ) :
    baselineCorrectedVelocity q 0 = q := by ext ω; simp [baselineCorrectedVelocity_def]

/-- Subtracting noiseless baseline drift cancels spurious discretization velocity `v_disc`. -/
theorem baselineCorrectedVelocity_cancel_discretizationDrift {Ω : Type*}
    (θ : ℝ≥0 → Ω → ℝ) (θ₀ v_disc : ℝ) {T : ℝ≥0} (hT : 0 < T) (ω : Ω) :
    baselineCorrectedVelocity
        (empiricalDriftVelocity (fun t ω' ↦ θ t ω' + v_disc * (t : ℝ)) T)
        (((θ₀ + v_disc * (T : ℝ)) - (θ₀ + v_disc * (0 : ℝ≥0))) / (T : ℝ)) ω =
      empiricalDriftVelocity θ T ω := by
  have hTne : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [baselineCorrectedVelocity_def, empiricalDriftVelocity_apply, empiricalDriftVelocity_apply]
  push_cast; field_simp; ring

/-- Sample average `(∑ i : Fin N, trials i ω) / N` across `N` velocity realizations. -/
def sampleAverageVelocity {Ω : Type*} (N : ℕ) (trials : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i : Fin N, trials i ω) / (N : ℝ)

theorem sampleAverageVelocity_def {Ω : Type*} (N : ℕ) (trials : Fin N → Ω → ℝ) :
    sampleAverageVelocity N trials = fun ω ↦ (∑ i : Fin N, trials i ω) / (N : ℝ) := rfl

@[simp, grind =]
theorem sampleAverageVelocity_apply {Ω : Type*} (N : ℕ) (trials : Fin N → Ω → ℝ) (ω : Ω) :
    sampleAverageVelocity N trials ω = (∑ i : Fin N, trials i ω) / (N : ℝ) := rfl

/-- Algebraic sample-complexity equivalence for `σ > 0` and `ν ≠ 0`. -/
theorem sampleComplexity_var_lt_iff {N : ℕ} {T : ℝ≥0} {μ ν σ : ℝ} (hσ : 0 < σ) (hν : ν ≠ 0) :
    (N : ℝ)⁻¹ * (T : ℝ)⁻¹ * ν ^ 2 * σ ^ 2 < (μ * σ ^ 2) ^ 2 ↔
      (N : ℝ)⁻¹ * (T : ℝ)⁻¹ < μ ^ 2 * (ν ^ 2)⁻¹ * σ ^ 2 := by
  have hpos : 0 < ν ^ 2 * σ ^ 2 := mul_pos (sq_pos_of_ne_zero hν) (sq_pos_of_pos hσ)
  have hν2 : ν ^ 2 ≠ 0 := (sq_pos_of_ne_zero hν).ne'
  rw [show (μ * σ ^ 2) ^ 2 = (μ ^ 2 * (ν ^ 2)⁻¹ * σ ^ 2) * (ν ^ 2 * σ ^ 2) by field_simp,
    show (N : ℝ)⁻¹ * (T : ℝ)⁻¹ * ν ^ 2 * σ ^ 2 =
      ((N : ℝ)⁻¹ * (T : ℝ)⁻¹) * (ν ^ 2 * σ ^ 2) by ring, mul_lt_mul_iff_left₀ hpos]

section EmpiricalVelocityLaws
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For `T > 0`, empirical velocity of `reducedPhaseProcess` has law `𝒩(μ σ^2, T⁻¹ ν^2 σ^2)`. -/
theorem hasLaw_empiricalDriftVelocity_reducedPhaseProcess (θ₀ σ μ : ℝ) (S_coeff : ℕ → ℝ) (n : ℕ)
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsPreBrownianReal (W j) P) {T : ℝ≥0} (hT : 0 < T)
    (hind : iIndepFun (fun j ω ↦ W j T ω) P) :
    HasLaw (empiricalDriftVelocity (reducedPhaseProcess θ₀ σ μ S_coeff n W) T)
      (gaussianReal (μ * σ ^ 2)
        (NNReal.mk ((T : ℝ)⁻¹ * reducedPhaseVarCoeffSq S_coeff n * σ ^ 2)
          (mul_nonneg (mul_nonneg (inv_nonneg.mpr T.coe_nonneg)
            (reducedPhaseVarCoeffSq_nonneg S_coeff n)) (sq_nonneg σ)))) P := by
  have hTne : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  refine HasLaw.congr
      (X := fun ω ↦ (reducedPhaseProcess θ₀ σ μ S_coeff n W T ω - θ₀) / (T : ℝ)) ?_ ?_
  · convert gaussianReal_div_const
      (gaussianReal_sub_const (hasLaw_reducedPhaseProcess θ₀ σ μ S_coeff n hW hind) θ₀)
      (T : ℝ) using 2
    · field_simp; ring
    · ext; push_cast; field_simp
  · filter_upwards [reducedPhaseProcess_zero_ae θ₀ σ μ S_coeff n hW] with ω h0
    rw [empiricalDriftVelocity_apply, h0, Function.const_apply]

/-- Exact mean `𝔼[q(T)] = μ σ^2` of the empirical drift velocity for `T > 0`. -/
theorem integral_empiricalDriftVelocity_reducedPhaseProcess (θ₀ σ μ : ℝ) (S_coeff : ℕ → ℝ) (n : ℕ)
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsPreBrownianReal (W j) P) {T : ℝ≥0} (hT : 0 < T)
    (hind : iIndepFun (fun j ω ↦ W j T ω) P) :
    ∫ ω, empiricalDriftVelocity (reducedPhaseProcess θ₀ σ μ S_coeff n W) T ω ∂P = μ * σ ^ 2 := by
  rw [(hasLaw_empiricalDriftVelocity_reducedPhaseProcess θ₀ σ μ S_coeff n hW hT hind).integral_eq,
    integral_id_gaussianReal]

/-- Exact variance `Var[q(T)] = T⁻¹ ν^2 σ^2` of the empirical drift velocity for `T > 0`. -/
theorem variance_empiricalDriftVelocity_reducedPhaseProcess (θ₀ σ μ : ℝ) (S_coeff : ℕ → ℝ) (n : ℕ)
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsPreBrownianReal (W j) P) {T : ℝ≥0} (hT : 0 < T)
    (hind : iIndepFun (fun j ω ↦ W j T ω) P) :
    variance (empiricalDriftVelocity (reducedPhaseProcess θ₀ σ μ S_coeff n W) T) P =
      (T : ℝ)⁻¹ * reducedPhaseVarCoeffSq S_coeff n * σ ^ 2 := by
  rw [(hasLaw_empiricalDriftVelocity_reducedPhaseProcess θ₀ σ μ S_coeff n hW hT hind).variance_eq,
    variance_id_gaussianReal]; rfl

/-- Exact predicted standard deviation `σ √(T⁻¹ ∑ (S_{2k}² + S_{2k+1}²))` of `q(T)` for `σ ≥ 0`
and `T > 0` (line 1142 of `main.tex`). -/
theorem sqrt_variance_empiricalDriftVelocity_reducedPhaseProcess (θ₀ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (μ : ℝ) (S_coeff : ℕ → ℝ) (n : ℕ) {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsPreBrownianReal (W j) P)
    {T : ℝ≥0} (hT : 0 < T) (hind : iIndepFun (fun j ω ↦ W j T ω) P) :
    Real.sqrt (variance (empiricalDriftVelocity (reducedPhaseProcess θ₀ σ μ S_coeff n W) T) P) =
      σ * Real.sqrt ((T : ℝ)⁻¹ * reducedPhaseVarCoeffSq S_coeff n) := by
  rw [variance_empiricalDriftVelocity_reducedPhaseProcess θ₀ σ μ S_coeff n hW hT hind,
    Real.sqrt_mul (mul_nonneg (inv_nonneg.mpr T.coe_nonneg)
      (reducedPhaseVarCoeffSq_nonneg S_coeff n)),
    Real.sqrt_sq hσ, mul_comm]

/-- For `N > 0` independent trials, `sampleAverageVelocity` has law `𝒩(μ σ^2, N⁻¹ T⁻¹ ν^2 σ^2)`. -/
theorem hasLaw_sampleAverageVelocity {N : ℕ} (hN : 0 < N) (T : ℝ≥0) (μ ν σ : ℝ)
    {trials : Fin N → Ω → ℝ} (hind : iIndepFun trials P)
    (hlaw : ∀ i : Fin N, HasLaw (trials i)
      (gaussianReal (μ * σ ^ 2) (NNReal.mk ((T : ℝ)⁻¹ * ν ^ 2 * σ ^ 2) (by positivity))) P) :
    HasLaw (sampleAverageVelocity N trials)
      (gaussianReal (μ * σ ^ 2)
        (NNReal.mk ((N : ℝ)⁻¹ * (T : ℝ)⁻¹ * ν ^ 2 * σ ^ 2) (by positivity))) P := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hDiv := gaussianReal_div_const
    (hasLaw_finsetSum_gaussianReal (s := Finset.univ) (fun i _ ↦ hlaw i) (hind.restrict _)) (N : ℝ)
  have hm : (∑ _i ∈ (Finset.univ : Finset (Fin N)), μ * σ ^ 2) / (N : ℝ) = μ * σ ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hv : (∑ _i ∈ (Finset.univ : Finset (Fin N)),
      NNReal.mk ((T : ℝ)⁻¹ * ν ^ 2 * σ ^ 2) (by positivity)) /
        NNReal.mk ((N : ℝ) ^ 2) (sq_nonneg _) =
      NNReal.mk ((N : ℝ)⁻¹ * (T : ℝ)⁻¹ * ν ^ 2 * σ ^ 2) (by positivity) := by
    ext; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  rwa [hm, hv] at hDiv

/-- Exact expectation `𝔼[⟨q(T)⟩] = μ σ^2` of the `N`-trial sample average velocity. -/
theorem integral_sampleAverageVelocity {N : ℕ} (hN : 0 < N) (T : ℝ≥0) (μ ν σ : ℝ)
    {trials : Fin N → Ω → ℝ} (hind : iIndepFun trials P)
    (hlaw : ∀ i : Fin N, HasLaw (trials i)
      (gaussianReal (μ * σ ^ 2) (NNReal.mk ((T : ℝ)⁻¹ * ν ^ 2 * σ ^ 2) (by positivity))) P) :
    ∫ ω, sampleAverageVelocity N trials ω ∂P = μ * σ ^ 2 := by
  rw [(hasLaw_sampleAverageVelocity hN T μ ν σ hind hlaw).integral_eq, integral_id_gaussianReal]

/-- Exact variance `Var[⟨q(T)⟩] = N⁻¹ T⁻¹ ν^2 σ^2` of the `N`-trial sample average velocity. -/
theorem variance_sampleAverageVelocity {N : ℕ} (hN : 0 < N) (T : ℝ≥0) (μ ν σ : ℝ)
    {trials : Fin N → Ω → ℝ} (hind : iIndepFun trials P)
    (hlaw : ∀ i : Fin N, HasLaw (trials i)
      (gaussianReal (μ * σ ^ 2) (NNReal.mk ((T : ℝ)⁻¹ * ν ^ 2 * σ ^ 2) (by positivity))) P) :
    variance (sampleAverageVelocity N trials) P = (N : ℝ)⁻¹ * (T : ℝ)⁻¹ * ν ^ 2 * σ ^ 2 := by
  rw [(hasLaw_sampleAverageVelocity hN T μ ν σ hind hlaw).variance_eq, variance_id_gaussianReal]
  rfl

/-- Sample-complexity criterion in terms of `variance (sampleAverageVelocity N trials) P`. -/
theorem variance_sampleAverageVelocity_lt_sq_iff {N : ℕ} (hN : 0 < N) {T : ℝ≥0} (hT : 0 < T)
    {μ ν σ : ℝ} (hσ : 0 < σ) (hν : ν ≠ 0) {trials : Fin N → Ω → ℝ} (hind : iIndepFun trials P)
    (hlaw : ∀ i : Fin N, HasLaw (trials i)
      (gaussianReal (μ * σ ^ 2) (NNReal.mk ((T : ℝ)⁻¹ * ν ^ 2 * σ ^ 2) (by positivity))) P) :
    variance (sampleAverageVelocity N trials) P < (μ * σ ^ 2) ^ 2 ↔
      0 < (N : ℝ) * (T : ℝ) ∧ (N : ℝ)⁻¹ * (T : ℝ)⁻¹ < μ ^ 2 * (ν ^ 2)⁻¹ * σ ^ 2 := by
  have hNT : 0 < (N : ℝ) * (T : ℝ) := mul_pos (Nat.cast_pos.mpr hN) (by exact_mod_cast hT)
  rw [variance_sampleAverageVelocity hN T μ ν σ hind hlaw, sampleComplexity_var_lt_iff hσ hν]
  exact ⟨fun h ↦ ⟨hNT, h⟩, And.right⟩

end EmpiricalVelocityLaws

/-! ### 4. Least-squares quadratic fit `a σ²` -/

/-- Sum of squared residuals `∑ i, (y_i - a σ_i^2)^2` for fitting `a σ^2` on `σ_grid`. -/
def quadraticFitError {m : ℕ} (σ_grid y : Fin m → ℝ) (a : ℝ) : ℝ :=
  ∑ i : Fin m, (y i - a * (σ_grid i) ^ 2) ^ 2

theorem quadraticFitError_def {m : ℕ} (σ_grid y : Fin m → ℝ) (a : ℝ) :
    quadraticFitError σ_grid y a = ∑ i : Fin m, (y i - a * (σ_grid i) ^ 2) ^ 2 := rfl

/-- Closed-form ordinary least-squares estimator `(∑ i, σ_i^2 y_i) / (∑ i, σ_i^4)` for `a σ^2`. -/
def leastSquaresQuadraticCoeff {m : ℕ} (σ_grid y : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, (σ_grid i) ^ 2 * y i) / (∑ i : Fin m, (σ_grid i) ^ 4)

theorem leastSquaresQuadraticCoeff_def {m : ℕ} (σ_grid y : Fin m → ℝ) :
    leastSquaresQuadraticCoeff σ_grid y =
      (∑ i : Fin m, (σ_grid i) ^ 2 * y i) / (∑ i : Fin m, (σ_grid i) ^ 4) := rfl

private lemma sum_pow_four_pos_of_exists_ne_zero {m : ℕ} {σ_grid : Fin m → ℝ}
    (hσ : ∃ i : Fin m, σ_grid i ≠ 0) : 0 < ∑ i : Fin m, (σ_grid i) ^ 4 := by
  obtain ⟨i₀, hi₀⟩ := hσ
  refine Finset.sum_pos' (fun i _ ↦ by positivity) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact pow_pos (sq_pos_of_ne_zero hi₀) 2 |>.trans_eq (by ring)

/-- Orthogonal residual decomposition of `quadraticFitError` around `leastSquaresQuadraticCoeff`. -/
theorem quadraticFitError_eq_min_add_sq {m : ℕ} {σ_grid : Fin m → ℝ}
    (hσ : ∃ i : Fin m, σ_grid i ≠ 0) (y : Fin m → ℝ) (a : ℝ) :
    quadraticFitError σ_grid y a =
      quadraticFitError σ_grid y (leastSquaresQuadraticCoeff σ_grid y) +
        (a - leastSquaresQuadraticCoeff σ_grid y) ^ 2 * ∑ i : Fin m, (σ_grid i) ^ 4 := by
  set aStar := leastSquaresQuadraticCoeff σ_grid y; set S₄ := ∑ i : Fin m, (σ_grid i) ^ 4
  have hnormal : ∑ i : Fin m, (σ_grid i) ^ 2 * y i = aStar * S₄ := by
    dsimp only [aStar, S₄]
    rw [leastSquaresQuadraticCoeff_def,
      div_mul_cancel₀ _ (sum_pow_four_pos_of_exists_ne_zero hσ).ne']
  suffices quadraticFitError σ_grid y a - quadraticFitError σ_grid y aStar =
      (a - aStar) ^ 2 * S₄ by linarith
  rw [quadraticFitError_def, quadraticFitError_def, ← Finset.sum_sub_distrib]
  simp_rw [show ∀ i : Fin m, (y i - a * (σ_grid i) ^ 2) ^ 2 - (y i - aStar * (σ_grid i) ^ 2) ^ 2 =
    (-2 * (a - aStar)) * ((σ_grid i) ^ 2 * y i) + (a ^ 2 - aStar ^ 2) * (σ_grid i) ^ 4 from
      fun _ ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum]
  change (-2 * (a - aStar)) * (∑ i : Fin m, (σ_grid i) ^ 2 * y i) +
    (a ^ 2 - aStar ^ 2) * S₄ = (a - aStar) ^ 2 * S₄
  rw [hnormal]; ring

/-- Global optimality of `leastSquaresQuadraticCoeff` for `quadraticFitError`. -/
theorem quadraticFitError_leastSquares_le {m : ℕ} {σ_grid : Fin m → ℝ}
    (hσ : ∃ i : Fin m, σ_grid i ≠ 0) (y : Fin m → ℝ) (a : ℝ) :
    quadraticFitError σ_grid y (leastSquaresQuadraticCoeff σ_grid y) ≤
      quadraticFitError σ_grid y a := by
  rw [quadraticFitError_eq_min_add_sq hσ y a]
  nlinarith [sum_pow_four_pos_of_exists_ne_zero hσ,
    sq_nonneg (a - leastSquaresQuadraticCoeff σ_grid y)]

/-- Uniqueness of the global minimizer `leastSquaresQuadraticCoeff` of `quadraticFitError`. -/
theorem quadraticFitError_eq_leastSquares_iff {m : ℕ} {σ_grid : Fin m → ℝ}
    (hσ : ∃ i : Fin m, σ_grid i ≠ 0) (y : Fin m → ℝ) (a : ℝ) :
    quadraticFitError σ_grid y a =
      quadraticFitError σ_grid y (leastSquaresQuadraticCoeff σ_grid y) ↔
      a = leastSquaresQuadraticCoeff σ_grid y := by
  rw [quadraticFitError_eq_min_add_sq hσ y a]
  have hpos := sum_pow_four_pos_of_exists_ne_zero hσ
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rcases mul_eq_zero.mp (by linarith :
    (a - leastSquaresQuadraticCoeff σ_grid y) ^ 2 * ∑ i : Fin m, (σ_grid i) ^ 4 = 0) with ha | hS
  · linarith [sq_eq_zero_iff.mp ha]
  · exact absurd hS hpos.ne'

/-- Exact recovery of `μ` by `leastSquaresQuadraticCoeff` when `y_i = μ σ_i^2` on `σ_grid`. -/
theorem leastSquaresQuadraticCoeff_exact {m : ℕ} {σ_grid : Fin m → ℝ}
    (hσ : ∃ i : Fin m, σ_grid i ≠ 0) (μ : ℝ) :
    leastSquaresQuadraticCoeff σ_grid (fun i ↦ μ * (σ_grid i) ^ 2) = μ ∧
      quadraticFitError σ_grid (fun i ↦ μ * (σ_grid i) ^ 2) μ = 0 := by
  have hS₄ : (∑ i : Fin m, (σ_grid i) ^ 4) ≠ 0 := (sum_pow_four_pos_of_exists_ne_zero hσ).ne'
  have hnum : (∑ i : Fin m, (σ_grid i) ^ 2 * (μ * (σ_grid i) ^ 2)) =
      μ * ∑ i : Fin m, (σ_grid i) ^ 4 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ⟨by rw [leastSquaresQuadraticCoeff_def, hnum, mul_div_cancel_right₀ μ hS₄],
    by simp [quadraticFitError_def]⟩

/-- Five-point noise amplitude grid `{√2/16, 1/16, √2/32, 1/32, √2/64}` used in experiments. -/
def scalarExperimentSigmaGrid : Fin 5 → ℝ :=
  ![Real.sqrt 2 / 16, 1 / 16, Real.sqrt 2 / 32, 1 / 32, Real.sqrt 2 / 64]

theorem scalarExperimentSigmaGrid_def :
    scalarExperimentSigmaGrid =
      ![Real.sqrt 2 / 16, 1 / 16, Real.sqrt 2 / 32, 1 / 32, Real.sqrt 2 / 64] := rfl

/-- Non-degeneracy of `scalarExperimentSigmaGrid`. -/
theorem exists_scalarExperimentSigmaGrid_ne_zero :
    ∃ i : Fin 5, scalarExperimentSigmaGrid i ≠ 0 := ⟨1, by norm_num [scalarExperimentSigmaGrid_def]⟩

/-- Unique global optimality of `leastSquaresQuadraticCoeff` on `scalarExperimentSigmaGrid`. -/
theorem quadraticFitError_scalarExperimentSigmaGrid_min_iff (y : Fin 5 → ℝ) (a : ℝ) :
    quadraticFitError scalarExperimentSigmaGrid y
        (leastSquaresQuadraticCoeff scalarExperimentSigmaGrid y) ≤
      quadraticFitError scalarExperimentSigmaGrid y a ∧
      (quadraticFitError scalarExperimentSigmaGrid y a =
        quadraticFitError scalarExperimentSigmaGrid y
          (leastSquaresQuadraticCoeff scalarExperimentSigmaGrid y) ↔
        a = leastSquaresQuadraticCoeff scalarExperimentSigmaGrid y) :=
  ⟨quadraticFitError_leastSquares_le exists_scalarExperimentSigmaGrid_ne_zero y a,
    quadraticFitError_eq_leastSquares_iff exists_scalarExperimentSigmaGrid_ne_zero y a⟩

/-- Exact `μ` recovery of `leastSquaresQuadraticCoeff` on `scalarExperimentSigmaGrid`. -/
theorem leastSquaresQuadraticCoeff_scalarExperimentSigmaGrid_exact (μ : ℝ) :
    leastSquaresQuadraticCoeff scalarExperimentSigmaGrid
        (fun i ↦ μ * (scalarExperimentSigmaGrid i) ^ 2) = μ :=
  (leastSquaresQuadraticCoeff_exact exists_scalarExperimentSigmaGrid_ne_zero μ).1

end Papers.arxiv_2508_09455

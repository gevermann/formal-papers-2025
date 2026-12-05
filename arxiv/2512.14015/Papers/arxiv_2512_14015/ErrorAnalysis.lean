module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Limin Xu, Zhen Huang, Zhennan Zhou, "Frozen
   Gaussian sampling algorithms for simulating Markovian open quantum systems in the
   semiclassical regime", arXiv:2512.14015 (v1), https://arxiv.org/abs/2512.14015v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2512_14015.Defs
public import Papers.arxiv_2512_14015.SamplingDecomposition
public import Papers.arxiv_2512_14015.TrajectorySensitivity
public import Papers.arxiv_2512_14015.WavepacketDynamics
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Error Analysis for Physical Observables in Frozen Gaussian Sampling

This module formalizes Algorithm 1 (`alg:sampling`), the single-packet and reconstructed FGS
Wigner densities, Theorem 4.1 (`thm:error_estimate`), and Corollary 4.1 (`cor:wigner_error`) from
Sections 4.2–4.3 of Xu, Huang, and Zhou (`arXiv:2512.14015v1`), developed under standard Lean
axioms.

## Main definitions

* `Papers.arxiv_2512_14015.evolvedPacketObservable1D`: single-packet observable expectation
  `a(z, t)` along the 1D open-system center and covariance flows.
* `Papers.arxiv_2512_14015.fgsSinglePacket1D` and `Papers.arxiv_2512_14015.fgsReconstruct1D`:
  single evolved normalized Gaussian wavepacket and the `M`-sample Algorithm 1 reconstruction.

## Main results

* `Papers.arxiv_2512_14015.fgsSinglePacket1D_eq_pdf` and
  `integral_mul_fgsReconstruct1D_eq_sampleMeanEstimator`: Gaussian PDF identification and
  exact observable reconstruction identity.
* `Papers.arxiv_2512_14015.evolvedPacketObservable1D_affine` and
  `evolvedPacketObservable1D_quadratic`: exact single-packet observable formulas.
* `Papers.arxiv_2512_14015.error_estimate_affine`, `error_estimate_position`, and
  `error_estimate_momentum`: `ε`-independent `O(√((1 - ε) / M))` RMSE bounds for affine and
  coordinate observables under the subquadratic condition alone.
* `Papers.arxiv_2512_14015.error_estimate_center_lipschitz`,
  `continuous_evolvedPacketObservable1D_of_lipschitz`, `error_estimate_lipschitz`, and
  `error_estimate_quadratic`: Theorem 4.1(i)–(ii) for Lipschitz and quadratic observables.
* `Papers.arxiv_2512_14015.error_estimate_wigner_closed_affine`,
  `error_estimate_wigner_closed_lipschitz`, and `error_estimate_wigner_closed_quadratic`:
  Corollary 4.1 for the closed-system Wigner equation (`α = β = 0`, `γ = 0`, `μ = 0`).
* `Papers.arxiv_2512_14015.errorAnalysis_example1_nonvacuous`: joint non-vacuity witness
  instantiated on Example 1.
-/

public section

namespace Papers.arxiv_2512_14015

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Matrix.Norms.Operator NNReal ENNReal

/-! ### Private Euclidean, matrix-norm, and RMSE helpers -/

private lemma norm_euclidean1D_le_abs_sum (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    ‖v‖ ≤ |v (Sum.inl 0)| + |v (Sum.inr 0)| := by
  have hsq : ‖v‖ ^ 2 = (v (Sum.inl 0)) ^ 2 + (v (Sum.inr 0)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fintype.sum_sum_type]
  have hnonneg : 0 ≤ |v (Sum.inl 0)| + |v (Sum.inr 0)| := by positivity
  nlinarith [sq_nonneg (‖v‖ - (|v (Sum.inl 0)| + |v (Sum.inr 0)|)),
    sq_abs (v (Sum.inl 0)), sq_abs (v (Sum.inr 0)),
    mul_nonneg (abs_nonneg (v (Sum.inl 0))) (abs_nonneg (v (Sum.inr 0))), norm_nonneg v]

private lemma row_l1_le_linfty_opNorm (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (i : Fin 1 ⊕ Fin 1) :
    |M i (Sum.inl 0)| + |M i (Sum.inr 0)| ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hle : (∑ j : Fin 1 ⊕ Fin 1, ‖M i j‖₊) ≤
      Finset.univ.sup fun r : Fin 1 ⊕ Fin 1 ↦ ∑ j : Fin 1 ⊕ Fin 1, ‖M r j‖₊ :=
    Finset.le_sup (f := fun r : Fin 1 ⊕ Fin 1 ↦ ∑ j : Fin 1 ⊕ Fin 1, ‖M r j‖₊)
      (Finset.mem_univ i)
  have hcoe := NNReal.coe_le_coe.mpr hle
  simpa [Fintype.sum_sum_type, Real.norm_eq_abs] using hcoe

private lemma opNorm_toEuclideanCLM_le_1D (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤ 2 * ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hrow : ∀ i : Fin 1 ⊕ Fin 1,
      |(Matrix.toEuclideanCLM (𝕜 := ℝ) M v) i| ≤ ‖M‖ * ‖v‖ := fun i ↦ by
    have hv0 : |v (Sum.inl 0)| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (Sum.inl 0)
    have hv1 : |v (Sum.inr 0)| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (Sum.inr 0)
    have hcoord : (Matrix.toEuclideanCLM (𝕜 := ℝ) M v) i =
        M i (Sum.inl 0) * v (Sum.inl 0) + M i (Sum.inr 0) * v (Sum.inr 0) := by
      rw [Matrix.toEuclideanCLM_apply_apply]; simp [Fintype.sum_sum_type]
    rw [hcoord]
    have htri := abs_add_le (M i (Sum.inl 0) * v (Sum.inl 0)) (M i (Sum.inr 0) * v (Sum.inr 0))
    rw [abs_mul, abs_mul] at htri
    have h1 := mul_le_mul_of_nonneg_left hv0 (abs_nonneg (M i (Sum.inl 0)))
    have h2 := mul_le_mul_of_nonneg_left hv1 (abs_nonneg (M i (Sum.inr 0)))
    have h3 := mul_le_mul_of_nonneg_right (row_l1_le_linfty_opNorm M i) (norm_nonneg v)
    linarith
  have hsum := norm_euclidean1D_le_abs_sum (Matrix.toEuclideanCLM (𝕜 := ℝ) M v)
  linarith [hrow (Sum.inl 0), hrow (Sum.inr 0)]

private lemma abs_trace_mul_le_1D (Q M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    |(Q * M).trace| ≤ 2 * ‖Q‖ * ‖M‖ := by
  have htr : (Q * M).trace =
      (Q * M) (Sum.inl 0) (Sum.inl 0) + (Q * M) (Sum.inr 0) (Sum.inr 0) := by
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  rw [htr]
  have htri := abs_add_le ((Q * M) (Sum.inl 0) (Sum.inl 0)) ((Q * M) (Sum.inr 0) (Sum.inr 0))
  have h0 : |(Q * M) (Sum.inl 0) (Sum.inl 0)| ≤ ‖Q * M‖ := by
    linarith [row_l1_le_linfty_opNorm (Q * M) (Sum.inl 0),
      abs_nonneg ((Q * M) (Sum.inl 0) (Sum.inr 0))]
  have h1 : |(Q * M) (Sum.inr 0) (Sum.inr 0)| ≤ ‖Q * M‖ := by
    linarith [row_l1_le_linfty_opNorm (Q * M) (Sum.inr 0),
      abs_nonneg ((Q * M) (Sum.inr 0) (Sum.inl 0))]
  have hmul : ‖Q * M‖ ≤ ‖Q‖ * ‖M‖ := Matrix.linfty_opNorm_mul Q M
  linarith

private lemma linfty_opNorm_le_entry_sum (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    ‖A‖ ≤ |A (Sum.inl 0) (Sum.inl 0)| + |A (Sum.inl 0) (Sum.inr 0)| +
      |A (Sum.inr 0) (Sum.inl 0)| + |A (Sum.inr 0) (Sum.inr 0)| := by
  rw [Matrix.linfty_opNorm_def]
  set S : ℝ := |A (Sum.inl 0) (Sum.inl 0)| + |A (Sum.inl 0) (Sum.inr 0)| +
    |A (Sum.inr 0) (Sum.inl 0)| + |A (Sum.inr 0) (Sum.inr 0)|
  have hS : 0 ≤ S := by positivity
  change (((Finset.univ : Finset (Fin 1 ⊕ Fin 1)).sup fun i ↦
    ∑ j : Fin 1 ⊕ Fin 1, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤ ((⟨S, hS⟩ : ℝ≥0) : ℝ)
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_)
  cases i with
  | inl j =>
    fin_cases j
    refine NNReal.coe_le_coe.mp ?_
    change (∑ k : Fin 1 ⊕ Fin 1, ‖A (Sum.inl 0) k‖) ≤ S
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Real.norm_eq_abs, S]
    linarith [abs_nonneg (A (Sum.inr 0) (Sum.inl 0)), abs_nonneg (A (Sum.inr 0) (Sum.inr 0))]
  | inr j =>
    fin_cases j
    refine NNReal.coe_le_coe.mp ?_
    change (∑ k : Fin 1 ⊕ Fin 1, ‖A (Sum.inr 0) k‖) ≤ S
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Real.norm_eq_abs, S]
    linarith [abs_nonneg (A (Sum.inl 0) (Sum.inl 0)), abs_nonneg (A (Sum.inl 0) (Sum.inr 0))]

private lemma isProbabilityMeasure_samplingMeasure {n : ℕ} (ε : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    IsProbabilityMeasure (samplingMeasure ε z₀ S₀) := by
  rw [samplingMeasure_def]; infer_instance

private lemma monteCarloRMSE_le_mul_sqrt_sub_div {n : ℕ} {ε C : ℝ} {M : ℕ}
    {z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} {c : ℝ}
    (hC : 0 ≤ C) (hM : 0 < M)
    (hf : MemLp f 2 (samplingMeasure ε z₀ S₀))
    (hB : ∫ z, (f z - c) ^ 2 ∂(samplingMeasure ε z₀ S₀) ≤ C ^ 2 * (1 - ε)) :
    monteCarloRMSE (samplingMeasure ε z₀ S₀) M f ≤ C * Real.sqrt ((1 - ε) / M) := by
  have : IsProbabilityMeasure (samplingMeasure ε z₀ S₀) :=
    isProbabilityMeasure_samplingMeasure ε z₀ S₀
  have h1 := monteCarloRMSE_le_of_sq_sub_bound hM hf hB
  have hmul : C ^ 2 * (1 - ε) / (M : ℝ) = C ^ 2 * ((1 - ε) / (M : ℝ)) := by ring
  rw [hmul, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC] at h1
  exact h1

private lemma monteCarloRMSE_le_of_abs_sub_le_linear {n : ℕ} {ε K_f : ℝ} {M : ℕ}
    {z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hK : 0 ≤ K_f) (hε₁ : ε ≤ 1) (hM : 0 < M) (hS₀ : S₀.PosSemidef)
    (hf_cont : Continuous f) (hdiff : ∀ z, |f z - f z₀| ≤ K_f * ‖z - z₀‖) :
    monteCarloRMSE (samplingMeasure ε z₀ S₀) M f ≤
      (K_f * Real.sqrt S₀.trace) * Real.sqrt ((1 - ε) / M) := by
  have hS₀_tr : 0 ≤ S₀.trace := hS₀.trace_nonneg
  have hC : 0 ≤ K_f * Real.sqrt S₀.trace := by positivity
  have hf_mem : MemLp f 2 (samplingMeasure ε z₀ S₀) := by
    refine memLp_two_of_linear_bound_samplingMeasure hf_cont.aestronglyMeasurable
      (C₀ := ‖f z₀‖) (C₁ := K_f) fun z ↦ ?_
    have hnorm : ‖f z - f z₀‖ ≤ K_f * ‖z - z₀‖ := by simpa [Real.norm_eq_abs] using hdiff z
    calc ‖f z‖ = ‖f z₀ + (f z - f z₀)‖ := by ring_nf
      _ ≤ ‖f z₀‖ + ‖f z - f z₀‖ := norm_add_le _ _
      _ ≤ ‖f z₀‖ + K_f * ‖z - z₀‖ := by linarith
  have hpw : ∀ z, (f z - f z₀) ^ 2 ≤ K_f ^ 2 * ‖z - z₀‖ ^ 2 := fun z ↦ by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hdiff z) 2
    rw [sq_abs] at h1
    nlinarith
  have : IsProbabilityMeasure (samplingMeasure ε z₀ S₀) :=
    isProbabilityMeasure_samplingMeasure ε z₀ S₀
  have hint_sq : Integrable (fun z ↦ (f z - f z₀) ^ 2) (samplingMeasure ε z₀ S₀) :=
    (hf_mem.sub (memLp_const (f z₀))).integrable_sq
  have hB : ∫ z, (f z - f z₀) ^ 2 ∂(samplingMeasure ε z₀ S₀) ≤
      (K_f * Real.sqrt S₀.trace) ^ 2 * (1 - ε) := by
    have hle := MeasureTheory.integral_mono hint_sq
      ((integrable_norm_sq_sub_samplingMeasure ε z₀ S₀).const_mul (K_f ^ 2)) hpw
    rw [MeasureTheory.integral_const_mul,
      integral_norm_sq_sub_samplingMeasure hε₁ hS₀] at hle
    have hCsq : K_f ^ 2 * ((1 - ε) * S₀.trace) = (K_f * Real.sqrt S₀.trace) ^ 2 * (1 - ε) := by
      rw [mul_pow, Real.sq_sqrt hS₀_tr]; ring
    linarith
  exact monteCarloRMSE_le_mul_sqrt_sub_div hC hM hf_mem hB

/-! ### Algorithm 1 and 1D evolved packet observables -/

/-- Single-packet observable expectation `a(z, t) = ∫ a(y) dN(z(t), ε Σ(z, t))(y)` along the 1D
open-system center and covariance flows. -/
noncomputable def evolvedPacketObservable1D (α β : ℝ) (γ : ℂ) (μ : ℝ)
    (V' V'' : ℝ → ℝ) {K : ℝ≥0} (hL : LipschitzWith K (centerField1D V' γ μ))
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (ε t : ℝ) (a : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : ℝ :=
  packetObservable ε (centerFlow1D V' γ μ hL z t) (covFlow1D α β γ μ V' V'' hL S₀ z t) a

theorem evolvedPacketObservable1D_def (α β : ℝ) (γ : ℂ) (μ : ℝ)
    (V' V'' : ℝ → ℝ) {K : ℝ≥0} (hL : LipschitzWith K (centerField1D V' γ μ))
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (ε t : ℝ) (a : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ) :
    evolvedPacketObservable1D α β γ μ V' V'' hL S₀ ε t a =
      fun z ↦ packetObservable ε (centerFlow1D V' γ μ hL z t)
        (covFlow1D α β γ μ V' V'' hL S₀ z t) a :=
  (rfl)

@[simp]
theorem evolvedPacketObservable1D_apply (α β : ℝ) (γ : ℂ) (μ : ℝ)
    (V' V'' : ℝ → ℝ) {K : ℝ≥0} (hL : LipschitzWith K (centerField1D V' γ μ))
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (ε t : ℝ) (a : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    evolvedPacketObservable1D α β γ μ V' V'' hL S₀ ε t a z =
      packetObservable ε (centerFlow1D V' γ μ hL z t) (covFlow1D α β γ μ V' V'' hL S₀ z t) a :=
  (rfl)

/-- Single evolved normalized Gaussian wavepacket `W_FGS(y; z, t)` from Algorithm 1
(`eq:wigner_function_for_single_sample`). -/
noncomputable def fgsSinglePacket1D (α β : ℝ) (γ : ℂ) (μ : ℝ)
    (V' V'' : ℝ → ℝ) {K : ℝ≥0} (hL : LipschitzWith K (centerField1D V' γ μ))
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : ℝ :=
  gaussianWavepacket ε
    (amplitudeEvolution ε (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ β) (fun _ : Fin 1 ↦ γ)
      (fun _ : Fin 1 ↦ μ)
      (fun s ↦ Matrix.of fun (_ _ : Fin 1) ↦ V'' (centerFlow1D V' γ μ hL z s (Sum.inl 0)))
      S₀ t)
    (centerFlow1D V' γ μ hL z t)
    (covFlow1D α β γ μ V' V'' hL S₀ z t) y

theorem fgsSinglePacket1D_def (α β : ℝ) (γ : ℂ) (μ : ℝ)
    (V' V'' : ℝ → ℝ) {K : ℝ≥0} (hL : LipschitzWith K (centerField1D V' γ μ))
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    fgsSinglePacket1D α β γ μ V' V'' hL S₀ ε z t =
      gaussianWavepacket ε
        (amplitudeEvolution ε (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ β) (fun _ : Fin 1 ↦ γ)
          (fun _ : Fin 1 ↦ μ)
          (fun s ↦ Matrix.of fun (_ _ : Fin 1) ↦ V'' (centerFlow1D V' γ μ hL z s (Sum.inl 0)))
          S₀ t)
        (centerFlow1D V' γ μ hL z t)
        (covFlow1D α β γ μ V' V'' hL S₀ z t) :=
  (rfl)

@[simp]
theorem fgsSinglePacket1D_apply (α β : ℝ) (γ : ℂ) (μ : ℝ)
    (V' V'' : ℝ → ℝ) {K : ℝ≥0} (hL : LipschitzWith K (centerField1D V' γ μ))
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    fgsSinglePacket1D α β γ μ V' V'' hL S₀ ε z t y =
      gaussianWavepacket ε
        (amplitudeEvolution ε (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ β) (fun _ : Fin 1 ↦ γ)
          (fun _ : Fin 1 ↦ μ)
          (fun s ↦ Matrix.of fun (_ _ : Fin 1) ↦ V'' (centerFlow1D V' γ μ hL z s (Sum.inl 0)))
          S₀ t)
        (centerFlow1D V' γ μ hL z t)
        (covFlow1D α β γ μ V' V'' hL S₀ z t) y :=
  (rfl)

/-- `M`-sample Algorithm 1 reconstruction of the 1D Wigner function (`alg:sampling`,
`eq:monte_carlo_approximation`). -/
noncomputable def fgsReconstruct1D (α β : ℝ) (γ : ℂ) (μ : ℝ)
    (V' V'' : ℝ → ℝ) {K : ℝ≥0} (hL : LipschitzWith K (centerField1D V' γ μ))
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (ε : ℝ) (M : ℕ)
    (z : Fin M → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : ℝ :=
  sampleMeanEstimator M (fun z₀ ↦ fgsSinglePacket1D α β γ μ V' V'' hL S₀ ε z₀ t y) z

theorem fgsReconstruct1D_def (α β : ℝ) (γ : ℂ) (μ : ℝ)
    (V' V'' : ℝ → ℝ) {K : ℝ≥0} (hL : LipschitzWith K (centerField1D V' γ μ))
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (ε : ℝ) (M : ℕ)
    (z : Fin M → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    fgsReconstruct1D α β γ μ V' V'' hL S₀ ε M z t =
      fun y ↦ sampleMeanEstimator M
        (fun z₀ ↦ fgsSinglePacket1D α β γ μ V' V'' hL S₀ ε z₀ t y) z :=
  (rfl)

@[simp]
theorem fgsReconstruct1D_apply (α β : ℝ) (γ : ℂ) (μ : ℝ)
    (V' V'' : ℝ → ℝ) {K : ℝ≥0} (hL : LipschitzWith K (centerField1D V' γ μ))
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (ε : ℝ) (M : ℕ)
    (z : Fin M → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    fgsReconstruct1D α β γ μ V' V'' hL S₀ ε M z t y =
      sampleMeanEstimator M (fun z₀ ↦ fgsSinglePacket1D α β γ μ V' V'' hL S₀ ε z₀ t y) z :=
  (rfl)

/-- Each single evolved 1D FGS wavepacket equals the normalized `ε`-scaled multivariate Gaussian
density centered at `centerFlow1D ... z t` with covariance `ε • covFlow1D ... z t`. -/
theorem fgsSinglePacket1D_eq_pdf {α β : ℝ} {γ : ℂ} {μ : ℝ} {V' V'' : ℝ → ℝ} {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ)) (hV'' : Continuous V'')
    {S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS₀ : S₀.PosDef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : γ.re ^ 2 ≤ α * β)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (z y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    fgsSinglePacket1D α β γ μ V' V'' hL S₀ ε z t y =
      TauCeti.Probability.multivariateGaussianPDFReal (centerFlow1D V' γ μ hL z t)
        (ε • covFlow1D α β γ μ V' V'' hL S₀ z t) y := by
  rw [fgsSinglePacket1D_apply]
  refine gaussianWavepacket_eq_multivariateGaussianPDFReal hε
    (posDef_covFlow1D hL hV'' hS₀ hα hβ hγ z ht) ?_
  rw [amplitudeEvolution_def, covEvolution_def, covFlow1D_def]

/-- Integrating an observable `a` against the `M`-sample Algorithm 1 Wigner reconstruction equals
the empirical sample mean of the single-packet observables `evolvedPacketObservable1D`. -/
theorem integral_mul_fgsReconstruct1D_eq_sampleMeanEstimator
    {α β : ℝ} {γ : ℂ} {μ : ℝ} {V' V'' : ℝ → ℝ} {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ)) (hV'' : Continuous V'')
    {S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS₀ : S₀.PosDef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : γ.re ^ 2 ≤ α * β)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    {M : ℕ} (z : Fin M → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    {a : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ}
    (hint : ∀ j : Fin M,
      Integrable (fun y ↦ a y * fgsSinglePacket1D α β γ μ V' V'' hL S₀ ε (z j) t y)) :
    ∫ y, a y * fgsReconstruct1D α β γ μ V' V'' hL S₀ ε M z t y =
      sampleMeanEstimator M (evolvedPacketObservable1D α β γ μ V' V'' hL S₀ ε t a) z := by
  have hfun : (fun y ↦ a y * fgsReconstruct1D α β γ μ V' V'' hL S₀ ε M z t y) =
      fun y ↦ (M : ℝ)⁻¹ * ∑ j : Fin M,
        a y * fgsSinglePacket1D α β γ μ V' V'' hL S₀ ε (z j) t y := by
    funext y
    rw [fgsReconstruct1D_apply, sampleMeanEstimator_apply, mul_left_comm, Finset.mul_sum]
  rw [hfun, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint j, sampleMeanEstimator_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [fgsSinglePacket1D_eq_pdf hL hV'' hS₀ hα hβ hγ hε ht (z j)]
  rw [evolvedPacketObservable1D_apply,
    packetObservable_eq_integral_pdf hε (posDef_covFlow1D hL hV'' hS₀ hα hβ hγ (z j) ht)]

/-- Exact single-packet expectation of an affine observable along the 1D FGS flow. -/
theorem evolvedPacketObservable1D_affine (α β : ℝ) (γ : ℂ) (μ : ℝ)
    (V' V'' : ℝ → ℝ) {K : ℝ≥0} (hL : LipschitzWith K (centerField1D V' γ μ))
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (ε t : ℝ)
    (c : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (d : ℝ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    evolvedPacketObservable1D α β γ μ V' V'' hL S₀ ε t (fun y ↦ inner ℝ c y + d) z =
      inner ℝ c (centerFlow1D V' γ μ hL z t) + d := by
  rw [evolvedPacketObservable1D_apply, packetObservable_affine]

/-- Exact single-packet expectation of a quadratic observable along the 1D FGS flow. -/
theorem evolvedPacketObservable1D_quadratic {α β : ℝ} {γ : ℂ} {μ : ℝ} {V' V'' : ℝ → ℝ}
    {K : ℝ≥0} (hL : LipschitzWith K (centerField1D V' γ μ)) (hV'' : Continuous V'')
    {S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS₀ : S₀.PosDef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : γ.re ^ 2 ≤ α * β)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (Q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (b : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    evolvedPacketObservable1D α β γ μ V' V'' hL S₀ ε t
        (fun y ↦ inner ℝ y (Q.toEuclideanLin y) + inner ℝ b y + c) z =
      inner ℝ (centerFlow1D V' γ μ hL z t) (Q.toEuclideanLin (centerFlow1D V' γ μ hL z t)) +
        inner ℝ b (centerFlow1D V' γ μ hL z t) + c +
        ε * (Q * covFlow1D α β γ μ V' V'' hL S₀ z t).trace := by
  rw [evolvedPacketObservable1D_apply,
    packetObservable_quadratic _ hε (posDef_covFlow1D hL hV'' hS₀ hα hβ hγ z ht).posSemidef]

/-! ### Theorem 4.1 (Case 1): Affine and linear observables -/

/-- Theorem 4.1 (Case 1) for affine observables `y ↦ ⟪c, y⟫ + d`: under the subquadratic
condition `|V''(q)| ≤ C_V` alone, the FGS Monte Carlo RMSE satisfies
`E_a(ε, M, t) ≤ C(t) * √((1 - ε) / M)` with `C(t)` independent of `ε` and `M`. -/
theorem error_estimate_affine {α β μ C_V : ℝ} {γ : ℂ} {V' V'' : ℝ → ℝ}
    (hCV : 0 ≤ C_V) (hV' : ∀ q, HasDerivAt V' (V'' q) q) (hV''_bdd : ∀ q, |V'' q| ≤ C_V)
    {S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS₀ : S₀.PosDef)
    (z₀ c : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (d t : ℝ) :
    ∃ C ≥ 0, ∀ {ε : ℝ} {M : ℕ}, 0 < ε → ε < 1 → 0 < M →
      monteCarloRMSE (samplingMeasure ε z₀ S₀) M
        (evolvedPacketObservable1D α β γ μ V' V''
          (lipschitzWith_centerField1D (lipschitzWith_of_abs_deriv_le hCV hV' hV''_bdd) γ μ)
          S₀ ε t (fun y ↦ inner ℝ c y + d)) ≤
        C * Real.sqrt ((1 - ε) / M) := by
  let hL := lipschitzWith_centerField1D (lipschitzWith_of_abs_deriv_le hCV hV' hV''_bdd) γ μ
  set E : ℝ := Real.exp ((centerFieldLipConst C_V γ μ : ℝ) * |t|)
  refine ⟨(‖c‖ * E) * Real.sqrt S₀.trace, by positivity, fun {ε M} _ hε₁ hM ↦ ?_⟩
  set f := evolvedPacketObservable1D α β γ μ V' V'' hL S₀ ε t (fun y ↦ inner ℝ c y + d)
  have hf_eq : ∀ z, f z = inner ℝ c (centerFlow1D V' γ μ hL z t) + d :=
    fun z ↦ evolvedPacketObservable1D_affine α β γ μ V' V'' hL S₀ ε t c d z
  have hf_cont : Continuous f := by
    have heq : f = fun z ↦ inner ℝ c (centerFlow1D V' γ μ hL z t) + d := funext hf_eq
    rw [heq]
    exact ((innerSL ℝ c).continuous.comp (continuous_centerFlow1D_init V' γ μ hL t)).add
      continuous_const
  have hdiff : ∀ z, |f z - f z₀| ≤ (‖c‖ * E) * ‖z - z₀‖ := fun z ↦ by
    rw [hf_eq z, hf_eq z₀, show inner ℝ c (centerFlow1D V' γ μ hL z t) + d -
      (inner ℝ c (centerFlow1D V' γ μ hL z₀ t) + d) =
        inner ℝ c (centerFlow1D V' γ μ hL z t - centerFlow1D V' γ μ hL z₀ t) by
      rw [inner_sub_right]; ring]
    calc |inner ℝ c (centerFlow1D V' γ μ hL z t - centerFlow1D V' γ μ hL z₀ t)|
        ≤ ‖c‖ * ‖centerFlow1D V' γ μ hL z t - centerFlow1D V' γ μ hL z₀ t‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖c‖ * (E * ‖z - z₀‖) :=
          mul_le_mul_of_nonneg_left (norm_centerFlow1D_sub_le V' γ μ hL z z₀ t) (norm_nonneg c)
      _ = (‖c‖ * E) * ‖z - z₀‖ := by ring
  exact monteCarloRMSE_le_of_abs_sub_le_linear (by positivity) hε₁.le hM hS₀.posSemidef
    hf_cont hdiff

/-- Theorem 4.1 (Case 1) specialized to the position observable `a(x, ξ) = x`. -/
theorem error_estimate_position {α β μ C_V : ℝ} {γ : ℂ} {V' V'' : ℝ → ℝ}
    (hCV : 0 ≤ C_V) (hV' : ∀ q, HasDerivAt V' (V'' q) q) (hV''_bdd : ∀ q, |V'' q| ≤ C_V)
    {S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS₀ : S₀.PosDef)
    (z₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    ∃ C ≥ 0, ∀ {ε : ℝ} {M : ℕ}, 0 < ε → ε < 1 → 0 < M →
      monteCarloRMSE (samplingMeasure ε z₀ S₀) M
        (evolvedPacketObservable1D α β γ μ V' V''
          (lipschitzWith_centerField1D (lipschitzWith_of_abs_deriv_le hCV hV' hV''_bdd) γ μ)
          S₀ ε t (fun y ↦ y (Sum.inl 0))) ≤
        C * Real.sqrt ((1 - ε) / M) := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
      inner ℝ (EuclideanSpace.single (Sum.inl (0 : Fin 1)) (1 : ℝ)) y + 0) =
      fun y ↦ y (Sum.inl 0) := by
    funext y; simp [EuclideanSpace.inner_single_left]
  have h := error_estimate_affine (α := α) (β := β) (μ := μ) (γ := γ)
    hCV hV' hV''_bdd hS₀ z₀ (EuclideanSpace.single (Sum.inl (0 : Fin 1)) (1 : ℝ)) 0 t
  rwa [hfun] at h

/-- Theorem 4.1 (Case 1) specialized to the momentum observable `a(x, ξ) = ξ`. -/
theorem error_estimate_momentum {α β μ C_V : ℝ} {γ : ℂ} {V' V'' : ℝ → ℝ}
    (hCV : 0 ≤ C_V) (hV' : ∀ q, HasDerivAt V' (V'' q) q) (hV''_bdd : ∀ q, |V'' q| ≤ C_V)
    {S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS₀ : S₀.PosDef)
    (z₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    ∃ C ≥ 0, ∀ {ε : ℝ} {M : ℕ}, 0 < ε → ε < 1 → 0 < M →
      monteCarloRMSE (samplingMeasure ε z₀ S₀) M
        (evolvedPacketObservable1D α β γ μ V' V''
          (lipschitzWith_centerField1D (lipschitzWith_of_abs_deriv_le hCV hV' hV''_bdd) γ μ)
          S₀ ε t (fun y ↦ y (Sum.inr 0))) ≤
        C * Real.sqrt ((1 - ε) / M) := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
      inner ℝ (EuclideanSpace.single (Sum.inr (0 : Fin 1)) (1 : ℝ)) y + 0) =
      fun y ↦ y (Sum.inr 0) := by
    funext y; simp [EuclideanSpace.inner_single_left]
  have h := error_estimate_affine (α := α) (β := β) (μ := μ) (γ := γ)
    hCV hV' hV''_bdd hS₀ z₀ (EuclideanSpace.single (Sum.inr (0 : Fin 1)) (1 : ℝ)) 0 t
  rwa [hfun] at h

/-! ### Theorem 4.1(i): Lipschitz observables -/

/-- Center-evaluated Lipschitz observable estimate (Case 2 in the proof of Theorem 4.1):
for any globally `L_a`-Lipschitz observable `a`, the RMSE of `z ↦ a (centerFlow1D ... z t)` is
bounded by `C(t) * √((1 - ε) / M)` under the subquadratic condition alone. -/
theorem error_estimate_center_lipschitz {μ C_V : ℝ} {γ : ℂ} {V' V'' : ℝ → ℝ}
    (hCV : 0 ≤ C_V) (hV' : ∀ q, HasDerivAt V' (V'' q) q) (hV''_bdd : ∀ q, |V'' q| ≤ C_V)
    {S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS₀ : S₀.PosDef)
    (z₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ)
    {L_a : ℝ≥0} {a : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ} (ha : LipschitzWith L_a a) :
    ∃ C ≥ 0, ∀ {ε : ℝ} {M : ℕ}, 0 < ε → ε < 1 → 0 < M →
      monteCarloRMSE (samplingMeasure ε z₀ S₀) M
        (fun z ↦ a (centerFlow1D V' γ μ
          (lipschitzWith_centerField1D (lipschitzWith_of_abs_deriv_le hCV hV' hV''_bdd) γ μ)
          z t)) ≤
        C * Real.sqrt ((1 - ε) / M) := by
  let hL := lipschitzWith_centerField1D (lipschitzWith_of_abs_deriv_le hCV hV' hV''_bdd) γ μ
  set E : ℝ := Real.exp ((centerFieldLipConst C_V γ μ : ℝ) * |t|)
  refine ⟨((L_a : ℝ) * E) * Real.sqrt S₀.trace, by positivity, fun {ε M} _ hε₁ hM ↦ ?_⟩
  set f : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun z ↦ a (centerFlow1D V' γ μ hL z t)
  have hf_cont : Continuous f := ha.continuous.comp (continuous_centerFlow1D_init V' γ μ hL t)
  have hdiff : ∀ z, |f z - f z₀| ≤ ((L_a : ℝ) * E) * ‖z - z₀‖ := fun z ↦ by
    have h1 : |f z - f z₀| ≤
        (L_a : ℝ) * ‖centerFlow1D V' γ μ hL z t - centerFlow1D V' γ μ hL z₀ t‖ := by
      simpa [f, Real.dist_eq, dist_eq_norm] using
        ha.dist_le_mul (centerFlow1D V' γ μ hL z t) (centerFlow1D V' γ μ hL z₀ t)
    have hflow : ‖centerFlow1D V' γ μ hL z t - centerFlow1D V' γ μ hL z₀ t‖ ≤ E * ‖z - z₀‖ :=
      norm_centerFlow1D_sub_le V' γ μ hL z z₀ t
    have h2 := mul_le_mul_of_nonneg_left hflow L_a.coe_nonneg
    linarith
  exact monteCarloRMSE_le_of_abs_sub_le_linear (by positivity) hε₁.le hM hS₀.posSemidef
    hf_cont hdiff

/-- Continuity of the single-packet observable map `z ↦ evolvedPacketObservable1D ... a z` for
any globally Lipschitz observable `a` when `V''` is continuous. -/
theorem continuous_evolvedPacketObservable1D_of_lipschitz {α β : ℝ} {γ : ℂ} {μ : ℝ}
    {V' V'' : ℝ → ℝ} {K : ℝ≥0} (hL : LipschitzWith K (centerField1D V' γ μ))
    (hV'' : Continuous V'') {S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS₀ : S₀.PosDef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : γ.re ^ 2 ≤ α * β)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    {L_a : ℝ≥0} {a : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ} (ha : LipschitzWith L_a a) :
    Continuous (evolvedPacketObservable1D α β γ μ V' V'' hL S₀ ε t a) := by
  set f := evolvedPacketObservable1D α β γ μ V' V'' hL S₀ ε t a
  set I_g : ℝ := ∫ g : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
    ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)))
  have hIg_nn : 0 ≤ I_g := MeasureTheory.integral_nonneg fun g ↦ norm_nonneg g
  refine continuous_iff_continuousAt.mpr fun z₁ ↦ ?_
  have hS_cont : Continuous (fun z ↦ covFlow1D α β γ μ V' V'' hL S₀ z t) :=
    continuous_covFlow1D_init α β hL hV'' S₀ t
  have hentry_cont : ∀ i j : Fin 1 ⊕ Fin 1,
      Continuous (fun z ↦ |covFlow1D α β γ μ V' V'' hL S₀ z t i j -
        covFlow1D α β γ μ V' V'' hL S₀ z₁ t i j|) := fun i j ↦
    (((continuous_apply j).comp ((continuous_apply i).comp hS_cont)).sub continuous_const).abs
  let entrySum : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun z ↦
    |covFlow1D α β γ μ V' V'' hL S₀ z t (Sum.inl 0) (Sum.inl 0) -
      covFlow1D α β γ μ V' V'' hL S₀ z₁ t (Sum.inl 0) (Sum.inl 0)| +
    |covFlow1D α β γ μ V' V'' hL S₀ z t (Sum.inl 0) (Sum.inr 0) -
      covFlow1D α β γ μ V' V'' hL S₀ z₁ t (Sum.inl 0) (Sum.inr 0)| +
    |covFlow1D α β γ μ V' V'' hL S₀ z t (Sum.inr 0) (Sum.inl 0) -
      covFlow1D α β γ μ V' V'' hL S₀ z₁ t (Sum.inr 0) (Sum.inl 0)| +
    |covFlow1D α β γ μ V' V'' hL S₀ z t (Sum.inr 0) (Sum.inr 0) -
      covFlow1D α β γ μ V' V'' hL S₀ z₁ t (Sum.inr 0) (Sum.inr 0)|
  let bound : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun z ↦
    (L_a : ℝ) * ‖centerFlow1D V' γ μ hL z t - centerFlow1D V' γ μ hL z₁ t‖ +
      (L_a : ℝ) * Real.sqrt ε * (2 * Real.sqrt (2 * entrySum z)) * I_g
  have hbound_cont : Continuous bound := by
    have h1 : Continuous (fun z ↦ ‖centerFlow1D V' γ μ hL z t - centerFlow1D V' γ μ hL z₁ t‖) :=
      ((continuous_centerFlow1D_init V' γ μ hL t).sub continuous_const).norm
    have h2 : Continuous entrySum :=
      (((hentry_cont (Sum.inl 0) (Sum.inl 0)).add (hentry_cont (Sum.inl 0) (Sum.inr 0))).add
        (hentry_cont (Sum.inr 0) (Sum.inl 0))).add (hentry_cont (Sum.inr 0) (Sum.inr 0))
    exact (continuous_const.mul h1).add
      (((continuous_const.mul (continuous_const.mul (continuous_const.mul h2).sqrt)).mul
        continuous_const))
  have hbound_zero : bound z₁ = 0 := by simp [bound, entrySum]
  have hle : ∀ z, dist (f z) (f z₁) ≤ bound z := fun z ↦ by
    rw [Real.dist_eq]
    have h1 := abs_packetObservable_sub_le_of_lipschitz
      (z₁ := centerFlow1D V' γ μ hL z t) (z₂ := centerFlow1D V' γ μ hL z₁ t) hε
      (posDef_covFlow1D hL hV'' hS₀ hα hβ hγ z ht).posSemidef
      (posDef_covFlow1D hL hV'' hS₀ hα hβ hγ z₁ ht).posSemidef ha
    have h2 := opNorm_toEuclideanCLM_sqrt_sub_le_of_nonneg
      (posDef_covFlow1D hL hV'' hS₀ hα hβ hγ z ht).posSemidef
      (posDef_covFlow1D hL hV'' hS₀ hα hβ hγ z₁ ht).posSemidef
    have h3 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (covFlow1D α β γ μ V' V'' hL S₀ z t - covFlow1D α β γ μ V' V'' hL S₀ z₁ t)‖ ≤
        2 * entrySum z := by
      refine (opNorm_toEuclideanCLM_le_1D _).trans ?_
      have h4 := linfty_opNorm_le_entry_sum
        (covFlow1D α β γ μ V' V'' hL S₀ z t - covFlow1D α β γ μ V' V'' hL S₀ z₁ t)
      have h4' : ‖covFlow1D α β γ μ V' V'' hL S₀ z t - covFlow1D α β γ μ V' V'' hL S₀ z₁ t‖ ≤
          entrySum z := by simpa [entrySum, Matrix.sub_apply] using h4
      linarith
    have hsqrt : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (CFC.sqrt (covFlow1D α β γ μ V' V'' hL S₀ z t) -
          CFC.sqrt (covFlow1D α β γ μ V' V'' hL S₀ z₁ t))‖ ≤
        2 * Real.sqrt (2 * entrySum z) :=
      h2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) (by positivity))
    have hprod := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ (L_a : ℝ) * Real.sqrt ε)) hIg_nn
    change |packetObservable ε (centerFlow1D V' γ μ hL z t)
        (covFlow1D α β γ μ V' V'' hL S₀ z t) a -
      packetObservable ε (centerFlow1D V' γ μ hL z₁ t)
        (covFlow1D α β γ μ V' V'' hL S₀ z₁ t) a| ≤
      (L_a : ℝ) * ‖centerFlow1D V' γ μ hL z t - centerFlow1D V' γ μ hL z₁ t‖ +
        (L_a : ℝ) * Real.sqrt ε * (2 * Real.sqrt (2 * entrySum z)) * I_g
    linarith [h1, hprod]
  have htend : Filter.Tendsto (fun z ↦ dist (f z) (f z₁)) (nhds z₁) (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hbound_zero ▸ hbound_cont.continuousAt.tendsto) (fun _ ↦ dist_nonneg) hle
  exact tendsto_iff_dist_tendsto_zero.mpr htend

/-- Theorem 4.1(i) for globally Lipschitz observables `a(x, ξ)` (repaired with
`LocallyLipschitz V''` to control the trajectory-dependent covariance flow `Σ(z, t)`): for
`t ≥ 0`, the FGS Monte Carlo RMSE satisfies `E_a(ε, M, t) ≤ C(t) * √((1 - ε) / M)` with `C(t)`
independent of `ε` and `M`. -/
theorem error_estimate_lipschitz {α β μ C_V : ℝ} {γ : ℂ} {V' V'' : ℝ → ℝ}
    (hCV : 0 ≤ C_V) (hV' : ∀ q, HasDerivAt V' (V'' q) q) (hV''_bdd : ∀ q, |V'' q| ≤ C_V)
    (hV''_loc : LocallyLipschitz V'')
    {S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS₀ : S₀.PosDef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : γ.re ^ 2 ≤ α * β)
    (z₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) {t : ℝ} (ht : 0 ≤ t)
    {L_a : ℝ≥0} {a : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ} (ha : LipschitzWith L_a a) :
    ∃ C ≥ 0, ∀ {ε : ℝ} {M : ℕ}, 0 < ε → ε < 1 → 0 < M →
      monteCarloRMSE (samplingMeasure ε z₀ S₀) M
        (evolvedPacketObservable1D α β γ μ V' V''
          (lipschitzWith_centerField1D (lipschitzWith_of_abs_deriv_le hCV hV' hV''_bdd) γ μ)
          S₀ ε t a) ≤
        C * Real.sqrt ((1 - ε) / M) := by
  let hL := lipschitzWith_centerField1D (lipschitzWith_of_abs_deriv_le hCV hV' hV''_bdd) γ μ
  have hV''_cont : Continuous V'' := hV''_loc.continuous
  obtain ⟨lam, hlam_pos, hlam⟩ :=
    exists_lower_coercivity_covFlow1D_euclidean hL hV''_cont hV''_bdd hS₀ hα hβ hγ ht
  obtain ⟨L_S, hL_S_nn, hL_S⟩ :=
    exists_lipschitz_covFlow1D_at α β hL hV''_bdd hV''_loc S₀ z₀ ht
  set E : ℝ := Real.exp ((centerFieldLipConst C_V γ μ : ℝ) * |t|)
  set I_g : ℝ := ∫ g : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
    ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)))
  have hIg_nn : 0 ≤ I_g := MeasureTheory.integral_nonneg fun g ↦ norm_nonneg g
  set K_tot : ℝ := (L_a : ℝ) * E + (L_a : ℝ) * ((2 * Real.sqrt lam)⁻¹ * (2 * L_S)) * I_g
  have hK_nn : 0 ≤ K_tot := by positivity
  set C : ℝ := K_tot * Real.sqrt S₀.trace
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun {ε M} hε₀ hε₁ hM ↦ ?_⟩
  set f := evolvedPacketObservable1D α β γ μ V' V'' hL S₀ ε t a
  have hf_cont : Continuous f :=
    continuous_evolvedPacketObservable1D_of_lipschitz hL hV''_cont hS₀ hα hβ hγ hε₀.le ht ha
  have hdiff : ∀ z, |f z - f z₀| ≤ K_tot * ‖z - z₀‖ := fun z ↦ by
    have h1 := abs_packetObservable_sub_le_of_lipschitz
      (z₁ := centerFlow1D V' γ μ hL z t) (z₂ := centerFlow1D V' γ μ hL z₀ t) hε₀.le
      (posDef_covFlow1D hL hV''_cont hS₀ hα hβ hγ z ht).posSemidef
      (posDef_covFlow1D hL hV''_cont hS₀ hα hβ hγ z₀ ht).posSemidef ha
    have h2 := opNorm_toEuclideanCLM_sqrt_sub_le hlam_pos
      (posDef_covFlow1D hL hV''_cont hS₀ hα hβ hγ z ht).posSemidef
      (posDef_covFlow1D hL hV''_cont hS₀ hα hβ hγ z₀ ht).posSemidef
      (fun v ↦ hlam z v) (fun v ↦ hlam z₀ v)
    have h3 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (covFlow1D α β γ μ V' V'' hL S₀ z t - covFlow1D α β γ μ V' V'' hL S₀ z₀ t)‖ ≤
        2 * L_S * ‖z - z₀‖ := by
      refine (opNorm_toEuclideanCLM_le_1D _).trans ?_
      have h4 := hL_S z
      linarith
    have hsqrt_diff : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (CFC.sqrt (covFlow1D α β γ μ V' V'' hL S₀ z t) -
          CFC.sqrt (covFlow1D α β γ μ V' V'' hL S₀ z₀ t))‖ ≤
        (2 * Real.sqrt lam)⁻¹ * (2 * L_S) * ‖z - z₀‖ := by
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (2 * Real.sqrt lam)⁻¹)
      linarith
    have hsqrt_ε : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε₁.le
    have hterm1 : (L_a : ℝ) * ‖centerFlow1D V' γ μ hL z t - centerFlow1D V' γ μ hL z₀ t‖ ≤
        (L_a : ℝ) * E * ‖z - z₀‖ := by
      have hflow : ‖centerFlow1D V' γ μ hL z t - centerFlow1D V' γ μ hL z₀ t‖ ≤ E * ‖z - z₀‖ :=
        norm_centerFlow1D_sub_le V' γ μ hL z z₀ t
      have h4 := mul_le_mul_of_nonneg_left hflow L_a.coe_nonneg
      linarith
    have hterm2 : (L_a : ℝ) * Real.sqrt ε *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (CFC.sqrt (covFlow1D α β γ μ V' V'' hL S₀ z t) -
            CFC.sqrt (covFlow1D α β γ μ V' V'' hL S₀ z₀ t))‖ * I_g ≤
        (L_a : ℝ) * ((2 * Real.sqrt lam)⁻¹ * (2 * L_S)) * I_g * ‖z - z₀‖ := by
      have h_a : (L_a : ℝ) * Real.sqrt ε ≤ (L_a : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hsqrt_ε L_a.coe_nonneg
      have h_b := mul_le_mul h_a hsqrt_diff (norm_nonneg _) L_a.coe_nonneg
      have h_c := mul_le_mul_of_nonneg_right h_b hIg_nn
      linarith
    change |packetObservable ε (centerFlow1D V' γ μ hL z t)
        (covFlow1D α β γ μ V' V'' hL S₀ z t) a -
      packetObservable ε (centerFlow1D V' γ μ hL z₀ t)
        (covFlow1D α β γ μ V' V'' hL S₀ z₀ t) a| ≤ _
    calc |packetObservable ε (centerFlow1D V' γ μ hL z t)
            (covFlow1D α β γ μ V' V'' hL S₀ z t) a -
          packetObservable ε (centerFlow1D V' γ μ hL z₀ t)
            (covFlow1D α β γ μ V' V'' hL S₀ z₀ t) a|
        ≤ (L_a : ℝ) * ‖centerFlow1D V' γ μ hL z t - centerFlow1D V' γ μ hL z₀ t‖ +
          (L_a : ℝ) * Real.sqrt ε *
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
              (CFC.sqrt (covFlow1D α β γ μ V' V'' hL S₀ z t) -
                CFC.sqrt (covFlow1D α β γ μ V' V'' hL S₀ z₀ t))‖ * I_g := h1
      _ ≤ (L_a : ℝ) * E * ‖z - z₀‖ +
          (L_a : ℝ) * ((2 * Real.sqrt lam)⁻¹ * (2 * L_S)) * I_g * ‖z - z₀‖ :=
          add_le_add hterm1 hterm2
      _ = K_tot * ‖z - z₀‖ := by simp only [K_tot]; ring
  exact monteCarloRMSE_le_of_abs_sub_le_linear hK_nn hε₁.le hM hS₀.posSemidef hf_cont hdiff

/-! ### Theorem 4.1(ii): Quadratic observables -/

/-- Theorem 4.1(ii) for quadratic observables `y ↦ ⟪y, Q y⟫ + ⟪b, y⟫ + c` (repaired with
`LocallyLipschitz V''` to control the covariance trace term `ε * tr(Q Σ(z, t))`): for `t ≥ 0`,
the FGS Monte Carlo RMSE satisfies `E_a(ε, M, t) ≤ C(t) * √((1 - ε) / M)` with `C(t)`
independent of `ε` and `M`. -/
theorem error_estimate_quadratic {α β μ C_V : ℝ} {γ : ℂ} {V' V'' : ℝ → ℝ}
    (hCV : 0 ≤ C_V) (hV' : ∀ q, HasDerivAt V' (V'' q) q) (hV''_bdd : ∀ q, |V'' q| ≤ C_V)
    (hV''_loc : LocallyLipschitz V'')
    {S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS₀ : S₀.PosDef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : γ.re ^ 2 ≤ α * β)
    (z₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) {t : ℝ} (ht : 0 ≤ t)
    (Q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (b : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (c : ℝ) :
    ∃ C ≥ 0, ∀ {ε : ℝ} {M : ℕ}, 0 < ε → ε < 1 → 0 < M →
      monteCarloRMSE (samplingMeasure ε z₀ S₀) M
        (evolvedPacketObservable1D α β γ μ V' V''
          (lipschitzWith_centerField1D (lipschitzWith_of_abs_deriv_le hCV hV' hV''_bdd) γ μ)
          S₀ ε t (fun y ↦ inner ℝ y (Q.toEuclideanLin y) + inner ℝ b y + c)) ≤
        C * Real.sqrt ((1 - ε) / M) := by
  let hL := lipschitzWith_centerField1D (lipschitzWith_of_abs_deriv_le hCV hV' hV''_bdd) γ μ
  have hV''_cont : Continuous V'' := hV''_loc.continuous
  obtain ⟨L_S, hL_S_nn, hL_S⟩ :=
    exists_lipschitz_covFlow1D_at α β hL hV''_bdd hV''_loc S₀ z₀ ht
  set E : ℝ := Real.exp ((centerFieldLipConst C_V γ μ : ℝ) * |t|)
  set zbar := centerFlow1D V' γ μ hL z₀ t
  set QT := Matrix.toEuclideanCLM (𝕜 := ℝ) Q
  set A₁ : ℝ := (2 * ‖QT‖ * ‖zbar‖ + ‖b‖) * E + 2 * ‖Q‖ * L_S
  set A₂ : ℝ := ‖QT‖ * E ^ 2
  have hA₁_nn : 0 ≤ A₁ := by positivity
  have hA₂_nn : 0 ≤ A₂ := by positivity
  have hS₀_tr : 0 ≤ S₀.trace := hS₀.posSemidef.trace_nonneg
  set C : ℝ := Real.sqrt (2 * A₁ ^ 2 * S₀.trace + 12 * A₂ ^ 2 * S₀.trace ^ 2)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨C, hC, fun {ε M} hε₀ hε₁ hM ↦ ?_⟩
  set f := evolvedPacketObservable1D α β γ μ V' V'' hL S₀ ε t
    (fun y ↦ inner ℝ y (Q.toEuclideanLin y) + inner ℝ b y + c)
  have hf_eq : ∀ z, f z =
      inner ℝ (centerFlow1D V' γ μ hL z t) (QT (centerFlow1D V' γ μ hL z t)) +
        inner ℝ b (centerFlow1D V' γ μ hL z t) + c +
        ε * (Q * covFlow1D α β γ μ V' V'' hL S₀ z t).trace := fun z ↦
    evolvedPacketObservable1D_quadratic hL hV''_cont hS₀ hα hβ hγ hε₀.le ht Q b c z
  have hf_cont : Continuous f := by
    have heq : f = fun z ↦
        inner ℝ (centerFlow1D V' γ μ hL z t) (QT (centerFlow1D V' γ μ hL z t)) +
          inner ℝ b (centerFlow1D V' γ μ hL z t) + c +
          ε * (Q * covFlow1D α β γ μ V' V'' hL S₀ z t).trace := funext hf_eq
    rw [heq]
    have hflow := continuous_centerFlow1D_init V' γ μ hL t
    have hcov := continuous_covFlow1D_init α β hL hV''_cont S₀ t
    have htr_cont : Continuous (fun z ↦ (Q * covFlow1D α β γ μ V' V'' hL S₀ z t).trace) := by
      have hmul : Continuous (fun z ↦ Q * covFlow1D α β γ μ V' V'' hL S₀ z t) :=
        continuous_const.mul hcov
      have htr_eq : (fun z ↦ (Q * covFlow1D α β γ μ V' V'' hL S₀ z t).trace) =
          fun z ↦ (Q * covFlow1D α β γ μ V' V'' hL S₀ z t) (Sum.inl 0) (Sum.inl 0) +
            (Q * covFlow1D α β γ μ V' V'' hL S₀ z t) (Sum.inr 0) (Sum.inr 0) := by
        funext z; simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
      rw [htr_eq]
      exact ((continuous_apply (Sum.inl 0)).comp ((continuous_apply (Sum.inl 0)).comp hmul)).add
        ((continuous_apply (Sum.inr 0)).comp ((continuous_apply (Sum.inr 0)).comp hmul))
    exact (((hflow.inner (QT.continuous.comp hflow)).add ((innerSL ℝ b).continuous.comp hflow)).add
      continuous_const).add (continuous_const.mul htr_cont)
  have hdiff : ∀ z, |f z - f z₀| ≤ A₁ * ‖z - z₀‖ + A₂ * ‖z - z₀‖ ^ 2 := fun z ↦ by
    set zt := centerFlow1D V' γ μ hL z t
    set δz := zt - zbar
    set ΔS := covFlow1D α β γ μ V' V'' hL S₀ z t - covFlow1D α β γ μ V' V'' hL S₀ z₀ t
    have hδz : ‖δz‖ ≤ E * ‖z - z₀‖ := norm_centerFlow1D_sub_le V' γ μ hL z z₀ t
    have hexpand : f z - f z₀ =
        inner ℝ zbar (QT δz) + inner ℝ δz (QT zbar) + inner ℝ b δz +
          ε * (Q * ΔS).trace + inner ℝ δz (QT δz) := by
      have hfz : f z = inner ℝ zt (QT zt) + inner ℝ b zt + c +
          ε * (Q * covFlow1D α β γ μ V' V'' hL S₀ z t).trace := hf_eq z
      have hfz₀ : f z₀ = inner ℝ zbar (QT zbar) + inner ℝ b zbar + c +
          ε * (Q * covFlow1D α β γ μ V' V'' hL S₀ z₀ t).trace := hf_eq z₀
      rw [hfz, hfz₀]
      have hzt : zt = zbar + δz := by simp [δz]
      have htr_sub : (Q * covFlow1D α β γ μ V' V'' hL S₀ z t).trace -
          (Q * covFlow1D α β γ μ V' V'' hL S₀ z₀ t).trace = (Q * ΔS).trace := by
        rw [← Matrix.trace_sub, ← Matrix.mul_sub]
      have htr_ε : ε * (Q * covFlow1D α β γ μ V' V'' hL S₀ z t).trace -
          ε * (Q * covFlow1D α β γ μ V' V'' hL S₀ z₀ t).trace = ε * (Q * ΔS).trace := by
        rw [← mul_sub, htr_sub]
      have hq : inner ℝ zt (QT zt) - inner ℝ zbar (QT zbar) =
          inner ℝ zbar (QT δz) + inner ℝ δz (QT zbar) + inner ℝ δz (QT δz) := by
        conv_lhs => rw [hzt]
        simp only [map_add, inner_add_left, inner_add_right]
        ring
      have hb : inner ℝ b zt - inner ℝ b zbar = inner ℝ b δz := by
        rw [← inner_sub_right]
      linarith
    rw [hexpand]
    have ht1 : |inner ℝ zbar (QT δz)| ≤ ‖QT‖ * ‖zbar‖ * ‖δz‖ := by
      calc |inner ℝ zbar (QT δz)| ≤ ‖zbar‖ * ‖QT δz‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖zbar‖ * (‖QT‖ * ‖δz‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm QT δz) (norm_nonneg zbar)
        _ = ‖QT‖ * ‖zbar‖ * ‖δz‖ := by ring
    have ht2 : |inner ℝ δz (QT zbar)| ≤ ‖QT‖ * ‖zbar‖ * ‖δz‖ := by
      calc |inner ℝ δz (QT zbar)| ≤ ‖δz‖ * ‖QT zbar‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖δz‖ * (‖QT‖ * ‖zbar‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm QT zbar) (norm_nonneg δz)
        _ = ‖QT‖ * ‖zbar‖ * ‖δz‖ := by ring
    have ht3 : |inner ℝ b δz| ≤ ‖b‖ * ‖δz‖ := abs_real_inner_le_norm _ _
    have ht4 : |ε * (Q * ΔS).trace| ≤ 2 * ‖Q‖ * L_S * ‖z - z₀‖ := by
      rw [abs_mul, abs_of_pos hε₀]
      have htr := abs_trace_mul_le_1D Q ΔS
      have hLS := hL_S z
      have h1 : |(Q * ΔS).trace| ≤ 2 * ‖Q‖ * L_S * ‖z - z₀‖ := by
        have := mul_le_mul_of_nonneg_left hLS (by positivity : 0 ≤ 2 * ‖Q‖)
        linarith
      have h2 := mul_le_mul_of_nonneg_right hε₁.le (by positivity : 0 ≤ |(Q * ΔS).trace|)
      linarith
    have ht5 : |inner ℝ δz (QT δz)| ≤ A₂ * ‖z - z₀‖ ^ 2 := by
      have hsq : ‖δz‖ ^ 2 ≤ (E * ‖z - z₀‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg δz) hδz 2
      calc |inner ℝ δz (QT δz)| ≤ ‖δz‖ * ‖QT δz‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖δz‖ * (‖QT‖ * ‖δz‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm QT δz) (norm_nonneg δz)
        _ = ‖QT‖ * ‖δz‖ ^ 2 := by ring
        _ ≤ ‖QT‖ * (E * ‖z - z₀‖) ^ 2 := mul_le_mul_of_nonneg_left hsq (norm_nonneg QT)
        _ = A₂ * ‖z - z₀‖ ^ 2 := by simp only [A₂]; ring
    have hlin : (2 * ‖QT‖ * ‖zbar‖ + ‖b‖) * ‖δz‖ ≤ (2 * ‖QT‖ * ‖zbar‖ + ‖b‖) * E * ‖z - z₀‖ := by
      have := mul_le_mul_of_nonneg_left hδz (by positivity : 0 ≤ 2 * ‖QT‖ * ‖zbar‖ + ‖b‖)
      linarith
    have htri1 := abs_add_le
      (inner ℝ zbar (QT δz) + inner ℝ δz (QT zbar) + inner ℝ b δz + ε * (Q * ΔS).trace)
      (inner ℝ δz (QT δz))
    have htri2 := abs_add_le
      (inner ℝ zbar (QT δz) + inner ℝ δz (QT zbar) + inner ℝ b δz) (ε * (Q * ΔS).trace)
    have htri3 := abs_add_le (inner ℝ zbar (QT δz) + inner ℝ δz (QT zbar)) (inner ℝ b δz)
    have htri4 := abs_add_le (inner ℝ zbar (QT δz)) (inner ℝ δz (QT zbar))
    have hA₁_eq : (2 * ‖QT‖ * ‖zbar‖ + ‖b‖) * E * ‖z - z₀‖ + 2 * ‖Q‖ * L_S * ‖z - z₀‖ =
        A₁ * ‖z - z₀‖ := by simp only [A₁]; ring
    linarith
  have hf_mem : MemLp f 2 (samplingMeasure ε z₀ S₀) := by
    refine memLp_two_of_quadratic_bound_samplingMeasure hf_cont.aestronglyMeasurable
      (C₀ := ‖f z₀‖) (C₁ := A₁) (C₂ := A₂) fun z ↦ ?_
    have hnorm : ‖f z - f z₀‖ ≤ A₁ * ‖z - z₀‖ + A₂ * ‖z - z₀‖ ^ 2 := by
      simpa [Real.norm_eq_abs] using hdiff z
    calc ‖f z‖ = ‖f z₀ + (f z - f z₀)‖ := by ring_nf
      _ ≤ ‖f z₀‖ + ‖f z - f z₀‖ := norm_add_le _ _
      _ ≤ ‖f z₀‖ + A₁ * ‖z - z₀‖ + A₂ * ‖z - z₀‖ ^ 2 := by linarith
  have hpw : ∀ z, (f z - f z₀) ^ 2 ≤ 2 * A₁ ^ 2 * ‖z - z₀‖ ^ 2 + 2 * A₂ ^ 2 * ‖z - z₀‖ ^ 4 := by
    intro z
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hdiff z) 2
    rw [sq_abs] at h1
    nlinarith [sq_nonneg (A₁ * ‖z - z₀‖ - A₂ * ‖z - z₀‖ ^ 2)]
  have : IsProbabilityMeasure (samplingMeasure ε z₀ S₀) :=
    isProbabilityMeasure_samplingMeasure ε z₀ S₀
  have hint_sq : Integrable (fun z ↦ (f z - f z₀) ^ 2) (samplingMeasure ε z₀ S₀) :=
    (hf_mem.sub (memLp_const (f z₀))).integrable_sq
  have hint_rhs : Integrable
      (fun z ↦ 2 * A₁ ^ 2 * ‖z - z₀‖ ^ 2 + 2 * A₂ ^ 2 * ‖z - z₀‖ ^ 4)
      (samplingMeasure ε z₀ S₀) :=
    ((integrable_norm_sq_sub_samplingMeasure ε z₀ S₀).const_mul (2 * A₁ ^ 2)).add
      ((integrable_norm_pow_four_sub_samplingMeasure ε z₀ S₀).const_mul (2 * A₂ ^ 2))
  have hB : ∫ z, (f z - f z₀) ^ 2 ∂(samplingMeasure ε z₀ S₀) ≤ C ^ 2 * (1 - ε) := by
    have hle := MeasureTheory.integral_mono hint_sq hint_rhs hpw
    rw [MeasureTheory.integral_add
        ((integrable_norm_sq_sub_samplingMeasure ε z₀ S₀).const_mul _)
        ((integrable_norm_pow_four_sub_samplingMeasure ε z₀ S₀).const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_norm_sq_sub_samplingMeasure hε₁.le hS₀.posSemidef] at hle
    have h4 := integral_norm_pow_four_sub_samplingMeasure_le (n := 1) (z₀ := z₀) hε₁.le
      hS₀.posSemidef
    have hcard : (Fintype.card (Fin 1 ⊕ Fin 1) : ℝ) = 2 := by norm_num
    rw [hcard] at h4
    have h1ε_sq : (1 - ε) ^ 2 ≤ 1 - ε := by nlinarith
    have hterm4 : 2 * A₂ ^ 2 * ∫ z, ‖z - z₀‖ ^ 4 ∂(samplingMeasure ε z₀ S₀) ≤
        12 * A₂ ^ 2 * S₀.trace ^ 2 * (1 - ε) := by
      have h4a := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * A₂ ^ 2)
      have h4b : 2 * A₂ ^ 2 * (3 * 2 * (1 - ε) ^ 2 * S₀.trace ^ 2) =
          12 * A₂ ^ 2 * S₀.trace ^ 2 * (1 - ε) ^ 2 := by ring
      have h4c := mul_le_mul_of_nonneg_left h1ε_sq (by positivity : 0 ≤ 12 * A₂ ^ 2 * S₀.trace ^ 2)
      linarith
    have hCsq : C ^ 2 = 2 * A₁ ^ 2 * S₀.trace + 12 * A₂ ^ 2 * S₀.trace ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [hCsq]
    linarith
  exact monteCarloRMSE_le_mul_sqrt_sub_div hC hM hf_mem hB

/-! ### Corollary 4.1: Closed-system Wigner equation (`α = β = 0`, `γ = 0`, `μ = 0`) -/

/-- Corollary 4.1 for the closed-system Wigner equation (zero dissipation `α = β = 0`, `γ = 0`,
`μ = 0`): affine observables satisfy the `ε`-independent `O(√((1 - ε) / M))` RMSE bound under
the subquadratic condition alone. -/
theorem error_estimate_wigner_closed_affine {C_V : ℝ} {V' V'' : ℝ → ℝ}
    (hCV : 0 ≤ C_V) (hV' : ∀ q, HasDerivAt V' (V'' q) q) (hV''_bdd : ∀ q, |V'' q| ≤ C_V)
    {S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS₀ : S₀.PosDef)
    (z₀ c : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (d t : ℝ) :
    ∃ C ≥ 0, ∀ {ε : ℝ} {M : ℕ}, 0 < ε → ε < 1 → 0 < M →
      monteCarloRMSE (samplingMeasure ε z₀ S₀) M
        (evolvedPacketObservable1D 0 0 0 0 V' V''
          (lipschitzWith_centerField1D (lipschitzWith_of_abs_deriv_le hCV hV' hV''_bdd) 0 0)
          S₀ ε t (fun y ↦ inner ℝ c y + d)) ≤
        C * Real.sqrt ((1 - ε) / M) :=
  error_estimate_affine hCV hV' hV''_bdd hS₀ z₀ c d t

/-- Corollary 4.1 for the closed-system Wigner equation: globally Lipschitz observables satisfy
the `ε`-independent `O(√((1 - ε) / M))` RMSE bound under `LocallyLipschitz V''`. -/
theorem error_estimate_wigner_closed_lipschitz {C_V : ℝ} {V' V'' : ℝ → ℝ}
    (hCV : 0 ≤ C_V) (hV' : ∀ q, HasDerivAt V' (V'' q) q) (hV''_bdd : ∀ q, |V'' q| ≤ C_V)
    (hV''_loc : LocallyLipschitz V'')
    {S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS₀ : S₀.PosDef)
    (z₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) {t : ℝ} (ht : 0 ≤ t)
    {L_a : ℝ≥0} {a : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ} (ha : LipschitzWith L_a a) :
    ∃ C ≥ 0, ∀ {ε : ℝ} {M : ℕ}, 0 < ε → ε < 1 → 0 < M →
      monteCarloRMSE (samplingMeasure ε z₀ S₀) M
        (evolvedPacketObservable1D 0 0 0 0 V' V''
          (lipschitzWith_centerField1D (lipschitzWith_of_abs_deriv_le hCV hV' hV''_bdd) 0 0)
          S₀ ε t a) ≤
        C * Real.sqrt ((1 - ε) / M) :=
  error_estimate_lipschitz hCV hV' hV''_bdd hV''_loc hS₀ le_rfl le_rfl (by norm_num) z₀ ht ha

/-- Corollary 4.1 for the closed-system Wigner equation: quadratic observables satisfy the
`ε`-independent `O(√((1 - ε) / M))` RMSE bound under `LocallyLipschitz V''`. -/
theorem error_estimate_wigner_closed_quadratic {C_V : ℝ} {V' V'' : ℝ → ℝ}
    (hCV : 0 ≤ C_V) (hV' : ∀ q, HasDerivAt V' (V'' q) q) (hV''_bdd : ∀ q, |V'' q| ≤ C_V)
    (hV''_loc : LocallyLipschitz V'')
    {S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS₀ : S₀.PosDef)
    (z₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) {t : ℝ} (ht : 0 ≤ t)
    (Q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (b : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (c : ℝ) :
    ∃ C ≥ 0, ∀ {ε : ℝ} {M : ℕ}, 0 < ε → ε < 1 → 0 < M →
      monteCarloRMSE (samplingMeasure ε z₀ S₀) M
        (evolvedPacketObservable1D 0 0 0 0 V' V''
          (lipschitzWith_centerField1D (lipschitzWith_of_abs_deriv_le hCV hV' hV''_bdd) 0 0)
          S₀ ε t (fun y ↦ inner ℝ y (Q.toEuclideanLin y) + inner ℝ b y + c)) ≤
        C * Real.sqrt ((1 - ε) / M) :=
  error_estimate_quadratic hCV hV' hV''_bdd hV''_loc hS₀ le_rfl le_rfl (by norm_num) z₀ ht Q b c

/-! ### Non-vacuity witness (Example 1) -/

/-- Joint non-vacuity witness for Theorem 4.1 instantiated on Example 1 (`V(x) = x² / 2 + x`,
`V'(x) = x + 1`, `V''(x) = 1`, `C_V = 1`, `α = 0.4`, `β = 0.1`, `γ = i`, `μ = -1`,
`z₀ = (-0.1, 0.2)`, `S₀ = diag(5, 5)`, `t = 0.5`), obtaining explicit `O(√((1 - ε) / M))`
RMSE bounds for position `x`, the Lipschitz observable `‖y‖`, and kinetic energy `ξ²`. -/
theorem errorAnalysis_example1_nonvacuous :
    let α : ℝ := 0.4
    let β : ℝ := 0.1
    let γ : ℂ := Complex.I
    let μ : ℝ := -1
    let C_V : ℝ := 1
    let V' : ℝ → ℝ := fun q ↦ q + 1
    let V'' : ℝ → ℝ := fun _ ↦ 1
    let z₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ (-0.1 : ℝ)) (fun _ : Fin 1 ↦ (0.2 : ℝ)))
    let S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.diagonal (fun _ ↦ (5 : ℝ))
    let t : ℝ := 0.5
    ∃ (hCV : 0 ≤ C_V) (hV' : ∀ q, HasDerivAt V' (V'' q) q) (hV''_bdd : ∀ q, |V'' q| ≤ C_V),
      LocallyLipschitz V'' ∧ S₀.PosDef ∧ 0 ≤ α ∧ 0 ≤ β ∧ γ.re ^ 2 ≤ α * β ∧ 0 ≤ t ∧
      (∃ C ≥ 0, ∀ {ε : ℝ} {M : ℕ}, 0 < ε → ε < 1 → 0 < M →
        monteCarloRMSE (samplingMeasure ε z₀ S₀) M
          (evolvedPacketObservable1D α β γ μ V' V''
            (lipschitzWith_centerField1D (lipschitzWith_of_abs_deriv_le hCV hV' hV''_bdd) γ μ)
            S₀ ε t (fun y ↦ y (Sum.inl 0))) ≤
          C * Real.sqrt ((1 - ε) / M)) ∧
      (∃ C ≥ 0, ∀ {ε : ℝ} {M : ℕ}, 0 < ε → ε < 1 → 0 < M →
        monteCarloRMSE (samplingMeasure ε z₀ S₀) M
          (evolvedPacketObservable1D α β γ μ V' V''
            (lipschitzWith_centerField1D (lipschitzWith_of_abs_deriv_le hCV hV' hV''_bdd) γ μ)
            S₀ ε t (fun y ↦ ‖y‖)) ≤
          C * Real.sqrt ((1 - ε) / M)) ∧
      (∃ C ≥ 0, ∀ {ε : ℝ} {M : ℕ}, 0 < ε → ε < 1 → 0 < M →
        monteCarloRMSE (samplingMeasure ε z₀ S₀) M
          (evolvedPacketObservable1D α β γ μ V' V''
            (lipschitzWith_centerField1D (lipschitzWith_of_abs_deriv_le hCV hV' hV''_bdd) γ μ)
            S₀ ε t (fun y ↦ (y (Sum.inr 0)) ^ 2)) ≤
          C * Real.sqrt ((1 - ε) / M)) := by
  intro α β γ μ C_V V' V'' z₀ S₀ t
  have hCV : 0 ≤ C_V := by norm_num [C_V]
  have hV' : ∀ q, HasDerivAt V' (V'' q) q := fun q ↦ (hasDerivAt_id q).add_const (1 : ℝ)
  have hV''_bdd : ∀ q, |V'' q| ≤ C_V := fun _ ↦ by norm_num [V'', C_V]
  have hV''_loc : LocallyLipschitz V'' := (LipschitzWith.const (1 : ℝ)).locallyLipschitz
  have hS₀ : S₀.PosDef := Matrix.PosDef.diagonal (fun _ ↦ by norm_num)
  have hα : 0 ≤ α := by norm_num [α]
  have hβ : 0 ≤ β := by norm_num [β]
  have hγ : γ.re ^ 2 ≤ α * β := by simp [α, β, γ]; norm_num
  have ht : 0 ≤ t := by norm_num [t]
  have hpos := error_estimate_position (α := α) (β := β) (μ := μ) (γ := γ)
    hCV hV' hV''_bdd hS₀ z₀ t
  have hnorm_lip : LipschitzWith (1 : ℝ≥0) (fun y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖y‖) :=
    lipschitzWith_one_norm
  have hlip := error_estimate_lipschitz (μ := μ) hCV hV' hV''_bdd hV''_loc hS₀ hα hβ hγ z₀ ht
    hnorm_lip
  let Q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)))
  have hkin_eq : (fun y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
      inner ℝ y (Q.toEuclideanLin y) + inner ℝ (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) y + 0) =
      fun y ↦ (y (Sum.inr 0)) ^ 2 := by
    funext y
    simp only [inner_zero_left, add_zero, PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
    change (Q *ᵥ y.ofLp) (Sum.inl 0) * y.ofLp (Sum.inl 0) +
      (Q *ᵥ y.ofLp) (Sum.inr 0) * y.ofLp (Sum.inr 0) = y.ofLp (Sum.inr 0) ^ 2
    simp [Q, Matrix.mulVec_diagonal, sq]
  have hquad := error_estimate_quadratic (μ := μ) hCV hV' hV''_bdd hV''_loc hS₀ hα hβ hγ z₀ ht Q 0 0
  rw [hkin_eq] at hquad
  exact ⟨hCV, hV', hV''_bdd, hV''_loc, hS₀, hα, hβ, hγ, ht, hpos, hlip, hquad⟩

end Papers.arxiv_2512_14015

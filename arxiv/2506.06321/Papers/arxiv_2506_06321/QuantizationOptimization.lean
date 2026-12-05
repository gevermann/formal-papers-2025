module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anju Anand, Emrah Akyol, "On the Interplay
   of Privacy, Persuasion and Quantization", arXiv:2506.06321 (v1),
   https://arxiv.org/abs/2506.06321. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06321.Quantization
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.InformationTheory.KullbackLeibler.Finite
public import TauCeti.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Strategic Quantizer Optimization, KL Similarity, and Figure 2 Witness

This module formalizes the strategic quantizer gradient-descent algorithm (Algorithm 1),
boundary-derivative Leibniz optimality for slice thresholds, Mathlib `klDiv`-based quantizer
similarity and generalized sharp Gibbs' inequality under support inclusion, and the concrete
`M = 5` support-mismatch witness from Figure 2 of Anju Anand and Emrah Akyol, *"On the Interplay
of Privacy, Persuasion and Quantization"* (`arXiv:2506.06321v1`), under standard Lean axioms.

## Main declarations

* **Algorithm 1 gradient descent and finite-step bound**:
  * `quantizerGradStep`, `strategicQuantizerObjective`, `strategicQuantizerDeltaD`.
  * `strategicQuantizerPartialDeriv`, `hasGradientAt_comp_ofLp`, `gradient_comp_ofLp_apply`,
    `strategicQuantizerStep`, and `exists_pos_step_strategicQuantizerObjective_lt`.
  * `AlgorithmState`, `nextQuantizerState`, `iterateQuantizerState`,
    `algorithm_finite_steps_bound_le`, and `algorithm_finite_steps_bound`.
  * `hasDerivAt_intervalIntegral_binMSE` and `stationarity_intervalIntegral_binMSE`.
* **Quantizer KL divergence, Mathlib `klDiv`, and generalized Gibbs' inequality**:
  * `quantizerBinProb`, `quantizerKLDivergence`, `quantizerKLDivergence_nonneg`,
    `quantizerKLDivergence_eq_zero_iff`, `quantizerSimilarity`, and
    `quantizerSimilarity_eq_zero_of_theta_indep`.
  * `quantizerBinMeasure`, `klDiv_quantizerBinMeasure_eq_top_of_not_support`,
    `klDiv_quantizerBinMeasure_eq_ofReal`, `quantizerSimilarityENNReal`, and
    `quantizerSimilarityENNReal_eq_zero_of_theta_indep`.
* **Gaussian benchmark instantiations and Figure 2 (`M = 5`) witness**:
  * `gaussianBenchmark_quantizedDecoderDistortion_optimalDecoderLevel_le`,
    `gaussianBenchmark_quantizedEavesdropperDistortion_optimalEavesdropperEstimate_le`,
    `gaussianBenchmark_fullyRevealing_quantizerSimilarity_eq_zero`, and `gaussianReal_Ioc_pos`.
  * `fig2ThresholdSchedule`, `fig2_omitted_bins`, `fig2_active_bins_pos`,
    `fig2_theta2_all_bins_pos`, `fig2_klDiv_zero_one_eq_ofReal`, `fig2_klDiv_zero_one_ne_top`,
    `fig2_klDiv_zero_one_pos`, `fig2_klDiv_one_zero_eq_top`, and
    `fig2_quantizerSimilarityENNReal_eq_top`.

## Source correspondence

* Section III-B, lines 229–237, and Figure 2 (`stqpic1.png`): `M = 5` parameterized quantizer
  slices `q_{θ₁}` (active bins `1, 3, 4` and omitted bins `2, 5`, i.e., `0, 2, 3` and omitted
  `1, 4` in `Fin 5`) and `q_{θ₂}` (all 5 bins active).
* Section III-B, Algorithm 1, lines 296–317: iterative gradient-descent update
  `q_{θ, i+1} = q_{θ, i} - η (∂D_E / ∂x_{θ,:})_i` and stopping rule `ΔD > ε`.
* Section IV, lines 337–345: quantizer KL divergence `D_{KL}(θ₁, θ₂)` and similarity `D`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp InformationTheory
open scoped ENNReal NNReal ProbabilityTheory MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2506_06321

/-!
### Iterative Strategic Quantizer Design Update and Reduced Objective
-/

section StrategicQuantizerAlgorithm

variable {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}

/-- Gradient-descent threshold update step
`q_{θ, i+1} = q_{θ, i} - η (\partial D_E / \partial x_{θ, :})_i` with learning rate `η : ℝ`. -/
def quantizerGradStep (η : ℝ) (q grad : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) (k : Fin (M + 1)) : ℝ :=
  q θ k - η * grad θ k

theorem quantizerGradStep_def (η : ℝ) (q grad : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) (k : Fin (M + 1)) :
    quantizerGradStep η q grad θ k = q θ k - η * grad θ k := by rfl

@[simp, grind =]
theorem quantizerGradStep_apply (η : ℝ) (q grad : ℝ → Fin (M + 1) → ℝ) (θ : ℝ)
    (k : Fin (M + 1)) :
    quantizerGradStep η q grad θ k = q θ k - η * grad θ k := by rfl

@[simp]
theorem quantizerGradStep_zero_lr (q grad : ℝ → Fin (M + 1) → ℝ) :
    quantizerGradStep 0 q grad = q := by ext θ k; simp

@[simp]
theorem quantizerGradStep_zero_grad (η : ℝ) (q : ℝ → Fin (M + 1) → ℝ) :
    quantizerGradStep η q (fun _ _ ↦ 0) = q := by ext θ k; simp

theorem quantizerGradStep_sub_self (η : ℝ) (q grad : ℝ → Fin (M + 1) → ℝ) (θ : ℝ)
    (k : Fin (M + 1)) :
    quantizerGradStep η q grad θ k - q θ k = - (η * grad θ k) := by
  simp

/-- Reduced strategic quantizer objective `D_E(q)`, evaluating the quantized encoder Lagrangian
at the induced quantization regions `V = thresholdQuantizerRegion q X θ`, the decoder's centroid
best response `optimalDecoderLevel μ X V`, and the eavesdropper's centroid best response
`optimalEavesdropperEstimate μ θ V`. -/
noncomputable def strategicQuantizerObjective (μ : Measure Ω) (X θ : Ω → ℝ) (lam : ℝ)
    (q : ℝ → Fin (M + 1) → ℝ) : ℝ :=
  let V := thresholdQuantizerRegion q X θ
  quantizedEncoderLagrangian μ X θ V (optimalDecoderLevel μ X V)
    (optimalEavesdropperEstimate μ θ V) lam

theorem strategicQuantizerObjective_def (μ : Measure Ω) (X θ : Ω → ℝ) (lam : ℝ)
    (q : ℝ → Fin (M + 1) → ℝ) :
    strategicQuantizerObjective μ X θ lam q =
      quantizedEncoderLagrangian μ X θ (thresholdQuantizerRegion q X θ)
        (optimalDecoderLevel μ X (thresholdQuantizerRegion q X θ))
        (optimalEavesdropperEstimate μ θ (thresholdQuantizerRegion q X θ)) lam := by rfl

@[simp]
theorem strategicQuantizerObjective_zero_lam (μ : Measure Ω) (X θ : Ω → ℝ)
    (q : ℝ → Fin (M + 1) → ℝ) :
    strategicQuantizerObjective μ X θ 0 q =
      quantizedEncoderMSE μ X θ (thresholdQuantizerRegion q X θ)
        (optimalDecoderLevel μ X (thresholdQuantizerRegion q X θ)) := by
  rw [strategicQuantizerObjective_def, quantizedEncoderLagrangian_zero]

/-- Per-iteration objective reduction `\Delta D = D_E(i) - D_E(i + 1)` between consecutive
quantizer threshold schedules `qCurr` and `qNext`. -/
noncomputable def strategicQuantizerDeltaD (μ : Measure Ω) (X θ : Ω → ℝ) (lam : ℝ)
    (qCurr qNext : ℝ → Fin (M + 1) → ℝ) : ℝ :=
  strategicQuantizerObjective μ X θ lam qCurr - strategicQuantizerObjective μ X θ lam qNext

theorem strategicQuantizerDeltaD_def (μ : Measure Ω) (X θ : Ω → ℝ) (lam : ℝ)
    (qCurr qNext : ℝ → Fin (M + 1) → ℝ) :
    strategicQuantizerDeltaD μ X θ lam qCurr qNext =
      strategicQuantizerObjective μ X θ lam qCurr -
        strategicQuantizerObjective μ X θ lam qNext := by rfl

@[simp]
theorem strategicQuantizerDeltaD_self (μ : Measure Ω) (X θ : Ω → ℝ) (lam : ℝ)
    (q : ℝ → Fin (M + 1) → ℝ) : strategicQuantizerDeltaD μ X θ lam q q = 0 := sub_self _

/-- The objective reduction `\Delta D` is strictly positive if and only if the updated quantizer
`qNext` strictly decreases the reduced strategic quantizer objective. -/
theorem strategicQuantizerDeltaD_pos_iff_lt (μ : Measure Ω) (X θ : Ω → ℝ) (lam : ℝ)
    (qCurr qNext : ℝ → Fin (M + 1) → ℝ) :
    0 < strategicQuantizerDeltaD μ X θ lam qCurr qNext ↔
      strategicQuantizerObjective μ X θ lam qNext <
        strategicQuantizerObjective μ X θ lam qCurr := sub_pos

/-- The stopping criterion `\Delta D > \epsilon` holds if and only if the updated objective is
strictly below `D_E(qCurr) - \epsilon`. -/
theorem strategicQuantizerDeltaD_gt_eps_iff (μ : Measure Ω) (X θ : Ω → ℝ) (lam ε : ℝ)
    (qCurr qNext : ℝ → Fin (M + 1) → ℝ) :
    ε < strategicQuantizerDeltaD μ X θ lam qCurr qNext ↔
      strategicQuantizerObjective μ X θ lam qNext + ε <
        strategicQuantizerObjective μ X θ lam qCurr := by
  rw [strategicQuantizerDeltaD_def]; constructor <;> intro h <;> linarith

/-- Telescoping additivity of `\Delta D` across two consecutive quantizer update steps. -/
theorem strategicQuantizerDeltaD_add_trans (μ : Measure Ω) (X θ : Ω → ℝ) (lam : ℝ)
    (q₁ q₂ q₃ : ℝ → Fin (M + 1) → ℝ) :
    strategicQuantizerDeltaD μ X θ lam q₁ q₂ + strategicQuantizerDeltaD μ X θ lam q₂ q₃ =
      strategicQuantizerDeltaD μ X θ lam q₁ q₃ := sub_add_sub_cancel _ _ _

/-- Coordinate partial derivative `∂F / ∂q_i` of an objective `F : (Fin (M + 1) → ℝ) → ℝ`
evaluated via Fréchet derivative along the `i`-th standard basis vector `Pi.single i 1`. -/
noncomputable def strategicQuantizerPartialDeriv (F : (Fin (M + 1) → ℝ) → ℝ)
    (q : Fin (M + 1) → ℝ) (i : Fin (M + 1)) : ℝ :=
  fderiv ℝ F q (Pi.single i 1)

theorem strategicQuantizerPartialDeriv_def (F : (Fin (M + 1) → ℝ) → ℝ) (q : Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) :
    strategicQuantizerPartialDeriv F q i = fderiv ℝ F q (Pi.single i 1) := by rfl

@[simp, grind =]
theorem strategicQuantizerPartialDeriv_apply (F : (Fin (M + 1) → ℝ) → ℝ) (q : Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) :
    strategicQuantizerPartialDeriv F q i = fderiv ℝ F q (Pi.single i 1) := by rfl

/-- Bridge from coordinate Fréchet differentiability of `F : (Fin (M + 1) → ℝ) → ℝ` at `q` to
`HasGradientAt` for `x ↦ F x.ofLp` on `EuclideanSpace ℝ (Fin (M + 1))`. -/
theorem hasGradientAt_comp_ofLp {F : (Fin (M + 1) → ℝ) → ℝ}
    {f' : (Fin (M + 1) → ℝ) →L[ℝ] ℝ} {q : Fin (M + 1) → ℝ} (hf' : HasFDerivAt F f' q) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin (M + 1)) ↦ F x.ofLp)
      (WithLp.toLp 2 (strategicQuantizerPartialDeriv F q)) (WithLp.toLp 2 q) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let E := EuclideanSpace ℝ (Fin (M + 1))
  let L : E →L[ℝ] (Fin (M + 1) → ℝ) :=
    (EuclideanSpace.equiv (Fin (M + 1)) ℝ).toContinuousLinearMap
  have hcomp : HasFDerivAt (fun x : E ↦ F x.ofLp) (f'.comp L) (WithLp.toLp 2 q) :=
    hf'.comp (WithLp.toLp 2 q) L.hasFDerivAt
  have hdual :
      InnerProductSpace.toDual ℝ E (WithLp.toLp 2 (strategicQuantizerPartialDeriv F q)) =
        f'.comp L := by
    ext x
    change ⟪WithLp.toLp 2 (strategicQuantizerPartialDeriv F q), x⟫ = f' x.ofLp
    rw [PiLp.inner_apply]
    have hpi : x.ofLp = ∑ i : Fin (M + 1), (x i) • Pi.single (M := fun _ ↦ ℝ) i 1 :=
      pi_eq_sum_univ' x.ofLp
    conv_rhs => rw [hpi, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real]
    dsimp [strategicQuantizerPartialDeriv]
    rw [hf'.fderiv]
  rw [hdual]; exact hcomp

/-- Each coordinate of the Mathlib `gradient` of `x ↦ F x.ofLp` at `WithLp.toLp 2 q` equals
`strategicQuantizerPartialDeriv F q i`. -/
theorem gradient_comp_ofLp_apply {F : (Fin (M + 1) → ℝ) → ℝ}
    {f' : (Fin (M + 1) → ℝ) →L[ℝ] ℝ} {q : Fin (M + 1) → ℝ} (hf' : HasFDerivAt F f' q)
    (i : Fin (M + 1)) :
    (gradient (fun x : EuclideanSpace ℝ (Fin (M + 1)) ↦ F x.ofLp) (WithLp.toLp 2 q)) i =
      strategicQuantizerPartialDeriv F q i :=
  congrArg (fun x : EuclideanSpace ℝ (Fin (M + 1)) ↦ x i) (hasGradientAt_comp_ofLp hf').gradient

/-- Single-slice gradient-descent step `q - η ∇F(q)` using `strategicQuantizerPartialDeriv`. -/
noncomputable def strategicQuantizerStep (η : ℝ) (F : (Fin (M + 1) → ℝ) → ℝ)
    (q : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  fun i ↦ q i - η * strategicQuantizerPartialDeriv F q i

theorem strategicQuantizerStep_def (η : ℝ) (F : (Fin (M + 1) → ℝ) → ℝ)
    (q : Fin (M + 1) → ℝ) :
    strategicQuantizerStep η F q =
      fun i ↦ q i - η * strategicQuantizerPartialDeriv F q i := by rfl

@[simp, grind =]
theorem strategicQuantizerStep_apply (η : ℝ) (F : (Fin (M + 1) → ℝ) → ℝ)
    (q : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    strategicQuantizerStep η F q i = q i - η * strategicQuantizerPartialDeriv F q i := by rfl

/-- First-order gradient-descent decrease theorem: whenever `F` is Fréchet differentiable at `q`
with nonvanishing directional derivative along its gradient `strategicQuantizerPartialDeriv F q`,
there exists a sufficiently small step size `η > 0` strictly decreasing `F`. -/
theorem exists_pos_step_strategicQuantizerObjective_lt {F : (Fin (M + 1) → ℝ) → ℝ}
    {f' : (Fin (M + 1) → ℝ) →L[ℝ] ℝ} {q : Fin (M + 1) → ℝ} (hf' : HasFDerivAt F f' q)
    (hgrad : f' (fun i ↦ strategicQuantizerPartialDeriv F q i) ≠ 0) :
    ∃ η > 0, F (strategicQuantizerStep η F q) < F q := by
  let v : Fin (M + 1) → ℝ := strategicQuantizerPartialDeriv F q
  have hv_eq : ∀ i, f' (Pi.single i 1) = v i := fun i ↦ by rw [← hf'.fderiv]; rfl
  have hfv_nonneg : 0 ≤ f' v := by
    have hv : (v : Fin (M + 1) → ℝ) =
        ∑ i : Fin (M + 1), (v i) • Pi.single (M := fun _ ↦ ℝ) i 1 := pi_eq_sum_univ' v
    rw [show f' v = f' (∑ i : Fin (M + 1), (v i) • Pi.single (M := fun _ ↦ ℝ) i 1) from
      congrArg f' hv, map_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, hv_eq i]
    exact mul_self_nonneg (v i)
  have hfv_pos : 0 < f' v := lt_of_le_of_ne hfv_nonneg (Ne.symm hgrad)
  have hline : HasDerivAt (fun η : ℝ ↦ q - η • v) (-v) 0 := by
    have hsm : HasDerivAt (fun η : ℝ ↦ η • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    simpa using (hasDerivAt_const (0 : ℝ) q).fun_sub hsm
  have hcomp : HasDerivAt (fun η : ℝ ↦ F (q - η • v)) (-(f' v)) 0 := by
    have hf0 : HasFDerivAt F f' (q - (0 : ℝ) • v) := by rwa [zero_smul, sub_zero]
    have hc := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf0 hline
    rw [map_neg] at hc
    exact hc
  have htend : Filter.Tendsto (fun η : ℝ ↦ η⁻¹ * (F (q - η • v) - F q)) (𝓝[≠] 0)
      (𝓝 (-(f' v))) := by
    simpa using hcomp.tendsto_slope_zero
  have hev : ∀ᶠ η in 𝓝[≠] (0 : ℝ), η⁻¹ * (F (q - η • v) - F q) < 0 :=
    htend (Iio_mem_nhds (neg_lt_zero.mpr hfv_pos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨δ / 2, half_pos hδ_pos, ?_⟩
  have hlt : (δ / 2)⁻¹ * (F (q - (δ / 2) • v) - F q) < 0 := by
    refine hδ ?_ (ne_of_gt (half_pos hδ_pos))
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  have hstep : strategicQuantizerStep (δ / 2) F q = q - (δ / 2) • v := by
    ext i; simp [strategicQuantizerStep_apply, v]
  rw [hstep, ← sub_lt_zero]
  nlinarith [inv_pos.mpr (half_pos hδ_pos)]

/-- State of Algorithm 1 (`CDC2025_arxiv.tex:302-317`), tracking the parameterized threshold
schedule `thresholds : ℝ → Fin (M + 1) → ℝ` and iteration count `iter : ℕ`. -/
structure AlgorithmState (M : ℕ) where
  /-- Current parameterized quantizer threshold schedule `θ ↦ q_θ`. -/
  thresholds : ℝ → Fin (M + 1) → ℝ
  /-- Current iteration index `i : ℕ`. -/
  iter : ℕ

/-- Single gradient-descent update step of Algorithm 1 on `AlgorithmState M`. -/
def nextQuantizerState (η : ℝ)
    (grad : (ℝ → Fin (M + 1) → ℝ) → ℝ → Fin (M + 1) → ℝ) (s : AlgorithmState M) :
    AlgorithmState M :=
  ⟨quantizerGradStep η s.thresholds (grad s.thresholds), s.iter + 1⟩

theorem nextQuantizerState_def (η : ℝ)
    (grad : (ℝ → Fin (M + 1) → ℝ) → ℝ → Fin (M + 1) → ℝ) (s : AlgorithmState M) :
    nextQuantizerState η grad s =
      ⟨quantizerGradStep η s.thresholds (grad s.thresholds), s.iter + 1⟩ := by rfl

/-- `n`-step trajectory of Algorithm 1 initialized at `s₀ : AlgorithmState M`. -/
def iterateQuantizerState (η : ℝ)
    (grad : (ℝ → Fin (M + 1) → ℝ) → ℝ → Fin (M + 1) → ℝ) (s₀ : AlgorithmState M) :
    ℕ → AlgorithmState M
  | 0 => s₀
  | n + 1 => nextQuantizerState η grad (iterateQuantizerState η grad s₀ n)

@[simp]
theorem iterateQuantizerState_zero (η : ℝ)
    (grad : (ℝ → Fin (M + 1) → ℝ) → ℝ → Fin (M + 1) → ℝ) (s₀ : AlgorithmState M) :
    iterateQuantizerState η grad s₀ 0 = s₀ := by rfl

@[simp]
theorem iterateQuantizerState_succ (η : ℝ)
    (grad : (ℝ → Fin (M + 1) → ℝ) → ℝ → Fin (M + 1) → ℝ) (s₀ : AlgorithmState M) (n : ℕ) :
    iterateQuantizerState η grad s₀ (n + 1) =
      nextQuantizerState η grad (iterateQuantizerState η grad s₀ n) := by rfl

private lemma sum_strategicQuantizerDeltaD_eq (μ : Measure Ω) (X θ : Ω → ℝ) (lam η : ℝ)
    (grad : (ℝ → Fin (M + 1) → ℝ) → ℝ → Fin (M + 1) → ℝ) (s₀ : AlgorithmState M) (N : ℕ) :
    (∑ k ∈ Finset.range N,
      strategicQuantizerDeltaD μ X θ lam (iterateQuantizerState η grad s₀ k).thresholds
        (iterateQuantizerState η grad s₀ (k + 1)).thresholds) =
      strategicQuantizerObjective μ X θ lam s₀.thresholds -
        strategicQuantizerObjective μ X θ lam (iterateQuantizerState η grad s₀ N).thresholds := by
  induction N with
  | zero => simp
  | succ n ihn => rw [Finset.sum_range_succ, ihn, strategicQuantizerDeltaD_def]; ring

/-- Non-strict iteration bound for Algorithm 1 valid for all `N : ℕ`: if every accepted update
reduces `D_E` by strictly more than `ε` while `D_E` remains bounded below by `D_min`, then
`N * ε ≤ D_E(s₀) - D_min`. -/
theorem algorithm_finite_steps_bound_le (μ : Measure Ω) (X θ : Ω → ℝ) (lam η ε D_min : ℝ)
    (grad : (ℝ → Fin (M + 1) → ℝ) → ℝ → Fin (M + 1) → ℝ) (s₀ : AlgorithmState M) (N : ℕ)
    (hstep : ∀ k < N,
      ε < strategicQuantizerDeltaD μ X θ lam (iterateQuantizerState η grad s₀ k).thresholds
        (iterateQuantizerState η grad s₀ (k + 1)).thresholds)
    (hmin : D_min ≤
      strategicQuantizerObjective μ X θ lam (iterateQuantizerState η grad s₀ N).thresholds) :
    (N : ℝ) * ε ≤
      strategicQuantizerObjective μ X θ lam s₀.thresholds - D_min := by
  have hle_sum : (∑ _k ∈ Finset.range N, ε) ≤
      ∑ k ∈ Finset.range N,
        strategicQuantizerDeltaD μ X θ lam (iterateQuantizerState η grad s₀ k).thresholds
          (iterateQuantizerState η grad s₀ (k + 1)).thresholds :=
    Finset.sum_le_sum fun k hk ↦ (hstep k (Finset.mem_range.mp hk)).le
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    sum_strategicQuantizerDeltaD_eq] at hle_sum
  linarith

/-- Strict finite-step termination bound for Algorithm 1 (`CDC2025_arxiv.tex:308-315`):
when `0 < N` and `0 < ε`, every accepted step decreases `D_E` by strictly more than `ε`, and
`D_min ≤ D_E(s_N)`, the iteration count satisfies `N < (D_E(s₀) - D_min) / ε`. -/
theorem algorithm_finite_steps_bound (μ : Measure Ω) (X θ : Ω → ℝ) (lam η ε D_min : ℝ)
    (grad : (ℝ → Fin (M + 1) → ℝ) → ℝ → Fin (M + 1) → ℝ) (s₀ : AlgorithmState M) {N : ℕ}
    (hN : 0 < N) (hε : 0 < ε)
    (hstep : ∀ k < N,
      ε < strategicQuantizerDeltaD μ X θ lam (iterateQuantizerState η grad s₀ k).thresholds
        (iterateQuantizerState η grad s₀ (k + 1)).thresholds)
    (hmin : D_min ≤
      strategicQuantizerObjective μ X θ lam (iterateQuantizerState η grad s₀ N).thresholds) :
    (N : ℝ) < (strategicQuantizerObjective μ X θ lam s₀.thresholds - D_min) / ε := by
  have hlt_sum : (∑ _k ∈ Finset.range N, ε) <
      ∑ k ∈ Finset.range N,
        strategicQuantizerDeltaD μ X θ lam (iterateQuantizerState η grad s₀ k).thresholds
          (iterateQuantizerState η grad s₀ (k + 1)).thresholds :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩
      fun k hk ↦ hstep k (Finset.mem_range.mp hk)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    sum_strategicQuantizerDeltaD_eq] at hlt_sum
  exact (lt_div_iff₀ hε).mpr (by linarith)

/-- Boundary-derivative Leibniz rule for two adjacent quantization bins `(a, t]` and `(t, b]`
with reconstruction levels `y₁, y₂ : ℝ` and continuous density weight `f : ℝ → ℝ`: the combined
bin MSE integral has derivative `f t * ((t - y₁)^2 - (t - y₂)^2)` with respect to `t`. -/
theorem hasDerivAt_intervalIntegral_binMSE {f : ℝ → ℝ} (hf : Continuous f) (a b y₁ y₂ t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦
        (∫ x in a..u, f x * (x - y₁) ^ 2) + ∫ x in u..b, f x * (x - y₂) ^ 2)
      (f t * ((t - y₁) ^ 2 - (t - y₂) ^ 2)) t := by
  have hc₁ : Continuous fun x : ℝ ↦ f x * (x - y₁) ^ 2 :=
    hf.mul ((continuous_id.sub continuous_const).pow 2)
  have hc₂ : Continuous fun x : ℝ ↦ f x * (x - y₂) ^ 2 :=
    hf.mul ((continuous_id.sub continuous_const).pow 2)
  have hd₁ : HasDerivAt (fun u : ℝ ↦ ∫ x in a..u, f x * (x - y₁) ^ 2) (f t * (t - y₁) ^ 2) t :=
    intervalIntegral.integral_hasDerivAt_right (hc₁.intervalIntegrable a t)
      (hc₁.stronglyMeasurableAtFilter volume (𝓝 t)) hc₁.continuousAt
  have hd₂ : HasDerivAt (fun u : ℝ ↦ ∫ x in u..b, f x * (x - y₂) ^ 2)
      (-(f t * (t - y₂) ^ 2)) t :=
    intervalIntegral.integral_hasDerivAt_left (hc₂.intervalIntegrable t b)
      (hc₂.stronglyMeasurableAtFilter volume (𝓝 t)) hc₂.continuousAt
  convert hd₁.add hd₂ using 1; ring

/-- Nearest-neighbor Voronoi stationarity: when the boundary derivative
`f t * ((t - y₁)^2 - (t - y₂)^2)` vanishes at a point `t` with `f t ≠ 0`, `t` is equidistant
from the adjacent levels (`|t - y₁| = |t - y₂|`). -/
theorem stationarity_intervalIntegral_binMSE {f : ℝ → ℝ} (hf : Continuous f) {a b y₁ y₂ t : ℝ}
    (hft : f t ≠ 0)
    (hstat : deriv (fun u : ℝ ↦
      (∫ x in a..u, f x * (x - y₁) ^ 2) + ∫ x in u..b, f x * (x - y₂) ^ 2) t = 0) :
    |t - y₁| = |t - y₂| := by
  rw [(hasDerivAt_intervalIntegral_binMSE hf a b y₁ y₂ t).deriv] at hstat
  rcases mul_eq_zero.mp hstat with h0 | hdiff
  · exact absurd h0 hft
  · rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, sub_eq_zero.mp hdiff]

end StrategicQuantizerAlgorithm

/-!
### Quantizer KL Divergence Similarity Measure, Mathlib `klDiv`, and Sharp Gibbs' Inequality
-/

section QuantizerKLSimilarity

variable {M : ℕ}

/-- Marginal probability mass `\int_{q_{θ, m-1}}^{q_{θ, m}} dF(x)` assigned to the `m`-th slice
interval `(q(θ, m), q(θ, m + 1)]` under the marginal state measure `μ_X : Measure ℝ`. -/
noncomputable def quantizerBinProb (μ_X : Measure ℝ) (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ)
    (m : Fin M) : ℝ := μ_X.real (thresholdSliceInterval q θ m)

theorem quantizerBinProb_def (μ_X : Measure ℝ) (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) (m : Fin M) :
    quantizerBinProb μ_X q θ m = μ_X.real (thresholdSliceInterval q θ m) := by rfl

@[simp, grind =]
theorem quantizerBinProb_apply (μ_X : Measure ℝ) (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) (m : Fin M) :
    quantizerBinProb μ_X q θ m = μ_X.real (thresholdSliceInterval q θ m) := by rfl

/-- The marginal bin probability `quantizerBinProb μ_X q θ m` is always non-negative. -/
theorem quantizerBinProb_nonneg (μ_X : Measure ℝ) (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ)
    (m : Fin M) :
    0 ≤ quantizerBinProb μ_X q θ m := measureReal_nonneg

/-- An omitted quantizer bin (`isOmittedQuantizerBin q θ m`) has zero marginal probability
mass. -/
theorem quantizerBinProb_eq_zero_of_isOmittedQuantizerBin (μ_X : Measure ℝ)
    {q : ℝ → Fin (M + 1) → ℝ} {θ : ℝ} {m : Fin M} (h : isOmittedQuantizerBin q θ m) :
    quantizerBinProb μ_X q θ m = 0 := by
  rw [quantizerBinProb_def, (thresholdSliceInterval_eq_empty_iff q θ m).mpr h, measureReal_empty]

/-- For monotone decision thresholds `Monotone (q θ)` under a finite marginal measure `μ_X`, the
sum of the `M` bin probabilities equals the probability mass of the covered interval
`(q(θ, 0), q(θ, M)]`. -/
theorem sum_quantizerBinProb_eq_measureReal_Ioc (μ_X : Measure ℝ) [IsFiniteMeasure μ_X]
    {q : ℝ → Fin (M + 1) → ℝ} {θ : ℝ} (hq : Monotone (q θ)) :
    (∑ m : Fin M, quantizerBinProb μ_X q θ m) =
      μ_X.real (Set.Ioc (q θ 0) (q θ (Fin.last M))) := by
  have hdisj :
      (↑(Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint
        (thresholdSliceInterval q θ) := fun _ _ _ _ hne ↦ disjoint_thresholdSliceInterval hq hne
  have hunion :
      (⋃ m ∈ (Finset.univ : Finset (Fin M)), thresholdSliceInterval q θ m) =
        Set.Ioc (q θ 0) (q θ (Fin.last M)) := by simpa using iUnion_thresholdSliceInterval hq
  rw [← hunion, measureReal_biUnion_finset hdisj
    (fun m _ ↦ measurableSet_thresholdSliceInterval q θ m)]
  rfl

/-- Kullback–Leibler divergence `D_{KL}(θ₁, θ₂)` between the marginal bin distributions induced
by slice quantizers `q(θ₁)` and `q(θ₂)` under `μ_X`. -/
noncomputable def quantizerKLDivergence (μ_X : Measure ℝ) (q : ℝ → Fin (M + 1) → ℝ)
    (θ₁ θ₂ : ℝ) : ℝ :=
  ∑ m : Fin M,
    quantizerBinProb μ_X q θ₁ m *
      Real.log (quantizerBinProb μ_X q θ₁ m / quantizerBinProb μ_X q θ₂ m)

theorem quantizerKLDivergence_def (μ_X : Measure ℝ) (q : ℝ → Fin (M + 1) → ℝ) (θ₁ θ₂ : ℝ) :
    quantizerKLDivergence μ_X q θ₁ θ₂ =
      ∑ m : Fin M,
        quantizerBinProb μ_X q θ₁ m *
          Real.log (quantizerBinProb μ_X q θ₁ m / quantizerBinProb μ_X q θ₂ m) := by rfl

/-- If two bias values `θ₁` and `θ₂` induce the same marginal bin probabilities, their quantizer
KL divergence vanishes. -/
theorem quantizerKLDivergence_eq_zero_of_binProb_eq (μ_X : Measure ℝ)
    (q : ℝ → Fin (M + 1) → ℝ) {θ₁ θ₂ : ℝ}
    (h : ∀ m : Fin M, quantizerBinProb μ_X q θ₁ m = quantizerBinProb μ_X q θ₂ m) :
    quantizerKLDivergence μ_X q θ₁ θ₂ = 0 := by
  rw [quantizerKLDivergence_def]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [h m]
  by_cases hp : quantizerBinProb μ_X q θ₂ m = 0
  · rw [hp, zero_mul]
  · rw [div_self hp, Real.log_one, mul_zero]

/-- If `q θ₁ = q θ₂`, the quantizer KL divergence `quantizerKLDivergence μ_X q θ₁ θ₂` is zero. -/
theorem quantizerKLDivergence_eq_zero_of_eq (μ_X : Measure ℝ) (q : ℝ → Fin (M + 1) → ℝ)
    {θ₁ θ₂ : ℝ} (h : q θ₁ = q θ₂) : quantizerKLDivergence μ_X q θ₁ θ₂ = 0 := by
  refine quantizerKLDivergence_eq_zero_of_binProb_eq μ_X q fun m ↦ ?_
  simp [thresholdSliceInterval_def, h]

/-- The KL divergence of a slice quantizer with itself vanishes: `D_{KL}(θ, θ) = 0`. -/
@[simp]
theorem quantizerKLDivergence_self (μ_X : Measure ℝ) (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) :
    quantizerKLDivergence μ_X q θ θ = 0 := quantizerKLDivergence_eq_zero_of_eq μ_X q rfl

private lemma klFun_term_eq_sub_le {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsupp : p₂ = 0 → p₁ = 0) :
    p₁ - p₂ ≤ p₁ * Real.log (p₁ / p₂) := by
  rcases eq_or_lt_of_le hp₂ with rfl | hp₂_pos
  · simp [hsupp rfl]
  · have hkl : 0 ≤ p₂ * klFun (p₁ / p₂) :=
      mul_nonneg hp₂_pos.le (klFun_nonneg (div_nonneg hp₁ hp₂_pos.le))
    have hid : p₂ * klFun (p₁ / p₂) = p₁ * Real.log (p₁ / p₂) - (p₁ - p₂) := by
      rw [klFun_apply]
      have hmul : p₂ * ((p₁ / p₂) * Real.log (p₁ / p₂)) = p₁ * Real.log (p₁ / p₂) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hp₂_pos.ne']
      rw [mul_sub, mul_add, hmul, mul_one, mul_div_cancel₀ _ hp₂_pos.ne']
      ring
    linarith

private lemma klFun_term_sub_eq_zero_iff {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsupp : p₂ = 0 → p₁ = 0) :
    p₁ * Real.log (p₁ / p₂) - (p₁ - p₂) = 0 ↔ p₁ = p₂ := by
  rcases eq_or_lt_of_le hp₂ with rfl | hp₂_pos
  · simp [hsupp rfl]
  · have hid : p₁ * Real.log (p₁ / p₂) - (p₁ - p₂) = p₂ * klFun (p₁ / p₂) := by
      rw [klFun_apply]
      have hmul : p₂ * ((p₁ / p₂) * Real.log (p₁ / p₂)) = p₁ * Real.log (p₁ / p₂) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hp₂_pos.ne']
      rw [mul_sub, mul_add, hmul, mul_one, mul_div_cancel₀ _ hp₂_pos.ne']
      ring
    rw [hid, mul_eq_zero, or_iff_right hp₂_pos.ne', klFun_eq_zero_iff (div_nonneg hp₁ hp₂_pos.le),
      div_eq_one_iff_eq hp₂_pos.ne']

/-- Generalized Gibbs' inequality for quantizer KL divergence under support inclusion: whenever
every bin omitted at `θ₂` also has zero mass at `θ₁` (`hsupp`) and total covered probabilities
coincide (`hsum`), `0 ≤ quantizerKLDivergence μ_X q θ₁ θ₂`. -/
theorem quantizerKLDivergence_nonneg (μ_X : Measure ℝ) (q : ℝ → Fin (M + 1) → ℝ) {θ₁ θ₂ : ℝ}
    (hsupp : ∀ m : Fin M, quantizerBinProb μ_X q θ₂ m = 0 → quantizerBinProb μ_X q θ₁ m = 0)
    (hsum : (∑ m : Fin M, quantizerBinProb μ_X q θ₁ m) =
      ∑ m : Fin M, quantizerBinProb μ_X q θ₂ m) :
    0 ≤ quantizerKLDivergence μ_X q θ₁ θ₂ := by
  have hsum_le :
      (∑ m : Fin M, (quantizerBinProb μ_X q θ₁ m - quantizerBinProb μ_X q θ₂ m)) ≤
        quantizerKLDivergence μ_X q θ₁ θ₂ :=
    Finset.sum_le_sum fun m _ ↦
      klFun_term_eq_sub_le (quantizerBinProb_nonneg μ_X q θ₁ m)
        (quantizerBinProb_nonneg μ_X q θ₂ m) (hsupp m)
  rw [Finset.sum_sub_distrib, hsum, sub_self] at hsum_le; exact hsum_le

/-- Generalized strict equality characterization in Gibbs' inequality under support inclusion:
when `hsupp` and `hsum` hold, `D_{KL}(θ₁, θ₂) = 0` if and only if all marginal bin probabilities
at `θ₁` and `θ₂` agree. -/
theorem quantizerKLDivergence_eq_zero_iff (μ_X : Measure ℝ) (q : ℝ → Fin (M + 1) → ℝ)
    {θ₁ θ₂ : ℝ}
    (hsupp : ∀ m : Fin M, quantizerBinProb μ_X q θ₂ m = 0 → quantizerBinProb μ_X q θ₁ m = 0)
    (hsum : (∑ m : Fin M, quantizerBinProb μ_X q θ₁ m) =
      ∑ m : Fin M, quantizerBinProb μ_X q θ₂ m) :
    quantizerKLDivergence μ_X q θ₁ θ₂ = 0 ↔
      ∀ m : Fin M, quantizerBinProb μ_X q θ₁ m = quantizerBinProb μ_X q θ₂ m := by
  constructor
  · intro hzero
    let diff : Fin M → ℝ := fun m ↦
      quantizerBinProb μ_X q θ₁ m *
        Real.log (quantizerBinProb μ_X q θ₁ m / quantizerBinProb μ_X q θ₂ m) -
        (quantizerBinProb μ_X q θ₁ m - quantizerBinProb μ_X q θ₂ m)
    have hdiff_nonneg : ∀ m ∈ (Finset.univ : Finset (Fin M)), 0 ≤ diff m := fun m _ ↦
      sub_nonneg.mpr (klFun_term_eq_sub_le (quantizerBinProb_nonneg μ_X q θ₁ m)
        (quantizerBinProb_nonneg μ_X q θ₂ m) (hsupp m))
    have hdiff_sum : (∑ m : Fin M, diff m) = 0 := by
      dsimp [diff]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum, sub_self, sub_zero]
      exact hzero
    have hdiff_eq := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hdiff_sum
    exact fun m ↦
      (klFun_term_sub_eq_zero_iff (quantizerBinProb_nonneg μ_X q θ₁ m)
        (quantizerBinProb_nonneg μ_X q θ₂ m) (hsupp m)).mp (hdiff_eq m (Finset.mem_univ m))
  · exact quantizerKLDivergence_eq_zero_of_binProb_eq μ_X q

/-- Maximum quantizer similarity measure `D = \sup_{θ₁, θ₂ ∈ T} D_{KL}(θ₁, θ₂)` over a bias
parameter set `T : Set ℝ`. -/
noncomputable def quantizerSimilarity (μ_X : Measure ℝ) (T : Set ℝ)
    (q : ℝ → Fin (M + 1) → ℝ) : ℝ :=
  sSup {d : ℝ | ∃ θ₁ ∈ T, ∃ θ₂ ∈ T, d = quantizerKLDivergence μ_X q θ₁ θ₂}

theorem quantizerSimilarity_def (μ_X : Measure ℝ) (T : Set ℝ) (q : ℝ → Fin (M + 1) → ℝ) :
    quantizerSimilarity μ_X T q =
      sSup {d : ℝ | ∃ θ₁ ∈ T, ∃ θ₂ ∈ T, d = quantizerKLDivergence μ_X q θ₁ θ₂} := by rfl

@[simp]
theorem quantizerSimilarity_empty (μ_X : Measure ℝ) (q : ℝ → Fin (M + 1) → ℝ) :
    quantizerSimilarity μ_X ∅ q = 0 := by simp [quantizerSimilarity_def]

@[simp]
theorem quantizerSimilarity_singleton (μ_X : Measure ℝ) (θ : ℝ) (q : ℝ → Fin (M + 1) → ℝ) :
    quantizerSimilarity μ_X {θ} q = 0 := by
  have hset : {d : ℝ | ∃ θ₁ ∈ ({θ} : Set ℝ), ∃ θ₂ ∈ ({θ} : Set ℝ),
      d = quantizerKLDivergence μ_X q θ₁ θ₂} = {0} := by ext d; simp
  rw [quantizerSimilarity_def, hset, csSup_singleton]

/-- When the set of pairwise quantizer KL divergences over `T` is bounded above, every pairwise
divergence `D_{KL}(θ₁, θ₂)` for `θ₁, θ₂ ∈ T` is bounded above by `quantizerSimilarity μ_X T q`. -/
theorem le_quantizerSimilarity {μ_X : Measure ℝ} {T : Set ℝ} {q : ℝ → Fin (M + 1) → ℝ}
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ T) (hθ₂ : θ₂ ∈ T)
    (hbdd : BddAbove {d : ℝ | ∃ θ₁ ∈ T, ∃ θ₂ ∈ T, d = quantizerKLDivergence μ_X q θ₁ θ₂}) :
    quantizerKLDivergence μ_X q θ₁ θ₂ ≤ quantizerSimilarity μ_X T q :=
  le_csSup hbdd ⟨θ₁, hθ₁, θ₂, hθ₂, rfl⟩

/-- When `T` is nonempty and the set of pairwise quantizer KL divergences over `T` is bounded
above, `0 ≤ quantizerSimilarity μ_X T q`. -/
theorem quantizerSimilarity_nonneg {μ_X : Measure ℝ} {T : Set ℝ} {q : ℝ → Fin (M + 1) → ℝ}
    (hT : T.Nonempty)
    (hbdd : BddAbove {d : ℝ | ∃ θ₁ ∈ T, ∃ θ₂ ∈ T, d = quantizerKLDivergence μ_X q θ₁ θ₂}) :
    0 ≤ quantizerSimilarity μ_X T q := by
  obtain ⟨θ, hθ⟩ := hT
  have h0 : 0 = quantizerKLDivergence μ_X q θ θ := (quantizerKLDivergence_self μ_X q θ).symm
  rw [h0]; exact le_quantizerSimilarity hθ hθ hbdd

/-- For any fully revealing (`θ`-independent) quantizer whose decision thresholds are constant on
`T` (`∀ θ₁ ∈ T, ∀ θ₂ ∈ T, q θ₁ = q θ₂`), the quantizer similarity `quantizerSimilarity μ_X T q`
vanishes (`D = 0`). -/
theorem quantizerSimilarity_eq_zero_of_theta_indep (μ_X : Measure ℝ) {T : Set ℝ}
    {q : ℝ → Fin (M + 1) → ℝ} (hT : T.Nonempty)
    (hq : ∀ θ₁ ∈ T, ∀ θ₂ ∈ T, q θ₁ = q θ₂) : quantizerSimilarity μ_X T q = 0 := by
  obtain ⟨θ₀, hθ₀⟩ := hT
  have hset : {d : ℝ | ∃ θ₁ ∈ T, ∃ θ₂ ∈ T, d = quantizerKLDivergence μ_X q θ₁ θ₂} = {0} := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨θ₁, hθ₁, θ₂, hθ₂, h⟩ ↦
      h.trans (quantizerKLDivergence_eq_zero_of_eq μ_X q (hq θ₁ hθ₁ θ₂ hθ₂)),
      fun h ↦ ⟨θ₀, hθ₀, θ₀, hθ₀, h.trans (quantizerKLDivergence_self μ_X q θ₀).symm⟩⟩
  rw [quantizerSimilarity_def, hset, csSup_singleton]

/-- Discrete probability/sub-probability measure on `Fin M` induced by the slice intervals of
`q θ` under `μ_X`. -/
noncomputable def quantizerBinMeasure (μ_X : Measure ℝ) (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) :
    Measure (Fin M) :=
  Measure.sum fun m : Fin M ↦ μ_X (thresholdSliceInterval q θ m) • Measure.dirac m

theorem quantizerBinMeasure_def (μ_X : Measure ℝ) (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) :
    quantizerBinMeasure μ_X q θ =
      Measure.sum fun m : Fin M ↦ μ_X (thresholdSliceInterval q θ m) • Measure.dirac m := by rfl

@[simp]
theorem quantizerBinMeasure_apply_singleton (μ_X : Measure ℝ) (q : ℝ → Fin (M + 1) → ℝ)
    (θ : ℝ) (m : Fin M) :
    quantizerBinMeasure μ_X q θ {m} = μ_X (thresholdSliceInterval q θ m) := by
  rw [quantizerBinMeasure_def, Measure.sum_apply _ (measurableSet_singleton m)]
  have hdir : ∀ k : Fin M,
      (μ_X (thresholdSliceInterval q θ k) • Measure.dirac k) {m} =
        if k = m then μ_X (thresholdSliceInterval q θ m) else 0 := fun k ↦ by
    by_cases hk : k = m
    · subst hk; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton m),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hk), smul_zero]
  simp_rw [hdir, tsum_ite_eq]

instance instIsFiniteMeasureQuantizerBinMeasure (μ_X : Measure ℝ) [IsFiniteMeasure μ_X]
    (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) :
    IsFiniteMeasure (quantizerBinMeasure μ_X q θ) where
  measure_univ_lt_top := by
    rw [show (Set.univ : Set (Fin M)) = ⋃ m ∈ (Finset.univ : Finset (Fin M)), {m} by
      ext m; simp]
    refine lt_of_le_of_lt (measure_biUnion_finset_le Finset.univ _) ?_
    rw [ENNReal.sum_lt_top]
    intro m _
    rw [quantizerBinMeasure_apply_singleton]
    exact measure_lt_top μ_X _

@[simp]
theorem quantizerBinMeasure_real_singleton (μ_X : Measure ℝ) (q : ℝ → Fin (M + 1) → ℝ)
    (θ : ℝ) (m : Fin M) :
    (quantizerBinMeasure μ_X q θ).real {m} = quantizerBinProb μ_X q θ m := by
  rw [Measure.real, quantizerBinMeasure_apply_singleton, quantizerBinProb_def, Measure.real]

theorem quantizerBinMeasure_real_univ (μ_X : Measure ℝ) [IsFiniteMeasure μ_X]
    (q : ℝ → Fin (M + 1) → ℝ) (θ : ℝ) :
    (quantizerBinMeasure μ_X q θ).real Set.univ = ∑ m : Fin M, quantizerBinProb μ_X q θ m := by
  have huniv : (Set.univ : Set (Fin M)) = ⋃ m ∈ (Finset.univ : Finset (Fin M)), {m} := by
    ext m; simp
  have hdisj : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint
      (fun i ↦ ({i} : Set (Fin M))) :=
    fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij
  rw [huniv, measureReal_biUnion_finset hdisj (fun m _ ↦ measurableSet_singleton m)]
  exact Finset.sum_congr rfl fun m _ ↦ quantizerBinMeasure_real_singleton μ_X q θ m

/-- Absolute continuity between two `quantizerBinMeasure`s holds if and only if every bin with
zero mass at `θ₂` also has zero mass at `θ₁`. -/
theorem quantizerBinMeasure_absolutelyContinuous_iff (μ_X : Measure ℝ) [IsFiniteMeasure μ_X]
    (q : ℝ → Fin (M + 1) → ℝ) (θ₁ θ₂ : ℝ) :
    quantizerBinMeasure μ_X q θ₁ ≪ quantizerBinMeasure μ_X q θ₂ ↔
      ∀ m : Fin M, quantizerBinProb μ_X q θ₂ m = 0 → quantizerBinProb μ_X q θ₁ m = 0 := by
  constructor
  · intro hac m hm
    have hm2 : quantizerBinMeasure μ_X q θ₂ {m} = 0 := by
      rw [quantizerBinMeasure_apply_singleton]
      exact (measureReal_eq_zero_iff (measure_ne_top μ_X _)).mp hm
    have hm1 : quantizerBinMeasure μ_X q θ₁ {m} = 0 := hac hm2
    rw [← quantizerBinMeasure_real_singleton, Measure.real, hm1, ENNReal.toReal_zero]
  · intro hsupp s hs2
    classical
    have hzero : ∀ m ∈ s.toFinset, quantizerBinMeasure μ_X q θ₁ {m} = 0 := fun m hm ↦ by
      have hm_s : ({m} : Set (Fin M)) ⊆ s := Set.singleton_subset_iff.mpr (Set.mem_toFinset.mp hm)
      have hm2 : quantizerBinMeasure μ_X q θ₂ {m} = 0 :=
        le_antisymm (hs2 ▸ measure_mono hm_s) bot_le
      have hp2 : quantizerBinProb μ_X q θ₂ m = 0 := by
        rw [← quantizerBinMeasure_real_singleton, Measure.real, hm2, ENNReal.toReal_zero]
      rw [quantizerBinMeasure_apply_singleton]
      exact (measureReal_eq_zero_iff (measure_ne_top μ_X _)).mp (hsupp m hp2)
    have hs_eq : s = ⋃ m ∈ s.toFinset, {m} := by ext m; simp
    rw [hs_eq]
    exact (MeasureTheory.measure_biUnion_null_iff (Finset.countable_toSet _)).mpr hzero

/-- When some bin `m` has strictly positive mass at `θ₁` and zero mass at `θ₂`, Mathlib's
extended KL divergence `InformationTheory.klDiv` is `∞`. -/
theorem klDiv_quantizerBinMeasure_eq_top_of_not_support (μ_X : Measure ℝ) [IsFiniteMeasure μ_X]
    (q : ℝ → Fin (M + 1) → ℝ) {θ₁ θ₂ : ℝ}
    (hm : ∃ m : Fin M, quantizerBinProb μ_X q θ₁ m ≠ 0 ∧ quantizerBinProb μ_X q θ₂ m = 0) :
    InformationTheory.klDiv (quantizerBinMeasure μ_X q θ₁) (quantizerBinMeasure μ_X q θ₂) =
      ∞ := by
  refine InformationTheory.klDiv_of_not_ac fun hac ↦ ?_
  obtain ⟨m, hm1, hm2⟩ := hm
  exact hm1 ((quantizerBinMeasure_absolutelyContinuous_iff μ_X q θ₁ θ₂).mp hac m hm2)

/-- Exact identity between Mathlib's `InformationTheory.klDiv` of `quantizerBinMeasure`s and
`quantizerKLDivergence` plus the total-mass correction term under support inclusion. -/
theorem klDiv_quantizerBinMeasure_eq_ofReal_add_mass_correction (μ_X : Measure ℝ)
    [IsFiniteMeasure μ_X] (q : ℝ → Fin (M + 1) → ℝ) {θ₁ θ₂ : ℝ}
    (hsupp : ∀ m : Fin M, quantizerBinProb μ_X q θ₂ m = 0 → quantizerBinProb μ_X q θ₁ m = 0) :
    InformationTheory.klDiv (quantizerBinMeasure μ_X q θ₁) (quantizerBinMeasure μ_X q θ₂) =
      ENNReal.ofReal (quantizerKLDivergence μ_X q θ₁ θ₂ +
        (∑ m : Fin M, quantizerBinProb μ_X q θ₂ m) -
        ∑ m : Fin M, quantizerBinProb μ_X q θ₁ m) := by
  let μ₁ := quantizerBinMeasure μ_X q θ₁
  let μ₂ := quantizerBinMeasure μ_X q θ₂
  have hac : μ₁ ≪ μ₂ := (quantizerBinMeasure_absolutelyContinuous_iff μ_X q θ₁ θ₂).mpr hsupp
  have hint : Integrable (MeasureTheory.llr μ₁ μ₂) μ₁ := MeasureTheory.Integrable.of_finite
  rw [InformationTheory.klDiv_of_ac_of_integrable hac hint,
    quantizerBinMeasure_real_univ μ_X q θ₁, quantizerBinMeasure_real_univ μ_X q θ₂,
    MeasureTheory.integral_fintype hint]
  have hsum_eq :
      (∑ m : Fin M, μ₁.real {m} • MeasureTheory.llr μ₁ μ₂ m) =
        quantizerKLDivergence μ_X q θ₁ θ₂ := by
    rw [quantizerKLDivergence_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_eq_mul, quantizerBinMeasure_real_singleton]
    by_cases hp1 : quantizerBinProb μ_X q θ₁ m = 0
    · rw [hp1, zero_mul, zero_mul]
    · have hp2 : quantizerBinProb μ_X q θ₂ m ≠ 0 := fun h0 ↦ hp1 (hsupp m h0)
      have hμ2_ne0 : μ₂ {m} ≠ 0 := fun h0 ↦ hp2 (by
        rw [← quantizerBinMeasure_real_singleton μ_X q θ₂ m, Measure.real, h0,
          ENNReal.toReal_zero])
      rw [MeasureTheory.Measure.llr_eq_log_real_div_real_singleton μ₁ μ₂ m hμ2_ne0
        (measure_ne_top μ₂ _),
        quantizerBinMeasure_real_singleton, quantizerBinMeasure_real_singleton]
  rw [hsum_eq]

/-- Under equal covered mass `hsum` and support inclusion `hsupp`, Mathlib's
`InformationTheory.klDiv` on `quantizerBinMeasure` equals
`ENNReal.ofReal (quantizerKLDivergence ...)`. -/
theorem klDiv_quantizerBinMeasure_eq_ofReal (μ_X : Measure ℝ) [IsFiniteMeasure μ_X]
    (q : ℝ → Fin (M + 1) → ℝ) {θ₁ θ₂ : ℝ}
    (hsupp : ∀ m : Fin M, quantizerBinProb μ_X q θ₂ m = 0 → quantizerBinProb μ_X q θ₁ m = 0)
    (hsum : (∑ m : Fin M, quantizerBinProb μ_X q θ₁ m) =
      ∑ m : Fin M, quantizerBinProb μ_X q θ₂ m) :
    InformationTheory.klDiv (quantizerBinMeasure μ_X q θ₁) (quantizerBinMeasure μ_X q θ₂) =
      ENNReal.ofReal (quantizerKLDivergence μ_X q θ₁ θ₂) := by
  rw [klDiv_quantizerBinMeasure_eq_ofReal_add_mass_correction μ_X q hsupp, hsum,
    add_sub_cancel_right]

/-- Extended-real quantizer similarity `D = ⨆ θ₁ ∈ T, ⨆ θ₂ ∈ T, klDiv (μ_{θ₁}) (μ_{θ₂})` in
`ℝ≥0∞`, faithfully capturing `∞` when support mismatch occurs. -/
noncomputable def quantizerSimilarityENNReal (μ_X : Measure ℝ) (T : Set ℝ)
    (q : ℝ → Fin (M + 1) → ℝ) : ℝ≥0∞ :=
  ⨆ θ₁ ∈ T, ⨆ θ₂ ∈ T,
    InformationTheory.klDiv (quantizerBinMeasure μ_X q θ₁) (quantizerBinMeasure μ_X q θ₂)

theorem quantizerSimilarityENNReal_def (μ_X : Measure ℝ) (T : Set ℝ) (q : ℝ → Fin (M + 1) → ℝ) :
    quantizerSimilarityENNReal μ_X T q =
      ⨆ θ₁ ∈ T, ⨆ θ₂ ∈ T,
        InformationTheory.klDiv
          (quantizerBinMeasure μ_X q θ₁) (quantizerBinMeasure μ_X q θ₂) := by
  rfl

theorem le_quantizerSimilarityENNReal {μ_X : Measure ℝ} {T : Set ℝ} {q : ℝ → Fin (M + 1) → ℝ}
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ T) (hθ₂ : θ₂ ∈ T) :
    InformationTheory.klDiv (quantizerBinMeasure μ_X q θ₁) (quantizerBinMeasure μ_X q θ₂) ≤
      quantizerSimilarityENNReal μ_X T q :=
  le_iSup₂_of_le θ₁ hθ₁ (le_iSup₂ (f := fun θ₂ _ ↦
    InformationTheory.klDiv (quantizerBinMeasure μ_X q θ₁) (quantizerBinMeasure μ_X q θ₂))
    θ₂ hθ₂)

/-- For any `θ`-independent quantizer on `T`, `quantizerSimilarityENNReal μ_X T q = 0`. -/
theorem quantizerSimilarityENNReal_eq_zero_of_theta_indep (μ_X : Measure ℝ)
    [IsFiniteMeasure μ_X] {T : Set ℝ} {q : ℝ → Fin (M + 1) → ℝ}
    (hq : ∀ θ₁ ∈ T, ∀ θ₂ ∈ T, q θ₁ = q θ₂) :
    quantizerSimilarityENNReal μ_X T q = 0 := by
  rw [quantizerSimilarityENNReal_def]
  refine bot_unique (iSup₂_le fun θ₁ hθ₁ ↦ iSup₂_le fun θ₂ hθ₂ ↦ ?_)
  have hmeas : quantizerBinMeasure μ_X q θ₁ = quantizerBinMeasure μ_X q θ₂ := by
    simp [quantizerBinMeasure_def, thresholdSliceInterval_def, hq θ₁ hθ₁ θ₂ hθ₂]
  rw [hmeas, InformationTheory.klDiv_self]
  exact le_rfl

end QuantizerKLSimilarity

/-!
### Standard Bivariate Gaussian Benchmark and Figure 2 (`M = 5`) Witness
-/

section GaussianBenchmarkInstantiation

variable {M : ℕ}

/-- Under the standard uncorrelated bivariate Gaussian benchmark
`centeredBivariateGaussianMeasure 1 1 0` (`(X, θ) ~ \mathcal{N}(0, I_2)`), the conditional-
centroid decoder levels `optimalDecoderLevel` globally minimize the quantized decoder distortion
for any quantization partition `V : Fin M → Set (EuclideanSpace ℝ (Fin 2))`. -/
theorem gaussianBenchmark_quantizedDecoderDistortion_optimalDecoderLevel_le
    (V : Fin M → Set (EuclideanSpace ℝ (Fin 2))) (y : Fin M → ℝ) :
    quantizedDecoderDistortion (centeredBivariateGaussianMeasure 1 1 0) sourceX V
      (optimalDecoderLevel (centeredBivariateGaussianMeasure 1 1 0) sourceX V) ≤
      quantizedDecoderDistortion (centeredBivariateGaussianMeasure 1 1 0) sourceX V y :=
  quantizedDecoderDistortion_optimalDecoderLevel_le (memLp_sourceX_two 1 1 0) V y

/-- Under the standard uncorrelated bivariate Gaussian benchmark
`centeredBivariateGaussianMeasure 1 1 0` (`(X, θ) ~ \mathcal{N}(0, I_2)`), the conditional-
centroid eavesdropper estimates `optimalEavesdropperEstimate` globally minimize the quantized
eavesdropper distortion for any quantization partition
`V : Fin M → Set (EuclideanSpace ℝ (Fin 2))`. -/
theorem gaussianBenchmark_quantizedEavesdropperDistortion_optimalEavesdropperEstimate_le
    (V : Fin M → Set (EuclideanSpace ℝ (Fin 2))) (θHat : Fin M → ℝ) :
    quantizedEavesdropperDistortion (centeredBivariateGaussianMeasure 1 1 0) sourceTheta V
      (optimalEavesdropperEstimate (centeredBivariateGaussianMeasure 1 1 0) sourceTheta V) ≤
      quantizedEavesdropperDistortion
        (centeredBivariateGaussianMeasure 1 1 0) sourceTheta V θHat :=
  quantizedEavesdropperDistortion_optimalEavesdropperEstimate_le (memLp_sourceTheta_two 1 1 0) V
    θHat

/-- Under the standard uncorrelated bivariate Gaussian benchmark
`centeredBivariateGaussianMeasure 1 1 0`, any fully revealing (`θ`-independent) threshold
schedule `q = fun _ ↦ q₀` has zero quantizer similarity `D = 0` on every nonempty bias set `T`
and induces state-only quantization regions. -/
theorem gaussianBenchmark_fullyRevealing_quantizerSimilarity_eq_zero
    (q₀ : Fin (M + 1) → ℝ) {T : Set ℝ} (hT : T.Nonempty) :
    quantizerSimilarity ((centeredBivariateGaussianMeasure 1 1 0).map sourceX) T
        (fun _ ↦ q₀) = 0 ∧
      ∀ m : Fin M, thresholdQuantizerRegion (fun _ ↦ q₀) sourceX sourceTheta m =
        sourceX ⁻¹' Set.Ioc (q₀ m.castSucc) (q₀ m.succ) :=
  ⟨quantizerSimilarity_eq_zero_of_theta_indep _ hT (fun _ _ _ _ ↦ rfl),
    fun m ↦ thresholdQuantizerRegion_of_theta_indep (fun _ ↦ rfl) sourceX sourceTheta m⟩

/-- Every nonempty half-open interval `(a, b]` (`a < b`) has strictly positive standard normal
measure `(gaussianReal 0 1).real (Set.Ioc a b) > 0`. -/
theorem gaussianReal_Ioc_pos {a b : ℝ} (hab : a < b) :
    0 < (gaussianReal 0 (1 : ℝ≥0)).real (Set.Ioc a b) := by
  have hpos_m : 0 < (gaussianReal 0 (1 : ℝ≥0)) (Set.Ioc a b) := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ measurableSet_Ioc,
      MeasureTheory.setLIntegral_pos_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)]
    have hsupp : Function.support (ProbabilityTheory.gaussianPDF 0 (1 : ℝ≥0)) = Set.univ := by
      ext x
      simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq,
        ProbabilityTheory.gaussianPDF_def, ENNReal.ofReal_eq_zero, not_le]
      exact ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero
    rw [hsupp, Set.univ_inter, Real.volume_Ioc, ENNReal.ofReal_pos]
    exact sub_pos.mpr hab
  exact ENNReal.toReal_pos hpos_m.ne' (measure_ne_top _ _)

/-- Concrete `M = 5` parameterized threshold schedule modeling Figure 2 (`stqpic1.png`):
at `θ₁ = 0`, thresholds `![-3, -1, -1, 1, 3, 3]` include bins `0, 2, 3` (1, 3, 4 in 1-based
indexing) and omit bins `1, 4` (2, 5 in 1-based indexing); at `θ ≠ 0` (such as `θ₂ = 1`),
thresholds `![-3, -1, 0, 1, 2, 3]` include all 5 bins over the same covered interval `(-3, 3]`. -/
noncomputable def fig2ThresholdSchedule (θ : ℝ) : Fin 6 → ℝ :=
  if θ = 0 then ![-3, -1, -1, 1, 3, 3] else ![-3, -1, 0, 1, 2, 3]

theorem fig2ThresholdSchedule_def (θ : ℝ) :
    fig2ThresholdSchedule θ =
      if θ = 0 then ![-3, -1, -1, 1, 3, 3] else ![-3, -1, 0, 1, 2, 3] := by rfl

theorem monotone_fig2ThresholdSchedule (θ : ℝ) : Monotone (fig2ThresholdSchedule θ) := by
  intro a b hab
  by_cases hθ : θ = 0
  · rw [fig2ThresholdSchedule_def, ite_eq_left_iff.mpr fun h ↦ absurd hθ h]
    fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide)) <;> norm_num
  · rw [fig2ThresholdSchedule_def, ite_eq_right_iff.mpr fun h ↦ absurd h hθ]
    fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide)) <;> norm_num

/-- At `θ₁ = 0` in the Figure 2 schedule, bins `1` and `4` (bins `2, 5` in 1-based indexing)
are omitted. -/
theorem fig2_omitted_bins :
    isOmittedQuantizerBin fig2ThresholdSchedule 0 1 ∧
      isOmittedQuantizerBin fig2ThresholdSchedule 0 4 := by
  simp [fig2ThresholdSchedule_def]

/-- At `θ₁ = 0` in the Figure 2 schedule, the active bins `0, 2, 3` (1, 3, 4 in 1-based indexing)
all receive strictly positive probability under `gaussianReal 0 1`. -/
theorem fig2_active_bins_pos :
    0 < quantizerBinProb (gaussianReal 0 1) fig2ThresholdSchedule 0 0 ∧
      0 < quantizerBinProb (gaussianReal 0 1) fig2ThresholdSchedule 0 2 ∧
      0 < quantizerBinProb (gaussianReal 0 1) fig2ThresholdSchedule 0 3 := by
  simp only [quantizerBinProb_def, thresholdSliceInterval_def, fig2ThresholdSchedule_def,
    ↓reduceIte]
  exact ⟨gaussianReal_Ioc_pos (by norm_num), gaussianReal_Ioc_pos (by norm_num),
    gaussianReal_Ioc_pos (by norm_num)⟩

/-- At `θ₂ = 1` in the Figure 2 schedule, all five bins `m : Fin 5` receive strictly positive
probability under `gaussianReal 0 1`. -/
theorem fig2_theta2_all_bins_pos (m : Fin 5) :
    0 < quantizerBinProb (gaussianReal 0 1) fig2ThresholdSchedule 1 m := by
  rw [quantizerBinProb_def, thresholdSliceInterval_def, fig2ThresholdSchedule_def,
    ite_eq_right_iff.mpr (by norm_num)]
  fin_cases m <;> exact gaussianReal_Ioc_pos (by norm_num)

private lemma fig2_sum_binProb_eq :
    (∑ m : Fin 5, quantizerBinProb (gaussianReal 0 1) fig2ThresholdSchedule 0 m) =
      ∑ m : Fin 5, quantizerBinProb (gaussianReal 0 1) fig2ThresholdSchedule 1 m := by
  rw [sum_quantizerBinProb_eq_measureReal_Ioc _ (monotone_fig2ThresholdSchedule 0),
    sum_quantizerBinProb_eq_measureReal_Ioc _ (monotone_fig2ThresholdSchedule 1)]
  simp [fig2ThresholdSchedule_def, Fin.last]

/-- Because the support at `θ₁ = 0` (`{0, 2, 3}`) is contained in the full support at `θ₂ = 1`
and both span `(-3, 3]`, Mathlib's `klDiv` from `θ₁ = 0` to `θ₂ = 1` equals
`ENNReal.ofReal (quantizerKLDivergence ...)`. -/
theorem fig2_klDiv_zero_one_eq_ofReal :
    InformationTheory.klDiv (quantizerBinMeasure (gaussianReal 0 1) fig2ThresholdSchedule 0)
        (quantizerBinMeasure (gaussianReal 0 1) fig2ThresholdSchedule 1) =
      ENNReal.ofReal (quantizerKLDivergence (gaussianReal 0 1) fig2ThresholdSchedule 0 1) :=
  klDiv_quantizerBinMeasure_eq_ofReal (gaussianReal 0 1) fig2ThresholdSchedule
    (fun m hm ↦ absurd hm (fig2_theta2_all_bins_pos m).ne') fig2_sum_binProb_eq

/-- For the Figure 2 schedule under `gaussianReal 0 1`, `klDiv` from `θ₁ = 0` to `θ₂ = 1` is
finite (`≠ ∞`). -/
theorem fig2_klDiv_zero_one_ne_top :
    InformationTheory.klDiv (quantizerBinMeasure (gaussianReal 0 1) fig2ThresholdSchedule 0)
        (quantizerBinMeasure (gaussianReal 0 1) fig2ThresholdSchedule 1) ≠ ∞ := by
  rw [fig2_klDiv_zero_one_eq_ofReal]; exact ENNReal.ofReal_ne_top

/-- For the Figure 2 schedule under `gaussianReal 0 1`, the KL divergence from `θ₁ = 0` to
`θ₂ = 1` is strictly positive in both `ℝ` and `ℝ≥0∞`. -/
theorem fig2_klDiv_zero_one_pos :
    0 < quantizerKLDivergence (gaussianReal 0 1) fig2ThresholdSchedule 0 1 ∧
      0 < InformationTheory.klDiv
        (quantizerBinMeasure (gaussianReal 0 1) fig2ThresholdSchedule 0)
        (quantizerBinMeasure (gaussianReal 0 1) fig2ThresholdSchedule 1) := by
  have hsupp : ∀ m : Fin 5, quantizerBinProb (gaussianReal 0 1) fig2ThresholdSchedule 1 m = 0 →
      quantizerBinProb (gaussianReal 0 1) fig2ThresholdSchedule 0 m = 0 :=
    fun m hm ↦ absurd hm (fig2_theta2_all_bins_pos m).ne'
  have hnonneg :=
    quantizerKLDivergence_nonneg (gaussianReal 0 1) fig2ThresholdSchedule hsupp
      fig2_sum_binProb_eq
  have hne : quantizerKLDivergence (gaussianReal 0 1) fig2ThresholdSchedule 0 1 ≠ 0 := by
    intro h0
    have hall := (quantizerKLDivergence_eq_zero_iff (gaussianReal 0 1) fig2ThresholdSchedule hsupp
      fig2_sum_binProb_eq).mp h0
    have hbin1_0 : quantizerBinProb (gaussianReal 0 1) fig2ThresholdSchedule 0 1 = 0 :=
      quantizerBinProb_eq_zero_of_isOmittedQuantizerBin _ fig2_omitted_bins.1
    linarith [hall 1, fig2_theta2_all_bins_pos 1]
  have hpos : 0 < quantizerKLDivergence (gaussianReal 0 1) fig2ThresholdSchedule 0 1 :=
    lt_of_le_of_ne hnonneg hne.symm
  refine ⟨hpos, ?_⟩
  rw [fig2_klDiv_zero_one_eq_ofReal, ENNReal.ofReal_pos]
  exact hpos

/-- Because bin `1` is omitted at `θ₁ = 0` yet has strictly positive mass at `θ₂ = 1`, the
reverse `klDiv` from `θ₂ = 1` to `θ₁ = 0` diverges to `∞`. -/
theorem fig2_klDiv_one_zero_eq_top :
    InformationTheory.klDiv (quantizerBinMeasure (gaussianReal 0 1) fig2ThresholdSchedule 1)
        (quantizerBinMeasure (gaussianReal 0 1) fig2ThresholdSchedule 0) = ∞ :=
  klDiv_quantizerBinMeasure_eq_top_of_not_support (gaussianReal 0 1) fig2ThresholdSchedule
    ⟨1, (fig2_theta2_all_bins_pos 1).ne',
      quantizerBinProb_eq_zero_of_isOmittedQuantizerBin _ fig2_omitted_bins.1⟩

/-- Consequently, the extended-real quantizer similarity `quantizerSimilarityENNReal` of the
Figure 2 schedule over `{0, 1}` equals `∞`. -/
theorem fig2_quantizerSimilarityENNReal_eq_top :
    quantizerSimilarityENNReal (gaussianReal 0 1) {0, 1} fig2ThresholdSchedule = ∞ :=
  top_unique (fig2_klDiv_one_zero_eq_top ▸
    le_quantizerSimilarityENNReal (by simp : (1 : ℝ) ∈ ({0, 1} : Set ℝ))
      (by simp : (0 : ℝ) ∈ ({0, 1} : Set ℝ)))

end GaussianBenchmarkInstantiation

end Papers.arxiv_2506_06321

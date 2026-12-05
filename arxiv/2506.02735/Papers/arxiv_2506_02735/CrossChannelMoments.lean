module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Fu, Lipeng Zhu, and Rui Zhang, "Extremely Large-Scale Movable Antenna-Enabled Multiuser
Communications: Modeling and Optimization", arXiv:2506.02735 (v1, 2025-06-03),
https://arxiv.org/abs/2506.02735v1. Original paper copyright (c) 2025 Min Fu, Lipeng Zhu, and
Rui Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2506_02735.ChannelMoments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Appendix A Cross-User Interference Second-Order Moments

This module formalizes the second-order cross-user interference power expectations in Appendix A
(`\label{theorem:MRCapprox_proof}`, Eqs. (37)–(42)) of Min Fu, Lipeng Zhu, and Rui Zhang,
*Extremely Large-Scale Movable Antenna-Enabled Multiuser Communications: Modeling and Optimization*
(`arXiv:2506.02735v1`), evaluating $\mathbb{E}\{|\tilde{\bm{h}}_k(\mathbf{r}_{\tilde{n}})^{\sf H}
\tilde{\bm{h}}_i(\mathbf{r}_{\tilde{n}})|^2\}$ and
$\mathbb{E}\{|\bm{\bar{h}}_k^{\sf H}(\bm{\Phi}^{\sf H}\bm{\Phi} \otimes \mathbf{I}_M)
\bm{\bar{h}}_i|^2\}$ for $i \neq k$.

## Main declarations

* `Papers.arxiv_2506_02735.integral_normSq_subarrayInner_of_ne`: exact second moment of the
  cross-user subarray inner product $\mathbb{E}\{|\tilde{\bm{h}}_k(\mathbf{r}_{\tilde{n}})^{\sf H}
  \tilde{\bm{h}}_i(\mathbf{r}_{\tilde{n}})|^2\}$.
* `Papers.arxiv_2506_02735.integral_normSq_selectedChannelInner_of_ne`: exact second moment of
  the cross-user active stacked channel inner product
  $\mathbb{E}\{|\bm{\bar{h}}_k^{\sf H}(\bm{\Phi}^{\sf H}\bm{\Phi} \otimes \mathbf{I}_M)
  \bm{\bar{h}}_i|^2\}$.

## Source correspondence

* Appendix A:
  `integral_normSq_subarrayInner_of_ne`, `integral_normSq_selectedChannelInner_of_ne`.
-/

@[expose] public section

namespace Papers.arxiv_2506_02735

open scoped BigOperators Matrix NNReal Real
open MeasureTheory ProbabilityTheory

section CrossChannelMoments

private lemma integrable_sum_cc {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_sum_cc {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self a s))
        (integrable_sum_cc s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private lemma integral_snd_cc {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    [RCLike 𝕜] (g : β → 𝕜) :
    ∫ s : α × β, g s.2 ∂(μ.prod ν) = ∫ y : β, g y ∂ν := by
  have h1 : (fun s : α × β ↦ g s.2) = fun s ↦ (1 : 𝕜) * g s.2 := by ext s; simp
  rw [h1, integral_prod_mul (fun _ : α ↦ (1 : 𝕜)) g, integral_const, probReal_univ, one_smul,
    one_mul]

private lemma integral_eval_cc {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : ι) {f : α i → E} (hf : Integrable f (μ i)) :
    ∫ ω, f (ω i) ∂Measure.pi μ = ∫ x, f x ∂μ i := by
  have hmp := measurePreserving_eval μ i
  have hmeas : AEStronglyMeasurable f (Measure.map (Function.eval i) (Measure.pi μ)) := by
    rw [hmp.map_eq]; exact hf.aestronglyMeasurable
  rw [← hmp.map_eq]
  exact (integral_map (measurable_pi_apply i).aemeasurable hmeas).symm

private lemma integrable_eval_cc {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {E : Type*} [NormedAddCommGroup E]
    (i : ι) {f : α i → E} (hf : Integrable f (μ i)) :
    Integrable (fun ω : ∀ j, α j ↦ f (ω i)) (Measure.pi μ) := by
  have hmp := measurePreserving_eval μ i
  exact (hmp.integrable_comp hf.aestronglyMeasurable).mpr hf

private lemma indepFun_eval_ne_cc {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {i j : ι} (hij : i ≠ j) :
    IndepFun (fun ω : ∀ l, α l ↦ ω i) (fun ω : ∀ l, α l ↦ ω j) (Measure.pi μ) :=
  (iIndepFun_pi (μ := μ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).indepFun hij

private lemma integral_eval_pair_mul_cc {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {𝕜 : Type*} [RCLike 𝕜] {i j : ι} (hij : i ≠ j)
    {f : α i → 𝕜} {g : α j → 𝕜}
    (hf : Integrable f (μ i)) (hg : Integrable g (μ j))
    (hfm : Measurable f) (hgm : Measurable g) :
    ∫ ω, f (ω i) * g (ω j) ∂Measure.pi μ = (∫ x, f x ∂μ i) * ∫ y, g y ∂μ j := by
  have hind := (indepFun_eval_ne_cc μ hij).comp hfm hgm
  have hfi := integrable_eval_cc μ i hf
  have hgi := integrable_eval_cc μ j hg
  change ∫ ω, (f ∘ fun ω ↦ ω i) ω * (g ∘ fun ω ↦ ω j) ω ∂Measure.pi μ = _
  rw [hind.integral_fun_mul_eq_mul_integral hfi.aestronglyMeasurable hgi.aestronglyMeasurable]
  exact congrArg₂ (· * ·) (integral_eval_cc μ i hf) (integral_eval_cc μ j hg)

private lemma integrable_eval_pair_mul_cc {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {𝕜 : Type*} [RCLike 𝕜] {i j : ι} (hij : i ≠ j)
    {f : α i → 𝕜} {g : α j → 𝕜}
    (hf : Integrable f (μ i)) (hg : Integrable g (μ j))
    (hfm : Measurable f) (hgm : Measurable g) :
    Integrable (fun ω : ∀ l, α l ↦ f (ω i) * g (ω j)) (Measure.pi μ) := by
  have hind := (indepFun_eval_ne_cc μ hij).comp hfm hgm
  exact hind.integrable_mul (integrable_eval_cc μ i hf) (integrable_eval_cc μ j hg)

private lemma integrable_pow_gr_cc (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 v) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hmem : Integrable (fun x : ℝ ↦ ‖x‖ ^ k) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal' (μ := 0) (v := v) (k : ℝ≥0) ENNReal.coe_ne_top).integrable_norm_pow
        (Nat.ne_of_gt hk)
    refine hmem.mono' (continuous_pow k).aestronglyMeasurable ?_
    filter_upwards with x
    simp [Real.norm_eq_abs]

private lemma integrable_id_gr_cc (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) :=
  (integrable_pow_gr_cc v 1).congr (Filter.Eventually.of_forall fun x ↦ pow_one x)

private lemma integrable_toComplex_cc (β : ℝ) :
    Integrable toComplex (complexGaussianEntryMeasure β) := by
  let v : ℝ≥0 := (β / 2).toNNReal
  let ν : Measure ℝ := gaussianReal 0 v
  exact (((integrable_id_gr_cc v).comp_fst ν).ofReal).add
    ((((integrable_id_gr_cc v).comp_snd ν).ofReal).mul_const Complex.I)

private lemma integrable_star_toComplex_cc (β : ℝ) :
    Integrable (fun p ↦ star (toComplex p)) (complexGaussianEntryMeasure β) :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_toComplex_cc β)

private lemma integrable_exp_I_cc :
    Integrable (fun ψ : ℝ ↦ Complex.exp (Complex.I * (ψ : ℂ))) uniformPhaseMeasure := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun ψ ↦ ?_)
  have hform : Complex.I * (ψ : ℂ) = ((ψ : ℝ) : ℂ) * Complex.I := by ring
  rw [hform, Complex.norm_exp_ofReal_mul_I]

private lemma integrable_exp_neg_I_cc :
    Integrable (fun ψ : ℝ ↦ Complex.exp (-Complex.I * (ψ : ℂ))) uniformPhaseMeasure := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun ψ ↦ ?_)
  have hform : -Complex.I * (ψ : ℂ) = ((-ψ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hform, Complex.norm_exp_ofReal_mul_I]

private lemma measurable_toComplex_cc : Measurable toComplex := by
  change Measurable fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  fun_prop

private lemma measurable_localEntry_cc (MV MH : ℕ) (lam dV dH ξLoS βLoS : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (m : Fin MV × Fin MH) :
    Measurable fun s : SubarraySample (Fin MV × Fin MH) ↦
      localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m := by
  simp_rw [localSubarrayChannel_apply]
  have h1 : Measurable fun s : SubarraySample (Fin MV × Fin MH) ↦
      (ξLoS : ℂ) * ((Real.sqrt βLoS : ℂ) * Complex.exp (-Complex.I * (s.1 : ℂ)) *
        upaResponse MV MH lam dV dH u m) := by fun_prop
  have h2 : Measurable fun s : SubarraySample (Fin MV × Fin MH) ↦ toComplex (s.2 m) :=
    measurable_toComplex_cc.comp ((measurable_pi_apply m).comp measurable_snd)
  exact h1.add h2

private lemma integrable_localEntry_cc (MV MH : ℕ) (lam dV dH ξLoS βLoS βNLoS : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (m : Fin MV × Fin MH) :
    Integrable (fun s : SubarraySample (Fin MV × Fin MH) ↦
      localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m)
      (subarrayMarginalMeasure (Fin MV × Fin MH) βNLoS) := by
  let c : ℂ := (ξLoS : ℂ) * (Real.sqrt βLoS : ℂ) * upaResponse MV MH lam dV dH u m
  have hfun : (fun s : SubarraySample (Fin MV × Fin MH) ↦
      localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m) =
      fun s ↦ c * Complex.exp (-Complex.I * (s.1 : ℂ)) + toComplex (s.2 m) := by
    ext s
    simp only [localSubarrayChannel_apply, c]
    ring
  rw [hfun, subarrayMarginalMeasure_def]
  exact ((integrable_exp_neg_I_cc.const_mul c).comp_fst _).add
    ((integrable_eval_cc (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
      (integrable_toComplex_cc βNLoS)).comp_snd _)

private lemma integral_localEntry_eq_zero (MV MH : ℕ) (lam dV dH ξLoS βLoS βNLoS : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (m : Fin MV × Fin MH) :
    ∫ s : SubarraySample (Fin MV × Fin MH),
      localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m
      ∂subarrayMarginalMeasure (Fin MV × Fin MH) βNLoS = 0 := by
  let c : ℂ := (ξLoS : ℂ) * (Real.sqrt βLoS : ℂ) * upaResponse MV MH lam dV dH u m
  have hfun : (fun s : SubarraySample (Fin MV × Fin MH) ↦
      localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m) =
      fun s ↦ c * Complex.exp (-Complex.I * (s.1 : ℂ)) + toComplex (s.2 m) := by
    ext s
    simp only [localSubarrayChannel_apply, c]
    ring
  rw [hfun, subarrayMarginalMeasure_def,
    integral_add ((integrable_exp_neg_I_cc.const_mul c).comp_fst _)
      ((integrable_eval_cc (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
        (integrable_toComplex_cc βNLoS)).comp_snd _)]
  have hi1 : ∫ s : SubarraySample (Fin MV × Fin MH),
      c * Complex.exp (-Complex.I * (s.1 : ℂ))
      ∂(uniformPhaseMeasure.prod
        (Measure.pi fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS)) = 0 := by
    have hmul1 : (fun s : SubarraySample (Fin MV × Fin MH) ↦
        c * Complex.exp (-Complex.I * (s.1 : ℂ))) =
        fun s ↦ (c * Complex.exp (-Complex.I * (s.1 : ℂ))) * (1 : ℂ) := by
      ext s; ring
    rw [hmul1, integral_prod_mul (fun ψ : ℝ ↦ c * Complex.exp (-Complex.I * (ψ : ℂ)))
        (fun _ : Fin MV × Fin MH → ℝ × ℝ ↦ (1 : ℂ)),
      integral_const_mul, integral_exp_neg_I_mul_uniformPhase, mul_zero, zero_mul]
  rw [hi1, zero_add,
    integral_snd_cc uniformPhaseMeasure _ (fun z : Fin MV × Fin MH → ℝ × ℝ ↦ toComplex (z m)),
    integral_eval_cc (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
      (integrable_toComplex_cc βNLoS),
    integral_toComplex_complexGaussian]

private lemma integral_star_localEntry_eq_zero (MV MH : ℕ) (lam dV dH ξLoS βLoS βNLoS : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (m : Fin MV × Fin MH) :
    ∫ s : SubarraySample (Fin MV × Fin MH),
      star (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m)
      ∂subarrayMarginalMeasure (Fin MV × Fin MH) βNLoS = 0 := by
  have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
    (integrable_localEntry_cc MV MH lam dV dH ξLoS βLoS βNLoS u m)
  dsimp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hconj
  change ∫ s : SubarraySample (Fin MV × Fin MH),
      (starRingEnd ℂ) (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m)
      ∂subarrayMarginalMeasure (Fin MV × Fin MH) βNLoS = 0
  rw [hconj, integral_localEntry_eq_zero, map_zero]

private lemma integrable_localEntry_normSq_cc (MV MH : ℕ) (lam dV dH : ℝ)
    {ξLoS βLoS : ℝ} (βNLoS : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (hξ : ξLoS = 0 ∨ ξLoS = 1) (hβLoS : 0 ≤ βLoS) (m : Fin MV × Fin MH) :
    Integrable (fun s : SubarraySample (Fin MV × Fin MH) ↦
      Complex.normSq (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m))
      (subarrayMarginalMeasure (Fin MV × Fin MH) βNLoS) := by
  have hdom : Integrable (fun s : SubarraySample (Fin MV × Fin MH) ↦
      (ξLoS * βLoS + 2 * Real.sqrt (ξLoS * βLoS)) +
        (1 + 2 * Real.sqrt (ξLoS * βLoS)) * Complex.normSq (toComplex (s.2 m)))
      (subarrayMarginalMeasure (Fin MV × Fin MH) βNLoS) := by
    rw [subarrayMarginalMeasure_def]
    refine (integrable_const _).add ?_
    have hnormSq : Integrable (fun p : ℝ × ℝ ↦ Complex.normSq (toComplex p))
        (complexGaussianEntryMeasure βNLoS) := by
      let v : ℝ≥0 := (βNLoS / 2).toNNReal
      let ν : Measure ℝ := gaussianReal 0 v
      have hnorm : (fun p : ℝ × ℝ ↦ Complex.normSq (toComplex p)) =
          fun p ↦ p.1 ^ 2 + p.2 ^ 2 := by
        ext p; simp [Complex.normSq_apply, toComplex_def, sq]
      rw [hnorm, complexGaussianEntryMeasure_def]
      exact ((integrable_pow_gr_cc v 2).comp_fst ν).add ((integrable_pow_gr_cc v 2).comp_snd ν)
    exact ((integrable_eval_cc (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
      hnormSq).const_mul _).comp_snd _
  refine hdom.mono' (Complex.continuous_normSq.measurable.comp
    (measurable_localEntry_cc MV MH lam dV dH ξLoS βLoS u m)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _)]
  have hξ2 : ξLoS ^ 2 = ξLoS := by rcases hξ with rfl | rfl <;> simp
  let a : ℂ := (ξLoS : ℂ) * ((Real.sqrt βLoS : ℂ) * Complex.exp (-Complex.I * (s.1 : ℂ)) *
    upaResponse MV MH lam dV dH u m)
  let z : ℂ := toComplex (s.2 m)
  have hadd : Complex.normSq (a + z) =
      (Complex.normSq a + Complex.normSq z) + 2 * (star a * z).re := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have ha : Complex.normSq a = ξLoS * βLoS := by
    have hphase : Complex.normSq (Complex.exp (-Complex.I * (s.1 : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq]
      have hform : -Complex.I * (s.1 : ℂ) = ((-s.1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hform, Complex.norm_exp_ofReal_mul_I, one_pow]
    have ha_eq : a = ((ξLoS : ℂ) * (Real.sqrt βLoS : ℂ) * upaResponse MV MH lam dV dH u m) *
        Complex.exp (-Complex.I * (s.1 : ℂ)) := by dsimp [a]; ring
    rw [ha_eq, Complex.normSq_mul, hphase, mul_one]
    simp only [Complex.normSq_mul, normSq_upaResponse_apply, mul_one, Complex.normSq_ofReal,
      ← sq, Real.sq_sqrt hβLoS, hξ2]
  have hre : (star a * z).re ≤ Real.sqrt (ξLoS * βLoS) * (1 + Complex.normSq z) := by
    have h1 : (star a * z).re ≤ ‖star a * z‖ := Complex.re_le_norm _
    have h2 : ‖star a‖ = Real.sqrt (ξLoS * βLoS) := by
      rw [norm_star, ← Real.sqrt_sq (norm_nonneg a), ← Complex.normSq_eq_norm_sq, ha]
    have h3 : ‖z‖ ≤ 1 + Complex.normSq z := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
    rw [norm_mul, h2] at h1
    nlinarith [Real.sqrt_nonneg (ξLoS * βLoS)]
  have hchan : localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m = a + z := by
    simp only [localSubarrayChannel_apply, a, z]
  rw [hchan, hadd, ha]
  nlinarith

private lemma integral_localEntry_normSq_cc (MV MH : ℕ) (lam dV dH : ℝ)
    {ξLoS βLoS βNLoS : ℝ} (u : EuclideanSpace ℝ (Fin 3))
    (hξ : ξLoS = 0 ∨ ξLoS = 1) (hβLoS : 0 ≤ βLoS) (hβNLoS : 0 ≤ βNLoS)
    (m : Fin MV × Fin MH) :
    ∫ s : SubarraySample (Fin MV × Fin MH),
      Complex.normSq (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m)
      ∂subarrayMarginalMeasure (Fin MV × Fin MH) βNLoS = totalPathGain ξLoS βLoS βNLoS := by
  let c : ℂ := (ξLoS : ℂ) * (Real.sqrt βLoS : ℂ) * upaResponse MV MH lam dV dH u m
  have hξ2 : ξLoS ^ 2 = ξLoS := by rcases hξ with rfl | rfl <;> simp
  have hexp : ∀ s : SubarraySample (Fin MV × Fin MH),
      Complex.normSq (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m) =
        (ξLoS * βLoS + Complex.normSq (toComplex (s.2 m))) +
          2 * ((star c * Complex.exp (Complex.I * (s.1 : ℂ))) * toComplex (s.2 m)).re := by
    intro s
    let a : ℂ := c * Complex.exp (-Complex.I * (s.1 : ℂ))
    let z : ℂ := toComplex (s.2 m)
    have hchan : localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m = a + z := by
      simp only [localSubarrayChannel_apply, a, c, z]
      ring
    have hadd : Complex.normSq (a + z) =
        (Complex.normSq a + Complex.normSq z) + 2 * (star a * z).re := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have ha : Complex.normSq a = ξLoS * βLoS := by
      have hphase : Complex.normSq (Complex.exp (-Complex.I * (s.1 : ℂ))) = 1 := by
        rw [Complex.normSq_eq_norm_sq]
        have hform : -Complex.I * (s.1 : ℂ) = ((-s.1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hform, Complex.norm_exp_ofReal_mul_I, one_pow]
      rw [Complex.normSq_mul, hphase, mul_one]
      simp only [c, Complex.normSq_mul, normSq_upaResponse_apply, mul_one, Complex.normSq_ofReal,
        ← sq, Real.sq_sqrt hβLoS, hξ2]
    have hstar : star a * z = (star c * Complex.exp (Complex.I * (s.1 : ℂ))) * z := by
      change (starRingEnd ℂ) a * z = ((starRingEnd ℂ) c * Complex.exp (Complex.I * (s.1 : ℂ))) * z
      rw [map_mul, ← Complex.exp_conj]
      simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    rw [hchan, hadd, ha, hstar]
  simp_rw [hexp, subarrayMarginalMeasure_def]
  let μz : Measure (Fin MV × Fin MH → ℝ × ℝ) :=
    Measure.pi fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS
  have hnormSq : Integrable (fun p : ℝ × ℝ ↦ Complex.normSq (toComplex p))
      (complexGaussianEntryMeasure βNLoS) := by
    let v : ℝ≥0 := (βNLoS / 2).toNNReal
    let ν : Measure ℝ := gaussianReal 0 v
    have hnorm : (fun p : ℝ × ℝ ↦ Complex.normSq (toComplex p)) =
        fun p ↦ p.1 ^ 2 + p.2 ^ 2 := by
      ext p; simp [Complex.normSq_apply, toComplex_def, sq]
    rw [hnorm, complexGaussianEntryMeasure_def]
    exact ((integrable_pow_gr_cc v 2).comp_fst ν).add ((integrable_pow_gr_cc v 2).comp_snd ν)
  have h12 : Integrable (fun s : ℝ × (Fin MV × Fin MH → ℝ × ℝ) ↦
      ξLoS * βLoS + Complex.normSq (toComplex (s.2 m))) (uniformPhaseMeasure.prod μz) :=
    (integrable_const _).add
      ((integrable_eval_cc (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
        hnormSq).comp_snd _)
  have hcross_int : Integrable (fun s : ℝ × (Fin MV × Fin MH → ℝ × ℝ) ↦
      2 * ((star c * Complex.exp (Complex.I * (s.1 : ℂ))) * toComplex (s.2 m)).re)
      (uniformPhaseMeasure.prod μz) := by
    have hprod : Integrable (fun s : ℝ × (Fin MV × Fin MH → ℝ × ℝ) ↦
        (star c * Complex.exp (Complex.I * (s.1 : ℂ))) * toComplex (s.2 m))
        (uniformPhaseMeasure.prod μz) :=
      (integrable_exp_I_cc.const_mul (star c)).mul_prod
        (integrable_eval_cc (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
          (integrable_toComplex_cc βNLoS))
    exact (Complex.reCLM.integrable_comp hprod).const_mul 2
  change ∫ s : ℝ × (Fin MV × Fin MH → ℝ × ℝ),
      (ξLoS * βLoS + Complex.normSq (toComplex (s.2 m))) +
        2 * ((star c * Complex.exp (Complex.I * (s.1 : ℂ))) * toComplex (s.2 m)).re
      ∂(uniformPhaseMeasure.prod μz) = _
  rw [integral_add h12 hcross_int,
    integral_add (integrable_const _)
      ((integrable_eval_cc (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
        hnormSq).comp_snd _),
    integral_const, probReal_univ, one_smul,
    integral_snd_cc uniformPhaseMeasure _
      (fun z : Fin MV × Fin MH → ℝ × ℝ ↦ Complex.normSq (toComplex (z m))),
    integral_eval_cc (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m hnormSq,
    integral_normSq_toComplex_complexGaussian hβNLoS]
  have hcross_zero : ∫ s : ℝ × (Fin MV × Fin MH → ℝ × ℝ),
      2 * ((star c * Complex.exp (Complex.I * (s.1 : ℂ))) * toComplex (s.2 m)).re
      ∂(uniformPhaseMeasure.prod μz) = 0 := by
    rw [integral_const_mul, integral_prod _ (by
      have hprod : Integrable (fun s : ℝ × (Fin MV × Fin MH → ℝ × ℝ) ↦
          (star c * Complex.exp (Complex.I * (s.1 : ℂ))) * toComplex (s.2 m))
          (uniformPhaseMeasure.prod μz) :=
        (integrable_exp_I_cc.const_mul (star c)).mul_prod
          (integrable_eval_cc (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
            (integrable_toComplex_cc βNLoS))
      exact Complex.reCLM.integrable_comp hprod)]
    have hinner : ∀ ψ : ℝ,
        ∫ z : Fin MV × Fin MH → ℝ × ℝ,
          ((star c * Complex.exp (Complex.I * (ψ : ℂ))) * toComplex (z m)).re ∂μz = 0 := by
      intro ψ
      have hint_z : Integrable (fun z : Fin MV × Fin MH → ℝ × ℝ ↦
          (star c * Complex.exp (Complex.I * (ψ : ℂ))) * toComplex (z m)) μz :=
        (integrable_eval_cc (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
          (integrable_toComplex_cc βNLoS)).const_mul _
      have hre_comm := Complex.reCLM.integral_comp_comm hint_z
      simp only [Complex.reCLM_apply] at hre_comm
      rw [hre_comm, integral_const_mul,
        integral_eval_cc (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
          (integrable_toComplex_cc βNLoS),
        integral_toComplex_complexGaussian, mul_zero, Complex.zero_re]
    simp_rw [hinner]
    simp
  rw [hcross_zero, add_zero, totalPathGain_def]

private lemma integrable_localEntry_star_mul_ne (MV MH : ℕ) (lam dV dH : ℝ)
    {ξLoS βLoS βNLoS : ℝ} (u : EuclideanSpace ℝ (Fin 3))
    {m m' : Fin MV × Fin MH} (hmm : m ≠ m') :
    Integrable (fun s : SubarraySample (Fin MV × Fin MH) ↦
      star (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m) *
        localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m')
      (subarrayMarginalMeasure (Fin MV × Fin MH) βNLoS) := by
  let c : Fin MV × Fin MH → ℂ := fun l ↦
    (ξLoS : ℂ) * (Real.sqrt βLoS : ℂ) * upaResponse MV MH lam dV dH u l
  let μz : Measure (Fin MV × Fin MH → ℝ × ℝ) :=
    Measure.pi fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS
  have hexp : ∀ s : SubarraySample (Fin MV × Fin MH),
      star (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m) *
        localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m' =
        ((star (c m) * c m' +
            (star (c m) * Complex.exp (Complex.I * (s.1 : ℂ))) * toComplex (s.2 m')) +
          star (toComplex (s.2 m)) * (c m' * Complex.exp (-Complex.I * (s.1 : ℂ)))) +
          star (toComplex (s.2 m)) * toComplex (s.2 m') := by
    intro s
    have h1 : star (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m) =
        star (c m) * Complex.exp (Complex.I * (s.1 : ℂ)) + star (toComplex (s.2 m)) := by
      have h0 : localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m =
          c m * Complex.exp (-Complex.I * (s.1 : ℂ)) + toComplex (s.2 m) := by
        simp only [localSubarrayChannel_apply, c]
        ring
      change (starRingEnd ℂ) (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m) =
        (starRingEnd ℂ) (c m) * Complex.exp (Complex.I * (s.1 : ℂ)) +
          (starRingEnd ℂ) (toComplex (s.2 m))
      rw [h0, map_add, map_mul, ← Complex.exp_conj]
      simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    have h2 : localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m' =
        c m' * Complex.exp (-Complex.I * (s.1 : ℂ)) + toComplex (s.2 m') := by
      simp only [localSubarrayChannel_apply, c]
      ring
    have hphase : Complex.exp (Complex.I * (s.1 : ℂ)) *
        Complex.exp (-Complex.I * (s.1 : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have hzero : Complex.I * (s.1 : ℂ) + -Complex.I * (s.1 : ℂ) = 0 := by ring
      rw [hzero, Complex.exp_zero]
    rw [h1, h2]
    calc (star (c m) * Complex.exp (Complex.I * (s.1 : ℂ)) + star (toComplex (s.2 m))) *
          (c m' * Complex.exp (-Complex.I * (s.1 : ℂ)) + toComplex (s.2 m'))
      _ = (star (c m) * c m') *
            (Complex.exp (Complex.I * (s.1 : ℂ)) * Complex.exp (-Complex.I * (s.1 : ℂ))) +
          (star (c m) * Complex.exp (Complex.I * (s.1 : ℂ))) * toComplex (s.2 m') +
          star (toComplex (s.2 m)) * (c m' * Complex.exp (-Complex.I * (s.1 : ℂ))) +
          star (toComplex (s.2 m)) * toComplex (s.2 m') := by ring
      _ = _ := by rw [hphase, mul_one]
  simp_rw [hexp, subarrayMarginalMeasure_def]
  have ht2 : Integrable (fun s : ℝ × (Fin MV × Fin MH → ℝ × ℝ) ↦
      (star (c m) * Complex.exp (Complex.I * (s.1 : ℂ))) * toComplex (s.2 m'))
      (uniformPhaseMeasure.prod μz) :=
    (integrable_exp_I_cc.const_mul (star (c m))).mul_prod
      (integrable_eval_cc (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m'
        (integrable_toComplex_cc βNLoS))
  have ht3 : Integrable (fun s : ℝ × (Fin MV × Fin MH → ℝ × ℝ) ↦
      star (toComplex (s.2 m)) * (c m' * Complex.exp (-Complex.I * (s.1 : ℂ))))
      (uniformPhaseMeasure.prod μz) := by
    have hswap : (fun s : ℝ × (Fin MV × Fin MH → ℝ × ℝ) ↦
        star (toComplex (s.2 m)) * (c m' * Complex.exp (-Complex.I * (s.1 : ℂ)))) =
        fun s ↦ (c m' * Complex.exp (-Complex.I * (s.1 : ℂ))) * star (toComplex (s.2 m)) := by
      ext s; ring
    rw [hswap]
    exact (integrable_exp_neg_I_cc.const_mul (c m')).mul_prod
      (integrable_eval_cc (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
        (integrable_star_toComplex_cc βNLoS))
  have ht4 : Integrable (fun s : ℝ × (Fin MV × Fin MH → ℝ × ℝ) ↦
      star (toComplex (s.2 m)) * toComplex (s.2 m')) (uniformPhaseMeasure.prod μz) :=
    (integrable_eval_pair_mul_cc (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS)
      hmm (integrable_star_toComplex_cc βNLoS) (integrable_toComplex_cc βNLoS)
      (continuous_star.measurable.comp measurable_toComplex_cc) measurable_toComplex_cc).comp_snd _
  exact (((integrable_const _).add ht2).add ht3).add ht4

private lemma integral_localEntry_star_mul_ne (MV MH : ℕ) (lam dV dH : ℝ)
    {ξLoS βLoS βNLoS : ℝ} (u : EuclideanSpace ℝ (Fin 3))
    (hξ : ξLoS = 0 ∨ ξLoS = 1) (hβLoS : 0 ≤ βLoS)
    {m m' : Fin MV × Fin MH} (hmm : m ≠ m') :
    ∫ s : SubarraySample (Fin MV × Fin MH),
      star (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m) *
        localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m'
      ∂subarrayMarginalMeasure (Fin MV × Fin MH) βNLoS =
        ((ξLoS * βLoS : ℝ) : ℂ) *
          (star (upaResponse MV MH lam dV dH u m) * upaResponse MV MH lam dV dH u m') := by
  let c : Fin MV × Fin MH → ℂ := fun l ↦
    (ξLoS : ℂ) * (Real.sqrt βLoS : ℂ) * upaResponse MV MH lam dV dH u l
  let μz : Measure (Fin MV × Fin MH → ℝ × ℝ) :=
    Measure.pi fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS
  have hexp : ∀ s : SubarraySample (Fin MV × Fin MH),
      star (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m) *
        localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m' =
        ((star (c m) * c m' +
            (star (c m) * Complex.exp (Complex.I * (s.1 : ℂ))) * toComplex (s.2 m')) +
          star (toComplex (s.2 m)) * (c m' * Complex.exp (-Complex.I * (s.1 : ℂ)))) +
          star (toComplex (s.2 m)) * toComplex (s.2 m') := by
    intro s
    have h1 : star (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m) =
        star (c m) * Complex.exp (Complex.I * (s.1 : ℂ)) + star (toComplex (s.2 m)) := by
      have h0 : localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m =
          c m * Complex.exp (-Complex.I * (s.1 : ℂ)) + toComplex (s.2 m) := by
        simp only [localSubarrayChannel_apply, c]
        ring
      change (starRingEnd ℂ) (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m) =
        (starRingEnd ℂ) (c m) * Complex.exp (Complex.I * (s.1 : ℂ)) +
          (starRingEnd ℂ) (toComplex (s.2 m))
      rw [h0, map_add, map_mul, ← Complex.exp_conj]
      simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    have h2 : localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m' =
        c m' * Complex.exp (-Complex.I * (s.1 : ℂ)) + toComplex (s.2 m') := by
      simp only [localSubarrayChannel_apply, c]
      ring
    have hphase : Complex.exp (Complex.I * (s.1 : ℂ)) *
        Complex.exp (-Complex.I * (s.1 : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have hzero : Complex.I * (s.1 : ℂ) + -Complex.I * (s.1 : ℂ) = 0 := by ring
      rw [hzero, Complex.exp_zero]
    rw [h1, h2]
    calc (star (c m) * Complex.exp (Complex.I * (s.1 : ℂ)) + star (toComplex (s.2 m))) *
          (c m' * Complex.exp (-Complex.I * (s.1 : ℂ)) + toComplex (s.2 m'))
      _ = (star (c m) * c m') *
            (Complex.exp (Complex.I * (s.1 : ℂ)) * Complex.exp (-Complex.I * (s.1 : ℂ))) +
          (star (c m) * Complex.exp (Complex.I * (s.1 : ℂ))) * toComplex (s.2 m') +
          star (toComplex (s.2 m)) * (c m' * Complex.exp (-Complex.I * (s.1 : ℂ))) +
          star (toComplex (s.2 m)) * toComplex (s.2 m') := by ring
      _ = _ := by rw [hphase, mul_one]
  have ht1 : Integrable (fun _ : ℝ × (Fin MV × Fin MH → ℝ × ℝ) ↦ star (c m) * c m')
      (uniformPhaseMeasure.prod μz) := integrable_const _
  have ht2 : Integrable (fun s : ℝ × (Fin MV × Fin MH → ℝ × ℝ) ↦
      (star (c m) * Complex.exp (Complex.I * (s.1 : ℂ))) * toComplex (s.2 m'))
      (uniformPhaseMeasure.prod μz) :=
    (integrable_exp_I_cc.const_mul (star (c m))).mul_prod
      (integrable_eval_cc (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m'
        (integrable_toComplex_cc βNLoS))
  have ht3 : Integrable (fun s : ℝ × (Fin MV × Fin MH → ℝ × ℝ) ↦
      star (toComplex (s.2 m)) * (c m' * Complex.exp (-Complex.I * (s.1 : ℂ))))
      (uniformPhaseMeasure.prod μz) := by
    have hswap : (fun s : ℝ × (Fin MV × Fin MH → ℝ × ℝ) ↦
        star (toComplex (s.2 m)) * (c m' * Complex.exp (-Complex.I * (s.1 : ℂ)))) =
        fun s ↦ (c m' * Complex.exp (-Complex.I * (s.1 : ℂ))) * star (toComplex (s.2 m)) := by
      ext s; ring
    rw [hswap]
    exact (integrable_exp_neg_I_cc.const_mul (c m')).mul_prod
      (integrable_eval_cc (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
        (integrable_star_toComplex_cc βNLoS))
  have ht4 : Integrable (fun s : ℝ × (Fin MV × Fin MH → ℝ × ℝ) ↦
      star (toComplex (s.2 m)) * toComplex (s.2 m')) (uniformPhaseMeasure.prod μz) :=
    (integrable_eval_pair_mul_cc (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS)
      hmm (integrable_star_toComplex_cc βNLoS) (integrable_toComplex_cc βNLoS)
      (continuous_star.measurable.comp measurable_toComplex_cc) measurable_toComplex_cc).comp_snd _
  have hadd12 := integral_add ht1 ht2
  have hadd123 := integral_add (ht1.add ht2) ht3
  have hadd1234 := integral_add ((ht1.add ht2).add ht3) ht4
  simp only [Pi.add_apply] at hadd12 hadd123 hadd1234
  simp_rw [hexp]
  change ∫ s : ℝ × (Fin MV × Fin MH → ℝ × ℝ),
      ((star (c m) * c m' +
          (star (c m) * Complex.exp (Complex.I * (s.1 : ℂ))) * toComplex (s.2 m')) +
        star (toComplex (s.2 m)) * (c m' * Complex.exp (-Complex.I * (s.1 : ℂ)))) +
        star (toComplex (s.2 m)) * toComplex (s.2 m')
      ∂(uniformPhaseMeasure.prod μz) = _
  rw [hadd1234, hadd123, hadd12, integral_const, probReal_univ, one_smul]
  have hi2 : ∫ s : ℝ × (Fin MV × Fin MH → ℝ × ℝ),
      (star (c m) * Complex.exp (Complex.I * (s.1 : ℂ))) * toComplex (s.2 m')
      ∂(uniformPhaseMeasure.prod μz) = 0 := by
    rw [integral_prod_mul (fun ψ : ℝ ↦ star (c m) * Complex.exp (Complex.I * (ψ : ℂ)))
        (fun z : Fin MV × Fin MH → ℝ × ℝ ↦ toComplex (z m')),
      integral_eval_cc (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m'
        (integrable_toComplex_cc βNLoS),
      integral_toComplex_complexGaussian, mul_zero]
  have hi3 : ∫ s : ℝ × (Fin MV × Fin MH → ℝ × ℝ),
      star (toComplex (s.2 m)) * (c m' * Complex.exp (-Complex.I * (s.1 : ℂ)))
      ∂(uniformPhaseMeasure.prod μz) = 0 := by
    have hswap : (fun s : ℝ × (Fin MV × Fin MH → ℝ × ℝ) ↦
        star (toComplex (s.2 m)) * (c m' * Complex.exp (-Complex.I * (s.1 : ℂ)))) =
        fun s ↦ (c m' * Complex.exp (-Complex.I * (s.1 : ℂ))) * star (toComplex (s.2 m)) := by
      ext s; ring
    simp_rw [hswap]
    rw [integral_prod_mul (fun ψ : ℝ ↦ c m' * Complex.exp (-Complex.I * (ψ : ℂ)))
        (fun z : Fin MV × Fin MH → ℝ × ℝ ↦ star (toComplex (z m))),
      integral_eval_cc (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
        (integrable_star_toComplex_cc βNLoS),
      integral_star_toComplex_complexGaussian, mul_zero]
  have hi4 : ∫ s : ℝ × (Fin MV × Fin MH → ℝ × ℝ),
      star (toComplex (s.2 m)) * toComplex (s.2 m') ∂(uniformPhaseMeasure.prod μz) = 0 := by
    rw [integral_snd_cc uniformPhaseMeasure _
        (fun z : Fin MV × Fin MH → ℝ × ℝ ↦ star (toComplex (z m)) * toComplex (z m')),
      integral_eval_pair_mul_cc
        (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) hmm
        (integrable_star_toComplex_cc βNLoS) (integrable_toComplex_cc βNLoS)
        (continuous_star.measurable.comp measurable_toComplex_cc) measurable_toComplex_cc,
      integral_star_toComplex_complexGaussian, zero_mul]
  rw [hi2, hi3, hi4, add_zero, add_zero, add_zero]
  have hξ2 : ξLoS ^ 2 = ξLoS := by rcases hξ with rfl | rfl <;> simp
  have hcoeff : star (c m) * c m' =
      ((ξLoS * βLoS : ℝ) : ℂ) *
        (star (upaResponse MV MH lam dV dH u m) * upaResponse MV MH lam dV dH u m') := by
    simp only [c, star_mul', Complex.star_def, Complex.conj_ofReal]
    calc (ξLoS : ℂ) * (Real.sqrt βLoS : ℂ) *
            (starRingEnd ℂ) (upaResponse MV MH lam dV dH u m) *
          ((ξLoS : ℂ) * (Real.sqrt βLoS : ℂ) * upaResponse MV MH lam dV dH u m')
      _ = (((ξLoS ^ 2 : ℝ) : ℂ) * (((Real.sqrt βLoS) ^ 2 : ℝ) : ℂ)) *
            ((starRingEnd ℂ) (upaResponse MV MH lam dV dH u m) *
              upaResponse MV MH lam dV dH u m') := by
          push_cast; ring
      _ = ((ξLoS * βLoS : ℝ) : ℂ) *
            ((starRingEnd ℂ) (upaResponse MV MH lam dV dH u m) *
              upaResponse MV MH lam dV dH u m') := by
          rw [hξ2, Real.sq_sqrt hβLoS, Complex.ofReal_mul]
  exact hcoeff

private lemma integral_localEntry_mul_star_ne (MV MH : ℕ) (lam dV dH : ℝ)
    {ξLoS βLoS βNLoS : ℝ} (u : EuclideanSpace ℝ (Fin 3))
    (hξ : ξLoS = 0 ∨ ξLoS = 1) (hβLoS : 0 ≤ βLoS)
    {m m' : Fin MV × Fin MH} (hmm : m ≠ m') :
    ∫ s : SubarraySample (Fin MV × Fin MH),
      localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m *
        star (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m')
      ∂subarrayMarginalMeasure (Fin MV × Fin MH) βNLoS =
        ((ξLoS * βLoS : ℝ) : ℂ) *
          (upaResponse MV MH lam dV dH u m * star (upaResponse MV MH lam dV dH u m')) := by
  have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
    (integrable_localEntry_star_mul_ne MV MH lam dV dH u hmm
      (ξLoS := ξLoS) (βLoS := βLoS) (βNLoS := βNLoS))
  dsimp only [ContinuousLinearEquiv.coe_coe] at hconj
  have hstar_eq : (fun s : SubarraySample (Fin MV × Fin MH) ↦
      localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m *
        star (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m')) =
      fun s ↦ Complex.conjCLE
        (star (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m) *
          localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m') := by
    ext s
    simp only [Complex.conjCLE_apply]
    exact ((star_mul' _ _).trans (by rw [star_star, mul_comm])).symm
  rw [hstar_eq, hconj]
  simp only [Complex.conjCLE_apply]
  rw [integral_localEntry_star_mul_ne MV MH lam dV dH u hξ hβLoS hmm]
  simp only [map_mul, Complex.conj_ofReal, Complex.star_def, starRingEnd_self_apply]

private lemma normSq_sum_eq_diag_add_offdiag {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℂ) :
    Complex.normSq (∑ m : ι, g m) =
      ∑ m : ι, (Complex.normSq (g m) +
        ∑ m' ∈ Finset.univ.erase m, (g m * star (g m')).re) := by
  have hre : (∑ m : ι, g m).re ^ 2 =
      ∑ m : ι, ∑ m' : ι, (g m).re * (g m').re := by
    rw [sq, Complex.re_sum, Finset.sum_mul_sum]
  have him : (∑ m : ι, g m).im ^ 2 =
      ∑ m : ι, ∑ m' : ι, (g m).im * (g m').im := by
    rw [sq, Complex.im_sum, Finset.sum_mul_sum]
  rw [Complex.normSq_apply, ← sq, ← sq, hre, him, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
  congr 1
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]

private lemma sum_offdiag_upaResponse_re (MV MH : ℕ) (lam dV dH : ℝ)
    (uk ui : EuclideanSpace ℝ (Fin 3)) :
    (∑ m : Fin MV × Fin MH, ∑ m' ∈ Finset.univ.erase m,
      ((star (upaResponse MV MH lam dV dH uk m) * upaResponse MV MH lam dV dH uk m') *
        (upaResponse MV MH lam dV dH ui m * star (upaResponse MV MH lam dV dH ui m'))).re) =
      spatialCorrFactor MV MH lam dV dH uk ui - ((MV * MH : ℕ) : ℝ) := by
  let g : Fin MV × Fin MH → ℂ := fun m ↦
    star (upaResponse MV MH lam dV dH uk m) * upaResponse MV MH lam dV dH ui m
  have hexp := normSq_sum_eq_diag_add_offdiag g
  rw [normSq_upaResponse_inner_eq_spatialCorrFactor MV MH lam dV dH uk ui,
    Finset.sum_add_distrib] at hexp
  have hdiag : (∑ m : Fin MV × Fin MH, Complex.normSq (g m)) = ((MV * MH : ℕ) : ℝ) := by
    have h1 : ∀ m : Fin MV × Fin MH, Complex.normSq (g m) = 1 := fun m ↦ by
      simp only [g, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj,
        normSq_upaResponse_apply, mul_one]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hoff : ∀ m : Fin MV × Fin MH, ∀ m' ∈ Finset.univ.erase m,
      (g m * star (g m')).re =
        ((star (upaResponse MV MH lam dV dH uk m) * upaResponse MV MH lam dV dH uk m') *
          (upaResponse MV MH lam dV dH ui m * star (upaResponse MV MH lam dV dH ui m'))).re := by
    intro m m' _
    congr 1
    simp only [g, star_mul', star_star]
    ring
  rw [hdiag] at hexp
  have hsum_eq : (∑ m : Fin MV × Fin MH, ∑ m' ∈ Finset.univ.erase m, (g m * star (g m')).re) =
      ∑ m : Fin MV × Fin MH, ∑ m' ∈ Finset.univ.erase m,
        ((star (upaResponse MV MH lam dV dH uk m) * upaResponse MV MH lam dV dH uk m') *
          (upaResponse MV MH lam dV dH ui m * star (upaResponse MV MH lam dV dH ui m'))).re :=
    Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl (hoff m)
  linarith

/-- Second moment of the cross-user subarray channel inner product
$\mathbb{E}\{|\tilde{\bm{h}}_k(\mathbf{r}_{\tilde{n}})^{\sf H}
\tilde{\bm{h}}_i(\mathbf{r}_{\tilde{n}})|^2\} =
\xi_{\mathrm{LoS},k}\xi_{\mathrm{LoS},i}\beta_{\mathrm{LoS},k}\beta_{\mathrm{LoS},i}
[\bm{\bar{\varphi}}_{k,i}]_{\tilde{n}} + M\beta_{\mathrm{NLoS},k}\beta_{\mathrm{NLoS},i} +
M\xi_{\mathrm{LoS},k}\beta_{\mathrm{LoS},k}\beta_{\mathrm{NLoS},i} +
M\xi_{\mathrm{LoS},i}\beta_{\mathrm{NLoS},k}\beta_{\mathrm{LoS},i}$
for $i \neq k$ (`Appendix A`). -/
theorem integral_normSq_subarrayInner_of_ne {K N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    {ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ} (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    {k i : Fin K} (hki : k ≠ i) (n₀ : Fin N₀)
    (hξ : ∀ j m, ξLoS j m = 0 ∨ ξLoS j m = 1)
    (hβLoS : ∀ j m, 0 ≤ βLoS j m)
    (hβNLoS : ∀ j m, 0 ≤ βNLoS j m) :
    ∫ ω, Complex.normSq (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀ ω)
        ∂jointChannelMeasure (Fin MV × Fin MH) βNLoS =
      ξLoS k n₀ * ξLoS i n₀ * βLoS k n₀ * βLoS i n₀ *
        spatialCorrFactor MV MH lam dV dH (u k n₀) (u i n₀) +
      ((MV * MH : ℕ) : ℝ) * βNLoS k n₀ * βNLoS i n₀ +
      ((MV * MH : ℕ) : ℝ) * ξLoS k n₀ * βLoS k n₀ * βNLoS i n₀ +
      ((MV * MH : ℕ) : ℝ) * ξLoS i n₀ * βNLoS k n₀ * βLoS i n₀ := by
  let Xk : SubarraySample (Fin MV × Fin MH) → Fin MV × Fin MH → ℂ :=
    localSubarrayChannel MV MH lam dV dH (ξLoS k n₀) (βLoS k n₀) (u k n₀)
  let Xi : SubarraySample (Fin MV × Fin MH) → Fin MV × Fin MH → ℂ :=
    localSubarrayChannel MV MH lam dV dH (ξLoS i n₀) (βLoS i n₀) (u i n₀)
  let μ : Fin K × Fin N₀ → Measure (SubarraySample (Fin MV × Fin MH)) :=
    fun p ↦ subarrayMarginalMeasure (Fin MV × Fin MH) (βNLoS p.1 p.2)
  have hp_ne : (k, n₀) ≠ (i, n₀) := fun h ↦ hki (Prod.mk.inj h).1
  have hexp : ∀ ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH),
      Complex.normSq (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀ ω) =
        ∑ m : Fin MV × Fin MH,
          (Complex.normSq (Xk (ω (k, n₀)) m) * Complex.normSq (Xi (ω (i, n₀)) m) +
            ∑ m' ∈ Finset.univ.erase m,
              ((star (Xk (ω (k, n₀)) m) * Xk (ω (k, n₀)) m') *
                (Xi (ω (i, n₀)) m * star (Xi (ω (i, n₀)) m'))).re) := by
    intro ω
    have hinner : subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀ ω =
        ∑ m : Fin MV × Fin MH, star (Xk (ω (k, n₀)) m) * Xi (ω (i, n₀)) m := rfl
    rw [hinner, normSq_sum_eq_diag_add_offdiag]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    · simp only [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
    · refine Finset.sum_congr rfl fun m' _ ↦ ?_
      congr 1; simp only [star_mul', star_star]; ring
  have hdiag_int : ∀ m : Fin MV × Fin MH,
      Integrable (fun ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH) ↦
        Complex.normSq (Xk (ω (k, n₀)) m) * Complex.normSq (Xi (ω (i, n₀)) m))
        (Measure.pi μ) := fun m ↦
    integrable_eval_pair_mul_cc μ hp_ne
      (integrable_localEntry_normSq_cc MV MH lam dV dH (βNLoS k n₀) (u k n₀)
        (hξ k n₀) (hβLoS k n₀) m)
      (integrable_localEntry_normSq_cc MV MH lam dV dH (βNLoS i n₀) (u i n₀)
        (hξ i n₀) (hβLoS i n₀) m)
      (Complex.continuous_normSq.measurable.comp
        (measurable_localEntry_cc MV MH lam dV dH _ _ _ m))
      (Complex.continuous_normSq.measurable.comp
        (measurable_localEntry_cc MV MH lam dV dH _ _ _ m))
  have hoff_int : ∀ m : Fin MV × Fin MH, ∀ m' ∈ Finset.univ.erase m,
      Integrable (fun ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH) ↦
        ((star (Xk (ω (k, n₀)) m) * Xk (ω (k, n₀)) m') *
          (Xi (ω (i, n₀)) m * star (Xi (ω (i, n₀)) m'))).re)
        (Measure.pi μ) := by
    intro m m' _
    have hprod : Integrable (fun ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH) ↦
        (star (Xk (ω (k, n₀)) m) * Xk (ω (k, n₀)) m') *
          (Xi (ω (i, n₀)) m * star (Xi (ω (i, n₀)) m'))) (Measure.pi μ) :=
    integrable_eval_pair_mul_cc μ hp_ne
      (integrable_localEntry_star_mul_ne MV MH lam dV dH (u k n₀) (Finset.ne_of_mem_erase ‹_›).symm)
      (by
        have hconj_int : Integrable (fun s : SubarraySample (Fin MV × Fin MH) ↦
            Complex.conjCLE (star (Xi s m) * Xi s m')) (μ (i, n₀)) :=
          Complex.conjCLE.toContinuousLinearMap.integrable_comp
            (integrable_localEntry_star_mul_ne MV MH lam dV dH (u i n₀)
              (Finset.ne_of_mem_erase ‹_›).symm)
        exact hconj_int.congr (Filter.Eventually.of_forall fun s ↦ by
          simp only [Complex.conjCLE_apply, Pi.mul_apply, Function.comp_apply]
          exact (star_mul' _ _).trans (by rw [star_star, mul_comm])))
      ((continuous_star.measurable.comp
        (measurable_localEntry_cc MV MH lam dV dH _ _ _ m)).mul
        (measurable_localEntry_cc MV MH lam dV dH _ _ _ m'))
      ((measurable_localEntry_cc MV MH lam dV dH _ _ _ m).mul
        (continuous_star.measurable.comp
          (measurable_localEntry_cc MV MH lam dV dH _ _ _ m')))
    exact Complex.reCLM.integrable_comp hprod
  have hterm_int : ∀ m : Fin MV × Fin MH,
      Integrable (fun ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH) ↦
        Complex.normSq (Xk (ω (k, n₀)) m) * Complex.normSq (Xi (ω (i, n₀)) m) +
          ∑ m' ∈ Finset.univ.erase m,
            ((star (Xk (ω (k, n₀)) m) * Xk (ω (k, n₀)) m') *
              (Xi (ω (i, n₀)) m * star (Xi (ω (i, n₀)) m'))).re) (Measure.pi μ) := fun m ↦
    (hdiag_int m).add (integrable_sum_cc (Finset.univ.erase m) (hoff_int m))
  simp_rw [hexp]
  change ∫ ω, (∑ m : Fin MV × Fin MH,
      (Complex.normSq (Xk (ω (k, n₀)) m) * Complex.normSq (Xi (ω (i, n₀)) m) +
        ∑ m' ∈ Finset.univ.erase m,
          ((star (Xk (ω (k, n₀)) m) * Xk (ω (k, n₀)) m') *
            (Xi (ω (i, n₀)) m * star (Xi (ω (i, n₀)) m'))).re)) ∂Measure.pi μ = _
  rw [integral_sum_cc (μ := Measure.pi μ) Finset.univ fun m _ ↦ hterm_int m]
  have hterm : ∀ m : Fin MV × Fin MH,
      ∫ ω, (Complex.normSq (Xk (ω (k, n₀)) m) * Complex.normSq (Xi (ω (i, n₀)) m) +
        ∑ m' ∈ Finset.univ.erase m,
          ((star (Xk (ω (k, n₀)) m) * Xk (ω (k, n₀)) m') *
            (Xi (ω (i, n₀)) m * star (Xi (ω (i, n₀)) m'))).re) ∂Measure.pi μ =
        totalPathGain (ξLoS k n₀) (βLoS k n₀) (βNLoS k n₀) *
          totalPathGain (ξLoS i n₀) (βLoS i n₀) (βNLoS i n₀) +
        ξLoS k n₀ * ξLoS i n₀ * βLoS k n₀ * βLoS i n₀ *
          ∑ m' ∈ Finset.univ.erase m,
            ((star (upaResponse MV MH lam dV dH (u k n₀) m) *
                upaResponse MV MH lam dV dH (u k n₀) m') *
              (upaResponse MV MH lam dV dH (u i n₀) m *
                star (upaResponse MV MH lam dV dH (u i n₀) m'))).re := by
    intro m
    rw [integral_add (hdiag_int m) (integrable_sum_cc (Finset.univ.erase m) (hoff_int m)),
      integral_eval_pair_mul_cc μ hp_ne
        (integrable_localEntry_normSq_cc MV MH lam dV dH (βNLoS k n₀) (u k n₀)
          (hξ k n₀) (hβLoS k n₀) m)
        (integrable_localEntry_normSq_cc MV MH lam dV dH (βNLoS i n₀) (u i n₀)
          (hξ i n₀) (hβLoS i n₀) m)
        (Complex.continuous_normSq.measurable.comp
          (measurable_localEntry_cc MV MH lam dV dH _ _ _ m))
        (Complex.continuous_normSq.measurable.comp
          (measurable_localEntry_cc MV MH lam dV dH _ _ _ m)),
      integral_localEntry_normSq_cc MV MH lam dV dH (u k n₀) (hξ k n₀) (hβLoS k n₀) (hβNLoS k n₀) m,
      integral_localEntry_normSq_cc MV MH lam dV dH (u i n₀) (hξ i n₀) (hβLoS i n₀) (hβNLoS i n₀) m,
      integral_sum_cc (Finset.univ.erase m) (hoff_int m)]
    congr 1
    have hoff_m : ∀ m' ∈ Finset.univ.erase m,
        ∫ ω, ((star (Xk (ω (k, n₀)) m) * Xk (ω (k, n₀)) m') *
          (Xi (ω (i, n₀)) m * star (Xi (ω (i, n₀)) m'))).re ∂Measure.pi μ =
          ξLoS k n₀ * ξLoS i n₀ * βLoS k n₀ * βLoS i n₀ *
            ((star (upaResponse MV MH lam dV dH (u k n₀) m) *
                upaResponse MV MH lam dV dH (u k n₀) m') *
              (upaResponse MV MH lam dV dH (u i n₀) m *
                star (upaResponse MV MH lam dV dH (u i n₀) m'))).re := by
      intro m' hm'
      have hconj_xi : Integrable (fun s : SubarraySample (Fin MV × Fin MH) ↦
          Xi s m * star (Xi s m')) (μ (i, n₀)) := by
        have hconj_int : Integrable (fun s : SubarraySample (Fin MV × Fin MH) ↦
            Complex.conjCLE (star (Xi s m) * Xi s m')) (μ (i, n₀)) :=
          Complex.conjCLE.toContinuousLinearMap.integrable_comp
            (integrable_localEntry_star_mul_ne MV MH lam dV dH (u i n₀)
              (Finset.ne_of_mem_erase hm').symm)
        exact hconj_int.congr (Filter.Eventually.of_forall fun s ↦ by
          simp only [Complex.conjCLE_apply]
          exact (star_mul' _ _).trans (by rw [star_star, mul_comm]))
      have hprod : Integrable (fun ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH) ↦
          (star (Xk (ω (k, n₀)) m) * Xk (ω (k, n₀)) m') *
            (Xi (ω (i, n₀)) m * star (Xi (ω (i, n₀)) m'))) (Measure.pi μ) :=
        integrable_eval_pair_mul_cc μ hp_ne
          (integrable_localEntry_star_mul_ne MV MH lam dV dH (u k n₀)
            (Finset.ne_of_mem_erase hm').symm)
          hconj_xi
          ((continuous_star.measurable.comp
            (measurable_localEntry_cc MV MH lam dV dH _ _ _ m)).mul
            (measurable_localEntry_cc MV MH lam dV dH _ _ _ m'))
          ((measurable_localEntry_cc MV MH lam dV dH _ _ _ m).mul
            (continuous_star.measurable.comp
              (measurable_localEntry_cc MV MH lam dV dH _ _ _ m')))
      have hre := Complex.reCLM.integral_comp_comm hprod
      simp only [Complex.reCLM_apply] at hre
      rw [hre, integral_eval_pair_mul_cc μ hp_ne
          (integrable_localEntry_star_mul_ne MV MH lam dV dH (u k n₀)
            (Finset.ne_of_mem_erase hm').symm)
          hconj_xi
          ((continuous_star.measurable.comp
            (measurable_localEntry_cc MV MH lam dV dH _ _ _ m)).mul
            (measurable_localEntry_cc MV MH lam dV dH _ _ _ m'))
          ((measurable_localEntry_cc MV MH lam dV dH _ _ _ m).mul
            (continuous_star.measurable.comp
              (measurable_localEntry_cc MV MH lam dV dH _ _ _ m'))),
        integral_localEntry_star_mul_ne MV MH lam dV dH (u k n₀) (hξ k n₀) (hβLoS k n₀)
          (Finset.ne_of_mem_erase hm').symm,
        integral_localEntry_mul_star_ne MV MH lam dV dH (u i n₀) (hξ i n₀) (hβLoS i n₀)
          (Finset.ne_of_mem_erase hm').symm]
      have hmul_c :
          (((ξLoS k n₀ * βLoS k n₀ : ℝ) : ℂ) *
              (star (upaResponse MV MH lam dV dH (u k n₀) m) *
                upaResponse MV MH lam dV dH (u k n₀) m')) *
            (((ξLoS i n₀ * βLoS i n₀ : ℝ) : ℂ) *
              (upaResponse MV MH lam dV dH (u i n₀) m *
                star (upaResponse MV MH lam dV dH (u i n₀) m'))) =
          ((ξLoS k n₀ * ξLoS i n₀ * βLoS k n₀ * βLoS i n₀ : ℝ) : ℂ) *
            ((star (upaResponse MV MH lam dV dH (u k n₀) m) *
                upaResponse MV MH lam dV dH (u k n₀) m') *
              (upaResponse MV MH lam dV dH (u i n₀) m *
                star (upaResponse MV MH lam dV dH (u i n₀) m'))) := by
        push_cast; ring
      rw [hmul_c, Complex.re_ofReal_mul]
    rw [Finset.sum_congr rfl hoff_m, ← Finset.mul_sum]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_offdiag_upaResponse_re MV MH lam dV dH (u k n₀) (u i n₀)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, totalPathGain_def]
  ring

private lemma measurable_subarrayInnerRV {K N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (ξLoS βLoS : Fin K → Fin N₀ → ℝ) (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    (k i : Fin K) (n₀ : Fin N₀) :
    Measurable (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀) := by
  refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
  have hk : Measurable fun ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH) ↦
      star (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω n₀ m) :=
    continuous_star.measurable.comp
      ((measurable_localEntry_cc MV MH lam dV dH _ _ _ m).comp (measurable_pi_apply (k, n₀)))
  have hi : Measurable fun ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH) ↦
      virtualChannelRV MV MH lam dV dH ξLoS βLoS u i ω n₀ m :=
    (measurable_localEntry_cc MV MH lam dV dH _ _ _ m).comp (measurable_pi_apply (i, n₀))
  exact hk.mul hi

private lemma integrable_subarrayInnerRV_of_ne {K N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ) (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    {k i : Fin K} (hki : k ≠ i) (n₀ : Fin N₀) :
    Integrable (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀)
      (jointChannelMeasure (Fin MV × Fin MH) βNLoS) := by
  let μ : Fin K × Fin N₀ → Measure (SubarraySample (Fin MV × Fin MH)) :=
    fun p ↦ subarrayMarginalMeasure (Fin MV × Fin MH) (βNLoS p.1 p.2)
  have hp_ne : (k, n₀) ≠ (i, n₀) := fun h ↦ hki (Prod.mk.inj h).1
  rw [jointChannelMeasure_def]
  refine integrable_sum_cc Finset.univ fun m _ ↦ ?_
  exact integrable_eval_pair_mul_cc μ hp_ne
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (integrable_localEntry_cc MV MH lam dV dH _ _ _ _ m))
    (integrable_localEntry_cc MV MH lam dV dH _ _ _ _ m)
    (continuous_star.measurable.comp (measurable_localEntry_cc MV MH lam dV dH _ _ _ m))
    (measurable_localEntry_cc MV MH lam dV dH _ _ _ m)

private lemma integral_subarrayInnerRV_of_ne {K N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ) (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    {k i : Fin K} (hki : k ≠ i) (n₀ : Fin N₀) :
    ∫ ω, subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀ ω
      ∂jointChannelMeasure (Fin MV × Fin MH) βNLoS = 0 := by
  let μ : Fin K × Fin N₀ → Measure (SubarraySample (Fin MV × Fin MH)) :=
    fun p ↦ subarrayMarginalMeasure (Fin MV × Fin MH) (βNLoS p.1 p.2)
  have hp_ne : (k, n₀) ≠ (i, n₀) := fun h ↦ hki (Prod.mk.inj h).1
  have hstar_int : ∀ m : Fin MV × Fin MH,
      Integrable (fun s : SubarraySample (Fin MV × Fin MH) ↦
        star (localSubarrayChannel MV MH lam dV dH (ξLoS k n₀) (βLoS k n₀) (u k n₀) s m))
        (μ (k, n₀)) := fun m ↦
    Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (integrable_localEntry_cc MV MH lam dV dH _ _ _ _ m)
  change ∫ ω, (∑ m : Fin MV × Fin MH,
    star (localSubarrayChannel MV MH lam dV dH (ξLoS k n₀) (βLoS k n₀) (u k n₀) (ω (k, n₀)) m) *
      localSubarrayChannel MV MH lam dV dH (ξLoS i n₀) (βLoS i n₀) (u i n₀) (ω (i, n₀)) m)
    ∂Measure.pi μ = 0
  rw [integral_sum_cc (μ := Measure.pi μ) Finset.univ
    (f := fun m ω ↦
      star (localSubarrayChannel MV MH lam dV dH (ξLoS k n₀) (βLoS k n₀) (u k n₀) (ω (k, n₀)) m) *
        localSubarrayChannel MV MH lam dV dH (ξLoS i n₀) (βLoS i n₀) (u i n₀) (ω (i, n₀)) m)
    fun m _ ↦ integrable_eval_pair_mul_cc μ hp_ne (hstar_int m)
      (integrable_localEntry_cc MV MH lam dV dH _ _ _ _ m)
      (continuous_star.measurable.comp (measurable_localEntry_cc MV MH lam dV dH _ _ _ m))
      (measurable_localEntry_cc MV MH lam dV dH _ _ _ m)]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [integral_eval_pair_mul_cc μ hp_ne (hstar_int m)
      (integrable_localEntry_cc MV MH lam dV dH _ _ _ _ m)
      (continuous_star.measurable.comp (measurable_localEntry_cc MV MH lam dV dH _ _ _ m))
      (measurable_localEntry_cc MV MH lam dV dH _ _ _ m),
    integral_star_localEntry_eq_zero, zero_mul]

private lemma indepFun_subarrayInnerRV_of_ne {K N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ) (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    (k i : Fin K) {n₀ n₀' : Fin N₀} (hn : n₀ ≠ n₀') :
    IndepFun (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀)
      (fun ω ↦ star (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀' ω))
      (jointChannelMeasure (Fin MV × Fin MH) βNLoS) := by
  let μ : Fin K × Fin N₀ → Measure (SubarraySample (Fin MV × Fin MH)) :=
    fun p ↦ subarrayMarginalMeasure (Fin MV × Fin MH) (βNLoS p.1 p.2)
  let S : Finset (Fin K × Fin N₀) := {(k, n₀), (i, n₀)}
  let T : Finset (Fin K × Fin N₀) := {(k, n₀'), (i, n₀')}
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro p hpS hpT
    simp only [S, T, Finset.mem_insert, Finset.mem_singleton] at hpS hpT
    rcases hpS with rfl | rfl <;> rcases hpT with h | h <;> exact hn (Prod.mk.inj h).2
  have hind_set :
      IndepFun (fun ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH) ↦ fun p : S ↦ ω p.1)
        (fun ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH) ↦ fun p : T ↦ ω p.1)
        (Measure.pi μ) :=
    (iIndepFun_pi (μ := μ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).indepFun_finset
      S T hST fun _ ↦ measurable_pi_apply _
  let gk : S := ⟨(k, n₀), Finset.mem_insert_self _ _⟩
  let gi : S := ⟨(i, n₀), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  let fS : (S → SubarraySample (Fin MV × Fin MH)) → ℂ := fun y ↦
    ∑ m : Fin MV × Fin MH,
      star (localSubarrayChannel MV MH lam dV dH (ξLoS k n₀) (βLoS k n₀) (u k n₀) (y gk) m) *
        localSubarrayChannel MV MH lam dV dH (ξLoS i n₀) (βLoS i n₀) (u i n₀) (y gi) m
  let gk' : T := ⟨(k, n₀'), Finset.mem_insert_self _ _⟩
  let gi' : T := ⟨(i, n₀'), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  let fT : (T → SubarraySample (Fin MV × Fin MH)) → ℂ := fun y ↦
    star (∑ m : Fin MV × Fin MH,
      star (localSubarrayChannel MV MH lam dV dH (ξLoS k n₀') (βLoS k n₀') (u k n₀') (y gk') m) *
        localSubarrayChannel MV MH lam dV dH (ξLoS i n₀') (βLoS i n₀') (u i n₀') (y gi') m)
  have hfS_meas : Measurable fS :=
    Finset.measurable_sum Finset.univ fun m _ ↦
      (continuous_star.measurable.comp
        ((measurable_localEntry_cc MV MH lam dV dH _ _ _ m).comp (measurable_pi_apply gk))).mul
        ((measurable_localEntry_cc MV MH lam dV dH _ _ _ m).comp (measurable_pi_apply gi))
  have hfT_meas : Measurable fT :=
    continuous_star.measurable.comp
      (Finset.measurable_sum Finset.univ fun m _ ↦
        (continuous_star.measurable.comp
          ((measurable_localEntry_cc MV MH lam dV dH _ _ _ m).comp (measurable_pi_apply gk'))).mul
          ((measurable_localEntry_cc MV MH lam dV dH _ _ _ m).comp (measurable_pi_apply gi')))
  rw [jointChannelMeasure_def]
  exact hind_set.comp hfS_meas hfT_meas

private lemma integrable_normSq_subarrayInnerRV {K N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ) (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    {k i : Fin K} (hki : k ≠ i) (n₀ : Fin N₀)
    (hξk : ξLoS k n₀ = 0 ∨ ξLoS k n₀ = 1) (hξi : ξLoS i n₀ = 0 ∨ ξLoS i n₀ = 1)
    (hβLoSk : 0 ≤ βLoS k n₀) (hβLoSi : 0 ≤ βLoS i n₀) :
    Integrable (fun ω ↦ Complex.normSq (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀ ω))
      (jointChannelMeasure (Fin MV × Fin MH) βNLoS) := by
  let Xk : SubarraySample (Fin MV × Fin MH) → Fin MV × Fin MH → ℂ :=
    localSubarrayChannel MV MH lam dV dH (ξLoS k n₀) (βLoS k n₀) (u k n₀)
  let Xi : SubarraySample (Fin MV × Fin MH) → Fin MV × Fin MH → ℂ :=
    localSubarrayChannel MV MH lam dV dH (ξLoS i n₀) (βLoS i n₀) (u i n₀)
  let μ : Fin K × Fin N₀ → Measure (SubarraySample (Fin MV × Fin MH)) :=
    fun p ↦ subarrayMarginalMeasure (Fin MV × Fin MH) (βNLoS p.1 p.2)
  have hp_ne : (k, n₀) ≠ (i, n₀) := fun h ↦ hki (Prod.mk.inj h).1
  have hexp : ∀ ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH),
      Complex.normSq (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀ ω) =
        ∑ m : Fin MV × Fin MH,
          (Complex.normSq (Xk (ω (k, n₀)) m) * Complex.normSq (Xi (ω (i, n₀)) m) +
            ∑ m' ∈ Finset.univ.erase m,
              ((star (Xk (ω (k, n₀)) m) * Xk (ω (k, n₀)) m') *
                (Xi (ω (i, n₀)) m * star (Xi (ω (i, n₀)) m'))).re) := by
    intro ω
    have hinner : subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀ ω =
        ∑ m : Fin MV × Fin MH, star (Xk (ω (k, n₀)) m) * Xi (ω (i, n₀)) m := rfl
    rw [hinner, normSq_sum_eq_diag_add_offdiag]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    · simp only [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
    · refine Finset.sum_congr rfl fun m' _ ↦ ?_
      congr 1; simp only [star_mul', star_star]; ring
  simp_rw [hexp, jointChannelMeasure_def]
  refine integrable_sum_cc Finset.univ fun m _ ↦ ?_
  refine (integrable_eval_pair_mul_cc μ hp_ne
    (integrable_localEntry_normSq_cc MV MH lam dV dH (βNLoS k n₀) (u k n₀) hξk hβLoSk m)
    (integrable_localEntry_normSq_cc MV MH lam dV dH (βNLoS i n₀) (u i n₀) hξi hβLoSi m)
    (Complex.continuous_normSq.measurable.comp
      (measurable_localEntry_cc MV MH lam dV dH _ _ _ m))
    (Complex.continuous_normSq.measurable.comp
      (measurable_localEntry_cc MV MH lam dV dH _ _ _ m))).add ?_
  refine integrable_sum_cc (Finset.univ.erase m) fun m' hm' ↦ ?_
  have hprod : Integrable (fun ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH) ↦
      (star (Xk (ω (k, n₀)) m) * Xk (ω (k, n₀)) m') *
        (Xi (ω (i, n₀)) m * star (Xi (ω (i, n₀)) m'))) (Measure.pi μ) :=
    integrable_eval_pair_mul_cc μ hp_ne
      (integrable_localEntry_star_mul_ne MV MH lam dV dH (u k n₀) (Finset.ne_of_mem_erase hm').symm)
      (by
        have hconj_int : Integrable (fun s : SubarraySample (Fin MV × Fin MH) ↦
            Complex.conjCLE (star (Xi s m) * Xi s m')) (μ (i, n₀)) :=
          Complex.conjCLE.toContinuousLinearMap.integrable_comp
            (integrable_localEntry_star_mul_ne MV MH lam dV dH (u i n₀)
              (Finset.ne_of_mem_erase hm').symm)
        exact hconj_int.congr (Filter.Eventually.of_forall fun s ↦ by
          simp only [Complex.conjCLE_apply, Pi.mul_apply, Function.comp_apply]
          exact (star_mul' _ _).trans (by rw [star_star, mul_comm])))
      ((continuous_star.measurable.comp
        (measurable_localEntry_cc MV MH lam dV dH _ _ _ m)).mul
        (measurable_localEntry_cc MV MH lam dV dH _ _ _ m'))
      ((measurable_localEntry_cc MV MH lam dV dH _ _ _ m).mul
        (continuous_star.measurable.comp
          (measurable_localEntry_cc MV MH lam dV dH _ _ _ m')))
  exact Complex.reCLM.integrable_comp hprod

private lemma crossTerm_eq_beta_mul_auxG_add_auxQ (M : ℕ)
    {ξk ξi βLoSk βLoSi βNLoSk βNLoSi φ : ℝ}
    (hξk : ξk = 0 ∨ ξk = 1) (hξi : ξi = 0 ∨ ξi = 1)
    (hβLoSk : 0 ≤ βLoSk) (hβLoSi : 0 ≤ βLoSi)
    (hβNLoSk : 0 < βNLoSk) (hβNLoSi : 0 < βNLoSi) :
    ξk * ξi * βLoSk * βLoSi * φ +
      (M : ℝ) * βNLoSk * βNLoSi +
      (M : ℝ) * ξk * βLoSk * βNLoSi +
      (M : ℝ) * ξi * βNLoSk * βLoSi =
      totalPathGain ξk βLoSk βNLoSk * totalPathGain ξi βLoSi βNLoSi *
        (φ * auxG (ricianRatio βLoSk βNLoSk) (ricianRatio βLoSi βNLoSi) ξk ξi +
          auxQ M (ricianRatio βLoSk βNLoSk) (ricianRatio βLoSi βNLoSi) ξk ξi) := by
  have hnek : βNLoSk ≠ 0 := ne_of_gt hβNLoSk
  have hnei : βNLoSi ≠ 0 := ne_of_gt hβNLoSi
  have hposk : 0 < ξk * βLoSk + βNLoSk := by rcases hξk with rfl | rfl <;> linarith
  have hposi : 0 < ξi * βLoSi + βNLoSi := by rcases hξi with rfl | rfl <;> linarith
  have hdenk : (βLoSk / βNLoSk) * ξk + 1 ≠ 0 := by
    have hrw : (βLoSk / βNLoSk) * ξk + 1 = (ξk * βLoSk + βNLoSk) / βNLoSk := by field_simp
    rw [hrw]; exact div_ne_zero (ne_of_gt hposk) hnek
  have hdeni : (βLoSi / βNLoSi) * ξi + 1 ≠ 0 := by
    have hrw : (βLoSi / βNLoSi) * ξi + 1 = (ξi * βLoSi + βNLoSi) / βNLoSi := by field_simp
    rw [hrw]; exact div_ne_zero (ne_of_gt hposi) hnei
  rw [totalPathGain_def, totalPathGain_def, auxG_def, auxQ_def, ricianRatio_def, ricianRatio_def]
  field_simp; ring

private lemma normSq_selectedChannelInnerRV_eq_of_ne {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    {Φ : Matrix (Fin N) (Fin N₀) ℝ} (hΦ : IsPlacementMatrix Φ)
    (ξLoS βLoS : Fin K → Fin N₀ → ℝ) (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    (k i : Fin K) (ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH)) :
    Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k i ω) =
      ∑ n₀ : Fin N₀,
        (selectionVec Φ n₀ *
            Complex.normSq (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀ ω) +
          ∑ n₀' ∈ Finset.univ.erase n₀,
            selectionVec Φ n₀ * selectionVec Φ n₀' *
              (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀ ω *
                star (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀' ω)).re) := by
  have hinner := selectedChannel_inner_eq_weighted_sum hΦ
    (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω)
    (virtualChannelRV MV MH lam dV dH ξLoS βLoS u i ω)
  have hval : selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k i ω =
      ∑ n₀ : Fin N₀,
        (selectionVec Φ n₀ : ℂ) * subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀ ω := by
    change ∑ n : Fin N, ∑ m : Fin MV × Fin MH,
      star (selectedChannel Φ (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω) n m) *
        selectedChannel Φ (virtualChannelRV MV MH lam dV dH ξLoS βLoS u i ω) n m = _
    exact hinner
  rw [hval, normSq_sum_eq_diag_add_offdiag]
  refine Finset.sum_congr rfl fun n₀ _ ↦ ?_
  congr 1
  · rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq, selectionVec_sq hΦ n₀]
  · refine Finset.sum_congr rfl fun n₀' _ ↦ ?_
    have hmul_c :
        (((selectionVec Φ n₀ : ℂ) * subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀ ω) *
          star ((selectionVec Φ n₀' : ℂ) *
            subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀' ω)) =
        ((selectionVec Φ n₀ * selectionVec Φ n₀' : ℝ) : ℂ) *
          (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀ ω *
            star (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀' ω)) := by
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    rw [hmul_c, Complex.re_ofReal_mul]

private lemma integrable_offdiag_selectedChannelInnerRV {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (Φ : Matrix (Fin N) (Fin N₀) ℝ)
    {ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ} (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    {k i : Fin K} (hki : k ≠ i) (n₀ : Fin N₀) {n₀' : Fin N₀}
    (hn₀' : n₀' ∈ Finset.univ.erase n₀) :
    Integrable (fun ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH) ↦
      selectionVec Φ n₀ * selectionVec Φ n₀' *
        (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀ ω *
          star (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀' ω)).re)
      (jointChannelMeasure (Fin MV × Fin MH) βNLoS) := by
  have hind := indepFun_subarrayInnerRV_of_ne MV MH lam dV dH ξLoS βLoS βNLoS u k i
    (Finset.ne_of_mem_erase hn₀').symm
  have hprod : Integrable (fun ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH) ↦
      subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀ ω *
        star (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀' ω))
      (jointChannelMeasure (Fin MV × Fin MH) βNLoS) :=
    hind.integrable_mul
      (integrable_subarrayInnerRV_of_ne MV MH lam dV dH ξLoS βLoS βNLoS u hki n₀)
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp
        (integrable_subarrayInnerRV_of_ne MV MH lam dV dH ξLoS βLoS βNLoS u hki n₀'))
  exact (Complex.reCLM.integrable_comp hprod).const_mul _

/-- Integrability of $|\bm{\bar{h}}_k^{\sf H}(\bm{\Phi}^{\sf H}\bm{\Phi} \otimes \mathbf{I}_M)
\bm{\bar{h}}_i|^2$ under `jointChannelMeasure` for $k \ne i$. -/
theorem integrable_normSq_selectedChannelInnerRV_of_ne {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    {Φ : Matrix (Fin N) (Fin N₀) ℝ} (hΦ : IsPlacementMatrix Φ)
    {ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ} (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    {k i : Fin K} (hki : k ≠ i)
    (hξ : ∀ j n₀, ξLoS j n₀ = 0 ∨ ξLoS j n₀ = 1)
    (hβLoS : ∀ j n₀, 0 ≤ βLoS j n₀) :
    Integrable (fun ω ↦ Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k i ω))
      (jointChannelMeasure (Fin MV × Fin MH) βNLoS) := by
  simp_rw [normSq_selectedChannelInnerRV_eq_of_ne MV MH lam dV dH hΦ ξLoS βLoS u k i]
  exact integrable_sum_cc Finset.univ fun n₀ _ ↦
    ((integrable_normSq_subarrayInnerRV MV MH lam dV dH ξLoS βLoS βNLoS u hki n₀
      (hξ k n₀) (hξ i n₀) (hβLoS k n₀) (hβLoS i n₀)).const_mul _).add
      (integrable_sum_cc (Finset.univ.erase n₀)
        fun _ hn₀' ↦ integrable_offdiag_selectedChannelInnerRV MV MH lam dV dH Φ u hki n₀ hn₀')

/-- Second moment of the cross-user active stacked channel inner product
$\mathbb{E}\{|\bm{\bar{h}}_k^{\sf H}(\bm{\Phi}^{\sf H}\bm{\Phi} \otimes \mathbf{I}_M)
\bm{\bar{h}}_i|^2\} = \bm{1}_N^{\sf T}\bm{\Phi}(\bm{\bar{\beta}}_k \circ \bm{\bar{\beta}}_i
\circ (\bm{\bar{\varphi}}_{k,i} \circ \bm{\bar{g}}_{k,i} + \bm{\bar{q}}_{k,i}))$
for $i \neq k$ (`Appendix A`). -/
theorem integral_normSq_selectedChannelInner_of_ne {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    {Φ : Matrix (Fin N) (Fin N₀) ℝ} (hΦ : IsPlacementMatrix Φ)
    {ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ} (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    {k i : Fin K} (hki : k ≠ i)
    (hξ : ∀ j n₀, ξLoS j n₀ = 0 ∨ ξLoS j n₀ = 1)
    (hβLoS : ∀ j n₀, 0 ≤ βLoS j n₀)
    (hβNLoS : ∀ j n₀, 0 < βNLoS j n₀) :
    ∫ ω, Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k i ω)
        ∂jointChannelMeasure (Fin MV × Fin MH) βNLoS =
      ∑ n₀ : Fin N₀, selectionVec Φ n₀ *
        (totalPathGain (ξLoS k n₀) (βLoS k n₀) (βNLoS k n₀) *
          totalPathGain (ξLoS i n₀) (βLoS i n₀) (βNLoS i n₀) *
          (spatialCorrFactor MV MH lam dV dH (u k n₀) (u i n₀) *
              auxG (ricianRatio (βLoS k n₀) (βNLoS k n₀))
                (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS k n₀) (ξLoS i n₀) +
            auxQ (MV * MH) (ricianRatio (βLoS k n₀) (βNLoS k n₀))
              (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS k n₀) (ξLoS i n₀))) := by
  let μ : Measure (ChannelSampleOmega K N₀ (Fin MV × Fin MH)) :=
    jointChannelMeasure (Fin MV × Fin MH) βNLoS
  have hterm_int : ∀ n₀ : Fin N₀,
      Integrable (fun ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH) ↦
        selectionVec Φ n₀ *
            Complex.normSq (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀ ω) +
          ∑ n₀' ∈ Finset.univ.erase n₀,
            selectionVec Φ n₀ * selectionVec Φ n₀' *
              (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀ ω *
                star (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀' ω)).re) μ := fun n₀ ↦
    ((integrable_normSq_subarrayInnerRV MV MH lam dV dH ξLoS βLoS βNLoS u hki n₀
      (hξ k n₀) (hξ i n₀) (hβLoS k n₀) (hβLoS i n₀)).const_mul _).add
      (integrable_sum_cc (Finset.univ.erase n₀)
        fun _ hn₀' ↦ integrable_offdiag_selectedChannelInnerRV MV MH lam dV dH Φ u hki n₀ hn₀')
  simp_rw [normSq_selectedChannelInnerRV_eq_of_ne MV MH lam dV dH hΦ ξLoS βLoS u k i]
  change ∫ ω, (∑ n₀ : Fin N₀,
      (selectionVec Φ n₀ *
          Complex.normSq (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀ ω) +
        ∑ n₀' ∈ Finset.univ.erase n₀,
          selectionVec Φ n₀ * selectionVec Φ n₀' *
            (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀ ω *
              star (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀' ω)).re)) ∂μ = _
  rw [integral_sum_cc (μ := μ) Finset.univ fun n₀ _ ↦ hterm_int n₀]
  refine Finset.sum_congr rfl fun n₀ _ ↦ ?_
  rw [integral_add
      ((integrable_normSq_subarrayInnerRV MV MH lam dV dH ξLoS βLoS βNLoS u hki n₀
        (hξ k n₀) (hξ i n₀) (hβLoS k n₀) (hβLoS i n₀)).const_mul _)
      (integrable_sum_cc (Finset.univ.erase n₀)
        fun _ hn₀' ↦ integrable_offdiag_selectedChannelInnerRV MV MH lam dV dH Φ u hki n₀ hn₀'),
    integral_const_mul,
    integral_normSq_subarrayInner_of_ne MV MH lam dV dH u hki n₀ hξ hβLoS
      (fun j m ↦ le_of_lt (hβNLoS j m)),
    integral_sum_cc (Finset.univ.erase n₀)
      fun _ hn₀' ↦ integrable_offdiag_selectedChannelInnerRV MV MH lam dV dH Φ u hki n₀ hn₀']
  have hoff_zero : ∀ n₀' ∈ Finset.univ.erase n₀,
      ∫ ω, selectionVec Φ n₀ * selectionVec Φ n₀' *
        (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀ ω *
          star (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀' ω)).re ∂μ = 0 := by
    intro n₀' hn₀'
    have hind := indepFun_subarrayInnerRV_of_ne MV MH lam dV dH ξLoS βLoS βNLoS u k i
      (Finset.ne_of_mem_erase hn₀').symm
    have hprod : Integrable (fun ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH) ↦
        subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀ ω *
          star (subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀' ω)) μ :=
      hind.integrable_mul
        (integrable_subarrayInnerRV_of_ne MV MH lam dV dH ξLoS βLoS βNLoS u hki n₀)
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp
          (integrable_subarrayInnerRV_of_ne MV MH lam dV dH ξLoS βLoS βNLoS u hki n₀'))
    rw [integral_const_mul]
    have hre := Complex.reCLM.integral_comp_comm hprod
    simp only [Complex.reCLM_apply] at hre
    rw [hre, hind.integral_fun_mul_eq_mul_integral
        (measurable_subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀).aestronglyMeasurable
        (continuous_star.measurable.comp
          (measurable_subarrayInnerRV MV MH lam dV dH ξLoS βLoS u k i n₀')).aestronglyMeasurable,
      integral_subarrayInnerRV_of_ne MV MH lam dV dH ξLoS βLoS βNLoS u hki n₀,
      zero_mul, Complex.zero_re, mul_zero]
  rw [Finset.sum_eq_zero hoff_zero, add_zero,
    crossTerm_eq_beta_mul_auxG_add_auxQ (MV * MH) (hξ k n₀) (hξ i n₀)
      (hβLoS k n₀) (hβLoS i n₀) (hβNLoS k n₀) (hβNLoS i n₀)]

end CrossChannelMoments

end Papers.arxiv_2506_02735

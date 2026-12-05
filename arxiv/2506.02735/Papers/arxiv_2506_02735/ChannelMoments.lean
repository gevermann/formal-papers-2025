module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Fu, Lipeng Zhu, and Rui Zhang, "Extremely Large-Scale Movable Antenna-Enabled Multiuser
Communications: Modeling and Optimization", arXiv:2506.02735 (v1, 2025-06-03),
https://arxiv.org/abs/2506.02735v1. Original paper copyright (c) 2025 Min Fu, Lipeng Zhu, and
Rui Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2506_02735.MRCApproximation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Appendix A Second- and Fourth-Order Channel Moments

This module formalizes the second- and fourth-order moment derivations in Appendix A
(`\label{theorem:MRCapprox_proof}`, Eqs. (29)–(42)) of Min Fu, Lipeng Zhu, and Rui Zhang,
*Extremely Large-Scale Movable Antenna-Enabled Multiuser Communications: Modeling and Optimization*
(`arXiv:2506.02735v1`), evaluating the exact expectations of desired signal and multiuser
interference powers under maximum-ratio combining.

## Main declarations

* `Papers.arxiv_2506_02735.subarrayNormSqRV`, `Papers.arxiv_2506_02735.subarrayInnerRV`,
  `Papers.arxiv_2506_02735.selectedChannelInnerRV`: subarray norm-squared, subarray inner
  product, and active stacked channel inner product random variables.
* `Papers.arxiv_2506_02735.integral_subarrayNormSq_eq`,
  `integral_selectedChannelInner_self_eq`: expected subarray norm and expected active stacked
  channel norm.
* `Papers.arxiv_2506_02735.integral_subarrayNormSq_mul_of_ne`,
  `Papers.arxiv_2506_02735.integral_subarrayNormSq_sq_eq`,
  `Papers.arxiv_2506_02735.integral_normSq_selectedChannelInner_self_eq`: cross-position second
  moment, single-subarray fourth moment, and
  active stacked channel fourth moment (`\label{Eq:proofA21}` with unit-normalized `auxFCorr`).
* `Papers.arxiv_2506_02735.integral_normSq_subarrayInner_of_ne`,
  `Papers.arxiv_2506_02735.integral_normSq_selectedChannelInner_of_ne`: cross-user subarray
  second moment and cross-user active stacked channel second moment.

## Source correspondence

* Appendix A:
  `integral_subarrayNormSq_eq`, `integral_selectedChannelInner_self_eq`,
  `integral_subarrayNormSq_mul_of_ne`, `integral_subarrayNormSq_sq_eq`,
  `integral_normSq_selectedChannelInner_self_eq`, `integral_normSq_subarrayInner_of_ne`,
  `integral_normSq_selectedChannelInner_of_ne`.
-/

@[expose] public section

namespace Papers.arxiv_2506_02735

open scoped BigOperators Matrix NNReal Real
open MeasureTheory ProbabilityTheory

section AppendixAMoments

private lemma integrable_sum_pi {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_sum_pi {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self a s))
        (integrable_sum_pi s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private lemma integral_eval_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : ι) {f : α i → E} (hf : Integrable f (μ i)) :
    ∫ ω, f (ω i) ∂Measure.pi μ = ∫ x, f x ∂μ i := by
  have hmp := measurePreserving_eval μ i
  have hmeas : AEStronglyMeasurable f (Measure.map (Function.eval i) (Measure.pi μ)) := by
    rw [hmp.map_eq]; exact hf.aestronglyMeasurable
  rw [← hmp.map_eq]
  exact (integral_map (measurable_pi_apply i).aemeasurable hmeas).symm

private lemma integrable_eval_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {E : Type*} [NormedAddCommGroup E]
    (i : ι) {f : α i → E} (hf : Integrable f (μ i)) :
    Integrable (fun ω : ∀ j, α j ↦ f (ω i)) (Measure.pi μ) := by
  have hmp := measurePreserving_eval μ i
  exact (hmp.integrable_comp hf.aestronglyMeasurable).mpr hf

private lemma indepFun_eval_pi_ne {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {i j : ι} (hij : i ≠ j) :
    IndepFun (fun ω : ∀ l, α l ↦ ω i) (fun ω : ∀ l, α l ↦ ω j) (Measure.pi μ) :=
  (iIndepFun_pi (μ := μ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).indepFun hij

private lemma integral_eval_pair_mul_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {𝕜 : Type*} [RCLike 𝕜] {i j : ι} (hij : i ≠ j)
    {f : α i → 𝕜} {g : α j → 𝕜}
    (hf : Integrable f (μ i)) (hg : Integrable g (μ j))
    (hfm : Measurable f) (hgm : Measurable g) :
    ∫ ω, f (ω i) * g (ω j) ∂Measure.pi μ = (∫ x, f x ∂μ i) * ∫ y, g y ∂μ j := by
  have hind := (indepFun_eval_pi_ne μ hij).comp hfm hgm
  have hfi := integrable_eval_pi μ i hf
  have hgi := integrable_eval_pi μ j hg
  change ∫ ω, (f ∘ fun ω ↦ ω i) ω * (g ∘ fun ω ↦ ω j) ω ∂Measure.pi μ = _
  rw [hind.integral_fun_mul_eq_mul_integral hfi.aestronglyMeasurable hgi.aestronglyMeasurable]
  exact congrArg₂ (· * ·) (integral_eval_pi μ i hf) (integral_eval_pi μ j hg)

private lemma integrable_eval_pair_mul_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {𝕜 : Type*} [RCLike 𝕜] {i j : ι} (hij : i ≠ j)
    {f : α i → 𝕜} {g : α j → 𝕜}
    (hf : Integrable f (μ i)) (hg : Integrable g (μ j))
    (hfm : Measurable f) (hgm : Measurable g) :
    Integrable (fun ω : ∀ l, α l ↦ f (ω i) * g (ω j)) (Measure.pi μ) := by
  have hind := (indepFun_eval_pi_ne μ hij).comp hfm hgm
  exact hind.integrable_mul (integrable_eval_pi μ i hf) (integrable_eval_pi μ j hg)

private lemma integrable_pow_gr (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 v) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hmem : Integrable (fun x : ℝ ↦ ‖x‖ ^ k) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal' (μ := 0) (v := v) (k : ℝ≥0) ENNReal.coe_ne_top).integrable_norm_pow
        (Nat.ne_of_gt hk)
    refine hmem.mono' (continuous_pow k).aestronglyMeasurable ?_
    filter_upwards with x
    simp [Real.norm_eq_abs]

private lemma integrable_id_gr (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) :=
  (integrable_pow_gr v 1).congr (Filter.Eventually.of_forall fun x ↦ pow_one x)

private lemma integrable_toComplex_cg (β : ℝ) :
    Integrable toComplex (complexGaussianEntryMeasure β) := by
  let v : ℝ≥0 := (β / 2).toNNReal
  let ν : Measure ℝ := gaussianReal 0 v
  exact (((integrable_id_gr v).comp_fst ν).ofReal).add
    ((((integrable_id_gr v).comp_snd ν).ofReal).mul_const Complex.I)

private lemma integrable_star_toComplex_cg (β : ℝ) :
    Integrable (fun p ↦ star (toComplex p)) (complexGaussianEntryMeasure β) :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_toComplex_cg β)

private lemma integrable_normSq_cg (β : ℝ) :
    Integrable (fun p ↦ Complex.normSq (toComplex p)) (complexGaussianEntryMeasure β) := by
  let v : ℝ≥0 := (β / 2).toNNReal
  let ν : Measure ℝ := gaussianReal 0 v
  have hnorm : (fun p : ℝ × ℝ ↦ Complex.normSq (toComplex p)) = fun p ↦ p.1 ^ 2 + p.2 ^ 2 := by
    ext p; simp [Complex.normSq_apply, toComplex_def, sq]
  rw [hnorm, complexGaussianEntryMeasure_def]
  exact ((integrable_pow_gr v 2).comp_fst ν).add ((integrable_pow_gr v 2).comp_snd ν)

private lemma integrable_normSq_sq_cg (β : ℝ) :
    Integrable (fun p ↦ Complex.normSq (toComplex p) ^ 2) (complexGaussianEntryMeasure β) := by
  let v : ℝ≥0 := (β / 2).toNNReal
  let ν : Measure ℝ := gaussianReal 0 v
  have hexpand : (fun p : ℝ × ℝ ↦ Complex.normSq (toComplex p) ^ 2) =
      fun p ↦ (p.1 ^ 4 + 2 * (p.1 ^ 2 * p.2 ^ 2)) + p.2 ^ 4 := by
    ext p; simp only [Complex.normSq_apply, toComplex_re, toComplex_im, sq]; ring
  rw [hexpand, complexGaussianEntryMeasure_def]
  exact (((integrable_pow_gr v 4).comp_fst ν).add
    (((integrable_pow_gr v 2).smul_prod (integrable_pow_gr v 2)).const_mul 2)).add
    ((integrable_pow_gr v 4).comp_snd ν)

private lemma integrable_re_star_cg (c : ℂ) (β : ℝ) :
    Integrable (fun p ↦ (star c * toComplex p).re) (complexGaussianEntryMeasure β) :=
  Complex.reCLM.integrable_comp ((integrable_toComplex_cg β).const_mul (star c))

private lemma integrable_re_star_sq_cg (c : ℂ) (β : ℝ) :
    Integrable (fun p ↦ (star c * toComplex p).re ^ 2) (complexGaussianEntryMeasure β) := by
  let v : ℝ≥0 := (β / 2).toNNReal
  let ν : Measure ℝ := gaussianReal 0 v
  have hexpand : (fun p : ℝ × ℝ ↦ (star c * toComplex p).re ^ 2) =
      fun p ↦ (c.re ^ 2 * p.1 ^ 2 + 2 * c.re * c.im * (p.1 * p.2)) + c.im ^ 2 * p.2 ^ 2 := by
    ext p
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, toComplex_re,
      toComplex_im, sq]
    ring
  rw [hexpand, complexGaussianEntryMeasure_def]
  exact ((((integrable_pow_gr v 2).comp_fst ν).const_mul _).add
    (((integrable_id_gr v).smul_prod (integrable_id_gr v)).const_mul _)).add
    (((integrable_pow_gr v 2).comp_snd ν).const_mul _)

private lemma integrable_re_star_mul_normSq_cg (c : ℂ) (β : ℝ) :
    Integrable (fun p ↦ (star c * toComplex p).re * Complex.normSq (toComplex p))
      (complexGaussianEntryMeasure β) := by
  let v : ℝ≥0 := (β / 2).toNNReal
  let ν : Measure ℝ := gaussianReal 0 v
  have hexpand :
      (fun p : ℝ × ℝ ↦ (star c * toComplex p).re * Complex.normSq (toComplex p)) =
      fun p ↦ ((c.re * p.1 ^ 3 + c.re * (p.1 * p.2 ^ 2)) + c.im * (p.1 ^ 2 * p.2)) +
        c.im * p.2 ^ 3 := by
    ext p
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, toComplex_re,
      toComplex_im, Complex.normSq_apply, sq]
    ring
  rw [hexpand, complexGaussianEntryMeasure_def]
  exact (((((integrable_pow_gr v 3).comp_fst ν).const_mul _).add
    (((integrable_id_gr v).smul_prod (integrable_pow_gr v 2)).const_mul _)).add
    (((integrable_pow_gr v 2).smul_prod (integrable_id_gr v)).const_mul _)).add
    (((integrable_pow_gr v 3).comp_snd ν).const_mul _)

private lemma integrable_exp_I_phase :
    Integrable (fun ψ : ℝ ↦ Complex.exp (Complex.I * (ψ : ℂ))) uniformPhaseMeasure := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun ψ ↦ ?_)
  have hform : Complex.I * (ψ : ℂ) = ((ψ : ℝ) : ℂ) * Complex.I := by ring
  rw [hform, Complex.norm_exp_ofReal_mul_I]

private lemma integrable_exp_neg_I_phase :
    Integrable (fun ψ : ℝ ↦ Complex.exp (-Complex.I * (ψ : ℂ))) uniformPhaseMeasure := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun ψ ↦ ?_)
  have hform : -Complex.I * (ψ : ℂ) = ((-ψ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hform, Complex.norm_exp_ofReal_mul_I]

/-- Local deterministic subarray channel vector on `SubarraySample (Fin MV × Fin MH)`. -/
noncomputable def localSubarrayChannel (MV MH : ℕ) (lam dV dH ξLoS βLoS : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (s : SubarraySample (Fin MV × Fin MH)) :
    Fin MV × Fin MH → ℂ :=
  subarrayChannel ξLoS (losSubarrayChannel MV MH lam dV dH βLoS s.1 u)
    (fun m ↦ toComplex (s.2 m))

theorem localSubarrayChannel_def (MV MH : ℕ) (lam dV dH ξLoS βLoS : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (s : SubarraySample (Fin MV × Fin MH)) :
    localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s =
      subarrayChannel ξLoS (losSubarrayChannel MV MH lam dV dH βLoS s.1 u)
        (fun m ↦ toComplex (s.2 m)) := rfl

theorem localSubarrayChannel_apply (MV MH : ℕ) (lam dV dH ξLoS βLoS : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (s : SubarraySample (Fin MV × Fin MH))
    (m : Fin MV × Fin MH) :
    localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m =
      (ξLoS : ℂ) * ((Real.sqrt βLoS : ℂ) * Complex.exp (-Complex.I * (s.1 : ℂ)) *
        upaResponse MV MH lam dV dH u m) + toComplex (s.2 m) := by
  rw [localSubarrayChannel, subarrayChannel_apply, losSubarrayChannel_apply]

/-- Local squared subarray channel norm on `SubarraySample (Fin MV × Fin MH)`. -/
noncomputable def localSubarrayNormSq (MV MH : ℕ) (lam dV dH ξLoS βLoS : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (s : SubarraySample (Fin MV × Fin MH)) : ℝ :=
  ∑ m : Fin MV × Fin MH, Complex.normSq (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m)

/-- Squared Euclidean norm $\|\tilde{\bm{h}}_k(\mathbf{r}_{n_0})(\omega)\|^2$ of the subarray
channel vector for grid $k$ at candidate position $n_0$. -/
noncomputable def subarrayNormSqRV {K N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (ξLoS βLoS : Fin K → Fin N₀ → ℝ) (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    (k : Fin K) (n₀ : Fin N₀) (ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH)) : ℝ :=
  ∑ m : Fin MV × Fin MH, Complex.normSq (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω n₀ m)

theorem subarrayNormSqRV_def {K N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (ξLoS βLoS : Fin K → Fin N₀ → ℝ) (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    (k : Fin K) (n₀ : Fin N₀) (ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH)) :
    subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω =
      ∑ m : Fin MV × Fin MH,
        Complex.normSq (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω n₀ m) := rfl

theorem subarrayNormSqRV_eq_local {K N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (ξLoS βLoS : Fin K → Fin N₀ → ℝ) (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    (k : Fin K) (n₀ : Fin N₀) (ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH)) :
    subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω =
      localSubarrayNormSq MV MH lam dV dH (ξLoS k n₀) (βLoS k n₀) (u k n₀) (ω (k, n₀)) := rfl

/-- Conjugate inner product $\tilde{\bm{h}}_k(\mathbf{r}_{n_0})^{\sf H}
\tilde{\bm{h}}_i(\mathbf{r}_{n_0})$ between the subarray channel vectors of grids $k$ and $i$ at
candidate position $n_0$. -/
noncomputable def subarrayInnerRV {K N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (ξLoS βLoS : Fin K → Fin N₀ → ℝ) (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    (k i : Fin K) (n₀ : Fin N₀) (ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH)) : ℂ :=
  ∑ m : Fin MV × Fin MH,
    star (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω n₀ m) *
      virtualChannelRV MV MH lam dV dH ξLoS βLoS u i ω n₀ m

/-- Active stacked channel conjugate inner product
$\bm{\bar{h}}_k^{\sf H}(\bm{\Phi}^{\sf H}\bm{\Phi} \otimes \mathbf{I}_M)\bm{\bar{h}}_i$
between user grids $k$ and $i$. -/
noncomputable def selectedChannelInnerRV {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (Φ : Matrix (Fin N) (Fin N₀) ℝ) (ξLoS βLoS : Fin K → Fin N₀ → ℝ)
    (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    (k i : Fin K) (ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH)) : ℂ :=
  ∑ n : Fin N, ∑ m : Fin MV × Fin MH,
    star (selectedChannel Φ (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω) n m) *
      selectedChannel Φ (virtualChannelRV MV MH lam dV dH ξLoS βLoS u i ω) n m

private lemma measurable_toComplex : Measurable toComplex := by
  change Measurable fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  fun_prop

private lemma measurable_localSubarrayChannel (MV MH : ℕ) (lam dV dH ξLoS βLoS : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (m : Fin MV × Fin MH) :
    Measurable fun s : SubarraySample (Fin MV × Fin MH) ↦
      localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m := by
  simp_rw [localSubarrayChannel_apply]
  have h1 : Measurable fun s : SubarraySample (Fin MV × Fin MH) ↦
      (ξLoS : ℂ) * ((Real.sqrt βLoS : ℂ) * Complex.exp (-Complex.I * (s.1 : ℂ)) *
        upaResponse MV MH lam dV dH u m) := by fun_prop
  have h2 : Measurable fun s : SubarraySample (Fin MV × Fin MH) ↦ toComplex (s.2 m) :=
    measurable_toComplex.comp ((measurable_pi_apply m).comp measurable_snd)
  exact h1.add h2

private lemma measurable_localSubarrayNormSq (MV MH : ℕ) (lam dV dH ξLoS βLoS : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    Measurable (localSubarrayNormSq MV MH lam dV dH ξLoS βLoS u) :=
  Finset.measurable_sum Finset.univ fun m _ ↦
    Complex.continuous_normSq.measurable.comp
      (measurable_localSubarrayChannel MV MH lam dV dH ξLoS βLoS u m)

private lemma normSq_losCoeff_eq (MV MH : ℕ) (lam dV dH : ℝ) {ξLoS βLoS : ℝ}
    (u : EuclideanSpace ℝ (Fin 3)) (hξ : ξLoS = 0 ∨ ξLoS = 1) (hβLoS : 0 ≤ βLoS)
    (m : Fin MV × Fin MH) :
    Complex.normSq ((ξLoS : ℂ) * (Real.sqrt βLoS : ℂ) * upaResponse MV MH lam dV dH u m) =
      ξLoS * βLoS := by
  have hξ2 : ξLoS ^ 2 = ξLoS := by
    rcases hξ with h0 | h1
    · simp [h0]
    · simp [h1]
  simp only [Complex.normSq_mul, normSq_upaResponse_apply, mul_one, Complex.normSq_ofReal,
    ← sq, Real.sq_sqrt hβLoS, hξ2]

private lemma normSq_localSubarrayChannel_apply (MV MH : ℕ) (lam dV dH : ℝ)
    {ξLoS βLoS : ℝ} (u : EuclideanSpace ℝ (Fin 3))
    (hξ : ξLoS = 0 ∨ ξLoS = 1) (hβLoS : 0 ≤ βLoS)
    (s : SubarraySample (Fin MV × Fin MH)) (m : Fin MV × Fin MH) :
    Complex.normSq (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m) =
      (ξLoS * βLoS + Complex.normSq (toComplex (s.2 m))) +
        2 * ((star ((ξLoS : ℂ) * (Real.sqrt βLoS : ℂ) *
          upaResponse MV MH lam dV dH u m) * Complex.exp (Complex.I * (s.1 : ℂ))) *
          toComplex (s.2 m)).re := by
  rw [localSubarrayChannel_apply]
  let a : ℂ := (ξLoS : ℂ) * ((Real.sqrt βLoS : ℂ) * Complex.exp (-Complex.I * (s.1 : ℂ)) *
    upaResponse MV MH lam dV dH u m)
  let z : ℂ := toComplex (s.2 m)
  let c : ℂ := (ξLoS : ℂ) * (Real.sqrt βLoS : ℂ) * upaResponse MV MH lam dV dH u m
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
    have ha_eq : a = c * Complex.exp (-Complex.I * (s.1 : ℂ)) := by dsimp [a, c]; ring
    rw [ha_eq, Complex.normSq_mul, hphase, mul_one]
    exact normSq_losCoeff_eq MV MH lam dV dH u hξ hβLoS m
  have hstar : star a * z = (star c * Complex.exp (Complex.I * (s.1 : ℂ))) * z := by
    have ha_eq : a = c * Complex.exp (-Complex.I * (s.1 : ℂ)) := by dsimp [a, c]; ring
    change (starRingEnd ℂ) a * z = ((starRingEnd ℂ) c * Complex.exp (Complex.I * (s.1 : ℂ))) * z
    rw [ha_eq, map_mul, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
  change Complex.normSq (a + z) =
    (ξLoS * βLoS + Complex.normSq z) + 2 * ((star c * Complex.exp (Complex.I * (s.1 : ℂ))) * z).re
  rw [hadd, ha, hstar]

private lemma integrable_localEntryNormSq (MV MH : ℕ) (lam dV dH ξLoS βLoS βNLoS : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (hξ : ξLoS = 0 ∨ ξLoS = 1) (hβLoS : 0 ≤ βLoS)
    (m : Fin MV × Fin MH) :
    Integrable (fun s : SubarraySample (Fin MV × Fin MH) ↦
      Complex.normSq (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m))
      (subarrayMarginalMeasure (Fin MV × Fin MH) βNLoS) := by
  let μz := Measure.pi fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS
  let c : ℂ := (ξLoS : ℂ) * (Real.sqrt βLoS : ℂ) * upaResponse MV MH lam dV dH u m
  have h1 : Integrable (fun _ : SubarraySample (Fin MV × Fin MH) ↦ ξLoS * βLoS)
      (uniformPhaseMeasure.prod μz) := integrable_const _
  have h2 : Integrable (fun s : SubarraySample (Fin MV × Fin MH) ↦
      Complex.normSq (toComplex (s.2 m))) (uniformPhaseMeasure.prod μz) :=
    (integrable_eval_pi (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
      (integrable_normSq_cg βNLoS)).comp_snd uniformPhaseMeasure
  have h3c : Integrable (fun s : SubarraySample (Fin MV × Fin MH) ↦
      (star c * Complex.exp (Complex.I * (s.1 : ℂ))) * toComplex (s.2 m))
      (uniformPhaseMeasure.prod μz) :=
    (integrable_exp_I_phase.const_mul (star c)).smul_prod
      (integrable_eval_pi (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
        (integrable_toComplex_cg βNLoS))
  rw [subarrayMarginalMeasure_def]
  simp_rw [normSq_localSubarrayChannel_apply MV MH lam dV dH u hξ hβLoS]
  exact (h1.add h2).add ((Complex.reCLM.integrable_comp h3c).const_mul 2)

private lemma integrable_localSubarrayNormSq (MV MH : ℕ) (lam dV dH ξLoS βLoS βNLoS : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (hξ : ξLoS = 0 ∨ ξLoS = 1) (hβLoS : 0 ≤ βLoS) :
    Integrable (localSubarrayNormSq MV MH lam dV dH ξLoS βLoS u)
      (subarrayMarginalMeasure (Fin MV × Fin MH) βNLoS) :=
  integrable_sum_pi Finset.univ fun m _ ↦
    integrable_localEntryNormSq MV MH lam dV dH ξLoS βLoS βNLoS u hξ hβLoS m

private lemma integral_localEntryNormSq (MV MH : ℕ) (lam dV dH : ℝ)
    {ξLoS βLoS βNLoS : ℝ} (u : EuclideanSpace ℝ (Fin 3))
    (hξ : ξLoS = 0 ∨ ξLoS = 1) (hβLoS : 0 ≤ βLoS) (hβNLoS : 0 ≤ βNLoS)
    (m : Fin MV × Fin MH) :
    ∫ s, Complex.normSq (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m)
        ∂subarrayMarginalMeasure (Fin MV × Fin MH) βNLoS =
      totalPathGain ξLoS βLoS βNLoS := by
  let μz := Measure.pi fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS
  let c : ℂ := (ξLoS : ℂ) * (Real.sqrt βLoS : ℂ) * upaResponse MV MH lam dV dH u m
  have h1 : Integrable (fun _ : SubarraySample (Fin MV × Fin MH) ↦ ξLoS * βLoS)
      (uniformPhaseMeasure.prod μz) := integrable_const _
  have h2z : Integrable (fun z : Fin MV × Fin MH → ℝ × ℝ ↦ Complex.normSq (toComplex (z m))) μz :=
    integrable_eval_pi (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
      (integrable_normSq_cg βNLoS)
  have h2 : Integrable (fun s : SubarraySample (Fin MV × Fin MH) ↦
      Complex.normSq (toComplex (s.2 m))) (uniformPhaseMeasure.prod μz) :=
    h2z.comp_snd uniformPhaseMeasure
  have h3c : Integrable (fun s : SubarraySample (Fin MV × Fin MH) ↦
      (star c * Complex.exp (Complex.I * (s.1 : ℂ))) * toComplex (s.2 m))
      (uniformPhaseMeasure.prod μz) :=
    (integrable_exp_I_phase.const_mul (star c)).smul_prod
      (integrable_eval_pi (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
        (integrable_toComplex_cg βNLoS))
  have h12 : Integrable (fun s : SubarraySample (Fin MV × Fin MH) ↦
      ξLoS * βLoS + Complex.normSq (toComplex (s.2 m))) (uniformPhaseMeasure.prod μz) :=
    h1.add h2
  rw [subarrayMarginalMeasure_def]
  simp_rw [normSq_localSubarrayChannel_apply MV MH lam dV dH u hξ hβLoS]
  change ∫ s : SubarraySample (Fin MV × Fin MH),
    (ξLoS * βLoS + Complex.normSq (toComplex (s.2 m))) +
      2 * Complex.reCLM ((star c * Complex.exp (Complex.I * (s.1 : ℂ))) * toComplex (s.2 m))
    ∂uniformPhaseMeasure.prod μz = _
  rw [integral_add h12 ((Complex.reCLM.integrable_comp h3c).const_mul 2),
    integral_add h1 h2, integral_const, probReal_univ, one_smul, integral_prod _ h2,
    integral_const_mul, Complex.reCLM.integral_comp_comm h3c,
    integral_prod_mul (μ := uniformPhaseMeasure) (ν := μz)
      (fun ψ : ℝ ↦ star c * Complex.exp (Complex.I * (ψ : ℂ)))
      (fun z : Fin MV × Fin MH → ℝ × ℝ ↦ toComplex (z m))]
  have hz_norm : ∫ z, Complex.normSq (toComplex (z m)) ∂μz = βNLoS := by
    rw [integral_eval_pi (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
      (integrable_normSq_cg βNLoS), integral_normSq_toComplex_complexGaussian hβNLoS]
  have hz_mean : ∫ z, toComplex (z m) ∂μz = 0 := by
    rw [integral_eval_pi (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
      (integrable_toComplex_cg βNLoS), integral_toComplex_complexGaussian]
  simp only [integral_const, probReal_univ, one_smul, hz_norm, hz_mean, mul_zero, map_zero,
    add_zero, totalPathGain_def]

private lemma integral_localSubarrayNormSq (MV MH : ℕ) (lam dV dH : ℝ)
    {ξLoS βLoS βNLoS : ℝ} (u : EuclideanSpace ℝ (Fin 3))
    (hξ : ξLoS = 0 ∨ ξLoS = 1) (hβLoS : 0 ≤ βLoS) (hβNLoS : 0 ≤ βNLoS) :
    ∫ s, localSubarrayNormSq MV MH lam dV dH ξLoS βLoS u s
        ∂subarrayMarginalMeasure (Fin MV × Fin MH) βNLoS =
      ((MV * MH : ℕ) : ℝ) * totalPathGain ξLoS βLoS βNLoS := by
  unfold localSubarrayNormSq
  rw [integral_sum_pi Finset.univ fun m _ ↦
    integrable_localEntryNormSq MV MH lam dV dH ξLoS βLoS βNLoS u hξ hβLoS m]
  simp_rw [integral_localEntryNormSq MV MH lam dV dH u hξ hβLoS hβNLoS]
  simp [Finset.sum_const, Finset.card_univ]

/-- Expected squared subarray channel norm
$\mathbb{E}\{\|\tilde{\bm{h}}_k(\mathbf{r}_{\tilde{n}})\|^2\} = M [\bm{\bar{\beta}}_k]_{\tilde{n}}$
(`Appendix A`). -/
theorem integral_subarrayNormSq_eq {K N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    {ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ} (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    {k : Fin K} {n₀ : Fin N₀} (hξ : ξLoS k n₀ = 0 ∨ ξLoS k n₀ = 1)
    (hβLoS : 0 ≤ βLoS k n₀) (hβNLoS : 0 ≤ βNLoS k n₀) :
    ∫ ω, subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω
        ∂jointChannelMeasure (Fin MV × Fin MH) βNLoS =
      ((MV * MH : ℕ) : ℝ) * totalPathGain (ξLoS k n₀) (βLoS k n₀) (βNLoS k n₀) := by
  simp_rw [subarrayNormSqRV_eq_local]
  rw [jointChannelMeasure_def, integral_eval_pi
    (fun p : Fin K × Fin N₀ ↦ subarrayMarginalMeasure (Fin MV × Fin MH) (βNLoS p.1 p.2))
    (k, n₀) (integrable_localSubarrayNormSq MV MH lam dV dH _ _ _ _ hξ hβLoS)]
  exact integral_localSubarrayNormSq MV MH lam dV dH (u k n₀) hξ hβLoS hβNLoS

theorem integrable_subarrayNormSqRV {K N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    {ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ} (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    {k : Fin K} {n₀ : Fin N₀} (hξ : ξLoS k n₀ = 0 ∨ ξLoS k n₀ = 1) (hβLoS : 0 ≤ βLoS k n₀) :
    Integrable (subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀)
      (jointChannelMeasure (Fin MV × Fin MH) βNLoS) := by
  rw [jointChannelMeasure_def]
  exact integrable_eval_pi
    (fun p : Fin K × Fin N₀ ↦ subarrayMarginalMeasure (Fin MV × Fin MH) (βNLoS p.1 p.2))
    (k, n₀) (integrable_localSubarrayNormSq MV MH lam dV dH _ _ _ _ hξ hβLoS)

/-- Expected active stacked channel norm
$\mathbb{E}\{\bm{\bar{h}}_k^{\sf H}(\bm{\Phi}^{\sf T}\bm{\Phi} \otimes \mathbf{I}_M)\bm{\bar{h}}_k\}
= M \bm{1}_N^{\sf T}\bm{\Phi}\bm{\bar{\beta}}_k$ (`Appendix A`). -/
theorem integral_selectedChannelInner_self_eq {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    {Φ : Matrix (Fin N) (Fin N₀) ℝ} (hΦ : IsPlacementMatrix Φ)
    {ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ} (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    {k : Fin K} (hξ : ∀ n₀, ξLoS k n₀ = 0 ∨ ξLoS k n₀ = 1)
    (hβLoS : ∀ n₀, 0 ≤ βLoS k n₀) (hβNLoS : ∀ n₀, 0 ≤ βNLoS k n₀) :
    ∫ ω, (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k ω).re
        ∂jointChannelMeasure (Fin MV × Fin MH) βNLoS =
      ((MV * MH : ℕ) : ℝ) *
        ∑ n₀ : Fin N₀, selectionVec Φ n₀ * totalPathGain (ξLoS k n₀) (βLoS k n₀) (βNLoS k n₀) := by
  have hreduce : ∀ ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH),
      (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k ω).re =
        ∑ n₀ : Fin N₀, selectionVec Φ n₀ * subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω := by
    intro ω
    have hinner := selectedChannel_inner_eq_weighted_sum hΦ
      (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω)
      (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω)
    change (∑ n : Fin N, ∑ m : Fin MV × Fin MH,
      star (selectedChannel Φ (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω) n m) *
        selectedChannel Φ (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω) n m).re = _
    rw [hinner]
    have hself : ∀ n₀ : Fin N₀,
        (∑ m : Fin MV × Fin MH,
          star (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω n₀ m) *
            virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω n₀ m) =
        (subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω : ℂ) := by
      intro n₀
      simp only [subarrayNormSqRV, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    simp_rw [hself]
    have hcast :
        (∑ n₀ : Fin N₀, (selectionVec Φ n₀ : ℂ) *
          (subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω : ℂ)) =
        ((∑ n₀ : Fin N₀, selectionVec Φ n₀ *
          subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  simp_rw [hreduce]
  rw [integral_sum_pi Finset.univ
    (f := fun n₀ ω ↦ selectionVec Φ n₀ * subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω)
    (fun n₀ _ ↦ (integrable_subarrayNormSqRV MV MH lam dV dH u (hξ n₀) (hβLoS n₀)).const_mul _)]
  simp_rw [integral_const_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₀ _ ↦ ?_
  rw [integral_subarrayNormSq_eq MV MH lam dV dH u (hξ n₀) (hβLoS n₀) (hβNLoS n₀)]
  ring

/-- Cross-position second moment
$\mathbb{E}\{\|\tilde{\bm{h}}_k(\mathbf{r}_{\tilde{n}})\|^2
\|\tilde{\bm{h}}_k(\mathbf{r}_{\tilde{n}'})\|^2\} =
M^2 [\bm{\bar{\beta}}_k]_{\tilde{n}} [\bm{\bar{\beta}}_k]_{\tilde{n}'}$
(`Appendix A`). -/
theorem integral_subarrayNormSq_mul_of_ne {K N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    {ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ} (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    {k : Fin K} {n₀ n₀' : Fin N₀} (hne : n₀ ≠ n₀')
    (hξ : ∀ m, ξLoS k m = 0 ∨ ξLoS k m = 1)
    (hβLoS : ∀ m, 0 ≤ βLoS k m)
    (hβNLoS : ∀ m, 0 ≤ βNLoS k m) :
    ∫ ω, subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω *
        subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀' ω
        ∂jointChannelMeasure (Fin MV × Fin MH) βNLoS =
      ((MV * MH : ℕ) : ℝ) ^ 2 *
        totalPathGain (ξLoS k n₀) (βLoS k n₀) (βNLoS k n₀) *
        totalPathGain (ξLoS k n₀') (βLoS k n₀') (βNLoS k n₀') := by
  have hp_ne : (k, n₀) ≠ (k, n₀') := fun h ↦ hne (Prod.mk.inj h).2
  simp_rw [subarrayNormSqRV_eq_local]
  rw [jointChannelMeasure_def, integral_eval_pair_mul_pi
    (fun p : Fin K × Fin N₀ ↦ subarrayMarginalMeasure (Fin MV × Fin MH) (βNLoS p.1 p.2)) hp_ne
    (integrable_localSubarrayNormSq MV MH lam dV dH _ _ _ _ (hξ n₀) (hβLoS n₀))
    (integrable_localSubarrayNormSq MV MH lam dV dH _ _ _ _ (hξ n₀') (hβLoS n₀'))
    (measurable_localSubarrayNormSq MV MH lam dV dH _ _ _)
    (measurable_localSubarrayNormSq MV MH lam dV dH _ _ _),
    integral_localSubarrayNormSq MV MH lam dV dH (u k n₀) (hξ n₀) (hβLoS n₀) (hβNLoS n₀),
    integral_localSubarrayNormSq MV MH lam dV dH (u k n₀') (hξ n₀') (hβLoS n₀') (hβNLoS n₀')]
  ring

private lemma normSq_cψ_eq (MV MH : ℕ) (lam dV dH : ℝ) {ξLoS βLoS : ℝ}
    (u : EuclideanSpace ℝ (Fin 3)) (hξ : ξLoS = 0 ∨ ξLoS = 1) (hβLoS : 0 ≤ βLoS)
    (ψ : ℝ) (m : Fin MV × Fin MH) :
    Complex.normSq
      (star ((ξLoS : ℂ) * (Real.sqrt βLoS : ℂ) * upaResponse MV MH lam dV dH u m) *
        Complex.exp (Complex.I * (ψ : ℂ))) = ξLoS * βLoS := by
  have hexp : Complex.normSq (Complex.exp (Complex.I * (ψ : ℂ))) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have hform : Complex.I * (ψ : ℂ) = ((ψ : ℝ) : ℂ) * Complex.I := by ring
    rw [hform, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, hexp, mul_one]
  exact normSq_losCoeff_eq MV MH lam dV dH u hξ hβLoS m

private lemma abs_localEntryNormSq_le (MV MH : ℕ) (lam dV dH : ℝ) {ξLoS βLoS : ℝ}
    (u : EuclideanSpace ℝ (Fin 3)) (hξ : ξLoS = 0 ∨ ξLoS = 1) (hβLoS : 0 ≤ βLoS)
    (s : SubarraySample (Fin MV × Fin MH)) (m : Fin MV × Fin MH) :
    |Complex.normSq (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m)| ≤
      (ξLoS * βLoS + 2 * Real.sqrt (ξLoS * βLoS)) +
        (1 + 2 * Real.sqrt (ξLoS * βLoS)) * Complex.normSq (toComplex (s.2 m)) := by
  rw [abs_of_nonneg (Complex.normSq_nonneg _),
    normSq_localSubarrayChannel_apply MV MH lam dV dH u hξ hβLoS]
  let c : ℂ := (ξLoS : ℂ) * (Real.sqrt βLoS : ℂ) * upaResponse MV MH lam dV dH u m
  let cψ : ℂ := star c * Complex.exp (Complex.I * (s.1 : ℂ))
  have hnorm_cψ : ‖cψ‖ = Real.sqrt (ξLoS * βLoS) := by
    rw [← Real.sqrt_sq (norm_nonneg cψ), ← Complex.normSq_eq_norm_sq,
      normSq_cψ_eq MV MH lam dV dH u hξ hβLoS s.1 m]
  have hre_le : (cψ * toComplex (s.2 m)).re ≤
      Real.sqrt (ξLoS * βLoS) + Real.sqrt (ξLoS * βLoS) * Complex.normSq (toComplex (s.2 m)) := by
    calc (cψ * toComplex (s.2 m)).re
      _ ≤ ‖cψ * toComplex (s.2 m)‖ := Complex.re_le_norm _
      _ = ‖cψ‖ * ‖toComplex (s.2 m)‖ := norm_mul _ _
      _ ≤ ‖cψ‖ * (1 + ‖toComplex (s.2 m)‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg cψ)
          nlinarith [norm_nonneg (toComplex (s.2 m))]
      _ = Real.sqrt (ξLoS * βLoS) +
            Real.sqrt (ξLoS * βLoS) * Complex.normSq (toComplex (s.2 m)) := by
          rw [hnorm_cψ, Complex.normSq_eq_norm_sq]; ring
  have hdist : (1 + 2 * Real.sqrt (ξLoS * βLoS)) * Complex.normSq (toComplex (s.2 m)) =
      Complex.normSq (toComplex (s.2 m)) +
        2 * (Real.sqrt (ξLoS * βLoS) * Complex.normSq (toComplex (s.2 m))) := by ring
  change (ξLoS * βLoS + Complex.normSq (toComplex (s.2 m))) + 2 * (cψ * toComplex (s.2 m)).re ≤ _
  rw [hdist]
  linarith

private lemma integrable_localEntryNormSq_mul (MV MH : ℕ) (lam dV dH : ℝ) {ξLoS βLoS : ℝ}
    (βNLoS : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (hξ : ξLoS = 0 ∨ ξLoS = 1) (hβLoS : 0 ≤ βLoS)
    (m m' : Fin MV × Fin MH) :
    Integrable (fun s : SubarraySample (Fin MV × Fin MH) ↦
      Complex.normSq (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m) *
        Complex.normSq (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m'))
      (subarrayMarginalMeasure (Fin MV × Fin MH) βNLoS) := by
  let μz := Measure.pi fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS
  let B0 : ℝ := ξLoS * βLoS + 2 * Real.sqrt (ξLoS * βLoS)
  let B1 : ℝ := 1 + 2 * Real.sqrt (ξLoS * βLoS)
  have hB0 : 0 ≤ B0 := by
    have hξβ : 0 ≤ ξLoS * βLoS := by
      rcases hξ with rfl | rfl <;> [simp; exact mul_nonneg zero_le_one hβLoS]
    dsimp [B0]; positivity
  have hB1 : 0 ≤ B1 := by dsimp [B1]; positivity
  have hdom_z : Integrable (fun z : Fin MV × Fin MH → ℝ × ℝ ↦
      (B0 + B1 * Complex.normSq (toComplex (z m))) *
        (B0 + B1 * Complex.normSq (toComplex (z m')))) μz := by
    by_cases hmm : m = m'
    · subst hmm
      have hsq : (fun z : Fin MV × Fin MH → ℝ × ℝ ↦
          (B0 + B1 * Complex.normSq (toComplex (z m))) *
            (B0 + B1 * Complex.normSq (toComplex (z m)))) =
          fun z ↦ (B0 ^ 2 + 2 * B0 * B1 * Complex.normSq (toComplex (z m))) +
            B1 ^ 2 * Complex.normSq (toComplex (z m)) ^ 2 := by ext z; ring
      rw [hsq]
      exact ((integrable_const _).add ((integrable_eval_pi
        (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
        (integrable_normSq_cg βNLoS)).const_mul _)).add
        ((integrable_eval_pi (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
          (integrable_normSq_sq_cg βNLoS)).const_mul _)
    · exact integrable_eval_pair_mul_pi
        (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) hmm
        ((integrable_const B0).add ((integrable_normSq_cg βNLoS).const_mul B1))
        ((integrable_const B0).add ((integrable_normSq_cg βNLoS).const_mul B1))
        (measurable_const.add (measurable_const.mul
          (Complex.continuous_normSq.measurable.comp measurable_toComplex)))
        (measurable_const.add (measurable_const.mul
          (Complex.continuous_normSq.measurable.comp measurable_toComplex)))
  have hmeas : AEStronglyMeasurable (fun s : SubarraySample (Fin MV × Fin MH) ↦
      Complex.normSq (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m) *
        Complex.normSq (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m'))
      (uniformPhaseMeasure.prod μz) :=
    ((Complex.continuous_normSq.measurable.comp
      (measurable_localSubarrayChannel MV MH lam dV dH ξLoS βLoS u m)).mul
      (Complex.continuous_normSq.measurable.comp
        (measurable_localSubarrayChannel MV MH lam dV dH ξLoS βLoS u m'))).aestronglyMeasurable
  rw [subarrayMarginalMeasure_def]
  refine (hdom_z.comp_snd uniformPhaseMeasure).mono' hmeas (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hnonneg : 0 ≤ B0 + B1 * Complex.normSq (toComplex (s.2 m)) :=
    add_nonneg hB0 (mul_nonneg hB1 (Complex.normSq_nonneg _))
  exact mul_le_mul (abs_localEntryNormSq_le MV MH lam dV dH u hξ hβLoS s m)
    (abs_localEntryNormSq_le MV MH lam dV dH u hξ hβLoS s m') (abs_nonneg _) hnonneg

private lemma integrable_localSubarrayNormSq_sq (MV MH : ℕ) (lam dV dH : ℝ) {ξLoS βLoS : ℝ}
    (βNLoS : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (hξ : ξLoS = 0 ∨ ξLoS = 1) (hβLoS : 0 ≤ βLoS) :
    Integrable (fun s : SubarraySample (Fin MV × Fin MH) ↦
      localSubarrayNormSq MV MH lam dV dH ξLoS βLoS u s ^ 2)
      (subarrayMarginalMeasure (Fin MV × Fin MH) βNLoS) := by
  have hsum : (fun s : SubarraySample (Fin MV × Fin MH) ↦
      localSubarrayNormSq MV MH lam dV dH ξLoS βLoS u s ^ 2) =
      fun s ↦ ∑ m : Fin MV × Fin MH, ∑ m' : Fin MV × Fin MH,
        Complex.normSq (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m) *
          Complex.normSq (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u s m') := by
    ext s
    simp only [localSubarrayNormSq, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsum]
  exact integrable_sum_pi Finset.univ fun m _ ↦
    integrable_sum_pi Finset.univ fun m' _ ↦
      integrable_localEntryNormSq_mul MV MH lam dV dH βNLoS u hξ hβLoS m m'

private lemma integral_entry_fixedPhase_sq (MV MH : ℕ) (lam dV dH : ℝ) {ξLoS βLoS βNLoS : ℝ}
    (u : EuclideanSpace ℝ (Fin 3)) (hξ : ξLoS = 0 ∨ ξLoS = 1) (hβLoS : 0 ≤ βLoS)
    (hβNLoS : 0 ≤ βNLoS) (ψ : ℝ) (m : Fin MV × Fin MH) :
    ∫ p : ℝ × ℝ,
        Complex.normSq (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u
          (ψ, fun _ ↦ p) m) ^ 2
        ∂complexGaussianEntryMeasure βNLoS =
      totalPathGain ξLoS βLoS βNLoS ^ 2 + βNLoS ^ 2 + 2 * ξLoS * βLoS * βNLoS := by
  let c : ℂ := (ξLoS : ℂ) * (Real.sqrt βLoS : ℂ) * upaResponse MV MH lam dV dH u m
  let cψ : ℂ := star c * Complex.exp (Complex.I * (ψ : ℂ))
  have hexpand : ∀ p : ℝ × ℝ,
      Complex.normSq (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u (ψ, fun _ ↦ p) m) ^ 2 =
        ((((ξLoS * βLoS) ^ 2 + Complex.normSq (toComplex p) ^ 2) +
          4 * (star (star cψ) * toComplex p).re ^ 2) +
          2 * (ξLoS * βLoS) * Complex.normSq (toComplex p)) +
          (4 * (ξLoS * βLoS) * (star (star cψ) * toComplex p).re +
            4 * ((star (star cψ) * toComplex p).re * Complex.normSq (toComplex p))) := by
    intro p
    rw [normSq_localSubarrayChannel_apply MV MH lam dV dH u hξ hβLoS]
    change ((ξLoS * βLoS + Complex.normSq (toComplex p)) + 2 * (cψ * toComplex p).re) ^ 2 = _
    rw [star_star]
    ring
  let μ := complexGaussianEntryMeasure βNLoS
  have i1 : Integrable (fun _ : ℝ × ℝ ↦ (ξLoS * βLoS) ^ 2) μ := integrable_const _
  have i2 : Integrable (fun p : ℝ × ℝ ↦ Complex.normSq (toComplex p) ^ 2) μ :=
    integrable_normSq_sq_cg βNLoS
  have i3 : Integrable (fun p : ℝ × ℝ ↦ 4 * (star (star cψ) * toComplex p).re ^ 2) μ :=
    (integrable_re_star_sq_cg (star cψ) βNLoS).const_mul 4
  have i4 : Integrable (fun p : ℝ × ℝ ↦ 2 * (ξLoS * βLoS) * Complex.normSq (toComplex p)) μ :=
    (integrable_normSq_cg βNLoS).const_mul _
  have i5 : Integrable (fun p : ℝ × ℝ ↦ 4 * (ξLoS * βLoS) * (star (star cψ) * toComplex p).re) μ :=
    (integrable_re_star_cg (star cψ) βNLoS).const_mul _
  have i6 : Integrable (fun p : ℝ × ℝ ↦
      4 * ((star (star cψ) * toComplex p).re * Complex.normSq (toComplex p))) μ :=
    (integrable_re_star_mul_normSq_cg (star cψ) βNLoS).const_mul 4
  have i12 : Integrable (fun p : ℝ × ℝ ↦
      (ξLoS * βLoS) ^ 2 + Complex.normSq (toComplex p) ^ 2) μ := i1.add i2
  have i123 : Integrable (fun p : ℝ × ℝ ↦
      ((ξLoS * βLoS) ^ 2 + Complex.normSq (toComplex p) ^ 2) +
        4 * (star (star cψ) * toComplex p).re ^ 2) μ := i12.add i3
  have i1234 : Integrable (fun p : ℝ × ℝ ↦
      (((ξLoS * βLoS) ^ 2 + Complex.normSq (toComplex p) ^ 2) +
        4 * (star (star cψ) * toComplex p).re ^ 2) +
        2 * (ξLoS * βLoS) * Complex.normSq (toComplex p)) μ := i123.add i4
  have i56 : Integrable (fun p : ℝ × ℝ ↦
      4 * (ξLoS * βLoS) * (star (star cψ) * toComplex p).re +
        4 * ((star (star cψ) * toComplex p).re * Complex.normSq (toComplex p))) μ := i5.add i6
  simp_rw [hexpand]
  rw [integral_add i1234 i56, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
    integral_add i5 i6, integral_const, probReal_univ, one_smul,
    integral_normSq_sq_toComplex_complexGaussian hβNLoS,
    integral_const_mul, integral_re_star_mul_toComplex_sq_complexGaussian (star cψ) hβNLoS,
    integral_const_mul, integral_normSq_toComplex_complexGaussian hβNLoS,
    integral_const_mul, integral_re_star_mul_toComplex_complexGaussian (star cψ) βNLoS,
    integral_const_mul, integral_re_star_mul_toComplex_mul_normSq_complexGaussian (star cψ) βNLoS]
  rw [Complex.star_def, Complex.normSq_conj, normSq_cψ_eq MV MH lam dV dH u hξ hβLoS ψ m,
    totalPathGain_def]
  ring

private lemma integral_localSubarrayNormSq_sq (MV MH : ℕ) (lam dV dH : ℝ) {ξLoS βLoS βNLoS : ℝ}
    (u : EuclideanSpace ℝ (Fin 3)) (hξ : ξLoS = 0 ∨ ξLoS = 1) (hβLoS : 0 ≤ βLoS)
    (hβNLoS : 0 ≤ βNLoS) :
    ∫ s, localSubarrayNormSq MV MH lam dV dH ξLoS βLoS u s ^ 2
        ∂subarrayMarginalMeasure (Fin MV × Fin MH) βNLoS =
      ((MV * MH : ℕ) : ℝ) * βNLoS ^ 2 +
        ((MV * MH : ℕ) : ℝ) ^ 2 * totalPathGain ξLoS βLoS βNLoS ^ 2 +
        2 * ((MV * MH : ℕ) : ℝ) * ξLoS * βLoS * βNLoS := by
  let μz := Measure.pi fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS
  have hint := integrable_localSubarrayNormSq_sq MV MH lam dV dH βNLoS u hξ hβLoS
  rw [subarrayMarginalMeasure_def] at hint ⊢
  rw [integral_prod _ hint]
  have hinner : ∀ ψ : ℝ,
      ∫ z : Fin MV × Fin MH → ℝ × ℝ,
          localSubarrayNormSq MV MH lam dV dH ξLoS βLoS u (ψ, z) ^ 2 ∂μz =
        ((MV * MH : ℕ) : ℝ) * βNLoS ^ 2 +
          ((MV * MH : ℕ) : ℝ) ^ 2 * totalPathGain ξLoS βLoS βNLoS ^ 2 +
          2 * ((MV * MH : ℕ) : ℝ) * ξLoS * βLoS * βNLoS := by
    intro ψ
    let f : Fin MV × Fin MH → ℝ × ℝ → ℝ := fun m p ↦
      Complex.normSq (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u (ψ, fun _ ↦ p) m)
    have hf_eq : ∀ (m : Fin MV × Fin MH) (z : Fin MV × Fin MH → ℝ × ℝ),
        Complex.normSq (localSubarrayChannel MV MH lam dV dH ξLoS βLoS u (ψ, z) m) = f m (z m) := by
      intro m z; simp [f, localSubarrayChannel_apply]
    have hf_apply : ∀ (m : Fin MV × Fin MH) (p : ℝ × ℝ),
        f m p = (ξLoS * βLoS + Complex.normSq (toComplex p)) +
          2 * (star (star (star ((ξLoS : ℂ) * (Real.sqrt βLoS : ℂ) *
            upaResponse MV MH lam dV dH u m) * Complex.exp (Complex.I * (ψ : ℂ)))) *
            toComplex p).re := fun m p ↦ by
      rw [star_star]
      exact normSq_localSubarrayChannel_apply MV MH lam dV dH u hξ hβLoS (ψ, fun _ ↦ p) m
    have hf_int : ∀ m : Fin MV × Fin MH,
        Integrable (f m) (complexGaussianEntryMeasure βNLoS) := by
      intro m
      have hfun : f m = fun p ↦ (ξLoS * βLoS + Complex.normSq (toComplex p)) +
          2 * (star (star (star ((ξLoS : ℂ) * (Real.sqrt βLoS : ℂ) *
            upaResponse MV MH lam dV dH u m) * Complex.exp (Complex.I * (ψ : ℂ)))) *
            toComplex p).re := funext (hf_apply m)
      rw [hfun]
      exact ((integrable_const _).add (integrable_normSq_cg βNLoS)).add
        ((integrable_re_star_cg _ βNLoS).const_mul 2)
    have hf_meas : ∀ m : Fin MV × Fin MH, Measurable (f m) := by
      intro m
      have hcont : Continuous fun p : ℝ × ℝ ↦ (ψ, fun _ : Fin MV × Fin MH ↦ p) :=
        continuous_const.prodMk (continuous_pi fun _ ↦ continuous_id)
      exact (Complex.continuous_normSq.measurable.comp
        (measurable_localSubarrayChannel MV MH lam dV dH ξLoS βLoS u m)).comp hcont.measurable
    have hf_sq_int : ∀ m : Fin MV × Fin MH,
        Integrable (fun p : ℝ × ℝ ↦ f m p ^ 2) (complexGaussianEntryMeasure βNLoS) := by
      intro m
      have hdom : Integrable (fun p : ℝ × ℝ ↦
          ((ξLoS * βLoS + 2 * Real.sqrt (ξLoS * βLoS)) +
            (1 + 2 * Real.sqrt (ξLoS * βLoS)) * Complex.normSq (toComplex p)) ^ 2)
          (complexGaussianEntryMeasure βNLoS) := by
        have hexp : (fun p : ℝ × ℝ ↦
            ((ξLoS * βLoS + 2 * Real.sqrt (ξLoS * βLoS)) +
              (1 + 2 * Real.sqrt (ξLoS * βLoS)) * Complex.normSq (toComplex p)) ^ 2) =
            fun p ↦ ((ξLoS * βLoS + 2 * Real.sqrt (ξLoS * βLoS)) ^ 2 +
              2 * (ξLoS * βLoS + 2 * Real.sqrt (ξLoS * βLoS)) *
                (1 + 2 * Real.sqrt (ξLoS * βLoS)) * Complex.normSq (toComplex p)) +
              (1 + 2 * Real.sqrt (ξLoS * βLoS)) ^ 2 * Complex.normSq (toComplex p) ^ 2 := by
          ext p; ring
        rw [hexp]
        exact ((integrable_const _).add ((integrable_normSq_cg βNLoS).const_mul _)).add
          ((integrable_normSq_sq_cg βNLoS).const_mul _)
      refine hdom.mono' ((hf_meas m).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_sq]
      have habs : |f m p| ≤ (ξLoS * βLoS + 2 * Real.sqrt (ξLoS * βLoS)) +
          (1 + 2 * Real.sqrt (ξLoS * βLoS)) * Complex.normSq (toComplex p) :=
        abs_localEntryNormSq_le MV MH lam dV dH u hξ hβLoS (ψ, fun _ ↦ p) m
      nlinarith [abs_nonneg (f m p), sq_abs (f m p)]
    have hf_mean : ∀ m : Fin MV × Fin MH,
        ∫ p, f m p ∂complexGaussianEntryMeasure βNLoS = totalPathGain ξLoS βLoS βNLoS := by
      intro m
      simp_rw [hf_apply m]
      have h12 : Integrable (fun p : ℝ × ℝ ↦ ξLoS * βLoS + Complex.normSq (toComplex p))
          (complexGaussianEntryMeasure βNLoS) :=
        (integrable_const _).add (integrable_normSq_cg βNLoS)
      rw [integral_add h12 ((integrable_re_star_cg _ βNLoS).const_mul 2),
        integral_add (integrable_const _) (integrable_normSq_cg βNLoS),
        integral_const, probReal_univ, one_smul,
        integral_normSq_toComplex_complexGaussian hβNLoS,
        integral_const_mul, integral_re_star_mul_toComplex_complexGaussian _ βNLoS,
        mul_zero, add_zero, totalPathGain_def]
    have hsum_sq : ∀ z : Fin MV × Fin MH → ℝ × ℝ,
        localSubarrayNormSq MV MH lam dV dH ξLoS βLoS u (ψ, z) ^ 2 =
          ∑ m : Fin MV × Fin MH, (f m (z m) ^ 2 +
            ∑ m' ∈ Finset.univ.erase m, f m (z m) * f m' (z m')) := by
      intro z
      simp only [localSubarrayNormSq, hf_eq, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      simp_rw [mul_comm (f _ _) (f m (z m))]
    have hterm_int : ∀ m : Fin MV × Fin MH,
        Integrable (fun z : Fin MV × Fin MH → ℝ × ℝ ↦
          f m (z m) ^ 2 + ∑ m' ∈ Finset.univ.erase m, f m (z m) * f m' (z m')) μz := fun m ↦
      (integrable_eval_pi (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
        (hf_sq_int m)).add
        (integrable_sum_pi (Finset.univ.erase m) fun m' hm' ↦
          integrable_eval_pair_mul_pi
            (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS)
            (Finset.ne_of_mem_erase hm').symm (hf_int m) (hf_int m') (hf_meas m) (hf_meas m'))
    simp_rw [hsum_sq]
    rw [integral_sum_pi (μ := μz) Finset.univ fun m _ ↦ hterm_int m]
    have hterm : ∀ m : Fin MV × Fin MH,
        ∫ z, (f m (z m) ^ 2 + ∑ m' ∈ Finset.univ.erase m, f m (z m) * f m' (z m')) ∂μz =
          (totalPathGain ξLoS βLoS βNLoS ^ 2 + βNLoS ^ 2 + 2 * ξLoS * βLoS * βNLoS) +
            (((MV * MH : ℕ) : ℝ) - 1) * totalPathGain ξLoS βLoS βNLoS ^ 2 := by
      intro m
      rw [integral_add
          (integrable_eval_pi (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
            (hf_sq_int m))
          (integrable_sum_pi (Finset.univ.erase m) fun m' hm' ↦
            integrable_eval_pair_mul_pi
              (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS)
              (Finset.ne_of_mem_erase hm').symm (hf_int m) (hf_int m') (hf_meas m) (hf_meas m')),
        integral_sum_pi (Finset.univ.erase m) fun m' hm' ↦
          integrable_eval_pair_mul_pi
            (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS)
            (Finset.ne_of_mem_erase hm').symm (hf_int m) (hf_int m') (hf_meas m) (hf_meas m'),
        integral_eval_pi (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS) m
          (hf_sq_int m),
        integral_entry_fixedPhase_sq MV MH lam dV dH u hξ hβLoS hβNLoS ψ m]
      have hoff : ∀ m' ∈ Finset.univ.erase m,
          ∫ z, f m (z m) * f m' (z m') ∂μz = totalPathGain ξLoS βLoS βNLoS ^ 2 := by
        intro m' hm'
        rw [integral_eval_pair_mul_pi
          (fun _ : Fin MV × Fin MH ↦ complexGaussianEntryMeasure βNLoS)
          (Finset.ne_of_mem_erase hm').symm (hf_int m) (hf_int m') (hf_meas m) (hf_meas m'),
          hf_mean m, hf_mean m', sq]
      rw [Finset.sum_congr rfl hoff]
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (Nat.succ_le_of_lt (Nat.mul_pos (Fin.pos m.1) (Fin.pos m.2))), Nat.cast_one]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hint_eq : (fun ψ : ℝ ↦ ∫ z : Fin MV × Fin MH → ℝ × ℝ,
      localSubarrayNormSq MV MH lam dV dH ξLoS βLoS u (ψ, z) ^ 2 ∂μz) =
      fun _ ↦ ((MV * MH : ℕ) : ℝ) * βNLoS ^ 2 +
        ((MV * MH : ℕ) : ℝ) ^ 2 * totalPathGain ξLoS βLoS βNLoS ^ 2 +
        2 * ((MV * MH : ℕ) : ℝ) * ξLoS * βLoS * βNLoS := funext hinner
  rw [hint_eq, integral_const, probReal_univ, one_smul]

/-- Fourth moment of a single subarray channel vector
$\mathbb{E}\{\|\tilde{\bm{h}}_k(\mathbf{r}_{\tilde{n}})\|^4\} =
M \beta_{\mathrm{NLoS},k}^2 + M^2 \beta_k^2 +
2 M \xi_{\mathrm{LoS},k}\beta_{\mathrm{LoS},k}\beta_{\mathrm{NLoS},k}$
(`Appendix A`). -/
theorem integral_subarrayNormSq_sq_eq {K N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    {ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ} (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    {k : Fin K} {n₀ : Fin N₀} (hξ : ξLoS k n₀ = 0 ∨ ξLoS k n₀ = 1)
    (hβLoS : 0 ≤ βLoS k n₀) (hβNLoS : 0 ≤ βNLoS k n₀) :
    ∫ ω, subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω ^ 2
        ∂jointChannelMeasure (Fin MV × Fin MH) βNLoS =
      ((MV * MH : ℕ) : ℝ) * βNLoS k n₀ ^ 2 +
        ((MV * MH : ℕ) : ℝ) ^ 2 * totalPathGain (ξLoS k n₀) (βLoS k n₀) (βNLoS k n₀) ^ 2 +
        2 * ((MV * MH : ℕ) : ℝ) * ξLoS k n₀ * βLoS k n₀ * βNLoS k n₀ := by
  simp_rw [subarrayNormSqRV_eq_local]
  rw [jointChannelMeasure_def, integral_eval_pi
    (fun p : Fin K × Fin N₀ ↦ subarrayMarginalMeasure (Fin MV × Fin MH) (βNLoS p.1 p.2))
    (k, n₀) (integrable_localSubarrayNormSq_sq MV MH lam dV dH _ _ hξ hβLoS)]
  exact integral_localSubarrayNormSq_sq MV MH lam dV dH (u k n₀) hξ hβLoS hβNLoS

private lemma integrable_subarrayNormSqRV_sq {K N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    {ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ} (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    {k : Fin K} {n₀ : Fin N₀} (hξ : ξLoS k n₀ = 0 ∨ ξLoS k n₀ = 1) (hβLoS : 0 ≤ βLoS k n₀) :
    Integrable (fun ω ↦ subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω ^ 2)
      (jointChannelMeasure (Fin MV × Fin MH) βNLoS) := by
  rw [jointChannelMeasure_def]
  exact integrable_eval_pi
    (fun p : Fin K × Fin N₀ ↦ subarrayMarginalMeasure (Fin MV × Fin MH) (βNLoS p.1 p.2))
    (k, n₀) (integrable_localSubarrayNormSq_sq MV MH lam dV dH _ _ hξ hβLoS)

private lemma integrable_subarrayNormSqRV_mul_of_ne {K N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    {ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ} (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    {k : Fin K} {n₀ n₀' : Fin N₀} (hne : n₀ ≠ n₀')
    (hξ : ξLoS k n₀ = 0 ∨ ξLoS k n₀ = 1) (hξ' : ξLoS k n₀' = 0 ∨ ξLoS k n₀' = 1)
    (hβLoS : 0 ≤ βLoS k n₀) (hβLoS' : 0 ≤ βLoS k n₀') :
    Integrable (fun ω ↦ subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω *
        subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀' ω)
      (jointChannelMeasure (Fin MV × Fin MH) βNLoS) := by
  have hp_ne : (k, n₀) ≠ (k, n₀') := fun h ↦ hne (Prod.mk.inj h).2
  rw [jointChannelMeasure_def]
  exact integrable_eval_pair_mul_pi
    (fun p : Fin K × Fin N₀ ↦ subarrayMarginalMeasure (Fin MV × Fin MH) (βNLoS p.1 p.2)) hp_ne
    (integrable_localSubarrayNormSq MV MH lam dV dH _ _ _ _ hξ hβLoS)
    (integrable_localSubarrayNormSq MV MH lam dV dH _ _ _ _ hξ' hβLoS')
    (measurable_localSubarrayNormSq MV MH lam dV dH _ _ _)
    (measurable_localSubarrayNormSq MV MH lam dV dH _ _ _)

private lemma totalPathGain_sq_mul_auxFCorr {ξLoS βLoS βNLoS : ℝ}
    (hξ : ξLoS = 0 ∨ ξLoS = 1) (hβLoS : 0 ≤ βLoS) (hβNLoS : 0 < βNLoS) :
    totalPathGain ξLoS βLoS βNLoS ^ 2 * auxFCorr (ricianRatio βLoS βNLoS) ξLoS =
      βNLoS ^ 2 + 2 * ξLoS * βLoS * βNLoS := by
  have hne : βNLoS ≠ 0 := ne_of_gt hβNLoS
  have hpos : 0 < ξLoS * βLoS + βNLoS := by
    rcases hξ with rfl | rfl <;> linarith
  have hne2 : ξLoS * βLoS + βNLoS ≠ 0 := ne_of_gt hpos
  rw [totalPathGain_def, auxFCorr_def, ricianRatio_def]
  have hden : (βLoS / βNLoS) * ξLoS + 1 ≠ 0 := by
    have hrewrite : (βLoS / βNLoS) * ξLoS + 1 = (ξLoS * βLoS + βNLoS) / βNLoS := by
      field_simp
    rw [hrewrite]
    exact div_ne_zero hne2 hne
  field_simp; ring

/-- Fourth moment of the active stacked channel norm
$\mathbb{E}\{|\bm{\bar{h}}_k^{\sf H}(\bm{\Phi}^{\sf H}\bm{\Phi} \otimes \mathbf{I}_M)
\bm{\bar{h}}_k|^2\} = M^2 (\bm{1}_N^{\sf T}\bm{\Phi}\bm{\bar{\beta}}_k)^2 +
M \bm{1}_N^{\sf T}\bm{\Phi}(\bm{\bar{\beta}}_k^{\circ 2} \circ \bm{\bar{f}}_k^{\mathrm{corr}})$
using the unit-normalized factor `auxFCorr` (`Appendix A`). -/
theorem integral_normSq_selectedChannelInner_self_eq {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    {Φ : Matrix (Fin N) (Fin N₀) ℝ} (hΦ : IsPlacementMatrix Φ)
    {ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ} (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    {k : Fin K} (hξ : ∀ n₀, ξLoS k n₀ = 0 ∨ ξLoS k n₀ = 1)
    (hβLoS : ∀ n₀, 0 ≤ βLoS k n₀) (hβNLoS : ∀ n₀, 0 < βNLoS k n₀) :
    ∫ ω, Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k ω)
        ∂jointChannelMeasure (Fin MV × Fin MH) βNLoS =
      ((MV * MH : ℕ) : ℝ) ^ 2 *
        (∑ n₀ : Fin N₀, selectionVec Φ n₀ *
          totalPathGain (ξLoS k n₀) (βLoS k n₀) (βNLoS k n₀)) ^ 2 +
      ((MV * MH : ℕ) : ℝ) *
        ∑ n₀ : Fin N₀, selectionVec Φ n₀ *
          (totalPathGain (ξLoS k n₀) (βLoS k n₀) (βNLoS k n₀) ^ 2 *
            auxFCorr (ricianRatio (βLoS k n₀) (βNLoS k n₀)) (ξLoS k n₀)) := by
  let β : Fin N₀ → ℝ := fun n₀ ↦ totalPathGain (ξLoS k n₀) (βLoS k n₀) (βNLoS k n₀)
  let M : ℝ := ((MV * MH : ℕ) : ℝ)
  have hnormSq : ∀ ω : ChannelSampleOmega K N₀ (Fin MV × Fin MH),
      Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k ω) =
        ∑ n₀ : Fin N₀,
          (selectionVec Φ n₀ * subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω ^ 2 +
            ∑ n₀' ∈ Finset.univ.erase n₀,
              selectionVec Φ n₀ * selectionVec Φ n₀' *
                (subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω *
                  subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀' ω)) := by
    intro ω
    have hinner := selectedChannel_inner_eq_weighted_sum hΦ
      (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω)
      (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω)
    have hval : selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k ω =
        ((∑ n₀ : Fin N₀, selectionVec Φ n₀ *
          subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω : ℝ) : ℂ) := by
      change ∑ n : Fin N, ∑ m : Fin MV × Fin MH,
        star (selectedChannel Φ (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω) n m) *
          selectedChannel Φ (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω) n m = _
      rw [hinner]
      have hself : ∀ n₀ : Fin N₀,
          (∑ m : Fin MV × Fin MH,
            star (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω n₀ m) *
              virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω n₀ m) =
          (subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω : ℂ) := by
        intro n₀
        simp only [subarrayNormSqRV, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      simp_rw [hself]
      push_cast; rfl
    rw [hval, Complex.normSq_ofReal]
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₀ _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n₀)]
    congr 1
    · have hsq := selectionVec_sq hΦ n₀
      calc (selectionVec Φ n₀ * subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω) *
            (selectionVec Φ n₀ * subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω)
        _ = selectionVec Φ n₀ ^ 2 *
              (subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω *
                subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω) := by ring
        _ = selectionVec Φ n₀ *
              (subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω *
                subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω) := by rw [hsq]
    · refine Finset.sum_congr rfl fun n₀' _ ↦ by ring
  simp_rw [hnormSq]
  rw [integral_sum_pi Finset.univ
    (f := fun n₀ ω ↦ selectionVec Φ n₀ * subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω ^ 2 +
      ∑ n₀' ∈ Finset.univ.erase n₀, selectionVec Φ n₀ * selectionVec Φ n₀' *
        (subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω *
          subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀' ω))
    fun n₀ _ ↦
      ((integrable_subarrayNormSqRV_sq MV MH lam dV dH u (hξ n₀) (hβLoS n₀)).const_mul _).add
        (integrable_sum_pi (Finset.univ.erase n₀) fun n₀' hm' ↦
          (integrable_subarrayNormSqRV_mul_of_ne MV MH lam dV dH u
            (Finset.ne_of_mem_erase hm').symm (hξ n₀) (hξ n₀') (hβLoS n₀) (hβLoS n₀')).const_mul _)]
  have hterm : ∀ n₀ : Fin N₀,
      ∫ ω, (selectionVec Φ n₀ * subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω ^ 2 +
        ∑ n₀' ∈ Finset.univ.erase n₀, selectionVec Φ n₀ * selectionVec Φ n₀' *
          (subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω *
            subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀' ω))
        ∂jointChannelMeasure (Fin MV × Fin MH) βNLoS =
        M ^ 2 * (selectionVec Φ n₀ * β n₀ ^ 2 +
          ∑ n₀' ∈ Finset.univ.erase n₀,
            (selectionVec Φ n₀ * β n₀) * (selectionVec Φ n₀' * β n₀')) +
        M * (selectionVec Φ n₀ *
          (β n₀ ^ 2 * auxFCorr (ricianRatio (βLoS k n₀) (βNLoS k n₀)) (ξLoS k n₀))) := by
    intro n₀
    rw [integral_add
        ((integrable_subarrayNormSqRV_sq MV MH lam dV dH u (hξ n₀) (hβLoS n₀)).const_mul _)
        (integrable_sum_pi (Finset.univ.erase n₀) fun n₀' hn₀' ↦
          (integrable_subarrayNormSqRV_mul_of_ne MV MH lam dV dH u
            (Finset.ne_of_mem_erase hn₀').symm
            (hξ n₀) (hξ n₀') (hβLoS n₀) (hβLoS n₀')).const_mul _),
      integral_const_mul,
      integral_subarrayNormSq_sq_eq MV MH lam dV dH u (hξ n₀) (hβLoS n₀)
        (le_of_lt (hβNLoS n₀)),
      integral_sum_pi (Finset.univ.erase n₀) fun n₀' hn₀' ↦
        (integrable_subarrayNormSqRV_mul_of_ne MV MH lam dV dH u
          (Finset.ne_of_mem_erase hn₀').symm
          (hξ n₀) (hξ n₀') (hβLoS n₀) (hβLoS n₀')).const_mul _]
    have hoff : ∀ n₀' ∈ Finset.univ.erase n₀,
        ∫ ω, selectionVec Φ n₀ * selectionVec Φ n₀' *
            (subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω *
              subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀' ω)
          ∂jointChannelMeasure (Fin MV × Fin MH) βNLoS =
          M ^ 2 * ((selectionVec Φ n₀ * β n₀) * (selectionVec Φ n₀' * β n₀')) := by
      intro n₀' hn₀'
      rw [integral_const_mul,
        integral_subarrayNormSq_mul_of_ne MV MH lam dV dH u
          (Finset.ne_of_mem_erase hn₀').symm hξ hβLoS (fun m ↦ le_of_lt (hβNLoS m))]
      dsimp [M, β]; ring
    rw [Finset.sum_congr rfl hoff, ← Finset.mul_sum,
      totalPathGain_sq_mul_auxFCorr (hξ n₀) (hβLoS n₀) (hβNLoS n₀)]
    dsimp [M, β]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 2
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₀ _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n₀)]
  have hsq := selectionVec_sq hΦ n₀
  congr 1
  · rw [← sq]
    calc selectionVec Φ n₀ * β n₀ ^ 2
      _ = selectionVec Φ n₀ ^ 2 * β n₀ ^ 2 := by rw [hsq]
      _ = (selectionVec Φ n₀ * β n₀) * (selectionVec Φ n₀ * β n₀) := by ring
  · refine Finset.sum_congr rfl fun n₀' _ ↦ by dsimp [β]; ring

end AppendixAMoments

end Papers.arxiv_2506_02735

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Meterez, Depen Morwani,
   Costin-Andrei Oncescu, Jingfeng Wu, Cengiz Pehlevan, Sham Kakade, "A Simplified Analysis of
   SGD for Linear Regression with Weight Averaging", arXiv:2506.15535 (v1),
   https://arxiv.org/abs/2506.15535. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15535.GaussianMomentRecursion

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Mini-Batch Size $b$ Diagonal Covariance Recursion

Formalizes Appendix B (`\label{app:batch_size}`, Lemma 5 `\label{lem:gen_batch}`) of Meterez et al.
(`arXiv:2506.15535v1`), deriving the exact second-moment matrix recursion and diagonal covariance
vector recurrence for mini-batch SGD with batch size $b \ge 1$, and proving that the transition
matrix $\mathbf{A}_b$ is bounded entrywise by the surrogate matrix $\mathbf{A}(2/b)$.

## Main declarations

- `sgdStepBatch`, `sgdErrorStepBatch`, `sgdStepBatch_sub_wStar`: mini-batch SGD weight and error
  updates for batch size $b$.
- `memLp_sgdErrorStepBatch_of_indep`: square-integrability propagation across a mini-batch step.
- `secondMomentMatrix_sgdErrorStepBatch_of_indep`: exact second-moment matrix recursion
  $\mathbf{\Sigma}' = \mathbf{\Sigma} - \eta \mathbf{H}\mathbf{\Sigma} -
  \eta \mathbf{\Sigma}\mathbf{H} + \eta^2 (1 + \frac{1}{b}) \mathbf{H}\mathbf{\Sigma}\mathbf{H} +
  \frac{\eta^2}{b}\mathrm{tr}(\mathbf{H}\mathbf{\Sigma})\mathbf{H} +
  \frac{\eta^2}{b}\sigma^2\mathbf{H}$.
- `diagVec_rotatedCov_sgdErrorStepBatch`: Lemma 5 diagonal vector
  recurrence $\mathbf{m}' = \mathbf{A}_b \mathbf{m} +
  (\eta^2 / b) \sigma^2 \boldsymbol{\lambda}$.
- `sgdDiagMatrixBatch_le_surrogate`: entrywise domination $\mathbf{A}_b \le \mathbf{A}(2/b)$.

## Source correspondence

- `arxiv.tex` (`arXiv:2506.15535v1`), Appendix B
  (`\label{app:batch_size}`, Lemma 5 `\label{lem:gen_batch}`, eqs. (639)–(682)).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Matrix ProbabilityTheory WithLp
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2506_15535

private lemma integrable_sum_of_integrable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_of_integrable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; rw [Finset.sum_insert ha]
    rw [hsum, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_of_integrable s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma finset_sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ k ∈ s, f k) ^ 2 ≤ (s.card : ℝ) * ∑ k ∈ s, (f k) ^ 2 := by
  have h1 : (∑ k ∈ s, f k) ^ 2 = ∑ k ∈ s, ∑ l ∈ s, f k * f l := by
    rw [sq, Finset.sum_mul_sum]
  have h2 : (∑ k ∈ s, ∑ l ∈ s, f k * f l) ≤
      ∑ k ∈ s, ∑ l ∈ s, ((f k) ^ 2 + (f l) ^ 2) / 2 := by
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
    nlinarith [sq_nonneg (f k - f l)]
  have h3 : (∑ k ∈ s, ∑ l ∈ s, ((f k) ^ 2 + (f l) ^ 2) / 2) =
      (s.card : ℝ) * ∑ k ∈ s, (f k) ^ 2 := by
    simp_rw [add_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun k l ↦ (f l) ^ 2 / 2)]
    simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

private lemma indepFun_comp_integrable_mul_symm {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
    {U : Ω → α} {V : Ω → β} (hUV : IndepFun U V P)
    {φ : α → ℝ} {ψ : β → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hi1 : Integrable (fun ω ↦ ψ (V ω)) P) (hi2 : Integrable (fun ω ↦ φ (U ω)) P) :
    Integrable (fun ω ↦ ψ (V ω) * φ (U ω)) P :=
  ((hUV.comp (φ := φ) (ψ := ψ) hφ hψ).integrable_mul hi2 hi1).congr
    (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma indepFun_comp_integrable_mul_fwd {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
    {U : Ω → α} {V : Ω → β} (hUV : IndepFun U V P)
    {φ : α → ℝ} {ψ : β → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hi1 : Integrable (fun ω ↦ φ (U ω)) P) (hi2 : Integrable (fun ω ↦ ψ (V ω)) P) :
    Integrable (fun ω ↦ φ (U ω) * ψ (V ω)) P :=
  (hUV.comp (φ := φ) (ψ := ψ) hφ hψ).integrable_mul hi1 hi2

private lemma indepFun_comp_integral_mul_symm {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
    {U : Ω → α} {V : Ω → β} (hUV : IndepFun U V P)
    {φ : α → ℝ} {ψ : β → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hi1 : AEStronglyMeasurable (fun ω ↦ ψ (V ω)) P)
    (hi2 : AEStronglyMeasurable (fun ω ↦ φ (U ω)) P) :
    ∫ ω, ψ (V ω) * φ (U ω) ∂P = (∫ ω, ψ (V ω) ∂P) * ∫ ω, φ (U ω) ∂P := by
  have h := (hUV.comp (φ := φ) (ψ := ψ) hφ hψ).integral_mul_eq_mul_integral hi2 hi1
  simpa [Pi.mul_apply, mul_comm] using h

private lemma indepFun_comp_integral_mul_fwd {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
    {U : Ω → α} {V : Ω → β} (hUV : IndepFun U V P)
    {φ : α → ℝ} {ψ : β → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hi1 : AEStronglyMeasurable (fun ω ↦ φ (U ω)) P)
    (hi2 : AEStronglyMeasurable (fun ω ↦ ψ (V ω)) P) :
    ∫ ω, φ (U ω) * ψ (V ω) ∂P = (∫ ω, φ (U ω) ∂P) * ∫ ω, ψ (V ω) ∂P := by
  have h := (hUV.comp (φ := φ) (ψ := ψ) hφ hψ).integral_mul_eq_mul_integral hi1 hi2
  simpa [Pi.mul_apply] using h

private lemma integral_coord_mul_multivariateGaussian_zero'' {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * x j ∂(multivariateGaussian 0 H) = H i j := by
  have hmean (k : Fin d) :
      ∫ x : EuclideanSpace ℝ (Fin d), x k ∂(multivariateGaussian 0 H) = 0 := by
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm
      (IsGaussian.integrable_id (μ := multivariateGaussian 0 H))
    simpa [integral_id_multivariateGaussian] using hproj
  have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin d))) hH i j
  rw [covariance, hmean i, hmean j] at hcov
  simpa using hcov

/-! ### Appendix B: General Mini-Batch Size $b$ Covariance Recursion -/

section MiniBatchRecursion

/-- Mini-batch SGD weight update with batch size $b$ (`arxiv.tex`, eq. (649)):
$\mathbf{w}_{t+1} = \mathbf{w}_t - \frac{\eta}{b}\sum_{r=1}^b
(\langle \mathbf{w}_t, \mathbf{x}_r \rangle - (\langle \mathbf{w}^\star, \mathbf{x}_r \rangle +
\varepsilon_r))\mathbf{x}_r$. -/
noncomputable def sgdStepBatch {d b : ℕ} (wStar : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (x : Fin b → EuclideanSpace ℝ (Fin d)) (eps : Fin b → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  w - (η / (b : ℝ)) • ∑ r : Fin b, (⟪w, x r⟫_ℝ - (⟪wStar, x r⟫_ℝ + eps r)) • x r

theorem sgdStepBatch_def {d b : ℕ} (wStar : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (x : Fin b → EuclideanSpace ℝ (Fin d)) (eps : Fin b → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    sgdStepBatch wStar η x eps w =
      w - (η / (b : ℝ)) • ∑ r : Fin b, (⟪w, x r⟫_ℝ - (⟪wStar, x r⟫_ℝ + eps r)) • x r := rfl

/-- Mini-batch SGD error update (`arxiv.tex`, eq. (649)):
$\mathbf{e}_{t+1} = (\mathbf{I} - \frac{\eta}{b}\sum_{r=1}^b \mathbf{x}_r \mathbf{x}_r^\top)
\mathbf{e}_t + \frac{\eta}{b}\sum_{r=1}^b \varepsilon_r \mathbf{x}_r$. -/
noncomputable def sgdErrorStepBatch {d b : ℕ} (η : ℝ)
    (x : Fin b → EuclideanSpace ℝ (Fin d)) (eps : Fin b → ℝ)
    (e : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  e - (η / (b : ℝ)) • ∑ r : Fin b, (e.ofLp ⬝ᵥ (x r).ofLp) • x r +
    (η / (b : ℝ)) • ∑ r : Fin b, eps r • x r

theorem sgdErrorStepBatch_def {d b : ℕ} (η : ℝ)
    (x : Fin b → EuclideanSpace ℝ (Fin d)) (eps : Fin b → ℝ)
    (e : EuclideanSpace ℝ (Fin d)) :
    sgdErrorStepBatch η x eps e =
      e - (η / (b : ℝ)) • ∑ r : Fin b, (e.ofLp ⬝ᵥ (x r).ofLp) • x r +
        (η / (b : ℝ)) • ∑ r : Fin b, eps r • x r := rfl

theorem sgdStepBatch_sub_wStar {d b : ℕ} (wStar : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (x : Fin b → EuclideanSpace ℝ (Fin d)) (eps : Fin b → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    sgdStepBatch wStar η x eps w - wStar = sgdErrorStepBatch η x eps (w - wStar) := by
  simp only [sgdStepBatch, sgdErrorStepBatch]
  have hterm (r : Fin b) :
      (⟪w, x r⟫_ℝ - (⟪wStar, x r⟫_ℝ + eps r)) • x r =
        ((w - wStar).ofLp ⬝ᵥ (x r).ofLp) • x r - eps r • x r := by
    have h1 : ⟪w, x r⟫_ℝ - ⟪wStar, x r⟫_ℝ = ⟪w - wStar, x r⟫_ℝ :=
      (inner_sub_left w wStar (x r)).symm
    have h2 : ⟪w - wStar, x r⟫_ℝ = (w - wStar).ofLp ⬝ᵥ (x r).ofLp := by
      simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm]
    have hsc : ⟪w, x r⟫_ℝ - (⟪wStar, x r⟫_ℝ + eps r) =
        ((w - wStar).ofLp ⬝ᵥ (x r).ofLp) - eps r := by
      linarith
    rw [hsc, sub_smul]
  simp_rw [hterm, Finset.sum_sub_distrib, smul_sub]
  abel

/-- Square-integrability propagates across one mini-batch SGD step of size $b \ge 1$. -/
theorem memLp_sgdErrorStepBatch_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d b : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} {σSq : ℝ} (η : ℝ)
    {X : Fin b → Ω → EuclideanSpace ℝ (Fin d)} {Eps : Fin b → Ω → ℝ}
    {E : Ω → EuclideanSpace ℝ (Fin d)}
    (hLaw : ∀ r : Fin b, HasLaw (fun ω ↦ (X r ω, Eps r ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) P)
    (hindepE : IndepFun (fun ω ↦ fun r : Fin b ↦ (X r ω, Eps r ω)) E P)
    (hE : MemLp E 2 P) :
    MemLp (fun ω ↦ sgdErrorStepBatch η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (E ω)) 2 P := by
  have hmeas_batch : AEMeasurable (fun ω ↦ fun r : Fin b ↦ (X r ω, Eps r ω)) P :=
    AEMeasurable.of_eval fun r ↦ (hLaw r).aemeasurable
  have hmeas_step : AEStronglyMeasurable
      (fun ω ↦ sgdErrorStepBatch η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (E ω)) P := by
    have hcont : Continuous
        (fun p : (Fin b → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
          sgdErrorStepBatch η (fun r ↦ (p.1 r).1) (fun r ↦ (p.1 r).2) p.2) := by
      unfold sgdErrorStepBatch
      fun_prop
    exact (hcont.measurable.comp_aemeasurable
      (hmeas_batch.prodMk hE.aemeasurable)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas_step]
  have hnorm_eq :
      (fun ω ↦ ‖sgdErrorStepBatch η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (E ω)‖ ^ 2) =
        fun ω ↦ ∑ i : Fin d,
          (sgdErrorStepBatch η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (E ω) i) ^ 2 := by
    ext ω; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq]
  refine integrable_sum_of_integrable Finset.univ fun i _ ↦ ?_
  have hint_E2 (k : Fin d) : Integrable (fun ω ↦ (E ω k) ^ 2) P := by
    have hmul := ((EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hE).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hE)
    have hsq : (fun ω ↦ (E ω k) ^ 2) =
        ((EuclideanSpace.proj (𝕜 := ℝ) k) ∘ E) * ((EuclideanSpace.proj (𝕜 := ℝ) k) ∘ E) := by
      ext ω; simp [pow_two]
    rw [hsq]; exact hmul
  have hint_X4 (r : Fin b) (k : Fin d) :
      Integrable (fun ω ↦ (X r ω k) ^ 2 * (X r ω i) ^ 2) P := by
    have h4 := integrable_prod_eval_multivariateGaussian_zero H
      (Finset.univ : Finset (Fin 4)) ![k, k, i, i]
    have hp : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x k) ^ 2 * (x i) ^ 2) =
        fun x ↦ ∏ u ∈ (Finset.univ : Finset (Fin 4)), x (![k, k, i, i] u) := by
      ext x; simp [Fin.prod_univ_four, pow_two, mul_assoc]
    rw [← hp] at h4
    exact (hLaw r).integrable_comp (h4.comp_fst (ν := gaussianReal 0 (Real.toNNReal σSq)))
  have hint_Eps2X2 (r : Fin b) :
      Integrable (fun ω ↦ (Eps r ω) ^ 2 * (X r ω i) ^ 2) P := by
    have hX2 := integrable_prod_eval_multivariateGaussian_zero H
      (Finset.univ : Finset (Fin 2)) ![i, i]
    have hEps2 : Integrable (fun e : ℝ ↦ e ^ 2) (gaussianReal 0 (Real.toNNReal σSq)) :=
      (memLp_id_gaussianReal 2 (μ := 0) (v := Real.toNNReal σSq)).integrable_sq
    have hc : (fun ω ↦ (Eps r ω) ^ 2 * (X r ω i) ^ 2) =
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (∏ u ∈ (Finset.univ : Finset (Fin 2)), z.1 (![i, i] u)) * z.2 ^ 2) ∘
          (fun ω ↦ (X r ω, Eps r ω)) := by
      ext ω; simp [Fin.prod_univ_two, pow_two]; ring
    rw [hc]; exact (hLaw r).integrable_comp (hX2.mul_prod hEps2)
  let cB : ℝ := (η / (b : ℝ)) ^ 2 * (b : ℝ)
  let dom : Ω → ℝ := fun ω ↦ 3 * ((E ω i) ^ 2 +
    cB * (d : ℝ) * ∑ r : Fin b, ∑ k : Fin d, (E ω k) ^ 2 * ((X r ω k) ^ 2 * (X r ω i) ^ 2) +
    cB * ∑ r : Fin b, (Eps r ω) ^ 2 * (X r ω i) ^ 2)
  have hint_dom : Integrable dom P := by
    have h1 : Integrable (fun ω ↦ ∑ r : Fin b, ∑ k : Fin d,
        (E ω k) ^ 2 * ((X r ω k) ^ 2 * (X r ω i) ^ 2)) P :=
      integrable_sum_of_integrable Finset.univ fun r _ ↦
        integrable_sum_of_integrable Finset.univ fun k _ ↦
          indepFun_comp_integrable_mul_symm hindepE
            (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦
              ((g r).1 k) ^ 2 * ((g r).1 i) ^ 2)
            (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ (e k) ^ 2)
            (by fun_prop) (by fun_prop) (hint_E2 k) (hint_X4 r k)
    have h2 : Integrable (fun ω ↦ ∑ r : Fin b, (Eps r ω) ^ 2 * (X r ω i) ^ 2) P :=
      integrable_sum_of_integrable Finset.univ fun r _ ↦ hint_Eps2X2 r
    exact (((hint_E2 i).add (h1.const_mul (cB * (d : ℝ)))).add (h2.const_mul cB)).const_mul 3
  have hmeas_coord : AEStronglyMeasurable
      (fun ω ↦ (sgdErrorStepBatch η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (E ω) i) ^ 2) P :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp_aemeasurable
      hmeas_step.aemeasurable).aestronglyMeasurable.pow 2
  refine hint_dom.mono' hmeas_coord (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [dom, cB, sgdErrorStepBatch, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, dotProduct]
  set u := E ω i
  set v := (η / (b : ℝ)) * ∑ r : Fin b, (∑ k : Fin d, E ω k * X r ω k) * X r ω i
  set w := (η / (b : ℝ)) * ∑ r : Fin b, Eps r ω * X r ω i
  have h3 : (u - v + w) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := by
    nlinarith [sq_nonneg (u + v), sq_nonneg (u - w), sq_nonneg (v + w)]
  have hv_cs : v ^ 2 ≤ (η / (b : ℝ)) ^ 2 * (b : ℝ) * (d : ℝ) *
      ∑ r : Fin b, ∑ k : Fin d, (E ω k) ^ 2 * ((X r ω k) ^ 2 * (X r ω i) ^ 2) := by
    have h1 := finset_sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin b))
      (fun r ↦ (∑ k : Fin d, E ω k * X r ω k) * X r ω i)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have h2 : (∑ r : Fin b, ((∑ k : Fin d, E ω k * X r ω k) * X r ω i) ^ 2) ≤
        (d : ℝ) * ∑ r : Fin b, ∑ k : Fin d, (E ω k) ^ 2 * ((X r ω k) ^ 2 * (X r ω i) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have h3r := finset_sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin d))
        (fun k ↦ E ω k * X r ω k)
      simp only [Finset.card_univ, Fintype.card_fin] at h3r
      calc ((∑ k : Fin d, E ω k * X r ω k) * X r ω i) ^ 2
          = (∑ k : Fin d, E ω k * X r ω k) ^ 2 * (X r ω i) ^ 2 := by ring
        _ ≤ ((d : ℝ) * ∑ k : Fin d, (E ω k * X r ω k) ^ 2) * (X r ω i) ^ 2 :=
          mul_le_mul_of_nonneg_right h3r (sq_nonneg _)
        _ = (d : ℝ) * ∑ k : Fin d, (E ω k) ^ 2 * ((X r ω k) ^ 2 * (X r ω i) ^ 2) := by
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    calc v ^ 2
        = (η / (b : ℝ)) ^ 2 *
            (∑ r : Fin b, (∑ k : Fin d, E ω k * X r ω k) * X r ω i) ^ 2 := by
          dsimp only [v]; ring
      _ ≤ (η / (b : ℝ)) ^ 2 * ((b : ℝ) *
          ∑ r : Fin b, ((∑ k : Fin d, E ω k * X r ω k) * X r ω i) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ ≤ (η / (b : ℝ)) ^ 2 * ((b : ℝ) * ((d : ℝ) *
          ∑ r : Fin b, ∑ k : Fin d, (E ω k) ^ 2 * ((X r ω k) ^ 2 * (X r ω i) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg b)) (sq_nonneg _)
      _ = (η / (b : ℝ)) ^ 2 * (b : ℝ) * (d : ℝ) *
          ∑ r : Fin b, ∑ k : Fin d, (E ω k) ^ 2 * ((X r ω k) ^ 2 * (X r ω i) ^ 2) := by ring
  have hw_cs : w ^ 2 ≤ (η / (b : ℝ)) ^ 2 * (b : ℝ) *
      ∑ r : Fin b, (Eps r ω) ^ 2 * (X r ω i) ^ 2 := by
    have h1 := finset_sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin b))
      (fun r ↦ Eps r ω * X r ω i)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    calc w ^ 2 = (η / (b : ℝ)) ^ 2 * (∑ r : Fin b, Eps r ω * X r ω i) ^ 2 := by
          dsimp only [w]; ring
      _ ≤ (η / (b : ℝ)) ^ 2 * ((b : ℝ) * ∑ r : Fin b, (Eps r ω * X r ω i) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (η / (b : ℝ)) ^ 2 * (b : ℝ) * ∑ r : Fin b, (Eps r ω) ^ 2 * (X r ω i) ^ 2 := by
          rw [mul_assoc]
          refine congrArg (fun s ↦ (η / (b : ℝ)) ^ 2 * ((b : ℝ) * s))
            (Finset.sum_congr rfl fun r _ ↦ by ring)
  nlinarith

/-- **Mini-Batch Covariance Matrix Recursion** (`arxiv.tex`, Appendix B, eq. (672)):
for mini-batch size $b \ge 1$ with i.i.d. batch samples $(\mathbf{x}_r, \varepsilon_r)_{r=1}^b$
independent of $\mathbf{e}$,
$$\mathbf{\Sigma}' = \mathbf{\Sigma} - \eta \mathbf{H}\mathbf{\Sigma} -
\eta \mathbf{\Sigma}\mathbf{H} +
\eta^2 \left(1 + \frac{1}{b}\right) \mathbf{H}\mathbf{\Sigma}\mathbf{H} +
\frac{\eta^2}{b}\mathrm{tr}(\mathbf{H}\mathbf{\Sigma})\mathbf{H} +
\frac{\eta^2}{b}\sigma^2\mathbf{H}.$$ -/
theorem secondMomentMatrix_sgdErrorStepBatch_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d b : ℕ} (hb : 0 < b)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) {σSq : ℝ} (hσ : 0 ≤ σSq) (η : ℝ)
    {X : Fin b → Ω → EuclideanSpace ℝ (Fin d)} {Eps : Fin b → Ω → ℝ}
    {E : Ω → EuclideanSpace ℝ (Fin d)}
    (hLaw : ∀ r : Fin b, HasLaw (fun ω ↦ (X r ω, Eps r ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) P)
    (hPairIndep : Pairwise fun r₁ r₂ : Fin b ↦
      IndepFun (fun ω ↦ (X r₁ ω, Eps r₁ ω)) (fun ω ↦ (X r₂ ω, Eps r₂ ω)) P)
    (hindepE : IndepFun (fun ω ↦ fun r : Fin b ↦ (X r ω, Eps r ω)) E P)
    (hE : MemLp E 2 P) :
    let S := secondMomentMatrix P E
    secondMomentMatrix P
        (fun ω ↦ sgdErrorStepBatch η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (E ω)) =
      S - η • (H * S) - η • (S * H) + (η ^ 2 * (1 + 1 / (b : ℝ))) • (H * S * H) +
        ((η ^ 2 / (b : ℝ)) * (H * S).trace) • H + ((η ^ 2 / (b : ℝ)) * σSq) • H := by
  intro S
  let μX := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H
  let μEps := gaussianReal 0 (Real.toNNReal σSq)
  have hS_symm : S.IsSymm := secondMomentMatrix_transpose P E
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  ext i j
  rw [secondMomentMatrix_apply]
  let c := η / (b : ℝ)
  let t1 : Ω → ℝ := fun ω ↦ E ω i * E ω j
  let t2 : Ω → ℝ := fun ω ↦ ∑ r : Fin b, ∑ k : Fin d,
    (E ω i * E ω k) * (c * (X r ω k * X r ω j))
  let t3 : Ω → ℝ := fun ω ↦ ∑ r : Fin b, ∑ k : Fin d,
    (E ω k * E ω j) * (c * (X r ω k * X r ω i))
  let t4 : Ω → ℝ := fun ω ↦ ∑ r₁ : Fin b, ∑ r₂ : Fin b, ∑ k : Fin d, ∑ l : Fin d,
    (E ω k * E ω l) * (c ^ 2 * (X r₁ ω k * X r₁ ω i * (X r₂ ω l * X r₂ ω j)))
  let t5 : Ω → ℝ := fun ω ↦ ∑ r : Fin b, (E ω i) * (c * (Eps r ω * X r ω j))
  let t6 : Ω → ℝ := fun ω ↦ ∑ r : Fin b, (E ω j) * (c * (Eps r ω * X r ω i))
  let t7 : Ω → ℝ := fun ω ↦ ∑ r₁ : Fin b, ∑ r₂ : Fin b, ∑ k : Fin d,
    (E ω k) * (c ^ 2 * (Eps r₂ ω * (X r₁ ω k * X r₁ ω i * X r₂ ω j)))
  let t8 : Ω → ℝ := fun ω ↦ ∑ r₁ : Fin b, ∑ r₂ : Fin b, ∑ k : Fin d,
    (E ω k) * (c ^ 2 * (Eps r₁ ω * (X r₁ ω i * X r₂ ω k * X r₂ ω j)))
  let t9 : Ω → ℝ := fun ω ↦ ∑ r₁ : Fin b, ∑ r₂ : Fin b,
    c ^ 2 * ((Eps r₁ ω * X r₁ ω i) * (Eps r₂ ω * X r₂ ω j))
  have hprod_expand :
      (fun ω ↦ sgdErrorStepBatch η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (E ω) i *
        sgdErrorStepBatch η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (E ω) j) =
      fun ω ↦ t1 ω - t2 ω - t3 ω + t4 ω + t5 ω + t6 ω - t7 ω - t8 ω + t9 ω := by
    ext ω
    simp only [sgdErrorStepBatch, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, dotProduct]
    change (E ω i - c * ∑ r : Fin b, (∑ k : Fin d, E ω k * X r ω k) * X r ω i +
        c * ∑ r : Fin b, Eps r ω * X r ω i) *
      (E ω j - c * ∑ r : Fin b, (∑ l : Fin d, E ω l * X r ω l) * X r ω j +
        c * ∑ r : Fin b, Eps r ω * X r ω j) = _
    set A₁ := ∑ r : Fin b, (∑ k : Fin d, E ω k * X r ω k) * X r ω i
    set A₂ := ∑ r : Fin b, (∑ l : Fin d, E ω l * X r ω l) * X r ω j
    set B₁ := ∑ r : Fin b, Eps r ω * X r ω i
    set B₂ := ∑ r : Fin b, Eps r ω * X r ω j
    have hmul : (E ω i - c * A₁ + c * B₁) * (E ω j - c * A₂ + c * B₂) =
        E ω i * E ω j - c * E ω i * A₂ - c * A₁ * E ω j + c ^ 2 * (A₁ * A₂) +
          c * E ω i * B₂ + c * B₁ * E ω j - c ^ 2 * (A₁ * B₂) - c ^ 2 * (B₁ * A₂) +
          c ^ 2 * (B₁ * B₂) := by ring
    have h2 : c * E ω i * A₂ = t2 ω := by
      simp only [t2, A₂, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have h3 : c * A₁ * E ω j = t3 ω := by
      simp only [t3, A₁, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have h4 : c ^ 2 * (A₁ * A₂) = t4 ω := by
      dsimp only [t4, A₁, A₂]
      rw [Finset.sum_mul_sum]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have h5 : c * E ω i * B₂ = t5 ω := by
      simp only [t5, B₂, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have h6 : c * B₁ * E ω j = t6 ω := by
      simp only [t6, B₁, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have h7 : c ^ 2 * (A₁ * B₂) = t7 ω := by
      dsimp only [t7, A₁, B₂]
      rw [Finset.sum_mul_sum]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    have h8 : c ^ 2 * (B₁ * A₂) = t8 ω := by
      dsimp only [t8, B₁, A₂]
      rw [Finset.sum_mul_sum]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    have h9 : c ^ 2 * (B₁ * B₂) = t9 ω := by
      dsimp only [t9, B₁, B₂]
      rw [Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
    rw [hmul, h2, h3, h4, h5, h6, h7, h8, h9]
  have hint_E_coord (k : Fin d) : Integrable (fun ω ↦ E ω k) P :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp (hE.integrable one_le_two)
  have hint_E_prod (k l : Fin d) : Integrable (fun ω ↦ E ω k * E ω l) P :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hE).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) l).comp_memLp' hE)
  have hint_X2 (r : Fin b) (a₁ a₂ : Fin d) : Integrable (fun ω ↦ X r ω a₁ * X r ω a₂) P := by
    have h2 := integrable_prod_eval_multivariateGaussian_zero H
      (Finset.univ : Finset (Fin 2)) ![a₁, a₂]
    have hp : (fun x : EuclideanSpace ℝ (Fin d) ↦ x a₁ * x a₂) =
        fun x ↦ ∏ u ∈ (Finset.univ : Finset (Fin 2)), x (![a₁, a₂] u) := by
      ext x; simp [Fin.prod_univ_two]
    rw [← hp] at h2
    exact (hLaw r).integrable_comp (h2.comp_fst (ν := μEps))
  have hint_X4 (r : Fin b) (a₁ a₂ a₃ a₄ : Fin d) :
      Integrable (fun ω ↦ X r ω a₁ * X r ω a₂ * (X r ω a₃ * X r ω a₄)) P := by
    have h4 := integrable_prod_eval_multivariateGaussian_zero H
      (Finset.univ : Finset (Fin 4)) ![a₁, a₂, a₃, a₄]
    have hp : (fun x : EuclideanSpace ℝ (Fin d) ↦ x a₁ * x a₂ * (x a₃ * x a₄)) =
        fun x ↦ ∏ u ∈ (Finset.univ : Finset (Fin 4)), x (![a₁, a₂, a₃, a₄] u) := by
      ext x; simp [Fin.prod_univ_four, mul_assoc]
    rw [← hp] at h4
    exact (hLaw r).integrable_comp (h4.comp_fst (ν := μEps))
  have hint_EpsX (r : Fin b) (a : Fin d) : Integrable (fun ω ↦ Eps r ω * X r ω a) P := by
    have hX := IsGaussian.integrable_dual μX (EuclideanSpace.proj (𝕜 := ℝ) a)
    have hEps := (memLp_id_gaussianReal 2 (μ := 0) (v := Real.toNNReal σSq)).integrable one_le_two
    have hc : (fun ω ↦ Eps r ω * X r ω a) =
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 a * z.2) ∘ (fun ω ↦ (X r ω, Eps r ω)) := by
      ext ω; simp [mul_comm]
    rw [hc]; exact (hLaw r).integrable_comp (hX.mul_prod hEps)
  have hint_EpsX3 (r : Fin b) (a₁ a₂ a₃ : Fin d) :
      Integrable (fun ω ↦ Eps r ω * (X r ω a₁ * X r ω a₂ * X r ω a₃)) P := by
    have hX3 := integrable_prod_eval_multivariateGaussian_zero H
      (Finset.univ : Finset (Fin 3)) ![a₁, a₂, a₃]
    have hEps := (memLp_id_gaussianReal 2 (μ := 0) (v := Real.toNNReal σSq)).integrable one_le_two
    have hc : (fun ω ↦ Eps r ω * (X r ω a₁ * X r ω a₂ * X r ω a₃)) =
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (∏ u ∈ (Finset.univ : Finset (Fin 3)), z.1 (![a₁, a₂, a₃] u)) * z.2) ∘
          (fun ω ↦ (X r ω, Eps r ω)) := by
      ext ω; simp [Fin.prod_univ_three]; ring
    rw [hc]; exact (hLaw r).integrable_comp (hX3.mul_prod hEps)
  have hint_Eps2X2 (r : Fin b) :
      Integrable (fun ω ↦ (Eps r ω) ^ 2 * (X r ω i * X r ω j)) P := by
    have hX2 := integrable_prod_eval_multivariateGaussian_zero H
      (Finset.univ : Finset (Fin 2)) ![i, j]
    have hEps2 : Integrable (fun e : ℝ ↦ e ^ 2) μEps :=
      (memLp_id_gaussianReal 2 (μ := 0) (v := Real.toNNReal σSq)).integrable_sq
    have hc : (fun ω ↦ (Eps r ω) ^ 2 * (X r ω i * X r ω j)) =
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (∏ u ∈ (Finset.univ : Finset (Fin 2)), z.1 (![i, j] u)) * z.2 ^ 2) ∘
          (fun ω ↦ (X r ω, Eps r ω)) := by
      ext ω; simp [Fin.prod_univ_two]; ring
    rw [hc]; exact (hLaw r).integrable_comp (hX2.mul_prod hEps2)
  have hint_X2_pair (r₁ r₂ : Fin b) (k l : Fin d) :
      Integrable (fun ω ↦ X r₁ ω k * X r₁ ω i * (X r₂ ω l * X r₂ ω j)) P := by
    by_cases hr : r₁ = r₂
    · subst hr; exact hint_X4 r₁ k i l j
    · exact indepFun_comp_integrable_mul_fwd (hPairIndep hr)
        (φ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 k * z.1 i)
        (ψ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 l * z.1 j)
        (by fun_prop) (by fun_prop) (hint_X2 r₁ k i) (hint_X2 r₂ l j)
  have hint_EpsX_pair (r₁ r₂ : Fin b) (k : Fin d) :
      Integrable (fun ω ↦ Eps r₂ ω * (X r₁ ω k * X r₁ ω i * X r₂ ω j)) P := by
    by_cases hr : r₁ = r₂
    · subst hr; exact hint_EpsX3 r₁ k i j
    · have heq : (fun ω ↦ Eps r₂ ω * (X r₁ ω k * X r₁ ω i * X r₂ ω j)) =
          fun ω ↦ (X r₁ ω k * X r₁ ω i) * (Eps r₂ ω * X r₂ ω j) := by ext ω; ring
      rw [heq]
      exact indepFun_comp_integrable_mul_fwd (hPairIndep hr)
        (φ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 k * z.1 i)
        (ψ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.2 * z.1 j)
        (by fun_prop) (by fun_prop) (hint_X2 r₁ k i) (hint_EpsX r₂ j)
  have hint_EpsX_pair' (r₁ r₂ : Fin b) (k : Fin d) :
      Integrable (fun ω ↦ Eps r₁ ω * (X r₁ ω i * X r₂ ω k * X r₂ ω j)) P := by
    by_cases hr : r₁ = r₂
    · subst hr; exact hint_EpsX3 r₁ i k j
    · have heq : (fun ω ↦ Eps r₁ ω * (X r₁ ω i * X r₂ ω k * X r₂ ω j)) =
          fun ω ↦ (Eps r₁ ω * X r₁ ω i) * (X r₂ ω k * X r₂ ω j) := by ext ω; ring
      rw [heq]
      exact indepFun_comp_integrable_mul_fwd (hPairIndep hr)
        (φ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.2 * z.1 i)
        (ψ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 k * z.1 j)
        (by fun_prop) (by fun_prop) (hint_EpsX r₁ i) (hint_X2 r₂ k j)
  have hint_t9_term (r₁ r₂ : Fin b) :
      Integrable (fun ω ↦ c ^ 2 * ((Eps r₁ ω * X r₁ ω i) * (Eps r₂ ω * X r₂ ω j))) P := by
    by_cases hr : r₁ = r₂
    · subst hr
      have heq : (fun ω ↦ c ^ 2 * ((Eps r₁ ω * X r₁ ω i) * (Eps r₁ ω * X r₁ ω j))) =
          fun ω ↦ c ^ 2 * ((Eps r₁ ω) ^ 2 * (X r₁ ω i * X r₁ ω j)) := by ext ω; ring
      rw [heq]; exact (hint_Eps2X2 r₁).const_mul (c ^ 2)
    · exact (indepFun_comp_integrable_mul_fwd (hPairIndep hr)
        (φ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.2 * z.1 i)
        (ψ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.2 * z.1 j)
        (by fun_prop) (by fun_prop)
        (hint_EpsX r₁ i) (hint_EpsX r₂ j)).const_mul (c ^ 2)
  have hi1 : Integrable t1 P := hint_E_prod i j
  have hi2 : Integrable t2 P := integrable_sum_of_integrable Finset.univ fun r _ ↦
    integrable_sum_of_integrable Finset.univ fun k _ ↦
      indepFun_comp_integrable_mul_symm hindepE
        (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦ c * ((g r).1 k * (g r).1 j))
        (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e i * e k)
        (by fun_prop) (by fun_prop)
        (hint_E_prod i k) ((hint_X2 r k j).const_mul c)
  have hi3 : Integrable t3 P := integrable_sum_of_integrable Finset.univ fun r _ ↦
    integrable_sum_of_integrable Finset.univ fun k _ ↦
      indepFun_comp_integrable_mul_symm hindepE
        (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦ c * ((g r).1 k * (g r).1 i))
        (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k * e j)
        (by fun_prop) (by fun_prop)
        (hint_E_prod k j) ((hint_X2 r k i).const_mul c)
  have hi4 : Integrable t4 P := integrable_sum_of_integrable Finset.univ fun r₁ _ ↦
    integrable_sum_of_integrable Finset.univ fun r₂ _ ↦
      integrable_sum_of_integrable Finset.univ fun k _ ↦
        integrable_sum_of_integrable Finset.univ fun l _ ↦
          indepFun_comp_integrable_mul_symm hindepE
            (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦
              c ^ 2 * ((g r₁).1 k * (g r₁).1 i * ((g r₂).1 l * (g r₂).1 j)))
            (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k * e l)
            (by fun_prop) (by fun_prop)
            (hint_E_prod k l) ((hint_X2_pair r₁ r₂ k l).const_mul (c ^ 2))
  have hi5 : Integrable t5 P := integrable_sum_of_integrable Finset.univ fun r _ ↦
    indepFun_comp_integrable_mul_symm hindepE
      (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦ c * ((g r).2 * (g r).1 j))
      (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e i)
      (by fun_prop) (by fun_prop)
      (hint_E_coord i) ((hint_EpsX r j).const_mul c)
  have hi6 : Integrable t6 P := integrable_sum_of_integrable Finset.univ fun r _ ↦
    indepFun_comp_integrable_mul_symm hindepE
      (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦ c * ((g r).2 * (g r).1 i))
      (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e j)
      (by fun_prop) (by fun_prop)
      (hint_E_coord j) ((hint_EpsX r i).const_mul c)
  have hi7 : Integrable t7 P := integrable_sum_of_integrable Finset.univ fun r₁ _ ↦
    integrable_sum_of_integrable Finset.univ fun r₂ _ ↦
      integrable_sum_of_integrable Finset.univ fun k _ ↦
        indepFun_comp_integrable_mul_symm hindepE
          (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦
            c ^ 2 * ((g r₂).2 * ((g r₁).1 k * (g r₁).1 i * (g r₂).1 j)))
          (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k)
          (by fun_prop) (by fun_prop)
          (hint_E_coord k) ((hint_EpsX_pair r₁ r₂ k).const_mul (c ^ 2))
  have hi8 : Integrable t8 P := integrable_sum_of_integrable Finset.univ fun r₁ _ ↦
    integrable_sum_of_integrable Finset.univ fun r₂ _ ↦
      integrable_sum_of_integrable Finset.univ fun k _ ↦
        indepFun_comp_integrable_mul_symm hindepE
          (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦
            c ^ 2 * ((g r₁).2 * ((g r₁).1 i * (g r₂).1 k * (g r₂).1 j)))
          (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k)
          (by fun_prop) (by fun_prop)
          (hint_E_coord k) ((hint_EpsX_pair' r₁ r₂ k).const_mul (c ^ 2))
  have hi9 : Integrable t9 P := integrable_sum_of_integrable Finset.univ fun r₁ _ ↦
    integrable_sum_of_integrable Finset.univ fun r₂ _ ↦ hint_t9_term r₁ r₂
  rw [hprod_expand,
    integral_add (f := fun ω ↦ t1 ω - t2 ω - t3 ω + t4 ω + t5 ω + t6 ω - t7 ω - t8 ω) (g := t9)
      (((((((hi1.sub hi2).sub hi3).add hi4).add hi5).add hi6).sub hi7).sub hi8) hi9,
    integral_sub (f := fun ω ↦ t1 ω - t2 ω - t3 ω + t4 ω + t5 ω + t6 ω - t7 ω) (g := t8)
      ((((((hi1.sub hi2).sub hi3).add hi4).add hi5).add hi6).sub hi7) hi8,
    integral_sub (f := fun ω ↦ t1 ω - t2 ω - t3 ω + t4 ω + t5 ω + t6 ω) (g := t7)
      (((((hi1.sub hi2).sub hi3).add hi4).add hi5).add hi6) hi7,
    integral_add (f := fun ω ↦ t1 ω - t2 ω - t3 ω + t4 ω + t5 ω) (g := t6)
      ((((hi1.sub hi2).sub hi3).add hi4).add hi5) hi6,
    integral_add (f := fun ω ↦ t1 ω - t2 ω - t3 ω + t4 ω) (g := t5)
      (((hi1.sub hi2).sub hi3).add hi4) hi5,
    integral_add (f := fun ω ↦ t1 ω - t2 ω - t3 ω) (g := t4)
      ((hi1.sub hi2).sub hi3) hi4,
    integral_sub (f := fun ω ↦ t1 ω - t2 ω) (g := t3) (hi1.sub hi2) hi3,
    integral_sub (f := t1) (g := t2) hi1 hi2]
  have hE_indep_prod (k l : Fin d) {g : (Fin b → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ}
      (hg_meas : Measurable g) (hg_int : Integrable (fun ω ↦ g (fun r ↦ (X r ω, Eps r ω))) P) :
      ∫ ω, (E ω k * E ω l) * g (fun r ↦ (X r ω, Eps r ω)) ∂P =
        S k l * ∫ ω, g (fun r ↦ (X r ω, Eps r ω)) ∂P :=
    indepFun_comp_integral_mul_symm hindepE
      (φ := g) (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k * e l) hg_meas (by fun_prop)
      (hint_E_prod k l).aestronglyMeasurable hg_int.aestronglyMeasurable
  have hE1_indep_prod (k : Fin d) {g : (Fin b → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ}
      (hg_meas : Measurable g) (hg_int : Integrable (fun ω ↦ g (fun r ↦ (X r ω, Eps r ω))) P) :
      ∫ ω, E ω k * g (fun r ↦ (X r ω, Eps r ω)) ∂P =
        (∫ ω, E ω k ∂P) * ∫ ω, g (fun r ↦ (X r ω, Eps r ω)) ∂P :=
    indepFun_comp_integral_mul_symm hindepE
      (φ := g) (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k) hg_meas (by fun_prop)
      (hint_E_coord k).aestronglyMeasurable hg_int.aestronglyMeasurable
  have hexp_X2 (r : Fin b) (a₁ a₂ : Fin d) : ∫ ω, X r ω a₁ * X r ω a₂ ∂P = H a₁ a₂ := by
    have hc : (fun ω ↦ X r ω a₁ * X r ω a₂) =
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 a₁ * z.1 a₂) ∘ (fun ω ↦ (X r ω, Eps r ω)) :=
      rfl
    rw [hc, (hLaw r).integral_comp (by fun_prop), integral_prod _ (by
      have h2 := integrable_prod_eval_multivariateGaussian_zero H
        (Finset.univ : Finset (Fin 2)) ![a₁, a₂]
      have hp : (fun x : EuclideanSpace ℝ (Fin d) ↦ x a₁ * x a₂) =
          fun x ↦ ∏ u ∈ (Finset.univ : Finset (Fin 2)), x (![a₁, a₂] u) := by
        ext x; simp [Fin.prod_univ_two]
      rw [← hp] at h2; exact h2.comp_fst (ν := μEps))]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    exact integral_coord_mul_multivariateGaussian_zero'' hH a₁ a₂
  have hexp_EpsX (r : Fin b) (a : Fin d) : ∫ ω, Eps r ω * X r ω a ∂P = 0 := by
    have hc : (fun ω ↦ Eps r ω * X r ω a) =
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 a * z.2) ∘ (fun ω ↦ (X r ω, Eps r ω)) := by
      ext ω; simp [mul_comm]
    rw [hc, (hLaw r).integral_comp (by fun_prop),
      integral_prod_mul (f := fun x : EuclideanSpace ℝ (Fin d) ↦ x a) (g := fun e : ℝ ↦ e)]
    simp [integral_id_gaussianReal]
  have hexp_EpsX3 (r : Fin b) (a₁ a₂ a₃ : Fin d) :
      ∫ ω, Eps r ω * (X r ω a₁ * X r ω a₂ * X r ω a₃) ∂P = 0 := by
    have hc : (fun ω ↦ Eps r ω * (X r ω a₁ * X r ω a₂ * X r ω a₃)) =
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (z.1 a₁ * z.1 a₂ * z.1 a₃) * z.2) ∘ (fun ω ↦ (X r ω, Eps r ω)) := by
      ext ω; simp [mul_comm]
    rw [hc, (hLaw r).integral_comp (by fun_prop),
      integral_prod_mul (f := fun x : EuclideanSpace ℝ (Fin d) ↦ x a₁ * x a₂ * x a₃)
        (g := fun e : ℝ ↦ e)]
    simp [integral_id_gaussianReal]
  have hexp_Eps2X2 (r : Fin b) : ∫ ω, (Eps r ω) ^ 2 * (X r ω i * X r ω j) ∂P = σSq * H i j := by
    have hc : (fun ω ↦ (Eps r ω) ^ 2 * (X r ω i * X r ω j)) =
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (z.1 i * z.1 j) * z.2 ^ 2) ∘
          (fun ω ↦ (X r ω, Eps r ω)) := by
      ext ω; simp [mul_comm]
    rw [hc, (hLaw r).integral_comp (by fun_prop),
      integral_prod_mul (f := fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j)
        (g := fun e : ℝ ↦ e ^ 2)]
    have hEps2 : ∫ e : ℝ, e ^ 2 ∂μEps = σSq := by
      have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := Real.toNNReal σSq)
      rw [variance_eq_sub (memLp_id_gaussianReal 2 (μ := 0) (v := Real.toNNReal σSq))] at hv
      have hcoe : (Real.toNNReal σSq : ℝ) = σSq := Real.coe_toNNReal σSq hσ
      simpa [μEps, integral_id_gaussianReal, Pi.pow_apply, hcoe] using hv
    rw [integral_coord_mul_multivariateGaussian_zero'' hH i j, hEps2, mul_comm]
  have hterm2 : ∫ ω, t2 ω ∂P = η * (S * H) i j := by
    dsimp only [t2]
    rw [integral_sum_of_integrable Finset.univ fun r _ ↦
      integrable_sum_of_integrable Finset.univ fun k _ ↦
        indepFun_comp_integrable_mul_symm hindepE
          (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦ c * ((g r).1 k * (g r).1 j))
          (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e i * e k)
          (by fun_prop) (by fun_prop)
          (hint_E_prod i k) ((hint_X2 r k j).const_mul c)]
    have hrow (r : Fin b) :
        (∑ k : Fin d, ∫ ω, (E ω i * E ω k) * (c * (X r ω k * X r ω j)) ∂P) =
          c * (S * H) i j := by
      dsimp only [S]
      simp only [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hE_indep_prod i k
          (g := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦ c * ((g r).1 k * (g r).1 j))
          (by fun_prop) ((hint_X2 r k j).const_mul c),
        integral_const_mul, hexp_X2]
      ring
    have hsum_r :
        (∑ r : Fin b, ∫ ω, ∑ k : Fin d, (E ω i * E ω k) * (c * (X r ω k * X r ω j)) ∂P) =
          ∑ r : Fin b, c * (S * H) i j := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_sum_of_integrable Finset.univ fun k _ ↦
        indepFun_comp_integrable_mul_symm hindepE
          (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦ c * ((g r).1 k * (g r).1 j))
          (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e i * e k)
          (by fun_prop) (by fun_prop)
          (hint_E_prod i k) ((hint_X2 r k j).const_mul c), hrow r]
    rw [hsum_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [c]
    field_simp
  have hterm3 : ∫ ω, t3 ω ∂P = η * (H * S) i j := by
    have hH_symm : ∀ k : Fin d, H k i = H i k := fun k ↦ hH.isHermitian.apply i k
    dsimp only [t3]
    rw [integral_sum_of_integrable Finset.univ fun r _ ↦
      integrable_sum_of_integrable Finset.univ fun k _ ↦
        indepFun_comp_integrable_mul_symm hindepE
          (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦ c * ((g r).1 k * (g r).1 i))
          (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k * e j)
          (by fun_prop) (by fun_prop)
          (hint_E_prod k j) ((hint_X2 r k i).const_mul c)]
    have hrow (r : Fin b) :
        (∑ k : Fin d, ∫ ω, (E ω k * E ω j) * (c * (X r ω k * X r ω i)) ∂P) =
          c * (H * S) i j := by
      dsimp only [S]
      simp only [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hE_indep_prod k j
          (g := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦ c * ((g r).1 k * (g r).1 i))
          (by fun_prop) ((hint_X2 r k i).const_mul c),
        integral_const_mul, hexp_X2, hH_symm]
      ring
    have hsum_r :
        (∑ r : Fin b, ∫ ω, ∑ k : Fin d, (E ω k * E ω j) * (c * (X r ω k * X r ω i)) ∂P) =
          ∑ r : Fin b, c * (H * S) i j := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_sum_of_integrable Finset.univ fun k _ ↦
        indepFun_comp_integrable_mul_symm hindepE
          (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦ c * ((g r).1 k * (g r).1 i))
          (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k * e j)
          (by fun_prop) (by fun_prop)
          (hint_E_prod k j) ((hint_X2 r k i).const_mul c), hrow r]
    rw [hsum_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [c]
    field_simp
  have hterm4 :
      ∫ ω, t4 ω ∂P =
        (η ^ 2 * (1 + 1 / (b : ℝ))) * (H * S * H) i j +
          ((η ^ 2 / (b : ℝ)) * (H * S).trace) * H i j := by
    dsimp only [t4]
    rw [integral_sum_of_integrable Finset.univ fun r₁ _ ↦
      integrable_sum_of_integrable Finset.univ fun r₂ _ ↦
        integrable_sum_of_integrable Finset.univ fun k _ ↦
          integrable_sum_of_integrable Finset.univ fun l _ ↦
            indepFun_comp_integrable_mul_symm hindepE
              (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦
                c ^ 2 * ((g r₁).1 k * (g r₁).1 i * ((g r₂).1 l * (g r₂).1 j)))
              (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k * e l)
              (by fun_prop) (by fun_prop)
              (hint_E_prod k l) ((hint_X2_pair r₁ r₂ k l).const_mul (c ^ 2))]
    have hint_push (r₁ r₂ : Fin b) :
        (∫ ω, ∑ k : Fin d, ∑ l : Fin d,
          (E ω k * E ω l) * (c ^ 2 * (X r₁ ω k * X r₁ ω i * (X r₂ ω l * X r₂ ω j))) ∂P) =
        ∑ k : Fin d, ∑ l : Fin d,
          ∫ ω, (E ω k * E ω l) * (c ^ 2 * (X r₁ ω k * X r₁ ω i * (X r₂ ω l * X r₂ ω j))) ∂P := by
      rw [integral_sum_of_integrable Finset.univ fun k _ ↦
        integrable_sum_of_integrable Finset.univ fun l _ ↦
          indepFun_comp_integrable_mul_symm hindepE
            (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦
              c ^ 2 * ((g r₁).1 k * (g r₁).1 i * ((g r₂).1 l * (g r₂).1 j)))
            (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k * e l)
            (by fun_prop) (by fun_prop)
            (hint_E_prod k l) ((hint_X2_pair r₁ r₂ k l).const_mul (c ^ 2))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_sum_of_integrable Finset.univ fun l _ ↦
        indepFun_comp_integrable_mul_symm hindepE
          (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦
            c ^ 2 * ((g r₁).1 k * (g r₁).1 i * ((g r₂).1 l * (g r₂).1 j)))
          (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k * e l)
          (by fun_prop) (by fun_prop)
          (hint_E_prod k l) ((hint_X2_pair r₁ r₂ k l).const_mul (c ^ 2))]
    have hpush_r2 (r₁ : Fin b) :
        (∫ ω, ∑ r₂ : Fin b, ∑ k : Fin d, ∑ l : Fin d,
          (E ω k * E ω l) * (c ^ 2 * (X r₁ ω k * X r₁ ω i * (X r₂ ω l * X r₂ ω j))) ∂P) =
        ∑ r₂ : Fin b, ∑ k : Fin d, ∑ l : Fin d,
          ∫ ω, (E ω k * E ω l) * (c ^ 2 * (X r₁ ω k * X r₁ ω i * (X r₂ ω l * X r₂ ω j))) ∂P := by
      rw [integral_sum_of_integrable Finset.univ fun r₂ _ ↦
        integrable_sum_of_integrable Finset.univ fun k _ ↦
          integrable_sum_of_integrable Finset.univ fun l _ ↦
            indepFun_comp_integrable_mul_symm hindepE
              (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦
                c ^ 2 * ((g r₁).1 k * (g r₁).1 i * ((g r₂).1 l * (g r₂).1 j)))
              (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k * e l)
              (by fun_prop) (by fun_prop)
              (hint_E_prod k l) ((hint_X2_pair r₁ r₂ k l).const_mul (c ^ 2))]
      exact Finset.sum_congr rfl fun r₂ _ ↦ hint_push r₁ r₂
    simp_rw [hpush_r2]
    have hdiag (r : Fin b) :
        (∑ k : Fin d, ∑ l : Fin d,
          ∫ ω, (E ω k * E ω l) * (c ^ 2 * (X r ω k * X r ω i * (X r ω l * X r ω j))) ∂P) =
        c ^ 2 * (2 * (H * S * H) i j + (H * S).trace * H i j) := by
      dsimp only [S]
      have hexp4 (k l : Fin d) :
          ∫ ω, X r ω k * X r ω i * (X r ω l * X r ω j) ∂P =
            ∫ x : EuclideanSpace ℝ (Fin d), x k * x l * (x i * x j) ∂μX := by
        have hc : (fun ω ↦ X r ω k * X r ω i * (X r ω l * X r ω j)) =
            (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 k * z.1 l * (z.1 i * z.1 j)) ∘
              (fun ω ↦ (X r ω, Eps r ω)) := by ext ω; simp; ring
        rw [hc, (hLaw r).integral_comp (by fun_prop), integral_prod _ (by
          have h4 := integrable_prod_eval_multivariateGaussian_zero H
            (Finset.univ : Finset (Fin 4)) ![k, l, i, j]
          have hp : (fun x : EuclideanSpace ℝ (Fin d) ↦ x k * x l * (x i * x j)) =
              fun x ↦ ∏ u ∈ (Finset.univ : Finset (Fin 4)), x (![k, l, i, j] u) := by
            ext x; simp [Fin.prod_univ_four, mul_assoc]
          rw [← hp] at h4; exact h4.comp_fst (ν := μEps))]
        simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
        rfl
      have hint_mu (k l : Fin d) :
          Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ S k l * (x k * x l * (x i * x j))) μX := by
        have h4 := integrable_prod_eval_multivariateGaussian_zero H
          (Finset.univ : Finset (Fin 4)) ![k, l, i, j]
        have hp : (fun x : EuclideanSpace ℝ (Fin d) ↦ x k * x l * (x i * x j)) =
            fun x ↦ ∏ u ∈ (Finset.univ : Finset (Fin 4)), x (![k, l, i, j] u) := by
          ext x; simp [Fin.prod_univ_four, mul_assoc]
        rw [← hp] at h4; exact h4.const_mul (S k l)
      have h4id := integral_quadForm_mul_mul_multivariateGaussian_zero hH hS_symm i j
      have hquad_exp :
          (fun x : EuclideanSpace ℝ (Fin d) ↦ (x.ofLp ⬝ᵥ (S *ᵥ x.ofLp)) * (x i * x j)) =
            fun x ↦ ∑ k : Fin d, ∑ l : Fin d, S k l * (x k * x l * (x i * x j)) := by
        ext x
        simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hquad_exp, integral_sum_of_integrable Finset.univ fun k _ ↦
        integrable_sum_of_integrable Finset.univ fun l _ ↦ hint_mu k l] at h4id
      simp_rw [integral_sum_of_integrable Finset.univ fun l _ ↦ hint_mu _ l,
        integral_const_mul] at h4id
      have hsum_eq :
          (∑ k : Fin d, ∑ l : Fin d,
            ∫ ω, (E ω k * E ω l) * (c ^ 2 * (X r ω k * X r ω i * (X r ω l * X r ω j))) ∂P) =
          c ^ 2 * ∑ k : Fin d, ∑ l : Fin d, S k l *
            ∫ x : EuclideanSpace ℝ (Fin d), x k * x l * (x i * x j) ∂μX := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hE_indep_prod k l
            (g := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦
              c ^ 2 * ((g r).1 k * (g r).1 i * ((g r).1 l * (g r).1 j)))
            (by fun_prop) ((hint_X2_pair r r k l).const_mul (c ^ 2)),
          integral_const_mul, hexp4]
        ring
      rw [hsum_eq, h4id]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hoff {r₁ r₂ : Fin b} (hr : r₁ ≠ r₂) :
        (∑ k : Fin d, ∑ l : Fin d,
          ∫ ω, (E ω k * E ω l) * (c ^ 2 * (X r₁ ω k * X r₁ ω i * (X r₂ ω l * X r₂ ω j))) ∂P) =
        c ^ 2 * (H * S * H) i j := by
      have hH_symm : ∀ k : Fin d, H k i = H i k := fun k ↦ hH.isHermitian.apply i k
      have hexp_off (k l : Fin d) :
          ∫ ω, X r₁ ω k * X r₁ ω i * (X r₂ ω l * X r₂ ω j) ∂P = H i k * H l j := by
        rw [indepFun_comp_integral_mul_fwd (hPairIndep hr)
            (φ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 k * z.1 i)
            (ψ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 l * z.1 j)
            (by fun_prop) (by fun_prop) (hint_X2 r₁ k i).aestronglyMeasurable
            (hint_X2 r₂ l j).aestronglyMeasurable,
          hexp_X2, hexp_X2, hH_symm]
      have hsum_eq :
          (∑ k : Fin d, ∑ l : Fin d,
            ∫ ω, (E ω k * E ω l) * (c ^ 2 * (X r₁ ω k * X r₁ ω i * (X r₂ ω l * X r₂ ω j))) ∂P) =
          c ^ 2 * ∑ k : Fin d, ∑ l : Fin d, H i k * S k l * H l j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hE_indep_prod k l
            (g := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦
              c ^ 2 * ((g r₁).1 k * (g r₁).1 i * ((g r₂).1 l * (g r₂).1 j)))
            (by fun_prop) ((hint_X2_pair r₁ r₂ k l).const_mul (c ^ 2)),
          integral_const_mul, hexp_off]
        ring
      rw [hsum_eq]
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hsplit_r (r₁ : Fin b) :
        (∑ r₂ : Fin b, ∑ k : Fin d, ∑ l : Fin d,
          ∫ ω, (E ω k * E ω l) * (c ^ 2 * (X r₁ ω k * X r₁ ω i * (X r₂ ω l * X r₂ ω j))) ∂P) =
        c ^ 2 * (2 * (H * S * H) i j + (H * S).trace * H i j) +
          ((b : ℝ) - 1) * (c ^ 2 * (H * S * H) i j) := by
      have hdecomp :
          (∑ r₂ : Fin b, ∑ k : Fin d, ∑ l : Fin d,
            ∫ ω, (E ω k * E ω l) * (c ^ 2 * (X r₁ ω k * X r₁ ω i * (X r₂ ω l * X r₂ ω j))) ∂P) =
          (∑ r₂ : Fin b, if r₂ = r₁ then
              c ^ 2 * (2 * (H * S * H) i j + (H * S).trace * H i j) else 0) +
            (∑ r₂ : Fin b, if r₂ ≠ r₁ then c ^ 2 * (H * S * H) i j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
        by_cases hr : r₂ = r₁
        · subst hr; simp [hdiag r₂]
        · simp [hr, hoff (Ne.symm hr)]
      rw [hdecomp, Finset.sum_eq_single r₁ (fun r₂ _ hr ↦ by simp [hr])
        (fun h ↦ absurd (Finset.mem_univ r₁) h)]
      simp only [↓reduceIte]
      have hcard_ne : (∑ r₂ : Fin b, if r₂ ≠ r₁ then c ^ 2 * (H * S * H) i j else 0) =
          ((b : ℝ) - 1) * (c ^ 2 * (H * S * H) i j) := by
        have htot : (∑ r₂ : Fin b, c ^ 2 * (H * S * H) i j) =
            (∑ r₂ : Fin b, if r₂ = r₁ then c ^ 2 * (H * S * H) i j else 0) +
              (∑ r₂ : Fin b, if r₂ ≠ r₁ then c ^ 2 * (H * S * H) i j else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r₂ _ ↦ by by_cases hr₂ : r₂ = r₁ <;> simp [hr₂]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.sum_eq_single r₁ (fun r₂ _ hr ↦ by simp [hr])
            (fun h ↦ absurd (Finset.mem_univ r₁) h)] at htot
        simp only [↓reduceIte] at htot
        linarith
      rw [hcard_ne]
    simp_rw [hsplit_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [c]
    field_simp
    ring
  have hterm5 : ∫ ω, t5 ω ∂P = 0 := by
    dsimp only [t5]
    rw [integral_sum_of_integrable Finset.univ fun r _ ↦
      indepFun_comp_integrable_mul_symm hindepE
        (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦ c * ((g r).2 * (g r).1 j))
        (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e i)
        (by fun_prop) (by fun_prop)
        (hint_E_coord i) ((hint_EpsX r j).const_mul c)]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [hE1_indep_prod i
        (g := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦ c * ((g r).2 * (g r).1 j))
        (by fun_prop) ((hint_EpsX r j).const_mul c),
      integral_const_mul, hexp_EpsX, mul_zero, mul_zero]
  have hterm6 : ∫ ω, t6 ω ∂P = 0 := by
    dsimp only [t6]
    rw [integral_sum_of_integrable Finset.univ fun r _ ↦
      indepFun_comp_integrable_mul_symm hindepE
        (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦ c * ((g r).2 * (g r).1 i))
        (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e j)
        (by fun_prop) (by fun_prop)
        (hint_E_coord j) ((hint_EpsX r i).const_mul c)]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [hE1_indep_prod j
        (g := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦ c * ((g r).2 * (g r).1 i))
        (by fun_prop) ((hint_EpsX r i).const_mul c),
      integral_const_mul, hexp_EpsX, mul_zero, mul_zero]
  have hterm7 : ∫ ω, t7 ω ∂P = 0 := by
    dsimp only [t7]
    rw [integral_sum_of_integrable Finset.univ fun r₁ _ ↦
      integrable_sum_of_integrable Finset.univ fun r₂ _ ↦
        integrable_sum_of_integrable Finset.univ fun k _ ↦
          indepFun_comp_integrable_mul_symm hindepE
            (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦
              c ^ 2 * ((g r₂).2 * ((g r₁).1 k * (g r₁).1 i * (g r₂).1 j)))
            (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k)
            (by fun_prop) (by fun_prop)
            (hint_E_coord k) ((hint_EpsX_pair r₁ r₂ k).const_mul (c ^ 2))]
    refine Finset.sum_eq_zero fun r₁ _ ↦ ?_
    rw [integral_sum_of_integrable Finset.univ fun r₂ _ ↦
      integrable_sum_of_integrable Finset.univ fun k _ ↦
        indepFun_comp_integrable_mul_symm hindepE
          (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦
            c ^ 2 * ((g r₂).2 * ((g r₁).1 k * (g r₁).1 i * (g r₂).1 j)))
          (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k)
          (by fun_prop) (by fun_prop)
          (hint_E_coord k) ((hint_EpsX_pair r₁ r₂ k).const_mul (c ^ 2))]
    refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
    rw [integral_sum_of_integrable Finset.univ fun k _ ↦
      indepFun_comp_integrable_mul_symm hindepE
        (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦
          c ^ 2 * ((g r₂).2 * ((g r₁).1 k * (g r₁).1 i * (g r₂).1 j)))
        (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k)
        (by fun_prop) (by fun_prop)
        (hint_E_coord k) ((hint_EpsX_pair r₁ r₂ k).const_mul (c ^ 2))]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hE1_indep_prod k
        (g := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦
          c ^ 2 * ((g r₂).2 * ((g r₁).1 k * (g r₁).1 i * (g r₂).1 j)))
        (by fun_prop) ((hint_EpsX_pair r₁ r₂ k).const_mul (c ^ 2)),
      integral_const_mul]
    have hexp0 : ∫ ω, Eps r₂ ω * (X r₁ ω k * X r₁ ω i * X r₂ ω j) ∂P = 0 := by
      by_cases hr : r₁ = r₂
      · subst hr; exact hexp_EpsX3 r₁ k i j
      · have heq : (fun ω ↦ Eps r₂ ω * (X r₁ ω k * X r₁ ω i * X r₂ ω j)) =
            fun ω ↦ (X r₁ ω k * X r₁ ω i) * (Eps r₂ ω * X r₂ ω j) := by ext ω; ring
        rw [heq, indepFun_comp_integral_mul_fwd (hPairIndep hr)
            (φ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 k * z.1 i)
            (ψ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.2 * z.1 j)
            (by fun_prop) (by fun_prop) (hint_X2 r₁ k i).aestronglyMeasurable
            (hint_EpsX r₂ j).aestronglyMeasurable,
          hexp_EpsX, mul_zero]
    rw [hexp0, mul_zero, mul_zero]
  have hterm8 : ∫ ω, t8 ω ∂P = 0 := by
    dsimp only [t8]
    rw [integral_sum_of_integrable Finset.univ fun r₁ _ ↦
      integrable_sum_of_integrable Finset.univ fun r₂ _ ↦
        integrable_sum_of_integrable Finset.univ fun k _ ↦
          indepFun_comp_integrable_mul_symm hindepE
            (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦
              c ^ 2 * ((g r₁).2 * ((g r₁).1 i * (g r₂).1 k * (g r₂).1 j)))
            (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k)
            (by fun_prop) (by fun_prop)
            (hint_E_coord k) ((hint_EpsX_pair' r₁ r₂ k).const_mul (c ^ 2))]
    refine Finset.sum_eq_zero fun r₁ _ ↦ ?_
    rw [integral_sum_of_integrable Finset.univ fun r₂ _ ↦
      integrable_sum_of_integrable Finset.univ fun k _ ↦
        indepFun_comp_integrable_mul_symm hindepE
          (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦
            c ^ 2 * ((g r₁).2 * ((g r₁).1 i * (g r₂).1 k * (g r₂).1 j)))
          (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k)
          (by fun_prop) (by fun_prop)
          (hint_E_coord k) ((hint_EpsX_pair' r₁ r₂ k).const_mul (c ^ 2))]
    refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
    rw [integral_sum_of_integrable Finset.univ fun k _ ↦
      indepFun_comp_integrable_mul_symm hindepE
        (φ := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦
          c ^ 2 * ((g r₁).2 * ((g r₁).1 i * (g r₂).1 k * (g r₂).1 j)))
        (ψ := fun e : EuclideanSpace ℝ (Fin d) ↦ e k)
        (by fun_prop) (by fun_prop)
        (hint_E_coord k) ((hint_EpsX_pair' r₁ r₂ k).const_mul (c ^ 2))]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hE1_indep_prod k
        (g := fun g : Fin b → EuclideanSpace ℝ (Fin d) × ℝ ↦
          c ^ 2 * ((g r₁).2 * ((g r₁).1 i * (g r₂).1 k * (g r₂).1 j)))
        (by fun_prop) ((hint_EpsX_pair' r₁ r₂ k).const_mul (c ^ 2)),
      integral_const_mul]
    have hexp0 : ∫ ω, Eps r₁ ω * (X r₁ ω i * X r₂ ω k * X r₂ ω j) ∂P = 0 := by
      by_cases hr : r₁ = r₂
      · subst hr; exact hexp_EpsX3 r₁ i k j
      · have heq : (fun ω ↦ Eps r₁ ω * (X r₁ ω i * X r₂ ω k * X r₂ ω j)) =
            fun ω ↦ (Eps r₁ ω * X r₁ ω i) * (X r₂ ω k * X r₂ ω j) := by ext ω; ring
        rw [heq, indepFun_comp_integral_mul_fwd (hPairIndep hr)
            (φ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.2 * z.1 i)
            (ψ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 k * z.1 j)
            (by fun_prop) (by fun_prop) (hint_EpsX r₁ i).aestronglyMeasurable
            (hint_X2 r₂ k j).aestronglyMeasurable,
          hexp_EpsX, zero_mul]
    rw [hexp0, mul_zero, mul_zero]
  have hterm9 : ∫ ω, t9 ω ∂P = ((η ^ 2 / (b : ℝ)) * σSq) * H i j := by
    dsimp only [t9]
    rw [integral_sum_of_integrable Finset.univ fun r₁ _ ↦
      integrable_sum_of_integrable Finset.univ fun r₂ _ ↦ hint_t9_term r₁ r₂]
    simp_rw [integral_sum_of_integrable Finset.univ fun r₂ _ ↦ hint_t9_term _ r₂]
    have hrow (r₁ : Fin b) :
        (∑ r₂ : Fin b, ∫ ω, c ^ 2 * ((Eps r₁ ω * X r₁ ω i) * (Eps r₂ ω * X r₂ ω j)) ∂P) =
          c ^ 2 * (σSq * H i j) := by
      rw [Finset.sum_eq_single r₁ (fun r₂ _ hr ↦ ?_) (fun h ↦ absurd (Finset.mem_univ r₁) h)]
      · have heq : (fun ω ↦ c ^ 2 * ((Eps r₁ ω * X r₁ ω i) * (Eps r₁ ω * X r₁ ω j))) =
            fun ω ↦ c ^ 2 * ((Eps r₁ ω) ^ 2 * (X r₁ ω i * X r₁ ω j)) := by ext ω; ring
        rw [heq, integral_const_mul, hexp_Eps2X2]
      · rw [integral_const_mul,
          indepFun_comp_integral_mul_fwd (hPairIndep hr.symm)
            (φ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.2 * z.1 i)
            (ψ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.2 * z.1 j)
            (by fun_prop) (by fun_prop) (hint_EpsX r₁ i).aestronglyMeasurable
            (hint_EpsX r₂ j).aestronglyMeasurable,
          hexp_EpsX, zero_mul, mul_zero]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, c]
    field_simp
  have hterm1 : ∫ ω, t1 ω ∂P = S i j := rfl
  rw [hterm1, hterm2, hterm3, hterm4, hterm5, hterm6, hterm7, hterm8, hterm9]
  simp only [S, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Mini-Batch Diagonal Covariance Recurrence** (`arxiv.tex`, Appendix B, Lemma 5
`\label{lem:gen_batch}`):
$\mathbf{m}_{t+1} = \left[\mathbf{I} - 2\eta\mathbf{\Lambda} + \eta^2(1 + \frac{1}{b})
\mathbf{\Lambda}^2 + \frac{\eta^2}{b}\boldsymbol{\lambda}\boldsymbol{\lambda}^\top\right]
\mathbf{m}_t + \frac{\eta^2}{b}\sigma^2\boldsymbol{\lambda}$. -/
theorem diagVec_rotatedCov_sgdErrorStepBatch {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d b : ℕ} (hb : 0 < b) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) {σSq : ℝ} (hσ : 0 ≤ σSq) (η : ℝ)
    {X : Fin b → Ω → EuclideanSpace ℝ (Fin d)} {Eps : Fin b → Ω → ℝ}
    {E : Ω → EuclideanSpace ℝ (Fin d)}
    (hLaw : ∀ r : Fin b, HasLaw (fun ω ↦ (X r ω, Eps r ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) P)
    (hPairIndep : Pairwise fun r₁ r₂ : Fin b ↦
      IndepFun (fun ω ↦ (X r₁ ω, Eps r₁ ω)) (fun ω ↦ (X r₂ ω, Eps r₂ ω)) P)
    (hindepE : IndepFun (fun ω ↦ fun r : Fin b ↦ (X r ω, Eps r ω)) E P)
    (hE : MemLp E 2 P) :
    let Q := eigenbasisMatrix hH
    let m := diagVec (rotatedCov Q (secondMomentMatrix P E))
    diagVec (rotatedCov Q (secondMomentMatrix P
      (fun ω ↦ sgdErrorStepBatch η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (E ω)))) =
      sgdDiagMatrixBatch (eigvalsH hH) η b *ᵥ m + ((η ^ 2 / (b : ℝ)) * σSq) • eigvalsH hH := by
  intro Q m
  let Λ := Matrix.diagonal (eigvalsH hH)
  let S := secondMomentMatrix P E
  let M := rotatedCov Q S
  have hS_rec := secondMomentMatrix_sgdErrorStepBatch_of_indep hb hH hσ η hLaw hPairIndep hindepE hE
  have hQ_orth1 : Qᵀ * Q = 1 := eigenbasisMatrix_transpose_mul hH
  have hQ_orth2 : Q * Qᵀ = 1 := eigenbasisMatrix_mul_transpose hH
  have hH_spec : H = Q * Λ * Qᵀ := spectral_decomp_H hH
  have hQH : Qᵀ * H = Λ * Qᵀ := by
    rw [hH_spec, ← Matrix.mul_assoc Qᵀ, ← Matrix.mul_assoc Qᵀ, hQ_orth1, Matrix.one_mul]
  have hHQ : H * Q = Q * Λ := by
    rw [hH_spec, Matrix.mul_assoc (Q * Λ), hQ_orth1, Matrix.mul_one]
  have hQHSQ : Qᵀ * (H * S) * Q = Λ * M := by
    calc Qᵀ * (H * S) * Q = (Qᵀ * H) * (S * Q) := by simp only [Matrix.mul_assoc]
      _ = (Λ * Qᵀ) * (S * Q) := by rw [hQH]
      _ = Λ * M := by simp only [M, S, rotatedCov_def, Matrix.mul_assoc]
  have hQSHQ : Qᵀ * (S * H) * Q = M * Λ := by
    calc Qᵀ * (S * H) * Q = (Qᵀ * S) * (H * Q) := by simp only [Matrix.mul_assoc]
      _ = (Qᵀ * S) * (Q * Λ) := by rw [hHQ]
      _ = M * Λ := by simp only [M, S, rotatedCov_def, Matrix.mul_assoc]
  have hQHSHQ : Qᵀ * (H * S * H) * Q = Λ * M * Λ := by
    calc Qᵀ * (H * S * H) * Q = (Qᵀ * H) * S * (H * Q) := by simp only [Matrix.mul_assoc]
      _ = (Λ * Qᵀ) * S * (Q * Λ) := by rw [hQH, hHQ]
      _ = Λ * M * Λ := by simp only [M, S, rotatedCov_def, Matrix.mul_assoc]
  have hQHQ : Qᵀ * H * Q = Λ := by
    calc Qᵀ * H * Q = (Qᵀ * H) * Q := rfl
      _ = (Λ * Qᵀ) * Q := by rw [hQH]
      _ = Λ := by rw [Matrix.mul_assoc, hQ_orth1, Matrix.mul_one]
  have htr_H : (H * S).trace = (Λ * M).trace := by
    have hc : (Qᵀ * (H * S) * Q).trace = (H * S).trace := by
      rw [Matrix.trace_mul_cycle, hQ_orth2, Matrix.one_mul]
    rw [← hc, hQHSQ]
  have hM_rec :
      rotatedCov Q (secondMomentMatrix P
        (fun ω ↦ sgdErrorStepBatch η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (E ω))) =
      M - η • (M * Λ) - η • (Λ * M) + (η ^ 2 * (1 + 1 / (b : ℝ))) • (Λ * M * Λ) +
        ((η ^ 2 / (b : ℝ)) * (Λ * M).trace) • Λ + ((η ^ 2 / (b : ℝ)) * σSq) • Λ := by
    rw [rotatedCov_def, hS_rec]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.mul_smul, hQHSQ, hQSHQ, hQHSHQ, hQHQ, htr_H, M, S, rotatedCov_def]
    abel
  have htr : (Λ * M).trace = eigvalsH hH ⬝ᵥ m := by
    dsimp only [M, S, Λ, m]
    simp only [Matrix.trace, Matrix.diag_apply, dotProduct, diagVec_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  ext j
  rw [diagVec_apply]
  have hML : (M * Λ) j j = m j * eigvalsH hH j := by
    dsimp only [M, S, Λ, m]
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  have hLM : (Λ * M) j j = eigvalsH hH j * m j := by
    dsimp only [M, S, Λ, m]
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  have hLML : (Λ * M * Λ) j j = eigvalsH hH j * m j * eigvalsH hH j := by
    dsimp only [M, S, Λ, m]
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  have hL : Λ j j = eigvalsH hH j := by simp [Λ]
  have hM : M j j = m j := rfl
  have hj := congrFun (congrFun hM_rec j) j
  change (rotatedCov Q (secondMomentMatrix P
    (fun ω ↦ sgdErrorStepBatch η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (E ω)))) j j = _
  rw [hj]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    hM, hML, hLM, hLML, hL, htr, sgdDiagMatrixBatch_apply, Matrix.mulVec, dotProduct,
    Pi.add_apply, Pi.smul_apply]
  have hsum_diag :
      (∑ i : Fin d, ((if j = i then
          1 - 2 * η * eigvalsH hH j + η ^ 2 * (1 + 1 / (b : ℝ)) * eigvalsH hH j ^ 2 else 0) +
        (η ^ 2 / (b : ℝ)) * eigvalsH hH j * eigvalsH hH i) * m i) =
      (1 - 2 * η * eigvalsH hH j + η ^ 2 * (1 + 1 / (b : ℝ)) * eigvalsH hH j ^ 2) * m j +
        ((η ^ 2 / (b : ℝ)) * ∑ i : Fin d, eigvalsH hH i * m i) * eigvalsH hH j := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ i : Fin d, (if j = i then
        1 - 2 * η * eigvalsH hH j + η ^ 2 * (1 + 1 / (b : ℝ)) * eigvalsH hH j ^ 2 else 0) * m i) =
        (1 - 2 * η * eigvalsH hH j + η ^ 2 * (1 + 1 / (b : ℝ)) * eigvalsH hH j ^ 2) * m j := by
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Ne.symm hij])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp
    have h2 : (∑ i : Fin d, (η ^ 2 / (b : ℝ)) * eigvalsH hH j * eigvalsH hH i * m i) =
        ((η ^ 2 / (b : ℝ)) * ∑ i : Fin d, eigvalsH hH i * m i) * eigvalsH hH j := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2]
    ring
  rw [hsum_diag]
  ring

/-- **Mini-Batch Surrogate Matrix Domination** (`arxiv.tex`, Appendix B, eq. (644)):
for any batch size $b \ge 1$ and nonnegative eigenvalues $\boldsymbol{\lambda} \ge 0$,
$\mathbf{A}_b \le (\mathbf{I} - \eta \mathbf{\Lambda})^2 + \frac{2}{b}\eta^2
\boldsymbol{\lambda}\boldsymbol{\lambda}^\top = \mathbf{A}(2/b)$ entrywise. -/
theorem sgdDiagMatrixBatch_le_surrogate {d : ℕ} {eigvals : Fin d → ℝ}
    (heig : ∀ j, 0 ≤ eigvals j) (η : ℝ) {b : ℕ} (hb : 0 < b) (i j : Fin d) :
    sgdDiagMatrixBatch eigvals η b i j ≤
      sgdSurrogateMatrix eigvals (2 / (b : ℝ)) η i j := by
  rw [sgdDiagMatrixBatch_apply, sgdSurrogateMatrix_apply]
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have heq :
        1 - 2 * η * eigvals i + η ^ 2 * (1 + 1 / (b : ℝ)) * eigvals i ^ 2 +
          η ^ 2 / (b : ℝ) * eigvals i * eigvals i =
        (1 - η * eigvals i) ^ 2 + 2 / (b : ℝ) * η ^ 2 * eigvals i * eigvals i := by
      field_simp
      ring
    exact le_of_eq heq
  · simp only [hij, ↓reduceIte, zero_add]
    have hcoeff : η ^ 2 / (b : ℝ) ≤ 2 / (b : ℝ) * η ^ 2 := by
      have h1 : 1 / (b : ℝ) ≤ 2 / (b : ℝ) :=
        div_le_div_of_nonneg_right one_le_two hb_pos.le
      calc η ^ 2 / (b : ℝ) = (1 / (b : ℝ)) * η ^ 2 := by ring
        _ ≤ (2 / (b : ℝ)) * η ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg η)
    calc η ^ 2 / (b : ℝ) * eigvals i * eigvals j
        = (η ^ 2 / (b : ℝ)) * (eigvals i * eigvals j) := by ring
      _ ≤ (2 / (b : ℝ) * η ^ 2) * (eigvals i * eigvals j) :=
        mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (heig i) (heig j))
      _ = 2 / (b : ℝ) * η ^ 2 * eigvals i * eigvals j := by ring

end MiniBatchRecursion

end Papers.arxiv_2506_15535

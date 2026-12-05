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
# Tail-Averaged Population Risk Reduction

Formalizes Section 3.2 of Meterez et al. (`arXiv:2506.15535v1`), reducing the expected
population mean squared error risk of the tail-averaged SGD iterate
$\bar{\mathbf{w}}_{s:s+N} = \frac{1}{N}\sum_{i=s}^{s+N-1} \mathbf{w}_i$ to the linear
diagonal-covariance risk functional
$\frac{1}{\eta N^2} \langle \sum_{i=s}^{s+N-1} \mathbf{m}_i,
\mathbf{1} - (\mathbf{1} - \eta\boldsymbol{\lambda})^N \rangle + \frac{1}{2}\sigma^2$.

## Main declarations

- `crossSecondMomentMatrix_sgdErrorStep1_right`: single-step cross-second-moment propagation
  $\mathbb{E}[\mathbf{e}_{\mathrm{prev}} (\mathbf{e}')^\top] =
  \mathbb{E}[\mathbf{e}_{\mathrm{prev}} \mathbf{e}^\top] (\mathbf{I} - \eta\mathbf{H})$.
- `crossSecondMomentMatrix_sgdErrorIterate1_add`: two-time error cross-covariance
  $\mathbb{E}[\mathbf{e}_i \mathbf{e}_{i+k}^\top] =
  \mathbf{\Sigma}_i (\mathbf{I} - \eta\mathbf{H})^k$.
- `integral_mseRisk_tailAverage_le`: expected risk bound for the tail-averaged SGD iterate
  (eqs. (339)–(367)).
- `integral_mseRisk_tailAverage_le_bias_add_variance`: decomposition into `biasRiskContrib +
  varianceRiskContrib + (1 / 2) * σSq`.

## Source correspondence

- `arxiv.tex` (`arXiv:2506.15535v1`), Section 3.2 (eqs. (335)–(367)).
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

private lemma memLp_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (s : Finset ι) {f : ι → Ω → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma indepFun_comp_integrable_mul {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
    {U : Ω → α} {V : Ω → β} (hUV : IndepFun U V P)
    {φ : α → ℝ} {ψ : β → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hi1 : Integrable (fun ω ↦ ψ (V ω)) P) (hi2 : Integrable (fun ω ↦ φ (U ω)) P) :
    Integrable (fun ω ↦ ψ (V ω) * φ (U ω)) P := by
  have hcomp : IndepFun (fun ω ↦ φ (U ω)) (fun ω ↦ ψ (V ω)) P := hUV.comp hφ hψ
  exact (hcomp.integrable_mul hi2 hi1).congr (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma indepFun_comp_integral_mul {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
    {U : Ω → α} {V : Ω → β} (hUV : IndepFun U V P)
    {φ : α → ℝ} {ψ : β → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hi1 : AEStronglyMeasurable (fun ω ↦ ψ (V ω)) P)
    (hi2 : AEStronglyMeasurable (fun ω ↦ φ (U ω)) P) :
    ∫ ω, ψ (V ω) * φ (U ω) ∂P = (∫ ω, ψ (V ω) ∂P) * ∫ ω, φ (U ω) ∂P := by
  have hcomp : IndepFun (fun ω ↦ φ (U ω)) (fun ω ↦ ψ (V ω)) P := hUV.comp hφ hψ
  have h := hcomp.integral_mul_eq_mul_integral hi2 hi1
  simpa [Pi.mul_apply, mul_comm] using h

private lemma integral_coord_mul_multivariateGaussian_zero' {d : ℕ}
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

/-! ### Section 3.2: Simplification of Tail-Averaged Loss -/

section TailAveragingReduction

/-- Single-step propagation of the cross-second-moment matrix
$\mathbb{E}[\mathbf{e}_{\mathrm{prev}} (\mathbf{e}')^\top] =
\mathbb{E}[\mathbf{e}_{\mathrm{prev}} \mathbf{e}^\top] (\mathbf{I} - \eta \mathbf{H})$
when $(\mathbf{x}, \varepsilon)$ is independent of $(\mathbf{e}_{\mathrm{prev}}, \mathbf{e})$. -/
theorem crossSecondMomentMatrix_sgdErrorStep1_right {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) {σSq : ℝ} (hσ : 0 ≤ σSq) (η : ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Eps : Ω → ℝ}
    {Eprev E : Ω → EuclideanSpace ℝ (Fin d)}
    (hLaw : HasLaw (fun ω ↦ (X ω, Eps ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) P)
    (hindep : IndepFun (fun ω ↦ (X ω, Eps ω)) (fun ω ↦ (Eprev ω, E ω)) P)
    (hEprev : MemLp Eprev 2 P) (hE : MemLp E 2 P) :
    crossSecondMomentMatrix P Eprev (fun ω ↦ sgdErrorStep1 η (X ω) (Eps ω) (E ω)) =
      crossSecondMomentMatrix P Eprev E * (1 - η • H) := by
  let μX := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H
  let μEps := gaussianReal 0 (Real.toNNReal σSq)
  ext a b
  rw [crossSecondMomentMatrix_apply]
  let t1 : Ω → ℝ := fun ω ↦ Eprev ω a * E ω b
  let t2 : Ω → ℝ := fun ω ↦ ∑ k : Fin d, (Eprev ω a * E ω k) * (η * (X ω k * X ω b))
  let t3 : Ω → ℝ := fun ω ↦ Eprev ω a * (η * (Eps ω * X ω b))
  have hexpand :
      (fun ω ↦ Eprev ω a * sgdErrorStep1 η (X ω) (Eps ω) (E ω) b) =
        fun ω ↦ t1 ω - t2 ω + t3 ω := by
    ext ω
    simp only [t1, t2, t3, sgdErrorStep1_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, dotProduct]
    have hsum : η * (∑ k : Fin d, E ω k * X ω k) * X ω b * Eprev ω a =
        ∑ k : Fin d, Eprev ω a * E ω k * (η * (X ω k * X ω b)) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    calc Eprev ω a * (E ω b - η * (∑ k : Fin d, E ω k * X ω k) * X ω b + η * Eps ω * X ω b)
        = Eprev ω a * E ω b - η * (∑ k : Fin d, E ω k * X ω k) * X ω b * Eprev ω a +
            Eprev ω a * (η * (Eps ω * X ω b)) := by ring
      _ = Eprev ω a * E ω b - ∑ k : Fin d, Eprev ω a * E ω k * (η * (X ω k * X ω b)) +
            Eprev ω a * (η * (Eps ω * X ω b)) := by rw [hsum]
  have hint_Eprev (k : Fin d) : Integrable (fun ω ↦ Eprev ω k) P :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp (hEprev.integrable one_le_two)
  have hint_prev_E (k l : Fin d) : Integrable (fun ω ↦ Eprev ω k * E ω l) P :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hEprev).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) l).comp_memLp' hE)
  have hint_X2 (k : Fin d) : Integrable (fun ω ↦ X ω k * X ω b) P := by
    have h2 := integrable_prod_eval_multivariateGaussian_zero H
      (Finset.univ : Finset (Fin 2)) ![k, b]
    have hp : (fun x : EuclideanSpace ℝ (Fin d) ↦ x k * x b) =
        fun x ↦ ∏ u ∈ (Finset.univ : Finset (Fin 2)), x (![k, b] u) := by
      ext x; simp [Fin.prod_univ_two]
    rw [← hp] at h2
    exact hLaw.integrable_comp (h2.comp_fst (ν := μEps))
  have hint_EpsX : Integrable (fun ω ↦ Eps ω * X ω b) P := by
    have hX := IsGaussian.integrable_dual μX (EuclideanSpace.proj (𝕜 := ℝ) b)
    let v : ℝ≥0 := ⟨σSq, hσ⟩
    have hv : Real.toNNReal σSq = v := Subtype.ext (max_eq_left hσ)
    have hEps : Integrable id (gaussianReal 0 v) :=
      (memLp_id_gaussianReal 2 (μ := 0) (v := v)).integrable one_le_two
    rw [← hv] at hEps
    have hc : (fun ω ↦ Eps ω * X ω b) =
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 b * z.2) ∘ (fun ω ↦ (X ω, Eps ω)) := by
      ext ω; simp [mul_comm]
    rw [hc]; exact hLaw.integrable_comp (hX.mul_prod hEps)
  have hint_t2 (k : Fin d) :
      Integrable (fun ω ↦ (Eprev ω a * E ω k) * (η * (X ω k * X ω b))) P :=
    indepFun_comp_integrable_mul hindep
      (φ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ η * (z.1 k * z.1 b))
      (ψ := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 a * p.2 k)
      (by fun_prop) (by fun_prop) (hint_prev_E a k) ((hint_X2 k).const_mul η)
  have hint_t3 : Integrable t3 P :=
    indepFun_comp_integrable_mul hindep
      (φ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ η * (z.2 * z.1 b))
      (ψ := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 a)
      (by fun_prop) (by fun_prop) (hint_Eprev a) (hint_EpsX.const_mul η)
  have hi1 : Integrable t1 P := hint_prev_E a b
  have hi2 : Integrable t2 P := integrable_sum_of_integrable Finset.univ fun k _ ↦ hint_t2 k
  rw [hexpand,
    integral_add (f := fun ω ↦ t1 ω - t2 ω) (g := t3) (hi1.sub hi2) hint_t3,
    integral_sub (f := t1) (g := t2) hi1 hi2]
  dsimp only [t1, t2, t3]
  rw [integral_sum_of_integrable Finset.univ fun k _ ↦ hint_t2 k]
  have hexp_X2 (k : Fin d) : ∫ ω, X ω k * X ω b ∂P = H k b := by
    have hc : (fun ω ↦ X ω k * X ω b) =
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 k * z.1 b) ∘ (fun ω ↦ (X ω, Eps ω)) := rfl
    rw [hc, hLaw.integral_comp (by fun_prop), integral_prod _ (by
      have h2 := integrable_prod_eval_multivariateGaussian_zero H
        (Finset.univ : Finset (Fin 2)) ![k, b]
      have hp : (fun x : EuclideanSpace ℝ (Fin d) ↦ x k * x b) =
          fun x ↦ ∏ u ∈ (Finset.univ : Finset (Fin 2)), x (![k, b] u) := by
        ext x; simp [Fin.prod_univ_two]
      rw [← hp] at h2; exact h2.comp_fst (ν := μEps))]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    exact integral_coord_mul_multivariateGaussian_zero' hH k b
  have hexp_EpsX : ∫ ω, Eps ω * X ω b ∂P = 0 := by
    have hc : (fun ω ↦ Eps ω * X ω b) =
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 b * z.2) ∘ (fun ω ↦ (X ω, Eps ω)) := by
      ext ω; simp [mul_comm]
    rw [hc, hLaw.integral_comp (by fun_prop),
      integral_prod_mul (f := fun x : EuclideanSpace ℝ (Fin d) ↦ x b) (g := fun e : ℝ ↦ e)]
    simp [integral_id_gaussianReal]
  have ht2_val :
      (∑ k : Fin d, ∫ ω, (Eprev ω a * E ω k) * (η * (X ω k * X ω b)) ∂P) =
        (crossSecondMomentMatrix P Eprev E * (η • H)) a b := by
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, crossSecondMomentMatrix_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [indepFun_comp_integral_mul hindep
        (φ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ η * (z.1 k * z.1 b))
        (ψ := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 a * p.2 k)
        (by fun_prop) (by fun_prop) (hint_prev_E a k).aestronglyMeasurable
        ((hint_X2 k).const_mul η).aestronglyMeasurable,
      integral_const_mul, hexp_X2]
  have ht3_val : ∫ ω, Eprev ω a * (η * (Eps ω * X ω b)) ∂P = 0 := by
    rw [indepFun_comp_integral_mul hindep
        (φ := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ η * (z.2 * z.1 b))
        (ψ := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 a)
        (by fun_prop) (by fun_prop) (hint_Eprev a).aestronglyMeasurable
        (hint_EpsX.const_mul η).aestronglyMeasurable,
      integral_const_mul, hexp_EpsX, mul_zero, mul_zero]
  rw [ht2_val, ht3_val, add_zero, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply,
    crossSecondMomentMatrix_apply]

/-- Two-time cross-second-moment identity for single-sample SGD (`arxiv.tex`, eq. (348)):
for any $i$ and $k \ge 0$,
$\mathbb{E}[\mathbf{e}_i \mathbf{e}_{i+k}^\top] =
\mathbf{\Sigma}_i (\mathbf{I} - \eta \mathbf{H})^k$. -/
theorem crossSecondMomentMatrix_sgdErrorIterate1_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) {σSq : ℝ} (hσ : 0 ≤ σSq) (η : ℝ)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Eps : ℕ → Ω → ℝ}
    {e0 : Ω → EuclideanSpace ℝ (Fin d)}
    (hLaw : ∀ t, HasLaw (fun ω ↦ (X t ω, Eps t ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) P)
    (hindep_pair : ∀ i t, i ≤ t →
      IndepFun (fun ω ↦ (X t ω, Eps t ω))
        (fun ω ↦ (sgdErrorIterate1 η (fun s ↦ X s ω) (fun s ↦ Eps s ω) (e0 ω) i,
          sgdErrorIterate1 η (fun s ↦ X s ω) (fun s ↦ Eps s ω) (e0 ω) t)) P)
    (he0 : MemLp e0 2 P) (i k : ℕ) :
    crossSecondMomentMatrix P
      (fun ω ↦ sgdErrorIterate1 η (fun s ↦ X s ω) (fun s ↦ Eps s ω) (e0 ω) i)
      (fun ω ↦ sgdErrorIterate1 η (fun s ↦ X s ω) (fun s ↦ Eps s ω) (e0 ω) (i + k)) =
      secondMomentMatrix P
        (fun ω ↦ sgdErrorIterate1 η (fun s ↦ X s ω) (fun s ↦ Eps s ω) (e0 ω) i) *
        (1 - η • H) ^ k := by
  have hindep_single : ∀ t, IndepFun (fun ω ↦ (X t ω, Eps t ω))
      (fun ω ↦ sgdErrorIterate1 η (fun s ↦ X s ω) (fun s ↦ Eps s ω) (e0 ω) t) P := fun t ↦
    (hindep_pair t t le_rfl).comp measurable_id measurable_snd
  have hmem : ∀ t, MemLp
      (fun ω ↦ sgdErrorIterate1 η (fun s ↦ X s ω) (fun s ↦ Eps s ω) (e0 ω) t) 2 P :=
    memLp_sgdErrorIterate1 hσ η hLaw hindep_single he0
  induction k with
  | zero =>
    ext a b
    simp [crossSecondMomentMatrix_apply, secondMomentMatrix_apply]
  | succ k ih =>
    have hstep := crossSecondMomentMatrix_sgdErrorStep1_right hH hσ η
      (hLaw (i + k)) (hindep_pair i (i + k) (Nat.le_add_right i k)) (hmem i) (hmem (i + k))
    have hidx : i + (k + 1) = (i + k) + 1 := by ring
    rw [hidx]
    change crossSecondMomentMatrix P
      (fun ω ↦ sgdErrorIterate1 η (fun s ↦ X s ω) (fun s ↦ Eps s ω) (e0 ω) i)
      (fun ω ↦ sgdErrorStep1 η (X (i + k) ω) (Eps (i + k) ω)
        (sgdErrorIterate1 η (fun s ↦ X s ω) (fun s ↦ Eps s ω) (e0 ω) (i + k))) = _
    rw [hstep, ih, pow_succ, Matrix.mul_assoc]

private lemma one_sub_smul_H_pow {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (η : ℝ) (m : ℕ) :
    let Q := eigenbasisMatrix hH
    let Λ := Matrix.diagonal (eigvalsH hH)
    (1 - η • H) ^ m = Q * (1 - η • Λ) ^ m * Qᵀ := by
  intro Q Λ
  have hQ1 : Qᵀ * Q = 1 := eigenbasisMatrix_transpose_mul hH
  have hQ2 : Q * Qᵀ = 1 := eigenbasisMatrix_mul_transpose hH
  have hHspec : H = Q * Λ * Qᵀ := spectral_decomp_H hH
  have hbase : 1 - η • H = Q * (1 - η • Λ) * Qᵀ := by
    calc 1 - η • H
        = Q * Qᵀ - η • (Q * Λ * Qᵀ) := by rw [hQ2, hHspec]
      _ = Q * (1 - η • Λ) * Qᵀ := by
        simp [Matrix.mul_sub, Matrix.sub_mul]
  induction m with
  | zero => simp [hQ2]
  | succ m ih =>
    calc (1 - η • H) ^ (m + 1)
        = (1 - η • H) ^ m * (1 - η • H) := pow_succ _ m
      _ = (Q * (1 - η • Λ) ^ m * Qᵀ) * (Q * (1 - η • Λ) * Qᵀ) := by rw [ih, hbase]
      _ = Q * (1 - η • Λ) ^ m * ((Qᵀ * Q) * (1 - η • Λ) * Qᵀ) := by
        simp only [Matrix.mul_assoc]
      _ = Q * ((1 - η • Λ) ^ m * (1 - η • Λ)) * Qᵀ := by
        rw [hQ1, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = Q * (1 - η • Λ) ^ (m + 1) * Qᵀ := by rw [← pow_succ]

private lemma trace_H_one_sub_pow {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {η : ℝ} (hη : 0 < η) (S : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range m, (H * (S * (1 - η • H) ^ k)).trace) =
      (1 / η) * (diagVec (rotatedCov (eigenbasisMatrix hH) S) ⬝ᵥ
        tailRiskProfile (eigvalsH hH) η m) := by
  let Q := eigenbasisMatrix hH
  let Λ := Matrix.diagonal (eigvalsH hH)
  have hQ2 : Q * Qᵀ = 1 := eigenbasisMatrix_mul_transpose hH
  have hgeom : (∑ k ∈ Finset.range m, (1 - η • H) ^ k) * (η • H) = 1 - (1 - η • H) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Matrix.add_mul, ih, pow_succ]
      have h1 : (1 - η • H) ^ m * (1 - η • H) = (1 - η • H) ^ m - (1 - η • H) ^ m * (η • H) := by
        rw [Matrix.mul_sub, Matrix.mul_one]
      rw [h1]
      abel
  have htr1 : η * (∑ k ∈ Finset.range m, (H * (S * (1 - η • H) ^ k)).trace) =
      (S * (1 - (1 - η • H) ^ m)).trace := by
    rw [← Matrix.trace_sum, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_sum]
    have hcyc : (η • (H * ∑ k ∈ Finset.range m, S * (1 - η • H) ^ k)).trace =
        ((∑ k ∈ Finset.range m, S * (1 - η • H) ^ k) * (η • H)).trace := by
      rw [Matrix.trace_mul_comm, Matrix.smul_mul]
    rw [hcyc, ← Finset.mul_sum, Matrix.mul_assoc, hgeom]
  have hpow_rot : 1 - (1 - η • H) ^ m = Q * (1 - (1 - η • Λ) ^ m) * Qᵀ := by
    rw [one_sub_smul_H_pow hH η m]
    calc 1 - Q * (1 - η • Λ) ^ m * Qᵀ
        = Q * Qᵀ - Q * (1 - η • Λ) ^ m * Qᵀ := by rw [hQ2]
      _ = Q * (1 - (1 - η • Λ) ^ m) * Qᵀ := by
        simp [Matrix.mul_sub, Matrix.sub_mul]
  have htr2 : (S * (1 - (1 - η • H) ^ m)).trace =
      (rotatedCov Q S * (1 - (1 - η • Λ) ^ m)).trace := by
    rw [hpow_rot]
    have hcyc : (S * (Q * (1 - (1 - η • Λ) ^ m) * Qᵀ)).trace =
        ((Qᵀ * S * Q) * (1 - (1 - η • Λ) ^ m)).trace := by
      have hassoc : S * (Q * (1 - (1 - η • Λ) ^ m) * Qᵀ) =
          (S * Q * (1 - (1 - η • Λ) ^ m)) * Qᵀ := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hcyc, rotatedCov_def]
  have hsub_diag : 1 - η • Λ = Matrix.diagonal (fun l ↦ 1 - η * eigvalsH hH l) := by
    ext a b
    simp only [Λ, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  have hdiag_pow (j : Fin d) :
      (1 - (1 - η • Λ) ^ m) j j = tailRiskProfile (eigvalsH hH) η m j := by
    rw [hsub_diag, Matrix.diagonal_pow, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
      tailRiskProfile_apply]
    simp
  have htr3 : (rotatedCov Q S * (1 - (1 - η • Λ) ^ m)).trace =
      diagVec (rotatedCov Q S) ⬝ᵥ tailRiskProfile (eigvalsH hH) η m := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, diagVec_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcol : ∑ k : Fin d, rotatedCov Q S j k * (1 - (1 - η • Λ) ^ m) k j =
        rotatedCov Q S j j * (1 - (1 - η • Λ) ^ m) j j := by
      refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)
      rw [hsub_diag, Matrix.diagonal_pow, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
      simp [hkj]
    rw [hcol, hdiag_pow j]
  have hne : η ≠ 0 := hη.ne'
  calc (∑ k ∈ Finset.range m, (H * (S * (1 - η • H) ^ k)).trace)
      = (1 / η) * (η * ∑ k ∈ Finset.range m, (H * (S * (1 - η • H) ^ k)).trace) := by
        field_simp
    _ = (1 / η) * (diagVec (rotatedCov Q S) ⬝ᵥ tailRiskProfile (eigvalsH hH) η m) := by
        rw [htr1, htr2, htr3]

private lemma diagVec_rotatedCov_secondMoment_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (E : Ω → EuclideanSpace ℝ (Fin d)) (hE : MemLp E 2 P) (j : Fin d) :
    0 ≤ diagVec (rotatedCov Q (secondMomentMatrix P E)) j := by
  rw [diagVec_apply, rotatedCov_def, Matrix.mul_apply]
  have hsum : (∑ k : Fin d, (Qᵀ * secondMomentMatrix P E) j k * Q k j) =
      ∫ ω, (∑ k : Fin d, Q k j * E ω k) ^ 2 ∂P := by
    have hexp : (fun ω ↦ (∑ k : Fin d, Q k j * E ω k) ^ 2) =
        fun ω ↦ ∑ k : Fin d, ∑ l : Fin d, Q k j * Q l j * (E ω k * E ω l) := by
      ext ω
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hint (k l : Fin d) :
        Integrable (fun ω ↦ Q k j * Q l j * (E ω k * E ω l)) P :=
      (((EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hE).integrable_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) l).comp_memLp' hE)).const_mul (Q k j * Q l j)
    rw [hexp, integral_sum_of_integrable Finset.univ fun k _ ↦
      integrable_sum_of_integrable Finset.univ fun l _ ↦ hint k l]
    simp_rw [integral_sum_of_integrable Finset.univ fun l _ ↦ hint _ l, integral_const_mul,
      ← secondMomentMatrix_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  exact integral_nonneg fun ω ↦ sq_nonneg _

/-- **Tail-Averaged Expected Risk Reduction** (`arxiv.tex`, Section 3.2, eqs. (339)–(367)):
for $N \ge 1$ and admissible stepsize $\eta > 0$ ($0 \le 1 - \eta\lambda_j \le 1$), the expected
population risk of the tail-averaged single-sample SGD iterate
$\bar{\mathbf{w}}_{s:s+N} = \frac{1}{N}\sum_{i=s}^{s+N-1} \mathbf{w}_i$ satisfies
$$\mathbb{E}[L(\bar{\mathbf{w}}_{s:s+N})] \le
\frac{1}{\eta N^2}\left\langle \sum_{i=s}^{s+N-1} \mathbf{m}_i,\,
\mathbf{1} - (\mathbf{1} - \eta\boldsymbol{\lambda})^N \right\rangle + \frac{1}{2}\sigma^2.$$ -/
theorem integral_mseRisk_tailAverage_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {σSq α η : ℝ} (hσ : 0 ≤ σSq) (hadm : IsAdmissibleStepsize H hH α η)
    (wStar : EuclideanSpace ℝ (Fin d))
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Eps : ℕ → Ω → ℝ}
    {w0 : Ω → EuclideanSpace ℝ (Fin d)}
    (hLaw : ∀ t, HasLaw (fun ω ↦ (X t ω, Eps t ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) P)
    (hindep_pair : ∀ i t, i ≤ t →
      IndepFun (fun ω ↦ (X t ω, Eps t ω))
        (fun ω ↦ (sgdErrorIterate1 η (fun s ↦ X s ω) (fun s ↦ Eps s ω) (w0 ω - wStar) i,
          sgdErrorIterate1 η (fun s ↦ X s ω) (fun s ↦ Eps s ω) (w0 ω - wStar) t)) P)
    (hw0 : MemLp w0 2 P) (s : ℕ) {N : ℕ} (hN : 0 < N) :
    let Q := eigenbasisMatrix hH
    let e0 : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ w0 ω - wStar
    let m : ℕ → Fin d → ℝ := fun i ↦ diagVec (rotatedCov Q (secondMomentMatrix P
      (fun ω ↦ sgdErrorIterate1 η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (e0 ω) i)))
    ∫ ω, mseRisk H σSq wStar
        (tailAverage (fun t ↦ sgdIterate1 wStar η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (w0 ω) t)
          s N) ∂P ≤
      (1 / (η * (N : ℝ) ^ 2)) *
        ((∑ i ∈ Finset.Ico s (s + N), m i) ⬝ᵥ tailRiskProfile (eigvalsH hH) η N) +
        (1 / 2 : ℝ) * σSq := by
  intro Q e0 m
  let E : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
    sgdErrorIterate1 η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (e0 ω) t
  have he0 : MemLp e0 2 P := hw0.sub (memLp_const wStar)
  have hindep_single : ∀ t, IndepFun (fun ω ↦ (X t ω, Eps t ω)) (E t) P := fun t ↦
    (hindep_pair t t le_rfl).comp measurable_id measurable_snd
  have hmemE : ∀ t, MemLp (E t) 2 P := memLp_sgdErrorIterate1 hσ η hLaw hindep_single he0
  have hmemW : ∀ t, MemLp
      (fun ω ↦ sgdIterate1 wStar η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (w0 ω) t) 2 P := by
    intro t
    have heq : (fun ω ↦ sgdIterate1 wStar η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (w0 ω) t) =
        fun ω ↦ E t ω + wStar := by
      funext ω
      dsimp only [E, e0]
      rw [← sgdIterate1_sub_wStar, sub_add_cancel]
    rw [heq]; exact (hmemE t).add (memLp_const wStar)
  have hmemAvg : MemLp
      (fun ω ↦ tailAverage
        (fun t ↦ sgdIterate1 wStar η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (w0 ω) t) s N) 2 P := by
    simp only [tailAverage_def]
    refine (memLp_finset_sum' (Finset.Ico s (s + N)) fun i _ ↦ hmemW i).const_smul (1 / (N : ℝ))
  have hdiff_avg :
      (fun ω ↦ tailAverage
        (fun t ↦ sgdIterate1 wStar η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (w0 ω) t) s N - wStar) =
      fun ω ↦ (1 / (N : ℝ)) • ∑ i ∈ Finset.Ico s (s + N), E i ω := by
    funext ω
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hcard : ((Finset.Ico s (s + N)).card : ℝ) = (N : ℝ) := by simp
    have hwStar_eq : wStar = (1 / (N : ℝ)) • ∑ _i ∈ Finset.Ico s (s + N), wStar := by
      rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcard, smul_smul,
        one_div_mul_cancel hN_ne, one_smul]
    calc tailAverage
          (fun t ↦ sgdIterate1 wStar η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (w0 ω) t) s N - wStar
        = (1 / (N : ℝ)) • ∑ i ∈ Finset.Ico s (s + N),
            sgdIterate1 wStar η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (w0 ω) i -
          (1 / (N : ℝ)) • ∑ _i ∈ Finset.Ico s (s + N), wStar := by
          rw [tailAverage_def, ← hwStar_eq]
      _ = (1 / (N : ℝ)) • ∑ i ∈ Finset.Ico s (s + N), E i ω := by
          rw [← smul_sub, ← Finset.sum_sub_distrib]
          refine congrArg ((1 / (N : ℝ)) • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
          exact sgdIterate1_sub_wStar wStar η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (w0 ω) i
  rw [mseRisk_eq_half_trace_add hH σSq wStar hmemAvg, hdiff_avg]
  have hS_avg :
      secondMomentMatrix P (fun ω ↦ (1 / (N : ℝ)) • ∑ i ∈ Finset.Ico s (s + N), E i ω) =
        (1 / (N : ℝ) ^ 2) • ∑ i ∈ Finset.Ico s (s + N), ∑ j ∈ Finset.Ico s (s + N),
          crossSecondMomentMatrix P (E i) (E j) := by
    ext a b
    rw [secondMomentMatrix_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.sum_apply, crossSecondMomentMatrix_apply, PiLp.smul_apply, smul_eq_mul]
    have hprod :
        (fun ω ↦ ((1 / (N : ℝ)) * (∑ i ∈ Finset.Ico s (s + N), E i ω) a) *
          ((1 / (N : ℝ)) * (∑ j ∈ Finset.Ico s (s + N), E j ω) b)) =
        fun ω ↦ (1 / (N : ℝ) ^ 2) * ∑ i ∈ Finset.Ico s (s + N), ∑ j ∈ Finset.Ico s (s + N),
          E i ω a * E j ω b := by
      ext ω
      simp only [WithLp.ofLp_sum, Finset.sum_apply]
      rw [mul_mul_mul_comm, Finset.sum_mul_sum]
      refine congrArg₂ (· * ·) (by ring) rfl
    have hint_ij (i j : ℕ) : Integrable (fun ω ↦ E i ω a * E j ω b) P :=
      ((EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (hmemE i)).integrable_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' (hmemE j))
    rw [hprod, integral_const_mul,
      integral_sum_of_integrable (Finset.Ico s (s + N)) fun i _ ↦
        integrable_sum_of_integrable (Finset.Ico s (s + N)) fun j _ ↦ hint_ij i j]
    simp_rw [integral_sum_of_integrable (Finset.Ico s (s + N)) fun j _ ↦ hint_ij _ j]
  rw [hS_avg, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
  simp_rw [Matrix.mul_sum, Matrix.trace_sum]
  have hsym_cross (i j : ℕ) :
      (H * crossSecondMomentMatrix P (E j) (E i)).trace =
        (H * crossSecondMomentMatrix P (E i) (E j)).trace := by
    have ht : (crossSecondMomentMatrix P (E j) (E i))ᵀ = crossSecondMomentMatrix P (E i) (E j) :=
      crossSecondMomentMatrix_transpose P (E j) (E i)
    have hHsym : Hᵀ = H := hH.isHermitian.eq
    calc (H * crossSecondMomentMatrix P (E j) (E i)).trace
        = ((H * crossSecondMomentMatrix P (E j) (E i))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = ((crossSecondMomentMatrix P (E j) (E i))ᵀ * Hᵀ).trace := by rw [Matrix.transpose_mul]
      _ = (crossSecondMomentMatrix P (E i) (E j) * H).trace := by rw [ht, hHsym]
      _ = (H * crossSecondMomentMatrix P (E i) (E j)).trace := Matrix.trace_mul_comm _ _
  have hdiag_nonneg (i : ℕ) : 0 ≤ (H * crossSecondMomentMatrix P (E i) (E i)).trace := by
    have hself : crossSecondMomentMatrix P (E i) (E i) = secondMomentMatrix P (E i) := by
      ext a b; simp [crossSecondMomentMatrix_apply, secondMomentMatrix_apply]
    rw [hself]
    have hsum : (H * secondMomentMatrix P (E i)).trace =
        ∫ ω, (E i ω).ofLp ⬝ᵥ (H *ᵥ (E i ω).ofLp) ∂P := by
      have hexp : (fun ω ↦ (E i ω).ofLp ⬝ᵥ (H *ᵥ (E i ω).ofLp)) =
          fun ω ↦ ∑ a : Fin d, ∑ b : Fin d, H a b * (E i ω a * E i ω b) := by
        ext ω
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        have hs : H b a = H a b := hH.isHermitian.apply a b
        rw [hs]; ring
      have hint (a b : Fin d) : Integrable (fun ω ↦ H a b * (E i ω a * E i ω b)) P :=
        (((EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (hmemE i)).integrable_mul
          ((EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' (hmemE i))).const_mul (H a b)
      rw [hexp, integral_sum_of_integrable Finset.univ fun a _ ↦
        integrable_sum_of_integrable Finset.univ fun b _ ↦ hint a b]
      simp_rw [integral_sum_of_integrable Finset.univ fun b _ ↦ hint _ b, integral_const_mul,
        ← secondMomentMatrix_apply]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hS : secondMomentMatrix P (E i) b a = secondMomentMatrix P (E i) a b :=
        congrFun (congrFun (secondMomentMatrix_transpose P (E i)) a) b
      rw [hS]
    rw [hsum]
    exact integral_nonneg fun ω ↦ by
      simpa [star_trivial] using hH.dotProduct_mulVec_nonneg (E i ω).ofLp
  have hdouble_le :
      (∑ i ∈ Finset.Ico s (s + N), ∑ j ∈ Finset.Ico s (s + N),
        (H * crossSecondMomentMatrix P (E i) (E j)).trace) ≤
      2 * ∑ i ∈ Finset.Ico s (s + N), ∑ j ∈ Finset.Ico i (s + N),
        (H * crossSecondMomentMatrix P (E i) (E j)).trace := by
    let I := Finset.Ico s (s + N)
    let f : ℕ → ℕ → ℝ := fun i j ↦ (H * crossSecondMomentMatrix P (E i) (E j)).trace
    have hsplit_all :
        (∑ i ∈ I, ∑ j ∈ I, f i j) =
          (∑ i ∈ I, f i i) +
            (∑ i ∈ I, ∑ j ∈ I.filter (fun j ↦ i < j), f i j) +
            (∑ i ∈ I, ∑ j ∈ I.filter (fun j ↦ j < i), f i j) := by
      have hrow (i : ℕ) (hi : i ∈ I) :
          (∑ j ∈ I, f i j) =
            f i i + (∑ j ∈ I.filter (fun j ↦ i < j), f i j) +
              (∑ j ∈ I.filter (fun j ↦ j < i), f i j) := by
        have h1 : (∑ j ∈ I, f i j) =
            (∑ j ∈ I.filter (fun j ↦ i ≤ j), f i j) +
              (∑ j ∈ I.filter (fun j ↦ ¬ i ≤ j), f i j) :=
          (Finset.sum_filter_add_sum_filter_not I (fun j ↦ i ≤ j) (f i)).symm
        have h2 : (∑ j ∈ I.filter (fun j ↦ i ≤ j), f i j) =
            f i i + ∑ j ∈ I.filter (fun j ↦ i < j), f i j := by
          have hfilter : I.filter (fun j ↦ i ≤ j) = insert i (I.filter (fun j ↦ i < j)) := by
            ext j
            by_cases hji : j = i
            · subst hji; simp [hi]
            · simp only [Finset.mem_filter, Finset.mem_insert, hji, false_or]
              exact and_congr_right fun _ ↦ Nat.le_iff_lt_or_eq.trans
                ⟨fun h ↦ h.resolve_right (Ne.symm hji), Or.inl⟩
          rw [hfilter, Finset.sum_insert (by simp)]
        have h3 : I.filter (fun j ↦ ¬ i ≤ j) = I.filter (fun j ↦ j < i) := by
          ext j; simp only [Finset.mem_filter, not_le]
        rw [h1, h2, h3]
      calc (∑ i ∈ I, ∑ j ∈ I, f i j)
          = ∑ i ∈ I, (f i i + (∑ j ∈ I.filter (fun j ↦ i < j), f i j) +
              (∑ j ∈ I.filter (fun j ↦ j < i), f i j)) := Finset.sum_congr rfl hrow
        _ = (∑ i ∈ I, f i i) +
              (∑ i ∈ I, ∑ j ∈ I.filter (fun j ↦ i < j), f i j) +
              (∑ i ∈ I, ∑ j ∈ I.filter (fun j ↦ j < i), f i j) := by
          simp only [Finset.sum_add_distrib]
    have hlower_eq_upper :
        (∑ i ∈ I, ∑ j ∈ I.filter (fun j ↦ j < i), f i j) =
          (∑ i ∈ I, ∑ j ∈ I.filter (fun j ↦ i < j), f i j) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte]
        exact hsym_cross i j
      · simp [hij]
    have hupper_eq :
        (∑ i ∈ I, ∑ j ∈ Finset.Ico i (s + N), f i j) =
          (∑ i ∈ I, f i i) + ∑ i ∈ I, ∑ j ∈ I.filter (fun j ↦ i < j), f i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have his : s ≤ i ∧ i < s + N := Finset.mem_Ico.mp hi
      have hico : Finset.Ico i (s + N) = insert i (I.filter (fun j ↦ i < j)) := by
        ext j; simp only [I, Finset.mem_Ico, Finset.mem_insert, Finset.mem_filter]; omega
      rw [hico, Finset.sum_insert (by simp)]
    have hdiag_sum_nonneg : 0 ≤ ∑ i ∈ I, f i i :=
      Finset.sum_nonneg fun i _ ↦ hdiag_nonneg i
    linarith [hsplit_all, hlower_eq_upper, hupper_eq]
  have hinv_eta : 0 ≤ 1 / η := one_div_nonneg.mpr hadm.2.1.le
  have hinner_bound (i : ℕ) (hi : i ∈ Finset.Ico s (s + N)) :
      (∑ j ∈ Finset.Ico i (s + N), (H * crossSecondMomentMatrix P (E i) (E j)).trace) ≤
        (1 / η) * (m i ⬝ᵥ tailRiskProfile (eigvalsH hH) η N) := by
    have his : s ≤ i ∧ i < s + N := Finset.mem_Ico.mp hi
    have hshift :
        (∑ j ∈ Finset.Ico i (s + N), (H * crossSecondMomentMatrix P (E i) (E j)).trace) =
          ∑ k ∈ Finset.range (s + N - i),
            (H * (secondMomentMatrix P (E i) * (1 - η • H) ^ k)).trace := by
      refine Finset.sum_bij (fun j _ ↦ j - i) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
        (fun k hk ↦ ?_) (fun j hj ↦ ?_)
      · rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr (by omega)
      · rw [Finset.mem_Ico] at hj₁ hj₂; omega
      · rw [Finset.mem_range] at hk
        exact ⟨i + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [Finset.mem_Ico] at hj
        have hji : i + (j - i) = j := by omega
        rw [← hji, crossSecondMomentMatrix_sgdErrorIterate1_add hH hσ η hLaw hindep_pair he0 i
          (j - i), Nat.add_sub_cancel_left]
    rw [hshift, trace_H_one_sub_pow hH hadm.2.1 (secondMomentMatrix P (E i)) (s + N - i)]
    refine mul_le_mul_of_nonneg_left ?_ hinv_eta
    simp only [dotProduct, m, E]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_
      (diagVec_rotatedCov_secondMoment_nonneg Q (E i) (hmemE i) l)
    simp only [tailRiskProfile_apply]
    have h0 : 0 ≤ 1 - η * eigvalsH hH l := hadm.one_sub_eigval_nonneg l
    have h1 : 1 - η * eigvalsH hH l ≤ 1 := hadm.one_sub_eigval_le_one l
    have hpow : (1 - η * eigvalsH hH l) ^ N ≤ (1 - η * eigvalsH hH l) ^ (s + N - i) :=
      pow_le_pow_of_le_one h0 h1 (by omega)
    linarith
  have hsum_bound :
      (∑ i ∈ Finset.Ico s (s + N), ∑ j ∈ Finset.Ico i (s + N),
        (H * crossSecondMomentMatrix P (E i) (E j)).trace) ≤
      (1 / η) * ((∑ i ∈ Finset.Ico s (s + N), m i) ⬝ᵥ tailRiskProfile (eigvalsH hH) η N) := by
    calc (∑ i ∈ Finset.Ico s (s + N), ∑ j ∈ Finset.Ico i (s + N),
          (H * crossSecondMomentMatrix P (E i) (E j)).trace)
        ≤ ∑ i ∈ Finset.Ico s (s + N), (1 / η) * (m i ⬝ᵥ tailRiskProfile (eigvalsH hH) η N) :=
          Finset.sum_le_sum hinner_bound
      _ = (1 / η) * ((∑ i ∈ Finset.Ico s (s + N), m i) ⬝ᵥ tailRiskProfile (eigvalsH hH) η N) := by
          rw [← Finset.mul_sum, sum_dotProduct]
  have h1 :
      (1 / 2 : ℝ) *
          ((1 / (N : ℝ) ^ 2) *
            ∑ i ∈ Finset.Ico s (s + N), ∑ j ∈ Finset.Ico s (s + N),
              (H * crossSecondMomentMatrix P (E i) (E j)).trace + σSq) ≤
        (1 / 2 : ℝ) *
          ((1 / (N : ℝ) ^ 2) *
            (2 * ((1 / η) * ((∑ i ∈ Finset.Ico s (s + N), m i) ⬝ᵥ
              tailRiskProfile (eigvalsH hH) η N))) + σSq) := by
    have hle :
        (∑ i ∈ Finset.Ico s (s + N), ∑ j ∈ Finset.Ico s (s + N),
          (H * crossSecondMomentMatrix P (E i) (E j)).trace) ≤
        2 * ((1 / η) * ((∑ i ∈ Finset.Ico s (s + N), m i) ⬝ᵥ
          tailRiskProfile (eigvalsH hH) η N)) :=
      le_trans hdouble_le (mul_le_mul_of_nonneg_left hsum_bound zero_le_two)
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (1 / (N : ℝ) ^ 2) := by positivity
    nlinarith
  have h2 :
      (1 / 2 : ℝ) *
          ((1 / (N : ℝ) ^ 2) *
            (2 * ((1 / η) * ((∑ i ∈ Finset.Ico s (s + N), m i) ⬝ᵥ
              tailRiskProfile (eigvalsH hH) η N))) + σSq) =
        (1 / (η * (N : ℝ) ^ 2)) *
          ((∑ i ∈ Finset.Ico s (s + N), m i) ⬝ᵥ tailRiskProfile (eigvalsH hH) η N) +
          (1 / 2 : ℝ) * σSq := by
    ring
  linarith

/-- End-to-end risk decomposition for single-sample tail-averaged SGD in terms of the
bias and variance risk functionals `biasRiskContrib` and `varianceRiskContrib`. -/
theorem integral_mseRisk_tailAverage_le_bias_add_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) {σSq α η : ℝ} (hσ : 0 ≤ σSq) (hadm : IsAdmissibleStepsize H hH α η)
    (wStar : EuclideanSpace ℝ (Fin d))
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Eps : ℕ → Ω → ℝ}
    {w0 : Ω → EuclideanSpace ℝ (Fin d)}
    (hLaw : ∀ t, HasLaw (fun ω ↦ (X t ω, Eps t ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) P)
    (hindep_pair : ∀ i t, i ≤ t →
      IndepFun (fun ω ↦ (X t ω, Eps t ω))
        (fun ω ↦ (sgdErrorIterate1 η (fun s ↦ X s ω) (fun s ↦ Eps s ω) (w0 ω - wStar) i,
          sgdErrorIterate1 η (fun s ↦ X s ω) (fun s ↦ Eps s ω) (w0 ω - wStar) t)) P)
    (hw0 : MemLp w0 2 P) (s : ℕ) {N : ℕ} (hN : 0 < N) :
    let Q := eigenbasisMatrix hH
    let m0 := diagVec (rotatedCov Q (secondMomentMatrix P (fun ω ↦ w0 ω - wStar)))
    let A := sgdDiagMatrix1 (eigvalsH hH) η
    ∫ ω, mseRisk H σSq wStar
        (tailAverage (fun t ↦ sgdIterate1 wStar η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (w0 ω) t)
          s N) ∂P ≤
      biasRiskContrib A (eigvalsH hH) m0 η s N +
        varianceRiskContrib A (eigvalsH hH) η σSq s N + (1 / 2 : ℝ) * σSq := by
  intro Q m0 A
  have hindep_single : ∀ t, IndepFun (fun ω ↦ (X t ω, Eps t ω))
      (fun ω ↦ sgdErrorIterate1 η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (w0 ω - wStar) t) P := fun t ↦
    (hindep_pair t t le_rfl).comp measurable_id measurable_snd
  have he0 : MemLp (fun ω ↦ w0 ω - wStar) 2 P := hw0.sub (memLp_const wStar)
  have hmain := integral_mseRisk_tailAverage_le hH hσ hadm wStar hLaw hindep_pair hw0 s hN
  dsimp only at hmain
  have hsum_eq :
      (∑ i ∈ Finset.Ico s (s + N), diagVec (rotatedCov Q (secondMomentMatrix P
        (fun ω ↦ sgdErrorIterate1 η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (w0 ω - wStar) i)))) =
      ∑ i ∈ Finset.Ico s (s + N), diagIterate A (eigvalsH hH) m0 η σSq i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact diagVec_rotatedCov_sgdIterate1_eq hH hσ η hLaw hindep_single he0 i
  rw [hsum_eq, ← biasRiskContrib_add_varianceRiskContrib] at hmain
  exact hmain

end TailAveragingReduction

end Papers.arxiv_2506_15535

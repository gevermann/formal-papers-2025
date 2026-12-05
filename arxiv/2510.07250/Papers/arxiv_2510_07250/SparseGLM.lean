module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2510_07250.SparseGLMLinks
public import Papers.arxiv_2510_07250.SubmatrixReduction
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Symmetric Mixtures of Linear Regressions and Sparse GLMs (`arXiv:2510.07250`, Section 3.2)

Formalization of Section 3.2 and Section B.3 of Lou, Bresler, and
Pananjady (`arXiv:2510.07250`), building on `EvenLinkAssumptions` and Gaussian tail estimates
from `SparseGLMLinks`:

- Sparse signal vector `sparseBinaryVector` (`v = η * 1_S / √k`).
- Symmetric mixture of sparse linear regressions (`mslrYKernel`, `mslrSampleMeasure`,
  `mslrJointMeasure`, `mslrRademacherSampleMeasure`, `mslrRademacherJointMeasure`) and sparse
  generalized linear / phase retrieval models (`sparseGLMYKernel`, `sparseGLMSampleMeasure`,
  `sparseGLMJointMeasure`, `sparsePhaseRetrievalJointMeasure`).
- Pairwise Markov reduction kernel `mslrPairKernel` / `mslrToGlmReductionKernel`, Theorem
  `thm_reduction_mslr_glm`, Remark `remark_mslr_glm_high_prob`, log-squared tail bound
  `thm_hardness_glm_high_prob_log2`, TV
  reduction `thm_hardness_glm_tv` / `thm_hardness_glm_tv_inv`, probability transfer
  `thm_hardness_glm_transfer`, and the sparse phase retrieval
  specialization `cor_spr`.

## Source correspondence

- `applications.tex` lines 98--214
- `proofs/proof-applications.tex` lines 101--169

## Scope and alignment notes

- Inheriting `thm_gaussian_mean_nonlinear_part2`, the domain variance constant in
  `thm_reduction_mslr_glm` and `thm_hardness_glm_tv` is `constCThm2` (`60000`) rather than `4`.
- The statistical TV reductions and distributional estimation-probability transfers are proved under
  standard Lean axioms; asymptotic `poly(n)` runtime bounds and conditional implications from
  `Computability.kBPCConjecture` (`PaperLib.Computability.Complexity.PlantedClique`, Brennan and
  Bresler 2020) lie outside this measure-theoretic formalization.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2510_07250

private lemma gsm_one (θ : ℝ) :
    gaussianSourceMeasure 1 θ = ProbabilityTheory.gaussianReal θ 1 := by
  change ProbabilityTheory.gaussianReal θ (Real.toNNReal ((1 : ℝ) ^ 2)) =
    ProbabilityTheory.gaussianReal θ 1
  simp

private lemma ntm_eq (f : ℝ → ℝ) (τ θ : ℝ) :
    nonlinearTargetMeasure f τ θ = ProbabilityTheory.gaussianReal (f (θ / τ)) 1 := rfl

/-! ### Sparse signals, MSLR, sparse GLM, SPR models, and reduction kernels -/

/-- Canonical `k`-sparse signal vector `η * 1_S / √(|S|)` in `EuclideanSpace ℝ (Fin d)`. -/
def sparseBinaryVector (d : ℕ) (S : Finset (Fin d)) (η : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ if i ∈ S then η / Real.sqrt S.card else 0

@[simp]
theorem sparseBinaryVector_apply {d : ℕ} (S : Finset (Fin d)) (η : ℝ) (i : Fin d) :
    sparseBinaryVector d S η i = if i ∈ S then η / Real.sqrt S.card else 0 := rfl

theorem sparseBinaryVector_smul {d : ℕ} (S : Finset (Fin d)) (c η : ℝ) :
    c • sparseBinaryVector d S η = sparseBinaryVector d S (c * η) := by
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, sparseBinaryVector_apply]
  split_ifs <;> ring

theorem sparseBinaryVector_norm {d k : ℕ} (S : Finset (Fin d)) (hS : S.card = k) (hk : 1 ≤ k)
    {η : ℝ} (hη : 0 ≤ η) :
    ‖sparseBinaryVector d S η‖ = η := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsq : ‖sparseBinaryVector d S η‖ ^ 2 = η ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ i : Fin d, (sparseBinaryVector d S η i) ^ 2 =
        if i ∈ S then η ^ 2 / (k : ℝ) else 0 := fun i ↦ by
      simp only [sparseBinaryVector_apply, hS]
      split_ifs
      · rw [div_pow, Real.sq_sqrt hk_pos.le]
      · simp
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hS]
    field_simp [hk_pos.ne']
  nlinarith [norm_nonneg (sparseBinaryVector d S η)]

theorem sparseBinaryVector_norm_le {d k : ℕ} (S : Finset (Fin d)) (hS : S.card = k) (hk : 1 ≤ k)
    {η : ℝ} (hη : |η| ≤ 1) :
    ‖sparseBinaryVector d S η‖ ≤ 1 := by
  have hneg : ‖sparseBinaryVector d S (-η)‖ = ‖sparseBinaryVector d S η‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [sparseBinaryVector_apply, Real.norm_eq_abs]
    split_ifs <;> simp [abs_div]
  rcases le_total 0 η with h | h
  · rw [sparseBinaryVector_norm S hS hk h]
    exact (le_abs_self η).trans hη
  · rw [← hneg, sparseBinaryVector_norm S hS hk (neg_nonneg.mpr h)]
    exact (neg_le_abs η).trans hη

/-- Conditional MSLR outcome Markov kernel `x ↦ 𝓝(r * ⟪x, v⟫, 1)`. -/
def mslrYKernel (d : ℕ) (r : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) ℝ where
  toFun x := ProbabilityTheory.gaussianReal (r * ⟪x, v⟫) 1
  measurable' := ProbabilityTheory.measurable_gaussianReal.comp
    ((measurable_const.mul (continuous_id.inner continuous_const).measurable).prodMk
      measurable_const)

@[simp]
theorem mslrYKernel_apply {d : ℕ} (r : ℝ) (v x : EuclideanSpace ℝ (Fin d)) :
    mslrYKernel d r v x = ProbabilityTheory.gaussianReal (r * ⟪x, v⟫) 1 := rfl

instance instIsMarkovKernelMslrYKernel {d : ℕ} (r : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    IsMarkovKernel (mslrYKernel d r v) :=
  ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal (r * ⟪x, v⟫) 1))⟩

/-- Single-sample MSLR distribution `(x, y)` conditioned on fixed sign `r : ℝ` and signal `v`. -/
def mslrSampleMeasure (d : ℕ) (r : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))) ⊗ₘ (mslrYKernel d r v)

instance instIsProbabilityMeasureMslrSampleMeasure {d : ℕ} (r : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (mslrSampleMeasure d r v) := by
  dsimp only [mslrSampleMeasure]; infer_instance

/-- Conditional MSLR outcome Markov kernel `(r, x) ↦ 𝓝(r * ⟪x, v⟫, 1)`. -/
def mslrSampleYKernel (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.Kernel (ℝ × EuclideanSpace ℝ (Fin d)) ℝ where
  toFun p := ProbabilityTheory.gaussianReal (p.1 * ⟪p.2, v⟫) 1
  measurable' := ProbabilityTheory.measurable_gaussianReal.comp
    ((measurable_fst.mul
      (Continuous.measurable2 continuous_inner measurable_snd measurable_const)).prodMk
      measurable_const)

@[simp]
theorem mslrSampleYKernel_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    mslrSampleYKernel d v p = ProbabilityTheory.gaussianReal (p.1 * ⟪p.2, v⟫) 1 := rfl

instance instIsMarkovKernelMslrSampleYKernel {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    IsMarkovKernel (mslrSampleYKernel d v) :=
  ⟨fun p ↦ inferInstanceAs
    (IsProbabilityMeasure (ProbabilityTheory.gaussianReal (p.1 * ⟪p.2, v⟫) 1))⟩

/-- Sign-indexed Markov kernel `r ↦ mslrSampleMeasure d r v`. -/
def mslrSampleKernel (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.Kernel ℝ (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (ProbabilityTheory.Kernel.const ℝ (stdGaussian (EuclideanSpace ℝ (Fin d)))) ⊗ₖ
    (mslrSampleYKernel d v)

instance instIsMarkovKernelMslrSampleKernel {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    IsMarkovKernel (mslrSampleKernel d v) := by
  dsimp only [mslrSampleKernel]
  infer_instance

theorem mslrSampleKernel_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    mslrSampleKernel d v r = mslrSampleMeasure d r v := by
  refine Measure.ext fun s hs ↦ ?_
  dsimp only [mslrSampleKernel, mslrSampleMeasure]
  rw [ProbabilityTheory.Kernel.compProd_apply hs, Measure.compProd_apply hs,
    ProbabilityTheory.Kernel.const_apply]
  rfl

/-- Single-sample MSLR distribution with i.i.d. Rademacher sign `R ~ Rad`. -/
def mslrRademacherSampleMeasure (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  TauCeti.Probability.rademacherMeasure.bind (mslrSampleKernel d v)

theorem mslrRademacherSampleMeasure_eq_half {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    mslrRademacherSampleMeasure d v =
      (1 / 2 : ℝ≥0) • mslrSampleMeasure d (-1) v + (1 / 2 : ℝ≥0) • mslrSampleMeasure d 1 v := by
  refine Measure.ext fun s hs ↦ ?_
  rw [mslrRademacherSampleMeasure,
    Measure.bind_apply hs (mslrSampleKernel d v).measurable.aemeasurable,
    TauCeti.Probability.rademacherMeasure_eq]
  simp [lintegral_add_measure, lintegral_smul_measure, mslrSampleKernel_apply]

instance instIsProbabilityMeasureMslrRademacherSampleMeasure {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (mslrRademacherSampleMeasure d v) := by
  dsimp only [mslrRademacherSampleMeasure]
  exact isProbabilityMeasure_bind (mslrSampleKernel d v).measurable.aemeasurable
    (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)

/-- `n`-sample joint MSLR distribution conditioned on deterministic sign vector `R : Fin n → ℝ`. -/
def mslrJointMeasure (n d : ℕ) (R : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
  Measure.pi fun i : Fin n ↦ mslrSampleMeasure d (R i) v

instance instIsProbabilityMeasureMslrJointMeasure {n d : ℕ} (R : Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (mslrJointMeasure n d R v) := by
  dsimp only [mslrJointMeasure]; infer_instance

/-- `n`-sample joint MSLR distribution with i.i.d. Rademacher signs `R_i ~ Rad`. -/
def mslrRademacherJointMeasure (n d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
  Measure.pi fun _ : Fin n ↦ mslrRademacherSampleMeasure d v

instance instIsProbabilityMeasureMslrRademacherJointMeasure {n d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (mslrRademacherJointMeasure n d v) := by
  dsimp only [mslrRademacherJointMeasure]; infer_instance

/-- Conditional sparse GLM outcome Markov kernel `x ↦ 𝓝(f (⟪x, v⟫ / τ), 1)` (falling back to
`𝓝(0, 1)` when `f` is not measurable). -/
def sparseGLMYKernel (d : ℕ) (f : ℝ → ℝ) (τ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) ℝ :=
  @dite _ (Measurable f) (Classical.propDecidable _)
    (fun hf ↦
      { toFun := fun x ↦ ProbabilityTheory.gaussianReal (f (⟪x, v⟫ / τ)) 1
        measurable' := ProbabilityTheory.measurable_gaussianReal.comp
          ((hf.comp ((continuous_id.inner continuous_const).measurable.div_const τ)).prodMk
            measurable_const) })
    (fun _ ↦ ProbabilityTheory.Kernel.const _ (ProbabilityTheory.gaussianReal 0 1))

instance instIsMarkovKernelSparseGLMYKernel {d : ℕ} (f : ℝ → ℝ) (τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    IsMarkovKernel (sparseGLMYKernel d f τ v) := by
  by_cases hf : Measurable f
  · rw [sparseGLMYKernel, dite_eq_left hf]
    exact ⟨fun x ↦ inferInstanceAs
      (IsProbabilityMeasure (ProbabilityTheory.gaussianReal (f (⟪x, v⟫ / τ)) 1))⟩
  · rw [sparseGLMYKernel, dite_eq_right hf]
    infer_instance

theorem sparseGLMYKernel_apply {d : ℕ} {f : ℝ → ℝ} (hf : Measurable f) (τ : ℝ)
    (v x : EuclideanSpace ℝ (Fin d)) :
    sparseGLMYKernel d f τ v x = ProbabilityTheory.gaussianReal (f (⟪x, v⟫ / τ)) 1 := by
  rw [sparseGLMYKernel, dite_eq_left hf]; rfl

/-- Single-sample sparse GLM distribution `(x, ỹ)` for link `f`, threshold `τ`, signal `v`. -/
def sparseGLMSampleMeasure (d : ℕ) (f : ℝ → ℝ) (τ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))) ⊗ₘ (sparseGLMYKernel d f τ v)

instance instIsProbabilityMeasureSparseGLMSampleMeasure {d : ℕ} (f : ℝ → ℝ) (τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (sparseGLMSampleMeasure d f τ v) := by
  dsimp only [sparseGLMSampleMeasure]; infer_instance

/-- `n`-sample i.i.d. joint sparse GLM distribution `{(x_i, ỹ_i)}_{i=1}^n`. -/
def sparseGLMJointMeasure (n d : ℕ) (f : ℝ → ℝ) (τ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
  Measure.pi fun _ : Fin n ↦ sparseGLMSampleMeasure d f τ v

instance instIsProbabilityMeasureSparseGLMJointMeasure {n d : ℕ} (f : ℝ → ℝ) (τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (sparseGLMJointMeasure n d f τ v) := by
  dsimp only [sparseGLMJointMeasure]; infer_instance

/-- Scaling invariance: `sparseGLMJointMeasure n d f τ v` equals
the unit-threshold GLM law with rescaled signal `τ⁻¹ • v`. -/
theorem sparseGLMJointMeasure_eq_scaled {n d : ℕ} {f : ℝ → ℝ} (hf : Measurable f) {τ : ℝ}
    (v : EuclideanSpace ℝ (Fin d)) :
    sparseGLMJointMeasure n d f τ v = sparseGLMJointMeasure n d f 1 (τ⁻¹ • v) := by
  have hker : sparseGLMYKernel d f τ v = sparseGLMYKernel d f 1 (τ⁻¹ • v) := by
    ext1 x
    rw [sparseGLMYKernel_apply hf, sparseGLMYKernel_apply hf, div_one, real_inner_smul_right,
      div_eq_inv_mul]
  simp only [sparseGLMJointMeasure, sparseGLMSampleMeasure, hker]

/-- `n`-sample i.i.d. joint sparse phase retrieval distribution (`ỹ_i = |⟪x_i, v⟫|^2 + ζ̃_i`). -/
def sparsePhaseRetrievalJointMeasure (n d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
  sparseGLMJointMeasure n d (fun t : ℝ ↦ t ^ 2) 1 v

instance instIsProbabilityMeasureSparsePhaseRetrievalJointMeasure {n d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (sparsePhaseRetrievalJointMeasure n d v) := by
  dsimp only [sparsePhaseRetrievalJointMeasure]; infer_instance

/-- Pairwise Markov reduction kernel `(x, y) ↦ (x, K y)` leaving covariate `x` unchanged. -/
def mslrPairKernel (d : ℕ) (f : ℝ → ℝ) (τ : ℝ) (N T : ℕ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d) × ℝ) (EuclideanSpace ℝ (Fin d) × ℝ) :=
  ProbabilityTheory.Kernel.id ∥ₖ nonlinearReductionKernel f τ N T

theorem mslrPairKernel_eq (d : ℕ) (f : ℝ → ℝ) (τ : ℝ) (N T : ℕ) :
    mslrPairKernel d f τ N T =
      ProbabilityTheory.Kernel.id ∥ₖ nonlinearReductionKernel f τ N T := rfl

instance instIsMarkovKernelMslrPairKernel {d : ℕ} (f : ℝ → ℝ) (τ : ℝ) (N T : ℕ) :
    IsMarkovKernel (mslrPairKernel d f τ N T) := by
  dsimp only [mslrPairKernel]; infer_instance

/-- Samplewise `n`-fold Markov reduction kernel `R({(x_i, y_i)}) = {(x_i, K(y_i))}`. -/
def mslrToGlmReductionKernel (n d : ℕ) (f : ℝ → ℝ) (τ : ℝ) (N T : ℕ) :
    ProbabilityTheory.Kernel
      (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
      (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
  piKernelFin (mslrPairKernel d f τ N T) n

theorem mslrToGlmReductionKernel_eq (n d : ℕ) (f : ℝ → ℝ) (τ : ℝ) (N T : ℕ) :
    mslrToGlmReductionKernel n d f τ N T =
      piKernelFin (mslrPairKernel d f τ N T) n := rfl

instance instIsMarkovKernelMslrToGlmReductionKernel {n d : ℕ} (f : ℝ → ℝ) (τ : ℝ) (N T : ℕ) :
    IsMarkovKernel (mslrToGlmReductionKernel n d f τ N T) := by
  dsimp only [mslrToGlmReductionKernel]; infer_instance

/-! ### Product kernel composition and TV splitting lemmas -/

private lemma prod_bind_parallelComp'
    {α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (κ₁ : ProbabilityTheory.Kernel α₁ β₁) (κ₂ : ProbabilityTheory.Kernel α₂ β₂)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    (μ₁.prod μ₂).bind (κ₁ ∥ₖ κ₂) = (μ₁.bind κ₁).prod (μ₂.bind κ₂) := by
  have : IsProbabilityMeasure (μ₁.bind κ₁) := isProbabilityMeasure_bind κ₁.measurable.aemeasurable
    (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  have : IsProbabilityMeasure (μ₂.bind κ₂) := isProbabilityMeasure_bind κ₂.measurable.aemeasurable
    (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  ext s hs
  rw [Measure.bind_apply hs (κ₁ ∥ₖ κ₂).measurable.aemeasurable, Measure.prod_apply hs,
    Measure.lintegral_bind κ₁.measurable.aemeasurable
      (measurable_measure_prodMk_left hs).aemeasurable]
  have hmeas_in : Measurable fun p : α₁ × α₂ ↦ ∫⁻ b₁ : β₁, κ₂ p.2 (Prod.mk b₁ ⁻¹' s) ∂κ₁ p.1 := by
    have hs_prod : Measurable (fun p : α₁ × α₂ ↦ (κ₁ ∥ₖ κ₂) p s) :=
      ProbabilityTheory.Kernel.measurable_coe _ hs
    simpa only [ProbabilityTheory.Kernel.parallelComp_apply' hs] using hs_prod
  simp_rw [ProbabilityTheory.Kernel.parallelComp_apply' hs]
  rw [MeasureTheory.lintegral_prod _ hmeas_in.aemeasurable]
  refine lintegral_congr fun a₁ ↦ ?_
  have hmeas_swap : Measurable (Function.uncurry fun a₂ : α₂ ↦ fun b₁ : β₁ ↦
      κ₂ a₂ (Prod.mk b₁ ⁻¹' s)) := by
    have h_ind : Measurable fun q : (α₂ × β₁) × β₂ ↦
        s.indicator (1 : β₁ × β₂ → ℝ≥0∞) (q.1.2, q.2) :=
      (measurable_const.indicator hs).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have h_lint : Measurable fun q : α₂ × β₁ ↦
        ∫⁻ b₂ : β₂, s.indicator (1 : β₁ × β₂ → ℝ≥0∞) (q.2, b₂)
          ∂(ProbabilityTheory.Kernel.prodMkRight β₁ κ₂) q :=
      Measurable.lintegral_kernel_prod_right' h_ind
    have hfun_eq : (fun q : α₂ × β₁ ↦
        ∫⁻ b₂ : β₂, s.indicator (1 : β₁ × β₂ → ℝ≥0∞) (q.2, b₂)
          ∂(ProbabilityTheory.Kernel.prodMkRight β₁ κ₂) q) =
        Function.uncurry (fun a₂ : α₂ ↦ fun b₁ : β₁ ↦ κ₂ a₂ (Prod.mk b₁ ⁻¹' s)) := by
      funext q
      have heq : (fun b₂ : β₂ ↦ s.indicator (1 : β₁ × β₂ → ℝ≥0∞) (q.2, b₂)) =
          (Prod.mk q.2 ⁻¹' s).indicator 1 := rfl
      rw [ProbabilityTheory.Kernel.prodMkRight_apply, heq,
        lintegral_indicator_one (measurable_prodMk_left hs)]
      rfl
    exact hfun_eq ▸ h_lint
  dsimp only; rw [lintegral_lintegral_swap hmeas_swap.aemeasurable]
  refine lintegral_congr fun b₁ ↦ ?_
  exact (Measure.bind_apply (measurable_prodMk_left hs) κ₂.measurable.aemeasurable).symm

private lemma dirac_prod_bind_parallelComp_id {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (a : α) (μ : Measure β) [IsProbabilityMeasure μ]
    (L : ProbabilityTheory.Kernel β γ) [IsMarkovKernel L] :
    ((Measure.dirac a).prod μ).bind (ProbabilityTheory.Kernel.id ∥ₖ L) =
      (Measure.dirac a).prod (μ.bind L) := by
  rw [prod_bind_parallelComp' (Measure.dirac a) μ ProbabilityTheory.Kernel.id L,
    Measure.dirac_bind ProbabilityTheory.Kernel.id.measurable,
    ProbabilityTheory.Kernel.id_apply]

private lemma compProd_bind_id_parallelComp {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (ρ : Measure α) [SFinite ρ]
    (κ : ProbabilityTheory.Kernel α β) [IsMarkovKernel κ]
    (L : ProbabilityTheory.Kernel β γ) [IsMarkovKernel L] :
    (ρ ⊗ₘ κ).bind (ProbabilityTheory.Kernel.id ∥ₖ L) = ρ ⊗ₘ (L ∘ₖ κ) := by
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.bind_apply hA (ProbabilityTheory.Kernel.id ∥ₖ L).measurable.aemeasurable,
    Measure.compProd_apply hA,
    Measure.lintegral_compProd (ProbabilityTheory.Kernel.measurable_coe _ hA)]
  refine lintegral_congr fun a ↦ ?_
  rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ (measurable_prodMk_left hA)]
  refine lintegral_congr fun b ↦ ?_
  rw [ProbabilityTheory.Kernel.parallelComp_apply, ProbabilityTheory.Kernel.id_apply,
    Measure.dirac_prod, Measure.map_apply (Measurable.prodMk measurable_const fun _ h ↦ h) hA]

private lemma probTvDist_dirac_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : α) (μ ν : Measure β) [SFinite μ] [SFinite ν] :
    probTvDist ((Measure.dirac a).prod μ) ((Measure.dirac a).prod ν) ≤ probTvDist μ ν := by
  rw [Measure.dirac_prod, Measure.dirac_prod]
  exact probTvDist_map_le (measurable_const.prodMk measurable_id) μ ν

private lemma probTvDist_compProd_split {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure α) [IsProbabilityMeasure ρ]
    (κ₁ κ₂ : ProbabilityTheory.Kernel α β) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {S : Set α} (hS : MeasurableSet S) {ε : ℝ} (hε : 0 ≤ ε)
    (hpt : ∀ a ∈ S, probTvDist (κ₁ a) (κ₂ a) ≤ ε) :
    probTvDist (ρ ⊗ₘ κ₁) (ρ ⊗ₘ κ₂) ≤ ε + ρ.real Sᶜ := by
  refine (probTvDist_le_iff _ _ (by positivity)).mpr fun A hA ↦ ?_
  have hm1 : Measurable fun a : α ↦ κ₁ a (Prod.mk a ⁻¹' A) :=
    ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hA
  have hm2 : Measurable fun a : α ↦ κ₂ a (Prod.mk a ⁻¹' A) :=
    ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hA
  have hf1 : ∀ᵐ a ∂ρ, κ₁ a (Prod.mk a ⁻¹' A) < ∞ := ae_of_all _ fun a ↦ measure_lt_top _ _
  have hf2 : ∀ᵐ a ∂ρ, κ₂ a (Prod.mk a ⁻¹' A) < ∞ := ae_of_all _ fun a ↦ measure_lt_top _ _
  have hi1 : Integrable (fun a : α ↦ (κ₁ a).real (Prod.mk a ⁻¹' A)) ρ :=
    Integrable.of_bound hm1.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun a ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hi2 : Integrable (fun a : α ↦ (κ₂ a).real (Prod.mk a ⁻¹' A)) ρ :=
    Integrable.of_bound hm2.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun a ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  let g : α → ℝ := fun a ↦ S.indicator (fun _ ↦ ε) a + Sᶜ.indicator (fun _ ↦ 1) a
  have hg1 : Integrable (S.indicator fun _ : α ↦ ε) ρ := (integrable_const ε).indicator hS
  have hg2 : Integrable (Sᶜ.indicator fun _ : α ↦ (1 : ℝ)) ρ :=
    (integrable_const 1).indicator hS.compl
  have hg_int : Integrable g ρ := hg1.add hg2
  have hbd_pt : ∀ a : α, |(κ₁ a).real (Prod.mk a ⁻¹' A) - (κ₂ a).real (Prod.mk a ⁻¹' A)| ≤ g a := by
    intro a
    by_cases ha : a ∈ S
    · have hnot : a ∉ Sᶜ := Set.notMem_compl_iff.mpr ha
      simp only [g, Set.indicator_of_mem ha, Set.indicator_of_notMem hnot, add_zero]
      exact (abs_measureReal_sub_le_probTvDist (κ₁ a) (κ₂ a) (measurable_prodMk_left hA)).trans
        (hpt a ha)
    · have hmem : a ∈ Sᶜ := ha
      simp only [g, Set.indicator_of_notMem ha, Set.indicator_of_mem hmem, zero_add]
      exact abs_le.mpr
        ⟨by linarith [measureReal_nonneg (μ := κ₁ a) (s := Prod.mk a ⁻¹' A),
            measureReal_le_one (μ := κ₂ a) (s := Prod.mk a ⁻¹' A)],
         by linarith [measureReal_le_one (μ := κ₁ a) (s := Prod.mk a ⁻¹' A),
            measureReal_nonneg (μ := κ₂ a) (s := Prod.mk a ⁻¹' A)]⟩
  have hg_val : ∫ a : α, g a ∂ρ = ρ.real S * ε + ρ.real Sᶜ := by
    dsimp only [g]
    rw [integral_add hg1 hg2, integral_indicator hS, integral_indicator hS.compl,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one]
  rw [measureReal_def, measureReal_def, Measure.compProd_apply hA, Measure.compProd_apply hA,
    ← integral_toReal hm1.aemeasurable hf1, ← integral_toReal hm2.aemeasurable hf2]
  change |∫ a : α, (κ₁ a).real (Prod.mk a ⁻¹' A) ∂ρ -
      ∫ a : α, (κ₂ a).real (Prod.mk a ⁻¹' A) ∂ρ| ≤ ε + ρ.real Sᶜ
  rw [← integral_sub hi1 hi2]
  calc |∫ a : α, ((κ₁ a).real (Prod.mk a ⁻¹' A) - (κ₂ a).real (Prod.mk a ⁻¹' A)) ∂ρ|
      ≤ ∫ a : α, |(κ₁ a).real (Prod.mk a ⁻¹' A) - (κ₂ a).real (Prod.mk a ⁻¹' A)| ∂ρ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun a ↦ (κ₁ a).real (Prod.mk a ⁻¹' A) - (κ₂ a).real (Prod.mk a ⁻¹' A))
    _ ≤ ∫ a : α, g a ∂ρ := integral_mono (hi1.sub hi2).abs hg_int hbd_pt
    _ = ρ.real S * ε + ρ.real Sᶜ := hg_val
    _ ≤ 1 * ε + ρ.real Sᶜ := by gcongr; exact measureReal_le_one
    _ = ε + ρ.real Sᶜ := by ring

private lemma bind_add_half {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ μ₂ : Measure α) (L : ProbabilityTheory.Kernel α β) :
    ((1 / 2 : ℝ≥0) • μ₁ + (1 / 2 : ℝ≥0) • μ₂).bind L =
      (1 / 2 : ℝ≥0) • (μ₁.bind L) + (1 / 2 : ℝ≥0) • (μ₂.bind L) := by
  ext s hs
  rw [Measure.bind_apply hs L.measurable.aemeasurable, add_apply, smul_apply,
    smul_apply, Measure.bind_apply hs L.measurable.aemeasurable,
    Measure.bind_apply hs L.measurable.aemeasurable, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure]

private lemma probTvDist_half_add_le {α : Type*} [MeasurableSpace α]
    (μ₁ μ₂ ν : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ((1 / 2 : ℝ≥0) • μ₁ + (1 / 2 : ℝ≥0) • μ₂)] :
    probTvDist ((1 / 2 : ℝ≥0) • μ₁ + (1 / 2 : ℝ≥0) • μ₂) ν ≤
      (1 / 2 : ℝ) * probTvDist μ₁ ν + (1 / 2 : ℝ) * probTvDist μ₂ ν := by
  refine (probTvDist_le_iff _ ν
    (add_nonneg (mul_nonneg (by norm_num) (probTvDist_nonneg _ _))
      (mul_nonneg (by norm_num) (probTvDist_nonneg _ _)))).mpr fun A hA ↦ ?_
  have hμ1_ne : μ₁ A ≠ ∞ := measure_ne_top μ₁ A
  have hμ2_ne : μ₂ A ≠ ∞ := measure_ne_top μ₂ A
  have hreal : ((1 / 2 : ℝ≥0) • μ₁ + (1 / 2 : ℝ≥0) • μ₂).real A =
      (1 / 2 : ℝ) * μ₁.real A + (1 / 2 : ℝ) * μ₂.real A := by
    rw [measureReal_def, add_apply, smul_apply, smul_apply,
      ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hμ1_ne)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hμ2_ne),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ← measureReal_def, ← measureReal_def]
    norm_num
  have h1 := abs_measureReal_sub_le_probTvDist μ₁ ν hA
  have h2 := abs_measureReal_sub_le_probTvDist μ₂ ν hA
  rw [hreal, show (1 / 2 : ℝ) * μ₁.real A + (1 / 2 : ℝ) * μ₂.real A - ν.real A =
      (1 / 2 : ℝ) * (μ₁.real A - ν.real A) + (1 / 2 : ℝ) * (μ₂.real A - ν.real A) by ring]
  calc |(1 / 2 : ℝ) * (μ₁.real A - ν.real A) + (1 / 2 : ℝ) * (μ₂.real A - ν.real A)|
      ≤ |(1 / 2 : ℝ) * (μ₁.real A - ν.real A)| + |(1 / 2 : ℝ) * (μ₂.real A - ν.real A)| :=
        abs_add_le _ _
    _ = (1 / 2 : ℝ) * |μ₁.real A - ν.real A| + (1 / 2 : ℝ) * |μ₂.real A - ν.real A| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (1 / 2 : ℝ) * probTvDist μ₁ ν + (1 / 2 : ℝ) * probTvDist μ₂ ν := by gcongr

/-! ### Conditional MSLR-to-GLM reduction (`thm:reduction-mslr-glm`) -/

/-- **Theorem `thm:reduction-mslr-glm`** (Conditional MSLR-to-GLM reduction):
for arbitrary deterministic covariates `x`, signs `R ∈ {-1, 1}^n`, and signal `v` satisfying
`|⟪x i, v⟫| ≤ M`, applying `nonlinearReductionKernel` entrywise to `y_i` (or
`mslrToGlmReductionKernel` to `(x_i, y_i)`) yields total-variation distance at most `δ` to the
sparse GLM target law with even link `f`. -/
theorem thm_reduction_mslr_glm {f : ℝ → ℝ} {cLink : ℕ} {cTildeLink : ℝ}
    (hE : EvenLinkAssumptions f cLink cTildeLink)
    {n d : ℕ} (hn : 1 ≤ n) {R : Fin n → ℝ} (hR : ∀ i : Fin n, R i = 1 ∨ R i = -1)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d))
    {M δ τ : ℝ} (hx : ∀ i : Fin n, |⟪x i, v⟫| ≤ M)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hτ_pos : 0 < τ)
    (hτ_ge : hE.tauConst * (Real.log (hE.tauConst * (n : ℝ) / δ)) ^ hE.tauExp +
      constCThm2 * M ^ 2 ≤ τ ^ 2) :
    let N := hE.paramN (δ / n)
    let T := Nat.ceil (4 * Real.sqrt (2 * Real.pi) * Real.log (4 * (n : ℝ) / δ))
    1 ≤ N ∧
      (∀ i : Fin n, probTvDist
        ((gaussianSourceMeasure 1 (R i * ⟪x i, v⟫)).bind (nonlinearReductionKernel f τ N T))
        (nonlinearTargetMeasure f τ ⟪x i, v⟫) ≤ δ / n) ∧
      probTvDist
        ((Measure.pi fun i : Fin n ↦ gaussianSourceMeasure 1 (R i * ⟪x i, v⟫)).bind
          (piKernelFin (nonlinearReductionKernel f τ N T) n))
        (Measure.pi fun i : Fin n ↦ nonlinearTargetMeasure f τ ⟪x i, v⟫) ≤ δ ∧
      probTvDist
        ((Measure.pi fun i : Fin n ↦
            (Measure.dirac (x i)).prod (gaussianSourceMeasure 1 (R i * ⟪x i, v⟫))).bind
          (mslrToGlmReductionKernel n d f τ N T))
        (Measure.pi fun i : Fin n ↦
          (Measure.dirac (x i)).prod (nonlinearTargetMeasure f τ ⟪x i, v⟫)) ≤ δ := by
  intro N T
  let ε : ℝ := δ / n
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hε0 : 0 < ε := div_pos hδ0 (by positivity)
  have hε1 : ε < 1 := (div_le_self hδ0.le hn_pos).trans_lt hδ1
  let Θ : Set ℝ := {θ : ℝ | θ ^ 2 ≤ M ^ 2}
  have hΘ_bdd : BddAbove ((fun θ : ℝ ↦ θ ^ 2) '' Θ) :=
    ⟨M ^ 2, by rintro _ ⟨θ, hθ, rfl⟩; exact hθ⟩
  have hΘ_sup : sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) ≤ M ^ 2 :=
    Real.sSup_le (by rintro _ ⟨θ, hθ, rfl⟩; exact hθ) (sq_nonneg M)
  have hε_eq : hE.tauConst / ε = hE.tauConst * (n : ℝ) / δ := by
    dsimp only [ε]; rw [div_div_eq_mul_div]
  have h4ε_eq : 4 / ε = 4 * (n : ℝ) / δ := by
    dsimp only [ε]; rw [div_div_eq_mul_div]
  have hτ_cor : hE.tauConst * (Real.log (hE.tauConst / ε)) ^ hE.tauExp +
      constCThm2 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) ≤ τ ^ 2 := by
    rw [hε_eq]
    have hconst := mul_le_mul_of_nonneg_left hΘ_sup constCThm2_pos.le
    linarith
  obtain ⟨hN1, hsup⟩ := probTvDist_nonlinearReductionKernel_of_evenLinkAssumptions
    hE hΘ_bdd hε0 hε1 hτ_pos hτ_cor
  rw [h4ε_eq] at hsup
  change 1 ≤ N ∧ (∀ i : Fin n, _) ∧ _ ∧ _
  have hbdd : BddAbove ((fun θ : ℝ ↦ probTvDist
      ((gaussianSourceMeasure 1 θ).bind (nonlinearReductionKernel f τ N T))
      (nonlinearTargetMeasure f τ θ)) '' Θ) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨θ, _, rfl⟩
    have : IsProbabilityMeasure
        ((gaussianSourceMeasure 1 θ).bind (nonlinearReductionKernel f τ N T)) :=
      isProbabilityMeasure_bind (nonlinearReductionKernel f τ N T).measurable.aemeasurable
        (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
    have : IsProbabilityMeasure (nonlinearTargetMeasure f τ θ) := by
      rw [ntm_eq]; exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ 1
    exact probTvDist_le_one _ _
  have hcoord : ∀ i : Fin n, probTvDist
      ((gaussianSourceMeasure 1 (R i * ⟪x i, v⟫)).bind (nonlinearReductionKernel f τ N T))
      (nonlinearTargetMeasure f τ ⟪x i, v⟫) ≤ δ / n := fun i ↦ by
    have hθ_mem : R i * ⟪x i, v⟫ ∈ Θ := by
      change (R i * ⟪x i, v⟫) ^ 2 ≤ M ^ 2
      have hR2 : (R i) ^ 2 = 1 := by rcases hR i with h | h <;> simp [h]
      calc (R i * ⟪x i, v⟫) ^ 2 = (R i) ^ 2 * |⟪x i, v⟫| ^ 2 := by rw [mul_pow, sq_abs]
        _ ≤ 1 * M ^ 2 := by rw [hR2]; gcongr; exact hx i
        _ = M ^ 2 := one_mul _
    have htgt : nonlinearTargetMeasure f τ (R i * ⟪x i, v⟫) =
        nonlinearTargetMeasure f τ ⟪x i, v⟫ := by
      rw [ntm_eq, ntm_eq]
      congr 1
      rcases hR i with h | h
      · rw [h, one_mul]
      · rw [h, neg_one_mul, neg_div, hE.even]
    rw [← htgt]
    exact (le_csSup hbdd ⟨R i * ⟪x i, v⟫, hθ_mem, rfl⟩).trans hsup
  have hprob_bind : ∀ i : Fin n, IsProbabilityMeasure
      ((gaussianSourceMeasure 1 (R i * ⟪x i, v⟫)).bind (nonlinearReductionKernel f τ N T)) :=
    fun i ↦ isProbabilityMeasure_bind (nonlinearReductionKernel f τ N T).measurable.aemeasurable
      (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  have hprob_tgt : ∀ i : Fin n, IsProbabilityMeasure (nonlinearTargetMeasure f τ ⟪x i, v⟫) :=
    fun i ↦ by rw [ntm_eq]; exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ 1
  have hy_vec : probTvDist
      ((Measure.pi fun i : Fin n ↦ gaussianSourceMeasure 1 (R i * ⟪x i, v⟫)).bind
        (piKernelFin (nonlinearReductionKernel f τ N T) n))
      (Measure.pi fun i : Fin n ↦ nonlinearTargetMeasure f τ ⟪x i, v⟫) ≤ δ := by
    rw [bind_piKernelFin]
    have htv := tvDist_pi_div_two_le
      (fun i : Fin n ↦ (gaussianSourceMeasure 1 (R i * ⟪x i, v⟫)).bind
        (nonlinearReductionKernel f τ N T))
      (fun i : Fin n ↦ nonlinearTargetMeasure f τ ⟪x i, v⟫)
    simp_rw [probTvDist_def]
    calc (1 / 2 : ℝ) * MeasureTheory.tvDist
          (Measure.pi fun i : Fin n ↦
            (gaussianSourceMeasure 1 (R i * ⟪x i, v⟫)).bind (nonlinearReductionKernel f τ N T))
          (Measure.pi fun i : Fin n ↦ nonlinearTargetMeasure f τ ⟪x i, v⟫)
        = MeasureTheory.tvDist
            (Measure.pi fun i : Fin n ↦
              (gaussianSourceMeasure 1 (R i * ⟪x i, v⟫)).bind (nonlinearReductionKernel f τ N T))
            (Measure.pi fun i : Fin n ↦ nonlinearTargetMeasure f τ ⟪x i, v⟫) / 2 := by ring
      _ ≤ ∑ i : Fin n, MeasureTheory.tvDist
            ((gaussianSourceMeasure 1 (R i * ⟪x i, v⟫)).bind (nonlinearReductionKernel f τ N T))
            (nonlinearTargetMeasure f τ ⟪x i, v⟫) / 2 := htv
      _ = ∑ i : Fin n, (1 / 2 : ℝ) * MeasureTheory.tvDist
            ((gaussianSourceMeasure 1 (R i * ⟪x i, v⟫)).bind (nonlinearReductionKernel f τ N T))
            (nonlinearTargetMeasure f τ ⟪x i, v⟫) := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ _i : Fin n, δ / (n : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            simpa only [probTvDist_def] using hcoord i
      _ = (n : ℝ) * (δ / (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have hxy_vec : probTvDist
      ((Measure.pi fun i : Fin n ↦
          (Measure.dirac (x i)).prod (gaussianSourceMeasure 1 (R i * ⟪x i, v⟫))).bind
        (mslrToGlmReductionKernel n d f τ N T))
      (Measure.pi fun i : Fin n ↦
        (Measure.dirac (x i)).prod (nonlinearTargetMeasure f τ ⟪x i, v⟫)) ≤ δ := by
    rw [mslrToGlmReductionKernel, bind_piKernelFin]
    simp_rw [mslrPairKernel, dirac_prod_bind_parallelComp_id]
    have htv := tvDist_pi_div_two_le
      (fun i : Fin n ↦ (Measure.dirac (x i)).prod
        ((gaussianSourceMeasure 1 (R i * ⟪x i, v⟫)).bind (nonlinearReductionKernel f τ N T)))
      (fun i : Fin n ↦ (Measure.dirac (x i)).prod (nonlinearTargetMeasure f τ ⟪x i, v⟫))
    simp_rw [probTvDist_def]
    calc (1 / 2 : ℝ) * MeasureTheory.tvDist
          (Measure.pi fun i : Fin n ↦ (Measure.dirac (x i)).prod
            ((gaussianSourceMeasure 1 (R i * ⟪x i, v⟫)).bind (nonlinearReductionKernel f τ N T)))
          (Measure.pi fun i : Fin n ↦
            (Measure.dirac (x i)).prod (nonlinearTargetMeasure f τ ⟪x i, v⟫))
        = MeasureTheory.tvDist
            (Measure.pi fun i : Fin n ↦ (Measure.dirac (x i)).prod
              ((gaussianSourceMeasure 1 (R i * ⟪x i, v⟫)).bind (nonlinearReductionKernel f τ N T)))
            (Measure.pi fun i : Fin n ↦
              (Measure.dirac (x i)).prod (nonlinearTargetMeasure f τ ⟪x i, v⟫)) / 2 := by ring
      _ ≤ ∑ i : Fin n, MeasureTheory.tvDist
            ((Measure.dirac (x i)).prod
              ((gaussianSourceMeasure 1 (R i * ⟪x i, v⟫)).bind (nonlinearReductionKernel f τ N T)))
            ((Measure.dirac (x i)).prod (nonlinearTargetMeasure f τ ⟪x i, v⟫)) / 2 := htv
      _ = ∑ i : Fin n, (1 / 2 : ℝ) * MeasureTheory.tvDist
            ((Measure.dirac (x i)).prod
              ((gaussianSourceMeasure 1 (R i * ⟪x i, v⟫)).bind (nonlinearReductionKernel f τ N T)))
            ((Measure.dirac (x i)).prod (nonlinearTargetMeasure f τ ⟪x i, v⟫)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i : Fin n, probTvDist
            ((gaussianSourceMeasure 1 (R i * ⟪x i, v⟫)).bind (nonlinearReductionKernel f τ N T))
            (nonlinearTargetMeasure f τ ⟪x i, v⟫) :=
          Finset.sum_le_sum fun i _ ↦ by
            simpa only [probTvDist_def] using probTvDist_dirac_prod_le (x i)
              ((gaussianSourceMeasure 1 (R i * ⟪x i, v⟫)).bind (nonlinearReductionKernel f τ N T))
              (nonlinearTargetMeasure f τ ⟪x i, v⟫)
      _ ≤ ∑ _i : Fin n, δ / (n : ℝ) := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (n : ℝ) * (δ / (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = δ := mul_div_cancel₀ δ (by positivity)
  exact ⟨hN1, hcoord, hy_vec, hxy_vec⟩

/-! ### High-probability Gaussian inner-product bounds (`remark:MSLR-GLM`, `high-prob-event`) -/

private lemma measureReal_pi_inner_ge_le {n d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (hv : ‖v‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {x | t ≤ |⟪x i, v⟫|} ≤ Real.exp (-t ^ 2 / 2) := by
  let μ := Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
  have hm1 : Measurable (Function.eval i : (Fin n → EuclideanSpace ℝ (Fin d)) → _) :=
    measurable_pi_apply i
  have hm2 : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, v⟫) :=
    (continuous_id.inner continuous_const).measurable
  have hmeas_set : MeasurableSet {z : ℝ | t ≤ |z|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hmap_eval : μ.map (Function.eval i) = stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    (MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) i).map_eq
  have hmap : μ.map (fun x ↦ ⟪x i, v⟫) =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (‖v‖ ^ 2)) := by
    rw [show (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ⟪x i, v⟫) =
        (fun y ↦ ⟪y, v⟫) ∘ (Function.eval i) from rfl,
      ← Measure.map_map hm2 hm1, hmap_eval, map_inner_stdGaussian v]
  have hm : Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ⟪x i, v⟫ := hm2.comp hm1
  calc μ.real {x | t ≤ |⟪x i, v⟫|}
      = (μ.map (fun x ↦ ⟪x i, v⟫)).real {z : ℝ | t ≤ |z|} := by
          simp_rw [measureReal_def]
          rw [Measure.map_apply hm hmeas_set]
          rfl
    _ ≤ Real.exp (-t ^ 2 / 2) := by
          rw [hmap]; exact gaussianReal_abs_ge_le (norm_nonneg v) hv ht

/-- **Remark `remark:MSLR-GLM`**: when `x_i ~ 𝓝(0, I_d)` are i.i.d. and `‖v‖ ≤ 1`,
`P(∀ i, |⟪x_i, v⟫| ≤ 2 √(log n)) ≥ 1 - n⁻¹` (`1 ≤ n`). -/
theorem remark_mslr_glm_high_prob {n d : ℕ} (hn : 1 ≤ n) (v : EuclideanSpace ℝ (Fin d))
    (hv : ‖v‖ ≤ 1) :
    1 - (n : ℝ)⁻¹ ≤
      (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {x | ∀ i : Fin n, |⟪x i, v⟫| ≤ 2 * Real.sqrt (Real.log n)} := by
  let μ := Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
  let t : ℝ := 2 * Real.sqrt (Real.log n)
  let S : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin n, |⟪x i, v⟫| ≤ t}
  have ht0 : 0 ≤ t := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋂ i : Fin n, {x | |⟪x i, v⟫| ≤ t} from by ext x; simp [S]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      (continuous_abs.measurable.comp ((continuous_id.inner continuous_const).measurable.comp
        (measurable_pi_apply i)))
      measurable_const
  have hsub : Sᶜ ⊆ ⋃ i : Fin n, {x | t ≤ |⟪x i, v⟫|} := fun x hx ↦ by
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨i, hi⟩ := hx
    exact Set.mem_iUnion.mpr ⟨i, hi.le⟩
  have hexp_val : Real.exp (-t ^ 2 / 2) = (n : ℝ) ^ (-2 : ℤ) := by
    have ht_sq : -t ^ 2 / 2 = -2 * Real.log n := by
      dsimp only [t]
      rw [mul_pow, Real.sq_sqrt hlog0]
      ring
    rw [ht_sq, show (-2 : ℝ) * Real.log n = Real.log ((n : ℝ) ^ (-2 : ℤ)) by
      rw [Real.log_zpow]; push_cast; ring]
    exact Real.exp_log (zpow_pos hn_pos _)
  have hμ_compl : μ.real Sᶜ ≤ (n : ℝ)⁻¹ := by
    have hmono : μ Sᶜ ≤ ∑ i : Fin n, μ {x | t ≤ |⟪x i, v⟫|} :=
      (measure_mono hsub).trans (measure_iUnion_fintype_le μ _)
    have hr : μ.real Sᶜ ≤ ∑ i : Fin n, μ.real {x | t ≤ |⟪x i, v⟫|} := by
      have hfin : ∑ i : Fin n, μ {x | t ≤ |⟪x i, v⟫|} < ∞ :=
        ENNReal.sum_lt_top.mpr fun i _ ↦ measure_lt_top _ _
      simp_rw [measureReal_def]
      rw [← ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _)]
      exact ENNReal.toReal_mono hfin.ne hmono
    calc μ.real Sᶜ ≤ ∑ i : Fin n, μ.real {x | t ≤ |⟪x i, v⟫|} := hr
      _ ≤ ∑ _i : Fin n, (n : ℝ) ^ (-2 : ℤ) :=
          Finset.sum_le_sum fun i _ ↦ hexp_val ▸ measureReal_pi_inner_ge_le v hv ht0 i
      _ = (n : ℝ) * (n : ℝ) ^ (-2 : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (n : ℝ)⁻¹ := by
          rw [show (n : ℝ) ^ (-2 : ℤ) = ((n : ℝ) ^ 2)⁻¹ from zpow_neg (n : ℝ) 2]
          field_simp [hn_pos.ne']
  rw [measureReal_compl hS_meas, probReal_univ] at hμ_compl
  linarith

/-- Log-squared high-probability Gaussian tail bounds:
for `2 ≤ n` and `‖v‖ ≤ 1`, a single `x ~ 𝓝(0, I_d)` satisfies `|⟪x, v⟫| ≤ 10 log^2(n)` with
probability at least `1 - n^(-4)`, and `n` i.i.d. draws satisfy `∀ i, |⟪x_i, v⟫| ≤ 10 log^2(n)`
with probability at least `1 - n^(-3)`. -/
theorem thm_hardness_glm_high_prob_log2 {n d : ℕ} (hn : 2 ≤ n) (v : EuclideanSpace ℝ (Fin d))
    (hv : ‖v‖ ≤ 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {x | 10 * (Real.log n) ^ 2 < |⟪x, v⟫|} ≤ (n : ℝ) ^ (-4 : ℤ) ∧
      1 - (n : ℝ) ^ (-4 : ℤ) ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {x | |⟪x, v⟫| ≤ 10 * (Real.log n) ^ 2} ∧
      1 - (n : ℝ) ^ (-3 : ℤ) ≤
        (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).real
          {x | ∀ i : Fin n, |⟪x i, v⟫| ≤ 10 * (Real.log n) ^ 2} := by
  let t : ℝ := 10 * (Real.log n) ^ 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2 : (2 / 3 : ℝ) ≤ Real.log n := by
    have h1 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two (by exact_mod_cast hn)
    exact h1.trans h2
  have ht0 : 0 ≤ t := by positivity
  have hexp_le : Real.exp (-t ^ 2 / 2) ≤ (n : ℝ) ^ (-4 : ℤ) := by
    have hlog3 : (8 / 27 : ℝ) ≤ (Real.log n) ^ 3 := by
      simpa only [div_pow, show (2 : ℝ) ^ 3 = 8 by norm_num, show (3 : ℝ) ^ 3 = 27 by norm_num]
        using pow_le_pow_left₀ (by norm_num) hlog2 3
    have h50 : 4 * Real.log n ≤ 50 * (Real.log n) ^ 4 := by
      have h4 : (4 : ℝ) ≤ 50 * (Real.log n) ^ 3 := by linarith
      calc 4 * Real.log n ≤ (50 * (Real.log n) ^ 3) * Real.log n := by gcongr
        _ = 50 * (Real.log n) ^ 4 := by ring
    have ht_sq : -t ^ 2 / 2 = -50 * (Real.log n) ^ 4 := by
      dsimp only [t]; ring
    have hexp_eq : Real.exp (-4 * Real.log n) = (n : ℝ) ^ (-4 : ℤ) := by
      rw [show -4 * Real.log n = Real.log ((n : ℝ) ^ (-4 : ℤ)) by
        rw [Real.log_zpow]; push_cast; ring]
      exact Real.exp_log (zpow_pos hn_pos _)
    calc Real.exp (-t ^ 2 / 2) ≤ Real.exp (-4 * Real.log n) :=
          Real.exp_le_exp.mpr (by linarith [ht_sq, h50])
      _ = (n : ℝ) ^ (-4 : ℤ) := hexp_eq
  have hsingle_ge : (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | t ≤ |⟪x, v⟫|} ≤
      (n : ℝ) ^ (-4 : ℤ) := by
    have hm : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, v⟫ :=
      (continuous_id.inner continuous_const).measurable
    have hmeas_set : MeasurableSet {z : ℝ | t ≤ |z|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    calc (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | t ≤ |⟪x, v⟫|}
        = ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun y ↦ ⟪y, v⟫)).real
            {z : ℝ | t ≤ |z|} := by
          simp_rw [measureReal_def]
          rw [Measure.map_apply hm hmeas_set]
          rfl
      _ ≤ Real.exp (-t ^ 2 / 2) := by
          rw [map_inner_stdGaussian v]; exact gaussianReal_abs_ge_le (norm_nonneg v) hv ht0
      _ ≤ (n : ℝ) ^ (-4 : ℤ) := hexp_le
  have hsingle_gt : (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | t < |⟪x, v⟫|} ≤
      (n : ℝ) ^ (-4 : ℤ) := by
    have hsub_single : {x : EuclideanSpace ℝ (Fin d) | t < |⟪x, v⟫|} ⊆
        {x : EuclideanSpace ℝ (Fin d) | t ≤ |⟪x, v⟫|} := fun _ hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact le_of_lt hx
    exact (measureReal_mono hsub_single).trans hsingle_ge
  have hsingle_le : 1 - (n : ℝ) ^ (-4 : ℤ) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | |⟪x, v⟫| ≤ t} := by
    have hmeas_le : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | |⟪x, v⟫| ≤ t} :=
      measurableSet_le (continuous_id.inner continuous_const).abs.measurable measurable_const
    have hcompl : {x : EuclideanSpace ℝ (Fin d) | |⟪x, v⟫| ≤ t}ᶜ =
        {x : EuclideanSpace ℝ (Fin d) | t < |⟪x, v⟫|} := by
      ext x; simp [Set.mem_ofPred_eq]
    have hc := measureReal_compl (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) hmeas_le
    rw [hcompl, probReal_univ] at hc
    linarith
  refine ⟨hsingle_gt, hsingle_le, ?_⟩
  let μ := Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
  let S : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin n, |⟪x i, v⟫| ≤ t}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋂ i : Fin n, {x | |⟪x i, v⟫| ≤ t} from by ext x; simp [S]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      (continuous_abs.measurable.comp ((continuous_id.inner continuous_const).measurable.comp
        (measurable_pi_apply i)))
      measurable_const
  have hsub : Sᶜ ⊆ ⋃ i : Fin n, {x | t ≤ |⟪x i, v⟫|} := fun x hx ↦ by
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨i, hi⟩ := hx
    exact Set.mem_iUnion.mpr ⟨i, hi.le⟩
  have hμ_compl : μ.real Sᶜ ≤ (n : ℝ) ^ (-3 : ℤ) := by
    have hmono : μ Sᶜ ≤ ∑ i : Fin n, μ {x | t ≤ |⟪x i, v⟫|} :=
      (measure_mono hsub).trans (measure_iUnion_fintype_le μ _)
    have hr : μ.real Sᶜ ≤ ∑ i : Fin n, μ.real {x | t ≤ |⟪x i, v⟫|} := by
      have hfin : ∑ i : Fin n, μ {x | t ≤ |⟪x i, v⟫|} < ∞ :=
        ENNReal.sum_lt_top.mpr fun i _ ↦ measure_lt_top _ _
      simp_rw [measureReal_def]
      rw [← ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _)]
      exact ENNReal.toReal_mono hfin.ne hmono
    calc μ.real Sᶜ ≤ ∑ i : Fin n, μ.real {x | t ≤ |⟪x i, v⟫|} := hr
      _ ≤ ∑ _i : Fin n, (n : ℝ) ^ (-4 : ℤ) :=
          Finset.sum_le_sum fun i _ ↦ (measureReal_pi_inner_ge_le v hv ht0 i).trans hexp_le
      _ = (n : ℝ) * (n : ℝ) ^ (-4 : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (n : ℝ) ^ (-3 : ℤ) := by
          rw [show (n : ℝ) ^ (-4 : ℤ) = ((n : ℝ) ^ 4)⁻¹ from zpow_neg (n : ℝ) 4,
            show (n : ℝ) ^ (-3 : ℤ) = ((n : ℝ) ^ 3)⁻¹ from zpow_neg (n : ℝ) 3]
          field_simp [hn_pos.ne']
  rw [measureReal_compl hS_meas, probReal_univ] at hμ_compl
  linarith

/-! ### Unconditional high-probability MSLR-to-GLM TV reduction (`thm:hardness-glm`) -/

/-- Total-variation reduction from `n`-sample MSLR (fixed signs `R ∈ {-1, 1}^n` or i.i.d.
Rademacher signs) to the `n`-sample sparse GLM model with even link `f`, integrating over Gaussian
covariates `x_i ~ 𝓝(0, I_d)` using the `10 log^2(n)` truncation event. -/
theorem thm_hardness_glm_tv {f : ℝ → ℝ} {cLink : ℕ} {cTildeLink : ℝ}
    (hE : EvenLinkAssumptions f cLink cTildeLink)
    {n d : ℕ} (hn : 2 ≤ n) (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ ≤ 1)
    {δ τ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hτ_pos : 0 < τ)
    (hτ_ge : hE.tauConst * (Real.log (hE.tauConst * (n : ℝ) / δ)) ^ hE.tauExp +
      constCThm2 * (10 * (Real.log n) ^ 2) ^ 2 ≤ τ ^ 2) :
    let N := hE.paramN (δ / n)
    let T := Nat.ceil (4 * Real.sqrt (2 * Real.pi) * Real.log (4 * (n : ℝ) / δ))
    1 ≤ N ∧
      (∀ {R : Fin n → ℝ}, (∀ i : Fin n, R i = 1 ∨ R i = -1) →
        probTvDist
          ((mslrJointMeasure n d R v).bind (mslrToGlmReductionKernel n d f τ N T))
          (sparseGLMJointMeasure n d f τ v) ≤ δ + (n : ℝ) ^ (-3 : ℤ)) ∧
      probTvDist
        ((mslrRademacherJointMeasure n d v).bind (mslrToGlmReductionKernel n d f τ N T))
        (sparseGLMJointMeasure n d f τ v) ≤ δ + (n : ℝ) ^ (-3 : ℤ) := by
  intro N T
  let ε : ℝ := δ / n
  let M : ℝ := 10 * (Real.log n) ^ 2
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hε0 : 0 < ε := div_pos hδ0 (by positivity)
  have hε1 : ε < 1 := (div_le_self hδ0.le hn_pos).trans_lt hδ1
  let Θ : Set ℝ := {θ : ℝ | θ ^ 2 ≤ M ^ 2}
  have hΘ_bdd : BddAbove ((fun θ : ℝ ↦ θ ^ 2) '' Θ) :=
    ⟨M ^ 2, by rintro _ ⟨θ, hθ, rfl⟩; exact hθ⟩
  have hΘ_sup : sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) ≤ M ^ 2 :=
    Real.sSup_le (by rintro _ ⟨θ, hθ, rfl⟩; exact hθ) (sq_nonneg M)
  have hε_eq : hE.tauConst / ε = hE.tauConst * (n : ℝ) / δ := by
    dsimp only [ε]; rw [div_div_eq_mul_div]
  have h4ε_eq : 4 / ε = 4 * (n : ℝ) / δ := by
    dsimp only [ε]; rw [div_div_eq_mul_div]
  have hτ_cor : hE.tauConst * (Real.log (hE.tauConst / ε)) ^ hE.tauExp +
      constCThm2 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) ≤ τ ^ 2 := by
    rw [hε_eq]
    have hconst := mul_le_mul_of_nonneg_left hΘ_sup constCThm2_pos.le
    linarith
  obtain ⟨hN1, hsup⟩ := probTvDist_nonlinearReductionKernel_of_evenLinkAssumptions
    hE hΘ_bdd hε0 hε1 hτ_pos hτ_cor
  rw [h4ε_eq] at hsup
  have hf_meas : Measurable f := hE.linkAssump.smooth.continuous.measurable
  have hbdd : BddAbove ((fun θ : ℝ ↦ probTvDist
      ((gaussianSourceMeasure 1 θ).bind (nonlinearReductionKernel f τ N T))
      (nonlinearTargetMeasure f τ θ)) '' Θ) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨θ, _, rfl⟩
    have : IsProbabilityMeasure
        ((gaussianSourceMeasure 1 θ).bind (nonlinearReductionKernel f τ N T)) :=
      isProbabilityMeasure_bind (nonlinearReductionKernel f τ N T).measurable.aemeasurable
        (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
    have : IsProbabilityMeasure (nonlinearTargetMeasure f τ θ) := by
      rw [ntm_eq]; exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ 1
    exact probTvDist_le_one _ _
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | |⟪x, v⟫| ≤ M}
  have hS_meas : MeasurableSet S :=
    measurableSet_le (continuous_id.inner continuous_const).abs.measurable measurable_const
  have hS_compl : (stdGaussian (EuclideanSpace ℝ (Fin d))).real Sᶜ ≤ (n : ℝ) ^ (-4 : ℤ) := by
    have hp := (thm_hardness_glm_high_prob_log2 hn v hv).2.1
    rw [measureReal_compl hS_meas, probReal_univ]
    linarith
  have hsample : ∀ r : ℝ, r = 1 ∨ r = -1 →
      probTvDist ((mslrSampleMeasure d r v).bind (mslrPairKernel d f τ N T))
        (sparseGLMSampleMeasure d f τ v) ≤ δ / (n : ℝ) + (n : ℝ) ^ (-4 : ℤ) := by
    intro r hr
    rw [mslrSampleMeasure, sparseGLMSampleMeasure, mslrPairKernel, compProd_bind_id_parallelComp]
    have hpt : ∀ x ∈ S, probTvDist
        (((nonlinearReductionKernel f τ N T) ∘ₖ (mslrYKernel d r v)) x)
        (sparseGLMYKernel d f τ v x) ≤ δ / (n : ℝ) := fun x hx ↦ by
      rw [ProbabilityTheory.Kernel.comp_apply, mslrYKernel_apply,
        sparseGLMYKernel_apply hf_meas, ← gsm_one, ← ntm_eq]
      have hθ_mem : r * ⟪x, v⟫ ∈ Θ := by
        change (r * ⟪x, v⟫) ^ 2 ≤ M ^ 2
        have hr2 : r ^ 2 = 1 := by rcases hr with h | h <;> simp [h]
        calc (r * ⟪x, v⟫) ^ 2 = r ^ 2 * |⟪x, v⟫| ^ 2 := by rw [mul_pow, sq_abs]
          _ ≤ 1 * M ^ 2 := by rw [hr2]; gcongr; exact hx
          _ = M ^ 2 := one_mul _
      have htgt : nonlinearTargetMeasure f τ (r * ⟪x, v⟫) =
          nonlinearTargetMeasure f τ ⟪x, v⟫ := by
        rw [ntm_eq, ntm_eq]; congr 1
        rcases hr with h | h
        · rw [h, one_mul]
        · rw [h, neg_one_mul, neg_div, hE.even]
      rw [← htgt]
      exact (le_csSup hbdd ⟨r * ⟪x, v⟫, hθ_mem, rfl⟩).trans hsup
    exact (probTvDist_compProd_split (stdGaussian (EuclideanSpace ℝ (Fin d)))
      ((nonlinearReductionKernel f τ N T) ∘ₖ (mslrYKernel d r v))
      (sparseGLMYKernel d f τ v) hS_meas hε0.le hpt).trans (by linarith)
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsum_bound : (n : ℝ) * (δ / (n : ℝ) + (n : ℝ) ^ (-4 : ℤ)) = δ + (n : ℝ) ^ (-3 : ℤ) := by
    rw [mul_add, mul_div_cancel₀ δ hn_real_pos.ne',
      show (n : ℝ) ^ (-4 : ℤ) = ((n : ℝ) ^ 4)⁻¹ from zpow_neg (n : ℝ) 4,
      show (n : ℝ) ^ (-3 : ℤ) = ((n : ℝ) ^ 3)⁻¹ from zpow_neg (n : ℝ) 3]
    field_simp [hn_real_pos.ne']
  have hrad_sample :
      probTvDist ((mslrRademacherSampleMeasure d v).bind (mslrPairKernel d f τ N T))
        (sparseGLMSampleMeasure d f τ v) ≤ δ / (n : ℝ) + (n : ℝ) ^ (-4 : ℤ) := by
    rw [mslrRademacherSampleMeasure_eq_half, bind_add_half]
    have hprob_m1 : IsProbabilityMeasure
        ((mslrSampleMeasure d (-1) v).bind (mslrPairKernel d f τ N T)) :=
      isProbabilityMeasure_bind (mslrPairKernel d f τ N T).measurable.aemeasurable
        (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
    have hprob_p1 : IsProbabilityMeasure
        ((mslrSampleMeasure d 1 v).bind (mslrPairKernel d f τ N T)) :=
      isProbabilityMeasure_bind (mslrPairKernel d f τ N T).measurable.aemeasurable
        (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
    have hprob_mix : IsProbabilityMeasure
        ((1 / 2 : ℝ≥0) • ((mslrSampleMeasure d (-1) v).bind (mslrPairKernel d f τ N T)) +
          (1 / 2 : ℝ≥0) • ((mslrSampleMeasure d 1 v).bind (mslrPairKernel d f τ N T))) := by
      rw [← bind_add_half, ← mslrRademacherSampleMeasure_eq_half]
      exact isProbabilityMeasure_bind (mslrPairKernel d f τ N T).measurable.aemeasurable
        (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
    have hhalf := probTvDist_half_add_le
      ((mslrSampleMeasure d (-1) v).bind (mslrPairKernel d f τ N T))
      ((mslrSampleMeasure d 1 v).bind (mslrPairKernel d f τ N T))
      (sparseGLMSampleMeasure d f τ v)
    have h1 := hsample (-1) (Or.inr rfl)
    have h2 := hsample 1 (Or.inl rfl)
    linarith
  refine ⟨hN1, fun {R} hR ↦ ?_, ?_⟩
  · have hprob_bind : ∀ i : Fin n, IsProbabilityMeasure
        ((mslrSampleMeasure d (R i) v).bind (mslrPairKernel d f τ N T)) := fun i ↦
      isProbabilityMeasure_bind (mslrPairKernel d f τ N T).measurable.aemeasurable
        (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
    rw [mslrJointMeasure, sparseGLMJointMeasure, mslrToGlmReductionKernel, bind_piKernelFin]
    have htv := tvDist_pi_div_two_le
      (fun i : Fin n ↦ (mslrSampleMeasure d (R i) v).bind (mslrPairKernel d f τ N T))
      (fun _ : Fin n ↦ sparseGLMSampleMeasure d f τ v)
    simp_rw [probTvDist_def]
    calc (1 / 2 : ℝ) * MeasureTheory.tvDist
          (Measure.pi fun i : Fin n ↦
            (mslrSampleMeasure d (R i) v).bind (mslrPairKernel d f τ N T))
          (Measure.pi fun _ : Fin n ↦ sparseGLMSampleMeasure d f τ v)
        = MeasureTheory.tvDist
            (Measure.pi fun i : Fin n ↦
              (mslrSampleMeasure d (R i) v).bind (mslrPairKernel d f τ N T))
            (Measure.pi fun _ : Fin n ↦ sparseGLMSampleMeasure d f τ v) / 2 := by ring
      _ ≤ ∑ i : Fin n, MeasureTheory.tvDist
            ((mslrSampleMeasure d (R i) v).bind (mslrPairKernel d f τ N T))
            (sparseGLMSampleMeasure d f τ v) / 2 := htv
      _ = ∑ i : Fin n, (1 / 2 : ℝ) * MeasureTheory.tvDist
            ((mslrSampleMeasure d (R i) v).bind (mslrPairKernel d f τ N T))
            (sparseGLMSampleMeasure d f τ v) := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ _i : Fin n, (δ / (n : ℝ) + (n : ℝ) ^ (-4 : ℤ)) :=
          Finset.sum_le_sum fun i _ ↦ by
            simpa only [probTvDist_def] using hsample (R i) (hR i)
      _ = δ + (n : ℝ) ^ (-3 : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_bound]
  · have hprob_bind : IsProbabilityMeasure
        ((mslrRademacherSampleMeasure d v).bind (mslrPairKernel d f τ N T)) :=
      isProbabilityMeasure_bind (mslrPairKernel d f τ N T).measurable.aemeasurable
        (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
    rw [mslrRademacherJointMeasure, sparseGLMJointMeasure, mslrToGlmReductionKernel,
      bind_piKernelFin]
    have htv := tvDist_pi_div_two_le
      (fun _ : Fin n ↦ (mslrRademacherSampleMeasure d v).bind (mslrPairKernel d f τ N T))
      (fun _ : Fin n ↦ sparseGLMSampleMeasure d f τ v)
    simp_rw [probTvDist_def]
    calc (1 / 2 : ℝ) * MeasureTheory.tvDist
          (Measure.pi fun _ : Fin n ↦
            (mslrRademacherSampleMeasure d v).bind (mslrPairKernel d f τ N T))
          (Measure.pi fun _ : Fin n ↦ sparseGLMSampleMeasure d f τ v)
        = MeasureTheory.tvDist
            (Measure.pi fun _ : Fin n ↦
              (mslrRademacherSampleMeasure d v).bind (mslrPairKernel d f τ N T))
            (Measure.pi fun _ : Fin n ↦ sparseGLMSampleMeasure d f τ v) / 2 := by ring
      _ ≤ ∑ _i : Fin n, MeasureTheory.tvDist
            ((mslrRademacherSampleMeasure d v).bind (mslrPairKernel d f τ N T))
            (sparseGLMSampleMeasure d f τ v) / 2 := htv
      _ = ∑ _i : Fin n, (1 / 2 : ℝ) * MeasureTheory.tvDist
            ((mslrRademacherSampleMeasure d v).bind (mslrPairKernel d f τ N T))
            (sparseGLMSampleMeasure d f τ v) := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ _i : Fin n, (δ / (n : ℝ) + (n : ℝ) ^ (-4 : ℤ)) :=
          Finset.sum_le_sum fun _ _ ↦ by simpa only [probTvDist_def] using hrad_sample
      _ = δ + (n : ℝ) ^ (-3 : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_bound]

/-- Specialization of `thm_hardness_glm_tv` at `δ = n⁻¹`, yielding total-variation distance at
most `2 * n⁻¹` (Eq. `\eqref{TV-H1-glm}` in `proof-applications.tex`). -/
theorem thm_hardness_glm_tv_inv {f : ℝ → ℝ} {cLink : ℕ} {cTildeLink : ℝ}
    (hE : EvenLinkAssumptions f cLink cTildeLink)
    {n d : ℕ} (hn : 2 ≤ n) (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ ≤ 1)
    {τ : ℝ} (hτ_pos : 0 < τ)
    (hτ_ge : hE.tauConst * (Real.log (hE.tauConst * (n : ℝ) ^ 2)) ^ hE.tauExp +
      constCThm2 * (10 * (Real.log n) ^ 2) ^ 2 ≤ τ ^ 2) :
    let N := hE.paramN ((n : ℝ)⁻¹ ^ 2)
    let T := Nat.ceil (4 * Real.sqrt (2 * Real.pi) * Real.log (4 * (n : ℝ) ^ 2))
    1 ≤ N ∧
      probTvDist
        ((mslrRademacherJointMeasure n d v).bind (mslrToGlmReductionKernel n d f τ N T))
        (sparseGLMJointMeasure n d f τ v) ≤ 2 * (n : ℝ)⁻¹ := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hδ0 : 0 < (n : ℝ)⁻¹ := by positivity
  have hδ1 : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hdiv1 : hE.tauConst * (n : ℝ) / (n : ℝ)⁻¹ = hE.tauConst * (n : ℝ) ^ 2 := by
    rw [div_inv_eq_mul]; ring
  have hdiv2 : 4 * (n : ℝ) / (n : ℝ)⁻¹ = 4 * (n : ℝ) ^ 2 := by
    rw [div_inv_eq_mul]; ring
  have hτ' : hE.tauConst * (Real.log (hE.tauConst * (n : ℝ) / (n : ℝ)⁻¹)) ^ hE.tauExp +
      constCThm2 * (10 * (Real.log n) ^ 2) ^ 2 ≤ τ ^ 2 := by
    rw [hdiv1]; exact hτ_ge
  obtain ⟨hN1, _, hrad⟩ := thm_hardness_glm_tv hE hn v hv hδ0 hδ1 hτ_pos hτ'
  have hinv_le : (n : ℝ) ^ (-3 : ℤ) ≤ (n : ℝ)⁻¹ := by
    rw [show (n : ℝ) ^ (-3 : ℤ) = ((n : ℝ) ^ 3)⁻¹ from zpow_neg (n : ℝ) 3]
    exact inv_anti₀ (by linarith) (le_self_pow₀ (by linarith) (by decide : 3 ≠ 0))
  have hsq_eq : (n : ℝ)⁻¹ / (n : ℝ) = (n : ℝ)⁻¹ ^ 2 := by ring
  rw [hsq_eq] at hN1 hrad
  refine ⟨hN1, ?_⟩
  rw [hdiv2] at hrad
  exact hrad.trans (by linarith)

/-! ### Estimation probability transfer (`thm:hardness-glm`, `corollary:spr`) -/

/-- **Corollary `thm:hardness-glm`** (Distributional estimation probability transfer from MSLR to
sparse GLMs with even link `f`): any measurable estimator `A` achieving error `≤ r` on
`sparseGLMJointMeasure n d f τ v` (respectively unit-threshold `sparseGLMJointMeasure n d f 1 w`
with `v = τ • w`) transfers to an estimator on `mslrRademacherJointMeasure n d v` achieving error
`≤ r` (respectively `≤ τ * r`) with probability at most `2 * n⁻¹` smaller. -/
theorem thm_hardness_glm_transfer {f : ℝ → ℝ} {cLink : ℕ} {cTildeLink : ℝ}
    (hE : EvenLinkAssumptions f cLink cTildeLink)
    {n d : ℕ} (hn : 2 ≤ n) (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ ≤ 1)
    {τ : ℝ} (hτ_pos : 0 < τ)
    (hτ_ge : hE.tauConst * (Real.log (hE.tauConst * (n : ℝ) ^ 2)) ^ hE.tauExp +
      constCThm2 * (10 * (Real.log n) ^ 2) ^ 2 ≤ τ ^ 2)
    {A : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)}
    (hA : Measurable A) (r : ℝ) :
    let N := hE.paramN ((n : ℝ)⁻¹ ^ 2)
    let T := Nat.ceil (4 * Real.sqrt (2 * Real.pi) * Real.log (4 * (n : ℝ) ^ 2))
    1 ≤ N ∧
      (sparseGLMJointMeasure n d f τ v).real {z | ‖A z - v‖ ≤ r} - 2 * (n : ℝ)⁻¹ ≤
        ((mslrRademacherJointMeasure n d v).bind
          (mslrToGlmReductionKernel n d f τ N T)).real {z | ‖A z - v‖ ≤ r} ∧
      ∀ w : EuclideanSpace ℝ (Fin d), v = τ • w →
        (sparseGLMJointMeasure n d f 1 w).real {z | ‖A z - w‖ ≤ r} - 2 * (n : ℝ)⁻¹ ≤
          ((mslrRademacherJointMeasure n d v).bind
            (mslrToGlmReductionKernel n d f τ N T)).real {z | ‖τ • A z - v‖ ≤ τ * r} := by
  have htv := thm_hardness_glm_tv_inv hE hn v hv hτ_pos hτ_ge
  let N := hE.paramN ((n : ℝ)⁻¹ ^ 2)
  let T := Nat.ceil (4 * Real.sqrt (2 * Real.pi) * Real.log (4 * (n : ℝ) ^ 2))
  have hN1 : 1 ≤ N := htv.1
  have htv_bd : probTvDist
      ((mslrRademacherJointMeasure n d v).bind (mslrToGlmReductionKernel n d f τ N T))
      (sparseGLMJointMeasure n d f τ v) ≤ 2 * (n : ℝ)⁻¹ := htv.2
  have hprob_bind : IsProbabilityMeasure
      ((mslrRademacherJointMeasure n d v).bind (mslrToGlmReductionKernel n d f τ N T)) :=
    isProbabilityMeasure_bind (mslrToGlmReductionKernel n d f τ N T).measurable.aemeasurable
      (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  have hf_meas : Measurable f := hE.linkAssump.smooth.continuous.measurable
  have htransfer : ∀ u : EuclideanSpace ℝ (Fin d),
      (sparseGLMJointMeasure n d f τ v).real {z | ‖A z - u‖ ≤ r} - 2 * (n : ℝ)⁻¹ ≤
        ((mslrRademacherJointMeasure n d v).bind
          (mslrToGlmReductionKernel n d f τ N T)).real {z | ‖A z - u‖ ≤ r} := fun u ↦ by
    have hE_meas : MeasurableSet {z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ | ‖A z - u‖ ≤ r} :=
      measurableSet_le (hA.sub measurable_const).norm measurable_const
    have habs := abs_measureReal_sub_le_probTvDist
      ((mslrRademacherJointMeasure n d v).bind (mslrToGlmReductionKernel n d f τ N T))
      (sparseGLMJointMeasure n d f τ v) hE_meas
    linarith [(abs_le.mp (habs.trans htv_bd)).1]
  refine ⟨hN1, htransfer v, fun w hw ↦ ?_⟩
  have hscaled : sparseGLMJointMeasure n d f τ v = sparseGLMJointMeasure n d f 1 w := by
    rw [sparseGLMJointMeasure_eq_scaled hf_meas, hw, smul_smul, inv_mul_cancel₀ hτ_pos.ne',
      one_smul]
  have hset_eq : {z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ | ‖τ • A z - v‖ ≤ τ * r} =
      {z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ | ‖A z - w‖ ≤ r} := by
    ext z
    simp only [Set.mem_ofPred_eq, hw, ← smul_sub, norm_smul, Real.norm_of_nonneg hτ_pos.le,
      mul_le_mul_iff_right₀ hτ_pos]
  rw [hset_eq, ← hscaled]
  exact htransfer w

/-- **Corollary `corollary:spr`** (Sparse phase retrieval reduction and estimation transfer):
instantiating `thm_hardness_glm_tv_inv` and `thm_hardness_glm_transfer` for `f θ = θ ^ 2`
(`B = 2`, `tauExp = 24`) reduces `n`-sample MSLR with signal `v = sparseBinaryVector d S (τ * η)`
to `n`-sample sparse phase retrieval `sparsePhaseRetrievalJointMeasure n d w` with `k`-sparse signal
`w = sparseBinaryVector d S η` within TV distance `2 * n⁻¹`. -/
theorem cor_spr :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {n d k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (S : Finset (Fin d)) (hS : S.card = k)
        {η τ : ℝ} (hτ_pos : 0 < τ) (hητ : τ * |η| ≤ 1)
        (hτ_ge : C * (Real.log (C * (n : ℝ) ^ 2)) ^ 24 +
          constCThm2 * (10 * (Real.log n) ^ 2) ^ 2 ≤ τ ^ 2),
        let w : EuclideanSpace ℝ (Fin d) := sparseBinaryVector d S η
        let v : EuclideanSpace ℝ (Fin d) := sparseBinaryVector d S (τ * η)
        let f : ℝ → ℝ := fun θ ↦ θ ^ 2
        let hE := evenLinkAssumptions_monomial (B := 2) (by norm_num) (by decide)
        let N := hE.paramN ((n : ℝ)⁻¹ ^ 2)
        let T := Nat.ceil (4 * Real.sqrt (2 * Real.pi) * Real.log (4 * (n : ℝ) ^ 2))
        1 ≤ N ∧
          probTvDist
            ((mslrRademacherJointMeasure n d v).bind (mslrToGlmReductionKernel n d f τ N T))
            (sparsePhaseRetrievalJointMeasure n d w) ≤ 2 * (n : ℝ)⁻¹ ∧
          ∀ {A : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)},
            Measurable A → ∀ r : ℝ,
            (sparsePhaseRetrievalJointMeasure n d w).real {z | ‖A z - w‖ ≤ r} - 2 * (n : ℝ)⁻¹ ≤
              ((mslrRademacherJointMeasure n d v).bind
                (mslrToGlmReductionKernel n d f τ N T)).real {z | ‖τ • A z - v‖ ≤ τ * r} := by
  let hE₀ := evenLinkAssumptions_monomial (B := 2) (by norm_num) (by decide)
  refine ⟨hE₀.tauConst, hE₀.htauConst, fun {n d k} hn hk S hS {η τ} hτ_pos hητ hτ_ge ↦ ?_⟩
  intro w v f hE N T
  have hv_norm : ‖v‖ ≤ 1 := by
    refine sparseBinaryVector_norm_le S hS hk ?_
    rwa [abs_mul, abs_of_pos hτ_pos]
  have hw_eq : v = τ • w := (sparseBinaryVector_smul S τ η).symm
  have hτ_exp : hE.tauConst * (Real.log (hE.tauConst * (n : ℝ) ^ 2)) ^ hE.tauExp +
      constCThm2 * (10 * (Real.log n) ^ 2) ^ 2 ≤ τ ^ 2 := by
    simpa only [show hE.tauExp = 24 by rfl] using hτ_ge
  have htv := thm_hardness_glm_tv_inv hE hn v hv_norm hτ_pos hτ_exp
  have hscaled : sparseGLMJointMeasure n d f τ v = sparsePhaseRetrievalJointMeasure n d w := by
    rw [sparsePhaseRetrievalJointMeasure,
      sparseGLMJointMeasure_eq_scaled (continuous_pow 2).measurable, hw_eq, smul_smul,
      inv_mul_cancel₀ hτ_pos.ne', one_smul]
  have htv_spr : probTvDist
      ((mslrRademacherJointMeasure n d v).bind (mslrToGlmReductionKernel n d f τ N T))
      (sparsePhaseRetrievalJointMeasure n d w) ≤ 2 * (n : ℝ)⁻¹ := by
    rw [← hscaled]
    exact htv.2
  refine ⟨htv.1, htv_spr, fun {A} hA r ↦ ?_⟩
  have htr := thm_hardness_glm_transfer hE hn v hv_norm hτ_pos hτ_exp hA r
  simpa only [sparsePhaseRetrievalJointMeasure] using htr.2.2 w hw_eq

end Papers.arxiv_2510_07250

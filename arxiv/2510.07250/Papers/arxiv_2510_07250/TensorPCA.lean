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

public import Papers.arxiv_2510_07250.LocationExamples
public import Papers.arxiv_2510_07250.TensorSymm

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Tensor PCA with Non-Gaussian Noise (`arXiv:2510.07250`, Section 3.1)

Formalization of Section 3.1 and Appendix B.1–B.2 (`\label{sec:pf-thm-tensor-pca}` and
`\label{sec:pf-test-hardness-pca-nongaussian}`) of Lou, Bresler, and Pananjady
(`arXiv:2510.07250`):

- Symmetric non-Gaussian noise tensors (`nonGaussianSymmTensorNoiseMeasure`) and spiked models
  $\widetilde{T}(\beta, v) = \beta (\sqrt{n} v)^{\otimes s} + \widetilde{\zeta}$
  (`tensorPCANonGaussianMeasure`, `contSymmNonGaussianJointTensorPCAMeasure`) via orbit product
  factorization `symmRecon`.
- Orbit-indexed Markov reduction kernel `tensorPCAReductionKernel` and
  `NoiseTensorPCAAssumptions`, with concrete instantiations for globally analytic log
  densities (`globallyAnalyticClass`, covering Student's $t$ with $\nu \ge 1$, hyperbolic secant,
  and logistic) and even generalized normal noise (`psiGenNormal`).
- Theorem `thm:tensor-pca-gaussian-nongaussian` (`thm_tensor_pca_gaussian_nongaussian`), its joint
  spike-tensor coupling `joint_tensor_pca_gaussian_nongaussian`, and the exact estimation
  probability-transfer theorems (`thm_test_hardness_pca_gaussian_transfer` and
  `thm_test_hardness_pca_nongaussian_transfer`, along with `inner_ge_of_norm_sub_le`).

## Source correspondence

- `applications.tex` lines 6--94
- `proofs/proof-applications.tex` lines 6--97

## Scope note

The statistical TV reductions and distributional success-probability transfers are proved under
standard Lean axioms; asymptotic polynomial-time complexity bounds and cited average-case
hardness implications from `Computability.kHPCConjecture` (Brennan and Bresler 2020) lie outside
the scope of this measure-theoretic formalization.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2510_07250

private lemma gsm_def (σ θ : ℝ) :
    gaussianSourceMeasure σ θ = ProbabilityTheory.gaussianReal θ (Real.toNNReal (σ ^ 2)) := rfl

private lemma constCB_def' (cPsi : ℕ) : constCB cPsi = 16 * Real.pi ^ 2 *
    (2 * Real.exp 1) ^ (4 * (1 + cPsi)) * Real.exp (4 * (1 + (cPsi : ℝ)) ^ 2) := rfl

private lemma tensorPCAGaussian_def (s n : ℕ) (β : ℝ) (v : Fin n → ℝ) :
    tensorPCAGaussianMeasure s n β v = (symmGaussianTensorMeasure s n).map
      (fun ζ idx ↦ β * rank1Tensor (fun i ↦ Real.sqrt n * v i) idx + ζ idx) := rfl

/-! ### Non-Gaussian symmetric noise tensors and `tensorPCANonGaussianMeasure` -/

/-- Translation equivariance of `locationTargetMeasure ψ τ` when `ψ` is measurable. -/
theorem locationTargetMeasure_map_const_add {ψ : ℝ → ℝ} (_hψ : Measurable ψ) {τ : ℝ} (_hτ : 0 < τ)
    (θ : ℝ) :
    (locationTargetMeasure ψ τ 0).map (fun y ↦ θ + y) = locationTargetMeasure ψ τ θ := by
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply (measurable_const_add θ) hA,
    locationTargetMeasure_eq_withDensity, locationTargetMeasure_eq_withDensity,
    withDensity_apply _ ((measurable_const_add θ) hA), withDensity_apply _ hA,
    ← lintegral_indicator ((measurable_const_add θ) hA), ← lintegral_indicator hA]
  have heq : (fun y : ℝ ↦ ((fun y' ↦ θ + y') ⁻¹' A).indicator
      (fun y' ↦ ENNReal.ofReal (locationTargetDensity ψ τ y' 0)) y) =
      fun y : ℝ ↦ A.indicator
        (fun u ↦ ENNReal.ofReal (locationTargetDensity ψ τ u θ)) (θ + y) := by
    ext y
    by_cases hy : θ + y ∈ A
    · have h1 : y ∈ (fun y' ↦ θ + y') ⁻¹' A := hy
      simp only [Set.indicator_of_mem h1, Set.indicator_of_mem hy, locationTargetDensity_eq,
        sub_zero, add_sub_cancel_left]
    · have h1 : y ∉ (fun y' ↦ θ + y') ⁻¹' A := hy
      simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem hy]
  rw [heq, lintegral_add_left_eq_self (fun u ↦ A.indicator
    (fun z ↦ ENNReal.ofReal (locationTargetDensity ψ τ z θ)) u) θ]

/-- Product measure across permutation orbits `ℓ : TensorOrbit s n` with zero-centered
non-Gaussian location noise `locationTargetMeasure ψ τ 0`. -/
def nonGaussianSymmOrbitMeasure (ψ : ℝ → ℝ) (τ : ℝ) (s n : ℕ) :
    Measure (TensorOrbit s n → ℝ) :=
  Measure.pi fun _ : TensorOrbit s n ↦ locationTargetMeasure ψ τ 0

theorem nonGaussianSymmOrbitMeasure_def (ψ : ℝ → ℝ) (τ : ℝ) (s n : ℕ) :
    nonGaussianSymmOrbitMeasure ψ τ s n =
      Measure.pi fun _ : TensorOrbit s n ↦ locationTargetMeasure ψ τ 0 := rfl

/-- Symmetric non-Gaussian noise tensor law $\widetilde{\zeta}$ with identical marginals
`locationTargetMeasure ψ τ 0` on each permutation orbit. -/
def nonGaussianSymmTensorNoiseMeasure (ψ : ℝ → ℝ) (τ : ℝ) (s n : ℕ) :
    Measure ((Fin s → Fin n) → ℝ) :=
  (nonGaussianSymmOrbitMeasure ψ τ s n).map symmRecon

theorem nonGaussianSymmTensorNoiseMeasure_def (ψ : ℝ → ℝ) (τ : ℝ) (s n : ℕ) :
    nonGaussianSymmTensorNoiseMeasure ψ τ s n =
      (nonGaussianSymmOrbitMeasure ψ τ s n).map symmRecon := rfl

theorem isProbabilityMeasure_nonGaussianSymmOrbitMeasure {ψ : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hint : Integrable (fun t : ℝ ↦ Real.exp (-ψ t)) volume)
    (hone : (∫ t : ℝ, Real.exp (-ψ t)) = 1) (s n : ℕ) :
    IsProbabilityMeasure (nonGaussianSymmOrbitMeasure ψ τ s n) := by
  have : IsProbabilityMeasure (locationTargetMeasure ψ τ 0) :=
    isProbabilityMeasure_locationTargetMeasure hτ hint hone 0
  rw [nonGaussianSymmOrbitMeasure_def]
  infer_instance

theorem isProbabilityMeasure_nonGaussianSymmTensorNoiseMeasure {ψ : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hint : Integrable (fun t : ℝ ↦ Real.exp (-ψ t)) volume)
    (hone : (∫ t : ℝ, Real.exp (-ψ t)) = 1) (s n : ℕ) :
    IsProbabilityMeasure (nonGaussianSymmTensorNoiseMeasure ψ τ s n) := by
  have := isProbabilityMeasure_nonGaussianSymmOrbitMeasure hτ hint hone s n
  rw [nonGaussianSymmTensorNoiseMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_symmRecon s n).aemeasurable).mpr
    inferInstance

/-- Symmetric non-Gaussian Tensor PCA law $\widetilde{T}(\beta, v) = \beta (\sqrt{n} v)^{\otimes s}
+ \widetilde{\zeta}$. -/
def tensorPCANonGaussianMeasure (ψ : ℝ → ℝ) (τ : ℝ) (s n : ℕ) (β : ℝ) (v : Fin n → ℝ) :
    Measure ((Fin s → Fin n) → ℝ) :=
  (nonGaussianSymmTensorNoiseMeasure ψ τ s n).map
    (fun ζ idx ↦ β * rank1Tensor (fun i ↦ Real.sqrt n * v i) idx + ζ idx)

theorem tensorPCANonGaussianMeasure_def (ψ : ℝ → ℝ) (τ : ℝ) (s n : ℕ) (β : ℝ) (v : Fin n → ℝ) :
    tensorPCANonGaussianMeasure ψ τ s n β v =
      (nonGaussianSymmTensorNoiseMeasure ψ τ s n).map
        (fun ζ idx ↦ β * rank1Tensor (fun i ↦ Real.sqrt n * v i) idx + ζ idx) := rfl

theorem isProbabilityMeasure_tensorPCANonGaussianMeasure {ψ : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hint : Integrable (fun t : ℝ ↦ Real.exp (-ψ t)) volume)
    (hone : (∫ t : ℝ, Real.exp (-ψ t)) = 1) (s n : ℕ) (β : ℝ) (v : Fin n → ℝ) :
    IsProbabilityMeasure (tensorPCANonGaussianMeasure ψ τ s n β v) := by
  have := isProbabilityMeasure_nonGaussianSymmTensorNoiseMeasure hτ hint hone s n
  rw [tensorPCANonGaussianMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable fun ζ :
    (Fin s → Fin n) → ℝ ↦ fun idx ↦
      β * rank1Tensor (fun i ↦ Real.sqrt n * v i) idx + ζ idx).aemeasurable).mpr inferInstance

/-- Orbit product factorization of `tensorPCANonGaussianMeasure ψ τ s n β v`. -/
theorem tensorPCANonGaussianMeasure_eq_map_symmRecon {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {τ : ℝ} (hτ : 0 < τ) (hint : Integrable (fun t : ℝ ↦ Real.exp (-ψ t)) volume)
    (hone : (∫ t : ℝ, Real.exp (-ψ t)) = 1) (s n : ℕ) (β : ℝ) (v : Fin n → ℝ) :
    tensorPCANonGaussianMeasure ψ τ s n β v =
      (Measure.pi fun ℓ : TensorOrbit s n ↦ locationTargetMeasure ψ τ
        (β * rank1Tensor (fun i ↦ Real.sqrt n * v i) (outOrbit ℓ))).map symmRecon := by
  let θ : TensorOrbit s n → ℝ := fun ℓ ↦ β * rank1Tensor (fun i ↦ Real.sqrt n * v i) (outOrbit ℓ)
  let addθ : (TensorOrbit s n → ℝ) → (TensorOrbit s n → ℝ) := fun z ↦ fun ℓ ↦ θ ℓ + z ℓ
  have haddθ : Measurable addθ :=
    measurable_pi_iff.mpr fun ℓ ↦ measurable_const.add (measurable_pi_apply ℓ)
  have hshift : (fun ζ (idx : Fin s → Fin n) ↦
        β * rank1Tensor (fun i ↦ Real.sqrt n * v i) idx + ζ idx) ∘ symmRecon =
      symmRecon ∘ addθ := by
    funext z idx; simp only [Function.comp_apply, symmRecon_apply, addθ, θ]
    obtain ⟨π, hπ⟩ := permRel_mkOrbit_iff.mp (mkOrbit_outOrbit (mkOrbit idx))
    have hpr := congrFun (permuteTensor_rank1Tensor (s := s) π (fun i ↦ Real.sqrt n * v i))
      (outOrbit (mkOrbit idx))
    rw [permuteTensor_apply, hπ] at hpr; rw [hpr]
  have : IsProbabilityMeasure (locationTargetMeasure ψ τ 0) :=
    isProbabilityMeasure_locationTargetMeasure hτ hint hone 0
  have : ∀ ℓ : TensorOrbit s n, IsProbabilityMeasure (locationTargetMeasure ψ τ (θ ℓ)) :=
    fun ℓ ↦ isProbabilityMeasure_locationTargetMeasure hτ hint hone (θ ℓ)
  have hpi : (nonGaussianSymmOrbitMeasure ψ τ s n).map addθ =
      Measure.pi fun ℓ ↦ locationTargetMeasure ψ τ (θ ℓ) := by
    symm; refine Measure.pi_eq fun A hA ↦ ?_
    rw [Measure.map_apply haddθ (MeasurableSet.univ_pi hA),
      show addθ ⁻¹' (Set.univ.pi A) = Set.univ.pi fun ℓ ↦ (θ ℓ + ·) ⁻¹' (A ℓ) from by
        ext z; simp [addθ], nonGaussianSymmOrbitMeasure_def, Measure.pi_pi]
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    rw [← Measure.map_apply (measurable_const_add (θ ℓ)) (hA ℓ),
      locationTargetMeasure_map_const_add hψ hτ (θ ℓ)]
  rw [tensorPCANonGaussianMeasure_def, nonGaussianSymmTensorNoiseMeasure_def,
    Measure.map_map (by fun_prop) (measurable_symmRecon s n), hshift,
    ← Measure.map_map (measurable_symmRecon s n) haddθ, hpi]

/-! ### Orbit-indexed independent Markov kernels and tensor reduction kernel -/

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

/-- Indexed coordinatewise Markov kernel on `Fin m → α`. -/
def piKernelIndexed {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    {m : ℕ} → (Fin m → ProbabilityTheory.Kernel α β) →
      ProbabilityTheory.Kernel (Fin m → α) (Fin m → β)
  | 0, _ => ProbabilityTheory.Kernel.const (Fin 0 → α) (Measure.dirac Fin.elim0)
  | m + 1, κ =>
    (((κ 0).comap (fun x : Fin (m + 1) → α ↦ x 0) (measurable_pi_apply 0)) ×ₖ
      ((piKernelIndexed (fun i : Fin m ↦ κ i.succ)).comap (fun x i ↦ x i.succ)
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ))).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0).symm

instance instIsMarkovKernelPiKernelIndexed {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    {m : ℕ} → (κ : Fin m → ProbabilityTheory.Kernel α β) → [∀ i, IsMarkovKernel (κ i)] →
      IsMarkovKernel (piKernelIndexed κ)
  | 0, _, _ => by dsimp only [piKernelIndexed]; infer_instance
  | m + 1, κ, _ => by
    dsimp only [piKernelIndexed]
    have : IsMarkovKernel (piKernelIndexed fun i : Fin m ↦ κ i.succ) :=
      instIsMarkovKernelPiKernelIndexed (fun i : Fin m ↦ κ i.succ)
    exact ProbabilityTheory.Kernel.IsMarkovKernel.map _
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0).symm.measurable

theorem bind_piKernelIndexed {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ {m : ℕ} (κ : Fin m → ProbabilityTheory.Kernel α β) [∀ i, IsMarkovKernel (κ i)]
      (μ : Fin m → Measure α) [∀ i, IsProbabilityMeasure (μ i)],
      (Measure.pi μ).bind (piKernelIndexed κ) = Measure.pi fun i ↦ (μ i).bind (κ i)
  | 0, κ, _, μ, _ => by
    have hconst : (⇑(piKernelIndexed κ) : (Fin 0 → α) → Measure (Fin 0 → β)) =
        fun _ ↦ Measure.dirac Fin.elim0 := rfl
    rw [hconst, Measure.bind_const, measure_univ, one_smul, Measure.pi_of_empty]
    simp [show (isEmptyElim : Fin 0 → β) = Fin.elim0 from funext fun i ↦ Fin.elim0 i]
  | m + 1, κ, _, μ, _ => by
    let eα := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0
    let eβ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0
    let κ_succ := piKernelIndexed (fun j : Fin m ↦ κ j.succ)
    have : IsMarkovKernel κ_succ := instIsMarkovKernelPiKernelIndexed _
    have hker :
        (((κ 0).comap (fun x : Fin (m + 1) → α ↦ x 0) (measurable_pi_apply 0)) ×ₖ
          (κ_succ.comap (fun x i ↦ x i.succ)
            (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ))) =
          ((κ 0) ∥ₖ κ_succ).comap eα eα.measurable := by
      ext1 x
      rw [ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.comap_apply,
        ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.comap_apply,
        ProbabilityTheory.Kernel.parallelComp_apply]; rfl
    have hpi : piKernelIndexed κ = (((κ 0) ∥ₖ κ_succ).comap eα eα.measurable).map eβ.symm := by
      rw [piKernelIndexed, hker]
    have hprob_bind : ∀ i : Fin (m + 1), IsProbabilityMeasure ((μ i).bind (κ i)) := fun i ↦
      isProbabilityMeasure_bind (κ i).measurable.aemeasurable
        (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
    have hmp_α := (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).map_eq
    have hmp_β := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun i : Fin (m + 1) ↦ (μ i).bind (κ i)) 0).symm.map_eq
    have hfun : (⇑((((κ 0) ∥ₖ κ_succ).comap eα eα.measurable).map eβ.symm)) =
        fun x ↦ (((κ 0) ∥ₖ κ_succ) (eα x)).map eβ.symm := funext fun x ↦ by
      rw [ProbabilityTheory.Kernel.map_apply _ eβ.symm.measurable,
        ProbabilityTheory.Kernel.comap_apply]
    rw [hpi, hfun, ← Measure.map_bind (f := fun x ↦ ((κ 0) ∥ₖ κ_succ) (eα x))
        (((κ 0) ∥ₖ κ_succ).measurable.comp eα.measurable).aemeasurable
        eβ.symm.measurable.aemeasurable,
      ← Measure.bind_map eα.measurable.aemeasurable
        ((κ 0) ∥ₖ κ_succ).measurable.aemeasurable,
      hmp_α,
      show (Measure.pi fun j : Fin m ↦ μ (Fin.succAbove 0 j)) =
          Measure.pi fun j : Fin m ↦ μ j.succ from rfl,
      prod_bind_parallelComp' (μ 0) (Measure.pi fun j : Fin m ↦ μ j.succ) (κ 0) κ_succ,
      bind_piKernelIndexed (fun j : Fin m ↦ κ j.succ) (fun j : Fin m ↦ μ j.succ)]
    exact hmp_β

/-- Independent coordinatewise Markov kernel on `ι → α` for `[Fintype ι]`. -/
def piKernelFintype {ι α β : Type*} [Fintype ι] [MeasurableSpace α] [MeasurableSpace β]
    (κ : ι → ProbabilityTheory.Kernel α β) :
    ProbabilityTheory.Kernel (ι → α) (ι → β) :=
  let e := Fintype.equivFin ι
  let eα := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ α) e
  let eβ := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ β) e
  ((piKernelIndexed fun k ↦ κ (e.symm k)).comap eα eα.measurable).map eβ.symm

instance instIsMarkovKernelPiKernelFintype {ι α β : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSpace β] (κ : ι → ProbabilityTheory.Kernel α β) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (piKernelFintype κ) := by
  dsimp only [piKernelFintype]
  exact ProbabilityTheory.Kernel.IsMarkovKernel.map _
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ β)
      (Fintype.equivFin ι)).symm.measurable

theorem bind_piKernelFintype {ι α β : Type*} [Fintype ι] [MeasurableSpace α] [MeasurableSpace β]
    (κ : ι → ProbabilityTheory.Kernel α β) [∀ i, IsMarkovKernel (κ i)]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi μ).bind (piKernelFintype κ) = Measure.pi fun i ↦ (μ i).bind (κ i) := by
  let e := Fintype.equivFin ι
  let eα := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ α) e
  let eβ := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ β) e
  have hprob_bind : ∀ i : ι, IsProbabilityMeasure ((μ i).bind (κ i)) := fun i ↦
    isProbabilityMeasure_bind (κ i).measurable.aemeasurable
      (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  have hfun : (⇑(piKernelFintype κ)) =
      fun x ↦ ((piKernelIndexed fun k ↦ κ (e.symm k)) (eα x)).map eβ.symm := funext fun x ↦ by
    rw [piKernelFintype, ProbabilityTheory.Kernel.map_apply _ eβ.symm.measurable,
      ProbabilityTheory.Kernel.comap_apply]
  have hmp_α : (Measure.pi μ).map eα = Measure.pi fun k : Fin (Fintype.card ι) ↦ μ (e.symm k) := by
    simpa only [Equiv.symm_apply_apply] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (fun k : Fin (Fintype.card ι) ↦ μ (e.symm k)) e).map_eq
  have hmp_β : (Measure.pi fun k : Fin (Fintype.card ι) ↦ (μ (e.symm k)).bind (κ (e.symm k))).map
      eβ.symm = Measure.pi fun i ↦ (μ i).bind (κ i) := by
    simpa only [Equiv.symm_apply_apply] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (fun k : Fin (Fintype.card ι) ↦ (μ (e.symm k)).bind (κ (e.symm k))) e).symm.map_eq
  rw [hfun, ← Measure.map_bind (f := fun x ↦ (piKernelIndexed fun k ↦ κ (e.symm k)) (eα x))
      ((piKernelIndexed fun k ↦ κ (e.symm k)).measurable.comp eα.measurable).aemeasurable
      eβ.symm.measurable.aemeasurable,
    ← Measure.bind_map eα.measurable.aemeasurable
      (piKernelIndexed fun k ↦ κ (e.symm k)).measurable.aemeasurable,
    hmp_α, bind_piKernelIndexed]
  exact hmp_β

/-- Tensor-to-tensor reduction kernel $\mathcal{R}$: for each orbit $\ell$, applies the scalar
rejection-sampling kernel with noise standard deviation `Real.sqrt (orbitVariance s n ℓ)` to
`T (outOrbit ℓ)`, and copies the output across all tuples in orbit $\ell$ via `symmRecon`. -/
def tensorPCAReductionKernel (ψ : ℝ → ℝ) (τ : ℝ) (s n N : ℕ) (lam y₀ : ℝ) (Titer : ℕ) :
    ProbabilityTheory.Kernel ((Fin s → Fin n) → ℝ) ((Fin s → Fin n) → ℝ) :=
  ((piKernelFintype fun ℓ : TensorOrbit s n ↦
      rejKernel (locationProposalKernel ψ τ) (locationTargetDensity ψ (2 * τ))
        (truncSignedKernel N (Real.sqrt (orbitVariance s n ℓ)) (locationTargetDensity ψ τ))
        (4 * envBound ψ (2 * N) lam) y₀ Titer).comap
      (fun (T : (Fin s → Fin n) → ℝ) (ℓ : TensorOrbit s n) ↦ T (outOrbit ℓ))
      (measurable_pi_iff.mpr fun ℓ ↦ measurable_pi_apply (outOrbit ℓ))).map
    symmRecon

instance instIsMarkovKernelTensorPCAReductionKernel (ψ : ℝ → ℝ) (τ : ℝ) (s n N : ℕ)
    (lam y₀ : ℝ) (Titer : ℕ) :
    IsMarkovKernel (tensorPCAReductionKernel ψ τ s n N lam y₀ Titer) := by
  dsimp only [tensorPCAReductionKernel]
  exact ProbabilityTheory.Kernel.IsMarkovKernel.map _ (measurable_symmRecon s n)

theorem bind_tensorPCAReductionKernel_tensorPCAGaussian (ψ : ℝ → ℝ) (τ : ℝ) (s n N : ℕ)
    (lam y₀ : ℝ) (Titer : ℕ) (β : ℝ) (v : Fin n → ℝ) :
    (tensorPCAGaussianMeasure s n β v).bind
        (tensorPCAReductionKernel ψ τ s n N lam y₀ Titer) =
      (Measure.pi fun ℓ : TensorOrbit s n ↦
        (gaussianSourceMeasure (Real.sqrt (orbitVariance s n ℓ))
            (β * rank1Tensor (fun i ↦ Real.sqrt n * v i) (outOrbit ℓ))).bind
          (rejKernel (locationProposalKernel ψ τ) (locationTargetDensity ψ (2 * τ))
            (truncSignedKernel N (Real.sqrt (orbitVariance s n ℓ)) (locationTargetDensity ψ τ))
            (4 * envBound ψ (2 * N) lam) y₀ Titer)).map symmRecon := by
  let extract : ((Fin s → Fin n) → ℝ) → (TensorOrbit s n → ℝ) := fun T ℓ ↦ T (outOrbit ℓ)
  have hextract : Measurable extract :=
    measurable_pi_iff.mpr fun ℓ ↦ measurable_pi_apply (outOrbit ℓ)
  let κ : TensorOrbit s n → ProbabilityTheory.Kernel ℝ ℝ := fun ℓ ↦
    rejKernel (locationProposalKernel ψ τ) (locationTargetDensity ψ (2 * τ))
      (truncSignedKernel N (Real.sqrt (orbitVariance s n ℓ)) (locationTargetDensity ψ τ))
      (4 * envBound ψ (2 * N) lam) y₀ Titer
  have hfun : (⇑(tensorPCAReductionKernel ψ τ s n N lam y₀ Titer)) =
      fun T ↦ ((piKernelFintype κ) (extract T)).map symmRecon := funext fun T ↦ by
    rw [tensorPCAReductionKernel, ProbabilityTheory.Kernel.map_apply _ (measurable_symmRecon s n),
      ProbabilityTheory.Kernel.comap_apply]
  have hid : extract ∘ symmRecon = id := funext fun z ↦ funext fun ℓ ↦ by
    change symmRecon z (outOrbit ℓ) = z ℓ
    rw [symmRecon_apply, mkOrbit_outOrbit]
  have hcomp : (fun a ↦ (piKernelFintype κ) (extract (symmRecon a))) = ⇑(piKernelFintype κ) :=
    funext fun a ↦ congrArg (piKernelFintype κ) (congrFun hid a)
  rw [tensorPCAGaussianMeasure_eq_map_symmRecon, hfun,
    ← Measure.map_bind (f := fun T ↦ (piKernelFintype κ) (extract T))
      ((piKernelFintype κ).measurable.comp hextract).aemeasurable
      (measurable_symmRecon s n).aemeasurable,
    Measure.bind_map (g := fun T ↦ (piKernelFintype κ) (extract T))
      (measurable_symmRecon s n).aemeasurable
      ((piKernelFintype κ).measurable.comp hextract).aemeasurable,
    hcomp, bind_piKernelFintype]

/-! ### Assumption `assump:noise-tensor-pca` and concrete instantiations -/

/-- Noise-distribution schedule assumptions matching Assumption `assump:noise-tensor-pca`:
`LogDensityAssumptions ψ cPsi cTildePsi` together with a parameter schedule `(paramN ε, paramLam ε)`
for `ε ∈ (0, 1)` guaranteeing `Err ≤ ε / 6`, uniform envelope bound `M ≤ M_env`, and
polylogarithmic threshold compatibility for `τ`. -/
structure NoiseTensorPCAAssumptions (ψ : ℝ → ℝ) (cPsi : ℕ) (cTildePsi : ℝ) where
  /-- Regularity and derivative moment control (`LogDensityAssumptions`). -/
  logAssump : LogDensityAssumptions ψ cPsi cTildePsi
  /-- Uniform envelope upper bound `M_env ≥ 1` (`M = O(1)`). -/
  M_env : ℝ
  /-- Lower bound `1 ≤ M_env`. -/
  hM_ge_one : 1 ≤ M_env
  /-- Polylogarithmic exponent of `τ` in `log(scaleConst / ε)`. -/
  scaleExp : ℕ
  /-- Threshold constant `scaleConst ≥ 1` governing `τ` as a polylogarithm of `1 / ε`. -/
  scaleConst : ℝ
  /-- Lower bound `1 ≤ scaleConst`. -/
  hscaleConst : 1 ≤ scaleConst
  /-- Truncation order schedule `N(ε)` for `ε ∈ (0, 1)`. -/
  paramN : ℝ → ℕ
  /-- Derivative cutoff schedule `λ(ε)` for `ε ∈ (0, 1)`. -/
  paramLam : ℝ → ℝ
  /-- Base order bound `constCB cPsi ≤ 2 * N + 1`. -/
  hN_ge : ∀ {ε : ℝ}, 0 < ε → ε < 1 → constCB cPsi ≤ 2 * (paramN ε : ℝ) + 1
  /-- Polylogarithmic truncation order requirement from Theorem 1(b). -/
  hN_eps : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
    (2 * Real.exp 1 * Real.log (3 * constCB cPsi / ε)) ^ (2 * (1 + cPsi)) ≤
      2 * (paramN ε : ℝ) + 1
  /-- Strict positivity of `paramLam ε`. -/
  hlam_pos : ∀ {ε : ℝ}, 0 < ε → ε < 1 → 0 < paramLam ε
  /-- Polylogarithmic bound on `8 * e * max cTildePsi (λ * N)`. -/
  htau_ge : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
    8 * Real.exp 1 * max cTildePsi (paramLam ε * (paramN ε : ℝ)) ≤
      scaleConst * (Real.log (scaleConst / ε)) ^ scaleExp
  /-- Truncation tail error bound `Err(ψ, 2N, λ) ≤ ε / 6`. -/
  herr_le : ∀ {ε : ℝ}, 0 < ε → ε < 1 → truncErr ψ (2 * paramN ε) (paramLam ε) ≤ ε / 6
  /-- Upper boundedness of the envelope supremum set for `(2N, λ)`. -/
  henv_bdd : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
    BddAbove ((fun p : ℕ × ℝ ↦ Real.exp (-ψ p.2 + ψ (p.2 / 2)) *
      (1 + (∑ j ∈ Finset.Icc 1 (2 * paramN ε),
        |iteratedDeriv j ψ p.2| / ((paramLam ε) ^ j * (j ! : ℝ))) ^ p.1)) ''
      (Set.Icc 1 (2 * paramN ε) ×ˢ Set.univ))
  /-- Uniform envelope upper bound `envBound ψ (2N) λ ≤ M_env`. -/
  henv_le : ∀ {ε : ℝ}, 0 < ε → ε < 1 → envBound ψ (2 * paramN ε) (paramLam ε) ≤ M_env

/-- Concrete `NoiseTensorPCAAssumptions` constructor for any globally analytic negative log density
`ψ ∈ globallyAnalyticClass R` (`R > 0`) with bounded `exp (-ψ t + ψ (t / 2))` — covering
Student's $t$ (`psiStudentT ν` for `ν ≥ 1`), hyperbolic secant (`psiSech`), and logistic
(`psiLogistic`). -/
def noiseTensorPCAAssumptions_of_mem_globallyAnalyticClass {ψ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hψ : ψ ∈ globallyAnalyticClass R)
    (hint : Integrable (fun t : ℝ ↦ Real.exp (-ψ t)) volume)
    (hone : (∫ t : ℝ, Real.exp (-ψ t)) = 1)
    (hint2 : Integrable (fun t : ℝ ↦ Real.exp (-2 * ψ t)) volume)
    (hbdd : BddAbove ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ)) :
    NoiseTensorPCAAssumptions ψ 0 R :=
  let pcaBoundedPsiC : ℝ := max (max (3 * constCB 0) (Real.exp (constCB 0)))
    (8 * Real.exp 1 * (4 * (Real.exp 1) ^ 2 + 1))
  have one_lt_pcaBoundedPsiC : 1 < pcaBoundedPsiC :=
    lt_of_lt_of_le (by linarith [three_lt_constCB 0]) ((le_max_left _ _).trans (le_max_left _ _))
  { logAssump := logDensityAssumptions_of_mem_globallyAnalyticClass hR hψ hint hone hint2
    M_env := 2 * sSup ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ)
    hM_ge_one := by
      have h1 : 1 ≤ sSup ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ) := by
        simpa using le_csSup hbdd ⟨0, Set.mem_univ 0, rfl⟩
      linarith
    scaleExp := 2
    scaleConst := max pcaBoundedPsiC (pcaBoundedPsiC * R)
    hscaleConst := one_lt_pcaBoundedPsiC.le.trans (le_max_left _ _)
    paramN := fun ε ↦ Nat.ceil (4 * (Real.exp 1) ^ 2 * (Real.log (pcaBoundedPsiC / ε)) ^ 2)
    paramLam := fun _ ↦ R
    hN_ge := fun {ε} hε0 hε1 ↦ by
      let B₀ := constCB 0; let L := Real.log (pcaBoundedPsiC / ε)
      have hB3 := three_lt_constCB 0
      have hL_B0 : B₀ ≤ L := (Real.log_exp B₀).symm ▸ Real.log_le_log (Real.exp_pos _)
        (((le_max_right _ _).trans (le_max_left _ _)).trans
          (le_div_self (zero_lt_one.trans one_lt_pcaBoundedPsiC).le hε0 hε1.le))
      have hL1 : 1 ≤ L := by linarith
      have he2 : (4 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
      have hN_ge_real : 4 * (Real.exp 1) ^ 2 * L ^ 2 ≤
          ((Nat.ceil (4 * (Real.exp 1) ^ 2 * L ^ 2) : ℕ) : ℝ) := Nat.le_ceil _
      have := le_self_pow₀ hL1 (by decide : 2 ≠ 0)
      change B₀ ≤ _
      nlinarith
    hN_eps := fun {ε} hε0 _ ↦ by
      let B₀ := constCB 0; let L := Real.log (pcaBoundedPsiC / ε)
      have hB3 := three_lt_constCB 0
      have hlog0 : 0 < Real.log (3 * B₀ / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
      have hsq : (Real.log (3 * B₀ / ε)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlog0.le
        (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
          ((le_max_left _ _).trans (le_max_left _ _)) hε0.le)) 2
      have hN_ge_real : 4 * (Real.exp 1) ^ 2 * L ^ 2 ≤
          ((Nat.ceil (4 * (Real.exp 1) ^ 2 * L ^ 2) : ℕ) : ℝ) := Nat.le_ceil _
      rw [show (2 * Real.exp 1 * Real.log (3 * constCB 0 / ε)) ^ (2 * (1 + 0)) =
        4 * (Real.exp 1) ^ 2 * (Real.log (3 * B₀ / ε)) ^ 2 by ring]
      nlinarith [sq_nonneg (Real.exp 1)]
    hlam_pos := fun _ _ ↦ hR
    htau_ge := fun {ε} hε0 hε1 ↦ by
      let B₀ := constCB 0; let k₀ := 4 * (Real.exp 1) ^ 2 + 1
      let L := Real.log (pcaBoundedPsiC / ε)
      let N := Nat.ceil (4 * (Real.exp 1) ^ 2 * L ^ 2)
      have hB3 := three_lt_constCB 0
      have hL_B0 : B₀ ≤ L := (Real.log_exp B₀).symm ▸ Real.log_le_log (Real.exp_pos _)
        (((le_max_right _ _).trans (le_max_left _ _)).trans
          (le_div_self (zero_lt_one.trans one_lt_pcaBoundedPsiC).le hε0 hε1.le))
      have hL1 : 1 ≤ L := by linarith
      have hN1 : 1 ≤ N := Nat.ceil_pos.mpr (by positivity)
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * (Real.exp 1) ^ 2 * L ^ 2)
      have hN_ub : (N : ℝ) ≤ k₀ * L ^ 2 := by dsimp [k₀, N]; nlinarith [one_le_pow₀ hL1 (n := 2)]
      rw [max_eq_right (le_mul_of_one_le_right hR.le (by exact_mod_cast hN1))]
      have hL_le : L ≤ Real.log (max pcaBoundedPsiC (pcaBoundedPsiC * R) / ε) :=
        Real.log_le_log (div_pos (zero_lt_one.trans one_lt_pcaBoundedPsiC) hε0)
          (div_le_div_of_nonneg_right (le_max_left _ _) hε0.le)
      have hC_le : pcaBoundedPsiC * R ≤ max pcaBoundedPsiC (pcaBoundedPsiC * R) := le_max_right _ _
      calc 8 * Real.exp 1 * (R * (N : ℝ)) ≤ 8 * Real.exp 1 * (R * (k₀ * L ^ 2)) := by gcongr
        _ = (8 * Real.exp 1 * k₀) * R * L ^ 2 := by ring
        _ ≤ (pcaBoundedPsiC * R) * L ^ 2 := by
            gcongr; exact le_max_right _ _
        _ ≤ max pcaBoundedPsiC (pcaBoundedPsiC * R) *
              (Real.log (max pcaBoundedPsiC (pcaBoundedPsiC * R) / ε)) ^ 2 :=
            mul_le_mul hC_le (pow_le_pow_left₀ (by positivity) hL_le 2) (by positivity)
              (le_trans (by positivity) hC_le)
    herr_le := fun {ε} hε0 _ ↦ by
      rw [truncErr_eq_zero_of_mem_globallyAnalyticClass hR hψ _]
      positivity
    henv_bdd := fun _ _ ↦ bddAbove_envBound_of_mem_globallyAnalyticClass hR hψ hbdd _
    henv_le := fun _ _ ↦ envBound_le_two_mul_of_mem_globallyAnalyticClass hR hψ hbdd _ }

/-- Concrete `NoiseTensorPCAAssumptions` constructor for the even generalized normal distribution
`psiGenNormal β` (`0 < β`, `Even β`). -/
def noiseTensorPCAAssumptions_genNormal {β : ℕ} (hβ : 0 < β) (hβ_even : Even β) :
    NoiseTensorPCAAssumptions (psiGenNormal β) 1 (2 * (β : ℝ) ^ 2) :=
  let B₁ : ℝ := constCB 1
  let c₂ : ℝ := max 36 (max (3 * B₁) (Real.exp B₁))
  let kN : ℝ := 8 * (Real.exp 1) ^ 4 + 1
  let c₁ : ℝ := 128 * Real.exp 1 * kN ^ 3
  let sc : ℝ := max c₂ (c₁ * (β : ℝ) ^ 2)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  { logAssump := logDensityAssumptions_genNormal hβ hβ_even
    M_env := 3
    hM_ge_one := by norm_num
    scaleExp := 12
    scaleConst := sc
    hscaleConst := (by norm_num : (1 : ℝ) ≤ 36).trans ((le_max_left _ _).trans (le_max_left _ _))
    paramN := fun ε ↦ Nat.ceil (8 * (Real.exp 1) ^ 4 * (Real.log (c₂ / ε)) ^ 4)
    paramLam := fun ε ↦
      16 * ((Nat.ceil (8 * (Real.exp 1) ^ 4 * (Real.log (c₂ / ε)) ^ 4) : ℕ) : ℝ) ^ 2 *
        (β : ℝ) ^ 2
    hN_ge := fun {ε} hε0 hε1 ↦ by
      have hB3 := three_lt_constCB 1
      have hL_ge : B₁ ≤ Real.log (c₂ / ε) := (Real.log_exp B₁).symm ▸
        Real.log_le_log (Real.exp_pos _) (((le_max_right _ _).trans (le_max_right _ _)).trans
          (le_div_self hc₂_pos.le hε0 hε1.le))
      have hL1 : 1 ≤ Real.log (c₂ / ε) := by linarith
      have h2e4 : (16 : ℝ) ≤ (Real.exp 1) ^ 4 := (by norm_num : (16 : ℝ) = 2 ^ 4) ▸
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 4
      have hN_ge_real : 8 * (Real.exp 1) ^ 4 * (Real.log (c₂ / ε)) ^ 4 ≤
          ((Nat.ceil (8 * (Real.exp 1) ^ 4 * (Real.log (c₂ / ε)) ^ 4) : ℕ) : ℝ) :=
        Nat.le_ceil _
      have hmul : B₁ ≤ 16 * (Real.exp 1) ^ 4 * (Real.log (c₂ / ε)) ^ 4 :=
        (hL_ge.trans (le_self_pow₀ hL1 (by decide : 4 ≠ 0))).trans
          (le_mul_of_one_le_left (by positivity) (by linarith))
      change B₁ ≤ _
      linarith
    hN_eps := fun {ε} hε0 _ ↦ by
      have hB3 := three_lt_constCB 1
      have hlog_pos : 0 < Real.log (3 * constCB 1 / ε) :=
        Real.log_pos (by rw [one_lt_div hε0]; change 3 * B₁ > ε; linarith)
      have hL_log : Real.log (3 * B₁ / ε) ≤ Real.log (c₂ / ε) := Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hε0.le)
      have hpow : (2 * Real.exp 1 * Real.log (3 * constCB 1 / ε)) ^ (2 * (1 + 1)) ≤
          16 * (Real.exp 1) ^ 4 * (Real.log (c₂ / ε)) ^ 4 := by
        rw [show (2 * Real.exp 1 * Real.log (3 * constCB 1 / ε)) ^ (2 * (1 + 1)) =
          16 * (Real.exp 1) ^ 4 * (Real.log (3 * B₁ / ε)) ^ 4 by ring]
        gcongr
      have hN_ge_real : 8 * (Real.exp 1) ^ 4 * (Real.log (c₂ / ε)) ^ 4 ≤
          ((Nat.ceil (8 * (Real.exp 1) ^ 4 * (Real.log (c₂ / ε)) ^ 4) : ℕ) : ℝ) :=
        Nat.le_ceil _
      linarith
    hlam_pos := fun {ε} hε0 hε1 ↦ by
      have hB3 := three_lt_constCB 1
      have hL_ge : B₁ ≤ Real.log (c₂ / ε) := (Real.log_exp B₁).symm ▸
        Real.log_le_log (Real.exp_pos _) (((le_max_right _ _).trans (le_max_right _ _)).trans
          (le_div_self hc₂_pos.le hε0 hε1.le))
      have hN1 : 1 ≤ Nat.ceil (8 * (Real.exp 1) ^ 4 * (Real.log (c₂ / ε)) ^ 4) :=
        Nat.ceil_pos.mpr (mul_pos (by positivity) (pow_pos (by linarith : 0 < Real.log (c₂ / ε)) 4))
      have hNpos : (0 : ℝ) <
          ((Nat.ceil (8 * (Real.exp 1) ^ 4 * (Real.log (c₂ / ε)) ^ 4) : ℕ) : ℝ) := by
        exact_mod_cast hN1
      positivity
    htau_ge := fun {ε} hε0 hε1 ↦ by
      have hB3 := three_lt_constCB 1
      let L := Real.log (c₂ / ε)
      let N := Nat.ceil (8 * (Real.exp 1) ^ 4 * L ^ 4)
      have hL_ge : B₁ ≤ L := (Real.log_exp B₁).symm ▸ Real.log_le_log (Real.exp_pos _)
        (((le_max_right _ _).trans (le_max_right _ _)).trans
          (le_div_self hc₂_pos.le hε0 hε1.le))
      have hL1 : 1 ≤ L := by linarith
      have hN_ge_real : 8 * (Real.exp 1) ^ 4 * L ^ 4 ≤ (N : ℝ) := Nat.le_ceil _
      have hN1 : 1 ≤ N := Nat.ceil_pos.mpr (by positivity)
      have hN_real1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * (Real.exp 1) ^ 4 * L ^ 4)
      have hL4_ge1 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
      have hN_ub : (N : ℝ) ≤ kN * L ^ 4 := by dsimp [kN, N]; linarith
      let lam : ℝ := 16 * (N : ℝ) ^ 2 * (β : ℝ) ^ 2
      have hmax : max (2 * (β : ℝ) ^ 2) (lam * (N : ℝ)) = lam * (N : ℝ) :=
        max_eq_right (by dsimp [lam]; nlinarith [sq_nonneg (β : ℝ), one_le_pow₀ (n := 3) hN_real1])
      have hN3 : (N : ℝ) ^ 3 ≤ kN ^ 3 * L ^ 12 :=
        (pow_le_pow_left₀ (by positivity) hN_ub 3).trans_eq (by ring)
      have hL_sc : L ≤ Real.log (sc / ε) := Real.log_le_log (div_pos hc₂_pos hε0)
        (div_le_div_of_nonneg_right (le_max_left _ _) hε0.le)
      have hc1_sc : c₁ * (β : ℝ) ^ 2 ≤ sc := le_max_right _ _
      change 8 * Real.exp 1 * max (2 * (β : ℝ) ^ 2) (lam * (N : ℝ)) ≤ _
      rw [hmax]
      calc 8 * Real.exp 1 * (lam * (N : ℝ))
          = 128 * Real.exp 1 * (β : ℝ) ^ 2 * (N : ℝ) ^ 3 := by dsimp [lam]; ring
        _ ≤ 128 * Real.exp 1 * (β : ℝ) ^ 2 * (kN ^ 3 * L ^ 12) := by gcongr
        _ = (c₁ * (β : ℝ) ^ 2) * L ^ 12 := by dsimp [c₁]; ring
        _ ≤ sc * (Real.log (sc / ε)) ^ 12 :=
            mul_le_mul hc1_sc (pow_le_pow_left₀ (by linarith) hL_sc 12) (by positivity)
              (le_trans (by positivity) hc1_sc)
    herr_le := fun {ε} hε0 hε1 ↦ by
      have hB3 := three_lt_constCB 1
      let L := Real.log (c₂ / ε)
      let N := Nat.ceil (8 * (Real.exp 1) ^ 4 * L ^ 4)
      have hL_ge : B₁ ≤ L := (Real.log_exp B₁).symm ▸ Real.log_le_log (Real.exp_pos _)
        (((le_max_right _ _).trans (le_max_right _ _)).trans
          (le_div_self hc₂_pos.le hε0 hε1.le))
      have hL1 : 1 ≤ L := by linarith
      have h2e4 : (16 : ℝ) ≤ (Real.exp 1) ^ 4 := (by norm_num : (16 : ℝ) = 2 ^ 4) ▸
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 4
      have hN_ge_real : 8 * (Real.exp 1) ^ 4 * L ^ 4 ≤ (N : ℝ) := Nat.le_ceil _
      have hN1 : 1 ≤ N := Nat.ceil_pos.mpr (by positivity)
      have h2N1 : 1 ≤ 2 * N := by omega
      let lam : ℝ := 16 * (N : ℝ) ^ 2 * (β : ℝ) ^ 2
      have hlam_2N : 4 * ((2 * N : ℕ) : ℝ) ^ 2 * (β : ℝ) ^ 2 ≤ lam := by
        push_cast; dsimp [lam]; linarith
      have htr := truncErr_genNormal_le hβ hβ_even h2N1 hlam_2N
      have hsqrt_lam : Real.sqrt lam = 4 * (N : ℝ) * (β : ℝ) := by
        dsimp [lam]; rw [show 16 * (N : ℝ) ^ 2 * (β : ℝ) ^ 2 = (4 * (N : ℝ) * (β : ℝ)) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      have hL_le_N : L ≤ (N : ℝ) := by nlinarith [le_self_pow₀ hL1 (by decide : 4 ≠ 0)]
      have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
      have hL_le_sqrt : Real.log (36 / ε) ≤ Real.sqrt lam := (Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (le_max_left _ _) hε0.le)).trans
        (hL_le_N.trans (by rw [hsqrt_lam]; nlinarith))
      have hexp_le : Real.exp (-Real.sqrt lam) ≤ ε / 36 :=
        (Real.exp_le_exp.mpr (neg_le_neg hL_le_sqrt)).trans_eq (by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hε0.ne'])
      linarith
    henv_bdd := fun {ε} hε0 hε1 ↦ by
      have hB3 := three_lt_constCB 1
      have hL_ge : B₁ ≤ Real.log (c₂ / ε) := (Real.log_exp B₁).symm ▸
        Real.log_le_log (Real.exp_pos _) (((le_max_right _ _).trans (le_max_right _ _)).trans
          (le_div_self hc₂_pos.le hε0 hε1.le))
      have hlog_pos : 0 < Real.log (c₂ / ε) := by linarith
      have h2N1 : 1 ≤ 2 * Nat.ceil (8 * (Real.exp 1) ^ 4 * (Real.log (c₂ / ε)) ^ 4) := by
        have hN1 : 1 ≤ Nat.ceil (8 * (Real.exp 1) ^ 4 * (Real.log (c₂ / ε)) ^ 4) :=
          Nat.ceil_pos.mpr (by positivity)
        omega
      refine bddAbove_envBound_genNormal hβ hβ_even h2N1 ?_
      push_cast; linarith
    henv_le := fun {ε} hε0 hε1 ↦ by
      have hB3 := three_lt_constCB 1
      have hL_ge : B₁ ≤ Real.log (c₂ / ε) := (Real.log_exp B₁).symm ▸
        Real.log_le_log (Real.exp_pos _) (((le_max_right _ _).trans (le_max_right _ _)).trans
          (le_div_self hc₂_pos.le hε0 hε1.le))
      have hlog_pos : 0 < Real.log (c₂ / ε) := by linarith
      have h2N1 : 1 ≤ 2 * Nat.ceil (8 * (Real.exp 1) ^ 4 * (Real.log (c₂ / ε)) ^ 4) := by
        have hN1 : 1 ≤ Nat.ceil (8 * (Real.exp 1) ^ 4 * (Real.log (c₂ / ε)) ^ 4) :=
          Nat.ceil_pos.mpr (by positivity)
        omega
      refine envBound_genNormal_le hβ hβ_even h2N1 ?_
      push_cast; linarith }

/-! ### Theorem `thm:tensor-pca-gaussian-nongaussian` and joint coupling -/

/-- **Theorem `thm:tensor-pca-gaussian-nongaussian`**: under `NoiseTensorPCAAssumptions ψ cPsi
cTildePsi`, for any `1 ≤ n`, `s : ℕ`, `δ ∈ (0, 1)`, and `τ ≥ C₁ log^{scaleExp}(C₂ n^s / δ)`,
`tensorPCAReductionKernel` maps the symmetric Gaussian Tensor PCA model `T(β, v)` to the
non-Gaussian Tensor PCA model `T̃(β, v)` within TV distance `δ` uniformly over all `β ∈ ℝ` and
`v ∈ ℝ^n`, under standard Lean axioms. -/
theorem thm_tensor_pca_gaussian_nongaussian {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi : ℝ}
    (hA : NoiseTensorPCAAssumptions ψ cPsi cTildePsi) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 1 < C₂ ∧
      ∀ {s n : ℕ} {δ τ : ℝ}, 1 ≤ n → 0 < δ → δ < 1 →
        C₁ * (Real.log (C₂ * (n : ℝ) ^ s / δ)) ^ hA.scaleExp ≤ τ →
        ∃ (N : ℕ) (lam : ℝ), 1 ≤ N ∧ 0 < lam ∧
          let Titer : ℕ := Nat.ceil (4 * hA.M_env * Real.log (2 * (n : ℝ) ^ s / δ))
          (∀ (y₀ β : ℝ) (v : Fin n → ℝ), probTvDist
            ((tensorPCAGaussianMeasure s n β v).bind
              (tensorPCAReductionKernel ψ τ s n N lam y₀ Titer))
            (tensorPCANonGaussianMeasure ψ τ s n β v) ≤ δ) ∧
          (∀ y₀ : ℝ, sSup ((fun p : ℝ × (Fin n → ℝ) ↦ probTvDist
            ((tensorPCAGaussianMeasure s n p.1 p.2).bind
              (tensorPCAReductionKernel ψ τ s n N lam y₀ Titer))
            (tensorPCANonGaussianMeasure ψ τ s n p.1 p.2)) '' Set.univ) ≤ δ) := by
  refine ⟨hA.scaleConst, 2 * hA.scaleConst, by linarith [hA.hscaleConst],
    by linarith [hA.hscaleConst], fun {s n δ τ} hn hδ0 hδ1 hτ_ge ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ s := one_le_pow₀ (by exact_mod_cast hn)
  let ε₀ : ℝ := δ / (2 * (n : ℝ) ^ s)
  have hε0 : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hε1 : ε₀ < 1 := by
    dsimp [ε₀]; rw [div_lt_one (by positivity)]; linarith
  let N := hA.paramN ε₀
  let lam := hA.paramLam ε₀
  have hN_ge := hA.hN_ge hε0 hε1
  have hN_eps := hA.hN_eps hε0 hε1
  have hlam_pos := hA.hlam_pos hε0 hε1
  have herr_le := hA.herr_le hε0 hε1
  have hbdd := hA.henv_bdd hε0 hε1
  have henv_le := hA.henv_le hε0 hε1
  have hN1 : 1 ≤ N := by
    have h3 := three_lt_constCB cPsi
    have h1 : (1 : ℝ) < (N : ℝ) := by linarith
    exact Nat.le_of_lt (by exact_mod_cast h1)
  have h2N1 : 1 ≤ 2 * N := by omega
  have henv1 := one_le_envBound h2N1 hlam_pos.le hbdd
  have hscale_eq : hA.scaleConst / ε₀ = 2 * hA.scaleConst * (n : ℝ) ^ s / δ := by
    dsimp [ε₀]; field_simp [hδ0.ne']
  have hlog_pos : 0 < Real.log (2 * (n : ℝ) ^ s / δ) :=
    Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hlog_sc : 0 < Real.log (2 * hA.scaleConst * (n : ℝ) ^ s / δ) :=
    Real.log_pos (by rw [one_lt_div hδ0]; nlinarith [hA.hscaleConst])
  have hτ_pos : 0 < τ := lt_of_lt_of_le (mul_pos (by linarith [hA.hscaleConst])
    (pow_pos hlog_sc _)) hτ_ge
  let Titer : ℕ := Nat.ceil (4 * hA.M_env * Real.log (2 * (n : ℝ) ^ s / δ))
  have hexp_T : Real.exp (-(Titer : ℝ) / (4 * envBound ψ (2 * N) lam)) ≤ ε₀ := by
    have hM_ge : envBound ψ (2 * N) lam ≤ hA.M_env := henv_le
    have hlog_inv : Real.log (2 * (n : ℝ) ^ s / δ) = Real.log (1 / ε₀) := by
      dsimp [ε₀]; rw [one_div_div]
    have hT_ge := Nat.le_ceil (4 * hA.M_env * Real.log (2 * (n : ℝ) ^ s / δ))
    have hdiv : Real.log (1 / ε₀) ≤ (Titer : ℝ) / (4 * envBound ψ (2 * N) lam) := by
      rw [le_div_iff₀ (by positivity)]
      have hm1 : Real.log (1 / ε₀) * (4 * envBound ψ (2 * N) lam) ≤
          4 * hA.M_env * Real.log (2 * (n : ℝ) ^ s / δ) := by
        rw [← hlog_inv, mul_comm]; gcongr
      exact hm1.trans hT_ge
    calc Real.exp (-(Titer : ℝ) / (4 * envBound ψ (2 * N) lam))
        ≤ Real.exp (-Real.log (1 / ε₀)) :=
          Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hdiv)
      _ = ε₀ := by rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_one hε0), one_div, inv_inv]
  have hpt : ∀ (y₀ β : ℝ) (v : Fin n → ℝ), probTvDist
      ((tensorPCAGaussianMeasure s n β v).bind (tensorPCAReductionKernel ψ τ s n N lam y₀ Titer))
      (tensorPCANonGaussianMeasure ψ τ s n β v) ≤ δ := fun y₀ β v ↦ by
    have hσ_orbit : ∀ ℓ : TensorOrbit s n,
        probTvDist
          ((gaussianSourceMeasure (Real.sqrt (orbitVariance s n ℓ))
              (β * rank1Tensor (fun i ↦ Real.sqrt n * v i) (outOrbit ℓ))).bind
            (rejKernel (locationProposalKernel ψ τ) (locationTargetDensity ψ (2 * τ))
              (truncSignedKernel N (Real.sqrt (orbitVariance s n ℓ))
                (locationTargetDensity ψ τ))
              (4 * envBound ψ (2 * N) lam) y₀ Titer))
          (locationTargetMeasure ψ τ
            (β * rank1Tensor (fun i ↦ Real.sqrt n * v i) (outOrbit ℓ))) ≤
          δ / (n : ℝ) ^ s := fun ℓ ↦ by
      have hσ_pos : 0 < Real.sqrt (orbitVariance s n ℓ) :=
        Real.sqrt_pos.mpr (orbitVariance_pos s n ℓ)
      have hσ_le1 : Real.sqrt (orbitVariance s n ℓ) ≤ 1 :=
        Real.sqrt_le_one.mpr (orbitVariance_bounds s n ℓ).2
      have hτ_ℓ : 8 * Real.exp 1 * Real.sqrt (orbitVariance s n ℓ) *
          max cTildePsi (lam * (N : ℝ)) ≤ τ := by
        have h1 := hA.htau_ge hε0 hε1
        rw [hscale_eq] at h1
        calc 8 * Real.exp 1 * Real.sqrt (orbitVariance s n ℓ) *
              max cTildePsi (lam * (N : ℝ))
            ≤ 8 * Real.exp 1 * 1 * max cTildePsi (lam * (N : ℝ)) := by gcongr
          _ = 8 * Real.exp 1 * max cTildePsi (lam * (N : ℝ)) := by ring
          _ ≤ hA.scaleConst * (Real.log (2 * hA.scaleConst * (n : ℝ) ^ s / δ)) ^ hA.scaleExp := h1
          _ ≤ τ := hτ_ge
      have h_orb := probTvDist_rejKernel_locationTarget_le hA.logAssump hσ_pos hlam_pos hε0 hε1
        hN_ge hN_eps hτ_ℓ hbdd y₀ Titer
        (β * rank1Tensor (fun i ↦ Real.sqrt n * v i) (outOrbit ℓ))
      have h2ε0 : 2 * ε₀ = δ / (n : ℝ) ^ s := by dsimp [ε₀]; ring
      linarith
    let μG : TensorOrbit s n → Measure ℝ := fun ℓ ↦
      (gaussianSourceMeasure (Real.sqrt (orbitVariance s n ℓ))
          (β * rank1Tensor (fun i ↦ Real.sqrt n * v i) (outOrbit ℓ))).bind
        (rejKernel (locationProposalKernel ψ τ) (locationTargetDensity ψ (2 * τ))
          (truncSignedKernel N (Real.sqrt (orbitVariance s n ℓ)) (locationTargetDensity ψ τ))
          (4 * envBound ψ (2 * N) lam) y₀ Titer)
    let μNG : TensorOrbit s n → Measure ℝ := fun ℓ ↦
      locationTargetMeasure ψ τ (β * rank1Tensor (fun i ↦ Real.sqrt n * v i) (outOrbit ℓ))
    have hprobG : ∀ ℓ, IsProbabilityMeasure (μG ℓ) := fun ℓ ↦
      isProbabilityMeasure_bind (ProbabilityTheory.Kernel.measurable _).aemeasurable
        (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
    have hprobNG : ∀ ℓ, IsProbabilityMeasure (μNG ℓ) := fun ℓ ↦
      isProbabilityMeasure_locationTargetMeasure hτ_pos hA.logAssump.integrableExp
        hA.logAssump.integralExpEqOne _
    rw [bind_tensorPCAReductionKernel_tensorPCAGaussian,
      tensorPCANonGaussianMeasure_eq_map_symmRecon hA.logAssump.smooth.continuous.measurable
        hτ_pos hA.logAssump.integrableExp hA.logAssump.integralExpEqOne]
    have hdpi := probTvDist_map_le (measurable_symmRecon s n) (Measure.pi μG) (Measure.pi μNG)
    have hpi : probTvDist (Measure.pi μG) (Measure.pi μNG) ≤
        ∑ ℓ : TensorOrbit s n, probTvDist (μG ℓ) (μNG ℓ) := by
      have htv := tvDist_pi_div_two_le μG μNG
      simp_rw [probTvDist_def]
      simpa only [one_div, inv_mul_eq_div] using htv
    have hsum : ∑ ℓ : TensorOrbit s n, probTvDist (μG ℓ) (μNG ℓ) ≤ δ :=
      calc ∑ ℓ : TensorOrbit s n, probTvDist (μG ℓ) (μNG ℓ)
          ≤ ∑ _ℓ : TensorOrbit s n, δ / (n : ℝ) ^ s := Finset.sum_le_sum fun ℓ _ ↦ hσ_orbit ℓ
        _ = (Fintype.card (TensorOrbit s n) : ℝ) * (δ / (n : ℝ) ^ s) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ((n : ℝ) ^ s) * (δ / (n : ℝ) ^ s) := by
            gcongr; exact_mod_cast card_tensorOrbit_le s n
        _ = δ := mul_div_cancel₀ δ (by positivity)
    exact hdpi.trans (hpi.trans hsum)
  refine ⟨N, lam, hN1, hlam_pos, hpt, fun y₀ ↦ Real.sSup_le ?_ hδ0.le⟩
  rintro _ ⟨⟨β, v⟩, _, rfl⟩
  exact hpt y₀ β v

/-- Joint law `(v, T̃)` of the continuous spherical-spike symmetric non-Gaussian Tensor PCA
model. -/
def contSymmNonGaussianJointTensorPCAMeasure (ψ : ℝ → ℝ) (τ : ℝ) (s n : ℕ) (β : ℝ) :
    Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ((Fin s → Fin n) → ℝ)) :=
  ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).prod
      (nonGaussianSymmTensorNoiseMeasure ψ τ s n)).map fun p ↦ (p.1, spikeTensor s n β p.1 + p.2)

theorem contSymmNonGaussianJointTensorPCAMeasure_def (ψ : ℝ → ℝ) (τ : ℝ) (s n : ℕ) (β : ℝ) :
    contSymmNonGaussianJointTensorPCAMeasure ψ τ s n β =
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).prod
        (nonGaussianSymmTensorNoiseMeasure ψ τ s n)).map
        fun p ↦ (p.1, spikeTensor s n β p.1 + p.2) := rfl

theorem isProbabilityMeasure_contSymmNonGaussianJointTensorPCAMeasure {ψ : ℝ → ℝ} {τ : ℝ}
    (hτ : 0 < τ) (hint : Integrable (fun t : ℝ ↦ Real.exp (-ψ t)) volume)
    (hone : (∫ t : ℝ, Real.exp (-ψ t)) = 1) {s n : ℕ} (hn : 0 < n) (β : ℝ) :
    IsProbabilityMeasure (contSymmNonGaussianJointTensorPCAMeasure ψ τ s n β) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := isProbabilityMeasure_nonGaussianSymmTensorNoiseMeasure hτ hint hone s n
  rw [contSymmNonGaussianJointTensorPCAMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_fst.prodMk
    (((measurable_spikeTensor s n β).comp measurable_fst).add measurable_snd)).aemeasurable).mpr
    inferInstance

/-- Joint product-lifting Markov kernel `(v, T) ↦ (v, κ T)` preserving the unknown spike `v`. -/
def tensorJointLiftKernel {s n : ℕ} (κ : ProbabilityTheory.Kernel ((Fin s → Fin n) → ℝ)
    ((Fin s → Fin n) → ℝ)) :
    ProbabilityTheory.Kernel
      (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ((Fin s → Fin n) → ℝ))
      (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ((Fin s → Fin n) → ℝ)) :=
  ProbabilityTheory.Kernel.id ∥ₖ κ

instance instIsMarkovKernelTensorJointLiftKernel {s n : ℕ}
    (κ : ProbabilityTheory.Kernel ((Fin s → Fin n) → ℝ) ((Fin s → Fin n) → ℝ))
    [IsMarkovKernel κ] : IsMarkovKernel (tensorJointLiftKernel (s := s) κ) := by
  dsimp only [tensorJointLiftKernel]; infer_instance

private lemma compProd_shift_spike {s n : ℕ} (hn : 0 < n) (β : ℝ)
    (ν : Measure ((Fin s → Fin n) → ℝ)) [IsProbabilityMeasure ν] :
    let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    let ρ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
    let κ : ProbabilityTheory.Kernel S ((Fin s → Fin n) → ℝ) :=
      (ProbabilityTheory.Kernel.id ×ₖ ProbabilityTheory.Kernel.const S ν).map
        fun p ↦ spikeTensor s n β p.1 + p.2
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : IsMarkovKernel κ := ProbabilityTheory.Kernel.IsMarkovKernel.map _
      (((measurable_spikeTensor s n β).comp measurable_fst).add measurable_snd)
    ((ρ.prod ν).map fun p ↦ (p.1, spikeTensor s n β p.1 + p.2)) = ρ ⊗ₘ κ := by
  intro S ρ κ
  have hm1 : Measurable fun p : S × ((Fin s → Fin n) → ℝ) ↦ spikeTensor s n β p.1 + p.2 :=
    ((measurable_spikeTensor s n β).comp measurable_fst).add measurable_snd
  have hm2 : Measurable fun p : S × ((Fin s → Fin n) → ℝ) ↦ (p.1, spikeTensor s n β p.1 + p.2) :=
    measurable_fst.prodMk hm1
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hm2 hA, Measure.prod_apply (hm2 hA), Measure.compProd_apply hA]
  refine lintegral_congr fun v ↦ ?_
  have hκv : κ v = ν.map (fun ζ ↦ spikeTensor s n β v + ζ) := by
    have hm_v : Measurable fun ζ : (Fin s → Fin n) → ℝ ↦ (v, ζ) :=
      Measurable.prodMk measurable_const fun _ h ↦ h
    rw [show κ v = ((ProbabilityTheory.Kernel.id ×ₖ ProbabilityTheory.Kernel.const S ν) v).map
        (fun p ↦ spikeTensor s n β p.1 + p.2) from
        ProbabilityTheory.Kernel.map_apply _ hm1 v,
      ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.id_apply,
      ProbabilityTheory.Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm1 hm_v]
    rfl
  rw [hκv,
    Measure.map_apply (measurable_const_add (spikeTensor s n β v)) (measurable_prodMk_left hA)]
  rfl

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

private lemma probTvDist_compProd_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure α) [IsProbabilityMeasure ρ] (κ₁ κ₂ : ProbabilityTheory.Kernel α β)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] {δ : ℝ} (hδ : 0 ≤ δ)
    (hpt : ∀ a : α, probTvDist (κ₁ a) (κ₂ a) ≤ δ) :
    probTvDist (ρ ⊗ₘ κ₁) (ρ ⊗ₘ κ₂) ≤ δ := by
  have hreal_bd : ∀ a : α, ∀ A : Set (α × β), MeasurableSet A →
      |(κ₁ a).real (Prod.mk a ⁻¹' A) - (κ₂ a).real (Prod.mk a ⁻¹' A)| ≤ δ :=
    fun a A hA ↦
      (abs_measureReal_sub_le_probTvDist (κ₁ a) (κ₂ a) (measurable_prodMk_left hA)).trans (hpt a)
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun A ↦ ?_
  by_cases hA : MeasurableSet A
  · rw [ciSup_pos hA, measureReal_def, measureReal_def,
      Measure.compProd_apply hA, Measure.compProd_apply hA]
    have hm1 : Measurable fun a : α ↦ κ₁ a (Prod.mk a ⁻¹' A) :=
      ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hA
    have hm2 : Measurable fun a : α ↦ κ₂ a (Prod.mk a ⁻¹' A) :=
      ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hA
    have hf1 : ∀ᵐ a ∂ρ, κ₁ a (Prod.mk a ⁻¹' A) < ∞ := ae_of_all _ fun a ↦ measure_lt_top _ _
    have hf2 : ∀ᵐ a ∂ρ, κ₂ a (Prod.mk a ⁻¹' A) < ∞ := ae_of_all _ fun a ↦ measure_lt_top _ _
    rw [← integral_toReal hm1.aemeasurable hf1, ← integral_toReal hm2.aemeasurable hf2]
    have hi1 : Integrable (fun a : α ↦ (κ₁ a).real (Prod.mk a ⁻¹' A)) ρ :=
      Integrable.of_bound hm1.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun a ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hi2 : Integrable (fun a : α ↦ (κ₂ a).real (Prod.mk a ⁻¹' A)) ρ :=
      Integrable.of_bound hm2.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun a ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    change |∫ a : α, (κ₁ a).real (Prod.mk a ⁻¹' A) ∂ρ -
        ∫ a : α, (κ₂ a).real (Prod.mk a ⁻¹' A) ∂ρ| ≤ δ
    rw [← integral_sub hi1 hi2]
    calc |∫ a : α, ((κ₁ a).real (Prod.mk a ⁻¹' A) - (κ₂ a).real (Prod.mk a ⁻¹' A)) ∂ρ|
        ≤ ∫ a : α, |(κ₁ a).real (Prod.mk a ⁻¹' A) - (κ₂ a).real (Prod.mk a ⁻¹' A)| ∂ρ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun a ↦ (κ₁ a).real (Prod.mk a ⁻¹' A) - (κ₂ a).real (Prod.mk a ⁻¹' A))
      _ ≤ ∫ _ : α, δ ∂ρ := integral_mono (hi1.sub hi2).abs (integrable_const δ)
            fun a ↦ hreal_bd a A hA
      _ = δ := by simp
  · have : IsEmpty (MeasurableSet A) := ⟨hA⟩
    rw [Real.iSup_of_isEmpty]; exact hδ

/-- Joint coupling extension of `thm_tensor_pca_gaussian_nongaussian`: applying
`tensorJointLiftKernel (tensorPCAReductionKernel ...)` to the continuous Gaussian Tensor PCA joint
law `(v, T)` yields total-variation distance at most `δ` from
`contSymmNonGaussianJointTensorPCAMeasure ψ τ s n β` uniformly over `β ∈ ℝ`. -/
theorem joint_tensor_pca_gaussian_nongaussian {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi : ℝ}
    (hA : NoiseTensorPCAAssumptions ψ cPsi cTildePsi) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 1 < C₂ ∧
      ∀ {s n : ℕ} {δ τ : ℝ}, 1 ≤ n → 0 < δ → δ < 1 →
        C₁ * (Real.log (C₂ * (n : ℝ) ^ s / δ)) ^ hA.scaleExp ≤ τ →
        ∃ (N : ℕ) (lam : ℝ), 1 ≤ N ∧ 0 < lam ∧
          let Titer : ℕ := Nat.ceil (4 * hA.M_env * Real.log (2 * (n : ℝ) ^ s / δ))
          ∀ (y₀ β : ℝ), probTvDist
            ((contSymmJointTensorPCAMeasure s n β).bind
              (tensorJointLiftKernel (tensorPCAReductionKernel ψ τ s n N lam y₀ Titer)))
            (contSymmNonGaussianJointTensorPCAMeasure ψ τ s n β) ≤ δ := by
  obtain ⟨C₁, C₂, hC1, hC2, hthm⟩ := thm_tensor_pca_gaussian_nongaussian hA
  refine ⟨C₁, C₂, hC1, hC2, fun {s n δ τ} hn hδ0 hδ1 hτ_ge ↦ ?_⟩
  obtain ⟨N, lam, hN1, hlam_pos, hpt, _⟩ := hthm hn hδ0 hδ1 hτ_ge
  have hlog_sc : 0 < Real.log (C₂ * (n : ℝ) ^ s / δ) :=
    Real.log_pos (by
      rw [one_lt_div hδ0]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ s := one_le_pow₀ (by exact_mod_cast hn)
      nlinarith)
  have hτ_pos : 0 < τ := lt_of_lt_of_le (mul_pos hC1 (pow_pos hlog_sc _)) hτ_ge
  refine ⟨N, lam, hN1, hlam_pos, fun y₀ β ↦ ?_⟩
  have hn_pos : 0 < n := hn
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have := isProbabilityMeasure_nonGaussianSymmTensorNoiseMeasure hτ_pos hA.logAssump.integrableExp
    hA.logAssump.integralExpEqOne s n
  let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let ρ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let κG : ProbabilityTheory.Kernel S ((Fin s → Fin n) → ℝ) :=
    (ProbabilityTheory.Kernel.id ×ₖ
      ProbabilityTheory.Kernel.const S (symmGaussianTensorMeasure s n)).map
      fun p ↦ spikeTensor s n β p.1 + p.2
  let κNG : ProbabilityTheory.Kernel S ((Fin s → Fin n) → ℝ) :=
    (ProbabilityTheory.Kernel.id ×ₖ
      ProbabilityTheory.Kernel.const S (nonGaussianSymmTensorNoiseMeasure ψ τ s n)).map
      fun p ↦ spikeTensor s n β p.1 + p.2
  have : IsMarkovKernel κG := ProbabilityTheory.Kernel.IsMarkovKernel.map _
    (((measurable_spikeTensor s n β).comp measurable_fst).add measurable_snd)
  have : IsMarkovKernel κNG := ProbabilityTheory.Kernel.IsMarkovKernel.map _
    (((measurable_spikeTensor s n β).comp measurable_fst).add measurable_snd)
  let R := tensorPCAReductionKernel ψ τ s n N lam y₀
    (Nat.ceil (4 * hA.M_env * Real.log (2 * (n : ℝ) ^ s / δ)))
  have hG_comp : contSymmJointTensorPCAMeasure s n β = ρ ⊗ₘ κG := by
    rw [contSymmJointTensorPCAMeasure_def]
    exact compProd_shift_spike hn_pos β (symmGaussianTensorMeasure s n)
  have hNG_comp : contSymmNonGaussianJointTensorPCAMeasure ψ τ s n β = ρ ⊗ₘ κNG := by
    rw [contSymmNonGaussianJointTensorPCAMeasure_def]
    exact compProd_shift_spike hn_pos β (nonGaussianSymmTensorNoiseMeasure ψ τ s n)
  rw [hG_comp, hNG_comp, tensorJointLiftKernel, compProd_bind_id_parallelComp]
  refine probTvDist_compProd_le ρ (R ∘ₖ κG) κNG hδ0.le fun v ↦ ?_
  have hκG_v : κG v = tensorPCAGaussianMeasure s n β (v : EuclideanSpace ℝ (Fin n)).ofLp := by
    have hm1 : Measurable fun p : S × ((Fin s → Fin n) → ℝ) ↦ spikeTensor s n β p.1 + p.2 :=
      ((measurable_spikeTensor s n β).comp measurable_fst).add measurable_snd
    have hm_v : Measurable fun ζ : (Fin s → Fin n) → ℝ ↦ (v, ζ) :=
      Measurable.prodMk measurable_const fun _ h ↦ h
    rw [show κG v = ((ProbabilityTheory.Kernel.id ×ₖ
        ProbabilityTheory.Kernel.const S (symmGaussianTensorMeasure s n)) v).map
        (fun p ↦ spikeTensor s n β p.1 + p.2) from ProbabilityTheory.Kernel.map_apply _ hm1 v,
      ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.id_apply,
      ProbabilityTheory.Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm1 hm_v]
    exact (tensorPCAGaussianMeasure_eq_spikeTensor_add s n β v).symm
  have hκNG_v : κNG v =
      tensorPCANonGaussianMeasure ψ τ s n β (v : EuclideanSpace ℝ (Fin n)).ofLp := by
    have hm1 : Measurable fun p : S × ((Fin s → Fin n) → ℝ) ↦ spikeTensor s n β p.1 + p.2 :=
      ((measurable_spikeTensor s n β).comp measurable_fst).add measurable_snd
    have hm_v : Measurable fun ζ : (Fin s → Fin n) → ℝ ↦ (v, ζ) :=
      Measurable.prodMk measurable_const fun _ h ↦ h
    rw [show κNG v = ((ProbabilityTheory.Kernel.id ×ₖ
        ProbabilityTheory.Kernel.const S (nonGaussianSymmTensorNoiseMeasure ψ τ s n)) v).map
        (fun p ↦ spikeTensor s n β p.1 + p.2) from ProbabilityTheory.Kernel.map_apply _ hm1 v,
      ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.id_apply,
      ProbabilityTheory.Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm1 hm_v]
    rfl
  rw [ProbabilityTheory.Kernel.comp_apply, hκG_v, hκNG_v]
  exact hpt y₀ β (v : EuclideanSpace ℝ (Fin n)).ofLp

/-! ### Estimation correlation-transfer inequalities (`thm:test-hardness-pca-*`) -/

/-- For any two unit vectors `w, v ∈ S^{n-1}`, `‖w - v‖ ≤ η` implies `1 - η^2 / 2 ≤ ⟪w, v⟫`
(formalizing Eq. `‖A(T) - v‖ = o(1) ⇒ ⟪A(T), v⟫ = Ω(1)` in Section 3.1). -/
theorem inner_ge_of_norm_sub_le {n : ℕ} {w v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {η : ℝ} (hη : ‖(w : EuclideanSpace ℝ (Fin n)) - (v : EuclideanSpace ℝ (Fin n))‖ ≤ η) :
    1 - η ^ 2 / 2 ≤ ⟪(w : EuclideanSpace ℝ (Fin n)), (v : EuclideanSpace ℝ (Fin n))⟫ := by
  have hw : ‖(w : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  have hv : ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hsq : ‖(w : EuclideanSpace ℝ (Fin n)) - (v : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      2 - 2 * ⟪(w : EuclideanSpace ℝ (Fin n)), (v : EuclideanSpace ℝ (Fin n))⟫ := by
    rw [norm_sub_sq_real, hw, hv]; ring
  have hle : ‖(w : EuclideanSpace ℝ (Fin n)) - (v : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ η ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hη 2
  linarith

private lemma measurableSet_inner_ge {s n : ℕ}
    {A : ((Fin s → Fin n) → ℝ) → sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hA : Measurable A) (c : ℝ) :
    MeasurableSet {p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ((Fin s → Fin n) → ℝ) |
      c ≤ ⟪(A p.2 : EuclideanSpace ℝ (Fin n)), (p.1 : EuclideanSpace ℝ (Fin n))⟫} := by
  have hm : Measurable fun p :
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ((Fin s → Fin n) → ℝ) ↦
      ⟪(A p.2 : EuclideanSpace ℝ (Fin n)), (p.1 : EuclideanSpace ℝ (Fin n))⟫ :=
    Continuous.measurable2 continuous_inner (hA.comp measurable_snd).subtype_val
      (continuous_subtype_val.comp continuous_fst).measurable
  exact measurableSet_le measurable_const hm

/-- Exact distributional probability transfer for Proposition `thm:test-hardness-pca-gaussian`:
any measurable estimator `A` on the continuous symmetric Gaussian Tensor PCA model induces via
`U⁻¹ A(U^{⊗ s}(R_1(T̃)))` an estimator on the BB20 discrete-spike asymmetric model achieving the
exact same tail correlation probability `P(⟪·, v⟫ ≥ c)`. -/
theorem thm_test_hardness_pca_gaussian_transfer (s n : ℕ) (hn : 0 < n) (β : ℝ)
    {A : ((Fin s → Fin n) → ℝ) → sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (hA : Measurable A)
    (c : ℝ) :
    ((bb20JointTensorPCAMeasure s n hn β).prod (orthogonalGroupProbMeasure n)).real
        {q : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ((Fin s → Fin n) → ℝ)) ×
            Matrix.orthogonalGroup (Fin n) ℝ |
          c ≤ ⟪(rotateSphere q.2⁻¹ (A (tensorModeAction q.2 (symmetrizeTensor q.1.2))) :
              EuclideanSpace ℝ (Fin n)),
            (q.1.1 : EuclideanSpace ℝ (Fin n))⟫} =
      (contSymmJointTensorPCAMeasure s n β).real
        {p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ((Fin s → Fin n) → ℝ) |
          c ≤ ⟪(A p.2 : EuclideanSpace ℝ (Fin n)), (p.1 : EuclideanSpace ℝ (Fin n))⟫} := by
  let f : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ((Fin s → Fin n) → ℝ)) ×
        Matrix.orthogonalGroup (Fin n) ℝ →
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ((Fin s → Fin n) → ℝ) :=
    fun q ↦ (rotateSphere q.2 q.1.1, tensorModeAction q.2 (symmetrizeTensor q.1.2))
  have hf : Measurable f := ((measurable_rotateSphere_uncurry n).comp
    (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).prodMk
    ((measurable_tensorModeAction_uncurry s n).comp (measurable_snd.prodMk
      ((measurable_symmetrizeTensor s n).comp (measurable_snd.comp measurable_fst))))
  let E := {p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ((Fin s → Fin n) → ℝ) |
    c ≤ ⟪(A p.2 : EuclideanSpace ℝ (Fin n)), (p.1 : EuclideanSpace ℝ (Fin n))⟫}
  have hE : MeasurableSet E := measurableSet_inner_ge hA c
  have hpre : {q : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ((Fin s → Fin n) → ℝ)) ×
        Matrix.orthogonalGroup (Fin n) ℝ |
      c ≤ ⟪(rotateSphere q.2⁻¹ (A (tensorModeAction q.2 (symmetrizeTensor q.1.2))) :
          EuclideanSpace ℝ (Fin n)),
        (q.1.1 : EuclideanSpace ℝ (Fin n))⟫} = f ⁻¹' E := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, f, E, inner_rotateSphere_inv]
  rw [hpre]
  change ((bb20JointTensorPCAMeasure s n hn β).prod
      (orthogonalGroupProbMeasure n)).real (f ⁻¹' E) =
    (contSymmJointTensorPCAMeasure s n β).real E
  rw [measureReal_def, ← Measure.map_apply hf hE, ← lemma_reduction_tensor_BB20_joint s n hn β,
    ← measureReal_def]

/-- Distributional probability transfer for Corollary `thm:test-hardness-pca-nongaussian`:
for any measurable estimator `A` on `contSymmNonGaussianJointTensorPCAMeasure`,
composing `A` with `tensorPCAReductionKernel` transfers any correlation probability `p` on
non-Gaussian Tensor PCA to probability at least `p - δ` on continuous Gaussian Tensor PCA (and hence
equally on BB20 Tensor PCA). -/
theorem thm_test_hardness_pca_nongaussian_transfer {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi : ℝ}
    (hA_noise : NoiseTensorPCAAssumptions ψ cPsi cTildePsi) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 1 < C₂ ∧
      ∀ {s n : ℕ} {δ τ : ℝ} (hn : 1 ≤ n), 0 < δ → δ < 1 →
        C₁ * (Real.log (C₂ * (n : ℝ) ^ s / δ)) ^ hA_noise.scaleExp ≤ τ →
        ∃ (N : ℕ) (lam : ℝ), 1 ≤ N ∧ 0 < lam ∧
          let Titer : ℕ := Nat.ceil (4 * hA_noise.M_env * Real.log (2 * (n : ℝ) ^ s / δ))
          ∀ (y₀ β c : ℝ)
            {A : ((Fin s → Fin n) → ℝ) → sphere (0 : EuclideanSpace ℝ (Fin n)) 1},
            Measurable A →
            let R := tensorPCAReductionKernel ψ τ s n N lam y₀ Titer
            (contSymmNonGaussianJointTensorPCAMeasure ψ τ s n β).real
                {p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ((Fin s → Fin n) → ℝ) |
                  c ≤ ⟪(A p.2 : EuclideanSpace ℝ (Fin n)), (p.1 : EuclideanSpace ℝ (Fin n))⟫} -
                δ ≤
              ((contSymmJointTensorPCAMeasure s n β).bind (tensorJointLiftKernel R)).real
                {p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ((Fin s → Fin n) → ℝ) |
                  c ≤ ⟪(A p.2 : EuclideanSpace ℝ (Fin n)), (p.1 : EuclideanSpace ℝ (Fin n))⟫} ∧
            (contSymmNonGaussianJointTensorPCAMeasure ψ τ s n β).real
                {p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ((Fin s → Fin n) → ℝ) |
                  c ≤ ⟪(A p.2 : EuclideanSpace ℝ (Fin n)), (p.1 : EuclideanSpace ℝ (Fin n))⟫} -
                δ ≤
              ((((bb20JointTensorPCAMeasure s n hn β).prod
                  (orthogonalGroupProbMeasure n)).map
                fun q ↦ (rotateSphere q.2 q.1.1,
                  tensorModeAction q.2 (symmetrizeTensor q.1.2))).bind
                (tensorJointLiftKernel R)).real
                {p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ((Fin s → Fin n) → ℝ) |
                  c ≤ ⟪(A p.2 : EuclideanSpace ℝ (Fin n)), (p.1 : EuclideanSpace ℝ (Fin n))⟫} := by
  obtain ⟨C₁, C₂, hC1, hC2, hjoint⟩ := joint_tensor_pca_gaussian_nongaussian hA_noise
  refine ⟨C₁, C₂, hC1, hC2, fun {s n δ τ} hn hδ0 hδ1 hτ_ge ↦ ?_⟩
  obtain ⟨N, lam, hN1, hlam_pos, htv⟩ := hjoint hn hδ0 hδ1 hτ_ge
  have hlog_sc : 0 < Real.log (C₂ * (n : ℝ) ^ s / δ) :=
    Real.log_pos (by
      rw [one_lt_div hδ0]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ s := one_le_pow₀ (by exact_mod_cast hn)
      nlinarith)
  have hτ_pos : 0 < τ := lt_of_lt_of_le (mul_pos hC1 (pow_pos hlog_sc _)) hτ_ge
  refine ⟨N, lam, hN1, hlam_pos, fun y₀ β c {A} hA ↦ ?_⟩
  let R := tensorPCAReductionKernel ψ τ s n N lam y₀
    (Nat.ceil (4 * hA_noise.M_env * Real.log (2 * (n : ℝ) ^ s / δ)))
  let E := {p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ((Fin s → Fin n) → ℝ) |
    c ≤ ⟪(A p.2 : EuclideanSpace ℝ (Fin n)), (p.1 : EuclideanSpace ℝ (Fin n))⟫}
  have hE : MeasurableSet E := measurableSet_inner_ge hA c
  have : IsProbabilityMeasure (contSymmJointTensorPCAMeasure s n β) :=
    isProbabilityMeasure_contSymmJointTensorPCAMeasure hn β
  have : IsProbabilityMeasure (contSymmNonGaussianJointTensorPCAMeasure ψ τ s n β) :=
    isProbabilityMeasure_contSymmNonGaussianJointTensorPCAMeasure hτ_pos
      hA_noise.logAssump.integrableExp hA_noise.logAssump.integralExpEqOne hn β
  have : IsProbabilityMeasure ((contSymmJointTensorPCAMeasure s n β).bind
      (tensorJointLiftKernel R)) :=
    isProbabilityMeasure_bind (tensorJointLiftKernel R).measurable.aemeasurable
      (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  have habs := abs_measureReal_sub_le_probTvDist
    ((contSymmJointTensorPCAMeasure s n β).bind (tensorJointLiftKernel R))
    (contSymmNonGaussianJointTensorPCAMeasure ψ τ s n β) hE
  have hbd : (contSymmNonGaussianJointTensorPCAMeasure ψ τ s n β).real E - δ ≤
      ((contSymmJointTensorPCAMeasure s n β).bind (tensorJointLiftKernel R)).real E := by
    linarith [(abs_le.mp (habs.trans (htv y₀ β))).1]
  refine ⟨hbd, ?_⟩
  rw [lemma_reduction_tensor_BB20_joint s n hn β]
  exact hbd

end Papers.arxiv_2510_07250

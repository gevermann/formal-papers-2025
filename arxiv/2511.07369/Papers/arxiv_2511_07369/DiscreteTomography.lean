module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorje C. Brody, Rishindra Melanathuru,
   "Decoherence from universal tomographic measurements", arXiv:2511.07369 (v1),
   https://arxiv.org/abs/2511.07369v1, DOI: https://doi.org/10.1103/19m2-bq8x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07369.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Discrete Universal Tomographic Decoherence (`arXiv:2511.07369v1`)

This module establishes the discrete-time results of Brody and Melanathuru
(`arXiv:2511.07369v1`, lines 117–315):

1. **Generalized Bloch representation (`eq:2`)**: density-matrix properties of
   `maximallyMixedState`, realness of Bloch vector components `blochCoord`, and the
   $\mathfrak{su}(N)$ Bloch expansion
   $\hat{\rho} = \frac{1}{N}\mathds{1} + \frac{1}{2}\sum_a r_a \hat{\lambda}_a$.
2. **Universal tomographic POVM and Husimi probability distribution**: resolution of the identity
   $\int_{\mathcal{PH}} |\psi\rangle\langle\psi|\,\mathrm{d}\mu_\psi = \mathds{1}$, effect-operator
   bounds $0 \le \hat{E}(A) \le \mathds{1}$, nonnegativity and unit normalization of $Q(\psi)$, and
   detection probability $\mathbb{P}(\psi \in A) = \int_A Q(\psi)\,\mathrm{d}\mu_\psi$.
3. **Single-shot and $k$-step tomographic state updates (`eq:1x`, `eq:4`, `eq:5`)**: reduction of
   the projective integral to $\hat{\rho}^{(1)} = \frac{1}{N+1}(\mathds{1} + \hat{\rho})$, complete
   positivity and trace preservation (`Matrix.IsQuantumChannel`), $k$-step contraction of all
   Bloch components by $(N + 1)^{-k}$, exponential convergence $\hat{\rho}^{(k)} \to
   \frac{1}{N}\mathds{1}$, and uniqueness of the maximally mixed fixed point.
4. **Stratonovich–Weyl quasiprobabilities and discrete classicality threshold (`eq:6`–`eq:nstar`)**:
   unit trace and resolution of the identity for $\hat{w}^{(\sigma)}(\psi)$, normalization of
   $W_0^{(\sigma)}(\psi)$, affine update $W_1^{(\sigma)} = \frac{1}{N+1}(W_0^{(\sigma)} + 1)$,
   exact order-parameter shift $W_k^{(\sigma)}(\psi) = W_0^{(\sigma - 2k)}(\psi)$, and the sharp
   dimension-independent positivity threshold
   $k^*(\sigma) = \max\bigl\{0, \lceil\frac{\sigma + 1}{2}\rceil\bigr\}$.

## Source correspondence

Corresponds to `Tomography_5_Nov.tex` (`arXiv:2511.07369v1`):
* Lines 130–145: `tomographicEffect_univ`, `isEffect_tomographicEffect`, `husimiQ_mk`,
  `husimiQ_nonneg`, `integral_husimiQ`, `tomographicOutcomeProb_eq_re_trace_mul_effect`,
  `isProbabilityMeasure_husimiMeasure`.
* Lines 152–215:
  `densityMatrix_bloch_expansion`, `tomographicUpdate_eq_integral_husimiQ`,
  `tomographicUpdate_eq`, `tomographicUpdate_of_trace_eq_one`,
  `tomographicUpdate_bloch_expansion`, `tomographicChannel`,
  `isQuantumChannel_tomographicChannel`, `tomographicIter_of_trace_eq_one`,
  `tomographicIter_bloch_expansion`, `tendsto_tomographicIter`, `tomographicUpdate_eq_self_iff`.
* Lines 229–315: `swKernel_eq_pureStateMatrix_sub`, `trace_swKernel`,
  `integral_swKernel`, `integral_swQuasiprobability`, `swQuasiprobability_neg_one`,
  `swDiscreteIter_one_bloch`, `trace_generator_mul_swKernel`, `swDiscreteIter_one_affine`,
  `swDiscreteIter_one_eq_shift`, `swDiscreteIter_eq_shift`, `coe_discreteClassicalityThreshold`,
  `swDiscreteIter_nonneg_of_ge_threshold`, `forall_swDiscreteIter_nonneg_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_07369

open Filter MeasureTheory TauCeti Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MeasureTheory
open scoped TauCeti.ComplexProjectiveSpace

/-! ### 1. Maximally Mixed State and Generalized Bloch Representation -/

/-- The maximally mixed state $\frac{1}{N}\mathds{1}$ is a valid quantum density matrix. -/
theorem isDensityMatrix_maximallyMixedState (n : ℕ) :
    (maximallyMixedState n).IsDensityMatrix := by
  rw [maximallyMixedState_def]
  simpa [Fintype.card_fin] using
    (Matrix.isDensityMatrix_inv_card_smul_one (m := Fin (n + 1)) (𝕜 := ℂ))

/-- The maximally mixed state $\frac{1}{N}\mathds{1}$ is Hermitian. -/
theorem isHermitian_maximallyMixedState (n : ℕ) :
    (maximallyMixedState n).IsHermitian :=
  (isDensityMatrix_maximallyMixedState n).isHermitian

/-- The maximally mixed state $\frac{1}{N}\mathds{1}$ has unit trace. -/
@[simp]
theorem trace_maximallyMixedState (n : ℕ) :
    (maximallyMixedState n).trace = 1 :=
  (isDensityMatrix_maximallyMixedState n).trace

/-- When `ρ` is Hermitian and `T` is an $\mathfrak{su}(N)$ generator family, `(ρ * T a).trace` is
real and equals `(blochCoord T ρ a : ℂ)`. -/
theorem coe_blochCoord_of_isHermitian {m ι : Type*} [Fintype m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) (a : ι) :
    (blochCoord T ρ a : ℂ) = (ρ * T a).trace := by
  rw [blochCoord_apply]
  exact hρ.coe_re_trace_mul (hT.isHermitian a)

/-- All Bloch coordinates of `maximallyMixedState n` vanish. -/
theorem blochCoord_maximallyMixedState {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (a : ι) :
    blochCoord T (maximallyMixedState n) a = 0 := by
  simp [blochCoord_apply, maximallyMixedState_def, hT.trace_eq_zero a]

/-- **Generalized Bloch expansion** (`eq:2`): every Hermitian unit-trace matrix `ρ` expands in an
$\mathfrak{su}(N)$ generator family `T` as
$\hat{\rho} = \frac{1}{N}\mathds{1} + \frac{1}{2}\sum_a r_a \hat{\lambda}_a$. -/
theorem densityMatrix_bloch_expansion {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    ρ = maximallyMixedState n + (2⁻¹ : ℝ) • ∑ a : ι, blochCoord T ρ a • T a := by
  have hexp := Matrix.bloch_expansion hT ρ
  rw [htr, mul_one, Fintype.card_fin] at hexp
  conv_lhs => rw [hexp]
  congr 1
  · ext i j
    simp [maximallyMixedState_def, Complex.real_smul]
  · ext i j
    simp only [Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [coe_blochCoord_of_isHermitian hT hρ a]

/-- Specialization of `densityMatrix_bloch_expansion` to a density matrix `ρ.IsDensityMatrix`. -/
theorem IsDensityMatrix.bloch_expansion {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hρ : ρ.IsDensityMatrix) :
    ρ = maximallyMixedState n + (2⁻¹ : ℝ) • ∑ a : ι, blochCoord T ρ a • T a :=
  densityMatrix_bloch_expansion hT hρ.isHermitian hρ.trace

/-! ### 2. Universal Tomographic POVM and Husimi Distribution -/

private def traceCLM (m : Type*) [Fintype m] : Matrix m m ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun r M ↦ by simp [Matrix.trace_smul] }

private def conjTransposeCLM (m : Type*) [Fintype m] :
    Matrix m m ℂ →L[ℝ] Matrix m m ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r M ↦ by
        ext i j
        simp [Complex.real_smul] }

private def reQuadFormCLM {m : Type*} [Fintype m] (x : m → ℂ) :
    Matrix m m ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ RCLike.re (star x ⬝ᵥ (M *ᵥ x))
      map_add' := fun M N ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r M ↦ by
        simp only [RingHom.id_apply]
        have h : star x ⬝ᵥ ((r • M) *ᵥ x) = (r : ℂ) * (star x ⬝ᵥ (M *ᵥ x)) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Complex.real_smul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h]
        simp }

private def mulLeftCLM {m : Type*} [Fintype m] (ρ : Matrix m m ℂ) :
    Matrix m m ℂ →L[ℝ] Matrix m m ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ ρ * M
      map_add' := Matrix.mul_add ρ
      map_smul' := fun r M ↦ by
        ext i j
        simp [Matrix.mul_apply, Complex.real_smul, Finset.mul_sum, mul_left_comm] }

private lemma integrable_pureStateMatrix (n : ℕ) :
    Integrable (ComplexProjectiveSpace.pureStateMatrix (n := n)) (fubiniStudyMeasure n) :=
  (ComplexProjectiveSpace.continuous_pureStateMatrix n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The tomographic effect of the empty region vanishes. -/
@[simp]
theorem tomographicEffect_empty (n : ℕ) :
    tomographicEffect (∅ : Set (ComplexProjectiveSpace n)) = 0 := by
  simp [tomographicEffect_def]

/-- **Tomographic resolution of the identity**: integrating $|\psi\rangle\langle\psi|$ over the
entire projective Hilbert space $\mathcal{PH}$ yields the identity operator $\mathds{1}$. -/
@[simp]
theorem tomographicEffect_univ (n : ℕ) :
    tomographicEffect (Set.univ : Set (ComplexProjectiveSpace n)) = 1 := by
  rw [tomographicEffect_def, Measure.restrict_univ]
  exact integral_pureStateMatrix_fubiniStudyMeasure n

/-- Every tomographic region operator `tomographicEffect A` is Hermitian. -/
theorem isHermitian_tomographicEffect {n : ℕ} (A : Set (ComplexProjectiveSpace n)) :
    (tomographicEffect A).IsHermitian := by
  rw [Matrix.IsHermitian, tomographicEffect_def]
  have hint := (integrable_pureStateMatrix n).integrableOn (s := A)
  have hcomm := (conjTransposeCLM (Fin (n + 1))).integral_comp_comm hint
  change conjTransposeCLM (Fin (n + 1)) _ = _
  rw [← hcomm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ψ ↦ ?_)
  exact (ComplexProjectiveSpace.isHermitian_pureStateMatrix ψ).eq

/-- Every tomographic region operator `tomographicEffect A` is positive semidefinite. -/
theorem posSemidef_tomographicEffect {n : ℕ} (A : Set (ComplexProjectiveSpace n)) :
    (tomographicEffect A).PosSemidef := by
  have hherm := isHermitian_tomographicEffect A
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  rw [RCLike.nonneg_iff]
  refine ⟨?_, ?_⟩
  · have hint := (integrable_pureStateMatrix n).integrableOn (s := A)
    have hcomm := (reQuadFormCLM x).integral_comp_comm hint
    change 0 ≤ reQuadFormCLM x (tomographicEffect A)
    rw [tomographicEffect_def, ← hcomm]
    refine integral_nonneg fun ψ ↦ ?_
    exact (ComplexProjectiveSpace.posSemidef_pureStateMatrix ψ).re_dotProduct_nonneg x
  · have hconj : star (star x ⬝ᵥ (tomographicEffect A *ᵥ x)) =
        star x ⬝ᵥ (tomographicEffect A *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul,
        star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : star (tomographicEffect A j i) = tomographicEffect A i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hherm.eq i) j
      rw [hij]
      ring
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    rw [RCLike.im_eq_complex_im]
    linarith

/-- Complement additivity of `tomographicEffect` for measurable regions `A`:
$\hat{E}(A) + \hat{E}(A^c) = \mathds{1}$. -/
theorem tomographicEffect_add_compl {n : ℕ} {A : Set (ComplexProjectiveSpace n)}
    (hA : MeasurableSet A) :
    tomographicEffect A + tomographicEffect Aᶜ = 1 := by
  rw [tomographicEffect_def, tomographicEffect_def,
    integral_add_compl hA (integrable_pureStateMatrix n),
    integral_pureStateMatrix_fubiniStudyMeasure]

/-- For every Borel-measurable subset `A`, `tomographicEffect A` is a quantum effect
(`0 ≤ E(A)` and `0 ≤ 1 - E(A)`). -/
theorem isEffect_tomographicEffect {n : ℕ} {A : Set (ComplexProjectiveSpace n)}
    (hA : MeasurableSet A) :
    (tomographicEffect A).IsEffect := by
  rw [Matrix.isEffect_iff]
  refine ⟨posSemidef_tomographicEffect A, ?_⟩
  have hsub : 1 - tomographicEffect A = tomographicEffect Aᶜ :=
    (eq_sub_of_add_eq' (tomographicEffect_add_compl hA)).symm
  rw [hsub]
  exact posSemidef_tomographicEffect Aᶜ

/-- On a unit-sphere representative `v`, `husimiQ ρ (mk n v) = Re ⟪v, ρ v⟫_ℂ`. -/
theorem husimiQ_mk {n : ℕ} (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    husimiQ ρ (ComplexProjectiveSpace.mk n v) =
      RCLike.re (inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1)))
        (ρ.toEuclideanLin (v : EuclideanSpace ℂ (Fin (n + 1))))) := by
  rw [husimiQ_apply, ComplexProjectiveSpace.trace_mul_pureStateMatrix_mk]

/-- When `ρ` is Hermitian, `(ρ * pureStateMatrix ψ).trace` is real and equals
`(husimiQ ρ ψ : ℂ)`. -/
theorem coe_husimiQ_of_isHermitian {n : ℕ} {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hρ : ρ.IsHermitian) (ψ : ComplexProjectiveSpace n) :
    (husimiQ ρ ψ : ℂ) = (ρ * ComplexProjectiveSpace.pureStateMatrix ψ).trace := by
  rw [husimiQ_apply, RCLike.re_eq_complex_re]
  exact hρ.coe_re_trace_mul (ComplexProjectiveSpace.isHermitian_pureStateMatrix ψ)

/-- Continuity of `ψ ↦ husimiQ ρ ψ` on `ComplexProjectiveSpace n`. -/
@[fun_prop]
theorem continuous_husimiQ {n : ℕ} (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Continuous (husimiQ ρ) := by
  have hP := ComplexProjectiveSpace.continuous_pureStateMatrix n
  have htr : Continuous fun ψ ↦ (ρ * ComplexProjectiveSpace.pureStateMatrix ψ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    fun_prop
  rw [husimiQ_def]
  simpa only [Function.comp_def, RCLike.re_eq_complex_re] using Complex.continuous_re.comp htr

/-- For any positive semidefinite matrix `ρ` (in particular any density matrix),
`0 ≤ husimiQ ρ ψ` everywhere on projective Hilbert space. -/
theorem husimiQ_nonneg {n : ℕ} {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hρ : ρ.PosSemidef) (ψ : ComplexProjectiveSpace n) :
    0 ≤ husimiQ ρ ψ := by
  induction ψ using ComplexProjectiveSpace.inductionOn with
  | h v =>
    rw [husimiQ_mk]
    have hdot : inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1)))
        (ρ.toEuclideanLin (v : EuclideanSpace ℂ (Fin (n + 1)))) =
        star (WithLp.ofLp (v : EuclideanSpace ℂ (Fin (n + 1)))) ⬝ᵥ
          (ρ *ᵥ WithLp.ofLp (v : EuclideanSpace ℂ (Fin (n + 1)))) := by
      simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, RCLike.inner_apply, mul_comm]
    rw [hdot]
    exact hρ.re_dotProduct_nonneg _

/-- Expresses `tomographicOutcomeProb ρ A` via the effect operator `tomographicEffect A`:
$\mathbb{P}(\psi \in A) = \mathrm{Re}\,\mathrm{tr}(\hat{\rho}\,\hat{E}(A))$. -/
theorem tomographicOutcomeProb_eq_re_trace_mul_effect {n : ℕ}
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (A : Set (ComplexProjectiveSpace n)) :
    tomographicOutcomeProb ρ A = RCLike.re (ρ * tomographicEffect A).trace := by
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp ((traceCLM (Fin (n + 1))).comp (mulLeftCLM ρ))
  have hint := (integrable_pureStateMatrix n).integrableOn (s := A)
  have hcomm := L.integral_comp_comm hint
  simpa [L, tomographicOutcomeProb_def, tomographicEffect_def, husimiQ_apply, traceCLM,
    mulLeftCLM] using hcomm

/-- **Normalization of the Husimi probability density**: for any matrix `ρ` with `Re tr(ρ) = 1`
(in particular any density matrix), $\int_{\mathcal{PH}} Q(\psi)\,\mathrm{d}\mu_\psi = 1$. -/
theorem integral_husimiQ {n : ℕ} {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (htr : RCLike.re ρ.trace = 1) :
    ∫ ψ, husimiQ ρ ψ ∂fubiniStudyMeasure n = 1 := by
  have h := tomographicOutcomeProb_eq_re_trace_mul_effect ρ Set.univ
  rw [tomographicOutcomeProb_def, Measure.restrict_univ, tomographicEffect_univ, Matrix.mul_one,
    htr] at h
  exact h

/-- For a density matrix `ρ`, the measure with density `husimiQ ρ` against `fubiniStudyMeasure n`
is a Borel probability measure on `ComplexProjectiveSpace n`. -/
theorem isProbabilityMeasure_husimiMeasure {n : ℕ}
    {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hρ : ρ.IsDensityMatrix) :
    IsProbabilityMeasure
      ((fubiniStudyMeasure n).withDensity fun ψ ↦ ENNReal.ofReal (husimiQ ρ ψ)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (husimiQ ρ) (fubiniStudyMeasure n) :=
    (continuous_husimiQ ρ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnn : 0 ≤ᵐ[fubiniStudyMeasure n] husimiQ ρ :=
    Filter.Eventually.of_forall (husimiQ_nonneg hρ.posSemidef)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_husimiQ hρ.re_trace,
    ENNReal.ofReal_one]

/-! ### 3. Single-Shot and Iterated Tomographic Updates -/

/-- For any Hermitian matrix `ρ` (in particular any density matrix), `tomographicUpdate ρ` equals
the real-weighted projective integral $\int_{\mathcal{PH}} Q(\psi)\,|\psi\rangle\langle\psi|\,
\mathrm{d}\mu_\psi$ (`eq:1x`). -/
theorem tomographicUpdate_eq_integral_husimiQ {n : ℕ}
    {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hρ : ρ.IsHermitian) :
    tomographicUpdate ρ =
      ∫ ψ, husimiQ ρ ψ • ComplexProjectiveSpace.pureStateMatrix ψ ∂fubiniStudyMeasure n := by
  rw [tomographicUpdate_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ψ ↦ ?_)
  dsimp only
  rw [← coe_husimiQ_of_isHermitian hρ ψ]
  ext i j
  simp [Complex.real_smul]

/-- **Closed-form universal tomographic integral**: for every matrix `A`,
`tomographicUpdate A = (n + 2)⁻¹ • (A + A.trace • 1)`. -/
theorem tomographicUpdate_eq {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    tomographicUpdate A =
      ((n + 2 : ℂ)⁻¹) • (A + A.trace • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) := by
  rw [tomographicUpdate_def]
  exact integral_trace_mul_smul_pureStateMatrix_fubiniStudyMeasure n A

/-- **Single-shot tomographic update rule** (`eq:4`): for every unit-trace matrix `ρ`,
$\hat{\rho}^{(1)} = \frac{1}{N + 1}(\mathds{1} + \hat{\rho})$ ($N = n + 1$). -/
theorem tomographicUpdate_of_trace_eq_one {n : ℕ}
    {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (htr : ρ.trace = 1) :
    tomographicUpdate ρ =
      ((n + 2 : ℝ)⁻¹ : ℝ) • ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + ρ) := by
  rw [tomographicUpdate_eq, htr, one_smul, add_comm ρ 1]
  ext i j
  simp [Complex.real_smul, mul_add]

/-- Each Bloch coordinate contracts by $(N + 1)^{-1} = (n + 2)^{-1}$ under `tomographicUpdate`. -/
theorem blochCoord_tomographicUpdate {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (a : ι) :
    blochCoord T (tomographicUpdate ρ) a = blochCoord T ρ a / (n + 2 : ℝ) := by
  rw [blochCoord_apply, blochCoord_apply, tomographicUpdate_eq, Matrix.smul_mul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
    hT.trace_eq_zero a, smul_zero, add_zero, smul_eq_mul]
  have hcast : ((n + 2 : ℂ)⁻¹) = (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.re_ofReal_mul]
  ring

/-- **Bloch expansion after a single universal tomographic measurement**: for Hermitian unit-trace
`ρ`, $\hat{\rho}^{(1)} = \frac{1}{N}\mathds{1} + \frac{1}{2(N + 1)}\sum_a r_a \hat{\lambda}_a$. -/
theorem tomographicUpdate_bloch_expansion {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    tomographicUpdate ρ =
      maximallyMixedState n + (2 * (n + 2 : ℝ))⁻¹ • ∑ a : ι, blochCoord T ρ a • T a := by
  have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  have htr1 : (tomographicUpdate ρ).trace = 1 := by
    rw [tomographicUpdate_of_trace_eq_one htr, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_one, htr, Fintype.card_fin, Complex.real_smul]
    push_cast
    field_simp [hn2]
    ring
  have hherm1 : (tomographicUpdate ρ).IsHermitian := by
    rw [tomographicUpdate_of_trace_eq_one htr, Matrix.IsHermitian, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_add, Matrix.conjTranspose_one, hρ.eq, star_trivial]
  rw [densityMatrix_bloch_expansion hT hherm1 htr1]
  congr 1
  simp_rw [blochCoord_tomographicUpdate hT ρ]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  field_simp [hn2]

/-- The universal tomographic map bundled as a $\mathbb{C}$-linear superoperator. -/
def tomographicChannel (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ[ℂ] Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ where
  toFun := tomographicUpdate
  map_add' A B := by
    simp only [tomographicUpdate_eq, Matrix.trace_add, add_smul, smul_add]
    abel
  map_smul' c A := by
    simp only [tomographicUpdate_eq, Matrix.trace_smul, RingHom.id_apply, smul_add, smul_comm c,
      smul_assoc]

/-- Evaluation of `tomographicChannel` agrees with `tomographicUpdate`. -/
@[simp]
theorem tomographicChannel_apply (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    tomographicChannel n A = tomographicUpdate A := by
  rfl

/-- `tomographicChannel n` is a completely positive trace-preserving quantum channel
(`Matrix.IsQuantumChannel`). -/
theorem isQuantumChannel_tomographicChannel (n : ℕ) :
    Matrix.IsQuantumChannel (tomographicChannel n) := by
  rw [Matrix.isQuantumChannel_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.isCompletelyPositiveMap_iff]
    intro k M hM
    let Nmat : Matrix (Fin k × Fin (n + 1)) (Fin k × Fin (n + 1)) ℂ :=
      Matrix.of fun p q ↦
        if p.2 = q.2 then (M.submatrix (p.1, ·) (q.1, ·)).trace else 0
    have hsplit : Matrix.idTensorMap (Fin k) (tomographicChannel n) M =
        ((n + 2 : ℝ)⁻¹ : ℝ) • M + ((n + 2 : ℝ)⁻¹ : ℝ) • Nmat := by
      ext p q
      simp only [Matrix.idTensorMap_apply, tomographicChannel_apply, tomographicUpdate_eq,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.submatrix_apply, Nmat,
        Matrix.of_apply, Complex.real_smul, smul_eq_mul]
      push_cast
      split_ifs <;> ring
    rw [hsplit]
    have hc : 0 ≤ ((n + 2 : ℝ)⁻¹ : ℝ) := by positivity
    have hM_smul : (((n + 2 : ℝ)⁻¹ : ℝ) • M).PosSemidef := hM.smul hc
    have hN_psd : Nmat.PosSemidef := by
      have hN_herm : Nmat.IsHermitian := by
        ext ⟨r, m⟩ ⟨s, m'⟩
        simp only [Nmat, Matrix.conjTranspose_apply, Matrix.of_apply]
        by_cases hmm : m' = m
        · subst hmm
          simp only [↓reduceIte, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, star_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simpa using congrFun (congrFun hM.isHermitian.eq (r, l)) (s, l)
        · have hmm' : m ≠ m' := fun h ↦ hmm h.symm
          simp [hmm, hmm']
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hN_herm fun w ↦ ?_
      let u : Fin (n + 1) → Fin (n + 1) → Fin k × Fin (n + 1) → ℂ :=
        fun m l p ↦ if p.2 = l then w (p.1, m) else 0
      have hquad : star w ⬝ᵥ (Nmat *ᵥ w) =
          ∑ m : Fin (n + 1), ∑ l : Fin (n + 1), star (u m l) ⬝ᵥ (M *ᵥ u m l) := by
        simp only [dotProduct, Matrix.mulVec, Nmat, Matrix.of_apply, Matrix.trace,
          Matrix.diag_apply, Matrix.submatrix_apply, u, Pi.star_apply]
        have hlhs : (∑ p : Fin k × Fin (n + 1),
            star (w p) * ∑ q : Fin k × Fin (n + 1),
              (if p.2 = q.2 then ∑ l : Fin (n + 1), M (p.1, l) (q.1, l) else 0) * w q) =
            ∑ m : Fin (n + 1), ∑ l : Fin (n + 1), ∑ r : Fin k, ∑ s : Fin k,
              star (w (r, m)) * (M (r, l) (s, l) * w (s, m)) := by
          simp_rw [Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hcollapse : ∀ r : Fin k,
              (∑ s : Fin k, ∑ m' : Fin (n + 1),
                (if m = m' then ∑ l : Fin (n + 1), M (r, l) (s, l) else 0) * w (s, m')) =
              ∑ l : Fin (n + 1), ∑ s : Fin k, M (r, l) (s, l) * w (s, m) := by
            intro r
            have h1 : ∀ s : Fin k,
                (∑ m' : Fin (n + 1),
                  (if m = m' then ∑ l : Fin (n + 1), M (r, l) (s, l) else 0) * w (s, m')) =
                ∑ l : Fin (n + 1), M (r, l) (s, l) * w (s, m) := by
              intro s
              rw [Finset.sum_eq_single m]
              · simp [Finset.sum_mul]
              · intro m' _ hm'
                simp [Ne.symm hm']
              · intro hm
                exact absurd (Finset.mem_univ m) hm
            simp_rw [h1]
            exact Finset.sum_comm
          simp_rw [hcollapse, Finset.mul_sum]
          exact Finset.sum_comm
        have hrhs : (∑ m : Fin (n + 1), ∑ l : Fin (n + 1),
            ∑ p : Fin k × Fin (n + 1),
              star (if p.2 = l then w (p.1, m) else 0) *
                ∑ q : Fin k × Fin (n + 1),
                  M p q * (if q.2 = l then w (q.1, m) else 0)) =
            ∑ m : Fin (n + 1), ∑ l : Fin (n + 1), ∑ r : Fin k, ∑ s : Fin k,
              star (w (r, m)) * (M (r, l) (s, l) * w (s, m)) := by
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          simp_rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_eq_single l]
          · simp only [↓reduceIte]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            congr 1
            rw [Finset.sum_eq_single l]
            · simp
            · intro l' _ hl'
              simp [hl']
            · intro hl
              exact absurd (Finset.mem_univ l) hl
          · intro l' _ hl'
            simp [hl']
          · intro hl
            exact absurd (Finset.mem_univ l) hl
        rw [hlhs, hrhs]
      rw [hquad]
      exact Finset.sum_nonneg fun m _ ↦
        Finset.sum_nonneg fun l _ ↦ hM.dotProduct_mulVec_nonneg (u m l)
    exact hM_smul.add (hN_psd.smul hc)
  · intro X
    rw [tomographicChannel_apply, tomographicUpdate_eq, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
    have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    push_cast
    field_simp [hn2]
    ring

/-- `tomographicUpdate` maps density matrices to density matrices. -/
theorem IsDensityMatrix.tomographicUpdate {n : ℕ}
    {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hρ : ρ.IsDensityMatrix) :
    (Papers.arxiv_2511_07369.tomographicUpdate ρ).IsDensityMatrix :=
  (isQuantumChannel_tomographicChannel n).isDensityMatrix hρ

/-- **Iterated universal tomographic state formula** (`eq:5`, first equality): for any unit-trace
matrix `ρ` and any `k : ℕ`,
$\hat{\rho}^{(k)} = \bigl(1 - (N + 1)^{-k}\bigr)\frac{\mathds{1}}{N} + (N + 1)^{-k}\hat{\rho}$. -/
theorem tomographicIter_of_trace_eq_one {n : ℕ} (k : ℕ)
    {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (htr : ρ.trace = 1) :
    tomographicIter n k ρ =
      (1 - (((n + 2 : ℝ) ^ k)⁻¹)) • maximallyMixedState n + (((n + 2 : ℝ) ^ k)⁻¹) • ρ := by
  induction k with
  | zero =>
    simp [tomographicIter_zero]
  | succ k ih =>
    rw [tomographicIter_succ_apply, ih]
    have htrk :
        (((1 - (((n + 2 : ℝ) ^ k)⁻¹)) • maximallyMixedState n +
          (((n + 2 : ℝ) ^ k)⁻¹) • ρ)).trace = 1 := by
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_maximallyMixedState, htr,
        Complex.real_smul, Complex.real_smul]
      push_cast
      ring
    rw [tomographicUpdate_of_trace_eq_one htrk]
    ext i j
    simp only [maximallyMixedState_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Complex.real_smul]
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    push_cast
    rw [pow_succ]
    field_simp [hn1, hn2]
    ring

/-- **Iterated universal tomographic Bloch expansion** (`eq:5`, second equality): for Hermitian
unit-trace `ρ`, $\hat{\rho}^{(k)} = \frac{1}{N}\mathds{1} +
\frac{1}{2}\sum_a \frac{r_a}{(N + 1)^k}\hat{\lambda}_a$. -/
theorem tomographicIter_bloch_expansion {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (k : ℕ) {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    tomographicIter n k ρ =
      maximallyMixedState n +
        (2⁻¹ : ℝ) • ∑ a : ι, (blochCoord T ρ a / ((n + 2 : ℝ) ^ k)) • T a := by
  rw [tomographicIter_of_trace_eq_one k htr]
  have hexp := densityMatrix_bloch_expansion hT hρ htr
  conv_lhs => rw [hexp]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul]
  push_cast
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hsum : (∑ x : ι, (((n : ℂ) + 2) ^ k)⁻¹ * (2⁻¹ * (↑(blochCoord T ρ x) * T x i j))) =
      ∑ x : ι, 2⁻¹ * (↑(blochCoord T ρ x) / (((n : ℂ) + 2) ^ k) * T x i j) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- Every iterate `tomographicIter n k ρ` of a density matrix `ρ` is a density matrix. -/
theorem IsDensityMatrix.tomographicIter {n : ℕ} (k : ℕ)
    {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hρ : ρ.IsDensityMatrix) :
    (Papers.arxiv_2511_07369.tomographicIter n k ρ).IsDensityMatrix := by
  induction k with
  | zero =>
    rw [tomographicIter_zero]
    exact hρ
  | succ k ih =>
    rw [tomographicIter_succ_apply]
    exact IsDensityMatrix.tomographicUpdate ih

/-- **Asymptotic convergence to complete ignorance**: for any unit-trace state `ρ`,
$\hat{\rho}^{(k)} \to \frac{1}{N}\mathds{1}$ as $k \to \infty$. -/
theorem tendsto_tomographicIter {n : ℕ}
    {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (htr : ρ.trace = 1) :
    Tendsto (fun k : ℕ ↦ tomographicIter n k ρ) atTop (nhds (maximallyMixedState n)) := by
  simp_rw [fun k ↦ tomographicIter_of_trace_eq_one k htr]
  have hpow : Tendsto (fun k : ℕ ↦ (((n + 2 : ℝ) ^ k)⁻¹)) atTop (nhds 0) := by
    simp_rw [← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith))
  have h1 : Tendsto (fun k : ℕ ↦ (1 - (((n + 2 : ℝ) ^ k)⁻¹)) • maximallyMixedState n)
      atTop (nhds (((1 : ℝ) - 0) • maximallyMixedState n)) :=
    (tendsto_const_nhds.sub hpow).smul tendsto_const_nhds
  have h2 : Tendsto (fun k : ℕ ↦ (((n + 2 : ℝ) ^ k)⁻¹) • ρ) atTop (nhds ((0 : ℝ) • ρ)) :=
    hpow.smul tendsto_const_nhds
  simpa using h1.add h2

/-- **Unique fixed point**: among unit-trace matrices, `maximallyMixedState n` is the unique fixed
point of `tomographicUpdate`. -/
theorem tomographicUpdate_eq_self_iff {n : ℕ}
    {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (htr : ρ.trace = 1) :
    tomographicUpdate ρ = ρ ↔ ρ = maximallyMixedState n := by
  rw [tomographicUpdate_of_trace_eq_one htr]
  constructor
  · intro h
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [maximallyMixedState_def, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Complex.real_smul] at hij ⊢
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    push_cast at hij ⊢
    have hmul : (((n : ℂ) + 2) * ρ i j) = (if i = j then 1 else 0) + ρ i j := by
      calc ((n : ℂ) + 2) * ρ i j
          = ((n : ℂ) + 2) * ((((n : ℂ) + 2)⁻¹) * ((if i = j then 1 else 0) + ρ i j)) := by
            rw [hij]
        _ = (if i = j then 1 else 0) + ρ i j := mul_inv_cancel_left₀ hn2 _
    have hsub : ((n : ℂ) + 1) * ρ i j = (if i = j then 1 else 0) := by
      linear_combination hmul
    rw [← hsub, inv_mul_cancel_left₀ hn1]
  · rintro rfl
    ext i j
    simp only [maximallyMixedState_def, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Complex.real_smul]
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    push_cast
    split_ifs
    · field_simp [hn1, hn2]
      ring
    · ring

/-! ### 4. Stratonovich–Weyl Kernel, Quasiprobability Shift, and Discrete Threshold -/

/-- Basis-independent representation of the Stratonovich–Weyl kernel (`eq:6`): for any
$\mathfrak{su}(N)$ generator family `T`,
$\hat{w}^{(\sigma)}(\psi) = \frac{\mathds{1}}{N} + (N + 1)^{\frac{1 + \sigma}{2}}
\bigl(|\psi\rangle\langle\psi| - \frac{\mathds{1}}{N}\bigr)$. -/
theorem swKernel_eq_pureStateMatrix_sub {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (σ : ℝ) (ψ : ComplexProjectiveSpace n) :
    swKernel T σ ψ =
      maximallyMixedState n +
        ((n + 2 : ℝ) ^ ((1 + σ) / 2)) •
          (ComplexProjectiveSpace.pureStateMatrix ψ - maximallyMixedState n) := by
  have hexp := IsDensityMatrix.bloch_expansion hT
    (ComplexProjectiveSpace.isDensityMatrix_pureStateMatrix ψ)
  have hbloch : ∀ a : ι,
      blochCoord T (ComplexProjectiveSpace.pureStateMatrix ψ) a = husimiQ (T a) ψ := by
    intro a
    rw [blochCoord_apply, husimiQ_apply, Matrix.trace_mul_comm]
    rfl
  simp_rw [hbloch] at hexp
  have hsub : (2⁻¹ : ℝ) • ∑ a : ι, husimiQ (T a) ψ • T a =
      ComplexProjectiveSpace.pureStateMatrix ψ - maximallyMixedState n :=
    eq_sub_of_add_eq' hexp.symm
  rw [swKernel_def, mul_comm (2⁻¹ : ℝ), ← smul_smul, hsub]

/-- Every Stratonovich–Weyl kernel `swKernel T σ ψ` is Hermitian. -/
theorem isHermitian_swKernel {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (σ : ℝ) (ψ : ComplexProjectiveSpace n) :
    (swKernel T σ ψ).IsHermitian := by
  rw [swKernel_eq_pureStateMatrix_sub hT]
  refine (isHermitian_maximallyMixedState n).add ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sub,
    (ComplexProjectiveSpace.isHermitian_pureStateMatrix ψ).eq,
    (isHermitian_maximallyMixedState n).eq]

/-- Every Stratonovich–Weyl kernel `swKernel T σ ψ` has unit trace:
$\mathrm{tr}[\hat{w}^{(\sigma)}(\psi)] = 1$. -/
@[simp]
theorem trace_swKernel {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (σ : ℝ) (ψ : ComplexProjectiveSpace n) :
    (swKernel T σ ψ).trace = 1 := by
  rw [swKernel_eq_pureStateMatrix_sub hT, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
    trace_maximallyMixedState, ComplexProjectiveSpace.trace_pureStateMatrix, sub_self, smul_zero,
    add_zero]

/-- At order `σ = -1`, `swKernel T (-1) ψ` reduces to the pure-state projector
`pureStateMatrix ψ`. -/
@[simp]
theorem swKernel_neg_one {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (ψ : ComplexProjectiveSpace n) :
    swKernel T (-1) ψ = ComplexProjectiveSpace.pureStateMatrix ψ := by
  rw [swKernel_eq_pureStateMatrix_sub hT]
  norm_num

/-- **Stratonovich–Weyl resolution of the identity**:
$\int_{\mathcal{PH}} \hat{w}^{(\sigma)}(\psi)\,\mathrm{d}\mu_\psi = \mathds{1}$. -/
theorem integral_swKernel {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (σ : ℝ) :
    ∫ ψ, swKernel T σ ψ ∂fubiniStudyMeasure n = 1 := by
  simp_rw [swKernel_eq_pureStateMatrix_sub hT]
  have hintP := integrable_pureStateMatrix n
  have hintM : Integrable (fun _ : ComplexProjectiveSpace n ↦ maximallyMixedState n)
      (fubiniStudyMeasure n) := integrable_const _
  have hintS : Integrable
      (fun ψ : ComplexProjectiveSpace n ↦
        ((n + 2 : ℝ) ^ ((1 + σ) / 2)) •
          (ComplexProjectiveSpace.pureStateMatrix ψ - maximallyMixedState n))
      (fubiniStudyMeasure n) :=
    (hintP.sub hintM).smul ((n + 2 : ℝ) ^ ((1 + σ) / 2))
  rw [integral_add hintM hintS, integral_const, integral_smul,
    integral_sub hintP hintM, integral_pureStateMatrix_fubiniStudyMeasure, integral_const]
  have hm : (fubiniStudyMeasure n).real Set.univ = (n + 1 : ℝ) := by
    rw [Measure.real, fubiniStudyMeasure_univ, ENNReal.toReal_natCast]
    push_cast
    rfl
  rw [hm]
  have h1 : (n + 1 : ℝ) • maximallyMixedState n = 1 := by
    rw [maximallyMixedState_def, smul_smul]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [mul_inv_cancel₀ hn1, one_smul]
  rw [h1, sub_self, smul_zero, add_zero]

/-- **Normalization of the Stratonovich–Weyl quasiprobability distribution**: when
`Re tr(ρ) = 1`, $\int_{\mathcal{PH}} W_0^{(\sigma)}(\psi)\,\mathrm{d}\mu_\psi = 1$. -/
theorem integral_swQuasiprobability {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (σ : ℝ) {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (htr : RCLike.re ρ.trace = 1) :
    ∫ ψ, swQuasiprobability T σ ρ ψ ∂fubiniStudyMeasure n = 1 := by
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp ((traceCLM (Fin (n + 1))).comp (mulLeftCLM ρ))
  have hcont : Continuous fun ψ ↦ swKernel T σ ψ := by
    simp_rw [swKernel_eq_pureStateMatrix_sub hT]
    have hM : Continuous fun _ : ComplexProjectiveSpace n ↦ maximallyMixedState n :=
      continuous_const
    have hsub : Continuous fun ψ : ComplexProjectiveSpace n ↦
        ComplexProjectiveSpace.pureStateMatrix ψ - maximallyMixedState n :=
      (ComplexProjectiveSpace.continuous_pureStateMatrix n).sub hM
    exact hM.add (hsub.const_smul ((n + 2 : ℝ) ^ ((1 + σ) / 2)))
  have hint : Integrable (swKernel T σ) (fubiniStudyMeasure n) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomm := L.integral_comp_comm hint
  simp_rw [swQuasiprobability_apply, RCLike.re_eq_complex_re]
  change ∫ ψ, L (swKernel T σ ψ) ∂fubiniStudyMeasure n = 1
  rw [hcomm, integral_swKernel hT σ]
  simpa [L, traceCLM, mulLeftCLM, RCLike.re_eq_complex_re] using htr

/-- At order `σ = -1`, $W_0^{(-1)}(\psi) = Q(\psi)$ is the Husimi distribution. -/
theorem swQuasiprobability_neg_one {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (ψ : ComplexProjectiveSpace n) :
    swQuasiprobability T (-1) ρ ψ = husimiQ ρ ψ := by
  rw [swQuasiprobability_apply, swKernel_neg_one hT, husimiQ_apply]

/-- **Generator trace against the Stratonovich–Weyl kernel**:
$\mathrm{tr}\bigl(\hat{\lambda}_a\,\hat{w}^{(\sigma)}(\psi)\bigr) =
(N + 1)^{\frac{\sigma + 1}{2}}\,\langle\psi|\hat{\lambda}_a|\psi\rangle$. -/
theorem trace_generator_mul_swKernel {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (σ : ℝ) (ψ : ComplexProjectiveSpace n) (a : ι) :
    (T a * swKernel T σ ψ).trace =
      ((((n + 2 : ℝ) ^ ((σ + 1) / 2)) * husimiQ (T a) ψ : ℝ) : ℂ) := by
  classical
  rw [swKernel_def, Matrix.mul_add, Matrix.trace_add]
  have h1 : (T a * maximallyMixedState n).trace = 0 := by
    simp [maximallyMixedState_def, hT.trace_eq_zero a]
  rw [h1, zero_add, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum]
  have hsum : (∑ b : ι, (T a * (husimiQ (T b) ψ • T b)).trace) =
      2 * (husimiQ (T a) ψ : ℂ) := by
    rw [Finset.sum_eq_single a]
    · rw [Matrix.mul_smul, Matrix.trace_smul, hT.trace_mul_self a, Complex.real_smul]
      ring
    · intro b _ hba
      rw [Matrix.mul_smul, Matrix.trace_smul, hT.trace_mul_of_ne (Ne.symm hba), smul_zero]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [hsum, Complex.real_smul, add_comm 1 σ]
  push_cast
  ring

/-- **Bloch expansion of the initial quasiprobability distribution** (`eq:22`): for Hermitian
unit-trace `ρ`,
$W_0^{(\sigma)}(\psi) = \frac{1}{N} + \frac{1}{2}(N + 1)^{\frac{\sigma + 1}{2}}
\sum_a r_a\,\langle\psi|\hat{\lambda}_a|\psi\rangle$. -/
theorem swQuasiprobability_bloch_expansion {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (σ : ℝ) {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) (ψ : ComplexProjectiveSpace n) :
    swQuasiprobability T σ ρ ψ =
      (n + 1 : ℝ)⁻¹ +
        (2⁻¹ : ℝ) * ((n + 2 : ℝ) ^ ((σ + 1) / 2)) *
          ∑ a : ι, blochCoord T ρ a * husimiQ (T a) ψ := by
  classical
  have hexp := densityMatrix_bloch_expansion hT hρ htr
  rw [swQuasiprobability_apply]
  conv_lhs => rw [hexp]
  rw [Matrix.add_mul, Matrix.trace_add]
  have h1 : (maximallyMixedState n * swKernel T σ ψ).trace = (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [maximallyMixedState_def, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      trace_swKernel hT σ ψ, Complex.real_smul, mul_one]
  have h2 : (((2⁻¹ : ℝ) • ∑ a : ι, blochCoord T ρ a • T a) * swKernel T σ ψ).trace =
      (((2⁻¹ : ℝ) * ((n + 2 : ℝ) ^ ((σ + 1) / 2)) *
        ∑ a : ι, blochCoord T ρ a * husimiQ (T a) ψ : ℝ) : ℂ) := by
    rw [Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum]
    simp_rw [Matrix.smul_mul, Matrix.trace_smul, trace_generator_mul_swKernel hT σ ψ,
      Complex.real_smul]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [h1, h2, RCLike.re_eq_complex_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]

/-- **Bloch expansion after one universal tomographic measurement** (`eq:10`):
$W_1^{(\sigma)}(\psi) = \frac{1}{N} + \frac{1}{2}(N + 1)^{\frac{\sigma - 1}{2}}
\sum_a \langle\psi|\hat{\lambda}_a|\psi\rangle\,r_a$. -/
theorem swDiscreteIter_one_bloch {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (σ : ℝ) {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) (ψ : ComplexProjectiveSpace n) :
    swDiscreteIter T σ 1 ρ ψ =
      (n + 1 : ℝ)⁻¹ +
        (2⁻¹ : ℝ) * ((n + 2 : ℝ) ^ ((σ - 1) / 2)) *
          ∑ a : ι, husimiQ (T a) ψ * blochCoord T ρ a := by
  have htr1 : (tomographicUpdate ρ).trace = 1 := by
    rw [tomographicUpdate_of_trace_eq_one htr, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_one, htr, Fintype.card_fin, Complex.real_smul]
    have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    push_cast
    field_simp [hn2]
    ring
  have hherm1 : (tomographicUpdate ρ).IsHermitian := by
    rw [tomographicUpdate_of_trace_eq_one htr, Matrix.IsHermitian, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_add, Matrix.conjTranspose_one, hρ.eq, star_trivial]
  rw [swDiscreteIter_def, tomographicIter_one, swQuasiprobability_bloch_expansion hT σ hherm1 htr1]
  congr 1
  simp_rw [blochCoord_tomographicUpdate hT ρ]
  have hrpow : ((n + 2 : ℝ) ^ ((σ - 1) / 2)) =
      ((n + 2 : ℝ) ^ ((σ + 1) / 2)) / (n + 2 : ℝ) := by
    have hpos : (0 : ℝ) < n + 2 := by positivity
    rw [← Real.rpow_sub_one hpos.ne']
    congr 1
    ring
  rw [hrpow, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- **Affine quasiprobability update rule** (`eq:W_affine_update`): for unit-trace `ρ`,
$W_1^{(\sigma)}(\psi) = \frac{1}{N + 1}\bigl(W_0^{(\sigma)}(\psi) + 1\bigr)$. -/
theorem swDiscreteIter_one_affine {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (σ : ℝ) {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (htr : ρ.trace = 1)
    (ψ : ComplexProjectiveSpace n) :
    swDiscreteIter T σ 1 ρ ψ =
      ((n + 2 : ℝ)⁻¹) * (swQuasiprobability T σ ρ ψ + 1) := by
  rw [swDiscreteIter_def, tomographicIter_one, swQuasiprobability_apply,
    tomographicUpdate_of_trace_eq_one htr, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_add, trace_swKernel hT σ ψ, Complex.real_smul,
    RCLike.re_eq_complex_re, Complex.re_ofReal_mul, Complex.add_re, Complex.one_re,
    ← RCLike.re_eq_complex_re, ← swQuasiprobability_apply, add_comm 1]

/-- **Single-step order-parameter shift**: each nonselective universal tomographic measurement
shifts the Stratonovich–Weyl ordering parameter by $-2$, i.e.
$W_1^{(\sigma)}(\psi) = W_0^{(\sigma - 2)}(\psi)$. -/
theorem swDiscreteIter_one_eq_shift {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (σ : ℝ) {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) (ψ : ComplexProjectiveSpace n) :
    swDiscreteIter T σ 1 ρ ψ = swQuasiprobability T (σ - 2) ρ ψ := by
  rw [swDiscreteIter_one_bloch hT σ hρ htr ψ,
    swQuasiprobability_bloch_expansion hT (σ - 2) hρ htr ψ]
  have hexp : (σ - 2 + 1) / 2 = (σ - 1) / 2 := by ring
  rw [hexp]
  congr 2
  refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- **$k$-step order-parameter shift** (`eq:14`): after $k$ universal tomographic measurements,
$W_k^{(\sigma)}(\psi) = W_0^{(\sigma - 2k)}(\psi)$. -/
theorem swDiscreteIter_eq_shift {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (σ : ℝ) (k : ℕ) {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) (ψ : ComplexProjectiveSpace n) :
    swDiscreteIter T σ k ρ ψ = swQuasiprobability T (σ - 2 * (k : ℝ)) ρ ψ := by
  induction k generalizing σ ρ with
  | zero =>
    simp [swDiscreteIter_def, tomographicIter_zero]
  | succ k ih =>
    have hcomm : tomographicIter n (k + 1) ρ = tomographicIter n k (tomographicUpdate ρ) := by
      rw [tomographicIter_def, tomographicIter_def]
      exact Function.iterate_succ_apply _ k ρ
    have htr1 : (tomographicUpdate ρ).trace = 1 := by
      rw [tomographicUpdate_of_trace_eq_one htr, Matrix.trace_smul, Matrix.trace_add,
        Matrix.trace_one, htr, Fintype.card_fin, Complex.real_smul]
      have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
      push_cast
      field_simp [hn2]
      ring
    have hherm1 : (tomographicUpdate ρ).IsHermitian := by
      rw [tomographicUpdate_of_trace_eq_one htr, Matrix.IsHermitian, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_add, Matrix.conjTranspose_one, hρ.eq, star_trivial]
    rw [swDiscreteIter_def, hcomm, ← swDiscreteIter_def, ih σ hherm1 htr1,
      ← tomographicIter_one, ← swDiscreteIter_def,
      swDiscreteIter_one_eq_shift hT (σ - 2 * (k : ℝ)) hρ htr ψ]
    have hshift : σ - 2 * (k : ℝ) - 2 = σ - 2 * ((k + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hshift]

/-- Integer coercion of `discreteClassicalityThreshold` matches
$k^*(\sigma) = \max\bigl\{0, \lceil\frac{\sigma + 1}{2}\rceil\bigr\}$ (`eq:nstar`). -/
theorem coe_discreteClassicalityThreshold (σ : ℝ) :
    (discreteClassicalityThreshold σ : ℤ) = max 0 ⌈(σ + 1) / 2⌉ := by
  rw [discreteClassicalityThreshold_def, Int.toNat_eq_max, max_comm]

/-- Exact characterization of `discreteClassicalityThreshold σ ≤ k` in terms of the shifted order
`σ - 2 * k ≤ -1`. -/
theorem discreteClassicalityThreshold_le_iff (σ : ℝ) (k : ℕ) :
    discreteClassicalityThreshold σ ≤ k ↔ σ - 2 * (k : ℝ) ≤ -1 := by
  rw [← Int.ofNat_le, coe_discreteClassicalityThreshold, max_le_iff]
  simp only [Nat.cast_nonneg, true_and, Int.ceil_le]
  constructor <;> intro h <;> push_cast at h ⊢ <;> linarith

/-- Direct relation between $W_0^{(\alpha)}(\psi)$ and $Q(\psi)$ (`eq:31`): for unit-trace `ρ`,
$W_0^{(\alpha)}(\psi) = \frac{1}{N} +
(N + 1)^{\frac{\alpha + 1}{2}}\bigl(Q(\psi) - \frac{1}{N}\bigr)$. -/
theorem swQuasiprobability_eq_husimiQ {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (α : ℝ) {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (htr : RCLike.re ρ.trace = 1)
    (ψ : ComplexProjectiveSpace n) :
    swQuasiprobability T α ρ ψ =
      (n + 1 : ℝ)⁻¹ + ((n + 2 : ℝ) ^ ((α + 1) / 2)) * (husimiQ ρ ψ - (n + 1 : ℝ)⁻¹) := by
  rw [swQuasiprobability_apply, swKernel_eq_pureStateMatrix_sub hT, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub]
  have hm : RCLike.re (ρ * maximallyMixedState n).trace = (n + 1 : ℝ)⁻¹ := by
    rw [maximallyMixedState_def, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      Complex.real_smul, RCLike.re_eq_complex_re, Complex.re_ofReal_mul,
      ← RCLike.re_eq_complex_re, htr, mul_one]
  change RCLike.re ((ρ * maximallyMixedState n).trace +
      ((((n + 2 : ℝ) ^ ((1 + α) / 2) : ℝ) : ℂ) *
        ((ρ * ComplexProjectiveSpace.pureStateMatrix ψ).trace -
          (ρ * maximallyMixedState n).trace))) = _
  rw [map_add, hm, RCLike.re_eq_complex_re, Complex.re_ofReal_mul,
    ← RCLike.re_eq_complex_re, map_sub, hm, ← husimiQ_apply, add_comm 1 α]

/-- Every quasiprobability distribution of order `α ≤ -1` is nonnegative on all density matrices. -/
theorem swQuasiprobability_nonneg_of_le_neg_one {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    {α : ℝ} (hα : α ≤ -1) {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hρ : ρ.IsDensityMatrix) (ψ : ComplexProjectiveSpace n) :
    0 ≤ swQuasiprobability T α ρ ψ := by
  rw [swQuasiprobability_eq_husimiQ hT α hρ.re_trace ψ]
  have hQ : 0 ≤ husimiQ ρ ψ := husimiQ_nonneg hρ.posSemidef ψ
  have hrpow_pos : 0 < (n + 2 : ℝ) ^ ((α + 1) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hrpow_le_one : (n + 2 : ℝ) ^ ((α + 1) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
  nlinarith

/-- **Discrete positivity guarantee** (`eq:nstar`): for every Hilbert-space dimension $N = n + 1$,
whenever $k \ge k^*(\sigma)$, $W_k^{(\sigma)}(\psi) \ge 0$ holds for every density matrix `ρ` and
every pure state ray `ψ`. -/
theorem swDiscreteIter_nonneg_of_ge_threshold {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (σ : ℝ) {k : ℕ} (hk : discreteClassicalityThreshold σ ≤ k)
    {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hρ : ρ.IsDensityMatrix)
    (ψ : ComplexProjectiveSpace n) :
    0 ≤ swDiscreteIter T σ k ρ ψ := by
  rw [swDiscreteIter_eq_shift hT σ k hρ.isHermitian hρ.trace ψ]
  exact swQuasiprobability_nonneg_of_le_neg_one hT
    ((discreteClassicalityThreshold_le_iff σ k).mp hk) hρ ψ

/-- **Sharpness and minimality of $k^*(\sigma)$** (`eq:nstar`): in every nontrivial dimension
$N = n + 1 \ge 2$ (`0 < n`), $W_k^{(\sigma)}(\psi) \ge 0$ holds for all density matrices `ρ` and
all `ψ` if and only if $k \ge k^*(\sigma)$, a threshold independent of $N$. -/
theorem forall_swDiscreteIter_nonneg_iff {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (σ : ℝ) (k : ℕ) :
    (∀ ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, ρ.IsDensityMatrix →
      ∀ ψ : ComplexProjectiveSpace n, 0 ≤ swDiscreteIter T σ k ρ ψ) ↔
      discreteClassicalityThreshold σ ≤ k := by
  refine ⟨fun hall ↦ ?_, fun hk ρ hρ ψ ↦ swDiscreteIter_nonneg_of_ge_threshold hT σ hk hρ ψ⟩
  rw [discreteClassicalityThreshold_le_iff]
  by_contra hgt
  push Not at hgt
  let ϕ : ComplexProjectiveSpace n := ComplexProjectiveSpace.basePoint n
  obtain ⟨ψ, hψ⟩ := (ComplexProjectiveSpace.exists_isOrthogonal_iff ϕ).mpr hn
  have hρ : (ComplexProjectiveSpace.pureStateMatrix ϕ).IsDensityMatrix :=
    ComplexProjectiveSpace.isDensityMatrix_pureStateMatrix ϕ
  have hQ0 : husimiQ (ComplexProjectiveSpace.pureStateMatrix ϕ) ψ = 0 := by
    rw [husimiQ_apply]
    exact ComplexProjectiveSpace.re_trace_pureStateMatrix_mul_eq_zero_iff.mpr hψ
  have hval := hall (ComplexProjectiveSpace.pureStateMatrix ϕ) hρ ψ
  rw [swDiscreteIter_eq_shift hT σ k hρ.isHermitian hρ.trace ψ,
    swQuasiprobability_eq_husimiQ hT (σ - 2 * (k : ℝ)) hρ.re_trace ψ, hQ0, zero_sub,
    mul_neg] at hval
  have hrpow_gt : 1 < (n + 2 : ℝ) ^ ((σ - 2 * (k : ℝ) + 1) / 2) :=
    Real.one_lt_rpow (by linarith) (by linarith)
  have hn_inv_pos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
  nlinarith

end Papers.arxiv_2511_07369

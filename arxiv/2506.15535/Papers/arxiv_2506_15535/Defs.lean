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

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for Constant-Stepsize SGD Linear Regression with Weight Averaging

Core definitions, spectral decompositions, diagonal covariance transition operators, bias-variance
recurrences, and eigenvalue-band threshold indices for constant-stepsize stochastic gradient
descent (SGD) with tail iterate averaging in Gaussian linear regression.

## Main declarations

- **Population risk & spectral decomposition**: `mseRisk`, `mseRisk_eq_half_integral`,
  `mseRisk_eq_half_trace_add`, `eigvalsH`, `eigenbasisMatrix`, `eigvalsH_antitone`,
  `eigvalsH_nonneg`, `spectral_decomp_H`, `rotatedCov`, `diagVec`,
  `mseRisk_trace_eq_half_dotProduct_add`.
- **Admissible stepsizes & diagonal transition matrices**: `IsAdmissibleStepsize`,
  `isAdmissibleStepsize_iff`, `isAdmissibleStepsize_of_le_inv`, `sgdDiagMatrix1`,
  `sgdDiagMatrixBatch`, `sgdSurrogateMatrix`, `decayDiagMatrix`.
- **Diagonal iterates, tail averaging & spectral thresholds**: `diagIterate`, `biasIterate`,
  `varianceIterate`, `biasSum`, `biasWeightedSum`, `biasCoeff`, `tailAverage`, `tailRiskProfile`,
  `biasRiskContrib`, `varianceRiskContrib`, `kStar`, `kDagger`, `lt_kStar_iff`, `kStar_le_iff`,
  `lt_kDagger_iff`, `kDagger_le_iff`.

## Source correspondence

- `arxiv.tex` (`arXiv:2506.15535v1`), Section 1 (problem setup,
  mean squared error risk $L(\mathbf{w})$, eigendecomposition $\mathbf{H} = \mathbf{Q}
  \mathbf{\Lambda} \mathbf{Q}^\top$), Section 2 (`\label{sec:prel_thy}`, rotated covariance
  $\mathbf{M}_t$, diagonal vector $\mathbf{m}_t$, and transition matrices), and Section 3
  (`\label{sec:tail_avg}`, bias-variance split, tail-averaged risk functional, and spectral
  cutoffs $k^\star$, $k^\dagger$).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Matrix ProbabilityTheory WithLp
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2506_15535

/-! ### 1. Population Mean Squared Error Risk -/

section PopulationRisk

/-- Population mean squared error risk
$L(\mathbf{w}) = \frac{1}{2}\mathbb{E}[(\langle \mathbf{w}, \mathbf{x} \rangle - y)^2]
= \frac{1}{2}((\mathbf{w} - \mathbf{w}^\star)^\top \mathbf{H} (\mathbf{w} - \mathbf{w}^\star) +
\sigma^2)$ for linear regression with input covariance $\mathbf{H}$ and noise variance
$\sigma^2$. -/
def mseRisk {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (σSq : ℝ)
    (wStar w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * (((w - wStar).ofLp ⬝ᵥ (H *ᵥ (w - wStar).ofLp)) + σSq)

theorem mseRisk_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (σSq : ℝ)
    (wStar w : EuclideanSpace ℝ (Fin d)) :
    mseRisk H σSq wStar w =
      (1 / 2 : ℝ) * (((w - wStar).ofLp ⬝ᵥ (H *ᵥ (w - wStar).ofLp)) + σSq) := rfl

@[simp]
theorem mseRisk_self {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (σSq : ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) :
    mseRisk H σSq wStar wStar = (1 / 2 : ℝ) * σSq := by
  simp [mseRisk_def]

theorem mseRisk_nonneg {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {σSq : ℝ} (hσ : 0 ≤ σSq) (wStar w : EuclideanSpace ℝ (Fin d)) :
    0 ≤ mseRisk H σSq wStar w := by
  rw [mseRisk_def]
  have hquad : 0 ≤ (w - wStar).ofLp ⬝ᵥ (H *ᵥ (w - wStar).ofLp) := by
    simpa [star_trivial] using hH.dotProduct_mulVec_nonneg (w - wStar).ofLp
  linarith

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

/-- Under independent Gaussian inputs $\mathbf{x} \sim \mathcal{N}(0, \mathbf{H})$ and additive
noise $\varepsilon \sim \mathcal{N}(0, \sigma^2)$ with $y = \langle \mathbf{w}^\star, \mathbf{x}
\rangle + \varepsilon$, the population risk `mseRisk H σSq wStar w` equals
$\frac{1}{2}\mathbb{E}[(\langle \mathbf{w}, \mathbf{x} \rangle - y)^2]$. -/
theorem mseRisk_eq_half_integral {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {σSq : ℝ} (hσ : 0 ≤ σSq) (wStar w : EuclideanSpace ℝ (Fin d)) :
    mseRisk H σSq wStar w =
      (1 / 2 : ℝ) * ∫ z : EuclideanSpace ℝ (Fin d) × ℝ,
        (⟪w, z.1⟫_ℝ - (⟪wStar, z.1⟫_ℝ + z.2)) ^ 2 ∂
          ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
            (gaussianReal 0 (Real.toNNReal σSq))) := by
  let u : EuclideanSpace ℝ (Fin d) := w - wStar
  have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (⟪u, x⟫_ℝ) ^ 2)
      (multivariateGaussian 0 H) := by
    simpa [pow_two] using
      (IsGaussian.memLp_dual (multivariateGaussian 0 H) (innerSL ℝ u) 2
        (by norm_num)).integrable_sq
  have hint2 : Integrable (fun e : ℝ ↦ e ^ 2) (gaussianReal 0 (Real.toNNReal σSq)) := by
    simpa [pow_two] using
      (memLp_id_gaussianReal 2 (μ := 0) (v := Real.toNNReal σSq)).integrable_sq
  have hint_id_eps : Integrable id (gaussianReal 0 (Real.toNNReal σSq)) :=
    (memLp_id_gaussianReal 1 (μ := 0) (v := Real.toNNReal σSq)).integrable le_rfl
  have hint_cross : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      2 * ⟪u, z.1⟫_ℝ * z.2)
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) := by
    have hmul : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪u, z.1⟫_ℝ * z.2)
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
          (gaussianReal 0 (Real.toNNReal σSq))) :=
      (IsGaussian.integrable_dual (multivariateGaussian 0 H) (innerSL ℝ u)).mul_prod hint_id_eps
    exact (hmul.const_mul (2 : ℝ)).congr (ae_of_all _ fun z ↦ by ring)
  have hrewrite :
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (⟪w, z.1⟫_ℝ - (⟪wStar, z.1⟫_ℝ + z.2)) ^ 2) =
        fun z ↦ (⟪u, z.1⟫_ℝ) ^ 2 - 2 * ⟪u, z.1⟫_ℝ * z.2 + z.2 ^ 2 := by
    ext z
    have hsub : ⟪w, z.1⟫_ℝ - (⟪wStar, z.1⟫_ℝ + z.2) = ⟪u, z.1⟫_ℝ - z.2 := by
      simp [u, inner_sub_left]; ring
    rw [hsub]; ring
  have hint1_fst : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (⟪u, z.1⟫_ℝ) ^ 2)
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) :=
    hint1.comp_fst (ν := gaussianReal 0 (Real.toNNReal σSq))
  have hint2_snd : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.2 ^ 2)
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) :=
    hint2.comp_snd (μ := multivariateGaussian 0 H)
  have h_int1 := integral_add (hint1_fst.sub hint_cross) hint2_snd
  simp only [Pi.sub_apply] at h_int1
  have h_int2 := integral_sub hint1_fst hint_cross
  rw [hrewrite, h_int1, h_int2]
  have hcross : ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, 2 * ⟪u, z.1⟫_ℝ * z.2 ∂
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) = 0 := by
    have hpull : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ 2 * ⟪u, z.1⟫_ℝ * z.2) =
        fun z ↦ 2 * (⟪u, z.1⟫_ℝ * z.2) := by ext z; ring
    rw [hpull, integral_const_mul,
      integral_prod_mul (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫_ℝ) (g := fun e : ℝ ↦ e)]
    simp [integral_id_gaussianReal]
  have hfst : ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, (⟪u, z.1⟫_ℝ) ^ 2 ∂
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) =
      u.ofLp ⬝ᵥ (H *ᵥ u.ofLp) := by
    rw [integral_prod _ hint1_fst]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hsum : (fun x : EuclideanSpace ℝ (Fin d) ↦ (⟪u, x⟫_ℝ) ^ 2) =
        fun x ↦ ∑ i : Fin d, ∑ j : Fin d, (u i * u j) * (x i * x j) := by
      ext x
      simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_ij (i j : Fin d) :
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (u i * u j) * (x i * x j))
          (multivariateGaussian 0 H) :=
      ((IsGaussian.memLp_dual (μ := multivariateGaussian 0 H)
        (EuclideanSpace.proj (𝕜 := ℝ) i) 2 (by norm_num)).integrable_mul
        (IsGaussian.memLp_dual (μ := multivariateGaussian 0 H)
          (EuclideanSpace.proj (𝕜 := ℝ) j) 2 (by norm_num))).const_mul (u i * u j)
    rw [hsum, integral_sum_of_integrable Finset.univ fun i _ ↦
      integrable_sum_of_integrable Finset.univ fun j _ ↦ hint_ij i j]
    simp_rw [integral_sum_of_integrable Finset.univ fun j _ ↦ hint_ij _ j, integral_const_mul]
    have hmean_i (k : Fin d) :
        ∫ x : EuclideanSpace ℝ (Fin d), x k ∂(multivariateGaussian 0 H) = 0 := by
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm
        (IsGaussian.integrable_id (μ := multivariateGaussian 0 H))
      simpa [integral_id_multivariateGaussian] using hproj
    have hcov_ij (i j : Fin d) :
        ∫ x : EuclideanSpace ℝ (Fin d), x i * x j ∂(multivariateGaussian 0 H) = H i j := by
      have hcov :=
        covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin d))) hH i j
      rw [covariance, hmean_i i, hmean_i j] at hcov
      simpa using hcov
    simp_rw [hcov_ij]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsnd : ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, z.2 ^ 2 ∂
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 (Real.toNNReal σSq))) = σSq := by
    rw [integral_prod _ hint2_snd]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := Real.toNNReal σSq)
    rw [variance_eq_sub (memLp_id_gaussianReal 2 (μ := 0) (v := Real.toNNReal σSq))] at hv
    have hcoe : (Real.toNNReal σSq : ℝ) = σSq := Real.coe_toNNReal σSq hσ
    simpa [integral_id_gaussianReal, Pi.pow_apply, hcoe] using hv
  rw [hfst, hcross, hsnd, mseRisk_def]
  ring

/-- Averaging `mseRisk H σSq wStar (W ω)` over a square-integrable random weight vector `W`
expresses the expected risk in terms of the error second-moment matrix
$\mathbf{S} = \mathbb{E}[(\mathbf{W} - \mathbf{w}^\star)(\mathbf{W} - \mathbf{w}^\star)^\top]$. -/
theorem mseRisk_eq_half_trace_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (σSq : ℝ) (wStar : EuclideanSpace ℝ (Fin d))
    {W : Ω → EuclideanSpace ℝ (Fin d)} (hW : MemLp W 2 P) :
    ∫ ω, mseRisk H σSq wStar (W ω) ∂P =
      (1 / 2 : ℝ) * ((H * secondMomentMatrix P (fun ω ↦ W ω - wStar)).trace + σSq) := by
  let E : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ W ω - wStar
  have hE : MemLp E 2 P := hW.sub (memLp_const wStar)
  have hint_quad : Integrable (fun ω ↦ (E ω).ofLp ⬝ᵥ (H *ᵥ (E ω).ofLp)) P := by
    have hsum : (fun ω ↦ (E ω).ofLp ⬝ᵥ (H *ᵥ (E ω).ofLp)) =
        fun ω ↦ ∑ i : Fin d, ∑ j : Fin d, H i j * (E ω i * E ω j) := by
      ext ω
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hsym : H j i = H i j := hH.isHermitian.apply i j
      rw [hsym]
      ring
    rw [hsum]
    refine integrable_sum_of_integrable Finset.univ fun i _ ↦
      integrable_sum_of_integrable Finset.univ fun j _ ↦ ?_
    exact (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hE).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hE)).const_mul (H i j)
  have hrew : (fun ω ↦ mseRisk H σSq wStar (W ω)) =
      fun ω ↦ (1 / 2 : ℝ) * (((E ω).ofLp ⬝ᵥ (H *ᵥ (E ω).ofLp)) + σSq) := rfl
  rw [hrew, integral_const_mul, integral_add hint_quad (integrable_const σSq), integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have hquad_eq : ∫ ω, (E ω).ofLp ⬝ᵥ (H *ᵥ (E ω).ofLp) ∂P =
      (H * secondMomentMatrix P E).trace := by
    have hlin := integral_inner_toEuclideanLin_eq_trace_crossSecondMoment hE hE 1 H
    have hinner : (fun ω ↦ ⟪(Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ)) (E ω),
        (Matrix.toEuclideanLin H) (E ω)⟫_ℝ) =
        fun ω ↦ (E ω).ofLp ⬝ᵥ (H *ᵥ (E ω).ofLp) := by
      ext ω; simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm]
    rw [hinner] at hlin
    rw [hlin, secondMomentMatrix_eq_crossSecondMomentMatrix_self,
      Matrix.transpose_one, Matrix.one_mul]
  rw [hquad_eq]

end PopulationRisk

/-! ### 2. Spectral Decomposition of the Data Covariance Matrix -/

section SpectralDecomp

/-- Canonical permutation aligning `Fintype.equivOfCardEq` with `finCongr` on `Fin d`. -/
def permFromCardEq (d : ℕ) : Equiv.Perm (Fin d) :=
  (finCongr (Fintype.card_fin d).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))

/-- Permutation matrix associated with a permutation on `Fin d`. -/
def permMat (d : ℕ) (σ : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ if σ j = i then 1 else 0

private lemma permMat_transpose_mul (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    (permMat d σ)ᵀ * permMat d σ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : σ j ≠ σ i := fun h ↦ hij (σ.injective h.symm)
      simp [hij, hne]
  · intro k _ hk; simp [Ne.symm hk]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma permMat_mul_transpose (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    permMat d σ * (permMat d σ)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro k _ hk
    have hki : σ k ≠ i := fun h ↦ hk (by rw [← h, Equiv.symm_apply_apply])
    simp [hki]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Nonincreasingly ordered nonnegative eigenvalues $\lambda_0 \ge \lambda_1 \ge \dots \ge
\lambda_{d-1} \ge 0$ of a positive semidefinite matrix $\mathbf{H}$. -/
def eigvalsH {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) : Fin d → ℝ :=
  fun j ↦ hH.isHermitian.eigenvalues₀ (finCongr (Fintype.card_fin d).symm j)

/-- Orthogonal eigenvector matrix $\mathbf{Q}$ diagonalizing $\mathbf{H} = \mathbf{Q}
\mathbf{\Lambda} \mathbf{Q}^\top$ in sorted eigenvalue order. -/
def eigenbasisMatrix {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) :
    Matrix (Fin d) (Fin d) ℝ :=
  (hH.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
    permMat d (permFromCardEq d)

theorem eigvalsH_antitone {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) :
    Antitone (eigvalsH hH) := by
  intro i j hij
  exact hH.isHermitian.eigenvalues₀_antitone hij

private lemma eigvalsH_eq_eigenvalues_perm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) (j : Fin d) :
    eigvalsH hH j = hH.isHermitian.eigenvalues (permFromCardEq d j) := by
  unfold eigvalsH Matrix.IsHermitian.eigenvalues permFromCardEq
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]

theorem eigvalsH_nonneg {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) (j : Fin d) :
    0 ≤ eigvalsH hH j := by
  rw [eigvalsH_eq_eigenvalues_perm]
  exact hH.eigenvalues_nonneg (permFromCardEq d j)

theorem eigenbasisMatrix_transpose_mul {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) :
    (eigenbasisMatrix hH)ᵀ * eigenbasisMatrix hH = 1 := by
  rw [eigenbasisMatrix, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (hH.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ]
  have hu := Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary
  have hu' : (hH.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ *
      (hH.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  rw [hu', Matrix.one_mul, permMat_transpose_mul]

theorem eigenbasisMatrix_mul_transpose {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) :
    eigenbasisMatrix hH * (eigenbasisMatrix hH)ᵀ = 1 := by
  rw [eigenbasisMatrix, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (permMat d (permFromCardEq d)), permMat_mul_transpose, Matrix.one_mul]
  have hu := Unitary.coe_mul_star_self hH.isHermitian.eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu

/-- Spectral factorization $\mathbf{H} = \mathbf{Q} \mathbf{\Lambda} \mathbf{Q}^\top$ in the
sorted eigenbasis of $\mathbf{H}$. -/
theorem spectral_decomp_H {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) :
    H = eigenbasisMatrix hH * Matrix.diagonal (eigvalsH hH) * (eigenbasisMatrix hH)ᵀ := by
  have hspec := hH.isHermitian.spectral_theorem
  have hdiag : permMat d (permFromCardEq d) * Matrix.diagonal (eigvalsH hH) *
      (permMat d (permFromCardEq d))ᵀ = Matrix.diagonal hH.isHermitian.eigenvalues := by
    ext i j
    simp only [permMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single ((permFromCardEq d).symm i)]
      · rw [Finset.sum_eq_single ((permFromCardEq d).symm i)]
        · simp [eigvalsH_eq_eigenvalues_perm]
        · intro k _ hk; simp [hk]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro l _ hl
        have hli : permFromCardEq d l ≠ i := fun h ↦ hl (by rw [← h, Equiv.symm_apply_apply])
        simp [hli]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · simp only [hij, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro l _
      by_cases hlj : permFromCardEq d l = j
      · simp [hlj, Ne.symm hij]
      · simp [hlj]
  calc H
      = (hH.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
          Matrix.diagonal hH.isHermitian.eigenvalues *
          (hH.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
        simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
          Matrix.mul_assoc] using hspec
    _ = (hH.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
          (permMat d (permFromCardEq d) * Matrix.diagonal (eigvalsH hH) *
            (permMat d (permFromCardEq d))ᵀ) *
          (hH.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
        rw [hdiag]
    _ = eigenbasisMatrix hH * Matrix.diagonal (eigvalsH hH) * (eigenbasisMatrix hH)ᵀ := by
        rw [eigenbasisMatrix, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]

theorem sum_eigvalsH_eq_trace {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) :
    ∑ j, eigvalsH hH j = H.trace := by
  conv_rhs => rw [spectral_decomp_H hH]
  rw [Matrix.trace_mul_cycle, eigenbasisMatrix_transpose_mul hH, Matrix.one_mul,
    Matrix.trace_diagonal]

theorem trace_nonneg_of_posSemidef {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) :
    0 ≤ H.trace := by
  rw [← sum_eigvalsH_eq_trace hH]
  exact Finset.sum_nonneg fun j _ ↦ eigvalsH_nonneg hH j

theorem eigvalsH_le_trace {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) (j : Fin d) :
    eigvalsH hH j ≤ H.trace := by
  rw [← sum_eigvalsH_eq_trace hH]
  exact Finset.single_le_sum (fun i _ ↦ eigvalsH_nonneg hH i) (Finset.mem_univ j)

/-- Covariance matrix rotated into the eigenbasis $\mathbf{Q}$:
$\mathbf{M} = \mathbf{Q}^\top \mathbf{S} \mathbf{Q}$. -/
def rotatedCov {d : ℕ} (Q S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Qᵀ * S * Q

theorem rotatedCov_def {d : ℕ} (Q S : Matrix (Fin d) (Fin d) ℝ) :
    rotatedCov Q S = Qᵀ * S * Q := rfl

/-- Diagonal vector $\mathrm{diag}(\mathbf{M}) \in \mathbb{R}^d$ of a square matrix. -/
def diagVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Fin d → ℝ :=
  fun j ↦ M j j

theorem diagVec_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    diagVec M = fun j ↦ M j j := rfl

@[simp]
theorem diagVec_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    diagVec M j = M j j := rfl

@[simp]
theorem diagVec_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    diagVec (A + B) = diagVec A + diagVec B := rfl

@[simp]
theorem diagVec_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    diagVec (A - B) = diagVec A - diagVec B := rfl

@[simp]
theorem diagVec_smul {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    diagVec (c • A) = c • diagVec A := rfl

@[simp]
theorem diagVec_diagonal {d : ℕ} (v : Fin d → ℝ) :
    diagVec (Matrix.diagonal v) = v := by
  ext j; simp

/-- Trace identity $\mathrm{tr}(\mathbf{H} \mathbf{S}) = \langle \boldsymbol{\lambda},
\mathrm{diag}(\mathbf{Q}^\top \mathbf{S} \mathbf{Q}) \rangle$. -/
theorem trace_mul_eq_dotProduct_diagVec {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) (S : Matrix (Fin d) (Fin d) ℝ) :
    (H * S).trace =
      eigvalsH hH ⬝ᵥ diagVec (rotatedCov (eigenbasisMatrix hH) S) := by
  conv_lhs => rw [spectral_decomp_H hH]
  have hcyc :
      (eigenbasisMatrix hH * Matrix.diagonal (eigvalsH hH) * (eigenbasisMatrix hH)ᵀ * S).trace =
        (Matrix.diagonal (eigvalsH hH) * rotatedCov (eigenbasisMatrix hH) S).trace := by
    rw [Matrix.trace_mul_cycle (eigenbasisMatrix hH * Matrix.diagonal (eigvalsH hH))
      (eigenbasisMatrix hH)ᵀ S, ← Matrix.mul_assoc S,
      Matrix.trace_mul_cycle (S * eigenbasisMatrix hH) (Matrix.diagonal (eigvalsH hH))
        (eigenbasisMatrix hH)ᵀ,
      Matrix.trace_mul_comm _ (Matrix.diagonal (eigvalsH hH)), rotatedCov_def]
    simp only [Matrix.mul_assoc]
  rw [hcyc, Matrix.trace, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.mul_apply, Matrix.diagonal_apply, diagVec_apply]

/-- Expected risk formula in the Hessian eigenbasis:
$\frac{1}{2}(\mathrm{tr}(\mathbf{H}\mathbf{S}) + \sigma^2) =
\frac{1}{2}(\langle \boldsymbol{\lambda}, \mathbf{m} \rangle + \sigma^2)$. -/
theorem mseRisk_trace_eq_half_dotProduct_add {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) (σSq : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    (1 / 2 : ℝ) * ((H * S).trace + σSq) =
      (1 / 2 : ℝ) *
        ((eigvalsH hH ⬝ᵥ diagVec (rotatedCov (eigenbasisMatrix hH) S)) + σSq) := by
  rw [trace_mul_eq_dotProduct_diagVec hH S]

end SpectralDecomp

/-! ### 3. Admissible Stepsize & Diagonal Transition Matrices -/

section TransitionMatrices

/-- Stepsize admissibility condition for constant-stepsize SGD with parameter $\alpha > 0$:
$0 < \eta$, $0 \le \eta \lambda_j \le 1$, and $\eta \alpha \mathrm{tr}(\mathbf{H}) < 1$. -/
def IsAdmissibleStepsize {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.PosSemidef)
    (α η : ℝ) : Prop :=
  0 < α ∧ 0 < η ∧ (∀ j, η * eigvalsH hH j ≤ 1) ∧ η * α * H.trace < 1

theorem isAdmissibleStepsize_iff {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.PosSemidef)
    (α η : ℝ) :
    IsAdmissibleStepsize H hH α η ↔
      0 < α ∧ 0 < η ∧ (∀ j, η * eigvalsH hH j ≤ 1) ∧ η * α * H.trace < 1 := Iff.rfl

/-- Sufficient condition
$0 < \eta \le (\lambda_{\max}(\mathbf{H}) + \alpha \mathrm{tr}(\mathbf{H}))^{-1}$
with $\lambda_{\max}(\mathbf{H}) > 0$ implies `IsAdmissibleStepsize H hH α η`. -/
theorem isAdmissibleStepsize_of_le_inv {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {α η maxEig : ℝ} (hα : 0 < α) (hη_pos : 0 < η) (hmax_pos : 0 < maxEig)
    (hmax : ∀ j, eigvalsH hH j ≤ maxEig)
    (hη_le : η ≤ 1 / (maxEig + α * H.trace)) :
    IsAdmissibleStepsize H hH α η := by
  have htr_nonneg : 0 ≤ H.trace := trace_nonneg_of_posSemidef hH
  have hpos_denom : 0 < maxEig + α * H.trace := by positivity
  have hmul : η * (maxEig + α * H.trace) ≤ 1 := by
    rwa [le_div_iff₀ hpos_denom] at hη_le
  refine ⟨hα, hη_pos, fun j ↦ ?_, ?_⟩
  · have h1 : η * eigvalsH hH j ≤ η * maxEig :=
      mul_le_mul_of_nonneg_left (hmax j) hη_pos.le
    have h2 : 0 ≤ η * (α * H.trace) := by positivity
    linarith
  · have h1 : 0 < η * maxEig := mul_pos hη_pos hmax_pos
    linarith

theorem IsAdmissibleStepsize.one_sub_eigval_nonneg {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    {hH : H.PosSemidef} {α η : ℝ} (hadm : IsAdmissibleStepsize H hH α η) (j : Fin d) :
    0 ≤ 1 - η * eigvalsH hH j := by
  linarith [hadm.2.2.1 j]

theorem IsAdmissibleStepsize.one_sub_eigval_le_one {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    {hH : H.PosSemidef} {α η : ℝ} (hadm : IsAdmissibleStepsize H hH α η) (j : Fin d) :
    1 - η * eigvalsH hH j ≤ 1 := by
  have hnonneg : 0 ≤ η * eigvalsH hH j := mul_nonneg hadm.2.1.le (eigvalsH_nonneg hH j)
  linarith

theorem IsAdmissibleStepsize.one_sub_trace_pos {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    {hH : H.PosSemidef} {α η : ℝ} (hadm : IsAdmissibleStepsize H hH α η) :
    0 < 1 - η * α * H.trace := by
  linarith [hadm.2.2.2]

/-- Exact batch-size-1 diagonal transition matrix
$\mathbf{A}_1 = \mathbf{I} - 2\eta \mathbf{\Lambda} + 2\eta^2 \mathbf{\Lambda}^2 +
\eta^2 \boldsymbol{\lambda}\boldsymbol{\lambda}^\top$. -/
def sgdDiagMatrix1 {d : ℕ} (eigvals : Fin d → ℝ) (η : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun j ↦ 1 - 2 * η * eigvals j + 2 * η ^ 2 * (eigvals j) ^ 2) +
    (η ^ 2) • Matrix.vecMulVec eigvals eigvals

theorem sgdDiagMatrix1_apply {d : ℕ} (eigvals : Fin d → ℝ) (η : ℝ) (i j : Fin d) :
    sgdDiagMatrix1 eigvals η i j =
      (if i = j then 1 - 2 * η * eigvals i + 2 * η ^ 2 * (eigvals i) ^ 2 else 0) +
        η ^ 2 * eigvals i * eigvals j := by
  simp [sgdDiagMatrix1, Matrix.diagonal_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- General mini-batch size $b$ diagonal transition matrix
$\mathbf{A}_b = \mathbf{I} - 2\eta \mathbf{\Lambda} + \eta^2(1 + \frac{1}{b})\mathbf{\Lambda}^2 +
\frac{\eta^2}{b} \boldsymbol{\lambda}\boldsymbol{\lambda}^\top$. -/
def sgdDiagMatrixBatch {d : ℕ} (eigvals : Fin d → ℝ) (η : ℝ) (b : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal
      (fun j ↦ 1 - 2 * η * eigvals j + η ^ 2 * (1 + 1 / (b : ℝ)) * (eigvals j) ^ 2) +
    (η ^ 2 / (b : ℝ)) • Matrix.vecMulVec eigvals eigvals

theorem sgdDiagMatrixBatch_apply {d : ℕ} (eigvals : Fin d → ℝ) (η : ℝ) (b : ℕ) (i j : Fin d) :
    sgdDiagMatrixBatch eigvals η b i j =
      (if i = j then 1 - 2 * η * eigvals i + η ^ 2 * (1 + 1 / (b : ℝ)) * (eigvals i) ^ 2
        else 0) + (η ^ 2 / (b : ℝ)) * eigvals i * eigvals j := by
  simp [sgdDiagMatrixBatch, Matrix.diagonal_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- Upper-bounding surrogate transition matrix
$\mathbf{A}(\alpha) = (\mathbf{I} - \eta \mathbf{\Lambda})^2 + \alpha \eta^2
\boldsymbol{\lambda}\boldsymbol{\lambda}^\top$. -/
def sgdSurrogateMatrix {d : ℕ} (eigvals : Fin d → ℝ) (α η : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun j ↦ (1 - η * eigvals j) ^ 2) +
    (α * η ^ 2) • Matrix.vecMulVec eigvals eigvals

theorem sgdSurrogateMatrix_apply {d : ℕ} (eigvals : Fin d → ℝ) (α η : ℝ) (i j : Fin d) :
    sgdSurrogateMatrix eigvals α η i j =
      (if i = j then (1 - η * eigvals i) ^ 2 else 0) + α * η ^ 2 * eigvals i * eigvals j := by
  simp [sgdSurrogateMatrix, Matrix.diagonal_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- Diagonal contraction matrix $\mathbf{D} = (\mathbf{I} - \eta \mathbf{\Lambda})^2$. -/
def decayDiagMatrix {d : ℕ} (eigvals : Fin d → ℝ) (η : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun j ↦ (1 - η * eigvals j) ^ 2)

theorem decayDiagMatrix_apply {d : ℕ} (eigvals : Fin d → ℝ) (η : ℝ) (i j : Fin d) :
    decayDiagMatrix eigvals η i j = if i = j then (1 - η * eigvals i) ^ 2 else 0 := by
  simp [decayDiagMatrix, Matrix.diagonal_apply]

@[simp]
theorem decayDiagMatrix_mulVec {d : ℕ} (eigvals : Fin d → ℝ) (η : ℝ) (v : Fin d → ℝ) (i : Fin d) :
    (decayDiagMatrix eigvals η *ᵥ v) i = (1 - η * eigvals i) ^ 2 * v i := by
  simp [decayDiagMatrix, Matrix.mulVec_diagonal]

@[simp]
theorem decayDiagMatrix_pow_mulVec {d : ℕ} (eigvals : Fin d → ℝ) (η : ℝ) (t : ℕ)
    (v : Fin d → ℝ) (i : Fin d) :
    ((decayDiagMatrix eigvals η ^ t) *ᵥ v) i = (1 - η * eigvals i) ^ (2 * t) * v i := by
  induction t generalizing v with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, ih, decayDiagMatrix_mulVec]
    have hpow : 2 * (t + 1) = 2 * t + 2 := by ring
    rw [hpow, pow_add, pow_two]
    ring

theorem sgdSurrogateMatrix_nonneg {d : ℕ} {eigvals : Fin d → ℝ} (heig : ∀ j, 0 ≤ eigvals j)
    {α η : ℝ} (hα : 0 ≤ α) (i j : Fin d) :
    0 ≤ sgdSurrogateMatrix eigvals α η i j := by
  rw [sgdSurrogateMatrix_apply]
  have h1 : 0 ≤ (if i = j then (1 - η * eigvals i) ^ 2 else 0) := by
    split_ifs <;> positivity
  have h2 : 0 ≤ α * η ^ 2 * eigvals i * eigvals j := by
    have := heig i; have := heig j; positivity
  linarith

theorem sgdSurrogateMatrix_mulVec_mono {d : ℕ} {eigvals : Fin d → ℝ} (heig : ∀ j, 0 ≤ eigvals j)
    {α η : ℝ} (hα : 0 ≤ α) {u v : Fin d → ℝ} (huv : ∀ j, u j ≤ v j) (i : Fin d) :
    (sgdSurrogateMatrix eigvals α η *ᵥ u) i ≤ (sgdSurrogateMatrix eigvals α η *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (huv j) (sgdSurrogateMatrix_nonneg heig hα i j)

theorem sgdSurrogateMatrix_pow_mulVec_mono {d : ℕ} {eigvals : Fin d → ℝ}
    (heig : ∀ j, 0 ≤ eigvals j) {α η : ℝ} (hα : 0 ≤ α) (t : ℕ)
    {u v : Fin d → ℝ} (huv : ∀ j, u j ≤ v j) (i : Fin d) :
    ((sgdSurrogateMatrix eigvals α η ^ t) *ᵥ u) i ≤
      ((sgdSurrogateMatrix eigvals α η ^ t) *ᵥ v) i := by
  induction t generalizing u v with
  | zero => simpa using huv i
  | succ t ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact ih (u := sgdSurrogateMatrix eigvals α η *ᵥ u)
      (v := sgdSurrogateMatrix eigvals α η *ᵥ v)
      fun j ↦ sgdSurrogateMatrix_mulVec_mono heig hα huv j

end TransitionMatrices

/-! ### 4. Diagonal Iterates, Bias-Variance Split, Tail Averaging & Thresholds -/

section IteratesAndThresholds

/-- Diagonal covariance vector recurrence
$\mathbf{m}_{t+1} = \mathbf{A}\mathbf{m}_t + \eta^2 \sigma^2 \boldsymbol{\lambda}$. -/
def diagIterate {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (eigvals m0 : Fin d → ℝ)
    (η σSq : ℝ) : ℕ → Fin d → ℝ
  | 0 => m0
  | t + 1 => A *ᵥ diagIterate A eigvals m0 η σSq t + (η ^ 2 * σSq) • eigvals

@[simp]
theorem diagIterate_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (eigvals m0 : Fin d → ℝ)
    (η σSq : ℝ) :
    diagIterate A eigvals m0 η σSq 0 = m0 := rfl

@[simp]
theorem diagIterate_succ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (eigvals m0 : Fin d → ℝ)
    (η σSq : ℝ) (t : ℕ) :
    diagIterate A eigvals m0 η σSq (t + 1) =
      A *ᵥ diagIterate A eigvals m0 η σSq t + (η ^ 2 * σSq) • eigvals := rfl

/-- Bias diagonal iterate $\tilde{\mathbf{m}}_t = \mathbf{A}^t \tilde{\mathbf{m}}_0$. -/
def biasIterate {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m0 : Fin d → ℝ) (t : ℕ) : Fin d → ℝ :=
  (A ^ t) *ᵥ m0

theorem biasIterate_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m0 : Fin d → ℝ) (t : ℕ) :
    biasIterate A m0 t = (A ^ t) *ᵥ m0 := rfl

@[simp]
theorem biasIterate_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m0 : Fin d → ℝ) :
    biasIterate A m0 0 = m0 := by
  simp [biasIterate_def]

@[simp]
theorem biasIterate_succ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m0 : Fin d → ℝ) (t : ℕ) :
    biasIterate A m0 (t + 1) = A *ᵥ biasIterate A m0 t := by
  rw [biasIterate_def, pow_succ', ← Matrix.mulVec_mulVec, biasIterate_def]

/-- Variance diagonal iterate
$\bar{\mathbf{m}}_t = \eta^2 \sigma^2 \sum_{i=0}^{t-1} \mathbf{A}^i \boldsymbol{\lambda}$. -/
def varianceIterate {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (eigvals : Fin d → ℝ)
    (η σSq : ℝ) (t : ℕ) : Fin d → ℝ :=
  (η ^ 2 * σSq) • ∑ i ∈ Finset.range t, (A ^ i) *ᵥ eigvals

theorem varianceIterate_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (eigvals : Fin d → ℝ)
    (η σSq : ℝ) (t : ℕ) :
    varianceIterate A eigvals η σSq t =
      (η ^ 2 * σSq) • ∑ i ∈ Finset.range t, (A ^ i) *ᵥ eigvals := rfl

@[simp]
theorem varianceIterate_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (eigvals : Fin d → ℝ)
    (η σSq : ℝ) :
    varianceIterate A eigvals η σSq 0 = 0 := by
  simp [varianceIterate_def]

@[simp]
theorem varianceIterate_succ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (eigvals : Fin d → ℝ)
    (η σSq : ℝ) (t : ℕ) :
    varianceIterate A eigvals η σSq (t + 1) =
      A *ᵥ varianceIterate A eigvals η σSq t + (η ^ 2 * σSq) • eigvals := by
  rw [varianceIterate_def, Finset.sum_range_succ', pow_zero, Matrix.one_mulVec, smul_add]
  refine congrArg (fun v ↦ v + (η ^ 2 * σSq) • eigvals) ?_
  rw [varianceIterate_def, Matrix.mulVec_smul, Matrix.mulVec_sum]
  refine congrArg ((η ^ 2 * σSq) • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Matrix.mulVec_mulVec, ← pow_succ']

/-- Exact bias-variance decomposition $\mathbf{m}_t = \tilde{\mathbf{m}}_t + \bar{\mathbf{m}}_t$. -/
theorem diagIterate_eq_bias_add_variance {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (eigvals m0 : Fin d → ℝ) (η σSq : ℝ) (t : ℕ) :
    diagIterate A eigvals m0 η σSq t =
      biasIterate A m0 t + varianceIterate A eigvals η σSq t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [diagIterate_succ, ih, Matrix.mulVec_add, biasIterate_succ, varianceIterate_succ, add_assoc]

/-- Sum of bias coordinates $s_t = \langle \tilde{\mathbf{m}}_t, \mathbf{1} \rangle$. -/
def biasSum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m0 : Fin d → ℝ) (t : ℕ) : ℝ :=
  ∑ j, biasIterate A m0 t j

theorem biasSum_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m0 : Fin d → ℝ) (t : ℕ) :
    biasSum A m0 t = ∑ j, biasIterate A m0 t j := rfl

/-- Eigenvalue-weighted sum of bias coordinates
$r_t = \langle \tilde{\mathbf{m}}_t, \boldsymbol{\lambda} \rangle$. -/
def biasWeightedSum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (eigvals m0 : Fin d → ℝ) (t : ℕ) : ℝ :=
  ∑ j, eigvals j * biasIterate A m0 t j

theorem biasWeightedSum_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (eigvals m0 : Fin d → ℝ)
    (t : ℕ) :
    biasWeightedSum A eigvals m0 t = ∑ j, eigvals j * biasIterate A m0 t j := rfl

/-- Rank-one bias forcing coefficient
$c_t = \alpha \eta^2 \boldsymbol{\lambda}^\top \tilde{\mathbf{m}}_{t-1}$ for $t \ge 1$. -/
def biasCoeff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (eigvals m0 : Fin d → ℝ)
    (α η : ℝ) (t : ℕ) : ℝ :=
  α * η ^ 2 * biasWeightedSum A eigvals m0 (t - 1)

theorem biasCoeff_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (eigvals m0 : Fin d → ℝ)
    (α η : ℝ) (t : ℕ) :
    biasCoeff A eigvals m0 α η t = α * η ^ 2 * biasWeightedSum A eigvals m0 (t - 1) := rfl

/-- Tail iterate average $\bar{\mathbf{w}}_{s:s+N} = \frac{1}{N}\sum_{i=s}^{s+N-1} \mathbf{w}_i$. -/
def tailAverage {E : Type*} [AddCommMonoid E] [Module ℝ E] (w : ℕ → E) (s N : ℕ) : E :=
  (1 / (N : ℝ)) • ∑ i ∈ Finset.Ico s (s + N), w i

theorem tailAverage_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (w : ℕ → E) (s N : ℕ) :
    tailAverage w s N = (1 / (N : ℝ)) • ∑ i ∈ Finset.Ico s (s + N), w i := rfl

/-- Spectral weight profile $\mathbf{1} - (\mathbf{1} - \eta \boldsymbol{\lambda})^N$ appearing
in the tail-averaged risk upper bound. -/
def tailRiskProfile {d : ℕ} (eigvals : Fin d → ℝ) (η : ℝ) (N : ℕ) : Fin d → ℝ :=
  fun j ↦ 1 - (1 - η * eigvals j) ^ N

theorem tailRiskProfile_apply {d : ℕ} (eigvals : Fin d → ℝ) (η : ℝ) (N : ℕ) (j : Fin d) :
    tailRiskProfile eigvals η N j = 1 - (1 - η * eigvals j) ^ N := rfl

/-- Bias contribution to the tail-averaged risk bound:
$\frac{1}{\eta N^2}\langle \sum_{i=s}^{s+N-1} \tilde{\mathbf{m}}_i,
\mathbf{1} - (\mathbf{1} - \eta \boldsymbol{\lambda})^N \rangle$. -/
def biasRiskContrib {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (eigvals m0 : Fin d → ℝ)
    (η : ℝ) (s N : ℕ) : ℝ :=
  (1 / (η * (N : ℝ) ^ 2)) *
    ((∑ i ∈ Finset.Ico s (s + N), biasIterate A m0 i) ⬝ᵥ tailRiskProfile eigvals η N)

theorem biasRiskContrib_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (eigvals m0 : Fin d → ℝ)
    (η : ℝ) (s N : ℕ) :
    biasRiskContrib A eigvals m0 η s N =
      (1 / (η * (N : ℝ) ^ 2)) *
        ((∑ i ∈ Finset.Ico s (s + N), biasIterate A m0 i) ⬝ᵥ tailRiskProfile eigvals η N) := rfl

/-- Variance contribution to the tail-averaged risk bound:
$\frac{1}{\eta N^2}\langle \sum_{i=s}^{s+N-1} \bar{\mathbf{m}}_i,
\mathbf{1} - (\mathbf{1} - \eta \boldsymbol{\lambda})^N \rangle$. -/
def varianceRiskContrib {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (eigvals : Fin d → ℝ)
    (η σSq : ℝ) (s N : ℕ) : ℝ :=
  (1 / (η * (N : ℝ) ^ 2)) *
    ((∑ i ∈ Finset.Ico s (s + N), varianceIterate A eigvals η σSq i) ⬝ᵥ
      tailRiskProfile eigvals η N)

theorem varianceRiskContrib_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (eigvals : Fin d → ℝ)
    (η σSq : ℝ) (s N : ℕ) :
    varianceRiskContrib A eigvals η σSq s N =
      (1 / (η * (N : ℝ) ^ 2)) *
        ((∑ i ∈ Finset.Ico s (s + N), varianceIterate A eigvals η σSq i) ⬝ᵥ
          tailRiskProfile eigvals η N) := rfl

theorem biasRiskContrib_add_varianceRiskContrib {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (eigvals m0 : Fin d → ℝ) (η σSq : ℝ) (s N : ℕ) :
    biasRiskContrib A eigvals m0 η s N + varianceRiskContrib A eigvals η σSq s N =
      (1 / (η * (N : ℝ) ^ 2)) *
        ((∑ i ∈ Finset.Ico s (s + N), diagIterate A eigvals m0 η σSq i) ⬝ᵥ
          tailRiskProfile eigvals η N) := by
  simp only [biasRiskContrib_def, varianceRiskContrib_def, diagIterate_eq_bias_add_variance,
    Finset.sum_add_distrib, add_dotProduct]
  ring

/-- Spectral cutoff count $k^\star = |\{j : \lambda_j \ge \frac{1}{\eta N}\}|$. When
$\boldsymbol{\lambda}$ is nonincreasing, the head indices are `{j : Fin d | j.val < kStar}` and
the tail indices are `{j : Fin d | kStar ≤ j.val}`. -/
def kStar {d : ℕ} (eigvals : Fin d → ℝ) (η : ℝ) (N : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin d ↦ 1 / (η * (N : ℝ)) ≤ eigvals j).card

theorem kStar_def {d : ℕ} (eigvals : Fin d → ℝ) (η : ℝ) (N : ℕ) :
    kStar eigvals η N =
      (Finset.univ.filter fun j : Fin d ↦ 1 / (η * (N : ℝ)) ≤ eigvals j).card := rfl

/-- Spectral cutoff count $k^\dagger = |\{j : \lambda_j \ge \frac{1}{\eta(s + N)}\}|$. -/
def kDagger {d : ℕ} (eigvals : Fin d → ℝ) (η : ℝ) (s N : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin d ↦ 1 / (η * ((s + N : ℕ) : ℝ)) ≤ eigvals j).card

theorem kDagger_def {d : ℕ} (eigvals : Fin d → ℝ) (η : ℝ) (s N : ℕ) :
    kDagger eigvals η s N =
      (Finset.univ.filter fun j : Fin d ↦ 1 / (η * ((s + N : ℕ) : ℝ)) ≤ eigvals j).card := rfl

private lemma lt_card_filter_antitone_iff {d : ℕ} {f : Fin d → ℝ} (hf : Antitone f) (c : ℝ)
    (j : Fin d) :
    j.val < (Finset.univ.filter fun i : Fin d ↦ c ≤ f i).card ↔ c ≤ f j := by
  set S := Finset.univ.filter fun i : Fin d ↦ c ≤ f i
  constructor
  · intro hlt
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter fun i : Fin d ↦ i.val < j.val := by
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hge
      have hle : j ≤ i := Fin.le_def.mpr (Nat.not_lt.mp hge)
      exact hnot (le_trans hi (hf hle))
    have hcard : S.card ≤ (Finset.univ.filter fun i : Fin d ↦ i.val < j.val).card :=
      Finset.card_le_card hsub
    have hfin : (Finset.univ.filter fun i : Fin d ↦ i.val < j.val).card = j.val := by
      rw [← Fin.card_Iio]
      congr 1
      ext i
      simp [Finset.mem_Iio, Fin.val_fin_lt]
    omega
  · intro hle
    have hsub : (Finset.univ.filter fun i : Fin d ↦ i.val ≤ j.val) ⊆ S := by
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact le_trans hle (hf (Fin.le_def.mpr hi))
    have hcard : (Finset.univ.filter fun i : Fin d ↦ i.val ≤ j.val).card ≤ S.card :=
      Finset.card_le_card hsub
    have hfin : (Finset.univ.filter fun i : Fin d ↦ i.val ≤ j.val).card = j.val + 1 := by
      rw [← Fin.card_Iic]
      congr 1
      ext i
      simp [Finset.mem_Iic, Fin.val_fin_le]
    omega

theorem lt_kStar_iff {d : ℕ} {eigvals : Fin d → ℝ} (heig : Antitone eigvals) (η : ℝ) (N : ℕ)
    (j : Fin d) :
    j.val < kStar eigvals η N ↔ 1 / (η * (N : ℝ)) ≤ eigvals j :=
  lt_card_filter_antitone_iff heig _ j

theorem kStar_le_iff {d : ℕ} {eigvals : Fin d → ℝ} (heig : Antitone eigvals) (η : ℝ) (N : ℕ)
    (j : Fin d) :
    kStar eigvals η N ≤ j.val ↔ eigvals j < 1 / (η * (N : ℝ)) := by
  rw [← not_lt, lt_kStar_iff heig, not_le]

theorem lt_kDagger_iff {d : ℕ} {eigvals : Fin d → ℝ} (heig : Antitone eigvals) (η : ℝ)
    (s N : ℕ) (j : Fin d) :
    j.val < kDagger eigvals η s N ↔ 1 / (η * ((s + N : ℕ) : ℝ)) ≤ eigvals j :=
  lt_card_filter_antitone_iff heig _ j

theorem kDagger_le_iff {d : ℕ} {eigvals : Fin d → ℝ} (heig : Antitone eigvals) (η : ℝ)
    (s N : ℕ) (j : Fin d) :
    kDagger eigvals η s N ≤ j.val ↔ eigvals j < 1 / (η * ((s + N : ℕ) : ℝ)) := by
  rw [← not_lt, lt_kDagger_iff heig, not_le]

theorem kStar_le_kDagger {d : ℕ} (eigvals : Fin d → ℝ) {η : ℝ} (hη : 0 < η) (s : ℕ)
    {N : ℕ} (hN : 0 < N) :
    kStar eigvals η N ≤ kDagger eigvals η s N := by
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hle : η * (N : ℝ) ≤ η * ((s + N : ℕ) : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hη.le
    exact_mod_cast Nat.le_add_left N s
  exact le_trans (one_div_le_one_div_of_le (mul_pos hη hN_pos) hle) hj

end IteratesAndThresholds

end Papers.arxiv_2506_15535

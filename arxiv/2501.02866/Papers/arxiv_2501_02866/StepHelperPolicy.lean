module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isin M. Balci, Efstathios Bakolas,
   "Constrained Multi-Modal Density Control of Linear Systems via Covariance Steering Theory",
   arXiv:2501.02866v1, https://arxiv.org/abs/2501.02866. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_02866.StepConstrained

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Randomized Helper Policy and Tight Deterministic Extraction for Step-Cost Steering

Formalization of the randomized Gaussian-branch helper policy
`\eqref{eq:theorem-stepBilinear-helper-policy}`
and tight deterministic extraction from Section 5.D of Balci and
Bakolas, *Constrained Multi-Modal Density Control of Linear Systems via Covariance Steering Theory*
(`arXiv:2501.02866v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02866.gmmNoisyPolicyKernel`, `gmmNoisyPolicyKernel_def`,
  `gmmNoisyPolicyKernel_apply`, `gmmNoisyPolicyKernel_zero`, `isMarkovKernel_gmmNoisyPolicyKernel`.
- `Papers.arxiv_2501_02866.isStepCostGmmPolicyFeasible_gmmNoisyPolicyKernel`,
  `isStepCostGmmPolicyFeasible_gmmPolicyKernel_of_tight`.

## Source correspondence

- Section 5.D, Proof of Theorem 4 (`\label{theorem:stepBilinear}`,
  `\eqref{eq:theorem-stepBilinear-helper-policy}`): randomized helper kernel `gmmNoisyPolicyKernel`,
  unconditional feasibility and optimality (`isStepCostGmmPolicyFeasible_gmmNoisyPolicyKernel`), and
  zero-slack deterministic reduction (`isStepCostGmmPolicyFeasible_gmmPolicyKernel_of_tight`).
-/

public section
noncomputable section

open Convexity MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal InnerProductSpace MatrixOrder ComplexOrder

namespace Papers.arxiv_2501_02866

section LocalHelpers

private lemma toEuclideanLin_add_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A B : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x := by
  rw [toEuclideanLin, map_add, LinearMap.add_apply]

private lemma toEuclideanLin_mul_eq {ι κ τ : Type*} [Fintype κ] [Fintype τ]
    [DecidableEq κ] [DecidableEq τ] (A : Matrix ι κ ℝ) (B : Matrix κ τ ℝ)
    (x : EuclideanSpace ℝ τ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [toLpLin_mul 2 2 2, LinearMap.comp_apply]

private lemma weightedNormSq_smul_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (W : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    weightedNormSq (c • W) v = c * weightedNormSq W v := by
  rw [weightedNormSq_def, weightedNormSq_def, toEuclideanLin, map_smul, LinearMap.smul_apply,
    inner_smul_right]

private lemma inner_toEuclideanLin_left_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ ι) : ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_eq_transpose_of_trivial]

private lemma inner_toEuclideanLin_symm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.IsSymm) (x y : EuclideanSpace ℝ ι) :
    ⟪x, W.toEuclideanLin y⟫_ℝ = ⟪W.toEuclideanLin x, y⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_left_eq, hW.eq, real_inner_comm]

private lemma integrable_weightedNormSq_gaussian {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsGaussian μ] : Integrable (weightedNormSq W) μ := by
  let T := W.toEuclideanLin.toContinuousLinearMap
  refine Integrable.mono'
    ((IsGaussian.memLp_two_id.integrable_norm_pow two_ne_zero).const_mul ‖T‖)
    (continuous_weightedNormSq W).aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  calc ‖weightedNormSq W z‖ = |⟪z, T z⟫_ℝ| := rfl
    _ ≤ ‖z‖ * (‖T‖ * ‖z‖) := (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (T.le_opNorm z) (norm_nonneg _))
    _ = ‖T‖ * ‖z‖ ^ 2 := by ring

private lemma integral_weightedNormSq_multivariateGaussian {d : ℕ}
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsSymm) (c : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    ∫ z, weightedNormSq W z ∂multivariateGaussian c S = weightedNormSq W c + (W * S).trace := by
  let ν := stdGaussian (EuclideanSpace ℝ (Fin d)); let B : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S
  have hmap : multivariateGaussian c S = ν.map (fun g ↦ c + toEuclideanCLM (𝕜 := ℝ) B g) := by
    simp [multivariateGaussian, ν, B]
  have hmeas_aff : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦
      c + toEuclideanCLM (𝕜 := ℝ) B g) :=
    (continuous_const.add (toEuclideanCLM (𝕜 := ℝ) B).continuous).measurable
  have hf_meas : AEStronglyMeasurable (weightedNormSq W) (multivariateGaussian c S) :=
    (continuous_weightedNormSq W).aestronglyMeasurable
  rw [hmap] at hf_meas ⊢; rw [integral_map hmeas_aff.aemeasurable hf_meas]
  let Llin := (innerSL ℝ (W.toEuclideanLin c)).comp (toEuclideanCLM (𝕜 := ℝ) B)
  let f1 : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ weightedNormSq W c
  let f2 : EuclideanSpace ℝ (Fin d) → ℝ := fun g ↦ 2 * Llin g
  let f3 : EuclideanSpace ℝ (Fin d) → ℝ := weightedNormSq (Bᵀ * W * B)
  have hfun : (fun g ↦ weightedNormSq W (c + toEuclideanCLM (𝕜 := ℝ) B g)) =
      fun g ↦ (f1 + f2) g + f3 g := by
    ext g; dsimp only [Pi.add_apply, f1, f2, f3, Llin]
    have hBg : toEuclideanCLM (𝕜 := ℝ) B g = B.toEuclideanLin g := rfl
    simp only [hBg, weightedNormSq_def, map_add, inner_add_left, inner_add_right,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [inner_toEuclideanLin_symm_eq hW c (B.toEuclideanLin g),
      real_inner_comm (W.toEuclideanLin c) (B.toEuclideanLin g),
      inner_toEuclideanLin_left_eq B g (W.toEuclideanLin (B.toEuclideanLin g)),
      ← toEuclideanLin_mul_eq Bᵀ W, ← toEuclideanLin_mul_eq (Bᵀ * W) B]; ring
  have hint2 : Integrable f2 ν :=
    ((Llin.comp_memLp' IsGaussian.memLp_two_id).integrable one_le_two).const_mul 2
  have hint3 : Integrable f3 ν := integrable_weightedNormSq_gaussian (Bᵀ * W * B) ν
  rw [hfun, integral_add ((integrable_const _).add hint2) hint3]; dsimp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hint2, integral_const, probReal_univ, one_smul]
  have hmean : ∫ g, g ∂ν = 0 := by
    dsimp only [ν]; rw [← multivariateGaussian_zero_one]; exact integral_id_multivariateGaussian
  have hval2 : ∫ g, f2 g ∂ν = 0 := by
    dsimp only [f2]; rw [integral_const_mul]; change 2 * ∫ g, Llin (id g) ∂ν = 0
    rw [Llin.integral_comp_comm ((IsGaussian.memLp_two_id (μ := ν)).integrable one_le_two)]
    dsimp only [id_eq]; rw [hmean, map_zero, mul_zero]
  have hval3 : ∫ g, f3 g ∂ν = (W * S).trace := by
    dsimp only [f3, ν]; simp_rw [weightedNormSq_def]
    rw [ProbabilityTheory.integral_quadraticForm_stdGaussian, Matrix.mul_assoc Bᵀ W B,
      trace_mul_comm Bᵀ (W * B), Matrix.mul_assoc W B Bᵀ]
    dsimp only [B]; rw [PosSemidef.sqrt_mul_transpose_sqrt hS]
  rw [hval2, hval3, add_zero]

private lemma integrable_weightedNormSq_comp_gaussian {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    {g : α → EuclideanSpace ℝ (Fin d)} (hg : Measurable g)
    (c : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ)
    (hlaw : ν.map g = multivariateGaussian c S) :
    Integrable (fun z ↦ weightedNormSq W (g z)) ν :=
  (hlaw ▸ integrable_weightedNormSq_gaussian W (multivariateGaussian c S)).comp_measurable hg

private lemma map_affine_prod_multivariateGaussian {α β ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (μ₀ : EuclideanSpace ℝ α) {S₀ : Matrix α α ℝ} (hS₀ : S₀.PosSemidef)
    {W : Matrix β β ℝ} (hW : W.PosSemidef)
    (A₁ : Matrix ι α ℝ) (A₂ : Matrix ι β ℝ) (c : EuclideanSpace ℝ ι) :
    ((multivariateGaussian μ₀ S₀).prod (multivariateGaussian 0 W)).map
        (fun q : EuclideanSpace ℝ α × EuclideanSpace ℝ β ↦
          (A₁.toEuclideanLin q.1 + c) + A₂.toEuclideanLin q.2) =
      multivariateGaussian (A₁.toEuclideanLin μ₀ + c) (A₁ * S₀ * A₁ᵀ + A₂ * W * A₂ᵀ) := by
  have hf1 : Measurable (fun x₀ : EuclideanSpace ℝ α ↦ A₁.toEuclideanLin x₀ + c) :=
    (A₁.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable
  have hf2 : Measurable (fun w : EuclideanSpace ℝ β ↦ A₂.toEuclideanLin w + 0) :=
    (A₂.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable
  have hadd_meas : Measurable (fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ x.1 + x.2) :=
    (continuous_fst.add continuous_snd).measurable
  have hfun : (fun q : EuclideanSpace ℝ α × EuclideanSpace ℝ β ↦
        (A₁.toEuclideanLin q.1 + c) + A₂.toEuclideanLin q.2) =
      (fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ x.1 + x.2) ∘
        Prod.map (fun x₀ ↦ A₁.toEuclideanLin x₀ + c) (fun w ↦ A₂.toEuclideanLin w + 0) := by
    ext q; simp [Prod.map]
  have hconv : ((multivariateGaussian μ₀ S₀).prod (multivariateGaussian 0 W)).map
      (fun q : EuclideanSpace ℝ α × EuclideanSpace ℝ β ↦
        (A₁.toEuclideanLin q.1 + c) + A₂.toEuclideanLin q.2) =
      ((multivariateGaussian μ₀ S₀).map (fun x₀ ↦ A₁.toEuclideanLin x₀ + c)) ∗
        ((multivariateGaussian 0 W).map (fun w ↦ A₂.toEuclideanLin w + 0)) := by
    rw [hfun, ← Measure.map_map hadd_meas (hf1.prodMap hf2), ← Measure.map_prod_map _ _ hf1 hf2,
      Measure.conv]
  have hA₁S : (A₁ * S₀ * A₁ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS₀.mul_mul_conjTranspose_same A₁
  have hA₂W : (A₂ * W * A₂ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hW.mul_mul_conjTranspose_same A₂
  rw [hconv, TauCeti.Probability.map_affine_multivariateGaussian μ₀ hS₀ A₁ c,
    TauCeti.Probability.map_affine_multivariateGaussian 0 hW A₂ 0, map_zero, add_zero,
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _ hA₁S hA₂W, add_zero]

end LocalHelpers

section HelperPolicy

variable {N n m r q t : ℕ}

/-- Randomized noisy GMM helper policy kernel sending `x₀` to
$\sum_{i,j} \gamma_{i,j}(x_0) \mathcal{N}(\bar{\mathbf{U}}_{i,j} +
\mathbf{L}_{i,j}(x_0 - \bar{\mu}_i), \mathcal{W}_{i,j})$. -/
def gmmNoisyPolicyKernel (gBar : GaussianMixture r n) (lam : Matrix (Fin r) (Fin q) ℝ)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (W : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m)) where
  toFun x₀ := ∑ i : Fin r, ∑ j : Fin q, ENNReal.ofReal (gmmPolicyGamma gBar lam i j x₀) •
    multivariateGaussian (uBar i j + (L i j).toEuclideanLin (x₀ - gBar.means i)) (W i j)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hval : (fun x₀ ↦ (∑ i : Fin r, ∑ j : Fin q,
          ENNReal.ofReal (gmmPolicyGamma gBar lam i j x₀) •
            multivariateGaussian (uBar i j + (L i j).toEuclideanLin (x₀ - gBar.means i))
              (W i j)) s) =
        fun x₀ ↦ ∑ i : Fin r, ∑ j : Fin q, ENNReal.ofReal (gmmPolicyGamma gBar lam i j x₀) *
          multivariateGaussian (uBar i j + (L i j).toEuclideanLin (x₀ - gBar.means i)) (W i j) s :=
      funext fun _ ↦ by simp
    rw [hval]
    refine Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hmean_meas : Measurable (fun x₀ : EuclideanSpace ℝ (Fin n) ↦
        uBar i j + (L i j).toEuclideanLin (x₀ - gBar.means i)) :=
      (continuous_const.add ((L i j).toEuclideanLin.toContinuousLinearMap.continuous.comp
        (continuous_id.sub continuous_const))).measurable
    exact (ENNReal.measurable_ofReal.comp (measurable_gmmPolicyGamma gBar lam i j)).mul
      ((Measure.measurable_coe hs).comp
        (measurable_multivariateGaussian.comp (hmean_meas.prodMk measurable_const)))

theorem gmmNoisyPolicyKernel_def (gBar : GaussianMixture r n) (lam : Matrix (Fin r) (Fin q) ℝ)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (W : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ) :
    (gmmNoisyPolicyKernel gBar lam uBar L W :
      EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin N × Fin m))) =
      fun x₀ ↦ ∑ i : Fin r, ∑ j : Fin q, ENNReal.ofReal (gmmPolicyGamma gBar lam i j x₀) •
        multivariateGaussian (uBar i j + (L i j).toEuclideanLin (x₀ - gBar.means i)) (W i j) := by
  rfl

@[simp, grind =]
theorem gmmNoisyPolicyKernel_apply (gBar : GaussianMixture r n) (lam : Matrix (Fin r) (Fin q) ℝ)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (W : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    gmmNoisyPolicyKernel gBar lam uBar L W x₀ = ∑ i : Fin r, ∑ j : Fin q,
      ENNReal.ofReal (gmmPolicyGamma gBar lam i j x₀) •
        multivariateGaussian (uBar i j + (L i j).toEuclideanLin (x₀ - gBar.means i)) (W i j) := by
  rfl

/-- When `W = 0`, `gmmNoisyPolicyKernel` reduces identically to `gmmPolicyKernel`. -/
@[simp, grind =]
theorem gmmNoisyPolicyKernel_zero (gBar : GaussianMixture r n) (lam : Matrix (Fin r) (Fin q) ℝ)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) :
    gmmNoisyPolicyKernel gBar lam uBar L 0 = gmmPolicyKernel gBar lam uBar L := by
  ext x₀ s hs
  simp [gmmNoisyPolicyKernel_apply, gmmPolicyKernel_apply,
    TauCeti.Probability.multivariateGaussian_zero_right]

/-- Under `gBar.IsPosDef` and `IsRowStochastic lam`, `gmmNoisyPolicyKernel` is a Markov kernel. -/
theorem isMarkovKernel_gmmNoisyPolicyKernel {gBar : GaussianMixture r n} (hgBar : gBar.IsPosDef)
    {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (W : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ) :
    ProbabilityTheory.IsMarkovKernel (gmmNoisyPolicyKernel gBar lam uBar L W) := by
  refine ⟨fun x₀ ↦ ⟨?_⟩⟩
  simp only [gmmNoisyPolicyKernel_apply, _root_.sum_apply, _root_.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  have hsum : ∑ i : Fin r, ∑ j : Fin q, ENNReal.ofReal (gmmPolicyGamma gBar lam i j x₀) =
      ENNReal.ofReal (∑ i : Fin r, ∑ j : Fin q, gmmPolicyGamma gBar lam i j x₀) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ gmmPolicyGamma_nonneg gBar hlam i j x₀]
    exact Finset.sum_congr rfl fun i _ ↦
      (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ gmmPolicyGamma_nonneg gBar hlam i j x₀).symm
  rw [hsum, sum_gmmPolicyGamma hgBar hlam x₀, ENNReal.ofReal_one]

private def noisyShearMap (μi : EuclideanSpace ℝ (Fin n))
    (uBarij : EuclideanSpace ℝ (Fin N × Fin m)) (Lij : Matrix (Fin N × Fin m) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m) :=
  (p.1, uBarij + Lij.toEuclideanLin (p.1 - μi) + p.2)

private lemma continuous_noisyShearMap (μi : EuclideanSpace ℝ (Fin n))
    (uBarij : EuclideanSpace ℝ (Fin N × Fin m)) (Lij : Matrix (Fin N × Fin m) (Fin n) ℝ) :
    Continuous (noisyShearMap μi uBarij Lij) :=
  continuous_fst.prodMk ((continuous_const.add
    (Lij.toEuclideanLin.toContinuousLinearMap.continuous.comp
      (continuous_fst.sub continuous_const))).add continuous_snd)

private lemma map_affine_noisyShearMap {d : ℕ}
    (μ₀ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosDef)
    {M : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ} {Y : Matrix (Fin N × Fin m) (Fin n) ℝ}
    (hblk : (Matrix.fromBlocks M Y Yᵀ S₀).PosSemidef)
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) (M₁ : Matrix (Fin d) (Fin n) ℝ)
    (M₂ : Matrix (Fin d) (Fin N × Fin m) ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    let L := Y * S₀⁻¹; let W := stepSchurSlack S₀ M Y
    let Sout := M₁ * S₀ * M₁ᵀ + M₁ * Yᵀ * M₂ᵀ + M₂ * Y * M₁ᵀ + M₂ * M * M₂ᵀ
    Sout.PosSemidef ∧
      (((multivariateGaussian μ₀ S₀).prod (multivariateGaussian 0 W)).map
        (noisyShearMap μ₀ uBar L)).map
          (fun p ↦ M₁.toEuclideanLin p.1 + M₂.toEuclideanLin p.2 + c) =
        multivariateGaussian (M₁.toEuclideanLin μ₀ + M₂.toEuclideanLin uBar + c) Sout := by
  intro L W Sout
  have hW : W.PosSemidef := posSemidef_stepSchurSlack_of_fromBlocks hS₀ hblk
  have hS₀_unit : IsUnit S₀.det := (isUnit_iff_isUnit_det _).mp hS₀.isUnit
  have hS₀_symm : S₀.IsSymm := isHermitian_iff_isSymm.mp hS₀.isHermitian
  have hLS₀ : L * S₀ = Y := by
    dsimp only [L]; rw [Matrix.mul_assoc, nonsing_inv_mul _ hS₀_unit, Matrix.mul_one]
  have hYLt : Y * Lᵀ + W = M := by
    dsimp only [L, W]
    rw [transpose_mul, transpose_nonsing_inv, hS₀_symm.eq, stepSchurSlack_def,
      Matrix.mul_assoc, add_sub_cancel]
  let A₁ := M₁ + M₂ * L; let shift := M₂.toEuclideanLin (uBar - L.toEuclideanLin μ₀) + c
  have hcov_eq : A₁ * S₀ * A₁ᵀ + M₂ * W * M₂ᵀ = Sout := by
    have hexp : (M₁ + M₂ * L) * S₀ * (M₁ + M₂ * L)ᵀ + M₂ * W * M₂ᵀ =
        M₁ * S₀ * M₁ᵀ + M₁ * (L * S₀)ᵀ * M₂ᵀ + M₂ * (L * S₀) * M₁ᵀ +
          M₂ * ((L * S₀) * Lᵀ + W) * M₂ᵀ := by
      simp only [transpose_add, transpose_mul, hS₀_symm.eq, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_assoc]; abel
    dsimp only [A₁, Sout]; rw [hexp, hLS₀, hYLt]
  have hpsd_out : Sout.PosSemidef := by
    have h1 : (A₁ * S₀ * A₁ᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        hS₀.posSemidef.mul_mul_conjTranspose_same A₁
    have h2 : (M₂ * W * M₂ᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        hW.mul_mul_conjTranspose_same M₂
    rw [← hcov_eq]; exact h1.add h2
  refine ⟨hpsd_out, ?_⟩
  have hf_meas : Measurable (fun p :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m) ↦
      M₁.toEuclideanLin p.1 + M₂.toEuclideanLin p.2 + c) :=
    (((M₁.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_fst).add
      (M₂.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_snd)).add
      continuous_const).measurable
  rw [Measure.map_map hf_meas (continuous_noisyShearMap μ₀ uBar L).measurable]
  have hcomp : ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m) ↦
        M₁.toEuclideanLin p.1 + M₂.toEuclideanLin p.2 + c) ∘ noisyShearMap μ₀ uBar L) =
      fun q ↦ (A₁.toEuclideanLin q.1 + shift) + M₂.toEuclideanLin q.2 := by
    ext q idx; dsimp only [Function.comp_apply, noisyShearMap, A₁, shift]
    simp only [map_add, LinearMap.add_apply, map_sub, ← toEuclideanLin_mul_eq M₂ L,
      PiLp.add_apply, PiLp.sub_apply]; ring
  rw [hcomp, map_affine_prod_multivariateGaussian μ₀ hS₀.posSemidef hW A₁ M₂ shift, hcov_eq]
  congr 1; ext idx; dsimp only [A₁, shift]
  simp only [toEuclideanLin_add_apply, map_sub, ← toEuclideanLin_mul_eq M₂ L,
    PiLp.add_apply, PiLp.sub_apply]; ring

private lemma jointPolicyMeasure_gmmNoisyPolicyKernel_eq_sum {g₀ : GaussianMixture r n}
    (hg₀ : g₀.IsPosDef) {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    {W : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ}
    (hW : ∀ i j, (W i j).PosSemidef) :
    jointPolicyMeasure g₀.toMeasure (gmmNoisyPolicyKernel g₀ lam uBar L W) =
      ∑ i : Fin r, ∑ j : Fin q, ENNReal.ofReal (g₀.realWeights i * lam i j) •
        ((multivariateGaussian (g₀.means i) (g₀.covs i)).prod (multivariateGaussian 0 (W i j))).map
          (noisyShearMap (g₀.means i) (uBar i j) (L i j)) := by
  have := isMarkovKernel_gmmNoisyPolicyKernel hg₀ hlam uBar L W
  ext A hA; rw [jointPolicyMeasure_def, Measure.compProd_apply hA]
  simp only [gmmNoisyPolicyKernel_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  have hf_sec (i : Fin r) (j : Fin q) : Measurable (fun x₀ ↦
      multivariateGaussian (uBar i j + (L i j).toEuclideanLin (x₀ - g₀.means i)) (W i j)
        (Prod.mk x₀ ⁻¹' A)) :=
    TauCeti.Probability.measurable_multivariateGaussian_prodMk_left_apply
      (continuous_const.add ((L i j).toEuclideanLin.toContinuousLinearMap.continuous.comp
        (continuous_id.sub continuous_const))).measurable measurable_const measurable_id hA
  have hmeas_ij (i : Fin r) (j : Fin q) : Measurable (fun x₀ ↦
      ENNReal.ofReal (gmmPolicyGamma g₀ lam i j x₀) *
        multivariateGaussian (uBar i j + (L i j).toEuclideanLin (x₀ - g₀.means i)) (W i j)
          (Prod.mk x₀ ⁻¹' A)) :=
    (ENNReal.measurable_ofReal.comp (measurable_gmmPolicyGamma g₀ lam i j)).mul (hf_sec i j)
  rw [lintegral_finsetSum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hmeas_ij i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_finsetSum _ fun j _ ↦ hmeas_ij i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hg_meas : Measurable (fun x₀ ↦ ENNReal.ofReal (gmmPolicyGamma g₀ lam i j x₀)) :=
    ENNReal.measurable_ofReal.comp (measurable_gmmPolicyGamma g₀ lam i j)
  have hwd : g₀.toMeasure.withDensity (fun x₀ ↦ ENNReal.ofReal (gmmPolicyGamma g₀ lam i j x₀)) =
      ENNReal.ofReal (g₀.realWeights i * lam i j) •
        multivariateGaussian (g₀.means i) (g₀.covs i) := by
    rw [GaussianMixture.toMeasure_eq_withDensity hg₀,
      ← withDensity_mul volume g₀.measurable_pdfENNReal hg_meas,
      TauCeti.Probability.multivariateGaussian_eq_withDensity (hg₀ i) (g₀.means i),
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, g₀.pdfENNReal_eq_ofReal x₀,
      TauCeti.Probability.multivariateGaussianPDF_def]
    rw [← ENNReal.ofReal_mul (g₀.pdfReal_nonneg x₀), mul_comm (g₀.pdfReal x₀),
      gmmPolicyGamma_mul_pdfReal hg₀ lam i j x₀,
      ENNReal.ofReal_mul (mul_nonneg (g₀.isWeightVec_realWeights.nonneg i) (hlam.1 i j))]
  have hlint := (lintegral_withDensity_eq_lintegral_mul g₀.toMeasure hg_meas (hf_sec i j)).symm
  dsimp only [Pi.mul_apply] at hlint
  rw [hlint, hwd, lintegral_smul_measure, smul_eq_mul]; congr 1
  have hshear_meas := (continuous_noisyShearMap (g₀.means i) (uBar i j) (L i j)).measurable
  rw [Measure.map_apply hshear_meas hA, Measure.prod_apply (hA.preimage hshear_meas)]
  refine lintegral_congr fun x₀ ↦ ?_
  let oneMat : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ := 1
  have hshift : multivariateGaussian (uBar i j + (L i j).toEuclideanLin (x₀ - g₀.means i)) (W i j) =
      (multivariateGaussian 0 (W i j)).map (fun w ↦
        oneMat.toEuclideanLin w + (uBar i j + (L i j).toEuclideanLin (x₀ - g₀.means i))) := by
    simpa [oneMat] using (TauCeti.Probability.map_affine_multivariateGaussian 0 (hW i j) 1
      (uBar i j + (L i j).toEuclideanLin (x₀ - g₀.means i))).symm
  have hmap_meas : Measurable (fun w : EuclideanSpace ℝ (Fin N × Fin m) ↦
      oneMat.toEuclideanLin w + (uBar i j + (L i j).toEuclideanLin (x₀ - g₀.means i))) :=
    (oneMat.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable
  rw [hshift, Measure.map_apply hmap_meas (measurable_prodMk_left hA)]
  congr 1; ext w; simp [noisyShearMap, oneMat, add_comm]

private lemma memLp_two_jointPolicyMeasure_gmmNoisyPolicyKernel {g₀ : GaussianMixture r n}
    (hg₀ : g₀.IsPosDef) {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    {W : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ}
    (hW : ∀ i j, (W i j).PosSemidef) :
    MemLp id 2 (jointPolicyMeasure g₀.toMeasure (gmmNoisyPolicyKernel g₀ lam uBar L W)) := by
  have heq : jointPolicyMeasure g₀.toMeasure (gmmNoisyPolicyKernel g₀ lam uBar L W) =
      TauCeti.Probability.finiteMixtureMeasure (gmmJointSimplex g₀ hlam) (fun p ↦
        ((multivariateGaussian (g₀.means p.1) (g₀.covs p.1)).prod
          (multivariateGaussian 0 (W p.1 p.2))).map
          (noisyShearMap (g₀.means p.1) (uBar p.1 p.2) (L p.1 p.2))) := by
    rw [jointPolicyMeasure_gmmNoisyPolicyKernel_eq_sum hg₀ hlam uBar L hW,
      TauCeti.Probability.finiteMixtureMeasure_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← coe_gmmJointSimplex_weights g₀ hlam (i, j), ENNReal.ofReal_coe_nnreal]
  rw [heq]; refine TauCeti.Probability.memLp_finiteMixtureMeasure fun ⟨i, j⟩ _ ↦ ?_; dsimp only
  let ν := (multivariateGaussian (g₀.means i) (g₀.covs i)).prod (multivariateGaussian 0 (W i j))
  rw [memLp_map_measure_iff aestronglyMeasurable_id
    (continuous_noisyShearMap (g₀.means i) (uBar i j) (L i j)).measurable.aemeasurable]
  have hfst : MemLp Prod.fst 2 ν :=
    IsGaussian.memLp_two_id.comp_measurePreserving MeasureTheory.measurePreserving_fst
  have hsnd : MemLp Prod.snd 2 ν :=
    IsGaussian.memLp_two_id.comp_measurePreserving MeasureTheory.measurePreserving_snd
  let inl := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))
  let inr := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))
  have hctrl : MemLp (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m) ↦
      uBar i j + (L i j).toEuclideanLin (q.1 - g₀.means i) + q.2) 2 ν :=
    ((memLp_const (uBar i j)).add ((L i j).toEuclideanLin.toContinuousLinearMap.comp_memLp'
      (hfst.sub (memLp_const (g₀.means i))))).add hsnd
  have hfun : (id ∘ noisyShearMap (g₀.means i) (uBar i j) (L i j)) =
      fun q ↦ inl q.1 + inr (uBar i j + (L i j).toEuclideanLin (q.1 - g₀.means i) + q.2) := by
    ext q <;> simp [noisyShearMap, inl, inr]
  rw [hfun]; exact (inl.comp_memLp' hfst).add (inr.comp_memLp' hctrl)

/-- **Randomized Helper Policy Theorem**: for *every* feasible `S` of `IsStepBilinearFeasible`
(under `g₀.IsPosDef` and `∀ k, 0 < κ k`), `gmmNoisyPolicyKernel` with
`L i j = S.b1.Yctrl i j * (g₀.covs i)⁻¹` and
`W i j = stepSchurSlack (g₀.covs i) (S.b1.Mctrl i j) (S.b1.Yctrl i j)` satisfies
`IsStepCostGmmPolicyFeasible` and `gmmWassersteinSq (stepTerminalGmm hS) gd ≤ stepBilinearObj S`. -/
theorem isStepCostGmmPolicyFeasible_gmmNoisyPolicyKernel {sys : LinearDynamics N n m}
    {cost : QuadraticCost N n m} {κ : Fin N → ℝ} (hκ : ∀ k, 0 < κ k)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {gd : GaussianMixture t n}
    {S : StepBilinearVars N n m r q t} (hS : IsStepBilinearFeasible sys cost κ g₀ gd S) :
    let lam := extractModeTransition g₀ S.lamTilde
    let L := fun i j ↦ S.b1.Yctrl i j * (g₀.covs i)⁻¹
    let W := fun i j ↦ stepSchurSlack (g₀.covs i) (S.b1.Mctrl i j) (S.b1.Yctrl i j)
    IsStepCostGmmPolicyFeasible sys cost κ g₀ (stepTerminalGmm hS)
        (gmmNoisyPolicyKernel g₀ lam S.b1.uBar L W) ∧
      gmmWassersteinSq (stepTerminalGmm hS) gd ≤ stepBilinearObj S := by
  intro lam L W
  obtain ⟨hlamT, _, hmuN, _, _, hSigN, hSigTraj, hVpsd, hstep⟩ := isStepBilinearFeasible_iff.mp hS
  obtain ⟨hlam, hlam_mul⟩ := isRowStochastic_extractModeTransition hlamT
  have hW_psd : ∀ i j, (W i j).PosSemidef := fun i j ↦
    posSemidef_stepSchurSlack_of_fromBlocks (hg₀ i) (hVpsd i j)
  have hmarkov := isMarkovKernel_gmmNoisyPolicyKernel hg₀ hlam S.b1.uBar L W
  have hLp := memLp_two_jointPolicyMeasure_gmmNoisyPolicyKernel hg₀ hlam S.b1.uBar L hW_psd
  let μ_ij (i : Fin r) (j : Fin q) :=
    ((multivariateGaussian (g₀.means i) (g₀.covs i)).prod (multivariateGaussian 0 (W i j))).map
      (noisyShearMap (g₀.means i) (S.b1.uBar i j) (L i j))
  refine ⟨⟨hmarkov, hLp, ?_, fun k ↦ ?_⟩, gmmWassersteinSq_le_stepBilinearObj hS⟩
  · let fterm (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m)) :=
      (stateTransition sys N 0).toEuclideanLin p.1 + (bnMat sys).toEuclideanLin p.2
    have hterm_meas : Measurable fterm :=
      (((stateTransition sys N 0).toEuclideanLin.toContinuousLinearMap.continuous.comp
        continuous_fst).add
        ((bnMat sys).toEuclideanLin.toContinuousLinearMap.continuous.comp
          continuous_snd)).measurable
    have hbranch_N (i : Fin r) (j : Fin q) :
        (μ_ij i j).map fterm = multivariateGaussian (S.b1.muN j) (S.b1.SigmaN j) := by
      have hpush := (map_affine_noisyShearMap (g₀.means i) (hg₀ i) (hVpsd i j)
        (S.b1.uBar i j) (stateTransition sys N 0) (bnMat sys) 0).2
      simpa only [μ_ij, fterm, add_zero, ← hmuN i j, ← hSigN i j] using hpush
    ext A hA
    rw [stateLawAt_last_eq, jointPolicyMeasure_gmmNoisyPolicyKernel_eq_sum hg₀ hlam S.b1.uBar L
      hW_psd, Measure.map_apply hterm_meas hA]
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    have hpre (i : Fin r) (j : Fin q) :
        μ_ij i j (fterm ⁻¹' A) = multivariateGaussian (S.b1.muN j) (S.b1.SigmaN j) A := by
      rw [← Measure.map_apply hterm_meas hA, hbranch_N i j]
    change ∑ i : Fin r, ∑ j : Fin q, ENNReal.ofReal (g₀.realWeights i * lam i j) *
      μ_ij i j (fterm ⁻¹' A) = _
    simp_rw [hpre]
    rw [GaussianMixture.toMeasure_def, TauCeti.Probability.multivariateGaussianMixtureMeasure_def]
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      stepTerminalGmm_means, stepTerminalGmm_covs]
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul]; congr 1; dsimp only [lam]; simp_rw [hlam_mul]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (mem_transportPolytope_iff.mp hlamT).1 i j,
      (mem_transportPolytope_iff.mp hlamT).2.2 j, ← stepTerminalGmm_realWeights hS j,
      GaussianMixture.realWeights_apply, ENNReal.ofReal_coe_nnreal]
  · have hjoint_mix : jointPolicyMeasure g₀.toMeasure
        (gmmNoisyPolicyKernel g₀ lam S.b1.uBar L W) =
        TauCeti.Probability.finiteMixtureMeasure (gmmJointSimplex g₀ hlam)
          (fun p ↦ μ_ij p.1 p.2) := by
      rw [jointPolicyMeasure_gmmNoisyPolicyKernel_eq_sum hg₀ hlam S.b1.uBar L hW_psd,
        TauCeti.Probability.finiteMixtureMeasure_def, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← coe_gmmJointSimplex_weights g₀ hlam (i, j), ENNReal.ofReal_coe_nnreal]
    have hint := integrable_stepCost_of_memLp_two sys cost g₀.toMeasure _ hLp k
    rw [expectedStepCost_def]; rw [hjoint_mix] at hint ⊢
    rw [TauCeti.Probability.integral_finiteMixtureMeasure hint, Fintype.sum_prod_type]
    let Pu := projControl N m k; let Px := projState N n k.castSucc
    let gu (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m)) :=
      (0 : Matrix (Fin m) (Fin n) ℝ).toEuclideanLin p.1 + Pu.toEuclideanLin p.2 + 0
    let gx (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m)) :=
      (Px * gammaMat sys).toEuclideanLin p.1 + (Px * huMat sys).toEuclideanLin p.2 +
        (-cost.xRef k.castSucc)
    have hgu_meas : Measurable gu :=
      ((((0 : Matrix (Fin m) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap.continuous.comp
        continuous_fst).add
        (Pu.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_snd)).add
        continuous_const).measurable
    have hgx_meas : Measurable gx :=
      ((((Px * gammaMat sys).toEuclideanLin.toContinuousLinearMap.continuous.comp
        continuous_fst).add
        ((Px * huMat sys).toEuclideanLin.toContinuousLinearMap.continuous.comp
          continuous_snd)).add continuous_const).measurable
    have hstep_eq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m) ↦
          stepCost cost k (stateTraj sys p.1 (unstackControl p.2) k.castSucc)
            (unstackControl p.2 k)) =
        fun p ↦ weightedNormSq (cost.R k) (gu p) + weightedNormSq (cost.Q k.castSucc) (gx p) := by
      ext p; rw [stepCost_eq_proj]; congr 1
      · simp [gu, Pu]
      · congr 1; dsimp only [gx, Px]
        rw [toEuclideanLin_mul_eq (projState N n k.castSucc) (gammaMat sys),
          toEuclideanLin_mul_eq (projState N n k.castSucc) (huMat sys), map_add, sub_eq_add_neg]
    have hbranch_cost (i : Fin r) (j : Fin q) :
        ((gmmJointSimplex g₀ hlam).weights (i, j) : ℝ) •
          (∫ p, stepCost cost k (stateTraj sys p.1 (unstackControl p.2) k.castSucc)
              (unstackControl p.2 k) ∂μ_ij i j) =
        S.lamTilde i j * (κ k * stepConvexStageCost sys cost κ k (g₀.means i) (S.b1.uBar i j)
          (S.b1.Mctrl i j) (S.b1.SigmaTraj i j)) := by
      rw [coe_gmmJointSimplex_weights, smul_eq_mul, hlam_mul i j]
      by_cases hlt0 : S.lamTilde i j = 0
      · rw [hlt0, zero_mul, zero_mul]
      · congr 1
        obtain ⟨hSu_psd, hSu_law⟩ := map_affine_noisyShearMap (g₀.means i) (hg₀ i)
          (hVpsd i j) (S.b1.uBar i j) 0 Pu 0
        obtain ⟨hSx_psd, hSx_law⟩ := map_affine_noisyShearMap (g₀.means i) (hg₀ i)
          (hVpsd i j) (S.b1.uBar i j) (Px * gammaMat sys) (Px * huMat sys)
          (-cost.xRef k.castSucc)
        have hSu_cov : (0 : Matrix (Fin m) (Fin n) ℝ) * g₀.covs i *
              (0 : Matrix (Fin m) (Fin n) ℝ)ᵀ +
            (0 : Matrix (Fin m) (Fin n) ℝ) * (S.b1.Yctrl i j)ᵀ * Puᵀ +
            Pu * S.b1.Yctrl i j * (0 : Matrix (Fin m) (Fin n) ℝ)ᵀ +
            Pu * S.b1.Mctrl i j * Puᵀ = Pu * S.b1.Mctrl i j * Puᵀ := by
          simp only [Matrix.zero_mul, Matrix.mul_zero, transpose_zero, zero_add]
        have hSx_cov : (Px * gammaMat sys) * g₀.covs i * (Px * gammaMat sys)ᵀ +
            (Px * gammaMat sys) * (S.b1.Yctrl i j)ᵀ * (Px * huMat sys)ᵀ +
            (Px * huMat sys) * S.b1.Yctrl i j * (Px * gammaMat sys)ᵀ +
            (Px * huMat sys) * S.b1.Mctrl i j * (Px * huMat sys)ᵀ =
            Px * S.b1.SigmaTraj i j * Pxᵀ := by
          rw [hSigTraj i j]
          simp only [transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        have hSu_mean : (0 : Matrix (Fin m) (Fin n) ℝ).toEuclideanLin (g₀.means i) +
            Pu.toEuclideanLin (S.b1.uBar i j) + 0 = Pu.toEuclideanLin (S.b1.uBar i j) := by simp
        have hSx_mean : (Px * gammaMat sys).toEuclideanLin (g₀.means i) +
            (Px * huMat sys).toEuclideanLin (S.b1.uBar i j) + (-cost.xRef k.castSucc) =
            Px.toEuclideanLin ((gammaMat sys).toEuclideanLin (g₀.means i) +
              (huMat sys).toEuclideanLin (S.b1.uBar i j)) - cost.xRef k.castSucc := by
          rw [toEuclideanLin_mul_eq Px (gammaMat sys), toEuclideanLin_mul_eq Px (huMat sys),
            map_add, sub_eq_add_neg]
        rw [hSu_cov] at hSu_psd hSu_law; rw [hSu_mean] at hSu_law
        rw [hSx_cov] at hSx_psd hSx_law; rw [hSx_mean] at hSx_law
        have hint_u := integrable_weightedNormSq_comp_gaussian (cost.R k) hgu_meas _ _ hSu_law
        have hint_x := integrable_weightedNormSq_comp_gaussian (cost.Q k.castSucc) hgx_meas _ _
          hSx_law
        have hR_symm : (cost.R k).IsSymm := isHermitian_iff_isSymm.mp (cost.posDef_R k).isHermitian
        have hQ_symm : (cost.Q k.castSucc).IsSymm :=
          isHermitian_iff_isSymm.mp (cost.posSemidef_Q k.castSucc).isHermitian
        rw [hstep_eq, integral_add hint_u hint_x,
          ← integral_map hgu_meas.aemeasurable (continuous_weightedNormSq _).aestronglyMeasurable,
          ← integral_map hgx_meas.aemeasurable (continuous_weightedNormSq _).aestronglyMeasurable]
        change ∫ z, weightedNormSq (cost.R k) z ∂(μ_ij i j).map gu +
          ∫ z, weightedNormSq (cost.Q k.castSucc) z ∂(μ_ij i j).map gx = _
        rw [hSu_law, hSx_law, integral_weightedNormSq_multivariateGaussian hR_symm _ hSu_psd,
          integral_weightedNormSq_multivariateGaussian hQ_symm _ hSx_psd, stepConvexStageCost_def]
        dsimp only [Pu, Px]
        simp only [weightedNormSq_smul_left, Matrix.smul_mul, trace_smul, smul_eq_mul,
          Matrix.mul_assoc]
        field_simp [(hκ k).ne']; ring
    simp_rw [hbranch_cost]
    have hpull : (∑ i : Fin r, ∑ j : Fin q, S.lamTilde i j *
        (κ k * stepConvexStageCost sys cost κ k (g₀.means i) (S.b1.uBar i j)
          (S.b1.Mctrl i j) (S.b1.SigmaTraj i j))) =
        κ k * ∑ i : Fin r, ∑ j : Fin q, S.lamTilde i j *
          stepConvexStageCost sys cost κ k (g₀.means i) (S.b1.uBar i j)
            (S.b1.Mctrl i j) (S.b1.SigmaTraj i j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hstep k) (hκ k).le

/-- **Direct Deterministic Policy Extraction under Tight Schur Slack**: when
`stepSchurSlack (g₀.covs i) (S.b1.Mctrl i j) (S.b1.Yctrl i j) = 0` for all `(i, j)`,
`L i j = S.b1.Yctrl i j * (g₀.covs i)⁻¹` yields a feasible deterministic-branch
`gmmPolicyKernel`. -/
theorem isStepCostGmmPolicyFeasible_gmmPolicyKernel_of_tight {sys : LinearDynamics N n m}
    {cost : QuadraticCost N n m} {κ : Fin N → ℝ} (hκ : ∀ k, 0 < κ k)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {gd : GaussianMixture t n}
    {S : StepBilinearVars N n m r q t} (hS : IsStepBilinearFeasible sys cost κ g₀ gd S)
    (htight : ∀ i j, stepSchurSlack (g₀.covs i) (S.b1.Mctrl i j) (S.b1.Yctrl i j) = 0) :
    let lam := extractModeTransition g₀ S.lamTilde
    let L := fun i j ↦ S.b1.Yctrl i j * (g₀.covs i)⁻¹
    IsStepCostGmmPolicyFeasible sys cost κ g₀ (stepTerminalGmm hS)
        (gmmPolicyKernel g₀ lam S.b1.uBar L) ∧
      gmmWassersteinSq (stepTerminalGmm hS) gd ≤ stepBilinearObj S := by
  intro lam L
  have hW0 : (fun i j ↦ stepSchurSlack (g₀.covs i) (S.b1.Mctrl i j) (S.b1.Yctrl i j)) = 0 := by
    ext i j a b; simp [htight i j]
  have hmain := isStepCostGmmPolicyFeasible_gmmNoisyPolicyKernel hκ hg₀ hS
  dsimp only at hmain; rwa [hW0, gmmNoisyPolicyKernel_zero] at hmain

end HelperPolicy

end Papers.arxiv_2501_02866

end
end

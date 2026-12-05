module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Mosig, Andrea Agazzi, Dario Trevisan,
   "Quantitative convergence of trained single layer neural networks to Gaussian processes",
   arXiv:2509.24544 (v1), https://arxiv.org/abs/2509.24544. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Shallow Neural Network Architecture, Parameter Gradients, and Limiting Kernels

Core carriers, shallow single-hidden-layer neural network evaluation maps, parameter-space
Fréchet derivatives, empirical hidden and neural tangent kernels, Gaussian-process (NNGP) and
limiting analytical neural tangent kernels, standard Gaussian parameter initialization, and
bounded-Lipschitz activation assumptions for `arXiv:2509.24544v1`.

## Main declarations

- **Parameter space & norms**: `ParamIdx`, `ParamSpace`, `innerWeights`, `outerWeights`,
  `mkParams`, `inner_paramSpace_eq`, `norm_paramSpace_sq`, `norm_innerWeights_le`,
  `norm_outerWeights_le`, `outerInfNorm`, `paramInfNorm`.
- **Dataset matrices & shallow network**: `datasetMatrix`, `datasetCoordVec`,
  `norm_datasetMatrix_sq`, `norm_datasetMatrix_sq_eq_sum_coordVec`,
  `norm_apply_le_norm_datasetMatrix`, `preactivation`, `shallowNet`, `shallowNetVec`.
- **Gradients, Fréchet derivative & empirical kernels**: `preactivationGrad`, `shallowNetGrad`,
  `hasFDerivAt_preactivation`, `hasFDerivAt_shallowNet`, `hiddenEmpiricalKernel`, `empiricalNTK`,
  `empiricalNTKMatrix`, `empiricalNTKTestVec`, `hiddenEmpiricalKernel_apply`,
  `hiddenEmpiricalKernel_eq_diagonal`, `empiricalNTK_eq_sum`, `posSemidef_empiricalNTKMatrix`.
- **Limiting kernels & initialization**: `preactKernel`, `pairPreactCov`,
  `posSemidef_pairPreactCov`, `nngpKernel`, `limitingNTK`, `nngpKernelMatrix`,
  `limitingNTKMatrix`, `limitingNTKTestVec`, `pairPreactMap`, `map_pairPreactMap_stdGaussian`,
  `posSemidef_nngpKernelMatrix`, `posSemidef_limitingNTKMatrix`, `gaussianInitMeasure`,
  `funcSupNorm`, `funcLipConst`, `IsBoundedLipActivation`.

## Source correspondence

- `versione_finale.tex` (`arXiv:2509.24544v1`):
  - Subsection `\label{subseq:notation}`: `ParamSpace`, `innerWeights`, `outerWeights`,
    `preactivation`, `shallowNet`, `shallowNetVec`, `preactKernel`, `pairPreactCov`, `nngpKernel`,
    `empiricalNTK`, `hiddenEmpiricalKernel`, `limitingNTK`.
  - Assumptions 1 and 3:
    `gaussianInitMeasure`, `funcSupNorm`, `funcLipConst`, `IsBoundedLipActivation`.
  - Lemma B.2: `hasFDerivAt_shallowNet`, `innerWeights_shallowNetGrad_apply`,
    `outerWeights_shallowNetGrad_apply`, `hiddenEmpiricalKernel_apply`,
    `hiddenEmpiricalKernel_eq_diagonal`, `empiricalNTK_eq_sum`.

## Formalization Notes

None in this module (in Lemma B.2 equation `(1405)`, the display notation writes
`\in ℝ^{n₀}` for the `n₀ × n₁` matrix `\nabla_{θ^{(0)}} f(x, θ)`, whose componentwise partial
derivatives are stated explicitly in the proof `(2178)`–`(2180)` and formalized on
`Matrix (Fin n₀) (Fin n₁) ℝ`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Matrix.Norms.Frobenius RealInnerProductSpace NNReal

namespace Papers.arxiv_2509_24544

/-! ### Parameter Space, Projections, Norms, and Sup-Norms -/

/-- Index type `(Fin n₀ × Fin n₁) ⊕ Fin n₁` of total dimension `N = n₀ * n₁ + n₁` for the inner
and outer weights of a shallow network of input dimension `n₀` and hidden width `n₁`. -/
abbrev ParamIdx (n₀ n₁ : ℕ) : Type := (Fin n₀ × Fin n₁) ⊕ Fin n₁

/-- Euclidean parameter space `ℝ^N` (`N = n₀ * n₁ + n₁`) of a shallow neural network. -/
abbrev ParamSpace (n₀ n₁ : ℕ) : Type := EuclideanSpace ℝ (ParamIdx n₀ n₁)

section ParamSpaceAPI

variable {n₀ n₁ : ℕ}

/-- Inner-layer weight matrix `θ^{(0)} ∈ ℝ^{n₀ × n₁}` extracted from `θ : ParamSpace n₀ n₁`. -/
def innerWeights (θ : ParamSpace n₀ n₁) : Matrix (Fin n₀) (Fin n₁) ℝ :=
  Matrix.of fun u v ↦ θ.ofLp (Sum.inl (u, v))

/-- Outer-layer weight vector `θ^{(1)} ∈ ℝ^{n₁}` extracted from `θ : ParamSpace n₀ n₁`. -/
def outerWeights (θ : ParamSpace n₀ n₁) : EuclideanSpace ℝ (Fin n₁) :=
  WithLp.toLp 2 fun v ↦ θ.ofLp (Sum.inr v)

/-- Parameter vector `(W, a) ∈ ParamSpace n₀ n₁` assembled from inner weights `W` and outer
weights `a`. -/
def mkParams (W : Matrix (Fin n₀) (Fin n₁) ℝ) (a : EuclideanSpace ℝ (Fin n₁)) : ParamSpace n₀ n₁ :=
  WithLp.toLp 2 fun idx ↦ match idx with | Sum.inl (u, v) => W u v | Sum.inr v => a.ofLp v

theorem innerWeights_def (θ : ParamSpace n₀ n₁) :
    innerWeights θ = Matrix.of fun u v ↦ θ.ofLp (Sum.inl (u, v)) := by rfl
theorem outerWeights_def (θ : ParamSpace n₀ n₁) :
    outerWeights θ = WithLp.toLp 2 fun v ↦ θ.ofLp (Sum.inr v) := by rfl
theorem mkParams_def (W : Matrix (Fin n₀) (Fin n₁) ℝ) (a : EuclideanSpace ℝ (Fin n₁)) :
    mkParams W a = WithLp.toLp 2 fun idx ↦
      match idx with | Sum.inl (u, v) => W u v | Sum.inr v => a.ofLp v := by rfl

@[simp] theorem innerWeights_apply (θ : ParamSpace n₀ n₁) (u : Fin n₀) (v : Fin n₁) :
    innerWeights θ u v = θ.ofLp (Sum.inl (u, v)) := by rfl
@[simp] theorem outerWeights_ofLp_apply (θ : ParamSpace n₀ n₁) (v : Fin n₁) :
    (outerWeights θ).ofLp v = θ.ofLp (Sum.inr v) := by rfl
@[simp] theorem mkParams_ofLp_inl (W : Matrix (Fin n₀) (Fin n₁) ℝ)
    (a : EuclideanSpace ℝ (Fin n₁)) (u : Fin n₀) (v : Fin n₁) :
    (mkParams W a).ofLp (Sum.inl (u, v)) = W u v := by rfl
@[simp] theorem mkParams_ofLp_inr (W : Matrix (Fin n₀) (Fin n₁) ℝ)
    (a : EuclideanSpace ℝ (Fin n₁)) (v : Fin n₁) :
    (mkParams W a).ofLp (Sum.inr v) = a.ofLp v := by rfl
@[simp] theorem innerWeights_mkParams (W : Matrix (Fin n₀) (Fin n₁) ℝ)
    (a : EuclideanSpace ℝ (Fin n₁)) : innerWeights (mkParams W a) = W := by ext u v; rfl
@[simp] theorem outerWeights_mkParams (W : Matrix (Fin n₀) (Fin n₁) ℝ)
    (a : EuclideanSpace ℝ (Fin n₁)) : outerWeights (mkParams W a) = a := by ext v; rfl
@[simp] theorem mkParams_innerWeights_outerWeights (θ : ParamSpace n₀ n₁) :
    mkParams (innerWeights θ) (outerWeights θ) = θ := by ext (⟨u, v⟩ | v) <;> rfl

@[simp] theorem innerWeights_zero : innerWeights (0 : ParamSpace n₀ n₁) = 0 := by ext u v; rfl
@[simp] theorem outerWeights_zero : outerWeights (0 : ParamSpace n₀ n₁) = 0 := by ext v; rfl
@[simp] theorem mkParams_zero :
    mkParams (0 : Matrix (Fin n₀) (Fin n₁) ℝ) (0 : EuclideanSpace ℝ (Fin n₁)) = 0 := by
  ext (⟨u, v⟩ | v) <;> rfl
@[simp] theorem innerWeights_neg (θ : ParamSpace n₀ n₁) :
    innerWeights (-θ) = -innerWeights θ := by ext u v; rfl
@[simp] theorem outerWeights_neg (θ : ParamSpace n₀ n₁) :
    outerWeights (-θ) = -outerWeights θ := by ext v; rfl
@[simp] theorem mkParams_neg (W : Matrix (Fin n₀) (Fin n₁) ℝ) (a : EuclideanSpace ℝ (Fin n₁)) :
    mkParams (-W) (-a) = -mkParams W a := by ext (⟨u, v⟩ | v) <;> rfl
@[simp] theorem innerWeights_add (θ θ' : ParamSpace n₀ n₁) :
    innerWeights (θ + θ') = innerWeights θ + innerWeights θ' := by ext u v; rfl
@[simp] theorem innerWeights_sub (θ θ' : ParamSpace n₀ n₁) :
    innerWeights (θ - θ') = innerWeights θ - innerWeights θ' := by ext u v; rfl
@[simp] theorem innerWeights_smul (c : ℝ) (θ : ParamSpace n₀ n₁) :
    innerWeights (c • θ) = c • innerWeights θ := by ext u v; rfl
@[simp] theorem outerWeights_add (θ θ' : ParamSpace n₀ n₁) :
    outerWeights (θ + θ') = outerWeights θ + outerWeights θ' := by ext v; rfl
@[simp] theorem outerWeights_sub (θ θ' : ParamSpace n₀ n₁) :
    outerWeights (θ - θ') = outerWeights θ - outerWeights θ' := by ext v; rfl
@[simp] theorem outerWeights_smul (c : ℝ) (θ : ParamSpace n₀ n₁) :
    outerWeights (c • θ) = c • outerWeights θ := by ext v; rfl
@[simp] theorem mkParams_add (W W' : Matrix (Fin n₀) (Fin n₁) ℝ)
    (a a' : EuclideanSpace ℝ (Fin n₁)) :
    mkParams (W + W') (a + a') = mkParams W a + mkParams W' a' := by ext (⟨u, v⟩ | v) <;> rfl
@[simp] theorem mkParams_sub (W W' : Matrix (Fin n₀) (Fin n₁) ℝ)
    (a a' : EuclideanSpace ℝ (Fin n₁)) :
    mkParams (W - W') (a - a') = mkParams W a - mkParams W' a' := by ext (⟨u, v⟩ | v) <;> rfl
@[simp] theorem mkParams_smul (c : ℝ) (W : Matrix (Fin n₀) (Fin n₁) ℝ)
    (a : EuclideanSpace ℝ (Fin n₁)) :
    mkParams (c • W) (c • a) = c • mkParams W a := by ext (⟨u, v⟩ | v) <;> rfl

/-- Continuity of the inner-weight projection `innerWeights`. -/
@[fun_prop] theorem continuous_innerWeights : Continuous (innerWeights (n₀ := n₀) (n₁ := n₁)) :=
  continuous_pi fun u ↦ continuous_pi fun v ↦
    (continuous_apply (Sum.inl (u, v))).comp (PiLp.continuous_ofLp 2 _)

/-- Measurability of the inner-weight projection `innerWeights`. -/
@[fun_prop] theorem measurable_innerWeights : Measurable (innerWeights (n₀ := n₀) (n₁ := n₁)) :=
  continuous_innerWeights.measurable

/-- Continuity of the outer-weight projection `outerWeights`. -/
@[fun_prop] theorem continuous_outerWeights : Continuous (outerWeights (n₀ := n₀) (n₁ := n₁)) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun v ↦
    (continuous_apply (Sum.inr v)).comp (PiLp.continuous_ofLp 2 _)

/-- Measurability of the outer-weight projection `outerWeights`. -/
@[fun_prop] theorem measurable_outerWeights : Measurable (outerWeights (n₀ := n₀) (n₁ := n₁)) :=
  continuous_outerWeights.measurable

/-- Continuity of `mkParams` on `Matrix (Fin n₀) (Fin n₁) ℝ × EuclideanSpace ℝ (Fin n₁)`. -/
@[fun_prop] theorem continuous_mkParams :
    Continuous (fun p : Matrix (Fin n₀) (Fin n₁) ℝ × EuclideanSpace ℝ (Fin n₁) ↦
      mkParams p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
  rcases idx with ⟨u, v⟩ | v
  · exact (continuous_apply v).comp ((continuous_apply u).comp continuous_fst)
  · exact ((continuous_apply v).comp (PiLp.continuous_ofLp 2 _)).comp continuous_snd

/-- Measurability of `mkParams` on `Matrix (Fin n₀) (Fin n₁) ℝ × EuclideanSpace ℝ (Fin n₁)`. -/
@[fun_prop] theorem measurable_mkParams :
    Measurable (fun p : Matrix (Fin n₀) (Fin n₁) ℝ × EuclideanSpace ℝ (Fin n₁) ↦
      mkParams p.1 p.2) :=
  continuous_mkParams.measurable

private lemma frobenius_norm_sq_eq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  have hnn : ‖A‖₊ ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖₊ ^ 2 := by
    rw [Matrix.frobenius_nnNorm_def, ← NNReal.sqrt_eq_rpow, NNReal.sq_sqrt]
    simp_rw [NNReal.rpow_two]
  simpa only [NNReal.coe_pow, coe_nnNorm, NNReal.coe_sum, Real.norm_eq_abs, sq_abs] using
    congrArg ((↑) : ℝ≥0 → ℝ) hnn

/-- Orthogonal decomposition of the Euclidean inner product on `ParamSpace n₀ n₁`. -/
theorem inner_paramSpace_eq (θ θ' : ParamSpace n₀ n₁) :
    ⟪θ, θ'⟫ = (∑ u : Fin n₀, ∑ v : Fin n₁, innerWeights θ u v * innerWeights θ' u v) +
      ⟪outerWeights θ, outerWeights θ'⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  congr 1
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ mul_comm _ _

/-- Parseval identity decomposing the squared Euclidean norm on `ParamSpace n₀ n₁`. -/
theorem norm_paramSpace_sq (θ : ParamSpace n₀ n₁) :
    ‖θ‖ ^ 2 = ‖innerWeights θ‖ ^ 2 + ‖outerWeights θ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_paramSpace_eq, real_inner_self_eq_norm_sq,
    frobenius_norm_sq_eq]
  simp_rw [sq]

/-- The Frobenius norm of `innerWeights θ` is bounded by `‖θ‖`. -/
theorem norm_innerWeights_le (θ : ParamSpace n₀ n₁) : ‖innerWeights θ‖ ≤ ‖θ‖ := by
  nlinarith [norm_paramSpace_sq θ, sq_nonneg ‖outerWeights θ‖, norm_nonneg (innerWeights θ),
    norm_nonneg θ]

/-- The Euclidean norm of `outerWeights θ` is bounded by `‖θ‖`. -/
theorem norm_outerWeights_le (θ : ParamSpace n₀ n₁) : ‖outerWeights θ‖ ≤ ‖θ‖ := by
  nlinarith [norm_paramSpace_sq θ, sq_nonneg ‖innerWeights θ‖, norm_nonneg (outerWeights θ),
    norm_nonneg θ]

/-- Coordinatewise `ℓ^∞` norm on `EuclideanSpace ℝ (Fin n₁)`, equal to `0` when `n₁ = 0`. -/
def outerInfNorm (a : EuclideanSpace ℝ (Fin n₁)) : ℝ :=
  ((Finset.univ.sup fun v : Fin n₁ ↦ ‖a.ofLp v‖₊ : ℝ≥0) : ℝ)

/-- Coordinatewise `ℓ^∞` norm on `ParamSpace n₀ n₁`, equal to `0` when `ParamIdx n₀ n₁` is empty. -/
def paramInfNorm (θ : ParamSpace n₀ n₁) : ℝ :=
  ((Finset.univ.sup fun idx : ParamIdx n₀ n₁ ↦ ‖θ.ofLp idx‖₊ : ℝ≥0) : ℝ)

theorem outerInfNorm_def (a : EuclideanSpace ℝ (Fin n₁)) :
    outerInfNorm a = ((Finset.univ.sup fun v : Fin n₁ ↦ ‖a.ofLp v‖₊ : ℝ≥0) : ℝ) := by rfl

theorem paramInfNorm_def (θ : ParamSpace n₀ n₁) :
    paramInfNorm θ = ((Finset.univ.sup fun idx : ParamIdx n₀ n₁ ↦ ‖θ.ofLp idx‖₊ : ℝ≥0) : ℝ) := by
  rfl

theorem outerInfNorm_nonneg (a : EuclideanSpace ℝ (Fin n₁)) : 0 ≤ outerInfNorm a :=
  NNReal.coe_nonneg _

theorem abs_ofLp_le_outerInfNorm (a : EuclideanSpace ℝ (Fin n₁)) (v : Fin n₁) :
    |a.ofLp v| ≤ outerInfNorm a := by
  exact_mod_cast Finset.le_sup (f := fun w : Fin n₁ ↦ ‖a.ofLp w‖₊) (Finset.mem_univ v)

theorem outerInfNorm_le_iff {a : EuclideanSpace ℝ (Fin n₁)} {B : ℝ} (hB : 0 ≤ B) :
    outerInfNorm a ≤ B ↔ ∀ v : Fin n₁, |a.ofLp v| ≤ B := by
  lift B to ℝ≥0 using hB
  rw [outerInfNorm_def, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact ⟨fun h v ↦ by exact_mod_cast h v (Finset.mem_univ v), fun h v _ ↦ by exact_mod_cast h v⟩

theorem outerInfNorm_le_norm (a : EuclideanSpace ℝ (Fin n₁)) : outerInfNorm a ≤ ‖a‖ := by
  rw [outerInfNorm_le_iff (norm_nonneg a)]
  intro v; simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le a v

theorem outerInfNorm_sub_le (a b : EuclideanSpace ℝ (Fin n₁)) :
    outerInfNorm (a - b) ≤ outerInfNorm a + outerInfNorm b := by
  rw [outerInfNorm_le_iff (add_nonneg (outerInfNorm_nonneg a) (outerInfNorm_nonneg b))]
  exact fun v ↦ (abs_sub _ _).trans
    (add_le_add (abs_ofLp_le_outerInfNorm a v) (abs_ofLp_le_outerInfNorm b v))

theorem paramInfNorm_nonneg (θ : ParamSpace n₀ n₁) : 0 ≤ paramInfNorm θ := NNReal.coe_nonneg _

theorem abs_ofLp_le_paramInfNorm (θ : ParamSpace n₀ n₁) (idx : ParamIdx n₀ n₁) :
    |θ.ofLp idx| ≤ paramInfNorm θ := by
  exact_mod_cast Finset.le_sup (f := fun j : ParamIdx n₀ n₁ ↦ ‖θ.ofLp j‖₊) (Finset.mem_univ idx)

theorem paramInfNorm_le_iff {θ : ParamSpace n₀ n₁} {B : ℝ} (hB : 0 ≤ B) :
    paramInfNorm θ ≤ B ↔ ∀ idx : ParamIdx n₀ n₁, |θ.ofLp idx| ≤ B := by
  lift B to ℝ≥0 using hB
  rw [paramInfNorm_def, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact ⟨fun h idx ↦ by exact_mod_cast h idx (Finset.mem_univ idx),
    fun h idx _ ↦ by exact_mod_cast h idx⟩

theorem paramInfNorm_le_norm (θ : ParamSpace n₀ n₁) : paramInfNorm θ ≤ ‖θ‖ := by
  rw [paramInfNorm_le_iff (norm_nonneg θ)]
  intro idx; simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le θ idx

theorem outerInfNorm_outerWeights_le_paramInfNorm (θ : ParamSpace n₀ n₁) :
    outerInfNorm (outerWeights θ) ≤ paramInfNorm θ :=
  (outerInfNorm_le_iff (paramInfNorm_nonneg θ)).mpr fun v ↦ abs_ofLp_le_paramInfNorm θ (Sum.inr v)

/-! ### Dataset Helpers, Preactivation, and Shallow Neural Network -/

/-- Training-input matrix `𝒳 ∈ ℝ^{n₀ × n}` whose columns are the training inputs `𝒳 i`. -/
def datasetMatrix {n : ℕ} (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) : Matrix (Fin n₀) (Fin n) ℝ :=
  Matrix.of fun u i ↦ (𝒳 i).ofLp u

/-- Vector `(x₁_u, …, x_n_u) ∈ ℝ^n` collecting the `u`-th coordinate across the training set. -/
def datasetCoordVec {n : ℕ} (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (u : Fin n₀) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (𝒳 i).ofLp u

theorem datasetMatrix_def {n : ℕ} (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    datasetMatrix 𝒳 = Matrix.of fun u i ↦ (𝒳 i).ofLp u := by rfl

theorem datasetCoordVec_def {n : ℕ} (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (u : Fin n₀) :
    datasetCoordVec 𝒳 u = WithLp.toLp 2 fun i ↦ (𝒳 i).ofLp u := by rfl

@[simp] theorem datasetMatrix_apply {n : ℕ} (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (u : Fin n₀) (i : Fin n) : datasetMatrix 𝒳 u i = (𝒳 i).ofLp u := by rfl

@[simp] theorem datasetCoordVec_ofLp_apply {n : ℕ} (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (u : Fin n₀) (i : Fin n) : (datasetCoordVec 𝒳 u).ofLp i = (𝒳 i).ofLp u := by rfl

/-- Squared Frobenius norm of `datasetMatrix 𝒳` as the sum of squared norms of training inputs. -/
theorem norm_datasetMatrix_sq {n : ℕ} (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    ‖datasetMatrix 𝒳‖ ^ 2 = ∑ i : Fin n, ‖𝒳 i‖ ^ 2 := by
  rw [frobenius_norm_sq_eq, Finset.sum_comm]
  simp_rw [EuclideanSpace.real_norm_sq_eq, datasetMatrix_apply]

/-- Squared Frobenius norm of `datasetMatrix 𝒳` as the sum of squared norms of coordinate rows. -/
theorem norm_datasetMatrix_sq_eq_sum_coordVec {n : ℕ} (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    ‖datasetMatrix 𝒳‖ ^ 2 = ∑ u : Fin n₀, ‖datasetCoordVec 𝒳 u‖ ^ 2 := by
  rw [frobenius_norm_sq_eq]
  simp_rw [EuclideanSpace.real_norm_sq_eq, datasetMatrix_apply, datasetCoordVec_ofLp_apply]

/-- Every training input has Euclidean norm bounded by the Frobenius norm of `datasetMatrix 𝒳`. -/
theorem norm_apply_le_norm_datasetMatrix {n : ℕ} (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (i : Fin n) : ‖𝒳 i‖ ≤ ‖datasetMatrix 𝒳‖ := by
  have hle : ‖𝒳 i‖ ^ 2 ≤ ‖datasetMatrix 𝒳‖ ^ 2 := by
    rw [norm_datasetMatrix_sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖𝒳 j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (𝒳 i), norm_nonneg (datasetMatrix 𝒳)]

/-- Preactivation `h_v(x; θ) = n₀^{-1/2} ∑_u x_u θ^{(0)}_{u v}` of hidden neuron `v`. -/
noncomputable def preactivation (x : EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁)
    (v : Fin n₁) : ℝ :=
  (Real.sqrt (n₀ : ℝ))⁻¹ * ∑ u : Fin n₀, x.ofLp u * innerWeights θ u v

/-- Output `f(x; θ) = n₁^{-1/2} ∑_v Φ(h_v(x; θ)) θ^{(1)}_v` of the shallow neural network. -/
noncomputable def shallowNet (Φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) : ℝ :=
  (Real.sqrt (n₁ : ℝ))⁻¹ * ∑ v : Fin n₁, Φ (preactivation x θ v) * (outerWeights θ).ofLp v

/-- Vector `(f(x₁; θ), …, f(x_n; θ)) ∈ ℝ^n` of network outputs across a dataset `𝒳`. -/
noncomputable def shallowNetVec {n : ℕ} (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ shallowNet Φ (𝒳 i) θ

theorem preactivation_def (x : EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) (v : Fin n₁) :
    preactivation x θ v =
      (Real.sqrt (n₀ : ℝ))⁻¹ * ∑ u : Fin n₀, x.ofLp u * innerWeights θ u v := by rfl
theorem shallowNet_def (Φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    shallowNet Φ x θ =
      (Real.sqrt (n₁ : ℝ))⁻¹ * ∑ v : Fin n₁, Φ (preactivation x θ v) * (outerWeights θ).ofLp v := by
  rfl
theorem shallowNetVec_def {n : ℕ} (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) :
    shallowNetVec Φ 𝒳 θ = WithLp.toLp 2 fun i ↦ shallowNet Φ (𝒳 i) θ := by rfl

@[simp] theorem shallowNetVec_ofLp_apply {n : ℕ} (Φ : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) (i : Fin n) :
    (shallowNetVec Φ 𝒳 θ).ofLp i = shallowNet Φ (𝒳 i) θ := by rfl

@[fun_prop] theorem continuous_preactivation (x : EuclideanSpace ℝ (Fin n₀)) (v : Fin n₁) :
    Continuous (fun θ : ParamSpace n₀ n₁ ↦ preactivation x θ v) := by
  unfold preactivation; fun_prop

@[fun_prop] theorem measurable_preactivation (x : EuclideanSpace ℝ (Fin n₀)) (v : Fin n₁) :
    Measurable (fun θ : ParamSpace n₀ n₁ ↦ preactivation x θ v) :=
  (continuous_preactivation x v).measurable

theorem continuous_shallowNet {Φ : ℝ → ℝ} (hΦ : Continuous Φ) (x : EuclideanSpace ℝ (Fin n₀)) :
    Continuous (shallowNet Φ x : ParamSpace n₀ n₁ → ℝ) := by
  unfold shallowNet; fun_prop

theorem measurable_shallowNet {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (x : EuclideanSpace ℝ (Fin n₀)) :
    Measurable (shallowNet Φ x : ParamSpace n₀ n₁ → ℝ) := by
  unfold shallowNet; fun_prop

theorem continuous_shallowNetVec {n : ℕ} {Φ : ℝ → ℝ} (hΦ : Continuous Φ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    Continuous (shallowNetVec Φ 𝒳 : ParamSpace n₀ n₁ → EuclideanSpace ℝ (Fin n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_shallowNet hΦ (𝒳 i))

theorem measurable_shallowNetVec {n : ℕ} {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    Measurable (shallowNetVec Φ 𝒳 : ParamSpace n₀ n₁ → EuclideanSpace ℝ (Fin n)) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦
    measurable_shallowNet hΦ (𝒳 i))

/-! ### Parameter Gradients, Fréchet Derivative, and Empirical Kernels -/

/-- Inner-weight gradient matrix `\nabla_{θ^{(0)}} h_v(x; θ)` of hidden preactivation `v`. -/
noncomputable def preactivationGrad (n₁ : ℕ) (x : EuclideanSpace ℝ (Fin n₀)) (v : Fin n₁) :
    Matrix (Fin n₀) (Fin n₁) ℝ :=
  Matrix.of fun u w ↦ if w = v then (Real.sqrt (n₀ : ℝ))⁻¹ * x.ofLp u else 0

/-- Full parameter gradient `\nabla_θ f(x; θ) ∈ ParamSpace n₀ n₁` of the shallow network. -/
noncomputable def shallowNetGrad (Φ Φ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) : ParamSpace n₀ n₁ :=
  mkParams
    (Matrix.of fun u v ↦
      (Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ * x.ofLp u *
        Φ' (preactivation x θ v) * (outerWeights θ).ofLp v)
    (WithLp.toLp 2 fun v ↦ (Real.sqrt (n₁ : ℝ))⁻¹ * Φ (preactivation x θ v))

theorem preactivationGrad_def (n₁ : ℕ) (x : EuclideanSpace ℝ (Fin n₀)) (v : Fin n₁) :
    preactivationGrad n₁ x v =
      Matrix.of fun u w ↦ if w = v then (Real.sqrt (n₀ : ℝ))⁻¹ * x.ofLp u else 0 := by rfl

theorem shallowNetGrad_def (Φ Φ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    shallowNetGrad Φ Φ' x θ = mkParams
      (Matrix.of fun u v ↦ (Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ * x.ofLp u *
        Φ' (preactivation x θ v) * (outerWeights θ).ofLp v)
      (WithLp.toLp 2 fun v ↦ (Real.sqrt (n₁ : ℝ))⁻¹ * Φ (preactivation x θ v)) := by rfl

@[simp] theorem preactivationGrad_apply (n₁ : ℕ) (x : EuclideanSpace ℝ (Fin n₀)) (v : Fin n₁)
    (u : Fin n₀) (w : Fin n₁) :
    preactivationGrad n₁ x v u w = if w = v then (Real.sqrt (n₀ : ℝ))⁻¹ * x.ofLp u else 0 := by rfl

/-- Inner-weight coordinate of `shallowNetGrad Φ Φ' x θ`. -/
@[simp] theorem shallowNetGrad_ofLp_inl (Φ Φ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) (u : Fin n₀) (v : Fin n₁) :
    (shallowNetGrad Φ Φ' x θ).ofLp (Sum.inl (u, v)) =
      (Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ * x.ofLp u *
        Φ' (preactivation x θ v) * (outerWeights θ).ofLp v := by rfl

/-- Outer-weight coordinate of `shallowNetGrad Φ Φ' x θ`. -/
@[simp] theorem shallowNetGrad_ofLp_inr (Φ Φ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) (v : Fin n₁) :
    (shallowNetGrad Φ Φ' x θ).ofLp (Sum.inr v) =
      (Real.sqrt (n₁ : ℝ))⁻¹ * Φ (preactivation x θ v) := by rfl

/-- Inner-weight component of `shallowNetGrad Φ Φ' x θ`. -/
theorem innerWeights_shallowNetGrad_apply (Φ Φ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) (u : Fin n₀) (v : Fin n₁) :
    innerWeights (shallowNetGrad Φ Φ' x θ) u v =
      (Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ * x.ofLp u *
        Φ' (preactivation x θ v) * (outerWeights θ).ofLp v := by rfl

/-- Outer-weight component of `shallowNetGrad Φ Φ' x θ`. -/
theorem outerWeights_shallowNetGrad_apply (Φ Φ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) (v : Fin n₁) :
    (outerWeights (shallowNetGrad Φ Φ' x θ)).ofLp v =
      (Real.sqrt (n₁ : ℝ))⁻¹ * Φ (preactivation x θ v) := by rfl

/-- Riesz representation of `preactivation x θ v` as an inner product on `ParamSpace n₀ n₁`. -/
theorem inner_mkParams_preactivationGrad (x : EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁)
    (v : Fin n₁) : ⟪mkParams (preactivationGrad n₁ x v) 0, θ⟫ = preactivation x θ v := by
  rw [inner_paramSpace_eq, innerWeights_mkParams, outerWeights_mkParams, inner_zero_left, add_zero,
    preactivation_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [preactivationGrad_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, mul_assoc]

/-- Fréchet derivative of `θ ↦ preactivation x θ v` on `ParamSpace n₀ n₁`. -/
theorem hasFDerivAt_preactivation (x : EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁)
    (v : Fin n₁) :
    HasFDerivAt (fun θ' ↦ preactivation x θ' v)
      (innerSL ℝ (mkParams (preactivationGrad n₁ x v) 0)) θ := by
  have hfun : (fun θ' : ParamSpace n₀ n₁ ↦ preactivation x θ' v) =
      ⇑(innerSL ℝ (mkParams (preactivationGrad n₁ x v) 0)) := by
    ext θ'; exact (inner_mkParams_preactivationGrad x θ' v).symm
  rw [hfun]; exact (innerSL ℝ (mkParams (preactivationGrad n₁ x v) 0)).hasFDerivAt

private lemma inner_mkParams_single_outer (θ : ParamSpace n₀ n₁) (v : Fin n₁) :
    ⟪mkParams (0 : Matrix (Fin n₀) (Fin n₁) ℝ) (EuclideanSpace.single v 1), θ⟫ =
      (outerWeights θ).ofLp v := by
  rw [inner_paramSpace_eq, innerWeights_mkParams, outerWeights_mkParams,
    EuclideanSpace.inner_single_left]
  simp

private lemma hasFDerivAt_outerWeights_apply (θ : ParamSpace n₀ n₁) (v : Fin n₁) :
    HasFDerivAt (fun θ' : ParamSpace n₀ n₁ ↦ (outerWeights θ').ofLp v)
      (innerSL ℝ (mkParams 0 (EuclideanSpace.single v 1))) θ := by
  have hfun : (fun θ' : ParamSpace n₀ n₁ ↦ (outerWeights θ').ofLp v) =
      ⇑(innerSL ℝ (mkParams (0 : Matrix (Fin n₀) (Fin n₁) ℝ) (EuclideanSpace.single v 1))) := by
    ext θ'; exact (inner_mkParams_single_outer θ' v).symm
  rw [hfun]; exact (innerSL ℝ (mkParams 0 (EuclideanSpace.single v 1))).hasFDerivAt

/-- Fréchet differentiability of `θ ↦ shallowNet Φ x θ` with Riesz gradient
`shallowNetGrad Φ Φ' x θ` whenever `Φ` has derivative `Φ'` everywhere. -/
theorem hasFDerivAt_shallowNet {Φ Φ' : ℝ → ℝ} (hΦ : ∀ z, HasDerivAt Φ (Φ' z) z)
    (x : EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    HasFDerivAt (shallowNet Φ x) (innerSL ℝ (shallowNetGrad Φ Φ' x θ)) θ := by
  have hterm : ∀ v : Fin n₁,
      HasFDerivAt (fun θ' ↦ Φ (preactivation x θ' v) * (outerWeights θ').ofLp v)
        (Φ (preactivation x θ v) • innerSL ℝ (mkParams 0 (EuclideanSpace.single v 1)) +
          (outerWeights θ).ofLp v • (Φ' (preactivation x θ v) •
            innerSL ℝ (mkParams (preactivationGrad n₁ x v) 0))) θ := fun v ↦
    ((hΦ (preactivation x θ v)).comp_hasFDerivAt θ (hasFDerivAt_preactivation x θ v)).fun_mul
      (hasFDerivAt_outerWeights_apply θ v)
  have hderiv : HasFDerivAt (shallowNet Φ x) _ θ :=
    (HasFDerivAt.fun_sum fun v (_ : v ∈ Finset.univ) ↦ hterm v).const_mul (Real.sqrt (n₁ : ℝ))⁻¹
  suffices h : innerSL ℝ (shallowNetGrad Φ Φ' x θ) =
      (Real.sqrt (n₁ : ℝ))⁻¹ • ∑ v : Fin n₁,
        (Φ (preactivation x θ v) • innerSL ℝ (mkParams 0 (EuclideanSpace.single v 1)) +
          (outerWeights θ).ofLp v • (Φ' (preactivation x θ v) •
            innerSL ℝ (mkParams (preactivationGrad n₁ x v) 0))) by
    exact h ▸ hderiv
  ext η
  simp only [smul_apply, sum_apply, add_apply, smul_eq_mul, innerSL_apply_apply]
  simp_rw [inner_mkParams_single_outer, inner_mkParams_preactivationGrad]
  rw [inner_paramSpace_eq, Finset.mul_sum]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, add_comm]
  have hsqrt : (Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ =
      (Real.sqrt (n₁ : ℝ))⁻¹ * (Real.sqrt (n₀ : ℝ))⁻¹ := by
    rw [Real.sqrt_mul (Nat.cast_nonneg n₁), mul_inv]
  congr 1
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      outerWeights_shallowNetGrad_apply]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [innerWeights_shallowNetGrad_apply, preactivation_def x η v, hsqrt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by ring

/-- Empirical hidden-layer kernel matrix `\tilde k(x, x'; θ) ∈ ℝ^{n₁ × n₁}`. -/
noncomputable def hiddenEmpiricalKernel (x x' : EuclideanSpace ℝ (Fin n₀))
    (_θ : ParamSpace n₀ n₁) : Matrix (Fin n₁) (Fin n₁) ℝ :=
  Matrix.of fun i j ↦
    ∑ u : Fin n₀, ∑ w : Fin n₁, preactivationGrad n₁ x i u w * preactivationGrad n₁ x' j u w

/-- Empirical neural tangent kernel `k(x, x'; θ) = ⟪∇_θ f(x; θ), ∇_θ f(x'; θ)⟫`. -/
noncomputable def empiricalNTK (Φ Φ' : ℝ → ℝ) (x x' : EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) : ℝ :=
  ⟪shallowNetGrad Φ Φ' x θ, shallowNetGrad Φ Φ' x' θ⟫

/-- Empirical NTK Gram matrix `k(𝒳, 𝒳; θ) ∈ ℝ^{n × n}` evaluated on a training set `𝒳`. -/
noncomputable def empiricalNTKMatrix {n : ℕ} (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ empiricalNTK Φ Φ' (𝒳 i) (𝒳 j) θ

/-- Empirical NTK test-to-train vector `k(x, 𝒳; θ) ∈ ℝ^n`. -/
noncomputable def empiricalNTKTestVec {n : ℕ} (Φ Φ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ empiricalNTK Φ Φ' x (𝒳 i) θ

theorem hiddenEmpiricalKernel_def (x x' : EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    hiddenEmpiricalKernel x x' θ = Matrix.of fun i j ↦ ∑ u : Fin n₀, ∑ w : Fin n₁,
      preactivationGrad n₁ x i u w * preactivationGrad n₁ x' j u w := by rfl
theorem empiricalNTK_def (Φ Φ' : ℝ → ℝ) (x x' : EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    empiricalNTK Φ Φ' x x' θ = ⟪shallowNetGrad Φ Φ' x θ, shallowNetGrad Φ Φ' x' θ⟫ := by rfl
theorem empiricalNTKMatrix_def {n : ℕ} (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) :
    empiricalNTKMatrix Φ Φ' 𝒳 θ = Matrix.of fun i j ↦ empiricalNTK Φ Φ' (𝒳 i) (𝒳 j) θ := by rfl
theorem empiricalNTKTestVec_def {n : ℕ} (Φ Φ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    empiricalNTKTestVec Φ Φ' x 𝒳 θ = WithLp.toLp 2 fun i ↦ empiricalNTK Φ Φ' x (𝒳 i) θ := by rfl

@[simp] theorem empiricalNTKMatrix_apply {n : ℕ} (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) (i j : Fin n) :
    empiricalNTKMatrix Φ Φ' 𝒳 θ i j = empiricalNTK Φ Φ' (𝒳 i) (𝒳 j) θ := by rfl
@[simp] theorem empiricalNTKTestVec_ofLp_apply {n : ℕ} (Φ Φ' : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n₀)) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) (i : Fin n) :
    (empiricalNTKTestVec Φ Φ' x 𝒳 θ).ofLp i = empiricalNTK Φ Φ' x (𝒳 i) θ := by rfl

/-- Explicit diagonal entries of the hidden empirical kernel `\tilde k(x, x'; θ)`. -/
@[simp] theorem hiddenEmpiricalKernel_apply (x x' : EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) (i j : Fin n₁) :
    hiddenEmpiricalKernel x x' θ i j =
      if i = j then (n₀ : ℝ)⁻¹ * ∑ u : Fin n₀, x.ofLp u * x'.ofLp u else 0 := by
  rw [hiddenEmpiricalKernel_def, Matrix.of_apply]
  have hsq : (Real.sqrt (n₀ : ℝ))⁻¹ * (Real.sqrt (n₀ : ℝ))⁻¹ = (n₀ : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n₀)]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, preactivationGrad_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; linear_combination x.ofLp u * x'.ofLp u * hsq
    · intro w _ hwi; simp [hwi]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [hij, ↓reduceIte, preactivationGrad_apply]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hwi : w = i
    · subst hwi; simp [hij]
    · simp [hwi]

/-- The hidden empirical kernel `\tilde k(x, x'; θ)` is diagonal. -/
theorem hiddenEmpiricalKernel_eq_diagonal (x x' : EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) :
    hiddenEmpiricalKernel x x' θ =
      Matrix.diagonal fun _ : Fin n₁ ↦ (n₀ : ℝ)⁻¹ * ∑ u : Fin n₀, x.ofLp u * x'.ofLp u := by
  ext i j; rw [hiddenEmpiricalKernel_apply, Matrix.diagonal_apply]

/-- Explicit closed-form decomposition of the empirical neural tangent kernel `k(x, x'; θ)`. -/
theorem empiricalNTK_eq_sum (Φ Φ' : ℝ → ℝ) (x x' : EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) :
    empiricalNTK Φ Φ' x x' θ =
      ((n₁ : ℝ) * (n₀ : ℝ))⁻¹ * (∑ u : Fin n₀, x.ofLp u * x'.ofLp u) *
          (∑ v : Fin n₁, Φ' (preactivation x θ v) * Φ' (preactivation x' θ v) *
            ((outerWeights θ).ofLp v) ^ 2) +
        (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, Φ (preactivation x θ v) * Φ (preactivation x' θ v) := by
  rw [empiricalNTK_def, inner_paramSpace_eq]
  have hsq₁₀ : (Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ * (Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ =
      ((n₁ : ℝ) * (n₀ : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg n₁) (Nat.cast_nonneg n₀))]
  have hsq₁ : (Real.sqrt (n₁ : ℝ))⁻¹ * (Real.sqrt (n₁ : ℝ))⁻¹ = (n₁ : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n₁)]
  congr 1
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [innerWeights_shallowNetGrad_apply]
    linear_combination x.ofLp u * x'.ofLp u * Φ' (preactivation x θ v) *
      Φ' (preactivation x' θ v) * ((outerWeights θ).ofLp v) ^ 2 * hsq₁₀
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      outerWeights_shallowNetGrad_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by
      linear_combination Φ (preactivation x θ v) * Φ (preactivation x' θ v) * hsq₁

theorem empiricalNTK_comm (Φ Φ' : ℝ → ℝ) (x x' : EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) : empiricalNTK Φ Φ' x x' θ = empiricalNTK Φ Φ' x' x θ :=
  real_inner_comm _ _

/-- Symmetry of the empirical NTK Gram matrix `empiricalNTKMatrix Φ Φ' 𝒳 θ`. -/
theorem isSymm_empiricalNTKMatrix {n : ℕ} (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) : (empiricalNTKMatrix Φ Φ' 𝒳 θ).IsSymm := by
  ext i j; exact empiricalNTK_comm Φ Φ' (𝒳 j) (𝒳 i) θ

/-- Hermitian property of `empiricalNTKMatrix Φ Φ' 𝒳 θ`. -/
theorem isHermitian_empiricalNTKMatrix {n : ℕ} (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    (empiricalNTKMatrix Φ Φ' 𝒳 θ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ)

/-- Quadratic form of `empiricalNTKMatrix Φ Φ' 𝒳 θ` as a squared Euclidean norm. -/
theorem dotProduct_empiricalNTKMatrix_mulVec {n : ℕ} (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) (c : Fin n → ℝ) :
    c ⬝ᵥ (empiricalNTKMatrix Φ Φ' 𝒳 θ *ᵥ c) =
      ‖∑ i : Fin n, c i • shallowNetGrad Φ Φ' (𝒳 i) θ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [dotProduct, mulVec, empiricalNTKMatrix_apply, empiricalNTK_def, Finset.mul_sum,
    inner_sum, real_inner_smul_left, real_inner_smul_right]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive semidefiniteness of `empiricalNTKMatrix Φ Φ' 𝒳 θ`. -/
theorem posSemidef_empiricalNTKMatrix {n : ℕ} (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    (empiricalNTKMatrix Φ Φ' 𝒳 θ).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_empiricalNTKMatrix Φ Φ' 𝒳 θ) fun c ↦ by
    rw [star_trivial, dotProduct_empiricalNTKMatrix_mulVec]; exact sq_nonneg _

end ParamSpaceAPI

/-! ### Limiting Kernels (`\mathcal K`, `k_\infty`), Gaussian Bridge, and Assumptions -/

section LimitingKernels

variable {n₀ n : ℕ}

/-- Normalized inner-product preactivation kernel `\tilde{\mathcal K}(x, x') = n₀⁻¹ ⟪x, x'⟫`. -/
noncomputable def preactKernel (x x' : EuclideanSpace ℝ (Fin n₀)) : ℝ := (n₀ : ℝ)⁻¹ * ⟪x, x'⟫

/-- Two-point preactivation covariance matrix `\mathcal T(x, x') ∈ ℝ^{2 × 2}`. -/
noncomputable def pairPreactCov (x x' : EuclideanSpace ℝ (Fin n₀)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then preactKernel x x else preactKernel x x')
    else (if j = 0 then preactKernel x' x else preactKernel x' x')

theorem preactKernel_def (x x' : EuclideanSpace ℝ (Fin n₀)) :
    preactKernel x x' = (n₀ : ℝ)⁻¹ * ⟪x, x'⟫ := by rfl
theorem pairPreactCov_def (x x' : EuclideanSpace ℝ (Fin n₀)) :
    pairPreactCov x x' = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then preactKernel x x else preactKernel x x')
      else (if j = 0 then preactKernel x' x else preactKernel x' x') := by rfl

theorem preactKernel_comm (x x' : EuclideanSpace ℝ (Fin n₀)) :
    preactKernel x x' = preactKernel x' x := by
  rw [preactKernel_def, preactKernel_def, real_inner_comm]

@[simp] theorem pairPreactCov_zero_zero (x x' : EuclideanSpace ℝ (Fin n₀)) :
    pairPreactCov x x' 0 0 = preactKernel x x := by rfl
@[simp] theorem pairPreactCov_zero_one (x x' : EuclideanSpace ℝ (Fin n₀)) :
    pairPreactCov x x' 0 1 = preactKernel x x' := by rfl
@[simp] theorem pairPreactCov_one_zero (x x' : EuclideanSpace ℝ (Fin n₀)) :
    pairPreactCov x x' 1 0 = preactKernel x' x := by rfl
@[simp] theorem pairPreactCov_one_one (x x' : EuclideanSpace ℝ (Fin n₀)) :
    pairPreactCov x x' 1 1 = preactKernel x' x' := by rfl

/-- Exact quadratic-form identity for `pairPreactCov x x'`. -/
theorem dotProduct_pairPreactCov_mulVec (x x' : EuclideanSpace ℝ (Fin n₀)) (w : Fin 2 → ℝ) :
    w ⬝ᵥ (pairPreactCov x x' *ᵥ w) = (n₀ : ℝ)⁻¹ * ‖w 0 • x + w 1 • x'‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, pairPreactCov_zero_zero,
    pairPreactCov_zero_one, pairPreactCov_one_zero, pairPreactCov_one_one, preactKernel_def,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Symmetry of `pairPreactCov x x'`. -/
theorem isSymm_pairPreactCov (x x' : EuclideanSpace ℝ (Fin n₀)) :
    (pairPreactCov x x').IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [preactKernel_comm]

/-- Hermitian property of `pairPreactCov x x'`. -/
theorem isHermitian_pairPreactCov (x x' : EuclideanSpace ℝ (Fin n₀)) :
    (pairPreactCov x x').IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_pairPreactCov x x')

/-- Positive semidefiniteness of `pairPreactCov x x'` for every `n₀ : ℕ` and `x, x'`. -/
theorem posSemidef_pairPreactCov (x x' : EuclideanSpace ℝ (Fin n₀)) :
    (pairPreactCov x x').PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_pairPreactCov x x') fun w ↦ by
    rw [star_trivial, dotProduct_pairPreactCov_mulVec]; positivity

/-- Neural network Gaussian process (NNGP) covariance kernel `\mathcal K(x, x')`. -/
noncomputable def nngpKernel (Φ : ℝ → ℝ) (x x' : EuclideanSpace ℝ (Fin n₀)) : ℝ :=
  ∫ w, Φ (w.ofLp 0) * Φ (w.ofLp 1) ∂(multivariateGaussian 0 (pairPreactCov x x'))

/-- Limiting analytical neural tangent kernel `k_\infty(x, x')`. -/
noncomputable def limitingNTK (Φ Φ' : ℝ → ℝ) (x x' : EuclideanSpace ℝ (Fin n₀)) : ℝ :=
  nngpKernel Φ x x' + preactKernel x x' *
    ∫ w, Φ' (w.ofLp 0) * Φ' (w.ofLp 1) ∂(multivariateGaussian 0 (pairPreactCov x x'))

/-- NNGP covariance matrix `\mathcal K(𝒳, 𝒳) ∈ ℝ^{n × n}` on a dataset `𝒳`. -/
noncomputable def nngpKernelMatrix (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ nngpKernel Φ (𝒳 i) (𝒳 j)

/-- Limiting analytical NTK matrix `k_\infty(𝒳, 𝒳) ∈ ℝ^{n × n}` on a dataset `𝒳`. -/
noncomputable def limitingNTKMatrix (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ limitingNTK Φ Φ' (𝒳 i) (𝒳 j)

/-- Limiting analytical NTK test-to-train vector `k_\infty(x, 𝒳) ∈ ℝ^n`. -/
noncomputable def limitingNTKTestVec (Φ Φ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ limitingNTK Φ Φ' x (𝒳 i)

theorem nngpKernel_def (Φ : ℝ → ℝ) (x x' : EuclideanSpace ℝ (Fin n₀)) :
    nngpKernel Φ x x' =
      ∫ w, Φ (w.ofLp 0) * Φ (w.ofLp 1) ∂(multivariateGaussian 0 (pairPreactCov x x')) := by rfl
theorem limitingNTK_def (Φ Φ' : ℝ → ℝ) (x x' : EuclideanSpace ℝ (Fin n₀)) :
    limitingNTK Φ Φ' x x' = nngpKernel Φ x x' + preactKernel x x' *
      ∫ w, Φ' (w.ofLp 0) * Φ' (w.ofLp 1) ∂(multivariateGaussian 0 (pairPreactCov x x')) := by rfl
theorem nngpKernelMatrix_def (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    nngpKernelMatrix Φ 𝒳 = Matrix.of fun i j ↦ nngpKernel Φ (𝒳 i) (𝒳 j) := by rfl
theorem limitingNTKMatrix_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    limitingNTKMatrix Φ Φ' 𝒳 = Matrix.of fun i j ↦ limitingNTK Φ Φ' (𝒳 i) (𝒳 j) := by rfl
theorem limitingNTKTestVec_def (Φ Φ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    limitingNTKTestVec Φ Φ' x 𝒳 = WithLp.toLp 2 fun i ↦ limitingNTK Φ Φ' x (𝒳 i) := by rfl

@[simp] theorem nngpKernelMatrix_apply (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (i j : Fin n) : nngpKernelMatrix Φ 𝒳 i j = nngpKernel Φ (𝒳 i) (𝒳 j) := by rfl
@[simp] theorem limitingNTKMatrix_apply (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (i j : Fin n) : limitingNTKMatrix Φ Φ' 𝒳 i j = limitingNTK Φ Φ' (𝒳 i) (𝒳 j) := by rfl
@[simp] theorem limitingNTKTestVec_ofLp_apply (Φ Φ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (i : Fin n) :
    (limitingNTKTestVec Φ Φ' x 𝒳).ofLp i = limitingNTK Φ Φ' x (𝒳 i) := by rfl

/-- Two-point normalized preactivation projection `g ↦ (n₀^{-1/2} ⟪x, g⟫, n₀^{-1/2} ⟪x', g⟫)`. -/
noncomputable def pairPreactMap (x x' g : EuclideanSpace ℝ (Fin n₀)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then (Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x, g⟫ else (Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x', g⟫

theorem pairPreactMap_def (x x' g : EuclideanSpace ℝ (Fin n₀)) :
    pairPreactMap x x' g = WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then (Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x, g⟫ else (Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x', g⟫ := by rfl
@[simp] theorem pairPreactMap_ofLp_zero (x x' g : EuclideanSpace ℝ (Fin n₀)) :
    (pairPreactMap x x' g).ofLp 0 = (Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x, g⟫ := by rfl
@[simp] theorem pairPreactMap_ofLp_one (x x' g : EuclideanSpace ℝ (Fin n₀)) :
    (pairPreactMap x x' g).ofLp 1 = (Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x', g⟫ := by rfl

@[fun_prop] theorem continuous_pairPreactMap (x x' : EuclideanSpace ℝ (Fin n₀)) :
    Continuous (pairPreactMap x x') := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_const.mul (continuous_const.inner continuous_id)
  · exact continuous_const.mul (continuous_const.inner continuous_id)

@[fun_prop] theorem measurable_pairPreactMap (x x' : EuclideanSpace ℝ (Fin n₀)) :
    Measurable (pairPreactMap x x') :=
  (continuous_pairPreactMap x x').measurable

/-- Pushing `stdGaussian (EuclideanSpace ℝ (Fin n₀))` forward along `pairPreactMap x x'` yields
`multivariateGaussian 0 (pairPreactCov x x')` for every `n₀ : ℕ` (including `n₀ = 0`). -/
theorem map_pairPreactMap_stdGaussian (x x' : EuclideanSpace ℝ (Fin n₀)) :
    (stdGaussian (EuclideanSpace ℝ (Fin n₀))).map (pairPreactMap x x') =
      multivariateGaussian 0 (pairPreactCov x x') := by
  apply Measure.ext_of_charFun
  ext t
  rw [MeasureTheory.charFun_apply, MeasureTheory.integral_map
    (measurable_pairPreactMap x x').aemeasurable (by fun_prop),
    charFun_multivariateGaussian (posSemidef_pairPreactCov x x') t]
  have hinner : ∀ g : EuclideanSpace ℝ (Fin n₀),
      ⟪pairPreactMap x x' g, t⟫ =
        ⟪g, (Real.sqrt (n₀ : ℝ))⁻¹ • (t.ofLp 0 • x + t.ofLp 1 • x')⟫ := fun g ↦ by
    rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_comm x g, real_inner_comm x' g]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, pairPreactMap_ofLp_zero,
      pairPreactMap_ofLp_one, RCLike.inner_apply, conj_trivial]
    ring
  simp_rw [hinner, ← MeasureTheory.charFun_apply, charFun_stdGaussian, inner_zero_right,
    Complex.ofReal_zero, zero_mul, zero_sub]
  have hnorm : ‖(Real.sqrt (n₀ : ℝ))⁻¹ • (t.ofLp 0 • x + t.ofLp 1 • x')‖ ^ 2 =
      t.ofLp ⬝ᵥ (pairPreactCov x x' *ᵥ t.ofLp) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      show ((Real.sqrt (n₀ : ℝ))⁻¹) ^ 2 = (n₀ : ℝ)⁻¹ by
        rw [sq, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n₀)],
      dotProduct_pairPreactCov_mulVec]
  rw [← Complex.ofReal_pow, hnorm, neg_div]

private def swapFin2Homeomorph : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun w := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then w.ofLp 1 else w.ofLp 0
  invFun w := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then w.ofLp 1 else w.ofLp 0
  left_inv w := by ext i; fin_cases i <;> rfl
  right_inv w := by ext i; fin_cases i <;> rfl
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
    fin_cases i <;> exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
    fin_cases i <;> exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)

theorem nngpKernel_comm (Φ : ℝ → ℝ) (x x' : EuclideanSpace ℝ (Fin n₀)) :
    nngpKernel Φ x x' = nngpKernel Φ x' x := by
  let e := swapFin2Homeomorph.toMeasurableEquiv
  have hmap : (multivariateGaussian 0 (pairPreactCov x x')).map e =
      multivariateGaussian 0 (pairPreactCov x' x) := by
    rw [← map_pairPreactMap_stdGaussian x x', ← map_pairPreactMap_stdGaussian x' x,
      Measure.map_map e.measurable (measurable_pairPreactMap x x')]
    congr 1
  rw [nngpKernel_def, nngpKernel_def, ← hmap, MeasureTheory.integral_map_equiv e]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ mul_comm (Φ (w.ofLp 0)) _)

theorem limitingNTK_comm (Φ Φ' : ℝ → ℝ) (x x' : EuclideanSpace ℝ (Fin n₀)) :
    limitingNTK Φ Φ' x x' = limitingNTK Φ Φ' x' x := by
  rw [limitingNTK_def, limitingNTK_def, nngpKernel_comm Φ x x', preactKernel_comm x x',
    ← nngpKernel_def Φ', nngpKernel_comm Φ' x x', nngpKernel_def Φ']

/-- Symmetry of `nngpKernelMatrix Φ 𝒳`. -/
theorem isSymm_nngpKernelMatrix (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    (nngpKernelMatrix Φ 𝒳).IsSymm := by ext i j; exact nngpKernel_comm Φ (𝒳 j) (𝒳 i)

/-- Hermitian property of `nngpKernelMatrix Φ 𝒳`. -/
theorem isHermitian_nngpKernelMatrix (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    (nngpKernelMatrix Φ 𝒳).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_nngpKernelMatrix Φ 𝒳)

/-- Symmetry of `limitingNTKMatrix Φ Φ' 𝒳`. -/
theorem isSymm_limitingNTKMatrix (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    (limitingNTKMatrix Φ Φ' 𝒳).IsSymm := by ext i j; exact limitingNTK_comm Φ Φ' (𝒳 j) (𝒳 i)

/-- Hermitian property of `limitingNTKMatrix Φ Φ' 𝒳`. -/
theorem isHermitian_limitingNTKMatrix (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    (limitingNTKMatrix Φ Φ' 𝒳).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_limitingNTKMatrix Φ Φ' 𝒳)

private lemma integrable_mul_stdGaussian_of_bdd {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ z, |g z| ≤ M) (x x' : EuclideanSpace ℝ (Fin n₀)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n₀) ↦
      g ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x, ξ⟫) * g ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x', ξ⟫))
      (stdGaussian (EuclideanSpace ℝ (Fin n₀))) := by
  refine Integrable.of_bound ?_ (max M 0 * max M 0) (Filter.Eventually.of_forall fun ξ ↦ ?_)
  · exact ((hg.comp (measurable_const.mul (continuous_const.inner continuous_id).measurable)).mul
      (hg.comp (measurable_const.mul
        (continuous_const.inner continuous_id).measurable))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hM _).trans (le_max_left M 0)) ((hM _).trans (le_max_left M 0))
      (abs_nonneg _) (le_max_right M 0)

private lemma integral_pairPreactCov_eq_stdGaussian {g : ℝ → ℝ} (hg : Measurable g)
    (x x' : EuclideanSpace ℝ (Fin n₀)) :
    ∫ w, g (w.ofLp 0) * g (w.ofLp 1) ∂(multivariateGaussian 0 (pairPreactCov x x')) =
      ∫ ξ, g ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x, ξ⟫) * g ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x', ξ⟫)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n₀))) := by
  rw [← map_pairPreactMap_stdGaussian x x',
    MeasureTheory.integral_map (measurable_pairPreactMap x x').aemeasurable]
  · rfl
  · exact ((hg.comp ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable).mul
      (hg.comp ((continuous_apply 1).comp
        (PiLp.continuous_ofLp 2 _)).measurable)).aestronglyMeasurable

/-- Direct lambda form of the Gaussian pushforward representation of `pairPreactCov x x'`. -/
theorem map_stdGaussian_eq_multivariateGaussian_pairPreactCov (x x' : EuclideanSpace ℝ (Fin n₀)) :
    (stdGaussian (EuclideanSpace ℝ (Fin n₀))).map
      (fun g ↦ WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then (Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x, g⟫ else (Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x', g⟫) =
      multivariateGaussian 0 (pairPreactCov x x') :=
  map_pairPreactMap_stdGaussian x x'

/-- Representation of `nngpKernel Φ x x'` as an expectation under `stdGaussian`. -/
theorem nngpKernel_eq_integral_stdGaussian {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (x x' : EuclideanSpace ℝ (Fin n₀)) :
    nngpKernel Φ x x' =
      ∫ ξ, Φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x, ξ⟫) * Φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x', ξ⟫)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n₀))) :=
  integral_pairPreactCov_eq_stdGaussian hΦ x x'

/-- Representation of `limitingNTK Φ Φ' x x'` via expectations under `stdGaussian`. -/
theorem limitingNTK_eq_integral_stdGaussian {Φ Φ' : ℝ → ℝ} (hΦ : Measurable Φ)
    (hΦ' : Measurable Φ') (x x' : EuclideanSpace ℝ (Fin n₀)) :
    limitingNTK Φ Φ' x x' =
      (∫ ξ, Φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x, ξ⟫) * Φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x', ξ⟫)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n₀)))) +
        preactKernel x x' *
          ∫ ξ, Φ' ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x, ξ⟫) * Φ' ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x', ξ⟫)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin n₀))) := by
  rw [limitingNTK_def, nngpKernel_eq_integral_stdGaussian hΦ,
    integral_pairPreactCov_eq_stdGaussian hΦ']

private lemma weighted_nngp_quad_nonneg {g : ℝ → ℝ} (hgm : Measurable g)
    (hgb : ∃ M : ℝ, ∀ z, |g z| ≤ M) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (d : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, d i * d j *
      ∫ w, g (w.ofLp 0) * g (w.ofLp 1) ∂(multivariateGaussian 0 (pairPreactCov (𝒳 i) (𝒳 j))) := by
  rcases hgb with ⟨M, hM⟩
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n₀))
  have hint : ∀ i j : Fin n, Integrable (fun ξ : EuclideanSpace ℝ (Fin n₀) ↦ d i * d j *
      (g ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 i, ξ⟫) * g ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 j, ξ⟫))) μ :=
    fun i j ↦ (integrable_mul_stdGaussian_of_bdd hgm hM (𝒳 i) (𝒳 j)).const_mul _
  have hquad : (∑ i : Fin n, ∑ j : Fin n, d i * d j *
      ∫ w, g (w.ofLp 0) * g (w.ofLp 1) ∂(multivariateGaussian 0 (pairPreactCov (𝒳 i) (𝒳 j)))) =
      ∫ ξ, (∑ i : Fin n, d i * g ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 i, ξ⟫)) ^ 2 ∂μ := by
    calc (∑ i : Fin n, ∑ j : Fin n, d i * d j *
          ∫ w, g (w.ofLp 0) * g (w.ofLp 1)
            ∂(multivariateGaussian 0 (pairPreactCov (𝒳 i) (𝒳 j))))
        = ∑ i : Fin n, ∑ j : Fin n, ∫ ξ, d i * d j *
            (g ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 i, ξ⟫) *
              g ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 j, ξ⟫)) ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [integral_pairPreactCov_eq_stdGaussian hgm, ← integral_const_mul]
      _ = ∑ i : Fin n, ∫ ξ, ∑ j : Fin n, d i * d j *
            (g ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 i, ξ⟫) *
              g ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 j, ξ⟫)) ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
      _ = ∫ ξ, ∑ i : Fin n, ∑ j : Fin n, d i * d j *
            (g ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 i, ξ⟫) *
              g ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 j, ξ⟫)) ∂μ :=
          (integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum _ fun j _ ↦ hint i j).symm
      _ = ∫ ξ, (∑ i : Fin n, d i * g ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 i, ξ⟫)) ^ 2 ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
          dsimp only
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Positive semidefiniteness of `nngpKernelMatrix Φ 𝒳` for bounded measurable `Φ`. -/
theorem posSemidef_nngpKernelMatrix {Φ : ℝ → ℝ} (hΦm : Measurable Φ)
    (hΦb : ∃ M : ℝ, ∀ z, |Φ z| ≤ M) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    (nngpKernelMatrix Φ 𝒳).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_nngpKernelMatrix Φ 𝒳) fun c ↦ ?_
  rw [star_trivial]
  have heq : c ⬝ᵥ (nngpKernelMatrix Φ 𝒳 *ᵥ c) = ∑ i : Fin n, ∑ j : Fin n, c i * c j *
      ∫ w, Φ (w.ofLp 0) * Φ (w.ofLp 1) ∂(multivariateGaussian 0 (pairPreactCov (𝒳 i) (𝒳 j))) := by
    simp only [dotProduct, mulVec, nngpKernelMatrix_apply, nngpKernel_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact weighted_nngp_quad_nonneg hΦm hΦb 𝒳 c

/-- Positive semidefiniteness of `limitingNTKMatrix Φ Φ' 𝒳` for bounded measurable `Φ, Φ'`. -/
theorem posSemidef_limitingNTKMatrix {Φ Φ' : ℝ → ℝ}
    (hΦm : Measurable Φ) (hΦb : ∃ M : ℝ, ∀ z, |Φ z| ≤ M)
    (hΦ'm : Measurable Φ') (hΦ'b : ∃ M' : ℝ, ∀ z, |Φ' z| ≤ M')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) : (limitingNTKMatrix Φ Φ' 𝒳).PosSemidef := by
  let I : Fin n → Fin n → ℝ := fun i j ↦
    ∫ w, Φ' (w.ofLp 0) * Φ' (w.ofLp 1) ∂(multivariateGaussian 0 (pairPreactCov (𝒳 i) (𝒳 j)))
  let derivMat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ preactKernel (𝒳 i) (𝒳 j) * I i j
  have hsplit : limitingNTKMatrix Φ Φ' 𝒳 = nngpKernelMatrix Φ 𝒳 + derivMat := by ext i j; rfl
  rw [hsplit]
  refine (posSemidef_nngpKernelMatrix hΦm hΦb 𝒳).add ?_
  have hsymm : derivMat.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
    ext i j
    simp only [derivMat, I, Matrix.transpose_apply, Matrix.of_apply, preactKernel_comm (𝒳 j) (𝒳 i),
      ← nngpKernel_def Φ', nngpKernel_comm Φ' (𝒳 j) (𝒳 i)]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun c ↦ ?_
  rw [star_trivial]
  have heq : c ⬝ᵥ (derivMat *ᵥ c) = (n₀ : ℝ)⁻¹ * ∑ u : Fin n₀, ∑ i : Fin n, ∑ j : Fin n,
      (c i * (𝒳 i).ofLp u) * (c j * (𝒳 j).ofLp u) * I i j := by
    calc c ⬝ᵥ (derivMat *ᵥ c)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ u : Fin n₀,
            (n₀ : ℝ)⁻¹ * ((c i * (𝒳 i).ofLp u) * (c j * (𝒳 j).ofLp u) * I i j) := by
          simp only [dotProduct, mulVec, derivMat, Matrix.of_apply, preactKernel_def,
            PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by ring
      _ = ∑ u : Fin n₀, ∑ i : Fin n, ∑ j : Fin n,
            (n₀ : ℝ)⁻¹ * ((c i * (𝒳 i).ofLp u) * (c j * (𝒳 j).ofLp u) * I i j) := by
          refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans Finset.sum_comm
          exact Finset.sum_comm
      _ = (n₀ : ℝ)⁻¹ * ∑ u : Fin n₀, ∑ i : Fin n, ∑ j : Fin n,
            (c i * (𝒳 i).ofLp u) * (c j * (𝒳 j).ofLp u) * I i j := by
          simp_rw [← Finset.mul_sum]
  rw [heq]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun u _ ↦ weighted_nngp_quad_nonneg hΦ'm hΦ'b 𝒳 fun i ↦ c i * (𝒳 i).ofLp u)

end LimitingKernels

/-- Standard i.i.d. Gaussian initialization measure on `ParamSpace n₀ n₁`. -/
noncomputable def gaussianInitMeasure (n₀ n₁ : ℕ) : Measure (ParamSpace n₀ n₁) :=
  stdGaussian (ParamSpace n₀ n₁)

theorem gaussianInitMeasure_def (n₀ n₁ : ℕ) :
    gaussianInitMeasure n₀ n₁ = stdGaussian (ParamSpace n₀ n₁) := by rfl

/-- The standard Gaussian parameter initialization measure is a probability measure. -/
instance instIsProbabilityMeasureGaussianInitMeasure (n₀ n₁ : ℕ) :
    IsProbabilityMeasure (gaussianInitMeasure n₀ n₁) :=
  isProbabilityMeasure_stdGaussian

/-- Supremum norm `‖g‖_∞ = sup_z |g(z)|` of a real function `g : ℝ → ℝ`. -/
noncomputable def funcSupNorm (g : ℝ → ℝ) : ℝ := sSup (Set.range fun z ↦ |g z|)

/-- Minimal Lipschitz constant `Lip(g)` of a real function `g : ℝ → ℝ`. -/
noncomputable def funcLipConst (g : ℝ → ℝ) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ ∃ K : ℝ≥0, (K : ℝ) = L ∧ LipschitzWith K g}

theorem funcSupNorm_def (g : ℝ → ℝ) : funcSupNorm g = sSup (Set.range fun z ↦ |g z|) := by rfl
theorem funcLipConst_def (g : ℝ → ℝ) :
    funcLipConst g = sInf {L : ℝ | 0 ≤ L ∧ ∃ K : ℝ≥0, (K : ℝ) = L ∧ LipschitzWith K g} := by rfl

/-- Standing bounded-Lipschitz regularity hypothesis on the activation function `Φ` and its
derivative `Φ'`. -/
structure IsBoundedLipActivation (Φ Φ' : ℝ → ℝ) : Prop where
  /-- Pointwise differentiability of `Φ` with derivative `Φ'` on `ℝ`. -/
  hasDerivAt : ∀ z, HasDerivAt Φ (Φ' z) z
  /-- Boundedness of `|Φ|`. -/
  bddAbove_abs : BddAbove (Set.range fun z ↦ |Φ z|)
  /-- Boundedness of `|Φ'|`. -/
  bddAbove_deriv_abs : BddAbove (Set.range fun z ↦ |Φ' z|)
  /-- Global Lipschitz continuity of `Φ`. -/
  exists_lipschitz : ∃ L₀ : ℝ≥0, LipschitzWith L₀ Φ
  /-- Global Lipschitz continuity of `Φ'`. -/
  exists_deriv_lipschitz : ∃ L₁ : ℝ≥0, LipschitzWith L₁ Φ'

namespace IsBoundedLipActivation

private lemma funcLipConst_nonneg_of_exists {g : ℝ → ℝ} (h : ∃ K : ℝ≥0, LipschitzWith K g) :
    0 ≤ funcLipConst g :=
  let ⟨K, hK⟩ := h; le_csInf ⟨(K : ℝ), K.coe_nonneg, K, rfl, hK⟩ fun _ hL ↦ hL.1

private lemma abs_sub_le_funcLipConst_of_exists {g : ℝ → ℝ} (h : ∃ K : ℝ≥0, LipschitzWith K g)
    (z₁ z₂ : ℝ) : |g z₁ - g z₂| ≤ funcLipConst g * |z₁ - z₂| := by
  by_cases hz : z₁ = z₂
  · subst hz; simp
  · have hpos : 0 < |z₁ - z₂| := abs_sub_pos.mpr hz
    rcases h with ⟨K₀, hK₀⟩
    rw [← div_le_iff₀ hpos]
    refine le_csInf ⟨(K₀ : ℝ), K₀.coe_nonneg, K₀, rfl, hK₀⟩ fun L ⟨_, K, hKL, hK⟩ ↦ ?_
    subst hKL; rw [div_le_iff₀ hpos]; simpa only [Real.dist_eq] using hK.dist_le_mul z₁ z₂

theorem continuous {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ') : Continuous Φ :=
  let ⟨_, hL⟩ := hΦ.exists_lipschitz; hL.continuous
theorem continuous_deriv {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ') : Continuous Φ' :=
  let ⟨_, hL⟩ := hΦ.exists_deriv_lipschitz; hL.continuous
theorem measurable {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ') : Measurable Φ :=
  hΦ.continuous.measurable
theorem measurable_deriv {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ') : Measurable Φ' :=
  hΦ.continuous_deriv.measurable
theorem abs_le_funcSupNorm {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ') (z : ℝ) :
    |Φ z| ≤ funcSupNorm Φ := le_csSup hΦ.bddAbove_abs ⟨z, rfl⟩
theorem abs_deriv_le_funcSupNorm {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ') (z : ℝ) :
    |Φ' z| ≤ funcSupNorm Φ' := le_csSup hΦ.bddAbove_deriv_abs ⟨z, rfl⟩
theorem funcSupNorm_nonneg {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ') :
    0 ≤ funcSupNorm Φ := (abs_nonneg (Φ 0)).trans (hΦ.abs_le_funcSupNorm 0)
theorem funcSupNorm_deriv_nonneg {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ') :
    0 ≤ funcSupNorm Φ' := (abs_nonneg (Φ' 0)).trans (hΦ.abs_deriv_le_funcSupNorm 0)
theorem funcLipConst_nonneg {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ') :
    0 ≤ funcLipConst Φ := funcLipConst_nonneg_of_exists hΦ.exists_lipschitz
theorem funcLipConst_deriv_nonneg {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ') :
    0 ≤ funcLipConst Φ' := funcLipConst_nonneg_of_exists hΦ.exists_deriv_lipschitz
theorem abs_sub_le_funcLipConst {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ') (z₁ z₂ : ℝ) :
    |Φ z₁ - Φ z₂| ≤ funcLipConst Φ * |z₁ - z₂| :=
  abs_sub_le_funcLipConst_of_exists hΦ.exists_lipschitz z₁ z₂
theorem abs_deriv_sub_le_funcLipConst {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (z₁ z₂ : ℝ) : |Φ' z₁ - Φ' z₂| ≤ funcLipConst Φ' * |z₁ - z₂| :=
  abs_sub_le_funcLipConst_of_exists hΦ.exists_deriv_lipschitz z₁ z₂
theorem posSemidef_nngpKernelMatrix {n₀ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    (nngpKernelMatrix Φ 𝒳).PosSemidef :=
  Papers.arxiv_2509_24544.posSemidef_nngpKernelMatrix hΦ.measurable
    ⟨funcSupNorm Φ, hΦ.abs_le_funcSupNorm⟩ 𝒳
theorem posSemidef_limitingNTKMatrix {n₀ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    (limitingNTKMatrix Φ Φ' 𝒳).PosSemidef :=
  Papers.arxiv_2509_24544.posSemidef_limitingNTKMatrix hΦ.measurable
    ⟨funcSupNorm Φ, hΦ.abs_le_funcSupNorm⟩ hΦ.measurable_deriv
    ⟨funcSupNorm Φ', hΦ.abs_deriv_le_funcSupNorm⟩ 𝒳

end IsBoundedLipActivation

end Papers.arxiv_2509_24544

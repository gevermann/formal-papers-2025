module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Partohaghighi, Roummel Marcia,
   YangQuan Chen, "Effective Dimension Aware Fractional-Order Stochastic Gradient Descent for
   Convex Optimization Problems", arXiv:2503.13764 (v1), https://arxiv.org/abs/2503.13764.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Positivity

/-!
# Fisher Information Matrices and Two-Scale Effective Dimension (2SED)

Formalization of Section 2 (`sec:2sed_frac_sgd`) of `arXiv:2503.13764v1`:

- **Definitions 1–3 (`def:fisher-info`, `def:empirical-fisher`, `def:normalized-Fisher`)**:
  Outer-product Fisher information matrix $F(\theta)$, empirical Fisher matrix $F_N(\theta)$,
  and trace-normalized Fisher matrix $\widehat{F}(\theta)$, together with symmetry, positive
  semidefiniteness, and trace normalization identities.
- **Definition 4 (`def:2sed`) & Spectral Determinant Identity (`eq:dcurv_diag`)**:
  Positive semidefinite matrix square root $\widehat{F}(\theta)^{1/2}$ via Hermitian continuous
  functional calculus (`Matrix.IsHermitian.cfc Real.sqrt`), the spectral determinant product
  $\det(I_d + \varepsilon^{\zeta - 1} M^{1/2}) =
  \prod_{i=1}^d (1 + \varepsilon^{\zeta - 1}\sqrt{\lambda_i})$,
  the trace-controlled determinant upper bound, and the Two-Scale Effective Dimension
  $d_\zeta(\varepsilon)$.
- **Lower 2SED (`subsec:lower_2sed`)**: Layerwise recursive complexity
  $\underline{d}_\zeta^j(\varepsilon)$ across layers $j = 0, \dots, L$.

## Main declarations

- `Papers.«arxiv-2503.13764».outerProductVec`: rank-one outer product $v \otimes v$ on
  `EuclideanSpace ℝ (Fin d)`.
- `Papers.«arxiv-2503.13764».fisherInformationMatrix`: Definition 1 (`def:fisher-info`).
- `Papers.«arxiv-2503.13764».empiricalFisherMatrix`: Definition 2 (`def:empirical-fisher`).
- `Papers.«arxiv-2503.13764».normalizedFisherMatrix`: Definition 3 (`def:normalized-Fisher`).
- `Papers.«arxiv-2503.13764».psdMatrixSqrt`: positive semidefinite matrix square root $M^{1/2}$.
- `Papers.«arxiv-2503.13764».det_one_add_smul_psdMatrixSqrt_eq_prod`: spectral determinant product.
- `Papers.«arxiv-2503.13764».curvatureEffectiveDim`,
  `Papers.«arxiv-2503.13764».twoScaleEffectiveDim`: Definition 4 (`def:2sed`).
- `Papers.«arxiv-2503.13764».lowerTwoScaleEffectiveDim`: Lower 2SED (`subsec:lower_2sed`).

## Source correspondence

- `root.tex`, Section `\label{sec:2sed_frac_sgd}` (`lines 161–254`).
-/

@[expose] public section

open Filter MeasureTheory Matrix BigOperators
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_13764

/-! ### Rank-one outer products and Fisher information matrices (Definitions 1–3) -/

/-- Rank-one outer product `v ⊗ v` of a Euclidean vector `v : EuclideanSpace ℝ (Fin d)`. -/
def outerProductVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec v.ofLp v.ofLp

/-- Definitional unfolding of `outerProductVec`. -/
lemma outerProductVec_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    outerProductVec v = Matrix.vecMulVec v.ofLp v.ofLp := rfl

@[simp]
lemma outerProductVec_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    outerProductVec v i j = v.ofLp i * v.ofLp j := rfl

/-- The outer product `v ⊗ v` is symmetric. -/
lemma isSymm_outerProductVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (outerProductVec v).IsSymm := by
  ext i j
  simp [mul_comm]

/-- The outer product `v ⊗ v` is positive semidefinite. -/
lemma posSemidef_outerProductVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (outerProductVec v).PosSemidef := by
  simpa [outerProductVec] using Matrix.posSemidef_vecMulVec_self_star v.ofLp

/-- The trace of `v ⊗ v` equals the squared Euclidean norm `‖v‖ ^ 2`. -/
lemma trace_outerProductVec_eq_norm_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (outerProductVec v).trace = ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Matrix.trace, outerProductVec_apply, sq]

/-- **Definition 1 (`def:fisher-info`)**: Fisher Information Matrix $F(\theta)$ for a parametric
family of densities `p θ` with respect to base measure `μ` and score gradient
`scoreGrad θ z = ∇_θ log p_θ(z)`, defined entrywise by
$F(\theta)_{i,j} = \int p_\theta(z) (\nabla_\theta \ell_\theta(z))_i
(\nabla_\theta \ell_\theta(z))_j\,d\mu(z)$. -/
noncomputable def fisherInformationMatrix {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (p : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (μ : Measure Ω)
    (scoreGrad : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ z, p θ z * (scoreGrad θ z).ofLp i * (scoreGrad θ z).ofLp j ∂μ

@[simp]
lemma fisherInformationMatrix_apply {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (p : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (μ : Measure Ω)
    (scoreGrad : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    fisherInformationMatrix p μ scoreGrad θ i j =
      ∫ z, p θ z * (scoreGrad θ z).ofLp i * (scoreGrad θ z).ofLp j ∂μ := rfl

/-- The Fisher Information Matrix is symmetric. -/
lemma isSymm_fisherInformationMatrix {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (p : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (μ : Measure Ω)
    (scoreGrad : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    (fisherInformationMatrix p μ scoreGrad θ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, fisherInformationMatrix_apply]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  ring

private lemma integrable_finset_sum_aux {α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) (f : α → Ω → ℝ) (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun z ↦ ∑ a ∈ s, f a z) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma finset_sum_integral_eq {α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) (f : α → Ω → ℝ) (hf : ∀ a ∈ s, Integrable (f a) μ) :
    ∑ a ∈ s, ∫ z, f a z ∂μ = ∫ z, ∑ a ∈ s, f a z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun z ↦ ∑ b ∈ s, f b z) μ :=
      integrable_finset_sum_aux s f fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp only [Finset.sum_insert ha]
    rw [ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)), ← integral_add ha_int hs_int]

/-- The Fisher Information Matrix is positive semidefinite when `p θ z ≥ 0` and all entrywise
score products are `μ`-integrable. -/
lemma posSemidef_fisherInformationMatrix {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {p : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {μ : Measure Ω}
    {scoreGrad : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {θ : EuclideanSpace ℝ (Fin d)}
    (hp : ∀ z, 0 ≤ p θ z)
    (hint : ∀ i j : Fin d,
      Integrable (fun z ↦ p θ z * (scoreGrad θ z).ofLp i * (scoreGrad θ z).ofLp j) μ) :
    (fisherInformationMatrix p μ scoreGrad θ).PosSemidef := by
  refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (isSymm_fisherInformationMatrix p μ scoreGrad θ).eq, fun x ↦ ?_⟩
  simp only [star_trivial, fisherInformationMatrix_apply]
  have hint_inner : ∀ i : Fin d,
      Integrable (fun z ↦ ∑ j ∈ x.support,
        x i * (p θ z * (scoreGrad θ z).ofLp i * (scoreGrad θ z).ofLp j) * x j) μ := by
    intro i
    refine integrable_finset_sum_aux _ _ fun j _ ↦ ?_
    simpa [mul_assoc, mul_left_comm, mul_comm] using ((hint i j).mul_const (x i)).mul_const (x j)
  have hquad :
      (x.sum fun i xi ↦ x.sum fun j xj ↦
        xi * (∫ z, p θ z * (scoreGrad θ z).ofLp i * (scoreGrad θ z).ofLp j ∂μ) * xj) =
        ∫ z, p θ z * (x.sum fun i xi ↦ xi * (scoreGrad θ z).ofLp i) ^ 2 ∂μ := by
    simp only [Finsupp.sum]
    have h1 : ∀ i : Fin d,
        (∑ j ∈ x.support,
          x i * (∫ z, p θ z * (scoreGrad θ z).ofLp i * (scoreGrad θ z).ofLp j ∂μ) * x j) =
          ∫ z, (∑ j ∈ x.support,
            x i * (p θ z * (scoreGrad θ z).ofLp i * (scoreGrad θ z).ofLp j) * x j) ∂μ := by
      intro i
      rw [← finset_sum_integral_eq _ _ fun j _ ↦ ?_]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← integral_const_mul, ← integral_mul_const]
      · simpa [mul_assoc, mul_left_comm, mul_comm] using
          ((hint i j).mul_const (x i)).mul_const (x j)
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i]
    rw [finset_sum_integral_eq x.support _ fun i _ ↦ hint_inner i]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr (s₁ := x.support) rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr (s₁ := x.support) rfl fun j _ ↦ ?_
    ring
  rw [hquad]
  exact integral_nonneg fun z ↦ mul_nonneg (hp z) (sq_nonneg _)

/-- **Definition 2 (`def:empirical-fisher`)**: Empirical Fisher Information Matrix $F_N(\theta)$
from a sample `samples : Fin N → Ω`. -/
noncomputable def empiricalFisherMatrix {d N : ℕ} {Ω : Type*}
    (scoreGrad : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (samples : Fin N → Ω) (θ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, outerProductVec (scoreGrad θ (samples i))

/-- Definitional unfolding of `empiricalFisherMatrix`. -/
lemma empiricalFisherMatrix_def {d N : ℕ} {Ω : Type*}
    (scoreGrad : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (samples : Fin N → Ω) (θ : EuclideanSpace ℝ (Fin d)) :
    empiricalFisherMatrix scoreGrad samples θ =
      ((N : ℝ)⁻¹) • ∑ i : Fin N, outerProductVec (scoreGrad θ (samples i)) := rfl

/-- The Empirical Fisher Matrix is symmetric. -/
lemma isSymm_empiricalFisherMatrix {d N : ℕ} {Ω : Type*}
    (scoreGrad : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (samples : Fin N → Ω) (θ : EuclideanSpace ℝ (Fin d)) :
    (empiricalFisherMatrix scoreGrad samples θ).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, empiricalFisherMatrix, Matrix.smul_apply,
    Matrix.sum_apply, outerProductVec_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The Empirical Fisher Matrix is positive semidefinite. -/
lemma posSemidef_empiricalFisherMatrix {d N : ℕ} {Ω : Type*}
    (scoreGrad : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (samples : Fin N → Ω) (θ : EuclideanSpace ℝ (Fin d)) :
    (empiricalFisherMatrix scoreGrad samples θ).PosSemidef := by
  classical
  have hsum : (∑ i : Fin N, outerProductVec (scoreGrad θ (samples i))).PosSemidef :=
    Finset.sum_induction _ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.PosSemidef)
      (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero
      (fun i _ ↦ posSemidef_outerProductVec (scoreGrad θ (samples i)))
  exact hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- The trace of the Empirical Fisher Matrix equals the sample mean of squared score norms. -/
lemma trace_empiricalFisherMatrix {d N : ℕ} {Ω : Type*}
    (scoreGrad : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (samples : Fin N → Ω) (θ : EuclideanSpace ℝ (Fin d)) :
    (empiricalFisherMatrix scoreGrad samples θ).trace =
      ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖scoreGrad θ (samples i)‖ ^ 2 := by
  simp [empiricalFisherMatrix, Matrix.trace_smul, Matrix.trace_sum,
    trace_outerProductVec_eq_norm_sq, smul_eq_mul]

/-- **Definition 3 (`def:normalized-Fisher`)**: Trace-normalized Fisher matrix $\widehat{F}(\theta)$
rescaling $F(\theta)$ so that $\mathbb{E}_\theta[\mathrm{Tr}\,\widehat{F}(\theta)] = d$ whenever
$\mathbb{E}_\theta[\mathrm{Tr}\,F(\theta)] > 0$, and $0$ otherwise. -/
noncomputable def normalizedFisherMatrix {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (F : Θ → Matrix (Fin d) (Fin d) ℝ) (ν : Measure Θ) (θ : Θ) :
    Matrix (Fin d) (Fin d) ℝ :=
  if 0 < ∫ θ', (F θ').trace ∂ν then
    ((d : ℝ) / ∫ θ', (F θ').trace ∂ν) • F θ
  else
    0

/-- Definitional unfolding of `normalizedFisherMatrix`. -/
lemma normalizedFisherMatrix_def {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (F : Θ → Matrix (Fin d) (Fin d) ℝ) (ν : Measure Θ) (θ : Θ) :
    normalizedFisherMatrix F ν θ =
      if 0 < ∫ θ', (F θ').trace ∂ν then
        ((d : ℝ) / ∫ θ', (F θ').trace ∂ν) • F θ
      else
        0 := rfl

/-- `normalizedFisherMatrix` preserves symmetry. -/
lemma isSymm_normalizedFisherMatrix {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {F : Θ → Matrix (Fin d) (Fin d) ℝ} {ν : Measure Θ} {θ : Θ}
    (hF : (F θ).IsSymm) :
    (normalizedFisherMatrix F ν θ).IsSymm := by
  rw [normalizedFisherMatrix]
  split_ifs
  · exact hF.smul _
  · exact Matrix.isSymm_zero

/-- `normalizedFisherMatrix` preserves positive semidefiniteness. -/
lemma posSemidef_normalizedFisherMatrix {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {F : Θ → Matrix (Fin d) (Fin d) ℝ} {ν : Measure Θ} {θ : Θ}
    (hF : (F θ).PosSemidef) :
    (normalizedFisherMatrix F ν θ).PosSemidef := by
  rw [normalizedFisherMatrix]
  split_ifs with hpos
  · exact hF.smul (div_nonneg (Nat.cast_nonneg d) hpos.le)
  · exact Matrix.PosSemidef.zero

/-- Normalization identity `𝔼_θ[Tr(F̂(θ))] = d` whenever `0 < 𝔼_θ[Tr(F(θ))]`. -/
lemma integral_trace_normalizedFisherMatrix_eq_dim {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {F : Θ → Matrix (Fin d) (Fin d) ℝ} {ν : Measure Θ}
    (hpos : 0 < ∫ θ', (F θ').trace ∂ν) :
    ∫ θ, (normalizedFisherMatrix F ν θ).trace ∂ν = (d : ℝ) := by
  have htr : ∀ θ, (normalizedFisherMatrix F ν θ).trace =
      ((d : ℝ) / ∫ θ', (F θ').trace ∂ν) * (F θ).trace := by
    intro θ
    simp [normalizedFisherMatrix, hpos, Matrix.trace_smul, smul_eq_mul]
  simp_rw [htr]
  rw [integral_const_mul, div_mul_cancel₀ _ hpos.ne']

/-! ### Matrix square root, spectral determinant identity, and 2SED (Definition 4) -/

/-- Positive semidefinite matrix square root $M^{1/2}$ defined via Hermitian continuous
functional calculus `hM.isHermitian.cfc Real.sqrt`. -/
noncomputable def psdMatrixSqrt {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) : Matrix (Fin d) (Fin d) ℝ :=
  hM.isHermitian.cfc Real.sqrt

/-- Definitional unfolding of `psdMatrixSqrt`. -/
lemma psdMatrixSqrt_def {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) :
    psdMatrixSqrt hM = hM.isHermitian.cfc Real.sqrt := rfl

/-- Spectral determinant identity (Equation (6) / `eq:dcurv_diag`): for any positive semidefinite
matrix `M : Matrix (Fin d) (Fin d) ℝ` and scalar `c : ℝ`,
$\det(I_d + c M^{1/2}) = \prod_{i=1}^d (1 + c \sqrt{\lambda_i(M)})$. -/
theorem det_one_add_smul_psdMatrixSqrt_eq_prod {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (c : ℝ) :
    (1 + c • psdMatrixSqrt hM).det =
      ∏ i : Fin d, (1 + c * Real.sqrt (hM.isHermitian.eigenvalues i)) := by
  let U := hM.isHermitian.eigenvectorUnitary
  have hconj_one : (Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) U) 1 = 1 := map_one _
  have hcfc : psdMatrixSqrt hM =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) U
        (Matrix.diagonal (fun i ↦ Real.sqrt (hM.isHermitian.eigenvalues i))) := by
    simp [psdMatrixSqrt, Matrix.IsHermitian.cfc, Function.comp_def, U]
  have hmat : 1 + c • psdMatrixSqrt hM =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) U
        (Matrix.diagonal (fun i ↦ 1 + c * Real.sqrt (hM.isHermitian.eigenvalues i))) := by
    rw [← hconj_one, hcfc, ← map_smul, ← map_add]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hmat, Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul, mul_comm,
    ← mul_assoc, ← Matrix.det_mul]
  have hU_det : ((star U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)).det = 1 := by
    simp
  rw [hU_det, one_mul, Matrix.det_diagonal]

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := h a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦
      h0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hag
      (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))
      hs0 (ha0.trans hag)

/-- Lower bound `1 ≤ det(I_d + c M^{1/2})` for `0 ≤ c` and positive semidefinite `M`. -/
theorem one_le_det_one_add_smul_psdMatrixSqrt {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    1 ≤ (1 + c • psdMatrixSqrt hM).det := by
  rw [det_one_add_smul_psdMatrixSqrt_eq_prod]
  have h1 : ∏ _i : Fin d, (1 : ℝ) ≤
      ∏ i : Fin d, (1 + c * Real.sqrt (hM.isHermitian.eigenvalues i)) := by
    refine finset_prod_le_prod_nonneg Finset.univ _ _ (fun _ _ ↦ zero_le_one) (fun i _ ↦ ?_)
    have hsqrt : 0 ≤ Real.sqrt (hM.isHermitian.eigenvalues i) := Real.sqrt_nonneg _
    linarith [mul_nonneg hc hsqrt]
  simpa using h1

/-- Trace-controlled upper bound on `det(I_d + c M^{1/2})`: if `0 ≤ c` and `M.trace ≤ B`,
then `det(I_d + c M^{1/2}) ≤ (1 + c * Real.sqrt B) ^ d`. -/
theorem det_one_add_smul_psdMatrixSqrt_le_pow {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {c B : ℝ} (hc : 0 ≤ c) (htr : M.trace ≤ B) :
    (1 + c • psdMatrixSqrt hM).det ≤ (1 + c * Real.sqrt B) ^ d := by
  rw [det_one_add_smul_psdMatrixSqrt_eq_prod]
  have htr_eigs : ∑ i : Fin d, hM.isHermitian.eigenvalues i = M.trace :=
    hM.isHermitian.trace_eq_sum_eigenvalues.symm
  have hprod : ∏ i : Fin d, (1 + c * Real.sqrt (hM.isHermitian.eigenvalues i)) ≤
      ∏ _i : Fin d, (1 + c * Real.sqrt B) := by
    refine finset_prod_le_prod_nonneg Finset.univ _ _
      (fun i _ ↦ by positivity) (fun i _ ↦ ?_)
    have heig_le_tr : hM.isHermitian.eigenvalues i ≤ M.trace := by
      rw [← htr_eigs]
      exact Finset.single_le_sum (fun j _ ↦ hM.eigenvalues_nonneg j) (Finset.mem_univ i)
    have hsqrt_le : Real.sqrt (hM.isHermitian.eigenvalues i) ≤ Real.sqrt B :=
      Real.sqrt_le_sqrt (heig_le_tr.trans htr)
    linarith [mul_le_mul_of_nonneg_left hsqrt_le hc]
  simpa using hprod

/-- **Definition 4 (`def:2sed`), curvature term**:
$d_{\mathrm{curv}}(\varepsilon) =
\frac{\log \mathbb{E}_\theta[\det(I_d + \varepsilon^{\zeta - 1}\widehat{F}(\theta)^{1/2})]}
{|\log(\varepsilon^{\zeta - 1})|}$. -/
noncomputable def curvatureEffectiveDim {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (Fhat : Θ → Matrix (Fin d) (Fin d) ℝ) (hFhat : ∀ θ, (Fhat θ).PosSemidef)
    (ν : Measure Θ) (ζ ε : ℝ) : ℝ :=
  Real.log (∫ θ, (1 + ε ^ (ζ - 1) • psdMatrixSqrt (hFhat θ)).det ∂ν) /
    |Real.log (ε ^ (ζ - 1))|

/-- **Definition 4 (`def:2sed`), Two-Scale Effective Dimension**:
$d_\zeta(\varepsilon) = \zeta d + (1 - \zeta) d_{\mathrm{curv}}(\varepsilon)$. -/
noncomputable def twoScaleEffectiveDim {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (Fhat : Θ → Matrix (Fin d) (Fin d) ℝ) (hFhat : ∀ θ, (Fhat θ).PosSemidef)
    (ν : Measure Θ) (ζ ε : ℝ) : ℝ :=
  ζ * (d : ℝ) + (1 - ζ) * curvatureEffectiveDim Fhat hFhat ν ζ ε

/-- Deterministic / pointwise eigenvalue formula (Equation (6), `eq:dcurv_diag`) for
`twoScaleEffectiveDim` under a Dirac probability measure `Measure.dirac θ₀` and `0 < ε`. -/
theorem twoScaleEffectiveDim_dirac_eq_sum_log {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ]
    (Fhat : Θ → Matrix (Fin d) (Fin d) ℝ) (hFhat : ∀ θ, (Fhat θ).PosSemidef)
    (θ₀ : Θ) (ζ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    twoScaleEffectiveDim Fhat hFhat (Measure.dirac θ₀) ζ ε =
      ζ * (d : ℝ) + (1 - ζ) *
        ((∑ i : Fin d,
          Real.log (1 + ε ^ (ζ - 1) * Real.sqrt ((hFhat θ₀).isHermitian.eigenvalues i))) /
          |Real.log (ε ^ (ζ - 1))|) := by
  simp only [twoScaleEffectiveDim, curvatureEffectiveDim, integral_dirac]
  rw [det_one_add_smul_psdMatrixSqrt_eq_prod, Real.log_prod]
  intro i _
  have hpow : 0 < ε ^ (ζ - 1) := Real.rpow_pos_of_pos hε _
  have hsqrt : 0 ≤ Real.sqrt ((hFhat θ₀).isHermitian.eigenvalues i) := Real.sqrt_nonneg _
  linarith [mul_nonneg hpow.le hsqrt]

/-! ### Lower 2SED for layerwise complexity (`subsec:lower_2sed`) -/

/-- **Lower 2SED (`subsec:lower_2sed`, Eq. (8))**: iterative layerwise complexity
$\underline{d}_\zeta^j(\varepsilon)$ defined recursively for $j = 0, 1, \dots, L$ from layer
expected log-determinants `layerLogDet : Fin L → ℝ`. -/
noncomputable def lowerTwoScaleEffectiveDim {L : ℕ} (layerLogDet : Fin L → ℝ) (ζ ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 =>
    lowerTwoScaleEffectiveDim layerLogDet ζ ε j +
      if h : j < L then
        ((1 - ζ) / |Real.log ε|) * layerLogDet ⟨j, h⟩
      else
        0

@[simp]
lemma lowerTwoScaleEffectiveDim_zero {L : ℕ} (layerLogDet : Fin L → ℝ) (ζ ε : ℝ) :
    lowerTwoScaleEffectiveDim layerLogDet ζ ε 0 = 0 := rfl

lemma lowerTwoScaleEffectiveDim_succ_of_lt {L : ℕ} (layerLogDet : Fin L → ℝ) (ζ ε : ℝ)
    {j : ℕ} (hj : j < L) :
    lowerTwoScaleEffectiveDim layerLogDet ζ ε (j + 1) =
      lowerTwoScaleEffectiveDim layerLogDet ζ ε j +
        ((1 - ζ) / |Real.log ε|) * layerLogDet ⟨j, hj⟩ := by
  simp [lowerTwoScaleEffectiveDim, hj]

end Papers.arxiv_2503_13764

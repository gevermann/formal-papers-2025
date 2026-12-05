module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bruni Bruno, P. Massa, E. Perracchione,
   M. Trombini, "Greedy techniques for inverse problems", arXiv:2512.04046,
   https://arxiv.org/abs/2512.04046v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Cardinal Basis, Lebesgue Constant, and Regularized Interpolation Error Bounds

This module formalizes the functional-analytic interpolation and error-propagation framework for
two-step greedy regularized inversion under standard Lean axioms. Given scattered measurement
nodes $\tilde{\Xi} = \{\xi_i\}_{i=1}^n \subset \mathbb{R}^m$ and bounded continuous basis functions
$b_1, \ldots, b_n \in C_b(\mathbb{R}^m) = L_\infty(\mathbb{R}^m) \cap C(\mathbb{R}^m)$ spanning a
finite-dimensional subspace $\mathcal{B} = \mathrm{span}\{b_i\}_{i=1}^n$, we formalize:

1. The collocation matrix $\Phi_{ij} = b_j(\xi_i)$, unique coefficient solvability via $\Phi^{-1}$,
   and the exact equivalence between Lagrange unisolvence on $\mathcal{B}$ and $\det \Phi \neq 0$.
2. The measure-theoretic identification between $(L_\infty(\mathbb{R}^m) \cap C(\mathbb{R}^m),
   \|\cdot\|_{L_\infty})$ and the Banach space `EuclideanSpace ℝ (Fin m) →ᵇ ℝ` of bounded
   continuous functions under the uniform norm.
3. The global Lagrange (cardinal) basis $\psi_\ell = \sum_{k=1}^n (\Phi^{-1})_{k\ell} b_k$, its
   Kronecker delta property $\psi_\ell(\xi_i) = \delta_{\ell i}$, coincidence with the
   un-transposed formula whenever $\Phi$ is symmetric, and a concrete counterexample on
   $\mathbb{R}^2$ when $\Phi$ is non-symmetric.
4. The continuous linear Lagrange interpolation projector $\Pi : C_b(\mathbb{R}^m) \toL[\mathbb{R}]
   C_b(\mathbb{R}^m)$ (and its codomain restriction onto $\mathcal{B}$), exactness on
   $\mathcal{B}$, the Lebesgue function $\lambda(x) = \sum_{i=1}^n |\psi_i(x)|$, the operator norm
   identity $\|\Pi\|_{\mathrm{op}} = \sup_{x \in \mathbb{R}^m} \lambda(x) = \Lambda$, and the
   matrix $\ell^\infty$-norm upper bound $\Lambda \leq \|\Phi^{-1}\|_\infty \cdot n \cdot
   \max_\ell \|b_\ell\|_\infty$.
5. Regularized reconstruction error splitting, existence of best uniform approximants in finite
   dimensions, the linear error bound
   $\|R_\alpha y - R_\alpha \Pi y\|_{\mathcal{X}} \leq \|R_\alpha\|_{\mathrm{op}}
   \|y - y^\star\|_\infty (1 + \Lambda)$, noise-stability propagation bounds, and the local
   nonlinear error estimate for Fréchet-differentiable regularizers.

## Main declarations

- `Papers.arxiv_2512_04046.interpMatrix`, `Papers.arxiv_2512_04046.interpCoeffsVec`
- `Papers.arxiv_2512_04046.IsUnisolventNodes`,
  `Papers.arxiv_2512_04046.isUnisolventNodes_iff_isUnit_det`
- `Papers.arxiv_2512_04046.continuous_memLp_top_volume_iff`,
  `Papers.arxiv_2512_04046.memLp_top_volume_coe`,
  `Papers.arxiv_2512_04046.toReal_eLpNorm_top_volume_eq_norm`
- `Papers.arxiv_2512_04046.cardinalBasis`, `Papers.arxiv_2512_04046.cardinalBasis_apply_node`,
  `Papers.arxiv_2512_04046.not_forall_untransposed_cardinal_delta`
- `Papers.arxiv_2512_04046.lagrangeProjectorCLM`,
  `Papers.arxiv_2512_04046.lagrangeProjectorToSpanCLM`,
  `Papers.arxiv_2512_04046.lebesgueFunction`, `Papers.arxiv_2512_04046.lebesgueConstant`
- `Papers.arxiv_2512_04046.norm_lagrangeProjectorCLM_eq_lebesgueConstant`,
  `Papers.arxiv_2512_04046.lebesgueConstant_le_linfty_inv_mul`
- `Papers.arxiv_2512_04046.exists_bestUniformApproximant_mem`,
  `Papers.arxiv_2512_04046.norm_regularized_sub_lagrangeProjector_le`,
  `Papers.arxiv_2512_04046.norm_regularized_lagrangeProjector_sub_le_of_noise`,
  `Papers.arxiv_2512_04046.exists_open_nhds_nonlinear_regularized_error_le`

## Source correspondence

- `mainArxive.tex`, Section 2.2 (`\label{matrix_interp}`,
  lines 171–180): `interpMatrix`, `interpCoeffsVec`, `interpMatrix_mulVec_eq_iff`,
  `isUnisolventNodes_iff_isUnit_det`.
- Section 3, Section 3.1 (`\label{prop:norminterpolator}`, lines 212–256):
  `continuous_memLp_top_volume_iff`,
  `memLp_top_volume_coe`, `toReal_eLpNorm_top_volume_eq_norm`, `cardinalBasis`,
  `lagrangeProjectorCLM`, `lagrangeProjectorToSpanCLM`, `lebesgueFunction`, `lebesgueConstant`,
  `norm_lagrangeProjectorCLM_eq_lebesgueConstant`.
- Section 3.2 (`\label{theo:error_estimate}`, and the subsequent remarks on
  lines 258–335): `norm_sub_regularized_projector_le`, `exists_bestUniformApproximant_mem`,
  `norm_regularized_sub_projector_le_abstract`, `norm_regularized_sub_lagrangeProjector_le`,
  `norm_projector_sub_le_of_noise`, `norm_regularized_projector_sub_le_of_noise`,
  `exists_open_nhds_nonlinear_regularized_error_le`.
- Section 3.3 (line 342): `lebesgueConstant_le_linfty_inv_mul`.

## Formalization Notes

In Section 3.1 of `arXiv:2512.04046v1` (lines 213–225), given $\Phi_{ij} = b_j(\xi_i)$, the text
sets $d_{\ell k} \coloneqq (\Phi^{-1})_{\ell k}$ and writes $\psi_\ell(\xi) = \sum_{k=1}^n
d_{\ell k} b_k(\xi)$, then substitutes $b_k(\xi_i) = \Phi_{ki}$ instead of $b_k(\xi_i) = \Phi_{ik}$
to claim $\psi_\ell(\xi_i) = (\Phi^{-1}\Phi)_{\ell i} = \delta_{\ell i}$. For general
non-symmetric collocation matrices $\Phi$, the cardinal property requires the transposed inverse
entry $(\Phi^{-1})_{k\ell}$, yielding $\sum_{k=1}^n \Phi_{ik} (\Phi^{-1})_{k\ell} =
(\Phi \Phi^{-1})_{i\ell} = \delta_{\ell i}$. We adopt $(\Phi^{-1})_{k\ell}$ in `cardinalBasis`,
prove in `cardinalBasis_eq_untransposed_of_isSymm` that both formulas coincide whenever $\Phi$ is
symmetric (including symmetric kernel collocation in Section 3.3), and establish in
`exists_unisolventNodes_untransposed_cardinal_ne_delta` and
`not_forall_untransposed_cardinal_delta` that the un-transposed sum fails the Kronecker delta
condition on a genuine unisolvent basis in $\mathbb{R}^2$.
-/

public section

noncomputable section

open MeasureTheory
open scoped BoundedContinuousFunction ENNReal Matrix Matrix.Norms.Operator NNReal

namespace Papers.arxiv_2512_04046

/-! ### Collocation matrix and Lagrange unisolvence -/

/-- The collocation (interpolation) matrix $\Phi$ associated with basis functions `b : ι → Ω → ℝ`
and sampling nodes `ξ : ι → Ω`, with entries $\Phi_{ij} = b_j(\xi_i)$. -/
def interpMatrix {Ω ι : Type*} (b : ι → Ω → ℝ) (ξ : ι → Ω) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ b j (ξ i)

/-- Explicit matrix constructor characterization of `interpMatrix`. -/
theorem interpMatrix_def {Ω ι : Type*} (b : ι → Ω → ℝ) (ξ : ι → Ω) :
    interpMatrix b ξ = Matrix.of fun i j ↦ b j (ξ i) := by
  rfl

/-- Entrywise evaluation of `interpMatrix`: the $(i, j)$-entry is $b_j(\xi_i)$. -/
@[simp, grind =]
theorem interpMatrix_apply {Ω ι : Type*} (b : ι → Ω → ℝ) (ξ : ι → Ω) (i j : ι) :
    interpMatrix b ξ i j = b j (ξ i) := by
  rfl

/-- The interpolation coefficient vector $\Phi^{-1} y$ solving the collocation linear system for
prescribed nodal values `y : ι → ℝ`. -/
def interpCoeffsVec {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → Ω → ℝ) (ξ : ι → Ω) (y : ι → ℝ) : ι → ℝ :=
  (interpMatrix b ξ)⁻¹ *ᵥ y

/-- Unfolding characterization of `interpCoeffsVec` as `(interpMatrix b ξ)⁻¹ *ᵥ y`. -/
theorem interpCoeffsVec_def {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → Ω → ℝ) (ξ : ι → Ω) (y : ι → ℝ) :
    interpCoeffsVec b ξ y = (interpMatrix b ξ)⁻¹ *ᵥ y := by
  rfl

/-- When the collocation matrix has invertible determinant, `interpCoeffsVec b ξ y` solves the
collocation system $\Phi c = y$. -/
theorem interpMatrix_mulVec_interpCoeffsVec {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → Ω → ℝ} {ξ : ι → Ω} (hΦ : IsUnit (interpMatrix b ξ).det) (y : ι → ℝ) :
    interpMatrix b ξ *ᵥ interpCoeffsVec b ξ y = y := by
  rw [interpCoeffsVec_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hΦ, Matrix.one_mulVec]

/-- When the collocation matrix has invertible determinant, the collocation system $\Phi c = y$
admits the unique solution `c = interpCoeffsVec b ξ y`. -/
theorem interpMatrix_mulVec_eq_iff {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → Ω → ℝ} {ξ : ι → Ω} (hΦ : IsUnit (interpMatrix b ξ).det) (c y : ι → ℝ) :
    interpMatrix b ξ *ᵥ c = y ↔ c = interpCoeffsVec b ξ y := by
  constructor
  · intro hc
    rw [← hc, interpCoeffsVec_def, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΦ,
      Matrix.one_mulVec]
  · rintro rfl
    exact interpMatrix_mulVec_interpCoeffsVec hΦ y

/-- Non-singularity of the collocation matrix implies that the sampling nodes `ξ` are pairwise
distinct. -/
theorem injective_nodes_of_isUnit_det {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → Ω → ℝ} {ξ : ι → Ω} (hΦ : IsUnit (interpMatrix b ξ).det) :
    Function.Injective ξ := by
  intro i₁ i₂ hξ
  by_contra hne
  have hrow : ∀ j, interpMatrix b ξ i₁ j = interpMatrix b ξ i₂ j := fun j ↦ by simp [hξ]
  exact hΦ.ne_zero (Matrix.det_zero_of_row_eq hne (funext hrow))

/-- Non-singularity of the collocation matrix implies linear independence of the basis family
`b : ι → Ω → ℝ`. -/
theorem linearIndependent_of_isUnit_det {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → Ω → ℝ} {ξ : ι → Ω} (hΦ : IsUnit (interpMatrix b ξ).det) :
    LinearIndependent ℝ b := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : interpMatrix b ξ *ᵥ c = 0 := by
    ext i
    have hi := congr_fun hc (ξ i)
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
  have hc0 : c = 0 := by
    rw [(interpMatrix_mulVec_eq_iff hΦ c 0).mp hmul, interpCoeffsVec_def, Matrix.mulVec_zero]
  intro i
  exact congr_fun hc0 i

/-- A family of nodes `ξ : ι → EuclideanSpace ℝ (Fin m)` is unisolvent for Lagrange interpolation
in the span of bounded continuous basis functions `b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)` if `b`
is linearly independent and the zero function is the unique element of $\mathrm{span}(b)$ vanishing
at every node $\xi_i$. -/
def IsUnisolventNodes {m : ℕ} {ι : Type*}
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m)) : Prop :=
  LinearIndependent ℝ b ∧
    ∀ g ∈ Submodule.span ℝ (Set.range b), (∀ i, g (ξ i) = 0) → g = 0

/-- Unfolding definition of `IsUnisolventNodes`. -/
theorem isUnisolventNodes_def {m : ℕ} {ι : Type*}
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m)) :
    IsUnisolventNodes b ξ =
      (LinearIndependent ℝ b ∧
        ∀ g ∈ Submodule.span ℝ (Set.range b), (∀ i, g (ξ i) = 0) → g = 0) := by
  rfl

/-- Logical characterization of `IsUnisolventNodes`. -/
@[simp, grind =]
theorem isUnisolventNodes_iff {m : ℕ} {ι : Type*}
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m)) :
    IsUnisolventNodes b ξ ↔
      LinearIndependent ℝ b ∧
        ∀ g ∈ Submodule.span ℝ (Set.range b), (∀ i, g (ξ i) = 0) → g = 0 := by
  rfl

/-- For a finite index type `ι`, Lagrange unisolvence of nodes `ξ` with respect to bounded
continuous basis functions `b` is equivalent to non-singularity of the collocation matrix
`interpMatrix (fun j x ↦ b j x) ξ`. -/
theorem isUnisolventNodes_iff_isUnit_det {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)} {ξ : ι → EuclideanSpace ℝ (Fin m)} :
    IsUnisolventNodes b ξ ↔ IsUnit (interpMatrix (fun j x ↦ b j x) ξ).det := by
  constructor
  · rintro ⟨hli, hzero⟩
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨c, hc_ne, hmul⟩ :=
      (Matrix.exists_mulVec_eq_zero_iff (M := interpMatrix (fun j x ↦ b j x) ξ)).mpr hdet
    let g : EuclideanSpace ℝ (Fin m) →ᵇ ℝ := ∑ j, c j • b j
    have hg_mem : g ∈ Submodule.span ℝ (Set.range b) :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hg_nodes : ∀ i, g (ξ i) = 0 := by
      intro i
      have hi := congr_fun hmul i
      simpa [g, Matrix.mulVec, dotProduct, mul_comm] using hi
    have hg_zero : ∑ j, c j • b j = 0 := hzero g hg_mem hg_nodes
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hli c hg_zero))
  · intro hΦ
    refine ⟨?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      have hfn : ∑ j, c j • (fun x ↦ b j x) = 0 := by
        ext x
        have hx : (∑ j, c j • b j) x = 0 := by simp [hc]
        simpa using hx
      exact Fintype.linearIndependent_iff.mp (linearIndependent_of_isUnit_det hΦ) c hfn
    · intro g hg hnodes
      obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hg
      have hmul : interpMatrix (fun j x ↦ b j x) ξ *ᵥ c = 0 := by
        ext i
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hnodes i
      have hc0 : c = 0 := by
        rw [(interpMatrix_mulVec_eq_iff hΦ c 0).mp hmul, interpCoeffsVec_def, Matrix.mulVec_zero]
      simp [hc0]

/-- Non-singularity of the collocation matrix extracted directly from `IsUnisolventNodes`. -/
theorem IsUnisolventNodes.isUnit_det {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)} {ξ : ι → EuclideanSpace ℝ (Fin m)}
    (hξ : IsUnisolventNodes b ξ) :
    IsUnit (interpMatrix (fun j x ↦ b j x) ξ).det :=
  isUnisolventNodes_iff_isUnit_det.mp hξ

/-- Pairwise distinctness of unisolvent sampling nodes `ξ`. -/
theorem IsUnisolventNodes.injective {m : ℕ} {ι : Type*} [Finite ι]
    {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)} {ξ : ι → EuclideanSpace ℝ (Fin m)}
    (hξ : IsUnisolventNodes b ξ) :
    Function.Injective ξ := by
  classical
  cases nonempty_fintype ι
  exact injective_nodes_of_isUnit_det hξ.isUnit_det

/-! ### Bounded continuous function space and $L_\infty(\mathbb{R}^m) \cap C(\mathbb{R}^m)$ -/

private theorem isOpenPosMeasure_volume_euclideanSpace (m : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin m))).IsOpenPosMeasure := by
  rw [← (EuclideanSpace.basisFun (Fin m) ℝ).addHaar_eq_volume]
  infer_instance

private theorem abs_le_toReal_eLpNorm_top_of_continuous {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : Continuous f)
    (hLp : MemLp f ⊤ (volume : Measure (EuclideanSpace ℝ (Fin m))))
    (x : EuclideanSpace ℝ (Fin m)) :
    |f x| ≤ (eLpNorm f ⊤ (volume : Measure (EuclideanSpace ℝ (Fin m)))).toReal := by
  have hae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      ‖f y‖ₑ ≤ eLpNorm f ⊤ volume := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact eNorm_ae_le_eLpNormEssSup f volume
  have hne_top : eLpNorm f ⊤ (volume : Measure (EuclideanSpace ℝ (Fin m))) ≠ ⊤ :=
    ne_of_lt hLp.eLpNorm_lt_top
  have hae_real : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      |f y| ≤ (eLpNorm f ⊤ volume).toReal := by
    filter_upwards [hae] with y hy
    have hfy : (‖f y‖₊ : ℝ) ≤ (eLpNorm f ⊤ volume).toReal :=
      (ENNReal.toReal_le_toReal ENNReal.coe_ne_top hne_top).mpr hy
    simpa [Real.norm_eq_abs] using hfy
  let U : Set (EuclideanSpace ℝ (Fin m)) := {y | (eLpNorm f ⊤ volume).toReal < |f y|}
  have hU_open : IsOpen U := isOpen_lt continuous_const hf.abs
  have hU_zero : volume U = 0 := by
    rw [ae_iff] at hae_real
    have hset : U = {y | ¬ |f y| ≤ (eLpNorm f ⊤ volume).toReal} := by
      ext y
      simp [U]
    rw [hset]
    exact hae_real
  by_contra hx
  exact (isOpenPosMeasure_volume_euclideanSpace m).open_pos U hU_open ⟨x, lt_of_not_ge hx⟩
    hU_zero

/-- A continuous real-valued function on $\mathbb{R}^m$ belongs to $L_\infty(\mathbb{R}^m)$ with
respect to Lebesgue measure if and only if it is pointwise uniformly bounded everywhere on
$\mathbb{R}^m$. -/
theorem continuous_memLp_top_volume_iff {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : Continuous f) :
    MemLp f ⊤ (volume : Measure (EuclideanSpace ℝ (Fin m))) ↔ ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  refine ⟨fun hLp ↦ ⟨(eLpNorm f ⊤ volume).toReal,
    abs_le_toReal_eLpNorm_top_of_continuous hf hLp⟩, ?_⟩
  rintro ⟨C, hC⟩
  exact memLp_top_of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

/-- Every bounded continuous function on $\mathbb{R}^m$ belongs to $L_\infty(\mathbb{R}^m)$ with
respect to Lebesgue measure. -/
theorem memLp_top_volume_coe {m : ℕ} (f : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) :
    MemLp (f : EuclideanSpace ℝ (Fin m) → ℝ) ⊤ (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  BoundedContinuousFunction.memLp_top f

/-- For any bounded continuous function on $\mathbb{R}^m$, its $L_\infty$ essential supremum norm
with respect to Lebesgue measure equals its uniform supremum norm `‖f‖`. -/
theorem toReal_eLpNorm_top_volume_eq_norm {m : ℕ} (f : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) :
    (eLpNorm (f : EuclideanSpace ℝ (Fin m) → ℝ) ⊤
      (volume : Measure (EuclideanSpace ℝ (Fin m)))).toReal = ‖f‖ := by
  have hLp : MemLp (f : EuclideanSpace ℝ (Fin m) → ℝ) ⊤
      (volume : Measure (EuclideanSpace ℝ (Fin m))) := memLp_top_volume_coe f
  have heLp : eLpNorm (f : EuclideanSpace ℝ (Fin m) → ℝ) ⊤
      (volume : Measure (EuclideanSpace ℝ (Fin m))) ≤ ENNReal.ofReal ‖f‖ := by
    rw [eLpNorm_exponent_top f.continuous.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall f.norm_coe_le_norm)
  refine le_antisymm ?_ ?_
  · calc
      (eLpNorm (f : EuclideanSpace ℝ (Fin m) → ℝ) ⊤
          (volume : Measure (EuclideanSpace ℝ (Fin m)))).toReal
        ≤ (ENNReal.ofReal ‖f‖).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp
      _ = ‖f‖ := ENNReal.toReal_ofReal (norm_nonneg f)
  · refine (BoundedContinuousFunction.norm_le ENNReal.toReal_nonneg).mpr fun x ↦ ?_
    simpa [Real.norm_eq_abs] using abs_le_toReal_eLpNorm_top_of_continuous f.continuous hLp x

/-! ### Cardinal (Lagrange) basis and non-symmetric counterexample -/

/-- The global Lagrange (cardinal) basis $\psi_\ell = \sum_k (\Phi^{-1})_{k\ell} b_k$ associated
with bounded continuous basis functions `b` and sampling nodes `ξ`. -/
def cardinalBasis {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m)) (ℓ : ι) :
    EuclideanSpace ℝ (Fin m) →ᵇ ℝ :=
  ∑ k, (interpMatrix (fun j x ↦ b j x) ξ)⁻¹ k ℓ • b k

/-- Unfolding characterization of `cardinalBasis`. -/
theorem cardinalBasis_def {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m)) (ℓ : ι) :
    cardinalBasis b ξ ℓ = ∑ k, (interpMatrix (fun j x ↦ b j x) ξ)⁻¹ k ℓ • b k := by
  rfl

/-- Pointwise evaluation of `cardinalBasis b ξ ℓ` at `x : EuclideanSpace ℝ (Fin m)`. -/
@[simp, grind =]
theorem cardinalBasis_apply {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m))
    (ℓ : ι) (x : EuclideanSpace ℝ (Fin m)) :
    cardinalBasis b ξ ℓ x = ∑ k, (interpMatrix (fun j y ↦ b j y) ξ)⁻¹ k ℓ * b k x := by
  simp [cardinalBasis_def]

/-- Every cardinal basis function `cardinalBasis b ξ ℓ` belongs to $\mathrm{span}(b)$. -/
theorem cardinalBasis_mem_span {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m)) (ℓ : ι) :
    cardinalBasis b ξ ℓ ∈ Submodule.span ℝ (Set.range b) :=
  Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- When the collocation matrix has invertible determinant, `cardinalBasis` satisfies the Kronecker
delta relation $\psi_\ell(\xi_i) = \delta_{\ell i}$. -/
theorem cardinalBasis_apply_node_of_isUnit_det {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)} {ξ : ι → EuclideanSpace ℝ (Fin m)}
    (hΦ : IsUnit (interpMatrix (fun j x ↦ b j x) ξ).det) (ℓ i : ι) :
    cardinalBasis b ξ ℓ (ξ i) = if ℓ = i then 1 else 0 := by
  let Φ := interpMatrix (fun j x ↦ b j x) ξ
  have hmul : (Φ * Φ⁻¹) i ℓ = (1 : Matrix ι ι ℝ) i ℓ := by
    rw [Matrix.mul_nonsing_inv Φ hΦ]
  calc
    cardinalBasis b ξ ℓ (ξ i) = ∑ k, Φ⁻¹ k ℓ * Φ i k := by simp [Φ]
    _ = ∑ k, Φ i k * Φ⁻¹ k ℓ := by simp_rw [mul_comm]
    _ = (Φ * Φ⁻¹) i ℓ := Matrix.mul_apply.symm
    _ = (1 : Matrix ι ι ℝ) i ℓ := hmul
    _ = if ℓ = i then 1 else 0 := by simp [Matrix.one_apply, eq_comm]

/-- For unisolvent nodes `ξ`, the cardinal basis functions satisfy the Kronecker delta property
$\psi_\ell(\xi_i) = \delta_{\ell i}$. -/
theorem cardinalBasis_apply_node {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)} {ξ : ι → EuclideanSpace ℝ (Fin m)}
    (hξ : IsUnisolventNodes b ξ) (ℓ i : ι) :
    cardinalBasis b ξ ℓ (ξ i) = if ℓ = i then 1 else 0 :=
  cardinalBasis_apply_node_of_isUnit_det hξ.isUnit_det ℓ i

/-- Under Lagrange unisolvence, `cardinalBasis b ξ` is linearly independent and spans the exact
same subspace as `b`. -/
theorem linearIndependent_and_span_cardinalBasis {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)} {ξ : ι → EuclideanSpace ℝ (Fin m)}
    (hξ : IsUnisolventNodes b ξ) :
    LinearIndependent ℝ (cardinalBasis b ξ) ∧
      Submodule.span ℝ (Set.range (cardinalBasis b ξ)) = Submodule.span ℝ (Set.range b) := by
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi : (∑ ℓ, c ℓ • cardinalBasis b ξ ℓ) (ξ i) = 0 := by simp [hc]
    simpa [cardinalBasis_apply_node hξ] using hi
  · rw [Submodule.span_le]
    rintro _ ⟨ℓ, rfl⟩
    exact cardinalBasis_mem_span b ξ ℓ
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    let Φ := interpMatrix (fun k x ↦ b k x) ξ
    have hbj : b j = ∑ ℓ, Φ ℓ j • cardinalBasis b ξ ℓ := by
      ext x
      have hinv : (Φ⁻¹ * Φ) = 1 := Matrix.nonsing_inv_mul Φ hξ.isUnit_det
      calc
        b j x = ∑ k, (1 : Matrix ι ι ℝ) k j * b k x := by simp [Matrix.one_apply]
        _ = ∑ k, (Φ⁻¹ * Φ) k j * b k x := by rw [hinv]
        _ = ∑ k, (∑ ℓ, Φ⁻¹ k ℓ * Φ ℓ j) * b k x := by simp_rw [Matrix.mul_apply]
        _ = ∑ ℓ, Φ ℓ j * ∑ k, Φ⁻¹ k ℓ * b k x := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        _ = (∑ ℓ, Φ ℓ j • cardinalBasis b ξ ℓ) x := by simp [Φ]
    rw [hbj]
    exact Submodule.sum_mem _ fun ℓ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨ℓ, rfl⟩)

/-- Whenever the collocation matrix is symmetric (as in symmetric kernel interpolation), the
repaired cardinal basis coincides identically with the un-transposed sum
$\sum_k (\Phi^{-1})_{\ell k} b_k$. -/
theorem cardinalBasis_eq_untransposed_of_isSymm {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)} {ξ : ι → EuclideanSpace ℝ (Fin m)}
    (hSymm : (interpMatrix (fun j x ↦ b j x) ξ).IsSymm) (ℓ : ι) :
    cardinalBasis b ξ ℓ = ∑ k, (interpMatrix (fun j x ↦ b j x) ξ)⁻¹ ℓ k • b k := by
  rw [cardinalBasis_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinvSymm : (interpMatrix (fun j x ↦ b j x) ξ)⁻¹.IsSymm := hSymm.inv
  have hkℓ : (interpMatrix (fun j x ↦ b j x) ξ)⁻¹ k ℓ =
      (interpMatrix (fun j x ↦ b j x) ξ)⁻¹ ℓ k := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hinvSymm ℓ) k
  rw [hkℓ]

/-- Explicit counterexample in $\mathbb{R}^2$ with two unisolvent nodes ($\det \Phi = 1/2$) showing
that the un-transposed formula $\psi^{\mathrm{raw}}_\ell = \sum_k (\Phi^{-1})_{\ell k} b_k$ yields
$\psi^{\mathrm{raw}}_0(\xi_1) = 1 \neq 0$ and $\psi^{\mathrm{raw}}_1(\xi_0) = -1 \neq 0$. -/
theorem exists_unisolventNodes_untransposed_cardinal_ne_delta :
    ∃ (b : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ᵇ ℝ)) (ξ : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsUnisolventNodes b ξ ∧
        (interpMatrix (fun j x ↦ b j x) ξ).det = 1 / 2 ∧
        (∑ k : Fin 2, (interpMatrix (fun j x ↦ b j x) ξ)⁻¹ 0 k • b k) (ξ 1) = 1 ∧
        (∑ k : Fin 2, (interpMatrix (fun j x ↦ b j x) ξ)⁻¹ 1 k • b k) (ξ 0) = -1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hcont₁ : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖x - e₀‖ ^ 2)⁻¹) := by
    refine Continuous.inv₀ ?_ fun x ↦ by positivity
    exact continuous_const.add ((continuous_id.sub continuous_const).norm.pow 2)
  have hbdd₁ : ∀ x : EuclideanSpace ℝ (Fin 2), ‖(1 + ‖x - e₀‖ ^ 2)⁻¹‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x - e₀‖])
  let b₁ : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ (1 + ‖x - e₀‖ ^ 2)⁻¹) hcont₁ 1 hbdd₁
  let b : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ᵇ ℝ) := ![BoundedContinuousFunction.const _ 1, b₁]
  let ξ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, e₀]
  let Φ : Matrix (Fin 2) (Fin 2) ℝ := interpMatrix (fun j x ↦ b j x) ξ
  have hΦ00 : Φ 0 0 = 1 := by simp [Φ, b, ξ]
  have hΦ01 : Φ 0 1 = 1 / 2 := by
    change b₁ 0 = 1 / 2
    simp [b₁, BoundedContinuousFunction.coe_ofNormedAddCommGroup, he₀_norm]
    norm_num
  have hΦ10 : Φ 1 0 = 1 := by simp [Φ, b, ξ]
  have hΦ11 : Φ 1 1 = 1 := by
    change b₁ e₀ = 1
    simp [b₁, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  have hdet : Φ.det = 1 / 2 := by
    rw [Matrix.det_fin_two, hΦ00, hΦ01, hΦ10, hΦ11]
    norm_num
  have hUnit : IsUnit Φ.det := by
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; -2, 2]
  have hΦM : Φ * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, M, hΦ00, hΦ01, hΦ10, hΦ11] <;>
      norm_num
  have hΦinv : Φ⁻¹ = M := by
    calc
      Φ⁻¹ = Φ⁻¹ * (Φ * M) := by rw [hΦM, Matrix.mul_one]
      _ = M := Matrix.nonsing_inv_mul_cancel_left Φ M hUnit
  refine ⟨b, ξ, isUnisolventNodes_iff_isUnit_det.mpr hUnit, hdet, ?_, ?_⟩
  · change (∑ k : Fin 2, Φ⁻¹ 0 k • b k) (ξ 1) = 1
    have hb01 : b 0 (ξ 1) = 1 := hΦ10
    have hb11 : b 1 (ξ 1) = 1 := hΦ11
    simp [Fin.sum_univ_two, hΦinv, M, hb01, hb11]
    norm_num
  · change (∑ k : Fin 2, Φ⁻¹ 1 k • b k) (ξ 0) = -1
    have hb00 : b 0 (ξ 0) = 1 := hΦ00
    have hb10 : b 1 (ξ 0) = 1 / 2 := hΦ01
    simp [Fin.sum_univ_two, hΦinv, M, hb00, hb10]
    norm_num

/-- Negation of the universal Kronecker delta claim for the un-transposed cardinal sum
$\sum_k (\Phi^{-1})_{\ell k} b_k$ on unisolvent node configurations in $\mathbb{R}^2$. -/
theorem not_forall_untransposed_cardinal_delta :
    ¬ ∀ (b : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ᵇ ℝ)) (ξ : Fin 2 → EuclideanSpace ℝ (Fin 2)),
        IsUnisolventNodes b ξ →
          ∀ ℓ i : Fin 2,
            (∑ k : Fin 2, (interpMatrix (fun j x ↦ b j x) ξ)⁻¹ ℓ k • b k) (ξ i) =
              if ℓ = i then 1 else 0 := by
  intro hall
  obtain ⟨b, ξ, hξ, _, h01, _⟩ := exists_unisolventNodes_untransposed_cardinal_ne_delta
  have h := hall b ξ hξ 0 1
  rw [h01] at h
  norm_num at h

/-! ### Lagrange interpolation projector, Lebesgue function, and operator norm -/

/-- The continuous linear Lagrange interpolation operator $\Pi : C_b(\mathbb{R}^m) \toL[\mathbb{R}]
C_b(\mathbb{R}^m)$ mapping $f$ to $\sum_i f(\xi_i) \psi_i$. -/
def lagrangeProjectorCLM {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m)) :
    (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) :=
  ∑ i, (BoundedContinuousFunction.evalCLM ℝ (ξ i)).smulRight (cardinalBasis b ξ i)

/-- Unfolding characterization of `lagrangeProjectorCLM` as a finite sum of rank-one evaluation
operators. -/
theorem lagrangeProjectorCLM_def {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m)) :
    lagrangeProjectorCLM b ξ =
      ∑ i, (BoundedContinuousFunction.evalCLM ℝ (ξ i)).smulRight (cardinalBasis b ξ i) := by
  rfl

/-- Action of `lagrangeProjectorCLM b ξ` on a bounded continuous function `f`. -/
@[simp, grind =]
theorem lagrangeProjectorCLM_apply {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) :
    lagrangeProjectorCLM b ξ f = ∑ i, f (ξ i) • cardinalBasis b ξ i := by
  simp [lagrangeProjectorCLM_def]

/-- Pointwise evaluation of `lagrangeProjectorCLM b ξ f` at `x : EuclideanSpace ℝ (Fin m)`. -/
theorem lagrangeProjectorCLM_apply_eval {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    lagrangeProjectorCLM b ξ f x = ∑ i, f (ξ i) * cardinalBasis b ξ i x := by
  simp [lagrangeProjectorCLM_apply]

/-- Expansion of `lagrangeProjectorCLM b ξ f` in the original basis `b` with collocation
coefficients `interpCoeffsVec (fun j x ↦ b j x) ξ (fun i ↦ f (ξ i))`. -/
theorem lagrangeProjectorCLM_eq_sum_interpCoeffsVec {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) :
    lagrangeProjectorCLM b ξ f =
      ∑ k, interpCoeffsVec (fun j x ↦ b j x) ξ (fun i ↦ f (ξ i)) k • b k := by
  ext x
  rw [lagrangeProjectorCLM_apply_eval]
  simp only [cardinalBasis_apply, interpCoeffsVec_def, Matrix.mulVec, dotProduct,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For every `f`, the interpolant `lagrangeProjectorCLM b ξ f` lies in $\mathrm{span}(b)$. -/
theorem lagrangeProjectorCLM_mem_span {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) :
    lagrangeProjectorCLM b ξ f ∈ Submodule.span ℝ (Set.range b) := by
  rw [lagrangeProjectorCLM_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (cardinalBasis_mem_span b ξ i)

/-- The Lagrange interpolation operator viewed with codomain restricted to the finite-dimensional
approximation subspace $\mathcal{B} = \mathrm{span}(b)$ equipped with the uniform norm. -/
def lagrangeProjectorToSpanCLM {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m)) :
    (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) →L[ℝ] Submodule.span ℝ (Set.range b) :=
  (lagrangeProjectorCLM b ξ).codRestrict (Submodule.span ℝ (Set.range b))
    (lagrangeProjectorCLM_mem_span b ξ)

/-- Unfolding characterization of `lagrangeProjectorToSpanCLM`. -/
theorem lagrangeProjectorToSpanCLM_def {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m)) :
    lagrangeProjectorToSpanCLM b ξ =
      (lagrangeProjectorCLM b ξ).codRestrict (Submodule.span ℝ (Set.range b))
        (lagrangeProjectorCLM_mem_span b ξ) := by
  rfl

/-- Coercing `lagrangeProjectorToSpanCLM b ξ f` back to the ambient space recovers
`lagrangeProjectorCLM b ξ f`. -/
@[simp, grind =]
theorem coe_lagrangeProjectorToSpanCLM_apply {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) :
    ((lagrangeProjectorToSpanCLM b ξ f : Submodule.span ℝ (Set.range b)) :
      EuclideanSpace ℝ (Fin m) →ᵇ ℝ) = lagrangeProjectorCLM b ξ f := by
  rfl

/-- The operator norm of `lagrangeProjectorToSpanCLM b ξ` equals that of `lagrangeProjectorCLM b ξ`
because $\mathrm{span}(b)$ carries the restricted uniform norm. -/
theorem norm_lagrangeProjectorToSpanCLM_eq {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m)) :
    ‖lagrangeProjectorToSpanCLM b ξ‖ = ‖lagrangeProjectorCLM b ξ‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    change ‖lagrangeProjectorCLM b ξ f‖ ≤ ‖lagrangeProjectorCLM b ξ‖ * ‖f‖
    exact (lagrangeProjectorCLM b ξ).le_opNorm f
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    exact (lagrangeProjectorToSpanCLM b ξ).le_opNorm f

/-- When the collocation matrix has invertible determinant, `lagrangeProjectorCLM b ξ f`
interpolates `f` exactly at every node $\xi_i$. -/
theorem lagrangeProjectorCLM_apply_node_of_isUnit_det {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)}
    {ξ : ι → EuclideanSpace ℝ (Fin m)}
    (hΦ : IsUnit (interpMatrix (fun j x ↦ b j x) ξ).det)
    (f : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) (i : ι) :
    lagrangeProjectorCLM b ξ f (ξ i) = f (ξ i) := by
  rw [lagrangeProjectorCLM_apply_eval]
  simp [cardinalBasis_apply_node_of_isUnit_det hΦ]

/-- Under Lagrange unisolvence, `lagrangeProjectorCLM b ξ f` interpolates `f` at every node
$\xi_i$. -/
theorem lagrangeProjectorCLM_apply_node {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)} {ξ : ι → EuclideanSpace ℝ (Fin m)}
    (hξ : IsUnisolventNodes b ξ) (f : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) (i : ι) :
    lagrangeProjectorCLM b ξ f (ξ i) = f (ξ i) :=
  lagrangeProjectorCLM_apply_node_of_isUnit_det hξ.isUnit_det f i

/-- Under Lagrange unisolvence, `lagrangeProjectorCLM b ξ` reproduces every element of
$\mathrm{span}(b)$. -/
theorem lagrangeProjectorCLM_eq_self_of_mem_span {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)} {ξ : ι → EuclideanSpace ℝ (Fin m)}
    (hξ : IsUnisolventNodes b ξ) {g : EuclideanSpace ℝ (Fin m) →ᵇ ℝ}
    (hg : g ∈ Submodule.span ℝ (Set.range b)) :
    lagrangeProjectorCLM b ξ g = g := by
  have hsub_mem : lagrangeProjectorCLM b ξ g - g ∈ Submodule.span ℝ (Set.range b) :=
    Submodule.sub_mem _ (lagrangeProjectorCLM_mem_span b ξ g) hg
  have hsub_zero : lagrangeProjectorCLM b ξ g - g = 0 := by
    refine hξ.2 _ hsub_mem fun i ↦ ?_
    rw [sub_apply, lagrangeProjectorCLM_apply_node hξ g i, sub_self]
  exact sub_eq_zero.mp hsub_zero

/-- Under Lagrange unisolvence, `lagrangeProjectorCLM b ξ` is an idempotent continuous linear
projector. -/
theorem lagrangeProjectorCLM_comp_self {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)} {ξ : ι → EuclideanSpace ℝ (Fin m)}
    (hξ : IsUnisolventNodes b ξ) :
    (lagrangeProjectorCLM b ξ).comp (lagrangeProjectorCLM b ξ) = lagrangeProjectorCLM b ξ := by
  ext f x
  rw [ContinuousLinearMap.comp_apply,
    lagrangeProjectorCLM_eq_self_of_mem_span hξ (lagrangeProjectorCLM_mem_span b ξ f)]

/-- The Lebesgue function $\lambda(x) = \sum_i |\psi_i(x)|$ associated with basis `b` and nodes
`ξ`. -/
def lebesgueFunction {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i, |cardinalBasis b ξ i x|

/-- Unfolding definition of `lebesgueFunction`. -/
theorem lebesgueFunction_def {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) :
    lebesgueFunction b ξ x = ∑ i, |cardinalBasis b ξ i x| := by
  rfl

/-- The Lebesgue constant $\Lambda = \sup_{x \in \mathbb{R}^m} \lambda(x)$ associated with bounded
continuous basis functions `b` and nodes `ξ`. -/
def lebesgueConstant {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m)) : ℝ :=
  sSup (Set.range (lebesgueFunction b ξ))

/-- Unfolding definition of `lebesgueConstant`. -/
theorem lebesgueConstant_def {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m)) :
    lebesgueConstant b ξ = sSup (Set.range (lebesgueFunction b ξ)) := by
  rfl

/-- The Lebesgue function is everywhere nonnegative. -/
theorem lebesgueFunction_nonneg {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ lebesgueFunction b ξ x :=
  Finset.sum_nonneg fun _i _ ↦ abs_nonneg _

/-- Because each cardinal basis function is bounded, the range of `lebesgueFunction b ξ` is bounded
above by $\sum_i \|\psi_i\|_\infty$. -/
theorem bddAbove_range_lebesgueFunction {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m)) :
    BddAbove (Set.range (lebesgueFunction b ξ)) := by
  refine ⟨∑ i, ‖cardinalBasis b ξ i‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [Real.norm_eq_abs] using (cardinalBasis b ξ i).norm_coe_le_norm x

/-- At every point `x`, `lebesgueFunction b ξ x` is bounded above by `lebesgueConstant b ξ`. -/
theorem lebesgueFunction_le_lebesgueConstant {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) :
    lebesgueFunction b ξ x ≤ lebesgueConstant b ξ :=
  le_csSup (bddAbove_range_lebesgueFunction b ξ) ⟨x, rfl⟩

/-- The Lebesgue constant is nonnegative. -/
theorem lebesgueConstant_nonneg {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m)) :
    0 ≤ lebesgueConstant b ξ :=
  (lebesgueFunction_nonneg b ξ 0).trans (lebesgueFunction_le_lebesgueConstant b ξ 0)

/-- At any unisolvent node $\xi_{i_0}$, the Lebesgue function evaluates to $1$. -/
theorem lebesgueFunction_node_eq_one {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)} {ξ : ι → EuclideanSpace ℝ (Fin m)}
    (hξ : IsUnisolventNodes b ξ) (i₀ : ι) :
    lebesgueFunction b ξ (ξ i₀) = 1 := by
  rw [lebesgueFunction_def]
  simp [cardinalBasis_apply_node hξ, apply_ite abs]

/-- For a nonempty set of unisolvent nodes, the Lebesgue constant satisfies $1 \leq \Lambda$. -/
theorem one_le_lebesgueConstant {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)} {ξ : ι → EuclideanSpace ℝ (Fin m)}
    (hξ : IsUnisolventNodes b ξ) :
    1 ≤ lebesgueConstant b ξ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [← lebesgueFunction_node_eq_one hξ i₀]
  exact lebesgueFunction_le_lebesgueConstant b ξ (ξ i₀)

/-- Upper bound $\|\Pi\|_{\mathrm{op}} \leq \Lambda$ holding unconditionally for any basis `b` and
nodes `ξ`. -/
theorem norm_lagrangeProjectorCLM_le_lebesgueConstant {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m)) :
    ‖lagrangeProjectorCLM b ξ‖ ≤ lebesgueConstant b ξ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (lebesgueConstant_nonneg b ξ) fun f ↦ ?_
  refine (BoundedContinuousFunction.norm_le
    (mul_nonneg (lebesgueConstant_nonneg b ξ) (norm_nonneg f))).mpr fun x ↦ ?_
  rw [Real.norm_eq_abs, lagrangeProjectorCLM_apply_eval]
  calc
    |∑ i, f (ξ i) * cardinalBasis b ξ i x|
      ≤ ∑ i, |f (ξ i) * cardinalBasis b ξ i x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |f (ξ i)| * |cardinalBasis b ξ i x| := by simp_rw [abs_mul]
    _ ≤ ∑ i, ‖f‖ * |cardinalBasis b ξ i x| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      gcongr
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (ξ i)
    _ = ‖f‖ * lebesgueFunction b ξ x := by rw [← Finset.mul_sum, lebesgueFunction_def]
    _ ≤ lebesgueConstant b ξ * ‖f‖ := by
      rw [mul_comm]
      gcongr
      exact lebesgueFunction_le_lebesgueConstant b ξ x

/-- Auxiliary tent-bump interpolation lemma: given pairwise distinct nodes `ξ : ι → ℝ^m` on a
nonempty finite index set `ι` and prescribed unit signs `ε : ι → ℝ` (`|ε i| = 1`), there exists a
bounded continuous function `f` with `‖f‖ = 1` and `f (ξ i) = ε i` for all `i`. -/
private theorem exists_norm_eq_one_apply_nodes_eq_signs {m : ℕ} {ι : Type*} [Finite ι]
    [Nonempty ι] {ξ : ι → EuclideanSpace ℝ (Fin m)} (hξ : Function.Injective ξ)
    (ε : ι → ℝ) (hε : ∀ i, |ε i| = 1) :
    ∃ f : EuclideanSpace ℝ (Fin m) →ᵇ ℝ, ‖f‖ = 1 ∧ ∀ i, f (ξ i) = ε i := by
  classical
  cases nonempty_fintype ι
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  by_cases hsub : Subsingleton ι
  · let f : EuclideanSpace ℝ (Fin m) →ᵇ ℝ := BoundedContinuousFunction.const _ (ε i₀)
    have hf_le : ‖f‖ ≤ 1 := by
      refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦ ?_
      simp [f, Real.norm_eq_abs, hε i₀]
    have hf_ge : 1 ≤ ‖f‖ := by
      calc
        1 = ‖f (ξ i₀)‖ := by simp [f, Real.norm_eq_abs, hε i₀]
        _ ≤ ‖f‖ := f.norm_coe_le_norm (ξ i₀)
    refine ⟨f, le_antisymm hf_le hf_ge, fun i ↦ ?_⟩
    have hi : i = i₀ := Subsingleton.elim i i₀
    simp [f, hi]
  · have hnt : Nontrivial ι := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨i₁, i₂, hne₁₂⟩ := hnt
    let S : Finset (ι × ι) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
    have hmemS : ∀ {i j : ι}, i ≠ j → (i, j) ∈ S := fun hij ↦
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩
    have hS : S.Nonempty := ⟨(i₁, i₂), hmemS hne₁₂⟩
    let δ : ℝ := S.inf' hS fun p ↦ dist (ξ p.1) (ξ p.2)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro p hp
      have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      exact dist_pos.mpr (hξ.ne hpne)
    have hδ_le : ∀ i j, i ≠ j → δ ≤ dist (ξ i) (ξ j) := fun i j hij ↦
      Finset.inf'_le (f := fun p : ι × ι ↦ dist (ξ p.1) (ξ p.2)) (hmemS hij)
    let φ : ι → EuclideanSpace ℝ (Fin m) → ℝ :=
      fun i y ↦ max 0 (1 - (2 / δ) * dist y (ξ i))
    have hφ_nonneg : ∀ i y, 0 ≤ φ i y := fun i y ↦ le_max_left _ _
    have hφ_le_one : ∀ i y, φ i y ≤ 1 := by
      intro i y
      refine max_le zero_le_one ?_
      have : 0 ≤ (2 / δ) * dist y (ξ i) := by positivity
      linarith
    have hφ_disj : ∀ y i j, i ≠ j → φ i y ≠ 0 → φ j y = 0 := by
      intro y i j hij hφi
      have hφi_pos : 0 < φ i y := lt_of_le_of_ne (hφ_nonneg i y) hφi.symm
      have hi_lt : 0 < 1 - (2 / δ) * dist y (ξ i) := by
        rcases lt_max_iff.mp hφi_pos with h | h
        · exact False.elim (lt_irrefl 0 h)
        · exact h
      have hdist_i : dist y (ξ i) < δ / 2 := by
        have hmul : 2 * dist y (ξ i) < δ := by
          have h1 : (2 / δ) * dist y (ξ i) < 1 := by linarith
          have h2 := mul_lt_mul_of_pos_right h1 hδ_pos
          calc
            2 * dist y (ξ i) = (2 / δ) * dist y (ξ i) * δ := by field_simp [hδ_pos.ne']
            _ < 1 * δ := h2
            _ = δ := one_mul δ
        linarith
      by_contra hφj
      have hφj_pos : 0 < φ j y := lt_of_le_of_ne (hφ_nonneg j y) (Ne.symm hφj)
      have hj_lt : 0 < 1 - (2 / δ) * dist y (ξ j) := by
        rcases lt_max_iff.mp hφj_pos with h | h
        · exact False.elim (lt_irrefl 0 h)
        · exact h
      have hdist_j : dist y (ξ j) < δ / 2 := by
        have hmul : 2 * dist y (ξ j) < δ := by
          have h1 : (2 / δ) * dist y (ξ j) < 1 := by linarith
          have h2 := mul_lt_mul_of_pos_right h1 hδ_pos
          calc
            2 * dist y (ξ j) = (2 / δ) * dist y (ξ j) * δ := by field_simp [hδ_pos.ne']
            _ < 1 * δ := h2
            _ = δ := one_mul δ
        linarith
      have htri : δ ≤ dist y (ξ i) + dist y (ξ j) := by
        calc
          δ ≤ dist (ξ i) (ξ j) := hδ_le i j hij
          _ ≤ dist (ξ i) y + dist y (ξ j) := dist_triangle (ξ i) y (ξ j)
          _ = dist y (ξ i) + dist y (ξ j) := by rw [dist_comm (ξ i) y]
      linarith
    have hφ_cont : ∀ i, Continuous (φ i) := fun _i ↦
      continuous_const.max
        (continuous_const.sub (continuous_const.mul (continuous_id.dist continuous_const)))
    have hφ_norm : ∀ i y, ‖φ i y‖ ≤ 1 := fun i y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg i y)]
      exact hφ_le_one i y
    let φBcf : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) := fun i ↦
      BoundedContinuousFunction.ofNormedAddCommGroup (φ i) (hφ_cont i) 1 (hφ_norm i)
    let f : EuclideanSpace ℝ (Fin m) →ᵇ ℝ := ∑ i, ε i • φBcf i
    have hf_eval : ∀ y, f y = ∑ i, ε i * φ i y := fun y ↦ by
      simp [f, φBcf, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    have hf_le : ‖f‖ ≤ 1 := by
      refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun y ↦ ?_
      rw [hf_eval y, Real.norm_eq_abs]
      by_cases hex : ∃ k, φ k y ≠ 0
      · obtain ⟨k, hky⟩ := hex
        have hsum : (∑ i, ε i * φ i y) = ε k * φ k y := by
          refine Finset.sum_eq_single k (fun i _ hik ↦ ?_)
            (fun hk ↦ False.elim (hk (Finset.mem_univ k)))
          rw [hφ_disj y k i hik.symm hky, mul_zero]
        rw [hsum, abs_mul, hε k, one_mul, abs_of_nonneg (hφ_nonneg k y)]
        exact hφ_le_one k y
      · push Not at hex
        simp [hex]
    have hf_nodes : ∀ j, f (ξ j) = ε j := by
      intro j
      rw [hf_eval (ξ j)]
      have hφjj : φ j (ξ j) = 1 := by simp [φ]
      have hsum : (∑ i, ε i * φ i (ξ j)) = ε j * φ j (ξ j) := by
        refine Finset.sum_eq_single j (fun i _ hij ↦ ?_)
          (fun hj ↦ False.elim (hj (Finset.mem_univ j)))
        have hne_one : φ j (ξ j) ≠ 0 := by rw [hφjj]; exact one_ne_zero
        rw [hφ_disj (ξ j) j i hij.symm hne_one, mul_zero]
      rw [hsum, hφjj, mul_one]
    have hf_ge : 1 ≤ ‖f‖ := by
      calc
        1 = ‖f (ξ i₀)‖ := by simp [Real.norm_eq_abs, hf_nodes i₀, hε i₀]
        _ ≤ ‖f‖ := f.norm_coe_le_norm (ξ i₀)
    exact ⟨f, le_antisymm hf_le hf_ge, hf_nodes⟩

/-- For any unisolvent node family `ξ`, the operator norm of the Lagrange interpolation projector
equals the Lebesgue constant $\Lambda = \sup_{x \in \mathbb{R}^m} \sum_i |\psi_i(x)|$. -/
theorem norm_lagrangeProjectorCLM_eq_lebesgueConstant {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)}
    {ξ : ι → EuclideanSpace ℝ (Fin m)} (hξ : IsUnisolventNodes b ξ) :
    ‖lagrangeProjectorCLM b ξ‖ = lebesgueConstant b ξ := by
  refine le_antisymm (norm_lagrangeProjectorCLM_le_lebesgueConstant b ξ) ?_
  refine csSup_le ⟨lebesgueFunction b ξ 0, 0, rfl⟩ ?_
  rintro _ ⟨x, rfl⟩
  by_cases hne : Nonempty ι
  · let ε : ι → ℝ := fun i ↦ if 0 ≤ cardinalBasis b ξ i x then 1 else -1
    have hε_abs : ∀ i, |ε i| = 1 := by
      intro i
      dsimp only [ε]
      split_ifs <;> norm_num
    obtain ⟨f, hf_norm, hf_nodes⟩ :=
      exists_norm_eq_one_apply_nodes_eq_signs hξ.injective ε hε_abs
    have hval : lagrangeProjectorCLM b ξ f x = lebesgueFunction b ξ x := by
      rw [lagrangeProjectorCLM_apply_eval, lebesgueFunction_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hf_nodes i]
      dsimp only [ε]
      split_ifs with hnonneg
      · rw [one_mul, abs_of_nonneg hnonneg]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hnonneg)]
    calc
      lebesgueFunction b ξ x = |lagrangeProjectorCLM b ξ f x| := by
        rw [hval, abs_of_nonneg (lebesgueFunction_nonneg b ξ x)]
      _ ≤ ‖lagrangeProjectorCLM b ξ f‖ := by
        simpa [Real.norm_eq_abs] using (lagrangeProjectorCLM b ξ f).norm_coe_le_norm x
      _ ≤ ‖lagrangeProjectorCLM b ξ‖ * ‖f‖ := (lagrangeProjectorCLM b ξ).le_opNorm f
      _ = ‖lagrangeProjectorCLM b ξ‖ := by rw [hf_norm, mul_one]
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simp [lebesgueFunction_def]

/-- Explicit characterization of the Lebesgue constant and operator norm as
$\sup_{x \in \mathbb{R}^m} \sum_i |\psi_i(x)|$ under Lagrange unisolvence. -/
theorem norm_lagrangeProjectorCLM_eq_sSup_sum_abs {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)} {ξ : ι → EuclideanSpace ℝ (Fin m)}
    (hξ : IsUnisolventNodes b ξ) :
    ‖lagrangeProjectorCLM b ξ‖ = sSup (Set.range fun x ↦ ∑ i, |cardinalBasis b ξ i x|) ∧
      lebesgueConstant b ξ = sSup (Set.range fun x ↦ ∑ i, |cardinalBasis b ξ i x|) := by
  have hL : lebesgueConstant b ξ = sSup (Set.range fun x ↦ ∑ i, |cardinalBasis b ξ i x|) := by
    rw [lebesgueConstant_def]
    rfl
  exact ⟨(norm_lagrangeProjectorCLM_eq_lebesgueConstant hξ).trans hL, hL⟩

/-- For unisolvent nodes `ξ`, the codomain-restricted Lagrange projector onto $\mathrm{span}(b)$
also has operator norm equal to `lebesgueConstant b ξ`. -/
theorem norm_lagrangeProjectorToSpanCLM_eq_lebesgueConstant {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)}
    {ξ : ι → EuclideanSpace ℝ (Fin m)} (hξ : IsUnisolventNodes b ξ) :
    ‖lagrangeProjectorToSpanCLM b ξ‖ = lebesgueConstant b ξ :=
  (norm_lagrangeProjectorToSpanCLM_eq b ξ).trans (norm_lagrangeProjectorCLM_eq_lebesgueConstant hξ)

/-- Upper bound on the Lebesgue constant in terms of the matrix $\ell^\infty$ operator norm of the
inverse collocation matrix:
$\Lambda \leq \|\Phi^{-1}\|_\infty \cdot |\iota| \cdot \max_\ell \|b_\ell\|_\infty$. -/
theorem lebesgueConstant_le_linfty_inv_mul {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (ξ : ι → EuclideanSpace ℝ (Fin m)) :
    lebesgueConstant b ξ ≤
      ‖(interpMatrix (fun j x ↦ b j x) ξ)⁻¹‖ * (Fintype.card ι : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty (fun ℓ ↦ ‖b ℓ‖) := by
  let Φ := interpMatrix (fun j x ↦ b j x) ξ
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun ℓ ↦ ‖b ℓ‖)
  refine csSup_le ⟨lebesgueFunction b ξ 0, 0, rfl⟩ ?_
  rintro _ ⟨x, rfl⟩
  have hrow : ∀ ℓ : ι, ∑ j : ι, |Φ⁻¹ ℓ j| ≤ ‖Φ⁻¹‖ := by
    intro ℓ
    rw [Matrix.linfty_opNorm_def]
    have hle : (∑ j : ι, ‖Φ⁻¹ ℓ j‖₊ : ℝ≥0) ≤
        Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖Φ⁻¹ i j‖₊ :=
      Finset.le_sup (f := fun i : ι ↦ ∑ j : ι, ‖Φ⁻¹ i j‖₊) (Finset.mem_univ ℓ)
    have hle_real : ((∑ j : ι, ‖Φ⁻¹ ℓ j‖₊ : ℝ≥0) : ℝ) ≤
        ((Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖Φ⁻¹ i j‖₊ : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.mpr hle
    simpa [NNReal.coe_sum, Real.norm_eq_abs] using hle_real
  calc
    lebesgueFunction b ξ x = ∑ j, |∑ ℓ, Φ⁻¹ ℓ j * b ℓ x| := by
      simp [lebesgueFunction_def, Φ]
    _ ≤ ∑ j, ∑ ℓ, |Φ⁻¹ ℓ j| * |b ℓ x| := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp_rw [abs_mul]
      exact le_rfl
    _ ≤ ∑ j, ∑ ℓ, |Φ⁻¹ ℓ j| * M := by
      refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun ℓ _ ↦ ?_
      gcongr
      have h1 : |b ℓ x| ≤ ‖b ℓ‖ := by simpa [Real.norm_eq_abs] using (b ℓ).norm_coe_le_norm x
      exact h1.trans (Finset.le_sup' (fun k ↦ ‖b k‖) (Finset.mem_univ ℓ))
    _ = ∑ ℓ, (∑ j, |Φ⁻¹ ℓ j|) * M := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ ↦ (Finset.sum_mul _ _ M).symm
    _ ≤ ∑ _ℓ : ι, ‖Φ⁻¹‖ * M := by
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      have hM_nonneg : 0 ≤ M := by
        obtain ⟨ℓ₀⟩ := ‹Nonempty ι›
        exact (norm_nonneg (b ℓ₀)).trans (Finset.le_sup' (fun k ↦ ‖b k‖) (Finset.mem_univ ℓ₀))
      exact mul_le_mul_of_nonneg_right (hrow ℓ) hM_nonneg
    _ = ‖Φ⁻¹‖ * (Fintype.card ι : ℝ) * M := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-! ### Regularized reconstruction error bounds, noise stability, and Fréchet extension -/

/-- Triangle-inequality decomposition of the total reconstruction error into the regularization
bias $\|x^\dagger - R_\alpha y\|$ and the interpolation propagation error
$\|R_\alpha y - R_\alpha(P y)\|$. -/
theorem norm_sub_regularized_projector_le {𝒳 𝒴 : Type*}
    [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [SeminormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
    (xDag : 𝒳) (Rα : 𝒴 →L[ℝ] 𝒳) (P : 𝒴 →L[ℝ] 𝒴) (y : 𝒴) :
    ‖xDag - Rα (P y)‖ ≤ ‖xDag - Rα y‖ + ‖Rα y - Rα (P y)‖ :=
  norm_sub_le_norm_sub_add_norm_sub xDag (Rα y) (Rα (P y))

/-- Every element `y` of `EuclideanSpace ℝ (Fin m) →ᵇ ℝ` admits a best uniform approximant `yStar`
inside any finite-dimensional subspace `𝓑`. -/
theorem exists_bestUniformApproximant_mem {m : ℕ}
    (𝓑 : Submodule ℝ (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) [FiniteDimensional ℝ 𝓑]
    (y : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) :
    ∃ yStar ∈ 𝓑, ∀ g ∈ 𝓑, ‖y - yStar‖ ≤ ‖y - g‖ := by
  have hK_compact : IsCompact (Metric.closedBall (0 : 𝓑) (2 * ‖y‖)) :=
    isCompact_closedBall (0 : 𝓑) (2 * ‖y‖)
  have h0K : (0 : 𝓑) ∈ Metric.closedBall (0 : 𝓑) (2 * ‖y‖) :=
    Metric.mem_closedBall_self (mul_nonneg zero_le_two (norm_nonneg y))
  have hφ_cont : Continuous (fun u : 𝓑 ↦ ‖y - (u : EuclideanSpace ℝ (Fin m) →ᵇ ℝ)‖) :=
    (continuous_const.sub continuous_subtype_val).norm
  obtain ⟨u₀, _, hu₀_min⟩ := hK_compact.exists_isMinOn ⟨0, h0K⟩ hφ_cont.continuousOn
  rw [isMinOn_iff] at hu₀_min
  have hu₀_le_y : ‖y - (u₀ : EuclideanSpace ℝ (Fin m) →ᵇ ℝ)‖ ≤ ‖y‖ := by
    have h0 := hu₀_min 0 h0K
    rwa [Submodule.coe_zero, sub_zero] at h0
  refine ⟨u₀, u₀.2, fun g hg ↦ ?_⟩
  rcases le_or_gt ‖g‖ (2 * ‖y‖) with hle | hgt
  · have huK : (⟨g, hg⟩ : 𝓑) ∈ Metric.closedBall (0 : 𝓑) (2 * ‖y‖) := by
      rw [Metric.mem_closedBall, dist_zero_right, ← Submodule.norm_coe]
      exact hle
    exact hu₀_min ⟨g, hg⟩ huK
  · have hrev : ‖g‖ ≤ ‖y‖ + ‖y - g‖ := by
      calc
        ‖g‖ = ‖y - (y - g)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖y‖ + ‖y - g‖ := norm_sub_le y (y - g)
    linarith

/-- Every element `y` of `EuclideanSpace ℝ (Fin m) →ᵇ ℝ` admits a best uniform approximant in the
span of any finite family `b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)`. -/
theorem exists_bestUniformApproximant_mem_span {m : ℕ} {ι : Type*} [Finite ι]
    (b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) (y : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) :
    ∃ yStar ∈ Submodule.span ℝ (Set.range b),
      ∀ g ∈ Submodule.span ℝ (Set.range b), ‖y - yStar‖ ≤ ‖y - g‖ := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range b)) :=
    FiniteDimensional.span_of_finite ℝ (Set.toFinite (Set.range b))
  exact exists_bestUniformApproximant_mem (Submodule.span ℝ (Set.range b)) y

/-- Abstract Banach-space propagation bound: if `P` fixes `yStar`, then
$\|R_\alpha y - R_\alpha(P y)\| \leq \|R_\alpha\| \|y - y^\star\| (1 + \|P\|)$. -/
theorem norm_regularized_sub_projector_le_abstract {𝒳 𝒴 : Type*}
    [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [SeminormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
    (Rα : 𝒴 →L[ℝ] 𝒳) (P : 𝒴 →L[ℝ] 𝒴) (y : 𝒴) {yStar : 𝒴} (hyStar : P yStar = yStar) :
    ‖Rα y - Rα (P y)‖ ≤ ‖Rα‖ * ‖y - yStar‖ * (1 + ‖P‖) := by
  have hsplit : y - P y = (y - yStar) - P (y - yStar) := by
    rw [map_sub, hyStar]
    abel
  calc
    ‖Rα y - Rα (P y)‖ = ‖Rα (y - P y)‖ := by rw [← map_sub]
    _ ≤ ‖Rα‖ * ‖y - P y‖ := Rα.le_opNorm _
    _ = ‖Rα‖ * ‖(y - yStar) - P (y - yStar)‖ := by rw [hsplit]
    _ ≤ ‖Rα‖ * (‖y - yStar‖ + ‖P (y - yStar)‖) := by
      gcongr
      exact norm_sub_le _ _
    _ ≤ ‖Rα‖ * (‖y - yStar‖ + ‖P‖ * ‖y - yStar‖) := by
      gcongr
      exact P.le_opNorm _
    _ = ‖Rα‖ * ‖y - yStar‖ * (1 + ‖P‖) := by ring

/-- Error estimate for linear regularization after Lagrange interpolation on unisolvent nodes: for
any `y` and any `yStar` in $\mathrm{span}(b)$ (in particular, any best $\|\cdot\|_\infty$
approximant of `y`),
$\|R_\alpha y - R_\alpha(\Pi y)\|_{\mathcal{X}} \leq \|R_\alpha\| \|y - y^\star\|_\infty
(1 + \sup_x \lambda(x))$. -/
theorem norm_regularized_sub_lagrangeProjector_le {m : ℕ} {𝒳 ι : Type*}
    [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳] [Fintype ι] [DecidableEq ι]
    (Rα : (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) →L[ℝ] 𝒳)
    {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)} {ξ : ι → EuclideanSpace ℝ (Fin m)}
    (hξ : IsUnisolventNodes b ξ) (y : EuclideanSpace ℝ (Fin m) →ᵇ ℝ)
    {yStar : EuclideanSpace ℝ (Fin m) →ᵇ ℝ} (hyStar : yStar ∈ Submodule.span ℝ (Set.range b)) :
    ‖Rα y - Rα (lagrangeProjectorCLM b ξ y)‖ ≤
      ‖Rα‖ * ‖y - yStar‖ * (1 + sSup (Set.range (lebesgueFunction b ξ))) := by
  have hbound :=
    norm_regularized_sub_projector_le_abstract Rα (lagrangeProjectorCLM b ξ) y
      (lagrangeProjectorCLM_eq_self_of_mem_span hξ hyStar)
  rwa [norm_lagrangeProjectorCLM_eq_lebesgueConstant hξ, lebesgueConstant_def] at hbound

/-- Regularized Lagrange interpolation error bound expressed directly in terms of
`lebesgueConstant b ξ`. -/
theorem norm_regularized_sub_lagrangeProjector_le_lebesgueConstant {m : ℕ} {𝒳 ι : Type*}
    [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳] [Fintype ι] [DecidableEq ι]
    (Rα : (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) →L[ℝ] 𝒳)
    {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)} {ξ : ι → EuclideanSpace ℝ (Fin m)}
    (hξ : IsUnisolventNodes b ξ) (y : EuclideanSpace ℝ (Fin m) →ᵇ ℝ)
    {yStar : EuclideanSpace ℝ (Fin m) →ᵇ ℝ} (hyStar : yStar ∈ Submodule.span ℝ (Set.range b)) :
    ‖Rα y - Rα (lagrangeProjectorCLM b ξ y)‖ ≤
      ‖Rα‖ * ‖y - yStar‖ * (1 + lebesgueConstant b ξ) := by
  rw [lebesgueConstant_def]
  exact norm_regularized_sub_lagrangeProjector_le Rα hξ y hyStar

/-- Regularized Lagrange interpolation error bound stated directly in terms of the metric distance
`Metric.infDist y (Submodule.span ℝ (Set.range b))` of best uniform approximation. -/
theorem norm_regularized_sub_lagrangeProjector_le_infDist {m : ℕ} {𝒳 ι : Type*}
    [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳] [Fintype ι] [DecidableEq ι]
    (Rα : (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) →L[ℝ] 𝒳)
    {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)} {ξ : ι → EuclideanSpace ℝ (Fin m)}
    (hξ : IsUnisolventNodes b ξ) (y : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) :
    ‖Rα y - Rα (lagrangeProjectorCLM b ξ y)‖ ≤
      ‖Rα‖ * Metric.infDist y (Submodule.span ℝ (Set.range b) :
        Set (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) * (1 + lebesgueConstant b ξ) := by
  obtain ⟨yStar, hyStar, hmin⟩ := exists_bestUniformApproximant_mem_span b y
  have hdist : ‖y - yStar‖ =
      Metric.infDist y (Submodule.span ℝ (Set.range b) :
        Set (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)) := by
    refine le_antisymm ?_ ?_
    · refine (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun g hg ↦ ?_
      rw [dist_eq_norm]
      exact hmin g hg
    · rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hyStar
  rw [← hdist]
  exact norm_regularized_sub_lagrangeProjector_le_lebesgueConstant Rα hξ y hyStar

/-- Stability of a continuous linear operator `P` under bounded data perturbations
`‖y - yTilde‖ ≤ ε`. -/
theorem norm_projector_sub_le_of_noise {𝒴 : Type*}
    [SeminormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
    (P : 𝒴 →L[ℝ] 𝒴) {y yTilde : 𝒴} {ε : ℝ} (hy : ‖y - yTilde‖ ≤ ε) :
    ‖P y - P yTilde‖ ≤ ε * ‖P‖ := by
  calc
    ‖P y - P yTilde‖ = ‖P (y - yTilde)‖ := by rw [← map_sub]
    _ ≤ ‖P‖ * ‖y - yTilde‖ := P.le_opNorm _
    _ ≤ ‖P‖ * ε := by gcongr
    _ = ε * ‖P‖ := mul_comm _ _

/-- Propagation of data noise `‖y - yTilde‖ ≤ ε` through both projection `P` and linear
regularization `Rα`. -/
theorem norm_regularized_projector_sub_le_of_noise {𝒳 𝒴 : Type*}
    [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [SeminormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
    (Rα : 𝒴 →L[ℝ] 𝒳) (P : 𝒴 →L[ℝ] 𝒴) {y yTilde : 𝒴} {ε : ℝ} (hy : ‖y - yTilde‖ ≤ ε) :
    ‖Rα (P y) - Rα (P yTilde)‖ ≤ ε * ‖Rα‖ * ‖P‖ := by
  calc
    ‖Rα (P y) - Rα (P yTilde)‖ = ‖Rα (P y - P yTilde)‖ := by rw [← map_sub]
    _ ≤ ‖Rα‖ * ‖P y - P yTilde‖ := Rα.le_opNorm _
    _ ≤ ‖Rα‖ * (ε * ‖P‖) := by
      gcongr
      exact norm_projector_sub_le_of_noise P hy
    _ = ε * ‖Rα‖ * ‖P‖ := by ring

/-- Noise stability of the Lagrange interpolation projector on unisolvent nodes in terms of
`lebesgueConstant b ξ`. -/
theorem norm_lagrangeProjector_sub_le_of_noise {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)} {ξ : ι → EuclideanSpace ℝ (Fin m)}
    (hξ : IsUnisolventNodes b ξ) {y yTilde : EuclideanSpace ℝ (Fin m) →ᵇ ℝ} {ε : ℝ}
    (hy : ‖y - yTilde‖ ≤ ε) :
    ‖lagrangeProjectorCLM b ξ y - lagrangeProjectorCLM b ξ yTilde‖ ≤
      ε * lebesgueConstant b ξ := by
  rw [← norm_lagrangeProjectorCLM_eq_lebesgueConstant hξ]
  exact norm_projector_sub_le_of_noise (lagrangeProjectorCLM b ξ) hy

/-- Noise stability of the regularized Lagrange interpolant $R_\alpha(\Pi y)$ on unisolvent nodes
in terms of `lebesgueConstant b ξ`. -/
theorem norm_regularized_lagrangeProjector_sub_le_of_noise {m : ℕ} {𝒳 ι : Type*}
    [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳] [Fintype ι] [DecidableEq ι]
    (Rα : (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) →L[ℝ] 𝒳)
    {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)} {ξ : ι → EuclideanSpace ℝ (Fin m)}
    (hξ : IsUnisolventNodes b ξ) {y yTilde : EuclideanSpace ℝ (Fin m) →ᵇ ℝ} {ε : ℝ}
    (hy : ‖y - yTilde‖ ≤ ε) :
    ‖Rα (lagrangeProjectorCLM b ξ y) - Rα (lagrangeProjectorCLM b ξ yTilde)‖ ≤
      ε * ‖Rα‖ * lebesgueConstant b ξ := by
  rw [← norm_lagrangeProjectorCLM_eq_lebesgueConstant hξ]
  exact norm_regularized_projector_sub_le_of_noise Rα (lagrangeProjectorCLM b ξ) hy

/-- Local error bound for a nonlinear regularizer `Rα : 𝒴 → 𝒳` that is Fréchet differentiable at
`y` with derivative `D`: there exists an open neighborhood `U` of `y` on which the linearization
remainder is at most `‖t‖` and on which any continuous linear operator `P` fixing `yStar` with
`P y ∈ U` satisfies $\|R_\alpha(P y) - R_\alpha(y)\| \leq (1 + \|P\|)(1 + \|D\|)
\|y - y^\star\|$. -/
theorem exists_open_nhds_nonlinear_regularized_error_le {𝒳 𝒴 : Type*}
    [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [NormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
    {Rα : 𝒴 → 𝒳} {D : 𝒴 →L[ℝ] 𝒳} {y : 𝒴} (hR : HasFDerivAt Rα D y) :
    ∃ U : Set 𝒴, IsOpen U ∧ y ∈ U ∧
      (∀ t : 𝒴, t + y ∈ U → ‖Rα (t + y) - Rα y - D t‖ ≤ ‖t‖) ∧
      ∀ (P : 𝒴 →L[ℝ] 𝒴) (yStar : 𝒴), P y ∈ U → P yStar = yStar →
        ‖Rα (P y) - Rα y‖ ≤ (1 + ‖P‖) * (1 + ‖D‖) * ‖y - yStar‖ := by
  have hev : ∀ᶠ x' in nhds y, ‖Rα x' - Rα y - D (x' - y)‖ ≤ 1 * ‖x' - y‖ :=
    hR.isLittleO.bound zero_lt_one
  obtain ⟨U, hU_sub, hU_open, hyU⟩ := mem_nhds_iff.mp hev
  have hrem : ∀ t : 𝒴, t + y ∈ U → ‖Rα (t + y) - Rα y - D t‖ ≤ ‖t‖ := by
    intro t ht
    have h := hU_sub ht
    simpa [add_sub_cancel_right] using h
  refine ⟨U, hU_open, hyU, hrem, ?_⟩
  intro P yStar hPy hyStar
  have ht : (P y - y) + y = P y := sub_add_cancel (P y) y
  have hrem_P : ‖Rα (P y) - Rα y - D (P y - y)‖ ≤ ‖P y - y‖ := by
    simpa [ht] using hrem (P y - y) (by simpa [ht] using hPy)
  have hP_sub : ‖P y - y‖ ≤ (1 + ‖P‖) * ‖y - yStar‖ := by
    have hsplit : P y - y = P (y - yStar) - (y - yStar) := by
      rw [map_sub, hyStar]
      abel
    calc
      ‖P y - y‖ = ‖P (y - yStar) - (y - yStar)‖ := by rw [hsplit]
      _ ≤ ‖P (y - yStar)‖ + ‖y - yStar‖ := norm_sub_le _ _
      _ ≤ ‖P‖ * ‖y - yStar‖ + ‖y - yStar‖ := by
        gcongr
        exact P.le_opNorm _
      _ = (1 + ‖P‖) * ‖y - yStar‖ := by ring
  calc
    ‖Rα (P y) - Rα y‖
      = ‖(Rα (P y) - Rα y - D (P y - y)) + D (P y - y)‖ := by rw [sub_add_cancel]
    _ ≤ ‖Rα (P y) - Rα y - D (P y - y)‖ + ‖D (P y - y)‖ := norm_add_le _ _
    _ ≤ ‖P y - y‖ + ‖D‖ * ‖P y - y‖ := by
      gcongr
      exact D.le_opNorm _
    _ = (1 + ‖D‖) * ‖P y - y‖ := by ring
    _ ≤ (1 + ‖D‖) * ((1 + ‖P‖) * ‖y - yStar‖) := by
      have hD_pos : 0 ≤ 1 + ‖D‖ := by positivity
      exact mul_le_mul_of_nonneg_left hP_sub hD_pos
    _ = (1 + ‖P‖) * (1 + ‖D‖) * ‖y - yStar‖ := by ring

/-- Specialization of the nonlinear Fréchet-differentiable regularization error bound to the
Lagrange interpolation projector on unisolvent nodes in $\mathbb{R}^m$. -/
theorem exists_open_nhds_nonlinear_lagrangeProjector_error_le {m : ℕ} {𝒳 ι : Type*}
    [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳] [Fintype ι] [DecidableEq ι]
    {Rα : (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) → 𝒳}
    {D : (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) →L[ℝ] 𝒳}
    {y : EuclideanSpace ℝ (Fin m) →ᵇ ℝ} (hR : HasFDerivAt Rα D y)
    {b : ι → (EuclideanSpace ℝ (Fin m) →ᵇ ℝ)} {ξ : ι → EuclideanSpace ℝ (Fin m)}
    (hξ : IsUnisolventNodes b ξ) :
    ∃ U : Set (EuclideanSpace ℝ (Fin m) →ᵇ ℝ), IsOpen U ∧ y ∈ U ∧
      (∀ t : EuclideanSpace ℝ (Fin m) →ᵇ ℝ, t + y ∈ U → ‖Rα (t + y) - Rα y - D t‖ ≤ ‖t‖) ∧
      ∀ yStar ∈ Submodule.span ℝ (Set.range b), lagrangeProjectorCLM b ξ y ∈ U →
        ‖Rα (lagrangeProjectorCLM b ξ y) - Rα y‖ ≤
          (1 + lebesgueConstant b ξ) * (1 + ‖D‖) * ‖y - yStar‖ := by
  obtain ⟨U, hU_open, hyU, hrem, hbound⟩ := exists_open_nhds_nonlinear_regularized_error_le hR
  refine ⟨U, hU_open, hyU, hrem, fun yStar hyStar hPy ↦ ?_⟩
  have h := hbound (lagrangeProjectorCLM b ξ) yStar hPy
    (lagrangeProjectorCLM_eq_self_of_mem_span hξ hyStar)
  rwa [norm_lagrangeProjectorCLM_eq_lebesgueConstant hξ] at h

end Papers.arxiv_2512_04046

end

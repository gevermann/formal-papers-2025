module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damien Martins Gomes, "Towards Practical
   Second-Order Optimizers in Deep Learning: Insights from Fisher Information Analysis",
   arXiv:2504.20096 (v1), https://arxiv.org/abs/2504.20096. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Probability.Independence.Integration

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries, Neural Network Curvature, and Kronecker Diagnostics

Foundational definitions and preliminary theorems for `arXiv:2504.20096v1` (*Towards Practical
Second-Order Optimizers in Deep Learning: Insights from Fisher Information Analysis* by Damien
Martins Gomes), formalizing Chapter 2 and Sections 3.1–3.2 under standard Lean axioms.

## Main declarations

- **Empirical moments & Fisher information (`Chapter_2.tex`, Section 2.1.2)**: `empiricalMean`,
  `empiricalSecondMoment`, `empiricalCovMatrix`, and `fisherMatrix_eq_expected_score_outer`.
- **Neural networks, backpropagation & K-FAC (`Chapter_2.tex`, Sections 2.1.4 & 2.4.3;
  `Chapter_3.tex`, Section 3.1)**: `augmentedAct`, `layerPreAct`, `layerAct`, Fréchet chain rules
  (`hasFDerivAt_layer_act_sensitivity`, `hasFDerivAt_layer_weight_loss`,
  `fderiv_layer_weight_loss_apply`, `hasFDerivAt_layer_input_loss`), Kronecker & K-FAC identities
  (`vec_vecMulVec`, `vecMulVec_vec_eq_kronecker`, `kfac_indep_kronecker_expectation`,
  `kfac_indep_block_fim_eq_kronecker`, `kronecker_inv_eq`), `ggnMatrix`, and
  `ekfac_eigenbasis_factorization`.
- **Convex optimization & quadratic conditioning (`Chapter_2.tex`, Section 2.1.5)**: `IsConvexFn`,
  `isMinOn_univ_of_isLocalMin`, `isMinOn_univ_iff_grad_eq_zero`, `quadObj`, `quadGrad`,
  `quadGDStep`, and `quadObj_quadGDStep_iterate_diagonal_le`.
- **Diagonal concentration diagnostics (`Chapter_3.tex`, Section 3.2)**:
  `gershgorin_eigenvalue_mem_rowDisk`, `offDiagPerturb`, `matrixDFT`, and `matrixSNR`.
-/

public section

namespace Papers.arxiv_2504_20096

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Kronecker Matrix Matrix.Norms.Elementwise RealInnerProductSpace

/-! ### Section 1: Empirical Moments, Empirical Covariance, and Parametric Fisher Information -/

private lemma posSemidef_vecMulVec_self {ι : Type*} (v : ι → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  refine ⟨by ext i j; simp [Matrix.vecMulVec_apply, mul_comm], fun x ↦ ?_⟩
  have hsq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (v i * v j) * xj) =
      (x.sum fun i xi ↦ xi * v i) * (x.sum fun j xj ↦ xj * v j) := by
    simp_rw [Finsupp.sum_mul, Finsupp.mul_sum, star_trivial]
    exact Finsupp.sum_congr fun _ _ ↦ Finsupp.sum_congr fun _ _ ↦ by ring
  simp only [Matrix.vecMulVec_apply]; rw [hsq]; exact mul_self_nonneg _

section EmpiricalMoments

variable {ι α : Type*} [Fintype α]

/-- Sample mean `(card α)⁻¹ • ∑ a, X a` of a finite family of vectors `X : α → ι → ℝ`. -/
noncomputable def empiricalMean (X : α → ι → ℝ) : ι → ℝ := (Fintype.card α : ℝ)⁻¹ • ∑ a : α, X a

/-- Definitional unfolding of `empiricalMean`. -/
theorem empiricalMean_def (X : α → ι → ℝ) :
    empiricalMean X = (Fintype.card α : ℝ)⁻¹ • ∑ a : α, X a := by rfl

/-- Coordinate evaluation of `empiricalMean`. -/
@[simp] theorem empiricalMean_apply (X : α → ι → ℝ) (i : ι) :
    empiricalMean X i = (Fintype.card α : ℝ)⁻¹ * ∑ a : α, X a i := by simp [empiricalMean]

/-- Empirical second-moment matrix `(card α)⁻¹ • ∑ a, vecMulVec (X a) (X a)`. -/
noncomputable def empiricalSecondMoment (X : α → ι → ℝ) : Matrix ι ι ℝ :=
  (Fintype.card α : ℝ)⁻¹ • ∑ a : α, Matrix.vecMulVec (X a) (X a)

/-- Definitional unfolding of `empiricalSecondMoment`. -/
theorem empiricalSecondMoment_def (X : α → ι → ℝ) :
    empiricalSecondMoment X = (Fintype.card α : ℝ)⁻¹ • ∑ a : α, Matrix.vecMulVec (X a) (X a) := by
  rfl

/-- Entrywise formula for `empiricalSecondMoment`. -/
@[simp] theorem empiricalSecondMoment_apply (X : α → ι → ℝ) (i j : ι) :
    empiricalSecondMoment X i j = (Fintype.card α : ℝ)⁻¹ * ∑ a : α, X a i * X a j := by
  simp [empiricalSecondMoment, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Diagonal entries of `empiricalSecondMoment` equal average squared coordinates. -/
theorem empiricalSecondMoment_diag_apply (X : α → ι → ℝ) (i : ι) :
    empiricalSecondMoment X i i = (Fintype.card α : ℝ)⁻¹ * ∑ a : α, (X a i) ^ 2 := by simp [sq]

/-- Every empirical second-moment matrix is symmetric. -/
theorem isSymm_empiricalSecondMoment (X : α → ι → ℝ) : (empiricalSecondMoment X).IsSymm := by
  ext i j; simp [empiricalSecondMoment_apply, mul_comm]

/-- Every empirical second-moment matrix is positive semidefinite. -/
theorem posSemidef_empiricalSecondMoment (X : α → ι → ℝ) :
    (empiricalSecondMoment X).PosSemidef := by
  rw [empiricalSecondMoment_def]
  exact (Matrix.posSemidef_sum Finset.univ fun a _ ↦
    posSemidef_vecMulVec_self (X a)).smul (by positivity)

/-- Diagonal entries of `empiricalSecondMoment` are nonnegative. -/
theorem empiricalSecondMoment_diag_nonneg (X : α → ι → ℝ) (i : ι) :
    0 ≤ empiricalSecondMoment X i i := (posSemidef_empiricalSecondMoment X).diag_nonneg

/-- Empirical covariance matrix `(card α)⁻¹ • ∑ a, vecMulVec (X a - x̄) (X a - x̄)`. -/
noncomputable def empiricalCovMatrix (X : α → ι → ℝ) : Matrix ι ι ℝ :=
  (Fintype.card α : ℝ)⁻¹ •
    ∑ a : α, Matrix.vecMulVec (X a - empiricalMean X) (X a - empiricalMean X)

/-- Definitional unfolding of `empiricalCovMatrix`. -/
theorem empiricalCovMatrix_def (X : α → ι → ℝ) :
    empiricalCovMatrix X = (Fintype.card α : ℝ)⁻¹ •
      ∑ a : α, Matrix.vecMulVec (X a - empiricalMean X) (X a - empiricalMean X) := by rfl

/-- Entrywise formula for `empiricalCovMatrix`. -/
@[simp] theorem empiricalCovMatrix_apply (X : α → ι → ℝ) (i j : ι) :
    empiricalCovMatrix X i j = (Fintype.card α : ℝ)⁻¹ *
      ∑ a : α, (X a i - empiricalMean X i) * (X a j - empiricalMean X j) := by
  simp [empiricalCovMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Design-matrix factorization `(card α)⁻¹ • ((X_mat - X̄_mat) * (X_mat - X̄_mat)ᵀ)`. -/
theorem empiricalCovMatrix_eq_mul_transpose (X : α → ι → ℝ) :
    let centered : Matrix ι α ℝ :=
      (Matrix.of fun i a ↦ X a i) - Matrix.of fun i (_ : α) ↦ empiricalMean X i
    empiricalCovMatrix X = (Fintype.card α : ℝ)⁻¹ • (centered * centeredᵀ) := by
  intro centered; ext i j
  simp only [centered, empiricalCovMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply]

/-- Every empirical covariance matrix is symmetric. -/
theorem isSymm_empiricalCovMatrix (X : α → ι → ℝ) : (empiricalCovMatrix X).IsSymm :=
  isSymm_empiricalSecondMoment fun a ↦ X a - empiricalMean X

/-- Every empirical covariance matrix is positive semidefinite. -/
theorem posSemidef_empiricalCovMatrix (X : α → ι → ℝ) : (empiricalCovMatrix X).PosSemidef :=
  posSemidef_empiricalSecondMoment fun a ↦ X a - empiricalMean X

end EmpiricalMoments

/-- Score-integral representation, symmetry, and positive semidefiniteness of `fisherMatrix`. -/
theorem fisherMatrix_eq_expected_score_outer {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [DecidableEq ι] (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) :
    InformationTheory.fisherMatrix S =
      Matrix.of (fun i j ↦ ∫ ω, (S (Pi.single i 1)) ω * (S (Pi.single j 1)) ω ∂μ) ∧
      (InformationTheory.fisherMatrix S).IsSymm ∧
      (InformationTheory.fisherMatrix S).PosSemidef :=
  ⟨by ext i j; exact InformationTheory.fisherMatrix_apply_eq_integral S i j,
   InformationTheory.isSymm_fisherMatrix S, InformationTheory.posSemidef_fisherMatrix S⟩

/-! ### Section 2: Neural Network Forward Pass, Backpropagation, and K-FAC Identities -/

/-- Homogeneous bias-augmented activation vector `[hᵀ, 1]ᵀ : Fin n ⊕ Unit → ℝ`. -/
def augmentedAct {n : ℕ} (h : Fin n → ℝ) : Fin n ⊕ Unit → ℝ := Sum.elim h (fun _ ↦ 1)

/-- Definitional unfolding of `augmentedAct`. -/
theorem augmentedAct_def {n : ℕ} (h : Fin n → ℝ) : augmentedAct h = Sum.elim h (fun _ ↦ 1) := by
  rfl

/-- Evaluation of `augmentedAct` on a feature coordinate `Sum.inl i`. -/
@[simp] theorem augmentedAct_inl {n : ℕ} (h : Fin n → ℝ) (i : Fin n) :
    augmentedAct h (Sum.inl i) = h i := by rfl

/-- Evaluation of `augmentedAct` on the homogeneous bias coordinate `Sum.inr u`. -/
@[simp] theorem augmentedAct_inr {n : ℕ} (h : Fin n → ℝ) (u : Unit) :
    augmentedAct h (Sum.inr u) = 1 := by rfl

/-- Affine layer pre-activation `a = θ *ᵥ hBar`. -/
def layerPreAct {m p : Type*} [Fintype p] (θ : Matrix m p ℝ) (hBar : p → ℝ) : m → ℝ := θ *ᵥ hBar

/-- Definitional unfolding of `layerPreAct`. -/
theorem layerPreAct_def {m p : Type*} [Fintype p] (θ : Matrix m p ℝ) (hBar : p → ℝ) :
    layerPreAct θ hBar = θ *ᵥ hBar := by rfl

/-- Coordinate formula for `layerPreAct`. -/
@[simp] theorem layerPreAct_apply {m p : Type*} [Fintype p] (θ : Matrix m p ℝ) (hBar : p → ℝ)
    (i : m) : layerPreAct θ hBar i = ∑ j : p, θ i j * hBar j := by rfl

/-- Activated layer output `h_i = φ(a_i)` obtained by applying `φ` entrywise to `layerPreAct`. -/
def layerAct {m p : Type*} [Fintype p] (φ : ℝ → ℝ) (θ : Matrix m p ℝ) (hBar : p → ℝ) : m → ℝ :=
  fun i ↦ φ (layerPreAct θ hBar i)

/-- Definitional unfolding of `layerAct`. -/
theorem layerAct_def {m p : Type*} [Fintype p] (φ : ℝ → ℝ) (θ : Matrix m p ℝ) (hBar : p → ℝ) :
    layerAct φ θ hBar = fun i ↦ φ (layerPreAct θ hBar i) := by rfl

/-- Coordinate evaluation of `layerAct`. -/
@[simp] theorem layerAct_apply {m p : Type*} [Fintype p] (φ : ℝ → ℝ) (θ : Matrix m p ℝ)
    (hBar : p → ℝ) (i : m) : layerAct φ θ hBar i = φ (layerPreAct θ hBar i) := by rfl

/-- Backpropagation elementwise activation chain rule `s_i = ∇_{h_i} L ⊙ φ'(a_i)`. -/
theorem hasFDerivAt_layer_act_sensitivity {m : Type*} [Fintype m]
    {L_post : EuclideanSpace ℝ m → ℝ} {φ φ' : ℝ → ℝ} {a g_h : EuclideanSpace ℝ m}
    (hL : HasFDerivAt L_post (innerSL ℝ g_h) (WithLp.toLp 2 fun i ↦ φ (a.ofLp i)))
    (hφ : ∀ i : m, HasDerivAt φ (φ' (a.ofLp i)) (a.ofLp i)) :
    HasFDerivAt (fun a' : EuclideanSpace ℝ m ↦ L_post (WithLp.toLp 2 fun i ↦ φ (a'.ofLp i)))
      (innerSL ℝ (WithLp.toLp 2 fun i ↦ g_h.ofLp i * φ' (a.ofLp i))) a := by
  let e : EuclideanSpace ℝ m ≃L[ℝ] (m → ℝ) := EuclideanSpace.equiv m ℝ
  have hpi : HasFDerivAt (fun a' : EuclideanSpace ℝ m ↦ fun i : m ↦ φ (a'.ofLp i))
      (ContinuousLinearMap.pi fun i : m ↦
        (ContinuousLinearMap.toSpanSingleton ℝ (φ' (a.ofLp i))).comp
          ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)) a :=
    hasFDerivAt_pi.mpr fun i ↦ (hφ i).hasFDerivAt.comp a
      (((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap).hasFDerivAt)
  refine (hL.comp a (e.symm.toContinuousLinearMap.hasFDerivAt.comp a hpi)).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [PiLp.inner_apply, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  change (v.ofLp i * φ' (a.ofLp i)) * g_h.ofLp i = v.ofLp i * (g_h.ofLp i * φ' (a.ofLp i)); ring

private noncomputable def weightMulVecCLM {m p : Type*} [Fintype m] [Fintype p] (hBar : p → ℝ) :
    Matrix m p ℝ →L[ℝ] EuclideanSpace ℝ m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ ↦ WithLp.toLp 2 (θ *ᵥ hBar)
      map_add' := fun θ₁ θ₂ ↦ by ext i; simp [Matrix.add_mulVec]
      map_smul' := fun c θ ↦ by ext i; simp [Matrix.smul_mulVec] }

/-- Backpropagation weight-gradient chain rule recovering `∇_θ L = s h̄ᵀ` via `HasFDerivAt`. -/
theorem hasFDerivAt_layer_weight_loss {m p : Type*} [Fintype m] [Fintype p]
    {L : EuclideanSpace ℝ m → ℝ} {s : EuclideanSpace ℝ m} (θ : Matrix m p ℝ) (hBar : p → ℝ)
    (hL : HasFDerivAt L (innerSL ℝ s) (WithLp.toLp 2 (θ *ᵥ hBar))) :
    ∃ D : Matrix m p ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun θ' : Matrix m p ℝ ↦ L (WithLp.toLp 2 (θ' *ᵥ hBar))) D θ ∧
      ∀ Δ : Matrix m p ℝ, D Δ = ∑ i : m, ∑ j : p, Matrix.vecMulVec s.ofLp hBar i j * Δ i j := by
  refine ⟨(innerSL ℝ s).comp (weightMulVecCLM hBar),
    hL.comp θ (weightMulVecCLM hBar).hasFDerivAt, fun Δ ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, weightMulVecCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Explicit `fderiv` directional evaluation for the layer weight gradient `∇_θ L = s h̄ᵀ`. -/
theorem fderiv_layer_weight_loss_apply {m p : Type*} [Fintype m] [Fintype p]
    {L : EuclideanSpace ℝ m → ℝ} {s : EuclideanSpace ℝ m} (θ : Matrix m p ℝ) (hBar : p → ℝ)
    (hL : HasFDerivAt L (innerSL ℝ s) (WithLp.toLp 2 (θ *ᵥ hBar))) (Δ : Matrix m p ℝ) :
    fderiv ℝ (fun θ' : Matrix m p ℝ ↦ L (WithLp.toLp 2 (θ' *ᵥ hBar))) θ Δ =
      ∑ i : m, ∑ j : p, Matrix.vecMulVec s.ofLp hBar i j * Δ i j := by
  obtain ⟨D, hD, hD_apply⟩ := hasFDerivAt_layer_weight_loss θ hBar hL; rw [hD.fderiv, hD_apply]

private noncomputable def inputMulVecCLM {m p : Type*} [Fintype m] [Fintype p]
    (θ : Matrix m p ℝ) : EuclideanSpace ℝ p →L[ℝ] EuclideanSpace ℝ m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun hBar ↦ WithLp.toLp 2 (θ *ᵥ hBar.ofLp)
      map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c u ↦ by ext i; simp [Matrix.mulVec_smul] }

/-- Backpropagation input-activation gradient chain rule recovering `∇_{h̄} L = θᵀ s`. -/
theorem hasFDerivAt_layer_input_loss {m p : Type*} [Fintype m] [Fintype p]
    {L : EuclideanSpace ℝ m → ℝ} {s : EuclideanSpace ℝ m}
    (θ : Matrix m p ℝ) (hBar : EuclideanSpace ℝ p)
    (hL : HasFDerivAt L (innerSL ℝ s) (WithLp.toLp 2 (θ *ᵥ hBar.ofLp))) :
    HasFDerivAt (fun hBar' : EuclideanSpace ℝ p ↦ L (WithLp.toLp 2 (θ *ᵥ hBar'.ofLp)))
      (innerSL ℝ (WithLp.toLp 2 (θᵀ *ᵥ s.ofLp))) hBar := by
  refine (hL.comp hBar (inputMulVecCLM θ).hasFDerivAt).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inputMulVecCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  calc
    ∑ i : m, (∑ j : p, θ i j * v.ofLp j) * s.ofLp i
      = ∑ i : m, ∑ j : p, θ i j * v.ofLp j * s.ofLp i :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
    _ = ∑ j : p, ∑ i : m, θ i j * v.ofLp j * s.ofLp i := Finset.sum_comm
    _ = ∑ j : p, v.ofLp j * ∑ i : m, θ i j * s.ofLp i :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Kronecker vectorization identity `vec(u vᵀ)_{(j, i)} = v_j * u_i`. -/
theorem vec_vecMulVec {m n : Type*} (u : m → ℝ) (v : n → ℝ) (ij : n × m) :
    (Matrix.vecMulVec u v).vec ij = v ij.1 * u ij.2 := mul_comm (u ij.2) (v ij.1)

/-- K-FAC outer-product identity for vectorized rank-1 outer products. -/
theorem vecMulVec_vec_eq_kronecker {m₁ m₂ p₁ p₂ : Type*}
    (s₁ : m₁ → ℝ) (h₁ : p₁ → ℝ) (s₂ : m₂ → ℝ) (h₂ : p₂ → ℝ) :
    Matrix.vecMulVec (Matrix.vecMulVec s₁ h₁).vec (Matrix.vecMulVec s₂ h₂).vec =
      Matrix.vecMulVec h₁ h₂ ⊗ₖ Matrix.vecMulVec s₁ s₂ := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  simp only [Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply, Matrix.vec]; ring

/-- Stochastic Kronecker expectation factorization under `ProbabilityTheory.IndepFun`. -/
theorem kfac_indep_kronecker_expectation {Ω p₁ p₂ m₁ m₂ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {H_rv : Ω → Matrix p₁ p₂ ℝ} {S_rv : Ω → Matrix m₁ m₂ ℝ}
    (hIndep : IndepFun H_rv S_rv μ)
    (hIntH : ∀ i k, Integrable (fun ω ↦ H_rv ω i k) μ)
    (hIntS : ∀ j l, Integrable (fun ω ↦ S_rv ω j l) μ) :
    (∀ ij kl, Integrable (fun ω ↦ (H_rv ω ⊗ₖ S_rv ω) ij kl) μ) ∧
      Matrix.of (fun ij kl ↦ ∫ ω, (H_rv ω ⊗ₖ S_rv ω) ij kl ∂μ) =
        (Matrix.of fun i k ↦ ∫ ω, H_rv ω i k ∂μ) ⊗ₖ
          (Matrix.of fun j l ↦ ∫ ω, S_rv ω j l ∂μ) := by
  have hCoord : ∀ i k j l, IndepFun (fun ω ↦ H_rv ω i k) (fun ω ↦ S_rv ω j l) μ :=
    fun i k j l ↦ hIndep.comp (Matrix.measurable_apply (i := i) (j := k))
      (Matrix.measurable_apply (i := j) (j := l))
  refine ⟨fun ⟨i, j⟩ ⟨k, l⟩ ↦ ?_, ?_⟩
  · simpa [Matrix.kroneckerMap_apply] using
      (hCoord i k j l).integrable_smul (hIntH i k) (hIntS j l)
  · ext ⟨i, j⟩ ⟨k, l⟩; simp only [Matrix.of_apply, Matrix.kroneckerMap_apply]
    exact (hCoord i k j l).integral_fun_mul_eq_mul_integral
      (hIntH i k).aestronglyMeasurable (hIntS j l).aestronglyMeasurable

/-- Layer-block K-FAC factorization of expected vectorized weight-gradient outer products. -/
theorem kfac_indep_block_fim_eq_kronecker {Ω p₁ p₂ m₁ m₂ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (h₁ : Ω → p₁ → ℝ) (h₂ : Ω → p₂ → ℝ) (s₁ : Ω → m₁ → ℝ) (s₂ : Ω → m₂ → ℝ)
    (hIndep : IndepFun (fun ω ↦ Matrix.vecMulVec (h₁ ω) (h₂ ω))
      (fun ω ↦ Matrix.vecMulVec (s₁ ω) (s₂ ω)) μ)
    (hIntH : ∀ i k, Integrable (fun ω ↦ h₁ ω i * h₂ ω k) μ)
    (hIntS : ∀ j l, Integrable (fun ω ↦ s₁ ω j * s₂ ω l) μ) :
    Matrix.of (fun ij kl ↦ ∫ ω, Matrix.vecMulVec (Matrix.vecMulVec (s₁ ω) (h₁ ω)).vec
          (Matrix.vecMulVec (s₂ ω) (h₂ ω)).vec ij kl ∂μ) =
      (Matrix.of fun i k ↦ ∫ ω, Matrix.vecMulVec (h₁ ω) (h₂ ω) i k ∂μ) ⊗ₖ
        (Matrix.of fun j l ↦ ∫ ω, Matrix.vecMulVec (s₁ ω) (s₂ ω) j l ∂μ) := by
  simp_rw [vecMulVec_vec_eq_kronecker]
  exact (kfac_indep_kronecker_expectation hIndep hIntH hIntS).2

/-- Kronecker inverse identity `(A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹` and unit preservation. -/
theorem kronecker_inv_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (A ⊗ₖ B) ∧ (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ :=
  ⟨Matrix.IsUnit.kronecker hA hB, Matrix.inv_kronecker A B⟩

/-- Generalized Gauss–Newton (GGN) curvature matrix `Jᵀ * H_L * J`. -/
def ggnMatrix {m n : Type*} [Fintype m] (J : Matrix m n ℝ) (H_L : Matrix m m ℝ) : Matrix n n ℝ :=
  Jᵀ * H_L * J

/-- Definitional unfolding of `ggnMatrix`. -/
theorem ggnMatrix_def {m n : Type*} [Fintype m] (J : Matrix m n ℝ) (H_L : Matrix m m ℝ) :
    ggnMatrix J H_L = Jᵀ * H_L * J := by rfl

/-- Entrywise expansion of `ggnMatrix J H_L`. -/
@[simp] theorem ggnMatrix_apply {m n : Type*} [Fintype m] (J : Matrix m n ℝ) (H_L : Matrix m m ℝ)
    (i j : n) : ggnMatrix J H_L i j = ∑ a : m, ∑ b : m, J a i * H_L a b * J b j := by
  simp only [ggnMatrix, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- `ggnMatrix J H_L` is symmetric whenever `H_L` is symmetric. -/
theorem isSymm_ggnMatrix {m n : Type*} [Fintype m] (J : Matrix m n ℝ) {H_L : Matrix m m ℝ}
    (hH : H_L.IsSymm) : (ggnMatrix J H_L).IsSymm := by
  rw [ggnMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.isHermitian_conjTranspose_mul_mul J hH

/-- `ggnMatrix J H_L` is positive semidefinite whenever `H_L` is positive semidefinite. -/
theorem posSemidef_ggnMatrix {m n : Type*} [Fintype m] [Finite n] (J : Matrix m n ℝ)
    {H_L : Matrix m m ℝ} (hH : H_L.PosSemidef) : (ggnMatrix J H_L).PosSemidef := by
  rw [ggnMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hH.conjTranspose_mul_mul_same J

/-- EKFAC Kronecker eigenbasis factorization of `(Q_H * diagonal d_H * Q_Hᵀ) ⊗ₖ (...)`. -/
theorem ekfac_eigenbasis_factorization {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (Q_H : Matrix p p ℝ) (d_H : p → ℝ)
    (Q_S : Matrix m m ℝ) (d_S : m → ℝ) :
    (Q_H ⊗ₖ Q_S) * (Matrix.diagonal d_H ⊗ₖ Matrix.diagonal d_S) * (Q_H ⊗ₖ Q_S)ᵀ =
      (Q_H * Matrix.diagonal d_H * Q_Hᵀ) ⊗ₖ (Q_S * Matrix.diagonal d_S * Q_Sᵀ) := by
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-! ### Section 3: Convexity and Convex Quadratic Conditioning -/

/-- Unconstrained convexity of `f : EuclideanSpace ℝ (Fin d) → ℝ` on `[0, 1]` segments. -/
def IsConvexFn {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y : EuclideanSpace ℝ (Fin d),
    f (t • x + (1 - t) • y) ≤ t * f x + (1 - t) * f y

/-- Definitional characterization of `IsConvexFn`. -/
theorem isConvexFn_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsConvexFn f ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y : EuclideanSpace ℝ (Fin d),
      f (t • x + (1 - t) • y) ≤ t * f x + (1 - t) * f y := by rfl

/-- Equivalence between `IsConvexFn` and `ConvexOn ℝ Set.univ`. -/
@[simp] theorem isConvexFn_iff_convexOn {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsConvexFn f ↔ ConvexOn ℝ Set.univ f := by
  rw [isConvexFn_def]
  refine ⟨fun hf ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, fun hf t ht x y ↦ ?_⟩
  · have hb_eq : b = 1 - a := by linarith
    subst hb_eq; simpa [smul_eq_mul] using hf a ⟨ha, by linarith⟩ x y
  · simpa [smul_eq_mul] using
      hf.2 (Set.mem_univ x) (Set.mem_univ y) ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)

/-- Every local minimum of an unconstrained convex function is a global minimum. -/
theorem isMinOn_univ_of_isLocalMin {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ConvexOn ℝ Set.univ f) (hloc : IsLocalMin f x) :
    IsMinOn f Set.univ x := by
  intro y _
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_cont : Continuous γ := by fun_prop
  have hγ0 : γ 0 = x := by simp [γ]
  have hev := hγ_cont.continuousAt.eventually (hγ0.symm ▸ hloc : ∀ᶠ z in nhds (γ 0), f x ≤ f z)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hev
  let t : ℝ := min (r / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hr_pos) (by norm_num)
  have ht_lt_one : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hloc_le : f x ≤ f (γ t) := hr_sub <| by
    rw [dist_zero_right, Real.norm_of_nonneg ht_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hconv_le : f (γ t) ≤ (1 - t) * f x + t * f y := by
    simpa [γ, smul_eq_mul] using hf.2 (Set.mem_univ x) (Set.mem_univ y)
      (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)
  exact le_of_mul_le_mul_left (by linarith : t * f x ≤ t * f y) ht_pos

/-- First-order optimality characterization for differentiable unconstrained convex functions. -/
theorem isMinOn_univ_iff_grad_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {grad : E → E} {x : E} (hf : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ y : E, HasFDerivAt f (innerSL ℝ (grad y)) y) :
    IsMinOn f Set.univ x ↔ grad x = 0 := by
  refine ⟨fun hmin ↦ ?_, fun hg y _ ↦ ?_⟩
  · have hzero : innerSL ℝ (grad x) = 0 :=
      (hgrad x).fderiv ▸ (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
    simpa [innerSL_apply_apply] using ContinuousLinearMap.ext_iff.mp hzero (grad x)
  · simpa [hg] using hf.add_inner_le_of_hasFDerivAt (hgrad x) y

section QuadraticObjective

variable {d : ℕ}

/-- Centered quadratic objective `(x - xStar)ᵀ A (x - xStar)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def quadObj (A : Matrix (Fin d) (Fin d) ℝ)
    (xStar x : EuclideanSpace ℝ (Fin d)) : ℝ := ⟪x - xStar, Matrix.toEuclideanLin A (x - xStar)⟫_ℝ

/-- Definitional unfolding of `quadObj`. -/
theorem quadObj_def (A : Matrix (Fin d) (Fin d) ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    quadObj A xStar x = ⟪x - xStar, Matrix.toEuclideanLin A (x - xStar)⟫_ℝ := by rfl

/-- Evaluation of `quadObj` at `x`. -/
@[simp] theorem quadObj_apply (A : Matrix (Fin d) (Fin d) ℝ)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    quadObj A xStar x = (x - xStar).ofLp ⬝ᵥ (A *ᵥ (x - xStar).ofLp) := by
  rw [quadObj_def, PiLp.inner_apply]
  simp only [Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Euclidean gradient `2 • A (x - xStar)` of a symmetric quadratic objective. -/
noncomputable def quadGrad (A : Matrix (Fin d) (Fin d) ℝ)
    (xStar x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (2 : ℝ) • Matrix.toEuclideanLin A (x - xStar)

/-- Definitional unfolding of `quadGrad`. -/
theorem quadGrad_def (A : Matrix (Fin d) (Fin d) ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    quadGrad A xStar x = (2 : ℝ) • Matrix.toEuclideanLin A (x - xStar) := by rfl

/-- Coordinate evaluation of `quadGrad`. -/
@[simp] theorem quadGrad_apply (A : Matrix (Fin d) (Fin d) ℝ)
    (xStar x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (quadGrad A xStar x).ofLp i = 2 * (A *ᵥ (x - xStar).ofLp) i := by
  simp [quadGrad, Matrix.toLpLin_apply]

private lemma inner_toEuclideanLin_symm {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, Matrix.toEuclideanLin A v⟫_ℝ = ⟪Matrix.toEuclideanLin A u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial]
  change (A *ᵥ v.ofLp) ⬝ᵥ u.ofLp = v.ofLp ⬝ᵥ (A *ᵥ u.ofLp)
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq,
    dotProduct_comm]

private lemma quadObj_nonneg_of_posSemidef {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (xStar x : EuclideanSpace ℝ (Fin d)) : 0 ≤ quadObj A xStar x := by
  rw [quadObj_apply]; simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (x - xStar).ofLp

private lemma quadObj_sub_eq {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (xStar x y : EuclideanSpace ℝ (Fin d)) :
    quadObj A xStar y - quadObj A xStar x - ⟪quadGrad A xStar x, y - x⟫_ℝ = quadObj A x y := by
  have hsplit : y - xStar = (x - xStar) + (y - x) := by abel
  rw [quadObj_def, quadObj_def, quadObj_def, quadGrad_def, hsplit, map_add, inner_add_left,
    inner_add_right, inner_add_right, real_inner_smul_left]
  have hsym := inner_toEuclideanLin_symm hA (x - xStar) (y - x)
  have hcomm := real_inner_comm (Matrix.toEuclideanLin A (x - xStar)) (y - x); linarith

/-- Fréchet derivative of `quadObj A xStar` when `A` is symmetric. -/
theorem hasFDerivAt_quadObj {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (quadObj A xStar) (innerSL ℝ (quadGrad A xStar x)) x := by
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
  rw [show quadObj A xStar = fun y ↦ ⟪y - xStar, T (y - xStar)⟫_ℝ from
    funext fun y ↦ quadObj_def A xStar y]
  have hu : HasFDerivAt (fun y ↦ y - xStar) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).sub_const xStar
  refine (hu.inner ℝ (T.hasFDerivAt.comp x hu)).congr_fderiv ?_
  ext h; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, quadGrad_def,
    real_inner_smul_left]
  have hsym : ⟪x - xStar, T h⟫_ℝ = ⟪T (x - xStar), h⟫_ℝ :=
    inner_toEuclideanLin_symm hA (x - xStar) h
  have hcomm : ⟪h, T (x - xStar)⟫_ℝ = ⟪T (x - xStar), h⟫_ℝ := real_inner_comm _ _
  change ⟪x - xStar, T h⟫_ℝ + ⟪h, T (x - xStar)⟫_ℝ = 2 * ⟪T (x - xStar), h⟫_ℝ; linarith

/-- `quadObj A xStar` is convex on `Set.univ` whenever `A` is positive semidefinite. -/
theorem convexOn_quadObj {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin d)) : ConvexOn ℝ Set.univ (quadObj A xStar) := by
  have hAsymm : A.IsSymm := by simpa [Matrix.isHermitian_iff_isSymm] using hA.isHermitian
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let z := a • x + b • y
  have h1 : 0 ≤ quadObj A xStar x - quadObj A xStar z - ⟪quadGrad A xStar z, x - z⟫_ℝ :=
    (quadObj_sub_eq hAsymm xStar z x).symm ▸ quadObj_nonneg_of_posSemidef hA z x
  have h2 : 0 ≤ quadObj A xStar y - quadObj A xStar z - ⟪quadGrad A xStar z, y - z⟫_ℝ :=
    (quadObj_sub_eq hAsymm xStar z y).symm ▸ quadObj_nonneg_of_posSemidef hA z y
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    calc
      a • (x - z) + b • (y - z) = z - (a + b) • z := by simp only [z, smul_sub, add_smul]; abel
      _ = 0 := by rw [hab, one_smul, sub_self]
  have h0 : a * ⟪quadGrad A xStar z, x - z⟫_ℝ + b * ⟪quadGrad A xStar z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  have hle : quadObj A xStar z ≤ a * quadObj A xStar x + b * quadObj A xStar y := by
    have hsum : 0 ≤ a * quadObj A xStar x + b * quadObj A xStar y - (a + b) * quadObj A xStar z :=
      by linarith [mul_nonneg ha h1, mul_nonneg hb h2]
    rw [hab, one_mul] at hsum; linarith
  simpa only [z, smul_eq_mul] using hle

/-- When `A` is positive definite, `xStar` is the unique global minimizer of `quadObj A xStar`. -/
theorem isMinOn_quadObj_iff_eq_of_posDef {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (xStar x : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (quadObj A xStar) Set.univ x ↔ x = xStar := by
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · by_contra hne
    have hsub : (x - xStar).ofLp ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
    have hpos : 0 < (x - xStar).ofLp ⬝ᵥ (A *ᵥ (x - xStar).ofLp) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hsub
    have hle : quadObj A xStar x ≤ quadObj A xStar xStar := hmin (Set.mem_univ xStar)
    simp only [quadObj_apply, sub_self, WithLp.ofLp_zero, Matrix.mulVec_zero, zero_dotProduct]
      at hle
    linarith
  · rintro rfl y _; simpa [quadObj_apply] using quadObj_nonneg_of_posSemidef hA.posSemidef x y

/-- Single gradient-descent step `x - α • quadGrad A xStar x` on `quadObj A xStar`. -/
noncomputable def quadGDStep (A : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := x - α • quadGrad A xStar x

/-- Definitional unfolding of `quadGDStep`. -/
theorem quadGDStep_def (A : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadGDStep A xStar α x = x - α • quadGrad A xStar x := by rfl

/-- Coordinate evaluation of `quadGDStep`. -/
@[simp] theorem quadGDStep_apply (A : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (quadGDStep A xStar α x).ofLp i = x.ofLp i - α * (2 * (A *ᵥ (x - xStar).ofLp) i) := by
  simp [quadGDStep]

/-- Condition-number geometric contraction of gradient descent on a diagonal SPD quadratic. -/
theorem quadObj_quadGDStep_iterate_diagonal_le {lam : Fin d → ℝ} {μ_min μ_max : ℝ}
    (hmin_pos : 0 < μ_min) (hlo : ∀ i : Fin d, μ_min ≤ lam i)
    (hhi : ∀ i : Fin d, lam i ≤ μ_max) (hmin_le_max : μ_min ≤ μ_max)
    (xStar x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let A := Matrix.diagonal lam
    let κ := μ_max / μ_min
    quadObj A xStar ((quadGDStep A xStar (1 / (2 * μ_max)))^[t] x₀) ≤
      (1 - 1 / κ) ^ t * quadObj A xStar x₀ := by
  intro A κ
  have hmax_pos : 0 < μ_max := hmin_pos.trans_le hmin_le_max
  have hrate_nonneg : 0 ≤ 1 - 1 / κ := by
    have hdiv_le : 1 / κ ≤ 1 := by
      rw [one_div, inv_div]; exact (div_le_one hmax_pos).mpr hmin_le_max
    linarith
  have hstep : ∀ x : EuclideanSpace ℝ (Fin d),
      quadObj A xStar (quadGDStep A xStar (1 / (2 * μ_max)) x) ≤
        (1 - 1 / κ) * quadObj A xStar x := by
    intro x
    have hquad : ∀ y : EuclideanSpace ℝ (Fin d),
        quadObj A xStar y = ∑ i : Fin d, lam i * (y.ofLp i - xStar.ofLp i) ^ 2 := fun y ↦ by
      rw [quadObj_apply, WithLp.ofLp_sub]
      simp only [A, dotProduct, Matrix.mulVec_diagonal, Pi.sub_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hquad, hquad, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlam_pos : 0 ≤ lam i := hmin_pos.le.trans (hlo i)
    have hcoord : (quadGDStep A xStar (1 / (2 * μ_max)) x).ofLp i - xStar.ofLp i =
        (1 - lam i / μ_max) * (x.ofLp i - xStar.ofLp i) := by
      simp only [quadGDStep_apply, A, WithLp.ofLp_sub, Matrix.mulVec_diagonal, Pi.sub_apply]
      field_simp [hmax_pos.ne']; ring
    rw [hcoord]
    have hc_nonneg : 0 ≤ 1 - lam i / μ_max := sub_nonneg.mpr ((div_le_one hmax_pos).mpr (hhi i))
    have hc_le : 1 - lam i / μ_max ≤ 1 - 1 / κ := by
      have h1 := div_le_div_of_nonneg_right (hlo i) hmax_pos.le
      have h2 : 1 / κ = μ_min / μ_max := by simp [κ, one_div, inv_div]
      linarith
    have hc_le_one : 1 - lam i / μ_max ≤ 1 := by linarith [div_nonneg hlam_pos hmax_pos.le]
    have hsq_le : (1 - lam i / μ_max) ^ 2 ≤ 1 - 1 / κ := by
      rw [sq]; exact (mul_le_mul_of_nonneg_right hc_le_one hc_nonneg).trans (by simpa using hc_le)
    calc
      lam i * ((1 - lam i / μ_max) * (x.ofLp i - xStar.ofLp i)) ^ 2
        = (1 - lam i / μ_max) ^ 2 * (lam i * (x.ofLp i - xStar.ofLp i) ^ 2) := by ring
      _ ≤ (1 - 1 / κ) * (lam i * (x.ofLp i - xStar.ofLp i) ^ 2) :=
        mul_le_mul_of_nonneg_right hsq_le (mul_nonneg hlam_pos (sq_nonneg _))
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (hstep _).trans (mul_le_mul_of_nonneg_left ih hrate_nonneg)

end QuadraticObjective

/-! ### Section 4: Diagonal Concentration Diagnostics (Gershgorin, 2D DFT, and SNR) -/

/-- Gershgorin circle localization into row Gershgorin discs `A.gershgorinRowDisk i`. -/
theorem gershgorin_eigenvalue_mem_rowDisk {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ∃ i : n, μ ∈ A.gershgorinRowDisk i ∧
      ‖μ - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinRowDisk_of_hasEigenvalue hμ
  exact ⟨i, hi, by simpa [Matrix.mem_gershgorinRowDisk_iff, Matrix.offDiagRowSum_def] using hi⟩

/-- Off-diagonal matrix perturbation adding `E i j` strictly off the main diagonal (`i ≠ j`). -/
def offDiagPerturb {n : Type*} [DecidableEq n] (A E : Matrix n n ℂ) : Matrix n n ℂ :=
  A + Matrix.of fun i j ↦ if i = j then 0 else E i j

/-- Definitional unfolding of `offDiagPerturb`. -/
theorem offDiagPerturb_def {n : Type*} [DecidableEq n] (A E : Matrix n n ℂ) :
    offDiagPerturb A E = A + Matrix.of fun i j ↦ if i = j then 0 else E i j := by rfl

/-- Entrywise evaluation of `offDiagPerturb`. -/
@[simp] theorem offDiagPerturb_apply {n : Type*} [DecidableEq n] (A E : Matrix n n ℂ) (i j : n) :
    offDiagPerturb A E i j = A i j + if i = j then 0 else E i j := by rfl

/-- `offDiagPerturb A E` preserves the main diagonal of `A`. -/
@[simp] theorem offDiagPerturb_diag {n : Type*} [DecidableEq n] (A E : Matrix n n ℂ) :
    (offDiagPerturb A E).diag = A.diag := by ext i; simp [offDiagPerturb]

/-- Eigenvalues of `offDiagPerturb A E` stay within `A.offDiagRowSum i + E.offDiagRowSum i` of
`A i i`. -/
theorem offDiagPerturb_eigenvalue_dist_le {n : Type*} [Fintype n] [DecidableEq n]
    {A E : Matrix n n ℂ} {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (offDiagPerturb A E)) μ) :
    ∃ i : n, ‖μ - A i i‖ ≤ A.offDiagRowSum i + E.offDiagRowSum i := by
  obtain ⟨i, -, hle⟩ := gershgorin_eigenvalue_mem_rowDisk hμ
  have hle' : ‖μ - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖offDiagPerturb A E i j‖ := by
    simpa using hle
  refine ⟨i, hle'.trans ?_⟩
  rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  simpa [hne] using norm_add_le (A i j) (E i j)

/-- Two-dimensional Discrete Fourier Transform `ℱ(A)` of a complex `m × n` matrix `A`. -/
noncomputable def matrixDFT {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  have := NeZero.ne m; have := NeZero.ne n
  Matrix.of fun k l ↦ ∑ p : Fin m, ∑ q : Fin n,
    A p q * Complex.exp
      (-2 * Real.pi * Complex.I * (((p.1 * k.1 : ℕ) : ℂ) / m + ((q.1 * l.1 : ℕ) : ℂ) / n))

/-- Definitional unfolding of `matrixDFT`. -/
theorem matrixDFT_def {m n : ℕ} [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℂ) :
    matrixDFT A = Matrix.of fun k l ↦ ∑ p : Fin m, ∑ q : Fin n,
      A p q * Complex.exp
        (-2 * Real.pi * Complex.I * (((p.1 * k.1 : ℕ) : ℂ) / m + ((q.1 * l.1 : ℕ) : ℂ) / n)) := by
  rfl

/-- Entrywise evaluation of `matrixDFT`. -/
@[simp] theorem matrixDFT_apply {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) (k : Fin m) (l : Fin n) :
    matrixDFT A k l = ∑ p : Fin m, ∑ q : Fin n,
      A p q * Complex.exp
        (-2 * Real.pi * Complex.I * (((p.1 * k.1 : ℕ) : ℂ) / m + ((q.1 * l.1 : ℕ) : ℂ) / n)) := by
  rfl

/-- Additivity of `matrixDFT`. -/
theorem matrixDFT_add {m n : ℕ} [NeZero m] [NeZero n] (A B : Matrix (Fin m) (Fin n) ℂ) :
    matrixDFT (A + B) = matrixDFT A + matrixDFT B := by
  ext k l; simp only [matrixDFT_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Complex scalar homogeneity of `matrixDFT`. -/
theorem matrixDFT_smul {m n : ℕ} [NeZero m] [NeZero n] (c : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) :
    matrixDFT (c • A) = c • matrixDFT A := by
  ext k l
  simp only [matrixDFT_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Closed-form 2D DFT of `Matrix.diagonal d` in terms of `(k + l) % m`. -/
theorem matrixDFT_diagonal_apply {m : ℕ} [NeZero m] (d : Fin m → ℂ) (k l : Fin m) :
    matrixDFT (Matrix.diagonal d) k l = ∑ p : Fin m, d p * Complex.exp
      (-2 * Real.pi * Complex.I * (((p.1 * ((k.1 + l.1) % m) : ℕ) : ℂ) / m)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [matrixDFT_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single p (fun q _ hqp ↦ by simp [hqp.symm])
    (fun hp ↦ absurd (Finset.mem_univ p) hp)]
  simp only [Matrix.diagonal_apply_eq]; congr 1
  have hsplit_nat :
      p.1 * k.1 + p.1 * l.1 = (p.1 * ((k.1 + l.1) / m)) * m + p.1 * ((k.1 + l.1) % m) := by
    calc
      p.1 * k.1 + p.1 * l.1 = p.1 * (k.1 + l.1) := (Nat.mul_add _ _ _).symm
      _ = p.1 * (m * ((k.1 + l.1) / m) + (k.1 + l.1) % m) := by rw [Nat.div_add_mod]
      _ = (p.1 * ((k.1 + l.1) / m)) * m + p.1 * ((k.1 + l.1) % m) := by ring
  let qNat : ℕ := p.1 * ((k.1 + l.1) / m)
  have hexp_split :
      -2 * (Real.pi : ℂ) * Complex.I * (((p.1 * k.1 : ℕ) : ℂ) / m + ((p.1 * l.1 : ℕ) : ℂ) / m) =
        ((-qNat : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          (-2 * Real.pi * Complex.I * (((p.1 * ((k.1 + l.1) % m) : ℕ) : ℂ) / m)) := by
    have hcast : (((p.1 * k.1 : ℕ) : ℂ) + ((p.1 * l.1 : ℕ) : ℂ)) =
        (qNat : ℂ) * m + ((p.1 * ((k.1 + l.1) % m) : ℕ) : ℂ) := by exact_mod_cast hsplit_nat
    rw [← add_div, hcast, add_div, mul_div_cancel_right₀ _ hm0]; push_cast; ring
  rw [hexp_split, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-qNat), one_mul]

/-- Anti-diagonal stripe invariance of `matrixDFT (Matrix.diagonal d)` modulo `m`. -/
theorem matrixDFT_diagonal_eq_of_add_mod_eq {m : ℕ} [NeZero m] (d : Fin m → ℂ)
    {k₁ l₁ k₂ l₂ : Fin m} (hmod : (k₁.1 + l₁.1) % m = (k₂.1 + l₂.1) % m) :
    matrixDFT (Matrix.diagonal d) k₁ l₁ = matrixDFT (Matrix.diagonal d) k₂ l₂ := by
  rw [matrixDFT_diagonal_apply, matrixDFT_diagonal_apply, hmod]

/-- Decibel Signal-to-Noise Ratio `10 * log₁₀((∑_i ‖M_{ii}‖²) / (∑_{i < j} ‖M̂_{ij}‖²))`. -/
noncomputable def matrixSNR {n : ℕ} (M Mhat : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  10 * Real.logb 10 ((∑ i : Fin n, ‖M i i‖ ^ 2) /
    (∑ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), ‖Mhat ij.1 ij.2‖ ^ 2))

/-- Definitional unfolding of `matrixSNR`. -/
theorem matrixSNR_def {n : ℕ} :
    matrixSNR (n := n) = fun M Mhat ↦ 10 * Real.logb 10 ((∑ i : Fin n, ‖M i i‖ ^ 2) /
      (∑ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), ‖Mhat ij.1 ij.2‖ ^ 2)) := by
  rfl

/-- Evaluation formula for `matrixSNR M Mhat`. -/
@[simp] theorem matrixSNR_apply {n : ℕ} (M Mhat : Matrix (Fin n) (Fin n) ℂ) :
    matrixSNR M Mhat = 10 * Real.logb 10 ((∑ i : Fin n, ‖M i i‖ ^ 2) /
      (∑ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), ‖Mhat ij.1 ij.2‖ ^ 2)) := by
  rfl

/-- Strict positivity of `matrixSNR M Mhat` when positive off-diagonal noise energy is strictly
dominated by diagonal signal energy. -/
theorem matrixSNR_pos_of_lt {n : ℕ} {M Mhat : Matrix (Fin n) (Fin n) ℂ}
    (hnoise_pos :
      0 < ∑ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), ‖Mhat ij.1 ij.2‖ ^ 2)
    (hlt :
      (∑ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), ‖Mhat ij.1 ij.2‖ ^ 2) <
        ∑ i : Fin n, ‖M i i‖ ^ 2) : 0 < matrixSNR M Mhat := by
  rw [matrixSNR_apply]
  exact mul_pos (by norm_num) (Real.logb_pos (by norm_num) ((one_lt_div hnoise_pos).mpr hlt))

/-- Antitonicity of `matrixSNR` in off-diagonal noise energy. -/
theorem matrixSNR_le_of_noise_le {n : ℕ} {M Mhat₁ Mhat₂ : Matrix (Fin n) (Fin n) ℂ}
    (hsig_pos : 0 < ∑ i : Fin n, ‖M i i‖ ^ 2)
    (hnoise₁_pos :
      0 < ∑ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), ‖Mhat₁ ij.1 ij.2‖ ^ 2)
    (hnoise_le :
      (∑ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), ‖Mhat₁ ij.1 ij.2‖ ^ 2) ≤
        ∑ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), ‖Mhat₂ ij.1 ij.2‖ ^ 2) :
    matrixSNR M Mhat₂ ≤ matrixSNR M Mhat₁ := by
  rw [matrixSNR_apply, matrixSNR_apply]
  have hdiv_pos := div_pos hsig_pos (hnoise₁_pos.trans_le hnoise_le)
  have hdiv_le := div_le_div_of_nonneg_left hsig_pos.le hnoise₁_pos hnoise_le
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) hdiv_pos hdiv_le)
    (by norm_num)

/-- Strict antitonicity of `matrixSNR` in off-diagonal noise energy. -/
theorem matrixSNR_lt_of_noise_lt {n : ℕ} {M Mhat₁ Mhat₂ : Matrix (Fin n) (Fin n) ℂ}
    (hsig_pos : 0 < ∑ i : Fin n, ‖M i i‖ ^ 2)
    (hnoise₁_pos :
      0 < ∑ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), ‖Mhat₁ ij.1 ij.2‖ ^ 2)
    (hnoise_lt :
      (∑ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), ‖Mhat₁ ij.1 ij.2‖ ^ 2) <
        ∑ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), ‖Mhat₂ ij.1 ij.2‖ ^ 2) :
    matrixSNR M Mhat₂ < matrixSNR M Mhat₁ := by
  rw [matrixSNR_apply, matrixSNR_apply]
  have hdiv_pos := div_pos hsig_pos (hnoise₁_pos.trans hnoise_lt)
  have hdiv_lt := div_lt_div_of_pos_left hsig_pos hnoise₁_pos hnoise_lt
  exact mul_lt_mul_of_pos_left (Real.logb_lt_logb (by norm_num) hdiv_pos hdiv_lt) (by norm_num)

end Papers.arxiv_2504_20096

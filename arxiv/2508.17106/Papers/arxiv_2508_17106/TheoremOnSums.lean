/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Liu, Juan J. Manfredi, Xiaodan Zhou,
   "Superposition Property in Disjoint Variables for the Infinity Laplace Equation",
   arXiv:2508.17106, https://arxiv.org/abs/2508.17106. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2508_17106.Defs
public import Papers.arxiv_2508_17106.Operators

import PaperLib.Analysis.ParabolicViscosity.EllipticSums
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The Crandall–Ishii–Jensen Theorem on Sums on Product Euclidean Spaces

Specialization and operator/matrix bridges of the Crandall–Ishii elliptic theorem on sums
(Lemma 2) for Qing Liu, Juan J. Manfredi, and Xiaodan Zhou,
*Superposition Property in Disjoint Variables for the Infinity Laplace Equation*
(`arXiv:2508.17106v2`, updated 2025-09-16):

1. Linear-isometry transport for gradients, `TauCeti.hessianOperator`, operator norms, and traces,
   together with partial-gradient projections on `WithLp 2 (E₁ × E₂)` and vanishing of directional
   Hessians along translation-invariant directions (`hessianOperator_apply_of_add_smul_eq`).
2. `theoremOnSums_matrix`: exact block-matrix statement on
   `Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ` via `Matrix.fromBlocks`, yielding closed
   elliptic superjets `(ξ, Xmat)` and `(η, Ymat)` and the two-sided Loewner bound
   `-(ε⁻¹ + ‖Z‖) • 1 ≤ fromBlocks Xmat 0 0 Ymat ≤ Z + ε • Z ^ 2`.
3. `theoremOnSums`: Hilbert-space continuous-linear-operator form on
   `WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))`, yielding closed upper
   semijets in `TauCeti.PDE.closedUpperSemijet`, quadratic Loewner bounds, and the trace bound.

## Main declarations

* `Papers.arxiv_2508_17106.prodL2SumEquiv`: canonical linear isometry equivalence
  `WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ]
  EuclideanSpace ℝ (Fin n ⊕ Fin m)`.
* `Papers.arxiv_2508_17106.fst_gradient_withLp`,
  `Papers.arxiv_2508_17106.snd_gradient_withLp`,
  `Papers.arxiv_2508_17106.hessianOperator_apply_of_add_smul_eq`.
* `Papers.arxiv_2508_17106.theoremOnSums_matrix`,
  `Papers.arxiv_2508_17106.theoremOnSums`.
* `Papers.arxiv_2508_17106.theoremOnSums_matrix_witness`,
  `Papers.arxiv_2508_17106.theoremOnSums_witness`: joint non-vacuity witnesses on non-`C²` data.

## Source correspondence

* `2509010Revision.tex`:
  - Lemma `\label{TOS}` (lines 265--281): `theoremOnSums_matrix`, `theoremOnSums`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17106

open Filter InnerProductSpace Matrix Metric Set Topology
open scoped Gradient RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

/-! ### Section 1: Linear Isometry Transport, Partial Gradients, and Invariant Directions -/

section CalculusTransport

private lemma gradient_comp_linearIsometryEquiv_symm
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) (φ : E₁ → ℝ) (z : E₁) :
    ∇ (φ ∘ e.symm) (e z) = e (∇ φ z) := by
  by_cases h : DifferentiableAt ℝ φ z
  · apply ext_inner_right ℝ
    intro w
    rw [gradient, InnerProductSpace.toDual_symm_apply]
    have hf : fderiv ℝ (φ ∘ e.symm) (e z) =
        (fderiv ℝ φ z).comp (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁) := by
      have h' : HasFDerivAt φ (fderiv ℝ φ z) (e.symm (e z)) := by
        simpa only [e.symm_apply_apply] using h.hasFDerivAt
      have hcmp := h'.comp (e z)
        e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      simpa only [Function.comp_def] using hcmp.fderiv
    rw [hf, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    change fderiv ℝ φ z (e.symm w) = ⟪e (∇ φ z), w⟫_ℝ
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E₁), ← gradient]
    simpa only [e.apply_symm_apply] using (e.inner_map_map (∇ φ z) (e.symm w)).symm
  · have h' : ¬ DifferentiableAt ℝ (φ ∘ e.symm) (e z) := fun hc ↦ h <| by
      have heq : φ = (φ ∘ e.symm) ∘ e := funext fun x ↦ by simp
      rw [heq]
      exact hc.comp z e.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt
    simp only [gradient, fderiv_zero_of_not_differentiableAt h,
      fderiv_zero_of_not_differentiableAt h', map_zero]

private lemma hessianOperator_comp_linearIsometryEquiv_symm
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) {φ : E₁ → ℝ} {z : E₁} (hφ : ContDiffAt ℝ 2 φ z) :
    TauCeti.hessianOperator (φ ∘ e.symm) (e z) =
      (e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂) ∘L TauCeti.hessianOperator φ z ∘L
        (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁) := by
  have hgrad_fun : ∇ (φ ∘ e.symm) =
      fun y ↦ (e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂)
        (∇ φ ((e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁) y)) := by
    ext y
    simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      e.apply_symm_apply] using gradient_comp_linearIsometryEquiv_symm e φ (e.symm y)
  have hgrad_diff : DifferentiableAt ℝ (∇ φ) z := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ φ) z := hφ.fderiv_right (m := 1) le_rfl
    have h2 : DifferentiableAt ℝ (fderiv ℝ φ) z := h1.differentiableAt one_ne_zero
    have hgrad_eq : ∇ φ = (InnerProductSpace.toDual ℝ E₁).symm.toContinuousLinearEquiv ∘
        fderiv ℝ φ := by
      funext x; rfl
    rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ E₁).symm.toContinuousLinearEquiv.toContinuousLinearMap
      |>.differentiableAt.comp z h2
  have he_symm : HasFDerivAt (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁)
      (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁) (e z) :=
    (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁).hasFDerivAt
  have he : HasFDerivAt (e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂)
      (e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂) (∇ φ z) :=
    (e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂).hasFDerivAt
  have hgrad_diff' : HasFDerivAt (∇ φ) (fderiv ℝ (∇ φ) z) (e.symm (e z)) := by
    simpa only [e.symm_apply_apply] using hgrad_diff.hasFDerivAt
  have he' : HasFDerivAt (e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂)
      (e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂) ((∇ φ ∘ e.symm) (e z)) := by
    simpa only [Function.comp_apply, e.symm_apply_apply] using he
  have hchain : HasFDerivAt
      (fun y ↦ (e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂)
        (∇ φ ((e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁) y)))
      ((e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂) ∘L fderiv ℝ (∇ φ) z ∘L
        (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁)) (e z) := by
    have hinner := hgrad_diff'.comp (e z) he_symm
    have houter := he'.comp (e z) hinner
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] using houter
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad_fun]
  exact hchain.fderiv

private lemma opNorm_conj_linearIsometryEquiv
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) (H : E₁ →L[ℝ] E₁) :
    ‖(e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂) ∘L H ∘L
      (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁)‖ = ‖H‖ := by
  set H' := (e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂) ∘L H ∘L
    (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg H) fun y ↦ ?_
    simp only [H', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, e.norm_map]
    simpa only [e.symm.norm_map] using H.le_opNorm (e.symm y)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg H') fun x ↦ ?_
    have hx := H'.le_opNorm (e x)
    simp only [H', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, e.symm_apply_apply, e.norm_map] at hx
    exact hx

private def inlWithLp (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] : E₁ →L[ℝ] WithLp 2 (E₁ × E₂) where
  toFun x := WithLp.toLp 2 (x, 0)
  map_add' x y := by apply (WithLp.equiv 2 _).injective; ext <;> simp
  map_smul' c x := by apply (WithLp.equiv 2 _).injective; ext <;> simp
  cont := (WithLp.prod_continuous_toLp 2 E₁ E₂).comp (continuous_id.prodMk continuous_const)

private def inrWithLp (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] : E₂ →L[ℝ] WithLp 2 (E₁ × E₂) where
  toFun y := WithLp.toLp 2 (0, y)
  map_add' x y := by apply (WithLp.equiv 2 _).injective; ext <;> simp
  map_smul' c x := by apply (WithLp.equiv 2 _).injective; ext <;> simp
  cont := (WithLp.prod_continuous_toLp 2 E₁ E₂).comp (continuous_const.prodMk continuous_id)

/-- First coordinate of the gradient on `WithLp 2 (E₁ × E₂)` is the partial gradient in the
first variable. -/
theorem fst_gradient_withLp
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {φ : WithLp 2 (E₁ × E₂) → ℝ} {x₀ : E₁} {y₀ : E₂}
    (hφ : DifferentiableAt ℝ φ (WithLp.toLp 2 (x₀, y₀))) :
    (WithLp.ofLp (∇ φ (WithLp.toLp 2 (x₀, y₀)))).1 =
      ∇ (fun x ↦ φ (WithLp.toLp 2 (x, y₀))) x₀ := by
  apply ext_inner_right ℝ
  intro v
  let L := inlWithLp E₁ E₂
  have hcomp : HasFDerivAt (fun x : E₁ ↦ φ (WithLp.toLp 2 (x, y₀)))
      ((fderiv ℝ φ (WithLp.toLp 2 (x₀, y₀))).comp L) x₀ := by
    have hL : HasFDerivAt (fun x : E₁ ↦ WithLp.toLp 2 (x, y₀)) L x₀ := by
      have hid : ∀ x : E₁, WithLp.toLp 2 (x, y₀) = WithLp.toLp 2 (0, y₀) + L x := fun x ↦ by
        apply (WithLp.equiv 2 (E₁ × E₂)).injective
        ext <;> simp [L, inlWithLp]
      rw [funext hid]
      exact L.hasFDerivAt.const_add _
    exact hφ.hasFDerivAt.comp x₀ hL
  rw [eq_comm, gradient, InnerProductSpace.toDual_symm_apply, hcomp.fderiv,
    ContinuousLinearMap.comp_apply, ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), ← gradient,
    WithLp.prod_inner_apply]
  have hL_apply : L v = WithLp.toLp 2 (v, (0 : E₂)) := rfl
  simp only [hL_apply, WithLp.ofLp_toLp, inner_zero_right, add_zero]

/-- Second coordinate of the gradient on `WithLp 2 (E₁ × E₂)` is the partial gradient in the
second variable. -/
theorem snd_gradient_withLp
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {φ : WithLp 2 (E₁ × E₂) → ℝ} {x₀ : E₁} {y₀ : E₂}
    (hφ : DifferentiableAt ℝ φ (WithLp.toLp 2 (x₀, y₀))) :
    (WithLp.ofLp (∇ φ (WithLp.toLp 2 (x₀, y₀)))).2 =
      ∇ (fun y ↦ φ (WithLp.toLp 2 (x₀, y))) y₀ := by
  apply ext_inner_right ℝ
  intro v
  let L := inrWithLp E₁ E₂
  have hcomp : HasFDerivAt (fun y : E₂ ↦ φ (WithLp.toLp 2 (x₀, y)))
      ((fderiv ℝ φ (WithLp.toLp 2 (x₀, y₀))).comp L) y₀ := by
    have hL : HasFDerivAt (fun y : E₂ ↦ WithLp.toLp 2 (x₀, y)) L y₀ := by
      have hid : ∀ y : E₂, WithLp.toLp 2 (x₀, y) = WithLp.toLp 2 (x₀, 0) + L y := fun y ↦ by
        apply (WithLp.equiv 2 (E₁ × E₂)).injective
        ext <;> simp [L, inrWithLp]
      rw [funext hid]
      exact L.hasFDerivAt.const_add _
    exact hφ.hasFDerivAt.comp y₀ hL
  rw [eq_comm, gradient, InnerProductSpace.toDual_symm_apply, hcomp.fderiv,
    ContinuousLinearMap.comp_apply, ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), ← gradient,
    WithLp.prod_inner_apply]
  have hL_apply : L v = WithLp.toLp 2 ((0 : E₁), v) := rfl
  simp only [hL_apply, WithLp.ofLp_toLp, inner_zero_right, zero_add]

/-- If `ψ` is invariant under translations along `w`, then `TauCeti.hessianOperator ψ z₀ w = 0`
at any `C²` point `z₀`. -/
theorem hessianOperator_apply_of_add_smul_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ψ : E → ℝ} {z₀ w : E} (hψ : ContDiffAt ℝ 2 ψ z₀)
    (hinv : ∀ (t : ℝ) (z : E), ψ (z + t • w) = ψ z) :
    TauCeti.hessianOperator ψ z₀ w = 0 := by
  have hgrad_inv : ∀ t : ℝ, ∇ ψ (z₀ + t • w) = ∇ ψ z₀ := fun t ↦ by
    have hfun : (fun z ↦ ψ (z + t • w)) = ψ := funext (hinv t)
    have hcongr : fderiv ℝ ψ (z₀ + t • w) = fderiv ℝ (fun z ↦ ψ (z + t • w)) z₀ := by
      rw [← fderiv_comp_add_right]
    rw [hfun] at hcongr
    simp only [gradient, hcongr]
  have hgrad_diff : DifferentiableAt ℝ (∇ ψ) z₀ := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ ψ) z₀ := hψ.fderiv_right (m := 1) le_rfl
    have h2 : DifferentiableAt ℝ (fderiv ℝ ψ) z₀ := h1.differentiableAt one_ne_zero
    have hgrad_eq : ∇ ψ = (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv ∘
        fderiv ℝ ψ := by
      funext x; rfl
    rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
      |>.differentiableAt.comp z₀ h2
  have hline : HasDerivAt (fun t : ℝ ↦ z₀ + t • w) w (0 : ℝ) := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add z₀
  have hgrad_diff' : HasFDerivAt (∇ ψ) (fderiv ℝ (∇ ψ) z₀) (z₀ + (0 : ℝ) • w) := by
    simpa only [zero_smul, add_zero] using hgrad_diff.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ ∇ ψ (z₀ + t • w))
      (fderiv ℝ (∇ ψ) z₀ w) (0 : ℝ) := by
    simpa only [Function.comp_def] using hgrad_diff'.comp_hasDerivAt (0 : ℝ) hline
  have hconst : HasDerivAt (fun _ : ℝ ↦ ∇ ψ z₀) (0 : E) 0 := hasDerivAt_const 0 _
  have heq : (fun t : ℝ ↦ ∇ ψ (z₀ + t • w)) = fun _ ↦ ∇ ψ z₀ := funext hgrad_inv
  rw [heq] at hcomp
  rw [← TauCeti.fderiv_gradient]
  exact hcomp.unique hconst

end CalculusTransport

/-! ### Section 2: Block Packing and Matrix / Operator Forms of the Theorem on Sums -/

section BlockPacking

/-- Canonical linear isometry equivalence identifying `WithLp 2 (ℝⁿ × ℝᵐ)` with
`EuclideanSpace ℝ (Fin n ⊕ Fin m)`. -/
def prodL2SumEquiv (n m : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n ⊕ Fin m) where
  toFun z := WithLp.toLp 2 (Sum.elim (WithLp.ofLp z).1.ofLp (WithLp.ofLp z).2.ofLp)
  invFun w := WithLp.toLp 2
    (WithLp.toLp 2 (fun i ↦ w (Sum.inl i)), WithLp.toLp 2 (fun j ↦ w (Sum.inr j)))
  map_add' z w := by ext s; cases s <;> simp
  map_smul' c z := by ext s; cases s <;> simp
  left_inv z := by
    apply (WithLp.equiv 2 _).injective
    ext i <;> simp
  right_inv w := by ext s; cases s <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    simp [sq]

@[simp]
theorem prodL2SumEquiv_apply {n m : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) (s : Fin n ⊕ Fin m) :
    prodL2SumEquiv n m z s = Sum.elim (WithLp.ofLp z).1.ofLp (WithLp.ofLp z).2.ofLp s := by
  rw [prodL2SumEquiv]; rfl

@[simp]
theorem prodL2SumEquiv_symm_apply {n m : ℕ} (w : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    (prodL2SumEquiv n m).symm w = WithLp.toLp 2
      (WithLp.toLp 2 (fun i ↦ w (Sum.inl i)), WithLp.toLp 2 (fun j ↦ w (Sum.inr j))) := by
  rw [prodL2SumEquiv]; rfl

private abbrev PairIdx (n m : ℕ) : Bool → Type
  | false => Fin n
  | true => Fin m

private instance instFintypePairIdx (n m : ℕ) (b : Bool) : Fintype (PairIdx n m b) :=
  match b with
  | false => inferInstanceAs (Fintype (Fin n))
  | true => inferInstanceAs (Fintype (Fin m))

private instance instDecidableEqPairIdx (n m : ℕ) (b : Bool) : DecidableEq (PairIdx n m b) :=
  match b with
  | false => inferInstanceAs (DecidableEq (Fin n))
  | true => inferInstanceAs (DecidableEq (Fin m))

private def pairSigmaEquiv (n m : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Σ b : Bool, PairIdx n m b) where
  toFun z := TauCeti.PDE.sigmaPack fun b : Bool ↦
    match b with
    | false => (WithLp.ofLp z).1
    | true => (WithLp.ofLp z).2
  invFun w := WithLp.toLp 2
    (TauCeti.PDE.sigmaUnpack w false, TauCeti.PDE.sigmaUnpack w true)
  map_add' z w := by ext ⟨b, k⟩; cases b <;> simp [TauCeti.PDE.sigmaPack_apply]
  map_smul' c z := by ext ⟨b, k⟩; cases b <;> simp [TauCeti.PDE.sigmaPack_apply]
  left_inv z := by
    apply (WithLp.equiv 2 _).injective
    ext i <;> simp
  right_inv w := by
    ext ⟨b, k⟩
    cases b <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖TauCeti.PDE.sigmaPack _‖ ^ 2 = ‖z‖ ^ 2
    rw [TauCeti.PDE.norm_sq_sigmaPack, WithLp.prod_norm_sq_eq_of_L2, Fintype.sum_bool]
    exact add_comm _ _

private lemma pairSigmaEquiv_apply {n m : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    pairSigmaEquiv n m z = TauCeti.PDE.sigmaPack fun b : Bool ↦
      match b with
      | false => (WithLp.ofLp z).1
      | true => (WithLp.ofLp z).2 := by
  rw [pairSigmaEquiv]; rfl

private lemma pairSigmaEquiv_symm_apply {n m : ℕ}
    (w : EuclideanSpace ℝ (Σ b : Bool, PairIdx n m b)) :
    (pairSigmaEquiv n m).symm w = WithLp.toLp 2
      (TauCeti.PDE.sigmaUnpack w false, TauCeti.PDE.sigmaUnpack w true) := by
  rw [pairSigmaEquiv]; rfl

private def sumSigmaEquiv (n m : ℕ) : Fin n ⊕ Fin m ≃ Σ b : Bool, PairIdx n m b where
  toFun
    | Sum.inl i => ⟨false, i⟩
    | Sum.inr j => ⟨true, j⟩
  invFun
    | ⟨false, i⟩ => Sum.inl i
    | ⟨true, j⟩ => Sum.inr j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨b, k⟩; cases b <;> rfl

private def sumSigmaIso (n m : ℕ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Σ b : Bool, PairIdx n m b) :=
  (prodL2SumEquiv n m).symm.trans (pairSigmaEquiv n m)

private lemma sumSigmaIso_apply {n m : ℕ} (w : EuclideanSpace ℝ (Fin n ⊕ Fin m))
    (p : Σ b : Bool, PairIdx n m b) :
    sumSigmaIso n m w p = w ((sumSigmaEquiv n m).symm p) := by
  rcases p with ⟨b, k⟩
  cases b <;>
    simp [sumSigmaIso, pairSigmaEquiv_apply, sumSigmaEquiv, TauCeti.PDE.sigmaPack_apply]

private lemma sumSigmaIso_symm_apply {n m : ℕ} (w : EuclideanSpace ℝ (Σ b : Bool, PairIdx n m b))
    (s : Fin n ⊕ Fin m) :
    (sumSigmaIso n m).symm w s = w (sumSigmaEquiv n m s) := by
  cases s <;>
    simp [sumSigmaIso, pairSigmaEquiv_symm_apply, sumSigmaEquiv, TauCeti.PDE.sigmaUnpack_apply]

private lemma toEuclideanCLM_submatrix_sumSigmaEquiv {n m : ℕ}
    (M : Matrix (Σ b : Bool, PairIdx n m b) (Σ b : Bool, PairIdx n m b) ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (M.submatrix (sumSigmaEquiv n m) (sumSigmaEquiv n m)) =
      ((sumSigmaIso n m).symm.toContinuousLinearEquiv : _ →L[ℝ] _) ∘L
        Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L
          ((sumSigmaIso n m).toContinuousLinearEquiv : _ →L[ℝ] _) := by
  ext w s
  simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.submatrix_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [sumSigmaIso_symm_apply, Matrix.toEuclideanCLM_apply_apply]
  rw [← (sumSigmaEquiv n m).sum_comp]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [sumSigmaIso_apply, Equiv.symm_apply_apply]

private lemma blockDiagonal'_submatrix_sumSigmaEquiv {n m : ℕ}
    (X : ∀ b : Bool, Matrix (PairIdx n m b) (PairIdx n m b) ℝ) :
    (Matrix.blockDiagonal' X).submatrix (sumSigmaEquiv n m) (sumSigmaEquiv n m) =
      Matrix.fromBlocks (X false) 0 0 (X true) := by
  ext s t
  cases s <;> cases t <;> simp [sumSigmaEquiv, Matrix.blockDiagonal'_apply]

private lemma submatrix_matrix_le_iff {n m : ℕ}
    {A B : Matrix (Σ b : Bool, PairIdx n m b) (Σ b : Bool, PairIdx n m b) ℝ} :
    A.submatrix (sumSigmaEquiv n m) (sumSigmaEquiv n m) ≤
      B.submatrix (sumSigmaEquiv n m) (sumSigmaEquiv n m) ↔ A ≤ B := by
  rw [Matrix.le_iff, Matrix.le_iff]
  have hsub : B.submatrix (sumSigmaEquiv n m) (sumSigmaEquiv n m) -
      A.submatrix (sumSigmaEquiv n m) (sumSigmaEquiv n m) =
      (B - A).submatrix (sumSigmaEquiv n m) (sumSigmaEquiv n m) := rfl
  rw [hsub]
  exact Matrix.posSemidef_submatrix_equiv (sumSigmaEquiv n m)

private lemma submatrix_sq_sumSigmaEquiv {n m : ℕ}
    (A : Matrix (Σ b : Bool, PairIdx n m b) (Σ b : Bool, PairIdx n m b) ℝ) :
    (A ^ 2).submatrix (sumSigmaEquiv n m) (sumSigmaEquiv n m) =
      (A.submatrix (sumSigmaEquiv n m) (sumSigmaEquiv n m)) ^ 2 := by
  rw [sq, sq]
  ext s t
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact ((sumSigmaEquiv n m).sum_comp _).symm

end BlockPacking

section MainTheoremOnSums

/-- **Crandall–Ishii–Jensen Theorem on Sums (matrix block form, Lemma `\label{TOS}`)**:
if `u ∈ USC(U)`, `v ∈ USC(V)`, `φ ∈ C²(U × V)` at `(x₀, y₀) ∈ U × V`, and
`(x, y) ↦ u x + v y - φ(x, y)` attains a local maximum on `U × V` at `(x₀, y₀)`, then for every
`ε > 0` there exist matrices `(ξ, X)` in `ellipticSuperjetClosure U u x₀` and `(η, Y)` in
`ellipticSuperjetClosure V v y₀` with `ξ = ∇_x φ(x₀, y₀)`, `η = ∇_y φ(x₀, y₀)`, and
`-((ε⁻¹ + ‖Z‖) • 1) ≤ Matrix.fromBlocks X 0 0 Y ≤ Z + ε • Z ^ 2`, where `Z` is the Hessian
matrix of `φ` at `(x₀, y₀)`. -/
theorem theoremOnSums_matrix
    {n m : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (hV : IsOpen V)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {v : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu : UpperSemicontinuousOn u U) (hv : UpperSemicontinuousOn v V)
    {x₀ : EuclideanSpace ℝ (Fin n)} {y₀ : EuclideanSpace ℝ (Fin m)}
    (hx₀ : x₀ ∈ U) (hy₀ : y₀ ∈ V)
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → ℝ}
    (hφ : ContDiffAt ℝ 2 φ (WithLp.toLp 2 (x₀, y₀)))
    (hmax : IsLocalMaxOn (fun z ↦ disjointSum u v z - φ z)
      (prodDomain U V) (WithLp.toLp 2 (x₀, y₀)))
    {ε : ℝ} (hε : 0 < ε) :
    let z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
      WithLp.toLp 2 (x₀, y₀)
    let ξ : EuclideanSpace ℝ (Fin n) := ∇ (fun x ↦ φ (WithLp.toLp 2 (x, y₀))) x₀
    let η : EuclideanSpace ℝ (Fin m) := ∇ (fun y ↦ φ (WithLp.toLp 2 (x₀, y))) y₀
    let Z : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
        (TauCeti.hessianOperator (φ ∘ (prodL2SumEquiv n m).symm) (prodL2SumEquiv n m z₀))
    ∃ (X : Matrix (Fin n) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ),
      (ξ, X) ∈ TauCeti.PDE.ellipticSuperjetClosure U u x₀ ∧
      (η, Y) ∈ TauCeti.PDE.ellipticSuperjetClosure V v y₀ ∧
      -((ε⁻¹ + ‖Z‖) • (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)) ≤
        Matrix.fromBlocks X 0 0 Y ∧
      Matrix.fromBlocks X 0 0 Y ≤ Z + ε • (Z ^ 2) := by
  intro z₀ ξ η Z
  let Ωs : ∀ b : Bool, Set (EuclideanSpace ℝ (PairIdx n m b)) := fun b ↦
    match b with
    | false => U
    | true => V
  let us : ∀ b : Bool, EuclideanSpace ℝ (PairIdx n m b) → ℝ := fun b ↦
    match b with
    | false => u
    | true => v
  let x₀s : ∀ b : Bool, EuclideanSpace ℝ (PairIdx n m b) := fun b ↦
    match b with
    | false => x₀
    | true => y₀
  have : ∀ b : Bool, LocallyCompactSpace (Ωs b) := fun b ↦ by
    cases b
    · exact hU.locallyCompactSpace
    · exact hV.locallyCompactSpace
  have hx₀s : ∀ b : Bool, x₀s b ∈ Ωs b := fun b ↦ by cases b <;> assumption
  have hus : ∀ b : Bool, UpperSemicontinuousOn (us b) (Ωs b) := fun b ↦ by
    cases b <;> assumption
  let φs : EuclideanSpace ℝ (Σ b : Bool, PairIdx n m b) → ℝ := φ ∘ (pairSigmaEquiv n m).symm
  have hpt : TauCeti.PDE.sigmaPack x₀s = pairSigmaEquiv n m z₀ := by
    ext ⟨b, k⟩
    cases b <;> simp [pairSigmaEquiv_apply, TauCeti.PDE.sigmaPack_apply, x₀s, z₀]
  have hφs : ContDiffAt ℝ 2 φs (TauCeti.PDE.sigmaPack x₀s) := by
    rw [hpt]
    have hinv : ContDiffAt ℝ 2 ((pairSigmaEquiv n m).symm : _ → _) (pairSigmaEquiv n m z₀) :=
      (pairSigmaEquiv n m).symm.toContinuousLinearEquiv.contDiff.contDiffAt
    have hφ' : ContDiffAt ℝ 2 φ ((pairSigmaEquiv n m).symm ((pairSigmaEquiv n m) z₀)) := by
      simpa only [(pairSigmaEquiv n m).symm_apply_apply] using hφ
    exact hφ'.comp (pairSigmaEquiv n m z₀) hinv
  have hmaxs : IsLocalMaxOn
      (fun z ↦ (∑ b : Bool, us b (TauCeti.PDE.sigmaUnpack z b)) - φs z)
      {z | ∀ b : Bool, TauCeti.PDE.sigmaUnpack z b ∈ Ωs b} (TauCeti.PDE.sigmaPack x₀s) := by
    have heq_set :
        {z : EuclideanSpace ℝ (Σ b : Bool, PairIdx n m b) |
          ∀ b : Bool, TauCeti.PDE.sigmaUnpack z b ∈ Ωs b} =
          (pairSigmaEquiv n m).symm ⁻¹' prodDomain U V := by
      ext z
      simp only [Set.mem_preimage, mem_prodDomain_iff, Bool.forall_bool]
      rfl
    have heq_fun :
        (fun z ↦ (∑ b : Bool, us b (TauCeti.PDE.sigmaUnpack z b)) - φs z) =
          (fun w ↦ disjointSum u v w - φ w) ∘ (pairSigmaEquiv n m).symm := by
      ext z
      simp only [Function.comp_apply, Fintype.sum_bool, disjointSum_apply, φs]
      change v (TauCeti.PDE.sigmaUnpack z true) + u (TauCeti.PDE.sigmaUnpack z false) - _ =
        u (TauCeti.PDE.sigmaUnpack z false) + v (TauCeti.PDE.sigmaUnpack z true) - _
      rw [add_comm]
    rw [heq_set, heq_fun, hpt]
    have hcont : ContinuousAt ((pairSigmaEquiv n m).symm : _ → _) (pairSigmaEquiv n m z₀) :=
      (pairSigmaEquiv n m).symm.continuous.continuousAt
    have htend : Tendsto ((pairSigmaEquiv n m).symm : _ → _)
        (𝓝[(pairSigmaEquiv n m).symm ⁻¹' prodDomain U V] (pairSigmaEquiv n m z₀))
        (𝓝[prodDomain U V] ((pairSigmaEquiv n m).symm (pairSigmaEquiv n m z₀))) := by
      exact tendsto_nhdsWithin_iff.mpr
        ⟨hcont.tendsto.mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ hz ↦ hz⟩
    have hmax' : IsLocalMaxOn (fun w ↦ disjointSum u v w - φ w) (prodDomain U V)
        ((pairSigmaEquiv n m).symm (pairSigmaEquiv n m z₀)) := by
      simpa only [(pairSigmaEquiv n m).symm_apply_apply] using hmax
    exact hmax'.comp_of_tendsto htend
  obtain ⟨Xs, hXs_jet, hXs_lo, hXs_hi⟩ :=
    TauCeti.PDE.crandallIshii_elliptic_of_isLocalMax_sub hx₀s hus hφs hmaxs hε
  let A : Matrix (Σ b : Bool, PairIdx n m b) (Σ b : Bool, PairIdx n m b) ℝ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
      (TauCeti.hessianOperator φs (TauCeti.PDE.sigmaPack x₀s))
  have hZ_sub : A.submatrix (sumSigmaEquiv n m) (sumSigmaEquiv n m) = Z := by
    apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin n ⊕ Fin m) (𝕜 := ℝ))
    rw [toEuclideanCLM_submatrix_sumSigmaEquiv]
    have hclmA : Matrix.toEuclideanCLM (𝕜 := ℝ) A =
        TauCeti.hessianOperator φs (TauCeti.PDE.sigmaPack x₀s) :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _
    have hclmZ : Matrix.toEuclideanCLM (𝕜 := ℝ) Z =
        TauCeti.hessianOperator (φ ∘ (prodL2SumEquiv n m).symm) (prodL2SumEquiv n m z₀) :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _
    rw [hclmA, hclmZ]
    have hHs := hessianOperator_comp_linearIsometryEquiv_symm (pairSigmaEquiv n m) hφ
    have hHp := hessianOperator_comp_linearIsometryEquiv_symm (prodL2SumEquiv n m) hφ
    rw [← hpt, show φ ∘ (pairSigmaEquiv n m).symm = φs from rfl] at hHs
    rw [hHs, hHp]
    ext w s
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    change ((sumSigmaIso n m).symm ((pairSigmaEquiv n m) (TauCeti.hessianOperator φ z₀
      ((pairSigmaEquiv n m).symm ((sumSigmaIso n m) w))))) s =
      ((prodL2SumEquiv n m) (TauCeti.hessianOperator φ z₀ ((prodL2SumEquiv n m).symm w))) s
    have hiso : ∀ y, (sumSigmaIso n m).symm ((pairSigmaEquiv n m) y) = prodL2SumEquiv n m y :=
      fun y ↦ (sumSigmaIso n m).symm_apply_eq.mpr <| by
        simp [sumSigmaIso, LinearIsometryEquiv.trans_apply]
    have hiso_symm :
        (pairSigmaEquiv n m).symm ((sumSigmaIso n m) w) = (prodL2SumEquiv n m).symm w := by
      simp [sumSigmaIso, LinearIsometryEquiv.trans_apply]
    rw [hiso_symm, hiso]
  have hZ_norm : ‖Z‖ = ‖A‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM A]
    rw [← hZ_sub, toEuclideanCLM_submatrix_sumSigmaEquiv]
    exact opNorm_conj_linearIsometryEquiv (sumSigmaIso n m).symm _
  have hgrad_z₀ : ∇ φs (TauCeti.PDE.sigmaPack x₀s) = pairSigmaEquiv n m (∇ φ z₀) := by
    rw [hpt]
    exact gradient_comp_linearIsometryEquiv_symm (pairSigmaEquiv n m) φ z₀
  have hξ_eq : TauCeti.PDE.sigmaUnpack (∇ φs (TauCeti.PDE.sigmaPack x₀s)) false = ξ := by
    rw [hgrad_z₀]
    have h1 : TauCeti.PDE.sigmaUnpack (pairSigmaEquiv n m (∇ φ z₀)) false =
        (WithLp.ofLp (∇ φ z₀)).1 := by
      ext i
      rw [TauCeti.PDE.sigmaUnpack_apply, pairSigmaEquiv_apply, TauCeti.PDE.sigmaPack_apply]
    rw [h1]
    exact fst_gradient_withLp (hφ.differentiableAt (by simp))
  have hη_eq : TauCeti.PDE.sigmaUnpack (∇ φs (TauCeti.PDE.sigmaPack x₀s)) true = η := by
    rw [hgrad_z₀]
    have h2 : TauCeti.PDE.sigmaUnpack (pairSigmaEquiv n m (∇ φ z₀)) true =
        (WithLp.ofLp (∇ φ z₀)).2 := by
      ext j
      rw [TauCeti.PDE.sigmaUnpack_apply, pairSigmaEquiv_apply, TauCeti.PDE.sigmaPack_apply]
    rw [h2]
    exact snd_gradient_withLp (hφ.differentiableAt (by simp))
  refine ⟨Xs false, Xs true, ?_, ?_, ?_, ?_⟩
  · simpa only [hξ_eq] using hXs_jet false
  · simpa only [hη_eq] using hXs_jet true
  · change -((ε⁻¹ + ‖A‖) • 1) ≤ Matrix.blockDiagonal' Xs at hXs_lo
    rw [← submatrix_matrix_le_iff, blockDiagonal'_submatrix_sumSigmaEquiv] at hXs_lo
    let c := ε⁻¹ + ‖A‖
    have hlo_eq :
        Matrix.submatrix (-(c • (1 : Matrix (Σ b : Bool, PairIdx n m b) _ ℝ)))
          (sumSigmaEquiv n m) (sumSigmaEquiv n m) =
          -((ε⁻¹ + ‖Z‖) • (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)) := by
      ext s t
      simp [c, Matrix.one_apply, hZ_norm, (sumSigmaEquiv n m).injective.eq_iff]
    rwa [hlo_eq] at hXs_lo
  · change Matrix.blockDiagonal' Xs ≤ A + ε • (A ^ 2) at hXs_hi
    rw [← submatrix_matrix_le_iff, blockDiagonal'_submatrix_sumSigmaEquiv] at hXs_hi
    have hhi_eq :
        (A + ε • (A ^ 2)).submatrix (sumSigmaEquiv n m) (sumSigmaEquiv n m) = Z + ε • (Z ^ 2) := by
      rw [← hZ_sub, ← submatrix_sq_sumSigmaEquiv]
      ext s t
      simp
    rwa [hhi_eq] at hXs_hi

/-- **Crandall–Ishii–Jensen Theorem on Sums (Hilbert-space operator form, Lemma `\label{TOS}`)**:
for `u ∈ USC(U)`, `v ∈ USC(V)`, `φ ∈ C²(U × V)` at `(x₀, y₀)`, and a local maximum of
`u(x) + v(y) - φ(x, y)` on `U × V` at `(x₀, y₀)`, for any `ε > 0` there exist `(ξ, X)` in
`closedUpperSemijet U u x₀` and `(η, Y)` in `closedUpperSemijet V v y₀` with `ξ = ∇_x φ(x₀, y₀)`,
`η = ∇_y φ(x₀, y₀)`, two-sided quadratic Loewner bounds against `Z + ε Z²` and `-(ε⁻¹ + ‖Z‖) I`,
and the trace bound `tr(X) + tr(Y) ≤ tr(Z) + ε tr(Z²)`. -/
theorem theoremOnSums
    {n m : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (hV : IsOpen V)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {v : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu : UpperSemicontinuousOn u U) (hv : UpperSemicontinuousOn v V)
    {x₀ : EuclideanSpace ℝ (Fin n)} {y₀ : EuclideanSpace ℝ (Fin m)}
    (hx₀ : x₀ ∈ U) (hy₀ : y₀ ∈ V)
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → ℝ}
    (hφ : ContDiffAt ℝ 2 φ (WithLp.toLp 2 (x₀, y₀)))
    (hmax : IsLocalMaxOn (fun z ↦ disjointSum u v z - φ z)
      (prodDomain U V) (WithLp.toLp 2 (x₀, y₀)))
    {ε : ℝ} (hε : 0 < ε) :
    let z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
      WithLp.toLp 2 (x₀, y₀)
    let ξ : EuclideanSpace ℝ (Fin n) := ∇ (fun x ↦ φ (WithLp.toLp 2 (x, y₀))) x₀
    let η : EuclideanSpace ℝ (Fin m) := ∇ (fun y ↦ φ (WithLp.toLp 2 (x₀, y))) y₀
    let Z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
      TauCeti.hessianOperator φ z₀
    ∃ (X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (Y : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)),
      (ξ, X) ∈ TauCeti.PDE.closedUpperSemijet U u x₀ ∧
      (η, Y) ∈ TauCeti.PDE.closedUpperSemijet V v y₀ ∧
      (∀ (p₁ : EuclideanSpace ℝ (Fin n)) (p₂ : EuclideanSpace ℝ (Fin m)),
        let p := WithLp.toLp 2 (p₁, p₂);
        -(ε⁻¹ + ‖Z‖) * (‖p₁‖ ^ 2 + ‖p₂‖ ^ 2) ≤ ⟪X p₁, p₁⟫_ℝ + ⟪Y p₂, p₂⟫_ℝ ∧
        ⟪X p₁, p₁⟫_ℝ + ⟪Y p₂, p₂⟫_ℝ ≤ ⟪Z p, p⟫_ℝ + ε * ⟪Z p, Z p⟫_ℝ) ∧
      TauCeti.traceCLM ℝ _ X + TauCeti.traceCLM ℝ _ Y ≤
        TauCeti.traceCLM ℝ _ Z + ε * TauCeti.traceCLM ℝ _ (Z.comp Z) := by
  intro z₀ ξ η Z
  obtain ⟨Xmat, Ymat, hXmat, hYmat, hlo, hhi⟩ :=
    theoremOnSums_matrix hU hV hu hv hx₀ hy₀ hφ hmax hε
  let X := Matrix.toEuclideanCLM (𝕜 := ℝ) Xmat
  let Y := Matrix.toEuclideanCLM (𝕜 := ℝ) Ymat
  let e := prodL2SumEquiv n m
  let Zs := TauCeti.hessianOperator (φ ∘ e.symm) (e z₀)
  let Zmat := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm Zs
  have hZs_eq : Zs = (e.toContinuousLinearEquiv : _ →L[ℝ] _) ∘L Z ∘L
      (e.symm.toContinuousLinearEquiv : _ →L[ℝ] _) :=
    hessianOperator_comp_linearIsometryEquiv_symm e hφ
  have hZmat_clm : Matrix.toEuclideanCLM (𝕜 := ℝ) Zmat = Zs :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _
  have hZmat_norm : ‖Zmat‖ = ‖Z‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM Zmat, hZmat_clm, hZs_eq]
    exact opNorm_conj_linearIsometryEquiv e Z
  have hZ_self : Z.IsSymmetric := hφ.isSelfAdjoint_hessianOperator.isSymmetric
  have hquad : ∀ (p₁ : EuclideanSpace ℝ (Fin n)) (p₂ : EuclideanSpace ℝ (Fin m)),
      -(ε⁻¹ + ‖Z‖) * (‖p₁‖ ^ 2 + ‖p₂‖ ^ 2) ≤ ⟪X p₁, p₁⟫_ℝ + ⟪Y p₂, p₂⟫_ℝ ∧
      ⟪X p₁, p₁⟫_ℝ + ⟪Y p₂, p₂⟫_ℝ ≤
        ⟪Z (WithLp.toLp 2 (p₁, p₂)), WithLp.toLp 2 (p₁, p₂)⟫_ℝ +
          ε * ⟪Z (WithLp.toLp 2 (p₁, p₂)), Z (WithLp.toLp 2 (p₁, p₂))⟫_ℝ := fun p₁ p₂ ↦ by
    let p := WithLp.toLp 2 (p₁, p₂)
    let w := e p
    have hw_block : w.ofLp ⬝ᵥ (Matrix.fromBlocks Xmat 0 0 Ymat *ᵥ w.ofLp) =
        ⟪X p₁, p₁⟫_ℝ + ⟪Y p₂, p₂⟫_ℝ := by
      have hw1 : ∀ i : Fin n, w.ofLp (Sum.inl i) = p₁.ofLp i := fun i ↦ by
        change (prodL2SumEquiv n m (WithLp.toLp 2 (p₁, p₂))) (Sum.inl i) = p₁.ofLp i
        simp [prodL2SumEquiv_apply]
      have hw2 : ∀ j : Fin m, w.ofLp (Sum.inr j) = p₂.ofLp j := fun j ↦ by
        change (prodL2SumEquiv n m (WithLp.toLp 2 (p₁, p₂))) (Sum.inr j) = p₂.ofLp j
        simp [prodL2SumEquiv_apply]
      have hfst : ∀ i : Fin n, (Matrix.fromBlocks Xmat 0 0 Ymat *ᵥ w.ofLp) (Sum.inl i) =
          (Xmat *ᵥ p₁.ofLp) i := fun i ↦ by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hw1 k]
      have hsnd : ∀ j : Fin m, (Matrix.fromBlocks Xmat 0 0 Ymat *ᵥ w.ofLp) (Sum.inr j) =
          (Ymat *ᵥ p₂.ofLp) j := fun j ↦ by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hw2 k]
      simp only [dotProduct, Fintype.sum_sum_type, hfst, hsnd, hw1, hw2]
      exact congrArg₂ (· + ·)
        (by
          change p₁.ofLp ⬝ᵥ (Xmat *ᵥ p₁.ofLp) = ⟪X p₁, p₁⟫_ℝ
          rw [← Matrix.inner_toEuclideanCLM Xmat p₁ p₁]
          exact real_inner_comm _ _)
        (by
          change p₂.ofLp ⬝ᵥ (Ymat *ᵥ p₂.ofLp) = ⟪Y p₂, p₂⟫_ℝ
          rw [← Matrix.inner_toEuclideanCLM Ymat p₂ p₂]
          exact real_inner_comm _ _)
    have hw_lo : w.ofLp ⬝ᵥ ((-((ε⁻¹ + ‖Zmat‖) • (1 : Matrix (Fin n ⊕ Fin m) _ ℝ))) *ᵥ w.ofLp) =
        -(ε⁻¹ + ‖Z‖) * (‖p₁‖ ^ 2 + ‖p₂‖ ^ 2) := by
      simp only [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_neg,
        dotProduct_smul, smul_eq_mul, hZmat_norm]
      have hw_norm : w.ofLp ⬝ᵥ w.ofLp = ‖p₁‖ ^ 2 + ‖p₂‖ ^ 2 := by
        have hdot : w.ofLp ⬝ᵥ w.ofLp = ⟪w, w⟫_ℝ := by
          simpa only [star_trivial] using (EuclideanSpace.inner_eq_star_dotProduct w w).symm
        rw [hdot, real_inner_self_eq_norm_sq, e.norm_map, WithLp.prod_norm_sq_eq_of_L2]
        rfl
      rw [hw_norm]; ring
    have hw_hi : w.ofLp ⬝ᵥ ((Zmat + ε • (Zmat ^ 2)) *ᵥ w.ofLp) =
        ⟪Z p, p⟫_ℝ + ε * ⟪Z p, Z p⟫_ℝ := by
      have h1 : w.ofLp ⬝ᵥ (Zmat *ᵥ w.ofLp) = ⟪Z p, p⟫_ℝ := by
        rw [← Matrix.inner_toEuclideanCLM Zmat w w, hZmat_clm, hZs_eq]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv, w, e.symm_apply_apply,
          e.inner_map_map]
        exact (real_inner_comm p (Z p)).symm
      have h2 : w.ofLp ⬝ᵥ ((Zmat ^ 2) *ᵥ w.ofLp) = ⟪Z p, Z p⟫_ℝ := by
        have hsq : Matrix.toEuclideanCLM (𝕜 := ℝ) (Zmat ^ 2) = Zs.comp Zs := by
          rw [sq, map_mul, hZmat_clm]; rfl
        rw [← Matrix.inner_toEuclideanCLM (Zmat ^ 2) w w, hsq]
        have hZs_comp : Zs.comp Zs = (e.toContinuousLinearEquiv : _ →L[ℝ] _) ∘L (Z.comp Z) ∘L
            (e.symm.toContinuousLinearEquiv : _ →L[ℝ] _) := by
          ext v; simp [hZs_eq]
        rw [hZs_comp]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv, w, e.symm_apply_apply,
          e.inner_map_map]
        have hsym := hZ_self (Z p) p
        rw [real_inner_comm]
        simpa only [ContinuousLinearMap.coe_coe] using hsym
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        h1, h2]
    refine ⟨?_, ?_⟩
    · have hpsd := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg w.ofLp
      simp only [star_trivial] at hpsd
      rw [Matrix.sub_mulVec, dotProduct_sub, hw_block, hw_lo] at hpsd
      linarith
    · have hpsd := (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg w.ofLp
      simp only [star_trivial] at hpsd
      rw [Matrix.sub_mulVec, dotProduct_sub, hw_hi, hw_block] at hpsd
      linarith
  refine ⟨X, Y, mem_closedUpperSemijet_of_mem_ellipticSuperjetClosure hx₀ hXmat,
    mem_closedUpperSemijet_of_mem_ellipticSuperjetClosure hy₀ hYmat, hquad, ?_⟩
  have htr_XY : TauCeti.traceCLM ℝ _ X + TauCeti.traceCLM ℝ _ Y =
      ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
          ⟪X (stdOrthonormalBasis ℝ _ i), stdOrthonormalBasis ℝ _ i⟫_ℝ +
        ∑ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))),
          ⟪Y (stdOrthonormalBasis ℝ _ j), stdOrthonormalBasis ℝ _ j⟫_ℝ := by
    simp only [TauCeti.traceCLM_apply, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ _),
      ContinuousLinearMap.coe_coe]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _
  let bZ := (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))).prod
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin m)))
  have htr_Z : TauCeti.traceCLM ℝ _ Z =
      ∑ k : Fin (Module.finrank ℝ _) ⊕ Fin (Module.finrank ℝ _), ⟪Z (bZ k), bZ k⟫_ℝ := by
    rw [TauCeti.traceCLM_apply, LinearMap.trace_eq_sum_inner _ bZ]
    refine Finset.sum_congr rfl fun k _ ↦ real_inner_comm _ _
  have htr_Z2 : TauCeti.traceCLM ℝ _ (Z.comp Z) =
      ∑ k : Fin (Module.finrank ℝ _) ⊕ Fin (Module.finrank ℝ _), ⟪Z (bZ k), Z (bZ k)⟫_ℝ := by
    rw [TauCeti.traceCLM_apply, LinearMap.trace_eq_sum_inner _ bZ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    exact (hZ_self (bZ k) (Z (bZ k))).symm
  rw [htr_XY, htr_Z, htr_Z2, Fintype.sum_sum_type, Fintype.sum_sum_type, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  have hsum_add :
      (∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
          ⟪X (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i),
            stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i⟫_ℝ) +
        (∑ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))),
          ⟪Y (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin m)) j),
            stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin m)) j⟫_ℝ) ≤
      (∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
          (⟪Z (bZ (Sum.inl i)), bZ (Sum.inl i)⟫_ℝ +
            ε * ⟪Z (bZ (Sum.inl i)), Z (bZ (Sum.inl i))⟫_ℝ)) +
        (∑ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))),
          (⟪Z (bZ (Sum.inr j)), bZ (Sum.inr j)⟫_ℝ +
            ε * ⟪Z (bZ (Sum.inr j)), Z (bZ (Sum.inr j))⟫_ℝ)) := by
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
    · have hb₁ : bZ (Sum.inl i) = WithLp.toLp 2 (stdOrthonormalBasis ℝ _ i, 0) := by
        simp [bZ]
      have hi := (hquad (stdOrthonormalBasis ℝ _ i) 0).2
      rw [← hb₁] at hi
      simpa only [map_zero, inner_zero_left, add_zero] using hi
    · have hb₂ : bZ (Sum.inr j) = WithLp.toLp 2 (0, stdOrthonormalBasis ℝ _ j) := by
        simp [bZ]
      have hj := (hquad 0 (stdOrthonormalBasis ℝ _ j)).2
      rw [← hb₂] at hj
      simpa only [map_zero, inner_zero_left, zero_add] using hj
  linarith [Finset.sum_add_distrib (s := Finset.univ)
    (f := fun i ↦ ⟪Z (bZ (Sum.inl i)), bZ (Sum.inl i)⟫_ℝ)
    (g := fun i ↦ ε * ⟪Z (bZ (Sum.inl i)), Z (bZ (Sum.inl i))⟫_ℝ),
    Finset.sum_add_distrib (s := Finset.univ)
      (f := fun j ↦ ⟪Z (bZ (Sum.inr j)), bZ (Sum.inr j)⟫_ℝ)
      (g := fun j ↦ ε * ⟪Z (bZ (Sum.inr j)), Z (bZ (Sum.inr j))⟫_ℝ)]

end MainTheoremOnSums

/-! ### Section 3: Non-Degenerate Joint Non-Vacuity Witnesses -/

section Witnesses

private lemma witness_upperSemicontinuousOn :
    UpperSemicontinuousOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ -|x 0|) (Metric.ball 0 1) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ -|x 0|) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.abs).neg
  exact hcont.continuousOn.upperSemicontinuousOn

private lemma witness_not_differentiableAt :
    ¬ DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ -|x 0|) 0 := by
  intro hd
  let g : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hg : DifferentiableAt ℝ g 0 := differentiableAt_id.smul_const _
  have hg0 : g 0 = 0 := zero_smul ℝ _
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ -|t|) 0 := by
    have hfun : (fun t : ℝ ↦ -|t|) = (fun x : EuclideanSpace ℝ (Fin 1) ↦ -|x 0|) ∘ g := by
      ext t
      simp [g]
    rw [hfun]
    exact (hg0 ▸ hd).comp 0 hg
  have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have hfun : (abs : ℝ → ℝ) = fun t ↦ -(-|t|) := funext fun t ↦ (neg_neg |t|).symm
    rw [hfun]
    exact hcomp.neg
  exact not_differentiableAt_abs_zero habs

private lemma witness_contDiffAt :
    ContDiffAt ℝ 2
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
        (WithLp.ofLp z).1 0 * (WithLp.ofLp z).2 0)
      (WithLp.toLp 2 (0, 0)) := by
  let L₁ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    { toFun := fun z ↦ (WithLp.ofLp z).1 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
        (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)) }
  let L₂ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    { toFun := fun z ↦ (WithLp.ofLp z).2 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
        (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)) }
  exact (L₁.contDiff.mul L₂.contDiff).contDiffAt

private lemma witness_isLocalMaxOn :
    IsLocalMaxOn
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
        disjointSum (fun x ↦ -|x 0|) (fun y ↦ -|y 0|) z -
          (WithLp.ofLp z).1 0 * (WithLp.ofLp z).2 0)
      (prodDomain (Metric.ball 0 1) (Metric.ball 0 1))
      (WithLp.toLp 2 (0, 0)) := by
  refine IsMaxOn.isLocalMaxOn fun z hz ↦ ?_
  rw [mem_prodDomain_iff, mem_ball_zero_iff, mem_ball_zero_iff] at hz
  have ha : |(WithLp.ofLp z).1 0| < 1 :=
    lt_of_le_of_lt (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.ofLp z).1 0)
      hz.1
  have hb : |(WithLp.ofLp z).2 0| < 1 :=
    lt_of_le_of_lt (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.ofLp z).2 0)
      hz.2
  simp only [Set.mem_ofPred_eq, disjointSum_apply, PiLp.zero_apply, abs_zero, neg_zero, add_zero,
    mul_zero, sub_zero]
  nlinarith [abs_nonneg ((WithLp.ofLp z).1 0), abs_nonneg ((WithLp.ofLp z).2 0),
    neg_le_abs ((WithLp.ofLp z).1 0 * (WithLp.ofLp z).2 0),
    abs_mul ((WithLp.ofLp z).1 0) ((WithLp.ofLp z).2 0)]

/-- Non-degenerate joint non-vacuity witness for `theoremOnSums_matrix`: on the unit balls
`U = V = B(0, 1) ⊂ ℝ¹`, the non-differentiable upper semicontinuous functions `u(x) = -|x₀|` and
`v(y) = -|y₀|` with the coupled quadratic test function `φ(x, y) = x₀ y₀` at `(0, 0)` and `ε = 1`
jointly satisfy all hypotheses and the explicit block-matrix conclusion of
`theoremOnSums_matrix`. -/
theorem theoremOnSums_matrix_witness :
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let V : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -|x 0|
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ -|y 0|
    let φ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → ℝ :=
      fun z ↦ (WithLp.ofLp z).1 0 * (WithLp.ofLp z).2 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let y₀ : EuclideanSpace ℝ (Fin 1) := 0
    let z₀ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      WithLp.toLp 2 (x₀, y₀)
    let ε : ℝ := 1
    let ξ : EuclideanSpace ℝ (Fin 1) := ∇ (fun x ↦ φ (WithLp.toLp 2 (x, y₀))) x₀
    let η : EuclideanSpace ℝ (Fin 1) := ∇ (fun y ↦ φ (WithLp.toLp 2 (x₀, y))) y₀
    let Z : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
        (TauCeti.hessianOperator (φ ∘ (prodL2SumEquiv 1 1).symm) (prodL2SumEquiv 1 1 z₀))
    IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      UpperSemicontinuousOn u U ∧ UpperSemicontinuousOn v V ∧
      ¬ DifferentiableAt ℝ u 0 ∧ ¬ DifferentiableAt ℝ v 0 ∧
      x₀ ∈ U ∧ y₀ ∈ V ∧ ContDiffAt ℝ 2 φ z₀ ∧
      IsLocalMaxOn (fun z ↦ disjointSum u v z - φ z) (prodDomain U V) z₀ ∧
      0 < ε ∧
      ∃ (X : Matrix (Fin 1) (Fin 1) ℝ) (Y : Matrix (Fin 1) (Fin 1) ℝ),
        (ξ, X) ∈ TauCeti.PDE.ellipticSuperjetClosure U u x₀ ∧
        (η, Y) ∈ TauCeti.PDE.ellipticSuperjetClosure V v y₀ ∧
        -((ε⁻¹ + ‖Z‖) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) ≤
          Matrix.fromBlocks X 0 0 Y ∧
        Matrix.fromBlocks X 0 0 Y ≤ Z + ε • (Z ^ 2) := by
  have hU : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := isOpen_ball
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    Metric.mem_ball_self zero_lt_one
  refine ⟨hU, hU, ⟨0, h0⟩, ⟨0, h0⟩, witness_upperSemicontinuousOn, witness_upperSemicontinuousOn,
    witness_not_differentiableAt, witness_not_differentiableAt, h0, h0, witness_contDiffAt,
    witness_isLocalMaxOn, zero_lt_one,
    theoremOnSums_matrix hU hU witness_upperSemicontinuousOn witness_upperSemicontinuousOn
      h0 h0 witness_contDiffAt witness_isLocalMaxOn zero_lt_one⟩

/-- Non-degenerate joint non-vacuity witness for `theoremOnSums`: on the unit balls
`U = V = B(0, 1) ⊂ ℝ¹`, the non-differentiable upper semicontinuous functions `u(x) = -|x₀|` and
`v(y) = -|y₀|` with the coupled quadratic test function `φ(x, y) = x₀ y₀` at `(0, 0)` and `ε = 1`
jointly satisfy all hypotheses and the explicit operator-form conclusion of `theoremOnSums`. -/
theorem theoremOnSums_witness :
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let V : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -|x 0|
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ -|y 0|
    let φ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → ℝ :=
      fun z ↦ (WithLp.ofLp z).1 0 * (WithLp.ofLp z).2 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let y₀ : EuclideanSpace ℝ (Fin 1) := 0
    let z₀ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      WithLp.toLp 2 (x₀, y₀)
    let ε : ℝ := 1
    let ξ : EuclideanSpace ℝ (Fin 1) := ∇ (fun x ↦ φ (WithLp.toLp 2 (x, y₀))) x₀
    let η : EuclideanSpace ℝ (Fin 1) := ∇ (fun y ↦ φ (WithLp.toLp 2 (x₀, y))) y₀
    let Z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      TauCeti.hessianOperator φ z₀
    IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      UpperSemicontinuousOn u U ∧ UpperSemicontinuousOn v V ∧
      ¬ DifferentiableAt ℝ u 0 ∧ ¬ DifferentiableAt ℝ v 0 ∧
      x₀ ∈ U ∧ y₀ ∈ V ∧ ContDiffAt ℝ 2 φ z₀ ∧
      IsLocalMaxOn (fun z ↦ disjointSum u v z - φ z) (prodDomain U V) z₀ ∧
      0 < ε ∧
      ∃ (X : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
        (Y : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
        (ξ, X) ∈ TauCeti.PDE.closedUpperSemijet U u x₀ ∧
        (η, Y) ∈ TauCeti.PDE.closedUpperSemijet V v y₀ ∧
        (∀ (p₁ : EuclideanSpace ℝ (Fin 1)) (p₂ : EuclideanSpace ℝ (Fin 1)),
          let p := WithLp.toLp 2 (p₁, p₂);
          -(ε⁻¹ + ‖Z‖) * (‖p₁‖ ^ 2 + ‖p₂‖ ^ 2) ≤ ⟪X p₁, p₁⟫_ℝ + ⟪Y p₂, p₂⟫_ℝ ∧
          ⟪X p₁, p₁⟫_ℝ + ⟪Y p₂, p₂⟫_ℝ ≤ ⟪Z p, p⟫_ℝ + ε * ⟪Z p, Z p⟫_ℝ) ∧
        TauCeti.traceCLM ℝ _ X + TauCeti.traceCLM ℝ _ Y ≤
          TauCeti.traceCLM ℝ _ Z + ε * TauCeti.traceCLM ℝ _ (Z.comp Z) := by
  have hU : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := isOpen_ball
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    Metric.mem_ball_self zero_lt_one
  refine ⟨hU, hU, ⟨0, h0⟩, ⟨0, h0⟩, witness_upperSemicontinuousOn, witness_upperSemicontinuousOn,
    witness_not_differentiableAt, witness_not_differentiableAt, h0, h0, witness_contDiffAt,
    witness_isLocalMaxOn, zero_lt_one,
    theoremOnSums hU hU witness_upperSemicontinuousOn witness_upperSemicontinuousOn
      h0 h0 witness_contDiffAt witness_isLocalMaxOn zero_lt_one⟩

end Witnesses

end Papers.arxiv_2508_17106

end

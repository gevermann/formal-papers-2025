module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Meiqi
   Ma, "A Surrogate Value Function Formulation for Bilevel Optimization", arXiv:2510.16818 (v1),
   https://arxiv.org/abs/2510.16818v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Partial Gradients, Subdifferentials, and Bilevel Formulations

Partial gradients, Euclidean Bouligand and Clarke subdifferentials, `BilevelProgram` data,
lower-level value/multiplier/KKT operators, and single-level reformulations `(VP)`, `(KP)`,
`(CP)`, and `(SVF)` for "A Surrogate Value Function Formulation for Bilevel Optimization"
(Xu, Dai, Liu, and Ma, `arXiv:2510.16818v1`), formalized under standard Lean axioms.

## Main declarations

- Partial gradients and Euclidean subdifferentials:
  `grad₁`, `grad₂`, `grad₁_def`, `grad₂_def`, `inner_grad₁_eq_fderiv`, `inner_grad₂_eq_fderiv`,
  `fderiv_prod_eq_inner_grad`, `bouligandSubdiff`, `clarkeSubdiffVec`,
  `mem_bouligandSubdiff_iff_toDual_mem_bouligandJacobian`,
  `mem_clarkeSubdiffVec_iff_toDual_mem_clarkeJacobian`,
  `mem_clarkeSubdiffVec_iff_toDual_mem_clarkeSubdiff`, `clarkeSubdiffVec_eq_clarkeGradSubdiff`.
- Bilevel and single-level formulations:
  `BilevelProgram`, `BilevelProgram.IsSmooth`, `BilevelProgram.IsLowerSmooth`,
  `BilevelProgram.lowerLagrangian`, `BilevelProgram.kktMapY`, `BilevelProgram.kktJacXAdjoint`,
  `BilevelProgram.kktJacUAdjoint`, `BilevelProgram.lowerFeasibleSet`, `BilevelProgram.lowerSolSet`,
  `BilevelProgram.lowerValueEReal`, `BilevelProgram.lowerValue`,
  `BilevelProgram.lowerMultiplierSet`, `BilevelProgram.valueSubgradSet`,
  `BilevelProgram.bpFeasibleSet`, `BilevelProgram.vpFeasibleSet`, `BilevelProgram.kpFeasibleSet`,
  `BilevelProgram.cpFeasibleSet`, `BilevelProgram.svfFeasibleSet`, `BilevelProgram.svfSolSet`,
  `BilevelProgram.svfBaseFeasibleSet`, `BilevelProgram.lowerKKTSystemSet`.

## Source correspondence

Anchored to `SPALapproxVP-251019.tex`:
- Section 1: formulations `(BP)`,
  `(P_x)`, `(VP)`, `(KP)`, and `(SVF)`.
- Section 2.1: Bouligand/Clarke subdifferentials and lower-level multiplier
  and value-subgradient sets.
- Section 3 & 4: `\widetilde{\mathcal{F}}`,
  `\mathcal{F}(\bar x)`, `(CP)`, and `S_{SV}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2510_16818

/-! ### Partial Gradients and Euclidean Bouligand / Clarke Subdifferentials -/

section PartialGradients
variable {d l : ℕ}

/-- Partial Riesz gradient with respect to the first variable `x ∈ ℝ^d`. -/
noncomputable def grad₁ (φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun x' ↦ φ (x', y)) x
/-- Partial Riesz gradient with respect to the second variable `y ∈ ℝ^l`. -/
noncomputable def grad₂ (φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) : EuclideanSpace ℝ (Fin l) :=
  gradient (fun y' ↦ φ (x, y')) y
/-- Definitional unfolding of `grad₁`. -/
theorem grad₁_def (φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) :
    grad₁ φ x y = gradient (fun x' ↦ φ (x', y)) x := rfl
/-- Definitional unfolding of `grad₂`. -/
theorem grad₂_def (φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) :
    grad₂ φ x y = gradient (fun y' ↦ φ (x, y')) y := rfl
/-- Inner-product characterization of `grad₁` via the partial Fréchet derivative. -/
@[simp, grind =] theorem inner_grad₁_eq_fderiv
    (φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) → ℝ)
    (x dx : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) :
    ⟪grad₁ φ x y, dx⟫_ℝ = fderiv ℝ (fun x' ↦ φ (x', y)) x dx := by
  rw [grad₁_def, gradient, InnerProductSpace.toDual_symm_apply]
/-- Inner-product characterization of `grad₂` via the partial Fréchet derivative. -/
@[simp, grind =] theorem inner_grad₂_eq_fderiv
    (φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y dy : EuclideanSpace ℝ (Fin l)) :
    ⟪grad₂ φ x y, dy⟫_ℝ = fderiv ℝ (fun y' ↦ φ (x, y')) y dy := by
  rw [grad₂_def, gradient, InnerProductSpace.toDual_symm_apply]

/-- Partial gradient `grad₁` of a sum at a partially differentiable point. -/
theorem grad₁_add {φ ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    (hφ : DifferentiableAt ℝ (fun x' ↦ φ (x', y)) x)
    (hψ : DifferentiableAt ℝ (fun x' ↦ ψ (x', y)) x) :
    grad₁ (fun p ↦ φ p + ψ p) x y = grad₁ φ x y + grad₁ ψ x y :=
  ext_inner_right ℝ fun dx ↦ by
    rw [inner_grad₁_eq_fderiv, inner_add_left, inner_grad₁_eq_fderiv, inner_grad₁_eq_fderiv]
    rw [fderiv_fun_add hφ hψ, add_apply]
/-- Partial gradient `grad₁` of a difference at a partially differentiable point. -/
theorem grad₁_sub {φ ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    (hφ : DifferentiableAt ℝ (fun x' ↦ φ (x', y)) x)
    (hψ : DifferentiableAt ℝ (fun x' ↦ ψ (x', y)) x) :
    grad₁ (fun p ↦ φ p - ψ p) x y = grad₁ φ x y - grad₁ ψ x y :=
  ext_inner_right ℝ fun dx ↦ by
    rw [inner_grad₁_eq_fderiv, inner_sub_left, inner_grad₁_eq_fderiv, inner_grad₁_eq_fderiv]
    rw [fderiv_fun_sub hφ hψ, sub_apply]
/-- Partial gradient `grad₁` of a scalar multiple at a partially differentiable point. -/
theorem grad₁_smul {φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)} (c : ℝ)
    (hφ : DifferentiableAt ℝ (fun x' ↦ φ (x', y)) x) :
    grad₁ (fun p ↦ c * φ p) x y = c • grad₁ φ x y :=
  ext_inner_right ℝ fun dx ↦ by
    rw [inner_grad₁_eq_fderiv, real_inner_smul_left, inner_grad₁_eq_fderiv,
      (hφ.hasFDerivAt.const_mul c).fderiv, smul_apply, smul_eq_mul]
/-- Partial gradient `grad₂` of a sum at a partially differentiable point. -/
theorem grad₂_add {φ ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    (hφ : DifferentiableAt ℝ (fun y' ↦ φ (x, y')) y)
    (hψ : DifferentiableAt ℝ (fun y' ↦ ψ (x, y')) y) :
    grad₂ (fun p ↦ φ p + ψ p) x y = grad₂ φ x y + grad₂ ψ x y :=
  ext_inner_right ℝ fun dy ↦ by
    rw [inner_grad₂_eq_fderiv, inner_add_left, inner_grad₂_eq_fderiv, inner_grad₂_eq_fderiv]
    rw [fderiv_fun_add hφ hψ, add_apply]
/-- Partial gradient `grad₂` of a difference at a partially differentiable point. -/
theorem grad₂_sub {φ ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    (hφ : DifferentiableAt ℝ (fun y' ↦ φ (x, y')) y)
    (hψ : DifferentiableAt ℝ (fun y' ↦ ψ (x, y')) y) :
    grad₂ (fun p ↦ φ p - ψ p) x y = grad₂ φ x y - grad₂ ψ x y :=
  ext_inner_right ℝ fun dy ↦ by
    rw [inner_grad₂_eq_fderiv, inner_sub_left, inner_grad₂_eq_fderiv, inner_grad₂_eq_fderiv]
    rw [fderiv_fun_sub hφ hψ, sub_apply]
/-- Partial gradient `grad₂` of a scalar multiple at a partially differentiable point. -/
theorem grad₂_smul {φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)} (c : ℝ)
    (hφ : DifferentiableAt ℝ (fun y' ↦ φ (x, y')) y) :
    grad₂ (fun p ↦ c * φ p) x y = c • grad₂ φ x y :=
  ext_inner_right ℝ fun dy ↦ by
    rw [inner_grad₂_eq_fderiv, real_inner_smul_left, inner_grad₂_eq_fderiv,
      (hφ.hasFDerivAt.const_mul c).fderiv, smul_apply, smul_eq_mul]

/-- Partial gradient `grad₁` of a finite sum at a partially differentiable point. -/
theorem grad₁_sum {ι : Type*} (t : Finset ι)
    {φ : ι → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    (hφ : ∀ i ∈ t, DifferentiableAt ℝ (fun x' ↦ φ i (x', y)) x) :
    grad₁ (fun p ↦ ∑ i ∈ t, φ i p) x y = ∑ i ∈ t, grad₁ (φ i) x y := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ext_inner_right ℝ fun dx ↦ by simp
  | @insert a s ha ih =>
    have hs' : ∀ i ∈ s, DifferentiableAt ℝ (fun x' ↦ φ i (x', y)) x :=
      fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [grad₁_add (hφ a (Finset.mem_insert_self a s)) (DifferentiableAt.fun_sum hs'), ih hs']
/-- Partial gradient `grad₂` of a finite sum at a partially differentiable point. -/
theorem grad₂_sum {ι : Type*} (t : Finset ι)
    {φ : ι → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    (hφ : ∀ i ∈ t, DifferentiableAt ℝ (fun y' ↦ φ i (x, y')) y) :
    grad₂ (fun p ↦ ∑ i ∈ t, φ i p) x y = ∑ i ∈ t, grad₂ (φ i) x y := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ext_inner_right ℝ fun dy ↦ by simp
  | @insert a s ha ih =>
    have hs' : ∀ i ∈ s, DifferentiableAt ℝ (fun y' ↦ φ i (x, y')) y :=
      fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [grad₂_add (hφ a (Finset.mem_insert_self a s)) (DifferentiableAt.fun_sum hs'), ih hs']

/-- Joint differentiability at `(x, y)` implies partial differentiability in `x`. -/
theorem DifferentiableAt.fst_slice {φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    (hφ : DifferentiableAt ℝ φ (x, y)) : DifferentiableAt ℝ (fun x' ↦ φ (x', y)) x :=
  hφ.comp x (differentiableAt_id.prodMk (differentiableAt_const y))
/-- Joint differentiability at `(x, y)` implies partial differentiability in `y`. -/
theorem DifferentiableAt.snd_slice {φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    (hφ : DifferentiableAt ℝ φ (x, y)) : DifferentiableAt ℝ (fun y' ↦ φ (x, y')) y :=
  hφ.comp y ((differentiableAt_const x).prodMk differentiableAt_id)
/-- Decomposition of the joint Fréchet derivative into inner products with `grad₁` and `grad₂`. -/
theorem fderiv_prod_eq_inner_grad {φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    (hφ : DifferentiableAt ℝ φ (x, y)) (dx : EuclideanSpace ℝ (Fin d))
    (dy : EuclideanSpace ℝ (Fin l)) :
    fderiv ℝ φ (x, y) (dx, dy) = ⟪grad₁ φ x y, dx⟫_ℝ + ⟪grad₂ φ x y, dy⟫_ℝ := by
  have hx : HasFDerivAt (fun x' ↦ φ (x', y))
      ((fderiv ℝ φ (x, y)).comp (ContinuousLinearMap.inl ℝ _ _)) x :=
    hφ.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
  have hy : HasFDerivAt (fun y' ↦ φ (x, y'))
      ((fderiv ℝ φ (x, y)).comp (ContinuousLinearMap.inr ℝ _ _)) y :=
    hφ.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  rw [inner_grad₁_eq_fderiv, inner_grad₂_eq_fderiv, hx.fderiv, hy.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add]
  simp
end PartialGradients

section EuclideanSubdifferentials
variable {d : ℕ}

/-- Bouligand subdifferential `∂V(x)` of `V : ℝ^d → ℝ` as limits of Riesz gradients. -/
def bouligandSubdiff (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∃ u : ℕ → EuclideanSpace ℝ (Fin d), Tendsto u atTop (𝓝 x) ∧
    (∀ k, DifferentiableAt ℝ V (u k)) ∧ Tendsto (fun k ↦ gradient V (u k)) atTop (𝓝 v)}
/-- Definitional unfolding of `bouligandSubdiff`. -/
theorem bouligandSubdiff_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bouligandSubdiff V x = {v | ∃ u : ℕ → EuclideanSpace ℝ (Fin d), Tendsto u atTop (𝓝 x) ∧
      (∀ k, DifferentiableAt ℝ V (u k)) ∧ Tendsto (fun k ↦ gradient V (u k)) atTop (𝓝 v)} := rfl
/-- Membership characterization of `bouligandSubdiff`. -/
@[simp, grind =] theorem mem_bouligandSubdiff_iff {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x v : EuclideanSpace ℝ (Fin d)} :
    v ∈ bouligandSubdiff V x ↔ ∃ u : ℕ → EuclideanSpace ℝ (Fin d), Tendsto u atTop (𝓝 x) ∧
      (∀ k, DifferentiableAt ℝ V (u k)) ∧ Tendsto (fun k ↦ gradient V (u k)) atTop (𝓝 v) := Iff.rfl
/-- Clarke subdifferential `∂^c V(x) = co ∂V(x)` on `EuclideanSpace ℝ (Fin d)`. -/
def clarkeSubdiffVec (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (bouligandSubdiff V x)
/-- Definitional unfolding of `clarkeSubdiffVec`. -/
theorem clarkeSubdiffVec_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    clarkeSubdiffVec V x = convexHull ℝ (bouligandSubdiff V x) := rfl
/-- Membership characterization of `clarkeSubdiffVec`. -/
@[simp, grind =] theorem mem_clarkeSubdiffVec_iff {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x v : EuclideanSpace ℝ (Fin d)} :
    v ∈ clarkeSubdiffVec V x ↔ v ∈ convexHull ℝ (bouligandSubdiff V x) := Iff.rfl
/-- Convexity of `clarkeSubdiffVec V x`. -/
theorem convex_clarkeSubdiffVec (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Convex ℝ (clarkeSubdiffVec V x) := convex_convexHull ℝ _
/-- Inclusion `bouligandSubdiff V x ⊆ clarkeSubdiffVec V x`. -/
theorem bouligandSubdiff_subset_clarkeSubdiffVec (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : bouligandSubdiff V x ⊆ clarkeSubdiffVec V x :=
  subset_convexHull ℝ _

/-- Exact Riesz bridge between `bouligandSubdiff` and `VariationalAnalysis.bouligandJacobian`. -/
theorem mem_bouligandSubdiff_iff_toDual_mem_bouligandJacobian
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {x v : EuclideanSpace ℝ (Fin d)} :
    v ∈ bouligandSubdiff V x ↔ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v ∈
      VariationalAnalysis.bouligandJacobian V x := by
  let e := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
  simp only [mem_bouligandSubdiff_iff, VariationalAnalysis.mem_bouligandJacobian_iff]
  refine ⟨fun ⟨u, hux, hud, hug⟩ ↦
      ⟨u, hux, hud, ((e.continuous.tendsto v).comp hug).congr fun _ ↦ toDual_gradient⟩,
    fun ⟨u, hux, hud, huf⟩ ↦ ⟨u, hux, hud, ?_⟩⟩
  rw [← e.symm_apply_apply v]
  exact (e.symm.continuous.tendsto (e v)).comp huf
/-- Exact Riesz bridge between `clarkeSubdiffVec` and `VariationalAnalysis.clarkeJacobian`. -/
theorem mem_clarkeSubdiffVec_iff_toDual_mem_clarkeJacobian
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {x v : EuclideanSpace ℝ (Fin d)} :
    v ∈ clarkeSubdiffVec V x ↔ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v ∈
      VariationalAnalysis.clarkeJacobian V x := by
  let e := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
  have hb : bouligandSubdiff V x =
      e.symm.toLinearMap '' VariationalAnalysis.bouligandJacobian V x := by
    ext w
    simp only [mem_bouligandSubdiff_iff_toDual_mem_bouligandJacobian, mem_image,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    exact ⟨fun hw ↦ ⟨e w, hw, e.symm_apply_apply w⟩,
      fun ⟨ξ, hξ, hξw⟩ ↦ hξw ▸ (e.apply_symm_apply ξ).symm ▸ hξ⟩
  rw [clarkeSubdiffVec_def, VariationalAnalysis.clarkeJacobian_def, hb,
    ← e.symm.toLinearMap.image_convexHull]
  simp only [mem_image, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
  exact ⟨fun ⟨ξ, hξ, hξv⟩ ↦ hξv ▸ (e.apply_symm_apply ξ).symm ▸ hξ,
    fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩⟩
/-- Under local Lipschitz continuity, `clarkeSubdiffVec` bridges via `toDual` to
`VariationalAnalysis.clarkeSubdiff`. -/
theorem mem_clarkeSubdiffVec_iff_toDual_mem_clarkeSubdiff
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {x v : EuclideanSpace ℝ (Fin d)}
    (hV : VariationalAnalysis.IsLocallyLipschitzAt V x) :
    v ∈ clarkeSubdiffVec V x ↔ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v ∈
      VariationalAnalysis.clarkeSubdiff V x := by
  rw [mem_clarkeSubdiffVec_iff_toDual_mem_clarkeJacobian,
    VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hV]
/-- Under local Lipschitz continuity, `clarkeSubdiffVec V x` coincides with
`VariationalAnalysis.clarkeGradSubdiff V x`. -/
theorem clarkeSubdiffVec_eq_clarkeGradSubdiff
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hV : VariationalAnalysis.IsLocallyLipschitzAt V x) :
    clarkeSubdiffVec V x = VariationalAnalysis.clarkeGradSubdiff V x := by
  ext v; rw [mem_clarkeSubdiffVec_iff_toDual_mem_clarkeSubdiff hV,
    VariationalAnalysis.mem_clarkeGradSubdiff_iff]; rfl
/-- Strict Fréchet differentiability collapses `bouligandSubdiff V x` to a singleton. -/
theorem bouligandSubdiff_eq_singleton_of_hasStrictFDerivAt
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {x g : EuclideanSpace ℝ (Fin d)}
    (hV : HasStrictFDerivAt V (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) g) x) :
    bouligandSubdiff V x = {g} := by
  ext v
  rw [mem_bouligandSubdiff_iff_toDual_mem_bouligandJacobian, hV.bouligandJacobian_eq_singleton,
    mem_singleton_iff, mem_singleton_iff, (InnerProductSpace.toDual ℝ _).injective.eq_iff]
/-- Strict Fréchet differentiability collapses `clarkeSubdiffVec V x` to a singleton. -/
theorem clarkeSubdiffVec_eq_singleton_of_hasStrictFDerivAt
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {x g : EuclideanSpace ℝ (Fin d)}
    (hV : HasStrictFDerivAt V (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) g) x) :
    clarkeSubdiffVec V x = {g} := by
  rw [clarkeSubdiffVec_def, bouligandSubdiff_eq_singleton_of_hasStrictFDerivAt hV,
    convexHull_singleton]
/-- Continuous differentiability at `x` collapses `clarkeSubdiffVec V x` to `{gradient V x}`. -/
theorem clarkeSubdiffVec_eq_singleton_of_contDiffAt
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hV : ContDiffAt ℝ 1 V x) : clarkeSubdiffVec V x = {gradient V x} := by
  ext v; rw [mem_clarkeSubdiffVec_iff_toDual_mem_clarkeJacobian, hV.clarkeJacobian_eq_singleton,
    mem_singleton_iff, mem_singleton_iff, ← toDual_gradient,
    (InnerProductSpace.toDual ℝ _).injective.eq_iff]
end EuclideanSubdifferentials

/-! ### Bilevel Program Data and Formulations `(P_x)`, `(BP)`, `(VP)`, `(KP)`, `(CP)`, `(SVF)` -/

/-- Problem data `(F, f, g)` for a parameterized bilevel optimization problem on `ℝ^d × ℝ^l` with
`m` lower-level inequality constraints. -/
@[ext] structure BilevelProgram (d l m : ℕ) where
  /-- Upper-level objective `F : ℝ^d × ℝ^l → ℝ`. -/
  upperObj : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) → ℝ
  /-- Lower-level objective `f : ℝ^d × ℝ^l → ℝ`. -/
  lowerObj : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) → ℝ
  /-- Lower-level inequality constraint components `g_i : ℝ^d × ℝ^l → ℝ` (`g_i(x, y) ≤ 0`). -/
  lowerCon : Fin m → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) → ℝ

/-- Primal-reference-multiplier point `(x, y, u, s) ∈ ℝ^d × ℝ^l × ℝ^l × ℝ^m` for `(SVF)`. -/
abbrev SVFPoint (d l m : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ×
    EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)

namespace BilevelProgram
variable {d l m : ℕ}

/-- Standing smoothness of the lower-level data: `f`, `g_i`, `∇_2 f`, and `∇_2 g_i` are `C^1`. -/
def IsLowerSmooth (P : BilevelProgram d l m) : Prop :=
  ContDiff ℝ 1 P.lowerObj ∧ (∀ i, ContDiff ℝ 1 (P.lowerCon i)) ∧
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
      grad₂ P.lowerObj p.1 p.2) ∧
    (∀ i, ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
      grad₂ (P.lowerCon i) p.1 p.2))
/-- Standing smoothness of the full bilevel program: `F`, `f`, `g_i`, `∇_2 f`, and `∇_2 g_i` are
all continuously differentiable (`C^1`). -/
def IsSmooth (P : BilevelProgram d l m) : Prop := ContDiff ℝ 1 P.upperObj ∧ P.IsLowerSmooth
/-- Definitional unfolding of `IsLowerSmooth`. -/
theorem isLowerSmooth_def (P : BilevelProgram d l m) :
    P.IsLowerSmooth ↔ ContDiff ℝ 1 P.lowerObj ∧ (∀ i, ContDiff ℝ 1 (P.lowerCon i)) ∧
      ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
        grad₂ P.lowerObj p.1 p.2) ∧
      (∀ i, ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
        grad₂ (P.lowerCon i) p.1 p.2)) := Iff.rfl
/-- Definitional unfolding of `IsSmooth`. -/
theorem isSmooth_def (P : BilevelProgram d l m) :
    P.IsSmooth ↔ ContDiff ℝ 1 P.upperObj ∧ P.IsLowerSmooth := Iff.rfl
/-- `IsSmooth` implies `IsLowerSmooth`. -/
theorem IsSmooth.isLowerSmooth {P : BilevelProgram d l m} (h : P.IsSmooth) : P.IsLowerSmooth := h.2

/-- Partial gradient `∇_1 F(x, y)` of the upper-level objective with respect to `x`. -/
noncomputable def upperGradX (P : BilevelProgram d l m)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) : EuclideanSpace ℝ (Fin d) :=
  grad₁ P.upperObj x y
/-- Partial gradient `∇_2 F(x, y)` of the upper-level objective with respect to `y`. -/
noncomputable def upperGradY (P : BilevelProgram d l m)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) : EuclideanSpace ℝ (Fin l) :=
  grad₂ P.upperObj x y
/-- Partial gradient `∇_1 f(x, y)` of the lower-level objective with respect to `x`. -/
noncomputable def lowerGradX (P : BilevelProgram d l m)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) : EuclideanSpace ℝ (Fin d) :=
  grad₁ P.lowerObj x y
/-- Partial gradient `∇_2 f(x, y)` of the lower-level objective with respect to `y`. -/
noncomputable def lowerGradY (P : BilevelProgram d l m)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) : EuclideanSpace ℝ (Fin l) :=
  grad₂ P.lowerObj x y
/-- Partial gradient `∇_1 g_i(x, y)` of the `i`-th lower-level constraint with respect to `x`. -/
noncomputable def lowerConGradX (P : BilevelProgram d l m) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) : EuclideanSpace ℝ (Fin d) :=
  grad₁ (P.lowerCon i) x y
/-- Partial gradient `∇_2 g_i(x, y)` of the `i`-th lower-level constraint with respect to `y`. -/
noncomputable def lowerConGradY (P : BilevelProgram d l m) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) : EuclideanSpace ℝ (Fin l) :=
  grad₂ (P.lowerCon i) x y
/-- Definitional unfolding of `upperGradX`. -/
theorem upperGradX_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : P.upperGradX x y = grad₁ P.upperObj x y := rfl
/-- Definitional unfolding of `upperGradY`. -/
theorem upperGradY_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : P.upperGradY x y = grad₂ P.upperObj x y := rfl
/-- Definitional unfolding of `lowerGradX`. -/
theorem lowerGradX_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : P.lowerGradX x y = grad₁ P.lowerObj x y := rfl
/-- Definitional unfolding of `lowerGradY`. -/
theorem lowerGradY_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : P.lowerGradY x y = grad₂ P.lowerObj x y := rfl
/-- Definitional unfolding of `lowerConGradX`. -/
theorem lowerConGradX_def (P : BilevelProgram d l m) (i : Fin m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : P.lowerConGradX i x y = grad₁ (P.lowerCon i) x y := rfl
/-- Definitional unfolding of `lowerConGradY`. -/
theorem lowerConGradY_def (P : BilevelProgram d l m) (i : Fin m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : P.lowerConGradY i x y = grad₂ (P.lowerCon i) x y := rfl

/-- Lower-level Lagrangian `L(x, u, s) = f(x, u) + ∑ i, s_i g_i(x, u)`. -/
def lowerLagrangian (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.lowerObj (x, u) + ∑ i, s i * P.lowerCon i (x, u)
/-- Definitional unfolding of `lowerLagrangian`. -/
theorem lowerLagrangian_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) :
    P.lowerLagrangian x u s = P.lowerObj (x, u) + ∑ i, s i * P.lowerCon i (x, u) := rfl
/-- Lower-level KKT stationarity operator `∇_2 f(x, u) + ∑ i, s_i ∇_2 g_i(x, u)`. -/
noncomputable def kktMapY (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin l) :=
  P.lowerGradY x u + ∑ i, s i • P.lowerConGradY i x u
/-- Definitional unfolding of `kktMapY`. -/
theorem kktMapY_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) :
    P.kktMapY x u s = P.lowerGradY x u + ∑ i, s i • P.lowerConGradY i x u := rfl
/-- Under partial differentiability in `u`, `grad₂` of `lowerLagrangian` equals `kktMapY`. -/
theorem grad₂_lowerLagrangian (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ (fun u' ↦ P.lowerObj (x, u')) u)
    (hg : ∀ i, DifferentiableAt ℝ (fun u' ↦ P.lowerCon i (x, u')) u) :
    grad₂ (fun p ↦ P.lowerLagrangian p.1 p.2 s) x u = P.kktMapY x u s := by
  have hgs : ∀ i ∈ Finset.univ, DifferentiableAt ℝ (fun u' ↦ s i * P.lowerCon i (x, u')) u :=
    fun i _ ↦ (hg i).const_mul (s i)
  rw [kktMapY_def, lowerGradY_def]
  change grad₂ (fun p ↦ P.lowerObj p + ∑ i, s i * P.lowerCon i p) x u = _
  rw [grad₂_add hf (DifferentiableAt.fun_sum hgs), grad₂_sum Finset.univ hgs]
  exact congrArg (grad₂ P.lowerObj x u + ·) (Finset.sum_congr rfl fun i _ ↦ grad₂_smul (s i) (hg i))
/-- Under `IsLowerSmooth`, `(x, u, s) ↦ P.kktMapY x u s` is `C^1`. -/
theorem IsLowerSmooth.contDiff_kktMapY {P : BilevelProgram d l m} (hP : P.IsLowerSmooth) :
    ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ×
      EuclideanSpace ℝ (Fin m) ↦ P.kktMapY q.1 q.2.1 q.2.2) := by
  have hproj : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ×
      EuclideanSpace ℝ (Fin m) ↦ (q.1, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  refine (hP.2.2.1.comp hproj).add (ContDiff.sum fun i _ ↦ ?_)
  have hs : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ×
      EuclideanSpace ℝ (Fin m) ↦ q.2.2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).contDiff.comp (contDiff_snd.comp contDiff_snd)
  exact hs.smul ((hP.2.2.2 i).comp hproj)

/-- Adjoint `[∇²_{21} f + ∑ i, s_i ∇²_{21} g_i](x, u)^T μ_φ` with respect to `x`. -/
noncomputable def kktJacXAdjoint (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m))
    (μPhi : EuclideanSpace ℝ (Fin l)) : EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.kktMapY x' u s) x) μPhi
/-- Adjoint `[∇²_{22} f + ∑ i, s_i ∇²_{22} g_i](x, u)^T μ_φ` with respect to `u`. -/
noncomputable def kktJacUAdjoint (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m))
    (μPhi : EuclideanSpace ℝ (Fin l)) : EuclideanSpace ℝ (Fin l) :=
  ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.kktMapY x u' s) u) μPhi
/-- Definitional unfolding of `kktJacXAdjoint`. -/
theorem kktJacXAdjoint_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m))
    (μPhi : EuclideanSpace ℝ (Fin l)) : P.kktJacXAdjoint x u s μPhi =
    ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.kktMapY x' u s) x) μPhi := rfl
/-- Definitional unfolding of `kktJacUAdjoint`. -/
theorem kktJacUAdjoint_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m))
    (μPhi : EuclideanSpace ℝ (Fin l)) : P.kktJacUAdjoint x u s μPhi =
    ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.kktMapY x u' s) u) μPhi := rfl
/-- Inner-product characterization of `kktJacXAdjoint`. -/
@[simp, grind =] theorem inner_kktJacXAdjoint_left (P : BilevelProgram d l m)
    (x dx : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (μPhi : EuclideanSpace ℝ (Fin l)) :
    ⟪P.kktJacXAdjoint x u s μPhi, dx⟫_ℝ =
      ⟪μPhi, fderiv ℝ (fun x' ↦ P.kktMapY x' u s) x dx⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _
/-- Inner-product characterization of `kktJacUAdjoint`. -/
@[simp, grind =] theorem inner_kktJacUAdjoint_left (P : BilevelProgram d l m)
    (x : EuclideanSpace ℝ (Fin d)) (u du : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (μPhi : EuclideanSpace ℝ (Fin l)) :
    ⟪P.kktJacUAdjoint x u s μPhi, du⟫_ℝ =
      ⟪μPhi, fderiv ℝ (fun u' ↦ P.kktMapY x u' s) u du⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

/-- Lower-level feasibility `g_i(x, y) ≤ 0` for all `i`. -/
def IsLowerFeasible (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : Prop := ∀ i, P.lowerCon i (x, y) ≤ 0
/-- Definitional unfolding of `IsLowerFeasible`. -/
theorem isLowerFeasible_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : P.IsLowerFeasible x y ↔ ∀ i, P.lowerCon i (x, y) ≤ 0 := Iff.rfl
/-- Lower-level feasible region `Y(x) = {y ∈ ℝ^l : g(x, y) ≤ 0}`. -/
def lowerFeasibleSet (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin l)) := {y | P.IsLowerFeasible x y}
/-- Definitional unfolding of `lowerFeasibleSet`. -/
theorem lowerFeasibleSet_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d)) :
    P.lowerFeasibleSet x = {y | P.IsLowerFeasible x y} := rfl
/-- Membership in `lowerFeasibleSet`. -/
@[simp, grind =] theorem mem_lowerFeasibleSet_iff (P : BilevelProgram d l m)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) :
    y ∈ P.lowerFeasibleSet x ↔ P.IsLowerFeasible x y := Iff.rfl
/-- Lower-level optimal solution set `S(x) = argmin_{y ∈ Y(x)} f(x, y)`. -/
def lowerSolSet (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin l)) :=
  {y | P.IsLowerFeasible x y ∧
    ∀ y', P.IsLowerFeasible x y' → P.lowerObj (x, y) ≤ P.lowerObj (x, y')}
/-- Definitional unfolding of `lowerSolSet`. -/
theorem lowerSolSet_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d)) :
    P.lowerSolSet x = {y | P.IsLowerFeasible x y ∧
      ∀ y', P.IsLowerFeasible x y' → P.lowerObj (x, y) ≤ P.lowerObj (x, y')} := rfl
/-- Membership in `lowerSolSet`. -/
@[simp, grind =] theorem mem_lowerSolSet_iff (P : BilevelProgram d l m)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) :
    y ∈ P.lowerSolSet x ↔ P.IsLowerFeasible x y ∧
      ∀ y', P.IsLowerFeasible x y' → P.lowerObj (x, y) ≤ P.lowerObj (x, y') := Iff.rfl

/-- Extended-real lower-level value function `inf_{y ∈ Y(x)} (f(x, y) : EReal)`. -/
noncomputable def lowerValueEReal (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d)) :
    EReal := sInf ((fun y ↦ (P.lowerObj (x, y) : EReal)) '' P.lowerFeasibleSet x)
/-- Real-valued lower-level value function `V(x) = inf_{y ∈ Y(x)} f(x, y)`. -/
noncomputable def lowerValue (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun y ↦ P.lowerObj (x, y)) '' P.lowerFeasibleSet x)
/-- Definitional unfolding of `lowerValueEReal`. -/
theorem lowerValueEReal_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d)) :
    P.lowerValueEReal x = sInf ((fun y ↦ (P.lowerObj (x, y) : EReal)) '' P.lowerFeasibleSet x) :=
  rfl
/-- Definitional unfolding of `lowerValue`. -/
theorem lowerValue_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d)) :
    P.lowerValue x = sInf ((fun y ↦ P.lowerObj (x, y)) '' P.lowerFeasibleSet x) := rfl

/-- Coercion bridge `(V(x) : EReal) = lowerValueEReal P x` when `Y(x)` is nonempty and `f(x, ·)`
is bounded below on `Y(x)`. -/
theorem coe_lowerValue_eq_lowerValueEReal {P : BilevelProgram d l m}
    {x : EuclideanSpace ℝ (Fin d)} (hne : (P.lowerFeasibleSet x).Nonempty)
    (hbdd : BddBelow ((fun y' ↦ P.lowerObj (x, y')) '' P.lowerFeasibleSet x)) :
    (P.lowerValue x : EReal) = P.lowerValueEReal x := by
  rw [lowerValue_def, lowerValueEReal_def]
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩; exact EReal.coe_le_coe_iff.2 (csInf_le hbdd ⟨y, hy, rfl⟩)
  · obtain ⟨y₀, hy₀⟩ := hne; obtain ⟨b, hb⟩ := hbdd
    set z := sInf ((fun y ↦ (P.lowerObj (x, y) : EReal)) '' P.lowerFeasibleSet x)
    have hzb : (b : EReal) ≤ z := le_sInf fun _ ⟨y, hy, h⟩ ↦
      h ▸ EReal.coe_le_coe_iff.2 (hb ⟨y, hy, rfl⟩)
    have hz_bot : z ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe b).trans_le hzb)
    have hz_top : z ≠ ⊤ :=
      ne_of_lt ((sInf_le (s := (fun y ↦ (P.lowerObj (x, y) : EReal)) '' P.lowerFeasibleSet x)
        ⟨y₀, hy₀, rfl⟩).trans_lt (EReal.coe_lt_top _))
    rw [← EReal.coe_toReal hz_top hz_bot, EReal.coe_le_coe_iff]
    refine le_csInf ⟨P.lowerObj (x, y₀), y₀, hy₀, rfl⟩ fun _ ⟨y, hy, h⟩ ↦ ?_
    exact h ▸ EReal.coe_le_coe_iff.1 ((EReal.coe_toReal hz_top hz_bot).trans_le
      (sInf_le ⟨y, hy, rfl⟩))
/-- Attainment of `lowerValue` and `lowerValueEReal` at any lower-level solution `y ∈ S(x)`. -/
theorem lowerValue_eq_of_mem_lowerSolSet {P : BilevelProgram d l m}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)} (hy : y ∈ P.lowerSolSet x) :
    BddBelow ((fun y' ↦ P.lowerObj (x, y')) '' P.lowerFeasibleSet x) ∧
      P.lowerValue x = P.lowerObj (x, y) ∧ (P.lowerValue x : EReal) = P.lowerValueEReal x := by
  have hbdd : BddBelow ((fun y' ↦ P.lowerObj (x, y')) '' P.lowerFeasibleSet x) :=
    ⟨P.lowerObj (x, y), fun _ ⟨y', hy', h⟩ ↦ h ▸ hy.2 y' hy'⟩
  have hval : P.lowerValue x = P.lowerObj (x, y) := le_antisymm
    (csInf_le hbdd ⟨y, hy.1, rfl⟩)
    (le_csInf ⟨P.lowerObj (x, y), y, hy.1, rfl⟩ fun _ ⟨y', hy', h⟩ ↦ h ▸ hy.2 y' hy')
  exact ⟨hbdd, hval, coe_lowerValue_eq_lowerValueEReal ⟨y, hy.1⟩ hbdd⟩
/-- Extended-real value-function characterization of `lowerSolSet` without boundedness guards. -/
theorem mem_lowerSolSet_iff_lowerValueEReal (P : BilevelProgram d l m)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) :
    y ∈ P.lowerSolSet x ↔
      P.IsLowerFeasible x y ∧ (P.lowerObj (x, y) : EReal) ≤ P.lowerValueEReal x := by
  rw [mem_lowerSolSet_iff, lowerValueEReal_def]
  refine ⟨fun ⟨hy, hmin⟩ ↦ ⟨hy, le_sInf fun _ ⟨y', hy', h⟩ ↦
      h ▸ EReal.coe_le_coe_iff.2 (hmin y' hy')⟩,
    fun ⟨hy, hle⟩ ↦ ⟨hy, fun y' hy' ↦ EReal.coe_le_coe_iff.1 (hle.trans (sInf_le ⟨y', hy', rfl⟩))⟩⟩
/-- Real value-function characterization of `lowerSolSet` under `BddBelow`. -/
theorem mem_lowerSolSet_iff_lowerValue_of_bddBelow {P : BilevelProgram d l m}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    (hbdd : BddBelow ((fun y' ↦ P.lowerObj (x, y')) '' P.lowerFeasibleSet x)) :
    y ∈ P.lowerSolSet x ↔ P.IsLowerFeasible x y ∧ P.lowerObj (x, y) ≤ P.lowerValue x := by
  rw [mem_lowerSolSet_iff_lowerValueEReal]
  refine ⟨fun ⟨hy, hle⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hle⟩ ↦ ⟨hy, ?_⟩⟩
  · rwa [← coe_lowerValue_eq_lowerValueEReal ⟨y, hy⟩ hbdd, EReal.coe_le_coe_iff] at hle
  · rwa [← coe_lowerValue_eq_lowerValueEReal ⟨y, hy⟩ hbdd, EReal.coe_le_coe_iff]

/-- Lower-level KKT multiplier set `M(x, y)`. -/
def lowerMultiplierSet (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {s | P.kktMapY x y s = 0 ∧ (∀ i, 0 ≤ s i) ∧ ∑ i, P.lowerCon i (x, y) * s i = 0}
/-- Definitional unfolding of `lowerMultiplierSet`. -/
theorem lowerMultiplierSet_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : P.lowerMultiplierSet x y =
    {s | P.kktMapY x y s = 0 ∧ (∀ i, 0 ≤ s i) ∧ ∑ i, P.lowerCon i (x, y) * s i = 0} := rfl
/-- Membership in `lowerMultiplierSet`. -/
@[simp, grind =] theorem mem_lowerMultiplierSet_iff (P : BilevelProgram d l m)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) :
    s ∈ P.lowerMultiplierSet x y ↔
      P.kktMapY x y s = 0 ∧ (∀ i, 0 ≤ s i) ∧ ∑ i, P.lowerCon i (x, y) * s i = 0 := Iff.rfl
/-- Lower-level KKT primal-dual pair `(u, s)` for `(P_x)`. -/
def IsLowerKKTPair (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) : Prop :=
  P.IsLowerFeasible x u ∧ s ∈ P.lowerMultiplierSet x u
/-- Definitional unfolding of `IsLowerKKTPair`. -/
theorem isLowerKKTPair_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) :
    P.IsLowerKKTPair x u s ↔ P.IsLowerFeasible x u ∧ s ∈ P.lowerMultiplierSet x u := Iff.rfl
/-- Componentwise complementarity characterization of `IsLowerKKTPair`. -/
theorem isLowerKKTPair_iff (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) :
    P.IsLowerKKTPair x u s ↔ P.IsLowerFeasible x u ∧ P.kktMapY x u s = 0 ∧
      (∀ i, 0 ≤ s i) ∧ ∀ i, s i * P.lowerCon i (x, u) = 0 := by
  rw [isLowerKKTPair_def, mem_lowerMultiplierSet_iff]
  refine ⟨fun ⟨hfea, hkkt, hs, hsum⟩ ↦ ⟨hfea, hkkt, hs, fun i ↦ ?_⟩,
    fun ⟨hfea, hkkt, hs, hcomp⟩ ↦ ⟨hfea, hkkt, hs,
      Finset.sum_eq_zero fun i _ ↦ by rw [mul_comm, hcomp i]⟩⟩
  have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ -(P.lowerCon j (x, u) * s j) := fun j _ ↦
    neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (hfea j) (hs j))
  have h0 : ∑ j, -(P.lowerCon j (x, u) * s j) = 0 := by rw [Finset.sum_neg_distrib, hsum, neg_zero]
  have hi := neg_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 h0 i (Finset.mem_univ i))
  rwa [mul_comm] at hi

/-- Parametric Lagrangian x-gradient set
`W_y(x) = {∇_1 f(x, y) + ∑ s_i ∇_1 g_i(x, y) : s ∈ M(x, y)}`. -/
def valueSubgradSet (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∃ s ∈ P.lowerMultiplierSet x y, v = P.lowerGradX x y + ∑ i, s i • P.lowerConGradX i x y}
/-- Definitional unfolding of `valueSubgradSet`. -/
theorem valueSubgradSet_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : P.valueSubgradSet x y = {v | ∃ s ∈ P.lowerMultiplierSet x y,
    v = P.lowerGradX x y + ∑ i, s i • P.lowerConGradX i x y} := rfl
/-- Membership in `valueSubgradSet`. -/
@[simp, grind =] theorem mem_valueSubgradSet_iff (P : BilevelProgram d l m)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ P.valueSubgradSet x y ↔ ∃ s ∈ P.lowerMultiplierSet x y,
      v = P.lowerGradX x y + ∑ i, s i • P.lowerConGradX i x y := Iff.rfl
/-- Convexity of the lower-level multiplier set `M(x, y)`. -/
theorem convex_lowerMultiplierSet (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : Convex ℝ (P.lowerMultiplierSet x y) := by
  rintro s₁ ⟨hk₁, hn₁, hc₁⟩ s₂ ⟨hk₂, hn₂, hc₂⟩ a b ha hb hab
  refine ⟨?_, fun i ↦ add_nonneg (mul_nonneg ha (hn₁ i)) (mul_nonneg hb (hn₂ i)), ?_⟩
  · have hlin : P.kktMapY x y (a • s₁ + b • s₂) = a • P.kktMapY x y s₁ + b • P.kktMapY x y s₂ := by
      simp only [kktMapY_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum]
      calc P.lowerGradY x y + (a • ∑ i, s₁ i • P.lowerConGradY i x y +
            b • ∑ i, s₂ i • P.lowerConGradY i x y)
          = (a + b) • P.lowerGradY x y + (a • ∑ i, s₁ i • P.lowerConGradY i x y +
            b • ∑ i, s₂ i • P.lowerConGradY i x y) := by rw [hab, one_smul]
        _ = a • (P.lowerGradY x y + ∑ i, s₁ i • P.lowerConGradY i x y) +
            b • (P.lowerGradY x y + ∑ i, s₂ i • P.lowerConGradY i x y) := by
          rw [add_smul, smul_add, smul_add]; abel
    rw [hlin, hk₁, hk₂, smul_zero, smul_zero, add_zero]
  · have hsum : (∑ i, P.lowerCon i (x, y) * (a • s₁ + b • s₂) i) =
        a * (∑ i, P.lowerCon i (x, y) * s₁ i) + b * (∑ i, P.lowerCon i (x, y) * s₂ i) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, hc₁, hc₂, mul_zero, mul_zero, add_zero]
/-- Convexity of the parametric Lagrangian gradient set `W_y(x)`. -/
theorem convex_valueSubgradSet (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : Convex ℝ (P.valueSubgradSet x y) := by
  rintro v₁ ⟨s₁, hs₁, rfl⟩ v₂ ⟨s₂, hs₂, rfl⟩ a b ha hb hab
  refine ⟨a • s₁ + b • s₂, P.convex_lowerMultiplierSet x y hs₁ hs₂ ha hb hab, ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, ← Finset.smul_sum]
  calc a • (P.lowerGradX x y + ∑ i, s₁ i • P.lowerConGradX i x y) +
        b • (P.lowerGradX x y + ∑ i, s₂ i • P.lowerConGradX i x y)
      = (a + b) • P.lowerGradX x y + (a • ∑ i, s₁ i • P.lowerConGradX i x y +
        b • ∑ i, s₂ i • P.lowerConGradX i x y) := by rw [add_smul, smul_add, smul_add]; abel
    _ = P.lowerGradX x y + (a • ∑ i, s₁ i • P.lowerConGradX i x y +
        b • ∑ i, s₂ i • P.lowerConGradX i x y) := by rw [hab, one_smul]
/-- Since `W_y(x)` is convex, `convexHull ℝ (P.valueSubgradSet x y) = P.valueSubgradSet x y`. -/
@[simp, grind =] theorem convexHull_valueSubgradSet (P : BilevelProgram d l m)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) :
    convexHull ℝ (P.valueSubgradSet x y) = P.valueSubgradSet x y :=
  (P.convex_valueSubgradSet x y).convexHull_eq

/-- Feasible region `\mathcal{F} = {(x, y) : y ∈ S(x)}` of `(BP)`. -/
def bpFeasibleSet (P : BilevelProgram d l m) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) := {p | p.2 ∈ P.lowerSolSet p.1}
/-- Definitional unfolding of `bpFeasibleSet`. -/
theorem bpFeasibleSet_def (P : BilevelProgram d l m) :
    P.bpFeasibleSet = {p | p.2 ∈ P.lowerSolSet p.1} := rfl
/-- Membership in `bpFeasibleSet`. -/
@[simp, grind =] theorem mem_bpFeasibleSet_iff (P : BilevelProgram d l m)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) :
    p ∈ P.bpFeasibleSet ↔ p.2 ∈ P.lowerSolSet p.1 := Iff.rfl
/-- Global optimal solution `(x̄, ȳ)` of `(BP)`. -/
def IsBPGlobalSol (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar : EuclideanSpace ℝ (Fin l)) : Prop :=
  (xBar, yBar) ∈ P.bpFeasibleSet ∧ ∀ p ∈ P.bpFeasibleSet, P.upperObj (xBar, yBar) ≤ P.upperObj p
/-- Local optimal solution `(x̄, ȳ)` of `(BP)`. -/
def IsBPLocalSol (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar : EuclideanSpace ℝ (Fin l)) : Prop :=
  (xBar, yBar) ∈ P.bpFeasibleSet ∧ IsLocalMinOn P.upperObj P.bpFeasibleSet (xBar, yBar)
/-- Definitional unfolding of `IsBPGlobalSol`. -/
theorem isBPGlobalSol_def (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar : EuclideanSpace ℝ (Fin l)) : P.IsBPGlobalSol xBar yBar ↔
    (xBar, yBar) ∈ P.bpFeasibleSet ∧
      ∀ p ∈ P.bpFeasibleSet, P.upperObj (xBar, yBar) ≤ P.upperObj p := Iff.rfl
/-- Definitional unfolding of `IsBPLocalSol`. -/
theorem isBPLocalSol_def (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar : EuclideanSpace ℝ (Fin l)) : P.IsBPLocalSol xBar yBar ↔
    (xBar, yBar) ∈ P.bpFeasibleSet ∧ IsLocalMinOn P.upperObj P.bpFeasibleSet (xBar, yBar) := Iff.rfl

/-- Feasibility of `(x, y)` for `(VP)` via `lowerValueEReal`. -/
def IsVPFeasible (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : Prop :=
  P.IsLowerFeasible x y ∧ (P.lowerObj (x, y) : EReal) ≤ P.lowerValueEReal x
/-- Definitional unfolding of `IsVPFeasible`. -/
theorem isVPFeasible_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : P.IsVPFeasible x y ↔
    P.IsLowerFeasible x y ∧ (P.lowerObj (x, y) : EReal) ≤ P.lowerValueEReal x := Iff.rfl
/-- Unconditional equivalence between `(VP)` feasibility and `y ∈ S(x)`. -/
theorem isVPFeasible_iff_mem_lowerSolSet (P : BilevelProgram d l m)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) :
    P.IsVPFeasible x y ↔ y ∈ P.lowerSolSet x := (P.mem_lowerSolSet_iff_lowerValueEReal x y).symm
/-- Guarded real-valued characterization `f(x, y) - V(x) ≤ 0 ∧ g(x, y) ≤ 0` of `IsVPFeasible`. -/
theorem isVPFeasible_iff_sub_lowerValue_nonpos {P : BilevelProgram d l m}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    (hbdd : BddBelow ((fun y' ↦ P.lowerObj (x, y')) '' P.lowerFeasibleSet x)) :
    P.IsVPFeasible x y ↔ P.lowerObj (x, y) - P.lowerValue x ≤ 0 ∧ P.IsLowerFeasible x y := by
  rw [isVPFeasible_iff_mem_lowerSolSet, mem_lowerSolSet_iff_lowerValue_of_bddBelow hbdd,
    sub_nonpos, and_comm]
/-- Feasible set of `(VP)`. -/
def vpFeasibleSet (P : BilevelProgram d l m) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) := {p | P.IsVPFeasible p.1 p.2}
/-- Definitional unfolding of `vpFeasibleSet`. -/
theorem vpFeasibleSet_def (P : BilevelProgram d l m) :
    P.vpFeasibleSet = {p | P.IsVPFeasible p.1 p.2} := rfl
/-- Membership in `vpFeasibleSet`. -/
@[simp, grind =] theorem mem_vpFeasibleSet_iff (P : BilevelProgram d l m)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) :
    p ∈ P.vpFeasibleSet ↔ P.IsVPFeasible p.1 p.2 := Iff.rfl
/-- Exact equality of the `(VP)` and `(BP)` feasible sets. -/
theorem vpFeasibleSet_eq_bpFeasibleSet (P : BilevelProgram d l m) :
    P.vpFeasibleSet = P.bpFeasibleSet := by ext p; exact P.isVPFeasible_iff_mem_lowerSolSet p.1 p.2
/-- Global optimal solution `(x̄, ȳ)` of `(VP)`. -/
def IsVPGlobalSol (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar : EuclideanSpace ℝ (Fin l)) : Prop :=
  (xBar, yBar) ∈ P.vpFeasibleSet ∧ ∀ p ∈ P.vpFeasibleSet, P.upperObj (xBar, yBar) ≤ P.upperObj p
/-- Local optimal solution `(x̄, ȳ)` of `(VP)`. -/
def IsVPLocalSol (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar : EuclideanSpace ℝ (Fin l)) : Prop :=
  (xBar, yBar) ∈ P.vpFeasibleSet ∧ IsLocalMinOn P.upperObj P.vpFeasibleSet (xBar, yBar)
/-- Definitional unfolding of `IsVPGlobalSol`. -/
theorem isVPGlobalSol_def (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar : EuclideanSpace ℝ (Fin l)) : P.IsVPGlobalSol xBar yBar ↔
    (xBar, yBar) ∈ P.vpFeasibleSet ∧
      ∀ p ∈ P.vpFeasibleSet, P.upperObj (xBar, yBar) ≤ P.upperObj p := Iff.rfl
/-- Definitional unfolding of `IsVPLocalSol`. -/
theorem isVPLocalSol_def (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar : EuclideanSpace ℝ (Fin l)) : P.IsVPLocalSol xBar yBar ↔
    (xBar, yBar) ∈ P.vpFeasibleSet ∧ IsLocalMinOn P.upperObj P.vpFeasibleSet (xBar, yBar) := Iff.rfl

/-- Feasibility of `(x, y, s)` for `(KP)`. -/
def IsKPFeasible (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) : Prop :=
  P.kktMapY x y s = 0 ∧ ∀ i, 0 ≤ s i ∧ P.lowerCon i (x, y) ≤ 0 ∧ s i * P.lowerCon i (x, y) = 0
/-- Definitional unfolding of `IsKPFeasible`. -/
theorem isKPFeasible_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) :
    P.IsKPFeasible x y s ↔ P.kktMapY x y s = 0 ∧
      ∀ i, 0 ≤ s i ∧ P.lowerCon i (x, y) ≤ 0 ∧ s i * P.lowerCon i (x, y) = 0 := Iff.rfl
/-- Equivalence between `IsKPFeasible` and `IsLowerKKTPair`. -/
theorem isKPFeasible_iff_isLowerKKTPair (P : BilevelProgram d l m)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) :
    P.IsKPFeasible x y s ↔ P.IsLowerKKTPair x y s := by
  rw [isKPFeasible_def, isLowerKKTPair_iff, isLowerFeasible_def]
  exact ⟨fun ⟨hk, hc⟩ ↦ ⟨fun i ↦ (hc i).2.1, hk, fun i ↦ (hc i).1, fun i ↦ (hc i).2.2⟩,
    fun ⟨hf, hk, hs, hc⟩ ↦ ⟨hk, fun i ↦ ⟨hs i, hf i, hc i⟩⟩⟩
/-- Feasible set of `(KP)`. -/
def kpFeasibleSet (P : BilevelProgram d l m) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :=
  {q | P.IsKPFeasible q.1 q.2.1 q.2.2}
/-- Definitional unfolding of `kpFeasibleSet`. -/
theorem kpFeasibleSet_def (P : BilevelProgram d l m) :
    P.kpFeasibleSet = {q | P.IsKPFeasible q.1 q.2.1 q.2.2} := rfl
/-- Membership in `kpFeasibleSet`. -/
@[simp, grind =] theorem mem_kpFeasibleSet_iff (P : BilevelProgram d l m)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :
    q ∈ P.kpFeasibleSet ↔ P.IsKPFeasible q.1 q.2.1 q.2.2 := Iff.rfl

/-- Feasibility of `(x, y, s)` for the combined program `(CP)`. -/
def IsCPFeasible (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) : Prop :=
  P.IsVPFeasible x y ∧ P.IsKPFeasible x y s
/-- Definitional unfolding of `IsCPFeasible`. -/
theorem isCPFeasible_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) :
    P.IsCPFeasible x y s ↔ P.IsVPFeasible x y ∧ P.IsKPFeasible x y s := Iff.rfl
/-- Feasible set of `(CP)`. -/
def cpFeasibleSet (P : BilevelProgram d l m) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :=
  {q | P.IsCPFeasible q.1 q.2.1 q.2.2}
/-- Definitional unfolding of `cpFeasibleSet`. -/
theorem cpFeasibleSet_def (P : BilevelProgram d l m) :
    P.cpFeasibleSet = {q | P.IsCPFeasible q.1 q.2.1 q.2.2} := rfl
/-- Membership in `cpFeasibleSet`. -/
@[simp, grind =] theorem mem_cpFeasibleSet_iff (P : BilevelProgram d l m)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :
    q ∈ P.cpFeasibleSet ↔ P.IsCPFeasible q.1 q.2.1 q.2.2 := Iff.rfl

/-- Feasibility of `(x, y, u, s)` for `(SVF)`. -/
def IsSVFFeasible (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) : Prop :=
  P.lowerObj (x, y) - P.lowerObj (x, u) ≤ 0 ∧ P.kktMapY x u s = 0 ∧
    (∀ i, 0 ≤ s i ∧ P.lowerCon i (x, u) ≤ 0 ∧ s i * P.lowerCon i (x, u) = 0) ∧
    P.IsLowerFeasible x y
/-- Definitional unfolding of `IsSVFFeasible`. -/
theorem isSVFFeasible_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) :
    P.IsSVFFeasible x y u s ↔ P.lowerObj (x, y) - P.lowerObj (x, u) ≤ 0 ∧ P.kktMapY x u s = 0 ∧
      (∀ i, 0 ≤ s i ∧ P.lowerCon i (x, u) ≤ 0 ∧ s i * P.lowerCon i (x, u) = 0) ∧
      P.IsLowerFeasible x y := Iff.rfl
/-- Characterization of `IsSVFFeasible` via `IsLowerKKTPair x u s`. -/
theorem isSVFFeasible_iff_isLowerKKTPair (P : BilevelProgram d l m)
    (x : EuclideanSpace ℝ (Fin d)) (y u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) : P.IsSVFFeasible x y u s ↔
    P.lowerObj (x, y) ≤ P.lowerObj (x, u) ∧ P.IsLowerKKTPair x u s ∧ P.IsLowerFeasible x y := by
  rw [isSVFFeasible_def, sub_nonpos, ← isKPFeasible_iff_isLowerKKTPair, isKPFeasible_def]; tauto
/-- Feasible region `\mathcal{F}_S` of `(SVF)`. -/
def svfFeasibleSet (P : BilevelProgram d l m) : Set (SVFPoint d l m) :=
  {q | P.IsSVFFeasible q.1 q.2.1 q.2.2.1 q.2.2.2}
/-- Definitional unfolding of `svfFeasibleSet`. -/
theorem svfFeasibleSet_def (P : BilevelProgram d l m) :
    P.svfFeasibleSet = {q | P.IsSVFFeasible q.1 q.2.1 q.2.2.1 q.2.2.2} := rfl
/-- Membership in `svfFeasibleSet`. -/
@[simp, grind =] theorem mem_svfFeasibleSet_iff (P : BilevelProgram d l m)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ×
      EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :
    q ∈ P.svfFeasibleSet ↔ P.IsSVFFeasible q.1 q.2.1 q.2.2.1 q.2.2.2 := Iff.rfl
/-- Global optimal solution set `S_{SV}` of `(SVF)`. -/
def svfSolSet (P : BilevelProgram d l m) : Set (SVFPoint d l m) :=
  {q | q ∈ P.svfFeasibleSet ∧
    ∀ q' ∈ P.svfFeasibleSet, P.upperObj (q.1, q.2.1) ≤ P.upperObj (q'.1, q'.2.1)}
/-- Definitional unfolding of `svfSolSet`. -/
theorem svfSolSet_def (P : BilevelProgram d l m) : P.svfSolSet = {q | q ∈ P.svfFeasibleSet ∧
    ∀ q' ∈ P.svfFeasibleSet, P.upperObj (q.1, q.2.1) ≤ P.upperObj (q'.1, q'.2.1)} := rfl
/-- Membership in `svfSolSet`. -/
@[simp, grind =] theorem mem_svfSolSet_iff (P : BilevelProgram d l m)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ×
      EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) : q ∈ P.svfSolSet ↔
    q ∈ P.svfFeasibleSet ∧
      ∀ q' ∈ P.svfFeasibleSet, P.upperObj (q.1, q.2.1) ≤ P.upperObj (q'.1, q'.2.1) := Iff.rfl
/-- Global optimal solution `(x̄, ȳ, ū, s̄)` of `(SVF)`. -/
def IsSVFGlobalSol (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar uBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  (xBar, yBar, uBar, sBar) ∈ P.svfSolSet
/-- Local optimal solution `(x̄, ȳ, ū, s̄)` of `(SVF)`. -/
def IsSVFLocalSol (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar uBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  (xBar, yBar, uBar, sBar) ∈ P.svfFeasibleSet ∧
    IsLocalMinOn (fun q : SVFPoint d l m ↦ P.upperObj (q.1, q.2.1))
      P.svfFeasibleSet (xBar, yBar, uBar, sBar)
/-- Solution of `(SVF)` restricted to `(U × ℝ^{l+m}) ∩ \mathcal{F}_S`. -/
def IsSVFSolOn (P : BilevelProgram d l m)
    (U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)))
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar uBar : EuclideanSpace ℝ (Fin l))
    (sBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  (xBar, yBar) ∈ U ∧ P.IsSVFFeasible xBar yBar uBar sBar ∧
    IsMinOn (fun q : SVFPoint d l m ↦ P.upperObj (q.1, q.2.1))
      ({q : SVFPoint d l m | (q.1, q.2.1) ∈ U} ∩ P.svfFeasibleSet) (xBar, yBar, uBar, sBar)
/-- Definitional unfolding of `IsSVFGlobalSol`. -/
theorem isSVFGlobalSol_def (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar uBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) :
    P.IsSVFGlobalSol xBar yBar uBar sBar ↔ (xBar, yBar, uBar, sBar) ∈ P.svfSolSet := Iff.rfl
/-- Definitional unfolding of `IsSVFLocalSol`. -/
theorem isSVFLocalSol_def (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d))
    (yBar uBar : EuclideanSpace ℝ (Fin l)) (sBar : EuclideanSpace ℝ (Fin m)) :
    P.IsSVFLocalSol xBar yBar uBar sBar ↔ (xBar, yBar, uBar, sBar) ∈ P.svfFeasibleSet ∧
      IsLocalMinOn (fun q : SVFPoint d l m ↦ P.upperObj (q.1, q.2.1))
        P.svfFeasibleSet (xBar, yBar, uBar, sBar) := Iff.rfl
/-- Definitional unfolding of `IsSVFSolOn`. -/
theorem isSVFSolOn_def (P : BilevelProgram d l m)
    (U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)))
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar uBar : EuclideanSpace ℝ (Fin l))
    (sBar : EuclideanSpace ℝ (Fin m)) : P.IsSVFSolOn U xBar yBar uBar sBar ↔
    (xBar, yBar) ∈ U ∧ P.IsSVFFeasible xBar yBar uBar sBar ∧
      IsMinOn (fun q : SVFPoint d l m ↦ P.upperObj (q.1, q.2.1))
        ({q : SVFPoint d l m | (q.1, q.2.1) ∈ U} ∩ P.svfFeasibleSet)
        (xBar, yBar, uBar, sBar) := Iff.rfl
/-- Pointwise characterization of `IsSVFSolOn`. -/
theorem isSVFSolOn_iff (P : BilevelProgram d l m)
    (U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)))
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar uBar : EuclideanSpace ℝ (Fin l))
    (sBar : EuclideanSpace ℝ (Fin m)) : P.IsSVFSolOn U xBar yBar uBar sBar ↔
    (xBar, yBar) ∈ U ∧ P.IsSVFFeasible xBar yBar uBar sBar ∧
      ∀ x y u s, (x, y) ∈ U → P.IsSVFFeasible x y u s →
        P.upperObj (xBar, yBar) ≤ P.upperObj (x, y) := by
  rw [isSVFSolOn_def, isMinOn_iff]
  exact ⟨fun ⟨hU, hf, hm⟩ ↦ ⟨hU, hf, fun x y u s hxU hfs ↦ hm (x, y, u, s) ⟨hxU, hfs⟩⟩,
    fun ⟨hU, hf, hm⟩ ↦ ⟨hU, hf, fun ⟨x, y, u, s⟩ ⟨hxU, hfs⟩ ↦ hm x y u s hxU hfs⟩⟩

/-- Feasibility of `(x, y, u, s)` for the base constraint system `\widetilde{\mathcal{F}}`. -/
def IsSVFBaseFeasible (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) : Prop :=
  P.kktMapY x u s = 0 ∧
    (∀ i, 0 ≤ s i ∧ P.lowerCon i (x, u) ≤ 0 ∧ s i * P.lowerCon i (x, u) = 0) ∧
    P.IsLowerFeasible x y
/-- Definitional unfolding of `IsSVFBaseFeasible`. -/
theorem isSVFBaseFeasible_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) :
    P.IsSVFBaseFeasible x y u s ↔ P.kktMapY x u s = 0 ∧
      (∀ i, 0 ≤ s i ∧ P.lowerCon i (x, u) ≤ 0 ∧ s i * P.lowerCon i (x, u) = 0) ∧
      P.IsLowerFeasible x y := Iff.rfl
/-- Base constraint set `\widetilde{\mathcal{F}}` of `(SVF)`. -/
def svfBaseFeasibleSet (P : BilevelProgram d l m) : Set (SVFPoint d l m) :=
  {q | P.IsSVFBaseFeasible q.1 q.2.1 q.2.2.1 q.2.2.2}
/-- Definitional unfolding of `svfBaseFeasibleSet`. -/
theorem svfBaseFeasibleSet_def (P : BilevelProgram d l m) :
    P.svfBaseFeasibleSet = {q | P.IsSVFBaseFeasible q.1 q.2.1 q.2.2.1 q.2.2.2} := rfl
/-- Membership in `svfBaseFeasibleSet`. -/
@[simp, grind =] theorem mem_svfBaseFeasibleSet_iff (P : BilevelProgram d l m)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ×
      EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :
    q ∈ P.svfBaseFeasibleSet ↔ P.IsSVFBaseFeasible q.1 q.2.1 q.2.2.1 q.2.2.2 := Iff.rfl
/-- Every `(SVF)`-feasible point lies in `\widetilde{\mathcal{F}}`. -/
theorem IsSVFFeasible.isSVFBaseFeasible {P : BilevelProgram d l m}
    {x : EuclideanSpace ℝ (Fin d)} {y u : EuclideanSpace ℝ (Fin l)}
    {s : EuclideanSpace ℝ (Fin m)} (h : P.IsSVFFeasible x y u s) :
    P.IsSVFBaseFeasible x y u s := h.2
/-- Parametric lower-level KKT system set `\mathcal{F}(x̄) ⊆ ℝ^l × ℝ^m`. -/
def lowerKKTSystemSet (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :=
  {q | P.kktMapY xBar q.1 q.2 = 0 ∧
    ∀ i, 0 ≤ q.2 i ∧ P.lowerCon i (xBar, q.1) ≤ 0 ∧ q.2 i * P.lowerCon i (xBar, q.1) = 0}
/-- Definitional unfolding of `lowerKKTSystemSet`. -/
theorem lowerKKTSystemSet_def (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d)) :
    P.lowerKKTSystemSet xBar = {q | P.kktMapY xBar q.1 q.2 = 0 ∧
      ∀ i, 0 ≤ q.2 i ∧ P.lowerCon i (xBar, q.1) ≤ 0 ∧ q.2 i * P.lowerCon i (xBar, q.1) = 0} := rfl
/-- Membership in `lowerKKTSystemSet`. -/
@[simp, grind =] theorem mem_lowerKKTSystemSet_iff (P : BilevelProgram d l m)
    (xBar : EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :
    q ∈ P.lowerKKTSystemSet xBar ↔ P.IsKPFeasible xBar q.1 q.2 := Iff.rfl

end BilevelProgram

end Papers.arxiv_2510_16818

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   Jixian Li, Timbwaoga A. J. Ouermi, Chris R. Johnson, "Hyper-differential sensitivity analysis
   with respect to model discrepancy: Prior distributions", arXiv:2504.19812,
   https://arxiv.org/abs/2504.19812. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2504_19812.Defs

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Post-Optimality Sensitivity and Bayesian Discrepancy Calibration

This module formalizes the discrepancy-perturbed optimization objective, post-optimality
sensitivity operator via the Banach-space Implicit Function Theorem, first-order optimal solution
updating, and the affine discrepancy interpolation subspace theorem in Lean under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) for Joseph Hart, Bart van Bloemen Waanders,
Jixian Li, Timbwaoga A. J. Ouermi, and Chris R. Johnson, *Hyper-differential sensitivity analysis
with respect to model discrepancy: Prior distributions* (`arXiv:2504.19812`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2504_19812.perturbedObjective`,
  `Papers.arxiv_2504_19812.perturbedObjective_zero_param`,
  `Papers.arxiv_2504_19812.perturbedObjective_delta_zero`,
  `Papers.arxiv_2504_19812.gradient_hessian_perturbedObjective_zero_param`,
  `Papers.arxiv_2504_19812.gradient_hessian_perturbedObjective_delta_zero`: discrepancy-perturbed
  objective `𝒥(z, θ) = J(S̃(z) + δ(z, θ), z)` and invariance of its `θ = 0` restriction,
  `z`-gradient, and `z,z`-Hessian with respect to the parameterization of `δ` whenever
  `∀ z, δ(z, 0) = 0`.
* `Papers.arxiv_2504_19812.postOptimalitySensitivity_fderiv`,
  `Papers.arxiv_2504_19812.exists_postOptimalityMap`,
  `Papers.arxiv_2504_19812.optimalSolutionUpdate`,
  `Papers.arxiv_2504_19812.exists_postOptimalityMap_matrix_posDef`,
  `Papers.arxiv_2504_19812.firstOrderTaylor_eq_optimalSolutionUpdate`,
  `Papers.arxiv_2504_19812.exists_postOptimalityMap_perturbedObjective`: implicit differentiation,
  local existence and strict differentiability of the post-optimality solution operator
  `F : Θ → Z` solving `∇_z 𝒥(F(θ), θ) = 0` with `∇_θ F(0) = -H⁻¹ B`, and the first-order optimal
  solution update `z̃ - H⁻¹ B θ`.
* `Papers.arxiv_2504_19812.stackedEvalMatrix`, `Papers.arxiv_2504_19812.interpSubspace`,
  `Papers.arxiv_2504_19812.stackedEvalMatrix_vecMul_injective`,
  `Papers.arxiv_2504_19812.rank_stackedEvalMatrix`,
  `Papers.arxiv_2504_19812.finrank_interpSubspace`,
  `Papers.arxiv_2504_19812.exists_interp_subspace_of_affineIndependent`,
  `Papers.arxiv_2504_19812.exists_interp_subspace`,
  `Papers.arxiv_2504_19812.example_twoPoint_interp`: stacked Kronecker evaluation operator `A`,
  its full row rank `N n_u`, Moore–Penrose minimum-norm interpolant `θ⋆ = A† d`, exact dimension
  `(n_z + 1 - N) n_u` of the null space `Θ_interp`, and the two-point interpolation witness on
  `ℝ²`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.19812`):
* Section 2.1 & 2.2 (`eqn:approx_opt_prob`, `eqn:dis_approx_opt_prob_pert_rs`,
  `eqn:first_order_opt`, `eqn:dis_sen_op`, lines 153–195 and 209–210): `perturbedObjective`,
  `perturbedObjective_zero_param`, `perturbedObjective_delta_zero`,
  `gradient_hessian_perturbedObjective_zero_param`,
  `gradient_hessian_perturbedObjective_delta_zero`, `postOptimalitySensitivity_fderiv`,
  `exists_postOptimalityMap`, `optimalSolutionUpdate`, `exists_postOptimalityMap_matrix_posDef`,
  `firstOrderTaylor_eq_optimalSolutionUpdate`, `exists_postOptimalityMap_perturbedObjective`.
* Section 3 & Appendix A (`thm:fit_solutions`, `proof_thm:fit_solutions`, lines 261–272 and
  731–762): `stackedEvalMatrix`, `interpSubspace`, `mem_interpSubspace_iff`,
  `stackedEvalMatrix_vecMul_injective`, `rank_stackedEvalMatrix`, `finrank_interpSubspace`,
  `exists_interp_subspace_of_affineIndependent`, `exists_interp_subspace`,
  `example_twoPoint_interp`.
-/

public section

namespace Papers.arxiv_2504_19812

open scoped Matrix Topology

/-! ### 1. Discrepancy-perturbed objective and post-optimality sensitivity -/

section PostOptimalitySensitivity

/-- Discrepancy-perturbed objective function `𝒥(z, θ) = J(S̃(z) + δ(z, θ), z)` combining a
low-fidelity forward solution operator `S̃ : Z → U` with a parameterized discrepancy operator
`δ : Z → Θ → U`. -/
def perturbedObjective {U Z Θ : Type*} [Add U] (J : U × Z → ℝ) (S_tilde : Z → U)
    (δ : Z → Θ → U) (z : Z) (θ : Θ) : ℝ :=
  J (S_tilde z + δ z θ, z)

/-- Definitional unfolding of `perturbedObjective`. -/
theorem perturbedObjective_def {U Z Θ : Type*} [Add U] (J : U × Z → ℝ) (S_tilde : Z → U)
    (δ : Z → Θ → U) :
    perturbedObjective J S_tilde δ = fun z θ ↦ J (S_tilde z + δ z θ, z) := by rfl

@[simp, grind =]
theorem perturbedObjective_apply {U Z Θ : Type*} [Add U] (J : U × Z → ℝ) (S_tilde : Z → U)
    (δ : Z → Θ → U) (z : Z) (θ : Θ) :
    perturbedObjective J S_tilde δ z θ = J (S_tilde z + δ z θ, z) := by rfl

/-- When the discrepancy operator vanishes at the zero parameter (`δ z 0 = 0`), evaluating
`perturbedObjective` at `θ = 0` recovers the low-fidelity objective `J(S̃(z), z)`. -/
theorem perturbedObjective_zero_param {U Z Θ : Type*} [AddZeroClass U] [Zero Θ]
    (J : U × Z → ℝ) (S_tilde : Z → U) {δ : Z → Θ → U} {z : Z} (hδ : δ z 0 = 0) :
    perturbedObjective J S_tilde δ z 0 = J (S_tilde z, z) := by
  rw [perturbedObjective_apply, hδ, add_zero]

/-- For the affine discrepancy parameterization `delta M_z`, evaluating `perturbedObjective` at
`θ = 0` recovers the low-fidelity objective `J(S̃(z), z)`. -/
theorem perturbedObjective_delta_zero {ι_u ι_z : Type*} [Fintype ι_z]
    (J : (ι_u → ℝ) × (ι_z → ℝ) → ℝ) (S_tilde : (ι_z → ℝ) → (ι_u → ℝ))
    (M_z : Matrix ι_z ι_z ℝ) (z : ι_z → ℝ) :
    perturbedObjective J S_tilde (delta M_z) z 0 = J (S_tilde z, z) :=
  perturbedObjective_zero_param J S_tilde (delta_zero_param M_z z)

/-- Whenever `∀ z, δ z 0 = 0`, the `θ = 0` slice `fun z ↦ perturbedObjective J S_tilde δ z 0` and
its Hilbert-space `z`-gradient and `z,z`-Hessian operator coincide identically with those of the
low-fidelity objective `fun z ↦ J (S_tilde z, z)`, independently of the parameterization of `δ`. -/
theorem gradient_hessian_perturbedObjective_zero_param
    {U Z Θ : Type*} [AddZeroClass U] [Zero Θ]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (J : U × Z → ℝ) (S_tilde : Z → U) {δ : Z → Θ → U} (hδ : ∀ z, δ z 0 = 0) (z_tilde : Z) :
    (fun z ↦ perturbedObjective J S_tilde δ z (0 : Θ)) = (fun z ↦ J (S_tilde z, z)) ∧
      gradient (fun z ↦ perturbedObjective J S_tilde δ z (0 : Θ)) =
        gradient (fun z ↦ J (S_tilde z, z)) ∧
      fderiv ℝ (gradient (fun z ↦ perturbedObjective J S_tilde δ z (0 : Θ))) z_tilde =
        fderiv ℝ (gradient (fun z ↦ J (S_tilde z, z))) z_tilde := by
  have hfun : (fun z ↦ perturbedObjective J S_tilde δ z (0 : Θ)) = fun z ↦ J (S_tilde z, z) :=
    funext fun z ↦ perturbedObjective_zero_param J S_tilde (hδ z)
  exact ⟨hfun, congrArg gradient hfun, by rw [hfun]⟩

/-- Specialization of `gradient_hessian_perturbedObjective_zero_param` to the coordinate affine
discrepancy operator `delta M_z` on `EuclideanSpace ℝ ι_z`: the `θ = 0` gradient and Hessian depend
solely on `(J, S_tilde)` and not on `delta M_z`. -/
theorem gradient_hessian_perturbedObjective_delta_zero {ι_u ι_z : Type*} [Fintype ι_z]
    (J : EuclideanSpace ℝ ι_u × EuclideanSpace ℝ ι_z → ℝ)
    (S_tilde : EuclideanSpace ℝ ι_z → EuclideanSpace ℝ ι_u)
    (M_z : Matrix ι_z ι_z ℝ) (z_tilde : EuclideanSpace ℝ ι_z) :
    let δ_euc : EuclideanSpace ℝ ι_z → EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)) →
        EuclideanSpace ℝ ι_u :=
      fun z θ ↦ WithLp.toLp 2 (delta M_z z.ofLp θ.ofLp)
    gradient (fun z ↦ perturbedObjective J S_tilde δ_euc z 0) =
        gradient (fun z ↦ J (S_tilde z, z)) ∧
      fderiv ℝ (gradient (fun z ↦ perturbedObjective J S_tilde δ_euc z 0)) z_tilde =
        fderiv ℝ (gradient (fun z ↦ J (S_tilde z, z))) z_tilde := by
  intro δ_euc
  have hδ0 : ∀ z : EuclideanSpace ℝ ι_z, δ_euc z 0 = 0 := fun z ↦ by
    ext i; simp [δ_euc]
  have h := gradient_hessian_perturbedObjective_zero_param J S_tilde hδ0 z_tilde
  exact ⟨h.2.1, h.2.2⟩

/-- Implicit differentiation formula for the post-optimality sensitivity operator on normed spaces:
if `F(0) = z̃`, `g(F(θ), θ) = 0` eventually near `0`, `g` has Fréchet derivative `H.coprod B` at
`(z̃, 0)` with invertible `H : Z ≃L[ℝ] Z` and `B : Θ →L[ℝ] Z`, and `F` is differentiable at `0`,
then `fderiv ℝ F 0 = -(H.symm ∘L B)`. -/
theorem postOptimalitySensitivity_fderiv
    {Z Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {g : Z × Θ → Z} {F : Θ → Z} {z_tilde : Z}
    {H : Z ≃L[ℝ] Z} {B : Θ →L[ℝ] Z}
    (hF0 : F 0 = z_tilde)
    (hEq : ∀ᶠ θ in 𝓝 (0 : Θ), g (F θ, θ) = 0)
    (hg : HasFDerivAt g (H.toContinuousLinearMap.coprod B) (z_tilde, 0))
    (hF : DifferentiableAt ℝ F 0) :
    fderiv ℝ F 0 = -(H.symm.toContinuousLinearMap.comp B) := by
  have hcomp : HasFDerivAt (fun θ ↦ g (F θ, θ))
      ((H.toContinuousLinearMap.coprod B).comp
        ((fderiv ℝ F 0).prod (ContinuousLinearMap.id ℝ Θ))) 0 := by
    have hpair : HasFDerivAt (fun θ ↦ (F θ, θ))
        ((fderiv ℝ F 0).prod (ContinuousLinearMap.id ℝ Θ)) (0 : Θ) :=
      hF.hasFDerivAt.prodMk (hasFDerivAt_id (0 : Θ))
    have hg' : HasFDerivAt g (H.toContinuousLinearMap.coprod B) (F 0, 0) := by rwa [hF0]
    exact HasFDerivAt.comp (0 : Θ) hg' hpair
  have hzero : HasFDerivAt (fun θ ↦ g (F θ, θ)) (0 : Θ →L[ℝ] Z) (0 : Θ) :=
    (hasFDerivAt_const (0 : Z) (0 : Θ)).congr_of_eventuallyEq hEq
  have hderiv_eq := hcomp.unique hzero
  ext θ
  have hval := DFunLike.congr_fun hderiv_eq θ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearEquiv.coe_coe, zero_apply] at hval
  have hH : H ((fderiv ℝ F 0) θ) = -(B θ) := eq_neg_of_add_eq_zero_left hval
  calc (fderiv ℝ F 0) θ = H.symm (H ((fderiv ℝ F 0) θ)) := (H.symm_apply_apply _).symm
    _ = H.symm (-(B θ)) := by rw [hH]
    _ = -(H.symm (B θ)) := map_neg H.symm (B θ)

/-- Local existence and strict Fréchet differentiability of the post-optimality solution map
`F : Θ → Z` on complete normed spaces: if `g(z̃, 0) = 0` and `g` has strict Fréchet derivative
`H.coprod B` at `(z̃, 0)` with invertible `H : Z ≃L[ℝ] Z`, then there exists `F : Θ → Z` satisfying
`F(0) = z̃`, `g(F(θ), θ) = 0` in a neighborhood of `0`, and
`HasStrictFDerivAt F (-(H.symm ∘L B)) 0`. -/
theorem exists_postOptimalityMap
    {Z Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [CompleteSpace Θ]
    {g : Z × Θ → Z} {z_tilde : Z}
    {H : Z ≃L[ℝ] Z} {B : Θ →L[ℝ] Z}
    (hopt : g (z_tilde, 0) = 0)
    (hg : HasStrictFDerivAt g (H.toContinuousLinearMap.coprod B) (z_tilde, 0)) :
    ∃ F : Θ → Z,
      F 0 = z_tilde ∧
      (∀ᶠ θ in 𝓝 (0 : Θ), g (F θ, θ) = 0) ∧
      HasStrictFDerivAt F (-(H.symm.toContinuousLinearMap.comp B)) 0 := by
  let g_swap : Θ × Z → Z := fun p ↦ g (p.2, p.1)
  let Φ : Θ × Z → Θ × Z := fun p ↦ (p.1, g_swap p)
  have hswap : HasStrictFDerivAt (fun p : Θ × Z ↦ (p.2, p.1))
      ((ContinuousLinearMap.snd ℝ Θ Z).prod (ContinuousLinearMap.fst ℝ Θ Z)) (0, z_tilde) :=
    hasStrictFDerivAt_snd.prodMk hasStrictFDerivAt_fst
  have hg_swap : HasStrictFDerivAt g_swap (B.coprod H.toContinuousLinearMap) (0, z_tilde) := by
    have hcomp := hg.comp (0, z_tilde) hswap
    convert hcomp using 1
    apply ContinuousLinearMap.ext
    intro p
    simp [ContinuousLinearMap.coprod_apply, add_comm]
  have hΦ : HasStrictFDerivAt Φ
      ((ContinuousLinearMap.fst ℝ Θ Z).prod (B.coprod H.toContinuousLinearMap)) (0, z_tilde) :=
    hasStrictFDerivAt_fst.prodMk hg_swap
  let DΦ_equiv : (Θ × Z) ≃L[ℝ] (Θ × Z) :=
    { toFun := fun p ↦ (p.1, B p.1 + H p.2)
      invFun := fun q ↦ (q.1, H.symm (q.2 - B q.1))
      map_add' := fun p₁ p₂ ↦ by simp [add_add_add_comm]
      map_smul' := fun c p ↦ by simp [smul_add]
      left_inv := fun ⟨θ, z⟩ ↦ by ext <;> simp
      right_inv := fun ⟨θ, w⟩ ↦ by ext <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hΦ' : HasStrictFDerivAt Φ DΦ_equiv.toContinuousLinearMap (0, z_tilde) := by
    convert hΦ using 1
    apply ContinuousLinearMap.ext
    intro p
    simp [DΦ_equiv, ContinuousLinearMap.coprod_apply]
  let hloc := hΦ'.toOpenPartialHomeomorph Φ
  let F : Θ → Z := fun θ ↦ (hloc.symm (θ, 0)).2
  have hΦ0 : Φ (0, z_tilde) = (0, 0) := by simp [Φ, g_swap, hopt]
  have hF0 : F 0 = z_tilde := by
    have hleft := hloc.left_inv hΦ'.mem_toOpenPartialHomeomorph_source
    have hco : hloc (0, z_tilde) = (0, 0) := by
      simpa [hloc, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using hΦ0
    rw [hco] at hleft
    exact congrArg Prod.snd hleft
  have hEq : ∀ᶠ θ in 𝓝 (0 : Θ), g (F θ, θ) = 0 := by
    have hmem_tgt : (0, (0 : Z)) ∈ hloc.target := by
      rw [← hΦ0]
      exact hloc.map_source hΦ'.mem_toOpenPartialHomeomorph_source
    have hpull : ∀ᶠ θ in 𝓝 (0 : Θ), (θ, (0 : Z)) ∈ hloc.target :=
      (continuousAt_id.prodMk continuousAt_const).eventually
        (hloc.open_target.mem_nhds hmem_tgt)
    filter_upwards [hpull] with θ hθ
    have hco : Φ (hloc.symm (θ, 0)) = (θ, 0) := by
      simpa [hloc, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using hloc.right_inv hθ
    have h1 : (hloc.symm (θ, 0)).1 = θ := congrArg Prod.fst hco
    have h2 : g_swap (hloc.symm (θ, 0)) = 0 := congrArg Prod.snd hco
    simpa [F, g_swap, h1] using h2
  have hsymm_deriv : HasStrictFDerivAt hloc.symm DΦ_equiv.symm.toContinuousLinearMap (0, 0) := by
    rw [← hΦ0]
    exact hΦ'.to_localInverse
  have hF_deriv : HasStrictFDerivAt F (-(H.symm.toContinuousLinearMap.comp B)) 0 := by
    have hpair : HasStrictFDerivAt (fun θ : Θ ↦ (θ, (0 : Z)))
        ((ContinuousLinearMap.id ℝ Θ).prod 0) 0 :=
      (hasStrictFDerivAt_id (0 : Θ)).prodMk (hasStrictFDerivAt_const (0 : Z) (0 : Θ))
    have hcomp := (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := Θ) (F := Z)).comp (0, (0 : Z))
      hsymm_deriv
    have hfull := HasStrictFDerivAt.comp (0 : Θ) hcomp hpair
    convert hfull using 1
    apply ContinuousLinearMap.ext
    intro θ
    simp only [FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply]
    change -(H.symm (B θ)) = (DΦ_equiv.symm (θ, 0)).2
    have hsym : DΦ_equiv.symm (θ, 0) = (θ, H.symm ((0 : Z) - B θ)) := rfl
    rw [hsym, zero_sub, map_neg]
  exact ⟨F, hF0, hEq, hF_deriv⟩

private lemma toEuclideanLin_mul_apply {m k n : Type*} [Fintype k] [DecidableEq k]
    [Fintype n] [DecidableEq n] (P : Matrix m k ℝ) (Q : Matrix k n ℝ)
    (x : EuclideanSpace ℝ n) :
    (P * Q).toEuclideanLin x = P.toEuclideanLin (Q.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma toEuclideanLin_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toEuclideanLin x = x := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

/-- First-order post-optimality solution update `z̃ - H⁻¹ B θ` on `EuclideanSpace ℝ ι_z`
approximating the high-fidelity optimizer from the low-fidelity minimizer `z̃`, Hessian matrix `H`,
mixed-derivative matrix `B`, and calibrated discrepancy parameter `θ`. -/
noncomputable def optimalSolutionUpdate {ι_z ι_θ : Type*} [Fintype ι_z] [DecidableEq ι_z]
    [Fintype ι_θ] [DecidableEq ι_θ] (H : Matrix ι_z ι_z ℝ) (B : Matrix ι_z ι_θ ℝ)
    (z_tilde : EuclideanSpace ℝ ι_z) (θ : EuclideanSpace ℝ ι_θ) :
    EuclideanSpace ℝ ι_z :=
  z_tilde - (H⁻¹ * B).toEuclideanLin θ

/-- Definitional unfolding of `optimalSolutionUpdate`. -/
theorem optimalSolutionUpdate_def {ι_z ι_θ : Type*} [Fintype ι_z] [DecidableEq ι_z]
    [Fintype ι_θ] [DecidableEq ι_θ] (H : Matrix ι_z ι_z ℝ) (B : Matrix ι_z ι_θ ℝ)
    (z_tilde : EuclideanSpace ℝ ι_z) :
    optimalSolutionUpdate H B z_tilde = fun θ ↦ z_tilde - (H⁻¹ * B).toEuclideanLin θ := by rfl

@[simp, grind =]
theorem optimalSolutionUpdate_apply {ι_z ι_θ : Type*} [Fintype ι_z] [DecidableEq ι_z]
    [Fintype ι_θ] [DecidableEq ι_θ] (H : Matrix ι_z ι_z ℝ) (B : Matrix ι_z ι_θ ℝ)
    (z_tilde : EuclideanSpace ℝ ι_z) (θ : EuclideanSpace ℝ ι_θ) :
    optimalSolutionUpdate H B z_tilde θ = z_tilde - (H⁻¹ * B).toEuclideanLin θ := by rfl

/-- Matrix-form post-optimality sensitivity on finite-dimensional Euclidean spaces: if
`H : Matrix ι_z ι_z ℝ` is positive definite, `g(z̃, 0) = 0`, and `g` has strict Fréchet derivative
`(H, B)` at `(z̃, 0)`, then there exists a local post-optimality map `F` with `F(0) = z̃`,
`g(F(θ), θ) = 0` near `0`, and strict Jacobian `(-H⁻¹ * B)` at `0`. -/
theorem exists_postOptimalityMap_matrix_posDef
    {ι_z ι_θ : Type*} [Fintype ι_z] [DecidableEq ι_z] [Fintype ι_θ] [DecidableEq ι_θ]
    {H : Matrix ι_z ι_z ℝ} (hH : H.PosDef) (B : Matrix ι_z ι_θ ℝ)
    {g : EuclideanSpace ℝ ι_z × EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_z}
    {z_tilde : EuclideanSpace ℝ ι_z}
    (hopt : g (z_tilde, 0) = 0)
    (hg : HasStrictFDerivAt g
      (H.toEuclideanLin.toContinuousLinearMap.coprod B.toEuclideanLin.toContinuousLinearMap)
      (z_tilde, 0)) :
    ∃ F : EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_z,
      F 0 = z_tilde ∧
      (∀ᶠ θ in 𝓝 (0 : EuclideanSpace ℝ ι_θ), g (F θ, θ) = 0) ∧
      HasStrictFDerivAt F ((-H⁻¹ * B).toEuclideanLin.toContinuousLinearMap) 0 := by
  have hH_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr (ne_of_gt hH.det_pos)
  let H_equiv : EuclideanSpace ℝ ι_z ≃L[ℝ] EuclideanSpace ℝ ι_z :=
    { H.toEuclideanLin with
      invFun := H⁻¹.toEuclideanLin
      left_inv := fun x ↦ by
        change H⁻¹.toEuclideanLin (H.toEuclideanLin x) = x
        rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul H hH_unit, toEuclideanLin_one_apply]
      right_inv := fun x ↦ by
        change H.toEuclideanLin (H⁻¹.toEuclideanLin x) = x
        rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv H hH_unit, toEuclideanLin_one_apply]
      continuous_toFun := LinearMap.continuous_of_finiteDimensional _
      continuous_invFun := LinearMap.continuous_of_finiteDimensional _ }
  have hH_coe : H_equiv.toContinuousLinearMap = H.toEuclideanLin.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext; intro x; rfl
  have hg' : HasStrictFDerivAt g
      (H_equiv.toContinuousLinearMap.coprod B.toEuclideanLin.toContinuousLinearMap)
      (z_tilde, 0) := by rwa [hH_coe]
  obtain ⟨F, hF0, hEq, hF_deriv⟩ := exists_postOptimalityMap hopt hg'
  refine ⟨F, hF0, hEq, ?_⟩
  convert hF_deriv using 1
  apply ContinuousLinearMap.ext
  intro θ
  simp only [LinearMap.coe_toContinuousLinearMap', FunLike.coe_neg, Pi.neg_apply,
    ContinuousLinearMap.comp_apply]
  change (-H⁻¹ * B).toEuclideanLin θ = -(H⁻¹.toEuclideanLin (B.toEuclideanLin θ))
  rw [← toEuclideanLin_mul_apply, Matrix.neg_mul, map_neg, LinearMap.neg_apply]

/-- First-order Taylor expansion of any post-optimality map `F` with `F(0) = z̃` and derivative
`(-H⁻¹ * B)` at `0` coincides with `optimalSolutionUpdate H B z̃ θ = z̃ - H⁻¹ B θ`. -/
theorem firstOrderTaylor_eq_optimalSolutionUpdate
    {ι_z ι_θ : Type*} [Fintype ι_z] [DecidableEq ι_z] [Fintype ι_θ] [DecidableEq ι_θ]
    (H : Matrix ι_z ι_z ℝ) (B : Matrix ι_z ι_θ ℝ)
    {F : EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_z} {z_tilde : EuclideanSpace ℝ ι_z}
    (hF0 : F 0 = z_tilde)
    (hF_deriv : HasFDerivAt F ((-H⁻¹ * B).toEuclideanLin.toContinuousLinearMap) 0)
    (θ : EuclideanSpace ℝ ι_θ) :
    F 0 + (fderiv ℝ F 0) θ = optimalSolutionUpdate H B z_tilde θ := by
  rw [hF0, hF_deriv.fderiv, LinearMap.coe_toContinuousLinearMap', Matrix.neg_mul, map_neg,
    LinearMap.neg_apply, optimalSolutionUpdate_apply, sub_eq_add_neg]

/-- Post-optimality sensitivity theorem directly for `perturbedObjective J S_tilde δ`: when
`∀ z, δ z 0 = 0`, `z̃` satisfies the low-fidelity first-order optimality condition
`∇_z (J(S̃(z), z)) (z̃) = 0`, and `(z, θ) ↦ ∇_z (perturbedObjective J S_tilde δ · θ) z`
has strict Fréchet derivative `(H, B)` at `(z̃, 0)` with positive-definite `H`, the low-fidelity
Hessian at `z̃` equals `H` independently of `δ` and there exists a local post-optimality solution
operator `F` satisfying `F(0) = z̃`, `∇_z 𝒥(F(θ), θ) = 0` near `0`, strict Jacobian `-H⁻¹ B` at
`0`, and first-order Taylor expansion `optimalSolutionUpdate H B z̃ θ`. -/
theorem exists_postOptimalityMap_perturbedObjective
    {ι_u ι_z ι_θ : Type*} [Fintype ι_z] [DecidableEq ι_z] [Fintype ι_θ] [DecidableEq ι_θ]
    (J : EuclideanSpace ℝ ι_u × EuclideanSpace ℝ ι_z → ℝ)
    (S_tilde : EuclideanSpace ℝ ι_z → EuclideanSpace ℝ ι_u)
    {δ : EuclideanSpace ℝ ι_z → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_u}
    (hδ0 : ∀ z, δ z 0 = 0)
    {H : Matrix ι_z ι_z ℝ} (hH : H.PosDef) (B : Matrix ι_z ι_θ ℝ)
    {z_tilde : EuclideanSpace ℝ ι_z}
    (hopt_lowfi : gradient (fun z ↦ J (S_tilde z, z)) z_tilde = 0)
    (hg : HasStrictFDerivAt
      (fun p : EuclideanSpace ℝ ι_z × EuclideanSpace ℝ ι_θ ↦
        gradient (fun z ↦ perturbedObjective J S_tilde δ z p.2) p.1)
      (H.toEuclideanLin.toContinuousLinearMap.coprod B.toEuclideanLin.toContinuousLinearMap)
      (z_tilde, 0)) :
    gradient (fun z ↦ perturbedObjective J S_tilde δ z 0) z_tilde = 0 ∧
      fderiv ℝ (gradient (fun z ↦ J (S_tilde z, z))) z_tilde =
        H.toEuclideanLin.toContinuousLinearMap ∧
      ∃ F : EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_z,
        F 0 = z_tilde ∧
        (∀ᶠ θ in 𝓝 (0 : EuclideanSpace ℝ ι_θ),
          gradient (fun z ↦ perturbedObjective J S_tilde δ z θ) (F θ) = 0) ∧
        HasStrictFDerivAt F ((-H⁻¹ * B).toEuclideanLin.toContinuousLinearMap) 0 ∧
        ∀ θ, F 0 + (fderiv ℝ F 0) θ = optimalSolutionUpdate H B z_tilde θ := by
  have hinv := gradient_hessian_perturbedObjective_zero_param J S_tilde hδ0 z_tilde
  have hopt_pert : gradient (fun z ↦ perturbedObjective J S_tilde δ z 0) z_tilde = 0 := by
    rwa [hinv.2.1]
  have hslice_deriv : HasFDerivAt
      (fun z ↦ gradient (fun w ↦ perturbedObjective J S_tilde δ w 0) z)
      H.toEuclideanLin.toContinuousLinearMap z_tilde := by
    have hinj : HasFDerivAt
        (fun z : EuclideanSpace ℝ ι_z ↦ (z, (0 : EuclideanSpace ℝ ι_θ)))
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι_z)).prod 0) z_tilde :=
      (hasFDerivAt_id z_tilde).prodMk (hasFDerivAt_const (0 : EuclideanSpace ℝ ι_θ) z_tilde)
    have hcomp := hg.hasFDerivAt.comp z_tilde hinj
    have hderiv_eq :
        (H.toEuclideanLin.toContinuousLinearMap.coprod B.toEuclideanLin.toContinuousLinearMap).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι_z)).prod 0) =
        H.toEuclideanLin.toContinuousLinearMap := by
      ext v
      simp [ContinuousLinearMap.coprod_apply]
    simpa only [Function.comp_def, hderiv_eq] using hcomp
  have hH_lowfi :
      fderiv ℝ (gradient (fun z ↦ J (S_tilde z, z))) z_tilde =
        H.toEuclideanLin.toContinuousLinearMap := by
    rw [← hinv.2.2]
    exact hslice_deriv.fderiv
  obtain ⟨F, hF0, hEq, hF_deriv⟩ :=
    exists_postOptimalityMap_matrix_posDef hH B hopt_pert hg
  exact ⟨hopt_pert, hH_lowfi, F, hF0, hEq, hF_deriv,
    firstOrderTaylor_eq_optimalSolutionUpdate H B hF0 hF_deriv.hasFDerivAt⟩

end PostOptimalitySensitivity

/-! ### 2. Discrepancy data interpolation and the Moore–Penrose null-space decomposition -/

section InterpolationSubspace

variable {ι_u ι_z ι_N : Type*}

/-- Stacked evaluation matrix `A ∈ ℝ^{(ι_N × ι_u) × (ι_u ⊕ (ι_u × ι_z))}` with row blocks
`A_ℓ = [I_{n_u}, I_{n_u} ⊗ z_ℓᵀ M_z]` across `N` sample inputs `z : ι_N → ι_z → ℝ`. -/
def stackedEvalMatrix [DecidableEq ι_u] [Fintype ι_z] (M_z : Matrix ι_z ι_z ℝ)
    (z : ι_N → ι_z → ℝ) :
    Matrix (ι_N × ι_u) (ι_u ⊕ (ι_u × ι_z)) ℝ :=
  Matrix.of fun (ℓ, i) p ↦ evalMatrix M_z (z ℓ) i p

/-- Definitional unfolding of `stackedEvalMatrix`. -/
theorem stackedEvalMatrix_def [DecidableEq ι_u] [Fintype ι_z] (M_z : Matrix ι_z ι_z ℝ)
    (z : ι_N → ι_z → ℝ) :
    stackedEvalMatrix (ι_u := ι_u) M_z z =
      Matrix.of fun (ℓ, i) p ↦ evalMatrix M_z (z ℓ) i p := by rfl

@[simp, grind =]
theorem stackedEvalMatrix_apply [DecidableEq ι_u] [Fintype ι_z] (M_z : Matrix ι_z ι_z ℝ)
    (z : ι_N → ι_z → ℝ) (ℓ : ι_N) (i : ι_u) (p : ι_u ⊕ (ι_u × ι_z)) :
    stackedEvalMatrix M_z z (ℓ, i) p = evalMatrix M_z (z ℓ) i p := by rfl

/-- For symmetric `M_z`, multiplying `stackedEvalMatrix M_z z` by `θ` evaluates `delta M_z (z ℓ) θ`
at every sample pair `(ℓ, i)`. -/
theorem stackedEvalMatrix_mulVec_apply [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_z]
    {M_z : Matrix ι_z ι_z ℝ} (hMz : M_z.IsSymm) (z : ι_N → ι_z → ℝ)
    (θ : ι_u ⊕ (ι_u × ι_z) → ℝ) (ℓ : ι_N) (i : ι_u) :
    (stackedEvalMatrix M_z z).mulVec θ (ℓ, i) = delta M_z (z ℓ) θ i := by
  rw [delta_eq_evalMatrix_mulVec hMz]
  simp [Matrix.mulVec, dotProduct]

/-- The interpolation null space `Θ_interp = ker(A)` of discrepancy parameter vectors vanishing on
all sample inputs `z_ℓ`. -/
def interpSubspace [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_z]
    (M_z : Matrix ι_z ι_z ℝ) (z : ι_N → ι_z → ℝ) :
    Submodule ℝ (ι_u ⊕ (ι_u × ι_z) → ℝ) :=
  LinearMap.ker (stackedEvalMatrix (ι_u := ι_u) M_z z).mulVecLin

/-- Definitional unfolding of `interpSubspace`. -/
theorem interpSubspace_def [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_z]
    (M_z : Matrix ι_z ι_z ℝ) (z : ι_N → ι_z → ℝ) :
    interpSubspace (ι_u := ι_u) M_z z =
      LinearMap.ker (stackedEvalMatrix (ι_u := ι_u) M_z z).mulVecLin := by rfl

@[simp, grind =]
theorem mem_interpSubspace_mulVec_iff [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_z]
    (M_z : Matrix ι_z ι_z ℝ) (z : ι_N → ι_z → ℝ) (θ : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    θ ∈ interpSubspace (ι_u := ι_u) M_z z ↔
      (stackedEvalMatrix (ι_u := ι_u) M_z z).mulVec θ = 0 := by
  rw [interpSubspace_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- For symmetric `M_z`, a parameter vector `θ` belongs to `interpSubspace M_z z` if and only if
`delta M_z (z ℓ) θ = 0` for every sample index `ℓ`. -/
theorem mem_interpSubspace_iff [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_z]
    {M_z : Matrix ι_z ι_z ℝ} (hMz : M_z.IsSymm) (z : ι_N → ι_z → ℝ)
    (θ : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    θ ∈ interpSubspace (ι_u := ι_u) M_z z ↔ ∀ ℓ, delta M_z (z ℓ) θ = 0 := by
  rw [mem_interpSubspace_mulVec_iff]
  constructor
  · intro h ℓ
    ext i
    simpa [stackedEvalMatrix_mulVec_apply hMz] using congrFun h (ℓ, i)
  · intro h
    ext ⟨ℓ, i⟩
    simpa [stackedEvalMatrix_mulVec_apply hMz] using congrFun (h ℓ) i

/-- Under affine independence of `{z_ℓ}` and nonsingularity of `M_z`, the rows of
`stackedEvalMatrix M_z z` are linearly independent (`vecMul` is injective). -/
theorem stackedEvalMatrix_vecMul_injective [Fintype ι_u] [DecidableEq ι_u]
    [Fintype ι_z] [DecidableEq ι_z] [Fintype ι_N]
    {M_z : Matrix ι_z ι_z ℝ} (hMz_unit : IsUnit M_z.det)
    {z : ι_N → ι_z → ℝ} (hz : AffineIndependent ℝ z) :
    Function.Injective (stackedEvalMatrix (ι_u := ι_u) M_z z).vecMul := by
  intro v₁ v₂ hEq
  have hEq' : v₁ ᵥ* stackedEvalMatrix (ι_u := ι_u) M_z z =
      v₂ ᵥ* stackedEvalMatrix (ι_u := ι_u) M_z z := hEq
  have hzero : (v₁ - v₂) ᵥ* stackedEvalMatrix (ι_u := ι_u) M_z z = 0 := by
    rw [Matrix.sub_vecMul, hEq', sub_self]
  suffices hv : v₁ - v₂ = 0 by exact sub_eq_zero.mp hv
  set w := v₁ - v₂
  ext ⟨ℓ, i⟩
  have hsum : ∑ m : ι_N, w (m, i) = 0 := by
    have hinl := congrFun hzero (Sum.inl i)
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, stackedEvalMatrix_apply,
      evalMatrix_inl, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hinl
    exact hinl
  have hcomb_Mz : (∑ m : ι_N, w (m, i) • z m) ᵥ* M_z = 0 := by
    ext k
    have hinr := congrFun hzero (Sum.inr (i, k))
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, stackedEvalMatrix_apply,
      evalMatrix_inr, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hinr
    simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Pi.zero_apply]
    rw [Finset.sum_comm]
    simpa [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc] using hinr
  have hcomb : ∑ m : ι_N, w (m, i) • z m = 0 := by
    have hinv := congrArg (fun x ↦ x ᵥ* M_z⁻¹) hcomb_Mz
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hMz_unit] using hinv
  exact hz.eq_zero_of_sum_eq_zero hsum hcomb ℓ (Finset.mem_univ ℓ)

/-- Under affine independence of `{z_ℓ}` and nonsingularity of `M_z`, the rank of
`stackedEvalMatrix M_z z` equals `N * n_u`. -/
theorem rank_stackedEvalMatrix [Fintype ι_u] [DecidableEq ι_u]
    [Fintype ι_z] [DecidableEq ι_z] [Fintype ι_N]
    {M_z : Matrix ι_z ι_z ℝ} (hMz_unit : IsUnit M_z.det)
    {z : ι_N → ι_z → ℝ} (hz : AffineIndependent ℝ z) :
    (stackedEvalMatrix (ι_u := ι_u) M_z z).rank = Fintype.card ι_N * Fintype.card ι_u := by
  classical
  have hinj := stackedEvalMatrix_vecMul_injective (ι_u := ι_u) hMz_unit hz
  have hsurj : Function.Surjective (stackedEvalMatrix (ι_u := ι_u) M_z z).mulVecLin := by
    have hunit : IsUnit (stackedEvalMatrix (ι_u := ι_u) M_z z *
        (stackedEvalMatrix (ι_u := ι_u) M_z z)ᴴ) :=
      (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective _).2 hinj
    intro d
    refine ⟨(stackedEvalMatrix (ι_u := ι_u) M_z z)ᴴ.mulVec
      ((stackedEvalMatrix (ι_u := ι_u) M_z z *
        (stackedEvalMatrix (ι_u := ι_u) M_z z)ᴴ)⁻¹.mulVec d), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit), Matrix.one_mulVec]
  rw [Matrix.rank, LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_pi,
    Fintype.card_prod]

/-- Under affine independence of `{z_ℓ}` and nonsingularity of `M_z`, `N ≤ n_z + 1` and the
interpolation null space `interpSubspace M_z z` has dimension `(n_z + 1 - N) * n_u`. -/
theorem finrank_interpSubspace [Fintype ι_u] [DecidableEq ι_u]
    [Fintype ι_z] [DecidableEq ι_z] [Fintype ι_N]
    {M_z : Matrix ι_z ι_z ℝ} (hMz_unit : IsUnit M_z.det)
    {z : ι_N → ι_z → ℝ} (hz : AffineIndependent ℝ z) :
    Fintype.card ι_N ≤ Fintype.card ι_z + 1 ∧
      Module.finrank ℝ (interpSubspace (ι_u := ι_u) M_z z) =
        (Fintype.card ι_z + 1 - Fintype.card ι_N) * Fintype.card ι_u := by
  have hle : Fintype.card ι_N ≤ Fintype.card ι_z + 1 := by
    let A₁ := stackedEvalMatrix (ι_u := Unit) M_z z
    have hrn₁ := LinearMap.finrank_range_add_finrank_ker A₁.mulVecLin
    have hrank₁ : Module.finrank ℝ (LinearMap.range A₁.mulVecLin) = Fintype.card ι_N := by
      rw [← Matrix.rank]
      simpa [A₁] using rank_stackedEvalMatrix (ι_u := Unit) hMz_unit hz
    have hdom₁ : Module.finrank ℝ (Unit ⊕ (Unit × ι_z) → ℝ) = 1 + Fintype.card ι_z := by simp
    omega
  refine ⟨hle, ?_⟩
  let A := stackedEvalMatrix (ι_u := ι_u) M_z z
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hrank : Module.finrank ℝ (LinearMap.range A.mulVecLin) =
      Fintype.card ι_N * Fintype.card ι_u :=
    rank_stackedEvalMatrix (ι_u := ι_u) hMz_unit hz
  have hdom : Module.finrank ℝ (ι_u ⊕ (ι_u × ι_z) → ℝ) =
      (Fintype.card ι_z + 1) * Fintype.card ι_u := by
    rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_prod]
    ring
  rw [hrank, hdom] at hrn
  rw [interpSubspace_def]
  have hsub : Fintype.card ι_N * Fintype.card ι_u +
      (Fintype.card ι_z + 1 - Fintype.card ι_N) * Fintype.card ι_u =
      (Fintype.card ι_z + 1) * Fintype.card ι_u := by
    rw [← Nat.add_mul, Nat.add_comm (Fintype.card ι_N), Nat.sub_add_cancel hle]
  exact Nat.add_left_cancel (hrn.trans hsub.symm)

/-- Affine-independent Moore–Penrose interpolation theorem: given affinely independent sample
inputs `{z_ℓ}` with `N < n_z + 1` and symmetric nonsingular `M_z`, the canonical Moore–Penrose
pseudoinverse `A.pinv` of `A = stackedEvalMatrix M_z z` satisfies `A.IsMoorePenroseInverse A.pinv`,
`interpSubspace M_z z` has dimension `(n_z + 1 - N) * n_u ≥ n_u`, and `θ⋆ = A.pinv *ᵥ uncurry d`
interpolates `δ(z_ℓ, θ⋆ + θ) = d_ℓ` for all `ℓ` and all `θ ∈ interpSubspace M_z z`. -/
theorem exists_interp_subspace_of_affineIndependent [Fintype ι_u] [DecidableEq ι_u]
    [Fintype ι_z] [DecidableEq ι_z] [Fintype ι_N]
    {M_z : Matrix ι_z ι_z ℝ} (hMz_symm : M_z.IsSymm) (hMz_unit : IsUnit M_z.det)
    (hN : Fintype.card ι_N < Fintype.card ι_z + 1)
    {z : ι_N → ι_z → ℝ} (hz : AffineIndependent ℝ z)
    (d : ι_N → ι_u → ℝ) :
    let A := stackedEvalMatrix (ι_u := ι_u) M_z z
    let θ_star : ι_u ⊕ (ι_u × ι_z) → ℝ := A.pinv.mulVec (Function.uncurry d)
    A.IsMoorePenroseInverse A.pinv ∧
      Module.finrank ℝ (interpSubspace (ι_u := ι_u) M_z z) =
        (Fintype.card ι_z + 1 - Fintype.card ι_N) * Fintype.card ι_u ∧
      Fintype.card ι_u ≤ Module.finrank ℝ (interpSubspace (ι_u := ι_u) M_z z) ∧
      ∀ θ ∈ interpSubspace (ι_u := ι_u) M_z z, ∀ ℓ, delta M_z (z ℓ) (θ_star + θ) = d ℓ := by
  classical
  intro A θ_star
  have hinj : Function.Injective A.vecMul :=
    stackedEvalMatrix_vecMul_injective (ι_u := ι_u) hMz_unit hz
  have hA_mul_pinv : A * A.pinv = (1 : Matrix (ι_N × ι_u) (ι_N × ι_u) ℝ) := by
    rw [Matrix.pinv_eq_of_vecMul_injective hinj]
    have hunit : IsUnit (A * Aᴴ) :=
      (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective A).2 hinj
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)]
  have hθ_star : ∀ ℓ, delta M_z (z ℓ) θ_star = d ℓ := by
    intro ℓ
    ext i
    rw [← stackedEvalMatrix_mulVec_apply hMz_symm]
    have hmul : A.mulVec θ_star = Function.uncurry d := by
      rw [show θ_star = A.pinv.mulVec (Function.uncurry d) from rfl,
        Matrix.mulVec_mulVec, hA_mul_pinv, Matrix.one_mulVec]
    simpa [A] using congrFun hmul (ℓ, i)
  have hdim := (finrank_interpSubspace (ι_u := ι_u) hMz_unit hz).2
  have hpos_factor : 1 ≤ Fintype.card ι_z + 1 - Fintype.card ι_N := Nat.le_sub_of_add_le' hN
  refine ⟨Matrix.isMoorePenroseInverse_pinv A, hdim, ?_, ?_⟩
  · rw [hdim]
    simpa only [one_mul] using Nat.mul_le_mul_right (Fintype.card ι_u) hpos_factor
  · intro θ hθ ℓ
    rw [delta_add_param, hθ_star ℓ, (mem_interpSubspace_iff hMz_symm z θ).mp hθ ℓ, add_zero]

/-- Given linearly independent sample inputs `{z_ℓ}` and a symmetric nonsingular mass matrix `M_z`,
the sample count satisfies `N < n_z + 1`, and for any discrepancy dataset `{d_ℓ}` there exist a
parameter vector `θ⋆ ∈ ℝ^{n_θ}` and a subspace `Θ_interp ⊂ ℝ^{n_θ}` of dimension
`(n_z + 1 - N) * n_u` such that `δ(z_ℓ, θ⋆ + θ) = d_ℓ` for every `ℓ` and every `θ ∈ Θ_interp`. -/
theorem exists_interp_subspace [Fintype ι_u] [Fintype ι_z] [DecidableEq ι_z] [Fintype ι_N]
    {M_z : Matrix ι_z ι_z ℝ} (hMz_symm : M_z.IsSymm) (hMz_unit : IsUnit M_z.det)
    {z : ι_N → ι_z → ℝ} (hz : LinearIndependent ℝ z)
    (d : ι_N → ι_u → ℝ) :
    Fintype.card ι_N < Fintype.card ι_z + 1 ∧
      ∃ (θ_star : ι_u ⊕ (ι_u × ι_z) → ℝ)
        (Θ_interp : Submodule ℝ (ι_u ⊕ (ι_u × ι_z) → ℝ)),
        Module.finrank ℝ Θ_interp =
            (Fintype.card ι_z + 1 - Fintype.card ι_N) * Fintype.card ι_u ∧
          ∀ θ ∈ Θ_interp, ∀ ℓ, delta M_z (z ℓ) (θ_star + θ) = d ℓ := by
  classical
  have hcard : Fintype.card ι_N ≤ Fintype.card ι_z := by
    simpa only [Module.finrank_pi] using hz.fintype_card_le_finrank
  have hN : Fintype.card ι_N < Fintype.card ι_z + 1 := Nat.lt_succ_of_le hcard
  obtain ⟨_, hdim, _, hinterp⟩ :=
    exists_interp_subspace_of_affineIndependent (ι_u := ι_u) hMz_symm hMz_unit hN
      hz.affineIndependent d
  exact ⟨hN, (stackedEvalMatrix (ι_u := ι_u) M_z z).pinv.mulVec (Function.uncurry d),
    interpSubspace (ι_u := ι_u) M_z z, hdim, hinterp⟩

/-- Two-point planar interpolation witness: for `z₁ = (0, 0)` and `z₂ = (1, 0)` in `ℝ²` with unit
mass matrix `M_z = I₂` and scalar discrepancy targets `d₁ = 1`, `d₂ = 2`, every parameter vector
`(1, 1, θ₂)` interpolates both data pairs for arbitrary `θ₂ ∈ ℝ`, while the interpolation null
space has dimension `1`. -/
theorem example_twoPoint_interp (θ₂ : ℝ) :
    let z : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![1, 0]]
    let d : Fin 2 → Fin 1 → ℝ := ![![1], ![2]]
    let θ : Fin 1 ⊕ (Fin 1 × Fin 2) → ℝ := fun p ↦ match p with
      | Sum.inl _ => 1
      | Sum.inr (_, j) => if j = 0 then 1 else θ₂
    (∀ ℓ, delta (1 : Matrix (Fin 2) (Fin 2) ℝ) (z ℓ) θ = d ℓ) ∧
      Module.finrank ℝ (interpSubspace (ι_u := Fin 1) (1 : Matrix (Fin 2) (Fin 2) ℝ) z) = 1 := by
  intro z d θ
  refine ⟨?_, ?_⟩
  · intro ℓ
    fin_cases ℓ <;> ext i <;> fin_cases i <;>
      simp [z, d, θ, delta_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · have haff : AffineIndependent ℝ z := by
      rw [affineIndependent_iff_linearIndependent_vsub ℝ z 0, Fintype.linearIndependent_iff]
      intro g hg i
      have hi : i = ⟨1, by decide⟩ := by
        rcases i with ⟨j, hj⟩
        fin_cases j
        · exact absurd rfl hj
        · rfl
      subst hi
      have h0 := congrFun hg 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vsub_eq_sub, Pi.sub_apply,
        Pi.zero_apply] at h0
      have huniv : (Finset.univ : Finset {x : Fin 2 // x ≠ 0}) = {⟨1, by decide⟩} := by decide
      rw [huniv, Finset.sum_singleton] at h0
      simpa [z] using h0
    have hdim := (finrank_interpSubspace (ι_u := Fin 1)
      (M_z := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (by simp) haff).2
    simpa using hdim

end InterpolationSubspace

end Papers.arxiv_2504_19812

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugur G. Abdulla, Jose H. Rodrigues, "Cancer
   Detection via Electrical Impedance Tomography and Optimal Control of Elliptic PDEs",
   arXiv:2509.02050, https://arxiv.org/abs/2509.02050. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02050.Basic

import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Trace
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p

/-!
# Forward and Adjoint CEM Weak Problems, Charge Conservation, and Forward Problem `ℐ`

Formalizes the weak forward state equation, electrode current-flux operator, global charge
conservation, weak adjoint state equation, weak inverse EIT problem, and the forward EIT
convex optimal control problem `ℐ` from Section 1, Section 2.1, and Simulation-Stage 1 of
Section 2.3 in `arXiv:2509.02050` (`main.tex`).

## Main declarations

* `Papers.arxiv_2509_02050.forwardRhsL`, `Papers.arxiv_2509_02050.cemForwardSolCLM`,
  `Papers.arxiv_2509_02050.cemForwardSol`: unique weak forward state solution `u(·; σ, U)` to
  the CEM Robin PDE, linearity in `U`, and uniform stability with respect to `U` and `σ`.
* `Papers.arxiv_2509_02050.elecCurrentFluxL`, `Papers.arxiv_2509_02050.elecCurrentFlux`,
  `Papers.arxiv_2509_02050.sum_elecCurrentFlux_eq_zero`: electrode boundary current-flux
  operator `∫_{E_l} (U_l - u) / Z_l ds` and global charge conservation `∑ l, I_l = 0`.
* `Papers.arxiv_2509_02050.adjointRhs`, `Papers.arxiv_2509_02050.cemAdjointSol`: unique weak
  adjoint state solution `ψ(·; σ, U, u, I)` and stability bound.
* `Papers.arxiv_2509_02050.IsWeakInverseEITSolution`: weak formulation of the inverse EIT
  problem.
* `Papers.arxiv_2509_02050.groundedSubspace`, `Papers.arxiv_2509_02050.costFunctionalI`,
  `Papers.arxiv_2509_02050.convexOn_costFunctionalI`,
  `Papers.arxiv_2509_02050.existsUnique_minimizer_costFunctionalI`: convexity and unique global
  minimizer of the forward variational problem `ℐ` over the grounded voltage subspace `W`.

## Source correspondence

* `main.tex` lines 80, 91, 95, 112–128, 147, 149–158, 261;
  line 87 (`\eqref{bc_3}`) omits `σ(x)` inside the boundary flux integral (documented in
  `README.md` Formalization Notes and `Errata.lean`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2509_02050

section ForwardAndAdjoint

variable {n m : ℕ} (D : ElectrodeDomain n m)

/-- Continuous linear right-hand side functional for the forward CEM Robin problem:
`η ↦ ∑ l, (U_l / Z_l) ∫_{E_l} η ds`. -/
def forwardRhsL : EuclideanSpace ℝ (Fin m) →L[ℝ] StrongDual ℝ (W1p volume D.domain 2) :=
  ∑ l : Fin m, (D.impedances l)⁻¹ •
    ((EuclideanSpace.proj (𝕜 := ℝ) l).smulRight (elecIntegralL D l))

/-- Definitional unfolding of `forwardRhsL`. -/
theorem forwardRhsL_def :
    forwardRhsL D =
      ∑ l : Fin m, (D.impedances l)⁻¹ •
        ((EuclideanSpace.proj (𝕜 := ℝ) l).smulRight (elecIntegralL D l)) := by rfl

/-- Evaluation of `forwardRhsL` on a boundary voltage `U` and test function `η`. -/
@[simp, grind =]
theorem forwardRhsL_apply (U : EuclideanSpace ℝ (Fin m)) (η : W1p volume D.domain 2) :
    forwardRhsL D U η = ∑ l : Fin m, (U l / D.impedances l) * elecIntegralL D l η := by
  rw [forwardRhsL_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, div_eq_mul_inv]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

private lemma norm_solutionOfFunctional_cem_le
    {B : W1p volume D.domain 2 →L[ℝ] W1p volume D.domain 2 →L[ℝ] ℝ}
    (hB : IsCoercive B) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ v : W1p volume D.domain 2, α * ‖v‖ ^ 2 ≤ B v v)
    (ℓ : StrongDual ℝ (W1p volume D.domain 2)) :
    ‖hB.solutionOfFunctional ℓ‖ ≤ ‖ℓ‖ / α := by
  set u := hB.solutionOfFunctional ℓ
  rcases eq_or_lt_of_le (norm_nonneg u) with hu | hu
  · rw [← hu]; positivity
  · have h4 : α * ‖u‖ * ‖u‖ ≤ ‖ℓ‖ * ‖u‖ := by
      calc α * ‖u‖ * ‖u‖ = α * ‖u‖ ^ 2 := by ring
        _ ≤ B u u := hcoer u
        _ = ℓ u := hB.apply_solutionOfFunctional_eq ℓ u
        _ ≤ |ℓ u| := le_abs_self _
        _ ≤ ‖ℓ‖ * ‖u‖ := ℓ.le_opNorm u
    rw [le_div_iff₀ hα, mul_comm]
    exact le_of_mul_le_mul_right h4 hu

/-- Unique Lax–Milgram solution operator `U ↦ u(·; σ, U)` for the forward CEM Robin PDE, bundled
as a continuous linear map `ℝᵐ →L[ℝ] W^{1,2}(Q)`. -/
def cemForwardSolCLM
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] W1p volume D.domain 2 :=
  (isCoercive_cemBilinForm D hμ hσ).solutionOfFunctional.comp (forwardRhsL D)

/-- Unique weak solution `u(·; σ, U) ∈ W^{1,2}(Q)` to the forward CEM Robin problem. -/
def cemForwardSol
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U : EuclideanSpace ℝ (Fin m)) : W1p volume D.domain 2 :=
  cemForwardSolCLM D hμ hσ U

/-- Definitional unfolding of `cemForwardSol`. -/
theorem cemForwardSol_def
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U : EuclideanSpace ℝ (Fin m)) :
    cemForwardSol D hμ hσ U =
      (isCoercive_cemBilinForm D hμ hσ).solutionOfFunctional (forwardRhsL D U) := by rfl

/-- Evaluation of `cemForwardSolCLM`. -/
@[simp, grind =]
theorem cemForwardSolCLM_apply
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U : EuclideanSpace ℝ (Fin m)) :
    cemForwardSolCLM D hμ hσ U = cemForwardSol D hμ hσ U := by rfl

/-- The weak forward solution `cemForwardSol` satisfies the CEM variational identity. -/
@[grind =]
theorem cemBilinForm_cemForwardSol_eq
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U : EuclideanSpace ℝ (Fin m)) (η : W1p volume D.domain 2) :
    cemBilinForm D σ (cemForwardSol D hμ hσ U) η = forwardRhsL D U η :=
  (isCoercive_cemBilinForm D hμ hσ).apply_solutionOfFunctional_eq (forwardRhsL D U) η

/-- Uniqueness of the forward weak solution to the CEM Robin problem. -/
theorem eq_cemForwardSol_of_forall
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    {U : EuclideanSpace ℝ (Fin m)} {u : W1p volume D.domain 2}
    (hu : ∀ η : W1p volume D.domain 2, cemBilinForm D σ u η = forwardRhsL D U η) :
    u = cemForwardSol D hμ hσ U :=
  (isCoercive_cemBilinForm D hμ hσ).eq_solutionOfFunctional hu

/-- Existence and uniqueness of the forward weak solution to the CEM Robin problem. -/
theorem existsUnique_cemForwardSol
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U : EuclideanSpace ℝ (Fin m)) :
    ∃! u : W1p volume D.domain 2,
      ∀ η : W1p volume D.domain 2, cemBilinForm D σ u η = forwardRhsL D U η :=
  (isCoercive_cemBilinForm D hμ hσ).existsUnique_forall_eq (forwardRhsL D U)

/-- A priori `H¹(Q)` stability estimate `‖u(·; σ, U)‖ ≤ (‖forwardRhsL D‖ / α_μ) * ‖U‖`. -/
theorem norm_cemForwardSol_le
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U : EuclideanSpace ℝ (Fin m)) :
    ‖cemForwardSol D hμ hσ U‖ ≤ (‖forwardRhsL D‖ / cemCoercivityConst D μ) * ‖U‖ := by
  have h1 := norm_solutionOfFunctional_cem_le D (isCoercive_cemBilinForm D hμ hσ)
    (cemCoercivityConst_pos D hμ) (cemCoercivityConst_mul_norm_sq_le D hμ hσ) (forwardRhsL D U)
  refine h1.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((forwardRhsL D).le_opNorm U) (cemCoercivityConst_pos D hμ).le

/-- Stability of `cemForwardSol` with respect to perturbations of the conductivity `σ`. -/
theorem norm_cemForwardSol_sub_le
    {σ₁ σ₂ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ₁ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ₁ x)
    (hσ₂ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ₂ x)
    (U : EuclideanSpace ℝ (Fin m)) :
    ‖cemForwardSol D hμ hσ₁ U - cemForwardSol D hμ hσ₂ U‖ ≤
      ‖σ₁ - σ₂‖ * ‖cemForwardSol D hμ hσ₁ U‖ / cemCoercivityConst D μ := by
  set u₁ := cemForwardSol D hμ hσ₁ U
  set u₂ := cemForwardSol D hμ hσ₂ U
  set e := u₁ - u₂
  rcases eq_or_lt_of_le (norm_nonneg e) with he0 | he_pos
  · rw [← he0]
    exact div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (cemCoercivityConst_pos D hμ).le
  · have heq : cemBilinForm D σ₂ e e = cemGradFormCLM D (σ₂ - σ₁) u₁ e := by
      have hsub1 : cemBilinForm D σ₂ e e = cemBilinForm D σ₂ u₁ e - cemBilinForm D σ₂ u₂ e :=
        congrArg (fun f : W1p volume D.domain 2 →L[ℝ] ℝ ↦ f e)
          ((cemBilinForm D σ₂).map_sub u₁ u₂)
      have hsub2 : cemBilinForm D σ₂ u₁ e - cemBilinForm D σ₁ u₁ e =
          cemGradFormCLM D (σ₂ - σ₁) u₁ e :=
        cemBilinForm_sub_apply D σ₂ σ₁ u₁ e
      have hsol1 := cemBilinForm_cemForwardSol_eq D hμ hσ₁ U e
      have hsol2 := cemBilinForm_cemForwardSol_eq D hμ hσ₂ U e
      linarith
    have hlow : cemCoercivityConst D μ * ‖e‖ ^ 2 ≤ cemBilinForm D σ₂ e e :=
      cemCoercivityConst_mul_norm_sq_le D hμ hσ₂ e
    have hup : cemGradFormCLM D (σ₂ - σ₁) u₁ e ≤ ‖σ₁ - σ₂‖ * ‖u₁‖ * ‖e‖ := by
      calc cemGradFormCLM D (σ₂ - σ₁) u₁ e
          ≤ |cemGradFormCLM D (σ₂ - σ₁) u₁ e| := le_abs_self _
        _ ≤ ‖σ₂ - σ₁‖ * ‖W1p.gradient u₁‖ * ‖W1p.gradient e‖ := abs_cemGradFormCLM_le _ _ _ _
        _ ≤ ‖σ₁ - σ₂‖ * ‖u₁‖ * ‖e‖ := by
            rw [norm_sub_rev]
            gcongr
            · exact W1p.norm_gradient_le u₁
            · exact W1p.norm_gradient_le e
    have hmul : cemCoercivityConst D μ * ‖e‖ * ‖e‖ ≤ (‖σ₁ - σ₂‖ * ‖u₁‖) * ‖e‖ := by
      calc cemCoercivityConst D μ * ‖e‖ * ‖e‖ = cemCoercivityConst D μ * ‖e‖ ^ 2 := by ring
        _ ≤ cemBilinForm D σ₂ e e := hlow
        _ = cemGradFormCLM D (σ₂ - σ₁) u₁ e := heq
        _ ≤ ‖σ₁ - σ₂‖ * ‖u₁‖ * ‖e‖ := hup
    rw [le_div_iff₀ (cemCoercivityConst_pos D hμ), mul_comm]
    exact le_of_mul_le_mul_right hmul he_pos

/-- Continuous linear electrode current-flux operator sending `(U, u)` to the `m`-vector with
`l`-th component `∫_{E_l} (U_l - u) / Z_l ds`. -/
def elecCurrentFluxL :
    EuclideanSpace ℝ (Fin m) × W1p volume D.domain 2 →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp <|
    ContinuousLinearMap.pi fun l ↦ (D.impedances l)⁻¹ •
      ((euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))
          (D.electrodes l)).toReal •
          ((EuclideanSpace.proj (𝕜 := ℝ) l).comp (ContinuousLinearMap.fst ℝ _ _)) -
        (elecIntegralL D l).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Electrode current-flux vector `l ↦ ∫_{E_l} (U_l - u) / Z_l ds`. -/
def elecCurrentFlux (U : EuclideanSpace ℝ (Fin m)) (u : W1p volume D.domain 2) :
    EuclideanSpace ℝ (Fin m) :=
  elecCurrentFluxL D (U, u)

/-- Definitional unfolding of `elecCurrentFlux`. -/
theorem elecCurrentFlux_def (U : EuclideanSpace ℝ (Fin m)) (u : W1p volume D.domain 2) :
    elecCurrentFlux D U u = elecCurrentFluxL D (U, u) := by rfl

/-- Coordinate evaluation of `elecCurrentFlux`. -/
@[simp, grind =]
theorem elecCurrentFlux_apply (U : EuclideanSpace ℝ (Fin m)) (u : W1p volume D.domain 2)
    (l : Fin m) :
    elecCurrentFlux D U u l =
      (D.impedances l)⁻¹ *
        ((euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))
          (D.electrodes l)).toReal * U l - elecIntegralL D l u) := by
  change (elecCurrentFluxL D (U, u)) l = _
  rw [elecCurrentFluxL]
  rfl

/-- Integral representation `elecCurrentFlux D U u l = ∫_{E_l} (U_l - γ u(s)) / Z_l ds`. -/
theorem elecCurrentFlux_apply_eq_integral (U : EuclideanSpace ℝ (Fin m))
    (u : W1p volume D.domain 2) (l : Fin m) :
    elecCurrentFlux D U u l =
      ∫ s, (U l - (elecTraceL D l u : EuclideanSpace ℝ (Fin n) → ℝ) s) / D.impedances l
        ∂((euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))).restrict
          (D.electrodes l)) := by
  let ν := (euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))).restrict
    (D.electrodes l)
  have hfin : IsFiniteMeasure ν := by
    have := D.isFiniteMeasure_surface
    infer_instance
  have hint_const : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ U l) ν := integrable_const _
  have hint_tr : Integrable (fun s ↦ (elecTraceL D l u : EuclideanSpace ℝ (Fin n) → ℝ) s) ν :=
    (Lp.memLp (elecTraceL D l u)).integrable one_le_two
  rw [elecCurrentFlux_apply, elecIntegralL_apply]
  have hconst_int : ∫ _ : EuclideanSpace ℝ (Fin n), U l ∂ν =
      (euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))
        (D.electrodes l)).toReal * U l := by
    rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul]
  rw [← hconst_int, ← integral_sub hint_const hint_tr, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  ring

/-- Global charge conservation for any weak solution of the forward CEM problem:
`∑ l, I_l = 0`. -/
theorem sum_elecCurrentFlux_eq_zero_of_forall
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {U : EuclideanSpace ℝ (Fin m)} {u : W1p volume D.domain 2}
    (hu : ∀ η : W1p volume D.domain 2, cemBilinForm D σ u η = forwardRhsL D U η) :
    ∑ l : Fin m, elecCurrentFlux D U u l = 0 := by
  have htest := hu (D.constW1p 1)
  rw [cemBilinForm_apply_split, cemGradFormCLM_constW1p_right, zero_add,
    elecRobinFormL_constW1p_one_right, forwardRhsL_apply] at htest
  have hdiff : ∑ l : Fin m,
      ((U l / D.impedances l) * elecIntegralL D l (D.constW1p 1) -
        (D.impedances l)⁻¹ * elecIntegralL D l u) = 0 := by
    rw [Finset.sum_sub_distrib, ← htest, sub_self]
  refine (Finset.sum_congr rfl fun l _ ↦ ?_).symm.trans hdiff
  rw [elecIntegralL_constW1p, mul_one, elecCurrentFlux_apply, div_eq_mul_inv]
  ring

/-- Global charge conservation for the canonical weak solution `cemForwardSol`:
`∑ l, elecCurrentFlux D U (cemForwardSol D hμ hσ U) l = 0`. -/
@[grind =]
theorem sum_elecCurrentFlux_eq_zero
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U : EuclideanSpace ℝ (Fin m)) :
    ∑ l : Fin m, elecCurrentFlux D U (cemForwardSol D hμ hσ U) l = 0 :=
  sum_elecCurrentFlux_eq_zero_of_forall D (cemBilinForm_cemForwardSol_eq D hμ hσ U)

/-- Continuous linear right-hand side functional for the CEM adjoint problem:
`η ↦ ∑ l, (2 / Z_l) * (∫_{E_l} (u - U_l)/Z_l ds + I_l) * ∫_{E_l} η ds`. -/
def adjointRhs (U : EuclideanSpace ℝ (Fin m)) (u : W1p volume D.domain 2)
    (I : EuclideanSpace ℝ (Fin m)) : StrongDual ℝ (W1p volume D.domain 2) :=
  ∑ l : Fin m, (2 * (D.impedances l)⁻¹ * (I l - elecCurrentFlux D U u l)) • elecIntegralL D l

/-- Definitional unfolding of `adjointRhs`. -/
theorem adjointRhs_def (U : EuclideanSpace ℝ (Fin m)) (u : W1p volume D.domain 2)
    (I : EuclideanSpace ℝ (Fin m)) :
    adjointRhs D U u I =
      ∑ l : Fin m,
        (2 * (D.impedances l)⁻¹ * (I l - elecCurrentFlux D U u l)) • elecIntegralL D l := by
  rfl

/-- Evaluation of `adjointRhs` on a test function `η`. -/
@[simp, grind =]
theorem adjointRhs_apply (U : EuclideanSpace ℝ (Fin m)) (u : W1p volume D.domain 2)
    (I : EuclideanSpace ℝ (Fin m)) (η : W1p volume D.domain 2) :
    adjointRhs D U u I η =
      ∑ l : Fin m,
        (2 / D.impedances l) * (I l - elecCurrentFlux D U u l) * elecIntegralL D l η := by
  rw [adjointRhs_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, div_eq_mul_inv]

/-- Source-form integral evaluation of `adjointRhs`:
`∑ l, (2 / Z_l) * (∫_{E_l} (u - U_l)/Z_l ds + I_l) * ∫_{E_l} η ds`. -/
theorem adjointRhs_apply_eq_integral (U : EuclideanSpace ℝ (Fin m)) (u : W1p volume D.domain 2)
    (I : EuclideanSpace ℝ (Fin m)) (η : W1p volume D.domain 2) :
    adjointRhs D U u I η =
      ∑ l : Fin m, (2 / D.impedances l) *
        ((∫ s, ((elecTraceL D l u : EuclideanSpace ℝ (Fin n) → ℝ) s - U l) / D.impedances l
            ∂((euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))).restrict
              (D.electrodes l))) + I l) *
          elecIntegralL D l η := by
  rw [adjointRhs_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hneg : -elecCurrentFlux D U u l =
      ∫ s, ((elecTraceL D l u : EuclideanSpace ℝ (Fin n) → ℝ) s - U l) / D.impedances l
        ∂((euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))).restrict
          (D.electrodes l)) := by
    rw [elecCurrentFlux_apply_eq_integral, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    ring
  rw [sub_eq_neg_add, hneg]

/-- Unique Lax–Milgram weak solution `ψ(·; σ, U, u, I) ∈ W^{1,2}(Q)` to the adjoint CEM Robin
problem. -/
def cemAdjointSol
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U : EuclideanSpace ℝ (Fin m)) (u : W1p volume D.domain 2)
    (I : EuclideanSpace ℝ (Fin m)) : W1p volume D.domain 2 :=
  (isCoercive_cemBilinForm D hμ hσ).solutionOfFunctional (adjointRhs D U u I)

/-- Definitional unfolding of `cemAdjointSol`. -/
theorem cemAdjointSol_def
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U : EuclideanSpace ℝ (Fin m)) (u : W1p volume D.domain 2)
    (I : EuclideanSpace ℝ (Fin m)) :
    cemAdjointSol D hμ hσ U u I =
      (isCoercive_cemBilinForm D hμ hσ).solutionOfFunctional (adjointRhs D U u I) := by rfl

/-- The weak adjoint solution `cemAdjointSol` satisfies the adjoint CEM variational identity. -/
@[grind =]
theorem cemBilinForm_cemAdjointSol_eq
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U : EuclideanSpace ℝ (Fin m)) (u : W1p volume D.domain 2)
    (I : EuclideanSpace ℝ (Fin m)) (η : W1p volume D.domain 2) :
    cemBilinForm D σ (cemAdjointSol D hμ hσ U u I) η = adjointRhs D U u I η :=
  (isCoercive_cemBilinForm D hμ hσ).apply_solutionOfFunctional_eq (adjointRhs D U u I) η

/-- Uniqueness of the adjoint weak solution to the CEM Robin problem. -/
theorem eq_cemAdjointSol_of_forall
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    {U : EuclideanSpace ℝ (Fin m)} {u : W1p volume D.domain 2}
    {I : EuclideanSpace ℝ (Fin m)} {ψ : W1p volume D.domain 2}
    (hψ : ∀ η : W1p volume D.domain 2, cemBilinForm D σ ψ η = adjointRhs D U u I η) :
    ψ = cemAdjointSol D hμ hσ U u I :=
  (isCoercive_cemBilinForm D hμ hσ).eq_solutionOfFunctional hψ

/-- When the electrode current flux matches `I`, the adjoint right-hand side and adjoint state
both vanish. -/
theorem cemAdjointSol_eq_zero_of_flux_eq
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    {U : EuclideanSpace ℝ (Fin m)} {u : W1p volume D.domain 2}
    {I : EuclideanSpace ℝ (Fin m)} (hflux : elecCurrentFlux D U u = I) :
    cemAdjointSol D hμ hσ U u I = 0 := by
  refine (eq_cemAdjointSol_of_forall D hμ hσ fun η ↦ ?_).symm
  rw [map_zero, zero_apply, adjointRhs_apply]
  exact (Finset.sum_eq_zero fun l _ ↦ by
    have hl : elecCurrentFlux D U u l = I l :=
      congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x l) hflux
    rw [hl, sub_self, mul_zero, zero_mul]).symm

/-- A priori `H¹(Q)` stability bound for the adjoint state `cemAdjointSol`. -/
theorem norm_cemAdjointSol_le
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U : EuclideanSpace ℝ (Fin m)) (u : W1p volume D.domain 2)
    (I : EuclideanSpace ℝ (Fin m)) :
    ‖cemAdjointSol D hμ hσ U u I‖ ≤ ‖adjointRhs D U u I‖ / cemCoercivityConst D μ :=
  norm_solutionOfFunctional_cem_le D (isCoercive_cemBilinForm D hμ hσ)
    (cemCoercivityConst_pos D hμ) (cemCoercivityConst_mul_norm_sq_le D hμ hσ)
    (adjointRhs D U u I)

/-- Weak formulation of the inverse EIT problem: given electrode current pattern `I` and boundary
voltage measurement `U_star`, a conductivity-potential pair `(σ, u)` satisfies the weak forward
CEM Robin equation with voltage `U_star` and attains the prescribed current flux `I`. -/
def IsWeakInverseEITSolution (I U_star : EuclideanSpace ℝ (Fin m))
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (u : W1p volume D.domain 2) : Prop :=
  (∀ η : W1p volume D.domain 2, cemBilinForm D σ u η = forwardRhsL D U_star η) ∧
    elecCurrentFlux D U_star u = I

/-- Definitional unfolding of `IsWeakInverseEITSolution`. -/
theorem isWeakInverseEITSolution_def (I U_star : EuclideanSpace ℝ (Fin m))
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (u : W1p volume D.domain 2) :
    IsWeakInverseEITSolution D I U_star σ u =
      ((∀ η : W1p volume D.domain 2, cemBilinForm D σ u η = forwardRhsL D U_star η) ∧
        elecCurrentFlux D U_star u = I) := by rfl

/-- Characterization of `IsWeakInverseEITSolution`. -/
@[grind =]
theorem isWeakInverseEITSolution_iff {I U_star : EuclideanSpace ℝ (Fin m)}
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {u : W1p volume D.domain 2} :
    IsWeakInverseEITSolution D I U_star σ u ↔
      (∀ η : W1p volume D.domain 2, cemBilinForm D σ u η = forwardRhsL D U_star η) ∧
        elecCurrentFlux D U_star u = I := Iff.rfl

/-- Any weak solution `(σ, u)` of the inverse EIT problem enforces global current conservation
`∑ l, I_l = 0`. -/
theorem IsWeakInverseEITSolution.sum_current_eq_zero
    {I U_star : EuclideanSpace ℝ (Fin m)}
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {u : W1p volume D.domain 2} (h : IsWeakInverseEITSolution D I U_star σ u) :
    ∑ l : Fin m, I l = 0 := by
  rw [← h.2]
  exact sum_elecCurrentFlux_eq_zero_of_forall D h.1

end ForwardAndAdjoint

/-! ### 4. Grounded Voltage Subspace and Forward Variational Problem `ℐ` -/

section ForwardProblemI

/-- The grounded voltage subspace `W = {U ∈ ℝᵐ | ∑ l, U_l = 0}` (`\eqref{convex2}`). -/
def groundedSubspace (m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin m)) where
  carrier := {U | ∑ l : Fin m, U l = 0}
  add_mem' {U V} hU hV := by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, Finset.sum_add_distrib] at *
    linarith
  zero_mem' := by simp
  smul_mem' c {U} hU := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum] at *
    rw [hU, mul_zero]

/-- Membership characterization for `groundedSubspace m`. -/
@[simp, grind =]
theorem mem_groundedSubspace_iff {m : ℕ} (U : EuclideanSpace ℝ (Fin m)) :
    U ∈ groundedSubspace m ↔ ∑ l : Fin m, U l = 0 := Iff.rfl

variable {n m : ℕ} (D : ElectrodeDomain n m)

/-- Forward EIT variational cost functional (`\eqref{eq:cost_functional1}`):
`ℐ(U) = ∑ l, |∫_{E_l} (U_l - u(x; σ, U)) / Z_l ds - I_l|^2`. -/
def costFunctionalI
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I : EuclideanSpace ℝ (Fin m)) (U : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ l : Fin m, (elecCurrentFlux D U (cemForwardSol D hμ hσ U) l - I l) ^ 2

/-- Definitional unfolding of `costFunctionalI`. -/
theorem costFunctionalI_def
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I U : EuclideanSpace ℝ (Fin m)) :
    costFunctionalI D hμ hσ I U =
      ∑ l : Fin m, (elecCurrentFlux D U (cemForwardSol D hμ hσ U) l - I l) ^ 2 := by rfl

/-- Nonnegativity of `costFunctionalI`. -/
theorem costFunctionalI_nonneg
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I U : EuclideanSpace ℝ (Fin m)) :
    0 ≤ costFunctionalI D hμ hσ I U :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Characterization
`costFunctionalI D hμ hσ I U = 0 ↔ elecCurrentFlux D U (cemForwardSol D hμ hσ U) = I`. -/
@[simp, grind =]
theorem costFunctionalI_eq_zero_iff
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I U : EuclideanSpace ℝ (Fin m)) :
    costFunctionalI D hμ hσ I U = 0 ↔
      elecCurrentFlux D U (cemForwardSol D hμ hσ U) = I := by
  rw [costFunctionalI_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]
  constructor
  · intro h; ext l; exact h l
  · intro h l; exact congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x l) h

/-- Forward Problem `ℐ` is a convex optimization problem on `ℝᵐ` (and hence on `W`). -/
theorem convexOn_costFunctionalI
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ Set.univ (costFunctionalI D hμ hσ I) := by
  let Φ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    ((elecCurrentFluxL D).comp
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).prod
        (cemForwardSolCLM D hμ hσ))).toLinearMap
  refine ⟨convex_univ, fun U _ V _ a b ha hb hab ↦ ?_⟩
  rw [costFunctionalI_def, costFunctionalI_def, costFunctionalI_def, smul_eq_mul, smul_eq_mul,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hmap : Φ (a • U + b • V) = a • Φ U + b • Φ V := by
    rw [map_add, map_smul, map_smul]
  have hlin : Φ (a • U + b • V) l - I l = a * (Φ U l - I l) + b * (Φ V l - I l) := by
    rw [hmap, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    calc a * Φ U l + b * Φ V l - I l
        = a * Φ U l + b * Φ V l - (a + b) * I l := by rw [hab, one_mul]
      _ = a * (Φ U l - I l) + b * (Φ V l - I l) := by ring
  change (Φ (a • U + b • V) l - I l) ^ 2 ≤ a * (Φ U l - I l) ^ 2 + b * (Φ V l - I l) ^ 2
  rw [hlin]
  have hid : a * (Φ U l - I l) ^ 2 + b * (Φ V l - I l) ^ 2 -
      (a * (Φ U l - I l) + b * (Φ V l - I l)) ^ 2 =
      (1 - (a + b)) * (a * (Φ U l - I l) ^ 2 + b * (Φ V l - I l) ^ 2) +
        a * b * (Φ U l - I l - (Φ V l - I l)) ^ 2 := by ring
  have hnonneg : 0 ≤ (1 - (a + b)) * (a * (Φ U l - I l) ^ 2 + b * (Φ V l - I l) ^ 2) +
      a * b * (Φ U l - I l - (Φ V l - I l)) ^ 2 := by
    rw [hab, sub_self, zero_mul, zero_add]
    positivity
  linarith

/-- Fundamental forward boundary power identity:
`∑ l, U_l * I_l(U) = ∑ l, (|E_l| / Z_l) * U_l^2 - B_σ[u, u]`. -/
theorem sum_mul_elecCurrentFlux_cemForwardSol
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U : EuclideanSpace ℝ (Fin m)) :
    ∑ l : Fin m, U l * elecCurrentFlux D U (cemForwardSol D hμ hσ U) l =
      (∑ l : Fin m,
        ((euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))
          (D.electrodes l)).toReal / D.impedances l) * U l ^ 2) -
        cemBilinForm D σ (cemForwardSol D hμ hσ U) (cemForwardSol D hμ hσ U) := by
  have hb := cemBilinForm_cemForwardSol_eq D hμ hσ U (cemForwardSol D hμ hσ U)
  rw [forwardRhsL_apply] at hb
  rw [hb, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [elecCurrentFlux_apply, div_eq_mul_inv, div_eq_mul_inv]
  ring

private lemma surface_measure_mul_sq_le_norm_trace_sq (l : Fin m)
    (u : W1p volume D.domain 2) (c : ℝ)
    (hint : elecIntegralL D l u =
      (euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))
        (D.electrodes l)).toReal * c) :
    (euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))
      (D.electrodes l)).toReal * c ^ 2 ≤ ‖elecTraceL D l u‖ ^ 2 := by
  let ν := (euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))).restrict
    (D.electrodes l)
  have hfin : IsFiniteMeasure ν := by
    have := D.isFiniteMeasure_surface
    infer_instance
  let f : EuclideanSpace ℝ (Fin n) → ℝ := (elecTraceL D l u : EuclideanSpace ℝ (Fin n) → ℝ)
  have hf_mem : MemLp f 2 ν := Lp.memLp (elecTraceL D l u)
  have hf_int : Integrable f ν := hf_mem.integrable one_le_two
  have hf_sq_int : Integrable (fun s ↦ f s ^ 2) ν :=
    (hf_mem.integrable_norm_rpow two_ne_zero ENNReal.coe_ne_top).congr
      (Eventually.of_forall fun s ↦ by simp [Real.norm_eq_abs])
  have hnonneg : 0 ≤ ∫ s, (f s - c) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hrew : (∫ s, (f s - c) ^ 2 ∂ν) =
      (∫ s, f s ^ 2 ∂ν) - 2 * c * (∫ s, f s ∂ν) + (∫ _ : EuclideanSpace ℝ (Fin n), c ^ 2 ∂ν) := by
    have h1 : Integrable (fun s ↦ f s ^ 2 - 2 * c * f s) ν :=
      hf_sq_int.sub (hf_int.const_mul (2 * c))
    have h2 : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ c ^ 2) ν := integrable_const _
    have hcongr : (∫ s, (f s - c) ^ 2 ∂ν) =
        ∫ s, ((f s ^ 2 - 2 * c * f s) + c ^ 2) ∂ν :=
      integral_congr_ae (Eventually.of_forall fun s ↦ by ring)
    rw [hcongr, integral_add h1 h2, integral_sub hf_sq_int (hf_int.const_mul (2 * c)),
      integral_const_mul]
  have hf_eq : ∫ s, f s ∂ν =
      (euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))
        (D.electrodes l)).toReal * c := by
    simpa only [elecIntegralL_apply] using hint
  have hc_eq : ∫ _ : EuclideanSpace ℝ (Fin n), c ^ 2 ∂ν =
      (euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))
        (D.electrodes l)).toReal * c ^ 2 := by
    rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul]
  have hnorm_sq : ∫ s, f s ^ 2 ∂ν = ‖elecTraceL D l u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only [f]
    rw [RCLike.inner_apply, RCLike.conj_to_real]
    ring
  rw [hrew, hf_eq, hc_eq, hnorm_sq] at hnonneg
  linarith

private lemma norm_gradient_eq_zero_of_cemGradFormCLM_le_zero
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    {u : W1p volume D.domain 2} (hgrad_le : cemGradFormCLM D σ u u ≤ 0) :
    W1p.gradient u = 0 := by
  have hint_grad : Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ 2)
      (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) :=
    (L2.integrable_inner (W1p.gradient u) (W1p.gradient u)).congr
      (Eventually.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)
  have hint_l : Integrable (fun x ↦ μ * ‖W1p.gradient u x‖ ^ 2)
      (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) :=
    hint_grad.const_mul μ
  have hint_r : Integrable (fun x ↦ σ x * ⟪W1p.gradient u x, W1p.gradient u x⟫_ℝ)
      (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) := by
    have hmul := (Lp.memLp σ).integrable_mul (memLp_one_iff_integrable.mpr hint_grad)
    refine hmul.congr ?_
    filter_upwards with x
    rw [Pi.mul_apply, real_inner_self_eq_norm_sq]
  have hmono : μ * ‖W1p.gradient u‖ ^ 2 ≤ cemGradFormCLM D σ u u := by
    rw [cemGradFormCLM_apply, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u,
      ← integral_const_mul]
    refine integral_mono_ae hint_l hint_r ?_
    filter_upwards [hσ] with x hx
    rw [real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hsq_le : μ * ‖W1p.gradient u‖ ^ 2 ≤ 0 := hmono.trans hgrad_le
  have hsq_zero : ‖W1p.gradient u‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hsq_le hμ) (sq_nonneg _)
  exact norm_le_zero_iff.mp ((sq_eq_zero_iff.mp hsq_zero).le)

/-- Kernel injectivity of the voltage-to-current map on the grounded subspace `W`:
if `U ∈ W` produces zero electrode current flux, then `U = 0`. -/
theorem eq_zero_of_mem_groundedSubspace_of_elecCurrentFlux_eq_zero
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    {U : EuclideanSpace ℝ (Fin m)} (hU : U ∈ groundedSubspace m)
    (hflux : elecCurrentFlux D U (cemForwardSol D hμ hσ U) = 0) :
    U = 0 := by
  have hpow := sum_mul_elecCurrentFlux_cemForwardSol D hμ hσ U
  generalize hu_eq : cemForwardSol D hμ hσ U = u at hflux hpow
  have hint_eq : ∀ l : Fin m,
      elecIntegralL D l u =
        (euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))
          (D.electrodes l)).toReal * U l := fun l ↦ by
    have hl : elecCurrentFlux D U u l = 0 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x l) hflux
    rw [elecCurrentFlux_apply, mul_eq_zero, inv_eq_zero] at hl
    rcases hl with hZ | hsub
    · exact absurd hZ (D.impedances_pos l).ne'
    · linarith
  have hzero_lhs : ∑ l : Fin m, U l * elecCurrentFlux D U u l = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by
      have hl : elecCurrentFlux D U u l = 0 :=
        congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x l) hflux
      rw [hl, mul_zero]
  have hrob_ge : (∑ l : Fin m,
      ((euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))
        (D.electrodes l)).toReal / D.impedances l) * U l ^ 2) ≤ elecRobinFormL D u u := by
    rw [elecRobinFormL_self]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [div_eq_mul_inv, mul_comm _ (D.impedances l)⁻¹, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (surface_measure_mul_sq_le_norm_trace_sq D l u (U l) (hint_eq l))
      (inv_nonneg.mpr (D.impedances_pos l).le)
  have hbilin := cemBilinForm_apply_split D σ u u
  have hgrad_le_zero : cemGradFormCLM D σ u u ≤ 0 := by linarith
  have hgrad_zero : W1p.gradient u = 0 :=
    norm_gradient_eq_zero_of_cemGradFormCLM_le_zero D hμ hσ hgrad_le_zero
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero D.isPreconnected hgrad_zero
  have hu_const : u = D.constW1p c := by
    rw [ElectrodeDomain.constW1p_def]
    refine W1p.ext_value (Lp.ext_iff.mpr ?_)
    filter_upwards [hc, value_constW1p_ae D.measure_lt_top c] with x hx1 hx2
    exact hx1.trans hx2.symm
  have hU_eq_c : ∀ l : Fin m, U l = c := fun l ↦ by
    have h1 := hint_eq l
    rw [hu_const, elecIntegralL_constW1p] at h1
    exact mul_left_cancel₀ (D.surfaceMeasure_electrodes_toReal_pos l).ne' h1.symm
  have hsum_c : (m : ℝ) * c = 0 := by
    have hsumU := (mem_groundedSubspace_iff U).mp hU
    simp only [hU_eq_c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumU
    exact hsumU
  have hc0 : c = 0 :=
    (mul_eq_zero.mp hsum_c).resolve_left (Nat.cast_ne_zero.mpr D.elec_pos.ne')
  ext l
  rw [hU_eq_c l, hc0, PiLp.zero_apply]

/-- **Well-posedness of the Forward EIT Voltage-to-Current Operator on `W`**: for every grounded
current vector `I ∈ W` (`∑ l, I_l = 0`), there exists a unique grounded voltage vector
`U ∈ W` (`∑ l, U_l = 0`) attaining `elecCurrentFlux D U (cemForwardSol D hμ hσ U) = I`. -/
theorem existsUnique_grounded_voltage_of_sum_eq_zero
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    {I : EuclideanSpace ℝ (Fin m)} (hI : I ∈ groundedSubspace m) :
    ∃! U : EuclideanSpace ℝ (Fin m),
      U ∈ groundedSubspace m ∧ elecCurrentFlux D U (cemForwardSol D hμ hσ U) = I := by
  let Φ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    ((elecCurrentFluxL D).comp
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).prod
        (cemForwardSolCLM D hμ hσ))).toLinearMap
  let T : groundedSubspace m →ₗ[ℝ] groundedSubspace m :=
    { toFun := fun U ↦ ⟨Φ U.1, sum_elecCurrentFlux_eq_zero D hμ hσ U.1⟩
      map_add' := fun U V ↦ Subtype.ext (map_add Φ U.1 V.1)
      map_smul' := fun c U ↦ Subtype.ext (map_smul Φ c U.1) }
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro U hTU
    have hΦ : Φ U.1 = 0 := congrArg Subtype.val hTU
    exact Subtype.ext (eq_zero_of_mem_groundedSubspace_of_elecCurrentFlux_eq_zero D hμ hσ U.2 hΦ)
  have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨U_sub, hU_sub⟩ := hsurj ⟨I, hI⟩
  refine ⟨U_sub.1, ⟨U_sub.2, congrArg Subtype.val hU_sub⟩, ?_⟩
  rintro V ⟨hV, hfluxV⟩
  have hTV : T ⟨V, hV⟩ = T U_sub :=
    Subtype.ext (hfluxV.trans (congrArg Subtype.val hU_sub).symm)
  exact congrArg Subtype.val (hinj hTV)

/-- **Unique Global Minimizer of Forward Problem `ℐ`**
(`\eqref{eq:cost_functional1}`–`\eqref{convex2}` and Simulation-Stage 1): for every grounded
current pattern `I ∈ W`, Problem `ℐ` admits a unique global minimizer `U_true ∈ W`, attaining
`ℐ(U_true) = 0`. -/
theorem existsUnique_minimizer_costFunctionalI
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    {I : EuclideanSpace ℝ (Fin m)} (hI : I ∈ groundedSubspace m) :
    ∃! U : EuclideanSpace ℝ (Fin m),
      U ∈ groundedSubspace m ∧ costFunctionalI D hμ hσ I U = 0 ∧
        ∀ V ∈ groundedSubspace m, costFunctionalI D hμ hσ I U ≤ costFunctionalI D hμ hσ I V := by
  obtain ⟨U, ⟨hU, hflux⟩, huniq⟩ := existsUnique_grounded_voltage_of_sum_eq_zero D hμ hσ hI
  refine ⟨U, ⟨hU, (costFunctionalI_eq_zero_iff D hμ hσ I U).mpr hflux, fun V _ ↦ ?_⟩, ?_⟩
  · rw [(costFunctionalI_eq_zero_iff D hμ hσ I U).mpr hflux]
    exact costFunctionalI_nonneg D hμ hσ I V
  · rintro V ⟨hV, hcost0, _⟩
    exact huniq V ⟨hV, (costFunctionalI_eq_zero_iff D hμ hσ I V).mp hcost0⟩

end ForwardProblemI

end Papers.arxiv_2509_02050

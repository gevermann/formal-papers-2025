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

public import Papers.arxiv_2508_17106.Defs
public import Papers.arxiv_2508_17106.Operators
public import Papers.arxiv_2508_17106.TheoremOnSums

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Disjoint-Variable Superposition for Infinity-Laplace, Laplace, and Combined Equations

Formalization of Section 3.1 (`2509010Revision.tex`, lines 302--405) of Qing Liu, Juan J.
Manfredi, and Xiaodan Zhou, *Superposition Property in Disjoint Variables for the Infinity Laplace
Equation* (`arXiv:2508.17106v2`, updated 2025-09-16). (The Introduction examples and Lindgren
perturbation reside in `Papers/arxiv_2508_17106/IntroExamples.lean`.)

## Main declarations

* Linear isometry transport: `isViscositySubsolutionOn_comp_linearIsometryEquiv_symm`,
  `isViscositySupersolutionOn_comp_linearIsometryEquiv_symm`,
  `isViscositySolutionOn_comp_linearIsometryEquiv_symm`.
* Theorem 1 & Remarks 2--3:
  `isViscositySolutionOn_disjointSum_inftyLaplace`, `satisfiesDisjointSuperposition_inftyLaplace`,
  `isViscositySolutionOn_disjointSum_laplace`, `satisfiesDisjointSuperposition_laplace`,
  `isViscositySolutionOn_disjointSum_combinedLaplace`,
  `satisfiesDisjointSuperposition_combinedLaplace`,
  `satisfiesDisjointSuperposition_laplace_add_inftyLaplace`.
* Remark 1 (Hong--Feng pointwise notion): `IsPointwiseSubsolutionAt`,
  `IsPointwiseSupersolutionAt`, `IsPointwiseSolutionAt`,
  `isPointwiseSolutionAt_hongFengU`, `isPointwiseSolutionAt_hongFengV`,
  `not_isPointwiseSubsolutionAt_hongFengU_add_hongFengV`,
  `strict_visc_ineq_hongFengU_add_hongFengV`,
  `not_isViscositySubsolutionOn_hongFengU`, `not_isViscositySubsolutionOn_hongFengV`,
  `hongFeng_remark1_witness`.
* Non-degenerate joint non-vacuity witnesses:
  `isViscositySolutionOn_disjointSum_inftyLaplace_witness`,
  `isViscositySolutionOn_disjointSum_laplace_witness`,
  `isViscositySolutionOn_disjointSum_combinedLaplace_witness`.

## Source correspondence

* `2509010Revision.tex`:
  Theorem 1 (`\label{infsuper}`, lines 305--359); Remark 1 (lines 367--384);
  Remark 2 (`\label{Lsuperdis}`, lines 386--400); Remark 3 (lines 403--405).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17106

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient RealInnerProductSpace

/-! ### Section 1: Transport of Viscosity Solutions Along Linear Isometry Equivalences -/

section LinearIsometryTransport

private lemma gradient_comp_linearIsometryEquiv
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) (ψ : E₂ → ℝ) (x : E₁) : e (∇ (ψ ∘ e) x) = ∇ ψ (e x) := by
  by_cases h : DifferentiableAt ℝ ψ (e x)
  · apply ext_inner_right ℝ; intro w
    have hcomp := h.hasFDerivAt.comp x (e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂).hasFDerivAt
    have hle := e.inner_map_map (∇ (ψ ∘ e) x) (e.symm w)
    rw [e.apply_symm_apply] at hle
    rw [hle, gradient, InnerProductSpace.toDual_symm_apply, hcomp.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, e.apply_symm_apply,
      ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), ← gradient]
  · have h' : ¬ DifferentiableAt ℝ (ψ ∘ e) x := fun hc ↦ h <| by
      rw [show ψ = (ψ ∘ e) ∘ e.symm from funext fun _ ↦ by simp]
      exact (by simpa only [e.symm_apply_apply] using hc : DifferentiableAt ℝ (ψ ∘ e)
        (e.symm (e x))).comp (e x)
          (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁).differentiableAt
    simp only [gradient, fderiv_zero_of_not_differentiableAt h,
      fderiv_zero_of_not_differentiableAt h', map_zero]

private lemma hessianOperator_comp_linearIsometryEquiv
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) {ψ : E₂ → ℝ} {x : E₁} (hψ : ContDiffAt ℝ 2 ψ (e x)) :
    (e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂) ∘L TauCeti.hessianOperator (ψ ∘ e) x ∘L
        (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁) =
      TauCeti.hessianOperator ψ (e x) := by
  have hgrad_fun : ∇ (ψ ∘ e) =
      fun z ↦ (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁) (∇ ψ (e z)) :=
    funext fun z ↦ e.eq_symm_apply.mpr (gradient_comp_linearIsometryEquiv e ψ z)
  have hgrad_diff : DifferentiableAt ℝ (∇ ψ) (e x) := by
    rw [show ∇ ψ = (InnerProductSpace.toDual ℝ E₂).symm.toContinuousLinearEquiv ∘
        fderiv ℝ ψ from funext fun _ ↦ rfl]
    exact (InnerProductSpace.toDual ℝ E₂).symm.toContinuousLinearEquiv.toContinuousLinearMap
      |>.differentiableAt.comp (e x)
        ((hψ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hchain : HasFDerivAt
      (fun z ↦ (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁) (∇ ψ (e z)))
      ((e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁) ∘L fderiv ℝ (∇ ψ) (e x) ∘L
        (e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂)) x := by
    have h1 := hgrad_diff.hasFDerivAt.comp x (e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂).hasFDerivAt
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
      (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁).hasFDerivAt.comp x h1
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad_fun, hchain.fderiv]
  ext v; simp

private lemma isSymmetric_neg_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : E →L[ℝ] E} (hX : X.IsSymmetric) : (-X).IsSymmetric := fun v w ↦ by
  simp only [ContinuousLinearMap.toLinearMap_neg, LinearMap.neg_apply, inner_neg_left,
    inner_neg_right, hX v w]

/-- Transport of viscosity subsolutions along a linear isometry equivalence `e : E₁ ≃ₗᵢ[ℝ] E₂`. -/
theorem isViscositySubsolutionOn_comp_linearIsometryEquiv_symm
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) {U : Set E₁} (hU : IsOpen U)
    {L₁ : E₁ → E₁ → (E₁ →L[ℝ] E₁) → ℝ} {L₂ : E₂ → E₂ → (E₂ →L[ℝ] E₂) → ℝ}
    (hL : ∀ x ∈ U, ∀ p : E₁, ∀ X : E₁ →L[ℝ] E₁, X.IsSymmetric →
      L₂ (e x) (e p) ((e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂) ∘L X ∘L
        (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁)) = L₁ x p X)
    {u : E₁ → ℝ} (hu : IsViscositySubsolutionOn U L₁ u) :
    IsViscositySubsolutionOn (e.symm ⁻¹' U) L₂ (u ∘ e.symm) := by
  rw [isViscositySubsolutionOn_iff] at hu ⊢
  refine ⟨hu.1.comp e.symm.continuous.continuousOn fun _ hz ↦ hz, fun y₀ hy₀ ψ hψ hmax ↦ ?_⟩
  set x₀ : E₁ := e.symm y₀
  have hφ : ContDiffOn ℝ 2 (ψ ∘ e) U :=
    hψ.comp ((e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂).contDiff (n := 2)).contDiffOn
      fun x hx ↦ by simpa only [Set.mem_preimage, e.symm_apply_apply] using hx
  have hmax_φ : IsLocalMaxOn (fun x ↦ u x - (ψ ∘ e) x) U x₀ := by
    have ht : Tendsto (e : E₁ → E₂) (𝓝[U] x₀) (𝓝[e.symm ⁻¹' U] (e x₀)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨e.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
         eventually_nhdsWithin_of_forall fun x hx ↦ by
          simpa only [Set.mem_preimage, e.symm_apply_apply] using hx⟩
    have hcomp := (by simpa only [x₀, e.apply_symm_apply] using hmax :
      IsLocalMaxOn (fun y ↦ (u ∘ e.symm) y - ψ y) (e.symm ⁻¹' U) (e x₀)).comp_of_tendsto ht
    rwa [show ((fun y ↦ (u ∘ e.symm) y - ψ y) ∘ e) = fun x ↦ u x - (ψ ∘ e) x from
      funext fun x ↦ by simp [Function.comp_apply, e.symm_apply_apply]] at hcomp
  have hle := hu.2 x₀ hy₀ (ψ ∘ e) hφ hmax_φ
  have hψ_at : ContDiffAt ℝ 2 ψ (e x₀) := by
    simpa only [x₀, e.apply_symm_apply] using
      hψ.contDiffAt ((hU.preimage e.symm.continuous).mem_nhds hy₀)
  have heq := hL x₀ hy₀ (∇ (ψ ∘ e) x₀) (TauCeti.hessianOperator (ψ ∘ e) x₀)
    (hφ.contDiffAt (hU.mem_nhds hy₀)).isSelfAdjoint_hessianOperator.isSymmetric
  rw [gradient_comp_linearIsometryEquiv e ψ x₀, hessianOperator_comp_linearIsometryEquiv e hψ_at,
    show e x₀ = y₀ from e.apply_symm_apply y₀] at heq
  rwa [heq]

/-- Transport of viscosity supersolutions along a linear isometry equivalence
`e : E₁ ≃ₗᵢ[ℝ] E₂`. -/
theorem isViscositySupersolutionOn_comp_linearIsometryEquiv_symm
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) {U : Set E₁} (hU : IsOpen U)
    {L₁ : E₁ → E₁ → (E₁ →L[ℝ] E₁) → ℝ} {L₂ : E₂ → E₂ → (E₂ →L[ℝ] E₂) → ℝ}
    (hL : ∀ x ∈ U, ∀ p : E₁, ∀ X : E₁ →L[ℝ] E₁, X.IsSymmetric →
      L₂ (e x) (e p) ((e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂) ∘L X ∘L
        (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁)) = L₁ x p X)
    {u : E₁ → ℝ} (hu : IsViscositySupersolutionOn U L₁ u) :
    IsViscositySupersolutionOn (e.symm ⁻¹' U) L₂ (u ∘ e.symm) := by
  rw [isViscositySupersolutionOn_iff_neg] at hu ⊢
  refine isViscositySubsolutionOn_comp_linearIsometryEquiv_symm e hU (fun x hx p X hX ↦ ?_) hu
  have hneg : -((e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂) ∘L X ∘L
      (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁)) =
      (e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂) ∘L (-X) ∘L
        (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁) := by ext v; simp
  rw [← map_neg e p, hneg, hL x hx (-p) (-X) (isSymmetric_neg_clm hX)]

/-- Transport of viscosity solutions along a linear isometry equivalence `e : E₁ ≃ₗᵢ[ℝ] E₂`. -/
theorem isViscositySolutionOn_comp_linearIsometryEquiv_symm
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) {U : Set E₁} (hU : IsOpen U)
    {L₁ : E₁ → E₁ → (E₁ →L[ℝ] E₁) → ℝ} {L₂ : E₂ → E₂ → (E₂ →L[ℝ] E₂) → ℝ}
    (hL : ∀ x ∈ U, ∀ p : E₁, ∀ X : E₁ →L[ℝ] E₁, X.IsSymmetric →
      L₂ (e x) (e p) ((e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂) ∘L X ∘L
        (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁)) = L₁ x p X)
    {u : E₁ → ℝ} (hu : IsViscositySolutionOn U L₁ u) :
    IsViscositySolutionOn (e.symm ⁻¹' U) L₂ (u ∘ e.symm) := by
  rw [isViscositySolutionOn_iff] at hu ⊢
  exact ⟨isViscositySubsolutionOn_comp_linearIsometryEquiv_symm e hU hL hu.1,
    isViscositySupersolutionOn_comp_linearIsometryEquiv_symm e hU hL hu.2⟩

private lemma combinedLaplaceOp_comp_linearIsometryEquiv_symm
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) (a b : ℝ) (f : E₁ → ℝ) (x p : E₁) (X : E₁ →L[ℝ] E₁) :
    combinedLaplaceOp a b (f ∘ e.symm) (e x) (e p)
      ((e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂) ∘L X ∘L
        (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁)) = combinedLaplaceOp a b f x p X := by
  have htr : TauCeti.traceCLM ℝ E₂ ((e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂) ∘L X ∘L
      (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁)) = TauCeti.traceCLM ℝ E₁ X := by
    rw [TauCeti.traceCLM_apply, TauCeti.traceCLM_apply]
    exact LinearMap.trace_conj' (X : E₁ →ₗ[ℝ] E₁) e.toLinearEquiv
  simp only [combinedLaplaceOp_apply, htr, Function.comp_apply, e.symm_apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, e.inner_map_map]

end LinearIsometryTransport

/-! ### Section 2: Disjoint-Variable Superposition Theorems (Theorem 1, Remarks 2 and 3) -/

section DisjointSuperpositionTheorems

private lemma nonpos_of_forall_pos_le_mul {A B : ℝ} (h : ∀ ε > 0, A ≤ ε * B) : A ≤ 0 := by
  by_contra! hA
  by_cases hB : B ≤ 0
  · linarith [h 1 one_pos, mul_nonpos_of_nonneg_of_nonpos zero_le_one hB]
  · have hBpos : 0 < B := lt_of_not_ge hB
    have hle := h (A / (2 * B)) (by positivity)
    have hmul : A / (2 * B) * B = A / 2 := by field_simp
    linarith

private lemma combinedLaplaceOp_neg_dual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (a b : ℝ) (f : E → ℝ) (x p : E)
    (X : E →L[ℝ] E) :
    -combinedLaplaceOp a b f x (-p) (-X) = combinedLaplaceOp a b (-f) x p X := by
  simp only [combinedLaplaceOp_apply, map_neg, neg_apply, neg_neg, inner_neg_right, Pi.neg_apply]
  ring

private lemma neg_disjointSum {E₁ E₂ : Type*} (u : E₁ → ℝ) (v : E₂ → ℝ) :
    -disjointSum u v = disjointSum (-u) (-v) := by ext z; simp [disjointSum_apply]; ring

private lemma inftyLaplaceOp_eq_combinedLaplaceOp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (f : E → ℝ) :
    inftyLaplaceOp f = combinedLaplaceOp 0 1 f := by
  ext x p X; simp [inftyLaplaceOp_apply, combinedLaplaceOp_apply]

private lemma laplaceOp_eq_combinedLaplaceOp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (f : E → ℝ) :
    laplaceOp f = combinedLaplaceOp 1 0 f := by
  ext x p X; simp [laplaceOp_apply, combinedLaplaceOp_apply]

/-- **Remark 3**: disjoint-variable superposition for viscosity subsolutions of
`a (-\Delta u) + b (-\Delta_\infty u) = f` (`0 ≤ a`, `0 ≤ b`). -/
theorem isViscositySubsolutionOn_disjointSum_combinedLaplace {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {n m : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (hV : IsOpen V)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} {g v : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g V)
    (hu : IsViscositySubsolutionOn U (combinedLaplaceOp a b f) u)
    (hv : IsViscositySubsolutionOn V (combinedLaplaceOp a b g) v) :
    IsViscositySubsolutionOn (prodDomain U V) (combinedLaplaceOp a b (disjointSum f g))
      (disjointSum u v) := by
  rw [isViscositySubsolutionOn_iff] at hu hv ⊢
  refine ⟨upperSemicontinuousOn_disjointSum hu.1 hv.1, fun z₀ hz₀ φ hφ hmax ↦ ?_⟩
  set x₀ := (WithLp.ofLp z₀).1; set y₀ := (WithLp.ofLp z₀).2
  have hx₀ := (mem_prodDomain_iff.mp hz₀).1; have hy₀ := (mem_prodDomain_iff.mp hz₀).2
  have hz₀_eq : WithLp.toLp 2 (x₀, y₀) = z₀ := rfl
  have hφ_at : ContDiffAt ℝ 2 φ (WithLp.toLp 2 (x₀, y₀)) := by
    rw [hz₀_eq]; exact hφ.contDiffAt ((isOpen_prodDomain hU hV).mem_nhds hz₀)
  have hmax' : IsLocalMaxOn (fun z ↦ disjointSum u v z - φ z)
      (prodDomain U V) (WithLp.toLp 2 (x₀, y₀)) := by simpa only [hz₀_eq] using hmax
  have hp_eq : WithLp.toLp 2 (∇ (fun x ↦ φ (WithLp.toLp 2 (x, y₀))) x₀,
      ∇ (fun y ↦ φ (WithLp.toLp 2 (x₀, y))) y₀) = ∇ φ z₀ := by
    rw [← hz₀_eq]; apply (WithLp.equiv 2 _).injective
    have hd := hφ_at.differentiableAt (by simp)
    exact Prod.ext (fst_gradient_withLp hd).symm (snd_gradient_withLp hd).symm
  have hu_jet := (isViscositySubsolutionOn_iff_closedUpperSemijet hU
    (continuousOn_combinedLaplaceOp a b hf)).mp ((isViscositySubsolutionOn_iff).mpr hu)
  have hv_jet := (isViscositySubsolutionOn_iff_closedUpperSemijet hV
    (continuousOn_combinedLaplaceOp a b hg)).mp ((isViscositySubsolutionOn_iff).mpr hv)
  rw [combinedLaplaceOp_apply, disjointSum_apply]
  refine nonpos_of_forall_pos_le_mul (B :=
    a * TauCeti.traceCLM ℝ _ ((TauCeti.hessianOperator φ z₀).comp (TauCeti.hessianOperator φ z₀)) +
      b * ⟪TauCeti.hessianOperator φ z₀ (∇ φ z₀), TauCeti.hessianOperator φ z₀ (∇ φ z₀)⟫_ℝ)
    fun ε hε ↦ ?_
  obtain ⟨X, Y, hX, hY, hquad, htr⟩ := theoremOnSums hU hV hu.1 hv.1 hx₀ hy₀ hφ_at hmax' hε
  have hXu := hu_jet.2 x₀ hx₀ _ X hX; have hYv := hv_jet.2 y₀ hy₀ _ Y hY
  rw [combinedLaplaceOp_apply] at hXu hYv
  have hq := (hquad (∇ (fun x ↦ φ (WithLp.toLp 2 (x, y₀))) x₀)
    (∇ (fun y ↦ φ (WithLp.toLp 2 (x₀, y))) y₀)).2
  rw [hp_eq, hz₀_eq] at hq; rw [hz₀_eq] at htr
  linarith [mul_le_mul_of_nonneg_left htr ha, mul_le_mul_of_nonneg_left hq hb]

/-- **Remark 3**: disjoint-variable superposition for viscosity supersolutions of
`a (-\Delta u) + b (-\Delta_\infty u) = f` (`0 ≤ a`, `0 ≤ b`). -/
theorem isViscositySupersolutionOn_disjointSum_combinedLaplace {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {n m : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (hV : IsOpen V) {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g v : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g V)
    (hu : IsViscositySupersolutionOn U (combinedLaplaceOp a b f) u)
    (hv : IsViscositySupersolutionOn V (combinedLaplaceOp a b g) v) :
    IsViscositySupersolutionOn (prodDomain U V) (combinedLaplaceOp a b (disjointSum f g))
      (disjointSum u v) := by
  rw [isViscositySupersolutionOn_iff_neg] at hu hv ⊢
  simp only [combinedLaplaceOp_neg_dual, neg_disjointSum] at hu hv ⊢
  exact isViscositySubsolutionOn_disjointSum_combinedLaplace ha hb hU hV hf.neg hg.neg hu hv

/-- **Remark 3**: disjoint-variable superposition for viscosity solutions of
`a (-\Delta u) + b (-\Delta_\infty u) = f` (`0 ≤ a`, `0 ≤ b`). -/
theorem isViscositySolutionOn_disjointSum_combinedLaplace {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {n m : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (hV : IsOpen V) {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g v : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g V)
    (hu : IsViscositySolutionOn U (combinedLaplaceOp a b f) u)
    (hv : IsViscositySolutionOn V (combinedLaplaceOp a b g) v) :
    IsViscositySolutionOn (prodDomain U V) (combinedLaplaceOp a b (disjointSum f g))
      (disjointSum u v) := by
  rw [isViscositySolutionOn_iff] at hu hv ⊢
  exact ⟨isViscositySubsolutionOn_disjointSum_combinedLaplace ha hb hU hV hf hg hu.1 hv.1,
    isViscositySupersolutionOn_disjointSum_combinedLaplace ha hb hU hV hf hg hu.2 hv.2⟩

/-- **Remark 3**: `a (-\Delta) + b (-\Delta_\infty)` (`0 ≤ a`, `0 ≤ b`) satisfies
`SatisfiesDisjointSuperposition`. -/
theorem satisfiesDisjointSuperposition_combinedLaplace {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    SatisfiesDisjointSuperposition (fun _ ↦ combinedLaplaceOp a b 0) := by
  rw [satisfiesDisjointSuperposition_def]
  intro n m U V hU hV f u g v hf hg hu hv; dsimp only
  have hop : ∀ {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ),
      (fun x p X ↦ combinedLaplaceOp a b 0 x p X - h x) = combinedLaplaceOp a b h := fun h ↦ by
    ext x p X; simp [combinedLaplaceOp_apply]
  rw [hop f] at hu; rw [hop g] at hv; rw [hop (disjointSum f g ∘ (euclideanSumEquiv n m).symm)]
  exact isViscositySolutionOn_comp_linearIsometryEquiv_symm (euclideanSumEquiv n m)
    (isOpen_prodDomain hU hV) (fun x _ p X _ ↦ combinedLaplaceOp_comp_linearIsometryEquiv_symm
      (euclideanSumEquiv n m) a b (disjointSum f g) x p X)
    (isViscositySolutionOn_disjointSum_combinedLaplace ha hb hU hV hf hg hu hv)

/-- **Remark 3**: `L[u] = -\Delta u - \Delta_\infty u` satisfies
`SatisfiesDisjointSuperposition`. -/
theorem satisfiesDisjointSuperposition_laplace_add_inftyLaplace :
    SatisfiesDisjointSuperposition (fun _ ↦ combinedLaplaceOp 1 1 0) :=
  satisfiesDisjointSuperposition_combinedLaplace zero_le_one zero_le_one

/-- **Theorem 1**: disjoint-variable superposition for viscosity subsolutions
of `-\Delta_\infty u = f`. -/
theorem isViscositySubsolutionOn_disjointSum_inftyLaplace {n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (hV : IsOpen V) {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g v : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g V)
    (hu : IsViscositySubsolutionOn U (inftyLaplaceOp f) u)
    (hv : IsViscositySubsolutionOn V (inftyLaplaceOp g) v) :
    IsViscositySubsolutionOn (prodDomain U V) (inftyLaplaceOp (disjointSum f g))
      (disjointSum u v) := by
  simp only [inftyLaplaceOp_eq_combinedLaplaceOp] at hu hv ⊢
  exact isViscositySubsolutionOn_disjointSum_combinedLaplace le_rfl zero_le_one hU hV hf hg hu hv

/-- **Theorem 1**: disjoint-variable superposition for viscosity supersolutions
of `-\Delta_\infty u = f`. -/
theorem isViscositySupersolutionOn_disjointSum_inftyLaplace {n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (hV : IsOpen V) {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g v : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g V)
    (hu : IsViscositySupersolutionOn U (inftyLaplaceOp f) u)
    (hv : IsViscositySupersolutionOn V (inftyLaplaceOp g) v) :
    IsViscositySupersolutionOn (prodDomain U V) (inftyLaplaceOp (disjointSum f g))
      (disjointSum u v) := by
  simp only [inftyLaplaceOp_eq_combinedLaplaceOp] at hu hv ⊢
  exact isViscositySupersolutionOn_disjointSum_combinedLaplace le_rfl zero_le_one hU hV hf hg hu hv

/-- **Theorem 1**: disjoint-variable superposition for viscosity solutions of
`-\Delta_\infty u = f`. -/
theorem isViscositySolutionOn_disjointSum_inftyLaplace {n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (hV : IsOpen V) {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g v : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g V)
    (hu : IsViscositySolutionOn U (inftyLaplaceOp f) u)
    (hv : IsViscositySolutionOn V (inftyLaplaceOp g) v) :
    IsViscositySolutionOn (prodDomain U V) (inftyLaplaceOp (disjointSum f g))
      (disjointSum u v) := by
  rw [isViscositySolutionOn_iff] at hu hv ⊢
  exact ⟨isViscositySubsolutionOn_disjointSum_inftyLaplace hU hV hf hg hu.1 hv.1,
    isViscositySupersolutionOn_disjointSum_inftyLaplace hU hV hf hg hu.2 hv.2⟩

/-- **Theorem 1**: `inftyLaplaceOp 0` satisfies
`SatisfiesDisjointSuperposition`. -/
theorem satisfiesDisjointSuperposition_inftyLaplace :
    SatisfiesDisjointSuperposition (fun _ ↦ inftyLaplaceOp 0) := by
  rw [show (fun d ↦ inftyLaplaceOp (0 : EuclideanSpace ℝ (Fin d) → ℝ)) =
    fun d ↦ combinedLaplaceOp 0 1 0 from funext fun d ↦ inftyLaplaceOp_eq_combinedLaplaceOp _]
  exact satisfiesDisjointSuperposition_combinedLaplace le_rfl zero_le_one

/-- **Remark 2**: disjoint-variable superposition for viscosity subsolutions
of `-\Delta u = f`. -/
theorem isViscositySubsolutionOn_disjointSum_laplace {n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (hV : IsOpen V) {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g v : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g V)
    (hu : IsViscositySubsolutionOn U (laplaceOp f) u)
    (hv : IsViscositySubsolutionOn V (laplaceOp g) v) :
    IsViscositySubsolutionOn (prodDomain U V) (laplaceOp (disjointSum f g)) (disjointSum u v) := by
  simp only [laplaceOp_eq_combinedLaplaceOp] at hu hv ⊢
  exact isViscositySubsolutionOn_disjointSum_combinedLaplace zero_le_one le_rfl hU hV hf hg hu hv

/-- **Remark 2**: disjoint-variable superposition for viscosity supersolutions
of `-\Delta u = f`. -/
theorem isViscositySupersolutionOn_disjointSum_laplace {n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (hV : IsOpen V) {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g v : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g V)
    (hu : IsViscositySupersolutionOn U (laplaceOp f) u)
    (hv : IsViscositySupersolutionOn V (laplaceOp g) v) :
    IsViscositySupersolutionOn (prodDomain U V) (laplaceOp (disjointSum f g))
      (disjointSum u v) := by
  simp only [laplaceOp_eq_combinedLaplaceOp] at hu hv ⊢
  exact isViscositySupersolutionOn_disjointSum_combinedLaplace zero_le_one le_rfl hU hV hf hg hu hv

/-- **Remark 2**: disjoint-variable superposition for viscosity solutions of
`-\Delta u = f`. -/
theorem isViscositySolutionOn_disjointSum_laplace {n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (hV : IsOpen V) {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g v : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g V)
    (hu : IsViscositySolutionOn U (laplaceOp f) u)
    (hv : IsViscositySolutionOn V (laplaceOp g) v) :
    IsViscositySolutionOn (prodDomain U V) (laplaceOp (disjointSum f g)) (disjointSum u v) := by
  rw [isViscositySolutionOn_iff] at hu hv ⊢
  exact ⟨isViscositySubsolutionOn_disjointSum_laplace hU hV hf hg hu.1 hv.1,
    isViscositySupersolutionOn_disjointSum_laplace hU hV hf hg hu.2 hv.2⟩

/-- **Remark 2**: `laplaceOp 0` satisfies
`SatisfiesDisjointSuperposition`. -/
theorem satisfiesDisjointSuperposition_laplace :
    SatisfiesDisjointSuperposition (fun _ ↦ laplaceOp 0) := by
  rw [show (fun d ↦ laplaceOp (0 : EuclideanSpace ℝ (Fin d) → ℝ)) =
    fun d ↦ combinedLaplaceOp 1 0 0 from funext fun d ↦ laplaceOp_eq_combinedLaplaceOp _]
  exact satisfiesDisjointSuperposition_combinedLaplace zero_le_one le_rfl

end DisjointSuperpositionTheorems

private def coordProjCLM {ι : Type*} (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma gradient_coord_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → ℝ} {f' : ℝ} {i : ι} {x : EuclideanSpace ℝ ι} (hf : HasDerivAt f f' (x i)) :
    ∇ (fun y : EuclideanSpace ℝ ι ↦ f (y i)) x = f' • EuclideanSpace.single i 1 := by
  apply ext_inner_right ℝ; intro v
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ f (y i))
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) f').comp
        (coordProjCLM i)) x := hf.hasFDerivAt.comp x (coordProjCLM i).hasFDerivAt
  rw [gradient, InnerProductSpace.toDual_symm_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    show coordProjCLM i v = v i from rfl, real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp [mul_comm]

private lemma hessianOperator_coord_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : ℝ → ℝ} {f'' : ℝ} {i : ι} {x₀ : EuclideanSpace ℝ ι}
    (hf : ∀ᶠ t in 𝓝 (x₀ i), HasDerivAt f (g t) t) (hg : HasDerivAt g f'' (x₀ i))
    (v : EuclideanSpace ℝ ι) :
    TauCeti.hessianOperator (fun y : EuclideanSpace ℝ ι ↦ f (y i)) x₀ v =
      (f'' * v i) • EuclideanSpace.single i 1 := by
  have hgrad_ev : ∇ (fun y : EuclideanSpace ℝ ι ↦ f (y i)) =ᶠ[𝓝 x₀]
      fun y : EuclideanSpace ℝ ι ↦ g (y i) • EuclideanSpace.single i (1 : ℝ) :=
    ((coordProjCLM i).continuous.continuousAt.eventually hf).mono fun _ hy ↦
      gradient_coord_comp hy
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ g (y i))
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) f'').comp
        (coordProjCLM i)) x₀ := hg.hasFDerivAt.comp x₀ (coordProjCLM i).hasFDerivAt
  rw [← TauCeti.fderiv_gradient, hgrad_ev.fderiv_eq,
    (h1.smul_const (EuclideanSpace.single i (1 : ℝ))).fderiv]
  simp [ContinuousLinearMap.smulRight_apply, show coordProjCLM i v = v i from rfl, mul_comm]

private lemma infinityLaplacian_fin1_coord {f g : ℝ → ℝ} {f'' : ℝ}
    {x : EuclideanSpace ℝ (Fin 1)}
    (hf : ∀ t : ℝ, HasDerivAt f (g t) t) (hg : HasDerivAt g f'' (x 0)) :
    TauCeti.PDE.infinityLaplacian (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) x =
      f'' * (g (x 0)) ^ 2 := by
  have hgrad := gradient_coord_comp (hf (x 0))
  have hgrad0 : ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) x 0 = g (x 0) := by rw [hgrad]; simp
  rw [TauCeti.PDE.infinityLaplacian_def, hessianOperator_coord_comp (.of_forall hf) hg, hgrad0,
    hgrad, real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left]
  simp [sq]; ring

private lemma laplacian_fin1_coord {f g : ℝ → ℝ} {f'' : ℝ}
    {x : EuclideanSpace ℝ (Fin 1)}
    (hf : ∀ t : ℝ, HasDerivAt f (g t) t) (hg : HasDerivAt g f'' (x 0)) :
    TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 1))
      (TauCeti.hessianOperator (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) x) = f'' := by
  rw [TauCeti.traceCLM_apply,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 1) ℝ),
    Fin.sum_univ_one]
  simp only [ContinuousLinearMap.coe_coe, EuclideanSpace.basisFun_apply]
  rw [hessianOperator_coord_comp (.of_forall hf) hg, real_inner_smul_right,
    EuclideanSpace.inner_single_left]
  simp

/-! ### Section 3: Remark 1 — Hong–Feng Pointwise Notion (`2509010Revision.tex:367-384`) -/

section HongFengPointwise

/-- Pointwise viscosity subsolution at a single point `x₀` in the sense of Hong--Feng
(`2509010Revision.tex:372`, `\cite[Definition 1]{HF}`). -/
def IsPointwiseSubsolutionAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Ω : Set E) (x₀ : E) (L : E → E → (E →L[ℝ] E) → ℝ)
    (u : E → ℝ) : Prop :=
  UpperSemicontinuousOn u Ω ∧
    ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω → IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀ →
      L x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ 0

/-- Definitional unfolding of `IsPointwiseSubsolutionAt`. -/
theorem isPointwiseSubsolutionAt_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (Ω : Set E) (x₀ : E)
    (L : E → E → (E →L[ℝ] E) → ℝ) (u : E → ℝ) :
    IsPointwiseSubsolutionAt Ω x₀ L u =
      (UpperSemicontinuousOn u Ω ∧
        ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω → IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀ →
          L x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ 0) := by
  rw [IsPointwiseSubsolutionAt]

@[simp, grind =]
theorem isPointwiseSubsolutionAt_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {x₀ : E}
    {L : E → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ} :
    IsPointwiseSubsolutionAt Ω x₀ L u ↔
      UpperSemicontinuousOn u Ω ∧
        ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω → IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀ →
          L x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ 0 := by
  rw [isPointwiseSubsolutionAt_def]

/-- Every usual viscosity subsolution on `Ω` is a pointwise subsolution at every `x₀ ∈ Ω`. -/
theorem IsViscositySubsolutionOn.isPointwiseSubsolutionAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {x₀ : E}
    {L : E → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ}
    (hu : IsViscositySubsolutionOn Ω L u) (hx₀ : x₀ ∈ Ω) :
    IsPointwiseSubsolutionAt Ω x₀ L u := by
  rw [isViscositySubsolutionOn_iff] at hu
  exact isPointwiseSubsolutionAt_iff.mpr ⟨hu.1, hu.2 x₀ hx₀⟩

/-- Pointwise viscosity supersolution at a single point `x₀` in the sense of Hong--Feng
(`2509010Revision.tex:383`, `\cite[Definition 1]{HF}`). -/
def IsPointwiseSupersolutionAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Ω : Set E) (x₀ : E) (L : E → E → (E →L[ℝ] E) → ℝ)
    (u : E → ℝ) : Prop :=
  LowerSemicontinuousOn u Ω ∧
    ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω → IsLocalMinOn (fun x ↦ u x - φ x) Ω x₀ →
      0 ≤ L x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀)

/-- Definitional unfolding of `IsPointwiseSupersolutionAt`. -/
theorem isPointwiseSupersolutionAt_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (Ω : Set E) (x₀ : E)
    (L : E → E → (E →L[ℝ] E) → ℝ) (u : E → ℝ) :
    IsPointwiseSupersolutionAt Ω x₀ L u =
      (LowerSemicontinuousOn u Ω ∧
        ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω → IsLocalMinOn (fun x ↦ u x - φ x) Ω x₀ →
          0 ≤ L x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀)) := by
  rw [IsPointwiseSupersolutionAt]

@[simp, grind =]
theorem isPointwiseSupersolutionAt_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {x₀ : E}
    {L : E → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ} :
    IsPointwiseSupersolutionAt Ω x₀ L u ↔
      LowerSemicontinuousOn u Ω ∧
        ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω → IsLocalMinOn (fun x ↦ u x - φ x) Ω x₀ →
          0 ≤ L x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀) := by
  rw [isPointwiseSupersolutionAt_def]

/-- Every usual viscosity supersolution on `Ω` is a pointwise supersolution at every `x₀ ∈ Ω`. -/
theorem IsViscositySupersolutionOn.isPointwiseSupersolutionAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {x₀ : E}
    {L : E → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ}
    (hu : IsViscositySupersolutionOn Ω L u) (hx₀ : x₀ ∈ Ω) :
    IsPointwiseSupersolutionAt Ω x₀ L u := by
  rw [isViscositySupersolutionOn_iff] at hu
  exact isPointwiseSupersolutionAt_iff.mpr ⟨hu.1, hu.2 x₀ hx₀⟩

private lemma upperSemicontinuousOn_neg_iff_pt {E : Type*} [TopologicalSpace E]
    {Ω : Set E} {u : E → ℝ} :
    UpperSemicontinuousOn (-u) Ω ↔ LowerSemicontinuousOn u Ω := by
  simp only [UpperSemicontinuousOn, LowerSemicontinuousOn]
  constructor
  · intro h x hx y hy
    have hy' : (-u) x < -y := by simp only [Pi.neg_apply]; linarith
    exact (h x hx (-y) hy').mono fun z hz ↦ by simp only [Pi.neg_apply] at hz; linarith
  · intro h x hx y hy
    have hy' : -y < u x := by simp only [Pi.neg_apply] at hy; linarith
    exact (h x hx (-y) hy').mono fun z hz ↦ by simp only [Pi.neg_apply]; linarith

private lemma gradient_neg_eq_pt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (x : E) :
    ∇ (-φ) x = -∇ φ x := by
  simp only [gradient, fderiv_neg, map_neg]

private lemma hessianOperator_neg_eq_pt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (x : E) :
    TauCeti.hessianOperator (-φ) x = -TauCeti.hessianOperator φ x := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    show ∇ (-φ) = -∇ φ from funext fun _ ↦ gradient_neg_eq_pt φ _, fderiv_neg]

/-- Negation duality between pointwise viscosity supersolutions of `L` and pointwise viscosity
subsolutions of `(x, p, X) ↦ -L x (-p) (-X)`. -/
theorem isPointwiseSupersolutionAt_iff_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {x₀ : E}
    {L : E → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ} :
    IsPointwiseSupersolutionAt Ω x₀ L u ↔
      IsPointwiseSubsolutionAt Ω x₀ (fun x p X ↦ -L x (-p) (-X)) (-u) := by
  rw [isPointwiseSupersolutionAt_iff, isPointwiseSubsolutionAt_iff,
    upperSemicontinuousOn_neg_iff_pt]
  refine and_congr_right fun _ ↦ ⟨fun h φ hφ hmax ↦ ?_, fun h φ hφ hmin ↦ ?_⟩
  · have hmin : IsLocalMinOn (fun x ↦ u x - (-φ x)) Ω x₀ := by
      have heq : (fun x ↦ u x - (-φ x)) = fun x ↦ -((-u) x - φ x) := by ext x; simp; ring
      rw [heq]; exact hmax.neg
    have h0 := h (-φ) hφ.neg hmin
    rw [gradient_neg_eq_pt, hessianOperator_neg_eq_pt] at h0
    exact neg_nonpos.mpr h0
  · have hmax : IsLocalMaxOn (fun x ↦ (-u) x - (-φ x)) Ω x₀ := by
      have heq : (fun x ↦ (-u) x - (-φ x)) = fun x ↦ -(u x - φ x) := by ext x; simp; ring
      rw [heq]; exact hmin.neg
    have h0 := h (-φ) hφ.neg hmax
    rw [gradient_neg_eq_pt, hessianOperator_neg_eq_pt, neg_neg, neg_neg] at h0
    exact neg_nonpos.mp h0

/-- Pointwise viscosity solution at a single point `x₀` in the sense of Hong--Feng
(`2509010Revision.tex:383`, `\cite[Definition 1]{HF}`). -/
def IsPointwiseSolutionAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Ω : Set E) (x₀ : E) (L : E → E → (E →L[ℝ] E) → ℝ)
    (u : E → ℝ) : Prop :=
  IsPointwiseSubsolutionAt Ω x₀ L u ∧ IsPointwiseSupersolutionAt Ω x₀ L u

/-- Definitional unfolding of `IsPointwiseSolutionAt`. -/
theorem isPointwiseSolutionAt_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (Ω : Set E) (x₀ : E)
    (L : E → E → (E →L[ℝ] E) → ℝ) (u : E → ℝ) :
    IsPointwiseSolutionAt Ω x₀ L u =
      (IsPointwiseSubsolutionAt Ω x₀ L u ∧ IsPointwiseSupersolutionAt Ω x₀ L u) := by
  rw [IsPointwiseSolutionAt]

@[simp, grind =]
theorem isPointwiseSolutionAt_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {x₀ : E}
    {L : E → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ} :
    IsPointwiseSolutionAt Ω x₀ L u ↔
      IsPointwiseSubsolutionAt Ω x₀ L u ∧ IsPointwiseSupersolutionAt Ω x₀ L u := by
  rw [isPointwiseSolutionAt_def]

/-- Every usual viscosity solution on `Ω` is a pointwise solution at every `x₀ ∈ Ω`. -/
theorem IsViscositySolutionOn.isPointwiseSolutionAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {x₀ : E}
    {L : E → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ}
    (hu : IsViscositySolutionOn Ω L u) (hx₀ : x₀ ∈ Ω) :
    IsPointwiseSolutionAt Ω x₀ L u := by
  rw [isViscositySolutionOn_iff] at hu
  exact isPointwiseSolutionAt_iff.mpr
    ⟨hu.1.isPointwiseSubsolutionAt hx₀, hu.2.isPointwiseSupersolutionAt hx₀⟩

private lemma isPointwiseSubsolutionAt_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    {L : E → E → (E →L[ℝ] E) → ℝ} (hL : IsEllipticOp L) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hle : L x₀ (∇ u x₀) (TauCeti.hessianOperator u x₀) ≤ 0) :
    IsPointwiseSubsolutionAt Ω x₀ L u := by
  refine isPointwiseSubsolutionAt_iff.mpr ⟨hu.continuousOn.upperSemicontinuousOn,
    fun φ hφ hmax ↦ ?_⟩
  have hu_at := hu.contDiffAt (hΩ.mem_nhds hx₀); have hφ_at := hφ.contDiffAt (hΩ.mem_nhds hx₀)
  set c : ℝ := u x₀ - φ x₀; set ψ : E → ℝ := fun y ↦ φ y + c
  have htouch : TauCeti.PDE.TouchesFromAboveOn Ω u ψ x₀ :=
    TauCeti.PDE.touchesFromAboveOn_iff.mpr
      ⟨hx₀, by simp [ψ, c], Filter.Eventually.mono hmax fun y hy ↦ by dsimp only [ψ, c]; linarith⟩
  obtain ⟨hgrad, hhess⟩ := TauCeti.PDE.eq_gradient_and_le_hessianOperator_of_mem_upperSemijet hΩ
    hu_at (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn (hφ_at.add contDiffAt_const) htouch)
  rw [show ∇ ψ x₀ = ∇ φ x₀ by simp only [ψ, gradient, fderiv_add_const]] at hgrad
  rw [show TauCeti.hessianOperator ψ x₀ = TauCeti.hessianOperator φ x₀ by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
      show ∇ ψ = ∇ φ from funext fun _ ↦ by simp only [ψ, gradient, fderiv_add_const]]] at hhess
  exact (isEllipticOp_iff.mp hL x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀)
    (TauCeti.hessianOperator u x₀) hφ_at.isSelfAdjoint_hessianOperator.isSymmetric
    hu_at.isSelfAdjoint_hessianOperator.isSymmetric hhess).trans (hgrad ▸ hle)

private lemma isPointwiseSupersolutionAt_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    {L : E → E → (E →L[ℝ] E) → ℝ} (hL : IsEllipticOp L) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hge : 0 ≤ L x₀ (∇ u x₀) (TauCeti.hessianOperator u x₀)) :
    IsPointwiseSupersolutionAt Ω x₀ L u := by
  rw [isPointwiseSupersolutionAt_iff_neg]
  refine isPointwiseSubsolutionAt_of_contDiffOn hΩ hx₀ hL.neg_dual hu.neg ?_
  rw [gradient_neg_eq_pt, hessianOperator_neg_eq_pt, neg_neg, neg_neg]
  exact neg_nonpos.mpr hge

/-- Hong--Feng counterexample function `u(x) = x + x² / 2` on `ℝ`
(`2509010Revision.tex:375--377`). -/
def hongFengU (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0 + (x 0) ^ 2 / 2

/-- Definitional unfolding of `hongFengU`. -/
theorem hongFengU_def (x : EuclideanSpace ℝ (Fin 1)) :
    hongFengU x = x 0 + (x 0) ^ 2 / 2 := by rw [hongFengU]

@[simp, grind =]
theorem hongFengU_apply (x : EuclideanSpace ℝ (Fin 1)) :
    hongFengU x = x 0 + (x 0) ^ 2 / 2 := by rw [hongFengU_def]

/-- Hong--Feng counterexample function `v(x) = -x + x² / 2` on `ℝ`
(`2509010Revision.tex:375--377`). -/
def hongFengV (x : EuclideanSpace ℝ (Fin 1)) : ℝ := -x 0 + (x 0) ^ 2 / 2

/-- Definitional unfolding of `hongFengV`. -/
theorem hongFengV_def (x : EuclideanSpace ℝ (Fin 1)) :
    hongFengV x = -x 0 + (x 0) ^ 2 / 2 := by rw [hongFengV]

@[simp, grind =]
theorem hongFengV_apply (x : EuclideanSpace ℝ (Fin 1)) :
    hongFengV x = -x 0 + (x 0) ^ 2 / 2 := by rw [hongFengV_def]

private lemma contDiff_hongFengFn (s : ℝ) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ s * x 0 + (x 0) ^ 2 / 2) :=
  let hp := (coordProjCLM (ι := Fin 1) 0).contDiff (n := 2)
  (hp.const_smul s).add ((hp.pow 2).div_const 2)

private lemma infinityLaplacian_hongFengFn (s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.PDE.infinityLaplacian
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ s * y 0 + (y 0) ^ 2 / 2) x = (s + x 0) ^ 2 := by
  rw [infinityLaplacian_fin1_coord (f := fun t : ℝ ↦ s * t + t ^ 2 / 2) (g := fun t : ℝ ↦ s + t)
    (f'' := 1) (x := x)
    (fun t ↦ by
      have hd := ((hasDerivAt_id t).const_mul s).fun_add ((hasDerivAt_pow 2 t).div_const 2)
      simp only [id_eq] at hd; convert hd using 1; ring)
    (by simpa using (hasDerivAt_id (x 0)).const_add s)]
  ring

private lemma not_isViscositySubsolutionOn_hongFengFn {s : ℝ} (hs : s ^ 2 = 1)
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsOpen Ω)
    (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω) :
    ¬ IsViscositySubsolutionOn Ω (inftyLaplaceOp (fun _ ↦ -1))
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ s * x 0 + (x 0) ^ 2 / 2) := by
  intro hsub; obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ 0 h0
  let r : ℝ := min (1 / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ)
  have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-s * r)
  have hnorm_s : |s| = 1 := sq_eq_one_iff.mp hs |>.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  have hx_mem : x ∈ Ω := hball <| by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖EuclideanSpace.single 0 (-s * r)‖ < δ
    rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_mul, abs_neg, hnorm_s,
      one_mul, abs_of_pos hr_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have hle := (isViscositySubsolutionOn_iff.mp hsub).2 x hx_mem _
    (contDiff_hongFengFn s).contDiffOn (by simp only [sub_self]; exact isLocalMaxOn_const)
  rw [inftyLaplaceOp_hessianOperator, infinityLaplacian_hongFengFn,
    show x 0 = -s * r by simp [x], show (s + -s * r) ^ 2 = (1 - r) ^ 2 by
      calc (s + -s * r) ^ 2 = s ^ 2 * (1 - r) ^ 2 := by ring
        _ = (1 - r) ^ 2 := by rw [hs, one_mul]] at hle
  nlinarith

/-- `hongFengU` is a pointwise viscosity subsolution of `-\Delta_\infty u(0) ≤ -1` on any open
set `Ω` containing `0` (`2509010Revision.tex:377`). -/
theorem isPointwiseSubsolutionAt_hongFengU {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω) :
    IsPointwiseSubsolutionAt Ω 0 (inftyLaplaceOp (fun _ ↦ -1)) hongFengU := by
  rw [show hongFengU = fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 * x 0 + (x 0) ^ 2 / 2 by
    ext x; simp [hongFengU_apply]]
  refine isPointwiseSubsolutionAt_of_contDiffOn hΩ h0 (isEllipticOp_inftyLaplaceOp _)
    (contDiff_hongFengFn 1).contDiffOn ?_
  rw [inftyLaplaceOp_hessianOperator, infinityLaplacian_hongFengFn]; simp

/-- `hongFengV` is a pointwise viscosity subsolution of `-\Delta_\infty v(0) ≤ -1` on any open
set `Ω` containing `0` (`2509010Revision.tex:377`). -/
theorem isPointwiseSubsolutionAt_hongFengV {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω) :
    IsPointwiseSubsolutionAt Ω 0 (inftyLaplaceOp (fun _ ↦ -1)) hongFengV := by
  rw [show hongFengV = fun x : EuclideanSpace ℝ (Fin 1) ↦ (-1) * x 0 + (x 0) ^ 2 / 2 by
    ext x; simp [hongFengV_apply]]
  refine isPointwiseSubsolutionAt_of_contDiffOn hΩ h0 (isEllipticOp_inftyLaplaceOp _)
    (contDiff_hongFengFn (-1)).contDiffOn ?_
  rw [inftyLaplaceOp_hessianOperator, infinityLaplacian_hongFengFn]; simp

/-- `hongFengU` is a pointwise viscosity supersolution of `-\Delta_\infty u(0) ≥ -1` on any open
set `Ω` containing `0` (`2509010Revision.tex:383`). -/
theorem isPointwiseSupersolutionAt_hongFengU {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω) :
    IsPointwiseSupersolutionAt Ω 0 (inftyLaplaceOp (fun _ ↦ -1)) hongFengU := by
  rw [show hongFengU = fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 * x 0 + (x 0) ^ 2 / 2 by
    ext x; simp [hongFengU_apply]]
  refine isPointwiseSupersolutionAt_of_contDiffOn hΩ h0 (isEllipticOp_inftyLaplaceOp _)
    (contDiff_hongFengFn 1).contDiffOn ?_
  rw [inftyLaplaceOp_hessianOperator, infinityLaplacian_hongFengFn]; simp

/-- `hongFengV` is a pointwise viscosity supersolution of `-\Delta_\infty v(0) ≥ -1` on any open
set `Ω` containing `0` (`2509010Revision.tex:383`). -/
theorem isPointwiseSupersolutionAt_hongFengV {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω) :
    IsPointwiseSupersolutionAt Ω 0 (inftyLaplaceOp (fun _ ↦ -1)) hongFengV := by
  rw [show hongFengV = fun x : EuclideanSpace ℝ (Fin 1) ↦ (-1) * x 0 + (x 0) ^ 2 / 2 by
    ext x; simp [hongFengV_apply]]
  refine isPointwiseSupersolutionAt_of_contDiffOn hΩ h0 (isEllipticOp_inftyLaplaceOp _)
    (contDiff_hongFengFn (-1)).contDiffOn ?_
  rw [inftyLaplaceOp_hessianOperator, infinityLaplacian_hongFengFn]; simp

/-- `hongFengU` is a pointwise viscosity solution of `-\Delta_\infty u(0) = -1` on any open set `Ω`
containing `0` (`2509010Revision.tex:383`). -/
theorem isPointwiseSolutionAt_hongFengU {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω) :
    IsPointwiseSolutionAt Ω 0 (inftyLaplaceOp (fun _ ↦ -1)) hongFengU :=
  isPointwiseSolutionAt_iff.mpr
    ⟨isPointwiseSubsolutionAt_hongFengU hΩ h0, isPointwiseSupersolutionAt_hongFengU hΩ h0⟩

/-- `hongFengV` is a pointwise viscosity solution of `-\Delta_\infty v(0) = -1` on any open set `Ω`
containing `0` (`2509010Revision.tex:383`). -/
theorem isPointwiseSolutionAt_hongFengV {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω) :
    IsPointwiseSolutionAt Ω 0 (inftyLaplaceOp (fun _ ↦ -1)) hongFengV :=
  isPointwiseSolutionAt_iff.mpr
    ⟨isPointwiseSubsolutionAt_hongFengV hΩ h0, isPointwiseSupersolutionAt_hongFengV hΩ h0⟩

/-- `hongFengU + hongFengV` fails to be a pointwise viscosity subsolution of
`-\Delta_\infty(u + v)(0) ≤ -2` (`2509010Revision.tex:381`). -/
theorem not_isPointwiseSubsolutionAt_hongFengU_add_hongFengV
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} :
    ¬ IsPointwiseSubsolutionAt Ω 0 (inftyLaplaceOp (fun _ ↦ -2)) (hongFengU + hongFengV) := by
  intro hsub
  have hfun : hongFengU + hongFengV = fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2 := by
    ext y; simp [hongFengU_apply, hongFengV_apply]; ring
  have hle := (isPointwiseSubsolutionAt_iff.mp hsub).2 (hongFengU + hongFengV)
    (by rw [hfun]; exact (((coordProjCLM (ι := Fin 1) 0).contDiff (n := 2)).pow 2).contDiffOn)
    (by simp only [sub_self]; exact isLocalMaxOn_const)
  rw [inftyLaplaceOp_hessianOperator, hfun, infinityLaplacian_fin1_coord
    (f := fun t : ℝ ↦ t ^ 2) (g := fun t : ℝ ↦ 2 * t) (f'' := 2)
    (fun t ↦ by simpa using hasDerivAt_pow 2 t)
    (by simpa using (hasDerivAt_id ((0 : EuclideanSpace ℝ (Fin 1)) 0)).const_mul (2 : ℝ))] at hle
  simp at hle; norm_num at hle

/-- **Strict viscosity inequality (`2509010Revision.tex:381`)**: for any open set `Ω` containing
`0` and any test function `φ ∈ C²(Ω)` such that `(hongFengU + hongFengV) - φ` attains either a
local maximum or a local minimum on `Ω` at `0`, we have `-\Delta_\infty φ(0) = 0 > -2`. -/
theorem strict_visc_ineq_hongFengU_add_hongFengV {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω)
    {φ : EuclideanSpace ℝ (Fin 1) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω)
    (hext : IsLocalMaxOn (fun x ↦ (hongFengU + hongFengV) x - φ x) Ω 0 ∨
      IsLocalMinOn (fun x ↦ (hongFengU + hongFengV) x - φ x) Ω 0) :
    -TauCeti.PDE.infinityLaplacian φ 0 = 0 ∧ -2 < -TauCeti.PDE.infinityLaplacian φ 0 := by
  have hfun : hongFengU + hongFengV = fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2 := by
    ext y; simp [hongFengU_apply, hongFengV_apply]; ring
  have hgrad_sum : ∇ (hongFengU + hongFengV) 0 = 0 := by
    rw [hfun, gradient_coord_comp (f := fun t : ℝ ↦ t ^ 2) (f' := 2 * (0 : ℝ))
      (by simpa using hasDerivAt_pow 2 ((0 : EuclideanSpace ℝ (Fin 1)) 0))]
    simp
  have hdiff_sum : DifferentiableAt ℝ (hongFengU + hongFengV) 0 := by
    rw [hfun]
    exact ((coordProjCLM (ι := Fin 1) 0).differentiableAt.pow 2)
  have hdiff_φ : DifferentiableAt ℝ φ 0 :=
    (hφ.contDiffAt (hΩ.mem_nhds h0)).differentiableAt (by simp)
  have hfderiv_eq : fderiv ℝ ((hongFengU + hongFengV) - φ) 0 = 0 :=
    hext.elim
      (fun hmax ↦ (hmax.isLocalMax (hΩ.mem_nhds h0)).fderiv_eq_zero)
      (fun hmin ↦ (hmin.isLocalMin (hΩ.mem_nhds h0)).fderiv_eq_zero)
  have hfderiv_sub : fderiv ℝ ((hongFengU + hongFengV) - φ) 0 =
      fderiv ℝ (hongFengU + hongFengV) 0 - fderiv ℝ φ 0 :=
    fderiv_sub hdiff_sum hdiff_φ
  have hgrad_φ : ∇ φ 0 = 0 := by
    have hf : fderiv ℝ φ 0 = fderiv ℝ (hongFengU + hongFengV) 0 := sub_eq_zero.mp
      (hfderiv_sub ▸ hfderiv_eq) |>.symm
    have hgrad_eq : ∇ φ 0 = ∇ (hongFengU + hongFengV) 0 := by
      simp only [gradient, hf]
    rw [hgrad_eq, hgrad_sum]
  rw [TauCeti.PDE.infinityLaplacian_def, hgrad_φ, map_zero, inner_zero_left, neg_zero]
  exact ⟨rfl, by norm_num⟩

/-- `hongFengU` is NOT a usual domain viscosity subsolution of `-\Delta_\infty u = -1` on any
open set `Ω` containing `0` (`2509010Revision.tex:383`). -/
theorem not_isViscositySubsolutionOn_hongFengU {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω) :
    ¬ IsViscositySubsolutionOn Ω (inftyLaplaceOp (fun _ ↦ -1)) hongFengU := by
  rw [show hongFengU = fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 * x 0 + (x 0) ^ 2 / 2 by
    ext x; simp [hongFengU_apply]]
  exact not_isViscositySubsolutionOn_hongFengFn (s := 1) (by norm_num) hΩ h0

/-- `hongFengV` is NOT a usual domain viscosity subsolution of `-\Delta_\infty v = -1` on any
open set `Ω` containing `0` (`2509010Revision.tex:383`). -/
theorem not_isViscositySubsolutionOn_hongFengV {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω) :
    ¬ IsViscositySubsolutionOn Ω (inftyLaplaceOp (fun _ ↦ -1)) hongFengV := by
  rw [show hongFengV = fun x : EuclideanSpace ℝ (Fin 1) ↦ (-1) * x 0 + (x 0) ^ 2 / 2 by
    ext x; simp [hongFengV_apply]]
  exact not_isViscositySubsolutionOn_hongFengFn (s := -1) (by norm_num) hΩ h0

/-- Complete Remark 1 witness on `Ω = B(0, 1) ⊂ ℝ¹` (`2509010Revision.tex:367-384`):
`hongFengU` and `hongFengV` are pointwise viscosity solutions of `-\Delta_\infty u(0) = -1` and
`-\Delta_\infty v(0) = -1` at `0`, yet `hongFengU + hongFengV` fails to be a pointwise subsolution
(or pointwise solution) of `-\Delta_\infty(u + v)(0) ≤ -2`, satisfies the strict viscosity
inequality `-\Delta_\infty φ(0) = 0 > -2` for all touching `C²(Ω)` test functions, and neither
`hongFengU` nor `hongFengV` is a usual viscosity subsolution (or solution) on `Ω`. -/
theorem hongFeng_remark1_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    IsOpen Ω ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω ∧
      IsPointwiseSolutionAt Ω 0 (inftyLaplaceOp (fun _ ↦ -1)) hongFengU ∧
      IsPointwiseSolutionAt Ω 0 (inftyLaplaceOp (fun _ ↦ -1)) hongFengV ∧
      ¬ IsPointwiseSubsolutionAt Ω 0 (inftyLaplaceOp (fun _ ↦ -2)) (hongFengU + hongFengV) ∧
      ¬ IsPointwiseSolutionAt Ω 0 (inftyLaplaceOp (fun _ ↦ -2)) (hongFengU + hongFengV) ∧
      (∀ φ : EuclideanSpace ℝ (Fin 1) → ℝ, ContDiffOn ℝ 2 φ Ω →
        (IsLocalMaxOn (fun x ↦ (hongFengU + hongFengV) x - φ x) Ω 0 ∨
          IsLocalMinOn (fun x ↦ (hongFengU + hongFengV) x - φ x) Ω 0) →
        -TauCeti.PDE.infinityLaplacian φ 0 = 0 ∧ -2 < -TauCeti.PDE.infinityLaplacian φ 0) ∧
      ¬ IsViscositySubsolutionOn Ω (inftyLaplaceOp (fun _ ↦ -1)) hongFengU ∧
      ¬ IsViscositySolutionOn Ω (inftyLaplaceOp (fun _ ↦ -1)) hongFengU ∧
      ¬ IsViscositySubsolutionOn Ω (inftyLaplaceOp (fun _ ↦ -1)) hongFengV ∧
      ¬ IsViscositySolutionOn Ω (inftyLaplaceOp (fun _ ↦ -1)) hongFengV := by
  have hΩ : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := isOpen_ball
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    Metric.mem_ball_self zero_lt_one
  refine ⟨hΩ, h0,
    isPointwiseSolutionAt_hongFengU hΩ h0,
    isPointwiseSolutionAt_hongFengV hΩ h0,
    not_isPointwiseSubsolutionAt_hongFengU_add_hongFengV,
    fun hsol ↦ not_isPointwiseSubsolutionAt_hongFengU_add_hongFengV
      (isPointwiseSolutionAt_iff.mp hsol).1,
    fun _ hφ hext ↦ strict_visc_ineq_hongFengU_add_hongFengV hΩ h0 hφ hext,
    not_isViscositySubsolutionOn_hongFengU hΩ h0,
    fun hsol ↦ not_isViscositySubsolutionOn_hongFengU hΩ h0
      (isViscositySolutionOn_iff.mp hsol).1,
    not_isViscositySubsolutionOn_hongFengV hΩ h0,
    fun hsol ↦ not_isViscositySubsolutionOn_hongFengV hΩ h0
      (isViscositySolutionOn_iff.mp hsol).1⟩

end HongFengPointwise

/-! ### Section 4: Non-Degenerate Joint Non-Vacuity Witnesses -/

section Witnesses

private lemma contDiffOn_quadratic_fin1 (a b : ℝ) (U : Set (EuclideanSpace ℝ (Fin 1))) :
    ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ a * (x 0) ^ 2 + b * x 0) U := by
  let hp := (coordProjCLM (ι := Fin 1) 0).contDiff (n := 2)
  exact (((hp.pow 2).const_smul a).add (hp.const_smul b)).contDiffOn

private lemma isViscositySolutionOn_quadratic_fin1 {c d a b : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U) :
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ a * (x 0) ^ 2 + b * x 0
    let f : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ c * (-2 * a) + d * (-2 * a * (2 * a * x 0 + b) ^ 2)
    IsViscositySolutionOn U (combinedLaplaceOp c d f) u := by
  intro u f
  have hu : ContDiffOn ℝ 2 u U := contDiffOn_quadratic_fin1 a b U
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ a * s ^ 2 + b * s) (2 * a * t + b) t := fun t ↦ by
    have h1 := ((hasDerivAt_pow 2 t).const_mul a).fun_add ((hasDerivAt_id t).const_mul b)
    simp only [id_eq] at h1
    convert h1 using 1; ring
  have hderiv2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * a * s + b) (2 * a) t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul (2 * a) |>.add_const b
  have hval : ∀ x ∈ U, combinedLaplaceOp c d f x (∇ u x) (TauCeti.hessianOperator u x) = 0 := by
    intro x _
    rw [combinedLaplaceOp_apply, ← TauCeti.PDE.infinityLaplacian_def]
    have htr : TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 1)) (TauCeti.hessianOperator u x) =
      2 * a :=
      laplacian_fin1_coord hderiv (hderiv2 (x 0))
    have hinf : TauCeti.PDE.infinityLaplacian u x = 2 * a * (2 * a * x 0 + b) ^ 2 :=
      infinityLaplacian_fin1_coord hderiv (hderiv2 (x 0))
    rw [htr, hinf]
    simp only [f]
    ring
  exact isViscositySolutionOn_iff.mpr
    ⟨isViscositySubsolutionOn_of_contDiffOn hU (isEllipticOp_combinedLaplaceOp hc hd f) hu
      (fun x hx ↦ le_of_eq (hval x hx)),
     isViscositySupersolutionOn_of_contDiffOn hU (isEllipticOp_combinedLaplaceOp hc hd f) hu
      (fun x hx ↦ ge_of_eq (hval x hx))⟩

/-- Joint non-vacuity witness for Theorem 1 (`isViscositySolutionOn_disjointSum_inftyLaplace` and
`satisfiesDisjointSuperposition_inftyLaplace`): on `U = V = B(0, 1) ⊂ ℝ¹`, `u(x) = x₀`,
`v(y) = 2 y₀`, `f = 0`, `g = 0` satisfy all hypotheses and conclusions of Theorem 1. -/
theorem isViscositySolutionOn_disjointSum_inftyLaplace_witness :
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let V : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ 2 * y 0
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := 0
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := 0
    IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      ContinuousOn f U ∧ ContinuousOn g V ∧
      IsViscositySolutionOn U (inftyLaplaceOp f) u ∧
      IsViscositySolutionOn V (inftyLaplaceOp g) v ∧
      IsViscositySolutionOn (prodDomain U V) (inftyLaplaceOp (disjointSum f g))
        (disjointSum u v) ∧
      SatisfiesDisjointSuperposition (fun _ ↦ inftyLaplaceOp 0) := by
  have hU : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := isOpen_ball
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    Metric.mem_ball_self zero_lt_one
  have hu_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ 0 * (x 0) ^ 2 + 1 * x 0 := by ext x; ring
  have hv_eq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ 2 * y 0) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ 0 * (y 0) ^ 2 + 2 * y 0 := by ext y; ring
  have hf_eq : (0 : EuclideanSpace ℝ (Fin 1) → ℝ) =
      fun x ↦ (0 : ℝ) * (-2 * 0) + 1 * (-2 * 0 * (2 * 0 * x 0 + 1) ^ 2) := by ext x; simp
  have hg_eq : (0 : EuclideanSpace ℝ (Fin 1) → ℝ) =
      fun y ↦ (0 : ℝ) * (-2 * 0) + 1 * (-2 * 0 * (2 * 0 * y 0 + 2) ^ 2) := by ext y; simp
  have hu : IsViscositySolutionOn (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (inftyLaplaceOp 0) (fun x ↦ x 0) := by
    rw [inftyLaplaceOp_eq_combinedLaplaceOp, hu_eq, hf_eq]
    exact isViscositySolutionOn_quadratic_fin1 le_rfl zero_le_one hU
  have hv : IsViscositySolutionOn (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (inftyLaplaceOp 0) (fun y ↦ 2 * y 0) := by
    rw [inftyLaplaceOp_eq_combinedLaplaceOp, hv_eq, hg_eq]
    exact isViscositySolutionOn_quadratic_fin1 le_rfl zero_le_one hU
  exact ⟨hU, hU, ⟨0, h0⟩, ⟨0, h0⟩, continuousOn_const, continuousOn_const, hu, hv,
    isViscositySolutionOn_disjointSum_inftyLaplace hU hU continuousOn_const continuousOn_const
      hu hv,
    satisfiesDisjointSuperposition_inftyLaplace⟩

/-- Joint non-vacuity witness for Remark 2 (`isViscositySolutionOn_disjointSum_laplace` and
`satisfiesDisjointSuperposition_laplace`): on `U = V = B(0, 1) ⊂ ℝ¹`, `u(x) = x₀² / 2`,
`v(y) = y₀² / 2`, `f = -1`, `g = -1` satisfy all hypotheses and conclusions of Remark 2. -/
theorem isViscositySolutionOn_disjointSum_laplace_witness :
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let V : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y 0) ^ 2
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ -1
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ -1
    IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      ContinuousOn f U ∧ ContinuousOn g V ∧
      IsViscositySolutionOn U (laplaceOp f) u ∧
      IsViscositySolutionOn V (laplaceOp g) v ∧
      IsViscositySolutionOn (prodDomain U V) (laplaceOp (disjointSum f g)) (disjointSum u v) ∧
      SatisfiesDisjointSuperposition (fun _ ↦ laplaceOp 0) := by
  have hU : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := isOpen_ball
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    Metric.mem_ball_self zero_lt_one
  have hu_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (x 0) ^ 2) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + 0 * x 0 := by ext x; ring
  have hf_eq : (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (-1 : ℝ)) =
      fun x ↦ (1 : ℝ) * (-2 * (1 / 2 : ℝ)) + 0 * (-2 * (1 / 2 : ℝ) * (2 * (1 / 2 : ℝ) * x 0 +
        0) ^ 2) := by
    ext x; ring
  have hu : IsViscositySolutionOn (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (laplaceOp (fun _ ↦ -1)) (fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2) := by
    rw [laplaceOp_eq_combinedLaplaceOp, hu_eq, hf_eq]
    exact isViscositySolutionOn_quadratic_fin1 zero_le_one le_rfl hU
  exact ⟨hU, hU, ⟨0, h0⟩, ⟨0, h0⟩, continuousOn_const, continuousOn_const, hu, hu,
    isViscositySolutionOn_disjointSum_laplace hU hU continuousOn_const continuousOn_const hu hu,
    satisfiesDisjointSuperposition_laplace⟩

/-- Joint non-vacuity witness for Remark 3 (`isViscositySolutionOn_disjointSum_combinedLaplace`
with `a = 1, b = 1`): on `U = V = B(0, 1) ⊂ ℝ¹`, `u(x) = x₀² / 2 + x₀`, `v(y) = y₀² / 2 + 2 y₀`,
`f(x) = -1 - (x₀ + 1)²`, `g(y) = -1 - (y₀ + 2)²` have non-vanishing gradient and Hessian and
jointly satisfy all hypotheses and conclusions of Remark 3. -/
theorem isViscositySolutionOn_disjointSum_combinedLaplace_witness :
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let V : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + x 0
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y 0) ^ 2 + 2 * y 0
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -1 - (x 0 + 1) ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ -1 - (y 0 + 2) ^ 2
    IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      ContinuousOn f U ∧ ContinuousOn g V ∧
      IsViscositySolutionOn U (combinedLaplaceOp 1 1 f) u ∧
      IsViscositySolutionOn V (combinedLaplaceOp 1 1 g) v ∧
      IsViscositySolutionOn (prodDomain U V) (combinedLaplaceOp 1 1 (disjointSum f g))
        (disjointSum u v) ∧
      SatisfiesDisjointSuperposition (fun _ ↦ combinedLaplaceOp 1 1 0) := by
  have hU : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := isOpen_ball
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    Metric.mem_ball_self zero_lt_one
  have hf_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ -1 - (x 0 + 1) ^ 2)
      (Metric.ball 0 1) :=
    (continuous_const.sub (((coordProjCLM (ι := Fin 1) 0).continuous.add
      continuous_const).pow 2)).continuousOn
  have hg_cont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 1) ↦ -1 - (y 0 + 2) ^ 2)
      (Metric.ball 0 1) :=
    (continuous_const.sub (((coordProjCLM (ι := Fin 1) 0).continuous.add
      continuous_const).pow 2)).continuousOn
  have hu_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + x 0) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + 1 * x 0 := by ext x; ring
  have hf_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ -1 - (x 0 + 1) ^ 2) =
      fun x ↦ (1 : ℝ) * (-2 * (1 / 2 : ℝ)) +
        1 * (-2 * (1 / 2 : ℝ) * (2 * (1 / 2 : ℝ) * x 0 + 1) ^ 2) := by
    ext x; ring
  have hg_eq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ -1 - (y 0 + 2) ^ 2) =
      fun y ↦ (1 : ℝ) * (-2 * (1 / 2 : ℝ)) +
        1 * (-2 * (1 / 2 : ℝ) * (2 * (1 / 2 : ℝ) * y 0 + 2) ^ 2) := by
    ext y; ring
  have hu : IsViscositySolutionOn (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (combinedLaplaceOp 1 1 (fun x ↦ -1 - (x 0 + 1) ^ 2))
      (fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + x 0) := by
    rw [hu_eq, hf_eq]
    exact isViscositySolutionOn_quadratic_fin1 zero_le_one zero_le_one hU
  have hv : IsViscositySolutionOn (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (combinedLaplaceOp 1 1 (fun y ↦ -1 - (y 0 + 2) ^ 2))
      (fun y ↦ (1 / 2 : ℝ) * (y 0) ^ 2 + 2 * y 0) := by
    rw [hg_eq]
    exact isViscositySolutionOn_quadratic_fin1 zero_le_one zero_le_one hU
  exact ⟨hU, hU, ⟨0, h0⟩, ⟨0, h0⟩, hf_cont, hg_cont, hu, hv,
    isViscositySolutionOn_disjointSum_combinedLaplace zero_le_one zero_le_one hU hU hf_cont hg_cont
      hu hv,
    satisfiesDisjointSuperposition_laplace_add_inftyLaplace⟩

end Witnesses

end Papers.arxiv_2508_17106

end

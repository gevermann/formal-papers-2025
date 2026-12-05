module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaditya Rudra, Maria Anastasia Jivulescu,
   "Calculating the Projective Norm of higher-order tensors using a gradient descent algorithm",
   arXiv:2508.07933, https://arxiv.org/abs/2508.07933. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2508_07933.TensorNorms
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Hilbert-Space Tensors, Pure-State Separability, and Schatten 1-Norm

This module formalizes the Hilbert-space tensor product, pure multipartite quantum state
separability (Proposition 3, `prop:sep-pure`), the geometric measure of entanglement
(`main.tex:289`), the matrix Schatten 1-norm (`main.tex:269`), and the order-2 identity equating
the projective tensor norm with the Schatten 1-norm (`main.tex:535, 541`) from Aaditya Rudra and
Maria Anastasia Jivulescu, *"Calculating the Projective Norm of higher-order tensors using a
gradient descent algorithm"* (`arXiv:2508.07933`).

## Main definitions

* `Papers.arxiv_2508_07933.hilbertTensorEquiv`: canonical linear equivalence
  `(⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)) ≃ₗ[𝕜] EuclideanSpace 𝕜 (∀ i, κ i)`.
* `Papers.arxiv_2508_07933.hilbertTensorSeminorm`: the `ℓ²` norm pulled back to
  `⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)`.
* `Papers.arxiv_2508_07933.IsSeparablePure`: separability of a multipartite pure state
  (`main.tex:256-257`).
* `Papers.arxiv_2508_07933.geometricMeasureOfEntanglement`: `1 - ‖ψ‖_ε²` (`main.tex:289`).
* `Papers.arxiv_2508_07933.schattenOneSeminorm`: the Schatten 1-norm (nuclear norm) on matrices,
  reusing `TauCeti.UnitarilyInvariantSeminorm.schatten`.
* `Papers.arxiv_2508_07933.orderTwoToMatrix`: canonical equivalence identifying an order-2
  Hilbert-space tensor with a matrix.

## Main results

* `isReasonableCrossnorm_hilbertTensorSeminorm`: the `ℓ²` norm is a reasonable crossnorm, so
  `‖T‖_ε ≤ ‖T‖₂ ≤ ‖T‖_π`.
* `isSeparablePure_iff_injectiveNorm_and_projectiveNorm` (**Proposition 3**, `prop:sep-pure`):
  a unit multipartite pure state is separable iff `‖ψ‖_ε = ‖ψ‖_π = 1`.
* `geometricMeasureOfEntanglement_eq_zero_iff`: faithfulness of the geometric measure of
  entanglement for unit pure states (`main.tex:289`).
* `schattenOneSeminorm_eq_trace_operatorAbs`: `‖X‖₁ = Tr √(Xᴴ X)`.
* `projectiveNorm_orderTwo_eq_schattenOne`: the projective norm of an order-2 tensor equals the
  Schatten 1-norm of its matrix (`main.tex:535, 541`).
-/

public section

open scoped TensorProduct InnerProductSpace Matrix ComplexOrder
open Module Set

namespace Papers.arxiv_2508_07933

section HilbertTensor

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
variable (κ : ι → Type*)

private noncomputable def hilbertTensorMap :
    (⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)) →ₗ[𝕜] EuclideanSpace 𝕜 (∀ i, κ i) :=
  PiTensorProduct.lift
    { toFun := fun v ↦ WithLp.toLp 2 fun p : ∀ i, κ i ↦ ∏ i, (v i).ofLp (p i)
      map_update_add' := fun v i x y ↦ by
        classical
        ext p
        simp only [PiLp.add_apply]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [Function.update_self, PiLp.add_apply]
        have h1 : ∀ j ∈ Finset.univ.erase i,
            (Function.update v i (x + y) j).ofLp (p j) = (v j).ofLp (p j) := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have h2 : ∀ j ∈ Finset.univ.erase i,
            (Function.update v i x j).ofLp (p j) = (v j).ofLp (p j) := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have h3 : ∀ j ∈ Finset.univ.erase i,
            (Function.update v i y j).ofLp (p j) = (v j).ofLp (p j) := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2, Finset.prod_congr rfl h3, add_mul]
      map_update_smul' := fun v i c x ↦ by
        classical
        ext p
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [Function.update_self, PiLp.smul_apply, smul_eq_mul]
        have h1 : ∀ j ∈ Finset.univ.erase i,
            (Function.update v i (c • x) j).ofLp (p j) = (v j).ofLp (p j) := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have h2 : ∀ j ∈ Finset.univ.erase i,
            (Function.update v i x j).ofLp (p j) = (v j).ofLp (p j) := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2]
        ring }

private theorem hilbertTensorMap_bijective [∀ i, Finite (κ i)] :
    Function.Bijective (hilbertTensorMap (𝕜 := 𝕜) κ) := by
  classical
  have : ∀ i, Fintype (κ i) := fun i ↦ Fintype.ofFinite (κ i)
  let b := Basis.piTensorProduct fun i ↦ (EuclideanSpace.basisFun (κ i) 𝕜).toBasis
  let b' := (EuclideanSpace.basisFun (∀ i, κ i) 𝕜).toBasis
  have heq : hilbertTensorMap (𝕜 := 𝕜) κ = (b.equiv b' (Equiv.refl _)).toLinearMap := by
    apply b.ext
    intro p
    rw [LinearEquiv.coe_toLinearMap, Basis.equiv_apply, Equiv.refl_apply]
    ext q
    simp only [b, b', Basis.piTensorProduct_apply, hilbertTensorMap, PiTensorProduct.lift.tprod,
      MultilinearMap.coe_mk, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    simp only [EuclideanSpace.single, PiLp.single_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : ∃ i, p i ≠ q i := by
        by_contra h; push Not at h; exact hpq (funext h)
      obtain ⟨i₀, hi₀⟩ := hne
      have hqp : q ≠ p := fun h ↦ hpq h.symm
      rw [ite_eq_right_iff.mpr fun h ↦ (hqp h).elim]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Ne.symm hi₀])
  rw [heq]
  exact (b.equiv b' (Equiv.refl _)).bijective

/-- Canonical linear equivalence identifying the algebraic tensor product
`⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)` with `EuclideanSpace 𝕜 (∀ i, κ i)`. -/
noncomputable def hilbertTensorEquiv [∀ i, Fintype (κ i)] :
    (⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)) ≃ₗ[𝕜] EuclideanSpace 𝕜 (∀ i, κ i) :=
  LinearEquiv.ofBijective (hilbertTensorMap κ) (hilbertTensorMap_bijective κ)

section HilbertTensorProps

variable [∀ i, Fintype (κ i)]

@[simp]
theorem hilbertTensorEquiv_tprod_apply (v : ∀ i, EuclideanSpace 𝕜 (κ i)) (p : ∀ i, κ i) :
    (hilbertTensorEquiv κ (⨂ₜ[𝕜] i, v i)).ofLp p = ∏ i, (v i).ofLp (p i) := by
  simp [hilbertTensorEquiv, hilbertTensorMap]

/-- The Hilbert-space inner product factorizes on simple tensors. -/
theorem inner_hilbertTensorEquiv_tprod [DecidableEq ι] (u v : ∀ i, EuclideanSpace 𝕜 (κ i)) :
    ⟪hilbertTensorEquiv κ (⨂ₜ[𝕜] i, u i), hilbertTensorEquiv κ (⨂ₜ[𝕜] i, v i)⟫_𝕜 =
      ∏ i, ⟪u i, v i⟫_𝕜 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, hilbertTensorEquiv_tprod_apply, map_prod]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i j ↦ (v i).ofLp j * starRingEnd 𝕜 ((u i).ofLp j)).symm

/-- The Hilbert-space `ℓ²` norm factorizes on simple tensors. -/
theorem norm_hilbertTensorEquiv_tprod [DecidableEq ι] (v : ∀ i, EuclideanSpace 𝕜 (κ i)) :
    ‖hilbertTensorEquiv κ (⨂ₜ[𝕜] i, v i)‖ = ∏ i, ‖v i‖ := by
  have hsq : ‖hilbertTensorEquiv κ (⨂ₜ[𝕜] i, v i)‖ ^ 2 = (∏ i, ‖v i‖) ^ 2 := by
    have h1 : ((‖hilbertTensorEquiv κ (⨂ₜ[𝕜] i, v i)‖ ^ 2 : ℝ) : 𝕜) =
        ⟪hilbertTensorEquiv κ (⨂ₜ[𝕜] i, v i), hilbertTensorEquiv κ (⨂ₜ[𝕜] i, v i)⟫_𝕜 := by
      rw [RCLike.ofReal_pow]
      exact (inner_self_eq_norm_sq_to_K _).symm
    have h2 : (((∏ i, ‖v i‖) ^ 2 : ℝ) : 𝕜) = ∏ i, ⟪v i, v i⟫_𝕜 := by
      rw [← Finset.prod_pow, RCLike.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [RCLike.ofReal_pow]
      exact (inner_self_eq_norm_sq_to_K (v i)).symm
    have heq : ((‖hilbertTensorEquiv κ (⨂ₜ[𝕜] i, v i)‖ ^ 2 : ℝ) : 𝕜) =
        (((∏ i, ‖v i‖) ^ 2 : ℝ) : 𝕜) := by
      rw [h1, h2, inner_hilbertTensorEquiv_tprod]
    exact RCLike.ofReal_injective heq
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)).mp hsq

/-- Evaluating a tuple of Riesz-represented dual functionals on a tensor equals the Hilbert inner
product against the corresponding simple tensor. -/
theorem dualEval_toDual [DecidableEq ι] (u : ∀ i, EuclideanSpace 𝕜 (κ i))
    (T : ⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)) :
    dualEval (fun i ↦ InnerProductSpace.toDual 𝕜 (EuclideanSpace 𝕜 (κ i)) (u i)) T =
      ⟪hilbertTensorEquiv κ (⨂ₜ[𝕜] i, u i), hilbertTensorEquiv κ T⟫_𝕜 := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp [map_smul, inner_smul_right, dualEval_tprod, inner_hilbertTensorEquiv_tprod,
      InnerProductSpace.toDual_apply_apply]
  | add T₁ T₂ h₁ h₂ =>
    simp [map_add, inner_add_right, h₁, h₂]

/-- The Hilbert-space `ℓ²` norm on `⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)` as a seminorm. -/
noncomputable def hilbertTensorSeminorm [DecidableEq ι] :
    Seminorm 𝕜 (⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)) :=
  (normSeminorm 𝕜 (EuclideanSpace 𝕜 (∀ i, κ i))).comp (hilbertTensorEquiv κ).toLinearMap

@[simp]
theorem hilbertTensorSeminorm_apply [DecidableEq ι] (T : ⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)) :
    hilbertTensorSeminorm κ T = ‖hilbertTensorEquiv κ T‖ := by
  unfold hilbertTensorSeminorm
  rfl

/-- The Hilbert-space `ℓ²` norm is a reasonable crossnorm (`main.tex:251, 259`). -/
theorem isReasonableCrossnorm_hilbertTensorSeminorm [DecidableEq ι] :
    IsReasonableCrossnorm (hilbertTensorSeminorm (𝕜 := 𝕜) κ) where
  tprod_le v := by
    rw [hilbertTensorSeminorm_apply, norm_hilbertTensorEquiv_tprod]
  dualEval_le α T := by
    let u : ∀ i, EuclideanSpace 𝕜 (κ i) :=
      fun i ↦ (InnerProductSpace.toDual 𝕜 (EuclideanSpace 𝕜 (κ i))).symm (α i)
    have hα : α = fun i ↦ InnerProductSpace.toDual 𝕜 (EuclideanSpace 𝕜 (κ i)) (u i) :=
      funext fun i ↦ by simp [u]
    have hu_norm : ∀ i, ‖u i‖ = ‖α i‖ := fun i ↦
      (InnerProductSpace.toDual 𝕜 (EuclideanSpace 𝕜 (κ i))).symm.norm_map (α i)
    rw [hilbertTensorSeminorm_apply]
    conv_lhs => rw [hα]
    rw [dualEval_toDual]
    calc ‖⟪hilbertTensorEquiv κ (⨂ₜ[𝕜] i, u i), hilbertTensorEquiv κ T⟫_𝕜‖
        ≤ ‖hilbertTensorEquiv κ (⨂ₜ[𝕜] i, u i)‖ * ‖hilbertTensorEquiv κ T‖ :=
          norm_inner_le_norm _ _
      _ = (∏ i, ‖u i‖) * ‖hilbertTensorEquiv κ T‖ := by
          rw [norm_hilbertTensorEquiv_tprod]
      _ = (∏ i, ‖α i‖) * ‖hilbertTensorEquiv κ T‖ := by
          congr 1; exact Finset.prod_congr rfl fun i _ ↦ hu_norm i

/-- Ordering `‖T‖_ε ≤ ‖T‖₂` for multipartite Hilbert-space tensors. -/
theorem injectiveNorm_le_hilbertNorm [DecidableEq ι] (T : ⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)) :
    injectiveNorm T ≤ ‖hilbertTensorEquiv κ T‖ := by
  rw [← hilbertTensorSeminorm_apply]
  exact injectiveNorm_le_of_isReasonableCrossnorm
    (isReasonableCrossnorm_hilbertTensorSeminorm (𝕜 := 𝕜) κ) T

/-- Ordering `‖T‖₂ ≤ ‖T‖_π` for multipartite Hilbert-space tensors. -/
theorem hilbertNorm_le_projectiveNorm [DecidableEq ι] (T : ⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)) :
    ‖hilbertTensorEquiv κ T‖ ≤ projectiveNorm T := by
  rw [← hilbertTensorSeminorm_apply]
  exact le_projectiveNorm_of_isReasonableCrossnorm
    (isReasonableCrossnorm_hilbertTensorSeminorm (𝕜 := 𝕜) κ) T

/-- Hilbert-space characterization of the injective norm as the supremum of `|⟨u₁ ⊗ ⋯ ⊗ u_k, T⟩|`
over unit-ball vectors `u_i`. -/
theorem injectiveNorm_eq_sSup_inner [DecidableEq ι] (T : ⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)) :
    injectiveNorm T = sSup { r : ℝ | ∃ u : ∀ i, EuclideanSpace 𝕜 (κ i),
      (∀ i, ‖u i‖ ≤ 1) ∧
      r = ‖⟪hilbertTensorEquiv κ (⨂ₜ[𝕜] i, u i), hilbertTensorEquiv κ T⟫_𝕜‖ } := by
  rw [injectiveNorm_eq_sSup]
  congr 1
  ext r
  constructor
  · rintro ⟨α, hα, rfl⟩
    let u : ∀ i, EuclideanSpace 𝕜 (κ i) :=
      fun i ↦ (InnerProductSpace.toDual 𝕜 (EuclideanSpace 𝕜 (κ i))).symm (α i)
    refine ⟨u, fun i ↦ ?_, ?_⟩
    · rw [(InnerProductSpace.toDual 𝕜 _).symm.norm_map]; exact hα i
    · have hα' : α = fun i ↦ InnerProductSpace.toDual 𝕜 _ (u i) := funext fun i ↦ by simp [u]
      rw [hα', dualEval_toDual]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i ↦ InnerProductSpace.toDual 𝕜 _ (u i), fun i ↦ ?_, ?_⟩
    · rw [(InnerProductSpace.toDual 𝕜 _).norm_map]; exact hu i
    · rw [dualEval_toDual]

/-- A pure multipartite state `ψ ∈ H₁ ⊗ ⋯ ⊗ H_k` is **separable** if it is a simple product tensor
`ψ₁ ⊗ ⋯ ⊗ ψ_k` (`main.tex:256-257`). -/
@[expose] def IsSeparablePure {κ : ι → Type*} (ψ : ⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)) : Prop :=
  ∃ v : ∀ i, EuclideanSpace 𝕜 (κ i), ψ = ⨂ₜ[𝕜] i, v i

/-- The **geometric measure of entanglement** `E_G(ψ) = 1 - ‖ψ‖_ε²` of a multipartite pure state
(`main.tex:289`, [FLN24]). -/
@[expose] noncomputable def geometricMeasureOfEntanglement {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (ψ : ⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)) : ℝ :=
  1 - injectiveNorm ψ ^ 2

/-- A unit multipartite pure state is separable iff its injective norm equals `1`. -/
theorem isSeparablePure_iff_injectiveNorm_eq_one [DecidableEq ι] [Nonempty ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ψ : ⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)} (hψ : ‖hilbertTensorEquiv κ ψ‖ = 1) :
    IsSeparablePure ψ ↔ injectiveNorm ψ = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  constructor
  · rintro ⟨v, rfl⟩
    rw [injectiveNorm_tprod, ← norm_hilbertTensorEquiv_tprod]
    exact hψ
  · intro hinj
    have : ∀ i, ProperSpace (EuclideanSpace 𝕜 (κ i)) :=
      fun i ↦ FiniteDimensional.proper_rclike 𝕜 _
    set K : Set (∀ i, EuclideanSpace 𝕜 (κ i)) :=
      Set.univ.pi fun i ↦ Metric.closedBall (0 : EuclideanSpace 𝕜 (κ i)) 1
    have hK : IsCompact K := isCompact_univ_pi fun i ↦ isCompact_closedBall 0 1
    have hKne : K.Nonempty := ⟨0, fun i _ ↦ by simp⟩
    let F : (∀ i, EuclideanSpace 𝕜 (κ i)) → ℝ :=
      fun u ↦ ‖⟪hilbertTensorEquiv κ (⨂ₜ[𝕜] i, u i), hilbertTensorEquiv κ ψ⟫_𝕜‖
    have hF_cont : Continuous F := by
      have hmap : Continuous (fun u : ∀ i, EuclideanSpace 𝕜 (κ i) ↦
          hilbertTensorEquiv κ (⨂ₜ[𝕜] i, u i)) := by
        have hcomp : Continuous (fun u : ∀ i, EuclideanSpace 𝕜 (κ i) ↦
            (fun p : ∀ i, κ i ↦ ∏ i, (u i).ofLp (p i))) := by
          refine continuous_pi fun p ↦ ?_
          have hcoord : ∀ i, Continuous (fun u : ∀ j, EuclideanSpace 𝕜 (κ j) ↦
              (u i).ofLp (p i)) := fun i ↦
            ((PiLp.continuous_apply 2 _ (p i)).comp (continuous_apply i))
          fun_prop
        have htoLp : Continuous (WithLp.toLp 2 : ((∀ i, κ i) → 𝕜) →
            EuclideanSpace 𝕜 (∀ i, κ i)) := PiLp.continuous_toLp 2 _
        have heq : (fun u : ∀ i, EuclideanSpace 𝕜 (κ i) ↦ hilbertTensorEquiv κ (⨂ₜ[𝕜] i, u i)) =
            (WithLp.toLp 2) ∘ (fun u p ↦ ∏ i, (u i).ofLp (p i)) := by
          ext u p; simp
        rw [heq]
        exact htoLp.comp hcomp
      exact (hmap.inner continuous_const).norm
    obtain ⟨u₀, hu₀K, hu₀max⟩ := hK.exists_isMaxOn hKne hF_cont.continuousOn
    have hu₀_le : ∀ i, ‖u₀ i‖ ≤ 1 := fun i ↦ by simpa using hu₀K i (mem_univ i)
    have hFu₀_eq : F u₀ = 1 := by
      have hle : F u₀ ≤ 1 := by
        rw [← hinj, injectiveNorm_eq_sSup_inner]
        refine le_csSup ?_ ⟨u₀, hu₀_le, rfl⟩
        refine ⟨‖hilbertTensorEquiv κ ψ‖, ?_⟩
        rintro r ⟨u, hu, rfl⟩
        calc ‖⟪hilbertTensorEquiv κ (⨂ₜ[𝕜] i, u i), hilbertTensorEquiv κ ψ⟫_𝕜‖
            ≤ ‖hilbertTensorEquiv κ (⨂ₜ[𝕜] i, u i)‖ * ‖hilbertTensorEquiv κ ψ‖ :=
              norm_inner_le_norm _ _
          _ = (∏ i, ‖u i‖) * ‖hilbertTensorEquiv κ ψ‖ := by rw [norm_hilbertTensorEquiv_tprod]
          _ ≤ 1 * ‖hilbertTensorEquiv κ ψ‖ := mul_le_mul_of_nonneg_right
              (Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hu i)) (norm_nonneg _)
          _ = ‖hilbertTensorEquiv κ ψ‖ := one_mul _
      have hge : 1 ≤ F u₀ := by
        rw [← hinj, injectiveNorm_eq_sSup_inner]
        refine csSup_le ⟨F 0, 0, fun _ ↦ by simp, rfl⟩ ?_
        rintro r ⟨u, hu, rfl⟩
        exact hu₀max (fun i _ ↦ by simpa using hu i)
      exact le_antisymm hle hge
    set w := hilbertTensorEquiv κ (⨂ₜ[𝕜] i, u₀ i)
    set z := hilbertTensorEquiv κ ψ
    have hw_le : ‖w‖ ≤ 1 := by
      rw [norm_hilbertTensorEquiv_tprod]
      exact Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hu₀_le i)
    have hw_eq : ‖w‖ = 1 := by
      have hcs : ‖⟪w, z⟫_𝕜‖ ≤ ‖w‖ * ‖z‖ := norm_inner_le_norm w z
      have h1 : ‖⟪w, z⟫_𝕜‖ = 1 := hFu₀_eq
      rw [h1, hψ, mul_one] at hcs
      linarith
    set c : 𝕜 := ⟪w, z⟫_𝕜
    have hc_norm : ‖c‖ = 1 := hFu₀_eq
    have hdiff : ‖z - c • w‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := 𝕜) z (c • w), norm_smul, hc_norm, hw_eq, hψ]
      have hinner : RCLike.re ⟪z, c • w⟫_𝕜 = 1 := by
        rw [inner_smul_right, ← inner_conj_symm z w]
        change RCLike.re (c * starRingEnd 𝕜 c) = 1
        rw [RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re, hc_norm, one_pow]
      rw [hinner]
      ring
    have hz_eq : z = c • w := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
    have hψ_eq : ψ = c • ⨂ₜ[𝕜] i, u₀ i :=
      (hilbertTensorEquiv κ).injective (by simpa [z, w, map_smul] using hz_eq)
    refine ⟨Function.update u₀ i₀ (c • u₀ i₀), ?_⟩
    rw [hψ_eq]
    change c • (PiTensorProduct.tprod 𝕜) u₀ =
      (PiTensorProduct.tprod 𝕜) (Function.update u₀ i₀ (c • u₀ i₀))
    rw [(PiTensorProduct.tprod 𝕜).map_update_smul, Function.update_eq_self]
    rfl

/-- A unit multipartite pure state is separable iff its projective norm equals `1`. -/
theorem isSeparablePure_iff_projectiveNorm_eq_one [DecidableEq ι] [Nonempty ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ψ : ⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)} (hψ : ‖hilbertTensorEquiv κ ψ‖ = 1) :
    IsSeparablePure ψ ↔ projectiveNorm ψ = 1 := by
  constructor
  · rintro ⟨v, rfl⟩
    rw [projectiveNorm_tprod, ← norm_hilbertTensorEquiv_tprod]
    exact hψ
  · intro hproj
    obtain ⟨r, w, x, hw_pos, hw_sum, hx_unit, hdecomp⟩ :=
      exists_optimal_projective_decomp_nonempty ψ
    rw [hproj] at hw_sum
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := Nat.eq_zero_of_not_pos h0
      subst hr0
      simp at hw_sum
    let k₀ : Fin r := ⟨0, hr_pos⟩
    let u := hilbertTensorEquiv κ ψ
    let z : Fin r → EuclideanSpace 𝕜 (∀ i, κ i) := fun k ↦ hilbertTensorEquiv κ (⨂ₜ[𝕜] i, x k i)
    have hz_norm : ∀ k, ‖z k‖ = 1 := fun k ↦ by
      simp [z, norm_hilbertTensorEquiv_tprod, hx_unit]
    have hu_decomp : u = ∑ k : Fin r, (w k : 𝕜) • z k := by
      dsimp only [u, z]
      rw [hdecomp, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ map_smul (hilbertTensorEquiv κ) (w k : 𝕜) _
    have hre_le : ∀ k, RCLike.re ⟪u, z k⟫_𝕜 ≤ 1 := fun k ↦
      (RCLike.re_le_norm _).trans <| (norm_inner_le_norm u (z k)).trans_eq (by
        rw [show ‖u‖ = 1 from hψ, hz_norm k, mul_one])
    have hsum_re : ∑ k : Fin r, w k * RCLike.re ⟪u, z k⟫_𝕜 = 1 := by
      have h1 : RCLike.re ⟪u, u⟫_𝕜 = 1 := by
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re,
          show ‖u‖ = 1 from hψ, one_pow]
      have h2 : RCLike.re ⟪u, u⟫_𝕜 = RCLike.re ⟪u, ∑ k : Fin r, (w k : 𝕜) • z k⟫_𝕜 :=
        congrArg (fun v ↦ RCLike.re ⟪u, v⟫_𝕜) hu_decomp
      rw [← h1, h2, inner_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right, RCLike.re_ofReal_mul]
    have hsum_gap : ∑ k : Fin r, w k * (1 - RCLike.re ⟪u, z k⟫_𝕜) = 0 := by
      calc ∑ k : Fin r, w k * (1 - RCLike.re ⟪u, z k⟫_𝕜)
          = (∑ k : Fin r, w k) - ∑ k : Fin r, w k * RCLike.re ⟪u, z k⟫_𝕜 := by
            simp [mul_sub, Finset.sum_sub_distrib]
        _ = 1 - 1 := by rw [hw_sum, hsum_re]
        _ = 0 := sub_self 1
    have hk0_gap := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hw_pos k).le (sub_nonneg.mpr (hre_le k))).mp hsum_gap k₀ (Finset.mem_univ k₀)
    have hre_k0 : RCLike.re ⟪u, z k₀⟫_𝕜 = 1 := by
      have hsub := (mul_eq_zero.mp hk0_gap).resolve_left (hw_pos k₀).ne'
      linarith
    have hdiff : ‖u - z k₀‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := 𝕜) u (z k₀), show ‖u‖ = 1 from hψ, hz_norm k₀, hre_k0]
      ring
    have hu_eq : u = z k₀ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
    exact ⟨x k₀, (hilbertTensorEquiv κ).injective hu_eq⟩

/-- **Proposition 3 (`prop:sep-pure`, `main.tex:262-265`)**: A multipartite pure state
`ψ ∈ H₁ ⊗ ⋯ ⊗ H_k` with `‖ψ‖₂ = 1` is separable if and only if `‖ψ‖_ε = ‖ψ‖_π = 1`. -/
theorem isSeparablePure_iff_injectiveNorm_and_projectiveNorm [DecidableEq ι] [Nonempty ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ψ : ⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)} (hψ : ‖hilbertTensorEquiv κ ψ‖ = 1) :
    IsSeparablePure ψ ↔ injectiveNorm ψ = 1 ∧ projectiveNorm ψ = 1 :=
  ⟨fun h ↦ ⟨(isSeparablePure_iff_injectiveNorm_eq_one hψ).mp h,
    (isSeparablePure_iff_projectiveNorm_eq_one hψ).mp h⟩,
   fun h ↦ (isSeparablePure_iff_injectiveNorm_eq_one hψ).mpr h.1⟩

/-- The geometric measure of entanglement lies in `[0, 1]` for every unit pure state. -/
theorem geometricMeasureOfEntanglement_mem_Icc [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ψ : ⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)} (hψ : ‖hilbertTensorEquiv κ ψ‖ = 1) :
    geometricMeasureOfEntanglement ψ ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ injectiveNorm ψ := apply_nonneg injectiveNorm ψ
  have h1 : injectiveNorm ψ ≤ 1 := (injectiveNorm_le_hilbertNorm κ ψ).trans_eq hψ
  refine ⟨?_, ?_⟩
  · dsimp only [geometricMeasureOfEntanglement]
    nlinarith
  · dsimp only [geometricMeasureOfEntanglement]
    nlinarith [sq_nonneg (injectiveNorm ψ)]

/-- **Faithfulness of the geometric measure of entanglement (`main.tex:289`, [FLN24])**:
for a unit multipartite pure state `ψ`, `E_G(ψ) = 0` iff `ψ` is separable. -/
theorem geometricMeasureOfEntanglement_eq_zero_iff [DecidableEq ι] [Nonempty ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ψ : ⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)} (hψ : ‖hilbertTensorEquiv κ ψ‖ = 1) :
    geometricMeasureOfEntanglement ψ = 0 ↔ IsSeparablePure ψ := by
  rw [isSeparablePure_iff_injectiveNorm_eq_one hψ, geometricMeasureOfEntanglement]
  have h0 : 0 ≤ injectiveNorm ψ := apply_nonneg injectiveNorm ψ
  constructor
  · intro h
    have hsq : injectiveNorm ψ ^ 2 = 1 ^ 2 := by linarith
    exact (sq_eq_sq₀ h0 zero_le_one).mp hsq
  · intro h; rw [h]; norm_num

/-- Evaluating the geometric measure of entanglement from a known injective norm `‖ψ‖_ε = c`. -/
theorem geometricMeasureOfEntanglement_eq_of_injectiveNorm
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ψ : ⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)} {c : ℝ} (h : injectiveNorm ψ = c) :
    geometricMeasureOfEntanglement ψ = 1 - c ^ 2 := by
  rw [geometricMeasureOfEntanglement, h]

end HilbertTensorProps

end HilbertTensor

section SchattenOne

variable {𝕜 κ₁ κ₂ : Type*} [RCLike 𝕜] [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- The **Schatten 1-norm** (nuclear norm) on `Matrix κ₁ κ₂ 𝕜`, defined via TauCeti's
`TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 _ _ 1` (`main.tex:269`). -/
noncomputable def schattenOneSeminorm : Seminorm 𝕜 (Matrix κ₁ κ₂ 𝕜) :=
  (TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜
    (EuclideanSpace 𝕜 κ₂) (EuclideanSpace 𝕜 κ₁) 1).toSeminorm.comp
    (Matrix.toEuclideanLin (𝕜 := 𝕜) (m := κ₁) (n := κ₂)).toLinearMap

/-- `schattenOneSeminorm A` equals the sum of the singular values of `A.toEuclideanLin`. -/
theorem schattenOneSeminorm_eq_sum_singularValues (A : Matrix κ₁ κ₂ 𝕜) :
    schattenOneSeminorm A = (Matrix.toEuclideanLin A).singularValues.sum fun _ s ↦ s := by
  change TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 _ _ 1 (Matrix.toEuclideanLin A) = _
  rw [TauCeti.UnitarilyInvariantSeminorm.schatten_one,
    TauCeti.UnitarilyInvariantSeminorm.nuclear_apply]

/-- `schattenOneSeminorm` is a definite norm on matrices. -/
theorem schattenOneSeminorm_eq_zero_iff {A : Matrix κ₁ κ₂ 𝕜} :
    schattenOneSeminorm A = 0 ↔ A = 0 := by
  change TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 _ _ 1 (Matrix.toEuclideanLin A) = 0 ↔ _
  rw [TauCeti.UnitarilyInvariantSeminorm.schatten_apply_eq_zero_iff]
  exact ⟨fun h ↦ Matrix.toEuclideanLin.injective (by simpa using h), fun h ↦ by simp [h]⟩

/-- Relating the outer product `|u⟩⟨v|` (`Matrix.vecMulVec u (star v)`) to `rankOne 𝕜 u v`. -/
theorem toEuclideanLin_vecMulVec (u : EuclideanSpace 𝕜 κ₁) (v : EuclideanSpace 𝕜 κ₂) :
    Matrix.toEuclideanLin (Matrix.vecMulVec u.ofLp (star v.ofLp)) =
      (InnerProductSpace.rankOne 𝕜 u v).toLinearMap := by
  ext x i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The Schatten 1-norm of a rank-one matrix `|u⟩⟨v|` equals `‖u‖ * ‖v‖`. -/
theorem schattenOneSeminorm_vecMulVec (u : EuclideanSpace 𝕜 κ₁) (v : EuclideanSpace 𝕜 κ₂) :
    schattenOneSeminorm (Matrix.vecMulVec u.ofLp (star v.ofLp)) = ‖u‖ * ‖v‖ := by
  change TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 _ _ 1
    (Matrix.toEuclideanLin (Matrix.vecMulVec u.ofLp (star v.ofLp))) = ‖u‖ * ‖v‖
  rw [toEuclideanLin_vecMulVec, TauCeti.UnitarilyInvariantSeminorm.schatten_one]
  set A := (InnerProductSpace.rankOne 𝕜 u v).toLinearMap
  have hrange : LinearMap.range A ≤ Submodule.span 𝕜 ({u} : Set (EuclideanSpace 𝕜 κ₁)) := by
    rintro y ⟨x, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  have hrank : finrank 𝕜 (LinearMap.range A) ≤ 1 :=
    (Submodule.finrank_mono hrange).trans ((finrank_span_le_card ({u} : Set _)).trans (by simp))
  rw [← LinearMap.kyFanSum_eq_nuclear A hrank, LinearMap.kyFanSum_def, Finset.sum_range_one,
    ← A.norm_toContinuousLinearMap_eq_singularValues_zero]
  have hclm : A.toContinuousLinearMap = InnerProductSpace.rankOne 𝕜 u v := by
    ext x; rfl
  rw [hclm]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
      fun x ↦ ?_
    rw [InnerProductSpace.rankOne_apply, norm_smul]
    calc ‖⟪v, x⟫_𝕜‖ * ‖u‖ ≤ (‖v‖ * ‖x‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm v x) (norm_nonneg u)
      _ = ‖u‖ * ‖v‖ * ‖x‖ := by ring
  · by_cases hv : v = 0
    · simp [hv]
    · have hle := (InnerProductSpace.rankOne 𝕜 u v).le_opNorm v
      rw [InnerProductSpace.rankOne_apply, norm_smul, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg ‖v‖), sq] at hle
      have hmul : ‖u‖ * ‖v‖ * ‖v‖ ≤ ‖InnerProductSpace.rankOne 𝕜 u v‖ * ‖v‖ := by linarith
      exact le_of_mul_le_mul_right hmul (norm_pos_iff.mpr hv)

/-- Singular-value rank-one decomposition of a matrix `A` into `∑ j, σ_j |u_j⟩⟨v_j|`,
with `∑ σ_j = schattenOneSeminorm A`, `‖v_j‖ = 1`, and `‖u_j‖ = 1` whenever `σ_j ≠ 0`. -/
theorem exists_svd_vecMulVec_decomp (A : Matrix κ₁ κ₂ 𝕜) :
    ∃ (σ : Fin (Fintype.card κ₂) → ℝ)
      (u : Fin (Fintype.card κ₂) → EuclideanSpace 𝕜 κ₁)
      (v : Fin (Fintype.card κ₂) → EuclideanSpace 𝕜 κ₂),
      (∀ j, 0 ≤ σ j) ∧
      (∑ j, σ j = schattenOneSeminorm A) ∧
      (∀ j, ‖v j‖ = 1) ∧
      (∀ j, ‖u j‖ ≤ 1) ∧
      (∀ j, σ j ≠ 0 → ‖u j‖ = 1) ∧
      A = ∑ j, ((σ j : ℝ) : 𝕜) • Matrix.vecMulVec (u j).ofLp (star (v j).ofLp) := by
  set T := Matrix.toEuclideanLin A
  have hdim : finrank 𝕜 (EuclideanSpace 𝕜 κ₂) = Fintype.card κ₂ := finrank_euclideanSpace
  let e : Fin (Fintype.card κ₂) ≃ Fin (finrank 𝕜 (EuclideanSpace 𝕜 κ₂)) :=
    finCongr hdim.symm
  refine ⟨fun j ↦ T.singularValues (e j),
    fun j ↦ T.leftSingularVector (e j),
    fun j ↦ T.rightSingularBasis (e j),
    fun j ↦ T.singularValues_nonneg _,
    ?_, fun j ↦ T.rightSingularBasis.orthonormal.1 (e j),
    fun j ↦ T.norm_leftSingularVector_le_one (e j),
    fun j hj ↦ T.orthonormal_leftSingularVector.1 ⟨e j, hj⟩, ?_⟩
  · rw [schattenOneSeminorm_eq_sum_singularValues]
    have h1 : ∑ j : Fin (Fintype.card κ₂), T.singularValues (e j) =
        ∑ i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 κ₂)), T.singularValues i :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [h1]
    exact T.sum_fin_singularValues id rfl
  · apply Matrix.toEuclideanLin.injective
    rw [map_sum]
    simp_rw [map_smul, toEuclideanLin_vecMulVec]
    have hsum : (∑ j : Fin (Fintype.card κ₂),
        ((T.singularValues (e j) : ℝ) : 𝕜) •
          (InnerProductSpace.rankOne 𝕜 (T.leftSingularVector (e j))
            (T.rightSingularBasis (e j))).toLinearMap) =
        ∑ i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 κ₂)),
          ((T.singularValues i : ℝ) : 𝕜) •
            (InnerProductSpace.rankOne 𝕜 (T.leftSingularVector i)
              (T.rightSingularBasis i)).toLinearMap :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [hsum]
    exact T.eq_sum_singularValues_smul_rankOne

end SchattenOne

section SchattenOneSquare

variable {𝕜 κ₁ : Type*} [RCLike 𝕜] [Fintype κ₁] [DecidableEq κ₁]

/-- Explicit formula `‖X‖₁ = Tr √(Xᴴ X)` (`main.tex:269`) for square matrices. -/
theorem schattenOneSeminorm_eq_trace_operatorAbs (A : Matrix κ₁ κ₁ 𝕜) :
    ((schattenOneSeminorm A : ℝ) : 𝕜) =
      LinearMap.trace 𝕜 (EuclideanSpace 𝕜 κ₁) (Matrix.toEuclideanLin A).operatorAbs := by
  set T := Matrix.toEuclideanLin A
  let S : EuclideanSpace 𝕜 κ₁ →ₗ[𝕜] EuclideanSpace 𝕜 κ₁ :=
    ∑ i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 κ₁)),
      ((T.singularValues i : ℝ) : 𝕜) •
        (InnerProductSpace.rankOne 𝕜 (T.rightSingularBasis i) (T.rightSingularBasis i)).toLinearMap
  have hSv : ∀ j, S (T.rightSingularBasis j) =
      ((T.singularValues j : ℝ) : 𝕜) • T.rightSingularBasis j := fun j ↦ by
    simp only [S, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply]
    rw [Finset.sum_eq_single j]
    · simp [inner_self_eq_norm_sq_to_K, T.rightSingularBasis.norm_eq_one]
    · intro i _ hij
      have h0 : ⟪T.rightSingularBasis i, T.rightSingularBasis j⟫_𝕜 = 0 :=
        T.rightSingularBasis.orthonormal.2 hij
      simp [h0]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hS_pos : S.IsPositive := by
    refine ⟨?_, fun x ↦ ?_⟩
    · intro x y
      simp only [S, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
        RCLike.conj_ofReal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← inner_conj_symm x (T.rightSingularBasis i),
        ← inner_conj_symm (T.rightSingularBasis i) y]
      ring
    · simp only [S, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply, sum_inner, inner_smul_left, RCLike.conj_ofReal, map_sum,
        RCLike.re_ofReal_mul]
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (T.singularValues_nonneg i) ?_
      rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      exact sq_nonneg _
  have hS_sq : S ∘ₗ S = T.adjoint ∘ₗ T := by
    apply T.rightSingularBasis.toBasis.ext
    intro j
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, hSv, map_smul, smul_smul,
      T.adjoint_comp_self_rightSingularBasis]
    rw [← RCLike.ofReal_mul, ← sq]
  have hS_eq : S = T.operatorAbs := hS_pos.eq_operatorAbs hS_sq
  rw [← hS_eq, LinearMap.trace_eq_sum_inner S T.rightSingularBasis]
  simp_rw [hSv, inner_smul_right, inner_self_eq_norm_sq_to_K,
    T.rightSingularBasis.norm_eq_one, RCLike.ofReal_one, one_pow, mul_one]
  rw [schattenOneSeminorm_eq_sum_singularValues]
  change ((T.singularValues.sum fun _ s ↦ id s : ℝ) : 𝕜) = _
  rw [← T.sum_fin_singularValues id rfl, RCLike.ofReal_sum]
  rfl

/-- The trace of any square matrix is bounded in norm by its Schatten 1-norm. -/
theorem norm_trace_le_schattenOneSeminorm (A : Matrix κ₁ κ₁ 𝕜) :
    ‖A.trace‖ ≤ schattenOneSeminorm A := by
  obtain ⟨σ, u, v, hσ0, hσsum, hv1, hu1, _, hA⟩ := exists_svd_vecMulVec_decomp A
  conv_lhs => rw [hA]
  rw [Matrix.trace_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [← hσsum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Matrix.trace_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hσ0 j)]
  have htr : (Matrix.vecMulVec (u j).ofLp (star (v j).ofLp)).trace = ⟪v j, u j⟫_𝕜 := by
    simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply]
  rw [htr]
  calc σ j * ‖⟪v j, u j⟫_𝕜‖ ≤ σ j * (‖v j‖ * ‖u j‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (hσ0 j)
    _ ≤ σ j * (1 * 1) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hv1 j).le (hu1 j) (norm_nonneg _) zero_le_one) (hσ0 j)
    _ = σ j := by ring

/-- For a positive semidefinite complex matrix `A`, `‖A‖₁ = (Tr A).re`. -/
theorem schattenOneSeminorm_of_posSemidef {A : Matrix κ₁ κ₁ ℂ} (hA : A.PosSemidef) :
    schattenOneSeminorm A = A.trace.re := by
  set T := Matrix.toEuclideanLin A
  have hT_symm : T.IsSymmetric := by
    intro x y
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hA.isHermitian.eq]
  have hT_pos : T.IsPositive := by
    refine ⟨hT_symm, fun x ↦ ?_⟩
    have h1 : ⟪x, T x⟫_ℂ = star x.ofLp ⬝ᵥ A.mulVec x.ofLp := by
      simp [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
        dotProduct, mul_comm]
    have h2 : 0 ≤ star x.ofLp ⬝ᵥ A.mulVec x.ofLp := hA.dotProduct_mulVec_nonneg x.ofLp
    change 0 ≤ (⟪T x, x⟫_ℂ).re
    rw [← Complex.conj_re ⟪T x, x⟫_ℂ, inner_conj_symm, h1]
    exact (Complex.nonneg_iff.mp h2).1
  have hT_abs : T = T.operatorAbs := by
    refine hT_pos.eq_operatorAbs ?_
    rw [hT_symm.adjoint_eq]
  have htr_eq : LinearMap.trace ℂ (EuclideanSpace ℂ κ₁) T = A.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun κ₁ ℂ).toBasis T]
    congr 1
    ext i j
    simp [T, Matrix.toEuclideanLin, LinearMap.toMatrix_apply, Matrix.toLpLin_apply,
      Matrix.mulVec_single, EuclideanSpace.basisFun_apply]
  have hc := schattenOneSeminorm_eq_trace_operatorAbs A
  rw [← hT_abs, htr_eq] at hc
  exact_mod_cast congrArg Complex.re hc

/-- Every density matrix has Schatten 1-norm equal to `1`. -/
theorem schattenOneSeminorm_of_isDensityMatrix {ρ : Matrix κ₁ κ₁ ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) : schattenOneSeminorm ρ = 1 := by
  rw [schattenOneSeminorm_of_posSemidef hρ.posSemidef, hρ.trace_eq_one, Complex.one_re]

end SchattenOneSquare

section OrderTwoSchatten

variable {𝕜 : Type*} [RCLike 𝕜] (κ : Fin 2 → Type*) [∀ i, Fintype (κ i)]

/-- Canonical equivalence identifying an order-2 tensor in
`EuclideanSpace 𝕜 (κ 0) ⊗ EuclideanSpace 𝕜 (κ 1)` with a `κ 0 × κ 1` matrix. -/
noncomputable def orderTwoToMatrix :
    (⨂[𝕜] i : Fin 2, EuclideanSpace 𝕜 (κ i)) ≃ₗ[𝕜] Matrix (κ 0) (κ 1) 𝕜 :=
  (hilbertTensorEquiv κ).trans
    { toFun := fun v a b ↦ v.ofLp (fun i ↦ match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b)
      invFun := fun M ↦ WithLp.toLp 2 fun f ↦ M (f 0) (f 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ by
        ext f
        have hf : f = (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => f 0 | ⟨1, _⟩ => f 1) := by
          ext i; fin_cases i <;> rfl
        conv_rhs => rw [hf]
      right_inv := fun _ ↦ rfl }

variable {κ}

@[simp]
theorem orderTwoToMatrix_tprod (v : ∀ i : Fin 2, EuclideanSpace 𝕜 (κ i)) :
    orderTwoToMatrix κ (⨂ₜ[𝕜] i, v i) = Matrix.vecMulVec (v 0).ofLp (v 1).ofLp := by
  ext a b
  change (hilbertTensorEquiv κ (⨂ₜ[𝕜] i, v i)).ofLp
      (fun i ↦ match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b) = (v 0).ofLp a * (v 1).ofLp b
  rw [hilbertTensorEquiv_tprod_apply, Fin.prod_univ_two]

/-- **Order-2 projective norm equals Schatten 1-norm (`main.tex:535, 541`)**: for any bipartite
tensor `T ∈ ℓ₂^{d₁} ⊗ ℓ₂^{d₂}`, `‖T‖_π = ‖M(T)‖₁` is the sum of singular values of its matrix. -/
theorem projectiveNorm_orderTwo_eq_schattenOne [DecidableEq (κ 1)]
    (T : ⨂[𝕜] i : Fin 2, EuclideanSpace 𝕜 (κ i)) :
    projectiveNorm T = schattenOneSeminorm (orderTwoToMatrix κ T) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨σ, u, v, hσ0, hσsum, hv1, hu1, _, hM⟩ :=
      exists_svd_vecMulVec_decomp (orderTwoToMatrix κ T)
    let v' : Fin (Fintype.card (κ 1)) → EuclideanSpace 𝕜 (κ 1) :=
      fun j ↦ WithLp.toLp 2 (star (v j).ofLp)
    have hv'1 : ∀ j, ‖v' j‖ = 1 := fun j ↦ by
      have hsq : ‖v' j‖ ^ 2 = ‖v j‖ ^ 2 := by
        simp [v', EuclideanSpace.norm_sq_eq]
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans (hv1 j)
    have hT : T = ∑ j, ((σ j : ℝ) : 𝕜) •
        ⨂ₜ[𝕜] i : Fin 2, (match i with | ⟨0, _⟩ => u j | ⟨1, _⟩ => v' j) := by
      apply (orderTwoToMatrix κ).injective
      rw [map_sum, hM]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, orderTwoToMatrix_tprod]
    conv_lhs => rw [hT]
    refine (projectiveNorm_sum_smul_tprod_le _ _).trans ?_
    rw [← hσsum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [RCLike.norm_ofReal, abs_of_nonneg (hσ0 j), Fin.prod_univ_two]
    dsimp only
    rw [hv'1 j, mul_one]
    exact mul_le_of_le_one_right (hσ0 j) (hu1 j)
  · have h := (PiTensorProduct.le_projectiveSeminormOf_iff
      (fun i : Fin 2 ↦ normSeminorm 𝕜 (EuclideanSpace 𝕜 (κ i)))
      (schattenOneSeminorm.comp (orderTwoToMatrix κ).toLinearMap)).mpr ?_ T
    · rw [PiTensorProduct.projectiveSeminormOf_normSeminorm] at h
      exact h
    · intro x
      change schattenOneSeminorm (orderTwoToMatrix κ (⨂ₜ[𝕜] i, x i)) ≤ ∏ i : Fin 2, ‖x i‖
      rw [orderTwoToMatrix_tprod, Fin.prod_univ_two]
      let y : EuclideanSpace 𝕜 (κ 1) := WithLp.toLp 2 (star (x 1).ofLp)
      have hy : star y.ofLp = (x 1).ofLp := by ext b; simp [y]
      have hy_norm : ‖y‖ = ‖x 1‖ := by
        have hsq : ‖y‖ ^ 2 = ‖x 1‖ ^ 2 := by simp [y, EuclideanSpace.norm_sq_eq]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rw [← hy, schattenOneSeminorm_vecMulVec, hy_norm]

end OrderTwoSchatten

end Papers.arxiv_2508_07933

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, E. L. F. de Lima,
   "Symplectic realization of generalized Snyder-Poisson algebra", arXiv:2509.09568 (v1),
   https://arxiv.org/abs/2509.09568, DOI: https://doi.org/10.3390/universe11100339. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2509_09568.CanonicalAnsatz
public import TauCeti.Geometry.Symplectic.Cotangent.GeneratingFunction.Legendre
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# Canonical Transformations Between Snyder-de Sitter Realizations

This module formalizes Section 2.4 of `arXiv:2509.09568v1` under standard Lean axioms (Section 2.5
on the Yang model is formalized in `Papers.arxiv_2509_09568.YangModel`).

## Source correspondence

- Section 2.4, Eq. and lines 838–855: `canTrans1`, `canTrans1Inv`,
  `alpha_zLin1XCon_add_beta_zLin1PCon`, `canTrans1_eq_zLin2Inv_comp_zLin1`, `zLin2X_canTrans1`,
  `zLin2P_canTrans1`, Darboux brackets, and `isSymplectomorphism_canTrans1JacobianEquiv`.
- Section 2.4, Eq. and lines 856–865: `one_add_norm_beta_zLin1P_add_alpha_zLin1X`,
  `canTrans2`, `canTrans2Inv`, `canTrans2_eq_vDepInv_comp_zLin1`, `vDepX_canTrans2`,
  `vDepP_canTrans2`, Darboux brackets, and `isSymplectomorphism_canTrans2JacobianEquiv`.
- Section 2.4, lines 866–882: `genFuncF2`, `genFuncF2Dual`, `partialY_genFuncF2`,
  `partialXi_genFuncF2`, `cotangentSecondKindRelated_genFuncF2Dual`, and
  `cotangentSecondKindRelated_genFuncF2Dual_one`.
- Section 2.4, Eq. and lines 883–890: `canTrans3`, `canTrans3Inv`, `uDepX_canTrans3`,
  `uDepP_canTrans3`, `isSymplectomorphism_canTrans3JacobianEquiv`, and four-realization
  correspondence theorems (`uDepX_canTrans3_canTrans2`, `vDepX_canTrans2_canTrans1Inv`,
  `uDepX_canTrans3_canTrans2_canTrans1Inv`, and momentum counterparts).

## Formalization Notes

- In Section 2.4, Eq. (`\label{t1}`, lines 846–847), `ξ^μ` denotes `ξ̄^μ` (contravariant), and
  line 853 prints `ỹ = x + (β/α) ξ̄` where Eq. gives `ỹ = x + (β/α) p = (β/α) ξ̄`.
- In Section 2.4, lines 867–881, `\mathcal{F}_2^{(β, Λ)}(ȳ, ξ̃) = ((Λ ȳ) · ξ̃) / √(1 - β^2 ξ̃^2)`
  states Euclidean orthogonality `Λᵀ Λ = I`; when contracting norms with a general Minkowski metric
  `η`, inverting `∂\mathcal{F}_2/∂ȳ` and `∂\mathcal{F}_2/∂ξ̃` into the closed-form transformation
  `ξ̃ = Λ ξ̄ / √(1 + β^2 ξ̄^2)` and `ỹ = Λ (ȳ + β^2 z̄ ξ̄) √(1 + β^2 ξ̄^2)` additionally requires
  metric compatibility `Λᵀ η Λ = η` (automatic in Euclidean signature `η = 1` and at `Λ = 1`).
-/

public section

namespace Papers.arxiv_2509_09568

open scoped BigOperators InnerProductSpace Topology

/-! ### 0. Internal Calculus and Symplectic Jacobian Helpers -/

section SymplecticHelpers

private theorem differentiableAt_toLp2 {ι : Type*} [Finite ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ι → E → ℝ} {x : E} (hF : ∀ μ, DifferentiableAt ℝ (F μ) x) :
    DifferentiableAt ℝ (fun x' ↦ (WithLp.toLp 2 (fun μ ↦ F μ x') : EuclideanSpace ℝ ι)) x := by
  have := Fintype.ofFinite ι
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm
  exact (e.differentiableAt.comp x (differentiableAt_pi.2 hF) :)

private theorem differentiableAt_phaseSpace_mk {ι : Type*} [Finite ι]
    {Y Ξ : ι → PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hY : ∀ μ, DifferentiableAt ℝ (Y μ) w) (hΞ : ∀ μ, DifferentiableAt ℝ (Ξ μ) w) :
    DifferentiableAt ℝ (fun w' : PhaseSpace ι ↦
      ((WithLp.toLp 2 (fun μ ↦ Y μ w'), WithLp.toLp 2 (fun μ ↦ Ξ μ w')) : PhaseSpace ι)) w := by
  have := Fintype.ofFinite ι
  exact (differentiableAt_toLp2 hY).prodMk (differentiableAt_toLp2 hΞ)

variable {ι : Type*} [Fintype ι]

private theorem fderiv_scalar_apply [DecidableEq ι] {F : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (u : PhaseSpace ι) :
    fderiv ℝ F w u = ∑ ρ, (partialY ρ F w * u.1 ρ + partialXi ρ F w * u.2 ρ) := by
  have hdecomp : u = ∑ ρ, u.1 ρ • dirY ρ + ∑ ρ, u.2 ρ • dirXi ρ := by
    ext ν <;> simp [Prod.fst_sum, Prod.snd_sum, WithLp.ofLp_sum, WithLp.ofLp_smul,
      dirY_fst, dirY_snd, dirXi_fst, dirXi_snd, Pi.single_apply]
  conv_lhs => rw [hdecomp]
  rw [map_add, map_sum, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ρ _ ↦ by
    simp only [map_smul, smul_eq_mul, ← partialY_def, ← partialXi_def]; ring

private theorem fderiv_phaseSpace_fst_apply [DecidableEq ι]
    {Φ : PhaseSpace ι → PhaseSpace ι} {w : PhaseSpace ι}
    (hΦ : DifferentiableAt ℝ Φ w) (u : PhaseSpace ι) (μ : ι) :
    (fderiv ℝ Φ w u).1 μ = ∑ ρ, (partialY ρ (fun w' ↦ (Φ w').1 μ) w * u.1 ρ +
      partialXi ρ (fun w' ↦ (Φ w').1 μ) w * u.2 ρ) := by
  let pY : PhaseSpace ι →L[ℝ] ℝ := (EuclideanSpace.proj μ).comp (ContinuousLinearMap.fst ℝ _ _)
  have hp : fderiv ℝ (pY ∘ Φ) w u = (fderiv ℝ Φ w u).1 μ := by
    rw [fderiv_comp w pY.differentiableAt hΦ, ContinuousLinearMap.comp_apply, pY.fderiv]; rfl
  rw [← hp]; exact fderiv_scalar_apply u

private theorem fderiv_phaseSpace_snd_apply [DecidableEq ι]
    {Φ : PhaseSpace ι → PhaseSpace ι} {w : PhaseSpace ι}
    (hΦ : DifferentiableAt ℝ Φ w) (u : PhaseSpace ι) (μ : ι) :
    (fderiv ℝ Φ w u).2 μ = ∑ ρ, (partialY ρ (fun w' ↦ (Φ w').2 μ) w * u.1 ρ +
      partialXi ρ (fun w' ↦ (Φ w').2 μ) w * u.2 ρ) := by
  let pXi : PhaseSpace ι →L[ℝ] ℝ := (EuclideanSpace.proj μ).comp (ContinuousLinearMap.snd ℝ _ _)
  have hp : fderiv ℝ (pXi ∘ Φ) w u = (fderiv ℝ Φ w u).2 μ := by
    rw [fderiv_comp w pXi.differentiableAt hΦ, ContinuousLinearMap.comp_apply, pXi.fderiv]; rfl
  rw [← hp]; exact fderiv_scalar_apply u

private noncomputable def symplecticAdjointInv [DecidableEq ι]
    (Φ : PhaseSpace ι → PhaseSpace ι) (w : PhaseSpace ι) : PhaseSpace ι →ₗ[ℝ] PhaseSpace ι where
  toFun z :=
    (WithLp.toLp 2 fun ρ ↦ ∑ μ, (partialXi ρ (fun w' ↦ (Φ w').2 μ) w * z.1 μ -
        partialXi ρ (fun w' ↦ (Φ w').1 μ) w * z.2 μ),
      WithLp.toLp 2 fun ρ ↦ ∑ μ, (-partialY ρ (fun w' ↦ (Φ w').2 μ) w * z.1 μ +
        partialY ρ (fun w' ↦ (Φ w').1 μ) w * z.2 μ))
  map_add' _ _ := by
    ext ρ <;> simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, ← Finset.sum_add_distrib] <;>
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' _ _ := by
    ext ρ <;> simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum] <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem stdSymplecticForm_fderiv_eq_adjoint [DecidableEq ι]
    {Φ : PhaseSpace ι → PhaseSpace ι} {w : PhaseSpace ι} (hΦ : DifferentiableAt ℝ Φ w)
    (v z : PhaseSpace ι) :
    TauCeti.stdSymplecticForm (fderiv ℝ Φ w v) z =
      TauCeti.stdSymplecticForm v (symplecticAdjointInv Φ w z) := by
  rw [TauCeti.stdSymplecticForm_apply, TauCeti.stdSymplecticForm_apply,
    PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, fderiv_phaseSpace_fst_apply hΦ,
    fderiv_phaseSpace_snd_apply hΦ, symplecticAdjointInv, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun x ρ ↦ z.2 x * _), Finset.sum_comm (f := fun x ρ ↦ z.1 x * _),
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ρ _ ↦ by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem fderiv_comp_symplecticAdjointInv [DecidableEq ι]
    {Φ : PhaseSpace ι → PhaseSpace ι} {w : PhaseSpace ι} (hΦ : DifferentiableAt ℝ Φ w)
    (hYY : ∀ μ ν, canonicalBracket (fun w' ↦ (Φ w').1 μ) (fun w' ↦ (Φ w').1 ν) w = 0)
    (hYXi : ∀ μ ν, canonicalBracket (fun w' ↦ (Φ w').1 μ) (fun w' ↦ (Φ w').2 ν) w =
      if μ = ν then 1 else 0)
    (hXiXi : ∀ μ ν, canonicalBracket (fun w' ↦ (Φ w').2 μ) (fun w' ↦ (Φ w').2 ν) w = 0)
    (z : PhaseSpace ι) : fderiv ℝ Φ w (symplecticAdjointInv Φ w z) = z := by
  have hsum : ∀ g : PhaseSpace ι → ℝ,
      (∑ ρ, (partialY ρ g w * (symplecticAdjointInv Φ w z).1 ρ +
          partialXi ρ g w * (symplecticAdjointInv Φ w z).2 ρ)) =
        ∑ μ, (z.1 μ * canonicalBracket g (fun w' ↦ (Φ w').2 μ) w -
          z.2 μ * canonicalBracket g (fun w' ↦ (Φ w').1 μ) w) := fun g ↦ by
    simp only [symplecticAdjointInv, LinearMap.coe_mk, AddHom.coe_mk, canonicalBracket_eq_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  ext ν
  · rw [fderiv_phaseSpace_fst_apply hΦ, hsum]; simp [hYXi, hYY]
  · have hXiY : ∀ μ, canonicalBracket (fun w' ↦ (Φ w').2 ν) (fun w' ↦ (Φ w').1 μ) w =
        -(if μ = ν then 1 else 0) := fun μ ↦ by rw [canonicalBracket_symm, hYXi]
    rw [fderiv_phaseSpace_snd_apply hΦ, hsum]; simp [hXiXi, hXiY]

private noncomputable def darbouxJacEquiv [DecidableEq ι]
    {Φ : PhaseSpace ι → PhaseSpace ι} {w : PhaseSpace ι} (hΦ : DifferentiableAt ℝ Φ w)
    (hYY : ∀ μ ν, canonicalBracket (fun w' ↦ (Φ w').1 μ) (fun w' ↦ (Φ w').1 ν) w = 0)
    (hYXi : ∀ μ ν, canonicalBracket (fun w' ↦ (Φ w').1 μ) (fun w' ↦ (Φ w').2 ν) w =
      if μ = ν then 1 else 0)
    (hXiXi : ∀ μ ν, canonicalBracket (fun w' ↦ (Φ w').2 μ) (fun w' ↦ (Φ w').2 ν) w = 0) :
    PhaseSpace ι ≃ₗ[ℝ] PhaseSpace ι :=
  let L : PhaseSpace ι →ₗ[ℝ] PhaseSpace ι := (fderiv ℝ Φ w).toLinearMap
  let R : PhaseSpace ι →ₗ[ℝ] PhaseSpace ι := symplecticAdjointInv Φ w
  have hLR : ∀ z, L (R z) = z := fderiv_comp_symplecticAdjointInv hΦ hYY hYXi hXiXi
  have hinj : Function.Injective L := LinearMap.injective_iff_surjective.2 fun z ↦ ⟨R z, hLR z⟩
  LinearEquiv.ofLinearMap L R (LinearMap.ext hLR) (LinearMap.ext fun u ↦ hinj (hLR (L u)))

private theorem isSymplectomorphism_darbouxJacEquiv [DecidableEq ι]
    {Φ : PhaseSpace ι → PhaseSpace ι} {w : PhaseSpace ι} (hΦ : DifferentiableAt ℝ Φ w)
    (hYY : ∀ μ ν, canonicalBracket (fun w' ↦ (Φ w').1 μ) (fun w' ↦ (Φ w').1 ν) w = 0)
    (hYXi : ∀ μ ν, canonicalBracket (fun w' ↦ (Φ w').1 μ) (fun w' ↦ (Φ w').2 ν) w =
      if μ = ν then 1 else 0)
    (hXiXi : ∀ μ ν, canonicalBracket (fun w' ↦ (Φ w').2 μ) (fun w' ↦ (Φ w').2 ν) w = 0) :
    TauCeti.SymplecticForm.IsSymplectomorphism
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι))
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι))
      (darbouxJacEquiv hΦ hYY hYXi hXiXi) := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]; intro v u
  let e := darbouxJacEquiv hΦ hYY hYXi hXiXi
  exact (stdSymplecticForm_fderiv_eq_adjoint hΦ v (e u)).trans (congrArg _ (e.symm_apply_apply u))

private theorem darbouxJacEquiv_symm_eq_fderiv_inv [DecidableEq ι]
    {Φ Ψ : PhaseSpace ι → PhaseSpace ι} {w : PhaseSpace ι}
    (hΦ : DifferentiableAt ℝ Φ w) (hΨ : DifferentiableAt ℝ Ψ (Φ w)) (hinv : Ψ ∘ Φ =ᶠ[𝓝 w] id)
    (hYY : ∀ μ ν, canonicalBracket (fun w' ↦ (Φ w').1 μ) (fun w' ↦ (Φ w').1 ν) w = 0)
    (hYXi : ∀ μ ν, canonicalBracket (fun w' ↦ (Φ w').1 μ) (fun w' ↦ (Φ w').2 ν) w =
      if μ = ν then 1 else 0)
    (hXiXi : ∀ μ ν, canonicalBracket (fun w' ↦ (Φ w').2 μ) (fun w' ↦ (Φ w').2 ν) w = 0)
    (z : PhaseSpace ι) :
    (darbouxJacEquiv hΦ hYY hYXi hXiXi).symm z = fderiv ℝ Ψ (Φ w) z := by
  let e := darbouxJacEquiv hΦ hYY hYXi hXiXi
  have hcomp : (fderiv ℝ Ψ (Φ w)).comp (fderiv ℝ Φ w) = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp w hΨ hΦ, hinv.fderiv_eq, fderiv_id]
  have h1 : fderiv ℝ Ψ (Φ w) (fderiv ℝ Φ w (e.symm z)) = e.symm z := by
    rw [← ContinuousLinearMap.comp_apply, hcomp, ContinuousLinearMap.id_apply]
  rw [show fderiv ℝ Φ w (e.symm z) = z from e.apply_symm_apply z] at h1; exact h1.symm

private theorem darboux_xiLinearPos [DecidableEq ι] {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η)
    {α β dv : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) {g : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hg : HasInvariantPartials η g w 0 dv 0) :
    (∀ μ ν, canonicalBracket (fun w' ↦ (β / α) * coordXiCon η μ w')
        (fun w' ↦ -(α / β) * coordYCov η ν w' + g w' * coordXi ν w') w =
        if μ = ν then 1 else 0) ∧
    (∀ μ ν, canonicalBracket
        (fun w' ↦ -(α / β) * coordYCov η μ w' + g w' * coordXi μ w')
        (fun w' ↦ -(α / β) * coordYCov η ν w' + g w' * coordXi ν w') w = 0) := by
  refine ⟨fun μ ν ↦ ?_, fun μ ν ↦ ?_⟩
  · have hY : ∀ ρ, partialY ρ (fun w' ↦ (β / α) * coordXiCon η μ w') w = 0 := fun ρ ↦ by
      rw [partialY_const_mul ρ (β / α) (differentiableAt_coordXiCon η μ w),
        partialY_coordXiCon, mul_zero]
    have hXi : ∀ ρ, partialXi ρ (fun w' ↦ (β / α) * coordXiCon η μ w') w = (β / α) * η μ ρ :=
      fun ρ ↦ by rw [partialXi_const_mul ρ (β / α) (differentiableAt_coordXiCon η μ w),
        partialXi_coordXiCon]
    have hY2 : ∀ ρ, partialY ρ (fun w' ↦ -(α / β) * coordYCov η ν w' + g w' * coordXi ν w') w =
        -(α / β) * η ν ρ := fun ρ ↦ by
      rw [partialY_add ρ ((differentiableAt_coordYCov η ν w).const_mul _)
          (hg.diff.fun_mul (differentiableAt_coordXi ν w)),
        partialY_const_mul ρ (-(α / β)) (differentiableAt_coordYCov η ν w),
        partialY_mul ρ hg.diff (differentiableAt_coordXi ν w),
        partialY_coordYCov, partialY_coordXi, hg.partialY_eq]; ring
    rw [canonicalBracket_eq_sum]; simp only [hY, hXi, hY2, zero_mul, zero_sub]
    rw [show (∑ ρ, -((β / α) * η μ ρ * (-(α / β) * η ν ρ))) =
        ((β / α) * (α / β)) * ∑ ρ, η μ ρ * η ν ρ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show (β / α) * (α / β) = 1 by field_simp, one_mul, hη.sum_mul_right]
  · have hP : ∀ κ, (fun w' ↦ -(α / β) * coordYCov η κ w' + g w' * coordXi κ w') =
        ansatzP η (fun _ ↦ -(α / β)) g κ := fun κ ↦ funext fun _ ↦ by simp [ansatzP_apply]
    rw [hP μ, hP ν,
      canonicalBracket_ansatzP_ansatzP hη (hasInvariantPartials_const η (-(α / β)) w) hg μ ν,
      (hasInvariantPartials_const η (-(α / β)) w).canonicalBracket_eq hη hg]; ring

private theorem hasInvariantPartials_minkowskiNormSq_snd [DecidableEq ι]
    {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η) (w : PhaseSpace ι) :
    HasInvariantPartials η (fun w' : PhaseSpace ι ↦ minkowskiNormSq η w'.2) w 0 2 0 := by
  rw [show (fun w' : PhaseSpace ι ↦ minkowskiNormSq η w'.2) = fun w' ↦ 2 * invV η w' from
    funext fun _ ↦ by rw [invV_eq_minkowskiNormSq]; ring]
  simpa using (hasInvariantPartials_invV hη w).const_mul 2

private theorem hasInvariantPartials_minkowskiNormSq_fst [DecidableEq ι]
    {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η) (w : PhaseSpace ι) :
    HasInvariantPartials η (fun w' : PhaseSpace ι ↦ minkowskiNormSq η w'.1) w 2 0 0 := by
  rw [show (fun w' : PhaseSpace ι ↦ minkowskiNormSq η w'.1) = fun w' ↦ 2 * invU η w' from
    funext fun _ ↦ by rw [invU_eq_minkowskiNormSq]; ring]
  simpa using (hasInvariantPartials_invU hη w).const_mul 2

private theorem hasInvariantPartials_inv_one_add_snd [DecidableEq ι]
    {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η) (c : ℝ) {w : PhaseSpace ι}
    (hden : 1 + c * minkowskiNormSq η w.2 ≠ 0) :
    HasInvariantPartials η (fun w' ↦ 1 / (1 + c * minkowskiNormSq η w'.2)) w
      0 (-(2 * c) / (1 + c * minkowskiNormSq η w.2) ^ 2) 0 := by
  have hd := (hasInvariantPartials_const η 1 w).add
    ((hasInvariantPartials_minkowskiNormSq_snd hη w).const_mul c)
  convert (hasInvariantPartials_const η 1 w).div hd hden using 1 <;> ring

private theorem canonicalBracket_finset_sum_left {κ : Type*} (s : Finset κ)
    {F : κ → PhaseSpace ι → ℝ} (G : PhaseSpace ι → ℝ) {w : PhaseSpace ι}
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) w) :
    canonicalBracket (fun w' ↦ ∑ k ∈ s, F k w') G w = ∑ k ∈ s, canonicalBracket (F k) G w := by
  classical
  simp only [canonicalBracket_eq_sum]
  simp_rw [fun μ ↦ partialY_finset_sum μ s hF, fun μ ↦ partialXi_finset_sum μ s hF,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_comm

private theorem canonicalBracket_finset_sum_right {κ : Type*} (F : PhaseSpace ι → ℝ)
    (s : Finset κ) {G : κ → PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hG : ∀ k ∈ s, DifferentiableAt ℝ (G k) w) :
    canonicalBracket F (fun w' ↦ ∑ k ∈ s, G k w') w = ∑ k ∈ s, canonicalBracket F (G k) w := by
  rw [canonicalBracket_symm, canonicalBracket_finset_sum_left s F hG, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ (canonicalBracket_symm F (G k) w).symm

private theorem isMinkowskiMetric_neg [DecidableEq ι] {η : Matrix ι ι ℝ}
    (hη : IsMinkowskiMetric η) : IsMinkowskiMetric (-η) :=
  ⟨by rw [Matrix.transpose_neg, hη.symm], by rw [neg_mul_neg, hη.sq_eq_one]⟩

private theorem coordYCov_neg (η : Matrix ι ι ℝ) (μ : ι) (w : PhaseSpace ι) :
    coordYCov (-η) μ w = -coordYCov η μ w := by
  simp only [coordYCov_eq_sum, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

private theorem coordXiCon_neg (η : Matrix ι ι ℝ) (μ : ι) (w : PhaseSpace ι) :
    coordXiCon (-η) μ w = -coordXiCon η μ w := by
  simp only [coordXiCon_eq_sum, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

private theorem minkowskiNormSq_neg (η : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    minkowskiNormSq (-η) v = -minkowskiNormSq η v := by
  simp only [minkowskiNormSq_def, minkowskiInner_def, Matrix.neg_apply, neg_mul,
    Finset.sum_neg_distrib]

private theorem minkowskiNormSq_smul (η : Matrix ι ι ℝ) (c : ℝ) (v : EuclideanSpace ℝ ι) :
    minkowskiNormSq η (c • v) = c ^ 2 * minkowskiNormSq η v := by
  simp only [minkowskiNormSq_def, minkowskiInner_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring

end SymplecticHelpers

/-! ### 1. Canonical Transformation `t1` Connecting the Two `z`-Linear Realizations -/

section CanTrans1

variable {ι : Type*} [Fintype ι]

/-- Canonical transformation `t1` carrying the Darboux coordinates `(ȳ, ξ̄)` of
`z`-linear Possibility 1 to the Darboux coordinates `(ỹ, ξ̃)` of `z`-linear
Possibility 2. -/
noncomputable def canTrans1 (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) : PhaseSpace ι :=
  (WithLp.toLp 2 fun μ ↦ (β / α) * coordXiCon η μ w,
    WithLp.toLp 2 fun μ ↦
      -(α / β) * coordYCov η μ w + (1 / (1 + β ^ 2 * minkowskiNormSq η w.2)) * coordXi μ w)

theorem canTrans1_def (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    canTrans1 η α β w = (WithLp.toLp 2 fun μ ↦ (β / α) * coordXiCon η μ w,
      WithLp.toLp 2 fun μ ↦
        -(α / β) * coordYCov η μ w + (1 / (1 + β ^ 2 * minkowskiNormSq η w.2)) * coordXi μ w) := by
  rw [canTrans1]

@[simp, grind =] theorem canTrans1_fst_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (w : PhaseSpace ι) (μ : ι) :
    (canTrans1 η α β w).1 μ = (β / α) * coordXiCon η μ w := by rw [canTrans1_def]

@[simp, grind =] theorem canTrans1_snd_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (w : PhaseSpace ι) (μ : ι) : (canTrans1 η α β w).2 μ =
      -(α / β) * coordYCov η μ w + (1 / (1 + β ^ 2 * minkowskiNormSq η w.2)) * coordXi μ w := by
  rw [canTrans1_def]

/-- Inverse canonical transformation `canTrans1Inv` carrying `(ỹ, ξ̃)` of Possibility 2 back to
`(ȳ, ξ̄)` of Possibility 1. -/
noncomputable def canTrans1Inv (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) : PhaseSpace ι :=
  (WithLp.toLp 2 fun μ ↦
      -(β / α) * coordXiCon η μ w + (1 / (1 + α ^ 2 * minkowskiNormSq η w.1)) * coordY μ w,
    WithLp.toLp 2 fun μ ↦ (α / β) * coordYCov η μ w)

theorem canTrans1Inv_def (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    canTrans1Inv η α β w = (WithLp.toLp 2 fun μ ↦
        -(β / α) * coordXiCon η μ w + (1 / (1 + α ^ 2 * minkowskiNormSq η w.1)) * coordY μ w,
      WithLp.toLp 2 fun μ ↦ (α / β) * coordYCov η μ w) := by rw [canTrans1Inv]

@[simp, grind =] theorem canTrans1Inv_fst_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (w : PhaseSpace ι) (μ : ι) : (canTrans1Inv η α β w).1 μ =
      -(β / α) * coordXiCon η μ w + (1 / (1 + α ^ 2 * minkowskiNormSq η w.1)) * coordY μ w := by
  rw [canTrans1Inv_def]

@[simp, grind =] theorem canTrans1Inv_snd_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (w : PhaseSpace ι) (μ : ι) :
    (canTrans1Inv η α β w).2 μ = (α / β) * coordYCov η μ w := by rw [canTrans1Inv_def]

/-- Linear combination identity `α x^μ + β p^μ = β ξ̄^μ` for Possibility 1. -/
theorem alpha_zLin1XCon_add_beta_zLin1PCon (η : Matrix ι ι ℝ) {α β : ℝ} (hβ : β ≠ 0)
    (μ : ι) (w : PhaseSpace ι) :
    α * zLin1XCon η β μ w + β * zLin1PCon η α β μ w = β * coordXiCon η μ w := by
  simp only [zLin1XCon_apply, zLin1PCon_apply]; field_simp; ring

/-- Covariant counterpart `α x_μ + β p_μ = β ξ̄_μ` for Possibility 1. -/
theorem alpha_zLin1X_add_beta_zLin1P (η : Matrix ι ι ℝ) {α β : ℝ} (hβ : β ≠ 0)
    (μ : ι) (w : PhaseSpace ι) :
    α * zLin1X η β μ w + β * zLin1P η α β μ w = β * coordXi μ w := by
  simp only [zLin1X_apply, zLin1P_apply]; field_simp; ring

variable [DecidableEq ι] {η : Matrix ι ι ℝ}

/-- Lowered position component `ỹ_μ = (β / α) ξ̄_μ` of `canTrans1`. -/
theorem coordYCov_canTrans1 (hη : IsMinkowskiMetric η) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    coordYCov η μ (canTrans1 η α β w) = (β / α) * coordXi μ w := by
  rw [coordYCov_apply, lowerVec_apply]
  have hsp : (∑ ν, η μ ν * (canTrans1 η α β w).1 ν) = (β / α) * ∑ ν, η μ ν * raiseVec η w.2 ν := by
    simp only [canTrans1_fst_apply, coordXiCon_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 := lowerVec_raiseVec_apply hη w.2 μ; rw [lowerVec_apply] at h2
  rw [hsp, h2, coordXi_apply]

/-- Raised momentum component `ξ̃^μ = -(α / β) ȳ^μ + (1 / (1 + β^2 ξ̄^2)) ξ̄^μ` of `canTrans1`. -/
theorem coordXiCon_canTrans1 (hη : IsMinkowskiMetric η) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    coordXiCon η μ (canTrans1 η α β w) =
      -(α / β) * coordY μ w + (1 / (1 + β ^ 2 * minkowskiNormSq η w.2)) * coordXiCon η μ w := by
  rw [coordXiCon_apply, raiseVec_apply]
  have hsplit : (∑ ν, η μ ν * (canTrans1 η α β w).2 ν) =
      -(α / β) * (∑ ν, η μ ν * lowerVec η w.1 ν) +
        (1 / (1 + β ^ 2 * minkowskiNormSq η w.2)) * (∑ ν, η μ ν * w.2 ν) := by
    simp only [canTrans1_snd_apply, coordYCov_apply, coordXi_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 := raiseVec_lowerVec_apply hη w.1 μ; rw [raiseVec_apply] at h1
  rw [hsplit, h1, ← coordY_apply, ← raiseVec_apply, ← coordXiCon_apply]

/-- Composing `(ȳ, ξ̄) ↦ (x, p)` of Possibility 1 with `(x, p) ↦ (ỹ, ξ̃)` of Possibility 2 yields
`canTrans1`. -/
theorem canTrans1_eq_zLin2Inv_comp_zLin1 (hη : IsMinkowskiMetric η) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) {w : PhaseSpace ι}
    (hden : 1 + β ^ 2 * minkowskiNormSq η w.2 ≠ 0) :
    let xCon : EuclideanSpace ℝ ι := WithLp.toLp 2 fun μ ↦ zLin1XCon η β μ w
    let pCon : EuclideanSpace ℝ ι := WithLp.toLp 2 fun μ ↦ zLin1PCon η α β μ w
    canTrans1 η α β w = (zLin2InvY α β xCon pCon, lowerVec η (zLin2InvXiCon η α β xCon pCon)) := by
  intro xCon pCon
  have hcomb : α • xCon + β • pCon = β • raiseVec η w.2 := by
    ext μ; simpa [xCon, pCon, coordXiCon_apply] using alpha_zLin1XCon_add_beta_zLin1PCon η hβ μ w
  have hnorm : minkowskiNormSq η (α • xCon + β • pCon) = β ^ 2 * minkowskiNormSq η w.2 := by
    rw [hcomb, minkowskiNormSq_smul, minkowskiNormSq_raiseVec hη]
  have hnum : α * minkowskiInner η xCon pCon + β * minkowskiNormSq η pCon =
      -α * invZ w + β * (1 - α * β * invZ w) * minkowskiNormSq η w.2 := by
    rw [show α * minkowskiInner η xCon pCon + β * minkowskiNormSq η pCon =
        minkowskiInner η (α • xCon + β • pCon) pCon by
      simp only [minkowskiNormSq_def, minkowskiInner_def, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
      hcomb, ← inner_lowerVec_left hη, show lowerVec η (β • raiseVec η w.2) = β • w.2 by
      ext μ; have hlr := lowerVec_raiseVec_apply hη w.2 μ; rw [lowerVec_apply] at hlr ⊢
      simp only [PiLp.smul_apply, smul_eq_mul]; rw [← hlr, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring, PiLp.inner_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have hp : (∑ μ, pCon μ * (β * w.2 μ)) = -(α * (∑ μ, coordY μ w * w.2 μ)) +
        β * (1 - α * β * invZ w) * (∑ μ, coordXiCon η μ w * w.2 μ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ ↦ by simp only [pCon, zLin1PCon_apply]; field_simp
    have hxi : (∑ μ, coordXiCon η μ w * w.2 μ) = minkowskiNormSq η w.2 := by
      rw [minkowskiNormSq_def, ← inner_raiseVec_right, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [RCLike.inner_apply, conj_trivial, coordXiCon_apply]
    rw [hp, show (∑ μ, coordY μ w * w.2 μ) = invZ w by rw [invZ_apply]; simp [coordXi_apply],
      hxi]; ring
  have hxiTilde : zLin2InvXiCon η α β xCon pCon = raiseVec η (canTrans1 η α β w).2 := by
    ext μ; have hcon := coordXiCon_canTrans1 hη α β μ w; rw [coordXiCon_apply] at hcon
    rw [hcon, zLin2InvXiCon_apply, hnorm, hnum, alpha_zLin1XCon_add_beta_zLin1PCon η hβ μ w]
    simp only [pCon, zLin1PCon_apply]; field_simp; ring
  ext μ
  · rw [canTrans1_fst_apply, zLin2InvY_apply]
    have hm := alpha_zLin1XCon_add_beta_zLin1PCon η (α := α) hβ μ w
    dsimp only [xCon, pCon]; field_simp; linarith
  · rw [hxiTilde, lowerVec_raiseVec hη]

/-- Denominator preservation `1 + α^2 ỹ^2 = 1 + β^2 ξ̄^2` under `canTrans1`. -/
theorem one_add_alpha_sq_norm_canTrans1 (hη : IsMinkowskiMetric η) {α : ℝ} (hα : α ≠ 0)
    (β : ℝ) (w : PhaseSpace ι) :
    1 + α ^ 2 * minkowskiNormSq η (canTrans1 η α β w).1 = 1 + β ^ 2 * minkowskiNormSq η w.2 := by
  have h1 : (canTrans1 η α β w).1 = (β / α) • raiseVec η w.2 := by ext μ; simp [coordXiCon_apply]
  rw [h1, minkowskiNormSq_smul, minkowskiNormSq_raiseVec hη]; field_simp

/-- Denominator preservation `1 + β^2 ξ̄^2 = 1 + α^2 ỹ^2` under `canTrans1Inv`. -/
theorem one_add_beta_sq_norm_canTrans1Inv (hη : IsMinkowskiMetric η) (α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (w : PhaseSpace ι) :
    1 + β ^ 2 * minkowskiNormSq η (canTrans1Inv η α β w).2 =
      1 + α ^ 2 * minkowskiNormSq η w.1 := by
  have h2 : (canTrans1Inv η α β w).2 = (α / β) • lowerVec η w.1 := by ext μ; simp [coordYCov_apply]
  rw [h2, minkowskiNormSq_smul, minkowskiNormSq_lowerVec hη]; field_simp

/-- Left-inverse identity `canTrans1Inv (canTrans1 w) = w`. -/
theorem canTrans1Inv_canTrans1 (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (w : PhaseSpace ι) : canTrans1Inv η α β (canTrans1 η α β w) = w := by
  ext μ
  · rw [canTrans1Inv_fst_apply, coordXiCon_canTrans1 hη, one_add_alpha_sq_norm_canTrans1 hη hα]
    simp only [coordY_apply, canTrans1_fst_apply]; field_simp; ring
  · rw [canTrans1Inv_snd_apply, coordYCov_canTrans1 hη, coordXi_apply]; field_simp

/-- Right-inverse identity `canTrans1 (canTrans1Inv w) = w`. -/
theorem canTrans1_canTrans1Inv (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (w : PhaseSpace ι) : canTrans1 η α β (canTrans1Inv η α β w) = w := by
  have hcov : ∀ μ, coordYCov η μ (canTrans1Inv η α β w) =
      -(β / α) * coordXi μ w + (1 / (1 + α ^ 2 * minkowskiNormSq η w.1)) * coordYCov η μ w :=
    fun μ ↦ by
      rw [coordYCov_apply, lowerVec_apply]
      have hsp : (∑ ν, η μ ν * (canTrans1Inv η α β w).1 ν) =
          -(β / α) * (∑ ν, η μ ν * raiseVec η w.2 ν) +
            (1 / (1 + α ^ 2 * minkowskiNormSq η w.1)) * (∑ ν, η μ ν * w.1 ν) := by
        simp only [canTrans1Inv_fst_apply, coordXiCon_apply, coordY_apply, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hlr := lowerVec_raiseVec_apply hη w.2 μ; rw [lowerVec_apply] at hlr
      rw [hsp, hlr, ← coordXi_apply, ← lowerVec_apply, ← coordYCov_apply]
  have hcon : ∀ μ, coordXiCon η μ (canTrans1Inv η α β w) = (α / β) * coordY μ w := fun μ ↦ by
    have hrl := raiseVec_lowerVec_apply hη w.1 μ; rw [raiseVec_apply] at hrl
    rw [coordXiCon_apply, raiseVec_apply, coordY_apply, ← hrl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [canTrans1Inv_snd_apply, coordYCov_apply]; ring
  ext μ
  · rw [canTrans1_fst_apply, hcon, coordY_apply]; field_simp
  · rw [canTrans1_snd_apply, hcov, one_add_beta_sq_norm_canTrans1Inv hη α hβ]
    simp only [coordXi_apply, canTrans1Inv_snd_apply]; field_simp; ring

private theorem invZ_canTrans1 (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (w : PhaseSpace ι) : invZ (canTrans1 η α β w) =
      -invZ w + (β / α) * (minkowskiNormSq η w.2 / (1 + β ^ 2 * minkowskiNormSq η w.2)) := by
  rw [invZ_apply]
  simp only [coordY_apply, coordXi_apply, canTrans1_fst_apply, canTrans1_snd_apply]
  have hsplit : (∑ μ, (β / α) * coordXiCon η μ w *
        (-(α / β) * coordYCov η μ w + (1 / (1 + β ^ 2 * minkowskiNormSq η w.2)) * w.2 μ)) =
      -((β / α) * (α / β)) * (∑ μ, coordYCov η μ w * coordXiCon η μ w) +
        (β / α) * (1 / (1 + β ^ 2 * minkowskiNormSq η w.2)) *
          (∑ μ, coordXi μ w * coordXiCon η μ w) := by
    simp only [coordXi_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hxi : (∑ μ, coordXi μ w * coordXiCon η μ w) = minkowskiNormSq η w.2 := by
    have hv := invV_eq_minkowskiNormSq η w; rw [invV_apply] at hv; linarith
  rw [hsplit, show (β / α) * (α / β) = 1 by field_simp, invZ_eq_cov_con hη w, hxi]; ring

/-- Realization intertwining for position: `zLin2X` composed with `canTrans1` equals `zLin1X`. -/
theorem zLin2X_canTrans1 (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {w : PhaseSpace ι} (hden : 1 + β ^ 2 * minkowskiNormSq η w.2 ≠ 0) (μ : ι) :
    zLin2X η α β μ (canTrans1 η α β w) = zLin1X η β μ w := by
  rw [zLin2X_apply, zLin1X_apply, invZ_canTrans1 hη hα hβ, coordYCov_canTrans1 hη]
  simp only [coordXi_apply, canTrans1_snd_apply]; field_simp; ring

/-- Realization intertwining for momentum: `zLin2P` composed with `canTrans1` equals `zLin1P`. -/
theorem zLin2P_canTrans1 (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {w : PhaseSpace ι} (hden : 1 + β ^ 2 * minkowskiNormSq η w.2 ≠ 0) (μ : ι) :
    zLin2P η α μ (canTrans1 η α β w) = zLin1P η α β μ w := by
  rw [zLin2P_apply, zLin1P_apply, invZ_canTrans1 hη hα hβ, coordYCov_canTrans1 hη]
  simp only [coordXi_apply, canTrans1_snd_apply]; field_simp; ring

omit [DecidableEq ι] in
/-- Darboux Poisson bracket `{ỹ^μ, ỹ^ν} = 0` for `canTrans1`. -/
theorem canonicalBracket_canTrans1_fst_fst (η : Matrix ι ι ℝ) (α β : ℝ)
    (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (fun w' ↦ (canTrans1 η α β w').1 μ)
      (fun w' ↦ (canTrans1 η α β w').1 ν) w = 0 := by
  classical
  simp only [canTrans1_fst_apply]
  rw [canonicalBracket_const_mul_left, canonicalBracket_const_mul_right]
  simp [canonicalBracket_eq_sum]

/-- Darboux Poisson bracket `{ỹ^μ, ξ̃_ν} = δ^μ_ν` for `canTrans1` on `1 + β^2 ξ̄^2 ≠ 0`. -/
theorem canonicalBracket_canTrans1_fst_snd (hη : IsMinkowskiMetric η) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) {w : PhaseSpace ι}
    (hden : 1 + β ^ 2 * minkowskiNormSq η w.2 ≠ 0) (μ ν : ι) :
    canonicalBracket (fun w' ↦ (canTrans1 η α β w').1 μ)
      (fun w' ↦ (canTrans1 η α β w').2 ν) w = if μ = ν then 1 else 0 :=
  (darboux_xiLinearPos hη hα hβ (hasInvariantPartials_inv_one_add_snd hη (β ^ 2) hden)).1 μ ν

/-- Darboux Poisson bracket `{ξ̃_μ, ξ̃_ν} = 0` for `canTrans1` on `1 + β^2 ξ̄^2 ≠ 0`. -/
theorem canonicalBracket_canTrans1_snd_snd (hη : IsMinkowskiMetric η) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) {w : PhaseSpace ι}
    (hden : 1 + β ^ 2 * minkowskiNormSq η w.2 ≠ 0) (μ ν : ι) :
    canonicalBracket (fun w' ↦ (canTrans1 η α β w').2 μ)
      (fun w' ↦ (canTrans1 η α β w').2 ν) w = 0 :=
  (darboux_xiLinearPos hη hα hβ (hasInvariantPartials_inv_one_add_snd hη (β ^ 2) hden)).2 μ ν

private theorem differentiableAt_canTrans1 {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η)
    (α β : ℝ) {w : PhaseSpace ι} (hden : 1 + β ^ 2 * minkowskiNormSq η w.2 ≠ 0) :
    DifferentiableAt ℝ (canTrans1 η α β) w := by
  have hd := ((hasInvariantPartials_const η 1 w).add
    ((hasInvariantPartials_minkowskiNormSq_snd hη w).const_mul (β ^ 2))).diff
  have hinv : DifferentiableAt ℝ (fun w' ↦ 1 / (1 + β ^ 2 * minkowskiNormSq η w'.2)) w := by
    simp_rw [one_div]; exact hd.fun_inv hden
  exact differentiableAt_phaseSpace_mk (fun μ ↦ (differentiableAt_coordXiCon η μ w).const_mul _)
    (fun μ ↦ ((differentiableAt_coordYCov η μ w).const_mul _).add
      (hinv.fun_mul (differentiableAt_coordXi μ w)))

private theorem differentiableAt_canTrans1Inv {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η)
    (α β : ℝ) {w : PhaseSpace ι} (hden : 1 + α ^ 2 * minkowskiNormSq η w.1 ≠ 0) :
    DifferentiableAt ℝ (canTrans1Inv η α β) w := by
  have hd := ((hasInvariantPartials_const η 1 w).add
    ((hasInvariantPartials_minkowskiNormSq_fst hη w).const_mul (α ^ 2))).diff
  have hinv : DifferentiableAt ℝ (fun w' ↦ 1 / (1 + α ^ 2 * minkowskiNormSq η w'.1)) w := by
    simp_rw [one_div]; exact hd.fun_inv hden
  exact differentiableAt_phaseSpace_mk
    (fun μ ↦ ((differentiableAt_coordXiCon η μ w).const_mul _).add
      (hinv.fun_mul (differentiableAt_coordY μ w)))
    (fun μ ↦ (differentiableAt_coordYCov η μ w).const_mul _)

/-- Linear equivalence packaging `fderiv ℝ (canTrans1 η α β) w` on `1 + β^2 ξ̄^2 ≠ 0`. -/
noncomputable def canTrans1JacobianEquiv (hη : IsMinkowskiMetric η) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) {w : PhaseSpace ι}
    (hden : 1 + β ^ 2 * minkowskiNormSq η w.2 ≠ 0) : PhaseSpace ι ≃ₗ[ℝ] PhaseSpace ι :=
  darbouxJacEquiv (differentiableAt_canTrans1 hη α β hden)
    (fun μ ν ↦ canonicalBracket_canTrans1_fst_fst η α β μ ν w)
    (canonicalBracket_canTrans1_fst_snd hη hα hβ hden)
    (canonicalBracket_canTrans1_snd_snd hη hα hβ hden)

@[simp] theorem canTrans1JacobianEquiv_apply (hη : IsMinkowskiMetric η) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) {w : PhaseSpace ι}
    (hden : 1 + β ^ 2 * minkowskiNormSq η w.2 ≠ 0) (u : PhaseSpace ι) :
    canTrans1JacobianEquiv hη hα hβ hden u = fderiv ℝ (canTrans1 η α β) w u := by
  rw [canTrans1JacobianEquiv]; rfl

@[simp] theorem canTrans1JacobianEquiv_symm_apply (hη : IsMinkowskiMetric η) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) {w : PhaseSpace ι}
    (hden : 1 + β ^ 2 * minkowskiNormSq η w.2 ≠ 0) (z : PhaseSpace ι) :
    (canTrans1JacobianEquiv hη hα hβ hden).symm z =
      fderiv ℝ (canTrans1Inv η α β) (canTrans1 η α β w) z := by
  have hden' : 1 + α ^ 2 * minkowskiNormSq η (canTrans1 η α β w).1 ≠ 0 := by
    rwa [one_add_alpha_sq_norm_canTrans1 hη hα]
  exact darbouxJacEquiv_symm_eq_fderiv_inv (differentiableAt_canTrans1 hη α β hden)
    (differentiableAt_canTrans1Inv hη α β hden')
    (Filter.EventuallyEq.of_eq (funext (canTrans1Inv_canTrans1 hη hα hβ))) _ _ _ z

/-- `canTrans1JacobianEquiv` is a linear symplectomorphism of `TauCeti.stdSymplecticForm`. -/
theorem isSymplectomorphism_canTrans1JacobianEquiv (hη : IsMinkowskiMetric η) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) {w : PhaseSpace ι}
    (hden : 1 + β ^ 2 * minkowskiNormSq η w.2 ≠ 0) :
    TauCeti.SymplecticForm.IsSymplectomorphism
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι))
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι))
      (canTrans1JacobianEquiv hη hα hβ hden) :=
  isSymplectomorphism_darbouxJacEquiv _ _ _ _

end CanTrans1

/-! ### 2. Canonical Transformation `t2` and Type-2 Generating Function `\mathcal{F}_2` -/

section CanTrans2

variable {ι : Type*} [Fintype ι]

/-- Identity `1 + (β p + α x)^2 = 1 + (β ξ̄)^2` for Possibility 1. -/
theorem one_add_norm_beta_zLin1P_add_alpha_zLin1X (η : Matrix ι ι ℝ) {α β : ℝ} (hβ : β ≠ 0)
    (w : PhaseSpace ι) :
    let xCov : EuclideanSpace ℝ ι := WithLp.toLp 2 fun μ ↦ zLin1X η β μ w
    let pCov : EuclideanSpace ℝ ι := WithLp.toLp 2 fun μ ↦ zLin1P η α β μ w
    1 + minkowskiNormSq η (β • pCov + α • xCov) = 1 + β ^ 2 * minkowskiNormSq η w.2 := by
  intro xCov pCov
  have hcomb : β • pCov + α • xCov = β • w.2 := by
    ext μ; simpa [xCov, pCov, coordXi_apply, add_comm] using
      alpha_zLin1X_add_beta_zLin1P η (α := α) hβ μ w
  rw [hcomb, minkowskiNormSq_smul]

/-- Canonical transformation `t2` from `\label{e2}` to `\label{e8}`. -/
noncomputable def canTrans2 (η : Matrix ι ι ℝ) (β : ℝ) (w : PhaseSpace ι) : PhaseSpace ι :=
  (WithLp.toLp 2 fun μ ↦ (coordY μ w + β ^ 2 * invZ w * coordXiCon η μ w) *
      Real.sqrt (1 + β ^ 2 * minkowskiNormSq η w.2),
    WithLp.toLp 2 fun μ ↦ coordXi μ w / Real.sqrt (1 + β ^ 2 * minkowskiNormSq η w.2))

theorem canTrans2_def (η : Matrix ι ι ℝ) (β : ℝ) (w : PhaseSpace ι) :
    canTrans2 η β w = (WithLp.toLp 2 fun μ ↦ (coordY μ w + β ^ 2 * invZ w * coordXiCon η μ w) *
        Real.sqrt (1 + β ^ 2 * minkowskiNormSq η w.2),
      WithLp.toLp 2 fun μ ↦ coordXi μ w /
        Real.sqrt (1 + β ^ 2 * minkowskiNormSq η w.2)) := by rw [canTrans2]

@[simp, grind =] theorem canTrans2_fst_apply (η : Matrix ι ι ℝ) (β : ℝ)
    (w : PhaseSpace ι) (μ : ι) : (canTrans2 η β w).1 μ =
      (coordY μ w + β ^ 2 * invZ w * coordXiCon η μ w) *
        Real.sqrt (1 + β ^ 2 * minkowskiNormSq η w.2) := by rw [canTrans2_def]

@[simp, grind =] theorem canTrans2_snd_apply (η : Matrix ι ι ℝ) (β : ℝ)
    (w : PhaseSpace ι) (μ : ι) : (canTrans2 η β w).2 μ =
      coordXi μ w / Real.sqrt (1 + β ^ 2 * minkowskiNormSq η w.2) := by rw [canTrans2_def]

/-- Inverse canonical transformation `canTrans2Inv` from `\label{e8}` back to `\label{e2}`. -/
noncomputable def canTrans2Inv (η : Matrix ι ι ℝ) (β : ℝ) (w : PhaseSpace ι) : PhaseSpace ι :=
  (WithLp.toLp 2 fun μ ↦ (coordY μ w - β ^ 2 * invZ w * coordXiCon η μ w) *
      Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2),
    WithLp.toLp 2 fun μ ↦ coordXi μ w / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2))

theorem canTrans2Inv_def (η : Matrix ι ι ℝ) (β : ℝ) (w : PhaseSpace ι) :
    canTrans2Inv η β w = (WithLp.toLp 2 fun μ ↦ (coordY μ w - β ^ 2 * invZ w * coordXiCon η μ w) *
        Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2),
      WithLp.toLp 2 fun μ ↦ coordXi μ w /
        Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2)) := by rw [canTrans2Inv]

@[simp, grind =] theorem canTrans2Inv_fst_apply (η : Matrix ι ι ℝ) (β : ℝ)
    (w : PhaseSpace ι) (μ : ι) : (canTrans2Inv η β w).1 μ =
      (coordY μ w - β ^ 2 * invZ w * coordXiCon η μ w) *
        Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) := by rw [canTrans2Inv_def]

@[simp, grind =] theorem canTrans2Inv_snd_apply (η : Matrix ι ι ℝ) (β : ℝ)
    (w : PhaseSpace ι) (μ : ι) : (canTrans2Inv η β w).2 μ =
      coordXi μ w / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) := by rw [canTrans2Inv_def]

private theorem canTrans2Inv_eq_canTrans2_neg (η : Matrix ι ι ℝ) (β : ℝ) :
    canTrans2Inv η β = canTrans2 (-η) β := by
  funext w; ext μ
  · simp only [canTrans2Inv_fst_apply, canTrans2_fst_apply, coordXiCon_neg, minkowskiNormSq_neg]
    congr 1 <;> [ring; (congr 1; ring)]
  · simp only [canTrans2Inv_snd_apply, canTrans2_snd_apply, minkowskiNormSq_neg]; congr 2; ring

variable [DecidableEq ι] {η : Matrix ι ι ℝ}

/-- Lowered position `y_μ = (ȳ_μ + β^2 z̄ ξ̄_μ) √(1 + β^2 ξ̄^2)` of `canTrans2`. -/
theorem coordYCov_canTrans2 (hη : IsMinkowskiMetric η) (β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    coordYCov η μ (canTrans2 η β w) = (coordYCov η μ w + β ^ 2 * invZ w * coordXi μ w) *
      Real.sqrt (1 + β ^ 2 * minkowskiNormSq η w.2) := by
  rw [coordYCov_apply, lowerVec_apply]
  have hsp : (∑ ν, η μ ν * (canTrans2 η β w).1 ν) =
      ((∑ ν, η μ ν * coordY ν w) + β ^ 2 * invZ w * (∑ ν, η μ ν * raiseVec η w.2 ν)) *
        Real.sqrt (1 + β ^ 2 * minkowskiNormSq η w.2) := by
    simp only [canTrans2_fst_apply, coordXiCon_apply, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlr := lowerVec_raiseVec_apply hη w.2 μ; rw [lowerVec_apply] at hlr
  rw [hsp, ← coordYCov_eq_sum, hlr, coordXi_apply]

/-- Substituting `(zLin1X, zLin1P)` into `(vDepInvY, vDepInvXi)` produces `canTrans2`. -/
theorem canTrans2_eq_vDepInv_comp_zLin1 (hη : IsMinkowskiMetric η) {α β : ℝ} (hβ : β ≠ 0)
    (w : PhaseSpace ι) :
    let xCov : EuclideanSpace ℝ ι := WithLp.toLp 2 fun μ ↦ zLin1X η β μ w
    let pCov : EuclideanSpace ℝ ι := WithLp.toLp 2 fun μ ↦ zLin1P η α β μ w
    canTrans2 η β w = (raiseVec η (vDepInvY η α β xCov pCov), vDepInvXi η α β xCov pCov) := by
  intro xCov pCov
  have hnorm := one_add_norm_beta_zLin1P_add_alpha_zLin1X η (α := α) hβ w
  ext μ
  · rw [raiseVec_apply]
    have hx : vDepInvY η α β xCov pCov = lowerVec η (canTrans2 η β w).1 := by
      ext ν; rw [vDepInvY_apply, hnorm, ← coordYCov_apply, coordYCov_canTrans2 hη]
      simp [xCov, zLin1X_apply]
    rw [hx, ← raiseVec_apply, raiseVec_lowerVec_apply hη]
  · rw [canTrans2_snd_apply, vDepInvXi_apply, hnorm]
    have hcomb' : β * pCov μ + α * xCov μ = β * coordXi μ w := by
      simpa [xCov, pCov, add_comm] using alpha_zLin1X_add_beta_zLin1P η (α := α) hβ μ w
    rw [hcomb']; field_simp

omit [DecidableEq ι] in
/-- Reciprocal norm identity `1 - β^2 ξ^2 = 1 / (1 + β^2 ξ̄^2)` under `canTrans2`. -/
theorem one_sub_beta_sq_norm_canTrans2 (η : Matrix ι ι ℝ) (β : ℝ) {w : PhaseSpace ι}
    (hpos : 0 < 1 + β ^ 2 * minkowskiNormSq η w.2) :
    1 - β ^ 2 * minkowskiNormSq η (canTrans2 η β w).2 =
      1 / (1 + β ^ 2 * minkowskiNormSq η w.2) := by
  have hsmul : (canTrans2 η β w).2 = (1 / Real.sqrt (1 + β ^ 2 * minkowskiNormSq η w.2)) • w.2 := by
    ext μ; simp [canTrans2_snd_apply, coordXi_apply, div_eq_inv_mul]
  rw [hsmul, minkowskiNormSq_smul, one_div, inv_pow, Real.sq_sqrt hpos.le]
  have hne := hpos.ne'; field_simp; ring

omit [DecidableEq ι] in
/-- Reciprocal norm identity `1 + β^2 ξ̄^2 = 1 / (1 - β^2 ξ^2)` under `canTrans2Inv`. -/
theorem one_add_beta_sq_norm_canTrans2Inv (η : Matrix ι ι ℝ) (β : ℝ) {w : PhaseSpace ι}
    (hpos : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) :
    1 + β ^ 2 * minkowskiNormSq η (canTrans2Inv η β w).2 =
      1 / (1 - β ^ 2 * minkowskiNormSq η w.2) := by
  have hpos' : 0 < 1 + β ^ 2 * minkowskiNormSq (-η) w.2 := by rw [minkowskiNormSq_neg]; linarith
  have h := one_sub_beta_sq_norm_canTrans2 (-η) β hpos'
  rw [← canTrans2Inv_eq_canTrans2_neg, minkowskiNormSq_neg, minkowskiNormSq_neg] at h
  convert h using 1 <;> ring

omit [DecidableEq ι] in
/-- Left-inverse identity `canTrans2Inv (canTrans2 w) = w` on `0 < 1 + β^2 ξ̄^2`. -/
theorem canTrans2Inv_canTrans2 (η : Matrix ι ι ℝ) (β : ℝ) {w : PhaseSpace ι}
    (hpos : 0 < 1 + β ^ 2 * minkowskiNormSq η w.2) :
    canTrans2Inv η β (canTrans2 η β w) = w := by
  let S := Real.sqrt (1 + β ^ 2 * minkowskiNormSq η w.2)
  have hS : S ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hS2 : S ^ 2 = 1 + β ^ 2 * minkowskiNormSq η w.2 := Real.sq_sqrt hpos.le
  have hsqrt : Real.sqrt (1 - β ^ 2 * minkowskiNormSq η (canTrans2 η β w).2) = 1 / S := by
    rw [one_sub_beta_sq_norm_canTrans2 η β hpos, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hz : invZ (canTrans2 η β w) = invZ w * S ^ 2 := by
    rw [invZ_apply]
    simp only [coordY_apply, coordXi_apply, canTrans2_fst_apply, canTrans2_snd_apply]
    have hsp : (∑ μ, (w.1 μ + β ^ 2 * invZ w * coordXiCon η μ w) * S * (w.2 μ / S)) =
        (∑ μ, coordY μ w * coordXi μ w) +
          β ^ 2 * invZ w * (∑ μ, coordXi μ w * coordXiCon η μ w) := by
      simp only [coordY_apply, coordXi_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ ↦ by
        change (w.1 μ + β ^ 2 * invZ w * coordXiCon η μ w) * S * (w.2 μ / S) = _; field_simp
    have hxi : (∑ μ, coordXi μ w * coordXiCon η μ w) = minkowskiNormSq η w.2 := by
      have hv := invV_eq_minkowskiNormSq η w; rw [invV_apply] at hv; linarith
    rw [hsp, ← invZ_apply, hxi, hS2]; ring
  have hcon : ∀ μ, coordXiCon η μ (canTrans2 η β w) = coordXiCon η μ w / S := fun μ ↦ by
    simp only [coordXiCon_eq_sum, coordXi_apply, canTrans2_snd_apply, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  ext μ
  · rw [canTrans2Inv_fst_apply, hsqrt, hz, hcon]; simp only [coordY_apply, canTrans2_fst_apply]
    change ((w.1 μ + β ^ 2 * invZ w * coordXiCon η μ w) * S -
      β ^ 2 * (invZ w * S ^ 2) * (coordXiCon η μ w / S)) * (1 / S) = w.1 μ; field_simp; ring
  · rw [canTrans2Inv_snd_apply, hsqrt]; simp only [coordXi_apply, canTrans2_snd_apply]
    change (w.2 μ / S) / (1 / S) = w.2 μ; field_simp

omit [DecidableEq ι] in
/-- Right-inverse identity `canTrans2 (canTrans2Inv w) = w` on `0 < 1 - β^2 ξ^2`. -/
theorem canTrans2_canTrans2Inv (η : Matrix ι ι ℝ) (β : ℝ) {w : PhaseSpace ι}
    (hpos : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) :
    canTrans2 η β (canTrans2Inv η β w) = w := by
  have hpos' : 0 < 1 + β ^ 2 * minkowskiNormSq (-η) w.2 := by rw [minkowskiNormSq_neg]; linarith
  have h := canTrans2Inv_canTrans2 (-η) β hpos'
  rwa [canTrans2Inv_eq_canTrans2_neg (-η) β, neg_neg, ← canTrans2Inv_eq_canTrans2_neg] at h

/-- Realization intertwining for position: `vDepX` composed with `canTrans2` equals `zLin1X`. -/
theorem vDepX_canTrans2 (hη : IsMinkowskiMetric η) (β : ℝ) {w : PhaseSpace ι}
    (hpos : 0 < 1 + β ^ 2 * minkowskiNormSq η w.2) (μ : ι) :
    vDepX η β μ (canTrans2 η β w) = zLin1X η β μ w := by
  have hS : Real.sqrt (1 + β ^ 2 * minkowskiNormSq η w.2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  rw [vDepX_apply, zLin1X_apply, coordYCov_canTrans2 hη, one_sub_beta_sq_norm_canTrans2 η β hpos,
    Real.sqrt_div zero_le_one, Real.sqrt_one]; field_simp

/-- Realization intertwining for momentum: `vDepP` composed with `canTrans2` equals `zLin1P`. -/
theorem vDepP_canTrans2 (hη : IsMinkowskiMetric η) (α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    {w : PhaseSpace ι} (hpos : 0 < 1 + β ^ 2 * minkowskiNormSq η w.2) (μ : ι) :
    vDepP η α β μ (canTrans2 η β w) = zLin1P η α β μ w := by
  have hS : Real.sqrt (1 + β ^ 2 * minkowskiNormSq η w.2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  rw [vDepP_apply, zLin1P_apply, coordYCov_canTrans2 hη,
    one_sub_beta_sq_norm_canTrans2 η β hpos, Real.sqrt_div zero_le_one, Real.sqrt_one]
  simp only [coordXi_apply, canTrans2_snd_apply]; field_simp; ring

private theorem canTrans2_cov_brackets (hη : IsMinkowskiMetric η) (β : ℝ) {w : PhaseSpace ι}
    (hpos : 0 < 1 + β ^ 2 * minkowskiNormSq η w.2) :
    let a : PhaseSpace ι → ℝ := fun u ↦ Real.sqrt (1 + β ^ 2 * minkowskiNormSq η u.2)
    let b : PhaseSpace ι → ℝ := fun u ↦ β ^ 2 * invZ u * a u
    let d : PhaseSpace ι → ℝ := fun u ↦ 1 / a u
    (∀ μ, DifferentiableAt ℝ (ansatzX η a b μ) w) ∧
    (∀ μ ν, canonicalBracket (ansatzX η a b μ) (ansatzX η a b ν) w = 0) ∧
    (∀ μ ν, canonicalBracket (ansatzX η a b μ) (ansatzP η (fun _ ↦ 0) d ν) w = η μ ν) ∧
    (∀ μ ν, canonicalBracket (ansatzP η (fun _ ↦ 0) d μ) (ansatzP η (fun _ ↦ 0) d ν) w = 0) := by
  intro a b d
  let S := Real.sqrt (1 + β ^ 2 * minkowskiNormSq η w.2)
  have hS : S ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hS2 : S ^ 2 = 1 + 2 * β ^ 2 * invV η w := by
    dsimp only [S]; rw [Real.sq_sqrt hpos.le, invV_eq_minkowskiNormSq]; ring
  have hS3 : S ^ 3 = (1 + 2 * β ^ 2 * invV η w) * S := by rw [pow_succ', mul_comm, hS2]
  have hq : HasInvariantPartials η (fun w' ↦ 1 + β ^ 2 * minkowskiNormSq η w'.2) w
      0 (2 * β ^ 2) 0 := by
    convert (hasInvariantPartials_const η 1 w).add
      ((hasInvariantPartials_minkowskiNormSq_snd hη w).const_mul (β ^ 2)) using 1 <;> ring
  have ha : HasInvariantPartials η a w 0 (β ^ 2 / S) 0 := by
    convert hq.sqrt hpos.ne' using 1 <;> [simp; (dsimp only [S]; field_simp); simp]
  have hb : HasInvariantPartials η b w 0 (β ^ 4 * invZ w / S) (β ^ 2 * S) := by
    convert ((hasInvariantPartials_invZ η w).const_mul (β ^ 2)).mul ha using 1 <;>
      (dsimp only [a, S]; ring)
  have hc := hasInvariantPartials_const η 0 w
  have hd : HasInvariantPartials η d w 0 (-β ^ 2 / S ^ 3) 0 := by
    convert (hasInvariantPartials_const η 1 w).div ha hS using 1 <;>
      [dsimp only [a, S]; (dsimp only [a, S]; field_simp); dsimp only [a, S]] <;> ring
  have haw : a w = S := rfl
  have hbw : b w = β ^ 2 * invZ w * S := rfl
  have hdw : d w = 1 / S := rfl
  refine ⟨fun μ ↦ differentiableAt_ansatzX η ha.diff hb.diff μ,
    fun μ ν ↦ ?_, fun μ ν ↦ ?_, fun μ ν ↦ ?_⟩
  · rw [canonicalBracket_ansatzX_ansatzX hη ha hb μ ν, ha.canonicalBracket_eq hη hb, haw, hbw]
    refine mul_eq_zero_of_left ?_ _; field_simp; rw [hS2]; ring
  · rw [canonicalBracket_ansatzX_ansatzP hη ha hb hc hd μ ν,
      ha.canonicalBracket_eq hη hc, ha.canonicalBracket_eq hη hd,
      hb.canonicalBracket_eq hη hc, hb.canonicalBracket_eq hη hd, haw, hbw, hdw]
    field_simp; rw [hS3, hS2]; ring
  · rw [canonicalBracket_ansatzP_ansatzP hη hc hd μ ν, hc.canonicalBracket_eq hη hd]; ring

private theorem canTrans2_fst_eq_sum_ansatzX (hη : IsMinkowskiMetric η) (β : ℝ) (μ : ι) :
    (fun w' : PhaseSpace ι ↦ (canTrans2 η β w').1 μ) = fun w' ↦ ∑ ρ, η μ ρ *
      ansatzX η (fun u ↦ Real.sqrt (1 + β ^ 2 * minkowskiNormSq η u.2))
        (fun u ↦ β ^ 2 * invZ u * Real.sqrt (1 + β ^ 2 * minkowskiNormSq η u.2)) ρ w' := by
  funext w'; have h := raiseVec_lowerVec_apply hη (canTrans2 η β w').1 μ; rw [raiseVec_apply] at h
  rw [← h]; exact Finset.sum_congr rfl fun ρ _ ↦ by
    rw [← coordYCov_apply, coordYCov_canTrans2 hη, ansatzX_apply]; ring

omit [DecidableEq ι] in
private theorem canTrans2_snd_eq_ansatzP (η : Matrix ι ι ℝ) (β : ℝ) (ν : ι) :
    (fun w' : PhaseSpace ι ↦ (canTrans2 η β w').2 ν) =
      ansatzP η (fun _ ↦ 0) (fun u ↦ 1 / Real.sqrt (1 + β ^ 2 * minkowskiNormSq η u.2)) ν := by
  funext w'; simp only [canTrans2_snd_apply, ansatzP_apply]; ring

/-- Darboux Poisson bracket `{y^μ, y^ν} = 0` for `canTrans2` on `0 < 1 + β^2 ξ̄^2`. -/
theorem canonicalBracket_canTrans2_fst_fst (hη : IsMinkowskiMetric η) (β : ℝ)
    {w : PhaseSpace ι} (hpos : 0 < 1 + β ^ 2 * minkowskiNormSq η w.2) (μ ν : ι) :
    canonicalBracket (fun w' ↦ (canTrans2 η β w').1 μ)
      (fun w' ↦ (canTrans2 η β w').1 ν) w = 0 := by
  obtain ⟨hdiff, hxx, -, -⟩ := canTrans2_cov_brackets hη β hpos
  rw [canTrans2_fst_eq_sum_ansatzX hη β μ, canTrans2_fst_eq_sum_ansatzX hη β ν,
    canonicalBracket_finset_sum_left Finset.univ _ (fun ρ _ ↦ (hdiff ρ).const_mul _)]
  refine Finset.sum_eq_zero fun ρ _ ↦ ?_
  rw [canonicalBracket_const_mul_left,
    canonicalBracket_finset_sum_right _ Finset.univ (fun σ _ ↦ (hdiff σ).const_mul _)]
  simp_rw [canonicalBracket_const_mul_right, hxx]; simp

/-- Darboux Poisson bracket `{y^μ, ξ_ν} = δ^μ_ν` for `canTrans2` on `0 < 1 + β^2 ξ̄^2`. -/
theorem canonicalBracket_canTrans2_fst_snd (hη : IsMinkowskiMetric η) (β : ℝ)
    {w : PhaseSpace ι} (hpos : 0 < 1 + β ^ 2 * minkowskiNormSq η w.2) (μ ν : ι) :
    canonicalBracket (fun w' ↦ (canTrans2 η β w').1 μ)
      (fun w' ↦ (canTrans2 η β w').2 ν) w = if μ = ν then 1 else 0 := by
  obtain ⟨hdiff, -, hxp, -⟩ := canTrans2_cov_brackets hη β hpos
  rw [canTrans2_fst_eq_sum_ansatzX hη β μ, canTrans2_snd_eq_ansatzP η β ν,
    canonicalBracket_finset_sum_left Finset.univ _ (fun ρ _ ↦ (hdiff ρ).const_mul _)]
  simp_rw [canonicalBracket_const_mul_left, hxp]; exact hη.sum_mul μ ν

/-- Darboux Poisson bracket `{ξ_μ, ξ_ν} = 0` for `canTrans2` on `0 < 1 + β^2 ξ̄^2`. -/
theorem canonicalBracket_canTrans2_snd_snd (hη : IsMinkowskiMetric η) (β : ℝ)
    {w : PhaseSpace ι} (hpos : 0 < 1 + β ^ 2 * minkowskiNormSq η w.2) (μ ν : ι) :
    canonicalBracket (fun w' ↦ (canTrans2 η β w').2 μ)
      (fun w' ↦ (canTrans2 η β w').2 ν) w = 0 := by
  obtain ⟨-, -, -, hpp⟩ := canTrans2_cov_brackets hη β hpos
  rw [canTrans2_snd_eq_ansatzP η β μ, canTrans2_snd_eq_ansatzP η β ν]; exact hpp μ ν

private theorem differentiableAt_canTrans2 (hη : IsMinkowskiMetric η) (β : ℝ)
    {w : PhaseSpace ι} (hpos : 0 < 1 + β ^ 2 * minkowskiNormSq η w.2) :
    DifferentiableAt ℝ (canTrans2 η β) w := by
  have hs := (((hasInvariantPartials_const η 1 w).add
    ((hasInvariantPartials_minkowskiNormSq_snd hη w).const_mul (β ^ 2))).diff).sqrt hpos.ne'
  have hinv := hs.fun_inv (Real.sqrt_pos.2 hpos).ne'
  exact differentiableAt_phaseSpace_mk
    (fun μ ↦ ((differentiableAt_coordY μ w).add (((differentiableAt_invZ w).const_mul
      (β ^ 2)).fun_mul (differentiableAt_coordXiCon η μ w))).fun_mul hs)
    (fun μ ↦ by simp_rw [div_eq_mul_inv]; exact (differentiableAt_coordXi μ w).fun_mul hinv)

private theorem differentiableAt_canTrans2Inv (hη : IsMinkowskiMetric η) (β : ℝ)
    {w : PhaseSpace ι} (hpos : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) :
    DifferentiableAt ℝ (canTrans2Inv η β) w := by
  have hpos' : 0 < 1 + β ^ 2 * minkowskiNormSq (-η) w.2 := by rw [minkowskiNormSq_neg]; linarith
  rw [canTrans2Inv_eq_canTrans2_neg]
  exact differentiableAt_canTrans2 (isMinkowskiMetric_neg hη) β hpos'

/-- Linear equivalence packaging `fderiv ℝ (canTrans2 η β) w` on `0 < 1 + β^2 ξ̄^2`. -/
noncomputable def canTrans2JacobianEquiv (hη : IsMinkowskiMetric η) (β : ℝ)
    {w : PhaseSpace ι} (hpos : 0 < 1 + β ^ 2 * minkowskiNormSq η w.2) :
    PhaseSpace ι ≃ₗ[ℝ] PhaseSpace ι :=
  darbouxJacEquiv (differentiableAt_canTrans2 hη β hpos)
    (canonicalBracket_canTrans2_fst_fst hη β hpos)
    (canonicalBracket_canTrans2_fst_snd hη β hpos)
    (canonicalBracket_canTrans2_snd_snd hη β hpos)

@[simp] theorem canTrans2JacobianEquiv_apply (hη : IsMinkowskiMetric η) (β : ℝ)
    {w : PhaseSpace ι} (hpos : 0 < 1 + β ^ 2 * minkowskiNormSq η w.2) (u : PhaseSpace ι) :
    canTrans2JacobianEquiv hη β hpos u = fderiv ℝ (canTrans2 η β) w u := by
  rw [canTrans2JacobianEquiv]; rfl

@[simp] theorem canTrans2JacobianEquiv_symm_apply (hη : IsMinkowskiMetric η) (β : ℝ)
    {w : PhaseSpace ι} (hpos : 0 < 1 + β ^ 2 * minkowskiNormSq η w.2) (z : PhaseSpace ι) :
    (canTrans2JacobianEquiv hη β hpos).symm z =
      fderiv ℝ (canTrans2Inv η β) (canTrans2 η β w) z := by
  have hpos' : 0 < 1 - β ^ 2 * minkowskiNormSq η (canTrans2 η β w).2 := by
    rw [one_sub_beta_sq_norm_canTrans2 η β hpos]; positivity
  have hopen : IsOpen {w' : PhaseSpace ι | 0 < 1 + β ^ 2 * minkowskiNormSq η w'.2} := by
    have hcont : Continuous (fun w' : PhaseSpace ι ↦ 1 + β ^ 2 * minkowskiNormSq η w'.2) := by
      rw [show (fun w' : PhaseSpace ι ↦ 1 + β ^ 2 * minkowskiNormSq η w'.2) =
        fun w' ↦ 1 + 2 * β ^ 2 * invV η w' from funext fun _ ↦ by
          rw [invV_eq_minkowskiNormSq]; ring]
      exact continuous_const.add (continuous_const.mul (differentiable_invV η).continuous)
    exact isOpen_lt continuous_const hcont
  exact darbouxJacEquiv_symm_eq_fderiv_inv (differentiableAt_canTrans2 hη β hpos)
    (differentiableAt_canTrans2Inv hη β hpos')
    (Filter.eventuallyEq_iff_exists_mem.2
      ⟨_, hopen.mem_nhds hpos, fun _ hw' ↦ canTrans2Inv_canTrans2 η β hw'⟩) _ _ _ z

/-- `canTrans2JacobianEquiv` is a linear symplectomorphism of `TauCeti.stdSymplecticForm`. -/
theorem isSymplectomorphism_canTrans2JacobianEquiv (hη : IsMinkowskiMetric η) (β : ℝ)
    {w : PhaseSpace ι} (hpos : 0 < 1 + β ^ 2 * minkowskiNormSq η w.2) :
    TauCeti.SymplecticForm.IsSymplectomorphism
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι))
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι))
      (canTrans2JacobianEquiv hη β hpos) :=
  isSymplectomorphism_darbouxJacEquiv _ _ _ _

end CanTrans2

/-! ### 3. Type-2 Generating Function `\mathcal{F}_2^{(β, Λ)}` -/

section GenFuncF2

variable {ι : Type*} [Fintype ι]

/-- Type-2 generating function `\mathcal{F}_2^{(β, Λ)}(ȳ, ξ̃) = ((Λ ȳ) · ξ̃) / √(1 - β^2 ξ̃^2)`. -/
noncomputable def genFuncF2 (η : Matrix ι ι ℝ) (β : ℝ) (Λ : Matrix ι ι ℝ)
    (yBar xiTilde : EuclideanSpace ℝ ι) : ℝ :=
  ⟪WithLp.toLp 2 (fun μ ↦ ∑ ν, Λ μ ν * yBar ν), xiTilde⟫_ℝ /
    Real.sqrt (1 - β ^ 2 * minkowskiNormSq η xiTilde)

theorem genFuncF2_def (η : Matrix ι ι ℝ) (β : ℝ) (Λ : Matrix ι ι ℝ) :
    genFuncF2 η β Λ = fun yBar xiTilde ↦
      ⟪WithLp.toLp 2 (fun μ ↦ ∑ ν, Λ μ ν * yBar ν), xiTilde⟫_ℝ /
        Real.sqrt (1 - β ^ 2 * minkowskiNormSq η xiTilde) :=
  funext fun _ ↦ funext fun _ ↦ by rw [genFuncF2]

@[simp, grind =] theorem genFuncF2_apply (η : Matrix ι ι ℝ) (β : ℝ) (Λ : Matrix ι ι ℝ)
    (yBar xiTilde : EuclideanSpace ℝ ι) : genFuncF2 η β Λ yBar xiTilde =
      ⟪WithLp.toLp 2 (fun μ ↦ ∑ ν, Λ μ ν * yBar ν), xiTilde⟫_ℝ /
        Real.sqrt (1 - β ^ 2 * minkowskiNormSq η xiTilde) := by rw [genFuncF2_def]

/-- Cotangent-bundle counterpart of `genFuncF2` on
`EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)` via `InnerProductSpace.toDual`. -/
noncomputable def genFuncF2Dual (η : Matrix ι ι ℝ) (β : ℝ) (Λ : Matrix ι ι ℝ)
    (z : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)) : ℝ :=
  genFuncF2 η β Λ z.1 ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm z.2)

theorem genFuncF2Dual_def (η : Matrix ι ι ℝ) (β : ℝ) (Λ : Matrix ι ι ℝ) :
    genFuncF2Dual η β Λ = fun z ↦
      genFuncF2 η β Λ z.1 ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm z.2) :=
  funext fun _ ↦ by rw [genFuncF2Dual]

@[simp, grind =] theorem genFuncF2Dual_apply (η : Matrix ι ι ℝ) (β : ℝ) (Λ : Matrix ι ι ℝ)
    (z : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)) : genFuncF2Dual η β Λ z =
      genFuncF2 η β Λ z.1 ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm z.2) := by
  rw [genFuncF2Dual_def]

private theorem inner_matMul_eq_sum (Λ : Matrix ι ι ℝ) (w : PhaseSpace ι) :
    ⟪WithLp.toLp 2 (fun μ ↦ ∑ ν, Λ μ ν * w.1 ν), w.2⟫_ℝ =
      ∑ μ, ∑ ν, Λ μ ν * coordY ν w * coordXi μ w := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, coordY_apply, coordXi_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem genFuncF2_eq_sum_div (η : Matrix ι ι ℝ) (β : ℝ) (Λ : Matrix ι ι ℝ) :
    (fun w : PhaseSpace ι ↦ genFuncF2 η β Λ w.1 w.2) = fun w ↦
      (∑ μ, ∑ ν, Λ μ ν * coordY ν w * coordXi μ w) /
        Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) := by
  funext w; rw [genFuncF2_apply, inner_matMul_eq_sum]

private theorem sum_mul_sum_mul (A B : Matrix ι ι ℝ) (u : ι → ℝ) (ρ : ι) :
    (∑ σ, A ρ σ * ∑ ν, B σ ν * u ν) = ∑ ν, (A * B) ρ ν * u ν := by
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem minkowskiInner_matMul (η Λ : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    minkowskiInner η (WithLp.toLp 2 fun μ ↦ ∑ ρ, Λ μ ρ * u ρ)
        (WithLp.toLp 2 fun ν ↦ ∑ σ, Λ ν σ * v σ) = minkowskiInner (Λ.transpose * η * Λ) u v := by
  rw [minkowskiInner_def, minkowskiInner_def]; dsimp only [WithLp.ofLp_toLp]
  have h1 : ∀ μ, (∑ ν, η μ ν * (∑ ρ, Λ μ ρ * u ρ) * (∑ σ, Λ ν σ * v σ)) =
      (∑ ρ, Λ μ ρ * u ρ) * ∑ σ, (η * Λ) μ σ * v σ := fun μ ↦ by
    rw [← sum_mul_sum_mul η Λ v μ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  have h2 : (∑ μ, Λ μ ρ * u ρ * ∑ σ, (η * Λ) μ σ * v σ) =
      u ρ * ∑ μ, Λ.transpose ρ μ * ∑ σ, (η * Λ) μ σ * v σ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Matrix.transpose_apply]; ring
  rw [h2, sum_mul_sum_mul Λ.transpose (η * Λ) v ρ, ← Matrix.mul_assoc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable [DecidableEq ι] {η : Matrix ι ι ℝ}

private theorem genFuncF2_bilinear_partials (Λ : Matrix ι ι ℝ) (w : PhaseSpace ι) :
    DifferentiableAt ℝ (fun u : PhaseSpace ι ↦ ∑ μ, ∑ ν, Λ μ ν * coordY ν u * coordXi μ u) w ∧
    (∀ ρ, partialY ρ (fun u : PhaseSpace ι ↦ ∑ μ, ∑ ν, Λ μ ν * coordY ν u * coordXi μ u) w =
      ∑ μ, Λ.transpose ρ μ * w.2 μ) ∧
    (∀ ρ, partialXi ρ (fun u : PhaseSpace ι ↦ ∑ μ, ∑ ν, Λ μ ν * coordY ν u * coordXi μ u) w =
      ∑ ν, Λ ρ ν * w.1 ν) := by
  have hd : ∀ μ ν, DifferentiableAt ℝ (fun u ↦ Λ μ ν * coordY ν u * coordXi μ u) w := fun μ ν ↦
    ((differentiableAt_coordY ν w).const_mul (Λ μ ν)).fun_mul (differentiableAt_coordXi μ w)
  refine ⟨DifferentiableAt.fun_sum fun μ _ ↦ DifferentiableAt.fun_sum fun ν _ ↦ hd μ ν,
    fun ρ ↦ ?_, fun ρ ↦ ?_⟩
  · rw [partialY_finset_sum ρ _ (fun μ _ ↦ DifferentiableAt.fun_sum fun ν _ ↦ hd μ ν)]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [partialY_finset_sum ρ _ (fun ν _ ↦ hd μ ν)]
    have hterm : ∀ ν, partialY ρ (fun u ↦ Λ μ ν * coordY ν u * coordXi μ u) w =
        if ν = ρ then Λ μ ν * w.2 μ else 0 := fun ν ↦ by
      rw [partialY_mul ρ ((differentiableAt_coordY ν w).const_mul _) (differentiableAt_coordXi μ w),
        partialY_const_mul ρ (Λ μ ν) (differentiableAt_coordY ν w),
        partialY_coordY, partialY_coordXi, coordXi_apply]; split_ifs <;> ring
    simp [hterm, Matrix.transpose_apply]
  · rw [partialXi_finset_sum ρ _ (fun μ _ ↦ DifferentiableAt.fun_sum fun ν _ ↦ hd μ ν)]
    have houter : ∀ μ, partialXi ρ (fun u ↦ ∑ ν, Λ μ ν * coordY ν u * coordXi μ u) w =
        if μ = ρ then ∑ ν, Λ μ ν * w.1 ν else 0 := fun μ ↦ by
      rw [partialXi_finset_sum ρ _ (fun ν _ ↦ hd μ ν)]
      have hterm : ∀ ν, partialXi ρ (fun u ↦ Λ μ ν * coordY ν u * coordXi μ u) w =
          if μ = ρ then Λ μ ν * w.1 ν else 0 := fun ν ↦ by
        rw [partialXi_mul ρ ((differentiableAt_coordY ν w).const_mul _)
            (differentiableAt_coordXi μ w),
          partialXi_const_mul ρ (Λ μ ν) (differentiableAt_coordY ν w),
          partialXi_coordY, partialXi_coordXi, coordY_apply]; split_ifs <;> ring
      simp_rw [hterm]; split_ifs <;> simp
    simp [houter]

/-- Position partial derivative `∂\mathcal{F}_2/∂ȳ^ρ = (Λᵀ ξ̃)_ρ / √(1 - β^2 ξ̃^2)`. -/
theorem partialY_genFuncF2 (hη : IsMinkowskiMetric η) (β : ℝ) (Λ : Matrix ι ι ℝ)
    (yBar : EuclideanSpace ℝ ι) {xiTilde : EuclideanSpace ℝ ι}
    (hpos : 0 < 1 - β ^ 2 * minkowskiNormSq η xiTilde) (ρ : ι) :
    partialY ρ (fun w : PhaseSpace ι ↦ genFuncF2 η β Λ w.1 w.2) (yBar, xiTilde) =
      (∑ μ, Λ.transpose ρ μ * xiTilde μ) / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η xiTilde) := by
  obtain ⟨hB, hBY, -⟩ := genFuncF2_bilinear_partials Λ (yBar, xiTilde)
  have hq := ((hasInvariantPartials_const η 1 (yBar, xiTilde)).sub
    ((hasInvariantPartials_minkowskiNormSq_snd hη (yBar, xiTilde)).const_mul (β ^ 2))).sqrt hpos.ne'
  have hT : Real.sqrt (1 - β ^ 2 * minkowskiNormSq η xiTilde) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  rw [genFuncF2_eq_sum_div, partialY_div ρ hB hq.diff hT, hBY ρ, hq.partialY_eq ρ]
  field_simp; ring

/-- Momentum partial derivative of `genFuncF2`:
`(Λ ȳ)^ρ / √(1 - β^2 ξ̃^2) + β^2 ((Λ ȳ) · ξ̃) ξ̃^ρ / (1 - β^2 ξ̃^2)^{3/2}`. -/
theorem partialXi_genFuncF2 (hη : IsMinkowskiMetric η) (β : ℝ) (Λ : Matrix ι ι ℝ)
    (yBar : EuclideanSpace ℝ ι) {xiTilde : EuclideanSpace ℝ ι}
    (hpos : 0 < 1 - β ^ 2 * minkowskiNormSq η xiTilde) (ρ : ι) :
    partialXi ρ (fun w : PhaseSpace ι ↦ genFuncF2 η β Λ w.1 w.2) (yBar, xiTilde) =
      (∑ ν, Λ ρ ν * yBar ν) / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η xiTilde) +
        (β ^ 2 * ⟪WithLp.toLp 2 (fun μ ↦ ∑ ν, Λ μ ν * yBar ν), xiTilde⟫_ℝ /
          (Real.sqrt (1 - β ^ 2 * minkowskiNormSq η xiTilde)) ^ 3) * raiseVec η xiTilde ρ := by
  obtain ⟨hB, -, hBXi⟩ := genFuncF2_bilinear_partials Λ (yBar, xiTilde)
  have hq := ((hasInvariantPartials_const η 1 (yBar, xiTilde)).sub
    ((hasInvariantPartials_minkowskiNormSq_snd hη (yBar, xiTilde)).const_mul (β ^ 2))).sqrt hpos.ne'
  have hT : Real.sqrt (1 - β ^ 2 * minkowskiNormSq η xiTilde) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  rw [genFuncF2_eq_sum_div, partialXi_div ρ hB hq.diff hT, hBXi ρ, hq.partialXi_eq ρ,
    ← inner_matMul_eq_sum Λ (yBar, xiTilde), coordXiCon_apply, coordY_apply]
  dsimp only at hT ⊢; field_simp; ring

/-- For any orthogonal metric-compatible matrix `Λ` (`Λᵀ Λ = 1`, `Λᵀ η Λ = η`), `genFuncF2Dual`
relates `(ȳ, ξ̄)` and `(ỹ, ξ̃)` via `TauCeti.CotangentSecondKindRelated`, where
`ξ̃ = Λ ξ̄ / √(1 + β^2 ξ̄^2)` and `ỹ = Λ (ȳ + β^2 z̄ ξ̄) √(1 + β^2 ξ̄^2)`. -/
theorem cotangentSecondKindRelated_genFuncF2Dual (hη : IsMinkowskiMetric η) (β : ℝ)
    {Λ : Matrix ι ι ℝ} (hΛ_orth : Λ.transpose * Λ = 1) (hΛ_eta : Λ.transpose * η * Λ = η)
    {w : PhaseSpace ι} (hpos : 0 < 1 + β ^ 2 * minkowskiNormSq η w.2) :
    let S := Real.sqrt (1 + β ^ 2 * minkowskiNormSq η w.2)
    let xiTilde : EuclideanSpace ℝ ι := WithLp.toLp 2 fun μ ↦ (∑ ν, Λ μ ν * coordXi ν w) / S
    let yTilde : EuclideanSpace ℝ ι :=
      WithLp.toLp 2 fun μ ↦ (∑ ν, Λ μ ν * (coordY ν w + β ^ 2 * invZ w * coordXiCon η ν w)) * S
    TauCeti.CotangentSecondKindRelated (genFuncF2Dual η β Λ)
      (w.1, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) w.2)
      (yTilde, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) xiTilde) := by
  intro S xiTilde yTilde
  have hSpos : 0 < S := Real.sqrt_pos.2 hpos
  have hS : S ≠ 0 := hSpos.ne'
  let xiRot : EuclideanSpace ℝ ι := WithLp.toLp 2 fun μ ↦ ∑ ν, Λ μ ν * w.2 ν
  have hxi_smul : xiTilde = (1 / S) • xiRot := by
    ext μ; simp only [xiTilde, xiRot, coordXi_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hnorm : minkowskiNormSq η xiTilde = minkowskiNormSq η w.2 / S ^ 2 := by
    rw [hxi_smul, minkowskiNormSq_smul, minkowskiNormSq_def η xiRot,
      minkowskiInner_matMul η Λ w.2 w.2, hΛ_eta, ← minkowskiNormSq_def]; ring
  have h1sub : 1 - β ^ 2 * minkowskiNormSq η xiTilde = 1 / S ^ 2 := by
    rw [hnorm, Real.sq_sqrt hpos.le]; have hne := hpos.ne'; field_simp; ring
  have hposT : 0 < 1 - β ^ 2 * minkowskiNormSq η xiTilde := by rw [h1sub]; positivity
  have hT : Real.sqrt (1 - β ^ 2 * minkowskiNormSq η xiTilde) = 1 / S := by
    rw [h1sub, one_div, Real.sqrt_inv, Real.sqrt_sq hSpos.le, one_div]
  let eDual := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
  let unDual : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι) →L[ℝ] PhaseSpace ι :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (eDual.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ _ _))
  let F : PhaseSpace ι → ℝ := fun p ↦ genFuncF2 η β Λ p.1 p.2
  have hFDual : genFuncF2Dual η β Λ = F ∘ unDual := rfl
  have hun : unDual (w.1, eDual xiTilde) = (w.1, xiTilde) :=
    Prod.ext rfl (eDual.symm_apply_apply xiTilde)
  have hF_diff : DifferentiableAt ℝ F (w.1, xiTilde) := by
    obtain ⟨hB, -, -⟩ := genFuncF2_bilinear_partials Λ (w.1, xiTilde)
    have hq := ((hasInvariantPartials_const η 1 (w.1, xiTilde)).sub
      ((hasInvariantPartials_minkowskiNormSq_snd hη (w.1, xiTilde)).const_mul (β ^ 2))).sqrt
      hposT.ne'
    rw [show F = _ from genFuncF2_eq_sum_div η β Λ]; simp_rw [div_eq_mul_inv]
    exact hB.fun_mul (hq.diff.fun_inv (Real.sqrt_pos.2 hposT).ne')
  have hpY : ∀ ρ, partialY ρ F (w.1, xiTilde) = w.2 ρ := fun ρ ↦ by
    rw [partialY_genFuncF2 hη β Λ w.1 hposT ρ, hT]
    have h1 : (∑ μ, Λ.transpose ρ μ * xiTilde μ) = (∑ ν, (Λ.transpose * Λ) ρ ν * w.2 ν) / S := by
      rw [← sum_mul_sum_mul Λ.transpose Λ w.2 ρ, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [xiTilde, coordXi_apply]; ring
    rw [h1, hΛ_orth]; simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; field_simp
  have hpXi : ∀ ρ, partialXi ρ F (w.1, xiTilde) = yTilde ρ := fun ρ ↦ by
    rw [partialXi_genFuncF2 hη β Λ w.1 hposT ρ, hT]
    let yRot : EuclideanSpace ℝ ι := WithLp.toLp 2 fun μ ↦ ∑ ν, Λ μ ν * w.1 ν
    have hpair : ⟪yRot, xiTilde⟫_ℝ = invZ w / S := by
      rw [hxi_smul, inner_smul_right, show ⟪yRot, xiRot⟫_ℝ = minkowskiInner 1 yRot xiRot by
        rw [PiLp.inner_apply, minkowskiInner_def]; simp [Matrix.one_apply, RCLike.inner_apply,
          mul_comm],
        minkowskiInner_matMul 1 Λ w.1 w.2, Matrix.mul_one, hΛ_orth, minkowskiInner_def, invZ_apply]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, coordY_apply, coordXi_apply]; ring
    have hcomm : η * Λ = Λ * η := by
      calc η * Λ = (Λ * Λ.transpose) * (η * Λ) := by rw [mul_eq_one_comm.1 hΛ_orth, Matrix.one_mul]
        _ = Λ * (Λ.transpose * η * Λ) := by simp only [Matrix.mul_assoc]
        _ = Λ * η := by rw [hΛ_eta]
    have hraise : raiseVec η xiTilde ρ = (∑ ν, Λ ρ ν * coordXiCon η ν w) / S := by
      have h1 : raiseVec η xiTilde ρ = (∑ ν, (η * Λ) ρ ν * w.2 ν) / S := by
        rw [raiseVec_apply, ← sum_mul_sum_mul η Λ w.2 ρ, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [xiTilde, coordXi_apply]; ring
      rw [h1, hcomm, ← sum_mul_sum_mul Λ η w.2 ρ]
      simp only [coordXiCon_eq_sum, coordXi_apply]
    change (∑ ν, Λ ρ ν * w.1 ν) / (1 / S) +
      β ^ 2 * ⟪yRot, xiTilde⟫_ℝ / (1 / S) ^ 3 * raiseVec η xiTilde ρ = yTilde ρ
    rw [hpair, hraise]; dsimp only [yTilde, WithLp.ofLp_toLp]
    rw [show (∑ ν, Λ ρ ν * w.1 ν) / (1 / S) +
        β ^ 2 * (invZ w / S) / (1 / S) ^ 3 * ((∑ ν, Λ ρ ν * coordXiCon η ν w) / S) =
      ((∑ ν, Λ ρ ν * w.1 ν) + β ^ 2 * invZ w * ∑ ν, Λ ρ ν * coordXiCon η ν w) * S by field_simp]
    congr 1; simp only [coordY_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [TauCeti.cotangentSecondKindRelated_iff_fderiv]
  refine ⟨by rw [hFDual]; exact (hun ▸ hF_diff).comp _ unDual.differentiableAt,
    fun a ↦ ?_, fun β_cov ↦ ?_⟩
  · rw [hFDual, fderiv_comp _ (hun ▸ hF_diff) unDual.differentiableAt,
      ContinuousLinearMap.comp_apply, unDual.fderiv, hun,
      show unDual (a, 0) = (a, 0) from Prod.ext rfl eDual.symm.map_zero, fderiv_scalar_apply (a, 0)]
    dsimp only [eDual]; rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    simp [hpY, mul_comm]
  · rw [hFDual, fderiv_comp _ (hun ▸ hF_diff) unDual.differentiableAt,
      ContinuousLinearMap.comp_apply, unDual.fderiv, hun,
      show unDual (0, β_cov) = (0, eDual.symm β_cov) from rfl,
      fderiv_scalar_apply (0, eDual.symm β_cov)]
    dsimp only [eDual]; rw [← InnerProductSpace.toDual_symm_apply, PiLp.inner_apply]
    simp [hpXi, mul_comm]

/-- Setting `Λ = 1` in `genFuncF2Dual` recovers `canTrans2 η β w` for any Minkowski metric `η`. -/
theorem cotangentSecondKindRelated_genFuncF2Dual_one (hη : IsMinkowskiMetric η) (β : ℝ)
    {w : PhaseSpace ι} (hpos : 0 < 1 + β ^ 2 * minkowskiNormSq η w.2) :
    TauCeti.CotangentSecondKindRelated (genFuncF2Dual η β 1)
      (w.1, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) w.2)
      ((canTrans2 η β w).1,
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (canTrans2 η β w).2) := by
  have hrel := cotangentSecondKindRelated_genFuncF2Dual hη β (Λ := 1) (by simp) (by simp) hpos
  dsimp only at hrel
  have hy : (WithLp.toLp 2 fun μ ↦
      (∑ ν, (1 : Matrix ι ι ℝ) μ ν * (coordY ν w + β ^ 2 * invZ w * coordXiCon η ν w)) *
        Real.sqrt (1 + β ^ 2 * minkowskiNormSq η w.2)) = (canTrans2 η β w).1 := by
    ext μ; simp [canTrans2_fst_apply, Matrix.one_apply]
  have hxi : (WithLp.toLp 2 fun μ ↦ (∑ ν, (1 : Matrix ι ι ℝ) μ ν * coordXi ν w) /
      Real.sqrt (1 + β ^ 2 * minkowskiNormSq η w.2)) = (canTrans2 η β w).2 := by
    ext μ; simp [canTrans2_snd_apply, Matrix.one_apply]
  rwa [hy, hxi] at hrel

end GenFuncF2

/-! ### 4. Canonical Transformation `t3` and Four-Realization Correspondence -/

section CanTrans3

variable {ι : Type*} [Fintype ι]

/-- Canonical transformation `t3` from `\label{e8}` to `\label{e9}`. -/
noncomputable def canTrans3 (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) : PhaseSpace ι :=
  (WithLp.toLp 2 fun μ ↦ (β / α) * coordXiCon η μ w,
    WithLp.toLp 2 fun μ ↦
      coordXi μ w / (1 - β ^ 2 * minkowskiNormSq η w.2) - (α / β) * coordYCov η μ w)

theorem canTrans3_def (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    canTrans3 η α β w = (WithLp.toLp 2 fun μ ↦ (β / α) * coordXiCon η μ w,
      WithLp.toLp 2 fun μ ↦ coordXi μ w / (1 - β ^ 2 * minkowskiNormSq η w.2) -
        (α / β) * coordYCov η μ w) := by rw [canTrans3]

@[simp, grind =] theorem canTrans3_fst_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (w : PhaseSpace ι) (μ : ι) :
    (canTrans3 η α β w).1 μ = (β / α) * coordXiCon η μ w := by rw [canTrans3_def]

@[simp, grind =] theorem canTrans3_snd_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (w : PhaseSpace ι) (μ : ι) : (canTrans3 η α β w).2 μ = coordXi μ w /
      (1 - β ^ 2 * minkowskiNormSq η w.2) - (α / β) * coordYCov η μ w := by rw [canTrans3_def]

/-- Inverse canonical transformation `canTrans3Inv` from `\label{e9}` back to `\label{e8}`. -/
noncomputable def canTrans3Inv (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) : PhaseSpace ι :=
  (WithLp.toLp 2 fun μ ↦
      -(β / α) * coordXiCon η μ w + coordY μ w / (1 - α ^ 2 * minkowskiNormSq η w.1),
    WithLp.toLp 2 fun μ ↦ (α / β) * coordYCov η μ w)

theorem canTrans3Inv_def (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    canTrans3Inv η α β w = (WithLp.toLp 2 fun μ ↦
        -(β / α) * coordXiCon η μ w + coordY μ w / (1 - α ^ 2 * minkowskiNormSq η w.1),
      WithLp.toLp 2 fun μ ↦ (α / β) * coordYCov η μ w) := by rw [canTrans3Inv]

@[simp, grind =] theorem canTrans3Inv_fst_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (w : PhaseSpace ι) (μ : ι) : (canTrans3Inv η α β w).1 μ = -(β / α) * coordXiCon η μ w +
      coordY μ w / (1 - α ^ 2 * minkowskiNormSq η w.1) := by rw [canTrans3Inv_def]

@[simp, grind =] theorem canTrans3Inv_snd_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (w : PhaseSpace ι) (μ : ι) :
    (canTrans3Inv η α β w).2 μ = (α / β) * coordYCov η μ w := by rw [canTrans3Inv_def]

private theorem canTrans3_eq_canTrans1_neg (η : Matrix ι ι ℝ) (α β : ℝ) :
    canTrans3 η α β = canTrans1 (-η) (-α) β := by
  funext w; ext μ
  · simp only [canTrans3_fst_apply, canTrans1_fst_apply, coordXiCon_neg, div_neg]; ring
  · simp only [canTrans3_snd_apply, canTrans1_snd_apply, coordYCov_neg, minkowskiNormSq_neg,
      neg_div]; ring

private theorem canTrans3Inv_eq_canTrans1Inv_neg (η : Matrix ι ι ℝ) (α β : ℝ) :
    canTrans3Inv η α β = canTrans1Inv (-η) (-α) β := by
  funext w; ext μ
  · simp only [canTrans3Inv_fst_apply, canTrans1Inv_fst_apply, coordXiCon_neg, minkowskiNormSq_neg,
      div_neg]; ring
  · simp only [canTrans3Inv_snd_apply, canTrans1Inv_snd_apply, coordYCov_neg, neg_div]; ring

variable [DecidableEq ι] {η : Matrix ι ι ℝ}

/-- Lowered position component `ỹ_μ = (β / α) ξ_μ` of `canTrans3`. -/
theorem coordYCov_canTrans3 (hη : IsMinkowskiMetric η) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    coordYCov η μ (canTrans3 η α β w) = (β / α) * coordXi μ w := by
  have h := coordYCov_canTrans1 (isMinkowskiMetric_neg hη) (-α) β μ w
  rw [← canTrans3_eq_canTrans1_neg, coordYCov_neg, div_neg] at h; linarith

/-- Raised momentum component `ξ̃^μ = ξ^μ / (1 - β^2 ξ^2) - (α / β) y^μ` of `canTrans3`. -/
theorem coordXiCon_canTrans3 (hη : IsMinkowskiMetric η) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    coordXiCon η μ (canTrans3 η α β w) =
      coordXiCon η μ w / (1 - β ^ 2 * minkowskiNormSq η w.2) - (α / β) * coordY μ w := by
  have h := coordXiCon_canTrans1 (isMinkowskiMetric_neg hη) (-α) β μ w
  rw [← canTrans3_eq_canTrans1_neg, coordXiCon_neg, coordXiCon_neg, minkowskiNormSq_neg, neg_div,
    show 1 + β ^ 2 * -minkowskiNormSq η w.2 = 1 - β ^ 2 * minkowskiNormSq η w.2 by ring] at h
  convert congrArg Neg.neg h using 1 <;> ring

/-- Denominator preservation `1 - α^2 ỹ^2 = 1 - β^2 ξ^2` under `canTrans3`. -/
theorem one_sub_alpha_sq_norm_canTrans3 (hη : IsMinkowskiMetric η) {α : ℝ} (hα : α ≠ 0)
    (β : ℝ) (w : PhaseSpace ι) :
    1 - α ^ 2 * minkowskiNormSq η (canTrans3 η α β w).1 = 1 - β ^ 2 * minkowskiNormSq η w.2 := by
  have h := one_add_alpha_sq_norm_canTrans1 (isMinkowskiMetric_neg hη) (neg_ne_zero.2 hα) β w
  rw [← canTrans3_eq_canTrans1_neg, minkowskiNormSq_neg, minkowskiNormSq_neg] at h; linarith

/-- Denominator preservation `1 - β^2 ξ^2 = 1 - α^2 ỹ^2` under `canTrans3Inv`. -/
theorem one_sub_beta_sq_norm_canTrans3Inv (hη : IsMinkowskiMetric η) (α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (w : PhaseSpace ι) :
    1 - β ^ 2 * minkowskiNormSq η (canTrans3Inv η α β w).2 =
      1 - α ^ 2 * minkowskiNormSq η w.1 := by
  have h := one_add_beta_sq_norm_canTrans1Inv (isMinkowskiMetric_neg hη) (-α) hβ w
  rw [← canTrans3Inv_eq_canTrans1Inv_neg, minkowskiNormSq_neg, minkowskiNormSq_neg] at h; linarith

/-- Left-inverse identity `canTrans3Inv (canTrans3 w) = w`. -/
theorem canTrans3Inv_canTrans3 (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (w : PhaseSpace ι) : canTrans3Inv η α β (canTrans3 η α β w) = w := by
  rw [canTrans3_eq_canTrans1_neg, canTrans3Inv_eq_canTrans1Inv_neg]
  exact canTrans1Inv_canTrans1 (isMinkowskiMetric_neg hη) (neg_ne_zero.2 hα) hβ w

/-- Right-inverse identity `canTrans3 (canTrans3Inv w) = w`. -/
theorem canTrans3_canTrans3Inv (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (w : PhaseSpace ι) : canTrans3 η α β (canTrans3Inv η α β w) = w := by
  rw [canTrans3_eq_canTrans1_neg, canTrans3Inv_eq_canTrans1Inv_neg]
  exact canTrans1_canTrans1Inv (isMinkowskiMetric_neg hη) (neg_ne_zero.2 hα) hβ w

/-- Intertwining for position: `uDepX` composed with `canTrans3` equals `vDepX`. -/
theorem uDepX_canTrans3 (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {w : PhaseSpace ι} (hpos : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) (μ : ι) :
    uDepX η α β μ (canTrans3 η α β w) = vDepX η β μ w := by
  let T := Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2)
  have hT : T ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  rw [uDepX_apply, vDepX_apply, coordYCov_canTrans3 hη, one_sub_alpha_sq_norm_canTrans3 hη hα]
  simp only [coordXi_apply, canTrans3_snd_apply]
  change (β / α) * w.2 μ / T - (β / α) * (w.2 μ / (1 - β ^ 2 * minkowskiNormSq η w.2) -
    (α / β) * coordYCov η μ w) * T = coordYCov η μ w * T
  rw [(Real.sq_sqrt hpos.le).symm]; field_simp; ring

/-- Intertwining for momentum: `uDepP` composed with `canTrans3` equals `vDepP`. -/
theorem uDepP_canTrans3 (hη : IsMinkowskiMetric η) {α : ℝ} (hα : α ≠ 0) (β : ℝ)
    {w : PhaseSpace ι} (hpos : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) (μ : ι) :
    uDepP η α μ (canTrans3 η α β w) = vDepP η α β μ w := by
  let T := Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2)
  have hT : T ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  rw [uDepP_apply, vDepP_apply, one_sub_alpha_sq_norm_canTrans3 hη hα]
  simp only [coordXi_apply, canTrans3_snd_apply]
  change (w.2 μ / (1 - β ^ 2 * minkowskiNormSq η w.2) - (α / β) * coordYCov η μ w) * T =
    -(α / β) * coordYCov η μ w * T + w.2 μ / T
  rw [(Real.sq_sqrt hpos.le).symm]; field_simp; ring

omit [DecidableEq ι] in
/-- Darboux Poisson bracket `{ỹ^μ, ỹ^ν} = 0` for `canTrans3`. -/
theorem canonicalBracket_canTrans3_fst_fst (η : Matrix ι ι ℝ) (α β : ℝ)
    (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (fun w' ↦ (canTrans3 η α β w').1 μ)
      (fun w' ↦ (canTrans3 η α β w').1 ν) w = 0 := by
  rw [canTrans3_eq_canTrans1_neg]; exact canonicalBracket_canTrans1_fst_fst (-η) (-α) β μ ν w

/-- Darboux Poisson bracket `{ỹ^μ, ξ̃_ν} = δ^μ_ν` for `canTrans3` on `1 - β^2 ξ^2 ≠ 0`. -/
theorem canonicalBracket_canTrans3_fst_snd (hη : IsMinkowskiMetric η) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) {w : PhaseSpace ι}
    (hden : 1 - β ^ 2 * minkowskiNormSq η w.2 ≠ 0) (μ ν : ι) :
    canonicalBracket (fun w' ↦ (canTrans3 η α β w').1 μ)
      (fun w' ↦ (canTrans3 η α β w').2 ν) w = if μ = ν then 1 else 0 := by
  rw [canTrans3_eq_canTrans1_neg]
  exact canonicalBracket_canTrans1_fst_snd (isMinkowskiMetric_neg hη) (neg_ne_zero.2 hα) hβ
    (by rw [minkowskiNormSq_neg]; convert hden using 1; ring) μ ν

/-- Darboux Poisson bracket `{ξ̃_μ, ξ̃_ν} = 0` for `canTrans3` on `1 - β^2 ξ^2 ≠ 0`. -/
theorem canonicalBracket_canTrans3_snd_snd (hη : IsMinkowskiMetric η) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) {w : PhaseSpace ι}
    (hden : 1 - β ^ 2 * minkowskiNormSq η w.2 ≠ 0) (μ ν : ι) :
    canonicalBracket (fun w' ↦ (canTrans3 η α β w').2 μ)
      (fun w' ↦ (canTrans3 η α β w').2 ν) w = 0 := by
  rw [canTrans3_eq_canTrans1_neg]
  exact canonicalBracket_canTrans1_snd_snd (isMinkowskiMetric_neg hη) (neg_ne_zero.2 hα) hβ
    (by rw [minkowskiNormSq_neg]; convert hden using 1; ring) μ ν

/-- Linear equivalence packaging `fderiv ℝ (canTrans3 η α β) w` on `1 - β^2 ξ^2 ≠ 0`. -/
noncomputable def canTrans3JacobianEquiv (hη : IsMinkowskiMetric η) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) {w : PhaseSpace ι}
    (hden : 1 - β ^ 2 * minkowskiNormSq η w.2 ≠ 0) : PhaseSpace ι ≃ₗ[ℝ] PhaseSpace ι :=
  canTrans1JacobianEquiv (isMinkowskiMetric_neg hη) (neg_ne_zero.2 hα) hβ
    (by rw [minkowskiNormSq_neg]; convert hden using 1; ring)

@[simp] theorem canTrans3JacobianEquiv_apply (hη : IsMinkowskiMetric η) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) {w : PhaseSpace ι}
    (hden : 1 - β ^ 2 * minkowskiNormSq η w.2 ≠ 0) (u : PhaseSpace ι) :
    canTrans3JacobianEquiv hη hα hβ hden u = fderiv ℝ (canTrans3 η α β) w u := by
  rw [canTrans3JacobianEquiv, canTrans1JacobianEquiv_apply, ← canTrans3_eq_canTrans1_neg]

@[simp] theorem canTrans3JacobianEquiv_symm_apply (hη : IsMinkowskiMetric η) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) {w : PhaseSpace ι}
    (hden : 1 - β ^ 2 * minkowskiNormSq η w.2 ≠ 0) (z : PhaseSpace ι) :
    (canTrans3JacobianEquiv hη hα hβ hden).symm z =
      fderiv ℝ (canTrans3Inv η α β) (canTrans3 η α β w) z := by
  rw [canTrans3JacobianEquiv, canTrans1JacobianEquiv_symm_apply, ← canTrans3_eq_canTrans1_neg,
    ← canTrans3Inv_eq_canTrans1Inv_neg]

/-- `canTrans3JacobianEquiv` is a linear symplectomorphism of `TauCeti.stdSymplecticForm`. -/
theorem isSymplectomorphism_canTrans3JacobianEquiv (hη : IsMinkowskiMetric η) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) {w : PhaseSpace ι}
    (hden : 1 - β ^ 2 * minkowskiNormSq η w.2 ≠ 0) :
    TauCeti.SymplecticForm.IsSymplectomorphism
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι))
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι))
      (canTrans3JacobianEquiv hη hα hβ hden) :=
  isSymplectomorphism_canTrans1JacobianEquiv (isMinkowskiMetric_neg hη) (neg_ne_zero.2 hα) hβ _

end CanTrans3

/-! ### 5. Composition Correspondence Across All Four Elementary SdS Realizations -/

section AllRealizationsCorrespondence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {η : Matrix ι ι ℝ}

/-- Inverse intertwining for position: `zLin1X` composed with `canTrans1Inv` equals `zLin2X`. -/
theorem zLin1X_canTrans1Inv (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {w : PhaseSpace ι} (hden : 1 + α ^ 2 * minkowskiNormSq η w.1 ≠ 0) (μ : ι) :
    zLin1X η β μ (canTrans1Inv η α β w) = zLin2X η α β μ w := by
  rw [← zLin2X_canTrans1 hη hα hβ (by rwa [one_add_beta_sq_norm_canTrans1Inv hη α hβ]),
    canTrans1_canTrans1Inv hη hα hβ]

/-- Inverse intertwining for momentum: `zLin1P` composed with `canTrans1Inv` equals `zLin2P`. -/
theorem zLin1P_canTrans1Inv (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {w : PhaseSpace ι} (hden : 1 + α ^ 2 * minkowskiNormSq η w.1 ≠ 0) (μ : ι) :
    zLin1P η α β μ (canTrans1Inv η α β w) = zLin2P η α μ w := by
  rw [← zLin2P_canTrans1 hη hα hβ (by rwa [one_add_beta_sq_norm_canTrans1Inv hη α hβ]),
    canTrans1_canTrans1Inv hη hα hβ]

/-- Composing `canTrans3 ∘ canTrans2` intertwines `zLin1X` and `uDepX` on `0 < 1 + β^2 ξ̄^2`. -/
theorem uDepX_canTrans3_canTrans2 (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {w : PhaseSpace ι} (hpos : 0 < 1 + β ^ 2 * minkowskiNormSq η w.2) (μ : ι) :
    uDepX η α β μ (canTrans3 η α β (canTrans2 η β w)) = zLin1X η β μ w := by
  rw [uDepX_canTrans3 hη hα hβ (by rw [one_sub_beta_sq_norm_canTrans2 η β hpos]; positivity),
    vDepX_canTrans2 hη β hpos]

/-- Composing `canTrans3 ∘ canTrans2` intertwines `zLin1P` and `uDepP` on `0 < 1 + β^2 ξ̄^2`. -/
theorem uDepP_canTrans3_canTrans2 (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {w : PhaseSpace ι} (hpos : 0 < 1 + β ^ 2 * minkowskiNormSq η w.2) (μ : ι) :
    uDepP η α μ (canTrans3 η α β (canTrans2 η β w)) = zLin1P η α β μ w := by
  rw [uDepP_canTrans3 hη hα β (by rw [one_sub_beta_sq_norm_canTrans2 η β hpos]; positivity),
    vDepP_canTrans2 hη α hβ hpos]

/-- Composing `canTrans2 ∘ canTrans1Inv` intertwines `zLin2X` and `vDepX` on `0 < 1 + α^2 ỹ^2`. -/
theorem vDepX_canTrans2_canTrans1Inv (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {w : PhaseSpace ι} (hpos : 0 < 1 + α ^ 2 * minkowskiNormSq η w.1) (μ : ι) :
    vDepX η β μ (canTrans2 η β (canTrans1Inv η α β w)) = zLin2X η α β μ w := by
  rw [vDepX_canTrans2 hη β (by rwa [one_add_beta_sq_norm_canTrans1Inv hη α hβ]),
    zLin1X_canTrans1Inv hη hα hβ hpos.ne']

/-- Composing `canTrans2 ∘ canTrans1Inv` intertwines `zLin2P` and `vDepP` on `0 < 1 + α^2 ỹ^2`. -/
theorem vDepP_canTrans2_canTrans1Inv (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {w : PhaseSpace ι} (hpos : 0 < 1 + α ^ 2 * minkowskiNormSq η w.1) (μ : ι) :
    vDepP η α β μ (canTrans2 η β (canTrans1Inv η α β w)) = zLin2P η α μ w := by
  rw [vDepP_canTrans2 hη α hβ (by rwa [one_add_beta_sq_norm_canTrans1Inv hη α hβ]),
    zLin1P_canTrans1Inv hη hα hβ hpos.ne']

/-- Composing `canTrans3 ∘ canTrans2 ∘ canTrans1Inv` intertwines `zLin2X` and `uDepX`. -/
theorem uDepX_canTrans3_canTrans2_canTrans1Inv (hη : IsMinkowskiMetric η) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) {w : PhaseSpace ι}
    (hpos : 0 < 1 + α ^ 2 * minkowskiNormSq η w.1) (μ : ι) :
    uDepX η α β μ (canTrans3 η α β (canTrans2 η β (canTrans1Inv η α β w))) =
      zLin2X η α β μ w := by
  rw [uDepX_canTrans3_canTrans2 hη hα hβ (by rwa [one_add_beta_sq_norm_canTrans1Inv hη α hβ]),
    zLin1X_canTrans1Inv hη hα hβ hpos.ne']

/-- Composing `canTrans3 ∘ canTrans2 ∘ canTrans1Inv` intertwines `zLin2P` and `uDepP`. -/
theorem uDepP_canTrans3_canTrans2_canTrans1Inv (hη : IsMinkowskiMetric η) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) {w : PhaseSpace ι}
    (hpos : 0 < 1 + α ^ 2 * minkowskiNormSq η w.1) (μ : ι) :
    uDepP η α μ (canTrans3 η α β (canTrans2 η β (canTrans1Inv η α β w))) =
      zLin2P η α μ w := by
  rw [uDepP_canTrans3_canTrans2 hη hα hβ (by rwa [one_add_beta_sq_norm_canTrans1Inv hη α hβ]),
    zLin1P_canTrans1Inv hη hα hβ hpos.ne']

end AllRealizationsCorrespondence

end Papers.arxiv_2509_09568
end

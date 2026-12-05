module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiujiang Jin, Aryan Mokhtari,
   "Affine-Invariant Global Non-Asymptotic Convergence Analysis of BFGS under Self-Concordance",
   arXiv:2507.00361v2, https://arxiv.org/abs/2507.00361. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00361.Defs
public import Papers.arxiv_2507_00361.SelfConcordantLemmas
public import Papers.arxiv_2507_00361.BFGSDescent

import PaperLib.Optimization.SelfConcordant.MatrixBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Self-Concordant BFGS Potential Descent and Unit-Step Lower Bounds

Formalization of the self-concordant BFGS potential-function bounds, unit-step decrease and
Armijo-Wolfe lower-bound estimates, and threshold constant positivity/ordering properties from
`arXiv:2507.00361v2` (Section 4 and Appendix B):

1. **Lemma B.9**: unit-step objective decrease
   `f (x + qnDir f B x) ≤ f x` when `suboptimalityGap f x_star x ≤ 4 / M ^ 2 * ω(1 / 32)` and
   `15 / 16 ≤ rhoVal f B x_star x` (`lemma_decrease_step`, `lemma_decrease`,
   `lemma_decrease_trajectory`).
2. **Lemma B.10**: unit-step lower bounds on `pHat` and `nHat`
   (`lower_bound_of_apply_add_qnDir_le`, `lem_lower_bound`).
3. **Proposition B.11**: superlinear potential inequality
   for `P = ∇²f(x_*)` (`potentialPsi_weightedBFGSMat_bfgsUpdate_le_scaledGap`) and unconditional
   trajectory sum bound (`lemma_BFGS_superlinear`).
4. **Threshold Constant API**: positivity and ordering bounds for `delta1`–`delta8`, `tildeB0`,
   `barB0`, and `t0Threshold` (`delta1_pos` through `t0Threshold_nonneg`).

All results hold under standard Lean axioms.

## Source correspondence

Read against `main.tex` (`arXiv:2507.00361v2`):
* Lemma `\label{lemma_decrease}`: `lemma_decrease_step`, `lemma_decrease`,
  `lemma_decrease_trajectory` (keeping the exact `M / 2` and `4 / M ^ 2` scaling factors across
  all `M > 0`).
* Lemma `\label{lem:lower_bound}`: `lower_bound_of_apply_add_qnDir_le`, `lem_lower_bound`.
* Proposition `\label{lemma_BFGS_superlinear}`:
  `potentialPsi_weightedBFGSMat_bfgsUpdate_le_scaledGap`, `lemma_BFGS_superlinear`.
* Equations `\label{definition_delta_1_2_3}`, `\label{def_delta_5678}`: `delta1_pos` through
  `t0Threshold_nonneg`.

## Formalization notes

None in this module.
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2507_00361

/-! ### 0. Scalar `ω` Upper Bound and Weighted Vector Helpers -/

section Helpers

/-- Quadratic upper bound `ω(u) ≤ u² / 2` for `0 ≤ u`. -/
theorem nesterovOmega_le_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    Conic.nesterovOmega u ≤ u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - Conic.nesterovOmega t
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t ^ 2 / (1 + t)) t :=
    fun t (ht : 0 ≤ t) ↦ by
      have h1t : 1 + t ≠ 0 := by linarith
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      refine (hpow.sub (Conic.hasDerivAt_nesterovOmega (by linarith))).congr_deriv ?_
      field_simp [h1t]; ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by have : 0 ≤ t := interior_subset ht; positivity)
  have hgu := hmono (le_refl (0 : ℝ)) hu hu
  have hg0 : g 0 = 0 := by simp [g, Conic.nesterovOmega_zero]
  rw [hg0] at hgu
  dsimp [g] at hgu
  linarith

private lemma continuous_sum_univ' {ι α M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] {s : Finset ι} {g : ι → α → M}
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_mul_sqrt_one' {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    (CFC.sqrt P)⁻¹ * CFC.sqrt P = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hP.isStrictlyPositive.isUnit_cfcSqrt P))

private lemma sqrt_mul_inv_one' {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    CFC.sqrt P * (CFC.sqrt P)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hP.isStrictlyPositive.isUnit_cfcSqrt P))

private lemma traj_step' {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ} (htraj : IsArmijoWolfeBFGS f α β x B η) (t : ℕ) :
    0 < η t ∧ x (t + 1) = x t + η t • qnDir f (B t) (x t) ∧
      B (t + 1) = Optimization.bfgsUpdate (B t) (x (t + 1) - x t).ofLp
        (gradient f (x (t + 1)) - gradient f (x t)).ofLp := by
  rw [isArmijoWolfeBFGS_def, isBFGSTrajectory_def] at htraj
  exact htraj.1 t

/-- Euclidean norm squared of `tildeDir f x_star d` equals `dᵀ ∇²f(x_*) d`. -/
theorem tildeDir_dotProduct_tildeDir {f : EuclideanSpace ℝ ι → ℝ} {x_star : EuclideanSpace ℝ ι}
    (hP : (Optimization.hessianMat f x_star).PosDef) (d : EuclideanSpace ℝ ι) :
    tildeDir f x_star d ⬝ᵥ tildeDir f x_star d =
      d.ofLp ⬝ᵥ (Optimization.hessianMat f x_star *ᵥ d.ofLp) := by
  have hsym : (CFC.sqrt (Optimization.hessianMat f x_star))ᵀ =
      CFC.sqrt (Optimization.hessianMat f x_star) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian.eq
  have hSS : CFC.sqrt (Optimization.hessianMat f x_star) *
      CFC.sqrt (Optimization.hessianMat f x_star) = Optimization.hessianMat f x_star :=
    CFC.sqrt_mul_sqrt_self _ hP.posSemidef.nonneg
  rw [tildeDir_def, weightedDir_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hsym, Matrix.mulVec_mulVec, hSS, dotProduct_comm]

/-- Pairing identity `g̃(x)ᵀ d̃ = ⟪∇f(x), d⟫` when `(∇²f(x_*)).PosDef`. -/
theorem tildeGrad_dotProduct_tildeDir {f : EuclideanSpace ℝ ι → ℝ} {x_star : EuclideanSpace ℝ ι}
    (hP : (Optimization.hessianMat f x_star).PosDef) (x d : EuclideanSpace ℝ ι) :
    tildeGrad f x_star x ⬝ᵥ tildeDir f x_star d = ⟪gradient f x, d⟫_ℝ := by
  rw [tildeGrad_def, tildeDir_def, weightedDir_def, ← weightedStep_def,
    dotProduct_weightedGrad_weightedStep hP, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm]

private lemma continuous_line_quadForm' {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (x v : EuclideanSpace ℝ ι) :
    Continuous fun t : ℝ ↦
      (1 - t) * (v.ofLp ⬝ᵥ (Optimization.hessianMat f (x + t • v) *ᵥ v.ofLp)) := by
  have hH : Continuous fun t : ℝ ↦ Optimization.hessianMat f (x + t • v) :=
    hf.continuous_hessianMat.comp (by fun_prop)
  refine (continuous_const.sub continuous_id).mul ?_
  simp only [dotProduct, Matrix.mulVec]
  exact continuous_sum_univ' fun i _ ↦ continuous_const.mul
    (continuous_sum_univ' fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp hH)).mul continuous_const)

end Helpers

/-! ### 1. Lemma B.9: Unit-Step Decrease -/

section LemmaDecrease

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma B.9 (step form with `4 / M² * ω(1/32)`)**: if `suboptimalityGap f x_star x ≤
4 / M² * ω(1 / 32)` and `15 / 16 ≤ rhoVal f B x_star x`, then the unit step decreases `f`. -/
theorem lemma_decrease_step {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} {B : Matrix ι ι ℝ}
    {x_star x : EuclideanSpace ℝ ι} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (hx_star : IsMinOn f Set.univ x_star) (hB : B.PosDef)
    (hC : suboptimalityGap f x_star x ≤ 4 / M ^ 2 * Conic.nesterovOmega (1 / 32))
    (hρ : 15 / 16 ≤ rhoVal f B x_star x) :
    f (x + qnDir f B x) ≤ f x := by
  by_cases hg : gradient f x = 0
  · have hd0 : qnDir f B x = 0 := by ext i; simp [qnDir_def, hg]
    rw [hd0, add_zero]
  · set d := qnDir f B x
    set C := suboptimalityGap f x_star x
    set D := scaledGap f M x_star x
    set ρ := rhoVal f B x_star x
    have hP : (Optimization.hessianMat f x_star).PosDef := hf.posDef_hessianMat x_star
    have hC_eq : C = f x - f x_star := suboptimalityGap_def f x_star x
    have hC_nn : 0 ≤ C := by rw [hC_eq]; exact sub_nonneg.mpr (hx_star (mem_univ x))
    have hD_nn : 0 ≤ D := scaledGap_nonneg f M x_star x
    have hρ_pos : 0 < ρ := by linarith
    have hM2C_nn : 0 ≤ M ^ 2 * C / 4 :=
      div_nonneg (mul_nonneg (sq_nonneg M) hC_nn) (by norm_num)
    have hM2C_le : M ^ 2 * C / 4 ≤ Conic.nesterovOmega (1 / 32) := by
      have hmul := mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ M ^ 2 / 4)
      have hlhs : M ^ 2 / 4 * C = M ^ 2 * C / 4 := by ring
      have hrhs : M ^ 2 / 4 * (4 / M ^ 2 * Conic.nesterovOmega (1 / 32)) =
          Conic.nesterovOmega (1 / 32) := by
        field_simp [hf.pos.ne']
      linarith
    have hD_le : D ≤ 1 / 16 := by
      have hmono := nesterovOmegaInv_mono hM2C_nn hM2C_le
      rw [nesterovOmegaInv_nesterovOmega (by norm_num)] at hmono
      rw [show D = 2 * nesterovOmegaInv (M ^ 2 * C / 4) from scaledGap_def f M x_star x]
      linarith
    have hgd_pos : 0 < -⟪gradient f x, d⟫_ℝ := dotProduct_neg_gradient_qnDir_pos hB hg
    have hd_ne : d ≠ 0 := fun h0 ↦ by
      rw [h0, inner_zero_right, neg_zero] at hgd_pos; exact lt_irrefl 0 hgd_pos
    have hd_tilde_pos : 0 < tildeDir f x_star d ⬝ᵥ tildeDir f x_star d := by
      rw [tildeDir_def, weightedDir_def, ← weightedStep_def]
      exact weightedStep_dotProduct_pos hP hd_ne
    have hρ_eq : -⟪gradient f x, d⟫_ℝ = ρ * (tildeDir f x_star d ⬝ᵥ tildeDir f x_star d) := by
      rw [show ρ = rhoVal f B x_star x from rfl, rhoVal_def,
        div_mul_cancel₀ _ hd_tilde_pos.ne']
    have hd_tilde_le :
        ρ ^ 2 * (tildeDir f x_star d ⬝ᵥ tildeDir f x_star d) ≤
          tildeGrad f x_star x ⬝ᵥ tildeGrad f x_star x := by
      have hcs := Optimization.sq_dotProduct_mulVec_le_of_posDef
        (Matrix.PosDef.one (n := ι) (R := ℝ)) (tildeGrad f x_star x) (tildeDir f x_star d)
      simp only [Matrix.one_mulVec, tildeGrad_dotProduct_tildeDir hP] at hcs
      rw [← neg_sq ⟪gradient f x, d⟫_ℝ, hρ_eq] at hcs
      exact le_of_mul_le_mul_right (by linarith) hd_tilde_pos
    have hdx_sq : Optimization.hessianLocalNorm f x d ^ 2 ≤
        (1 + D) * (tildeDir f x_star d ⬝ᵥ tildeDir f x_star d) := by
      rw [Optimization.sq_hessianLocalNorm_of_posSemidef (hf.posSemidef_hessianMat x) d,
        tildeDir_dotProduct_tildeDir hP d]
      have hquad := Matrix.dotProduct_mulVec_le_of_loewner
        (hf.hessianMat_le_scaledGap hx_star x).2 d.ofLp
      simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hquad
    have hg_le : tildeGrad f x_star x ⬝ᵥ tildeGrad f x_star x ≤ 2 * (1 + D) ^ 2 * C := by
      have h1 := hf.tildeGrad_sq_le_two_mul_sq_mul_suboptimalityGap hx_star x
      rwa [← hC_eq] at h1
    have hdt_le : tildeDir f x_star d ⬝ᵥ tildeDir f x_star d ≤
        (2 * (1 + D) ^ 2 * C) / ρ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hρ_pos), mul_comm]
      exact hd_tilde_le.trans hg_le
    have hdx_sq_C : Optimization.hessianLocalNorm f x d ^ 2 ≤
        (2 * (1 + D) ^ 3 / ρ ^ 2) * C := by
      have h1 := hdx_sq.trans (mul_le_mul_of_nonneg_left hdt_le (by linarith))
      linarith [show (1 + D) * ((2 * (1 + D) ^ 2 * C) / ρ ^ 2) =
        (2 * (1 + D) ^ 3 / ρ ^ 2) * C by ring]
    have hcoeff_le : 2 * (1 + D) ^ 3 / ρ ^ 2 ≤ 2 * (17 / 16 : ℝ) ^ 3 / (15 / 16 : ℝ) ^ 2 := by
      have hnum : 2 * (1 + D) ^ 3 ≤ 2 * (17 / 16 : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by norm_num)
      have hden : (15 / 16 : ℝ) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by norm_num) hρ 2
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    have hω_le : Conic.nesterovOmega (1 / 32) ≤ (1 / 32 : ℝ) ^ 2 / 2 :=
      nesterovOmega_le_sq_div_two (by norm_num)
    have hnorm_sq : (M / 2 * Optimization.hessianLocalNorm f x d) ^ 2 ≤ (13 / 30 : ℝ) ^ 2 := by
      have hmul1 : M ^ 2 / 4 * Optimization.hessianLocalNorm f x d ^ 2 ≤
          (2 * (1 + D) ^ 3 / ρ ^ 2) * (M ^ 2 * C / 4) := by
        have := mul_le_mul_of_nonneg_left hdx_sq_C (by positivity : 0 ≤ M ^ 2 / 4)
        linarith [show M ^ 2 / 4 * ((2 * (1 + D) ^ 3 / ρ ^ 2) * C) =
          (2 * (1 + D) ^ 3 / ρ ^ 2) * (M ^ 2 * C / 4) by ring]
      have hmul2 : (2 * (1 + D) ^ 3 / ρ ^ 2) * (M ^ 2 * C / 4) ≤
          (2 * (17 / 16 : ℝ) ^ 3 / (15 / 16 : ℝ) ^ 2) * ((1 / 32 : ℝ) ^ 2 / 2) :=
        mul_le_mul hcoeff_le (hM2C_le.trans hω_le) (by positivity) (by positivity)
      have hnum_lt : (2 * (17 / 16 : ℝ) ^ 3 / (15 / 16 : ℝ) ^ 2) * ((1 / 32 : ℝ) ^ 2 / 2) ≤
          (13 / 30 : ℝ) ^ 2 := by norm_num
      linarith [show (M / 2 * Optimization.hessianLocalNorm f x d) ^ 2 =
        M ^ 2 / 4 * Optimization.hessianLocalNorm f x d ^ 2 by ring]
    have hnorm_le : M / 2 * Optimization.hessianLocalNorm f x d ≤ 13 / 30 :=
      (sq_le_sq₀ (mul_nonneg (div_nonneg hf.pos.le two_pos.le)
        (Optimization.hessianLocalNorm_nonneg f x d)) (by norm_num)).mp hnorm_sq
    have hlt1 : M / 2 * Optimization.hessianLocalNorm f x (x + d - x) < 1 := by
      rw [add_sub_cancel_left]; linarith
    have htay := hf.le_add_nesterovOmegaStar hlt1
    rw [add_sub_cancel_left] at htay
    have hω_star := nesterovOmegaStar_le_of_nonneg_of_lt_one
      (mul_nonneg (div_nonneg hf.pos.le two_pos.le) (Optimization.hessianLocalNorm_nonneg f x d))
      (by linarith : M / 2 * Optimization.hessianLocalNorm f x d < 1)
    have hden_ge : (17 / 15 : ℝ) ≤ 2 * (1 - M / 2 * Optimization.hessianLocalNorm f x d) := by
      linarith
    have herr_le : (4 / M ^ 2) *
        Conic.nesterovOmegaStar (M / 2 * Optimization.hessianLocalNorm f x d) ≤
        (15 / 17 : ℝ) * Optimization.hessianLocalNorm f x d ^ 2 := by
      have h1 : (4 / M ^ 2) *
          Conic.nesterovOmegaStar (M / 2 * Optimization.hessianLocalNorm f x d) ≤
          (4 / M ^ 2) * ((M / 2 * Optimization.hessianLocalNorm f x d) ^ 2 /
            (2 * (1 - M / 2 * Optimization.hessianLocalNorm f x d))) :=
        mul_le_mul_of_nonneg_left hω_star (by positivity)
      have h2 : (4 / M ^ 2) * ((M / 2 * Optimization.hessianLocalNorm f x d) ^ 2 /
          (2 * (1 - M / 2 * Optimization.hessianLocalNorm f x d))) =
          Optimization.hessianLocalNorm f x d ^ 2 /
            (2 * (1 - M / 2 * Optimization.hessianLocalNorm f x d)) := by
        field_simp [hf.pos.ne']; ring
      have h3 : Optimization.hessianLocalNorm f x d ^ 2 /
          (2 * (1 - M / 2 * Optimization.hessianLocalNorm f x d)) ≤
          Optimization.hessianLocalNorm f x d ^ 2 / (17 / 15 : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hden_ge
      linarith [show Optimization.hessianLocalNorm f x d ^ 2 / (17 / 15 : ℝ) =
        (15 / 17 : ℝ) * Optimization.hessianLocalNorm f x d ^ 2 by ring]
    have hfrac_le : (15 / 17 : ℝ) * ((1 + D) / ρ) ≤ 1 := by
      have h1 : (1 + D) / ρ ≤ (17 / 16 : ℝ) / (15 / 16 : ℝ) :=
        div_le_div₀ (by norm_num) (by linarith) (by norm_num) hρ
      linarith
    have herr_gd : (15 / 17 : ℝ) * Optimization.hessianLocalNorm f x d ^ 2 ≤
        -⟪gradient f x, d⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left hdx_sq (by norm_num : (0 : ℝ) ≤ 15 / 17)
      have hdt_eq : tildeDir f x_star d ⬝ᵥ tildeDir f x_star d =
          (-⟪gradient f x, d⟫_ℝ) / ρ := by
        rw [hρ_eq, mul_div_cancel_left₀ _ hρ_pos.ne']
      rw [hdt_eq] at hmul
      have hrew : (15 / 17 : ℝ) * ((1 + D) * ((-⟪gradient f x, d⟫_ℝ) / ρ)) =
          ((15 / 17 : ℝ) * ((1 + D) / ρ)) * (-⟪gradient f x, d⟫_ℝ) := by ring
      rw [hrew] at hmul
      exact hmul.trans (mul_le_of_le_one_left hgd_pos.le hfrac_le)
    linarith

/-- **Lemma B.9**: if `suboptimalityGap f x_star x ≤
min (1 / 16) (4 / M² * ω(1 / 32))` and `15 / 16 ≤ rhoVal f B x_star x`, then the unit step
decreases `f`. -/
theorem lemma_decrease {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} {B : Matrix ι ι ℝ}
    {x_star x : EuclideanSpace ℝ ι} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (hx_star : IsMinOn f Set.univ x_star) (hB : B.PosDef)
    (hC : suboptimalityGap f x_star x ≤
      min (1 / 16) (4 / M ^ 2 * Conic.nesterovOmega (1 / 32)))
    (hρ : 15 / 16 ≤ rhoVal f B x_star x) :
    f (x + qnDir f B x) ≤ f x :=
  lemma_decrease_step hf hx_star hB (hC.trans (min_le_right _ _)) hρ

/-- **Lemma B.9 (trajectory form)**: along an `IsArmijoWolfeBFGS` trajectory with `β < 1` and
`(B 0).PosDef`, `C_t ≤ min (1 / 16) (4 / M² * ω(1 / 32))` and `15 / 16 ≤ ρ_t` imply
`f(x_t + d_t) ≤ f(x_t)`. -/
theorem lemma_decrease_trajectory {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hβ1 : β < 1) (hB0 : (B 0).PosDef)
    {t : ℕ}
    (hC : suboptimalityGap f x_star (x t) ≤
      min (1 / 16) (4 / M ^ 2 * Conic.nesterovOmega (1 / 32)))
    (hρ : 15 / 16 ≤ rhoSeq f x_star x B t) :
    f (x t + qnDir f (B t) (x t)) ≤ f (x t) :=
  lemma_decrease hf hx_star (htraj.posDef_B hβ1 hB0 t) hC (by rwa [← rhoSeq_def])

end LemmaDecrease

/-! ### 2. Lemma B.10: Unit-Step Lower Bounds -/

section LemmaLowerBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma B.10 (general unit-step decrease form)**: if `x_next = x + qnDir f B x` satisfies
`f x_next ≤ f x`, then `pHat ≥ 1 - (1 + D) / (2 ρ)` and `nHat ≥ 1 / ((1 + D) ρ)`. -/
theorem lower_bound_of_apply_add_qnDir_le {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    {B P : Matrix ι ι ℝ} {x_star x x_next : EuclideanSpace ℝ ι}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (hx_star : IsMinOn f Set.univ x_star) (hB : B.PosDef) (hg : gradient f x ≠ 0)
    (hP : P.PosDef) (hx_next : x_next = x + qnDir f B x) (hdec : f x_next ≤ f x) :
    1 - (1 + scaledGap f M x_star x) / (2 * rhoVal f B x_star x) ≤ pHat f P x x_next ∧
      1 / ((1 + scaledGap f M x_star x) * rhoVal f B x_star x) ≤ nHat f P x x_next := by
  set H_star := Optimization.hessianMat f x_star
  set D := scaledGap f M x_star x
  set ρ := rhoVal f B x_star x
  set s := x_next - x
  have hH_star : H_star.PosDef := hf.posDef_hessianMat x_star
  have hD_nn : 0 ≤ D := scaledGap_nonneg f M x_star x
  have h1D_pos : 0 < 1 + D := by linarith
  have hρ_pos : 0 < ρ := rhoVal_pos hH_star hB hg
  have hs_eq : s = qnDir f B x := by
    rw [show s = x_next - x from rfl, hx_next, add_sub_cancel_left]
  have hgd_pos : 0 < -⟪gradient f x, qnDir f B x⟫_ℝ := dotProduct_neg_gradient_qnDir_pos hB hg
  have hgs_pos : 0 < -((gradient f x).ofLp ⬝ᵥ s.ofLp) := by
    have h := hgd_pos
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ← hs_eq] at h
  have hs_H_s : s.ofLp ⬝ᵥ (H_star *ᵥ s.ofLp) = (-((gradient f x).ofLp ⬝ᵥ s.ofLp)) / ρ := by
    have hinner : -((gradient f x).ofLp ⬝ᵥ s.ofLp) = -⟪gradient f x, qnDir f B x⟫_ℝ := by
      rw [hs_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hgd_ne : -⟪gradient f x, qnDir f B x⟫_ℝ ≠ 0 := hgd_pos.ne'
    rw [hinner, show ρ = rhoVal f B x_star x from rfl, rhoVal_def, hs_eq,
      tildeDir_dotProduct_tildeDir hH_star (qnDir f B x)]
    change (qnDir f B x).ofLp ⬝ᵥ (H_star *ᵥ (qnDir f B x).ofLp) =
      -⟪gradient f x, qnDir f B x⟫_ℝ /
        (-⟪gradient f x, qnDir f B x⟫_ℝ /
          ((qnDir f B x).ofLp ⬝ᵥ (H_star *ᵥ (qnDir f B x).ofLp)))
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hgd_ne]
  have hp : 1 - (1 + D) / (2 * ρ) ≤ pHat f P x x_next := by
    have htay := hf.sub_sub_inner_gradient_eq_integral x x_next
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) * (s.ofLp ⬝ᵥ (Optimization.hessianMat f (x + t • s) *ᵥ s.ofLp)) ≤
          (1 - t) * ((1 + D) * (s.ofLp ⬝ᵥ (H_star *ᵥ s.ofLp))) := fun t ht ↦ by
      have hJ := Matrix.dotProduct_mulVec_le_of_loewner
        (hf.pointwiseJ_le_scaledGap hx_star hdec ht).2 s.ofLp
      rw [pointwiseJ_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hJ
      exact mul_le_mul_of_nonneg_left hJ (sub_nonneg.mpr ht.2)
    have hc_int : IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) * ((1 + D) * (s.ofLp ⬝ᵥ (H_star *ᵥ s.ofLp)))) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦
        (1 - t) * ((1 + D) * (s.ofLp ⬝ᵥ (H_star *ᵥ s.ofLp)))).intervalIntegrable 0 1
    have hint := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((continuous_line_quadForm' hf x s).intervalIntegrable 0 1) hc_int hpt
    have hhalf : (∫ t in (0 : ℝ)..1, (1 - t)) = 1 / 2 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable 0 1)]
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, integral_id]
      norm_num
    rw [← htay, intervalIntegral.integral_mul_const, hhalf] at hint
    have hinner_s : ⟪gradient f x, s⟫_ℝ = (gradient f x).ofLp ⬝ᵥ s.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [hinner_s, hs_H_s] at hint
    have hdiff_ge : (1 - (1 + D) / (2 * ρ)) * (-((gradient f x).ofLp ⬝ᵥ s.ofLp)) ≤
        f x - f x_next := by
      have hrew : (1 - (1 + D) / (2 * ρ)) * (-((gradient f x).ofLp ⬝ᵥ s.ofLp)) =
          -((gradient f x).ofLp ⬝ᵥ s.ofLp) -
            (1 + D) * ((-((gradient f x).ofLp ⬝ᵥ s.ofLp)) / ρ) * (1 / 2) := by
        field_simp [hρ_pos.ne']; ring
      linarith
    rw [pHat_def, dotProduct_weightedGrad_weightedStep hP]
    exact (le_div_iff₀ hgs_pos).mpr hdiff_ge
  have hn : 1 / ((1 + D) * ρ) ≤ nHat f P x x_next := by
    have hgrad :=
      Optimization.gradient_ofLp_eq_add_averageHessianMat_mulVec hf.contDiff_two x x_next
    have hy_eq : (gradient f x_next - gradient f x).ofLp =
        Optimization.averageHessianMat f x x_next *ᵥ s.ofLp := by
      rw [WithLp.ofLp_sub, hgrad, add_sub_cancel_left]
    have havg := Matrix.dotProduct_mulVec_le_of_loewner
      (hf.averageHessianMat_step_le_scaledGap hx_star hdec).1 s.ofLp
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hs_H_s, ← hy_eq,
      dotProduct_comm s.ofLp (gradient f x_next - gradient f x).ofLp] at havg
    have havg' : 1 / (1 + D) * (-((gradient f x).ofLp ⬝ᵥ s.ofLp) / ρ) ≤
        (gradient f x_next - gradient f x).ofLp ⬝ᵥ s.ofLp := havg
    have hys_ge : (1 / ((1 + D) * ρ)) * (-((gradient f x).ofLp ⬝ᵥ s.ofLp)) ≤
        (gradient f x_next - gradient f x).ofLp ⬝ᵥ s.ofLp := by
      rwa [show 1 / ((1 + D) * ρ) * (-((gradient f x).ofLp ⬝ᵥ s.ofLp)) =
        1 / (1 + D) * (-((gradient f x).ofLp ⬝ᵥ s.ofLp) / ρ) by
        rw [one_div, one_div, mul_inv]; ring]
    rw [nHat_def, dotProduct_weightedGradDiff_weightedStep hP,
      dotProduct_weightedGrad_weightedStep hP]
    exact (le_div_iff₀ hgs_pos).mpr hys_ge
  exact ⟨hp, hn⟩

/-- **Lemma B.10**: when the unit step size `η = 1` satisfies the
Armijo-Wolfe conditions, `pHat ≥ 1 - (1 + D) / (2 ρ)` and `nHat ≥ 1 / ((1 + D) ρ)`. -/
theorem lem_lower_bound {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ} {B P : Matrix ι ι ℝ}
    {x_star x x_next : EuclideanSpace ℝ ι}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (hx_star : IsMinOn f Set.univ x_star) (hB : B.PosDef)
    (hstep : SatisfiesArmijoWolfeStep f α β x (qnDir f B x) 1) (hα : 0 ≤ α) (hβ1 : β < 1)
    (hg : gradient f x ≠ 0) (hP : P.PosDef)
    (hx_next : x_next = x + (1 : ℝ) • qnDir f B x) :
    1 - (1 + scaledGap f M x_star x) / (2 * rhoVal f B x_star x) ≤ pHat f P x x_next ∧
      1 / ((1 + scaledGap f M x_star x) * rhoVal f B x_star x) ≤ nHat f P x x_next := by
  have hdec := (lemma_line_search_step hB hstep hα hβ1 hg hx_next P hP).2.2.1
  exact lower_bound_of_apply_add_qnDir_le hf hx_star hB hg hP
    (by simpa only [one_smul] using hx_next) hdec

end LemmaLowerBound

/-! ### 3. Proposition B.11: Superlinear Potential -/

section LemmaBFGSSuperlinear

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Proposition B.11 (one-step superlinear potential bound)**: for `P = ∇²f(x_*)`,
`Ψ(B̃⁺) - Ψ(B̃) ≤ 2 D - ω(ρ - 1)` when `f x_next ≤ f x` along `x_next = x + η • qnDir f B x`. -/
theorem potentialPsi_weightedBFGSMat_bfgsUpdate_le_scaledGap {f : EuclideanSpace ℝ ι → ℝ}
    {M : ℝ} {B : Matrix ι ι ℝ} {x_star x x_next : EuclideanSpace ℝ ι} {η : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (hx_star : IsMinOn f Set.univ x_star) (hB : B.PosDef) (hη : 0 < η)
    (hg : gradient f x ≠ 0) (hx_next : x_next = x + η • qnDir f B x)
    (hdec : f x_next ≤ f x) :
    let P := Optimization.hessianMat f x_star
    potentialPsi (weightedBFGSMat P
      (Optimization.bfgsUpdate B (x_next - x).ofLp
        (gradient f x_next - gradient f x).ofLp)) -
      potentialPsi (weightedBFGSMat P B) ≤
      2 * scaledGap f M x_star x - Conic.nesterovOmega (rhoVal f B x_star x - 1) := by
  intro P
  set D := scaledGap f M x_star x
  set s := x_next - x
  set y := gradient f x_next - gradient f x
  set J_avg := Optimization.averageHessianMat f x x_next
  set S_inv := (CFC.sqrt P)⁻¹
  set w_s := weightedStep P s
  set w_y := weightedGradDiff P y
  have hP : P.PosDef := hf.posDef_hessianMat x_star
  have hD_nn : 0 ≤ D := scaledGap_nonneg f M x_star x
  have h1D_pos : 0 < 1 + D := by linarith
  have hJ_avg : J_avg.PosDef := hf.posDef_averageHessianMat x x_next
  have hy_eq : y.ofLp = J_avg *ᵥ s.ofLp := by
    rw [show y = gradient f x_next - gradient f x from rfl, WithLp.ofLp_sub,
      Optimization.gradient_ofLp_eq_add_averageHessianMat_mulVec hf.contDiff_two x x_next,
      add_sub_cancel_left]
  have hgs_pos : 0 < -((gradient f x).ofLp ⬝ᵥ s.ofLp) :=
    dotProduct_neg_gradient_step_pos hB hη hg hx_next
  have hs_ne : s ≠ 0 := fun h0 ↦ by
    rw [h0, WithLp.ofLp_zero, dotProduct_zero, neg_zero] at hgs_pos; exact lt_irrefl 0 hgs_pos
  have hs_ofLp_ne : s.ofLp ≠ 0 := fun h0 ↦ hs_ne ((WithLp.ofLp_eq_zero _).mp h0)
  have hys_pos : 0 < y.ofLp ⬝ᵥ s.ofLp := by
    rw [hy_eq, dotProduct_comm]
    simpa only [star_trivial] using hJ_avg.dotProduct_mulVec_pos hs_ofLp_ne
  have hbase := potentialPsi_weightedBFGSMat_bfgsUpdate_le_rhoVal hP hB hη hg hx_next hys_pos
  set J_hat := weightedBFGSMat P J_avg
  have hJ_hat : J_hat.PosDef := posDef_weightedBFGSMat hP hJ_avg
  have hS_inv_symm : S_invᵀ = S_inv := isSymm_inv_cfcSqrt P
  have hS_inv_P_S_inv : S_invᵀ * P * S_inv = 1 := by
    have hSS : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
    rw [hS_inv_symm, ← hSS]
    calc S_inv * (CFC.sqrt P * CFC.sqrt P) * S_inv
        = (S_inv * CFC.sqrt P) * (CFC.sqrt P * S_inv) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [inv_mul_sqrt_one' hP, sqrt_mul_inv_one' hP, Matrix.mul_one]
  have hJ_sand := hf.averageHessianMat_step_le_scaledGap hx_star hdec
  have hJ_hat_eq : S_invᵀ * J_avg * S_inv = J_hat := by
    rw [hS_inv_symm, show J_hat = weightedBFGSMat P J_avg from rfl, weightedBFGSMat_def]
  have hJ_hat_lo : (1 / (1 + D)) • (1 : Matrix ι ι ℝ) ≤ J_hat := by
    have hconj := Matrix.transpose_mul_mul_le_of_le hJ_sand.1 S_inv
    rw [Matrix.mul_smul, Matrix.smul_mul, hS_inv_P_S_inv] at hconj
    rwa [show S_invᵀ * Optimization.averageHessianMat f x x_next * S_inv = J_hat from hJ_hat_eq]
      at hconj
  have hJ_hat_hi : J_hat ≤ (1 + D) • (1 : Matrix ι ι ℝ) := by
    have hconj := Matrix.transpose_mul_mul_le_of_le hJ_sand.2 S_inv
    rw [Matrix.mul_smul, Matrix.smul_mul, hS_inv_P_S_inv] at hconj
    rwa [show S_invᵀ * Optimization.averageHessianMat f x x_next * S_inv = J_hat from hJ_hat_eq]
      at hconj
  have hwy_eq : w_y = J_hat *ᵥ w_s := by
    have hs_rec : s.ofLp = S_inv *ᵥ w_s := by
      rw [show w_s = weightedStep P s from rfl, weightedStep_def, Matrix.mulVec_mulVec,
        inv_mul_sqrt_one' hP, Matrix.one_mulVec]
    rw [show w_y = weightedGradDiff P y from rfl, weightedGradDiff_def, hy_eq, hs_rec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      show J_hat = weightedBFGSMat P J_avg from rfl, weightedBFGSMat_def, Matrix.mul_assoc]
  have hws2_pos : 0 < w_s ⬝ᵥ w_s := weightedStep_dotProduct_pos hP hs_ne
  have hwys_pos : 0 < w_y ⬝ᵥ w_s := by rwa [dotProduct_weightedGradDiff_weightedStep hP]
  have hm_ge : 1 / (1 + D) ≤ mHat f P x x_next := by
    have hquad := Matrix.dotProduct_mulVec_le_of_loewner hJ_hat_lo w_s
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      ← hwy_eq, dotProduct_comm w_s w_y] at hquad
    rw [mHat_def]
    exact (le_div_iff₀ hws2_pos).mpr hquad
  have hlog_m : -Real.log (mHat f P x x_next) ≤ D := by
    have h1 := Real.log_le_log (one_div_pos.mpr h1D_pos) hm_ge
    rw [one_div, Real.log_inv] at h1
    have h2 := Real.log_le_sub_one_of_pos h1D_pos
    linarith
  have hwy_div_le : (w_y ⬝ᵥ w_y) / (w_y ⬝ᵥ w_s) ≤ 1 + D := by
    set R := CFC.sqrt J_hat
    have hRR : R * R = J_hat := CFC.sqrt_mul_sqrt_self J_hat hJ_hat.posSemidef.nonneg
    have hR_symm : Rᵀ = R := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg J_hat)).isHermitian.eq
    have hconj := Matrix.transpose_mul_mul_le_of_le hJ_hat_hi R
    have hlhs : Rᵀ * J_hat * R = J_hat * J_hat := by
      rw [hR_symm, ← hRR]
      simp only [Matrix.mul_assoc]
    have hrhs : Rᵀ * ((1 + D) • (1 : Matrix ι ι ℝ)) * R = (1 + D) • J_hat := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hR_symm, hRR]
    rw [hlhs, hrhs] at hconj
    have hquad := Matrix.dotProduct_mulVec_le_of_loewner hconj w_s
    have hJ_symm : J_hatᵀ = J_hat := hJ_hat.isHermitian.isSymm.eq
    have hlhs_q : w_s ⬝ᵥ ((J_hat * J_hat) *ᵥ w_s) = w_y ⬝ᵥ w_y := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJ_symm,
        ← hwy_eq]
    have hrhs_q : w_s ⬝ᵥ (((1 + D) • J_hat) *ᵥ w_s) = (1 + D) * (w_y ⬝ᵥ w_s) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← hwy_eq, dotProduct_comm w_s w_y]
    rw [hlhs_q, hrhs_q] at hquad
    exact (div_le_iff₀ hwys_pos).mpr hquad
  linarith

/-- **Proposition B.11**: along any
`IsArmijoWolfeBFGS` trajectory with `0 ≤ α`, `β < 1`, and `(B 0).PosDef`,
`∑ i < t, ω(ρ_i - 1) ≤ Ψ(B̃₀) + 2 ∑ i < t, D_i`. -/
theorem lemma_BFGS_superlinear {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hα : 0 ≤ α) (hβ1 : β < 1) (hB0 : (B 0).PosDef)
    (t : ℕ) :
    ∑ i ∈ Finset.range t, Conic.nesterovOmega (rhoSeq f x_star x B i - 1) ≤
      potentialPsi (tildeB0 f x_star (B 0)) +
        2 * ∑ i ∈ Finset.range t, scaledGap f M x_star (x i) := by
  set P := Optimization.hessianMat f x_star
  have hP : P.PosDef := hf.posDef_hessianMat x_star
  have hstep : ∀ i ∈ Finset.range t,
      potentialPsi (weightedBFGSMat P (B (i + 1))) - potentialPsi (weightedBFGSMat P (B i)) ≤
        2 * scaledGap f M x_star (x i) - Conic.nesterovOmega (rhoSeq f x_star x B i - 1) := by
    intro i _
    by_cases hg : gradient f (x i) = 0
    · have hd0 : qnDir f (B i) (x i) = 0 := by ext j; simp [qnDir_def, hg]
      have hx_eq : x (i + 1) = x i := by rw [(traj_step' htraj i).2.1, hd0, smul_zero, add_zero]
      have hB_eq : B (i + 1) = B i := by
        rw [(traj_step' htraj i).2.2, hx_eq, sub_self, WithLp.ofLp_zero, sub_self,
          WithLp.ofLp_zero, Optimization.bfgsUpdate_def]
        simp
      have hρ0 : rhoSeq f x_star x B i = 0 := by
        rw [rhoSeq_def, rhoVal_def, hd0, inner_zero_right, neg_zero, zero_div]
      have hω : Conic.nesterovOmega (rhoSeq f x_star x B i - 1) = -1 := by
        rw [hρ0, zero_sub, Conic.nesterovOmega_def]; simp
      rw [hB_eq, sub_self, hω]
      linarith [scaledGap_nonneg f M x_star (x i)]
    · have hst := traj_step' htraj i
      have hdec := htraj.apply_succ_le hα hβ1 hB0 i
      have hle := potentialPsi_weightedBFGSMat_bfgsUpdate_le_scaledGap hf hx_star
        (htraj.posDef_B hβ1 hB0 i) hst.1 hg hst.2.1 hdec
      rwa [← hst.2.2, ← rhoSeq_def] at hle
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub (fun k ↦ potentialPsi (weightedBFGSMat P (B k))),
    Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hpsi_t : 0 ≤ potentialPsi (weightedBFGSMat P (B t)) :=
    potentialPsi_nonneg (posDef_weightedBFGSMat hP (htraj.posDef_B hβ1 hB0 t))
  rw [← tildeB0_def f x_star (B 0)] at hsum
  linarith

end LemmaBFGSSuperlinear

/-! ### 4. Threshold Constant API (`delta1`–`delta8`, `t0Threshold`) -/

section ThresholdConstants

/-- Positivity of `delta1 M α β` for `0 < M`, `α < 1 / 2`, and `0 < β < 1`. -/
theorem delta1_pos {M α β : ℝ} (hM : 0 < M) (hα : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < delta1 M α β := by
  have hM2 : 0 < 4 / M ^ 2 := div_pos (by norm_num) (sq_pos_of_pos hM)
  have h1 : 0 < (1 / 16 : ℝ) := by norm_num
  have h2 : 0 < 4 / M ^ 2 * Conic.nesterovOmega (1 / 32) :=
    mul_pos hM2 (Conic.nesterovOmega_pos (by norm_num))
  have hα_sqrt : 1 < Real.sqrt (2 * (1 - α)) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have h3 : 0 < 4 / M ^ 2 * Conic.nesterovOmega ((Real.sqrt (2 * (1 - α)) - 1) / 2) :=
    mul_pos hM2 (Conic.nesterovOmega_pos (by linarith))
  have hβ_sqrt : Real.sqrt (1 - β) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have hβ_sqrt_pos : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.mpr (by linarith)
  have hβ_inv : 1 < 1 / Real.sqrt (1 - β) := (one_lt_div hβ_sqrt_pos).mpr hβ_sqrt
  have h4 : 0 < 4 / M ^ 2 * Conic.nesterovOmega ((1 / Real.sqrt (1 - β) - 1) / 2) :=
    mul_pos hM2 (Conic.nesterovOmega_pos (by linarith))
  rw [delta1_def]
  exact lt_min (lt_min h1 h2) (lt_min h3 h4)

/-- Lower bound `15 / 16 ≤ delta2 α`. -/
theorem fifteen_div_sixteen_le_delta2 (α : ℝ) : 15 / 16 ≤ delta2 α := by
  rw [delta2_def]; exact le_max_left _ _

/-- Positivity `0 < delta2 α`. -/
theorem delta2_pos (α : ℝ) : 0 < delta2 α :=
  lt_of_lt_of_le (by norm_num) (fifteen_div_sixteen_le_delta2 α)

/-- Upper bound `delta2 α < 1` when `α < 1 / 2`. -/
theorem delta2_lt_one {α : ℝ} (hα : α < 1 / 2) : delta2 α < 1 := by
  have hsqrt : 1 < Real.sqrt (2 * (1 - α)) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hinv : 1 / Real.sqrt (2 * (1 - α)) < 1 := (div_lt_one (by linarith)).mpr hsqrt
  rw [delta2_def]
  exact max_lt (by norm_num) hinv

/-- Lower bound `1 < delta3 β` when `0 < β < 1`. -/
theorem one_lt_delta3 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : 1 < delta3 β := by
  have hsqrt_pos : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_lt : Real.sqrt (1 - β) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  rw [delta3_def]
  exact (one_lt_div hsqrt_pos).mpr hsqrt_lt

/-- Positivity `0 < delta3 β` when `β < 1`. -/
theorem delta3_pos {β : ℝ} (hβ1 : β < 1) : 0 < delta3 β := by
  rw [delta3_def]
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith))

/-- Ordering `delta1 M α β < delta2 α`. -/
theorem delta1_lt_delta2 (M α β : ℝ) : delta1 M α β < delta2 α := by
  have h1 : delta1 M α β ≤ 1 / 16 := by
    rw [delta1_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  linarith [fifteen_div_sixteen_le_delta2 α]

/-- Positivity of `delta4 α β` when `α < 1 / 2` and `0 < β < 1`. -/
theorem delta4_pos {α β : ℝ} (hα : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < delta4 α β := by
  have hd2_ge : 15 / 16 ≤ delta2 α := fifteen_div_sixteen_le_delta2 α
  have hd2_lt : delta2 α < 1 := delta2_lt_one hα
  have hω2 : 0 < Conic.nesterovOmega (delta2 α - 1) := by
    have h := strictAntiOn_nesterovOmega_Ioc (a := delta2 α - 1) (b := 0)
      ⟨by linarith, by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
    simpa only [Conic.nesterovOmega_zero] using h
  have hω3 : 0 < Conic.nesterovOmega (delta3 β - 1) :=
    Conic.nesterovOmega_pos (by linarith [one_lt_delta3 hβ0 hβ1])
  rw [delta4_def]
  exact one_div_pos.mpr (lt_min hω2 hω3)

/-- Unconditional positivity of `delta5 α β`. -/
theorem delta5_pos (α β : ℝ) : 0 < delta5 α β := by
  have hd2 := fifteen_div_sixteen_le_delta2 α
  have hnum : 0 < 2 + 2 / delta2 α := by positivity
  have hden : 0 < 2 * delta2 α - 17 / 16 := by linarith
  rw [delta5_def]
  exact lt_of_lt_of_le (div_pos hnum hden) (le_max_left _ _)

/-- Positivity of `delta6 α β` when `0 < α < 1 / 2` and `0 < β < 1`. -/
theorem delta6_pos {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < delta6 α β := by
  have hden_pos : 0 < 2 * α * (1 - β) := mul_pos (by linarith) (by linarith)
  have hden_lt : 2 * α * (1 - β) < 1 := by nlinarith
  rw [delta6_def]
  exact Real.log_pos ((one_lt_div hden_pos).mpr hden_lt)

/-- Positivity of `delta7 α β` when `0 < α < 1 / 2` and `0 < β < 1`. -/
theorem delta7_pos {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < delta7 α β := by
  have h4 := delta4_pos hα1 hβ0 hβ1
  have h5 := delta5_pos α β
  have h6 := delta6_pos hα0 hα1 hβ0 hβ1
  rw [delta7_def]
  positivity

/-- Positivity of `delta8 α β` when `0 < α < 1 / 2` and `0 < β < 1`. -/
theorem delta8_pos {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < delta8 α β := by
  have h4 := delta4_pos hα1 hβ0 hβ1
  have h5 := delta5_pos α β
  have h6 := delta6_pos hα0 hα1 hβ0 hβ1
  have hd2_ge := fifteen_div_sixteen_le_delta2 α
  have hlog := Real.log_le_sub_one_of_pos (delta2_pos α)
  have hnum : 0 ≤ 2 * delta2 α - 1 / 16 - Real.log (delta2 α) := by linarith
  have hden : 0 < 2 * delta2 α - 17 / 16 := by linarith
  rw [delta8_def]
  have hlast : 0 ≤ (2 * delta2 α - 1 / 16 - Real.log (delta2 α)) / (2 * delta2 α - 17 / 16) :=
    div_nonneg hnum hden.le
  nlinarith [mul_pos h4 h6]

/-- Positive definiteness of `tildeB0 f x_star B0`. -/
theorem posDef_tildeB0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (x_star : EuclideanSpace ℝ ι) {B0 : Matrix ι ι ℝ} (hB0 : B0.PosDef) :
    (tildeB0 f x_star B0).PosDef := by
  rw [tildeB0_def]
  exact posDef_weightedBFGSMat (hf.posDef_hessianMat x_star) hB0

/-- Positive definiteness of `barB0 f M x_star x0 B0`. -/
theorem posDef_barB0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (x_star x0 : EuclideanSpace ℝ ι) {B0 : Matrix ι ι ℝ} (hB0 : B0.PosDef) :
    (barB0 f M x_star x0 B0).PosDef := by
  rw [barB0_def]
  exact (posDef_tildeB0 hf x_star hB0).smul
    (one_div_pos.mpr (by linarith [scaledGap_nonneg f M x_star x0]))

/-- Nonnegativity `0 ≤ t0Threshold f M α β x_star x0 B0` for any `B0.PosDef`. -/
theorem t0Threshold_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (α β : ℝ) (x_star x0 : EuclideanSpace ℝ ι) {B0 : Matrix ι ι ℝ} (hB0 : B0.PosDef) :
    0 ≤ t0Threshold f M α β x_star x0 B0 := by
  rw [t0Threshold_def]
  exact le_trans (potentialPsi_nonneg (posDef_barB0 hf x_star x0 hB0)) (le_max_left _ _)

end ThresholdConstants

end Papers.arxiv_2507_00361

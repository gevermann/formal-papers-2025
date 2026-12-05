module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Tucek, Miloslav Capek, Lukas Jelinek,
   "Density-Based Topology Optimization for Characteristic Modes Manipulation",
   arXiv:2502.03985v1, https://arxiv.org/abs/2502.03985v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_03985/README.md.
-/

public import Papers.arxiv_2502_03985.AdjointSensitivity
public import Papers.arxiv_2502_03985.ModalObservables
public import Papers.arxiv_2502_03985.OptimizationTasks
public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adjoint Singularity Criteria, Complex Reduction, and Objective Sensitivities

This module formalizes the exact singularity and invertibility criteria for the real
`(2N + 2) × (2N + 2)` and complex `(N + 1) × (N + 1)` characteristic-mode adjoint matrices, the
complex-symmetric reduction when the objective depends only on characteristic numbers, concrete
smooth implicit-branch sensitivity formulas for single-mode resonance tuning, modal Q-factor
optimization, and penalized modal Q-factor tuning, and explicit `2 × 2` positive-definite witnesses
for Jonas Tucek, Miloslav Capek, and Lukas Jelinek, *Density-Based Topology Optimization for
Characteristic Modes Manipulation* (`arXiv:2502.03985v1`).

## Main declarations

* `Papers.arxiv_2502_03985.cmaAdjointMatrix_mulVec_eq_iff`: exact equivalence between the real
  `(2N + 2) × (2N + 2)` linear system `cmaAdjointMatrix ... *ᵥ packState zRe zIm a b =
  cmaAdjointRHS ...` and its complex-conjugate block system in `conjZ = zRe - i zIm`.
* `Papers.arxiv_2502_03985.not_isUnit_cmaAdjointMatrix_of_two_linIndep`,
  `Papers.arxiv_2502_03985.not_isUnit_cmaAdjointMatrix_of_transpose_quad_eq_zero`,
  `Papers.arxiv_2502_03985.isUnit_cmaAdjointMatrix_iff`: singularity under eigenvalue crossing or
  vanishing complex-symmetric pairing `Iᵀ R₀ I = 0`, and sharp necessary and sufficient
  invertibility criterion.
* `Papers.arxiv_2502_03985.printedReducedAdjointMatrix`,
  `Papers.arxiv_2502_03985.reducedAdjointMatrix`,
  `Papers.arxiv_2502_03985.not_isUnit_printedReducedAdjointMatrix_of_two_linIndep`,
  `Papers.arxiv_2502_03985.not_isUnit_reducedAdjointMatrix_of_two_linIndep`,
  `Papers.arxiv_2502_03985.isUnit_reducedAdjointMatrix_iff`: `(N + 1) × (N + 1)` complex
  bordered adjoint matrices on `n ⊕ Unit`, singularity of both under eigenvalue crossing, and exact
  invertibility criterion.
* `Papers.arxiv_2502_03985.a_eq_zero_and_b_eq_zero_of_grad_I_eq_zero`,
  `Papers.arxiv_2502_03985.cmaAdjointMatrix_sol_complex_transpose_reduction`,
  `Papers.arxiv_2502_03985.cmaAdjointMatrix_sol_real_reduction`,
  `Papers.arxiv_2502_03985.exists_eq31_complex_reduction_discrepancy`: vanishing of scalar
  multipliers `(a, b)` for current-independent objectives, exact conjugated / Hermitian-transpose
  complex `(N + 1) × (N + 1)` reduction, lossless real limit agreement, and `2 × 2`
  material-interpolated positive-definite witness of the unconjugated complex reduction discrepancy.
* `Papers.arxiv_2502_03985.resonanceObjectiveState`,
  `Papers.arxiv_2502_03985.coordGrad_resonanceObjectiveState_of_chart`,
  `Papers.arxiv_2502_03985.modalQObjectiveState`,
  `Papers.arxiv_2502_03985.coordGrad_modalQObjectiveState_of_chart`,
  `Papers.arxiv_2502_03985.penalizedModalQObjectiveState`,
  `Papers.arxiv_2502_03985.coordGrad_penalizedModalQObjectiveState_of_chart`,
  `Papers.arxiv_2502_03985.exists_twoByTwo_cmaAdjointSensitivity_witness`: smooth implicit-branch
  coordinate gradients for the resonance, modal Q-factor, and penalized modal Q-factor objectives
  together with a complete `2 × 2` sensitivity witness.

## Source correspondence

* Eigenvalue-crossing singularity of both the `(2N + 2) × (2N + 2)` and `(N + 1) × (N + 1)` adjoint
  coefficient matrices (`main.tex` ll. 661, 920, 1191):
  `not_isUnit_cmaAdjointMatrix_of_two_linIndep`,
  `not_isUnit_printedReducedAdjointMatrix_of_two_linIndep`,
  `not_isUnit_reducedAdjointMatrix_of_two_linIndep`, `isUnit_cmaAdjointMatrix_iff`,
  `isUnit_reducedAdjointMatrix_iff`.
* Reduced `(N + 1) × (N + 1)` complex adjoint system (`main.tex` ll. 1193–1213, Eq. (31)
  `\label{eq:adjoint lambda}`): `printedReducedAdjointMatrix`, `reducedAdjointMatrix`,
  `a_eq_zero_and_b_eq_zero_of_grad_I_eq_zero`, `cmaAdjointMatrix_sol_complex_transpose_reduction`,
  `cmaAdjointMatrix_sol_real_reduction`, `exists_eq31_complex_reduction_discrepancy`,
  `exists_materialMatrix_lossyCMAMode_hermitianForm_ne_zero`.
* Objective-specific adjoint right-hand sides and sensitivities (`main.tex` ll. 691–701 Eq. (15)
  `\label{eq:MakeModeResonant1}`, ll. 824–843 Eqs. (17)–(19) `\label{eq:modalQ}`, l. 855, ll.
  1188–1190 Eq. (30), l. 1212):
  `coordGrad_resonanceObjectiveState_of_chart`, `coordGrad_modalQObjectiveState_of_chart`,
  `coordGrad_penalizedModalQObjectiveState_of_chart`,
  `exists_twoByTwo_cmaAdjointSensitivity_witness`.

## Formalization Notes

* Appendix B, Eq. (31) (`\label{eq:adjoint lambda}`, `main.tex` ll. 1194–1210,
  `arXiv:2502.03985v1`): when $\nabla_I f = 0$, the upper-left $2N \times 2N$ block of Eq. (28) acts
  on the conjugated adjoint vector $\overline{z} = z_{\mathrm{Re}} - \mathrm{i} z_{\mathrm{Im}}$ via
  $M \overline{z} = 0$ and $-I^{\mathrm{T}} R_0 \overline{z} = -(\partial f/\partial\lambda +
  \mathrm{i}\partial f/\partial\delta)$ (`cmaAdjointMatrix_sol_complex_transpose_reduction`,
  equivalently $M^{\mathrm{H}} z = 0$ and $-I^{\mathrm{H}} R_0 z = -\partial f/\partial\lambda +
  \mathrm{i}\partial f/\partial\delta$), whereas printed Eq. (31) omits the conjugation on $z$
  (`exists_eq31_complex_reduction_discrepancy`), agreeing verbatim in the lossless real limit
  $R_\rho = 0$ (`cmaAdjointMatrix_sol_real_reduction`).
-/

public section

namespace Papers.arxiv_2502_03985

open Matrix
open scoped Topology ContDiff

@[simp] private lemma complex_mk_zero_zero : ({ re := (0 : ℝ), im := 0 } : ℂ) = 0 := rfl

private lemma fun_zero_complex {α : Type*} : (fun _ : α ↦ (0 : ℂ)) = 0 := rfl

/-! ### 1. Complex Reformulation and Singularity / Invertibility Criteria for `cmaAdjointMatrix` -/

section SingularityCriterion

/-- Equivalence between the `(2N + 2) × (2N + 2)` real adjoint equation
`cmaAdjointMatrix ... *ᵥ packState zRe zIm a b = cmaAdjointRHS ...` and its complex-conjugate block
form in `conjZ = zRe - i zIm`. -/
theorem cmaAdjointMatrix_mulVec_eq_iff {n : Type*} [Fintype n] [DecidableEq n]
    {R₀ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) (X₀ Rρ : Matrix n n ℝ)
    (k : n) (IRe IIm : n → ℝ) (lam delta : ℝ)
    (zRe zIm : n → ℝ) (a b : ℝ) (df_IRe df_IIm : n → ℝ) (df_lam df_delta : ℝ) :
    cmaAdjointMatrix R₀ X₀ Rρ k IRe IIm lam delta *ᵥ packState zRe zIm a b =
        cmaAdjointRHS df_IRe df_IIm df_lam df_delta ↔
      (lossySystemMatrix X₀ Rρ - (⟨lam, -delta⟩ : ℂ) • R₀.map Complex.ofReal) *ᵥ
          (fun i ↦ (⟨zRe i, -zIm i⟩ : ℂ)) =
          (-2 * (a : ℂ)) • (R₀.map Complex.ofReal *ᵥ (fun i ↦ (⟨IRe i, -IIm i⟩ : ℂ))) +
            Complex.I • ((b : ℂ) • Pi.single k 1) - (fun i ↦ (⟨df_IRe i, -df_IIm i⟩ : ℂ)) ∧
        -((fun i ↦ (⟨IRe i, IIm i⟩ : ℂ)) ⬝ᵥ
          (R₀.map Complex.ofReal *ᵥ (fun i ↦ (⟨zRe i, -zIm i⟩ : ℂ)))) =
          -(⟨df_lam, df_delta⟩ : ℂ) := by
  let conjZ : n → ℂ := fun i ↦ ⟨zRe i, -zIm i⟩
  let conjI : n → ℂ := fun i ↦ ⟨IRe i, -IIm i⟩
  let I : n → ℂ := fun i ↦ ⟨IRe i, IIm i⟩
  have hneg : (fun j : n ↦ -zIm j) = -zIm := rfl
  have hM_re_im := lossySystemMatrix_sub_mulVec_re_im R₀ X₀ Rρ zRe (fun j ↦ -zIm j) lam delta
  have hR_re (i : n) :
      (((-2 * (a : ℂ)) • (R₀.map Complex.ofReal *ᵥ conjI) +
        Complex.I • ((b : ℂ) • (Pi.single k 1 : n → ℂ)) -
          (fun j ↦ (⟨df_IRe j, -df_IIm j⟩ : ℂ)) : n → ℂ) i).re =
        (-((2 * a) • (R₀ *ᵥ IRe)) - df_IRe) i := by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
      Complex.im_ofNat, mulVec, dotProduct, map_apply, conjI, Pi.single_apply, Complex.re_sum,
      Complex.im_sum, zero_mul, sub_zero, mul_zero, add_zero]
    split_ifs <;> simp only [Complex.one_im, Complex.zero_im, mul_zero, sub_zero] <;> ring
  have hR_im (i : n) :
      (((-2 * (a : ℂ)) • (R₀.map Complex.ofReal *ᵥ conjI) +
        Complex.I • ((b : ℂ) • (Pi.single k 1 : n → ℂ)) -
          (fun j ↦ (⟨df_IRe j, -df_IIm j⟩ : ℂ)) : n → ℂ) i).im =
        ((2 * a) • (R₀ *ᵥ IIm) + b • (Pi.single k 1 : n → ℝ) + df_IIm) i := by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_im,
      Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
      Complex.im_ofNat, mulVec, dotProduct, map_apply, conjI, Pi.single_apply, Complex.im_sum,
      Complex.re_sum, zero_mul, add_zero, sub_neg_eq_add, one_mul, zero_add, mul_neg,
      Finset.sum_neg_distrib]
    split_ifs <;> simp only [Complex.one_re, Complex.zero_re, mul_one, mul_zero, add_zero] <;>
      ring
  have hdot_re :
      (I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ conjZ)).re = (IRe ᵥ* R₀) ⬝ᵥ zRe + (IIm ᵥ* R₀) ⬝ᵥ zIm := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, mulVec, map_apply, transpose_apply, hR₀.apply,
      Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Complex.re_sum]
    simp only [vecMul, dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [I, conjZ, Complex.mul_re, hR₀.apply i j]; ring
  have hdot_im :
      (I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ conjZ)).im = (IIm ᵥ* R₀) ⬝ᵥ zRe - (IRe ᵥ* R₀) ⬝ᵥ zIm := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, mulVec, map_apply, transpose_apply, hR₀.apply,
      Complex.im_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Complex.im_sum]
    simp only [vecMul, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [I, conjZ, Complex.mul_im, hR₀.apply i j]; ring
  rw [cmaAdjointMatrix_mulVec, cmaAdjointRHS_def]
  constructor
  · intro h
    have h1 (i : n) := congrFun h (Sum.inl i)
    have h2 (i : n) := congrFun h (Sum.inr (Sum.inl i))
    have h3 := congrFun h (Sum.inr (Sum.inr 0))
    have h4 := congrFun h (Sum.inr (Sum.inr 1))
    simp only [packState_inl, packState_inr_inl, packState_inr_inr_zero, packState_inr_inr_one,
      Pi.add_apply, Pi.neg_apply] at h1 h2 h3 h4
    refine ⟨funext fun i ↦ Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩
    · rw [(hM_re_im i).1, hR_re, hneg]
      simp only [mulVec_neg, sub_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      have h1i := h1 i
      simp only [sub_mulVec, add_mulVec, neg_mulVec, Pi.add_apply, Pi.sub_apply,
        Pi.neg_apply] at h1i
      linarith
    · rw [(hM_re_im i).2, hR_im, hneg]
      simp only [mulVec_neg, sub_mulVec, add_mulVec, neg_mulVec, Pi.add_apply, Pi.sub_apply,
        Pi.neg_apply]
      have h2i := h2 i
      simp only [sub_mulVec, Pi.sub_apply] at h2i
      linarith
    · rw [Complex.neg_re, hdot_re, Complex.neg_re]; exact h3
    · rw [Complex.neg_im, hdot_im, Complex.neg_im]; linarith
  · rintro ⟨hM, hD⟩
    ext idx
    rcases idx with i | i | m
    · have hi := congrArg Complex.re (congrFun hM i)
      rw [(hM_re_im i).1, hR_re, hneg] at hi
      simp only [mulVec_neg, sub_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi
      simp only [packState_inl, sub_mulVec, add_mulVec, neg_mulVec, Pi.add_apply, Pi.sub_apply,
        Pi.neg_apply]
      linarith
    · have hi := congrArg Complex.im (congrFun hM i)
      rw [(hM_re_im i).2, hR_im, hneg] at hi
      simp only [mulVec_neg, sub_mulVec, add_mulVec, neg_mulVec, Pi.add_apply, Pi.sub_apply,
        Pi.neg_apply] at hi
      simp only [packState_inr_inl, sub_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      linarith
    · fin_cases m
      · have hd := congrArg Complex.re hD
        rw [Complex.neg_re, hdot_re, Complex.neg_re] at hd
        simpa using hd
      · have hd := congrArg Complex.im hD
        rw [Complex.neg_im, hdot_im, Complex.neg_im] at hd
        simpa using neg_inj.mp hd

private lemma cmaAdjointMatrix_mulVec_ker_vector {n : Type*} [Fintype n] [DecidableEq n]
    {R₀ X₀ Rρ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) (k : n) (IRe IIm : n → ℝ) (lam delta : ℝ)
    {u : n → ℂ} (hu_ker : lossySystemMatrix X₀ Rρ *ᵥ u =
      (⟨lam, -delta⟩ : ℂ) • (R₀.map Complex.ofReal *ᵥ u))
    (hu_dot : (fun i ↦ (⟨IRe i, IIm i⟩ : ℂ)) ⬝ᵥ (R₀.map Complex.ofReal *ᵥ u) = 0) :
    cmaAdjointMatrix R₀ X₀ Rρ k IRe IIm lam delta *ᵥ
      packState (fun i ↦ (u i).re) (fun i ↦ -(u i).im) 0 0 = 0 := by
  have hRHS0 : cmaAdjointRHS (0 : n → ℝ) 0 0 0 = 0 := by simp [cmaAdjointRHS_def]
  rw [← hRHS0, cmaAdjointMatrix_mulVec_eq_iff hR₀]
  have hu_eq : (fun i ↦ (⟨(u i).re, -(-(u i).im)⟩ : ℂ)) = u :=
    funext fun i ↦ Complex.ext rfl (neg_neg (u i).im)
  refine ⟨?_, ?_⟩
  · simpa [hu_eq, fun_zero_complex, sub_mulVec, smul_mulVec] using sub_eq_zero.mpr hu_ker
  · simpa [hu_eq] using hu_dot

private lemma not_isUnit_cmaAdjointMatrix_of_mode_ker {n : Type*} [Fintype n] [DecidableEq n]
    {R₀ X₀ Rρ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) (k : n) (IRe IIm : n → ℝ) (lam delta : ℝ)
    {u : n → ℂ} (hu_ne : u ≠ 0)
    (hu_ker : lossySystemMatrix X₀ Rρ *ᵥ u = (⟨lam, -delta⟩ : ℂ) • (R₀.map Complex.ofReal *ᵥ u))
    (hu_dot : (fun i ↦ (⟨IRe i, IIm i⟩ : ℂ)) ⬝ᵥ (R₀.map Complex.ofReal *ᵥ u) = 0) :
    ¬ IsUnit (cmaAdjointMatrix R₀ X₀ Rρ k IRe IIm lam delta) := by
  let w := packState (fun i ↦ (u i).re) (fun i ↦ -(u i).im) 0 0
  have hw_ne : w ≠ 0 := fun h0 ↦ hu_ne <| funext fun i ↦ Complex.ext
    (by simpa [w] using congrFun h0 (Sum.inl i))
    (neg_eq_zero.mp (by simpa [w] using congrFun h0 (Sum.inr (Sum.inl i))))
  intro hU
  apply isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  exact ⟨w, hw_ne, cmaAdjointMatrix_mulVec_ker_vector hR₀ k IRe IIm lam delta hu_ker hu_dot⟩

private lemma exists_ker_and_dotProduct_eq_zero_of_two_linIndep {n : Type*} [Fintype n]
    {R₀ X₀ Rρ : Matrix n n ℝ} (ξ : ℂ) (r : n → ℂ)
    {v₁ v₂ : n → ℂ} (hlin : LinearIndependent ℂ ![v₁, v₂])
    (hv₁ : lossySystemMatrix X₀ Rρ *ᵥ v₁ = ξ • (R₀.map Complex.ofReal *ᵥ v₁))
    (hv₂ : lossySystemMatrix X₀ Rρ *ᵥ v₂ = ξ • (R₀.map Complex.ofReal *ᵥ v₂)) :
    ∃ u : n → ℂ, u ≠ 0 ∧ lossySystemMatrix X₀ Rρ *ᵥ u = ξ • (R₀.map Complex.ofReal *ᵥ u) ∧
      r ⬝ᵥ u = 0 := by
  let α₁ : ℂ := r ⬝ᵥ v₁
  let α₂ : ℂ := r ⬝ᵥ v₂
  let u : n → ℂ := if α₁ = 0 then v₁ else α₂ • v₁ - α₁ • v₂
  have hlin_comb : ∀ c₁ c₂ : ℂ, c₁ • v₁ + c₂ • v₂ = 0 → c₁ = 0 ∧ c₂ = 0 := fun c₁ c₂ hsum ↦
    let h := Fintype.linearIndependent_iff.mp hlin ![c₁, c₂]
      (by simpa [Fin.sum_univ_two] using hsum)
    ⟨by simpa using h 0, by simpa using h 1⟩
  have hu_ne : u ≠ 0 := by
    by_cases hα : α₁ = 0
    · simp only [u, hα, ↓reduceIte]
      intro h0; exact one_ne_zero (hlin_comb 1 0 (by simp [h0])).1
    · simp only [u, hα, ↓reduceIte]
      intro h0
      exact hα (neg_eq_zero.mp (hlin_comb α₂ (-α₁) (by simpa [sub_eq_add_neg] using h0)).2)
  have hu_ker : lossySystemMatrix X₀ Rρ *ᵥ u = ξ • (R₀.map Complex.ofReal *ᵥ u) := by
    by_cases hα : α₁ = 0
    · simpa [u, hα] using hv₁
    · simp only [u, hα, ↓reduceIte]
      rw [mulVec_sub, mulVec_smul, mulVec_smul, hv₁, hv₂, mulVec_sub, mulVec_smul, mulVec_smul,
        smul_sub, smul_comm α₂, smul_comm α₁]
  have hu_dot : r ⬝ᵥ u = 0 := by
    by_cases hα : α₁ = 0
    · simp [u, hα, α₁]
    · simp only [u, hα, ↓reduceIte, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      change α₂ * α₁ - α₁ * α₂ = 0; ring
  exact ⟨u, hu_ne, hu_ker, hu_dot⟩

/-- Geometric degeneracy: if two `ℂ`-linearly independent currents share the complex characteristic
number `λ - i δ`, then `cmaAdjointMatrix` is singular. -/
theorem not_isUnit_cmaAdjointMatrix_of_two_linIndep {n : Type*} [Fintype n] [DecidableEq n]
    {R₀ X₀ Rρ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) (k : n) (IRe IIm : n → ℝ) (lam delta : ℝ)
    {v₁ v₂ : n → ℂ} (hlin : LinearIndependent ℂ ![v₁, v₂])
    (hv₁ : lossySystemMatrix X₀ Rρ *ᵥ v₁ = (⟨lam, -delta⟩ : ℂ) • (R₀.map Complex.ofReal *ᵥ v₁))
    (hv₂ : lossySystemMatrix X₀ Rρ *ᵥ v₂ = (⟨lam, -delta⟩ : ℂ) • (R₀.map Complex.ofReal *ᵥ v₂)) :
    ¬ IsUnit (cmaAdjointMatrix R₀ X₀ Rρ k IRe IIm lam delta) := by
  let I : n → ℂ := fun i ↦ ⟨IRe i, IIm i⟩
  obtain ⟨u, hu_ne, hu_ker, hu_dot⟩ := exists_ker_and_dotProduct_eq_zero_of_two_linIndep
    (⟨lam, -delta⟩ : ℂ) (I ᵥ* R₀.map Complex.ofReal) hlin hv₁ hv₂
  rw [← dotProduct_mulVec] at hu_dot
  exact not_isUnit_cmaAdjointMatrix_of_mode_ker hR₀ k IRe IIm lam delta hu_ne hu_ker hu_dot

/-- Algebraic / defective degeneracy: if the unconjugated complex-symmetric pairing
`I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I)` vanishes on a lossy CMA mode, then `cmaAdjointMatrix` is
singular. -/
theorem not_isUnit_cmaAdjointMatrix_of_transpose_quad_eq_zero {n : Type*} [Fintype n]
    [DecidableEq n] {R₀ X₀ Rρ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) (k : n) {ξ : ℂ} {I : n → ℂ}
    (hMode : IsLossyCMAMode R₀ X₀ Rρ ξ I) (hQuad : I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I) = 0) :
    ¬ IsUnit (cmaAdjointMatrix R₀ X₀ Rρ k (fun i ↦ (I i).re) (fun i ↦ (I i).im) ξ.re (-ξ.im)) :=
  not_isUnit_cmaAdjointMatrix_of_mode_ker hR₀ k _ _ _ _ hMode.ne_zero
    (by simpa [show (⟨ξ.re, -(-ξ.im)⟩ : ℂ) = ξ from Complex.ext rfl (neg_neg ξ.im)]
      using hMode.mulVec_eq)
    (by simpa [show (fun i ↦ (⟨(I i).re, (I i).im⟩ : ℂ)) = I from rfl] using hQuad)

private lemma cmaAdjointMatrix_sol_ab_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {R₀ X₀ Rρ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm) (hRρ : Rρ.IsSymm)
    (k : n) {ξ : ℂ} {I : n → ℂ} (hMode : IsLossyCMAMode R₀ X₀ Rρ ξ I)
    (hH : hermitianForm R₀ I I ≠ 0) (hIm : (I k).im = 0) (hRe : (I k).re ≠ 0)
    (zRe zIm : n → ℝ) (a b df_lam df_delta : ℝ)
    (hSol : cmaAdjointMatrix R₀ X₀ Rρ k (fun i ↦ (I i).re) (fun i ↦ (I i).im) ξ.re (-ξ.im) *ᵥ
      packState zRe zIm a b = cmaAdjointRHS 0 0 df_lam df_delta) :
    a = 0 ∧ b = 0 := by
  let M := lossySystemMatrix X₀ Rρ - ξ • R₀.map Complex.ofReal
  let conjZ : n → ℂ := fun i ↦ ⟨zRe i, -zIm i⟩
  have hxi : (⟨ξ.re, -(-ξ.im)⟩ : ℂ) = ξ := Complex.ext rfl (neg_neg ξ.im)
  have hconjI : (fun i ↦ (⟨(I i).re, -(I i).im⟩ : ℂ)) = star I :=
    funext fun _ ↦ Complex.ext rfl rfl
  rw [cmaAdjointMatrix_mulVec_eq_iff hR₀] at hSol
  have hM_eq : M *ᵥ conjZ = (-2 * (a : ℂ)) • (R₀.map Complex.ofReal *ᵥ star I) +
      Complex.I • ((b : ℂ) • (Pi.single k 1 : n → ℂ)) := by
    simpa only [M, conjZ, hxi, hconjI, Pi.zero_apply, neg_zero, complex_mk_zero_zero,
      fun_zero_complex, sub_zero] using hSol.1
  have hM_symm : M.IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, transpose_smul, (isSymm_lossySystemMatrix hX₀ hRρ).eq]
    congr 2; ext i j; simp [hR₀.apply j i]
  have hlhs : I ⬝ᵥ (M *ᵥ conjZ) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM_symm.eq, sub_mulVec, smul_mulVec,
      sub_eq_zero.mpr hMode.mulVec_eq, zero_dotProduct]
  have hdot_I_star : I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ star I) = (realHermitianQuad R₀ I : ℂ) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show (R₀.map Complex.ofReal)ᵀ = R₀.map Complex.ofReal
      by ext i j; simp [hR₀.apply j i], dotProduct_comm, ← hermitianForm_def,
      hermitianForm_self_eq_ofReal_realHermitianQuad hR₀ I]
  have hdot_k : I ⬝ᵥ ((b : ℂ) • (Pi.single k 1 : n → ℂ)) = ((b * (I k).re : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Complex.ext (by simp [mul_comm]) (by simp [hIm])
  have hpair := congrArg (fun v : n → ℂ ↦ I ⬝ᵥ v) hM_eq
  rw [hlhs, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    hdot_I_star, hdot_k] at hpair
  have hquad_ne : realHermitianQuad R₀ I ≠ 0 := fun h0 ↦
    hH (by rw [hermitianForm_self_eq_ofReal_realHermitianQuad hR₀ I, h0, Complex.ofReal_zero])
  have hre := congrArg Complex.re hpair
  have him := congrArg Complex.im hpair
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, sub_zero, zero_mul, add_zero, one_mul, zero_add] at hre him
  exact ⟨by
      rcases mul_eq_zero.mp (by linarith : (-2 * a) * realHermitianQuad R₀ I = 0) with h2 | hq
      · linarith
      · exact absurd hq hquad_ne,
    (mul_eq_zero.mp (by linarith : b * (I k).re = 0)).resolve_right hRe⟩

private lemma forall_ker_dotProduct_eq_zero_iff {n : Type*} [Fintype n]
    {R₀ X₀ Rρ : Matrix n n ℝ} {ξ : ℂ} {I : n → ℂ} (hMode : IsLossyCMAMode R₀ X₀ Rρ ξ I) :
    (∀ u : n → ℂ, lossySystemMatrix X₀ Rρ *ᵥ u = ξ • (R₀.map Complex.ofReal *ᵥ u) →
      I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ u) = 0 → u = 0) ↔
      (∀ v, lossySystemMatrix X₀ Rρ *ᵥ v = ξ • (R₀.map Complex.ofReal *ᵥ v) → ∃ c : ℂ, v = c • I) ∧
        I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I) ≠ 0 := by
  let R₀ℂ := R₀.map Complex.ofReal
  constructor
  · intro hall
    have hq : I ⬝ᵥ (R₀ℂ *ᵥ I) ≠ 0 := fun h0 ↦ hMode.ne_zero (hall I hMode.mulVec_eq h0)
    refine ⟨fun v hv ↦ ?_, hq⟩
    let c : ℂ := (I ⬝ᵥ (R₀ℂ *ᵥ v)) / (I ⬝ᵥ (R₀ℂ *ᵥ I))
    have hu_ker : lossySystemMatrix X₀ Rρ *ᵥ (v - c • I) = ξ • (R₀ℂ *ᵥ (v - c • I)) := by
      rw [mulVec_sub, mulVec_smul, hv, hMode.mulVec_eq, mulVec_sub, mulVec_smul, smul_sub,
        smul_comm c ξ]
    have hu_dot : I ⬝ᵥ (R₀ℂ *ᵥ (v - c • I)) = 0 := by
      rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        div_mul_cancel₀ _ hq, sub_self]
    exact ⟨c, sub_eq_zero.mp (hall (v - c • I) hu_ker hu_dot)⟩
  · rintro ⟨h1d, hq⟩ u hu_ker hu_dot
    obtain ⟨c, rfl⟩ := h1d u hu_ker
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul] at hu_dot
    simp [(mul_eq_zero.mp hu_dot).resolve_right hq]

/-- Necessary and sufficient criterion for invertibility of `cmaAdjointMatrix`: for symmetric
`R₀, X₀, Rρ` and a phase-anchored lossy CMA mode `(ξ, I)` with nonzero Hermitian `R₀`-form and
nonzero real anchor `(I k).re ≠ 0`, `cmaAdjointMatrix` is invertible if and only if the complex
generalized eigenspace at `ξ` is one-dimensional and `I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I) ≠ 0`. -/
theorem isUnit_cmaAdjointMatrix_iff {n : Type*} [Fintype n] [DecidableEq n]
    {R₀ X₀ Rρ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm) (hRρ : Rρ.IsSymm)
    (k : n) {ξ : ℂ} {I : n → ℂ} (hMode : IsLossyCMAMode R₀ X₀ Rρ ξ I)
    (hH : hermitianForm R₀ I I ≠ 0) (hIm : (I k).im = 0) (hRe : (I k).re ≠ 0) :
    IsUnit (cmaAdjointMatrix R₀ X₀ Rρ k (fun i ↦ (I i).re) (fun i ↦ (I i).im) ξ.re (-ξ.im)) ↔
      (∀ v, lossySystemMatrix X₀ Rρ *ᵥ v = ξ • (R₀.map Complex.ofReal *ᵥ v) → ∃ c : ℂ, v = c • I) ∧
        I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I) ≠ 0 := by
  let A := cmaAdjointMatrix R₀ X₀ Rρ k (fun i ↦ (I i).re) (fun i ↦ (I i).im) ξ.re (-ξ.im)
  let R₀ℂ := R₀.map Complex.ofReal
  have hxi : (⟨ξ.re, -(-ξ.im)⟩ : ℂ) = ξ := Complex.ext rfl (neg_neg ξ.im)
  have hI_eq : (fun i ↦ (⟨(I i).re, (I i).im⟩ : ℂ)) = I := rfl
  have hker_iff : (∃ w ≠ 0, A *ᵥ w = 0) ↔
      ∃ u : n → ℂ, lossySystemMatrix X₀ Rρ *ᵥ u = ξ • (R₀ℂ *ᵥ u) ∧
        I ⬝ᵥ (R₀ℂ *ᵥ u) = 0 ∧ u ≠ 0 := by
    constructor
    · rintro ⟨w, hw_ne, hAw⟩
      have hAw' : A *ᵥ packState (stateRe w) (stateIm w) (stateLam w) (stateDelta w) =
          cmaAdjointRHS 0 0 0 0 := by simpa [packState_state, cmaAdjointRHS_def] using hAw
      obtain ⟨ha, hb⟩ := cmaAdjointMatrix_sol_ab_eq_zero hR₀ hX₀ hRρ k hMode hH hIm hRe
        (stateRe w) (stateIm w) (stateLam w) (stateDelta w) 0 0 hAw'
      rw [cmaAdjointMatrix_mulVec_eq_iff hR₀] at hAw'
      let u : n → ℂ := fun i ↦ ⟨stateRe w i, -stateIm w i⟩
      refine ⟨u, ?_, ?_, fun hu0 ↦ hw_ne ?_⟩
      · have h1 := hAw'.1
        simp only [ha, hb, hxi, Complex.ofReal_zero, mul_zero, zero_smul, smul_zero, Pi.zero_apply,
          neg_zero, complex_mk_zero_zero, fun_zero_complex, add_zero, sub_zero] at h1
        exact sub_eq_zero.mp (by simpa [u, R₀ℂ, sub_mulVec, smul_mulVec] using h1)
      · have h2 := hAw'.2
        rw [hI_eq] at h2
        exact neg_eq_zero.mp (by simpa [u, R₀ℂ] using h2)
      · rw [← packState_state w, packState_eq_zero_iff]
        exact ⟨funext fun i ↦ by simpa [u] using congrArg Complex.re (congrFun hu0 i),
          funext fun i ↦ neg_eq_zero.mp (by simpa [u] using congrArg Complex.im (congrFun hu0 i)),
          ha, hb⟩
    · rintro ⟨u, hu, hdot, hu_ne⟩
      refine ⟨packState (fun i ↦ (u i).re) (fun i ↦ -(u i).im) 0 0, fun hw0 ↦ hu_ne <|
        funext fun i ↦ Complex.ext (by simpa using congrFun hw0 (Sum.inl i))
          (neg_eq_zero.mp (by simpa using congrFun hw0 (Sum.inr (Sum.inl i)))),
        cmaAdjointMatrix_mulVec_ker_vector hR₀ k _ _ _ _ (by simpa [hxi] using hu)
          (by simpa [hI_eq, R₀ℂ] using hdot)⟩
  have hker : IsUnit A ↔ ∀ u : n → ℂ,
      lossySystemMatrix X₀ Rρ *ᵥ u = ξ • (R₀ℂ *ᵥ u) → I ⬝ᵥ (R₀ℂ *ᵥ u) = 0 → u = 0 := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← not_iff_not, not_not,
      ← Matrix.exists_mulVec_eq_zero_iff, hker_iff]
    push Not; simp
  exact hker.trans (forall_ker_dotProduct_eq_zero_iff hMode)

end SingularityCriterion

/-! ### 2. Reduced `(N + 1) × (N + 1)` Complex Adjoint Matrices and Singularity -/

section ComplexReduction

/-- Unconjugated `(N + 1) × (N + 1)` complex bordered matrix on `n ⊕ Unit` with blocks
`[[X₀ - i R_ρ - ξ R₀, -R₀ I], [-Iᴴ R₀, 0]]`. -/
noncomputable def printedReducedAdjointMatrix {n : Type*} [Fintype n]
    (R₀ X₀ Rρ : Matrix n n ℝ) (ξ : ℂ) (I : n → ℂ) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl i, Sum.inl j => (lossySystemMatrix X₀ Rρ - ξ • R₀.map Complex.ofReal) i j
    | Sum.inl i, Sum.inr () => -(R₀.map Complex.ofReal *ᵥ I) i
    | Sum.inr (), Sum.inl j => -(star I ᵥ* R₀.map Complex.ofReal) j
    | Sum.inr (), Sum.inr () => 0

theorem printedReducedAdjointMatrix_def {n : Type*} [Fintype n]
    (R₀ X₀ Rρ : Matrix n n ℝ) (ξ : ℂ) (I : n → ℂ) :
    printedReducedAdjointMatrix R₀ X₀ Rρ ξ I =
      Matrix.of fun r c ↦
        match r, c with
        | Sum.inl i, Sum.inl j => (lossySystemMatrix X₀ Rρ - ξ • R₀.map Complex.ofReal) i j
        | Sum.inl i, Sum.inr () => -(R₀.map Complex.ofReal *ᵥ I) i
        | Sum.inr (), Sum.inl j => -(star I ᵥ* R₀.map Complex.ofReal) j
        | Sum.inr (), Sum.inr () => 0 := by rfl

/-- Exact conjugated `(N + 1) × (N + 1)` complex bordered adjoint matrix on `n ⊕ Unit` with blocks
`[[X₀ - i R_ρ - ξ R₀, -R₀ (star I)], [-Iᵀ R₀, 0]]` governing `(star z, 2 a)`. -/
noncomputable def reducedAdjointMatrix {n : Type*} [Fintype n]
    (R₀ X₀ Rρ : Matrix n n ℝ) (ξ : ℂ) (I : n → ℂ) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl i, Sum.inl j => (lossySystemMatrix X₀ Rρ - ξ • R₀.map Complex.ofReal) i j
    | Sum.inl i, Sum.inr () => -(R₀.map Complex.ofReal *ᵥ star I) i
    | Sum.inr (), Sum.inl j => -(I ᵥ* R₀.map Complex.ofReal) j
    | Sum.inr (), Sum.inr () => 0

theorem reducedAdjointMatrix_def {n : Type*} [Fintype n]
    (R₀ X₀ Rρ : Matrix n n ℝ) (ξ : ℂ) (I : n → ℂ) :
    reducedAdjointMatrix R₀ X₀ Rρ ξ I =
      Matrix.of fun r c ↦
        match r, c with
        | Sum.inl i, Sum.inl j => (lossySystemMatrix X₀ Rρ - ξ • R₀.map Complex.ofReal) i j
        | Sum.inl i, Sum.inr () => -(R₀.map Complex.ofReal *ᵥ star I) i
        | Sum.inr (), Sum.inl j => -(I ᵥ* R₀.map Complex.ofReal) j
        | Sum.inr (), Sum.inr () => 0 := by rfl

/-- Action of `printedReducedAdjointMatrix` on a block vector `Sum.elim z (fun _ ↦ α)`. -/
theorem printedReducedAdjointMatrix_mulVec {n : Type*} [Fintype n]
    (R₀ X₀ Rρ : Matrix n n ℝ) (ξ : ℂ) (I z : n → ℂ) (α : ℂ) :
    printedReducedAdjointMatrix R₀ X₀ Rρ ξ I *ᵥ Sum.elim z (fun _ ↦ α) =
      Sum.elim ((lossySystemMatrix X₀ Rρ - ξ • R₀.map Complex.ofReal) *ᵥ z -
          α • (R₀.map Complex.ofReal *ᵥ I))
        (fun _ ↦ -((star I ᵥ* R₀.map Complex.ofReal) ⬝ᵥ z)) := by
  ext idx
  rcases idx with i | ⟨⟩
  · simp [printedReducedAdjointMatrix_def, mulVec, dotProduct, Fintype.sum_sum_type,
      sub_eq_add_neg, mul_comm α]
  · simp [printedReducedAdjointMatrix_def, mulVec, dotProduct, Fintype.sum_sum_type,
      Finset.sum_neg_distrib]

/-- Action of `reducedAdjointMatrix` on a block vector `Sum.elim u (fun _ ↦ α)`. -/
theorem reducedAdjointMatrix_mulVec {n : Type*} [Fintype n]
    (R₀ X₀ Rρ : Matrix n n ℝ) (ξ : ℂ) (I u : n → ℂ) (α : ℂ) :
    reducedAdjointMatrix R₀ X₀ Rρ ξ I *ᵥ Sum.elim u (fun _ ↦ α) =
      Sum.elim ((lossySystemMatrix X₀ Rρ - ξ • R₀.map Complex.ofReal) *ᵥ u -
          α • (R₀.map Complex.ofReal *ᵥ star I))
        (fun _ ↦ -((I ᵥ* R₀.map Complex.ofReal) ⬝ᵥ u)) := by
  ext idx
  rcases idx with i | ⟨⟩
  · simp [reducedAdjointMatrix_def, mulVec, dotProduct, Fintype.sum_sum_type,
      sub_eq_add_neg, mul_comm α]
  · simp [reducedAdjointMatrix_def, mulVec, dotProduct, Fintype.sum_sum_type,
      Finset.sum_neg_distrib]

/-- For real currents `Complex.ofReal ∘ IRe`, `reducedAdjointMatrix` coincides identically with
`printedReducedAdjointMatrix`. -/
theorem reducedAdjointMatrix_eq_printedReducedAdjointMatrix_of_real {n : Type*} [Fintype n]
    (R₀ X₀ Rρ : Matrix n n ℝ) (ξ : ℂ) (IRe : n → ℝ) :
    reducedAdjointMatrix R₀ X₀ Rρ ξ (Complex.ofReal ∘ IRe) =
      printedReducedAdjointMatrix R₀ X₀ Rρ ξ (Complex.ofReal ∘ IRe) := by
  have hstar : star (Complex.ofReal ∘ IRe) = Complex.ofReal ∘ IRe :=
    funext fun i ↦ Complex.conj_ofReal (IRe i)
  ext r c
  rcases r with i | ⟨⟩ <;> rcases c with j | ⟨⟩ <;>
    simp [reducedAdjointMatrix_def, printedReducedAdjointMatrix_def, hstar]

/-- Eigenvalue crossing makes `printedReducedAdjointMatrix` singular: if two `ℂ`-linearly
independent vectors share the eigenvalue `ξ`, then `printedReducedAdjointMatrix` is not a unit. -/
theorem not_isUnit_printedReducedAdjointMatrix_of_two_linIndep {n : Type*} [Fintype n]
    [DecidableEq n] (R₀ X₀ Rρ : Matrix n n ℝ) (ξ : ℂ) (I : n → ℂ)
    {v₁ v₂ : n → ℂ} (hlin : LinearIndependent ℂ ![v₁, v₂])
    (hv₁ : lossySystemMatrix X₀ Rρ *ᵥ v₁ = ξ • (R₀.map Complex.ofReal *ᵥ v₁))
    (hv₂ : lossySystemMatrix X₀ Rρ *ᵥ v₂ = ξ • (R₀.map Complex.ofReal *ᵥ v₂)) :
    ¬ IsUnit (printedReducedAdjointMatrix R₀ X₀ Rρ ξ I) := by
  obtain ⟨u, hu_ne, hu_ker, hu_dot⟩ := exists_ker_and_dotProduct_eq_zero_of_two_linIndep
    ξ (star I ᵥ* R₀.map Complex.ofReal) hlin hv₁ hv₂
  intro hU
  apply isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨Sum.elim u (fun _ ↦ 0), fun h0 ↦ hu_ne (funext fun i ↦ congrFun h0 (Sum.inl i)), ?_⟩
  rw [printedReducedAdjointMatrix_mulVec, zero_smul, sub_zero, sub_mulVec, smul_mulVec,
    sub_eq_zero.mpr hu_ker, hu_dot, neg_zero]
  ext idx; rcases idx with i | ⟨⟩ <;> rfl

/-- Eigenvalue crossing makes `reducedAdjointMatrix` singular: if two `ℂ`-linearly independent
vectors share the eigenvalue `ξ`, then `reducedAdjointMatrix` is not a unit. -/
theorem not_isUnit_reducedAdjointMatrix_of_two_linIndep {n : Type*} [Fintype n] [DecidableEq n]
    (R₀ X₀ Rρ : Matrix n n ℝ) (ξ : ℂ) (I : n → ℂ)
    {v₁ v₂ : n → ℂ} (hlin : LinearIndependent ℂ ![v₁, v₂])
    (hv₁ : lossySystemMatrix X₀ Rρ *ᵥ v₁ = ξ • (R₀.map Complex.ofReal *ᵥ v₁))
    (hv₂ : lossySystemMatrix X₀ Rρ *ᵥ v₂ = ξ • (R₀.map Complex.ofReal *ᵥ v₂)) :
    ¬ IsUnit (reducedAdjointMatrix R₀ X₀ Rρ ξ I) := by
  obtain ⟨u, hu_ne, hu_ker, hu_dot⟩ := exists_ker_and_dotProduct_eq_zero_of_two_linIndep
    ξ (I ᵥ* R₀.map Complex.ofReal) hlin hv₁ hv₂
  intro hU
  apply isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨Sum.elim u (fun _ ↦ 0), fun h0 ↦ hu_ne (funext fun i ↦ congrFun h0 (Sum.inl i)), ?_⟩
  rw [reducedAdjointMatrix_mulVec, zero_smul, sub_zero, sub_mulVec, smul_mulVec,
    sub_eq_zero.mpr hu_ker, hu_dot, neg_zero]
  ext idx; rcases idx with i | ⟨⟩ <;> rfl

/-- Necessary and sufficient criterion for invertibility of `reducedAdjointMatrix` on a lossy CMA
mode with `hermitianForm R₀ I I ≠ 0`: one-dimensional complex generalized eigenspace and
`I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I) ≠ 0`. -/
theorem isUnit_reducedAdjointMatrix_iff {n : Type*} [Fintype n] [DecidableEq n]
    {R₀ X₀ Rρ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm) (hRρ : Rρ.IsSymm)
    {ξ : ℂ} {I : n → ℂ} (hMode : IsLossyCMAMode R₀ X₀ Rρ ξ I) (hH : hermitianForm R₀ I I ≠ 0) :
    IsUnit (reducedAdjointMatrix R₀ X₀ Rρ ξ I) ↔
      (∀ v, lossySystemMatrix X₀ Rρ *ᵥ v = ξ • (R₀.map Complex.ofReal *ᵥ v) → ∃ c : ℂ, v = c • I) ∧
        I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I) ≠ 0 := by
  let B := reducedAdjointMatrix R₀ X₀ Rρ ξ I
  let R₀ℂ := R₀.map Complex.ofReal
  let M := lossySystemMatrix X₀ Rρ - ξ • R₀ℂ
  have hR₀ℂ_symm : R₀ℂᵀ = R₀ℂ := by ext i j; simp [R₀ℂ, hR₀.apply j i]
  have hM_symm : M.IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, transpose_smul, (isSymm_lossySystemMatrix hX₀ hRρ).eq,
      hR₀ℂ_symm]
  have hH_star : I ⬝ᵥ (R₀ℂ *ᵥ star I) = hermitianForm R₀ I I := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hR₀ℂ_symm, dotProduct_comm, ← hermitianForm_def]
  have hker_iff : (∃ y ≠ 0, B *ᵥ y = 0) ↔
      ∃ u : n → ℂ, lossySystemMatrix X₀ Rρ *ᵥ u = ξ • (R₀ℂ *ᵥ u) ∧
        I ⬝ᵥ (R₀ℂ *ᵥ u) = 0 ∧ u ≠ 0 := by
    constructor
    · rintro ⟨y, hy_ne, hBy⟩
      let u : n → ℂ := fun i ↦ y (Sum.inl i)
      let α : ℂ := y (Sum.inr ())
      have hy_eq : Sum.elim u (fun _ ↦ α) = y := by ext idx; rcases idx with i | ⟨⟩ <;> rfl
      rw [← hy_eq, reducedAdjointMatrix_mulVec] at hBy
      have h1 : M *ᵥ u - α • (R₀ℂ *ᵥ star I) = 0 := funext fun i ↦ congrFun hBy (Sum.inl i)
      have h2 : -((I ᵥ* R₀ℂ) ⬝ᵥ u) = 0 := congrFun hBy (Sum.inr ())
      have hpair : I ⬝ᵥ (M *ᵥ u - α • (R₀ℂ *ᵥ star I)) = 0 := by rw [h1, dotProduct_zero]
      rw [dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose, hM_symm.eq,
        sub_mulVec, smul_mulVec, sub_eq_zero.mpr hMode.mulVec_eq, zero_dotProduct, zero_sub,
        dotProduct_smul, smul_eq_mul, hH_star, neg_eq_zero] at hpair
      have hα : α = 0 := (mul_eq_zero.mp hpair).resolve_right hH
      rw [hα, zero_smul, sub_zero, sub_mulVec, smul_mulVec, sub_eq_zero] at h1
      refine ⟨u, h1, ?_, fun hu0 ↦ hy_ne ?_⟩
      · rw [dotProduct_mulVec]; exact neg_eq_zero.mp h2
      · rw [← hy_eq, hu0, hα]; ext idx; rcases idx with i | ⟨⟩ <;> rfl
    · rintro ⟨u, hu, hdot, hu_ne⟩
      refine ⟨Sum.elim u (fun _ ↦ 0), fun h0 ↦ hu_ne (funext fun i ↦ congrFun h0 (Sum.inl i)), ?_⟩
      rw [reducedAdjointMatrix_mulVec, zero_smul, sub_zero, sub_mulVec, smul_mulVec,
        sub_eq_zero.mpr hu, ← dotProduct_mulVec, hdot, neg_zero]
      ext idx; rcases idx with i | ⟨⟩ <;> rfl
  have hker : IsUnit B ↔ ∀ u : n → ℂ,
      lossySystemMatrix X₀ Rρ *ᵥ u = ξ • (R₀ℂ *ᵥ u) → I ⬝ᵥ (R₀ℂ *ᵥ u) = 0 → u = 0 := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← not_iff_not, not_not,
      ← Matrix.exists_mulVec_eq_zero_iff, hker_iff]
    push Not; simp
  exact hker.trans (forall_ker_dotProduct_eq_zero_iff hMode)

/-- When `∇_{I_Re} f = 0` and `∇_{I_Im} f = 0` for a normalized phase-anchored mode with
`(I k).re ≠ 0`, both scalar Lagrange multipliers `a` and `b` in the `(2N + 2) × (2N + 2)` adjoint
system vanish identically. -/
theorem a_eq_zero_and_b_eq_zero_of_grad_I_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {R₀ X₀ Rρ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm) (hRρ : Rρ.IsSymm)
    (k : n) {ξ : ℂ} {I : n → ℂ} (hMode : IsLossyCMAMode R₀ X₀ Rρ ξ I)
    (hNorm : IsNormalizedCMAMode R₀ I) (hIm : (I k).im = 0) (hRe : (I k).re ≠ 0)
    (zRe zIm : n → ℝ) (a b df_lam df_delta : ℝ)
    (hSol : cmaAdjointMatrix R₀ X₀ Rρ k (fun i ↦ (I i).re) (fun i ↦ (I i).im) ξ.re (-ξ.im) *ᵥ
      packState zRe zIm a b = cmaAdjointRHS 0 0 df_lam df_delta) :
    a = 0 ∧ b = 0 :=
  cmaAdjointMatrix_sol_ab_eq_zero hR₀ hX₀ hRρ k hMode
    (by rw [isNormalizedCMAMode_iff.mp hNorm]; exact one_ne_zero)
    hIm hRe zRe zIm a b df_lam df_delta hSol

/-- Exact complex `(N + 1) × (N + 1)` reduction of the `(2N + 2) × (2N + 2)` adjoint system when
`∇_{I_Re} f = 0` and `∇_{I_Im} f = 0`: `conjZ = zRe - i zIm` solves `reducedAdjointMatrix` with
zero scalar multiplier (`M *ᵥ conjZ = 0` and `-Iᵀ R₀ conjZ = -(∂f/∂λ + i ∂f/∂δ)`), equivalently
`Mᴴ *ᵥ z = 0` and `-Iᴴ R₀ z = -(∂f/∂λ - i ∂f/∂δ)` for `z = zRe + i zIm`. -/
theorem cmaAdjointMatrix_sol_complex_transpose_reduction {n : Type*} [Fintype n] [DecidableEq n]
    {R₀ X₀ Rρ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm) (hRρ : Rρ.IsSymm)
    (k : n) {ξ : ℂ} {I : n → ℂ} (hMode : IsLossyCMAMode R₀ X₀ Rρ ξ I)
    (hNorm : IsNormalizedCMAMode R₀ I) (hIm : (I k).im = 0) (hRe : (I k).re ≠ 0)
    (zRe zIm : n → ℝ) (a b df_lam df_delta : ℝ)
    (hSol : cmaAdjointMatrix R₀ X₀ Rρ k (fun i ↦ (I i).re) (fun i ↦ (I i).im) ξ.re (-ξ.im) *ᵥ
      packState zRe zIm a b = cmaAdjointRHS 0 0 df_lam df_delta) :
    let M := lossySystemMatrix X₀ Rρ - ξ • R₀.map Complex.ofReal
    let z : n → ℂ := fun i ↦ ⟨zRe i, zIm i⟩
    let conjZ : n → ℂ := fun i ↦ ⟨zRe i, -zIm i⟩
    reducedAdjointMatrix R₀ X₀ Rρ ξ I *ᵥ Sum.elim conjZ (fun _ ↦ 0) =
        Sum.elim (0 : n → ℂ) (fun _ ↦ -((df_lam : ℂ) + Complex.I * (df_delta : ℂ))) ∧
      M *ᵥ conjZ = 0 ∧
      -(I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ conjZ)) =
        -((df_lam : ℂ) + Complex.I * (df_delta : ℂ)) ∧
      Mᴴ *ᵥ z = 0 ∧
      -hermitianForm R₀ I z = -(df_lam : ℂ) + Complex.I * (df_delta : ℂ) := by
  intro M z conjZ
  obtain ⟨ha, hb⟩ := a_eq_zero_and_b_eq_zero_of_grad_I_eq_zero hR₀ hX₀ hRρ k hMode hNorm hIm hRe
    zRe zIm a b df_lam df_delta hSol
  rw [cmaAdjointMatrix_mulVec_eq_iff hR₀] at hSol
  have hxi : (⟨ξ.re, -(-ξ.im)⟩ : ℂ) = ξ := Complex.ext rfl (neg_neg ξ.im)
  have hI_eq : (fun i ↦ (⟨(I i).re, (I i).im⟩ : ℂ)) = I := rfl
  have hM_conj : M *ᵥ conjZ = 0 := by
    have h1 := hSol.1
    simpa only [M, conjZ, ha, hb, hxi, Complex.ofReal_zero, mul_zero, zero_smul, smul_zero,
      Pi.zero_apply, neg_zero, complex_mk_zero_zero, fun_zero_complex, add_zero, sub_zero] using h1
  have hdot_conj : -(I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ conjZ)) =
      -((df_lam : ℂ) + Complex.I * (df_delta : ℂ)) := by
    have h2 := hSol.2
    rw [hI_eq] at h2
    convert h2 using 2
    exact Complex.ext (by simp) (by simp)
  have hMat : reducedAdjointMatrix R₀ X₀ Rρ ξ I *ᵥ Sum.elim conjZ (fun _ ↦ 0) =
      Sum.elim (0 : n → ℂ) (fun _ ↦ -((df_lam : ℂ) + Complex.I * (df_delta : ℂ))) := by
    rw [reducedAdjointMatrix_mulVec, zero_smul, sub_zero, hM_conj, ← dotProduct_mulVec, hdot_conj]
  have hM_symm : M.IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, transpose_smul, (isSymm_lossySystemMatrix hX₀ hRρ).eq]
    congr 2; ext i j; simp [hR₀.apply j i]
  have hM_herm : Mᴴ *ᵥ z = 0 := by
    ext i
    rw [Pi.zero_apply]
    have hstar : star ((M *ᵥ conjZ) i) = 0 := by rw [congrFun hM_conj i, Pi.zero_apply, star_zero]
    rw [← hstar]
    simp only [mulVec, dotProduct, conjTranspose_apply, hM_symm.apply, star_sum, star_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show star (conjZ j) = z j from Complex.ext (by simp [z, conjZ]) (by simp [z, conjZ])]
    ring
  have hH_z : -hermitianForm R₀ I z = -(df_lam : ℂ) + Complex.I * (df_delta : ℂ) := by
    have hstar_dot : star (I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ conjZ)) = hermitianForm R₀ I z := by
      simp only [hermitianForm_def, dotProduct, mulVec, map_apply, star_sum, star_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hconj : star (conjZ j) = z j := Complex.ext (by simp [z, conjZ]) (by simp [z, conjZ])
      have hR : star ((R₀ i j : ℂ)) = (R₀ i j : ℂ) := Complex.conj_ofReal _
      rw [Pi.star_apply, hR, hconj]; ring
    have hdot_pos : I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ conjZ) =
        (df_lam : ℂ) + Complex.I * (df_delta : ℂ) := neg_inj.mp hdot_conj
    rw [← hstar_dot, hdot_pos]; exact Complex.ext (by simp) (by simp)
  exact ⟨hMat, hM_conj, hdot_conj, hM_herm, hH_z⟩

/-- In the lossless real limit (`R_ρ = 0`, `I_Im = 0`, `δ = 0`, `∂f/∂δ = 0`), the unconjugated
`printedReducedAdjointMatrix` system holds verbatim on `z = zRe + i zIm` with scalar multiplier
`0`. -/
theorem cmaAdjointMatrix_sol_real_reduction {n : Type*} [Fintype n] [DecidableEq n]
    {R₀ X₀ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm)
    (k : n) {lam : ℝ} {IRe : n → ℝ} (hMode : IsLosslessCMAMode R₀ X₀ lam IRe)
    (hNorm : IsNormalizedCMAMode R₀ (Complex.ofReal ∘ IRe)) (hRe : IRe k ≠ 0)
    (zRe zIm : n → ℝ) (a b df_lam : ℝ)
    (hSol : cmaAdjointMatrix R₀ X₀ 0 k IRe 0 lam 0 *ᵥ packState zRe zIm a b =
      cmaAdjointRHS 0 0 df_lam 0) :
    let Iℂ : n → ℂ := Complex.ofReal ∘ IRe
    let z : n → ℂ := fun i ↦ ⟨zRe i, zIm i⟩
    printedReducedAdjointMatrix R₀ X₀ 0 (lam : ℂ) Iℂ *ᵥ Sum.elim z (fun _ ↦ 0) =
      Sum.elim (0 : n → ℂ) (fun _ ↦ -(df_lam : ℂ)) := by
  intro Iℂ z
  have hI_re : (fun i ↦ (Iℂ i).re) = IRe := rfl
  have hI_im : (fun i ↦ (Iℂ i).im) = 0 := rfl
  have hSol' : cmaAdjointMatrix R₀ X₀ 0 k (fun i ↦ (Iℂ i).re) (fun i ↦ (Iℂ i).im)
      (lam : ℂ).re (-(lam : ℂ).im) *ᵥ packState zRe zIm a b =
      cmaAdjointRHS 0 0 df_lam 0 := by simpa [hI_re, hI_im] using hSol
  have hred := cmaAdjointMatrix_sol_complex_transpose_reduction hR₀ hX₀ isSymm_zero k
    hMode.isLossyCMAMode hNorm (by simp) hRe zRe zIm a b df_lam 0 hSol'
  let M := lossySystemMatrix X₀ 0 - (lam : ℂ) • R₀.map Complex.ofReal
  have hM_herm : Mᴴ = M := by
    ext i j; simp [M, conjTranspose_apply, hX₀.apply j i, hR₀.apply j i]
  rw [printedReducedAdjointMatrix_mulVec, zero_smul, sub_zero]
  have hMz : M *ᵥ z = 0 := by rw [← hM_herm]; exact hred.2.2.2.1
  have hdot : -((star Iℂ ᵥ* R₀.map Complex.ofReal) ⬝ᵥ z) = -(df_lam : ℂ) := by
    rw [← dotProduct_mulVec, ← hermitianForm_def]
    simpa using hred.2.2.2.2
  rw [hMz, hdot]

/-! ### 3. Material-Interpolated `2 × 2` Witnesses -/

private def twoByTwoX₀ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 5 else if i = 1 ∧ j = 1 then -5 else 0

private def twoByTwoRρ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 4 else 3

private def twoByTwoΨ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![1, Matrix.of fun _ _ ↦ 1]

private lemma isSymm_twoByTwoX₀ : twoByTwoX₀.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [twoByTwoX₀]

private lemma posDef_twoByTwoRρ : twoByTwoRρ.PosDef := by
  have hsymm : twoByTwoRρ.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [twoByTwoRρ]
  refine PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; apply hx; ext i; fin_cases i <;> simp [h]
  have hexp : star x ⬝ᵥ (twoByTwoRρ *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 + 3 * (x 0 + x 1) ^ 2 := by
    simp only [Fin.sum_univ_two, Fin.isValue, dotProduct, mulVec, Pi.star_apply, star_trivial,
      twoByTwoRρ, of_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
    ring
  rw [hexp]
  rcases hne with h0 | h1 <;>
    [have := sq_pos_of_ne_zero h0; have := sq_pos_of_ne_zero h1] <;> positivity

private lemma posSemidef_and_isSymm_twoByTwoΨ (j : Fin 2) :
    (twoByTwoΨ j).PosSemidef ∧ (twoByTwoΨ j).IsSymm := by
  have hR₀_symm : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm :=
    isHermitian_iff_isSymm.mp (PosDef.one (n := Fin 2) (R := ℝ)).isHermitian
  have hΨ₁_psd : (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)).PosSemidef := by
    have hsymm : (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)).IsHermitian := by ext a b; simp
    refine PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v ↦ ?_
    have hexp : star v ⬝ᵥ ((Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) *ᵥ v) = (v 0 + v 1) ^ 2 := by
      simp only [Fin.sum_univ_two, Fin.isValue, dotProduct, mulVec, Pi.star_apply, star_trivial,
        of_apply]
      ring
    rw [hexp]; positivity
  fin_cases j
  · exact ⟨PosDef.one.posSemidef, hR₀_symm⟩
  · exact ⟨hΨ₁_psd, isHermitian_iff_isSymm.mp hΨ₁_psd.isHermitian⟩

private lemma materialMatrix_twoByTwoΨ_eq :
    materialMatrix 3 1 twoByTwoΨ ![1, 0] = twoByTwoRρ := by
  ext i j
  simp only [materialMatrix_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, twoByTwoΨ, surfaceResistivity_one (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (0 : ℝ) ≤ 1), surfaceResistivity_zero, twoByTwoRρ, of_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma twoByTwo_mode_and_unit :
    let R₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ξ : ℂ := 4 - 4 * Complex.I
    let I : Fin 2 → ℂ := fun i ↦ if i = 0 then ⟨3 / Real.sqrt 10, 0⟩ else ⟨0, -1 / Real.sqrt 10⟩
    IsLossyCMAMode R₀ twoByTwoX₀ twoByTwoRρ ξ I ∧ IsNormalizedCMAMode R₀ I ∧
      IsPhaseAnchoredMode 0 I ∧ IsMaxNormIndex 0 I ∧
      (∀ v, lossySystemMatrix twoByTwoX₀ twoByTwoRρ *ᵥ v = ξ • (R₀.map Complex.ofReal *ᵥ v) →
        ∃ c : ℂ, v = c • I) ∧
      I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I) ≠ 0 ∧
      IsUnit (cmaAdjointMatrix R₀ twoByTwoX₀ twoByTwoRρ 0
        (fun i ↦ (I i).re) (fun i ↦ (I i).im) ξ.re (-ξ.im)) := by
  intro R₀ ξ I
  have hs_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hR₀_symm : R₀.IsSymm :=
    isHermitian_iff_isSymm.mp (PosDef.one (n := Fin 2) (R := ℝ)).isHermitian
  have hRρ_symm : twoByTwoRρ.IsSymm := isHermitian_iff_isSymm.mp posDef_twoByTwoRρ.isHermitian
  have hI_ne : I ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re (congrFun h0 0)
    simp only [I, ↓reduceIte, Pi.zero_apply, Complex.zero_re] at hre
    linarith [div_pos (by norm_num : (0 : ℝ) < 3) hs_pos]
  have hMode : IsLossyCMAMode R₀ twoByTwoX₀ twoByTwoRρ ξ I := by
    rw [isLossyCMAMode_iff]; refine ⟨hI_ne, ?_⟩; ext i
    fin_cases i <;> apply Complex.ext <;>
      simp [lossySystemMatrix_apply, mulVec, dotProduct, Fin.sum_univ_two, twoByTwoX₀, twoByTwoRρ,
        R₀, ξ, I] <;> ring
  have hNorm : IsNormalizedCMAMode R₀ I := by
    rw [isNormalizedCMAMode_iff, hermitianForm_def]
    apply Complex.ext
    · simp [dotProduct, mulVec, Fin.sum_univ_two, R₀, I]; field_simp; linarith [hs2]
    · simp [dotProduct, mulVec, Fin.sum_univ_two, R₀, I]
  have hMax : IsMaxNormIndex 0 I := by
    rw [isMaxNormIndex_iff]
    intro j
    have hsq0 : ‖I 0‖ ^ 2 = (9 : ℝ) / 10 := by
      rw [← Complex.normSq_eq_norm_sq]; simp [I, Complex.normSq_mk]; field_simp; rw [hs2]; norm_num
    have hsq1 : ‖I 1‖ ^ 2 = (1 : ℝ) / 10 := by
      rw [← Complex.normSq_eq_norm_sq]; simp [I, Complex.normSq_mk]; field_simp; rw [hs2]
    fin_cases j
    · exact le_rfl
    · change ‖I 1‖ ≤ ‖I 0‖
      nlinarith [norm_nonneg (I 0), norm_nonneg (I 1), sq_nonneg (‖I 0‖ - ‖I 1‖)]
  have hquad : I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I) ≠ 0 := by
    have hval : I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I) = ((4 / 5 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [dotProduct, mulVec, Fin.sum_univ_two, R₀, I]; field_simp; linarith [hs2]
      · simp [dotProduct, mulVec, Fin.sum_univ_two, R₀, I]
    rw [hval]; norm_num
  have h1d : ∀ v, lossySystemMatrix twoByTwoX₀ twoByTwoRρ *ᵥ v =
      ξ • (R₀.map Complex.ofReal *ᵥ v) → ∃ c : ℂ, v = c • I := by
    intro v hv
    have hv0_re : (v 0).re = -3 * (v 1).im := by
      have hre := congrArg Complex.re (congrFun hv 0)
      simp [mulVec, dotProduct, Fin.sum_univ_two, lossySystemMatrix_apply, twoByTwoX₀,
        twoByTwoRρ, R₀, ξ] at hre
      linarith
    have hv0_im : (v 0).im = 3 * (v 1).re := by
      have him := congrArg Complex.im (congrFun hv 0)
      simp [mulVec, dotProduct, Fin.sum_univ_two, lossySystemMatrix_apply, twoByTwoX₀,
        twoByTwoRρ, R₀, ξ] at him
      linarith
    have hv0_rel : v 0 = 3 * Complex.I * v 1 := by
      apply Complex.ext <;> simp [hv0_re, hv0_im]
    refine ⟨Complex.I * (Real.sqrt 10 : ℂ) * v 1, ?_⟩
    ext i; fin_cases i
    · change v 0 = (Complex.I * (Real.sqrt 10 : ℂ) * v 1) * I 0
      rw [hv0_rel]
      apply Complex.ext <;> simp [I] <;> field_simp
    · change v 1 = (Complex.I * (Real.sqrt 10 : ℂ) * v 1) * I 1
      apply Complex.ext <;> simp [I] <;> field_simp
  have hUnit : IsUnit (cmaAdjointMatrix R₀ twoByTwoX₀ twoByTwoRρ 0
      (fun i ↦ (I i).re) (fun i ↦ (I i).im) ξ.re (-ξ.im)) := by
    refine (isUnit_cmaAdjointMatrix_iff hR₀_symm isSymm_twoByTwoX₀ hRρ_symm 0 hMode ?_
      (by simp [I]) (by simp [I])).mpr ⟨h1d, hquad⟩
    rw [isNormalizedCMAMode_iff.mp hNorm]; exact one_ne_zero
  exact ⟨hMode, hNorm, by simp [isPhaseAnchoredMode_iff, I], hMax, h1d, hquad, hUnit⟩

/-- Material-interpolated `2 × 2` positive-definite witness with symmetric positive-semidefinite
element matrices `Ψ j`, `0 < Rmet < Rvac`, and feasible design `ρ ∈ [0, 1]^2` admitting two
distinct lossy CMA modes whose Hermitian `R₀`-pairing is nonzero. -/
theorem exists_materialMatrix_lossyCMAMode_hermitianForm_ne_zero :
    ∃ (R₀ X₀ : Matrix (Fin 2) (Fin 2) ℝ) (Rvac Rmet : ℝ)
      (Ψ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (ρ : Fin 2 → ℝ)
      (ξ₁ ξ₂ : ℂ) (I₁ I₂ : Fin 2 → ℂ),
      R₀.PosDef ∧ X₀.IsSymm ∧ 0 < Rmet ∧ Rmet < Rvac ∧
        (∀ j, (Ψ j).PosSemidef ∧ (Ψ j).IsSymm) ∧ (∀ j, ρ j ∈ Set.Icc 0 1) ∧
        (materialMatrix Rvac Rmet Ψ ρ).PosDef ∧
        IsLossyCMAMode R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ) ξ₁ I₁ ∧
        IsLossyCMAMode R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ) ξ₂ I₂ ∧
        ξ₁ ≠ ξ₂ ∧ hermitianForm R₀ I₁ I₂ ≠ 0 := by
  let R₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let ξ₁ : ℂ := 4 - 4 * Complex.I
  let ξ₂ : ℂ := -4 - 4 * Complex.I
  let I₁ : Fin 2 → ℂ := fun i ↦ if i = 0 then 3 else -Complex.I
  let I₂ : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else -3 * Complex.I
  refine ⟨R₀, twoByTwoX₀, 3, 1, twoByTwoΨ, ![1, 0], ξ₁, ξ₂, I₁, I₂, PosDef.one,
    isSymm_twoByTwoX₀, by norm_num, by norm_num, posSemidef_and_isSymm_twoByTwoΨ,
    fun j ↦ by fin_cases j <;> simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [materialMatrix_twoByTwoΨ_eq]; exact posDef_twoByTwoRρ
  · rw [materialMatrix_twoByTwoΨ_eq, isLossyCMAMode_iff]
    refine ⟨fun h0 ↦ by have h00 := congrFun h0 0; norm_num [I₁] at h00, ?_⟩
    ext i; fin_cases i <;> (apply Complex.ext <;>
      norm_num [lossySystemMatrix_apply, mulVec, dotProduct, Fin.sum_univ_two, twoByTwoX₀,
        twoByTwoRρ, R₀, ξ₁, I₁])
  · rw [materialMatrix_twoByTwoΨ_eq, isLossyCMAMode_iff]
    refine ⟨fun h0 ↦ by have h00 := congrFun h0 0; norm_num [I₂] at h00, ?_⟩
    ext i; fin_cases i <;> (apply Complex.ext <;>
      norm_num [lossySystemMatrix_apply, mulVec, dotProduct, Fin.sum_univ_two, twoByTwoX₀,
        twoByTwoRρ, R₀, ξ₂, I₂])
  · intro hEq; have hre := congrArg Complex.re hEq; norm_num [ξ₁, ξ₂] at hre
  · have hval : hermitianForm R₀ I₁ I₂ = 6 := by
      apply Complex.ext <;>
        norm_num [hermitianForm_def, dotProduct, mulVec, Fin.sum_univ_two, R₀, I₁, I₂]
    rw [hval]; norm_num

/-- Material-interpolated `2 × 2` positive-definite witness demonstrating that the unconjugated
`printedReducedAdjointMatrix` system differs from the true `(2N + 2) × (2N + 2)` adjoint solution
for `∂f/∂λ = 1, ∂f/∂δ = 0`: `z = zRe + i zIm` does not satisfy `printedReducedAdjointMatrix` for
any complex scalar multiplier `a'`, and any `(z', a')` solving `printedReducedAdjointMatrix` yields
zero bilinear sensitivity `0` on `Ψ 1`, whereas the true adjoint solution yields `-3 / 4 ≠ 0`. -/
theorem exists_eq31_complex_reduction_discrepancy :
    ∃ (R₀ X₀ : Matrix (Fin 2) (Fin 2) ℝ) (Rvac Rmet : ℝ)
      (Ψ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (ρ : Fin 2 → ℝ)
      (ξ : ℂ) (I : Fin 2 → ℂ) (zRe zIm : Fin 2 → ℝ),
      R₀.PosDef ∧ X₀.IsSymm ∧ 0 < Rmet ∧ Rmet < Rvac ∧
        (∀ j, (Ψ j).PosSemidef ∧ (Ψ j).IsSymm) ∧ (∀ j, ρ j ∈ Set.Icc 0 1) ∧
        (materialMatrix Rvac Rmet Ψ ρ).PosDef ∧
        IsLossyCMAMode R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ) ξ I ∧
        IsNormalizedCMAMode R₀ I ∧ IsPhaseAnchoredMode 0 I ∧ IsMaxNormIndex 0 I ∧
        IsUnit (cmaAdjointMatrix R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ) 0
          (fun i ↦ (I i).re) (fun i ↦ (I i).im) ξ.re (-ξ.im)) ∧
        cmaAdjointMatrix R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ) 0
          (fun i ↦ (I i).re) (fun i ↦ (I i).im) ξ.re (-ξ.im) *ᵥ packState zRe zIm 0 0 =
          cmaAdjointRHS 0 0 1 0 ∧
        (let Rρ := materialMatrix Rvac Rmet Ψ ρ
         let z : Fin 2 → ℂ := fun i ↦ ⟨zRe i, zIm i⟩
         (∀ a' : ℂ, printedReducedAdjointMatrix R₀ X₀ Rρ ξ I *ᵥ Sum.elim z (fun _ ↦ a') ≠
           Sum.elim (0 : Fin 2 → ℂ) (fun _ ↦ -1)) ∧
         (∀ (z' : Fin 2 → ℂ) (a' : ℂ),
           printedReducedAdjointMatrix R₀ X₀ Rρ ξ I *ᵥ Sum.elim z' (fun _ ↦ a') =
             Sum.elim (0 : Fin 2 → ℂ) (fun _ ↦ -1) →
           (star z' ⬝ᵥ ((Ψ 1).map Complex.ofReal *ᵥ I)).im = 0) ∧
         (star z ⬝ᵥ ((Ψ 1).map Complex.ofReal *ᵥ I)).im = -(3 : ℝ) / 4 ∧
         (0 : ℝ) ≠ -(3 : ℝ) / 4) := by
  let R₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let ξ : ℂ := 4 - 4 * Complex.I
  let I : Fin 2 → ℂ := fun i ↦ if i = 0 then ⟨3 / Real.sqrt 10, 0⟩ else ⟨0, -1 / Real.sqrt 10⟩
  let zRe : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 * Real.sqrt 10 / 8 else 0
  let zIm : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else Real.sqrt 10 / 8
  have hs2 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  obtain ⟨hMode, hNorm, hIm, hMax, h1d, hquad, hUnit⟩ := twoByTwo_mode_and_unit
  have hR₀_symm : R₀.IsSymm :=
    isHermitian_iff_isSymm.mp (PosDef.one (n := Fin 2) (R := ℝ)).isHermitian
  have hRρ_symm : twoByTwoRρ.IsSymm := isHermitian_iff_isSymm.mp posDef_twoByTwoRρ.isHermitian
  have hSol : cmaAdjointMatrix R₀ twoByTwoX₀ twoByTwoRρ 0 (fun i ↦ (I i).re) (fun i ↦ (I i).im)
      ξ.re (-ξ.im) *ᵥ packState zRe zIm 0 0 = cmaAdjointRHS 0 0 1 0 := by
    rw [cmaAdjointMatrix_mulVec_eq_iff hR₀_symm]
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i <;> (apply Complex.ext <;>
        simp [lossySystemMatrix_apply, mulVec, dotProduct, Fin.sum_univ_two, twoByTwoX₀,
          twoByTwoRρ, R₀, ξ, zRe, zIm]; ring)
    · apply Complex.ext
      · simp [dotProduct, mulVec, Fin.sum_univ_two, R₀, I, zRe, zIm]; field_simp; linarith [hs2]
      · simp [dotProduct, mulVec, Fin.sum_univ_two, R₀, I, zRe, zIm]
  refine ⟨R₀, twoByTwoX₀, 3, 1, twoByTwoΨ, ![1, 0], ξ, I, zRe, zIm, PosDef.one,
    isSymm_twoByTwoX₀, by norm_num, by norm_num, posSemidef_and_isSymm_twoByTwoΨ,
    fun j ↦ by fin_cases j <;> simp,
    by rw [materialMatrix_twoByTwoΨ_eq]; exact posDef_twoByTwoRρ,
    by rwa [materialMatrix_twoByTwoΨ_eq], hNorm, hIm, hMax,
    by rwa [materialMatrix_twoByTwoΨ_eq], by rwa [materialMatrix_twoByTwoΨ_eq], ?_⟩
  dsimp only
  rw [materialMatrix_twoByTwoΨ_eq]
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · intro a' hEq
    rw [printedReducedAdjointMatrix_mulVec] at hEq
    have ha : (lossySystemMatrix twoByTwoX₀ twoByTwoRρ - ξ • R₀.map Complex.ofReal) *ᵥ
        (fun i ↦ (⟨zRe i, zIm i⟩ : ℂ)) = a' • (R₀.map Complex.ofReal *ᵥ I) :=
      sub_eq_zero.mp (funext fun i ↦ congrFun hEq (Sum.inl i))
    have hs_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : 3 * Real.sqrt 10 / 4 = a'.re * (3 / Real.sqrt 10) := by
      have hre0 := congrArg Complex.re (congrFun ha 0)
      simp [mulVec, dotProduct, Fin.sum_univ_two, lossySystemMatrix_apply, twoByTwoX₀,
        twoByTwoRρ, R₀, ξ, I, zRe, zIm] at hre0
      linarith
    have h2 : -9 * Real.sqrt 10 / 4 = a'.re * (-1 / Real.sqrt 10) := by
      have him1 := congrArg Complex.im (congrFun ha 1)
      simp [mulVec, dotProduct, Fin.sum_univ_two, lossySystemMatrix_apply, twoByTwoX₀,
        twoByTwoRρ, R₀, ξ, I, zRe, zIm] at him1
      linarith
    have ha1_eq : a'.re = 5 / 2 := by field_simp at h1; linarith [hs2]
    have ha2_eq : a'.re = 45 / 2 := by field_simp at h2; linarith [hs2]
    linarith
  · intro z' a' hEq
    rw [printedReducedAdjointMatrix_mulVec] at hEq
    have hM_eq : (lossySystemMatrix twoByTwoX₀ twoByTwoRρ - ξ • R₀.map Complex.ofReal) *ᵥ z' -
        a' • (R₀.map Complex.ofReal *ᵥ I) = 0 := funext fun i ↦ congrFun hEq (Sum.inl i)
    have hdot_eq : -((star I ᵥ* R₀.map Complex.ofReal) ⬝ᵥ z') = -1 := congrFun hEq (Sum.inr ())
    have hM_symm :
        (lossySystemMatrix twoByTwoX₀ twoByTwoRρ - ξ • R₀.map Complex.ofReal).IsSymm := by
      rw [Matrix.IsSymm, transpose_sub, transpose_smul,
        (isSymm_lossySystemMatrix isSymm_twoByTwoX₀ hRρ_symm).eq]
      congr 2; ext i j; simp [hR₀_symm.apply j i]
    have hpair : I ⬝ᵥ (a' • (R₀.map Complex.ofReal *ᵥ I)) = 0 := by
      have hsub := congrArg (fun v : Fin 2 → ℂ ↦ I ⬝ᵥ v) hM_eq
      rw [dotProduct_sub, dotProduct_zero, sub_eq_zero] at hsub
      rw [← hsub, dotProduct_mulVec, ← mulVec_transpose, hM_symm.eq,
        sub_mulVec, smul_mulVec, hMode.mulVec_eq, sub_self, zero_dotProduct]
    rw [dotProduct_smul, smul_eq_mul] at hpair
    have ha' : a' = 0 := (mul_eq_zero.mp hpair).resolve_right hquad
    rw [ha', zero_smul, sub_zero, sub_mulVec, smul_mulVec, sub_eq_zero] at hM_eq
    obtain ⟨c', rfl⟩ := h1d z' hM_eq
    have hc' : c' = 1 := by
      have h1 : -((star I ᵥ* R₀.map Complex.ofReal) ⬝ᵥ (c' • I)) = -c' := by
        rw [← dotProduct_mulVec, mulVec_smul, dotProduct_smul, smul_eq_mul, ← hermitianForm_def,
          isNormalizedCMAMode_iff.mp hNorm, mul_one]
      rw [h1] at hdot_eq; exact neg_inj.mp hdot_eq
    rw [hc', one_smul, ← hermitianForm_def]
    exact hermitianForm_self_im_eq_zero (posSemidef_and_isSymm_twoByTwoΨ 1).2 I
  · simp [twoByTwoΨ, dotProduct, mulVec, Fin.sum_univ_two, I, zRe, zIm]
    field_simp; linarith [hs2]

end ComplexReduction

/-! ### 4. Objective RHS Instantiations and Full `2 × 2` Sensitivity Witness -/

section ObjectiveInstantiations

/-- State-packed single-mode resonance objective `λ ^ 2 + ν * δ ^ 2`. -/
noncomputable def resonanceObjectiveState {n t : Type*} (ν : ℝ)
    (x : (n ⊕ n ⊕ Fin 2) → ℝ) (_ : t → ℝ) : ℝ :=
  resonanceObjective ν (stateLam x) (stateDelta x)

theorem resonanceObjectiveState_def {n t : Type*} (ν : ℝ)
    (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) :
    resonanceObjectiveState ν x ρ = resonanceObjective ν (stateLam x) (stateDelta x) := by rfl

/-- Joint differentiability of `resonanceObjectiveState ν` with respect to `(x, ρ)`. -/
theorem differentiableAt_resonanceObjectiveState {n t : Type*} [Finite n] [Finite t]
    (ν : ℝ) (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) :
    DifferentiableAt ℝ (Function.uncurry (resonanceObjectiveState ν (n := n) (t := t))) (x, ρ) := by
  cases nonempty_fintype n
  cases nonempty_fintype t
  have heq : Function.uncurry (resonanceObjectiveState ν (n := n) (t := t)) =
      fun p ↦ stateLam p.1 * stateLam p.1 + ν * (stateDelta p.1 * stateDelta p.1) := by
    ext p; simp [Function.uncurry, resonanceObjectiveState_def, resonanceObjective_def, sq]
  rw [heq]
  have hL : DifferentiableAt ℝ (fun p : ((n ⊕ n ⊕ Fin 2) → ℝ) × (t → ℝ) ↦ stateLam p.1) (x, ρ) := by
    simp only [stateLam_def]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inr (Sum.inr 0))).comp
      (ContinuousLinearMap.fst ℝ ((n ⊕ n ⊕ Fin 2) → ℝ) (t → ℝ))).differentiableAt
  have hD :
      DifferentiableAt ℝ (fun p : ((n ⊕ n ⊕ Fin 2) → ℝ) × (t → ℝ) ↦ stateDelta p.1) (x, ρ) := by
    simp only [stateDelta_def]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inr (Sum.inr 1))).comp
      (ContinuousLinearMap.fst ℝ ((n ⊕ n ⊕ Fin 2) → ℝ) (t → ℝ))).differentiableAt
  exact (hL.fun_mul hL).fun_add ((hD.fun_mul hD).const_mul ν)

/-- State partial gradient `(0, 0, 2 λ, 2 ν δ)` of `resonanceObjectiveState ν`. -/
@[simp] theorem partialGradX_resonanceObjectiveState {n t : Type*} [Finite n] [DecidableEq n]
    (ν : ℝ) (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) :
    AdjointSensitivity.partialGradX (resonanceObjectiveState ν) x ρ =
      packState 0 0 (2 * stateLam x) (2 * ν * stateDelta x) := by
  cases nonempty_fintype n
  let pL : ((n ⊕ n ⊕ Fin 2) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inr (Sum.inr 0))
  let pD : ((n ⊕ n ⊕ Fin 2) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inr (Sum.inr 1))
  have hd : HasFDerivAt (fun x' ↦ resonanceObjectiveState ν x' ρ)
      ((2 * stateLam x) • pL + (2 * ν * stateDelta x) • pD) x := by
    have heq : (fun x' ↦ resonanceObjectiveState ν x' ρ) =
        fun x' ↦ pL x' * pL x' + ν * (pD x' * pD x') := by
      ext x'; simp [resonanceObjectiveState_def, resonanceObjective_def, stateLam_def,
        stateDelta_def, sq, pL, pD]
    rw [heq]
    refine ((pL.hasFDerivAt.fun_mul pL.hasFDerivAt).fun_add
      ((pD.hasFDerivAt.fun_mul pD.hasFDerivAt).const_mul ν)).congr_fderiv ?_
    ext v; simp [pL, pD, stateLam_def, stateDelta_def]; ring
  ext idx
  rw [AdjointSensitivity.partialGradX_apply, hd.fderiv]
  rcases idx with i | i | m <;>
    [simp [pL, pD]; simp [pL, pD]; fin_cases m <;> simp [pL, pD]]

/-- Design partial gradient `0` of `resonanceObjectiveState ν`. -/
@[simp] theorem partialGradU_resonanceObjectiveState {n t : Type*} [DecidableEq t]
    (ν : ℝ) (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) :
    AdjointSensitivity.partialGradU (resonanceObjectiveState ν) x ρ = 0 := by
  ext j; simp [AdjointSensitivity.partialGradU_apply, resonanceObjectiveState_def]

/-- Smooth implicit-branch coordinate gradient formula for `resonanceObjectiveState ν` around any
nonsingular lossy CMA mode. -/
theorem coordGrad_resonanceObjectiveState_of_chart {t n : Type*} [Fintype t] [Fintype n]
    [DecidableEq t] [DecidableEq n] {R₀ X₀ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm)
    {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet) (Ψ : t → Matrix n n ℝ)
    (hΨ : ∀ j, (Ψ j).IsSymm) (k : n) (ν : ℝ) {x₀ : (n ⊕ n ⊕ Fin 2) → ℝ} {ρ₀ : t → ℝ}
    (hρ₀ : ∀ i, ρ₀ i < 2) (hx₀ : cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x₀ ρ₀ = 0)
    (hA : IsUnit (cmaAdjointMatrix R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ₀) k
      (stateRe x₀) (stateIm x₀) (stateLam x₀) (stateDelta x₀))) :
    ∃ (chart : AdjointSensitivity.ImplicitStateChart (cmaStateResidual R₀ X₀ Rvac Rmet Ψ k) ∞)
      (w : (n ⊕ n ⊕ Fin 2) → ℝ),
      ρ₀ ∈ chart.domain ∧ chart.stateMap ρ₀ = x₀ ∧
      cmaAdjointMatrix R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ₀) k
        (stateRe x₀) (stateIm x₀) (stateLam x₀) (stateDelta x₀) *ᵥ w =
        cmaAdjointRHS 0 0 (2 * stateLam x₀) (2 * ν * stateDelta x₀) ∧
      ∀ j, AdjointSensitivity.coordGrad
        (fun ρ' ↦ resonanceObjectiveState ν (chart.stateMap ρ') ρ') ρ₀ j =
        surfaceResistivityDeriv Rvac Rmet (ρ₀ j) *
          (stateRe w ⬝ᵥ (Ψ j *ᵥ stateIm x₀) - stateIm w ⬝ᵥ (Ψ j *ᵥ stateRe x₀)) := by
  obtain ⟨chart, w, hdom, hself, hAdj, hgrad⟩ :=
    exists_cmaImplicitStateChart_and_coordGrad hR₀ hX₀ hvac hmet Ψ hΨ k
      (resonanceObjectiveState ν) hρ₀ hx₀ hA (differentiableAt_resonanceObjectiveState ν x₀ ρ₀)
  refine ⟨chart, w, hdom, hself, by simpa [partialGradX_resonanceObjectiveState] using hAdj,
    fun j ↦ ?_⟩
  rw [hgrad j, partialGradU_resonanceObjectiveState, Pi.zero_apply, zero_add]

/-- State-packed unit-power modal Q-factor objective
`(I_Reᵀ X₀' I_Re + I_Imᵀ X₀' I_Im) / 2`. -/
noncomputable def modalQObjectiveState {n t : Type*} [Fintype n] (X₀' : Matrix n n ℝ)
    (x : (n ⊕ n ⊕ Fin 2) → ℝ) (_ : t → ℝ) : ℝ :=
  (stateRe x ⬝ᵥ (X₀' *ᵥ stateRe x) + stateIm x ⬝ᵥ (X₀' *ᵥ stateIm x)) / 2

theorem modalQObjectiveState_def {n t : Type*} [Fintype n] (X₀' : Matrix n n ℝ)
    (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) :
    modalQObjectiveState X₀' x ρ =
      (stateRe x ⬝ᵥ (X₀' *ᵥ stateRe x) + stateIm x ⬝ᵥ (X₀' *ᵥ stateIm x)) / 2 := by rfl

/-- On any unit-power normalized state `IsNormalizedCMAMode R₀ (stateComplex x)`,
`modalQObjectiveState X₀' x ρ` equals the full Rayleigh quotient
`modalQFactor R₀ X₀' (stateComplex x)`. -/
theorem modalQObjectiveState_eq_modalQFactor_of_unit_power {n t : Type*} [Fintype n]
    (R₀ : Matrix n n ℝ) (X₀' : Matrix n n ℝ) {x : (n ⊕ n ⊕ Fin 2) → ℝ} (ρ : t → ℝ)
    (hNorm : IsNormalizedCMAMode R₀ (stateComplex x)) :
    modalQObjectiveState X₀' x ρ = modalQFactor R₀ X₀' (stateComplex x) := by
  have hP : (star (stateComplex x) ⬝ᵥ (R₀.map Complex.ofReal *ᵥ stateComplex x)).re = 1 := by
    rw [← hermitianForm_def, isNormalizedCMAMode_iff.mp hNorm, Complex.one_re]
  have hre : (fun i ↦ (stateComplex x i).re) = stateRe x := by ext i; simp
  have him : (fun i ↦ (stateComplex x i).im) = stateIm x := by ext i; simp
  rw [modalQFactor_of_unit_power X₀' hP, hre, him, modalQObjectiveState_def]

/-- Joint differentiability of `modalQObjectiveState X₀'` with respect to `(x, ρ)`. -/
theorem differentiableAt_modalQObjectiveState {n t : Type*} [Fintype n] [Finite t]
    (X₀' : Matrix n n ℝ) (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) :
    DifferentiableAt ℝ (Function.uncurry (modalQObjectiveState X₀' (t := t))) (x, ρ) := by
  cases nonempty_fintype t
  have hRe (i : n) : DifferentiableAt ℝ (fun p : _ × (t → ℝ) ↦ stateRe p.1 i) (x, ρ) := by
    simp only [stateRe_def]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inl i)).comp
      (ContinuousLinearMap.fst ℝ ((n ⊕ n ⊕ Fin 2) → ℝ) (t → ℝ))).differentiableAt
  have hIm (i : n) : DifferentiableAt ℝ (fun p : _ × (t → ℝ) ↦ stateIm p.1 i) (x, ρ) := by
    simp only [stateIm_def]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inr (Sum.inl i))).comp
      (ContinuousLinearMap.fst ℝ ((n ⊕ n ⊕ Fin 2) → ℝ) (t → ℝ))).differentiableAt
  have heq : Function.uncurry (modalQObjectiveState X₀' (t := t)) =
      fun p ↦ (2⁻¹ : ℝ) * ((∑ i : n, stateRe p.1 i * ∑ j : n, X₀' i j * stateRe p.1 j) +
        (∑ i : n, stateIm p.1 i * ∑ j : n, X₀' i j * stateIm p.1 j)) := by
    ext p; simp [Function.uncurry, modalQObjectiveState_def, dotProduct, mulVec]; ring
  rw [heq]
  exact (((DifferentiableAt.fun_sum fun i _ ↦ (hRe i).fun_mul
    (DifferentiableAt.fun_sum fun j _ ↦ (hRe j).const_mul (X₀' i j))).fun_add
    (DifferentiableAt.fun_sum fun i _ ↦ (hIm i).fun_mul
      (DifferentiableAt.fun_sum fun j _ ↦ (hIm j).const_mul (X₀' i j))))).const_mul (2⁻¹ : ℝ)

private lemma hasFDerivAt_modalQObjectiveState {n t : Type*} [Fintype n]
    {X₀' : Matrix n n ℝ} (hX₀' : X₀'.IsSymm) (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) :
    let pRe (i : n) : ((n ⊕ n ⊕ Fin 2) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inl i)
    let pIm (i : n) : ((n ⊕ n ⊕ Fin 2) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inr (Sum.inl i))
    HasFDerivAt (fun x' ↦ modalQObjectiveState X₀' x' ρ)
      ((∑ i : n, (X₀' *ᵥ stateRe x) i • pRe i) + ∑ i : n, (X₀' *ᵥ stateIm x) i • pIm i) x := by
  intro pRe pIm
  have hquad (p : n → ((n ⊕ n ⊕ Fin 2) → ℝ) →L[ℝ] ℝ) :
      HasFDerivAt (fun x' ↦ ∑ i : n, p i x' * ∑ j : n, X₀' i j * p j x')
        ((2 : ℝ) • ∑ i : n, (X₀' *ᵥ fun j ↦ p j x) i • p i) x := by
    have hinner (i : n) :
        HasFDerivAt (fun x' ↦ ∑ j : n, X₀' i j * p j x')
          (∑ j : n, X₀' i j • p j) x :=
      HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        ((p j).hasFDerivAt (x := x)).const_mul (X₀' i j)
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((p i).hasFDerivAt (x := x)).fun_mul (hinner i)
    refine hsum.congr_fderiv ?_
    ext v
    simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, mulVec, dotProduct]
    have hswap : (∑ i : n, p i x * ∑ j : n, X₀' i j * p j v) =
        ∑ i : n, (∑ j : n, X₀' i j * p j x) * p i v := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hX₀'.apply j i]; ring
    rw [Finset.sum_add_distrib, hswap]; ring
  have heq : (fun x' ↦ modalQObjectiveState X₀' x' ρ) =
      fun x' ↦ ((∑ i : n, pRe i x' * ∑ j : n, X₀' i j * pRe j x') +
        ∑ i : n, pIm i x' * ∑ j : n, X₀' i j * pIm j x') * 2⁻¹ := by
    ext x'; simp [modalQObjectiveState_def, dotProduct, mulVec, div_eq_mul_inv, pRe, pIm,
      stateRe_def, stateIm_def]
  rw [heq]
  refine (((hquad pRe).fun_add (hquad pIm)).mul_const 2⁻¹).congr_fderiv ?_
  ext v; simp [pRe, pIm, stateRe_def, stateIm_def]

/-- State partial gradient `(X₀' I_Re, X₀' I_Im, 0, 0)` of `modalQObjectiveState X₀'` for
symmetric stored-energy matrix `X₀'`. -/
@[simp] theorem partialGradX_modalQObjectiveState {n t : Type*} [Fintype n] [DecidableEq n]
    {X₀' : Matrix n n ℝ} (hX₀' : X₀'.IsSymm) (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) :
    AdjointSensitivity.partialGradX (modalQObjectiveState X₀') x ρ =
      packState (X₀' *ᵥ stateRe x) (X₀' *ᵥ stateIm x) 0 0 := by
  have hQ := hasFDerivAt_modalQObjectiveState hX₀' x ρ
  ext idx
  rw [AdjointSensitivity.partialGradX_apply, hQ.fderiv]
  rcases idx with i | i | m <;>
    [simp [Pi.single_apply, eq_comm];
      simp [Pi.single_apply, eq_comm];
      fin_cases m <;> simp]

/-- Design partial gradient `0` of `modalQObjectiveState X₀'`. -/
@[simp] theorem partialGradU_modalQObjectiveState {n t : Type*} [Fintype n] [DecidableEq t]
    (X₀' : Matrix n n ℝ) (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) :
    AdjointSensitivity.partialGradU (modalQObjectiveState X₀') x ρ = 0 := by
  ext j; simp [AdjointSensitivity.partialGradU_apply, modalQObjectiveState_def]

/-- Smooth implicit-branch coordinate gradient formula for both `modalQObjectiveState` and the full
Rayleigh quotient `modalQFactor R₀ X₀'` around any nonsingular lossy CMA mode. -/
theorem coordGrad_modalQObjectiveState_of_chart {t n : Type*} [Fintype t] [Fintype n]
    [DecidableEq t] [DecidableEq n] {R₀ X₀ X₀' : Matrix n n ℝ}
    (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm) (hX₀' : X₀'.IsSymm)
    {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet) (Ψ : t → Matrix n n ℝ)
    (hΨ : ∀ j, (Ψ j).IsSymm) (k : n) {x₀ : (n ⊕ n ⊕ Fin 2) → ℝ} {ρ₀ : t → ℝ}
    (hρ₀ : ∀ i, ρ₀ i < 2) (hx₀ : cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x₀ ρ₀ = 0)
    (hA : IsUnit (cmaAdjointMatrix R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ₀) k
      (stateRe x₀) (stateIm x₀) (stateLam x₀) (stateDelta x₀))) :
    ∃ (chart : AdjointSensitivity.ImplicitStateChart (cmaStateResidual R₀ X₀ Rvac Rmet Ψ k) ∞)
      (w : (n ⊕ n ⊕ Fin 2) → ℝ),
      ρ₀ ∈ chart.domain ∧ chart.stateMap ρ₀ = x₀ ∧
      cmaAdjointMatrix R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ₀) k
        (stateRe x₀) (stateIm x₀) (stateLam x₀) (stateDelta x₀) *ᵥ w =
        cmaAdjointRHS (X₀' *ᵥ stateRe x₀) (X₀' *ᵥ stateIm x₀) 0 0 ∧
      (∀ j, AdjointSensitivity.coordGrad
        (fun ρ' ↦ modalQObjectiveState X₀' (chart.stateMap ρ') ρ') ρ₀ j =
        surfaceResistivityDeriv Rvac Rmet (ρ₀ j) *
          (stateRe w ⬝ᵥ (Ψ j *ᵥ stateIm x₀) - stateIm w ⬝ᵥ (Ψ j *ᵥ stateRe x₀))) ∧
      (∀ j, AdjointSensitivity.coordGrad
        (fun ρ' ↦ modalQFactor R₀ X₀' (stateComplex (chart.stateMap ρ'))) ρ₀ j =
        surfaceResistivityDeriv Rvac Rmet (ρ₀ j) *
          (stateRe w ⬝ᵥ (Ψ j *ᵥ stateIm x₀) - stateIm w ⬝ᵥ (Ψ j *ᵥ stateRe x₀))) := by
  obtain ⟨chart, w, hdom, hself, hAdj, hgrad⟩ :=
    exists_cmaImplicitStateChart_and_coordGrad hR₀ hX₀ hvac hmet Ψ hΨ k
      (modalQObjectiveState X₀') hρ₀ hx₀ hA (differentiableAt_modalQObjectiveState X₀' x₀ ρ₀)
  have hev : (fun ρ' ↦ modalQFactor R₀ X₀' (stateComplex (chart.stateMap ρ'))) =ᶠ[𝓝 ρ₀]
      fun ρ' ↦ modalQObjectiveState X₀' (chart.stateMap ρ') ρ' := by
    filter_upwards [chart.isOpen_domain.mem_nhds hdom] with ρ' hρ'
    have hfeas := (cmaStateResidual_eq_zero_iff hR₀ Rvac Rmet Ψ k (chart.stateMap ρ') ρ').mp
      (chart.eq_zero ρ' hρ')
    exact (modalQObjectiveState_eq_modalQFactor_of_unit_power R₀ X₀' ρ' hfeas.2.1).symm
  have hg (j : t) : AdjointSensitivity.coordGrad
      (fun ρ' ↦ modalQObjectiveState X₀' (chart.stateMap ρ') ρ') ρ₀ j =
      surfaceResistivityDeriv Rvac Rmet (ρ₀ j) *
        (stateRe w ⬝ᵥ (Ψ j *ᵥ stateIm x₀) - stateIm w ⬝ᵥ (Ψ j *ᵥ stateRe x₀)) := by
    rw [hgrad j, partialGradU_modalQObjectiveState, Pi.zero_apply, zero_add]
  refine ⟨chart, w, hdom, hself, by simpa [partialGradX_modalQObjectiveState hX₀'] using hAdj,
    hg, fun j ↦ ?_⟩
  rw [AdjointSensitivity.coordGrad_congr hev, hg j]

/-- State-packed combined modal Q-factor and resonance-penalty objective
`Q₁ + γ (λ₁² + ν δ₁²)` coupling both modal current `I` and complex characteristic number `ξ`. -/
noncomputable def penalizedModalQObjectiveState {n t : Type*} [Fintype n]
    (X₀' : Matrix n n ℝ) (γ ν : ℝ) (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) : ℝ :=
  modalQObjectiveState X₀' x ρ + γ * resonanceObjectiveState ν x ρ

theorem penalizedModalQObjectiveState_def {n t : Type*} [Fintype n]
    (X₀' : Matrix n n ℝ) (γ ν : ℝ) (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) :
    penalizedModalQObjectiveState X₀' γ ν x ρ =
      modalQObjectiveState X₀' x ρ + γ * resonanceObjectiveState ν x ρ := by rfl

/-- On any unit-power normalized state `IsNormalizedCMAMode R₀ (stateComplex x)`,
`penalizedModalQObjectiveState X₀' γ ν x ρ` agrees with `modalQObjective R₀ X₀' γ ν (stateXi x)
(stateComplex x)`. -/
theorem penalizedModalQObjectiveState_eq_modalQObjective_of_unit_power {n t : Type*} [Fintype n]
    (R₀ X₀' : Matrix n n ℝ) (γ ν : ℝ) {x : (n ⊕ n ⊕ Fin 2) → ℝ} (ρ : t → ℝ)
    (hNorm : IsNormalizedCMAMode R₀ (stateComplex x)) :
    penalizedModalQObjectiveState X₀' γ ν x ρ =
      modalQObjective R₀ X₀' γ ν (stateXi x) (stateComplex x) := by
  rw [penalizedModalQObjectiveState_def,
    modalQObjectiveState_eq_modalQFactor_of_unit_power R₀ X₀' ρ hNorm,
    resonanceObjectiveState_def, modalQObjective_def]
  simp [stateXi_def]

/-- Joint differentiability of `penalizedModalQObjectiveState X₀' γ ν` with respect to `(x, ρ)`. -/
theorem differentiableAt_penalizedModalQObjectiveState {n t : Type*} [Fintype n] [Finite t]
    (X₀' : Matrix n n ℝ) (γ ν : ℝ) (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) :
    DifferentiableAt ℝ
      (Function.uncurry (penalizedModalQObjectiveState X₀' γ ν (t := t))) (x, ρ) := by
  cases nonempty_fintype t
  have heq : Function.uncurry (penalizedModalQObjectiveState X₀' γ ν (t := t)) =
      fun p ↦ Function.uncurry (modalQObjectiveState X₀' (t := t)) p +
        γ * Function.uncurry (resonanceObjectiveState ν (n := n) (t := t)) p := rfl
  rw [heq]
  exact (differentiableAt_modalQObjectiveState X₀' x ρ).fun_add
    ((differentiableAt_resonanceObjectiveState ν x ρ).const_mul γ)

/-- State partial gradient `(X₀' I_Re, X₀' I_Im, 2 γ λ, 2 γ ν δ)` of
`penalizedModalQObjectiveState X₀' γ ν`, exhibiting simultaneous nonzero current and eigenvalue
blocks requiring the full `(2N + 2) × (2N + 2)` adjoint system. -/
@[simp] theorem partialGradX_penalizedModalQObjectiveState {n t : Type*} [Fintype n]
    [DecidableEq n] {X₀' : Matrix n n ℝ} (hX₀' : X₀'.IsSymm) (γ ν : ℝ)
    (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) :
    AdjointSensitivity.partialGradX (penalizedModalQObjectiveState X₀' γ ν) x ρ =
      packState (X₀' *ᵥ stateRe x) (X₀' *ᵥ stateIm x)
        (2 * γ * stateLam x) (2 * γ * ν * stateDelta x) := by
  let pL : ((n ⊕ n ⊕ Fin 2) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inr (Sum.inr 0))
  let pD : ((n ⊕ n ⊕ Fin 2) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inr (Sum.inr 1))
  have hQ := hasFDerivAt_modalQObjectiveState hX₀' x ρ
  have hR : HasFDerivAt (fun x' ↦ resonanceObjectiveState ν x' ρ)
      ((2 * stateLam x) • pL + (2 * ν * stateDelta x) • pD) x := by
    have heq : (fun x' ↦ resonanceObjectiveState ν x' ρ) =
        fun x' ↦ pL x' * pL x' + ν * (pD x' * pD x') := by
      ext x'; simp [resonanceObjectiveState_def, resonanceObjective_def, stateLam_def,
        stateDelta_def, sq, pL, pD]
    rw [heq]
    refine ((pL.hasFDerivAt.fun_mul pL.hasFDerivAt).fun_add
      ((pD.hasFDerivAt.fun_mul pD.hasFDerivAt).const_mul ν)).congr_fderiv ?_
    ext v; simp [pL, pD, stateLam_def, stateDelta_def]; ring
  have hQR := hQ.fun_add (hR.const_mul γ)
  ext idx
  rw [AdjointSensitivity.partialGradX_apply]
  have heq_fn : (fun x' ↦ penalizedModalQObjectiveState X₀' γ ν x' ρ) =
      fun x' ↦ modalQObjectiveState X₀' x' ρ + γ * resonanceObjectiveState ν x' ρ := rfl
  rw [heq_fn, hQR.fderiv]
  rcases idx with i | i | m <;>
    [simp [pL, pD, Pi.single_apply, eq_comm];
      simp [pL, pD, Pi.single_apply, eq_comm];
      fin_cases m <;> (simp [pL, pD]; ring)]

/-- Design partial gradient `0` of `penalizedModalQObjectiveState X₀' γ ν`. -/
@[simp] theorem partialGradU_penalizedModalQObjectiveState {n t : Type*} [Fintype n]
    [DecidableEq t] (X₀' : Matrix n n ℝ) (γ ν : ℝ)
    (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) :
    AdjointSensitivity.partialGradU (penalizedModalQObjectiveState X₀' γ ν) x ρ = 0 := by
  ext j; simp [AdjointSensitivity.partialGradU_apply, penalizedModalQObjectiveState_def,
    modalQObjectiveState_def, resonanceObjectiveState_def]

/-- Smooth implicit-branch coordinate gradient formula for the penalized modal Q-factor objective
`Q₁ + γ (λ₁² + ν δ₁²)` (and for `modalQObjective` along the normalized CMA branch) via the full
`(2N + 2) × (2N + 2)` adjoint system. -/
theorem coordGrad_penalizedModalQObjectiveState_of_chart {t n : Type*} [Fintype t] [Fintype n]
    [DecidableEq t] [DecidableEq n] {R₀ X₀ X₀' : Matrix n n ℝ}
    (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm) (hX₀' : X₀'.IsSymm)
    {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet) (Ψ : t → Matrix n n ℝ)
    (hΨ : ∀ j, (Ψ j).IsSymm) (k : n) (γ ν : ℝ) {x₀ : (n ⊕ n ⊕ Fin 2) → ℝ} {ρ₀ : t → ℝ}
    (hρ₀ : ∀ i, ρ₀ i < 2) (hx₀ : cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x₀ ρ₀ = 0)
    (hA : IsUnit (cmaAdjointMatrix R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ₀) k
      (stateRe x₀) (stateIm x₀) (stateLam x₀) (stateDelta x₀))) :
    ∃ (chart : AdjointSensitivity.ImplicitStateChart (cmaStateResidual R₀ X₀ Rvac Rmet Ψ k) ∞)
      (w : (n ⊕ n ⊕ Fin 2) → ℝ),
      ρ₀ ∈ chart.domain ∧ chart.stateMap ρ₀ = x₀ ∧
      cmaAdjointMatrix R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ₀) k
        (stateRe x₀) (stateIm x₀) (stateLam x₀) (stateDelta x₀) *ᵥ w =
        cmaAdjointRHS (X₀' *ᵥ stateRe x₀) (X₀' *ᵥ stateIm x₀)
          (2 * γ * stateLam x₀) (2 * γ * ν * stateDelta x₀) ∧
      (∀ j, AdjointSensitivity.coordGrad
        (fun ρ' ↦ penalizedModalQObjectiveState X₀' γ ν (chart.stateMap ρ') ρ') ρ₀ j =
        surfaceResistivityDeriv Rvac Rmet (ρ₀ j) *
          (stateRe w ⬝ᵥ (Ψ j *ᵥ stateIm x₀) - stateIm w ⬝ᵥ (Ψ j *ᵥ stateRe x₀))) ∧
      (∀ j, AdjointSensitivity.coordGrad
        (fun ρ' ↦ modalQObjective R₀ X₀' γ ν
          (stateXi (chart.stateMap ρ')) (stateComplex (chart.stateMap ρ'))) ρ₀ j =
        surfaceResistivityDeriv Rvac Rmet (ρ₀ j) *
          (stateRe w ⬝ᵥ (Ψ j *ᵥ stateIm x₀) - stateIm w ⬝ᵥ (Ψ j *ᵥ stateRe x₀))) := by
  obtain ⟨chart, w, hdom, hself, hAdj, hgrad⟩ :=
    exists_cmaImplicitStateChart_and_coordGrad hR₀ hX₀ hvac hmet Ψ hΨ k
      (penalizedModalQObjectiveState X₀' γ ν) hρ₀ hx₀ hA
      (differentiableAt_penalizedModalQObjectiveState X₀' γ ν x₀ ρ₀)
  have hev : (fun ρ' ↦ modalQObjective R₀ X₀' γ ν
      (stateXi (chart.stateMap ρ')) (stateComplex (chart.stateMap ρ'))) =ᶠ[𝓝 ρ₀]
      fun ρ' ↦ penalizedModalQObjectiveState X₀' γ ν (chart.stateMap ρ') ρ' := by
    filter_upwards [chart.isOpen_domain.mem_nhds hdom] with ρ' hρ'
    have hfeas := (cmaStateResidual_eq_zero_iff hR₀ Rvac Rmet Ψ k (chart.stateMap ρ') ρ').mp
      (chart.eq_zero ρ' hρ')
    exact (penalizedModalQObjectiveState_eq_modalQObjective_of_unit_power
      R₀ X₀' γ ν ρ' hfeas.2.1).symm
  have hg (j : t) : AdjointSensitivity.coordGrad
      (fun ρ' ↦ penalizedModalQObjectiveState X₀' γ ν (chart.stateMap ρ') ρ') ρ₀ j =
      surfaceResistivityDeriv Rvac Rmet (ρ₀ j) *
        (stateRe w ⬝ᵥ (Ψ j *ᵥ stateIm x₀) - stateIm w ⬝ᵥ (Ψ j *ᵥ stateRe x₀)) := by
    rw [hgrad j, partialGradU_penalizedModalQObjectiveState, Pi.zero_apply, zero_add]
  refine ⟨chart, w, hdom, hself,
    by simpa [partialGradX_penalizedModalQObjectiveState hX₀'] using hAdj, hg, fun j ↦ ?_⟩
  rw [AdjointSensitivity.coordGrad_congr hev, hg j]

/-- Complete `2 × 2` non-vacuity witness confirming `cmaStateResidual = 0`,
`IsUnit (cmaAdjointMatrix ...)`, existence of a `C^∞` implicit CMA eigenbranch, and exact nonzero
reduced coordinate sensitivities `Rs'(ρ₀ 0) * 8` and `Rs'(ρ₀ 1) * 2`. -/
theorem exists_twoByTwo_cmaAdjointSensitivity_witness :
    ∃ (R₀ X₀ : Matrix (Fin 2) (Fin 2) ℝ) (Rvac Rmet : ℝ)
      (Ψ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ : (Fin 2 ⊕ Fin 2 ⊕ Fin 2) → ℝ) (ρ₀ : Fin 2 → ℝ),
      R₀.PosDef ∧ X₀.IsSymm ∧ 0 < Rmet ∧ Rmet < Rvac ∧
      (∀ j, (Ψ j).PosSemidef ∧ (Ψ j).IsSymm) ∧
      (∀ j, ρ₀ j ∈ Set.Icc 0 1) ∧
      cmaStateResidual R₀ X₀ Rvac Rmet Ψ 0 x₀ ρ₀ = 0 ∧
      IsUnit (cmaAdjointMatrix R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ₀) 0
        (stateRe x₀) (stateIm x₀) (stateLam x₀) (stateDelta x₀)) ∧
      ∃ chart : AdjointSensitivity.ImplicitStateChart (cmaStateResidual R₀ X₀ Rvac Rmet Ψ 0) ∞,
        ρ₀ ∈ chart.domain ∧ chart.stateMap ρ₀ = x₀ ∧
        AdjointSensitivity.coordGrad
          (fun ρ' ↦ resonanceObjectiveState 1 (chart.stateMap ρ') ρ') ρ₀ 0 =
          surfaceResistivityDeriv Rvac Rmet (ρ₀ 0) * 8 ∧
        AdjointSensitivity.coordGrad
          (fun ρ' ↦ resonanceObjectiveState 1 (chart.stateMap ρ') ρ') ρ₀ 1 =
          surfaceResistivityDeriv Rvac Rmet (ρ₀ 1) * 2 := by
  let R₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Rvac : ℝ := 3
  let Rmet : ℝ := 1
  let ρ₀ : Fin 2 → ℝ := ![1, 0]
  let IRe : Fin 2 → ℝ := ![3 / Real.sqrt 10, 0]
  let IIm : Fin 2 → ℝ := ![0, -1 / Real.sqrt 10]
  let x₀ := packState IRe IIm 4 4
  have hs2 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hR₀_symm : R₀.IsSymm :=
    isHermitian_iff_isSymm.mp (PosDef.one (n := Fin 2) (R := ℝ)).isHermitian
  have hΨ := posSemidef_and_isSymm_twoByTwoΨ
  have hRρ_eq : materialMatrix Rvac Rmet twoByTwoΨ ρ₀ = twoByTwoRρ := materialMatrix_twoByTwoΨ_eq
  have hx₀_res : cmaStateResidual R₀ twoByTwoX₀ Rvac Rmet twoByTwoΨ 0 x₀ ρ₀ = 0 := by
    rw [cmaStateResidual_def, packState_eq_zero_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;>
        simp [x₀, hRρ_eq, mulVec, dotProduct, Fin.sum_univ_two, twoByTwoX₀, twoByTwoRρ,
          R₀, IRe, IIm]; ring
    · ext i; fin_cases i <;>
        simp [x₀, hRρ_eq, mulVec, dotProduct, Fin.sum_univ_two, twoByTwoX₀, twoByTwoRρ,
          R₀, IRe, IIm]; ring
    · simp [x₀, dotProduct, mulVec, Fin.sum_univ_two, R₀, IRe, IIm]; field_simp; linarith [hs2]
    · simp [x₀, IIm]
  obtain ⟨_, _, _, _, _, _, hUnit⟩ := twoByTwo_mode_and_unit
  have hI_eq : stateComplex x₀ =
      fun i ↦ if i = 0 then ⟨3 / Real.sqrt 10, 0⟩ else ⟨0, -1 / Real.sqrt 10⟩ := by
    ext i; fin_cases i <;> simp [x₀, IRe, IIm]
  have hA : IsUnit (cmaAdjointMatrix R₀ twoByTwoX₀ (materialMatrix Rvac Rmet twoByTwoΨ ρ₀) 0
      (stateRe x₀) (stateIm x₀) (stateLam x₀) (stateDelta x₀)) := by
    rw [hRρ_eq]
    have hlam : stateLam x₀ = (4 - 4 * Complex.I).re := by simp [x₀]
    have hdel : stateDelta x₀ = -(4 - 4 * Complex.I).im := by simp [x₀]
    have hre : stateRe x₀ = fun i ↦ (stateComplex x₀ i).re := by ext i; simp
    have him : stateIm x₀ = fun i ↦ (stateComplex x₀ i).im := by ext i; simp
    rw [hre, him, hlam, hdel, hI_eq]
    exact hUnit
  obtain ⟨chart, w, hdom, hself, hAdj, hgrad⟩ :=
    coordGrad_resonanceObjectiveState_of_chart hR₀_symm isSymm_twoByTwoX₀ (by norm_num)
      (by norm_num) twoByTwoΨ (fun j ↦ (hΨ j).2) 0 1
      (fun i ↦ by fin_cases i <;> norm_num [ρ₀]) hx₀_res hA
  let w₀ := packState ![30 / Real.sqrt 10, 10 / Real.sqrt 10]
    ![-30 / Real.sqrt 10, 10 / Real.sqrt 10] 0 0
  have hw₀ : cmaAdjointMatrix R₀ twoByTwoX₀ (materialMatrix Rvac Rmet twoByTwoΨ ρ₀) 0
      (stateRe x₀) (stateIm x₀) (stateLam x₀) (stateDelta x₀) *ᵥ w₀ =
      cmaAdjointRHS 0 0 (2 * stateLam x₀) (2 * 1 * stateDelta x₀) := by
    rw [cmaAdjointMatrix_mulVec_eq_iff hR₀_symm]
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i <;> (apply Complex.ext <;>
        (simp [hRρ_eq, lossySystemMatrix_apply, mulVec, dotProduct, Fin.sum_univ_two, twoByTwoX₀,
          twoByTwoRρ, R₀, x₀, IRe, IIm]; field_simp; linarith [hs2]))
    · apply Complex.ext
      · simp [dotProduct, mulVec, Fin.sum_univ_two, R₀, x₀, IRe, IIm]
        field_simp; linarith [hs2]
      · simp [dotProduct, mulVec, Fin.sum_univ_two, R₀, x₀, IRe, IIm]
        field_simp; linarith [hs2]
  have hw_eq : w = w₀ := by
    by_contra hne
    apply isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hA)
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨w - w₀, sub_ne_zero.mpr hne, by rw [mulVec_sub, hAdj, hw₀, sub_self]⟩
  refine ⟨R₀, twoByTwoX₀, Rvac, Rmet, twoByTwoΨ, x₀, ρ₀, PosDef.one, isSymm_twoByTwoX₀,
    by norm_num, by norm_num, hΨ, fun j ↦ by fin_cases j <;> simp [ρ₀], hx₀_res, hA, chart,
    hdom, hself, ?_, ?_⟩
  · rw [hgrad 0, hw_eq]; congr 1
    simp [w₀, x₀, twoByTwoΨ, IRe, IIm, dotProduct, mulVec, Fin.sum_univ_two]
    field_simp; linarith [hs2]
  · rw [hgrad 1, hw_eq]; congr 1
    simp [w₀, x₀, twoByTwoΨ, IRe, IIm, dotProduct, mulVec, Fin.sum_univ_two]
    field_simp; linarith [hs2]

end ObjectiveInstantiations

end Papers.arxiv_2502_03985

end

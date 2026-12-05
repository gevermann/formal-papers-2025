module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Jaure, Christopher Maulen, "Existence
   and uniqueness of Remotely Almost Periodic solutions of differential equations and
   applications", arXiv:2509.11069, https://arxiv.org/abs/2509.11069. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Papers.arxiv_2509_11069.PerturbedSystems

import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Hyperbolic Operators and Exponential Dichotomy for Autonomous Systems

This module connects canonical spectral hyperbolicity (`ContinuousLinearMap.IsSpectrallyHyperbolic`
from `PaperLib.Analysis.ODE.HyperbolicLinear`) to whole-line exponential dichotomies and
hypothesis `(H.1)` for autonomous linear differential systems `x' = A x` on finite-dimensional real
normed spaces `E`, for Diego Jaure and Christopher Maulén, *Existence and uniqueness of Remotely
Almost Periodic solutions of differential equations and applications* (`arXiv:2509.11069v1`).

## Main declarations

- `Papers.arxiv_2509_11069.hasExpDichotomy_const_of_isSpectrallyHyperbolic`: existence of a
  whole-line `(α, K, P)`-exponential dichotomy for `x' = A x` whenever
  `A.IsSpectrallyHyperbolic`, deduced from
  `ContinuousLinearMap.IsSpectrallyHyperbolic.exists_dichotomy`.
- `Papers.arxiv_2509_11069.hypothesisH1_const_of_isSpectrallyHyperbolic`: verification of
  hypothesis `(H.1)` for constant spectrally hyperbolic systems.

## Source correspondence

- Section 3, Theorem 3.3 (`\label{teo_averaging}`, lines 940–976 of
  `main.tex`), exponential dichotomy for the hyperbolic
  linearization `A = (\partial f_0 / \partial x)(x_0)`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2509_11069

/-! ### Spectrally hyperbolic operators and exponential dichotomy for constant systems -/

section HyperbolicDichotomy

private lemma isLinearODEEvol_const_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) :
    Dynamics.IsLinearODEEvol (fun _ : ℝ ↦ A) (fun u v ↦ NormedSpace.exp ((u - v) • A)) := by
  refine ⟨fun u ↦ by simp [NormedSpace.exp_zero, ContinuousLinearMap.one_def], fun u v ↦ ?_⟩
  simpa only [Function.comp_def, one_smul, id_eq, ContinuousLinearMap.mul_def] using
    (hasDerivAt_exp_smul_const' A (u - v)).scomp u ((hasDerivAt_id u).sub_const v)

private lemma fundamentalOp_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (t : ℝ) :
    fundamentalOp (fun _ : ℝ ↦ A) t = NormedSpace.exp (t • A) := by
  have heq := congrFun (congrFun
    ((isLinearODEEvol_const_exp A).eq_linearODEEvol continuous_const) t) 0
  simpa [fundamentalOp_def] using heq.symm

private lemma fundamentalOpInv_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (s : ℝ) :
    fundamentalOpInv (fun _ : ℝ ↦ A) s = NormedSpace.exp ((-s) • A) := by
  have heq := congrFun (congrFun
    ((isLinearODEEvol_const_exp A).eq_linearODEEvol continuous_const) 0) s
  simpa [fundamentalOpInv_def] using heq.symm

/-- Every autonomous linear system `x' = A x` on a finite-dimensional real normed space `E` with
spectrally hyperbolic coefficient operator `A` admits a whole-line `(α, K, P)`-exponential
dichotomy. -/
theorem hasExpDichotomy_const_of_isSpectrallyHyperbolic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A : E →L[ℝ] E}
    (hhyp : A.IsSpectrallyHyperbolic) :
    ∃ α K : ℝ, ∃ P : E →L[ℝ] E,
      HasExpDichotomy (fun _ : ℝ ↦ A) α K P := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨P, hP, hAP, K, α, hK, hα, hfwd, hbwd⟩ := hhyp.exists_dichotomy
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have hcomp_comm : ∀ (Q : E →L[ℝ] E), Commute A Q → ∀ (t s : ℝ) (x : E),
      (fundamentalOp (fun _ : ℝ ↦ A) t).comp
        (Q.comp (fundamentalOpInv (fun _ : ℝ ↦ A) s)) x =
        NormedSpace.exp ((t - s) • A) (Q x) := by
    intro Q hAQ t s x
    rw [fundamentalOp_const, fundamentalOpInv_const, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    have hcomm_inv : NormedSpace.exp ((-s) • A) (Q x) = Q (NormedSpace.exp ((-s) • A) x) := by
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using
        DFunLike.congr_fun (hAQ.smul_left (-s)).exp_left x
    rw [← hcomm_inv]
    have hexp_mul : NormedSpace.exp ((t - s) • A) =
        NormedSpace.exp (t • A) * NormedSpace.exp ((-s) • A) := by
      rw [sub_eq_add_neg, add_smul]
      exact NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left t).smul_right (-s))
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using
      (DFunLike.congr_fun hexp_mul (Q x)).symm
  have hcomm_sub : Commute A (ContinuousLinearMap.id ℝ E - P) := by
    change Commute A (1 - P)
    exact (Commute.one_right A).sub_right hAP
  refine ⟨(α : ℝ), (K : ℝ), P, hα, hK, hP, continuous_const, fun t s hst ↦ ?_, fun t s hts ↦ ?_⟩
  · rw [ContinuousLinearMap.opNorm_le_iff (mul_nonneg (NNReal.coe_nonneg K) (Real.exp_nonneg _))]
    intro x
    rw [hcomp_comm P hAP t s x]
    exact hfwd (t - s) (sub_nonneg.mpr hst) x
  · rw [ContinuousLinearMap.opNorm_le_iff (mul_nonneg (NNReal.coe_nonneg K) (Real.exp_nonneg _))]
    intro x
    rw [hcomp_comm (ContinuousLinearMap.id ℝ E - P) hcomm_sub t s x,
      FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
      show -(α : ℝ) * (s - t) = (α : ℝ) * (t - s) by ring]
    exact hbwd (t - s) (sub_nonpos.mpr hts.le) x

/-- Corollary of `hasExpDichotomy_const_of_isSpectrallyHyperbolic`: every constant spectrally
hyperbolic system satisfies hypothesis `(H.1)`. -/
theorem hypothesisH1_const_of_isSpectrallyHyperbolic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A : E →L[ℝ] E}
    (hhyp : A.IsSpectrallyHyperbolic) :
    ∃ α K : ℝ, ∃ P : E →L[ℝ] E,
      HypothesisH1 (fun _ : ℝ ↦ A) α K P := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨α, K, P, hd⟩ := hasExpDichotomy_const_of_isSpectrallyHyperbolic hhyp
  exact ⟨α, K, P, isRemotelyAlmostPeriodic_const A, hd,
    hd.isIntegrableBiRAP_greenKernel_of_rap (isRemotelyAlmostPeriodic_const A)⟩

end HyperbolicDichotomy

end Papers.arxiv_2509_11069

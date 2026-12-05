/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Ghosh, Hammed Olawale Fatoyinbo,
   "Fractional order induced bifurcations in Caputo-type denatured Morris-Lecar neurons",
   arXiv:2502.17798, https://arxiv.org/abs/2502.17798. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17798.Model
public import PaperLib.Analysis.FractionalCalculus.CaputoAutonomous

import PaperLib.Analysis.FractionalCalculus.CaputoStability

/-!
# Nonlinear Caputo Matignon Stability for Denatured Morris–Lecar Models

Formalizes nonlinear Caputo Matignon asymptotic stability
(`ODE.IsCaputoLocallyAsymptoticallyStable`) for the 2D single-cell (`\eqref{eq:DML_2D}`), 4D
linearly coupled (`\eqref{eq:DML_4D}`), and 4D sigmoidally coupled (`\eqref{eq:dML_4D_chemical}`)
denatured Morris–Lecar models of `arXiv:2502.17798`, proved on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

## Main results

- `isCaputoLocallyAsymptoticallyStable_dml2DField`,
  `isCaputoLocallyAsymptoticallyStable_dml4DLinearField_symm`,
  `isCaputoLocallyAsymptoticallyStable_dml4DSigmoidField_symm`: nonlinear Caputo Matignon
  asymptotic stability at equilibria whose Fréchet Jacobians satisfy `Matrix.IsMatignonStable β`
  for `β ∈ (0, 1)`.

## Source correspondence

* `main.tex` (`arXiv:2502.17798`):
  - Section 3 (`\eqref{eq:DML_2D}`, `\eqref{eq:DML_4D}`, `\eqref{eq:dML_4D_chemical}`).
-/

public section

namespace Papers.arxiv_2502_17798

private lemma isCaputoLocallyAsymptoticallyStable_of_pi_isMatignonStable
    {n : ℕ} {β : ℝ} {M : Matrix (Fin n) (Fin n) ℝ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {xₑ : Fin n → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hM : M.IsMatignonStable β)
    (hf_cont : Continuous f) (hxₑ : f xₑ = 0)
    (hf_diff : HasFDerivAt f M.mulVecLin.toContinuousLinearMap xₑ) :
    ODE.IsCaputoLocallyAsymptoticallyStable β f xₑ := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let eL : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) := e
  let esL : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) := e.symm
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ e.symm (f (e z))
  rw [show f = fun w ↦ e (g (e.symm w)) from funext fun w ↦ by simp [g],
    show xₑ = e (e.symm xₑ) from (e.apply_symm_apply xₑ).symm,
    ODE.isCaputoLocallyAsymptoticallyStable_conj_iff e]
  have hlin : esL.comp (M.mulVecLin.toContinuousLinearMap.comp eL) =
      M.toEuclideanLin.toContinuousLinearMap := by
    ext v i; simp [esL, eL, e, Matrix.toEuclideanLin, Matrix.toLpLin_apply]; rfl
  have hf_diff' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap (e (e.symm xₑ)) := by
    simpa only [e.apply_symm_apply] using hf_diff
  have hg_diff : HasFDerivAt g M.toEuclideanLin.toContinuousLinearMap (e.symm xₑ) := by
    have h1 := esL.hasFDerivAt.comp (e.symm xₑ) (hf_diff'.comp (e.symm xₑ) eL.hasFDerivAt)
    rwa [hlin] at h1
  exact ODE.isCaputoLocallyAsymptoticallyStable_of_isMatignonStable hβ0 hβ1 zero_lt_one hM
    (e.symm.continuous.comp (hf_cont.comp e.continuous)).continuousOn (by simp [g, hxₑ]) hg_diff

/-- Nonlinear Caputo Matignon asymptotic stability for `dml2DField` at an equilibrium `u` whose
Jacobian `dml2DJacobian p (u 0)` is Matignon-stable of order `β ∈ (0, 1)`. -/
theorem isCaputoLocallyAsymptoticallyStable_dml2DField {p : DMLParams} {I β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) {u : Fin 2 → ℝ} (hu : IsEq2D p I u)
    (hM : (dml2DJacobian p (u 0)).IsMatignonStable β) :
    ODE.IsCaputoLocallyAsymptoticallyStable β (dml2DField p I) u :=
  isCaputoLocallyAsymptoticallyStable_of_pi_isMatignonStable hβ0 hβ1 hM
    (contDiff_dml2DField p I).continuous hu (hasFDerivAt_dml2DField p I u)

/-- Nonlinear Caputo Matignon asymptotic stability for `dml4DLinearField` at a symmetric
equilibrium `![x, y, x, y]` whose Jacobian `dml4DLinearJacobian p θ x` is Matignon-stable of
order `β ∈ (0, 1)`. -/
theorem isCaputoLocallyAsymptoticallyStable_dml4DLinearField_symm {p : DMLParams}
    {I θ β x y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (heq : IsSymmEq4DLinear p I θ x y)
    (hM : (dml4DLinearJacobian p θ x).IsMatignonStable β) :
    ODE.IsCaputoLocallyAsymptoticallyStable β (dml4DLinearField p I θ) ![x, y, x, y] :=
  isCaputoLocallyAsymptoticallyStable_of_pi_isMatignonStable hβ0 hβ1 hM
    (contDiff_dml4DLinearField p I θ).continuous heq (hasFDerivAt_dml4DLinearField_symm p I θ x y)

/-- Nonlinear Caputo Matignon asymptotic stability for `dml4DSigmoidField` at a symmetric
equilibrium `![x, y, x, y]` whose Jacobian `dml4DSigmoidJacobian p σ lam q vs x` is
Matignon-stable of order `β ∈ (0, 1)`. -/
theorem isCaputoLocallyAsymptoticallyStable_dml4DSigmoidField_symm
    {p : DMLParams} {I σ lam q vs β x y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (heq : IsSymmEq4DSigmoid p I σ lam q vs x y)
    (hM : (dml4DSigmoidJacobian p σ lam q vs x).IsMatignonStable β) :
    ODE.IsCaputoLocallyAsymptoticallyStable β (dml4DSigmoidField p I σ lam q vs) ![x, y, x, y] :=
  isCaputoLocallyAsymptoticallyStable_of_pi_isMatignonStable hβ0 hβ1 hM
    (contDiff_dml4DSigmoidField p I σ lam q vs).continuous heq
    (hasFDerivAt_dml4DSigmoidField_symm p I σ lam q vs x y)

end Papers.arxiv_2502_17798

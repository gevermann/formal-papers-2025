module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb H. Chaudhry, Owen L. Lewis, Md Al
   Amin Molla, "Adjoint-based A Posteriori Error Analysis for Semi-explicit Index-1 and
   Hessenberg Index-2 Differential-Algebraic Equations", arXiv:2507.03712,
   https://arxiv.org/abs/2507.03712, DOI: https://doi.org/10.1007/s10543-026-01155-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03712.Calculus
public import Papers.arxiv_2507_03712.AdjointDAE
public import Papers.arxiv_2507_03712.AdjointDAEError
public import Papers.arxiv_2507_03712.AdjointODEError

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Refined-Grid Adjoint Discretizations, Error Estimates, and Effectivity Ratio

Formalization of Section 5 of `paper_BIT.tex`:
- Refined-grid (`r * N` subintervals, step size `\Delta \tilde{t} = T / (r * N)`) backward
  BDF-1 (Implicit Euler) discretizations `IsAdjointDAEBDF1Chain` and `IsAdjointODEBDF1Chain` with
  linearized Jacobians evaluated at the piecewise-linear interpolants `(bdf1Interp T YNodes,
  bdf1Interp T ZNodes)` (`\label{subsec:ns_adj_dae_and_ode}`, `paper_BIT.tex:954–975`), together
  with non-degenerate joint satisfiability witnesses.
- Computable a posteriori error estimator functionals `adjointDAEEstimateInterval`,
  `adjointDAEEstimateIndex1Terminal`, `adjointDAEEstimateIndex2Terminal`, and
  `adjointODEEstimate`.
- The effectivity ratio `effectivityRatio` and exact unit
  recovery theorems (`effectivityRatio = 1`) for the adjoint ODE estimators, semi-explicit index-1
  adjoint DAE interval and terminal estimators, and Hessenberg index-2 adjoint DAE interval,
  differential-only terminal, and full terminal estimators (including affine secant-to-Jacobian
  bridge lemmas and a non-degenerate terminal-QoI recovery witness).

## Main declarations

- `Papers.arxiv_2507_03712`:
  - `IsAdjointDAEBDF1Chain`, `isAdjointDAEBDF1Chain_def`, `isAdjointDAEBDF1Chain_iff`,
    `IsAdjointDAEBDF1Chain.pos_refine`, `isAdjointDAEBDF1Chain_hessenberg_iff`,
    `IsAdjointODEBDF1Chain`, `isAdjointODEBDF1Chain_def`, `isAdjointODEBDF1Chain_iff`,
    `IsAdjointODEBDF1Chain.pos_refine`, `exists_nondegenerate_adjoint_bdf1_chains`.
  - `adjointDAEEstimateInterval`, `adjointDAEEstimateInterval_def`,
    `adjointDAEEstimateIndex1Terminal`, `adjointDAEEstimateIndex1Terminal_def`,
    `adjointDAEEstimateIndex2Terminal`, `adjointDAEEstimateIndex2Terminal_def`,
    `adjointDAEEstimateIndex2Terminal_zero_ζz`, `adjointODEEstimate`, `adjointODEEstimate_def`.
  - `effectivityRatio`, `effectivityRatio_def`, `effectivityRatio_mul_eq`, `effectivityRatio_self`,
    `effectivityRatio_adjointODEEstimate_interval_eq_one`,
    `effectivityRatio_adjointODEEstimate_terminal_eq_one`,
    `effectivityRatio_adjointDAEEstimateInterval_eq_one`,
    `effectivityRatio_adjointDAEEstimateIndex1Terminal_eq_one`,
    `effectivityRatio_adjointDAEEstimateIndex2Interval_eq_one`,
    `effectivityRatio_adjointDAEEstimateIndex2Terminal_diff_only_eq_one`,
    `secantBarFst_eq_daeFDerivY_of_affine`, `secantBarSnd_eq_daeFDerivZ_of_affine`,
    `secantBarHessenberg_eq_hessenbergFDerivY_of_affine`,
    `adjointDAEEstimateIndex2Terminal_eq_qoiTerminalError`,
    `effectivityRatio_adjointDAEEstimateIndex2Terminal_eq_one`,
    `effectivityRatio_adjointDAEEstimateIndex2Terminal_of_affine_eq_one`,
    `exists_nondegenerate_effectivityRatio_index2_terminal_eq_one`.

## Source correspondence

- `paper_BIT.tex` (`arXiv:2507.03712`):
  - `\label{subsec:ns_adj_dae_and_ode}` (`paper_BIT.tex:954–975`):
    `IsAdjointDAEBDF1Chain`, `IsAdjointODEBDF1Chain`,
    `exists_nondegenerate_adjoint_bdf1_chains`.
  - `\label{sec:err_estimates}` (`paper_BIT.tex:938–950`):
    `adjointDAEEstimateInterval`, `adjointDAEEstimateIndex1Terminal`,
    `adjointDAEEstimateIndex2Terminal`, `adjointODEEstimate`.
  - `\label{subsec:effectivity_ratio}` (`paper_BIT.tex:999–1017`):
    `effectivityRatio`, `effectivityRatio_mul_eq`, `effectivityRatio_self`,
    `effectivityRatio_adjointODEEstimate_interval_eq_one`,
    `effectivityRatio_adjointODEEstimate_terminal_eq_one`,
    `effectivityRatio_adjointDAEEstimateInterval_eq_one`,
    `effectivityRatio_adjointDAEEstimateIndex1Terminal_eq_one`,
    `effectivityRatio_adjointDAEEstimateIndex2Interval_eq_one`,
    `effectivityRatio_adjointDAEEstimateIndex2Terminal_diff_only_eq_one`,
    `adjointDAEEstimateIndex2Terminal_eq_qoiTerminalError`,
    `effectivityRatio_adjointDAEEstimateIndex2Terminal_eq_one`,
    `effectivityRatio_adjointDAEEstimateIndex2Terminal_of_affine_eq_one`,
    `exists_nondegenerate_effectivityRatio_index2_terminal_eq_one`.

## Source Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_03712

open MeasureTheory NumericalAnalysis
open scoped InnerProductSpace Topology Uniformity

/-! ### 1. Refined-Grid Backward BDF-1 Adjoint Discretizations -/

section RefinedAdjointBDF1
variable {n m k N : ℕ}

@[simp] theorem daeFDerivY_const_snd
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    daeFDerivY (fun u (_ : EuclideanSpace ℝ (Fin k)) s ↦ g u s) y z t =
      hessenbergFDerivY g y t := rfl

@[simp] theorem daeFDerivZ_const_snd
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin k))
    (y : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    daeFDerivZ (fun u (_ : EuclideanSpace ℝ (Fin m)) s ↦ g u s) y z t = 0 := by
  simp [daeFDerivZ_def]

section AdjointDAEBDF1Def
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
  (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
  (T : ℝ) (r : ℕ)
  (YNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
  (ZNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin m))
  (ψy : ℝ → EuclideanSpace ℝ (Fin n)) (ψz : ℝ → EuclideanSpace ℝ (Fin m))
  (φyNodes : Fin (r * N + 1) → EuclideanSpace ℝ (Fin n))
  (φzNodes : Fin (r * N + 1) → EuclideanSpace ℝ (Fin m))

/-- Refined-grid (`r * N` subintervals, `0 < r`, step size `T / (r * N)`) backward BDF-1
(Implicit Euler) discretization (`\label{subsec:ns_adj_dae_and_ode}`, `paper_BIT.tex:958–974`)
for the adjoint DAE system, evaluating linearized Jacobians `daeFDerivY` and `daeFDerivZ` at
the piecewise-linear primal interpolants `(bdf1Interp T YNodes, bdf1Interp T ZNodes)` on grid
nodes `uniformNode 0 T (r * N) j`. -/
def IsAdjointDAEBDF1Chain : Prop :=
  0 < r ∧
    ∀ j : Fin (r * N),
      φyNodes j.castSucc = φyNodes j.succ +
        (T / ((r * N : ℕ) : ℝ)) •
          ((daeFDerivY f (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
              (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
              (uniformNode 0 T (r * N) j)).adjoint (φyNodes j.castSucc) +
            (daeFDerivY g (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
              (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
              (uniformNode 0 T (r * N) j)).adjoint (φzNodes j.castSucc) +
            ψy (uniformNode 0 T (r * N) j)) ∧
      (daeFDerivZ f (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
          (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
          (uniformNode 0 T (r * N) j)).adjoint (φyNodes j.castSucc) +
        (daeFDerivZ g (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
          (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
          (uniformNode 0 T (r * N) j)).adjoint (φzNodes j.castSucc) +
        ψz (uniformNode 0 T (r * N) j) = 0

/-- Definitional formula for `IsAdjointDAEBDF1Chain`. -/
theorem isAdjointDAEBDF1Chain_def :
    IsAdjointDAEBDF1Chain f g T r YNodes ZNodes ψy ψz φyNodes φzNodes =
      (0 < r ∧
        ∀ j : Fin (r * N),
          φyNodes j.castSucc = φyNodes j.succ +
            (T / ((r * N : ℕ) : ℝ)) •
              ((daeFDerivY f (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
                  (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
                  (uniformNode 0 T (r * N) j)).adjoint (φyNodes j.castSucc) +
                (daeFDerivY g (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
                  (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
                  (uniformNode 0 T (r * N) j)).adjoint (φzNodes j.castSucc) +
                ψy (uniformNode 0 T (r * N) j)) ∧
          (daeFDerivZ f (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
              (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
              (uniformNode 0 T (r * N) j)).adjoint (φyNodes j.castSucc) +
            (daeFDerivZ g (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
              (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
              (uniformNode 0 T (r * N) j)).adjoint (φzNodes j.castSucc) +
            ψz (uniformNode 0 T (r * N) j) = 0) := rfl

@[simp, grind =] theorem isAdjointDAEBDF1Chain_iff :
    IsAdjointDAEBDF1Chain f g T r YNodes ZNodes ψy ψz φyNodes φzNodes ↔
      0 < r ∧
        ∀ j : Fin (r * N),
          φyNodes j.castSucc = φyNodes j.succ +
            (T / ((r * N : ℕ) : ℝ)) •
              ((daeFDerivY f (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
                  (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
                  (uniformNode 0 T (r * N) j)).adjoint (φyNodes j.castSucc) +
                (daeFDerivY g (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
                  (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
                  (uniformNode 0 T (r * N) j)).adjoint (φzNodes j.castSucc) +
                ψy (uniformNode 0 T (r * N) j)) ∧
          (daeFDerivZ f (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
              (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
              (uniformNode 0 T (r * N) j)).adjoint (φyNodes j.castSucc) +
            (daeFDerivZ g (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
              (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
              (uniformNode 0 T (r * N) j)).adjoint (φzNodes j.castSucc) +
            ψz (uniformNode 0 T (r * N) j) = 0 := Iff.rfl

/-- Every `IsAdjointDAEBDF1Chain` satisfies `0 < r`. -/
theorem IsAdjointDAEBDF1Chain.pos_refine
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {r : ℕ}
    {YNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    {ZNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {φyNodes : Fin (r * N + 1) → EuclideanSpace ℝ (Fin n)}
    {φzNodes : Fin (r * N + 1) → EuclideanSpace ℝ (Fin m)}
    (hchain : IsAdjointDAEBDF1Chain f g T r YNodes ZNodes ψy ψz φyNodes φzNodes) : 0 < r :=
  hchain.1

end AdjointDAEBDF1Def

/-- Specialization of `IsAdjointDAEBDF1Chain` to a Hessenberg index-2 constraint `g(y, t)`:
`g_z = 0` and `g_y` becomes `hessenbergFDerivY g`. -/
theorem isAdjointDAEBDF1Chain_hessenberg_iff
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (T : ℝ) (r : ℕ)
    (YNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (ZNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin m))
    (ψy : ℝ → EuclideanSpace ℝ (Fin n)) (ψz : ℝ → EuclideanSpace ℝ (Fin m))
    (φyNodes : Fin (r * N + 1) → EuclideanSpace ℝ (Fin n))
    (φzNodes : Fin (r * N + 1) → EuclideanSpace ℝ (Fin m)) :
    IsAdjointDAEBDF1Chain f (fun u _ t ↦ g u t) T r YNodes ZNodes ψy ψz φyNodes φzNodes ↔
      0 < r ∧
        ∀ j : Fin (r * N),
          φyNodes j.castSucc = φyNodes j.succ +
            (T / ((r * N : ℕ) : ℝ)) •
              ((daeFDerivY f (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
                  (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
                  (uniformNode 0 T (r * N) j)).adjoint (φyNodes j.castSucc) +
                (hessenbergFDerivY g (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
                  (uniformNode 0 T (r * N) j)).adjoint (φzNodes j.castSucc) +
                ψy (uniformNode 0 T (r * N) j)) ∧
          (daeFDerivZ f (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
              (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
              (uniformNode 0 T (r * N) j)).adjoint (φyNodes j.castSucc) +
            ψz (uniformNode 0 T (r * N) j) = 0 := by
  simp [isAdjointDAEBDF1Chain_iff]

section AdjointODEBDF1Def
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
  (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
  (T : ℝ) (r : ℕ)
  (YNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
  (ZNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin m))
  (ψy : ℝ → EuclideanSpace ℝ (Fin n)) (ψz : ℝ → EuclideanSpace ℝ (Fin m))
  (νyNodes : Fin (r * N + 1) → EuclideanSpace ℝ (Fin n))
  (νzNodes : Fin (r * N + 1) → EuclideanSpace ℝ (Fin m))

/-- Refined-grid (`r * N` subintervals, `0 < r`, step size `T / (r * N)`) backward BDF-1
(Implicit Euler) discretization (`\label{subsec:ns_adj_dae_and_ode}`, `paper_BIT.tex:958–974`)
for the index-reduced adjoint ODE system, evaluating linearized Jacobians of `(f, h)` at the
piecewise-linear primal interpolants `(bdf1Interp T YNodes, bdf1Interp T ZNodes)` on grid nodes
`uniformNode 0 T (r * N) j`. -/
def IsAdjointODEBDF1Chain : Prop :=
  0 < r ∧
    ∀ j : Fin (r * N),
      νyNodes j.castSucc = νyNodes j.succ +
        (T / ((r * N : ℕ) : ℝ)) •
          ((daeFDerivY f (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
              (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
              (uniformNode 0 T (r * N) j)).adjoint (νyNodes j.castSucc) +
            (daeFDerivY h (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
              (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
              (uniformNode 0 T (r * N) j)).adjoint (νzNodes j.castSucc) +
            ψy (uniformNode 0 T (r * N) j)) ∧
      νzNodes j.castSucc = νzNodes j.succ +
        (T / ((r * N : ℕ) : ℝ)) •
          ((daeFDerivZ f (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
              (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
              (uniformNode 0 T (r * N) j)).adjoint (νyNodes j.castSucc) +
            (daeFDerivZ h (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
              (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
              (uniformNode 0 T (r * N) j)).adjoint (νzNodes j.castSucc) +
            ψz (uniformNode 0 T (r * N) j))

/-- Definitional formula for `IsAdjointODEBDF1Chain`. -/
theorem isAdjointODEBDF1Chain_def :
    IsAdjointODEBDF1Chain f h T r YNodes ZNodes ψy ψz νyNodes νzNodes =
      (0 < r ∧
        ∀ j : Fin (r * N),
          νyNodes j.castSucc = νyNodes j.succ +
            (T / ((r * N : ℕ) : ℝ)) •
              ((daeFDerivY f (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
                  (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
                  (uniformNode 0 T (r * N) j)).adjoint (νyNodes j.castSucc) +
                (daeFDerivY h (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
                  (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
                  (uniformNode 0 T (r * N) j)).adjoint (νzNodes j.castSucc) +
                ψy (uniformNode 0 T (r * N) j)) ∧
          νzNodes j.castSucc = νzNodes j.succ +
            (T / ((r * N : ℕ) : ℝ)) •
              ((daeFDerivZ f (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
                  (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
                  (uniformNode 0 T (r * N) j)).adjoint (νyNodes j.castSucc) +
                (daeFDerivZ h (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
                  (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
                  (uniformNode 0 T (r * N) j)).adjoint (νzNodes j.castSucc) +
                ψz (uniformNode 0 T (r * N) j))) := rfl

@[simp, grind =] theorem isAdjointODEBDF1Chain_iff :
    IsAdjointODEBDF1Chain f h T r YNodes ZNodes ψy ψz νyNodes νzNodes ↔
      0 < r ∧
        ∀ j : Fin (r * N),
          νyNodes j.castSucc = νyNodes j.succ +
            (T / ((r * N : ℕ) : ℝ)) •
              ((daeFDerivY f (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
                  (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
                  (uniformNode 0 T (r * N) j)).adjoint (νyNodes j.castSucc) +
                (daeFDerivY h (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
                  (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
                  (uniformNode 0 T (r * N) j)).adjoint (νzNodes j.castSucc) +
                ψy (uniformNode 0 T (r * N) j)) ∧
          νzNodes j.castSucc = νzNodes j.succ +
            (T / ((r * N : ℕ) : ℝ)) •
              ((daeFDerivZ f (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
                  (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
                  (uniformNode 0 T (r * N) j)).adjoint (νyNodes j.castSucc) +
                (daeFDerivZ h (bdf1Interp T YNodes (uniformNode 0 T (r * N) j))
                  (bdf1Interp T ZNodes (uniformNode 0 T (r * N) j))
                  (uniformNode 0 T (r * N) j)).adjoint (νzNodes j.castSucc) +
                ψz (uniformNode 0 T (r * N) j)) := Iff.rfl

/-- Every `IsAdjointODEBDF1Chain` satisfies `0 < r`. -/
theorem IsAdjointODEBDF1Chain.pos_refine
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {r : ℕ}
    {YNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    {ZNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {νyNodes : Fin (r * N + 1) → EuclideanSpace ℝ (Fin n)}
    {νzNodes : Fin (r * N + 1) → EuclideanSpace ℝ (Fin m)}
    (hchain : IsAdjointODEBDF1Chain f h T r YNodes ZNodes ψy ψz νyNodes νzNodes) : 0 < r :=
  hchain.1

end AdjointODEBDF1Def

/-- Non-degenerate joint satisfiability of `IsAdjointDAEBDF1Chain` and `IsAdjointODEBDF1Chain` on
a linear semi-explicit index-1 DAE (`n = 1, m = 1, N = 1, r = 2, T = 1`) with `f(y, z, t) = z`,
`g(y, z, t) = y + z - 1`, `h = index1ZDot f g`, and nonzero forcing `(ψy, ψz) = (2, 1)`. -/
theorem exists_nondegenerate_adjoint_bdf1_chains :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (YNodes ZNodes : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (ψy ψz : ℝ → EuclideanSpace ℝ (Fin 1))
      (φyNodes φzNodes νyNodes νzNodes : Fin (2 * 1 + 1) → EuclideanSpace ℝ (Fin 1)),
      IsBDF1Chain f g 1 YNodes ZNodes ∧
      IsAdjointDAEBDF1Chain f g 1 2 YNodes ZNodes ψy ψz φyNodes φzNodes ∧
      IsAdjointODEBDF1Chain f (index1ZDot f g) 1 2 YNodes ZNodes ψy ψz νyNodes νzNodes ∧
      φyNodes 0 ≠ φyNodes (Fin.last 2) ∧ νzNodes 0 ≠ νzNodes (Fin.last 2) := by
  let u0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun _ z _ ↦ z
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun y z _ ↦ y + z - u0
  let YNodes : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, (1 / 2 : ℝ) • u0]
  let ZNodes : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![u0, (1 / 2 : ℝ) • u0]
  let ψy : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (2 : ℝ) • u0
  let ψz : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ u0
  let φyNodes : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![(5 / 9 : ℝ) • u0, (1 / 3 : ℝ) • u0, 0]
  let φzNodes : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![-(14 / 9 : ℝ) • u0, -(4 / 3 : ℝ) • u0, 0]
  let νyNodes : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![(2 : ℝ) • u0, u0, 0]
  let νzNodes : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![(13 / 9 : ℝ) • u0, (2 / 3 : ℝ) • u0, 0]
  have hfy : ∀ u v t, daeFDerivY f u v t = 0 := fun _ _ _ ↦ by
    rw [daeFDerivY_def]; exact fderiv_const_apply _
  have hfz : ∀ u v t, daeFDerivZ f u v t = ContinuousLinearMap.id ℝ _ := fun _ _ _ ↦ by
    rw [daeFDerivZ_def]; exact fderiv_fun_id
  have hgy : ∀ u v t, daeFDerivY g u v t = ContinuousLinearMap.id ℝ _ := fun u v _ ↦ by
    rw [daeFDerivY_def]
    have heq : (fun w ↦ w + v - u0) = fun w ↦ w + (v - u0) :=
      funext fun w ↦ add_sub_assoc w v u0
    rw [heq]; exact ((ContinuousLinearMap.id ℝ _).hasFDerivAt.add_const _).fderiv
  have hgz : ∀ u v t, daeFDerivZ g u v t = ContinuousLinearMap.id ℝ _ := fun u v _ ↦ by
    rw [daeFDerivZ_def]
    have heq : (fun w ↦ u + w - u0) = fun w ↦ w + (u - u0) :=
      funext fun w ↦ by rw [add_comm u w, add_sub_assoc]
    rw [heq]; exact ((ContinuousLinearMap.id ℝ _).hasFDerivAt.add_const _).fderiv
  have hgt : ∀ u v t, daeFDerivT g u v t = 0 := fun _ _ _ ↦ by
    rw [daeFDerivT_def]; exact deriv_const _ _
  have hh_eq : ∀ u v t, index1ZDot f g u v t = -v := fun u v t ↦ by
    rw [index1ZDot_def, hgz, hgy, hgt, ← ContinuousLinearMap.one_def, Ring.inverse_one]; simp [f]
  have hhy : ∀ u v t, daeFDerivY (index1ZDot f g) u v t = 0 := fun u v t ↦ by
    rw [daeFDerivY_def]; simp_rw [hh_eq]; exact fderiv_const_apply _
  have hhz : ∀ u v t, daeFDerivZ (index1ZDot f g) u v t = -ContinuousLinearMap.id ℝ _ :=
    fun u v t ↦ by
      rw [daeFDerivZ_def]; simp_rw [hh_eq]
      exact (ContinuousLinearMap.id ℝ _).hasFDerivAt.neg.fderiv
  have hprimal : IsBDF1Chain f g 1 YNodes ZNodes := fun k ↦ by
    fin_cases k
    · constructor
      · ext i; fin_cases i; simp [YNodes, ZNodes, f, u0]
      · ext i; fin_cases i; simp [YNodes, ZNodes, g, u0]; norm_num
  have hdae : IsAdjointDAEBDF1Chain f g 1 2 YNodes ZNodes ψy ψz φyNodes φzNodes := by
    refine ⟨by norm_num, fun j ↦ ?_⟩
    fin_cases j <;>
    · constructor
      · ext i; fin_cases i
        simp [φyNodes, φzNodes, ψy, hfy, hgy, ContinuousLinearMap.adjoint_id, u0]
        norm_num
      · ext i; fin_cases i
        simp [φyNodes, φzNodes, ψz, hfz, hgz, ContinuousLinearMap.adjoint_id, u0]
        norm_num
  have hode : IsAdjointODEBDF1Chain f (index1ZDot f g) 1 2 YNodes ZNodes ψy ψz νyNodes νzNodes := by
    refine ⟨by norm_num, fun j ↦ ?_⟩
    fin_cases j
    · constructor
      · ext i; fin_cases i; simp [νyNodes, νzNodes, ψy, hfy, hhy, u0]; norm_num
      · ext i; fin_cases i
        simp [νyNodes, νzNodes, ψz, hfz, hhz, ContinuousLinearMap.adjoint_id, u0]
        norm_num
    · constructor
      · simp [νyNodes, νzNodes, ψy, hfy, hhy]
      · ext i; fin_cases i
        simp [νyNodes, νzNodes, ψz, hfz, hhz, ContinuousLinearMap.adjoint_id, u0]
        norm_num
  refine ⟨f, g, YNodes, ZNodes, ψy, ψz, φyNodes, φzNodes, νyNodes, νzNodes, hprimal, hdae, hode,
    ?_, ?_⟩
  · intro h0
    have hev := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [φyNodes, u0] at hev
  · intro h0
    have hev := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [νzNodes, u0] at hev

end RefinedAdjointBDF1

/-! ### 2. Computable Error Estimator Functionals -/

section ErrorEstimates
variable {n m : ℕ}

section EstimatorDefs
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
  (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
  (T : ℝ) (y0 : EuclideanSpace ℝ (Fin n))
  (Y : ℝ → EuclideanSpace ℝ (Fin n)) (Z : ℝ → EuclideanSpace ℝ (Fin m))
  (φyBar : ℝ → EuclideanSpace ℝ (Fin n)) (φzBar : ℝ → EuclideanSpace ℝ (Fin m))

/-- Adjoint DAE error estimator functional for cumulative interval
QoIs (and Hessenberg index-2 differential-only terminal QoIs), evaluating the adjoint DAE error
representation at approximate adjoint trajectories
`(\overline{\phi}^{(y)}, \overline{\phi}^{(z)})`. -/
noncomputable def adjointDAEEstimateInterval : ℝ :=
  inner ℝ (φyBar 0) (y0 - Y 0) +
    l2TimeInner 0 T φyBar (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
    l2TimeInner 0 T φzBar (fun t ↦ g (Y t) (Z t) t)

/-- Definitional formula for `adjointDAEEstimateInterval`. -/
theorem adjointDAEEstimateInterval_def :
    adjointDAEEstimateInterval f g T y0 Y Z φyBar φzBar =
      inner ℝ (φyBar 0) (y0 - Y 0) +
        l2TimeInner 0 T φyBar (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T φzBar (fun t ↦ g (Y t) (Z t) t) := rfl

/-- Adjoint DAE error estimator functional for semi-explicit index-1
terminal QoIs, evaluating `\label{eq:error_dae1_differ_algeb_terminal_time}` at
`(\overline{\phi}^{(y)}, \overline{\phi}^{(z)})`. -/
noncomputable def adjointDAEEstimateIndex1Terminal : ℝ :=
  inner ℝ (φyBar 0) (y0 - Y 0) +
    l2TimeInner 0 T φyBar (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
    l2TimeInner 0 T φzBar (fun t ↦ g (Y t) (Z t) t)

/-- Definitional formula for `adjointDAEEstimateIndex1Terminal`. -/
theorem adjointDAEEstimateIndex1Terminal_def :
    adjointDAEEstimateIndex1Terminal f g T y0 Y Z φyBar φzBar =
      inner ℝ (φyBar 0) (y0 - Y 0) +
        l2TimeInner 0 T φyBar (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T φzBar (fun t ↦ g (Y t) (Z t) t) := rfl
end EstimatorDefs

/-- Adjoint DAE error estimator functional for Hessenberg index-2
terminal QoIs depending on both `y(T)` and `z(T)`, evaluating
`\label{eq:error_dae2_both_dif_alg_terminal_time}` with Jacobians linearized at `(Y, Z)` as in
`\label{subsec:ns_adj_dae_and_ode}`. -/
noncomputable def adjointDAEEstimateIndex2Terminal
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (T : ℝ) (y0 : EuclideanSpace ℝ (Fin n))
    (Y : ℝ → EuclideanSpace ℝ (Fin n)) (Z : ℝ → EuclideanSpace ℝ (Fin m))
    (ζz : EuclideanSpace ℝ (Fin m))
    (φyBar : ℝ → EuclideanSpace ℝ (Fin n)) (φzBar : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  inner ℝ (φyBar 0) (y0 - Y 0) +
    l2TimeInner 0 T φyBar (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
    l2TimeInner 0 T φzBar (fun t ↦ g (Y t) t) -
    inner ℝ ((hessenbergFDerivY g (Y T) T).adjoint
      (Ring.inverse (((daeFDerivZ f (Y T) (Z T) T).adjoint).comp
        ((hessenbergFDerivY g (Y T) T).adjoint)) ζz))
      (f (Y T) (Z T) T - deriv Y T) -
    inner ℝ (Ring.inverse (((daeFDerivZ f (Y T) (Z T) T).adjoint).comp
        ((hessenbergFDerivY g (Y T) T).adjoint)) ζz)
      (deriv (fun t ↦ g (Y t) t) T)

/-- Definitional formula for `adjointDAEEstimateIndex2Terminal`. -/
theorem adjointDAEEstimateIndex2Terminal_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (T : ℝ) (y0 : EuclideanSpace ℝ (Fin n))
    (Y : ℝ → EuclideanSpace ℝ (Fin n)) (Z : ℝ → EuclideanSpace ℝ (Fin m))
    (ζz : EuclideanSpace ℝ (Fin m))
    (φyBar : ℝ → EuclideanSpace ℝ (Fin n)) (φzBar : ℝ → EuclideanSpace ℝ (Fin m)) :
    adjointDAEEstimateIndex2Terminal f g T y0 Y Z ζz φyBar φzBar =
      inner ℝ (φyBar 0) (y0 - Y 0) +
        l2TimeInner 0 T φyBar (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T φzBar (fun t ↦ g (Y t) t) -
        inner ℝ ((hessenbergFDerivY g (Y T) T).adjoint
          (Ring.inverse (((daeFDerivZ f (Y T) (Z T) T).adjoint).comp
            ((hessenbergFDerivY g (Y T) T).adjoint)) ζz))
          (f (Y T) (Z T) T - deriv Y T) -
        inner ℝ (Ring.inverse (((daeFDerivZ f (Y T) (Z T) T).adjoint).comp
            ((hessenbergFDerivY g (Y T) T).adjoint)) ζz)
          (deriv (fun t ↦ g (Y t) t) T) := rfl

@[simp, grind =] theorem adjointDAEEstimateIndex2Terminal_zero_ζz
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (T : ℝ) (y0 : EuclideanSpace ℝ (Fin n))
    (Y : ℝ → EuclideanSpace ℝ (Fin n)) (Z : ℝ → EuclideanSpace ℝ (Fin m))
    (φyBar : ℝ → EuclideanSpace ℝ (Fin n)) (φzBar : ℝ → EuclideanSpace ℝ (Fin m)) :
    adjointDAEEstimateIndex2Terminal f g T y0 Y Z 0 φyBar φzBar =
      adjointDAEEstimateInterval f (fun u _ t ↦ g u t) T y0 Y Z φyBar φzBar := by
  simp [adjointDAEEstimateIndex2Terminal_def, adjointDAEEstimateInterval_def]

/-- Index-reduced adjoint ODE error estimator functional evaluating
`\label{eq:err_commulative_diff_vari}` and `\label{eq:err_terminal_diff_vari}` at approximate
adjoint ODE trajectories `(\overline{\nu}^{(y)}, \overline{\nu}^{(z)})`. -/
noncomputable def adjointODEEstimate
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
    (T : ℝ) (y0 : EuclideanSpace ℝ (Fin n)) (z0 : EuclideanSpace ℝ (Fin m))
    (Y : ℝ → EuclideanSpace ℝ (Fin n)) (Z : ℝ → EuclideanSpace ℝ (Fin m))
    (νyBar : ℝ → EuclideanSpace ℝ (Fin n)) (νzBar : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  inner ℝ (νyBar 0) (y0 - Y 0) + inner ℝ (νzBar 0) (z0 - Z 0) +
    l2TimeInner 0 T νyBar (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
    l2TimeInner 0 T νzBar (fun t ↦ h (Y t) (Z t) t - deriv Z t)

/-- Definitional formula for `adjointODEEstimate`. -/
theorem adjointODEEstimate_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
    (T : ℝ) (y0 : EuclideanSpace ℝ (Fin n)) (z0 : EuclideanSpace ℝ (Fin m))
    (Y : ℝ → EuclideanSpace ℝ (Fin n)) (Z : ℝ → EuclideanSpace ℝ (Fin m))
    (νyBar : ℝ → EuclideanSpace ℝ (Fin n)) (νzBar : ℝ → EuclideanSpace ℝ (Fin m)) :
    adjointODEEstimate f h T y0 z0 Y Z νyBar νzBar =
      inner ℝ (νyBar 0) (y0 - Y 0) + inner ℝ (νzBar 0) (z0 - Z 0) +
        l2TimeInner 0 T νyBar (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T νzBar (fun t ↦ h (Y t) (Z t) t - deriv Z t) := rfl

/-! ### 3. Effectivity Ratio & Exact Recovery Theorems -/

/-- Effectivity ratio `\mathrm{Effectivity\ Ratio} = \mathrm{Error\ Estimate} /
\mathrm{Reference\ Error}`. -/
noncomputable def effectivityRatio (est ref : ℝ) : ℝ := est / ref

/-- Definitional formula for `effectivityRatio`. -/
theorem effectivityRatio_def (est ref : ℝ) : effectivityRatio est ref = est / ref := rfl

/-- Multiplying `effectivityRatio est ref` by a nonzero reference error `ref` recovers `est`. -/
theorem effectivityRatio_mul_eq {est ref : ℝ} (href : ref ≠ 0) :
    effectivityRatio est ref * ref = est := div_mul_cancel₀ est href

/-- When the error estimate equals a nonzero reference error, the effectivity ratio equals `1`. -/
theorem effectivityRatio_self {ref : ℝ} (href : ref ≠ 0) :
    effectivityRatio ref ref = 1 := div_self href

/-- Exact recovery (`effectivityRatio = 1`) for `adjointODEEstimate` on cumulative interval QoIs
when the approximate adjoint coincides with the exact adjoint ODE solution. -/
theorem effectivityRatio_adjointODEEstimate_interval_eq_one {N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hh : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ h p.1 p.2.1 p.2.2))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {νy : ℝ → EuclideanSpace ℝ (Fin n)} {νz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) T,
      deriv y t = f (y t) (z t) t ∧ deriv z t = h (y t) (z t) t)
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hZ_c1 : ∀ k : Fin N, ∃ dZ : ℝ → EuclideanSpace ℝ (Fin m),
      ContinuousOn dZ (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Z (dZ t) t)
    (hψy_cont : ContinuousOn ψy (Set.Icc 0 T)) (hψz_cont : ContinuousOn ψz (Set.Icc 0 T))
    (hνy_cont : ContinuousOn νy (Set.Icc 0 T)) (hνz_cont : ContinuousOn νz (Set.Icc 0 T))
    (hνy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νy t)
    (hνz_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νz t)
    (hadj : IsPiecewiseAdjointODESol f h T nodes y Y z Z ψy ψz νy νz)
    (hνyT : νy T = 0) (hνzT : νz T = 0)
    (herr : qoiIntervalError T ψy ψz y Y z Z ≠ 0) :
    effectivityRatio (adjointODEEstimate f h T (y 0) (z 0) Y Z νy νz)
      (qoiIntervalError T ψy ψz y Y z Z) = 1 := by
  have heq := adjoint_ode_qoiInterval_error hf hh hy_diff hz_diff hode hY_cont hZ_cont
    hY_c1 hZ_c1 hψy_cont hψz_cont hνy_cont hνz_cont hνy_diff hνz_diff hadj hνyT hνzT
  rw [adjointODEEstimate_def, ← heq]
  exact effectivityRatio_self herr

/-- Exact recovery (`effectivityRatio = 1`) for `adjointODEEstimate` on terminal QoIs when the
approximate adjoint coincides with the exact adjoint ODE solution. -/
theorem effectivityRatio_adjointODEEstimate_terminal_eq_one {N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hh : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ h p.1 p.2.1 p.2.2))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {νy : ℝ → EuclideanSpace ℝ (Fin n)} {νz : ℝ → EuclideanSpace ℝ (Fin m)}
    {ζy : EuclideanSpace ℝ (Fin n)} {ζz : EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) T,
      deriv y t = f (y t) (z t) t ∧ deriv z t = h (y t) (z t) t)
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hZ_c1 : ∀ k : Fin N, ∃ dZ : ℝ → EuclideanSpace ℝ (Fin m),
      ContinuousOn dZ (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Z (dZ t) t)
    (hνy_cont : ContinuousOn νy (Set.Icc 0 T)) (hνz_cont : ContinuousOn νz (Set.Icc 0 T))
    (hνy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νy t)
    (hνz_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νz t)
    (hadj : IsPiecewiseAdjointODESol f h T nodes y Y z Z (fun _ ↦ 0) (fun _ ↦ 0) νy νz)
    (hνyT : νy T = ζy) (hνzT : νz T = ζz)
    (herr : qoiTerminalError T ζy ζz y Y z Z ≠ 0) :
    effectivityRatio (adjointODEEstimate f h T (y 0) (z 0) Y Z νy νz)
      (qoiTerminalError T ζy ζz y Y z Z) = 1 := by
  have heq := adjoint_ode_qoiTerminal_error hf hh hy_diff hz_diff hode hY_cont hZ_cont
    hY_c1 hZ_c1 hνy_cont hνz_cont hνy_diff hνz_diff hadj hνyT hνzT
  rw [adjointODEEstimate_def, ← heq]
  exact effectivityRatio_self herr

private theorem continuousOn_secantBarFst' {k : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    (hF : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2))
    {T : ℝ} {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hY : ContinuousOn Y (Set.Icc 0 T))
    (hz : ContinuousOn z (Set.Icc 0 T)) (hZ : ContinuousOn Z (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ secantBarFst F y Y z Z t) (Set.Icc 0 T) :=
  continuousOn_secantBarFst_on isOpen_univ hF.contDiffOn hy hY hz hZ
    fun _ _ _ _ ↦ Set.mem_univ _

private theorem intervalIntegrable_Icc_of_eq_on_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (heq : ∀ t ∈ Set.Ioo a b, f t = g t) :
    IntervalIntegrable f volume a b := by
  refine (hg.intervalIntegrable_of_Icc hab).congr_uIoo ?_
  rw [Set.uIoo_of_le hab]; exact fun t ht ↦ (heq t ht).symm

private theorem adjointDAEEstimateInterval_eq_qoiIntervalError_sub_terminal {N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hsol : IsSemiExplicitDAESol f g T y z)
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hψy_cont : ContinuousOn ψy (Set.Icc 0 T)) (hψz_cont : ContinuousOn ψz (Set.Icc 0 T))
    (hφy_cont : ContinuousOn φy (Set.Icc 0 T)) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hφy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ φy t)
    (hadj : IsPiecewiseAdjointDAESol f g T nodes y Y z Z ψy ψz φy φz) :
    qoiIntervalError T ψy ψz y Y z Z =
      adjointDAEEstimateInterval f g T (y 0) Y Z φy φz - inner ℝ (φy T) (y T - Y T) := by
  obtain ⟨hnodes, h0, hlast, hadj_eq⟩ := hadj
  have hmono : Monotone nodes := Fin.monotone_iff_le_succ.mpr hnodes
  have hT_nonneg : 0 ≤ T := by linarith [h0 ▸ hlast ▸ hmono (Fin.zero_le (Fin.last N))]
  rcases eq_or_lt_of_le hT_nonneg with rfl | hT
  · simp [qoiIntervalError_def, adjointDAEEstimateInterval_def, l2TimeInner_def]
  have hsub_Icc : ∀ k : Fin N, Set.Icc (nodes k.castSucc) (nodes k.succ) ⊆ Set.Icc 0 T :=
    fun k t ht ↦ ⟨by linarith [h0 ▸ hmono (Fin.zero_le k.castSucc), ht.1],
      by linarith [hlast ▸ hmono (Fin.le_last k.succ), ht.2]⟩
  have hy_cont : ContinuousOn y (Set.Icc 0 T) :=
    fun t ht ↦ (DifferentiableAt.continuousAt (hy_diff t ht)).continuousWithinAt
  have hfy_cont : ContinuousOn (fun t ↦ (secantBarFst f y Y z Z t).adjoint (φy t)) (Set.Icc 0 T) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv.continuous.comp_continuousOn
      (continuousOn_secantBarFst' hf hy_cont hY_cont hz_cont hZ_cont)).clm_apply hφy_cont
  have hgy_cont : ContinuousOn (fun t ↦ (secantBarFst g y Y z Z t).adjoint (φz t)) (Set.Icc 0 T) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin m))).toContinuousLinearEquiv.continuous.comp_continuousOn
      (continuousOn_secantBarFst' hg hy_cont hY_cont hz_cont hZ_cont)).clm_apply hφz_cont
  have hint_φy : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume (nodes k.castSucc) (nodes k.succ) :=
    fun k ↦ intervalIntegrable_Icc_of_eq_on_Ioo (hnodes k)
      ((((hfy_cont.add hgy_cont).add hψy_cont).mono (hsub_Icc k)).inner
        ((hy_cont.sub hY_cont).mono (hsub_Icc k)))
      (fun t ht ↦ by simp only [Pi.add_apply, Pi.sub_apply, (hadj_eq k t ht).1])
  have hint_Y : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume (nodes k.castSucc) (nodes k.succ) :=
    fun k ↦ by
      obtain ⟨dY, hdY_cont, hdY_eq⟩ := hY_c1 k
      exact intervalIntegrable_Icc_of_eq_on_Ioo (hnodes k)
        ((hφy_cont.mono (hsub_Icc k)).inner hdY_cont)
        (fun t ht ↦ by rw [(hdY_eq t ht).deriv])
  have hψy_int : IntervalIntegrable (fun t ↦ inner ℝ (y t - Y t) (ψy t)) volume 0 T :=
    ((hy_cont.sub hY_cont).inner hψy_cont).intervalIntegrable_of_Icc hT.le
  have hψz_int : IntervalIntegrable (fun t ↦ inner ℝ (z t - Z t) (ψz t)) volume 0 T :=
    ((hz_cont.sub hZ_cont).inner hψz_cont).intervalIntegrable_of_Icc hT.le
  have hlem := adjoint_dae_qoiInterval_error_lemma hT nodes hf hg hy_cont hz_cont hY_cont hZ_cont
    hφy_cont hφz_cont (fun t ht ↦ hy_diff t ⟨ht.1.le, ht.2.le⟩)
    (fun k t ht ↦ (let ⟨_, _, hd⟩ := hY_c1 k; (hd t ht).differentiableAt))
    hφy_diff hψy_int hψz_int hint_φy hint_Y hsol ⟨hnodes, h0, hlast, hadj_eq⟩
  rw [hlem, adjointDAEEstimateInterval_def]
  ring

/-- Exact recovery (`effectivityRatio = 1`) for `adjointDAEEstimateInterval` when the approximate
adjoint coincides with the exact adjoint DAE solution (`\phi^{(y)}(T) = 0`). -/
theorem effectivityRatio_adjointDAEEstimateInterval_eq_one {N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hsol : IsSemiExplicitDAESol f g T y z)
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hψy_cont : ContinuousOn ψy (Set.Icc 0 T)) (hψz_cont : ContinuousOn ψz (Set.Icc 0 T))
    (hφy_cont : ContinuousOn φy (Set.Icc 0 T)) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hφy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ φy t)
    (hadj : IsPiecewiseAdjointDAESol f g T nodes y Y z Z ψy ψz φy φz)
    (hφyT : φy T = 0) (herr : qoiIntervalError T ψy ψz y Y z Z ≠ 0) :
    effectivityRatio (adjointDAEEstimateInterval f g T (y 0) Y Z φy φz)
      (qoiIntervalError T ψy ψz y Y z Z) = 1 := by
  have heq := adjointDAEEstimateInterval_eq_qoiIntervalError_sub_terminal hf hg hy_diff hz_cont
    hsol hY_cont hZ_cont hY_c1 hψy_cont hψz_cont hφy_cont hφz_cont hφy_diff hadj
  rw [hφyT, inner_zero_left, sub_zero] at heq
  rw [← heq]
  exact effectivityRatio_self herr

/-- Exact recovery (`effectivityRatio = 1`) for `adjointDAEEstimateIndex1Terminal` when the
approximate adjoint coincides with the exact semi-explicit index-1 terminal adjoint DAE solution. -/
theorem effectivityRatio_adjointDAEEstimateIndex1Terminal_eq_one {N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    {ζy : EuclideanSpace ℝ (Fin n)} {ζz : EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hsol : IsSemiExplicitDAESol f g T y z)
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hφy_cont : ContinuousOn φy (Set.Icc 0 T)) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hφy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ φy t)
    (hadj : IsPiecewiseAdjointDAESol f g T nodes y Y z Z (fun _ ↦ 0) (fun _ ↦ 0) φy φz)
    (hunit : IsUnit (secantBarSnd g y Y z Z T)) (hgYT : g (Y T) (Z T) T = 0)
    (hφyT : φy T = ζy - (secantBarFst g y Y z Z T).adjoint
      (Ring.inverse ((secantBarSnd g y Y z Z T).adjoint) ζz))
    (herr : qoiTerminalError T ζy ζz y Y z Z ≠ 0) :
    effectivityRatio (adjointDAEEstimateIndex1Terminal f g T (y 0) Y Z φy φz)
      (qoiTerminalError T ζy ζz y Y z Z) = 1 := by
  have hT_mem : T ∈ Set.Icc (0 : ℝ) T := by
    obtain ⟨hnodes, h0, hlast, _⟩ := hadj
    have hmono := Fin.monotone_iff_le_succ.mpr hnodes
    exact ⟨by linarith [h0 ▸ hlast ▸ hmono (Fin.zero_le (Fin.last N))], le_rfl⟩
  have heq := adjointDAEEstimateInterval_eq_qoiIntervalError_sub_terminal hf hg hy_diff hz_cont
    hsol hY_cont hZ_cont hY_c1 continuousOn_const continuousOn_const
    hφy_cont hφz_cont hφy_diff hadj
  rw [qoiIntervalError_zero_ψy, l2TimeInner_zero_right] at heq
  have hgT : ContDiff ℝ 1 (Function.uncurry (fun u v ↦ g u v T)) :=
    hg.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  have hsec := secantBarFst_add_secantBarSnd_apply_sub_of_contDiff hgT y Y z Z
  rw [(hsol T hT_mem).2, hgYT, sub_self] at hsec
  have hgy_sub : secantBarFst g y Y z Z T (y T - Y T) = -secantBarSnd g y Y z Z T (z T - Z T) :=
    eq_neg_of_add_eq_zero_left hsec
  have hu_adj : IsUnit ((secantBarSnd g y Y z Z T).adjoint) := (isUnit_adjoint_iff _).mpr hunit
  have hinv_z : (secantBarSnd g y Y z Z T).adjoint
      (Ring.inverse ((secantBarSnd g y Y z Z T).adjoint) ζz) = ζz :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu_adj) ζz
  have hbc : inner ℝ (φy T) (y T - Y T) = qoiTerminalError T ζy ζz y Y z Z := by
    rw [hφyT, inner_sub_left, ContinuousLinearMap.adjoint_inner_left, hgy_sub, inner_neg_right,
      sub_neg_eq_add, ← ContinuousLinearMap.adjoint_inner_left, hinv_z, qoiTerminalError_def,
      real_inner_comm (y T - Y T) ζy, real_inner_comm (z T - Z T) ζz]
  have hest : adjointDAEEstimateIndex1Terminal f g T (y 0) Y Z φy φz =
      qoiTerminalError T ζy ζz y Y z Z := by
    rw [adjointDAEEstimateIndex1Terminal_def, ← adjointDAEEstimateInterval_def]; linarith
  rw [hest]
  exact effectivityRatio_self herr

/-- Exact recovery (`effectivityRatio = 1`) for `adjointDAEEstimateInterval` on Hessenberg index-2
cumulative interval QoIs under the hypotheses of `adjoint_dae_index2_qoiInterval_error`. -/
theorem effectivityRatio_adjointDAEEstimateIndex2Interval_eq_one {N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T) (nodes : Fin (N + 1) → ℝ)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hφy_cont : ContinuousOn φy (Set.Icc 0 T)) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hy_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hY_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ Y t)
    (hφy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ φy t)
    (hψy_int : IntervalIntegrable (fun t ↦ inner ℝ (y t - Y t) (ψy t)) volume 0 T)
    (hψz_int : IntervalIntegrable (fun t ↦ inner ℝ (z t - Z t) (ψz t)) volume 0 T)
    (hφy_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hY_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hsol : IsHessenbergDAESol f g T y z)
    (hadj : IsPiecewiseAdjointDAESol f (fun u _ t ↦ g u t) T nodes y Y z Z ψy ψz φy φz)
    (hgYT : g (Y T) T = 0)
    (hφyT : φy T = -(secantBarHessenberg g y Y T).adjoint
      (Ring.inverse (((secantBarSnd f y Y z Z T).adjoint).comp
        ((secantBarHessenberg g y Y T).adjoint)) (ψz T)))
    (herr : qoiIntervalError T ψy ψz y Y z Z ≠ 0) :
    effectivityRatio (adjointDAEEstimateInterval f (fun u _ t ↦ g u t) T (y 0) Y Z φy φz)
      (qoiIntervalError T ψy ψz y Y z Z) = 1 := by
  have heq := adjoint_dae_index2_qoiInterval_error hT nodes hf hg hy_cont hz_cont hY_cont hZ_cont
    hφy_cont hφz_cont hy_diff hY_diff hφy_diff hψy_int hψz_int hφy_int hY_int hsol hadj hgYT hφyT
  rw [adjointDAEEstimateInterval_def, ← heq]
  exact effectivityRatio_self herr

/-- Exact recovery (`effectivityRatio = 1`) for `adjointDAEEstimateInterval` on Hessenberg index-2
differential-only terminal QoIs under the hypotheses of `adjoint_dae_index2_qoiTerminal_diff_only`.
-/
theorem effectivityRatio_adjointDAEEstimateIndex2Terminal_diff_only_eq_one {N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T) (nodes : Fin (N + 1) → ℝ)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (ζy : EuclideanSpace ℝ (Fin n))
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hφy_cont : ContinuousOn φy (Set.Icc 0 T)) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hy_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hY_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ Y t)
    (hφy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ φy t)
    (hφy_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hY_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hsol : IsHessenbergDAESol f g T y z)
    (hadj : IsPiecewiseAdjointDAESol f (fun u _ t ↦ g u t) T nodes y Y z Z
      (fun _ ↦ 0) (fun _ ↦ 0) φy φz)
    (hgYT : g (Y T) T = 0)
    (hφyT : φy T = (hessenbergProjector f g y Y z Z T).adjoint ζy)
    (herr : qoiTerminalError T ζy 0 y Y z Z ≠ 0) :
    effectivityRatio (adjointDAEEstimateInterval f (fun u _ t ↦ g u t) T (y 0) Y Z φy φz)
      (qoiTerminalError T ζy 0 y Y z Z) = 1 := by
  have heq := adjoint_dae_index2_qoiTerminal_diff_only hT nodes hf hg ζy hy_cont hz_cont hY_cont
    hZ_cont hφy_cont hφz_cont hy_diff hY_diff hφy_diff hφy_int hY_int hsol hadj hgYT hφyT
  rw [adjointDAEEstimateInterval_def, ← heq]
  exact effectivityRatio_self herr

section SecantAffineBridge

/-- When `F(·, ·, t)` is jointly affine, `secantBarFst` equals the pointwise Jacobian
`daeFDerivY F (Y t) (Z t) t` identically for arbitrary `y, Y, z, Z`. -/
theorem secantBarFst_eq_daeFDerivY_of_affine {k : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    {t : ℝ} {L₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    {L₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    {c : EuclideanSpace ℝ (Fin k)}
    (haff : ∀ u v, F u v t = L₁ u + L₂ v + c)
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m)) :
    secantBarFst F y Y z Z t = daeFDerivY F (Y t) (Z t) t := by
  have h1 : (fun u v ↦ F u v t) = fun u v ↦ L₁ u + L₂ v + c :=
    funext fun u ↦ funext fun v ↦ haff u v
  have h2 : (fun u ↦ F u (Z t) t) = fun u ↦ L₁ u + (L₂ (Z t) + c) :=
    funext fun u ↦ by rw [haff u (Z t), add_assoc]
  rw [secantBarFst_def, daeFDerivY_def, h1, h2, secantFDerivFst_affine]
  exact ((L₁.hasFDerivAt (x := Y t)).add_const (L₂ (Z t) + c)).fderiv.symm

/-- When `F(·, ·, t)` is jointly affine, `secantBarSnd` equals the pointwise Jacobian
`daeFDerivZ F (Y t) (Z t) t` identically for arbitrary `y, Y, z, Z`. -/
theorem secantBarSnd_eq_daeFDerivZ_of_affine {k : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    {t : ℝ} {L₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    {L₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    {c : EuclideanSpace ℝ (Fin k)}
    (haff : ∀ u v, F u v t = L₁ u + L₂ v + c)
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m)) :
    secantBarSnd F y Y z Z t = daeFDerivZ F (Y t) (Z t) t := by
  have h1 : (fun u v ↦ F u v t) = fun u v ↦ L₁ u + L₂ v + c :=
    funext fun u ↦ funext fun v ↦ haff u v
  have h2 : (fun v ↦ F (Y t) v t) = fun v ↦ (L₁ (Y t) + c) + L₂ v :=
    funext fun v ↦ by rw [haff (Y t) v]; abel
  rw [secantBarSnd_def, daeFDerivZ_def, h1, h2, secantFDerivSnd_affine]
  exact ((L₂.hasFDerivAt (x := Z t)).const_add (L₁ (Y t) + c)).fderiv.symm

/-- When `g(·, t)` is affine, `secantBarHessenberg` equals the pointwise Jacobian
`hessenbergFDerivY g (Y t) t` identically for arbitrary `y, Y`. -/
theorem secantBarHessenberg_eq_hessenbergFDerivY_of_affine
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {t : ℝ} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin m)}
    (haff : ∀ u, g u t = L u + c)
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) :
    secantBarHessenberg g y Y t = hessenbergFDerivY g (Y t) t := by
  have h1 : (fun u ↦ g u t) = fun u ↦ L u + c := funext haff
  rw [secantBarHessenberg_def, hessenbergFDerivY_def, h1, secantFDeriv_affine]
  exact ((L.hasFDerivAt (x := Y t)).add_const c).fderiv.symm

end SecantAffineBridge

/-- Secant-to-Jacobian bridge lemma for Hessenberg index-2 terminal QoIs: when the terminal
secant operators `secantBarSnd f` and `secantBarHessenberg g` coincide with the pointwise
Jacobians at `(Y T, Z T, T)`, `adjointDAEEstimateIndex2Terminal` equals `qoiTerminalError`
without requiring `y T = Y T` or `z T = Z T`. -/
theorem adjointDAEEstimateIndex2Terminal_eq_qoiTerminalError {N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T) (nodes : Fin (N + 1) → ℝ)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (ζy : EuclideanSpace ℝ (Fin n)) (ζz : EuclideanSpace ℝ (Fin m))
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hφy_cont : ContinuousOn φy (Set.Icc 0 T)) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hY_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ Y t)
    (hY_diffT : DifferentiableAt ℝ Y T)
    (hgy_diffT : DifferentiableAt ℝ (fun s ↦ secantBarHessenberg g y Y s) T)
    (hφy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ φy t)
    (hφy_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hY_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hsol : IsHessenbergDAESol f g T y z)
    (hadj : IsPiecewiseAdjointDAESol f (fun u _ t ↦ g u t) T nodes y Y z Z
      (fun _ ↦ 0) (fun _ ↦ 0) φy φz)
    (hunitT : IsUnit ((secantBarHessenberg g y Y T).comp (secantBarSnd f y Y z Z T)))
    (hgYT : g (Y T) T = 0)
    (hφyT : φy T = (hessenbergProjector f g y Y z Z T).adjoint
      (ζy -
        (secantBarFst f y Y z Z T).adjoint ((secantBarHessenberg g y Y T).adjoint
          (Ring.inverse (((secantBarSnd f y Y z Z T).adjoint).comp
            ((secantBarHessenberg g y Y T).adjoint)) ζz)) -
        deriv (fun t ↦ (secantBarHessenberg g y Y t).adjoint) T
          (Ring.inverse (((secantBarSnd f y Y z Z T).adjoint).comp
            ((secantBarHessenberg g y Y T).adjoint)) ζz)))
    (hsec_fz : secantBarSnd f y Y z Z T = daeFDerivZ f (Y T) (Z T) T)
    (hsec_gy : secantBarHessenberg g y Y T = hessenbergFDerivY g (Y T) T) :
    adjointDAEEstimateIndex2Terminal f g T (y 0) Y Z ζz φy φz =
      qoiTerminalError T ζy ζz y Y z Z := by
  have heq := adjoint_dae_index2_qoiTerminal_error hT nodes hf hg ζy ζz hy_cont hz_cont hY_cont
    hZ_cont hφy_cont hφz_cont hy_diff hY_diff hY_diffT hgy_diffT hφy_diff hφy_int hY_int hsol
    hadj hunitT hgYT hφyT
  dsimp only at heq
  rw [adjointDAEEstimateIndex2Terminal_def, ← hsec_fz, ← hsec_gy, ← heq]

/-- Exact recovery (`effectivityRatio = 1`) for `adjointDAEEstimateIndex2Terminal` on Hessenberg
index-2 terminal QoIs when the terminal secant operators coincide with the `(Y T, Z T)`-linearized
Jacobians. -/
theorem effectivityRatio_adjointDAEEstimateIndex2Terminal_eq_one {N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T) (nodes : Fin (N + 1) → ℝ)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (ζy : EuclideanSpace ℝ (Fin n)) (ζz : EuclideanSpace ℝ (Fin m))
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hφy_cont : ContinuousOn φy (Set.Icc 0 T)) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hY_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ Y t)
    (hY_diffT : DifferentiableAt ℝ Y T)
    (hgy_diffT : DifferentiableAt ℝ (fun s ↦ secantBarHessenberg g y Y s) T)
    (hφy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ φy t)
    (hφy_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hY_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hsol : IsHessenbergDAESol f g T y z)
    (hadj : IsPiecewiseAdjointDAESol f (fun u _ t ↦ g u t) T nodes y Y z Z
      (fun _ ↦ 0) (fun _ ↦ 0) φy φz)
    (hunitT : IsUnit ((secantBarHessenberg g y Y T).comp (secantBarSnd f y Y z Z T)))
    (hgYT : g (Y T) T = 0)
    (hφyT : φy T = (hessenbergProjector f g y Y z Z T).adjoint
      (ζy -
        (secantBarFst f y Y z Z T).adjoint ((secantBarHessenberg g y Y T).adjoint
          (Ring.inverse (((secantBarSnd f y Y z Z T).adjoint).comp
            ((secantBarHessenberg g y Y T).adjoint)) ζz)) -
        deriv (fun t ↦ (secantBarHessenberg g y Y t).adjoint) T
          (Ring.inverse (((secantBarSnd f y Y z Z T).adjoint).comp
            ((secantBarHessenberg g y Y T).adjoint)) ζz)))
    (hsec_fz : secantBarSnd f y Y z Z T = daeFDerivZ f (Y T) (Z T) T)
    (hsec_gy : secantBarHessenberg g y Y T = hessenbergFDerivY g (Y T) T)
    (herr : qoiTerminalError T ζy ζz y Y z Z ≠ 0) :
    effectivityRatio (adjointDAEEstimateIndex2Terminal f g T (y 0) Y Z ζz φy φz)
      (qoiTerminalError T ζy ζz y Y z Z) = 1 := by
  rw [adjointDAEEstimateIndex2Terminal_eq_qoiTerminalError hT nodes hf hg ζy ζz hy_cont hz_cont
    hY_cont hZ_cont hφy_cont hφz_cont hy_diff hY_diff hY_diffT hgy_diffT hφy_diff hφy_int hY_int
    hsol hadj hunitT hgYT hφyT hsec_fz hsec_gy]
  exact effectivityRatio_self herr

/-- Affine Hessenberg index-2 specialization of
`effectivityRatio_adjointDAEEstimateIndex2Terminal_eq_one` formulated purely in terms of the
`(Y, Z)`-linearized Jacobians (`daeFDerivY`, `daeFDerivZ`, `hessenbergFDerivY`). -/
theorem effectivityRatio_adjointDAEEstimateIndex2Terminal_of_affine_eq_one {N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T) (nodes : Fin (N + 1) → ℝ)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    {L₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {L₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {cf : EuclideanSpace ℝ (Fin n)}
    (hf_aff : ∀ u v, f u v T = L₁ u + L₂ v + cf)
    {Lg : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {cg : ℝ → EuclideanSpace ℝ (Fin m)}
    (hg_aff : ∀ u t, g u t = Lg t u + cg t)
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (ζy : EuclideanSpace ℝ (Fin n)) (ζz : EuclideanSpace ℝ (Fin m))
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hφy_cont : ContinuousOn φy (Set.Icc 0 T)) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hY_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ Y t)
    (hY_diffT : DifferentiableAt ℝ Y T)
    (hgy_diffT : DifferentiableAt ℝ (fun s ↦ hessenbergFDerivY g (Y s) s) T)
    (hφy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ φy t)
    (hφy_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hY_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hsol : IsHessenbergDAESol f g T y z)
    (hadj : IsPiecewiseAdjointDAESol f (fun u _ t ↦ g u t) T nodes y Y z Z
      (fun _ ↦ 0) (fun _ ↦ 0) φy φz)
    (hunitT : IsUnit ((hessenbergFDerivY g (Y T) T).comp (daeFDerivZ f (Y T) (Z T) T)))
    (hgYT : g (Y T) T = 0)
    (hφyT : φy T =
      (obliqueProjector (hessenbergFDerivY g (Y T) T) (daeFDerivZ f (Y T) (Z T) T)).adjoint
        (ζy -
          (daeFDerivY f (Y T) (Z T) T).adjoint ((hessenbergFDerivY g (Y T) T).adjoint
            (Ring.inverse (((daeFDerivZ f (Y T) (Z T) T).adjoint).comp
              ((hessenbergFDerivY g (Y T) T).adjoint)) ζz)) -
          deriv (fun t ↦ (hessenbergFDerivY g (Y t) t).adjoint) T
            (Ring.inverse (((daeFDerivZ f (Y T) (Z T) T).adjoint).comp
              ((hessenbergFDerivY g (Y T) T).adjoint)) ζz)))
    (herr : qoiTerminalError T ζy ζz y Y z Z ≠ 0) :
    effectivityRatio (adjointDAEEstimateIndex2Terminal f g T (y 0) Y Z ζz φy φz)
      (qoiTerminalError T ζy ζz y Y z Z) = 1 := by
  have hsec_fy : secantBarFst f y Y z Z T = daeFDerivY f (Y T) (Z T) T :=
    secantBarFst_eq_daeFDerivY_of_affine hf_aff y Y z Z
  have hsec_fz : secantBarSnd f y Y z Z T = daeFDerivZ f (Y T) (Z T) T :=
    secantBarSnd_eq_daeFDerivZ_of_affine hf_aff y Y z Z
  have hsec_gy_all : ∀ s, secantBarHessenberg g y Y s = hessenbergFDerivY g (Y s) s := fun s ↦
    secantBarHessenberg_eq_hessenbergFDerivY_of_affine (fun u ↦ hg_aff u s) y Y
  have hsec_gy : secantBarHessenberg g y Y T = hessenbergFDerivY g (Y T) T := hsec_gy_all T
  have hgy_diffT' : DifferentiableAt ℝ (fun s ↦ secantBarHessenberg g y Y s) T := by
    simpa only [funext hsec_gy_all] using hgy_diffT
  have hunitT' : IsUnit ((secantBarHessenberg g y Y T).comp (secantBarSnd f y Y z Z T)) := by
    rwa [hsec_gy, hsec_fz]
  have hφyT' : φy T = (hessenbergProjector f g y Y z Z T).adjoint
      (ζy -
        (secantBarFst f y Y z Z T).adjoint ((secantBarHessenberg g y Y T).adjoint
          (Ring.inverse (((secantBarSnd f y Y z Z T).adjoint).comp
            ((secantBarHessenberg g y Y T).adjoint)) ζz)) -
        deriv (fun t ↦ (secantBarHessenberg g y Y t).adjoint) T
          (Ring.inverse (((secantBarSnd f y Y z Z T).adjoint).comp
            ((secantBarHessenberg g y Y T).adjoint)) ζz)) := by
    have hderiv_eq : deriv (fun t ↦ (secantBarHessenberg g y Y t).adjoint) T =
        deriv (fun t ↦ (hessenbergFDerivY g (Y t) t).adjoint) T := by
      congr 1; exact funext fun t ↦ congrArg ContinuousLinearMap.adjoint (hsec_gy_all t)
    rwa [hessenbergProjector_def, hsec_fy, hsec_fz, hsec_gy, hderiv_eq]
  exact effectivityRatio_adjointDAEEstimateIndex2Terminal_eq_one hT nodes hf hg ζy ζz hy_cont
    hz_cont hY_cont hZ_cont hφy_cont hφz_cont hy_diff hY_diff hY_diffT hgy_diffT' hφy_diff
    hφy_int hY_int hsol hadj hunitT' hgYT hφyT' hsec_fz hsec_gy herr

/-- Non-degenerate witness for `effectivityRatio_adjointDAEEstimateIndex2Terminal_eq_one` with
`y T ≠ Y T`, `z T ≠ Z T`, `ζy ≠ 0`, `ζz ≠ 0`, `qoiTerminalError ≠ 0`, and unit effectivity ratio. -/
theorem exists_nondegenerate_effectivityRatio_index2_terminal_eq_one :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 1))
      (y Y : ℝ → EuclideanSpace ℝ (Fin 2)) (z Z : ℝ → EuclideanSpace ℝ (Fin 1))
      (φy : ℝ → EuclideanSpace ℝ (Fin 2)) (φz : ℝ → EuclideanSpace ℝ (Fin 1))
      (ζy : EuclideanSpace ℝ (Fin 2)) (ζz : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
        f p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ 2 (Function.uncurry g) ∧
      IsHessenbergDAESol f g 1 y z ∧
      y 1 ≠ Y 1 ∧ z 1 ≠ Z 1 ∧ ζy ≠ 0 ∧ ζz ≠ 0 ∧
      qoiTerminalError 1 ζy ζz y Y z Z ≠ 0 ∧
      effectivityRatio (adjointDAEEstimateIndex2Terminal f g 1 (y 0) Y Z ζz φy φz)
        (qoiTerminalError 1 ζy ζz y Y z Z) = 1 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let u0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let π0_1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π0_2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun _ z _ ↦ (z 0) • e0 + e1
  let g : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun y _ ↦ (y 0) • u0
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • e1
  let Y : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let z : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let Z : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ u0
  let φy : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e1
  let φz : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let ζy : EuclideanSpace ℝ (Fin 2) := e1
  let ζz : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • u0
  have hf_cd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
      f p.1 p.2.1 p.2.2) :=
    ((π0_1.contDiff.comp (contDiff_fst.comp contDiff_snd)).smul contDiff_const).add contDiff_const
  have hg_cd : ContDiff ℝ 2 (Function.uncurry g) :=
    (π0_2.contDiff.comp contDiff_fst).smul contDiff_const
  have hf_aff : ∀ u v, f u v 1 = (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) u +
      (π0_1.smulRight e0) v + e1 := fun u v ↦ by simp [f, π0_1]
  have hg_aff : ∀ u t, g u t = (π0_2.smulRight u0) u + 0 := fun u t ↦ by simp [g, π0_2]
  have hsol : IsHessenbergDAESol f g 1 y z := fun t _ ↦ by
    constructor
    · have hd : HasDerivAt y ((1 : ℝ) • e1) t := (hasDerivAt_id t).smul_const e1
      rw [one_smul] at hd
      rw [hd.deriv]; simp [f, z]
    · ext i; fin_cases i; simp [g, y, e1]
  have he1_ne : e1 ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [e1] at h1
  have hu0_ne : u0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [u0] at h0
  have hζz_ne : ζz ≠ 0 := smul_ne_zero (by norm_num) hu0_ne
  have hyY_ne : y 1 ≠ Y 1 := by simpa [y, Y] using he1_ne
  have hzZ_ne : z 1 ≠ Z 1 := by simpa [z, Z] using hu0_ne.symm
  have hfz : ∀ u v t, daeFDerivZ f u v t = π0_1.smulRight e0 := fun u v _ ↦ by
    rw [daeFDerivZ_def]; exact ((π0_1.smulRight e0).hasFDerivAt.add_const e1).fderiv
  have hfy : ∀ u v t, daeFDerivY f u v t = 0 := fun u v _ ↦ by
    rw [daeFDerivY_def]; exact fderiv_const_apply _
  have hgy : ∀ u t, hessenbergFDerivY g u t = π0_2.smulRight u0 := fun u _ ↦ by
    rw [hessenbergFDerivY_def]; exact (π0_2.smulRight u0).hasFDerivAt.fderiv
  have hcomp : (hessenbergFDerivY g (Y 1) 1).comp (daeFDerivZ f (Y 1) (Z 1) 1) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [hgy, hfz]; ext w i; fin_cases i; simp [π0_1, π0_2, e0, u0]
  have hunitT : IsUnit ((hessenbergFDerivY g (Y 1) 1).comp (daeFDerivZ f (Y 1) (Z 1) 1)) :=
    hcomp ▸ isUnit_one
  have hadj : IsPiecewiseAdjointDAESol f (fun u _ t ↦ g u t) 1 ![0, 1] y Y z Z
      (fun _ ↦ 0) (fun _ ↦ 0) φy φz := by
    refine ⟨fun k ↦ by fin_cases k; norm_num, rfl, rfl, fun k t _ ↦ ?_⟩
    have hfy_sec : secantBarFst f y Y z Z t = 0 := by
      rw [secantBarFst_eq_daeFDerivY_of_affine (L₁ := 0) (L₂ := π0_1.smulRight e0) (c := e1)
        (fun u v ↦ by simp [f, π0_1]) y Y z Z, hfy]
    have hfz_sec : secantBarSnd f y Y z Z t = π0_1.smulRight e0 := by
      rw [secantBarSnd_eq_daeFDerivZ_of_affine (L₁ := 0) (L₂ := π0_1.smulRight e0) (c := e1)
        (fun u v ↦ by simp [f, π0_1]) y Y z Z, hfz]
    have hfz_adj_e1 : (π0_1.smulRight e0).adjoint e1 = 0 := by
      ext i; fin_cases i
      have hin : inner ℝ ((π0_1.smulRight e0).adjoint e1) u0 = 0 := by
        rw [ContinuousLinearMap.adjoint_inner_left]
        simp [π0_1, e0, e1, u0, PiLp.inner_apply]
      simpa [u0, PiLp.inner_apply] using hin
    simp [φy, φz, hfy_sec, hfz_sec, hfz_adj_e1]
  have hφyT : φy 1 =
      (obliqueProjector (hessenbergFDerivY g (Y 1) 1) (daeFDerivZ f (Y 1) (Z 1) 1)).adjoint
        (ζy -
          (daeFDerivY f (Y 1) (Z 1) 1).adjoint ((hessenbergFDerivY g (Y 1) 1).adjoint
            (Ring.inverse (((daeFDerivZ f (Y 1) (Z 1) 1).adjoint).comp
              ((hessenbergFDerivY g (Y 1) 1).adjoint)) ζz)) -
          deriv (fun t ↦ (hessenbergFDerivY g (Y t) t).adjoint) 1
            (Ring.inverse (((daeFDerivZ f (Y 1) (Z 1) 1).adjoint).comp
              ((hessenbergFDerivY g (Y 1) 1).adjoint)) ζz)) := by
    have hderiv_gy : deriv (fun t ↦ (hessenbergFDerivY g (Y t) t).adjoint) 1 = 0 := by
      simp_rw [hgy]; exact deriv_const _ _
    rw [hfy, hderiv_gy, map_zero, zero_apply, zero_apply,
      sub_zero, sub_zero, adjoint_obliqueProjector, obliqueProjector_apply]
    have hfz_adj_e1 : (daeFDerivZ f (Y 1) (Z 1) 1).adjoint e1 = 0 := by
      rw [hfz]; ext i; fin_cases i
      have hin : inner ℝ ((π0_1.smulRight e0).adjoint e1) u0 = 0 := by
        rw [ContinuousLinearMap.adjoint_inner_left]
        simp [π0_1, e0, e1, u0, PiLp.inner_apply]
      simpa [u0, PiLp.inner_apply] using hin
    simp [φy, ζy, hfz_adj_e1]
  have herr : qoiTerminalError 1 ζy ζz y Y z Z ≠ 0 := by
    rw [qoiTerminalError_def]
    have hval : inner ℝ (y 1 - Y 1) ζy + inner ℝ (z 1 - Z 1) ζz = -1 := by
      simp [y, Y, z, Z, ζy, ζz, e1, u0, PiLp.inner_apply]; norm_num
    rw [hval]; norm_num
  have heff := effectivityRatio_adjointDAEEstimateIndex2Terminal_of_affine_eq_one zero_lt_one
    ![0, 1] hf_cd (hg_cd.of_le (by norm_num)) hf_aff hg_aff ζy ζz
    (by fun_prop) continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const (fun _ _ ↦ by fun_prop) (fun _ _ _ ↦ differentiableAt_const _)
    (differentiableAt_const _) (by simp_rw [hgy]; exact differentiableAt_const _)
    (fun _ _ _ ↦ differentiableAt_const _) (fun _ ↦ by simp) (fun _ ↦ by simp)
    hsol hadj hunitT (by simp [g]) hφyT herr
  exact ⟨f, g, y, Y, z, Z, φy, φz, ζy, ζz, hf_cd, hg_cd, hsol, hyY_ne, hzZ_ne, he1_ne, hζz_ne,
    herr, heff⟩

end ErrorEstimates

end Papers.arxiv_2507_03712

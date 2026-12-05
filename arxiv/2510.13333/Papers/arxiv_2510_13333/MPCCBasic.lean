module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Pacaud, Armin Nurkanović, Anton
   Pozharskiy, Alexis Montoison, and Sungho Shin, "An Augmented Lagrangian Method on GPU for
   Security-Constrained AC Optimal Power Flow", arXiv:2510.13333 (v1, 2025-10-15),
   https://arxiv.org/abs/2510.13333v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.MPEC
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import Papers.arxiv_2510_13333.Recourse

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertical MPCC Foundations, Equivalent NLP/MPEC Formulations, and Constraint Degeneracy

This module establishes the foundational calculus, Lagrangian structures, equivalent nonlinear
program (NLP) and mathematical program with equilibrium constraints (MPEC) reformulations, and
topological/constraint-qualification degeneracy of vertical Mathematical Programs with
Complementarity Constraints (MPCC):

1. **Coordinate Linear Functionals and Fréchet Derivatives (`MPCC.coordCLM`,
   `MPCC.hasStrictFDerivAt_coord`, `MPCC.hasFDerivAt_coord`, `MPCC.hasFDerivAt_neg_w1_mul_w2`)**:
   exact Fréchet derivatives of coordinate projections and bilinear complementarity products on
   `VarSpace ι₀ ιₚ`.
2. **Feasibility, Lagrangians, and Equivalent NLP/MPEC Reformulations (`VerticalMPCC.IsFeasible`,
   `VerticalMPCC.mpccLagrangian`, `VerticalMPCC.nlpLagrangian`, `VerticalMPCC.toNLP`,
   `VerticalMPCC.toMPEC`)**: exact feasible-set equivalences between the vertical MPCC, its
   product-inequality NLP `P.toNLP`, and its general MPEC `P.toMPEC`, together with exact
   agreement between `nlpLagrangian` and `P.toNLP.lagrangian`.
3. **Degeneracy and Universal Failure of MFCQ (`VerticalMPCC.interior_feasibleSet_eq_empty`,
   `VerticalMPCC.intrinsicInterior_feasibleSet_eq_empty`, `VerticalMPCC.not_hasMFCQ_toNLP`,
   `VerticalMPCC.isKKTPoint_toNLP_shift_ray`, `VerticalMPCC.exists_isKKTPoint_toNLP_norm_gt`)**:
   empty interior and empty relative (intrinsic) interior of `P.feasibleSet`, universal failure of
   MFCQ for `P.toNLP` at every feasible point, KKT multiplier ray invariance, and multiplier norm
   unboundedness.

## Main declarations

- `MPCC.coordCLM`, `MPCC.hasStrictFDerivAt_coord`, `MPCC.hasFDerivAt_coord`,
  `MPCC.hasFDerivAt_neg_w1_mul_w2`.
- `MPCC.VerticalMPCC.IsFeasible`, `MPCC.VerticalMPCC.feasibleSet`,
  `MPCC.VerticalMPCC.mpccLagrangian`, `MPCC.VerticalMPCC.fderiv_mpccLagrangian`,
  `MPCC.VerticalMPCC.nlpLagrangian`, `MPCC.VerticalMPCC.NLPIneqIdx`,
  `MPCC.VerticalMPCC.toNLP`, `MPCC.VerticalMPCC.nlpLagrangian_eq_toNLP_lagrangian`,
  `MPCC.VerticalMPCC.toNLP_isFeasible_iff`, `MPCC.VerticalMPCC.toNLP_feasibleSet_eq`,
  `MPCC.VerticalMPCC.toMPEC`, `MPCC.VerticalMPCC.toMPEC_isFeasible_iff`.
- `MPCC.VerticalMPCC.interior_feasibleSet_eq_empty`,
  `MPCC.VerticalMPCC.intrinsicInterior_feasibleSet_eq_empty`,
  `MPCC.VerticalMPCC.not_hasMFCQ_toNLP`,
  `MPCC.VerticalMPCC.isKKTPoint_toNLP_shift_ray`,
  `MPCC.VerticalMPCC.exists_isKKTPoint_toNLP_norm_gt`.

## Source correspondence

- `arxiv.tex` (`arXiv:2510.13333v1`):
  - Section III-A (`\label{sec:mpcc:intro}`, `\label{eq:mpcc}` Eq. 6, Eq. 7, `\label{eq:mpccnlp}`
    Eq. 8, Eq. 9, degeneracy lines 550–554).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13333

open Set Filter
open scoped BigOperators Topology

namespace MPCC

/-! ### 1. Coordinate Linear Functionals and Fréchet Derivatives on `VarSpace` -/

section CoordCalculus

/-- Coordinate projection `w ↦ w k` on `VarSpace ι₀ ιₚ` as a continuous linear functional. -/
noncomputable def coordCLM {ι₀ ιₚ : Type*} [Fintype ι₀] [Fintype ιₚ]
    (k : VarIdx ι₀ ιₚ) : VarSpace ι₀ ιₚ →L[ℝ] ℝ :=
  have _ := Fintype.card ι₀ + Fintype.card ιₚ
  EuclideanSpace.proj k

/-- Definitional unfolding of `MPCC.coordCLM`. -/
theorem coordCLM_def {ι₀ ιₚ : Type*} [Fintype ι₀] [Fintype ιₚ] (k : VarIdx ι₀ ιₚ) :
    coordCLM k = (EuclideanSpace.proj k : VarSpace ι₀ ιₚ →L[ℝ] ℝ) := rfl

@[simp, grind =] theorem coordCLM_apply {ι₀ ιₚ : Type*} [Fintype ι₀] [Fintype ιₚ]
    (k : VarIdx ι₀ ιₚ) (w : VarSpace ι₀ ιₚ) :
    coordCLM k w = w k := rfl

/-- Exact strict Fréchet derivative of the coordinate projection `w ↦ w k` on `VarSpace ι₀ ιₚ`. -/
theorem hasStrictFDerivAt_coord {ι₀ ιₚ : Type*} [Fintype ι₀] [Fintype ιₚ]
    (k : VarIdx ι₀ ιₚ) (w : VarSpace ι₀ ιₚ) :
    HasStrictFDerivAt (fun v : VarSpace ι₀ ιₚ ↦ v k) (coordCLM k) w :=
  (coordCLM k).hasStrictFDerivAt

/-- Exact Fréchet derivative of the coordinate projection `w ↦ w k` on `VarSpace ι₀ ιₚ`. -/
theorem hasFDerivAt_coord {ι₀ ιₚ : Type*} [Fintype ι₀] [Fintype ιₚ]
    (k : VarIdx ι₀ ιₚ) (w : VarSpace ι₀ ιₚ) :
    HasFDerivAt (fun v : VarSpace ι₀ ιₚ ↦ v k) (coordCLM k) w :=
  (hasStrictFDerivAt_coord k w).hasFDerivAt

/-- Exact Fréchet derivative of the negative bilinear complementarity term `w ↦ -(w₁ i * w₂ i)`. -/
theorem hasFDerivAt_neg_w1_mul_w2 {ι₀ ιₚ : Type*} [Fintype ι₀] [Fintype ιₚ]
    (i : ιₚ) (w : VarSpace ι₀ ιₚ) :
    HasFDerivAt (fun v : VarSpace ι₀ ιₚ ↦ -(vecW1 v i * vecW2 v i))
      (-(vecW2 w i • coordCLM (.inr (.inl i)) + vecW1 w i • coordCLM (.inr (.inr i)))) w := by
  have h1 : HasFDerivAt (fun v : VarSpace ι₀ ιₚ ↦ vecW1 v i) (coordCLM (.inr (.inl i))) w :=
    hasFDerivAt_coord (.inr (.inl i)) w
  have h2 : HasFDerivAt (fun v : VarSpace ι₀ ιₚ ↦ vecW2 v i) (coordCLM (.inr (.inr i))) w :=
    hasFDerivAt_coord (.inr (.inr i)) w
  have hmul : HasFDerivAt (fun v : VarSpace ι₀ ιₚ ↦ vecW1 v i * vecW2 v i)
      (vecW1 w i • coordCLM (.inr (.inr i)) + vecW2 w i • coordCLM (.inr (.inl i))) w :=
    HasFDerivAt.mul h1 h2
  convert hmul.neg using 1
  ext d
  simp [add_comm]

end CoordCalculus

namespace VerticalMPCC

/-! ### 2. Feasibility, Lagrangians, and Equivalent Nonlinear Program / MPEC -/

section Basic

variable {ι₀ ιₚ ιEq : Type*}

/-- Feasibility of `w` for the vertical MPCC: `c(w) = 0`, `w₀ ≥ 0`, and `0 ≤ w₁ ⊥ w₂ ≥ 0`. -/
def IsFeasible (P : VerticalMPCC ι₀ ιₚ ιEq) (w : VarSpace ι₀ ιₚ) : Prop :=
  (∀ i, P.eqCon i w = 0) ∧ (∀ j, 0 ≤ vecW0 w j) ∧ SCOPF.VecComplements (vecW1 w) (vecW2 w)

/-- Definitional unfolding of `VerticalMPCC.IsFeasible`. -/
theorem isFeasible_def (P : VerticalMPCC ι₀ ιₚ ιEq) (w : VarSpace ι₀ ιₚ) :
    P.IsFeasible w =
      ((∀ i, P.eqCon i w = 0) ∧ (∀ j, 0 ≤ vecW0 w j) ∧
        SCOPF.VecComplements (vecW1 w) (vecW2 w)) := rfl

@[simp, grind =] theorem isFeasible_iff (P : VerticalMPCC ι₀ ιₚ ιEq) (w : VarSpace ι₀ ιₚ) :
    P.IsFeasible w ↔
      (∀ i, P.eqCon i w = 0) ∧ (∀ j, 0 ≤ vecW0 w j) ∧
        SCOPF.VecComplements (vecW1 w) (vecW2 w) := Iff.rfl

/-- Feasible set `Ω = {w | P.IsFeasible w}` of the vertical MPCC. -/
def feasibleSet (P : VerticalMPCC ι₀ ιₚ ιEq) : Set (VarSpace ι₀ ιₚ) :=
  {w | P.IsFeasible w}

/-- Definitional unfolding of `VerticalMPCC.feasibleSet`. -/
theorem feasibleSet_def (P : VerticalMPCC ι₀ ιₚ ιEq) :
    P.feasibleSet = {w | P.IsFeasible w} := rfl

@[simp, grind =] theorem mem_feasibleSet_iff (P : VerticalMPCC ι₀ ιₚ ιEq) {w : VarSpace ι₀ ιₚ} :
    w ∈ P.feasibleSet ↔ P.IsFeasible w := Iff.rfl

/-- MPCC Lagrangian
`φ(w) + ∑_i λ_i c_i(w) - ∑_j ξ_j w_{0,j} - ∑_k μ_{1,k} w_{1,k} - ∑_k μ_{2,k} w_{2,k}`. -/
def mpccLagrangian [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    (P : VerticalMPCC ι₀ ιₚ ιEq) (w : VarSpace ι₀ ιₚ)
    (lam : ιEq → ℝ) (xi : ι₀ → ℝ) (mu1 mu2 : ιₚ → ℝ) : ℝ :=
  P.obj w + (∑ i : ιEq, lam i * P.eqCon i w) - (∑ j : ι₀, xi j * vecW0 w j) -
    (∑ k : ιₚ, mu1 k * vecW1 w k) - (∑ k : ιₚ, mu2 k * vecW2 w k)

/-- Definitional unfolding of `VerticalMPCC.mpccLagrangian`. -/
theorem mpccLagrangian_def [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    (P : VerticalMPCC ι₀ ιₚ ιEq) (w : VarSpace ι₀ ιₚ)
    (lam : ιEq → ℝ) (xi : ι₀ → ℝ) (mu1 mu2 : ιₚ → ℝ) :
    P.mpccLagrangian w lam xi mu1 mu2 =
      P.obj w + (∑ i : ιEq, lam i * P.eqCon i w) - (∑ j : ι₀, xi j * vecW0 w j) -
        (∑ k : ιₚ, mu1 k * vecW1 w k) - (∑ k : ιₚ, mu2 k * vecW2 w k) := rfl

/-- Exact Fréchet derivative of `mpccLagrangian` with respect to `w` when `P.obj` and `P.eqCon`
are differentiable at `w`. -/
theorem fderiv_mpccLagrangian [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    (P : VerticalMPCC ι₀ ιₚ ιEq) {w : VarSpace ι₀ ιₚ}
    (lam : ιEq → ℝ) (xi : ι₀ → ℝ) (mu1 mu2 : ιₚ → ℝ)
    (hObj : DifferentiableAt ℝ P.obj w)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) w) :
    fderiv ℝ (fun v ↦ P.mpccLagrangian v lam xi mu1 mu2) w =
      fderiv ℝ P.obj w + (∑ i : ιEq, lam i • fderiv ℝ (P.eqCon i) w) -
        (∑ j : ι₀, xi j • coordCLM (.inl j)) -
        (∑ k : ιₚ, mu1 k • coordCLM (.inr (.inl k))) -
        (∑ k : ιₚ, mu2 k • coordCLM (.inr (.inr k))) := by
  have h1 : HasFDerivAt (fun v ↦ ∑ i : ιEq, lam i * P.eqCon i v)
      (∑ i : ιEq, lam i • fderiv ℝ (P.eqCon i) w) w :=
    HasFDerivAt.fun_sum fun i _ ↦ (hEq i).hasFDerivAt.const_mul (lam i)
  have h2 : HasFDerivAt (fun v ↦ ∑ j : ι₀, xi j * vecW0 v j)
      (∑ j : ι₀, xi j • coordCLM (.inl j)) w :=
    HasFDerivAt.fun_sum fun j _ ↦ (hasFDerivAt_coord (.inl j) w).const_mul (xi j)
  have h3 : HasFDerivAt (fun v ↦ ∑ k : ιₚ, mu1 k * vecW1 v k)
      (∑ k : ιₚ, mu1 k • coordCLM (.inr (.inl k))) w :=
    HasFDerivAt.fun_sum fun k _ ↦ (hasFDerivAt_coord (.inr (.inl k)) w).const_mul (mu1 k)
  have h4 : HasFDerivAt (fun v ↦ ∑ k : ιₚ, mu2 k * vecW2 v k)
      (∑ k : ιₚ, mu2 k • coordCLM (.inr (.inr k))) w :=
    HasFDerivAt.fun_sum fun k _ ↦ (hasFDerivAt_coord (.inr (.inr k)) w).const_mul (mu2 k)
  exact ((((hObj.hasFDerivAt.add h1).sub h2).sub h3).sub h4).fderiv

/-- NLP Lagrangian with bilinear complementarity product term `+ ∑_k ν_{0,k} w_{1,k} w_{2,k}`. -/
def nlpLagrangian [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    (P : VerticalMPCC ι₀ ιₚ ιEq) (w : VarSpace ι₀ ιₚ)
    (lam : ιEq → ℝ) (xi : ι₀ → ℝ) (nu1 nu2 nu0 : ιₚ → ℝ) : ℝ :=
  P.obj w + (∑ i : ιEq, lam i * P.eqCon i w) - (∑ j : ι₀, xi j * vecW0 w j) -
    (∑ k : ιₚ, nu1 k * vecW1 w k) - (∑ k : ιₚ, nu2 k * vecW2 w k) +
    (∑ k : ιₚ, nu0 k * (vecW1 w k * vecW2 w k))

/-- Definitional unfolding of `VerticalMPCC.nlpLagrangian`. -/
theorem nlpLagrangian_def [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    (P : VerticalMPCC ι₀ ιₚ ιEq) (w : VarSpace ι₀ ιₚ)
    (lam : ιEq → ℝ) (xi : ι₀ → ℝ) (nu1 nu2 nu0 : ιₚ → ℝ) :
    P.nlpLagrangian w lam xi nu1 nu2 nu0 =
      P.obj w + (∑ i : ιEq, lam i * P.eqCon i w) - (∑ j : ι₀, xi j * vecW0 w j) -
        (∑ k : ιₚ, nu1 k * vecW1 w k) - (∑ k : ιₚ, nu2 k * vecW2 w k) +
        (∑ k : ιₚ, nu0 k * (vecW1 w k * vecW2 w k)) := rfl

/-- Inequality index type for the product-inequality NLP reformulation:
`w₀ ≥ 0`, `w₁ ≥ 0`, `w₂ ≥ 0`, and `-(w₁ * w₂) ≥ 0`. -/
abbrev NLPIneqIdx (ι₀ ιₚ : Type*) := ι₀ ⊕ ιₚ ⊕ ιₚ ⊕ ιₚ

/-- Equivalent nonlinear program `P.toNLP` with inequality constraints `0 ≤ ineqCon j w`. -/
def toNLP (P : VerticalMPCC ι₀ ιₚ ιEq) :
    Optimization.NonlinearProgram (VarSpace ι₀ ιₚ) ιEq (NLPIneqIdx ι₀ ιₚ) where
  obj := P.obj
  eqCon := P.eqCon
  ineqCon
    | .inl j => fun w ↦ vecW0 w j
    | .inr (.inl k) => fun w ↦ vecW1 w k
    | .inr (.inr (.inl k)) => fun w ↦ vecW2 w k
    | .inr (.inr (.inr k)) => fun w ↦ -(vecW1 w k * vecW2 w k)

@[simp, grind =] theorem toNLP_obj (P : VerticalMPCC ι₀ ιₚ ιEq) :
    P.toNLP.obj = P.obj := rfl

@[simp, grind =] theorem toNLP_eqCon (P : VerticalMPCC ι₀ ιₚ ιEq) :
    P.toNLP.eqCon = P.eqCon := rfl

@[simp, grind =] theorem toNLP_ineqCon_w0 (P : VerticalMPCC ι₀ ιₚ ιEq) (j : ι₀)
    (w : VarSpace ι₀ ιₚ) :
    P.toNLP.ineqCon (.inl j) w = vecW0 w j := rfl

@[simp, grind =] theorem toNLP_ineqCon_w1 (P : VerticalMPCC ι₀ ιₚ ιEq) (k : ιₚ)
    (w : VarSpace ι₀ ιₚ) :
    P.toNLP.ineqCon (.inr (.inl k)) w = vecW1 w k := rfl

@[simp, grind =] theorem toNLP_ineqCon_w2 (P : VerticalMPCC ι₀ ιₚ ιEq) (k : ιₚ)
    (w : VarSpace ι₀ ιₚ) :
    P.toNLP.ineqCon (.inr (.inr (.inl k))) w = vecW2 w k := rfl

@[simp, grind =] theorem toNLP_ineqCon_prod (P : VerticalMPCC ι₀ ιₚ ιEq) (k : ιₚ)
    (w : VarSpace ι₀ ιₚ) :
    P.toNLP.ineqCon (.inr (.inr (.inr k))) w = -(vecW1 w k * vecW2 w k) := rfl

/-- Exact agreement between `P.nlpLagrangian` and `P.toNLP.lagrangian` (with equality multiplier
sign `-lam` matching `NonlinearProgram.lagrangian`). -/
theorem nlpLagrangian_eq_toNLP_lagrangian [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    (P : VerticalMPCC ι₀ ιₚ ιEq) (w : VarSpace ι₀ ιₚ)
    (lam : ιEq → ℝ) (xi : ι₀ → ℝ) (nu1 nu2 nu0 : ιₚ → ℝ) :
    P.nlpLagrangian w lam xi nu1 nu2 nu0 =
      P.toNLP.lagrangian w (-lam) (fun idx ↦
        match idx with
        | .inl j => xi j
        | .inr (.inl k) => nu1 k
        | .inr (.inr (.inl k)) => nu2 k
        | .inr (.inr (.inr k)) => nu0 k) := by
  rw [nlpLagrangian_def, Optimization.NonlinearProgram.lagrangian_def]
  simp only [Fintype.sum_sum_type, toNLP_obj, toNLP_eqCon, toNLP_ineqCon_w0, toNLP_ineqCon_w1,
    toNLP_ineqCon_w2, toNLP_ineqCon_prod, Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib]
  ring

/-- Exact feasible-set equivalence between the vertical MPCC and its NLP reformulation `P.toNLP`. -/
theorem toNLP_isFeasible_iff (P : VerticalMPCC ι₀ ιₚ ιEq) (w : VarSpace ι₀ ιₚ) :
    P.toNLP.IsFeasible w ↔ P.IsFeasible w := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, isFeasible_iff,
      SCOPF.vecComplements_iff_mul_nonpos]
  constructor
  · rintro ⟨heq, hineq⟩
    refine ⟨heq, fun j ↦ hineq (.inl j), fun k ↦ hineq (.inr (.inl k)),
      fun k ↦ hineq (.inr (.inr (.inl k))), fun k ↦ ?_⟩
    have hk := hineq (.inr (.inr (.inr k)))
    rw [toNLP_ineqCon_prod] at hk
    linarith
  · rintro ⟨heq, hw0, hw1, hw2, hmul⟩
    refine ⟨heq, ?_⟩
    rintro (j | k | k | k)
    · exact hw0 j
    · exact hw1 k
    · exact hw2 k
    · rw [toNLP_ineqCon_prod]; linarith [hmul k]

/-- Exact feasible-set equality `P.toNLP.feasibleSet = P.feasibleSet`. -/
theorem toNLP_feasibleSet_eq (P : VerticalMPCC ι₀ ιₚ ιEq) :
    P.toNLP.feasibleSet = P.feasibleSet :=
  Set.ext fun w ↦ P.toNLP_isFeasible_iff w

/-- Canonical embedding of a vertical MPCC as a general `Optimization.MPEC`, encoding
`c(w) = 0` via `c(w) ≥ 0` and `-c(w) ≥ 0`, `w₀ ≥ 0`, `compG k w = vecW1 w k`, and
`compH k w = vecW2 w k`. -/
def toMPEC (P : VerticalMPCC ι₀ ιₚ ιEq) :
    Optimization.MPEC (VarSpace ι₀ ιₚ) ((ιEq ⊕ ιEq) ⊕ ι₀) ιₚ where
  obj := P.obj
  ineqCon
    | .inl (.inl i) => P.eqCon i
    | .inl (.inr i) => fun w ↦ -P.eqCon i w
    | .inr j => fun w ↦ vecW0 w j
  compG k w := vecW1 w k
  compH k w := vecW2 w k

@[simp, grind =] theorem toMPEC_obj (P : VerticalMPCC ι₀ ιₚ ιEq) :
    P.toMPEC.obj = P.obj := rfl

@[simp, grind =] theorem toMPEC_ineqCon_eq_pos (P : VerticalMPCC ι₀ ιₚ ιEq) (i : ιEq) :
    P.toMPEC.ineqCon (.inl (.inl i)) = P.eqCon i := rfl

@[simp, grind =] theorem toMPEC_ineqCon_eq_neg (P : VerticalMPCC ι₀ ιₚ ιEq) (i : ιEq)
    (w : VarSpace ι₀ ιₚ) :
    P.toMPEC.ineqCon (.inl (.inr i)) w = -P.eqCon i w := rfl

@[simp, grind =] theorem toMPEC_ineqCon_w0 (P : VerticalMPCC ι₀ ιₚ ιEq) (j : ι₀)
    (w : VarSpace ι₀ ιₚ) :
    P.toMPEC.ineqCon (.inr j) w = vecW0 w j := rfl

@[simp, grind =] theorem toMPEC_compG (P : VerticalMPCC ι₀ ιₚ ιEq) (k : ιₚ)
    (w : VarSpace ι₀ ιₚ) :
    P.toMPEC.compG k w = vecW1 w k := rfl

@[simp, grind =] theorem toMPEC_compH (P : VerticalMPCC ι₀ ιₚ ιEq) (k : ιₚ)
    (w : VarSpace ι₀ ιₚ) :
    P.toMPEC.compH k w = vecW2 w k := rfl

/-- Exact feasible-set equivalence between `P.toMPEC` and `P`. -/
theorem toMPEC_isFeasible_iff (P : VerticalMPCC ι₀ ιₚ ιEq) (w : VarSpace ι₀ ιₚ) :
    P.toMPEC.IsFeasible w ↔ P.IsFeasible w := by
  rw [Optimization.MPEC.isFeasible_iff, isFeasible_iff, SCOPF.vecComplements_iff]
  constructor
  · rintro ⟨hineq, hw1, hw2, hmul⟩
    refine ⟨fun i ↦ ?_, fun j ↦ hineq (.inr j), hw1, hw2, hmul⟩
    have hpos : 0 ≤ P.eqCon i w := hineq (.inl (.inl i))
    have hneg : 0 ≤ -P.eqCon i w := hineq (.inl (.inr i))
    linarith
  · rintro ⟨heq, hw0, hw1, hw2, hmul⟩
    refine ⟨?_, hw1, hw2, hmul⟩
    rintro ((i | i) | j)
    · exact (heq i).ge
    · rw [toMPEC_ineqCon_eq_neg, heq i, neg_zero]
    · exact hw0 j

/-- Exact feasible-set equality `P.toMPEC.feasibleSet = P.feasibleSet`. -/
theorem toMPEC_feasibleSet_eq (P : VerticalMPCC ι₀ ιₚ ιEq) :
    P.toMPEC.feasibleSet = P.feasibleSet :=
  Set.ext fun w ↦ P.toMPEC_isFeasible_iff w

end Basic

/-! ### 3. Degeneracy: Empty Interior, Empty Relative Interior, and MFCQ Failure -/

section Degeneracy

variable {ι₀ ιₚ ιEq : Type*}

/-- Whenever there is at least one complementarity constraint (`Nonempty ιₚ`), the feasible set
`P.feasibleSet` has empty interior in `VarSpace ι₀ ιₚ`. -/
theorem interior_feasibleSet_eq_empty [Finite ι₀] [Finite ιₚ] [Nonempty ιₚ]
    (P : VerticalMPCC ι₀ ιₚ ιEq) :
    interior P.feasibleSet = ∅ := by
  classical
  let _ : Fintype ι₀ := Fintype.ofFinite ι₀
  let _ : Fintype ιₚ := Fintype.ofFinite ιₚ
  ext w
  simp only [mem_empty_iff_false, iff_false]
  intro hw
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
  obtain ⟨k₀⟩ := ‹Nonempty ιₚ›
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hw_feas : P.IsFeasible w := interior_subset hw
  let v : VarSpace ι₀ ιₚ :=
    WithLp.toLp 2 (fun idx ↦
      if idx = .inr (.inl k₀) then w idx + δ / 2
      else if idx = .inr (.inr k₀) then w idx + δ / 2
      else w idx)
  have hdist : dist v w < r := by
    rw [EuclideanSpace.dist_eq]
    have hsum : ∑ idx : VarIdx ι₀ ιₚ, dist (v idx) (w idx) ^ 2 = (δ / 2) ^ 2 + (δ / 2) ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({.inr (.inl k₀), .inr (.inr k₀)} :
          Finset (VarIdx ι₀ ιₚ)))]
      · rw [Finset.sum_pair (by simp)]
        simp [v, abs_of_pos hδ_pos]
      · intro idx _ hidx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hidx
        simp [v, hidx.1, hidx.2]
    rw [hsum]
    have h1 : (δ / 2) ^ 2 + (δ / 2) ^ 2 < r ^ 2 := by dsimp [δ]; nlinarith
    calc Real.sqrt ((δ / 2) ^ 2 + (δ / 2) ^ 2)
        < Real.sqrt (r ^ 2) := Real.sqrt_lt_sqrt (by positivity) h1
      _ = r := Real.sqrt_sq hr_pos.le
  have hv_feas : P.IsFeasible v := interior_subset (hr_sub hdist)
  have hmul0 : vecW1 v k₀ * vecW2 v k₀ = 0 := (hv_feas.2.2 k₀).2.2
  have hw1_nonneg : 0 ≤ w (.inr (.inl k₀)) := (hw_feas.2.2 k₀).1
  have hw2_nonneg : 0 ≤ w (.inr (.inr k₀)) := (hw_feas.2.2 k₀).2.1
  have hv1_pos : 0 < vecW1 v k₀ := by
    change 0 < v (.inr (.inl k₀))
    simp only [v, ↓reduceIte]
    linarith [half_pos hδ_pos]
  have hv2_pos : 0 < vecW2 v k₀ := by
    change 0 < v (.inr (.inr k₀))
    have hne : (Sum.inr (Sum.inr k₀) : VarIdx ι₀ ιₚ) ≠ Sum.inr (Sum.inl k₀) := by simp
    simp only [v, hne, ↓reduceIte]
    linarith [half_pos hδ_pos]
  exact (mul_pos hv1_pos hv2_pos).ne' hmul0

/-- **Empty relative (intrinsic) interior of `P.feasibleSet`**: whenever there exists a
complementarity index `k₀ : ιₚ` for which both branches (`w₁ k₀ > 0` and `w₂ k₀ > 0`) are
realizable on `P.feasibleSet`, the relative interior `intrinsicInterior ℝ P.feasibleSet` is
empty. -/
theorem intrinsicInterior_feasibleSet_eq_empty [Finite ι₀] [Finite ιₚ]
    (P : VerticalMPCC ι₀ ιₚ ιEq)
    (hbranch : ∃ k₀ : ιₚ,
      (∃ w₁ ∈ P.feasibleSet, 0 < vecW1 w₁ k₀) ∧
      (∃ w₂ ∈ P.feasibleSet, 0 < vecW2 w₂ k₀)) :
    intrinsicInterior ℝ P.feasibleSet = ∅ := by
  classical
  let _ : Fintype ι₀ := Fintype.ofFinite ι₀
  let _ : Fintype ιₚ := Fintype.ofFinite ιₚ
  ext w
  simp only [mem_empty_iff_false, iff_false]
  intro hw
  obtain ⟨k₀, ⟨w₁, hw₁_mem, hw₁_pos⟩, ⟨w₂, hw₂_mem, hw₂_pos⟩⟩ := hbranch
  have hw_mem : w ∈ P.feasibleSet := intrinsicInterior_subset hw
  obtain ⟨y, hy_int, hy_eq⟩ := mem_intrinsicInterior.mp hw
  let v : VarSpace ι₀ ιₚ := (w₁ - w) + (w₂ - w)
  have hv_dir : v ∈ (affineSpan ℝ P.feasibleSet).direction := by
    rw [direction_affineSpan]
    exact Submodule.add_mem _ (vsub_mem_vectorSpan ℝ hw₁_mem hw_mem)
      (vsub_mem_vectorSpan ℝ hw₂_mem hw_mem)
  have hmem_span : ∀ t : ℝ, w + t • v ∈ affineSpan ℝ P.feasibleSet := fun t ↦ by
    have h1 := AffineSubspace.vadd_mem_of_mem_direction
      ((affineSpan ℝ P.feasibleSet).direction.smul_mem t hv_dir)
      (subset_affineSpan ℝ P.feasibleSet hw_mem)
    simpa [vadd_eq_add, add_comm] using h1
  let γ : ℝ → affineSpan ℝ P.feasibleSet := fun t ↦ ⟨w + t • v, hmem_span t⟩
  have hγ0 : γ 0 = y := Subtype.ext (by simp [γ, hy_eq])
  have hγ_cont : ContinuousAt γ 0 :=
    ((continuous_const.add (continuous_id.smul continuous_const)).subtype_mk _).continuousAt
  have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), γ t ∈ interior ((↑) ⁻¹' P.feasibleSet) :=
    hγ_cont.preimage_mem_nhds (by rw [hγ0]; exact isOpen_interior.mem_nhds hy_int)
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hev
  let t : ℝ := min (ε / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε_pos) (by norm_num)
  have ht_le : t ≤ 1 / 2 := min_le_right _ _
  have hdist_t : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  have hwt_mem : w + t • v ∈ P.feasibleSet :=
    (interior_subset (hε hdist_t) : γ t ∈ (↑) ⁻¹' P.feasibleSet)
  have h1m2t : 0 ≤ 1 - 2 * t := by linarith
  have hw_comp := hw_mem.2.2 k₀
  have hw₁_comp := hw₁_mem.2.2 k₀
  have hw₂_comp := hw₂_mem.2.2 k₀
  have hwt1_pos : 0 < vecW1 (w + t • v) k₀ := by
    have hval : vecW1 (w + t • v) k₀ =
        (1 - 2 * t) * vecW1 w k₀ + t * vecW1 w₁ k₀ + t * vecW1 w₂ k₀ := by
      simp only [vecW1_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, v, smul_eq_mul]
      ring
    rw [hval]
    have h1 : 0 ≤ (1 - 2 * t) * vecW1 w k₀ := mul_nonneg h1m2t hw_comp.1
    have h2 : 0 < t * vecW1 w₁ k₀ := mul_pos ht_pos hw₁_pos
    have h3 : 0 ≤ t * vecW1 w₂ k₀ := mul_nonneg ht_pos.le hw₂_comp.1
    linarith
  have hwt2_pos : 0 < vecW2 (w + t • v) k₀ := by
    have hval : vecW2 (w + t • v) k₀ =
        (1 - 2 * t) * vecW2 w k₀ + t * vecW2 w₁ k₀ + t * vecW2 w₂ k₀ := by
      simp only [vecW2_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, v, smul_eq_mul]
      ring
    rw [hval]
    have h1 : 0 ≤ (1 - 2 * t) * vecW2 w k₀ := mul_nonneg h1m2t hw_comp.2.1
    have h2 : 0 ≤ t * vecW2 w₁ k₀ := mul_nonneg ht_pos.le hw₁_comp.2.1
    have h3 : 0 < t * vecW2 w₂ k₀ := mul_pos ht_pos hw₂_pos
    linarith
  exact (mul_pos hwt1_pos hwt2_pos).ne' (hwt_mem.2.2 k₀).2.2

/-- **Universal failure of MFCQ for `P.toNLP`**: whenever `Nonempty ιₚ`, the NLP reformulation
`P.toNLP` fails `Optimization.NonlinearProgram.HasMFCQ` at every feasible point `w`. -/
theorem not_hasMFCQ_toNLP [Fintype ι₀] [Fintype ιₚ] [Nonempty ιₚ] (P : VerticalMPCC ι₀ ιₚ ιEq)
    {w : VarSpace ι₀ ιₚ} (hw : P.IsFeasible w) :
    ¬ P.toNLP.HasMFCQ w := by
  intro hmfcq
  obtain ⟨_, d, _, hineq⟩ := hmfcq
  obtain ⟨k₀⟩ := ‹Nonempty ιₚ›
  have hcomp : SCOPF.Complements (vecW1 w k₀) (vecW2 w k₀) := hw.2.2 k₀
  have hprod_act : (Sum.inr (Sum.inr (Sum.inr k₀)) : NLPIneqIdx ι₀ ιₚ) ∈ P.toNLP.activeSet w := by
    rw [Optimization.NonlinearProgram.mem_activeSet_iff, toNLP_ineqCon_prod, hcomp.2.2, neg_zero]
  have hd_prod : 0 < fderiv ℝ (P.toNLP.ineqCon (.inr (.inr (.inr k₀)))) w d :=
    hineq _ hprod_act
  have hfderiv_prod :
      fderiv ℝ (P.toNLP.ineqCon (.inr (.inr (.inr k₀)))) w =
        -(vecW2 w k₀ • coordCLM (.inr (.inl k₀)) + vecW1 w k₀ • coordCLM (.inr (.inr k₀))) :=
    (hasFDerivAt_neg_w1_mul_w2 k₀ w).fderiv
  rw [hfderiv_prod] at hd_prod
  simp only [neg_apply, add_apply, smul_apply, coordCLM_apply, smul_eq_mul] at hd_prod
  rcases mul_eq_zero.mp hcomp.2.2 with hw1_zero | hw2_zero
  · have hw1_act : (Sum.inr (Sum.inl k₀) : NLPIneqIdx ι₀ ιₚ) ∈ P.toNLP.activeSet w := by
      rw [Optimization.NonlinearProgram.mem_activeSet_iff, toNLP_ineqCon_w1, hw1_zero]
    have hd_w1 : 0 < fderiv ℝ (P.toNLP.ineqCon (.inr (.inl k₀))) w d := hineq _ hw1_act
    have hfd1 : fderiv ℝ (P.toNLP.ineqCon (.inr (.inl k₀))) w = coordCLM (.inr (.inl k₀)) :=
      (hasFDerivAt_coord (.inr (.inl k₀)) w).fderiv
    rw [hfd1, coordCLM_apply] at hd_w1
    rw [hw1_zero, zero_mul, add_zero] at hd_prod
    have hnonneg : 0 ≤ vecW2 w k₀ * d (.inr (.inl k₀)) := mul_nonneg hcomp.2.1 hd_w1.le
    linarith
  · have hw2_act : (Sum.inr (Sum.inr (.inl k₀)) : NLPIneqIdx ι₀ ιₚ) ∈ P.toNLP.activeSet w := by
      rw [Optimization.NonlinearProgram.mem_activeSet_iff, toNLP_ineqCon_w2, hw2_zero]
    have hd_w2 : 0 < fderiv ℝ (P.toNLP.ineqCon (.inr (.inr (.inl k₀)))) w d := hineq _ hw2_act
    have hfd2 : fderiv ℝ (P.toNLP.ineqCon (.inr (.inr (.inl k₀)))) w =
        coordCLM (.inr (.inr k₀)) := (hasFDerivAt_coord (.inr (.inr k₀)) w).fderiv
    rw [hfd2, coordCLM_apply] at hd_w2
    rw [hw2_zero, zero_mul, zero_add] at hd_prod
    have hnonneg : 0 ≤ vecW1 w k₀ * d (.inr (.inr k₀)) := mul_nonneg hcomp.1 hd_w2.le
    linarith

/-- If `w` is a KKT point of `P.toNLP` with multipliers `(lam, mu)`, then for any complementarity
index `k₀ : ιₚ` and any `t ≥ 0`, shifting the product multiplier at `k₀` by `+t` and the orthant
multipliers by `+t * w₂ k₀` and `+t * w₁ k₀` yields another valid KKT multiplier vector. -/
theorem isKKTPoint_toNLP_shift_ray [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq] [DecidableEq ιₚ]
    (P : VerticalMPCC ι₀ ιₚ ιEq) {w : VarSpace ι₀ ιₚ}
    {lam : ιEq → ℝ} {mu : NLPIneqIdx ι₀ ιₚ → ℝ}
    (hkkt : P.toNLP.IsKKTPoint w lam mu) (k₀ : ιₚ) {t : ℝ} (ht : 0 ≤ t) :
    let mu' : NLPIneqIdx ι₀ ιₚ → ℝ := fun idx ↦
      match idx with
      | .inl j => mu (.inl j)
      | .inr (.inl k) => mu (.inr (.inl k)) + if k = k₀ then t * vecW2 w k₀ else 0
      | .inr (.inr (.inl k)) => mu (.inr (.inr (.inl k))) + if k = k₀ then t * vecW1 w k₀ else 0
      | .inr (.inr (.inr k)) => mu (.inr (.inr (.inr k))) + if k = k₀ then t else 0
    P.toNLP.IsKKTPoint w lam mu' := by
  classical
  intro mu'
  have hw_feas : P.IsFeasible w := (P.toNLP_isFeasible_iff w).mp hkkt.1
  have hcomp := hw_feas.2.2 k₀
  refine ⟨hkkt.1, ?_, ?_, ?_⟩
  · rintro (j | k | k | k)
    · exact hkkt.2.1 (.inl j)
    · dsimp only [mu']; split_ifs
      · exact add_nonneg (hkkt.2.1 (.inr (.inl k))) (mul_nonneg ht hcomp.2.1)
      · rw [add_zero]; exact hkkt.2.1 (.inr (.inl k))
    · dsimp only [mu']; split_ifs
      · exact add_nonneg (hkkt.2.1 (.inr (.inr (.inl k)))) (mul_nonneg ht hcomp.1)
      · rw [add_zero]; exact hkkt.2.1 (.inr (.inr (.inl k)))
    · dsimp only [mu']; split_ifs
      · exact add_nonneg (hkkt.2.1 (.inr (.inr (.inr k)))) ht
      · rw [add_zero]; exact hkkt.2.1 (.inr (.inr (.inr k)))
  · rintro (j | k | k | k)
    · exact hkkt.2.2.1 (.inl j)
    · dsimp only [mu']; rw [toNLP_ineqCon_w1]; split_ifs with hk
      · subst hk
        have h0 : mu (.inr (.inl k)) * vecW1 w k = 0 := hkkt.2.2.1 (.inr (.inl k))
        calc (mu (.inr (.inl k)) + t * vecW2 w k) * vecW1 w k
            = mu (.inr (.inl k)) * vecW1 w k + t * (vecW1 w k * vecW2 w k) := by ring
          _ = 0 + t * 0 := by rw [h0, hcomp.2.2]
          _ = 0 := by ring
      · rw [add_zero]; exact hkkt.2.2.1 (.inr (.inl k))
    · dsimp only [mu']; rw [toNLP_ineqCon_w2]; split_ifs with hk
      · subst hk
        have h0 : mu (.inr (.inr (.inl k))) * vecW2 w k = 0 := hkkt.2.2.1 (.inr (.inr (.inl k)))
        calc (mu (.inr (.inr (.inl k))) + t * vecW1 w k) * vecW2 w k
            = mu (.inr (.inr (.inl k))) * vecW2 w k + t * (vecW1 w k * vecW2 w k) := by ring
          _ = 0 + t * 0 := by rw [h0, hcomp.2.2]
          _ = 0 := by ring
      · rw [add_zero]; exact hkkt.2.2.1 (.inr (.inr (.inl k)))
    · dsimp only [mu']; rw [toNLP_ineqCon_prod]; split_ifs with hk
      · subst hk; rw [hcomp.2.2]; ring
      · rw [add_zero]; exact hkkt.2.2.1 (.inr (.inr (.inr k)))
  · have hdiff :
        (∑ j : NLPIneqIdx ι₀ ιₚ, mu' j • fderiv ℝ (P.toNLP.ineqCon j) w) =
          (∑ j : NLPIneqIdx ι₀ ιₚ, mu j • fderiv ℝ (P.toNLP.ineqCon j) w) := by
      have hsub :
          (∑ j : NLPIneqIdx ι₀ ιₚ, (mu' j - mu j) • fderiv ℝ (P.toNLP.ineqCon j) w) = 0 := by
        simp only [Fintype.sum_sum_type, mu']
        have h0 : ∑ j : ι₀, (mu (.inl j) - mu (.inl j)) •
            fderiv ℝ (P.toNLP.ineqCon (.inl j)) w = 0 := by simp
        have hfd1 : fderiv ℝ (P.toNLP.ineqCon (.inr (.inl k₀))) w = coordCLM (.inr (.inl k₀)) :=
          (hasFDerivAt_coord (.inr (.inl k₀)) w).fderiv
        have hfd2 : fderiv ℝ (P.toNLP.ineqCon (.inr (.inr (.inl k₀)))) w =
            coordCLM (.inr (.inr k₀)) := (hasFDerivAt_coord (.inr (.inr k₀)) w).fderiv
        have hfd3 : fderiv ℝ (P.toNLP.ineqCon (.inr (.inr (.inr k₀)))) w =
            -(vecW2 w k₀ • coordCLM (.inr (.inl k₀)) + vecW1 w k₀ • coordCLM (.inr (.inr k₀))) :=
          (hasFDerivAt_neg_w1_mul_w2 k₀ w).fderiv
        have h1 : ∑ k : ιₚ, (mu (.inr (.inl k)) + (if k = k₀ then t * vecW2 w k₀ else 0) -
            mu (.inr (.inl k))) • fderiv ℝ (P.toNLP.ineqCon (.inr (.inl k))) w =
            (t * vecW2 w k₀) • coordCLM (.inr (.inl k₀)) := by
          rw [Finset.sum_eq_single k₀]
          · simp [hfd1]
          · intro k _ hk; simp [hk]
          · intro h; exact absurd (Finset.mem_univ k₀) h
        have h2 : ∑ k : ιₚ, (mu (.inr (.inr (.inl k))) +
            (if k = k₀ then t * vecW1 w k₀ else 0) - mu (.inr (.inr (.inl k)))) •
            fderiv ℝ (P.toNLP.ineqCon (.inr (.inr (.inl k)))) w =
            (t * vecW1 w k₀) • coordCLM (.inr (.inr k₀)) := by
          rw [Finset.sum_eq_single k₀]
          · simp [hfd2]
          · intro k _ hk; simp [hk]
          · intro h; exact absurd (Finset.mem_univ k₀) h
        have h3 : ∑ k : ιₚ, (mu (.inr (.inr (.inr k))) +
            (if k = k₀ then t else 0) - mu (.inr (.inr (.inr k)))) •
            fderiv ℝ (P.toNLP.ineqCon (.inr (.inr (.inr k)))) w =
            t • (-(vecW2 w k₀ • coordCLM (.inr (.inl k₀)) +
              vecW1 w k₀ • coordCLM (.inr (.inr k₀)))) := by
          rw [Finset.sum_eq_single k₀]
          · simp [hfd3]
          · intro k _ hk; simp [hk]
          · intro h; exact absurd (Finset.mem_univ k₀) h
        rw [h0, h1, h2, h3, zero_add]
        ext d
        simp [smul_eq_mul]; ring
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      simpa only [sub_smul] using hsub
    rw [hdiff]
    exact hkkt.2.2.2

/-- **Norm unboundedness of NLP KKT multipliers**: whenever `Nonempty ιₚ` and `w` admits KKT
multipliers `(lam, mu)` for `P.toNLP`, there exist valid KKT multipliers `mu'` of arbitrarily
large supremum norm `M < ‖mu'‖`. -/
theorem exists_isKKTPoint_toNLP_norm_gt [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq] [Nonempty ιₚ]
    (P : VerticalMPCC ι₀ ιₚ ιEq) {w : VarSpace ι₀ ιₚ}
    {lam : ιEq → ℝ} {mu : NLPIneqIdx ι₀ ιₚ → ℝ}
    (hkkt : P.toNLP.IsKKTPoint w lam mu) (M : ℝ) :
    ∃ mu' : NLPIneqIdx ι₀ ιₚ → ℝ, P.toNLP.IsKKTPoint w lam mu' ∧ M < ‖mu'‖ := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty ιₚ›
  let t : ℝ := max 0 (M + 1)
  have ht : 0 ≤ t := le_max_left _ _
  let mu' : NLPIneqIdx ι₀ ιₚ → ℝ := fun idx ↦
    match idx with
    | .inl j => mu (.inl j)
    | .inr (.inl k) => mu (.inr (.inl k)) + if k = k₀ then t * vecW2 w k₀ else 0
    | .inr (.inr (.inl k)) => mu (.inr (.inr (.inl k))) + if k = k₀ then t * vecW1 w k₀ else 0
    | .inr (.inr (.inr k)) => mu (.inr (.inr (.inr k))) + if k = k₀ then t else 0
  have hkkt' : P.toNLP.IsKKTPoint w lam mu' := P.isKKTPoint_toNLP_shift_ray hkkt k₀ ht
  refine ⟨mu', hkkt', ?_⟩
  have hle_norm : ‖mu' (.inr (.inr (.inr k₀)))‖ ≤ ‖mu'‖ :=
    norm_le_pi_norm mu' (.inr (.inr (.inr k₀)))
  have hmu_nonneg : 0 ≤ mu (.inr (.inr (.inr k₀))) := hkkt.2.1 (.inr (.inr (.inr k₀)))
  have hval : mu' (.inr (.inr (.inr k₀))) = mu (.inr (.inr (.inr k₀))) + t := by simp [mu']
  rw [hval, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hmu_nonneg ht)] at hle_norm
  have hgt : M < mu (.inr (.inr (.inr k₀))) + t := by linarith [le_max_right 0 (M + 1)]
  exact lt_of_lt_of_le hgt hle_norm

end Degeneracy

end VerticalMPCC
end MPCC

end Papers.arxiv_2510_13333

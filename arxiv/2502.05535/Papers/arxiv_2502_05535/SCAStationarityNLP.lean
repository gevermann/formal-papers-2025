module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyup Seong, Juha Park, Juhwan Lee,
   Jungwoo Lee, Jung-Bin Kim, Wonjae Shin, H. Vincent Poor, "Rate-Matching Framework for
   RSMA-Enabled Multibeam LEO Satellite Communications", arXiv:2502.05535 (v1),
   https://arxiv.org/abs/2502.05535v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_05535/README.md.
-/

public import Papers.arxiv_2502_05535.SCAStationarity
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Nonlinear Program Formulations and SCA Surrogate Regularity for RSMA Rate Matching

This module packages the nonconvex auxiliary problem `P₄` (`Eq. (23)`, `Eq. (25)`–`(28)`) and
its convex successive convex approximation (SCA) subproblem `P₅` (`Eq. (32)`) as
`Optimization.NonlinearProgram` instances and establishes the analytical properties of the
surrogate constraints needed for Marks–Wright KKT convergence:

1. **Constraint index type (`P4IneqIdx`)**:
   finite 9-family index type with `DecidableEq` and an explicit `Equiv` to
   `κ ⊕ ι ⊕ κ ⊕ κ ⊕ κ ⊕ κ ⊕ κ ⊕ κ ⊕ κ` (`P4IneqIdx.equivSum`, `P4IneqIdx.instFintype`).
2. **Nonlinear program formulations and feasibility equivalences**:
   `p4ClearedNLP`, `p4FracNLP`, `p5Surrogate`, and `p5SurrogateNLP`, together with
   `p4FracNLP_isFeasible_iff_isFeasibleP4Vars`, `p4ClearedNLP_isFeasible_iff_isFeasibleP4Vars`,
   `forall_nonneg_p5Surrogate_iff_isFeasibleP5`, `p5SurrogateNLP_isFeasible_iff_isFeasibleP5`, and
   `forall_pos_p5Surrogate_iff_isStrictFeasibleP5`.
3. **Regularity, concavity, and differentiability of `p5Surrogate`**:
   joint and anchor continuity (`continuousAt_joint_p5Surrogate`,
   `continuousAt_anchor_p5Surrogate`), global concavity (`concaveOn_p5Surrogate`), Taylor surrogate
   differentiability (`differentiableAt_quadOverLinTaylor`), and Fréchet differentiability of all
   nine surrogate components (`differentiableAt_p5Surrogate`).

## Main declarations

* `Papers.arxiv_2502_05535.P4IneqIdx`, `Papers.arxiv_2502_05535.P4IneqIdx.equivSum`,
  `Papers.arxiv_2502_05535.P4IneqIdx.instFintype`: finite index type for the nine inequality
  constraint families of `P₄` and `P₅`.
* `Papers.arxiv_2502_05535.p4ClearedNLP`, `Papers.arxiv_2502_05535.p4FracNLP`,
  `Papers.arxiv_2502_05535.p5Surrogate`, `Papers.arxiv_2502_05535.p5SurrogateNLP`:
  nonlinear program formulations and feasibility equivalences.
* `Papers.arxiv_2502_05535.continuousAt_joint_p5Surrogate`,
  `Papers.arxiv_2502_05535.continuousAt_anchor_p5Surrogate`,
  `Papers.arxiv_2502_05535.concaveOn_p5Surrogate`,
  `Papers.arxiv_2502_05535.differentiableAt_quadOverLinTaylor`,
  `Papers.arxiv_2502_05535.differentiableAt_p5Surrogate`: continuity, global concavity, and
  Fréchet differentiability of `p5Surrogate`.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2502.05535v1`, Section III):

* `Eq. (23)` (`\label{PF4CST1}`–`\label{PF4CST5}`): `P4IneqIdx`, `p4FracNLP`,
  `p4FracNLP_isFeasible_iff_isFeasibleP4Vars`.
* `Eq. (24)`–`Eq. (32)`: `p4ClearedNLP`, `p5Surrogate`,
  `p5SurrogateNLP`, `p4ClearedNLP_isFeasible_iff_isFeasibleP4Vars`,
  `forall_nonneg_p5Surrogate_iff_isFeasibleP5`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_05535

open Filter Optimization
open scoped Topology InnerProductSpace BigOperators

/-! ### Inequality Constraint Index Type for `P₄` and `P₅` -/

/-- Index type for the nine inequality constraint families of problems `P₄` and `P₅`: common-rate
nonnegativity, per-feed transmit power bounds, nonnegativity of SINR/rate slacks, common/private
SINR constraints, and common/private rate constraints. -/
inductive P4IneqIdx (ι κ : Type*) where
  | commonShare (k : κ)
  | perFeedPower (m : ι)
  | commonSinrSlackNonneg (k : κ)
  | privSinrSlackNonneg (k : κ)
  | privRateSlackNonneg (k : κ)
  | commonSinr (k : κ)
  | privSinr (k : κ)
  | commonRate (k : κ)
  | privRate (k : κ)
  deriving DecidableEq

namespace P4IneqIdx

/-- Explicit equivalence between `P4IneqIdx ι κ` and the iterated disjoint sum
`κ ⊕ ι ⊕ κ ⊕ κ ⊕ κ ⊕ κ ⊕ κ ⊕ κ ⊕ κ`. -/
def equivSum (ι κ : Type*) :
    P4IneqIdx ι κ ≃ κ ⊕ ι ⊕ κ ⊕ κ ⊕ κ ⊕ κ ⊕ κ ⊕ κ ⊕ κ where
  toFun
    | .commonShare k => Sum.inl k
    | .perFeedPower m => Sum.inr (Sum.inl m)
    | .commonSinrSlackNonneg k => Sum.inr (Sum.inr (Sum.inl k))
    | .privSinrSlackNonneg k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
    | .privRateSlackNonneg k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
    | .commonSinr k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
    | .privSinr k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))))
    | .commonRate k =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))))
    | .privRate k =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))))))
  invFun
    | Sum.inl k => .commonShare k
    | Sum.inr (Sum.inl m) => .perFeedPower m
    | Sum.inr (Sum.inr (Sum.inl k)) => .commonSinrSlackNonneg k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => .privSinrSlackNonneg k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) => .privRateSlackNonneg k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) => .commonSinr k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))) => .privSinr k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))))) =>
      .commonRate k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k))))))) =>
      .privRate k
  left_inv x := by cases x <;> rfl
  right_inv s := by
    rcases s with k | m | k | k | k | k | k | k | k <;> rfl

/-- `Fintype` instance for `P4IneqIdx ι κ` derived via `P4IneqIdx.equivSum`. -/
instance instFintype {ι κ : Type*} [Fintype ι] [Fintype κ] : Fintype (P4IneqIdx ι κ) :=
  Fintype.ofEquiv (κ ⊕ ι ⊕ κ ⊕ κ ⊕ κ ⊕ κ ⊕ κ ⊕ κ ⊕ κ) (equivSum ι κ).symm

end P4IneqIdx

/-! ### Nonlinear Program Formulations and Feasibility Equivalences -/

/-- Cleared-denominator (`Eq. (25)` / `Eq. (28)`) nonlinear programming formulation of `P₄` over
`SCAVariables ι κ`, with SINR constraints written as
`quadForm (effectiveFeedbackMatrix (hHat k) δfb) p / slack - (interf + σnSq) ≥ 0`. -/
@[expose] noncomputable def p4ClearedNLP {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (rTarget : κ → ℝ) (η : ℝ) :
    NonlinearProgram (SCAVariables ι κ) Empty (P4IneqIdx ι κ) where
  obj := scaObjective rTarget η
  eqCon := isEmptyElim
  ineqCon
    | .commonShare k, x => x.commonShare k
    | .perFeedPower m, x => Pt / Fintype.card ι - perFeedPower x.precoder m
    | .commonSinrSlackNonneg k, x => x.commonSinrSlack k
    | .privSinrSlackNonneg k, x => x.privSinrSlack k
    | .privRateSlackNonneg k, x => x.privRateSlack k
    | .commonSinr k, x =>
      quadForm (effectiveFeedbackMatrix (hHat k) δfb) x.precoder.common / x.commonSinrSlack k -
        (commonInterference (hHat k) δfb δce x.precoder + σnSq)
    | .privSinr k, x =>
      quadForm (effectiveFeedbackMatrix (hHat k) δfb) (x.precoder.priv k) / x.privSinrSlack k -
        (privateInterference (hHat k) δfb δce k x.precoder + σnSq)
    | .commonRate k, x => Real.logb 2 (1 + x.commonSinrSlack k) - ∑ j : κ, x.commonShare j
    | .privRate k, x => Real.logb 2 (1 + x.privSinrSlack k) - x.privRateSlack k

/-- Definitional unfolding lemma for `p4ClearedNLP`. -/
theorem p4ClearedNLP_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ) (η : ℝ) :
    p4ClearedNLP hHat δfb δce σnSq Pt rTarget η =
      ⟨scaObjective rTarget η, isEmptyElim, fun j x ↦ match j with
        | .commonShare k => x.commonShare k
        | .perFeedPower m => Pt / Fintype.card ι - perFeedPower x.precoder m
        | .commonSinrSlackNonneg k => x.commonSinrSlack k
        | .privSinrSlackNonneg k => x.privSinrSlack k
        | .privRateSlackNonneg k => x.privRateSlack k
        | .commonSinr k =>
          quadForm (effectiveFeedbackMatrix (hHat k) δfb) x.precoder.common /
            x.commonSinrSlack k - (commonInterference (hHat k) δfb δce x.precoder + σnSq)
        | .privSinr k =>
          quadForm (effectiveFeedbackMatrix (hHat k) δfb) (x.precoder.priv k) /
            x.privSinrSlack k - (privateInterference (hHat k) δfb δce k x.precoder + σnSq)
        | .commonRate k => Real.logb 2 (1 + x.commonSinrSlack k) - ∑ j : κ, x.commonShare j
        | .privRate k => Real.logb 2 (1 + x.privSinrSlack k) - x.privRateSlack k⟩ := by
  refine NonlinearProgram.ext rfl rfl (funext fun j ↦ funext fun _ ↦ ?_)
  cases j <;> rfl

/-- Objective projection of `p4ClearedNLP`. -/
@[simp, grind =]
theorem p4ClearedNLP_obj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ) (η : ℝ) :
    (p4ClearedNLP hHat δfb δce σnSq Pt rTarget η).obj = scaObjective rTarget η :=
  rfl

/-- Fractional (`Eq. (23)` / `\label{PF4CST2}`) nonlinear programming
formulation of `P₄` over `SCAVariables ι κ`. -/
@[expose] noncomputable def p4FracNLP {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (rTarget : κ → ℝ) (η : ℝ) :
    NonlinearProgram (SCAVariables ι κ) Empty (P4IneqIdx ι κ) where
  obj := scaObjective rTarget η
  eqCon := isEmptyElim
  ineqCon
    | .commonShare k, x => x.commonShare k
    | .perFeedPower m, x => Pt / Fintype.card ι - perFeedPower x.precoder m
    | .commonSinrSlackNonneg k, x => x.commonSinrSlack k
    | .privSinrSlackNonneg k, x => x.privSinrSlack k
    | .privRateSlackNonneg k, x => x.privRateSlack k
    | .commonSinr k, x =>
      quadForm (effectiveFeedbackMatrix (hHat k) δfb) x.precoder.common /
          (commonInterference (hHat k) δfb δce x.precoder + σnSq) -
        x.commonSinrSlack k
    | .privSinr k, x =>
      quadForm (effectiveFeedbackMatrix (hHat k) δfb) (x.precoder.priv k) /
          (privateInterference (hHat k) δfb δce k x.precoder + σnSq) -
        x.privSinrSlack k
    | .commonRate k, x => Real.logb 2 (1 + x.commonSinrSlack k) - ∑ j : κ, x.commonShare j
    | .privRate k, x => Real.logb 2 (1 + x.privSinrSlack k) - x.privRateSlack k

/-- Definitional unfolding lemma for `p4FracNLP`. -/
theorem p4FracNLP_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ) (η : ℝ) :
    p4FracNLP hHat δfb δce σnSq Pt rTarget η =
      ⟨scaObjective rTarget η, isEmptyElim, fun j x ↦ match j with
        | .commonShare k => x.commonShare k
        | .perFeedPower m => Pt / Fintype.card ι - perFeedPower x.precoder m
        | .commonSinrSlackNonneg k => x.commonSinrSlack k
        | .privSinrSlackNonneg k => x.privSinrSlack k
        | .privRateSlackNonneg k => x.privRateSlack k
        | .commonSinr k =>
          quadForm (effectiveFeedbackMatrix (hHat k) δfb) x.precoder.common /
              (commonInterference (hHat k) δfb δce x.precoder + σnSq) -
            x.commonSinrSlack k
        | .privSinr k =>
          quadForm (effectiveFeedbackMatrix (hHat k) δfb) (x.precoder.priv k) /
              (privateInterference (hHat k) δfb δce k x.precoder + σnSq) -
            x.privSinrSlack k
        | .commonRate k => Real.logb 2 (1 + x.commonSinrSlack k) - ∑ j : κ, x.commonShare j
        | .privRate k => Real.logb 2 (1 + x.privSinrSlack k) - x.privRateSlack k⟩ := by
  refine NonlinearProgram.ext rfl rfl (funext fun j ↦ funext fun _ ↦ ?_)
  cases j <;> rfl

/-- Objective projection of `p4FracNLP`. -/
@[simp, grind =]
theorem p4FracNLP_obj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ) (η : ℝ) :
    (p4FracNLP hHat δfb δce σnSq Pt rTarget η).obj = scaObjective rTarget η :=
  rfl

/-- Concave inner-approximation surrogate functions for `P₅` around reference iterate `ref`,
indexed by `P4IneqIdx ι κ`, matching `IsFeasibleP5` via `quadOverLinTaylor` and `socRateCon`. -/
@[expose] noncomputable def p5Surrogate {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) :
    P4IneqIdx ι κ → SCAVariables ι κ → SCAVariables ι κ → ℝ
  | .commonShare k, _, x => x.commonShare k
  | .perFeedPower m, _, x => Pt / Fintype.card ι - perFeedPower x.precoder m
  | .commonSinrSlackNonneg k, _, x => x.commonSinrSlack k
  | .privSinrSlackNonneg k, _, x => x.privSinrSlack k
  | .privRateSlackNonneg k, _, x => x.privRateSlack k
  | .commonSinr k, ref, x =>
    quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb) ref.precoder.common
        (ref.commonSinrSlack k) x.precoder.common (x.commonSinrSlack k) -
      (commonInterference (hHat k) δfb δce x.precoder + σnSq)
  | .privSinr k, ref, x =>
    quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb) (ref.precoder.priv k)
        (ref.privSinrSlack k) (x.precoder.priv k) (x.privSinrSlack k) -
      (privateInterference (hHat k) δfb δce k x.precoder + σnSq)
  | .commonRate k, ref, x =>
    socRateCon (ref.commonSinrSlack k) (x.commonSinrSlack k)
      ((∑ j : κ, x.commonShare j) * Real.log 2)
  | .privRate k, ref, x =>
    socRateCon (ref.privSinrSlack k) (x.privSinrSlack k) (x.privRateSlack k * Real.log 2)

/-- Definitional unfolding lemma for `p5Surrogate`. -/
theorem p5Surrogate_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) :
    p5Surrogate hHat δfb δce σnSq Pt = fun j ref x ↦ match j with
      | .commonShare k => x.commonShare k
      | .perFeedPower m => Pt / Fintype.card ι - perFeedPower x.precoder m
      | .commonSinrSlackNonneg k => x.commonSinrSlack k
      | .privSinrSlackNonneg k => x.privSinrSlack k
      | .privRateSlackNonneg k => x.privRateSlack k
      | .commonSinr k =>
        quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb) ref.precoder.common
            (ref.commonSinrSlack k) x.precoder.common (x.commonSinrSlack k) -
          (commonInterference (hHat k) δfb δce x.precoder + σnSq)
      | .privSinr k =>
        quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb) (ref.precoder.priv k)
            (ref.privSinrSlack k) (x.precoder.priv k) (x.privSinrSlack k) -
          (privateInterference (hHat k) δfb δce k x.precoder + σnSq)
      | .commonRate k =>
        socRateCon (ref.commonSinrSlack k) (x.commonSinrSlack k)
          ((∑ j : κ, x.commonShare j) * Real.log 2)
      | .privRate k =>
        socRateCon (ref.privSinrSlack k) (x.privSinrSlack k) (x.privRateSlack k * Real.log 2) := by
  funext j _ _
  cases j <;> rfl

/-- Convex SCA subproblem `P₅(ref)` packaged as an `Optimization.NonlinearProgram`. -/
@[expose] noncomputable def p5SurrogateNLP {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (rTarget : κ → ℝ) (η : ℝ) (ref : SCAVariables ι κ) :
    NonlinearProgram (SCAVariables ι κ) Empty (P4IneqIdx ι κ) where
  obj := scaObjective rTarget η
  eqCon := isEmptyElim
  ineqCon j x := p5Surrogate hHat δfb δce σnSq Pt j ref x

/-- Definitional unfolding lemma for `p5SurrogateNLP`. -/
theorem p5SurrogateNLP_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ) (η : ℝ)
    (ref : SCAVariables ι κ) :
    p5SurrogateNLP hHat δfb δce σnSq Pt rTarget η ref =
      ⟨scaObjective rTarget η, isEmptyElim, fun j x ↦ p5Surrogate hHat δfb δce σnSq Pt j ref x⟩ :=
  rfl

/-- Objective projection of `p5SurrogateNLP`. -/
@[simp, grind =]
theorem p5SurrogateNLP_obj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ) (η : ℝ)
    (ref : SCAVariables ι κ) :
    (p5SurrogateNLP hHat δfb δce σnSq Pt rTarget η ref).obj = scaObjective rTarget η :=
  rfl

/-- Inequality constraint projection of `p5SurrogateNLP`. -/
@[simp, grind =]
theorem p5SurrogateNLP_ineqCon {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ)
    (η : ℝ) (ref : SCAVariables ι κ) (j : P4IneqIdx ι κ) (x : SCAVariables ι κ) :
    (p5SurrogateNLP hHat δfb δce σnSq Pt rTarget η ref).ineqCon j x =
      p5Surrogate hHat δfb δce σnSq Pt j ref x :=
  rfl

/-- Feasibility of `p4FracNLP` is unconditionally equivalent to `IsFeasibleP4Vars`. -/
theorem p4FracNLP_isFeasible_iff_isFeasibleP4Vars {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (rTarget : κ → ℝ) (η : ℝ) (x : SCAVariables ι κ) :
    (p4FracNLP hHat δfb δce σnSq Pt rTarget η).IsFeasible x ↔
      IsFeasibleP4Vars hHat δfb δce σnSq Pt x := by
  rw [NonlinearProgram.isFeasible_iff, isFeasibleP4Vars_iff]
  constructor
  · rintro ⟨_, hineq⟩
    refine ⟨fun k ↦ ?_, fun m ↦ ?_, fun k ↦ ⟨?_, ?_, ?_⟩, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
      fun k ↦ ?_⟩
    · exact hineq (.commonShare k)
    · exact sub_nonneg.mp (hineq (.perFeedPower m))
    · exact hineq (.commonSinrSlackNonneg k)
    · exact hineq (.privSinrSlackNonneg k)
    · exact hineq (.privRateSlackNonneg k)
    · exact sub_nonneg.mp (hineq (.commonRate k))
    · exact sub_nonneg.mp (hineq (.commonSinr k))
    · exact sub_nonneg.mp (hineq (.privRate k))
    · exact sub_nonneg.mp (hineq (.privSinr k))
  · rintro ⟨hshare, hpow, hslack, hcommRate, hcommSinr, hprivRate, hprivSinr⟩
    refine ⟨isEmptyElim, fun j ↦ ?_⟩
    cases j with
    | commonShare k => exact hshare k
    | perFeedPower m => exact sub_nonneg.mpr (hpow m)
    | commonSinrSlackNonneg k => exact (hslack k).1
    | privSinrSlackNonneg k => exact (hslack k).2.1
    | privRateSlackNonneg k => exact (hslack k).2.2
    | commonSinr k => exact sub_nonneg.mpr (hcommSinr k)
    | privSinr k => exact sub_nonneg.mpr (hprivSinr k)
    | commonRate k => exact sub_nonneg.mpr (hcommRate k)
    | privRate k => exact sub_nonneg.mpr (hprivRate k)

/-- Equivalence between feasibility for the cleared-denominator NLP `p4ClearedNLP` and
`IsFeasibleP4Vars` whenever `0 < σnSq` and all common/private SINR slacks at `x` are positive. -/
theorem p4ClearedNLP_isFeasible_iff_isFeasibleP4Vars {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) (rTarget : κ → ℝ) (η : ℝ) {x : SCAVariables ι κ}
    (hcomm : ∀ k : κ, 0 < x.commonSinrSlack k) (hpriv : ∀ k : κ, 0 < x.privSinrSlack k) :
    (p4ClearedNLP hHat δfb δce σnSq Pt rTarget η).IsFeasible x ↔
      IsFeasibleP4Vars hHat δfb δce σnSq Pt x := by
  rw [NonlinearProgram.isFeasible_iff, isFeasibleP4Vars_iff]
  have hcomm_iff : ∀ k : κ,
      0 ≤ quadForm (effectiveFeedbackMatrix (hHat k) δfb) x.precoder.common /
          x.commonSinrSlack k - (commonInterference (hHat k) δfb δce x.precoder + σnSq) ↔
        x.commonSinrSlack k ≤ quadForm (effectiveFeedbackMatrix (hHat k) δfb) x.precoder.common /
          (commonInterference (hHat k) δfb δce x.precoder + σnSq) := fun k ↦ by
    have hden : 0 < commonInterference (hHat k) δfb δce x.precoder + σnSq := by
      linarith [commonInterference_nonneg (hHat k) δfb δce x.precoder]
    rw [sub_nonneg, le_div_iff₀ (hcomm k), mul_comm, ← le_div_iff₀ hden]
  have hpriv_iff : ∀ k : κ,
      0 ≤ quadForm (effectiveFeedbackMatrix (hHat k) δfb) (x.precoder.priv k) /
          x.privSinrSlack k - (privateInterference (hHat k) δfb δce k x.precoder + σnSq) ↔
        x.privSinrSlack k ≤ quadForm (effectiveFeedbackMatrix (hHat k) δfb) (x.precoder.priv k) /
          (privateInterference (hHat k) δfb δce k x.precoder + σnSq) := fun k ↦ by
    have hden : 0 < privateInterference (hHat k) δfb δce k x.precoder + σnSq := by
      linarith [privateInterference_nonneg (hHat k) δfb δce k x.precoder]
    rw [sub_nonneg, le_div_iff₀ (hpriv k), mul_comm, ← le_div_iff₀ hden]
  constructor
  · rintro ⟨_, hineq⟩
    refine ⟨fun k ↦ ?_, fun m ↦ ?_, fun k ↦ ⟨?_, ?_, ?_⟩, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
      fun k ↦ ?_⟩
    · exact hineq (.commonShare k)
    · exact sub_nonneg.mp (hineq (.perFeedPower m))
    · exact hineq (.commonSinrSlackNonneg k)
    · exact hineq (.privSinrSlackNonneg k)
    · exact hineq (.privRateSlackNonneg k)
    · exact sub_nonneg.mp (hineq (.commonRate k))
    · exact (hcomm_iff k).mp (hineq (.commonSinr k))
    · exact sub_nonneg.mp (hineq (.privRate k))
    · exact (hpriv_iff k).mp (hineq (.privSinr k))
  · rintro ⟨hshare, hpow, hslack, hcommRate, hcommSinr, hprivRate, hprivSinr⟩
    refine ⟨isEmptyElim, fun j ↦ ?_⟩
    cases j with
    | commonShare k => exact hshare k
    | perFeedPower m => exact sub_nonneg.mpr (hpow m)
    | commonSinrSlackNonneg k => exact (hslack k).1
    | privSinrSlackNonneg k => exact (hslack k).2.1
    | privRateSlackNonneg k => exact (hslack k).2.2
    | commonSinr k => exact (hcomm_iff k).mpr (hcommSinr k)
    | privSinr k => exact (hpriv_iff k).mpr (hprivSinr k)
    | commonRate k => exact sub_nonneg.mpr (hcommRate k)
    | privRate k => exact sub_nonneg.mpr (hprivRate k)

/-- Nonnegativity of all nine `p5Surrogate` components characterizes `IsFeasibleP5`. -/
theorem forall_nonneg_p5Surrogate_iff_isFeasibleP5 {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (ref x : SCAVariables ι κ) :
    (∀ j : P4IneqIdx ι κ, 0 ≤ p5Surrogate hHat δfb δce σnSq Pt j ref x) ↔
      IsFeasibleP5 hHat δfb δce σnSq Pt ref x := by
  rw [isFeasibleP5_iff]
  constructor
  · intro h
    refine ⟨fun k ↦ h (.commonShare k), fun m ↦ sub_nonneg.mp (h (.perFeedPower m)),
      fun k ↦ ⟨h (.commonSinrSlackNonneg k), h (.privSinrSlackNonneg k),
        h (.privRateSlackNonneg k)⟩,
      fun k ↦ sub_nonneg.mp (h (.commonSinr k)), fun k ↦ sub_nonneg.mp (h (.privSinr k)),
      fun k ↦ (socRateCon_nonneg_iff_isSOCRateBound _ _ _).mp (h (.commonRate k)),
      fun k ↦ (socRateCon_nonneg_iff_isSOCRateBound _ _ _).mp (h (.privRate k))⟩
  · rintro ⟨hshare, hpow, hslack, hcommSinr, hprivSinr, hcommSOC, hprivSOC⟩ j
    cases j with
    | commonShare k => exact hshare k
    | perFeedPower m => exact sub_nonneg.mpr (hpow m)
    | commonSinrSlackNonneg k => exact (hslack k).1
    | privSinrSlackNonneg k => exact (hslack k).2.1
    | privRateSlackNonneg k => exact (hslack k).2.2
    | commonSinr k => exact sub_nonneg.mpr (hcommSinr k)
    | privSinr k => exact sub_nonneg.mpr (hprivSinr k)
    | commonRate k => exact (socRateCon_nonneg_iff_isSOCRateBound _ _ _).mpr (hcommSOC k)
    | privRate k => exact (socRateCon_nonneg_iff_isSOCRateBound _ _ _).mpr (hprivSOC k)

/-- Feasibility of `p5SurrogateNLP` is equivalent to `IsFeasibleP5`. -/
theorem p5SurrogateNLP_isFeasible_iff_isFeasibleP5 {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (rTarget : κ → ℝ) (η : ℝ) (ref x : SCAVariables ι κ) :
    (p5SurrogateNLP hHat δfb δce σnSq Pt rTarget η ref).IsFeasible x ↔
      IsFeasibleP5 hHat δfb δce σnSq Pt ref x := by
  rw [NonlinearProgram.isFeasible_iff, ← forall_nonneg_p5Surrogate_iff_isFeasibleP5]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isEmptyElim, h⟩⟩

/-- Strict positivity of all nine `p5Surrogate` components characterizes `IsStrictFeasibleP5`. -/
theorem forall_pos_p5Surrogate_iff_isStrictFeasibleP5 {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (ref x : SCAVariables ι κ) :
    (∀ j : P4IneqIdx ι κ, 0 < p5Surrogate hHat δfb δce σnSq Pt j ref x) ↔
      IsStrictFeasibleP5 hHat δfb δce σnSq Pt ref x := by
  rw [isStrictFeasibleP5_iff]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsoc_pos : ∀ a₀ a r : ℝ,
      0 < socRateCon a₀ a r ↔
        ‖WithLp.toLp 2 (![2 * Real.sqrt (socU a₀), a - socV a₀ + r] : Fin 2 → ℝ)‖ <
          a + socV a₀ - r := fun a₀ a r ↦ by
    rw [socRateCon_def, div_pos_iff_of_pos_right hlog2, sub_pos]
  constructor
  · intro h
    refine ⟨fun k ↦ h (.commonShare k), fun m ↦ sub_pos.mp (h (.perFeedPower m)),
      fun k ↦ ⟨h (.commonSinrSlackNonneg k), h (.privSinrSlackNonneg k),
        h (.privRateSlackNonneg k)⟩,
      fun k ↦ sub_pos.mp (h (.commonSinr k)), fun k ↦ sub_pos.mp (h (.privSinr k)),
      fun k ↦ (hsoc_pos _ _ _).mp (h (.commonRate k)),
      fun k ↦ (hsoc_pos _ _ _).mp (h (.privRate k))⟩
  · rintro ⟨hshare, hpow, hslack, hcommSinr, hprivSinr, hcommSOC, hprivSOC⟩ j
    cases j with
    | commonShare k => exact hshare k
    | perFeedPower m => exact sub_pos.mpr (hpow m)
    | commonSinrSlackNonneg k => exact (hslack k).1
    | privSinrSlackNonneg k => exact (hslack k).2.1
    | privRateSlackNonneg k => exact (hslack k).2.2
    | commonSinr k => exact sub_pos.mpr (hcommSinr k)
    | privSinr k => exact sub_pos.mpr (hprivSinr k)
    | commonRate k => exact (hsoc_pos _ _ _).mpr (hcommSOC k)
    | privRate k => exact (hsoc_pos _ _ _).mpr (hprivSOC k)

/-! ### Continuity, Concavity, and Differentiability of `p5Surrogate` -/

private lemma blm_commonPrecoder {ι κ : Type*} [Fintype ι] [Fintype κ] :
    IsBoundedLinearMap ℝ (fun x : SCAVariables ι κ ↦ x.precoder.common) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨1, zero_lt_one, fun x ↦ by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 : ‖x.precoder.common‖ ^ 2 ≤ ‖x.precoder‖ ^ 2 := by
      rw [RSMAPrecoder.norm_sq_eq]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) (SCAVariables.norm_precoder_le x) 2)⟩

private lemma blm_privPrecoder {ι κ : Type*} [Fintype ι] [Fintype κ] (k : κ) :
    IsBoundedLinearMap ℝ (fun x : SCAVariables ι κ ↦ x.precoder.priv k) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨1, zero_lt_one, fun x ↦ by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 : ‖x.precoder.priv k‖ ^ 2 ≤ ‖x.precoder‖ ^ 2 := by
      rw [RSMAPrecoder.norm_sq_eq]
      have hle : ‖x.precoder.priv k‖ ^ 2 ≤ ∑ j : κ, ‖x.precoder.priv j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : κ ↦ ‖x.precoder.priv j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
      linarith [sq_nonneg ‖x.precoder.common‖]
    exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) (SCAVariables.norm_precoder_le x) 2)⟩

private lemma blm_commonShare {ι κ : Type*} [Fintype ι] [Fintype κ] (k : κ) :
    IsBoundedLinearMap ℝ (fun x : SCAVariables ι κ ↦ x.commonShare k) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨1, zero_lt_one, fun x ↦ by
    simpa only [Real.norm_eq_abs, one_mul] using SCAVariables.abs_commonShare_le x k⟩

private lemma blm_privRateSlack {ι κ : Type*} [Fintype ι] [Fintype κ] (k : κ) :
    IsBoundedLinearMap ℝ (fun x : SCAVariables ι κ ↦ x.privRateSlack k) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨1, zero_lt_one, fun x ↦ by
    simpa only [Real.norm_eq_abs, one_mul] using SCAVariables.abs_privRateSlack_le x k⟩

private lemma blm_commonSinrSlack {ι κ : Type*} [Fintype ι] [Fintype κ] (k : κ) :
    IsBoundedLinearMap ℝ (fun x : SCAVariables ι κ ↦ x.commonSinrSlack k) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨1, zero_lt_one, fun x ↦ by
    simpa only [Real.norm_eq_abs, one_mul] using SCAVariables.abs_commonSinrSlack_le x k⟩

private lemma blm_privSinrSlack {ι κ : Type*} [Fintype ι] [Fintype κ] (k : κ) :
    IsBoundedLinearMap ℝ (fun x : SCAVariables ι κ ↦ x.privSinrSlack k) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨1, zero_lt_one, fun x ↦ by
    simpa only [Real.norm_eq_abs, one_mul] using SCAVariables.abs_privSinrSlack_le x k⟩

private lemma blm_coordComplex {ι : Type*} [Fintype ι] (m : ι) :
    IsBoundedLinearMap ℝ (fun p : EuclideanSpace ℂ ι ↦ p.ofLp m) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨1, zero_lt_one, fun p ↦ by rw [one_mul]; exact PiLp.norm_apply_le p m⟩

private lemma continuous_finset_sum' {E R α : Type*} [TopologicalSpace E]
    [AddCommMonoid R] [TopologicalSpace R] [ContinuousAdd R]
    (s : Finset α) (f : α → E → R) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_quadOverLinTaylor_joint {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] (M : Matrix ι ι ℂ)
    {proj : E → EuclideanSpace ℂ ι} {slack : E → ℝ} {xStar z : E}
    (hproj_c : Continuous proj) (hslack_c : Continuous slack) (hslack_ne : slack xStar ≠ 0) :
    ContinuousAt (fun q : E × E ↦
      quadOverLinTaylor M (proj q.1) (slack q.1) (proj q.2) (slack q.2)) (xStar, z) := by
  have hp1 : Continuous (fun q : E × E ↦ proj q.1) := hproj_c.comp continuous_fst
  have hp2 : Continuous (fun q : E × E ↦ proj q.2) := hproj_c.comp continuous_snd
  have hs1 : Continuous (fun q : E × E ↦ slack q.1) := hslack_c.comp continuous_fst
  have hs2 : Continuous (fun q : E × E ↦ slack q.2) := hslack_c.comp continuous_snd
  have hcross : Continuous (fun q : E × E ↦
      2 * (star (proj q.1).ofLp ⬝ᵥ M.mulVec (proj q.2).ofLp).re) := by
    refine continuous_const.mul (Complex.continuous_re.comp ?_)
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine continuous_finset_sum' Finset.univ _ fun i _ ↦
      continuous_finset_sum' Finset.univ _ fun j _ ↦ ?_
    exact (continuous_star.comp ((blm_coordComplex i).continuous.comp hp1)).mul
      (continuous_const.mul ((blm_coordComplex j).continuous.comp hp2))
  have hquad1 : Continuous (fun q : E × E ↦ quadForm M (proj q.1)) :=
    continuous_iff_continuousAt.mpr fun q ↦
      ContinuousAt.comp (g := quadForm M) (differentiableAt_quadForm M (proj q.1)).continuousAt
        hp1.continuousAt
  have hterm1 : ContinuousAt (fun q : E × E ↦
      2 * (star (proj q.1).ofLp ⬝ᵥ M.mulVec (proj q.2).ofLp).re / slack q.1) (xStar, z) :=
    hcross.continuousAt.div hs1.continuousAt hslack_ne
  have hterm2 : ContinuousAt (fun q : E × E ↦
      quadForm M (proj q.1) / slack q.1 ^ 2 * slack q.2) (xStar, z) :=
    ((hquad1.continuousAt.div (hs1.pow 2).continuousAt (pow_ne_zero 2 hslack_ne)).mul
      hs2.continuousAt)
  have hfn :
      (fun q : E × E ↦ quadOverLinTaylor M (proj q.1) (slack q.1) (proj q.2) (slack q.2)) =
        fun q ↦ (2 * (star (proj q.1).ofLp ⬝ᵥ M.mulVec (proj q.2).ofLp).re / slack q.1) -
          (quadForm M (proj q.1) / slack q.1 ^ 2 * slack q.2) := rfl
  rw [hfn]
  exact hterm1.sub hterm2

private lemma norm_socPair_eq_sqrt_any (u y : ℝ) :
    ‖WithLp.toLp 2 (![2 * Real.sqrt u, y] : Fin 2 → ℝ)‖ =
      Real.sqrt ((2 * Real.sqrt u) ^ 2 + y ^ 2) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, sq_abs]

private lemma continuousAt_socRateCon_joint {a₀ : ℝ} (ha₀ : 0 < 1 + a₀) (a r : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ socRateCon q.1 q.2.1 q.2.2) (a₀, a, r) := by
  have h1a : Continuous (fun q : ℝ × ℝ × ℝ ↦ 1 + q.1) := continuous_const.add continuous_fst
  have hlog : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ Real.log (1 + q.1)) (a₀, a, r) :=
    ContinuousAt.comp (g := Real.log) (Real.continuousAt_log ha₀.ne') h1a.continuousAt
  have hdiv : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.1 / (1 + q.1)) (a₀, a, r) :=
    continuous_fst.continuousAt.div h1a.continuousAt ha₀.ne'
  have hv : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ socV q.1) (a₀, a, r) := hlog.add hdiv
  have hu : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ socU q.1) (a₀, a, r) :=
    (continuous_fst.pow 2).continuousAt.div h1a.continuousAt ha₀.ne'
  have ha_c : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1) (a₀, a, r) :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hr_c : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (a₀, a, r) :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hsqrt_u : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ 2 * Real.sqrt (socU q.1)) (a₀, a, r) :=
    continuousAt_const.mul
      (ContinuousAt.comp (g := Real.sqrt) Real.continuous_sqrt.continuousAt hu)
  have hy : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1 - socV q.1 + q.2.2) (a₀, a, r) :=
    (ha_c.sub hv).add hr_c
  have hnorm : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦
      ‖WithLp.toLp 2 (![2 * Real.sqrt (socU q.1), q.2.1 - socV q.1 + q.2.2] : Fin 2 → ℝ)‖)
      (a₀, a, r) := by
    simp_rw [norm_socPair_eq_sqrt_any]
    exact ContinuousAt.comp (g := Real.sqrt) Real.continuous_sqrt.continuousAt
      ((hsqrt_u.pow 2).add (hy.pow 2))
  have hfn :
      (fun q : ℝ × ℝ × ℝ ↦ socRateCon q.1 q.2.1 q.2.2) =
        fun q ↦ (q.2.1 + socV q.1 - q.2.2 -
          ‖WithLp.toLp 2 (![2 * Real.sqrt (socU q.1), q.2.1 - socV q.1 + q.2.2] : Fin 2 → ℝ)‖) /
          Real.log 2 := rfl
  rw [hfn]
  exact (((ha_c.add hv).sub hr_c).sub hnorm).div_const (Real.log 2)

/-- Joint continuity of `(ref, x) ↦ p5Surrogate ... j ref x` at `(xStar, xStar)` whenever `xStar`
has strictly positive common and private SINR slacks. -/
theorem continuousAt_joint_p5Surrogate {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    {xStar : SCAVariables ι κ}
    (hcomm : ∀ k : κ, 0 < xStar.commonSinrSlack k)
    (hpriv : ∀ k : κ, 0 < xStar.privSinrSlack k)
    (j : P4IneqIdx ι κ) :
    ContinuousAt (Function.uncurry (p5Surrogate hHat δfb δce σnSq Pt j)) (xStar, xStar) := by
  have hsnd : ContinuousAt (Prod.snd : SCAVariables ι κ × SCAVariables ι κ → SCAVariables ι κ)
      (xStar, xStar) := continuous_snd.continuousAt
  cases j with
  | commonShare k =>
    exact ((blm_commonShare k).continuous.comp continuous_snd).continuousAt
  | perFeedPower m =>
    have hp : ContinuousAt (fun z : SCAVariables ι κ ↦ perFeedPower z.precoder m) xStar :=
      (differentiableAt_perFeedPower m xStar).continuousAt
    exact continuousAt_const.sub (ContinuousAt.comp_of_eq hp hsnd rfl)
  | commonSinrSlackNonneg k =>
    exact ((blm_commonSinrSlack k).continuous.comp continuous_snd).continuousAt
  | privSinrSlackNonneg k =>
    exact ((blm_privSinrSlack k).continuous.comp continuous_snd).continuousAt
  | privRateSlackNonneg k =>
    exact ((blm_privRateSlack k).continuous.comp continuous_snd).continuousAt
  | commonSinr k =>
    have hq := continuousAt_quadOverLinTaylor_joint (effectiveFeedbackMatrix (hHat k) δfb)
      (z := xStar) blm_commonPrecoder.continuous (blm_commonSinrSlack k).continuous
      (hcomm k).ne'
    have hi : ContinuousAt (fun q : SCAVariables ι κ × SCAVariables ι κ ↦
        commonInterference (hHat k) δfb δce q.2.precoder + σnSq) (xStar, xStar) :=
      ((differentiableAt_commonInterference (hHat k) δfb δce xStar).continuousAt.comp hsnd).add
        continuousAt_const
    exact hq.sub hi
  | privSinr k =>
    have hq := continuousAt_quadOverLinTaylor_joint (effectiveFeedbackMatrix (hHat k) δfb)
      (z := xStar) (blm_privPrecoder k).continuous (blm_privSinrSlack k).continuous
      (hpriv k).ne'
    have hi : ContinuousAt (fun q : SCAVariables ι κ × SCAVariables ι κ ↦
        privateInterference (hHat k) δfb δce k q.2.precoder + σnSq) (xStar, xStar) :=
      ((differentiableAt_privateInterference (hHat k) δfb δce k xStar).continuousAt.comp hsnd).add
        continuousAt_const
    exact hq.sub hi
  | commonRate k =>
    have ha1 : 0 < 1 + xStar.commonSinrSlack k := by linarith [hcomm k]
    have hmap : Continuous (fun q : SCAVariables ι κ × SCAVariables ι κ ↦
        (q.1.commonSinrSlack k, q.2.commonSinrSlack k,
          (∑ j : κ, q.2.commonShare j) * Real.log 2)) :=
      ((blm_commonSinrSlack k).continuous.comp continuous_fst).prodMk
        (((blm_commonSinrSlack k).continuous.comp continuous_snd).prodMk
          ((continuous_finset_sum' Finset.univ _ fun j _ ↦
            (blm_commonShare j).continuous.comp continuous_snd).mul continuous_const))
    exact (continuousAt_socRateCon_joint ha1 (xStar.commonSinrSlack k)
      ((∑ j : κ, xStar.commonShare j) * Real.log 2)).comp (x := (xStar, xStar)) hmap.continuousAt
  | privRate k =>
    have hb1 : 0 < 1 + xStar.privSinrSlack k := by linarith [hpriv k]
    have hmap : Continuous (fun q : SCAVariables ι κ × SCAVariables ι κ ↦
        (q.1.privSinrSlack k, q.2.privSinrSlack k, q.2.privRateSlack k * Real.log 2)) :=
      ((blm_privSinrSlack k).continuous.comp continuous_fst).prodMk
        (((blm_privSinrSlack k).continuous.comp continuous_snd).prodMk
          (((blm_privRateSlack k).continuous.comp continuous_snd).mul continuous_const))
    exact (continuousAt_socRateCon_joint hb1 (xStar.privSinrSlack k)
      (xStar.privRateSlack k * Real.log 2)).comp (x := (xStar, xStar)) hmap.continuousAt

/-- Anchor continuity of `y ↦ p5Surrogate ... j y z` at `xStar` for every fixed `z`, whenever
`xStar` has strictly positive common and private SINR slacks. -/
theorem continuousAt_anchor_p5Surrogate {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    {xStar : SCAVariables ι κ}
    (hcomm : ∀ k : κ, 0 < xStar.commonSinrSlack k)
    (hpriv : ∀ k : κ, 0 < xStar.privSinrSlack k)
    (j : P4IneqIdx ι κ) (z : SCAVariables ι κ) :
    ContinuousAt (fun y : SCAVariables ι κ ↦ p5Surrogate hHat δfb δce σnSq Pt j y z) xStar := by
  cases j with
  | commonShare k => exact continuousAt_const
  | perFeedPower m => exact continuousAt_const
  | commonSinrSlackNonneg k => exact continuousAt_const
  | privSinrSlackNonneg k => exact continuousAt_const
  | privRateSlackNonneg k => exact continuousAt_const
  | commonSinr k =>
    have hq := continuousAt_quadOverLinTaylor_joint (effectiveFeedbackMatrix (hHat k) δfb)
      (z := z) blm_commonPrecoder.continuous (blm_commonSinrSlack k).continuous (hcomm k).ne'
    have hid : ContinuousAt (fun y : SCAVariables ι κ ↦ (y, z)) xStar :=
      continuousAt_id.prodMk continuousAt_const
    exact (hq.comp (x := xStar) hid).sub continuousAt_const
  | privSinr k =>
    have hq := continuousAt_quadOverLinTaylor_joint (effectiveFeedbackMatrix (hHat k) δfb)
      (z := z) (blm_privPrecoder k).continuous (blm_privSinrSlack k).continuous (hpriv k).ne'
    have hid : ContinuousAt (fun y : SCAVariables ι κ ↦ (y, z)) xStar :=
      continuousAt_id.prodMk continuousAt_const
    exact (hq.comp (x := xStar) hid).sub continuousAt_const
  | commonRate k =>
    have ha1 : 0 < 1 + xStar.commonSinrSlack k := by linarith [hcomm k]
    have hmap : ContinuousAt (fun y : SCAVariables ι κ ↦
        (y.commonSinrSlack k, z.commonSinrSlack k,
          (∑ j : κ, z.commonShare j) * Real.log 2)) xStar :=
      ((blm_commonSinrSlack k).continuous.prodMk
        (continuous_const.prodMk continuous_const)).continuousAt
    exact (continuousAt_socRateCon_joint ha1 (z.commonSinrSlack k)
      ((∑ j : κ, z.commonShare j) * Real.log 2)).comp (x := xStar) hmap
  | privRate k =>
    have hb1 : 0 < 1 + xStar.privSinrSlack k := by linarith [hpriv k]
    have hmap : ContinuousAt (fun y : SCAVariables ι κ ↦
        (y.privSinrSlack k, z.privSinrSlack k, z.privRateSlack k * Real.log 2)) xStar :=
      ((blm_privSinrSlack k).continuous.prodMk
        (continuous_const.prodMk continuous_const)).continuousAt
    exact (continuousAt_socRateCon_joint hb1 (z.privSinrSlack k)
      (z.privRateSlack k * Real.log 2)).comp (x := xStar) hmap

private lemma convexOn_norm_sq_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hid :
      (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * (‖x‖ - ‖y‖) ^ 2 := by
    have ha_eq : a * (a + b) = a := by rw [hab, mul_one]
    have hb_eq : b * (a + b) = b := by rw [hab, mul_one]
    calc
      (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * (a + b) * ‖x‖ ^ 2 + b * (a + b) * ‖y‖ ^ 2 - a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
      _ = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * (‖x‖ - ‖y‖) ^ 2 := by rw [ha_eq, hb_eq]
  have hnonneg : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := by positivity
  simp only [smul_eq_mul]
  linarith

private lemma convexOn_finset_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨convex_univ, fun _ _ _ _ _ _ _ ↦ by simp [smul_eq_mul]⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def commonPrecoderLM {ι κ : Type*} :
    SCAVariables ι κ →ₗ[ℝ] EuclideanSpace ℂ ι where
  toFun x := x.precoder.common
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def privPrecoderLM {ι κ : Type*} (k : κ) :
    SCAVariables ι κ →ₗ[ℝ] EuclideanSpace ℂ ι where
  toFun x := x.precoder.priv k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def commonPrecoderEntryLM {ι κ : Type*} (m : ι) :
    SCAVariables ι κ →ₗ[ℝ] ℂ where
  toFun x := x.precoder.common.ofLp m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def privPrecoderEntryLM {ι κ : Type*} (k : κ) (m : ι) :
    SCAVariables ι κ →ₗ[ℝ] ℂ where
  toFun x := (x.precoder.priv k).ofLp m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def commonShareLM {ι κ : Type*} (k : κ) :
    SCAVariables ι κ →ₗ[ℝ] ℝ where
  toFun x := x.commonShare k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def privRateSlackLM {ι κ : Type*} (k : κ) :
    SCAVariables ι κ →ₗ[ℝ] ℝ where
  toFun x := x.privRateSlack k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def commonSinrSlackLM {ι κ : Type*} (k : κ) :
    SCAVariables ι κ →ₗ[ℝ] ℝ where
  toFun x := x.commonSinrSlack k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def privSinrSlackLM {ι κ : Type*} (k : κ) :
    SCAVariables ι κ →ₗ[ℝ] ℝ where
  toFun x := x.privSinrSlack k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def quadOverLinTaylorSCALM {ι κ : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (p₀ : EuclideanSpace ℂ ι) (a₀ : ℝ) (proj : SCAVariables ι κ →ₗ[ℝ] EuclideanSpace ℂ ι)
    (slack : SCAVariables ι κ →ₗ[ℝ] ℝ) : SCAVariables ι κ →ₗ[ℝ] ℝ where
  toFun x := quadOverLinTaylor M p₀ a₀ (proj x) (slack x)
  map_add' x y := by
    rw [quadOverLinTaylor_def, quadOverLinTaylor_def, quadOverLinTaylor_def, map_add, map_add]
    have hvec : (proj x + proj y).ofLp = (proj x).ofLp + (proj y).ofLp := rfl
    rw [hvec, Matrix.mulVec_add, dotProduct_add, Complex.add_re]
    ring
  map_smul' r x := by
    rw [quadOverLinTaylor_def, quadOverLinTaylor_def, map_smul, map_smul]
    have hvec : (r • proj x).ofLp = (r : ℂ) • (proj x).ofLp := by
      ext i; simp [Complex.real_smul]
    rw [hvec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
      RingHom.id_apply, smul_eq_mul]
    ring

private lemma concaveOn_linearMap {E : Type*} [AddCommGroup E] [Module ℝ E] (L : E →ₗ[ℝ] ℝ) :
    ConcaveOn ℝ Set.univ L :=
  ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]⟩

private lemma convexOn_perFeedPower_univ {ι κ : Type*} [Fintype κ] (m : ι) :
    ConvexOn ℝ Set.univ (fun x : SCAVariables ι κ ↦ perFeedPower x.precoder m) := by
  have hfn :
      (fun x : SCAVariables ι κ ↦ perFeedPower x.precoder m) =
        fun x ↦ ‖commonPrecoderEntryLM m x‖ ^ 2 + ∑ k : κ, ‖privPrecoderEntryLM k m x‖ ^ 2 := by
    ext x; rfl
  rw [hfn]
  refine (convexOn_norm_sq_real.comp_linearMap (commonPrecoderEntryLM m)).add ?_
  exact convexOn_finset_sum Finset.univ _ fun k _ ↦
    convexOn_norm_sq_real.comp_linearMap (privPrecoderEntryLM k m)

private lemma convexOn_commonInterference_univ {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) :
    ConvexOn ℝ Set.univ
      (fun x : SCAVariables ι κ ↦ commonInterference hHat δfb δce x.precoder) := by
  have hfn :
      (fun x : SCAVariables ι κ ↦ commonInterference hHat δfb δce x.precoder) =
        fun x ↦
          quadForm (effectiveSelfInterfMatrix hHat δfb δce) (commonPrecoderLM x) +
            ∑ j : κ, quadForm (effectiveSelfInterfMatrix hHat δfb δce) (privPrecoderLM j x) +
            ∑ j : κ, quadForm (effectiveFeedbackMatrix hHat δfb) (privPrecoderLM j x) := by
    ext x; rfl
  rw [hfn]
  have hself := convexOn_quadForm (posSemidef_effectiveSelfInterfMatrix hHat δfb δce)
  have hfb := convexOn_quadForm (posSemidef_effectiveFeedbackMatrix hHat δfb)
  refine ((hself.comp_linearMap commonPrecoderLM).add
    (convexOn_finset_sum Finset.univ _ fun j _ ↦ hself.comp_linearMap (privPrecoderLM j))).add
    (convexOn_finset_sum Finset.univ _ fun j _ ↦ hfb.comp_linearMap (privPrecoderLM j))

private lemma convexOn_privateInterference_univ {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (k : κ) :
    ConvexOn ℝ Set.univ
      (fun x : SCAVariables ι κ ↦ privateInterference hHat δfb δce k x.precoder) := by
  have hfn :
      (fun x : SCAVariables ι κ ↦ privateInterference hHat δfb δce k x.precoder) =
        fun x ↦
          quadForm (effectiveSelfInterfMatrix hHat δfb δce) (commonPrecoderLM x) +
            ∑ j : κ, quadForm (effectiveSelfInterfMatrix hHat δfb δce) (privPrecoderLM j x) +
            ∑ j ∈ Finset.univ.erase k,
              quadForm (effectiveFeedbackMatrix hHat δfb) (privPrecoderLM j x) := by
    ext x; rfl
  rw [hfn]
  have hself := convexOn_quadForm (posSemidef_effectiveSelfInterfMatrix hHat δfb δce)
  have hfb := convexOn_quadForm (posSemidef_effectiveFeedbackMatrix hHat δfb)
  refine ((hself.comp_linearMap commonPrecoderLM).add
    (convexOn_finset_sum Finset.univ _ fun j _ ↦ hself.comp_linearMap (privPrecoderLM j))).add
    (convexOn_finset_sum (Finset.univ.erase k) _ fun j _ ↦ hfb.comp_linearMap (privPrecoderLM j))

private lemma concaveOn_socRateCon_comp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a₀ : ℝ) (aL rL : E →ₗ[ℝ] ℝ) :
    ConcaveOn ℝ Set.univ (fun z : E ↦ socRateCon a₀ (aL z) (rL z * Real.log 2)) := by
  let c₀ : ℝ := 2 * Real.sqrt (socU a₀)
  let v : E → EuclideanSpace ℝ (Fin 2) := fun z ↦
    WithLp.toLp 2 (![c₀, aL z - socV a₀ + rL z * Real.log 2] : Fin 2 → ℝ)
  have hv_comb : ∀ x y : E, ∀ s t : ℝ, s + t = 1 →
      v (s • x + t • y) = s • v x + t • v y := fun x y s t hst ↦ by
    ext i
    fin_cases i
    · change c₀ = s * c₀ + t * c₀
      linear_combination c₀ * hst.symm
    · change aL (s • x + t • y) - socV a₀ + rL (s • x + t • y) * Real.log 2 =
        s * (aL x - socV a₀ + rL x * Real.log 2) + t * (aL y - socV a₀ + rL y * Real.log 2)
      simp only [map_add, map_smul, smul_eq_mul]
      linear_combination (-socV a₀) * hst.symm
  have hnorm_conv : ConvexOn ℝ Set.univ (fun z : E ↦ ‖v z‖) := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
    dsimp only
    rw [hv_comb x y s t hst, smul_eq_mul, smul_eq_mul]
    exact (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht])
  have hlin_conc : ConcaveOn ℝ Set.univ (fun z : E ↦ aL z + socV a₀ - rL z * Real.log 2) := by
    refine ⟨convex_univ, fun x _ y _ s t _ _ hst ↦ ?_⟩
    dsimp only
    simp only [map_add, map_smul, smul_eq_mul]
    exact le_of_eq (by linear_combination (socV a₀) * hst)
  have hnum_conc : ConcaveOn ℝ Set.univ
      (fun z : E ↦ (aL z + socV a₀ - rL z * Real.log 2) - ‖v z‖) :=
    hlin_conc.add hnorm_conv.neg
  have hlog2_pos : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos one_lt_two).le
  simpa only [socRateCon_def, v, c₀, smul_eq_mul, div_eq_inv_mul] using
    hnum_conc.smul hlog2_pos

/-- Global concavity of every surrogate constraint `z ↦ p5Surrogate ... j xStar z` on
`Set.univ`. -/
theorem concaveOn_p5Surrogate {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (xStar : SCAVariables ι κ)
    (j : P4IneqIdx ι κ) :
    ConcaveOn ℝ Set.univ (p5Surrogate hHat δfb δce σnSq Pt j xStar) := by
  cases j with
  | commonShare k => exact concaveOn_linearMap (commonShareLM k)
  | perFeedPower m =>
    exact (concaveOn_const (Pt / Fintype.card ι) convex_univ).add
      (convexOn_perFeedPower_univ m).neg
  | commonSinrSlackNonneg k => exact concaveOn_linearMap (commonSinrSlackLM k)
  | privSinrSlackNonneg k => exact concaveOn_linearMap (privSinrSlackLM k)
  | privRateSlackNonneg k => exact concaveOn_linearMap (privRateSlackLM k)
  | commonSinr k =>
    let L := quadOverLinTaylorSCALM (effectiveFeedbackMatrix (hHat k) δfb)
      xStar.precoder.common (xStar.commonSinrSlack k) commonPrecoderLM (commonSinrSlackLM k)
    have hconc := (concaveOn_linearMap L).add
      ((convexOn_commonInterference_univ (hHat k) δfb δce).add
        (convexOn_const σnSq convex_univ)).neg
    have hfn : p5Surrogate hHat δfb δce σnSq Pt (.commonSinr k) xStar =
        ⇑L + -(fun x : SCAVariables ι κ ↦
          commonInterference (hHat k) δfb δce x.precoder + σnSq) := by
      ext x
      exact sub_eq_add_neg _ _
    rw [hfn]
    exact hconc
  | privSinr k =>
    let L := quadOverLinTaylorSCALM (effectiveFeedbackMatrix (hHat k) δfb)
      (xStar.precoder.priv k) (xStar.privSinrSlack k) (privPrecoderLM k) (privSinrSlackLM k)
    have hconc := (concaveOn_linearMap L).add
      ((convexOn_privateInterference_univ (hHat k) δfb δce k).add
        (convexOn_const σnSq convex_univ)).neg
    have hfn : p5Surrogate hHat δfb δce σnSq Pt (.privSinr k) xStar =
        ⇑L + -(fun x : SCAVariables ι κ ↦
          privateInterference (hHat k) δfb δce k x.precoder + σnSq) := by
      ext x
      exact sub_eq_add_neg _ _
    rw [hfn]
    exact hconc
  | commonRate k =>
    let rL : SCAVariables ι κ →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ∑ j : κ, x.commonShare j
        map_add' := fun x y ↦ by
          simp only [SCAVariables.add_commonShare, Pi.add_apply, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          simp only [SCAVariables.smul_commonShare, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
            RingHom.id_apply] }
    have hfn : p5Surrogate hHat δfb δce σnSq Pt (.commonRate k) xStar =
        fun z ↦ socRateCon (xStar.commonSinrSlack k) (commonSinrSlackLM k z)
          (rL z * Real.log 2) := rfl
    rw [hfn]
    exact concaveOn_socRateCon_comp (xStar.commonSinrSlack k) (commonSinrSlackLM k) rL
  | privRate k =>
    have hfn : p5Surrogate hHat δfb δce σnSq Pt (.privRate k) xStar =
        fun z ↦ socRateCon (xStar.privSinrSlack k) (privSinrSlackLM k z)
          (privRateSlackLM k z * Real.log 2) := rfl
    rw [hfn]
    exact concaveOn_socRateCon_comp (xStar.privSinrSlack k) (privSinrSlackLM k)
      (privRateSlackLM k)

/-- Fréchet differentiability of the affine quadratic-over-linear Taylor surrogate
`x ↦ quadOverLinTaylor M p₀ a₀ (proj x) (slack x)` at `xStar`. -/
theorem differentiableAt_quadOverLinTaylor {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Matrix ι ι ℂ)
    (p₀ : EuclideanSpace ℂ ι) (a₀ : ℝ) {proj : E → EuclideanSpace ℂ ι} {slack : E → ℝ}
    {xStar : E} (hproj : DifferentiableAt ℝ proj xStar)
    (hslack : DifferentiableAt ℝ slack xStar) :
    DifferentiableAt ℝ (fun x : E ↦ quadOverLinTaylor M p₀ a₀ (proj x) (slack x)) xStar := by
  have hfn :
      (fun x : E ↦ quadOverLinTaylor M p₀ a₀ (proj x) (slack x)) =
        fun x : E ↦
          (2 * (∑ i : ι, ∑ j : ι,
            Complex.reCLM (star (p₀.ofLp i) * M i j * (proj x).ofLp j))) * a₀⁻¹ -
            quadForm M p₀ / a₀ ^ 2 * slack x := by
    ext x
    rw [quadOverLinTaylor_def, div_eq_mul_inv]
    congr 2
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum,
      Complex.reCLM_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring_nf
  rw [hfn]
  have hsum : DifferentiableAt ℝ (fun x : E ↦
      ∑ i : ι, ∑ j : ι, Complex.reCLM (star (p₀.ofLp i) * M i j * (proj x).ofLp j)) xStar := by
    refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
    have hj : DifferentiableAt ℝ (fun x : E ↦ (proj x).ofLp j) xStar :=
      (blm_coordComplex j).hasFDerivAt.differentiableAt.comp xStar hproj
    exact Complex.reCLM.hasFDerivAt.differentiableAt.comp xStar
      ((differentiableAt_const _).mul hj)
  exact (((differentiableAt_const (2 : ℝ)).mul hsum).mul_const a₀⁻¹).sub
    ((differentiableAt_const _).mul hslack)

/-- Fréchet differentiability of all nine `p5Surrogate` components at `xStar` whenever `xStar`
has strictly positive common and private SINR slacks. -/
theorem differentiableAt_p5Surrogate {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    {xStar : SCAVariables ι κ}
    (hcomm : ∀ k : κ, 0 < xStar.commonSinrSlack k)
    (hpriv : ∀ k : κ, 0 < xStar.privSinrSlack k)
    (j : P4IneqIdx ι κ) :
    DifferentiableAt ℝ (p5Surrogate hHat δfb δce σnSq Pt j xStar) xStar := by
  cases j with
  | commonShare k => exact (blm_commonShare k).hasFDerivAt.differentiableAt
  | perFeedPower m =>
    exact (differentiableAt_const _).sub (differentiableAt_perFeedPower m xStar)
  | commonSinrSlackNonneg k => exact (blm_commonSinrSlack k).hasFDerivAt.differentiableAt
  | privSinrSlackNonneg k => exact (blm_privSinrSlack k).hasFDerivAt.differentiableAt
  | privRateSlackNonneg k => exact (blm_privRateSlack k).hasFDerivAt.differentiableAt
  | commonSinr k =>
    have hq := differentiableAt_quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb)
      xStar.precoder.common (xStar.commonSinrSlack k) (xStar := xStar)
      blm_commonPrecoder.hasFDerivAt.differentiableAt
      (blm_commonSinrSlack k).hasFDerivAt.differentiableAt
    exact hq.sub
      ((differentiableAt_commonInterference (hHat k) δfb δce xStar).add (differentiableAt_const _))
  | privSinr k =>
    have hq := differentiableAt_quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb)
      (xStar.precoder.priv k) (xStar.privSinrSlack k) (xStar := xStar)
      (blm_privPrecoder k).hasFDerivAt.differentiableAt
      (blm_privSinrSlack k).hasFDerivAt.differentiableAt
    exact hq.sub
      ((differentiableAt_privateInterference (hHat k) δfb δce k xStar).add
        (differentiableAt_const _))
  | commonRate k =>
    have ha : DifferentiableAt ℝ (fun z : SCAVariables ι κ ↦ z.commonSinrSlack k) xStar :=
      (blm_commonSinrSlack k).hasFDerivAt.differentiableAt
    have hr : DifferentiableAt ℝ
        (fun z : SCAVariables ι κ ↦ (∑ j : κ, z.commonShare j) * Real.log 2) xStar :=
      (DifferentiableAt.fun_sum fun j _ ↦
        (blm_commonShare j).hasFDerivAt.differentiableAt).mul_const (Real.log 2)
    exact (differentiableAt_socRateCon (hcomm k) _ _).comp xStar (ha.prodMk hr)
  | privRate k =>
    have hb : DifferentiableAt ℝ (fun z : SCAVariables ι κ ↦ z.privSinrSlack k) xStar :=
      (blm_privSinrSlack k).hasFDerivAt.differentiableAt
    have hr : DifferentiableAt ℝ
        (fun z : SCAVariables ι κ ↦ z.privRateSlack k * Real.log 2) xStar :=
      (blm_privRateSlack k).hasFDerivAt.differentiableAt.mul_const (Real.log 2)
    exact (differentiableAt_socRateCon (hpriv k) _ _).comp xStar (hb.prodMk hr)

end Papers.arxiv_2502_05535

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando García-Muñoz, Cristian
   Duran-Mateluna, "Adaptive Robust Optimization Models for DER Planning in Distribution
   Networks under Long- and Short-Term Uncertainties", arXiv:2503.17839 (v1),
   https://arxiv.org/abs/2503.17839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17839.DeterministicModel
public import Papers.arxiv_2503_17839.UncertaintyAndBigM

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ARO Operational Subproblem Dual Multipliers and Matrix LP Representation

Formalization of the dual variables, dual feasibility conditions, dual objective functional, and
explicit inequality-form matrix LP representation `b ≤ A *ᵥ z`, `min c ⬝ᵥ z` for the
continuous-relaxation ARO operational dispatch subproblem of García-Muñoz and Duran-Mateluna
(arXiv:2503.17839v1, Section 5.1, Section 5.2 Eq. `(15)`, and Appendices A--B).

## Main declarations

- `Papers.arxiv_2503_17839.AroDualVars`, `Papers.arxiv_2503_17839.AroDualFeasible`,
  `Papers.arxiv_2503_17839.aroDualObj`.
- `Papers.arxiv_2503_17839.AroPrimalVarIdx`, `Papers.arxiv_2503_17839.AroDualRowIdx`.
- `Papers.arxiv_2503_17839.aroPrimalMatrix`, `Papers.arxiv_2503_17839.aroPrimalRhs`,
  `Papers.arxiv_2503_17839.aroPrimalCost`, `Papers.arxiv_2503_17839.aroPrimalVec`,
  `Papers.arxiv_2503_17839.aroDualVec`.
- `Papers.arxiv_2503_17839.aroPrimalCost_dot_aroPrimalVec`,
  `Papers.arxiv_2503_17839.aroPrimalMatrix_mulVec`.

## Source correspondence

Corresponds to Section 5.1, Section 5.2,
and Appendices A--B of
`Article.tex` (`arXiv:2503.17839v1`).

## Formalization Notes

Appendix A (`\label{appendix:spARO}`, line 938) omits `-PB(1 - \nu_i^{bt})` from Section 3.1
Eq. `(5o)`, and Appendix B contains dual objective
and directed line-incidence sign/inequality discrepancies; see `BigMDualSubproblems` and
`README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2503_17839

/-! ### 1. ARO Subproblem Dual Variables, Feasibility, and Objective -/

/-- Dual multipliers for the continuous-relaxation ARO operational dispatch subproblem at fixed
investment plan `x` and charging-mode indicators `w`, including phase-angle bound multipliers
`nMin` (`≥ 0`) and `nMax` (`≤ 0`) from Eq. `(15)` and Appendices A--C. -/
@[ext]
structure AroDualVars (B L : Type*) (T : ℕ) (R : Type*) where
  /-- Dual variables for nodal active power balance equations. -/
  a : B → Fin T → ℝ
  /-- Dual variables for nodal reactive power balance equations. -/
  b : B → Fin T → ℝ
  /-- Dual variables for LinDistFlow squared voltage drop equations. -/
  c : L → Fin T → ℝ
  /-- Dual variables for phase angle difference equations. -/
  d : L → Fin T → ℝ
  /-- Dual variables for polyhedral line thermal limit inequalities (`≤ 0`). -/
  e : L → Fin T → R → ℝ
  /-- Dual variables for maximum bus active generation inequalities (`≤ 0`). -/
  f : B → Fin T → ℝ
  /-- Dual variables for minimum bus reactive generation inequalities (`≥ 0`). -/
  gMin : B → Fin T → ℝ
  /-- Dual variables for maximum bus reactive generation inequalities (`≤ 0`). -/
  gMax : B → Fin T → ℝ
  /-- Dual variables for minimum bus squared voltage inequalities (`≥ 0`). -/
  hMin : B → Fin T → ℝ
  /-- Dual variables for maximum bus squared voltage inequalities (`≤ 0`). -/
  hMax : B → Fin T → ℝ
  /-- Dual variables for PV active generation availability inequalities (`≤ 0`). -/
  iDual : B → Fin T → ℝ
  /-- Dual variables for BESS state-of-charge transition equations. -/
  j : B → Fin T → ℝ
  /-- Dual variables for minimum BESS state-of-charge inequalities (`≥ 0`). -/
  kMin : B → Fin T → ℝ
  /-- Dual variables for maximum BESS state-of-charge inequalities (`≤ 0`). -/
  kMax : B → Fin T → ℝ
  /-- Dual variables for BESS charging power upper bound inequalities (`≤ 0`). -/
  lDual : B → Fin T → ℝ
  /-- Dual variables for BESS discharging power upper bound inequalities (`≤ 0`). -/
  mDual : B → Fin T → ℝ
  /-- Dual variables for minimum bus phase angle inequalities (`≥ 0`). -/
  nMin : B → Fin T → ℝ
  /-- Dual variables for maximum bus phase angle inequalities (`≤ 0`). -/
  nMax : B → Fin T → ℝ

section AroDualDefs

variable {B L : Type*} {T : ℕ} {R : Type*}

/-- Dual feasibility predicate for the continuous-relaxation ARO operational dispatch subproblem,
enforcing sign bounds on inequality multipliers and exact transpose conditions for all ten
continuous primal variable families `(pg, pv, ds, ch, soc, qg, v, angle, lineP, lineQ)`. -/
def AroDualFeasible [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (μ : AroDualVars B L T R) : Prop :=
  (∀ l t r, μ.e l t r ≤ 0) ∧ (∀ i t, μ.f i t ≤ 0) ∧
  (∀ i t, 0 ≤ μ.gMin i t) ∧ (∀ i t, μ.gMax i t ≤ 0) ∧
  (∀ i t, 0 ≤ μ.hMin i t) ∧ (∀ i t, μ.hMax i t ≤ 0) ∧
  (∀ i t, μ.iDual i t ≤ 0) ∧ (∀ i t, 0 ≤ μ.kMin i t) ∧
  (∀ i t, μ.kMax i t ≤ 0) ∧ (∀ i t, μ.lDual i t ≤ 0) ∧
  (∀ i t, μ.mDual i t ≤ 0) ∧ (∀ i t, 0 ≤ μ.nMin i t) ∧
  (∀ i t, μ.nMax i t ≤ 0) ∧
  (∀ i t, -μ.a i t + μ.f i t ≤ G.gridPrice i t) ∧
  (∀ i t, -μ.a i t + μ.iDual i t ≤ G.pvOpCost) ∧
  (∀ i t, (G.deltaT / G.effDs) * μ.j i t - μ.a i t + μ.mDual i t ≤ G.batOpCost) ∧
  (∀ i t, μ.a i t - (G.effCh * G.deltaT) * μ.j i t + μ.lDual i t ≤ 0) ∧
  (∀ i (t : Fin T), μ.j i t -
    (if h : t.val + 1 < T then μ.j i ⟨t.val + 1, h⟩ else 0) + μ.kMin i t + μ.kMax i t ≤ 0) ∧
  (∀ i t, -μ.b i t + μ.gMin i t + μ.gMax i t = 0) ∧
  (∀ i t, μ.hMin i t + μ.hMax i t +
    (∑ l : L with G.toBus l = i, μ.c l t) - (∑ l : L with G.fromBus l = i, μ.c l t) = 0) ∧
  (∀ i t, μ.nMin i t + μ.nMax i t +
    (∑ l : L with G.fromBus l = i, μ.d l t) - (∑ l : L with G.toBus l = i, μ.d l t) = 0) ∧
  (∀ l t, μ.a (G.fromBus l) t - μ.a (G.toBus l) t +
    2 * G.lineRes l * μ.c l t - G.lineReact l * μ.d l t + ∑ r : R, G.thermA r * μ.e l t r = 0) ∧
  (∀ l t, μ.b (G.fromBus l) t - μ.b (G.toBus l) t +
    2 * G.lineReact l * μ.c l t + G.lineRes l * μ.d l t + ∑ r : R, G.thermB r * μ.e l t r = 0)

theorem aroDualFeasible_def [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (μ : AroDualVars B L T R) :
    AroDualFeasible G μ =
      ((∀ l t r, μ.e l t r ≤ 0) ∧ (∀ i t, μ.f i t ≤ 0) ∧
      (∀ i t, 0 ≤ μ.gMin i t) ∧ (∀ i t, μ.gMax i t ≤ 0) ∧
      (∀ i t, 0 ≤ μ.hMin i t) ∧ (∀ i t, μ.hMax i t ≤ 0) ∧
      (∀ i t, μ.iDual i t ≤ 0) ∧ (∀ i t, 0 ≤ μ.kMin i t) ∧
      (∀ i t, μ.kMax i t ≤ 0) ∧ (∀ i t, μ.lDual i t ≤ 0) ∧
      (∀ i t, μ.mDual i t ≤ 0) ∧ (∀ i t, 0 ≤ μ.nMin i t) ∧
      (∀ i t, μ.nMax i t ≤ 0) ∧
      (∀ i t, -μ.a i t + μ.f i t ≤ G.gridPrice i t) ∧
      (∀ i t, -μ.a i t + μ.iDual i t ≤ G.pvOpCost) ∧
      (∀ i t, (G.deltaT / G.effDs) * μ.j i t - μ.a i t + μ.mDual i t ≤ G.batOpCost) ∧
      (∀ i t, μ.a i t - (G.effCh * G.deltaT) * μ.j i t + μ.lDual i t ≤ 0) ∧
      (∀ i (t : Fin T), μ.j i t -
        (if h : t.val + 1 < T then μ.j i ⟨t.val + 1, h⟩ else 0) + μ.kMin i t + μ.kMax i t ≤ 0) ∧
      (∀ i t, -μ.b i t + μ.gMin i t + μ.gMax i t = 0) ∧
      (∀ i t, μ.hMin i t + μ.hMax i t +
        (∑ l : L with G.toBus l = i, μ.c l t) - (∑ l : L with G.fromBus l = i, μ.c l t) = 0) ∧
      (∀ i t, μ.nMin i t + μ.nMax i t +
        (∑ l : L with G.fromBus l = i, μ.d l t) - (∑ l : L with G.toBus l = i, μ.d l t) = 0) ∧
      (∀ l t, μ.a (G.fromBus l) t - μ.a (G.toBus l) t + 2 * G.lineRes l * μ.c l t -
        G.lineReact l * μ.d l t + ∑ r : R, G.thermA r * μ.e l t r = 0) ∧
      (∀ l t, μ.b (G.fromBus l) t - μ.b (G.toBus l) t + 2 * G.lineReact l * μ.c l t +
        G.lineRes l * μ.d l t + ∑ r : R, G.thermB r * μ.e l t r = 0)) := rfl

@[simp, grind =]
theorem aroDualFeasible_iff [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (μ : AroDualVars B L T R) :
    AroDualFeasible G μ ↔
      (∀ l t r, μ.e l t r ≤ 0) ∧ (∀ i t, μ.f i t ≤ 0) ∧
      (∀ i t, 0 ≤ μ.gMin i t) ∧ (∀ i t, μ.gMax i t ≤ 0) ∧
      (∀ i t, 0 ≤ μ.hMin i t) ∧ (∀ i t, μ.hMax i t ≤ 0) ∧
      (∀ i t, μ.iDual i t ≤ 0) ∧ (∀ i t, 0 ≤ μ.kMin i t) ∧
      (∀ i t, μ.kMax i t ≤ 0) ∧ (∀ i t, μ.lDual i t ≤ 0) ∧
      (∀ i t, μ.mDual i t ≤ 0) ∧ (∀ i t, 0 ≤ μ.nMin i t) ∧
      (∀ i t, μ.nMax i t ≤ 0) ∧
      (∀ i t, -μ.a i t + μ.f i t ≤ G.gridPrice i t) ∧
      (∀ i t, -μ.a i t + μ.iDual i t ≤ G.pvOpCost) ∧
      (∀ i t, (G.deltaT / G.effDs) * μ.j i t - μ.a i t + μ.mDual i t ≤ G.batOpCost) ∧
      (∀ i t, μ.a i t - (G.effCh * G.deltaT) * μ.j i t + μ.lDual i t ≤ 0) ∧
      (∀ i (t : Fin T), μ.j i t -
        (if h : t.val + 1 < T then μ.j i ⟨t.val + 1, h⟩ else 0) + μ.kMin i t + μ.kMax i t ≤ 0) ∧
      (∀ i t, -μ.b i t + μ.gMin i t + μ.gMax i t = 0) ∧
      (∀ i t, μ.hMin i t + μ.hMax i t +
        (∑ l : L with G.toBus l = i, μ.c l t) - (∑ l : L with G.fromBus l = i, μ.c l t) = 0) ∧
      (∀ i t, μ.nMin i t + μ.nMax i t +
        (∑ l : L with G.fromBus l = i, μ.d l t) - (∑ l : L with G.toBus l = i, μ.d l t) = 0) ∧
      (∀ l t, μ.a (G.fromBus l) t - μ.a (G.toBus l) t + 2 * G.lineRes l * μ.c l t -
        G.lineReact l * μ.d l t + ∑ r : R, G.thermA r * μ.e l t r = 0) ∧
      (∀ l t, μ.b (G.fromBus l) t - μ.b (G.toBus l) t + 2 * G.lineReact l * μ.c l t +
        G.lineRes l * μ.d l t + ∑ r : R, G.thermB r * μ.e l t r = 0) := Iff.rfl

/-- Dual objective value of the ARO operational subproblem for investment `x`, charging-mode
indicators `w`, uncertain realization `u`, and dual multipliers `μ`. -/
def aroDualObj [Fintype B] [Fintype L] [Fintype R]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B) (w : B → Fin T → ℝ)
    (u : UncertaintyPoint B T) (μ : AroDualVars B L T R) : ℝ :=
  (∑ i : B, ∑ t : Fin T,
    (-u.pl i t * μ.a i t - G.loadQ i t * μ.b i t + G.genPmax i * μ.f i t +
      G.genQmin i * μ.gMin i t + G.genQmax i * μ.gMax i t +
      G.voltMin i * μ.hMin i t + G.voltMax i * μ.hMax i t +
      u.pv t * x.gammaPv i * μ.iDual i t +
      G.socMin * x.gammaBat i * μ.kMin i t + G.socMax * x.gammaBat i * μ.kMax i t +
      G.maxBatPower * w i t * μ.lDual i t +
      (G.maxBatPower * (1 - w i t) - G.maxBatPower * (1 - x.nuBat i)) * μ.mDual i t +
      G.angleMin i * μ.nMin i t + G.angleMax i * μ.nMax i t)) -
  (∑ l : L, ∑ t : Fin T, ∑ r : R, G.lineSmax l * G.thermC r * μ.e l t r) +
  (if ht : 0 < T then ∑ i : B, G.socInit * x.gammaBat i * μ.j i ⟨0, ht⟩ else 0)

theorem aroDualObj_def [Fintype B] [Fintype L] [Fintype R]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B) (w : B → Fin T → ℝ)
    (u : UncertaintyPoint B T) (μ : AroDualVars B L T R) :
    aroDualObj G x w u μ =
      (∑ i : B, ∑ t : Fin T,
        (-u.pl i t * μ.a i t - G.loadQ i t * μ.b i t + G.genPmax i * μ.f i t +
          G.genQmin i * μ.gMin i t + G.genQmax i * μ.gMax i t +
          G.voltMin i * μ.hMin i t + G.voltMax i * μ.hMax i t +
          u.pv t * x.gammaPv i * μ.iDual i t +
          G.socMin * x.gammaBat i * μ.kMin i t + G.socMax * x.gammaBat i * μ.kMax i t +
          G.maxBatPower * w i t * μ.lDual i t +
          (G.maxBatPower * (1 - w i t) - G.maxBatPower * (1 - x.nuBat i)) * μ.mDual i t +
          G.angleMin i * μ.nMin i t + G.angleMax i * μ.nMax i t)) -
      (∑ l : L, ∑ t : Fin T, ∑ r : R, G.lineSmax l * G.thermC r * μ.e l t r) +
      (if ht : 0 < T then ∑ i : B, G.socInit * x.gammaBat i * μ.j i ⟨0, ht⟩ else 0) := rfl

@[simp, grind =]
theorem aroDualObj_apply [Fintype B] [Fintype L] [Fintype R]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B) (w : B → Fin T → ℝ)
    (u : UncertaintyPoint B T) (μ : AroDualVars B L T R) :
    aroDualObj G x w u μ =
      (∑ i : B, ∑ t : Fin T,
        (-u.pl i t * μ.a i t - G.loadQ i t * μ.b i t + G.genPmax i * μ.f i t +
          G.genQmin i * μ.gMin i t + G.genQmax i * μ.gMax i t +
          G.voltMin i * μ.hMin i t + G.voltMax i * μ.hMax i t +
          u.pv t * x.gammaPv i * μ.iDual i t +
          G.socMin * x.gammaBat i * μ.kMin i t + G.socMax * x.gammaBat i * μ.kMax i t +
          G.maxBatPower * w i t * μ.lDual i t +
          (G.maxBatPower * (1 - w i t) - G.maxBatPower * (1 - x.nuBat i)) * μ.mDual i t +
          G.angleMin i * μ.nMin i t + G.angleMax i * μ.nMax i t)) -
      (∑ l : L, ∑ t : Fin T, ∑ r : R, G.lineSmax l * G.thermC r * μ.e l t r) +
      (if ht : 0 < T then ∑ i : B, G.socInit * x.gammaBat i * μ.j i ⟨0, ht⟩ else 0) :=
  aroDualObj_def G x w u μ

end AroDualDefs

/-! ### 2. Matrix LP Representation and Multiplication Identities -/

section LpMatrix

/-- Column index type for the ten continuous operational dispatch variable families of the ARO
subproblem at fixed investment `x` and charging-mode indicators `w`. -/
inductive AroPrimalVarIdx (B L : Type*) (T : ℕ)
  | pg (i : B) (t : Fin T)
  | pv (i : B) (t : Fin T)
  | ch (i : B) (t : Fin T)
  | ds (i : B) (t : Fin T)
  | soc (i : B) (t : Fin T)
  | v (i : B) (t : Fin T)
  | angle (i : B) (t : Fin T)
  | qg (i : B) (t : Fin T)
  | lineP (l : L) (t : Fin T)
  | lineQ (l : L) (t : Fin T)
  deriving DecidableEq

/-- Row index type for the inequality-form LP representation `b ≤ A *ᵥ z` of the ARO
continuous-relaxation operational subproblem. -/
inductive AroDualRowIdx (B L : Type*) (T : ℕ) (R : Type*)
  | actBal (pos : Bool) (i : B) (t : Fin T)
  | reactBal (pos : Bool) (i : B) (t : Fin T)
  | lineVolt (pos : Bool) (l : L) (t : Fin T)
  | lineAngle (pos : Bool) (l : L) (t : Fin T)
  | socDyn (pos : Bool) (i : B) (t : Fin T)
  | pgMax (i : B) (t : Fin T)
  | qgMin (i : B) (t : Fin T)
  | qgMax (i : B) (t : Fin T)
  | vMin (i : B) (t : Fin T)
  | vMax (i : B) (t : Fin T)
  | angleMin (i : B) (t : Fin T)
  | angleMax (i : B) (t : Fin T)
  | therm (l : L) (t : Fin T) (r : R)
  | pvMax (i : B) (t : Fin T)
  | socMin (i : B) (t : Fin T)
  | socMax (i : B) (t : Fin T)
  | chMax (i : B) (t : Fin T)
  | dsMax (i : B) (t : Fin T)
  | pgNonneg (i : B) (t : Fin T)
  | pvNonneg (i : B) (t : Fin T)
  | chNonneg (i : B) (t : Fin T)
  | dsNonneg (i : B) (t : Fin T)
  | socNonneg (i : B) (t : Fin T)
  deriving DecidableEq

/-- Equivalence decomposing `AroPrimalVarIdx B L T` into nested sum and product types for `Fintype`.
-/
def aroPrimalVarEquiv (B L : Type*) (T : ℕ) :
    AroPrimalVarIdx B L T ≃
      (((B × Fin T ⊕ B × Fin T) ⊕ (B × Fin T ⊕ B × Fin T)) ⊕
       ((B × Fin T ⊕ B × Fin T) ⊕ (B × Fin T ⊕ B × Fin T))) ⊕
      (L × Fin T ⊕ L × Fin T) where
  toFun
    | .pg i t => .inl (.inl (.inl (.inl (i, t))))
    | .pv i t => .inl (.inl (.inl (.inr (i, t))))
    | .ch i t => .inl (.inl (.inr (.inl (i, t))))
    | .ds i t => .inl (.inl (.inr (.inr (i, t))))
    | .soc i t => .inl (.inr (.inl (.inl (i, t))))
    | .v i t => .inl (.inr (.inl (.inr (i, t))))
    | .angle i t => .inl (.inr (.inr (.inl (i, t))))
    | .qg i t => .inl (.inr (.inr (.inr (i, t))))
    | .lineP l t => .inr (.inl (l, t))
    | .lineQ l t => .inr (.inr (l, t))
  invFun
    | .inl (.inl (.inl (.inl (i, t)))) => .pg i t
    | .inl (.inl (.inl (.inr (i, t)))) => .pv i t
    | .inl (.inl (.inr (.inl (i, t)))) => .ch i t
    | .inl (.inl (.inr (.inr (i, t)))) => .ds i t
    | .inl (.inr (.inl (.inl (i, t)))) => .soc i t
    | .inl (.inr (.inl (.inr (i, t)))) => .v i t
    | .inl (.inr (.inr (.inl (i, t)))) => .angle i t
    | .inl (.inr (.inr (.inr (i, t)))) => .qg i t
    | .inr (.inl (l, t)) => .lineP l t
    | .inr (.inr (l, t)) => .lineQ l t
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (((⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩)) |
      ((⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩))) | (⟨_, _⟩ | ⟨_, _⟩) <;> rfl

instance (B L : Type*) (T : ℕ) [Fintype B] [Fintype L] : Fintype (AroPrimalVarIdx B L T) :=
  Fintype.ofEquiv _ (aroPrimalVarEquiv B L T).symm

/-- Equivalence decomposing `AroDualRowIdx B L T R` into nested sum and product types for `Fintype`.
-/
def aroDualRowEquiv (B L : Type*) (T : ℕ) (R : Type*) :
    AroDualRowIdx B L T R ≃
      ((((Bool × B × Fin T ⊕ Bool × B × Fin T) ⊕ (Bool × L × Fin T ⊕ Bool × L × Fin T)) ⊕
        ((Bool × B × Fin T ⊕ B × Fin T) ⊕ (B × Fin T ⊕ B × Fin T))) ⊕
       (((B × Fin T ⊕ B × Fin T) ⊕ (L × Fin T × R ⊕ B × Fin T)) ⊕
        ((B × Fin T ⊕ B × Fin T) ⊕ (B × Fin T ⊕ B × Fin T)))) ⊕
      (((B × Fin T ⊕ B × Fin T) ⊕ (B × Fin T ⊕ B × Fin T)) ⊕
        (B × Fin T ⊕ (B × Fin T ⊕ B × Fin T))) where
  toFun
    | .actBal p i t => .inl (.inl (.inl (.inl (.inl (p, i, t)))))
    | .reactBal p i t => .inl (.inl (.inl (.inl (.inr (p, i, t)))))
    | .lineVolt p l t => .inl (.inl (.inl (.inr (.inl (p, l, t)))))
    | .lineAngle p l t => .inl (.inl (.inl (.inr (.inr (p, l, t)))))
    | .socDyn p i t => .inl (.inl (.inr (.inl (.inl (p, i, t)))))
    | .pgMax i t => .inl (.inl (.inr (.inl (.inr (i, t)))))
    | .qgMin i t => .inl (.inl (.inr (.inr (.inl (i, t)))))
    | .qgMax i t => .inl (.inl (.inr (.inr (.inr (i, t)))))
    | .vMin i t => .inl (.inr (.inl (.inl (.inl (i, t)))))
    | .vMax i t => .inl (.inr (.inl (.inl (.inr (i, t)))))
    | .therm l t r => .inl (.inr (.inl (.inr (.inl (l, t, r)))))
    | .pvMax i t => .inl (.inr (.inl (.inr (.inr (i, t)))))
    | .socMin i t => .inl (.inr (.inr (.inl (.inl (i, t)))))
    | .socMax i t => .inl (.inr (.inr (.inl (.inr (i, t)))))
    | .chMax i t => .inl (.inr (.inr (.inr (.inl (i, t)))))
    | .dsMax i t => .inl (.inr (.inr (.inr (.inr (i, t)))))
    | .pgNonneg i t => .inr (.inl (.inl (.inl (i, t))))
    | .pvNonneg i t => .inr (.inl (.inl (.inr (i, t))))
    | .chNonneg i t => .inr (.inl (.inr (.inl (i, t))))
    | .dsNonneg i t => .inr (.inl (.inr (.inr (i, t))))
    | .socNonneg i t => .inr (.inr (.inl (i, t)))
    | .angleMin i t => .inr (.inr (.inr (.inl (i, t))))
    | .angleMax i t => .inr (.inr (.inr (.inr (i, t))))
  invFun
    | .inl (.inl (.inl (.inl (.inl (p, i, t))))) => .actBal p i t
    | .inl (.inl (.inl (.inl (.inr (p, i, t))))) => .reactBal p i t
    | .inl (.inl (.inl (.inr (.inl (p, l, t))))) => .lineVolt p l t
    | .inl (.inl (.inl (.inr (.inr (p, l, t))))) => .lineAngle p l t
    | .inl (.inl (.inr (.inl (.inl (p, i, t))))) => .socDyn p i t
    | .inl (.inl (.inr (.inl (.inr (i, t))))) => .pgMax i t
    | .inl (.inl (.inr (.inr (.inl (i, t))))) => .qgMin i t
    | .inl (.inl (.inr (.inr (.inr (i, t))))) => .qgMax i t
    | .inl (.inr (.inl (.inl (.inl (i, t))))) => .vMin i t
    | .inl (.inr (.inl (.inl (.inr (i, t))))) => .vMax i t
    | .inl (.inr (.inl (.inr (.inl (l, t, r))))) => .therm l t r
    | .inl (.inr (.inl (.inr (.inr (i, t))))) => .pvMax i t
    | .inl (.inr (.inr (.inl (.inl (i, t))))) => .socMin i t
    | .inl (.inr (.inr (.inl (.inr (i, t))))) => .socMax i t
    | .inl (.inr (.inr (.inr (.inl (i, t))))) => .chMax i t
    | .inl (.inr (.inr (.inr (.inr (i, t))))) => .dsMax i t
    | .inr (.inl (.inl (.inl (i, t)))) => .pgNonneg i t
    | .inr (.inl (.inl (.inr (i, t)))) => .pvNonneg i t
    | .inr (.inl (.inr (.inl (i, t)))) => .chNonneg i t
    | .inr (.inl (.inr (.inr (i, t)))) => .dsNonneg i t
    | .inr (.inr (.inl (i, t))) => .socNonneg i t
    | .inr (.inr (.inr (.inl (i, t)))) => .angleMin i t
    | .inr (.inr (.inr (.inr (i, t)))) => .angleMax i t
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ((((⟨_, _, _⟩ | ⟨_, _, _⟩) | (⟨_, _, _⟩ | ⟨_, _, _⟩)) |
      ((⟨_, _, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩))) |
      (((⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _, _⟩ | ⟨_, _⟩)) |
      ((⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩)))) |
      (((⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩)) |
      (⟨_, _⟩ | (⟨_, _⟩ | ⟨_, _⟩))) <;> rfl

instance (B L : Type*) (T : ℕ) (R : Type*) [Fintype B] [Fintype L] [Fintype R] :
    Fintype (AroDualRowIdx B L T R) :=
  Fintype.ofEquiv _ (aroDualRowEquiv B L T R).symm

section MatrixDefs

variable {B L : Type*} {T : ℕ} {R : Type*}

/-- Constraint matrix `A` for the unrestricted-variable inequality LP representation `b ≤ A *ᵥ z`
of the continuous-relaxation ARO dispatch subproblem. -/
noncomputable def aroPrimalMatrix [DecidableEq B] [DecidableEq L]
    (G : DistributionGrid B L T R) :
    Matrix (AroDualRowIdx B L T R) (AroPrimalVarIdx B L T) ℝ :=
  Matrix.of fun row col ↦
    let s (p : Bool) : ℝ := if p then 1 else -1
    match row with
    | .actBal p i₀ t₀ => match col with
      | .lineP l t =>
          if t = t₀ then (if G.fromBus l = i₀ then s p else 0) -
            (if G.toBus l = i₀ then s p else 0) else 0
      | .pg i t | .pv i t | .ds i t => if i = i₀ ∧ t = t₀ then -s p else 0
      | .ch i t => if i = i₀ ∧ t = t₀ then s p else 0
      | _ => 0
    | .reactBal p i₀ t₀ => match col with
      | .lineQ l t =>
          if t = t₀ then (if G.fromBus l = i₀ then s p else 0) -
            (if G.toBus l = i₀ then s p else 0) else 0
      | .qg i t => if i = i₀ ∧ t = t₀ then -s p else 0
      | _ => 0
    | .lineVolt p l₀ t₀ => match col with
      | .v i t =>
          if t = t₀ then (if G.toBus l₀ = i then s p else 0) -
            (if G.fromBus l₀ = i then s p else 0) else 0
      | .lineP l t => if l = l₀ ∧ t = t₀ then s p * (2 * G.lineRes l₀) else 0
      | .lineQ l t => if l = l₀ ∧ t = t₀ then s p * (2 * G.lineReact l₀) else 0
      | _ => 0
    | .lineAngle p l₀ t₀ => match col with
      | .angle i t =>
          if t = t₀ then (if G.fromBus l₀ = i then s p else 0) -
            (if G.toBus l₀ = i then s p else 0) else 0
      | .lineP l t => if l = l₀ ∧ t = t₀ then s p * (-G.lineReact l₀) else 0
      | .lineQ l t => if l = l₀ ∧ t = t₀ then s p * G.lineRes l₀ else 0
      | _ => 0
    | .socDyn p i₀ t₀ => match col with
      | .soc i t => if i = i₀ then s p * ((if t = t₀ then (1 : ℝ) else 0) -
          (if h : 0 < t₀.val then if t = ⟨t₀.val - 1, by omega⟩ then 1 else 0 else 0)) else 0
      | .ch i t => if i = i₀ ∧ t = t₀ then s p * (-(G.effCh * G.deltaT)) else 0
      | .ds i t => if i = i₀ ∧ t = t₀ then s p * (G.deltaT / G.effDs) else 0
      | _ => 0
    | .pgMax i₀ t₀ => match col with | .pg i t => if i = i₀ ∧ t = t₀ then -1 else 0 | _ => 0
    | .qgMin i₀ t₀ => match col with | .qg i t => if i = i₀ ∧ t = t₀ then 1 else 0 | _ => 0
    | .qgMax i₀ t₀ => match col with | .qg i t => if i = i₀ ∧ t = t₀ then -1 else 0 | _ => 0
    | .vMin i₀ t₀ => match col with | .v i t => if i = i₀ ∧ t = t₀ then 1 else 0 | _ => 0
    | .vMax i₀ t₀ => match col with | .v i t => if i = i₀ ∧ t = t₀ then -1 else 0 | _ => 0
    | .angleMin i₀ t₀ => match col with | .angle i t => if i = i₀ ∧ t = t₀ then 1 else 0 | _ => 0
    | .angleMax i₀ t₀ => match col with | .angle i t => if i = i₀ ∧ t = t₀ then -1 else 0 | _ => 0
    | .therm l₀ t₀ r₀ => match col with
      | .lineP l t => if l = l₀ ∧ t = t₀ then -G.thermA r₀ else 0
      | .lineQ l t => if l = l₀ ∧ t = t₀ then -G.thermB r₀ else 0
      | _ => 0
    | .pvMax i₀ t₀ => match col with | .pv i t => if i = i₀ ∧ t = t₀ then -1 else 0 | _ => 0
    | .socMin i₀ t₀ => match col with | .soc i t => if i = i₀ ∧ t = t₀ then 1 else 0 | _ => 0
    | .socMax i₀ t₀ => match col with | .soc i t => if i = i₀ ∧ t = t₀ then -1 else 0 | _ => 0
    | .chMax i₀ t₀ => match col with | .ch i t => if i = i₀ ∧ t = t₀ then -1 else 0 | _ => 0
    | .dsMax i₀ t₀ => match col with | .ds i t => if i = i₀ ∧ t = t₀ then -1 else 0 | _ => 0
    | .pgNonneg i₀ t₀ => match col with | .pg i t => if i = i₀ ∧ t = t₀ then 1 else 0 | _ => 0
    | .pvNonneg i₀ t₀ => match col with | .pv i t => if i = i₀ ∧ t = t₀ then 1 else 0 | _ => 0
    | .chNonneg i₀ t₀ => match col with | .ch i t => if i = i₀ ∧ t = t₀ then 1 else 0 | _ => 0
    | .dsNonneg i₀ t₀ => match col with | .ds i t => if i = i₀ ∧ t = t₀ then 1 else 0 | _ => 0
    | .socNonneg i₀ t₀ => match col with | .soc i t => if i = i₀ ∧ t = t₀ then 1 else 0 | _ => 0

@[simp] theorem aroPrimalMatrix_col_pg [DecidableEq B] [DecidableEq L]
    (G : DistributionGrid B L T R) (row : AroDualRowIdx B L T R) (i : B) (t : Fin T) :
    aroPrimalMatrix G row (.pg i t) = match row with
      | .actBal p i₀ t₀ => if i = i₀ ∧ t = t₀ then -(if p then (1 : ℝ) else -1) else 0
      | .pgMax i₀ t₀ => if i = i₀ ∧ t = t₀ then -1 else 0
      | .pgNonneg i₀ t₀ => if i = i₀ ∧ t = t₀ then 1 else 0
      | _ => 0 := by
  rw [aroPrimalMatrix, Matrix.of_apply]; cases row <;> simp

@[simp] theorem aroPrimalMatrix_col_pv [DecidableEq B] [DecidableEq L]
    (G : DistributionGrid B L T R) (row : AroDualRowIdx B L T R) (i : B) (t : Fin T) :
    aroPrimalMatrix G row (.pv i t) = match row with
      | .actBal p i₀ t₀ => if i = i₀ ∧ t = t₀ then -(if p then (1 : ℝ) else -1) else 0
      | .pvMax i₀ t₀ => if i = i₀ ∧ t = t₀ then -1 else 0
      | .pvNonneg i₀ t₀ => if i = i₀ ∧ t = t₀ then 1 else 0
      | _ => 0 := by
  rw [aroPrimalMatrix, Matrix.of_apply]; cases row <;> simp

@[simp] theorem aroPrimalMatrix_col_ch [DecidableEq B] [DecidableEq L]
    (G : DistributionGrid B L T R) (row : AroDualRowIdx B L T R) (i : B) (t : Fin T) :
    aroPrimalMatrix G row (.ch i t) = match row with
      | .actBal p i₀ t₀ => if i = i₀ ∧ t = t₀ then (if p then (1 : ℝ) else -1) else 0
      | .socDyn p i₀ t₀ => if i = i₀ ∧ t = t₀ then
          (if p then (1 : ℝ) else -1) * (-(G.effCh * G.deltaT)) else 0
      | .chMax i₀ t₀ => if i = i₀ ∧ t = t₀ then -1 else 0
      | .chNonneg i₀ t₀ => if i = i₀ ∧ t = t₀ then 1 else 0
      | _ => 0 := by
  rw [aroPrimalMatrix, Matrix.of_apply]; cases row <;> simp

@[simp] theorem aroPrimalMatrix_col_ds [DecidableEq B] [DecidableEq L]
    (G : DistributionGrid B L T R) (row : AroDualRowIdx B L T R) (i : B) (t : Fin T) :
    aroPrimalMatrix G row (.ds i t) = match row with
      | .actBal p i₀ t₀ => if i = i₀ ∧ t = t₀ then -(if p then (1 : ℝ) else -1) else 0
      | .socDyn p i₀ t₀ => if i = i₀ ∧ t = t₀ then
          (if p then (1 : ℝ) else -1) * (G.deltaT / G.effDs) else 0
      | .dsMax i₀ t₀ => if i = i₀ ∧ t = t₀ then -1 else 0
      | .dsNonneg i₀ t₀ => if i = i₀ ∧ t = t₀ then 1 else 0
      | _ => 0 := by
  rw [aroPrimalMatrix, Matrix.of_apply]; cases row <;> simp

@[simp] theorem aroPrimalMatrix_col_soc [DecidableEq B] [DecidableEq L]
    (G : DistributionGrid B L T R) (row : AroDualRowIdx B L T R) (i : B) (t : Fin T) :
    aroPrimalMatrix G row (.soc i t) = match row with
      | .socDyn p i₀ t₀ => if i = i₀ then (if p then (1 : ℝ) else -1) *
          ((if t = t₀ then (1 : ℝ) else 0) -
           (if h : 0 < t₀.val then if t = ⟨t₀.val - 1, by omega⟩ then 1 else 0 else 0)) else 0
      | .socMin i₀ t₀ => if i = i₀ ∧ t = t₀ then 1 else 0
      | .socMax i₀ t₀ => if i = i₀ ∧ t = t₀ then -1 else 0
      | .socNonneg i₀ t₀ => if i = i₀ ∧ t = t₀ then 1 else 0
      | _ => 0 := by
  rw [aroPrimalMatrix, Matrix.of_apply]; cases row <;> simp

@[simp] theorem aroPrimalMatrix_col_v [DecidableEq B] [DecidableEq L]
    (G : DistributionGrid B L T R) (row : AroDualRowIdx B L T R) (i : B) (t : Fin T) :
    aroPrimalMatrix G row (.v i t) = match row with
      | .lineVolt p l₀ t₀ => if t = t₀ then
          (if G.toBus l₀ = i then (if p then (1 : ℝ) else -1) else 0) -
          (if G.fromBus l₀ = i then (if p then (1 : ℝ) else -1) else 0) else 0
      | .vMin i₀ t₀ => if i = i₀ ∧ t = t₀ then 1 else 0
      | .vMax i₀ t₀ => if i = i₀ ∧ t = t₀ then -1 else 0
      | _ => 0 := by
  rw [aroPrimalMatrix, Matrix.of_apply]; cases row <;> simp

@[simp] theorem aroPrimalMatrix_col_angle [DecidableEq B] [DecidableEq L]
    (G : DistributionGrid B L T R) (row : AroDualRowIdx B L T R) (i : B) (t : Fin T) :
    aroPrimalMatrix G row (.angle i t) = match row with
      | .lineAngle p l₀ t₀ => if t = t₀ then
          (if G.fromBus l₀ = i then (if p then (1 : ℝ) else -1) else 0) -
          (if G.toBus l₀ = i then (if p then (1 : ℝ) else -1) else 0) else 0
      | .angleMin i₀ t₀ => if i = i₀ ∧ t = t₀ then 1 else 0
      | .angleMax i₀ t₀ => if i = i₀ ∧ t = t₀ then -1 else 0
      | _ => 0 := by
  rw [aroPrimalMatrix, Matrix.of_apply]; cases row <;> simp

@[simp] theorem aroPrimalMatrix_col_qg [DecidableEq B] [DecidableEq L]
    (G : DistributionGrid B L T R) (row : AroDualRowIdx B L T R) (i : B) (t : Fin T) :
    aroPrimalMatrix G row (.qg i t) = match row with
      | .reactBal p i₀ t₀ => if i = i₀ ∧ t = t₀ then -(if p then (1 : ℝ) else -1) else 0
      | .qgMin i₀ t₀ => if i = i₀ ∧ t = t₀ then 1 else 0
      | .qgMax i₀ t₀ => if i = i₀ ∧ t = t₀ then -1 else 0
      | _ => 0 := by
  rw [aroPrimalMatrix, Matrix.of_apply]; cases row <;> simp

@[simp] theorem aroPrimalMatrix_col_lineP [DecidableEq B] [DecidableEq L]
    (G : DistributionGrid B L T R) (row : AroDualRowIdx B L T R) (l : L) (t : Fin T) :
    aroPrimalMatrix G row (.lineP l t) = match row with
      | .actBal p i₀ t₀ => if t = t₀ then
          (if G.fromBus l = i₀ then (if p then (1 : ℝ) else -1) else 0) -
          (if G.toBus l = i₀ then (if p then (1 : ℝ) else -1) else 0) else 0
      | .lineVolt p l₀ t₀ => if l = l₀ ∧ t = t₀ then
          (if p then (1 : ℝ) else -1) * (2 * G.lineRes l₀) else 0
      | .lineAngle p l₀ t₀ => if l = l₀ ∧ t = t₀ then
          (if p then (1 : ℝ) else -1) * (-G.lineReact l₀) else 0
      | .therm l₀ t₀ r₀ => if l = l₀ ∧ t = t₀ then -G.thermA r₀ else 0
      | _ => 0 := by
  rw [aroPrimalMatrix, Matrix.of_apply]; cases row <;> simp

@[simp] theorem aroPrimalMatrix_col_lineQ [DecidableEq B] [DecidableEq L]
    (G : DistributionGrid B L T R) (row : AroDualRowIdx B L T R) (l : L) (t : Fin T) :
    aroPrimalMatrix G row (.lineQ l t) = match row with
      | .reactBal p i₀ t₀ => if t = t₀ then
          (if G.fromBus l = i₀ then (if p then (1 : ℝ) else -1) else 0) -
          (if G.toBus l = i₀ then (if p then (1 : ℝ) else -1) else 0) else 0
      | .lineVolt p l₀ t₀ => if l = l₀ ∧ t = t₀ then
          (if p then (1 : ℝ) else -1) * (2 * G.lineReact l₀) else 0
      | .lineAngle p l₀ t₀ => if l = l₀ ∧ t = t₀ then
          (if p then (1 : ℝ) else -1) * G.lineRes l₀ else 0
      | .therm l₀ t₀ r₀ => if l = l₀ ∧ t = t₀ then -G.thermB r₀ else 0
      | _ => 0 := by
  rw [aroPrimalMatrix, Matrix.of_apply]; cases row <;> simp

/-- Right-hand side vector `b` for the inequality-form LP `b ≤ A *ᵥ z` of the ARO continuous
dispatch subproblem. -/
def aroPrimalRhs (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) :
    AroDualRowIdx B L T R → ℝ
  | .actBal p i t => (if p then (1 : ℝ) else -1) * (-u.pl i t)
  | .reactBal p i t => (if p then (1 : ℝ) else -1) * (-G.loadQ i t)
  | .lineVolt _ _ _ => 0
  | .lineAngle _ _ _ => 0
  | .socDyn p i t =>
      (if p then (1 : ℝ) else -1) * (if t.val = 0 then G.socInit * x.gammaBat i else 0)
  | .pgMax i _ => -G.genPmax i
  | .qgMin i _ => G.genQmin i
  | .qgMax i _ => -G.genQmax i
  | .vMin i _ => G.voltMin i
  | .vMax i _ => -G.voltMax i
  | .angleMin i _ => G.angleMin i
  | .angleMax i _ => -G.angleMax i
  | .therm l _ r => G.lineSmax l * G.thermC r
  | .pvMax i t => -u.pv t * x.gammaPv i
  | .socMin i _ => G.socMin * x.gammaBat i
  | .socMax i _ => -G.socMax * x.gammaBat i
  | .chMax i t => -G.maxBatPower * w i t
  | .dsMax i t => -(G.maxBatPower * (1 - w i t) - G.maxBatPower * (1 - x.nuBat i))
  | .pgNonneg _ _ | .pvNonneg _ _ | .chNonneg _ _ | .dsNonneg _ _ | .socNonneg _ _ => 0

theorem aroPrimalRhs_def (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) :
    aroPrimalRhs G x w u = fun row ↦ aroPrimalRhs G x w u row := rfl

@[simp] theorem aroPrimalRhs_actBal (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (p : Bool) (i : B) (t : Fin T) :
    aroPrimalRhs G x w u (.actBal p i t) = (if p then (1 : ℝ) else -1) * (-u.pl i t) := rfl
@[simp] theorem aroPrimalRhs_reactBal (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (p : Bool) (i : B) (t : Fin T) :
    aroPrimalRhs G x w u (.reactBal p i t) = (if p then (1 : ℝ) else -1) * (-G.loadQ i t) := rfl
@[simp] theorem aroPrimalRhs_lineVolt (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (p : Bool) (l : L) (t : Fin T) :
    aroPrimalRhs G x w u (.lineVolt p l t) = 0 := rfl
@[simp] theorem aroPrimalRhs_lineAngle (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (p : Bool) (l : L) (t : Fin T) :
    aroPrimalRhs G x w u (.lineAngle p l t) = 0 := rfl
@[simp] theorem aroPrimalRhs_socDyn (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (p : Bool) (i : B) (t : Fin T) :
    aroPrimalRhs G x w u (.socDyn p i t) =
      (if p then (1 : ℝ) else -1) * (if t.val = 0 then G.socInit * x.gammaBat i else 0) := rfl
@[simp] theorem aroPrimalRhs_pgMax (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (i : B) (t : Fin T) :
    aroPrimalRhs G x w u (.pgMax i t) = -G.genPmax i := rfl
@[simp] theorem aroPrimalRhs_qgMin (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (i : B) (t : Fin T) :
    aroPrimalRhs G x w u (.qgMin i t) = G.genQmin i := rfl
@[simp] theorem aroPrimalRhs_qgMax (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (i : B) (t : Fin T) :
    aroPrimalRhs G x w u (.qgMax i t) = -G.genQmax i := rfl
@[simp] theorem aroPrimalRhs_vMin (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (i : B) (t : Fin T) :
    aroPrimalRhs G x w u (.vMin i t) = G.voltMin i := rfl
@[simp] theorem aroPrimalRhs_vMax (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (i : B) (t : Fin T) :
    aroPrimalRhs G x w u (.vMax i t) = -G.voltMax i := rfl
@[simp] theorem aroPrimalRhs_angleMin (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (i : B) (t : Fin T) :
    aroPrimalRhs G x w u (.angleMin i t) = G.angleMin i := rfl
@[simp] theorem aroPrimalRhs_angleMax (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (i : B) (t : Fin T) :
    aroPrimalRhs G x w u (.angleMax i t) = -G.angleMax i := rfl
@[simp] theorem aroPrimalRhs_therm (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (l : L) (t : Fin T) (r : R) :
    aroPrimalRhs G x w u (.therm l t r) = G.lineSmax l * G.thermC r := rfl
@[simp] theorem aroPrimalRhs_pvMax (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (i : B) (t : Fin T) :
    aroPrimalRhs G x w u (.pvMax i t) = -u.pv t * x.gammaPv i := rfl
@[simp] theorem aroPrimalRhs_socMin (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (i : B) (t : Fin T) :
    aroPrimalRhs G x w u (.socMin i t) = G.socMin * x.gammaBat i := rfl
@[simp] theorem aroPrimalRhs_socMax (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (i : B) (t : Fin T) :
    aroPrimalRhs G x w u (.socMax i t) = -G.socMax * x.gammaBat i := rfl
@[simp] theorem aroPrimalRhs_chMax (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (i : B) (t : Fin T) :
    aroPrimalRhs G x w u (.chMax i t) = -G.maxBatPower * w i t := rfl
@[simp] theorem aroPrimalRhs_dsMax (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (i : B) (t : Fin T) :
    aroPrimalRhs G x w u (.dsMax i t) =
      -(G.maxBatPower * (1 - w i t) - G.maxBatPower * (1 - x.nuBat i)) := rfl
@[simp] theorem aroPrimalRhs_pgNonneg (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (i : B) (t : Fin T) :
    aroPrimalRhs G x w u (.pgNonneg i t) = 0 := rfl
@[simp] theorem aroPrimalRhs_pvNonneg (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (i : B) (t : Fin T) :
    aroPrimalRhs G x w u (.pvNonneg i t) = 0 := rfl
@[simp] theorem aroPrimalRhs_chNonneg (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (i : B) (t : Fin T) :
    aroPrimalRhs G x w u (.chNonneg i t) = 0 := rfl
@[simp] theorem aroPrimalRhs_dsNonneg (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (i : B) (t : Fin T) :
    aroPrimalRhs G x w u (.dsNonneg i t) = 0 := rfl
@[simp] theorem aroPrimalRhs_socNonneg (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (u : UncertaintyPoint B T) (i : B) (t : Fin T) :
    aroPrimalRhs G x w u (.socNonneg i t) = 0 := rfl

/-- Objective cost vector `c` for the inequality-form LP `min c ⬝ᵥ z` of the ARO continuous
dispatch subproblem. -/
def aroPrimalCost (G : DistributionGrid B L T R) : AroPrimalVarIdx B L T → ℝ
  | .pg i t => G.gridPrice i t
  | .pv _ _ => G.pvOpCost
  | .ds _ _ => G.batOpCost
  | .ch _ _ | .soc _ _ | .v _ _ | .angle _ _ | .qg _ _ | .lineP _ _ | .lineQ _ _ => 0

theorem aroPrimalCost_def (G : DistributionGrid B L T R) :
    aroPrimalCost G = fun col ↦ aroPrimalCost G col := rfl

@[simp] theorem aroPrimalCost_pg (G : DistributionGrid B L T R) (i : B) (t : Fin T) :
    aroPrimalCost G (.pg i t) = G.gridPrice i t := rfl
@[simp] theorem aroPrimalCost_pv (G : DistributionGrid B L T R) (i : B) (t : Fin T) :
    aroPrimalCost G (.pv i t) = G.pvOpCost := rfl
@[simp] theorem aroPrimalCost_ch (G : DistributionGrid B L T R) (i : B) (t : Fin T) :
    aroPrimalCost G (.ch i t) = 0 := rfl
@[simp] theorem aroPrimalCost_ds (G : DistributionGrid B L T R) (i : B) (t : Fin T) :
    aroPrimalCost G (.ds i t) = G.batOpCost := rfl
@[simp] theorem aroPrimalCost_soc (G : DistributionGrid B L T R) (i : B) (t : Fin T) :
    aroPrimalCost G (.soc i t) = 0 := rfl
@[simp] theorem aroPrimalCost_v (G : DistributionGrid B L T R) (i : B) (t : Fin T) :
    aroPrimalCost G (.v i t) = 0 := rfl
@[simp] theorem aroPrimalCost_angle (G : DistributionGrid B L T R) (i : B) (t : Fin T) :
    aroPrimalCost G (.angle i t) = 0 := rfl
@[simp] theorem aroPrimalCost_qg (G : DistributionGrid B L T R) (i : B) (t : Fin T) :
    aroPrimalCost G (.qg i t) = 0 := rfl
@[simp] theorem aroPrimalCost_lineP (G : DistributionGrid B L T R) (l : L) (t : Fin T) :
    aroPrimalCost G (.lineP l t) = 0 := rfl
@[simp] theorem aroPrimalCost_lineQ (G : DistributionGrid B L T R) (l : L) (t : Fin T) :
    aroPrimalCost G (.lineQ l t) = 0 := rfl

/-- Embed a `ContinuousDispatch` into `AroPrimalVarIdx B L T → ℝ`. -/
def aroPrimalVec (z : ContinuousDispatch B L T) : AroPrimalVarIdx B L T → ℝ
  | .pg i t => z.1 i t
  | .pv i t => z.2.1 i t
  | .ch i t => z.2.2.1 i t
  | .ds i t => z.2.2.2.1 i t
  | .soc i t => z.2.2.2.2.1 i t
  | .v i t => z.2.2.2.2.2.1 i t
  | .angle i t => z.2.2.2.2.2.2.1 i t
  | .qg i t => z.2.2.2.2.2.2.2.1 i t
  | .lineP l t => z.2.2.2.2.2.2.2.2.1 l t
  | .lineQ l t => z.2.2.2.2.2.2.2.2.2 l t

theorem aroPrimalVec_def (z : ContinuousDispatch B L T) :
    aroPrimalVec z = fun col ↦ aroPrimalVec z col := rfl

@[simp] theorem aroPrimalVec_pg (z : ContinuousDispatch B L T) (i : B) (t : Fin T) :
    aroPrimalVec z (.pg i t) = z.1 i t := rfl
@[simp] theorem aroPrimalVec_pv (z : ContinuousDispatch B L T) (i : B) (t : Fin T) :
    aroPrimalVec z (.pv i t) = z.2.1 i t := rfl
@[simp] theorem aroPrimalVec_ch (z : ContinuousDispatch B L T) (i : B) (t : Fin T) :
    aroPrimalVec z (.ch i t) = z.2.2.1 i t := rfl
@[simp] theorem aroPrimalVec_ds (z : ContinuousDispatch B L T) (i : B) (t : Fin T) :
    aroPrimalVec z (.ds i t) = z.2.2.2.1 i t := rfl
@[simp] theorem aroPrimalVec_soc (z : ContinuousDispatch B L T) (i : B) (t : Fin T) :
    aroPrimalVec z (.soc i t) = z.2.2.2.2.1 i t := rfl
@[simp] theorem aroPrimalVec_v (z : ContinuousDispatch B L T) (i : B) (t : Fin T) :
    aroPrimalVec z (.v i t) = z.2.2.2.2.2.1 i t := rfl
@[simp] theorem aroPrimalVec_angle (z : ContinuousDispatch B L T) (i : B) (t : Fin T) :
    aroPrimalVec z (.angle i t) = z.2.2.2.2.2.2.1 i t := rfl
@[simp] theorem aroPrimalVec_qg (z : ContinuousDispatch B L T) (i : B) (t : Fin T) :
    aroPrimalVec z (.qg i t) = z.2.2.2.2.2.2.2.1 i t := rfl
@[simp] theorem aroPrimalVec_lineP (z : ContinuousDispatch B L T) (l : L) (t : Fin T) :
    aroPrimalVec z (.lineP l t) = z.2.2.2.2.2.2.2.2.1 l t := rfl
@[simp] theorem aroPrimalVec_lineQ (z : ContinuousDispatch B L T) (l : L) (t : Fin T) :
    aroPrimalVec z (.lineQ l t) = z.2.2.2.2.2.2.2.2.2 l t := rfl

/-- Embed `AroDualVars` and nonnegativity slacks into `AroDualRowIdx B L T R → ℝ`. -/
def aroDualVec (μ : AroDualVars B L T R) (slack : Fin 5 → B → Fin T → ℝ) :
    AroDualRowIdx B L T R → ℝ
  | .actBal p i t => if p then max (μ.a i t) 0 else max (-μ.a i t) 0
  | .reactBal p i t => if p then max (μ.b i t) 0 else max (-μ.b i t) 0
  | .lineVolt p l t => if p then max (μ.c l t) 0 else max (-μ.c l t) 0
  | .lineAngle p l t => if p then max (μ.d l t) 0 else max (-μ.d l t) 0
  | .socDyn p i t => if p then max (μ.j i t) 0 else max (-μ.j i t) 0
  | .pgMax i t => -μ.f i t
  | .qgMin i t => μ.gMin i t
  | .qgMax i t => -μ.gMax i t
  | .vMin i t => μ.hMin i t
  | .vMax i t => -μ.hMax i t
  | .angleMin i t => μ.nMin i t
  | .angleMax i t => -μ.nMax i t
  | .therm l t r => -μ.e l t r
  | .pvMax i t => -μ.iDual i t
  | .socMin i t => μ.kMin i t
  | .socMax i t => -μ.kMax i t
  | .chMax i t => -μ.lDual i t
  | .dsMax i t => -μ.mDual i t
  | .pgNonneg i t => slack 0 i t
  | .pvNonneg i t => slack 1 i t
  | .chNonneg i t => slack 2 i t
  | .dsNonneg i t => slack 3 i t
  | .socNonneg i t => slack 4 i t

theorem aroDualVec_def (μ : AroDualVars B L T R) (slack : Fin 5 → B → Fin T → ℝ) :
    aroDualVec μ slack = fun row ↦ aroDualVec μ slack row := rfl

@[simp] theorem aroDualVec_actBal (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (p : Bool) (i : B) (t : Fin T) :
    aroDualVec μ slack (.actBal p i t) = if p then max (μ.a i t) 0 else max (-μ.a i t) 0 := rfl
@[simp] theorem aroDualVec_reactBal (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (p : Bool) (i : B) (t : Fin T) :
    aroDualVec μ slack (.reactBal p i t) =
      if p then max (μ.b i t) 0 else max (-μ.b i t) 0 := rfl
@[simp] theorem aroDualVec_lineVolt (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (p : Bool) (l : L) (t : Fin T) :
    aroDualVec μ slack (.lineVolt p l t) =
      if p then max (μ.c l t) 0 else max (-μ.c l t) 0 := rfl
@[simp] theorem aroDualVec_lineAngle (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (p : Bool) (l : L) (t : Fin T) :
    aroDualVec μ slack (.lineAngle p l t) =
      if p then max (μ.d l t) 0 else max (-μ.d l t) 0 := rfl
@[simp] theorem aroDualVec_socDyn (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (p : Bool) (i : B) (t : Fin T) :
    aroDualVec μ slack (.socDyn p i t) = if p then max (μ.j i t) 0 else max (-μ.j i t) 0 := rfl
@[simp] theorem aroDualVec_pgMax (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (i : B) (t : Fin T) :
    aroDualVec μ slack (.pgMax i t) = -μ.f i t := rfl
@[simp] theorem aroDualVec_qgMin (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (i : B) (t : Fin T) :
    aroDualVec μ slack (.qgMin i t) = μ.gMin i t := rfl
@[simp] theorem aroDualVec_qgMax (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (i : B) (t : Fin T) :
    aroDualVec μ slack (.qgMax i t) = -μ.gMax i t := rfl
@[simp] theorem aroDualVec_vMin (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (i : B) (t : Fin T) :
    aroDualVec μ slack (.vMin i t) = μ.hMin i t := rfl
@[simp] theorem aroDualVec_vMax (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (i : B) (t : Fin T) :
    aroDualVec μ slack (.vMax i t) = -μ.hMax i t := rfl
@[simp] theorem aroDualVec_angleMin (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (i : B) (t : Fin T) :
    aroDualVec μ slack (.angleMin i t) = μ.nMin i t := rfl
@[simp] theorem aroDualVec_angleMax (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (i : B) (t : Fin T) :
    aroDualVec μ slack (.angleMax i t) = -μ.nMax i t := rfl
@[simp] theorem aroDualVec_therm (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (l : L) (t : Fin T) (r : R) :
    aroDualVec μ slack (.therm l t r) = -μ.e l t r := rfl
@[simp] theorem aroDualVec_pvMax (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (i : B) (t : Fin T) :
    aroDualVec μ slack (.pvMax i t) = -μ.iDual i t := rfl
@[simp] theorem aroDualVec_socMin (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (i : B) (t : Fin T) :
    aroDualVec μ slack (.socMin i t) = μ.kMin i t := rfl
@[simp] theorem aroDualVec_socMax (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (i : B) (t : Fin T) :
    aroDualVec μ slack (.socMax i t) = -μ.kMax i t := rfl
@[simp] theorem aroDualVec_chMax (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (i : B) (t : Fin T) :
    aroDualVec μ slack (.chMax i t) = -μ.lDual i t := rfl
@[simp] theorem aroDualVec_dsMax (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (i : B) (t : Fin T) :
    aroDualVec μ slack (.dsMax i t) = -μ.mDual i t := rfl
@[simp] theorem aroDualVec_pgNonneg (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (i : B) (t : Fin T) :
    aroDualVec μ slack (.pgNonneg i t) = slack 0 i t := rfl
@[simp] theorem aroDualVec_pvNonneg (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (i : B) (t : Fin T) :
    aroDualVec μ slack (.pvNonneg i t) = slack 1 i t := rfl
@[simp] theorem aroDualVec_chNonneg (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (i : B) (t : Fin T) :
    aroDualVec μ slack (.chNonneg i t) = slack 2 i t := rfl
@[simp] theorem aroDualVec_dsNonneg (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (i : B) (t : Fin T) :
    aroDualVec μ slack (.dsNonneg i t) = slack 3 i t := rfl
@[simp] theorem aroDualVec_socNonneg (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) (i : B) (t : Fin T) :
    aroDualVec μ slack (.socNonneg i t) = slack 4 i t := rfl

end MatrixDefs

section LpMatrixHelpers

variable {B L : Type*} {T : ℕ} {R : Type*}

/-- Sum decomposition over `AroPrimalVarIdx B L T`. -/
lemma sum_aroPrimalVarIdx [Fintype B] [Fintype L]
    (f : AroPrimalVarIdx B L T → ℝ) :
    ∑ col : AroPrimalVarIdx B L T, f col =
      (∑ i : B, ∑ t : Fin T, f (.pg i t)) + (∑ i : B, ∑ t : Fin T, f (.pv i t)) +
      (∑ i : B, ∑ t : Fin T, f (.ch i t)) + (∑ i : B, ∑ t : Fin T, f (.ds i t)) +
      (∑ i : B, ∑ t : Fin T, f (.soc i t)) + (∑ i : B, ∑ t : Fin T, f (.v i t)) +
      (∑ i : B, ∑ t : Fin T, f (.angle i t)) + (∑ i : B, ∑ t : Fin T, f (.qg i t)) +
      (∑ l : L, ∑ t : Fin T, f (.lineP l t)) + (∑ l : L, ∑ t : Fin T, f (.lineQ l t)) := by
  rw [Fintype.sum_equiv (aroPrimalVarEquiv B L T) f
    (fun s ↦ f ((aroPrimalVarEquiv B L T).symm s)) fun col ↦ by simp]
  simp only [aroPrimalVarEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_sum_type,
    Fintype.sum_prod_type, add_assoc]

/-- Sum decomposition over `AroDualRowIdx B L T R`. -/
lemma sum_aroDualRowIdx [Fintype B] [Fintype L] [Fintype R]
    (g : AroDualRowIdx B L T R → ℝ) :
    ∑ row : AroDualRowIdx B L T R, g row =
      (∑ p : Bool, ∑ i : B, ∑ t : Fin T, g (.actBal p i t)) +
      (∑ p : Bool, ∑ i : B, ∑ t : Fin T, g (.reactBal p i t)) +
      (∑ p : Bool, ∑ l : L, ∑ t : Fin T, g (.lineVolt p l t)) +
      (∑ p : Bool, ∑ l : L, ∑ t : Fin T, g (.lineAngle p l t)) +
      (∑ p : Bool, ∑ i : B, ∑ t : Fin T, g (.socDyn p i t)) +
      (∑ i : B, ∑ t : Fin T, g (.pgMax i t)) + (∑ i : B, ∑ t : Fin T, g (.qgMin i t)) +
      (∑ i : B, ∑ t : Fin T, g (.qgMax i t)) + (∑ i : B, ∑ t : Fin T, g (.vMin i t)) +
      (∑ i : B, ∑ t : Fin T, g (.vMax i t)) +
      (∑ l : L, ∑ t : Fin T, ∑ r : R, g (.therm l t r)) +
      (∑ i : B, ∑ t : Fin T, g (.pvMax i t)) + (∑ i : B, ∑ t : Fin T, g (.socMin i t)) +
      (∑ i : B, ∑ t : Fin T, g (.socMax i t)) + (∑ i : B, ∑ t : Fin T, g (.chMax i t)) +
      (∑ i : B, ∑ t : Fin T, g (.dsMax i t)) + (∑ i : B, ∑ t : Fin T, g (.pgNonneg i t)) +
      (∑ i : B, ∑ t : Fin T, g (.pvNonneg i t)) + (∑ i : B, ∑ t : Fin T, g (.chNonneg i t)) +
      (∑ i : B, ∑ t : Fin T, g (.dsNonneg i t)) + (∑ i : B, ∑ t : Fin T, g (.socNonneg i t)) +
      (∑ i : B, ∑ t : Fin T, g (.angleMin i t)) +
      (∑ i : B, ∑ t : Fin T, g (.angleMax i t)) := by
  rw [Fintype.sum_equiv (aroDualRowEquiv B L T R) g
    (fun s ↦ g ((aroDualRowEquiv B L T R).symm s)) fun row ↦ by simp]
  simp only [aroDualRowEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_sum_type,
    Fintype.sum_prod_type, add_assoc]

/-- Collapse a double sum with a pair indicator `if a = a₀ ∧ b = b₀ then c else 0`. -/
lemma sum_ite_pair_mul {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a₀ : α) (b₀ : β) (c : ℝ) (f : α → β → ℝ) :
    (∑ a : α, ∑ b : β, (if a = a₀ ∧ b = b₀ then c else 0) * f a b) = c * f a₀ b₀ := by
  simp_rw [ite_and, ite_mul, zero_mul]
  simp

/-- Collapse an inner sum with a second-coordinate indicator `if b = b₀ then g a else 0`. -/
lemma sum_ite_snd_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (b₀ : β) (g : α → ℝ) (f : α → β → ℝ) :
    (∑ a : α, ∑ b : β, (if b = b₀ then g a else 0) * f a b) = ∑ a : α, g a * f a b₀ :=
  Finset.sum_congr rfl fun a _ ↦ by
    simp_rw [ite_mul, zero_mul]
    simp

/-- Reconstruct a real number from its positive and negative parts. -/
lemma max_sub_neg_max (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with hx | hx
  · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
  · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]

private lemma sum_socPrev_forward (t₀ : Fin T) (f : Fin T → ℝ) :
    (∑ t : Fin T, (if h : 0 < t₀.val then
      if t = ⟨t₀.val - 1, by omega⟩ then (1 : ℝ) else 0 else 0) * f t) =
      if h : 0 < t₀.val then f ⟨t₀.val - 1, by omega⟩ else 0 := by
  split_ifs with h
  · simp_rw [ite_mul, one_mul, zero_mul]
    simp
  · simp

/-- Adjoint index shift for the state-of-charge recurrence across `Fin T`. -/
lemma sum_socPrev_backward (t : Fin T) (g : Fin T → ℝ) :
    (∑ t₀ : Fin T, (if h : 0 < t₀.val then
      if t = ⟨t₀.val - 1, by omega⟩ then (1 : ℝ) else 0 else 0) * g t₀) =
      if h : t.val + 1 < T then g ⟨t.val + 1, h⟩ else 0 := by
  rcases t with ⟨tv, htv⟩
  split_ifs with h
  · have hEq : ∀ t₀ : Fin T, (if h0 : 0 < t₀.val then
        if (⟨tv, htv⟩ : Fin T) = ⟨t₀.val - 1, by omega⟩ then (1 : ℝ) else 0 else 0) * g t₀ =
        if t₀ = ⟨tv + 1, h⟩ then g t₀ else 0 := fun ⟨t₀, ht₀⟩ ↦ by
      by_cases h0 : 0 < t₀
      · rw [dite_eq_left h0]
        by_cases h1 : tv = t₀ - 1
        · have h1' : (⟨tv, htv⟩ : Fin T) = ⟨t₀ - 1, by omega⟩ := Fin.ext h1
          have h2 : (⟨t₀, ht₀⟩ : Fin T) = ⟨tv + 1, h⟩ := by ext; dsimp; omega
          rw [ite_eq_left h1', ite_eq_left h2, one_mul]
        · have h1' : (⟨tv, htv⟩ : Fin T) ≠ ⟨t₀ - 1, by omega⟩ :=
            fun h1' ↦ h1 (congrArg Fin.val h1')
          have h2 : (⟨t₀, ht₀⟩ : Fin T) ≠ ⟨tv + 1, h⟩ :=
            fun h2 ↦ h1 (by have := congrArg Fin.val h2; dsimp at this; omega)
          rw [ite_eq_right h1', ite_eq_right h2, zero_mul]
      · have h2 : (⟨t₀, ht₀⟩ : Fin T) ≠ ⟨tv + 1, h⟩ :=
          fun h2 ↦ h0 (by have := congrArg Fin.val h2; dsimp at this; omega)
        rw [dite_eq_right h0, ite_eq_right h2, zero_mul]
    simp_rw [hEq, Finset.sum_ite_eq']
    simp
  · refine Finset.sum_eq_zero fun ⟨t₀, ht₀⟩ _ ↦ ?_
    by_cases h0 : 0 < t₀
    · rw [dite_eq_left h0]
      split_ifs with h1
      · have hval : tv = t₀ - 1 := Fin.mk.inj h1
        change tv = t₀ - 1 at hval; change ¬(tv + 1 < T) at h; omega
      · rw [zero_mul]
    · rw [dite_eq_right h0, zero_mul]

/-- Collapse a sum over `Fin T` against `t.val = 0`. -/
lemma sum_fin_val_eq_zero {f : Fin T → ℝ} :
    (∑ t : Fin T, (if t.val = 0 then (1 : ℝ) else 0) * f t) =
      if ht : 0 < T then f ⟨0, ht⟩ else 0 := by
  split_ifs with ht
  · have hEq : ∀ t : Fin T, (if t.val = 0 then (1 : ℝ) else 0) * f t =
        if t = ⟨0, ht⟩ then f t else 0 := fun t ↦ by
      split_ifs with h0 h1 <;> simp_all [Fin.ext_iff]
    simp_rw [hEq, Finset.sum_ite_eq']
    simp
  · have hT : T = 0 := Nat.eq_zero_of_not_pos ht; subst hT; simp

/-- Cost dot product identity linking `aroPrimalCost` to `totalOpCost`. -/
theorem aroPrimalCost_dot_aroPrimalVec [Fintype B] [Fintype L]
    (G : DistributionGrid B L T R) (u : UncertaintyPoint B T)
    (w : B → Fin T → ℝ) (z : ContinuousDispatch B L T) :
    aroPrimalCost G ⬝ᵥ aroPrimalVec z =
      totalOpCost (G.withLoadsAndPv u.pl u.pv) (DispatchSchedule.ofContinuous w z) := by
  simp only [dotProduct, sum_aroPrimalVarIdx, aroPrimalCost, aroPrimalVec,
    zero_mul, Finset.sum_const_zero, add_zero, totalOpCost_eq, slotOpCost_apply,
    DistributionGrid.withLoadsAndPv_gridPrice, DistributionGrid.withLoadsAndPv_pvOpCost,
    DistributionGrid.withLoadsAndPv_batOpCost, DispatchSchedule.ofContinuous_pg,
    DispatchSchedule.ofContinuous_pv, DispatchSchedule.ofContinuous_ds]
  simp_rw [← Finset.sum_add_distrib]

/-- Branch incidence difference sum identity for `mulVec`. -/
lemma sum_branch_diff_mul [Fintype L]
    (f₁ f₂ : L → B) (i₀ : B) [DecidableEq B] (s : ℝ) (g : L → ℝ) :
    (∑ l : L, ((if f₁ l = i₀ then s else 0) - (if f₂ l = i₀ then s else 0)) * g l) =
      s * ((∑ l : L with f₁ l = i₀, g l) - (∑ l : L with f₂ l = i₀, g l)) := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  simp_rw [← Finset.sum_filter, ← Finset.mul_sum, ← mul_sub]

private lemma sum_bus_diff_mul [Fintype B] [DecidableEq B]
    (b₁ b₂ : B) (s : ℝ) (f : B → ℝ) :
    (∑ i : B, ((if b₁ = i then s else 0) - (if b₂ = i then s else 0)) * f i) =
      s * (f b₁ - f b₂) := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  simp [Finset.sum_ite_eq]
  ring

private lemma bP [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]
    {G : DistributionGrid B L T R} {v : AroPrimalVarIdx B L T → ℝ}
    {row : AroDualRowIdx B L T R} (col₀ : AroPrimalVarIdx B L T)
    (h0 : ∀ col, col ≠ col₀ → aroPrimalMatrix G row col = 0 := by
      intro col hne; rw [aroPrimalMatrix, Matrix.of_apply]
      rcases col with ⟨⟩ <;> dsimp only <;>
        (try (split_ifs with heq; exact False.elim (hne (by rcases heq with ⟨rfl, rfl⟩; rfl)))) <;>
        rfl)
    (h1 : aroPrimalMatrix G row col₀ = 1 := by
      rw [aroPrimalMatrix, Matrix.of_apply]; simp) :
    (aroPrimalMatrix G *ᵥ v) row = v col₀ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single col₀]; · rw [h1, one_mul]
  · exact fun col _ hne ↦ by rw [h0 col hne, zero_mul]
  · simp

private lemma bN [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]
    {G : DistributionGrid B L T R} {v : AroPrimalVarIdx B L T → ℝ}
    {row : AroDualRowIdx B L T R} (col₀ : AroPrimalVarIdx B L T)
    (h0 : ∀ col, col ≠ col₀ → aroPrimalMatrix G row col = 0 := by
      intro col hne; rw [aroPrimalMatrix, Matrix.of_apply]
      rcases col with ⟨⟩ <;> dsimp only <;>
        (try (split_ifs with heq; exact False.elim (hne (by rcases heq with ⟨rfl, rfl⟩; rfl)))) <;>
        rfl)
    (h1 : aroPrimalMatrix G row col₀ = -1 := by
      rw [aroPrimalMatrix, Matrix.of_apply]; simp) :
    (aroPrimalMatrix G *ᵥ v) row = -v col₀ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single col₀]; · rw [h1, neg_one_mul]
  · exact fun col _ hne ↦ by rw [h0 col hne, zero_mul]
  · simp

/-- Explicit row-by-row action of `aroPrimalMatrix G *ᵥ v`. -/
theorem aroPrimalMatrix_mulVec [Fintype B] [Fintype L]
    [DecidableEq B] [DecidableEq L]
    (G : DistributionGrid B L T R) (v : AroPrimalVarIdx B L T → ℝ)
    (row : AroDualRowIdx B L T R) :
    (aroPrimalMatrix G *ᵥ v) row =
      let s (p : Bool) : ℝ := if p then 1 else -1
      match row with
      | .actBal p i₀ t₀ => s p *
          ((∑ l : L with G.fromBus l = i₀, v (.lineP l t₀)) -
           (∑ l : L with G.toBus l = i₀, v (.lineP l t₀)) -
           v (.pg i₀ t₀) - v (.pv i₀ t₀) - v (.ds i₀ t₀) + v (.ch i₀ t₀))
      | .reactBal p i₀ t₀ => s p *
          ((∑ l : L with G.fromBus l = i₀, v (.lineQ l t₀)) -
           (∑ l : L with G.toBus l = i₀, v (.lineQ l t₀)) - v (.qg i₀ t₀))
      | .lineVolt p l₀ t₀ => s p *
          (v (.v (G.toBus l₀) t₀) - v (.v (G.fromBus l₀) t₀) +
           2 * G.lineRes l₀ * v (.lineP l₀ t₀) + 2 * G.lineReact l₀ * v (.lineQ l₀ t₀))
      | .lineAngle p l₀ t₀ => s p *
          (v (.angle (G.fromBus l₀) t₀) - v (.angle (G.toBus l₀) t₀) -
           G.lineReact l₀ * v (.lineP l₀ t₀) + G.lineRes l₀ * v (.lineQ l₀ t₀))
      | .socDyn p i₀ t₀ => s p *
          (v (.soc i₀ t₀) -
           (if h : 0 < t₀.val then v (.soc i₀ ⟨t₀.val - 1, by omega⟩) else 0) -
           (G.effCh * G.deltaT) * v (.ch i₀ t₀) + (G.deltaT / G.effDs) * v (.ds i₀ t₀))
      | .pgMax i₀ t₀ => -v (.pg i₀ t₀)
      | .qgMin i₀ t₀ => v (.qg i₀ t₀)
      | .qgMax i₀ t₀ => -v (.qg i₀ t₀)
      | .vMin i₀ t₀ => v (.v i₀ t₀)
      | .vMax i₀ t₀ => -v (.v i₀ t₀)
      | .angleMin i₀ t₀ => v (.angle i₀ t₀)
      | .angleMax i₀ t₀ => -v (.angle i₀ t₀)
      | .therm l₀ t₀ r₀ => -G.thermA r₀ * v (.lineP l₀ t₀) - G.thermB r₀ * v (.lineQ l₀ t₀)
      | .pvMax i₀ t₀ => -v (.pv i₀ t₀)
      | .socMin i₀ t₀ => v (.soc i₀ t₀)
      | .socMax i₀ t₀ => -v (.soc i₀ t₀)
      | .chMax i₀ t₀ => -v (.ch i₀ t₀)
      | .dsMax i₀ t₀ => -v (.ds i₀ t₀)
      | .pgNonneg i₀ t₀ => v (.pg i₀ t₀)
      | .pvNonneg i₀ t₀ => v (.pv i₀ t₀)
      | .chNonneg i₀ t₀ => v (.ch i₀ t₀)
      | .dsNonneg i₀ t₀ => v (.ds i₀ t₀)
      | .socNonneg i₀ t₀ => v (.soc i₀ t₀) := by
  rw [Matrix.mulVec, dotProduct]
  cases row
  case actBal p i₀ t₀ =>
    rw [sum_aroPrimalVarIdx]
    simp only [aroPrimalMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
      sum_ite_pair_mul, sum_ite_snd_mul, sum_branch_diff_mul]
    ring
  case reactBal p i₀ t₀ =>
    rw [sum_aroPrimalVarIdx]
    simp only [aroPrimalMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, sum_ite_pair_mul, sum_ite_snd_mul, sum_branch_diff_mul]
    ring
  case lineVolt p l₀ t₀ =>
    rw [sum_aroPrimalVarIdx]
    simp only [aroPrimalMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, sum_ite_pair_mul, sum_ite_snd_mul, sum_bus_diff_mul]
    ring
  case lineAngle p l₀ t₀ =>
    rw [sum_aroPrimalVarIdx]
    simp only [aroPrimalMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, sum_ite_pair_mul, sum_ite_snd_mul, sum_bus_diff_mul]
    ring
  case socDyn p i₀ t₀ =>
    rw [sum_aroPrimalVarIdx]
    simp only [aroPrimalMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, sum_ite_pair_mul]
    have hsoc : (∑ i : B, ∑ t : Fin T, (if i = i₀ then
        (if p then (1 : ℝ) else -1) * ((if t = t₀ then (1 : ℝ) else 0) -
          (if h : 0 < t₀.val then if t = ⟨t₀.val - 1, by omega⟩ then 1 else 0 else 0))
        else 0) * v (.soc i t)) =
        (if p then (1 : ℝ) else -1) * (v (.soc i₀ t₀) -
          if h : 0 < t₀.val then v (.soc i₀ ⟨t₀.val - 1, by omega⟩) else 0) := by
      rw [Finset.sum_comm]
      simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      cases p <;> simp only [↓reduceIte, Bool.false_eq_true, mul_sub, sub_mul, mul_assoc] <;>
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_socPrev_forward] <;>
        simp [ite_mul]
    rw [hsoc]; ring
  case therm l₀ t₀ r₀ =>
    rw [sum_aroPrimalVarIdx]
    simp only [aroPrimalMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, sum_ite_pair_mul]
    ring
  case pgMax i₀ t₀ => exact bN (.pg i₀ t₀)
  case qgMin i₀ t₀ => exact bP (.qg i₀ t₀)
  case qgMax i₀ t₀ => exact bN (.qg i₀ t₀)
  case vMin i₀ t₀ => exact bP (.v i₀ t₀)
  case vMax i₀ t₀ => exact bN (.v i₀ t₀)
  case angleMin i₀ t₀ => exact bP (.angle i₀ t₀)
  case angleMax i₀ t₀ => exact bN (.angle i₀ t₀)
  case pvMax i₀ t₀ => exact bN (.pv i₀ t₀)
  case socMin i₀ t₀ => exact bP (.soc i₀ t₀)
  case socMax i₀ t₀ => exact bN (.soc i₀ t₀)
  case chMax i₀ t₀ => exact bN (.ch i₀ t₀)
  case dsMax i₀ t₀ => exact bN (.ds i₀ t₀)
  case pgNonneg i₀ t₀ => exact bP (.pg i₀ t₀)
  case pvNonneg i₀ t₀ => exact bP (.pv i₀ t₀)
  case chNonneg i₀ t₀ => exact bP (.ch i₀ t₀)
  case dsNonneg i₀ t₀ => exact bP (.ds i₀ t₀)
  case socNonneg i₀ t₀ => exact bP (.soc i₀ t₀)

end LpMatrixHelpers

end LpMatrix

end Papers.arxiv_2503_17839

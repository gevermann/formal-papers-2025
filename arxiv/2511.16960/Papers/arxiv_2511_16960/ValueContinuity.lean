module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibshankar Dey, Sanjay Mehrotra, Anirudh
   Subramanyam, "On Solving Chance-Constrained Models with Gaussian Mixture Distribution",
   arXiv:2511.16960, https://arxiv.org/abs/2511.16960v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16960.ProbabilityRegularity
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.MFCQ

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continuity of the Optimal Value Function via KKT and MFCQ

This module formalizes Lemma 4 of Dey, Mehrotra, and
Subramanyam, *On Solving Chance-Constrained Models with Gaussian Mixture Distribution*
(`arXiv:2511.16960v1`), establishing continuity of the optimal value function `optVal P` at `θ`
from Assumption 1 (`AssumptionPosDef`), Assumption 2 (`AssumptionNonemptyInterior`), Assumption 3
(`AssumptionZeroInfeasible`), Assumption 4 (`AssumptionLICQ`), and compactness of `P.X`.

## Main declarations

- `Papers.arxiv_2511_16960.chanceNonlinearProgram`: casts the chance-constrained optimization
  problem at probability level `θ` as an `Optimization.NonlinearProgram`.
- `Papers.arxiv_2511_16960.chanceNonlinearProgram_feasibleSet_eq`,
  `Papers.arxiv_2511_16960.hasLICQ_chanceNonlinearProgram_of_hasPolyhedralChanceLICQ`,
  `Papers.arxiv_2511_16960.hasMFCQ_and_kkt_at_optimal`: bridge showing KKT multiplier existence
  and Mangasarian–Fromovitz constraint qualification (MFCQ) at optimal solutions under LICQ.
- `Papers.arxiv_2511_16960.exists_isMinOn_feasibleSet`: attainment of `optVal P θ` on compact
  nonempty `feasibleSet P θ`.
- `Papers.arxiv_2511_16960.eventually_optVal_ge_sub`: lower semicontinuity of `optVal P` at `θ`.
- `Papers.arxiv_2511_16960.eventually_optVal_le_add_right`: right-upper-semicontinuity of
  `optVal P` at `θ` via an MFCQ feasible tangent curve.
- `Papers.arxiv_2511_16960.optVal_abs_sub_le_of_mem_Icc`,
  `Papers.arxiv_2511_16960.continuousAt_optVal`: explicit `δ`-neighborhood bound and
  `ContinuousAt (optVal P) θ` (Lemma 4).

## Source correspondence

Anchored to `INFORMS-IJOC-Template.tex` (`arXiv:2511.16960v1`):
- Lemma 4 `\label{lem:finite-convergence}` (L1057–L1078).

## Formalization Notes

The paper proof of Lemma 4 cites Lemma 3 (`prop:diff-Phi`) for global $C^1$ regularity of `p` on
$\mathbb{R}^n$ (which fails at `x = 0` when `b = 0`) and invokes Gauvin–Tolle (1977, Theorem 2.6).
The formalization here uses the repaired $C^1$ regularity of `gmmProb P` on an open neighborhood of
`P.X` (`contDiffAt_gmmProb_of_mem_X`) and proves `continuousAt_optVal` directly under standard Lean
axioms via KKT/MFCQ feasible-curve theory.
-/

public section

noncomputable section

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2511_16960

/-! ### 1. Bridging to `NonlinearProgram`, LICQ, MFCQ, and KKT Conditions -/

private def matrixRowCLM {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ({ toFun := fun y ↦ M.toEuclideanLin y i
     map_add' := fun y z ↦ by simp
     map_smul' := fun c y ↦ by simp } : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma matrixRowCLM_apply {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (y : EuclideanSpace ℝ (Fin n)) :
    matrixRowCLM M i y = M.toEuclideanLin y i := by
  rfl

private lemma contDiffAt_matrixRowSub {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    ContDiffAt ℝ 1 (fun y ↦ M.toEuclideanLin y i - v i) x := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ M.toEuclideanLin y i - v i) =
      fun y ↦ matrixRowCLM M i y - v i :=
    funext fun y ↦ (matrixRowCLM_apply M i y).symm ▸ rfl
  rw [hfun]
  exact ((matrixRowCLM M i).contDiff.sub contDiff_const).contDiffAt

/-- Nonlinear programming representation of the Gaussian mixture chance-constrained problem at
probability threshold `θ`, with deterministic equalities `D.H x - D.h = 0`, deterministic
inequalities `D.A x - D.d ≥ 0`, and chance constraint `gmmProb P x - θ ≥ 0`. -/
def chanceNonlinearProgram {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq) (θ : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin mEq) (Fin mIneq ⊕ Unit) where
  obj x := ⟪P.c, x⟫_ℝ
  eqCon i x := D.H.toEuclideanLin x i - D.h i
  ineqCon := Sum.elim (fun j x ↦ D.A.toEuclideanLin x j - D.d j) (fun _ x ↦ gmmProb P x - θ)

theorem chanceNonlinearProgram_obj_def {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq) (θ : ℝ) :
    (chanceNonlinearProgram P D θ).obj = fun x ↦ ⟪P.c, x⟫_ℝ := by
  rfl

@[simp]
theorem chanceNonlinearProgram_obj {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (chanceNonlinearProgram P D θ).obj x = ⟪P.c, x⟫_ℝ := by
  rfl

theorem chanceNonlinearProgram_eqCon_def {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq) (θ : ℝ)
    (i : Fin mEq) :
    (chanceNonlinearProgram P D θ).eqCon i = fun x ↦ D.H.toEuclideanLin x i - D.h i := by
  rfl

@[simp]
theorem chanceNonlinearProgram_eqCon {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq) (θ : ℝ)
    (i : Fin mEq) (x : EuclideanSpace ℝ (Fin n)) :
    (chanceNonlinearProgram P D θ).eqCon i x = D.H.toEuclideanLin x i - D.h i := by
  rfl

theorem chanceNonlinearProgram_ineqCon_inl_def {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq) (θ : ℝ)
    (j : Fin mIneq) :
    (chanceNonlinearProgram P D θ).ineqCon (Sum.inl j) =
      fun x ↦ D.A.toEuclideanLin x j - D.d j := by
  rfl

@[simp]
theorem chanceNonlinearProgram_ineqCon_inl {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq) (θ : ℝ)
    (j : Fin mIneq) (x : EuclideanSpace ℝ (Fin n)) :
    (chanceNonlinearProgram P D θ).ineqCon (Sum.inl j) x = D.A.toEuclideanLin x j - D.d j := by
  rfl

theorem chanceNonlinearProgram_ineqCon_inr_def {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq) (θ : ℝ)
    (u : Unit) :
    (chanceNonlinearProgram P D θ).ineqCon (Sum.inr u) = fun x ↦ gmmProb P x - θ := by
  rfl

@[simp]
theorem chanceNonlinearProgram_ineqCon_inr {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq) (θ : ℝ)
    (u : Unit) (x : EuclideanSpace ℝ (Fin n)) :
    (chanceNonlinearProgram P D θ).ineqCon (Sum.inr u) x = gmmProb P x - θ := by
  rfl

/-- Under `P.X = D.toSet`, feasibility in `chanceNonlinearProgram P D θ` coincides with membership
in `feasibleSet P θ`. -/
theorem chanceNonlinearProgram_isFeasible_iff {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq) (θ : ℝ)
    (hXD : P.X = D.toSet) (x : EuclideanSpace ℝ (Fin n)) :
    (chanceNonlinearProgram P D θ).IsFeasible x ↔ x ∈ feasibleSet P θ := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, mem_feasibleSet_iff, hXD,
    PolyhedralDomain.mem_toSet_iff, PolyhedralDomain.mem_iff, Sum.forall]
  simp only [chanceNonlinearProgram_eqCon, chanceNonlinearProgram_ineqCon_inl,
    chanceNonlinearProgram_ineqCon_inr, sub_eq_zero, sub_nonneg, Unique.forall_iff]
  tauto

/-- Under `P.X = D.toSet`, the feasible set of `chanceNonlinearProgram P D θ` equals
`feasibleSet P θ`. -/
theorem chanceNonlinearProgram_feasibleSet_eq {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq) (θ : ℝ)
    (hXD : P.X = D.toSet) :
    (chanceNonlinearProgram P D θ).feasibleSet = feasibleSet P θ := by
  ext x
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
    chanceNonlinearProgram_isFeasible_iff P D θ hXD x]

/-- Equivalence between `HasLICQ` on `chanceNonlinearProgram P D θ` and
`HasPolyhedralChanceLICQ P D θ x`. -/
theorem hasLICQ_chanceNonlinearProgram_iff {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq)
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (chanceNonlinearProgram P D θ).HasLICQ x ↔ HasPolyhedralChanceLICQ P D θ x := by
  let e : Fin mEq ⊕ {j : Fin mIneq ⊕ Unit // (chanceNonlinearProgram P D θ).ineqCon j x = 0} →
      Fin mEq ⊕ ({j : Fin mIneq // D.A.toEuclideanLin x j - D.d j = 0} ⊕
        {_u : Unit // gmmProb P x - θ = 0}) :=
    Sum.map id fun j ↦ match j with
      | ⟨Sum.inl j₀, hj⟩ => Sum.inl ⟨j₀, hj⟩
      | ⟨Sum.inr u, hu⟩ => Sum.inr ⟨u, hu⟩
  let eInv : Fin mEq ⊕ ({j : Fin mIneq // D.A.toEuclideanLin x j - D.d j = 0} ⊕
      {_u : Unit // gmmProb P x - θ = 0}) →
      Fin mEq ⊕ {j : Fin mIneq ⊕ Unit // (chanceNonlinearProgram P D θ).ineqCon j x = 0} :=
    Sum.map id fun j ↦ match j with
      | Sum.inl ⟨j₀, hj⟩ => ⟨Sum.inl j₀, hj⟩
      | Sum.inr ⟨u, hu⟩ => ⟨Sum.inr u, hu⟩
  have he_inj : Function.Injective e :=
    Function.LeftInverse.injective (g := eInv) (by rintro (i | ⟨j | u, hj⟩) <;> rfl)
  have heInv_inj : Function.Injective eInv :=
    Function.LeftInverse.injective (g := e) (by rintro (i | (⟨j, hj⟩ | ⟨u, hu⟩)) <;> rfl)
  have hfun1 :
      Sum.elim (fun i : Fin mEq ↦ fderiv ℝ ((chanceNonlinearProgram P D θ).eqCon i) x)
        (fun j : {j : Fin mIneq ⊕ Unit // (chanceNonlinearProgram P D θ).ineqCon j x = 0} ↦
          fderiv ℝ ((chanceNonlinearProgram P D θ).ineqCon j.1) x) =
        (Sum.elim
          (fun i : Fin mEq ↦ fderiv ℝ (fun y ↦ D.H.toEuclideanLin y i - D.h i) x)
          (Sum.elim
            (fun j : {j : Fin mIneq // D.A.toEuclideanLin x j - D.d j = 0} ↦
              fderiv ℝ (fun y ↦ D.A.toEuclideanLin y j.1 - D.d j.1) x)
            (fun _ : {_u : Unit // gmmProb P x - θ = 0} ↦
              fderiv ℝ (fun y ↦ gmmProb P y - θ) x))) ∘ e := by
    funext k
    rcases k with i | ⟨j | u, hj⟩ <;> rfl
  have hfun2 :
      Sum.elim
        (fun i : Fin mEq ↦ fderiv ℝ (fun y ↦ D.H.toEuclideanLin y i - D.h i) x)
        (Sum.elim
          (fun j : {j : Fin mIneq // D.A.toEuclideanLin x j - D.d j = 0} ↦
            fderiv ℝ (fun y ↦ D.A.toEuclideanLin y j.1 - D.d j.1) x)
          (fun _ : {_u : Unit // gmmProb P x - θ = 0} ↦
            fderiv ℝ (fun y ↦ gmmProb P y - θ) x)) =
        (Sum.elim (fun i : Fin mEq ↦ fderiv ℝ ((chanceNonlinearProgram P D θ).eqCon i) x)
          (fun j : {j : Fin mIneq ⊕ Unit // (chanceNonlinearProgram P D θ).ineqCon j x = 0} ↦
            fderiv ℝ ((chanceNonlinearProgram P D θ).ineqCon j.1) x)) ∘ eInv := by
    funext k
    rcases k with i | (⟨j, hj⟩ | ⟨u, hu⟩) <;> rfl
  rw [Optimization.NonlinearProgram.hasLICQ_iff, hasPolyhedralChanceLICQ_def]
  constructor
  · intro h
    rw [hfun2]
    exact h.comp eInv heInv_inj
  · intro h
    rw [hfun1]
    exact h.comp e he_inj

/-- Reindexing `HasPolyhedralChanceLICQ P D θ x` yields `NonlinearProgram.HasLICQ`. -/
theorem hasLICQ_chanceNonlinearProgram_of_hasPolyhedralChanceLICQ {n K mEq mIneq : ℕ}
    {P : GmmChanceConstrainedProblem n K} {D : PolyhedralDomain n mEq mIneq}
    {θ : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hlicq : HasPolyhedralChanceLICQ P D θ x) :
    (chanceNonlinearProgram P D θ).HasLICQ x :=
  (hasLICQ_chanceNonlinearProgram_iff P D θ x).mpr hlicq

private lemma contDiffAt_chanceEqCon {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq) (θ : ℝ)
    (i : Fin mEq) (x : EuclideanSpace ℝ (Fin n)) :
    ContDiffAt ℝ 1 ((chanceNonlinearProgram P D θ).eqCon i) x := by
  rw [chanceNonlinearProgram_eqCon_def]
  exact contDiffAt_matrixRowSub D.H D.h i x

private lemma contDiffAt_chanceIneqCon {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq)
    (hpos : AssumptionPosDef P) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hz : AssumptionZeroInfeasible P θ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.X)
    (j : Fin mIneq ⊕ Unit) :
    ContDiffAt ℝ 1 ((chanceNonlinearProgram P D θ).ineqCon j) x := by
  rcases j with j₀ | u
  · rw [chanceNonlinearProgram_ineqCon_inl_def]
    exact contDiffAt_matrixRowSub D.A D.d j₀ x
  · rw [chanceNonlinearProgram_ineqCon_inr_def]
    exact (contDiffAt_gmmProb_of_mem_X P hpos hθ1 hz hx).sub contDiffAt_const

/-- At any optimal solution `xStar ∈ feasibleSet P θ`, under `AssumptionPosDef P`,
`AssumptionZeroInfeasible P θ`, `AssumptionLICQ P D θ`, and `θ ≤ 1`, both the KKT optimality
conditions and MFCQ hold for `chanceNonlinearProgram P D θ` at `xStar`. -/
theorem hasMFCQ_and_kkt_at_optimal {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq) {θ : ℝ}
    (hpos : AssumptionPosDef P) (hz : AssumptionZeroInfeasible P θ)
    (hlicq : AssumptionLICQ P D θ) (hθ1 : θ ≤ 1)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx_feas : xStar ∈ feasibleSet P θ)
    (hx_min : IsMinOn (fun y ↦ ⟪P.c, y⟫_ℝ) (feasibleSet P θ) xStar) :
    (∃ (μ : Fin mEq → ℝ) (lam : Fin mIneq ⊕ Unit → ℝ),
      (chanceNonlinearProgram P D θ).IsKKTPoint xStar μ lam) ∧
      (chanceNonlinearProgram P D θ).HasMFCQ xStar := by
  obtain ⟨hXD, hpoly_all⟩ := (assumptionLICQ_def P D θ).mp hlicq
  have hpoly : HasPolyhedralChanceLICQ P D θ xStar := hpoly_all xStar hx_feas hx_min
  have hNP_licq : (chanceNonlinearProgram P D θ).HasLICQ xStar :=
    hasLICQ_chanceNonlinearProgram_of_hasPolyhedralChanceLICQ hpoly
  have hx_NP : (chanceNonlinearProgram P D θ).IsFeasible xStar :=
    (chanceNonlinearProgram_isFeasible_iff P D θ hXD xStar).mpr hx_feas
  have hx_local : IsLocalMinOn (chanceNonlinearProgram P D θ).obj
      (chanceNonlinearProgram P D θ).feasibleSet xStar := by
    rw [chanceNonlinearProgram_feasibleSet_eq P D θ hXD, chanceNonlinearProgram_obj_def]
    exact hx_min.isLocalMinOn
  have hObj : DifferentiableAt ℝ (chanceNonlinearProgram P D θ).obj xStar := by
    rw [chanceNonlinearProgram_obj_def]
    exact (innerSL ℝ P.c).differentiableAt
  have hxX : xStar ∈ P.X := ((mem_feasibleSet_iff P θ xStar).mp hx_feas).1
  refine ⟨?_, hNP_licq.hasMFCQ⟩
  exact (chanceNonlinearProgram P D θ).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    hx_NP hx_local hObj (fun i ↦ contDiffAt_chanceEqCon P D θ i xStar)
    (fun j ↦ contDiffAt_chanceIneqCon P D hpos hθ1 hz hxX j) hNP_licq

/-! ### 2. Attainment and Lower Semicontinuity of the Optimal Value -/

/-- When `P.X` is compact and `feasibleSet P θ` is nonempty, under `AssumptionPosDef P`,
`AssumptionZeroInfeasible P θ`, and `θ ≤ 1`, there exists an optimal solution `xStar ∈ P(θ)`
attaining `optVal P θ`. -/
theorem exists_isMinOn_feasibleSet {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hX : IsCompact P.X) (hpos : AssumptionPosDef P) {θ : ℝ}
    (hz : AssumptionZeroInfeasible P θ) (hθ1 : θ ≤ 1)
    (hne : (feasibleSet P θ).Nonempty) :
    ∃ xStar ∈ feasibleSet P θ,
      IsMinOn (fun y ↦ ⟪P.c, y⟫_ℝ) (feasibleSet P θ) xStar ∧ ⟪P.c, xStar⟫_ℝ = optVal P θ := by
  have hcomp : IsCompact (feasibleSet P θ) := isCompact_feasibleSet P hX hpos hθ1 hz θ
  obtain ⟨xStar, hx_mem, hx_min⟩ :=
    hcomp.exists_isMinOn hne (innerSL ℝ P.c).continuous.continuousOn
  have hle : optVal P θ ≤ ⟪P.c, xStar⟫_ℝ := optVal_le_of_mem P hX.isBounded hx_mem
  have hge : ⟪P.c, xStar⟫_ℝ ≤ optVal P θ := by
    rw [optVal_def]
    refine le_csInf (hne.image _) ?_
    rintro y ⟨x, hx, rfl⟩
    exact hx_min hx
  exact ⟨xStar, hx_mem, hx_min, le_antisymm hge hle⟩

/-- Lower semicontinuity of `optVal P` at `θ`: for every `ε > 0`, there exists `δ ∈ (0, ρ]` such
that `optVal P θ - ε ≤ optVal P θ'` for all `θ' ∈ [θ - δ, θ + δ]`. -/
theorem eventually_optVal_ge_sub {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hX : IsCompact P.X) (hpos : AssumptionPosDef P) {θ ρ : ℝ}
    (hni : AssumptionNonemptyInterior P θ ρ) (hz : AssumptionZeroInfeasible P θ)
    (hθ1 : θ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioc 0 ρ, ∀ θ' ∈ Set.Icc (θ - δ) (θ + δ), optVal P θ - ε ≤ optVal P θ' := by
  obtain ⟨hρ_pos, hni_all⟩ := (assumptionNonemptyInterior_iff P θ ρ).mp hni
  let Kε : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ P.X | ⟪P.c, x⟫_ℝ ≤ optVal P θ - ε}
  have hKε_eq : Kε = P.X ∩ (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪P.c, x⟫_ℝ) ⁻¹'
      Set.Iic (optVal P θ - ε) := by
    ext x; rfl
  have hKε_closed : IsClosed Kε := by
    rw [hKε_eq]
    exact hX.isClosed.inter (isClosed_Iic.preimage (innerSL ℝ P.c).continuous)
  have hKε_compact : IsCompact Kε :=
    hX.of_isClosed_subset hKε_closed fun _ hx ↦ hx.1
  by_cases hKε_ne : Kε.Nonempty
  · have hcont : ContinuousOn (gmmProb P) Kε :=
      (continuousOn_gmmProb_X P hpos hθ1 hz).mono fun _ hx ↦ hx.1
    obtain ⟨xM, hxM_mem, hxM_max⟩ := hKε_compact.exists_isMaxOn hKε_ne hcont
    have hM_lt : gmmProb P xM < θ := by
      by_contra hle
      have hge : θ ≤ gmmProb P xM := not_lt.mp hle
      have hxM_feas : xM ∈ feasibleSet P θ :=
        (mem_feasibleSet_iff P θ xM).mpr ⟨hxM_mem.1, hge⟩
      have hopt : optVal P θ ≤ ⟪P.c, xM⟫_ℝ := optVal_le_of_mem P hX.isBounded hxM_feas
      have hsub : ⟪P.c, xM⟫_ℝ ≤ optVal P θ - ε := hxM_mem.2
      linarith
    let δ : ℝ := min ρ ((θ - gmmProb P xM) / 2)
    have hδ_pos : 0 < δ := lt_min hρ_pos (by linarith)
    have hδ_le_ρ : δ ≤ ρ := min_le_left _ _
    have hδ_le_gap : δ ≤ (θ - gmmProb P xM) / 2 := min_le_right _ _
    refine ⟨δ, ⟨hδ_pos, hδ_le_ρ⟩, fun θ' hθ' ↦ ?_⟩
    have hθ'_ρ : θ' ∈ Set.Icc (θ - ρ) (θ + ρ) := ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩
    have hne' : (feasibleSet P θ').Nonempty := hni_all θ' hθ'_ρ
    rw [optVal_def P θ']
    refine le_csInf (hne'.image _) ?_
    rintro y ⟨x, hx_feas, rfl⟩
    have hx_mem := (mem_feasibleSet_iff P θ' x).mp hx_feas
    by_contra hlt
    have hx_le : ⟪P.c, x⟫_ℝ ≤ optVal P θ - ε := (not_le.mp hlt).le
    have hx_Kε : x ∈ Kε := ⟨hx_mem.1, hx_le⟩
    have hx_prob_le : gmmProb P x ≤ gmmProb P xM := hxM_max hx_Kε
    linarith [hθ'.1, hx_mem.2]
  · refine ⟨ρ, ⟨hρ_pos, le_rfl⟩, fun θ' hθ' ↦ ?_⟩
    have hne' : (feasibleSet P θ').Nonempty := hni_all θ' hθ'
    rw [optVal_def P θ']
    refine le_csInf (hne'.image _) ?_
    rintro y ⟨x, hx_feas, rfl⟩
    have hx_mem := (mem_feasibleSet_iff P θ' x).mp hx_feas
    by_contra hlt
    have hx_le : ⟪P.c, x⟫_ℝ ≤ optVal P θ - ε := (not_le.mp hlt).le
    exact hKε_ne ⟨x, hx_mem.1, hx_le⟩

/-! ### 3. Right-Upper-Semicontinuity via MFCQ and Continuity of `optVal` -/

/-- Right-upper-semicontinuity of `optVal P` at `θ`: for every `ε > 0`, there exists `δ ∈ (0, ρ]`
such that `optVal P θ' ≤ optVal P θ + ε` for all `θ' ∈ [θ, θ + δ]`. -/
theorem eventually_optVal_le_add_right {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq)
    (hX : IsCompact P.X) (hpos : AssumptionPosDef P) {θ ρ : ℝ}
    (hni : AssumptionNonemptyInterior P θ ρ) (hz : AssumptionZeroInfeasible P θ)
    (hlicq : AssumptionLICQ P D θ) (hθ1 : θ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioc 0 ρ, ∀ θ' ∈ Set.Icc θ (θ + δ), optVal P θ' ≤ optVal P θ + ε := by
  obtain ⟨hρ_pos, hni_all⟩ := (assumptionNonemptyInterior_iff P θ ρ).mp hni
  have hne : (feasibleSet P θ).Nonempty := hni_all θ ⟨by linarith, by linarith⟩
  obtain ⟨xStar, hx_feas, hx_min, hx_val⟩ :=
    exists_isMinOn_feasibleSet P hX hpos hz hθ1 hne
  have hx_mem := (mem_feasibleSet_iff P θ xStar).mp hx_feas
  rcases lt_or_eq_of_le hx_mem.2 with hlt | heq
  · let δ : ℝ := min ρ (gmmProb P xStar - θ)
    refine ⟨δ, ⟨lt_min hρ_pos (by linarith), min_le_left _ _⟩, fun θ' hθ' ↦ ?_⟩
    have hθ'_le : θ' ≤ gmmProb P xStar := by linarith [hθ'.2, min_le_right ρ (gmmProb P xStar - θ)]
    have hx'_feas : xStar ∈ feasibleSet P θ' :=
      (mem_feasibleSet_iff P θ' xStar).mpr ⟨hx_mem.1, hθ'_le⟩
    exact (optVal_le_of_mem P hX.isBounded hx'_feas).trans (by linarith [hx_val])
  · have hmfcq : (chanceNonlinearProgram P D θ).HasMFCQ xStar :=
      (hasMFCQ_and_kkt_at_optimal P D hpos hz hlicq hθ1 hx_feas hx_min).2
    obtain ⟨hXD, _⟩ := (assumptionLICQ_def P D θ).mp hlicq
    have hx_NP : (chanceNonlinearProgram P D θ).IsFeasible xStar :=
      (chanceNonlinearProgram_isFeasible_iff P D θ hXD xStar).mpr hx_feas
    obtain ⟨hEqIndep, d, hdEq, hdIneq⟩ :=
      (Optimization.NonlinearProgram.hasMFCQ_iff _ _).mp hmfcq
    have hact : Sum.inr () ∈ (chanceNonlinearProgram P D θ).activeSet xStar := by
      rw [Optimization.NonlinearProgram.mem_activeSet_iff, chanceNonlinearProgram_ineqCon_inr]
      exact sub_eq_zero.mpr heq.symm
    have hd_pos : 0 < fderiv ℝ (fun y ↦ gmmProb P y - θ) xStar d := by
      simpa [chanceNonlinearProgram_ineqCon_inr_def] using hdIneq (Sum.inr ()) hact
    have hEqStrict : ∀ i, HasStrictFDerivAt ((chanceNonlinearProgram P D θ).eqCon i)
        (fderiv ℝ ((chanceNonlinearProgram P D θ).eqCon i) xStar) xStar := fun i ↦
      (contDiffAt_chanceEqCon P D θ i xStar).hasStrictFDerivAt_fderiv one_ne_zero
    have hIneqDiff : ∀ j, DifferentiableAt ℝ ((chanceNonlinearProgram P D θ).ineqCon j) xStar :=
      fun j ↦ (contDiffAt_chanceIneqCon P D hpos hθ1 hz hx_mem.1 j).differentiableAt one_ne_zero
    obtain ⟨γ, hγ0, hγ_deriv, hγ_feas⟩ :=
      (chanceNonlinearProgram P D θ).exists_feasible_curve_strict_of_hasMFCQ
        hx_NP hEqStrict hIneqDiff hEqIndep hdEq hdIneq
    have hφ_diff : DifferentiableAt ℝ (fun y ↦ gmmProb P y - θ) xStar :=
      ((contDiffAt_gmmProb_of_mem_X P hpos hθ1 hz hx_mem.1).differentiableAt one_ne_zero).sub
        (differentiableAt_const θ)
    have hφ_deriv : HasDerivAt (fun t ↦ gmmProb P (γ t) - θ)
        (fderiv ℝ (fun y ↦ gmmProb P y - θ) xStar d) 0 := by
      have hfd : HasFDerivAt (fun y ↦ gmmProb P y - θ)
          (fderiv ℝ (fun y ↦ gmmProb P y - θ) xStar) (γ 0) := by
        rw [hγ0]
        exact hφ_diff.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hγ_deriv
    have hslope : Tendsto (fun t : ℝ ↦ (gmmProb P (γ t) - θ) / t) (𝓝[>] (0 : ℝ))
        (𝓝 (fderiv ℝ (fun y ↦ gmmProb P y - θ) xStar d)) := by
      refine ((hasDerivAt_iff_tendsto_slope.mp hφ_deriv).mono_left
        (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))).congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t _
      simp [slope_def_field, hγ0, heq]
    have hev_prob : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), θ < gmmProb P (γ t) := by
      filter_upwards [hslope.eventually (Ioi_mem_nhds hd_pos),
        self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht0
      have hmul : 0 < ((gmmProb P (γ t) - θ) / t) * t := mul_pos ht ht0
      rw [div_mul_cancel₀ _ ht0.ne'] at hmul
      linarith
    have hobj_cont : ContinuousAt (fun t ↦ ⟪P.c, γ t⟫_ℝ) 0 :=
      (innerSL ℝ P.c).continuous.continuousAt.comp hγ_deriv.continuousAt
    have hev_obj : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), |⟪P.c, γ t⟫_ℝ - ⟪P.c, xStar⟫_ℝ| < ε := by
      refine nhdsWithin_le_nhds ?_
      have htend : Tendsto (fun t ↦ ⟪P.c, γ t⟫_ℝ) (𝓝 (0 : ℝ)) (𝓝 ⟪P.c, xStar⟫_ℝ) := by
        simpa [hγ0] using hobj_cont.tendsto
      have hball : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ⟪P.c, γ t⟫_ℝ ∈ Metric.ball ⟪P.c, xStar⟫_ℝ ε :=
        htend.eventually (Metric.ball_mem_nhds _ hε)
      filter_upwards [hball] with t ht
      simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hev_feas : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), γ t ∈ (chanceNonlinearProgram P D θ).feasibleSet :=
      hγ_feas.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    obtain ⟨t₀, ht₀_feas, ht₀_obj, ht₀_prob⟩ :=
      (hev_feas.and (hev_obj.and hev_prob)).exists
    have ht₀_X : γ t₀ ∈ P.X := by
      rw [chanceNonlinearProgram_feasibleSet_eq P D θ hXD, mem_feasibleSet_iff] at ht₀_feas
      exact ht₀_feas.1
    let δ : ℝ := min ρ (gmmProb P (γ t₀) - θ)
    refine ⟨δ, ⟨lt_min hρ_pos (by linarith), min_le_left _ _⟩, fun θ' hθ' ↦ ?_⟩
    have hθ'_le : θ' ≤ gmmProb P (γ t₀) := by
      linarith [hθ'.2, min_le_right ρ (gmmProb P (γ t₀) - θ)]
    have hx₀_feas : γ t₀ ∈ feasibleSet P θ' :=
      (mem_feasibleSet_iff P θ' (γ t₀)).mpr ⟨ht₀_X, hθ'_le⟩
    have hopt_le : optVal P θ' ≤ ⟪P.c, γ t₀⟫_ℝ := optVal_le_of_mem P hX.isBounded hx₀_feas
    have hobj_lt : ⟪P.c, γ t₀⟫_ℝ < optVal P θ + ε := by
      linarith [(abs_lt.mp ht₀_obj).2, hx_val]
    exact hopt_le.trans hobj_lt.le

/-- Quantitative `ε-δ` continuity bound for `optVal P` at `θ`: for every `ε > 0`, there exists
`δ ∈ (0, ρ]` such that `|optVal P θ' - optVal P θ| ≤ ε` for all `θ' ∈ [θ - δ, θ + δ]`. -/
theorem optVal_abs_sub_le_of_mem_Icc {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq)
    (hX : IsCompact P.X) (hpos : AssumptionPosDef P) {θ ρ : ℝ}
    (hni : AssumptionNonemptyInterior P θ ρ) (hz : AssumptionZeroInfeasible P θ)
    (hlicq : AssumptionLICQ P D θ) (hθ1 : θ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioc 0 ρ, ∀ θ' ∈ Set.Icc (θ - δ) (θ + δ), |optVal P θ' - optVal P θ| ≤ ε := by
  obtain ⟨hρ_pos, hni_all⟩ := (assumptionNonemptyInterior_iff P θ ρ).mp hni
  have hne : (feasibleSet P θ).Nonempty := hni_all θ ⟨by linarith, by linarith⟩
  obtain ⟨δ₁, hδ₁_mem, hge⟩ := eventually_optVal_ge_sub P hX hpos hni hz hθ1 hε
  obtain ⟨δ₂, hδ₂_mem, hle⟩ := eventually_optVal_le_add_right P D hX hpos hni hz hlicq hθ1 hε
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_mem.1 hδ₂_mem.1
  have hδ_le_ρ : δ ≤ ρ := (min_le_left δ₁ δ₂).trans hδ₁_mem.2
  refine ⟨δ, ⟨hδ_pos, hδ_le_ρ⟩, fun θ' hθ' ↦ ?_⟩
  have hθ'₁ : θ' ∈ Set.Icc (θ - δ₁) (θ + δ₁) :=
    ⟨by linarith [hθ'.1, min_le_left δ₁ δ₂], by linarith [hθ'.2, min_le_left δ₁ δ₂]⟩
  have hlower : optVal P θ - ε ≤ optVal P θ' := hge θ' hθ'₁
  have hupper : optVal P θ' ≤ optVal P θ + ε := by
    rcases le_total θ' θ with hle_θ | hge_θ
    · exact (optVal_monotone P hX.isBounded hle_θ hne).trans (by linarith)
    · have hθ'₂ : θ' ∈ Set.Icc θ (θ + δ₂) :=
        ⟨hge_θ, by linarith [hθ'.2, min_le_right δ₁ δ₂]⟩
      exact hle θ' hθ'₂
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Lemma 4**: under `IsCompact P.X`, `AssumptionPosDef P`,
`AssumptionNonemptyInterior P θ ρ`, `AssumptionZeroInfeasible P θ`, `AssumptionLICQ P D θ`,
and `θ ≤ 1`, the optimal value function `optVal P` is continuous at `θ`. -/
theorem continuousAt_optVal {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq)
    (hX : IsCompact P.X) (hpos : AssumptionPosDef P) {θ ρ : ℝ}
    (hni : AssumptionNonemptyInterior P θ ρ) (hz : AssumptionZeroInfeasible P θ)
    (hlicq : AssumptionLICQ P D θ) (hθ1 : θ ≤ 1) :
    ContinuousAt (optVal P) θ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ_mem, hbound⟩ :=
    optVal_abs_sub_le_of_mem_Icc P D hX hpos hni hz hlicq hθ1 (half_pos hε)
  refine ⟨δ, hδ_mem.1, fun {θ'} hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hθ'_mem : θ' ∈ Set.Icc (θ - δ) (θ + δ) := by
    have h := abs_lt.mp hdist
    exact ⟨by linarith, by linarith⟩
  exact (hbound θ' hθ'_mem).trans_lt (half_lt_self hε)

end Papers.arxiv_2511_16960

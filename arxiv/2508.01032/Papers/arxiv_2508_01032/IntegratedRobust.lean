module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Hosseini, Borzou Rostami, Mojtaba
   Araghi, "Service Time Window Design in Last-Mile Delivery", arXiv:2508.01032,
   https://arxiv.org/abs/2508.01032. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01032.RobustAmbiguity
public import PaperLib.Optimization.Conic.SecondOrderCone

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Integrated DRO Routing & Window Design, Conic SOCP, and Outer Approximation

Formalizes Section 4.2 ("OM under the Partially Known Distribution", `Integrated.tex:143-223`)
and Appendix D (`AppendixF.tex`) of "Service Time Window Design in Last-Mile Delivery"
(`arXiv:2508.01032`):

1. **Integrated DRO model `OM` and repaired deterministic `RM`** (`IsOMDROFeasible`, `omDROObj`,
   `IsRMFeasible`, `rmExactObj`, `rmPaperObj`, `omDRO_equiv_rmExact`,
   `omDRO_equiv_rmPaper_of_zero_alpha1_unit_weights`): proves the exact equivalence between the
   integrated DRO model over `MomentAmbiguitySet` and the deterministic conic model, recovering the
   paper's `RM` at $\alpha_1 = 0$ and unit penalties $a_\ell^k = a_u^k = 1$.
2. **Conic `RM'` and SOCP relaxation** (`sqrtLinearMap`, `mem_secondOrderCone_robustCov_iff`,
   `budget_iff_mem_secondOrderCone`, `IsRMPrimeFeasible`, `rm_equiv_rmPrime`, `IsRMSOCPFeasible`,
   `convex_rmSOCPFeasible`): represents both the `RM'` conic constraints and the `RM` budget via
   `ProperCone.secondOrderCone` and proves convexity of the binary-relaxed SOCP.
3. **Outer approximation `MP(RM)`** (`robStdDev`, `convexOn_robStdDev`, `robStdDevGrad`,
   `hasGradientAt_robStdDev`, `robStdDev_subgrad_cut`, `IsMPRMFeasible`, `rm_equiv_mprm`,
   `mprm_oaCut_valid`, `IsMPRMSingleCutFeasible`, `rm_equiv_mprmSingleCut`, `rm_budgetCut_valid`).
4. **Non-vacuity witness** (`integratedRobust_witness_fin3`): complete digraph on `Fin 3` with
   strictly positive-definite correlated covariance matrix, SOCP cone verification, `HasGradientAt`,
   and infeasible-budget check. All results are proved under standard Lean axioms.
-/

public section

open Finset MeasureTheory InnerProductSpace
open scoped Matrix

namespace Papers.arxiv_2508_01032

/-! ### Section 1: Integrated DRO `OM` and Deterministic `RM` (Repaired Proposition 6) -/

section IntegratedDROAndRM

/-- Repaired robust wing-cost multiplier `√(aW(aL - aW)) + √(aW(aU - aW))`. -/
@[expose] noncomputable def rmExactCoeff (w : TimeWindowWeights) : ℝ :=
  √(w.aW * (w.aL - w.aW)) + √(w.aW * (w.aU - w.aW))

/-- Definitional unfolding of `rmExactCoeff`. -/
lemma rmExactCoeff_def (w : TimeWindowWeights) :
    rmExactCoeff w = √(w.aW * (w.aL - w.aW)) + √(w.aW * (w.aU - w.aW)) := rfl

/-- Nonnegativity of `rmExactCoeff`. -/
theorem rmExactCoeff_nonneg (w : TimeWindowWeights) : 0 ≤ rmExactCoeff w := by
  rw [rmExactCoeff_def w]
  exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- At `aL = aU = 1` and `aW < 1`, `rmExactCoeff w` equals `paperGamma w.aW w.aL +
paperGamma w.aW w.aU`. -/
theorem rmExactCoeff_eq_paperGamma_of_unit {w : TimeWindowWeights} (hW : w.aW < 1)
    (hL : w.aL = 1) (hU : w.aU = 1) :
    rmExactCoeff w = paperGamma w.aW w.aL + paperGamma w.aW w.aU := by
  rw [rmExactCoeff_def, hL, hU, paperGamma_one w.aW_pos hW]

section Models
variable {V : Type*} [Fintype V] [DecidableEq V]
  (D : Digraph V) [DecidableRel D.Adj] (depot : V)

/-- Feasibility for the integrated DRO model `OM` (`eq:om`) over `MomentAmbiguitySet`. -/
@[expose] def IsOMDROFeasible (μHat : EuclideanSpace ℝ (NetworkArc D)) (CHat : Matrix (NetworkArc D)
    (NetworkArc D) ℝ) (α₁ α₂ TB : ℝ) (x : NetworkArc D → ℝ)
    (y : Customer depot → NetworkArc D → ℝ) (l u : Customer depot → ℝ) : Prop :=
  IsRouteFlow D depot x y ∧ (∀ k, IsWindowFeasible (l k) (u k)) ∧
    sSup ((fun P ↦ ∫ t, arrivalTime x t ∂P) '' MomentAmbiguitySet μHat CHat α₁ α₂) ≤ TB

/-- Definitional unfolding of `IsOMDROFeasible`. -/
lemma isOMDROFeasible_def (μHat : EuclideanSpace ℝ (NetworkArc D))
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (α₁ α₂ TB : ℝ)
    (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ) (l u : Customer depot → ℝ) :
    IsOMDROFeasible D depot μHat CHat α₁ α₂ TB x y l u =
      (IsRouteFlow D depot x y ∧ (∀ k, IsWindowFeasible (l k) (u k)) ∧
        sSup ((fun P ↦ ∫ t, arrivalTime x t ∂P) '' MomentAmbiguitySet μHat CHat α₁ α₂) ≤ TB) :=
  rfl

/-- Equivalent deterministic budget characterization for `IsOMDROFeasible`. -/
theorem isOMDROFeasible_iff {μHat : EuclideanSpace ℝ (NetworkArc D)}
    {CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ} (hCHat : CHat.PosDef) {α₁ α₂ TB : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) {x : NetworkArc D → ℝ}
    {y : Customer depot → NetworkArc D → ℝ} {l u : Customer depot → ℝ} :
    IsOMDROFeasible D depot μHat CHat α₁ α₂ TB x y l u ↔
      IsRouteFlow D depot x y ∧ (∀ k, IsWindowFeasible (l k) (u k)) ∧
        x ⬝ᵥ μHat.ofLp + √(α₁ * arrivalVar CHat x) ≤ TB := by
  rw [isOMDROFeasible_def, sSup_tourTime_momentAmbiguitySet μHat hCHat hα₁ hα₂ x]

/-- Objective of the integrated DRO model `OM` (`eq:om_obj`) over `MomentAmbiguitySet`. -/
@[expose] noncomputable def omDROObj (w : Customer depot → TimeWindowWeights)
    (μHat : EuclideanSpace ℝ (NetworkArc D)) (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ)
    (α₁ α₂ : ℝ) (y : Customer depot → NetworkArc D → ℝ) (l u : Customer depot → ℝ) : ℝ :=
  ∑ k : Customer depot, windowCost (w k).aW (w k).aL (w k).aU
    (fun l' ↦ sSup ((fun P ↦ ∫ t, earliness (arrivalTime (y k) t) l' ∂P) ''
      MomentAmbiguitySet μHat CHat α₁ α₂))
    (fun u' ↦ sSup ((fun P ↦ ∫ t, tardiness (arrivalTime (y k) t) u' ∂P) ''
      MomentAmbiguitySet μHat CHat α₁ α₂)) (l k) (u k)

/-- Definitional unfolding of `omDROObj`. -/
lemma omDROObj_def (w : Customer depot → TimeWindowWeights)
    (μHat : EuclideanSpace ℝ (NetworkArc D)) (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ)
    (α₁ α₂ : ℝ) (y : Customer depot → NetworkArc D → ℝ) (l u : Customer depot → ℝ) :
    omDROObj D depot w μHat CHat α₁ α₂ y l u =
      ∑ k : Customer depot, windowCost (w k).aW (w k).aL (w k).aU
        (fun l' ↦ sSup ((fun P ↦ ∫ t, earliness (arrivalTime (y k) t) l' ∂P) ''
          MomentAmbiguitySet μHat CHat α₁ α₂))
        (fun u' ↦ sSup ((fun P ↦ ∫ t, tardiness (arrivalTime (y k) t) u' ∂P) ''
          MomentAmbiguitySet μHat CHat α₁ α₂)) (l k) (u k) := rfl

/-- Closed-form sum representation of `omDROObj` in terms of `droAmbiguityCost`. -/
theorem omDROObj_eq_sum_droAmbiguityCost (w : Customer depot → TimeWindowWeights)
    (μHat : EuclideanSpace ℝ (NetworkArc D)) {CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ}
    (hCHat : CHat.PosDef) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (y : Customer depot → NetworkArc D → ℝ) (l u : Customer depot → ℝ) :
    omDROObj D depot w μHat CHat α₁ α₂ y l u =
      ∑ k : Customer depot, droAmbiguityCost (w k) μHat CHat α₁ α₂ (y k) (l k) (u k) := by
  rw [omDROObj_def]
  exact sum_congr rfl fun k _ ↦
    (droAmbiguityCost_eq_sSup (w k) μHat hCHat hα₁ hα₂ (y k) (l k) (u k)).symm

/-- Optimality for the integrated DRO model `OM`. -/
@[expose] def IsOMDROOptimal (w : Customer depot → TimeWindowWeights)
    (μHat : EuclideanSpace ℝ (NetworkArc D)) (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ)
    (α₁ α₂ TB : ℝ) (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ)
    (l u : Customer depot → ℝ) : Prop :=
  IsOMDROFeasible D depot μHat CHat α₁ α₂ TB x y l u ∧
    ∀ x' y' l' u', IsOMDROFeasible D depot μHat CHat α₁ α₂ TB x' y' l' u' →
      omDROObj D depot w μHat CHat α₁ α₂ y l u ≤
        omDROObj D depot w μHat CHat α₁ α₂ y' l' u'

/-- Definitional unfolding of `IsOMDROOptimal`. -/
lemma isOMDROOptimal_def (w : Customer depot → TimeWindowWeights)
    (μHat : EuclideanSpace ℝ (NetworkArc D)) (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ)
    (α₁ α₂ TB : ℝ) (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ)
    (l u : Customer depot → ℝ) :
    IsOMDROOptimal D depot w μHat CHat α₁ α₂ TB x y l u =
      (IsOMDROFeasible D depot μHat CHat α₁ α₂ TB x y l u ∧
        ∀ x' y' l' u', IsOMDROFeasible D depot μHat CHat α₁ α₂ TB x' y' l' u' →
          omDROObj D depot w μHat CHat α₁ α₂ y l u ≤
            omDROObj D depot w μHat CHat α₁ α₂ y' l' u') := rfl

/-- Deterministic route feasibility for `RM` / `RM'` / `MP(RM)` (`eq:RM2_budget`). -/
@[expose] def IsRMFeasible (μHat : EuclideanSpace ℝ (NetworkArc D))
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (α₁ TB : ℝ)
    (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ) : Prop :=
  IsRouteFlow D depot x y ∧ x ⬝ᵥ μHat.ofLp + √(α₁ * arrivalVar CHat x) ≤ TB

/-- Definitional unfolding of `IsRMFeasible`. -/
lemma isRMFeasible_def (μHat : EuclideanSpace ℝ (NetworkArc D))
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (α₁ TB : ℝ)
    (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ) :
    IsRMFeasible D depot μHat CHat α₁ TB x y =
      (IsRouteFlow D depot x y ∧ x ⬝ᵥ μHat.ofLp + √(α₁ * arrivalVar CHat x) ≤ TB) := rfl

/-- Repaired deterministic objective for `RM` over `MomentAmbiguitySet`. -/
@[expose] noncomputable def rmExactObj (w : Customer depot → TimeWindowWeights)
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (α₁ α₂ : ℝ)
    (y : Customer depot → NetworkArc D → ℝ) : ℝ :=
  ∑ k : Customer depot, (2 * (w k).aW * √(α₁ * arrivalVar CHat (y k)) +
    rmExactCoeff (w k) * √(arrivalVar (robustCov CHat α₂) (y k)))

/-- Definitional unfolding of `rmExactObj`. -/
lemma rmExactObj_def (w : Customer depot → TimeWindowWeights)
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (α₁ α₂ : ℝ)
    (y : Customer depot → NetworkArc D → ℝ) :
    rmExactObj D depot w CHat α₁ α₂ y =
      ∑ k : Customer depot, (2 * (w k).aW * √(α₁ * arrivalVar CHat (y k)) +
        rmExactCoeff (w k) * √(arrivalVar (robustCov CHat α₂) (y k))) := rfl

/-- Nonnegativity of `rmExactObj`. -/
theorem rmExactObj_nonneg (w : Customer depot → TimeWindowWeights)
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (α₁ α₂ : ℝ)
    (y : Customer depot → NetworkArc D → ℝ) :
    0 ≤ rmExactObj D depot w CHat α₁ α₂ y :=
  sum_nonneg fun k _ ↦ add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (w k).aW_nonneg) (Real.sqrt_nonneg _))
    (mul_nonneg (rmExactCoeff_nonneg (w k)) (Real.sqrt_nonneg _))

/-- Paper `RM` objective (`eq:RM2_obj`) using `paperGamma`. -/
@[expose] noncomputable def rmPaperObj (w : Customer depot → TimeWindowWeights)
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (α₂ : ℝ)
    (y : Customer depot → NetworkArc D → ℝ) : ℝ :=
  ∑ k : Customer depot,
    (paperGamma (w k).aW (w k).aL + paperGamma (w k).aW (w k).aU) *
      √(arrivalVar (robustCov CHat α₂) (y k))

/-- Definitional unfolding of `rmPaperObj`. -/
lemma rmPaperObj_def (w : Customer depot → TimeWindowWeights)
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (α₂ : ℝ)
    (y : Customer depot → NetworkArc D → ℝ) :
    rmPaperObj D depot w CHat α₂ y = ∑ k : Customer depot,
      (paperGamma (w k).aW (w k).aL + paperGamma (w k).aW (w k).aU) *
        √(arrivalVar (robustCov CHat α₂) (y k)) := rfl

/-- Specialization `rmExactObj = rmPaperObj` when `α₁ = 0` and `aL = aU = 1`. -/
theorem rmExactObj_eq_rmPaperObj_of_zero_alpha1_unit_weights
    {w : Customer depot → TimeWindowWeights} (hW : ∀ k, (w k).aW < 1)
    (hL : ∀ k, (w k).aL = 1) (hU : ∀ k, (w k).aU = 1)
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) {α₁ : ℝ} (hα₁ : α₁ = 0) (α₂ : ℝ)
    (y : Customer depot → NetworkArc D → ℝ) :
    rmExactObj D depot w CHat α₁ α₂ y = rmPaperObj D depot w CHat α₂ y := by
  rw [rmExactObj_def, rmPaperObj_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [hα₁, zero_mul, Real.sqrt_zero, mul_zero, zero_add,
    rmExactCoeff_eq_paperGamma_of_unit (hW k) (hL k) (hU k)]

/-- Optimality for the repaired deterministic model `RM`. -/
@[expose] def IsRMOptimal (w : Customer depot → TimeWindowWeights)
    (μHat : EuclideanSpace ℝ (NetworkArc D)) (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ)
    (α₁ α₂ TB : ℝ) (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ) : Prop :=
  IsRMFeasible D depot μHat CHat α₁ TB x y ∧
    ∀ x' y', IsRMFeasible D depot μHat CHat α₁ TB x' y' →
      rmExactObj D depot w CHat α₁ α₂ y ≤ rmExactObj D depot w CHat α₁ α₂ y'

/-- Definitional unfolding of `IsRMOptimal`. -/
lemma isRMOptimal_def (w : Customer depot → TimeWindowWeights)
    (μHat : EuclideanSpace ℝ (NetworkArc D)) (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ)
    (α₁ α₂ TB : ℝ) (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ) :
    IsRMOptimal D depot w μHat CHat α₁ α₂ TB x y =
      (IsRMFeasible D depot μHat CHat α₁ TB x y ∧
        ∀ x' y', IsRMFeasible D depot μHat CHat α₁ TB x' y' →
          rmExactObj D depot w CHat α₁ α₂ y ≤ rmExactObj D depot w CHat α₁ α₂ y') := rfl

/-- Optimality for the paper's `RM` objective (`eq:RM2`). -/
@[expose] def IsRMPaperOptimal (w : Customer depot → TimeWindowWeights)
    (μHat : EuclideanSpace ℝ (NetworkArc D)) (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ)
    (α₁ α₂ TB : ℝ) (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ) : Prop :=
  IsRMFeasible D depot μHat CHat α₁ TB x y ∧
    ∀ x' y', IsRMFeasible D depot μHat CHat α₁ TB x' y' →
      rmPaperObj D depot w CHat α₂ y ≤ rmPaperObj D depot w CHat α₂ y'

/-- Definitional unfolding of `IsRMPaperOptimal`. -/
lemma isRMPaperOptimal_def (w : Customer depot → TimeWindowWeights)
    (μHat : EuclideanSpace ℝ (NetworkArc D)) (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ)
    (α₁ α₂ TB : ℝ) (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ) :
    IsRMPaperOptimal D depot w μHat CHat α₁ α₂ TB x y =
      (IsRMFeasible D depot μHat CHat α₁ TB x y ∧
        ∀ x' y', IsRMFeasible D depot μHat CHat α₁ TB x' y' →
          rmPaperObj D depot w CHat α₂ y ≤ rmPaperObj D depot w CHat α₂ y') := rfl

/-- Unconditional lower bound `rmExactObj ≤ omDROObj` for all `(l, u)`. -/
theorem rmExactObj_le_omDROObj {w : Customer depot → TimeWindowWeights}
    (hw : ∀ k, (w k).ratioSum ≤ 1) (μHat : EuclideanSpace ℝ (NetworkArc D))
    {CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ} (hCHat : CHat.PosDef) {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (y : Customer depot → NetworkArc D → ℝ)
    (l u : Customer depot → ℝ) :
    rmExactObj D depot w CHat α₁ α₂ y ≤ omDROObj D depot w μHat CHat α₁ α₂ y l u := by
  rw [rmExactObj_def, omDROObj_eq_sum_droAmbiguityCost D depot w μHat hCHat hα₁ hα₂]
  refine sum_le_sum fun k _ ↦ ?_
  have hmin := isMin_droAmbiguityCost_droAmbiguityOpt (α₁ := α₁)
    (ratioSum_le_one_imp_lt_left (hw k)) (ratioSum_le_one_imp_lt_right (hw k))
    μHat hCHat.posSemidef hα₂ (y k) (l k) (u k)
  rw [droAmbiguityCost_droAmbiguityOpt_eq (ratioSum_le_one_imp_lt_left (hw k))
    (ratioSum_le_one_imp_lt_right (hw k)) μHat hCHat.posSemidef hα₂ (y k),
    ← rmExactCoeff_def] at hmin
  exact hmin

/-- Attainment of `rmExactObj` by `(droAmbiguityOptLower, droAmbiguityOptUpper)`. -/
theorem omDROObj_droAmbiguityOpt_eq_rmExactObj {w : Customer depot → TimeWindowWeights}
    (hw : ∀ k, (w k).ratioSum ≤ 1) (μHat : EuclideanSpace ℝ (NetworkArc D))
    {CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ} (hCHat : CHat.PosDef) {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (y : Customer depot → NetworkArc D → ℝ) :
    omDROObj D depot w μHat CHat α₁ α₂ y
        (fun k ↦ droAmbiguityOptLower (w k) μHat CHat α₁ α₂ (y k))
        (fun k ↦ droAmbiguityOptUpper (w k) μHat CHat α₁ α₂ (y k)) =
      rmExactObj D depot w CHat α₁ α₂ y := by
  rw [omDROObj_eq_sum_droAmbiguityCost D depot w μHat hCHat hα₁ hα₂, rmExactObj_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [droAmbiguityCost_droAmbiguityOpt_eq (ratioSum_le_one_imp_lt_left (hw k))
    (ratioSum_le_one_imp_lt_right (hw k)) μHat hCHat.posSemidef hα₂ (y k),
    ← rmExactCoeff_def]

/-- Nonnegativity of `omDROObj` on any `IsOMDROFeasible` tuple. -/
theorem omDROObj_nonneg {w : Customer depot → TimeWindowWeights}
    (μHat : EuclideanSpace ℝ (NetworkArc D)) {CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ}
    (hCHat : CHat.PosDef) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    {y : Customer depot → NetworkArc D → ℝ} {l u : Customer depot → ℝ}
    (hlu : ∀ k, IsWindowFeasible (l k) (u k)) :
    0 ≤ omDROObj D depot w μHat CHat α₁ α₂ y l u := by
  rw [omDROObj_def]
  refine sum_nonneg fun k _ ↦ ?_
  rw [windowCost_apply]
  obtain ⟨P₀, hP₀⟩ := nonempty_fixedMomentFamily_of_posSemidef μHat hCHat.posSemidef
  have hP₀D : P₀ ∈ MomentAmbiguitySet μHat CHat α₁ α₂ :=
    fixedMomentFamily_subset_momentAmbiguitySet (by simpa using hα₁) (by simpa using hα₂) hP₀
  have hE : 0 ≤ sSup ((fun P ↦ ∫ t, earliness (arrivalTime (y k) t) (l k) ∂P) ''
      MomentAmbiguitySet μHat CHat α₁ α₂) := by
    rw [sSup_stochEarliness_momentAmbiguitySet μHat hCHat hα₁ hα₂]
    exact scarfBound_nonneg _ (arrivalVar_nonneg (posSemidef_robustCov hCHat.posSemidef hα₂) _)
  have hT : 0 ≤ sSup ((fun P ↦ ∫ t, tardiness (arrivalTime (y k) t) (u k) ∂P) ''
      MomentAmbiguitySet μHat CHat α₁ α₂) := by
    rw [sSup_stochTardiness_momentAmbiguitySet μHat hCHat hα₁ hα₂]
    exact scarfBound_nonneg _ (arrivalVar_nonneg (posSemidef_robustCov hCHat.posSemidef hα₂) _)
  exact add_nonneg (add_nonneg (mul_nonneg (w k).aW_nonneg (sub_nonneg.mpr (hlu k).le))
    (mul_nonneg (w k).aL_nonneg hE)) (mul_nonneg (w k).aU_nonneg hT)

/-- Equivalence of optimal values between `OM` under DRO and repaired `RM` (`theorem:Robust2-2`)
when optimal lower bounds on feasible routes are nonnegative. -/
theorem omDRO_equiv_rmExact {w : Customer depot → TimeWindowWeights} (hw : ∀ k, (w k).ratioSum ≤ 1)
    {μHat : EuclideanSpace ℝ (NetworkArc D)} {CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ}
    (hCHat : CHat.PosDef) {α₁ α₂ TB : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hnonneg : ∀ x y, IsRMFeasible D depot μHat CHat α₁ TB x y →
      ∀ k, 0 ≤ droAmbiguityOptLower (w k) μHat CHat α₁ α₂ (y k)) :
    sInf {z | ∃ x y l u, IsOMDROFeasible D depot μHat CHat α₁ α₂ TB x y l u ∧
        z = omDROObj D depot w μHat CHat α₁ α₂ y l u} =
      sInf {z | ∃ x y, IsRMFeasible D depot μHat CHat α₁ TB x y ∧
        z = rmExactObj D depot w CHat α₁ α₂ y} := by
  let S₁ := {z | ∃ x y l u, IsOMDROFeasible D depot μHat CHat α₁ α₂ TB x y l u ∧
    z = omDROObj D depot w μHat CHat α₁ α₂ y l u}
  let S₂ := {z | ∃ x y, IsRMFeasible D depot μHat CHat α₁ TB x y ∧
    z = rmExactObj D depot w CHat α₁ α₂ y}
  have hbdd₁ : BddBelow S₁ := ⟨0, by
    rintro _ ⟨_, _, l, u, hf, rfl⟩
    exact omDROObj_nonneg D depot μHat hCHat hα₁ hα₂ hf.2.1⟩
  have hbdd₂ : BddBelow S₂ := ⟨0, by
    rintro _ ⟨_, _, _, rfl⟩; exact rmExactObj_nonneg D depot w CHat α₁ α₂ _⟩
  by_cases hne₂ : S₂.Nonempty
  · have hne₁ : S₁.Nonempty := by
      obtain ⟨_, x, y, hf, rfl⟩ := hne₂
      let l : Customer depot → ℝ := fun k ↦ droAmbiguityOptLower (w k) μHat CHat α₁ α₂ (y k)
      let u : Customer depot → ℝ := fun k ↦ droAmbiguityOptUpper (w k) μHat CHat α₁ α₂ (y k)
      have hfeas : IsOMDROFeasible D depot μHat CHat α₁ α₂ TB x y l u :=
        (isOMDROFeasible_iff D depot hCHat hα₁ hα₂).mpr ⟨hf.1, fun k ↦
          (isMin_droAmbiguityCost_droAmbiguityOpt_feasible (hw k) μHat hCHat.posSemidef hα₂
            (y k) (hnonneg x y hf k)).1, hf.2⟩
      exact ⟨_, x, y, l, u, hfeas, rfl⟩
    refine le_antisymm (le_csInf hne₂ ?_) (le_csInf hne₁ ?_)
    · rintro _ ⟨x, y, hf, rfl⟩
      let l : Customer depot → ℝ := fun k ↦ droAmbiguityOptLower (w k) μHat CHat α₁ α₂ (y k)
      let u : Customer depot → ℝ := fun k ↦ droAmbiguityOptUpper (w k) μHat CHat α₁ α₂ (y k)
      have hfeas : IsOMDROFeasible D depot μHat CHat α₁ α₂ TB x y l u :=
        (isOMDROFeasible_iff D depot hCHat hα₁ hα₂).mpr ⟨hf.1, fun k ↦
          (isMin_droAmbiguityCost_droAmbiguityOpt_feasible (hw k) μHat hCHat.posSemidef hα₂
            (y k) (hnonneg x y hf k)).1, hf.2⟩
      rw [← omDROObj_droAmbiguityOpt_eq_rmExactObj D depot hw μHat hCHat hα₁ hα₂ y]
      exact csInf_le hbdd₁ ⟨x, y, l, u, hfeas, rfl⟩
    · rintro _ ⟨x, y, l, u, hf, rfl⟩
      have hfRM : IsRMFeasible D depot μHat CHat α₁ TB x y :=
        let h := (isOMDROFeasible_iff D depot hCHat hα₁ hα₂).mp hf; ⟨h.1, h.2.2⟩
      exact (csInf_le hbdd₂ ⟨x, y, hfRM, rfl⟩).trans
        (rmExactObj_le_omDROObj D depot hw μHat hCHat hα₁ hα₂ y l u)
  · have hne₁ : ¬ S₁.Nonempty := by
      rintro ⟨_, x, y, l, u, hf, rfl⟩
      have h := (isOMDROFeasible_iff D depot hCHat hα₁ hα₂).mp hf
      exact hne₂ ⟨_, x, y, ⟨h.1, h.2.2⟩, rfl⟩
    change sInf S₁ = sInf S₂
    rw [Set.not_nonempty_iff_eq_empty.mp hne₁, Set.not_nonempty_iff_eq_empty.mp hne₂]

/-- Equivalence between `OM` and the paper's `RM` (`eq:RM2`) at `α₁ = 0` and `aL = aU = 1`. -/
theorem omDRO_equiv_rmPaper_of_zero_alpha1_unit_weights
    {w : Customer depot → TimeWindowWeights} (hW : ∀ k, (w k).aW < 1 / 2)
    (hL : ∀ k, (w k).aL = 1) (hU : ∀ k, (w k).aU = 1)
    {μHat : EuclideanSpace ℝ (NetworkArc D)} {CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ}
    (hCHat : CHat.PosDef) {α₁ α₂ TB : ℝ} (hα₁ : α₁ = 0) (hα₂ : 0 ≤ α₂)
    (hnonneg : ∀ x y, IsRMFeasible D depot μHat CHat α₁ TB x y →
      ∀ k, 0 ≤ droAmbiguityOptLower (w k) μHat CHat α₁ α₂ (y k)) :
    sInf {z | ∃ x y l u, IsOMDROFeasible D depot μHat CHat α₁ α₂ TB x y l u ∧
        z = omDROObj D depot w μHat CHat α₁ α₂ y l u} =
      sInf {z | ∃ x y, IsRMFeasible D depot μHat CHat α₁ TB x y ∧
        z = rmPaperObj D depot w CHat α₂ y} := by
  have hw : ∀ k, (w k).ratioSum ≤ 1 := fun k ↦ by
    rw [TimeWindowWeights.ratioSum_def, hL k, hU k]; linarith [hW k]
  rw [omDRO_equiv_rmExact D depot hw hCHat (hα₁ ▸ le_rfl) hα₂ hnonneg]
  congr 1; ext z
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨x, y, hf, rfl⟩ <;> refine ⟨x, y, hf, ?_⟩
  · exact rmExactObj_eq_rmPaperObj_of_zero_alpha1_unit_weights D depot
      (fun k ↦ (hW k).trans (by norm_num)) hL hU CHat hα₁ α₂ y
  · exact (rmExactObj_eq_rmPaperObj_of_zero_alpha1_unit_weights D depot
      (fun k ↦ (hW k).trans (by norm_num)) hL hU CHat hα₁ α₂ y).symm

/-- Every optimal `OM` solution projects to an optimal `RM` solution. -/
theorem isRMOptimal_of_isOMDROOptimal {w : Customer depot → TimeWindowWeights}
    (hw : ∀ k, (w k).ratioSum ≤ 1) {μHat : EuclideanSpace ℝ (NetworkArc D)}
    {CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ} (hCHat : CHat.PosDef) {α₁ α₂ TB : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hnonneg : ∀ x y, IsRMFeasible D depot μHat CHat α₁ TB x y →
      ∀ k, 0 ≤ droAmbiguityOptLower (w k) μHat CHat α₁ α₂ (y k))
    {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ}
    {l u : Customer depot → ℝ} (hopt : IsOMDROOptimal D depot w μHat CHat α₁ α₂ TB x y l u) :
    IsRMOptimal D depot w μHat CHat α₁ α₂ TB x y := by
  have hf := (isOMDROFeasible_iff D depot hCHat hα₁ hα₂).mp hopt.1
  refine ⟨⟨hf.1, hf.2.2⟩, fun x' y' hf' ↦ ?_⟩
  let l' : Customer depot → ℝ := fun k ↦ droAmbiguityOptLower (w k) μHat CHat α₁ α₂ (y' k)
  let u' : Customer depot → ℝ := fun k ↦ droAmbiguityOptUpper (w k) μHat CHat α₁ α₂ (y' k)
  have hfeas' : IsOMDROFeasible D depot μHat CHat α₁ α₂ TB x' y' l' u' :=
    (isOMDROFeasible_iff D depot hCHat hα₁ hα₂).mpr ⟨hf'.1, fun k ↦
      (isMin_droAmbiguityCost_droAmbiguityOpt_feasible (hw k) μHat hCHat.posSemidef hα₂
        (y' k) (hnonneg x' y' hf' k)).1, hf'.2⟩
  exact (rmExactObj_le_omDROObj D depot hw μHat hCHat hα₁ hα₂ y l u).trans
    ((hopt.2 x' y' l' u' hfeas').trans
      (omDROObj_droAmbiguityOpt_eq_rmExactObj D depot hw μHat hCHat hα₁ hα₂ y').le)

/-- Every optimal `RM` solution lifts via `(droAmbiguityOptLower, droAmbiguityOptUpper)` to an
optimal `OM` solution when `0 ≤ droAmbiguityOptLower`. -/
theorem isOMDROOptimal_of_isRMOptimal {w : Customer depot → TimeWindowWeights}
    (hw : ∀ k, (w k).ratioSum ≤ 1) {μHat : EuclideanSpace ℝ (NetworkArc D)}
    {CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ} (hCHat : CHat.PosDef) {α₁ α₂ TB : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ}
    (hopt : IsRMOptimal D depot w μHat CHat α₁ α₂ TB x y)
    (hnonneg : ∀ k, 0 ≤ droAmbiguityOptLower (w k) μHat CHat α₁ α₂ (y k)) :
    IsOMDROOptimal D depot w μHat CHat α₁ α₂ TB x y
      (fun k ↦ droAmbiguityOptLower (w k) μHat CHat α₁ α₂ (y k))
      (fun k ↦ droAmbiguityOptUpper (w k) μHat CHat α₁ α₂ (y k)) := by
  refine ⟨(isOMDROFeasible_iff D depot hCHat hα₁ hα₂).mpr ⟨hopt.1.1, fun k ↦
      (isMin_droAmbiguityCost_droAmbiguityOpt_feasible (hw k) μHat hCHat.posSemidef hα₂
        (y k) (hnonneg k)).1, hopt.1.2⟩, fun x' y' l' u' hf' ↦ ?_⟩
  have h := (isOMDROFeasible_iff D depot hCHat hα₁ hα₂).mp hf'
  rw [omDROObj_droAmbiguityOpt_eq_rmExactObj D depot hw μHat hCHat hα₁ hα₂ y]
  exact (hopt.2 x' y' ⟨h.1, h.2.2⟩).trans
    (rmExactObj_le_omDROObj D depot hw μHat hCHat hα₁ hα₂ y' l' u')

end Models
end IntegratedDROAndRM

/-! ### Section 2: Conic Reformulation `RM'` and SOCP Relaxation -/

section ConicSOCP

section SqrtFactor
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Spectral square-root linear map `y ↦ (√λ_k ⟨u_k, y⟩)_k` into `EuclideanSpace ℝ A`. -/
@[expose] noncomputable def sqrtLinearMap {M : Matrix A A ℝ} (hM : M.PosSemidef) :
    (A → ℝ) →ₗ[ℝ] EuclideanSpace ℝ A where
  toFun y := WithLp.toLp 2 fun k ↦
    √(hM.isHermitian.eigenvalues k) * ((hM.isHermitian.eigenvectorBasis k).ofLp ⬝ᵥ y)
  map_add' y₁ y₂ := by
    ext k; simp [dotProduct_add, mul_add]
  map_smul' c y := by
    ext k; simp [dotProduct_smul]; ring

/-- Squared Euclidean norm `‖sqrtLinearMap hM y‖^2` equals `arrivalVar M y`. -/
theorem norm_sq_sqrtLinearMap {M : Matrix A A ℝ} (hM : M.PosSemidef) (y : A → ℝ) :
    ‖sqrtLinearMap hM y‖ ^ 2 = arrivalVar M y := by
  let hH := hM.isHermitian
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ k : A, ‖(sqrtLinearMap hM y).ofLp k‖ ^ 2 =
      hH.eigenvalues k * ((hH.eigenvectorBasis k).ofLp ⬝ᵥ y) ^ 2 := fun k ↦ by
    change ‖√(hH.eigenvalues k) * ((hH.eigenvectorBasis k).ofLp ⬝ᵥ y)‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hM.eigenvalues_nonneg k)]
  simp_rw [hterm]
  have hspec := congrArg (fun N : Matrix A A ℝ ↦ y ⬝ᵥ (N *ᵥ y)) hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [arrivalVar_def, hspec]
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.star_apply, star_trivial, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
    Matrix.IsHermitian.eigenvectorUnitary_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    ↓reduceIte, sq, sum_mul, mul_sum]
  rw [sum_comm]; refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm]; refine sum_congr rfl fun k _ ↦ ?_
  exact sum_congr rfl fun b _ ↦ by ring

/-- Norm `‖sqrtLinearMap hM y‖` equals `√(arrivalVar M y)`. -/
theorem norm_sqrtLinearMap {M : Matrix A A ℝ} (hM : M.PosSemidef) (y : A → ℝ) :
    ‖sqrtLinearMap hM y‖ = √(arrivalVar M y) := by
  rw [← norm_sq_sqrtLinearMap hM y, Real.sqrt_sq (norm_nonneg _)]

/-- Second-order cone equivalence for `0 ≤ ϑ ∧ arrivalVar (robustCov CHat α₂) y ≤ ϑ^2`
(`eq:RM-S'_conic`). -/
theorem mem_secondOrderCone_robustCov_iff {CHat : Matrix A A ℝ} (hCHat : CHat.PosSemidef)
    {α₂ : ℝ} (hα₂ : 0 ≤ α₂) (y : A → ℝ) (ϑ : ℝ) :
    (0 ≤ ϑ ∧ arrivalVar (robustCov CHat α₂) y ≤ ϑ ^ 2) ↔
      WithLp.toLp 2 (ϑ, sqrtLinearMap (posSemidef_robustCov hCHat hα₂) y) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ A) := by
  rw [ProperCone.mem_secondOrderCone_iff, WithLp.toLp_snd, WithLp.toLp_fst,
    norm_sqrtLinearMap (posSemidef_robustCov hCHat hα₂) y]
  constructor
  · rintro ⟨hϑ, hle⟩; exact Real.sqrt_le_iff.mpr ⟨hϑ, hle⟩
  · intro hle
    refine ⟨(Real.sqrt_nonneg _).trans hle, ?_⟩
    have hsq := sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hle) |>.mpr hle
    rwa [Real.sq_sqrt (arrivalVar_nonneg (posSemidef_robustCov hCHat hα₂) y)] at hsq

/-- Second-order cone equivalence for the robust time budget constraint (`eq:RM2_budget`). -/
theorem budget_iff_mem_secondOrderCone (μHat : EuclideanSpace ℝ A) {CHat : Matrix A A ℝ}
    (hCHat : CHat.PosSemidef) {α₁ TB : ℝ} (hα₁ : 0 ≤ α₁) (x : A → ℝ) :
    x ⬝ᵥ μHat.ofLp + √(α₁ * arrivalVar CHat x) ≤ TB ↔
      WithLp.toLp 2 (TB - x ⬝ᵥ μHat.ofLp, √α₁ • sqrtLinearMap hCHat x) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ A) := by
  rw [ProperCone.mem_secondOrderCone_iff, WithLp.toLp_snd, WithLp.toLp_fst, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg α₁), norm_sqrtLinearMap hCHat x,
    ← Real.sqrt_mul hα₁]
  exact le_sub_iff_add_le'.symm

end SqrtFactor

section RMPrimeAndSOCP
variable {V : Type*} [Fintype V] [DecidableEq V]
  (D : Digraph V) [DecidableRel D.Adj] (depot : V)

/-- Feasibility for `RM'` (`eq:RM-S'`) with conic auxiliary variables `ϑ`. -/
@[expose] def IsRMPrimeFeasible (μHat : EuclideanSpace ℝ (NetworkArc D))
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (α₁ α₂ TB : ℝ)
    (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ)
    (ϑ : Customer depot → ℝ) : Prop :=
  IsRMFeasible D depot μHat CHat α₁ TB x y ∧
    ∀ k, 0 ≤ ϑ k ∧ arrivalVar (robustCov CHat α₂) (y k) ≤ (ϑ k) ^ 2

/-- Definitional unfolding of `IsRMPrimeFeasible`. -/
lemma isRMPrimeFeasible_def (μHat : EuclideanSpace ℝ (NetworkArc D))
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (α₁ α₂ TB : ℝ)
    (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ) (ϑ : Customer depot → ℝ) :
    IsRMPrimeFeasible D depot μHat CHat α₁ α₂ TB x y ϑ =
      (IsRMFeasible D depot μHat CHat α₁ TB x y ∧
        ∀ k, 0 ≤ ϑ k ∧ arrivalVar (robustCov CHat α₂) (y k) ≤ (ϑ k) ^ 2) := rfl

/-- Objective for `RM'` (`eq:RM-S'_obj`) parameterized by customer multipliers `c k`. -/
@[expose] noncomputable def rmPrimeObj (c : Customer depot → ℝ)
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (w : Customer depot → TimeWindowWeights)
    (α₁ : ℝ) (y : Customer depot → NetworkArc D → ℝ) (ϑ : Customer depot → ℝ) : ℝ :=
  ∑ k : Customer depot, (2 * (w k).aW * √(α₁ * arrivalVar CHat (y k)) + c k * ϑ k)

/-- Definitional unfolding of `rmPrimeObj`. -/
lemma rmPrimeObj_def (c : Customer depot → ℝ) (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ)
    (w : Customer depot → TimeWindowWeights) (α₁ : ℝ)
    (y : Customer depot → NetworkArc D → ℝ) (ϑ : Customer depot → ℝ) :
    rmPrimeObj D depot c CHat w α₁ y ϑ =
      ∑ k : Customer depot, (2 * (w k).aW * √(α₁ * arrivalVar CHat (y k)) + c k * ϑ k) := rfl

/-- Exact conic characterization of `IsRMPrimeFeasible` via `ProperCone.secondOrderCone`. -/
theorem isRMPrimeFeasible_iff_secondOrderCone (μHat : EuclideanSpace ℝ (NetworkArc D))
    {CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ} (hCHat : CHat.PosSemidef)
    {α₁ α₂ TB : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ} {ϑ : Customer depot → ℝ} :
    IsRMPrimeFeasible D depot μHat CHat α₁ α₂ TB x y ϑ ↔
      IsRouteFlow D depot x y ∧
      WithLp.toLp 2 (TB - x ⬝ᵥ μHat.ofLp, √α₁ • sqrtLinearMap hCHat x) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (NetworkArc D)) ∧
      ∀ k, WithLp.toLp 2 (ϑ k, sqrtLinearMap (posSemidef_robustCov hCHat hα₂) (y k)) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (NetworkArc D)) := by
  rw [isRMPrimeFeasible_def, isRMFeasible_def, budget_iff_mem_secondOrderCone μHat hCHat hα₁ x]
  simp_rw [mem_secondOrderCone_robustCov_iff hCHat hα₂]
  tauto

/-- Optimality for `RM'`. -/
@[expose] def IsRMPrimeOptimal (μHat : EuclideanSpace ℝ (NetworkArc D))
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (w : Customer depot → TimeWindowWeights)
    (α₁ α₂ TB : ℝ) (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ)
    (ϑ : Customer depot → ℝ) : Prop :=
  IsRMPrimeFeasible D depot μHat CHat α₁ α₂ TB x y ϑ ∧
    ∀ x' y' ϑ', IsRMPrimeFeasible D depot μHat CHat α₁ α₂ TB x' y' ϑ' →
      rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y ϑ ≤
        rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y' ϑ'

/-- Definitional unfolding of `IsRMPrimeOptimal`. -/
lemma isRMPrimeOptimal_def (μHat : EuclideanSpace ℝ (NetworkArc D))
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (w : Customer depot → TimeWindowWeights)
    (α₁ α₂ TB : ℝ) (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ)
    (ϑ : Customer depot → ℝ) :
    IsRMPrimeOptimal D depot μHat CHat w α₁ α₂ TB x y ϑ =
      (IsRMPrimeFeasible D depot μHat CHat α₁ α₂ TB x y ϑ ∧
        ∀ x' y' ϑ', IsRMPrimeFeasible D depot μHat CHat α₁ α₂ TB x' y' ϑ' →
          rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y ϑ ≤
            rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y' ϑ') := rfl

/-- Equivalence of optimal values between `RM` and conic `RM'`. -/
theorem rm_equiv_rmPrime (μHat : EuclideanSpace ℝ (NetworkArc D))
    {CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ} (hCHat : CHat.PosSemidef)
    (w : Customer depot → TimeWindowWeights) {α₁ α₂ TB : ℝ} (hα₂ : 0 ≤ α₂) :
    sInf {z | ∃ x y, IsRMFeasible D depot μHat CHat α₁ TB x y ∧
        z = rmExactObj D depot w CHat α₁ α₂ y} =
      sInf {z | ∃ x y ϑ, IsRMPrimeFeasible D depot μHat CHat α₁ α₂ TB x y ϑ ∧
        z = rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y ϑ} := by
  let hcov := posSemidef_robustCov hCHat hα₂
  let S₁ := {z | ∃ x y, IsRMFeasible D depot μHat CHat α₁ TB x y ∧
    z = rmExactObj D depot w CHat α₁ α₂ y}
  let S₂ := {z | ∃ x y ϑ, IsRMPrimeFeasible D depot μHat CHat α₁ α₂ TB x y ϑ ∧
    z = rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y ϑ}
  have hbdd₁ : BddBelow S₁ := ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact rmExactObj_nonneg ..⟩
  have hbdd₂ : BddBelow S₂ := ⟨0, by
    rintro _ ⟨_, _, _, hf, rfl⟩
    exact sum_nonneg fun k _ ↦ add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (w k).aW_nonneg) (Real.sqrt_nonneg _))
      (mul_nonneg (rmExactCoeff_nonneg (w k)) (hf.2 k).1)⟩
  have hsq_le : ∀ {y : Customer depot → NetworkArc D → ℝ} {ϑ : Customer depot → ℝ},
      (∀ k, 0 ≤ ϑ k ∧ arrivalVar (robustCov CHat α₂) (y k) ≤ (ϑ k) ^ 2) →
      rmExactObj D depot w CHat α₁ α₂ y ≤
        rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y ϑ := fun hϑ ↦ by
    rw [rmExactObj_def, rmPrimeObj_def]
    refine sum_le_sum fun k _ ↦ add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.mpr (hϑ k)) (rmExactCoeff_nonneg (w k)))
  by_cases hne₁ : S₁.Nonempty
  · have hne₂ : S₂.Nonempty := by
      obtain ⟨_, x, y, hf, rfl⟩ := hne₁
      let ϑ : Customer depot → ℝ := fun k ↦ √(arrivalVar (robustCov CHat α₂) (y k))
      have hfeas : IsRMPrimeFeasible D depot μHat CHat α₁ α₂ TB x y ϑ := ⟨hf, fun k ↦
        ⟨Real.sqrt_nonneg _, (Real.sq_sqrt (arrivalVar_nonneg hcov (y k))).ge⟩⟩
      exact ⟨_, x, y, ϑ, hfeas, rfl⟩
    refine le_antisymm (le_csInf hne₂ ?_) (le_csInf hne₁ ?_)
    · rintro _ ⟨x, y, ϑ, hf, rfl⟩
      exact (csInf_le hbdd₁ ⟨x, y, hf.1, rfl⟩).trans (hsq_le hf.2)
    · rintro _ ⟨x, y, hf, rfl⟩
      let ϑ : Customer depot → ℝ := fun k ↦ √(arrivalVar (robustCov CHat α₂) (y k))
      have hfeas : IsRMPrimeFeasible D depot μHat CHat α₁ α₂ TB x y ϑ := ⟨hf, fun k ↦
        ⟨Real.sqrt_nonneg _, (Real.sq_sqrt (arrivalVar_nonneg hcov (y k))).ge⟩⟩
      exact csInf_le hbdd₂ ⟨x, y, ϑ, hfeas, rfl⟩
  · have hne₂ : ¬ S₂.Nonempty := by
      rintro ⟨_, x, y, ϑ, hf, rfl⟩; exact hne₁ ⟨_, x, y, hf.1, rfl⟩
    change sInf S₁ = sInf S₂
    rw [Set.not_nonempty_iff_eq_empty.mp hne₁, Set.not_nonempty_iff_eq_empty.mp hne₂]

/-- Every optimal `RM` solution lifts to an optimal `RM'` solution. -/
theorem isRMPrimeOptimal_of_isRMOptimal (μHat : EuclideanSpace ℝ (NetworkArc D))
    {CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ} (hCHat : CHat.PosSemidef)
    (w : Customer depot → TimeWindowWeights) {α₁ α₂ TB : ℝ} (hα₂ : 0 ≤ α₂)
    {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ}
    (hopt : IsRMOptimal D depot w μHat CHat α₁ α₂ TB x y) :
    IsRMPrimeOptimal D depot μHat CHat w α₁ α₂ TB x y
      (fun k ↦ √(arrivalVar (robustCov CHat α₂) (y k))) := by
  have hcov := posSemidef_robustCov hCHat hα₂
  refine ⟨⟨hopt.1, fun k ↦ ⟨Real.sqrt_nonneg _, (Real.sq_sqrt (arrivalVar_nonneg hcov _)).ge⟩⟩,
    fun x' y' ϑ' hf' ↦ ?_⟩
  have hle : rmExactObj D depot w CHat α₁ α₂ y' ≤
      rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y' ϑ' := by
    rw [rmExactObj_def, rmPrimeObj_def]
    exact sum_le_sum fun k _ ↦ add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.mpr (hf'.2 k)) (rmExactCoeff_nonneg (w k)))
  have heq : rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y
      (fun k ↦ √(arrivalVar (robustCov CHat α₂) (y k))) =
      rmExactObj D depot w CHat α₁ α₂ y := by
    rw [rmPrimeObj_def, rmExactObj_def]
  rw [heq]; exact (hopt.2 x' y' hf'.1).trans hle

/-- Every optimal `RM'` solution projects to an optimal `RM` solution. -/
theorem isRMOptimal_of_isRMPrimeOptimal (μHat : EuclideanSpace ℝ (NetworkArc D))
    {CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ} (hCHat : CHat.PosSemidef)
    (w : Customer depot → TimeWindowWeights) {α₁ α₂ TB : ℝ} (hα₂ : 0 ≤ α₂)
    {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ} {ϑ : Customer depot → ℝ}
    (hopt : IsRMPrimeOptimal D depot μHat CHat w α₁ α₂ TB x y ϑ) :
    IsRMOptimal D depot w μHat CHat α₁ α₂ TB x y := by
  have hcov := posSemidef_robustCov hCHat hα₂
  refine ⟨hopt.1.1, fun x' y' hf' ↦ ?_⟩
  let ϑ' : Customer depot → ℝ := fun k ↦ √(arrivalVar (robustCov CHat α₂) (y' k))
  have hfeas' : IsRMPrimeFeasible D depot μHat CHat α₁ α₂ TB x' y' ϑ' :=
    ⟨hf', fun k ↦ ⟨Real.sqrt_nonneg _, (Real.sq_sqrt (arrivalVar_nonneg hcov _)).ge⟩⟩
  have hle : rmExactObj D depot w CHat α₁ α₂ y ≤
      rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y ϑ := by
    rw [rmExactObj_def, rmPrimeObj_def]
    exact sum_le_sum fun k _ ↦ add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.mpr (hopt.1.2 k)) (rmExactCoeff_nonneg (w k)))
  have heq : rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y' ϑ' =
      rmExactObj D depot w CHat α₁ α₂ y' := by
    rw [rmPrimeObj_def, rmExactObj_def]
  exact hle.trans ((hopt.2 x' y' ϑ' hfeas').trans heq.le)

/-- Continuous SOCP relaxation of `RM'` (`Integrated.tex:197`) obtained by relaxing binary
integrality `x a = 0 ∨ x a = 1` to `0 ≤ x a ∧ x a ≤ 1`. -/
@[expose] def IsRMSOCPFeasible (μHat : EuclideanSpace ℝ (NetworkArc D))
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (α₁ α₂ TB : ℝ)
    (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ)
    (ϑ : Customer depot → ℝ) : Prop :=
  (∀ a, 0 ≤ x a ∧ x a ≤ 1) ∧ (∀ k a, 0 ≤ y k a) ∧
  (∀ i, (∑ a : NetworkArc D with a.1.1 = i, x a) = 1) ∧
  (∀ i, (∑ a : NetworkArc D with a.1.2 = i, x a) = 1) ∧
  (∀ k : Customer depot, ∀ i : V,
    (∑ a : NetworkArc D with a.1.1 = i, y k a) -
      (∑ a : NetworkArc D with a.1.2 = i, y k a) =
      if i = depot then 1 else if i = k.1 then -1 else 0) ∧
  (∀ k a, y k a ≤ x a) ∧
  x ⬝ᵥ μHat.ofLp + √(α₁ * arrivalVar CHat x) ≤ TB ∧
  (∀ k, 0 ≤ ϑ k ∧ arrivalVar (robustCov CHat α₂) (y k) ≤ (ϑ k) ^ 2)

/-- Definitional unfolding of `IsRMSOCPFeasible`. -/
lemma isRMSOCPFeasible_def (μHat : EuclideanSpace ℝ (NetworkArc D))
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (α₁ α₂ TB : ℝ)
    (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ) (ϑ : Customer depot → ℝ) :
    IsRMSOCPFeasible D depot μHat CHat α₁ α₂ TB x y ϑ =
      ((∀ a, 0 ≤ x a ∧ x a ≤ 1) ∧ (∀ k a, 0 ≤ y k a) ∧
      (∀ i, (∑ a : NetworkArc D with a.1.1 = i, x a) = 1) ∧
      (∀ i, (∑ a : NetworkArc D with a.1.2 = i, x a) = 1) ∧
      (∀ k : Customer depot, ∀ i : V,
        (∑ a : NetworkArc D with a.1.1 = i, y k a) -
          (∑ a : NetworkArc D with a.1.2 = i, y k a) =
          if i = depot then 1 else if i = k.1 then -1 else 0) ∧
      (∀ k a, y k a ≤ x a) ∧
      x ⬝ᵥ μHat.ofLp + √(α₁ * arrivalVar CHat x) ≤ TB ∧
      (∀ k, 0 ≤ ϑ k ∧ arrivalVar (robustCov CHat α₂) (y k) ≤ (ϑ k) ^ 2)) := rfl

/-- Every MILP-feasible `RM'` tuple is feasible for the continuous SOCP relaxation. -/
theorem IsRMPrimeFeasible.toIsRMSOCPFeasible {μHat : EuclideanSpace ℝ (NetworkArc D)}
    {CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ} {α₁ α₂ TB : ℝ}
    {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ} {ϑ : Customer depot → ℝ}
    (hf : IsRMPrimeFeasible D depot μHat CHat α₁ α₂ TB x y ϑ) :
    IsRMSOCPFeasible D depot μHat CHat α₁ α₂ TB x y ϑ :=
  ⟨fun a ↦ by rcases hf.1.1.x_mem_zero_one a with h | h <;> simp [h],
    hf.1.1.y_nonneg, hf.1.1.out_sum_x, hf.1.1.in_sum_x, hf.1.1.flow_conservation,
    hf.1.1.y_le_x, hf.1.2, hf.2⟩

/-- Convexity of the continuous SOCP relaxation `IsRMSOCPFeasible` (`Integrated.tex:197`) via
convexity of `ProperCone.secondOrderCone`. -/
theorem convex_rmSOCPFeasible (μHat : EuclideanSpace ℝ (NetworkArc D))
    {CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ} (hCHat : CHat.PosSemidef)
    {α₁ α₂ TB : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    Convex ℝ {p : (NetworkArc D → ℝ) × (Customer depot → NetworkArc D → ℝ) ×
        (Customer depot → ℝ) |
      IsRMSOCPFeasible D depot μHat CHat α₁ α₂ TB p.1 p.2.1 p.2.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  have hcone := (ProperCone.secondOrderCone (EuclideanSpace ℝ (NetworkArc D))).convex
  rcases hp₁ with ⟨hx₁, hy₁, ho₁, hi₁, hfc₁, hyx₁, htb₁, hϑ₁⟩
  rcases hp₂ with ⟨hx₂, hy₂, ho₂, hi₂, hfc₂, hyx₂, htb₂, hϑ₂⟩
  have hlin_sum : ∀ (f₁ f₂ : NetworkArc D → ℝ) (S : Finset (NetworkArc D)),
      (∑ e ∈ S, (a • f₁ + b • f₂) e) = a * (∑ e ∈ S, f₁ e) + b * (∑ e ∈ S, f₂ e) :=
    fun f₁ f₂ S ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
  have hc1 := (budget_iff_mem_secondOrderCone μHat hCHat hα₁ p₁.1).mp htb₁
  have hc2 := (budget_iff_mem_secondOrderCone μHat hCHat hα₁ p₂.1).mp htb₂
  have hc_comb := hcone hc1 hc2 ha hb hab
  have hcomb_eq : a • WithLp.toLp 2 (TB - p₁.1 ⬝ᵥ μHat.ofLp, √α₁ • sqrtLinearMap hCHat p₁.1) +
      b • WithLp.toLp 2 (TB - p₂.1 ⬝ᵥ μHat.ofLp, √α₁ • sqrtLinearMap hCHat p₂.1) =
      WithLp.toLp 2 (TB - (a • p₁.1 + b • p₂.1) ⬝ᵥ μHat.ofLp,
        √α₁ • sqrtLinearMap hCHat (a • p₁.1 + b • p₂.1)) := by
    apply (WithLp.equiv 2 _).injective; ext1
    · simp only [WithLp.equiv_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
        Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_dotProduct, smul_dotProduct]
      calc a * (TB - p₁.1 ⬝ᵥ μHat.ofLp) + b * (TB - p₂.1 ⬝ᵥ μHat.ofLp)
        _ = (a + b) * TB - (a * (p₁.1 ⬝ᵥ μHat.ofLp) + b * (p₂.1 ⬝ᵥ μHat.ofLp)) := by ring
        _ = TB - (a * (p₁.1 ⬝ᵥ μHat.ofLp) + b * (p₂.1 ⬝ᵥ μHat.ofLp)) := by rw [hab, one_mul]
    · simp only [WithLp.equiv_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
        Prod.snd_add, Prod.smul_snd, map_add, map_smul, smul_add, smul_comm √α₁]
  have hc_mem : WithLp.toLp 2 (TB - (a • p₁.1 + b • p₂.1) ⬝ᵥ μHat.ofLp,
      √α₁ • sqrtLinearMap hCHat (a • p₁.1 + b • p₂.1)) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (NetworkArc D)) := hcomb_eq ▸ hc_comb
  rw [← budget_iff_mem_secondOrderCone μHat hCHat hα₁] at hc_mem
  refine ⟨fun e ↦ ⟨add_nonneg (mul_nonneg ha (hx₁ e).1) (mul_nonneg hb (hx₂ e).1), ?_⟩,
    fun k e ↦ add_nonneg (mul_nonneg ha (hy₁ k e)) (mul_nonneg hb (hy₂ k e)),
    fun i ↦ ?_, fun i ↦ ?_, fun k i ↦ ?_, fun k e ↦ ?_, hc_mem, fun k ↦ ?_⟩
  · change a * p₁.1 e + b * p₂.1 e ≤ 1; nlinarith [(hx₁ e).2, (hx₂ e).2]
  · change (∑ e with e.1.1 = i, (a • p₁.1 + b • p₂.1) e) = 1
    rw [hlin_sum, ho₁ i, ho₂ i]; linarith
  · change (∑ e with e.1.2 = i, (a • p₁.1 + b • p₂.1) e) = 1
    rw [hlin_sum, hi₁ i, hi₂ i]; linarith
  · change (∑ e with e.1.1 = i, (a • p₁.2.1 + b • p₂.2.1) k e) -
        (∑ e with e.1.2 = i, (a • p₁.2.1 + b • p₂.2.1) k e) = _
    have hs1 : (a • p₁.2.1 + b • p₂.2.1) k = a • p₁.2.1 k + b • p₂.2.1 k := rfl
    rw [hs1, hlin_sum, hlin_sum]
    have hc := congrArg (a * ·) (hfc₁ k i)
    have hd := congrArg (b * ·) (hfc₂ k i)
    calc (a * ∑ e with e.1.1 = i, p₁.2.1 k e + b * ∑ e with e.1.1 = i, p₂.2.1 k e) -
          (a * ∑ e with e.1.2 = i, p₁.2.1 k e + b * ∑ e with e.1.2 = i, p₂.2.1 k e)
      _ = a * ((∑ e with e.1.1 = i, p₁.2.1 k e) - (∑ e with e.1.2 = i, p₁.2.1 k e)) +
          b * ((∑ e with e.1.1 = i, p₂.2.1 k e) - (∑ e with e.1.2 = i, p₂.2.1 k e)) := by ring
      _ = (a + b) * (if i = depot then 1 else if i = k.1 then -1 else 0) := by
          rw [hfc₁ k i, hfc₂ k i]; ring
      _ = _ := by rw [hab, one_mul]
  · change (a • p₁.2.1 + b • p₂.2.1) k e ≤ (a • p₁.1 + b • p₂.1) e
    exact add_le_add (mul_le_mul_of_nonneg_left (hyx₁ k e) ha)
      (mul_le_mul_of_nonneg_left (hyx₂ k e) hb)
  · have hq1 := (mem_secondOrderCone_robustCov_iff hCHat hα₂ (p₁.2.1 k) (p₁.2.2 k)).mp (hϑ₁ k)
    have hq2 := (mem_secondOrderCone_robustCov_iff hCHat hα₂ (p₂.2.1 k) (p₂.2.2 k)).mp (hϑ₂ k)
    have hq_comb := hcone hq1 hq2 ha hb hab
    have hq_eq : a • WithLp.toLp 2 (p₁.2.2 k,
          sqrtLinearMap (posSemidef_robustCov hCHat hα₂) (p₁.2.1 k)) +
        b • WithLp.toLp 2 (p₂.2.2 k,
          sqrtLinearMap (posSemidef_robustCov hCHat hα₂) (p₂.2.1 k)) =
        WithLp.toLp 2 ((a • p₁.2.2 + b • p₂.2.2) k,
          sqrtLinearMap (posSemidef_robustCov hCHat hα₂) ((a • p₁.2.1 + b • p₂.2.1) k)) := by
      apply (WithLp.equiv 2 _).injective; ext1
      · rfl
      · simp only [WithLp.equiv_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
          Prod.snd_add, Prod.smul_snd]
        rw [show (a • p₁.2.1 + b • p₂.2.1) k = a • p₁.2.1 k + b • p₂.2.1 k from rfl,
          map_add, map_smul, map_smul]
    have hq_mem : WithLp.toLp 2 ((a • p₁.2.2 + b • p₂.2.2) k,
        sqrtLinearMap (posSemidef_robustCov hCHat hα₂) ((a • p₁.2.1 + b • p₂.2.1) k)) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (NetworkArc D)) := hq_eq ▸ hq_comb
    exact (mem_secondOrderCone_robustCov_iff hCHat hα₂ _ _).mpr hq_mem

end RMPrimeAndSOCP
end ConicSOCP

/-! ### Section 3: Outer Approximation `MP(RM)`, Gradients, Single-Cut, and Budget Cuts -/

section OuterApproximationMPRM

section StdDevConvexAndGrad
variable {A : Type*} [Fintype A]

/-- Robust arrival-time standard deviation `φ(y) = √(yᵀ Q y)`. -/
@[expose] noncomputable def robStdDev (Q : Matrix A A ℝ) (y : A → ℝ) : ℝ := √(arrivalVar Q y)

/-- Definitional unfolding of `robStdDev`. -/
lemma robStdDev_def (Q : Matrix A A ℝ) (y : A → ℝ) : robStdDev Q y = √(arrivalVar Q y) := rfl

/-- Nonnegativity of `robStdDev`. -/
@[simp] theorem robStdDev_nonneg (Q : Matrix A A ℝ) (y : A → ℝ) : 0 ≤ robStdDev Q y :=
  Real.sqrt_nonneg _

private lemma arrivalVar_cauchy_schwarz {Q : Matrix A A ℝ} (hQ : Q.PosSemidef) (x y : A → ℝ) :
    x ⬝ᵥ (Q *ᵥ y) ≤ √(arrivalVar Q x) * √(arrivalVar Q y) := by
  have hcomm : y ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Q *ᵥ y) := by
    simpa [star_trivial] using hQ.isHermitian.star_dotProduct_mulVec_comm y x
  rcases eq_or_lt_of_le (arrivalVar_nonneg hQ x) with hx0 | hx_pos
  · have hx_mul : Q *ᵥ x = 0 := by
      rw [← hQ.dotProduct_mulVec_zero_iff]; simpa [arrivalVar_def] using hx0.symm
    have h0 : x ⬝ᵥ (Q *ᵥ y) = 0 := by rw [← hcomm, hx_mul, dotProduct_zero]
    rw [h0]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · rcases eq_or_lt_of_le (arrivalVar_nonneg hQ y) with hy0 | hy_pos
    · have hy_mul : Q *ᵥ y = 0 := by
        rw [← hQ.dotProduct_mulVec_zero_iff]; simpa [arrivalVar_def] using hy0.symm
      rw [hy_mul, dotProduct_zero]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · set s := √(arrivalVar Q x)
      set t := √(arrivalVar Q y)
      have hs : 0 < s := Real.sqrt_pos.mpr hx_pos
      have ht : 0 < t := Real.sqrt_pos.mpr hy_pos
      have hquad := hQ.dotProduct_mulVec_nonneg (t • x - s • y)
      have hexp : star (t • x - s • y) ⬝ᵥ (Q *ᵥ (t • x - s • y)) =
          2 * s * t * (s * t - x ⬝ᵥ (Q *ᵥ y)) := by
        have hs2 : s ^ 2 = arrivalVar Q x := Real.sq_sqrt hx_pos.le
        have ht2 : t ^ 2 = arrivalVar Q y := Real.sq_sqrt hy_pos.le
        simp only [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
          dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hcomm, ← arrivalVar_def]
        calc t * (t * arrivalVar Q x - s * (x ⬝ᵥ (Q *ᵥ y))) -
              s * (t * (x ⬝ᵥ (Q *ᵥ y)) - s * arrivalVar Q y)
          _ = t ^ 2 * s ^ 2 + s ^ 2 * t ^ 2 - 2 * s * t * (x ⬝ᵥ (Q *ᵥ y)) := by
              rw [← hs2, ← ht2]; ring
          _ = 2 * s * t * (s * t - x ⬝ᵥ (Q *ᵥ y)) := by ring
      rw [hexp] at hquad
      linarith [nonneg_of_mul_nonneg_right hquad (by positivity : 0 < 2 * s * t)]

/-- Convexity of `robStdDev Q` (`eq:MP(RM-S)`, `Integrated.tex:200`) when `Q.PosSemidef`. -/
theorem convexOn_robStdDev {Q : Matrix A A ℝ} (hQ : Q.PosSemidef) :
    ConvexOn ℝ Set.univ (robStdDev Q) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [robStdDev_def, smul_eq_mul]
  have hcomm : y₂ ⬝ᵥ (Q *ᵥ y₁) = y₁ ⬝ᵥ (Q *ᵥ y₂) := by
    simpa [star_trivial] using hQ.isHermitian.star_dotProduct_mulVec_comm y₂ y₁
  have hexp : arrivalVar Q (a • y₁ + b • y₂) =
      a ^ 2 * arrivalVar Q y₁ + b ^ 2 * arrivalVar Q y₂ + 2 * a * b * (y₁ ⬝ᵥ (Q *ᵥ y₂)) := by
    simp only [arrivalVar_def, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hcomm]; ring
  have hcs := arrivalVar_cauchy_schwarz hQ y₁ y₂
  have hle : arrivalVar Q (a • y₁ + b • y₂) ≤
      (a * √(arrivalVar Q y₁) + b * √(arrivalVar Q y₂)) ^ 2 := by
    rw [hexp, add_sq, mul_pow, mul_pow, Real.sq_sqrt (arrivalVar_nonneg hQ y₁),
      Real.sq_sqrt (arrivalVar_nonneg hQ y₂)]
    nlinarith [mul_nonneg ha hb]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩

section GradAndSubgrad
variable [DecidableEq A]

/-- Explicit OA subgradient vector of `robStdDev Q` at `y_hat` (`Integrated.tex:220` repaired on
the diagonal entry `(Q a a) * y_hat a`). -/
@[expose] noncomputable def robStdDevGrad (Q : Matrix A A ℝ) (y_hat : A → ℝ) (a : A) : ℝ :=
  if 0 < arrivalVar Q y_hat then
    (Q a a * y_hat a + ∑ b ∈ Finset.univ.erase a, Q a b * y_hat b) / robStdDev Q y_hat
  else 0

/-- Definitional unfolding of `robStdDevGrad`. -/
lemma robStdDevGrad_def (Q : Matrix A A ℝ) (y_hat : A → ℝ) (a : A) :
    robStdDevGrad Q y_hat a = if 0 < arrivalVar Q y_hat then
      (Q a a * y_hat a + ∑ b ∈ Finset.univ.erase a, Q a b * y_hat b) / robStdDev Q y_hat
    else 0 := rfl

/-- Compact matrix-vector form `robStdDevGrad Q y_hat a = (Q *ᵥ y_hat) a / robStdDev Q y_hat`
when `0 < arrivalVar Q y_hat`. -/
theorem robStdDevGrad_eq_mulVec (Q : Matrix A A ℝ) {y_hat : A → ℝ}
    (hy : 0 < arrivalVar Q y_hat) (a : A) :
    robStdDevGrad Q y_hat a = (Q *ᵥ y_hat) a / robStdDev Q y_hat := by
  rw [robStdDevGrad_def, ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  exact add_sum_erase Finset.univ (fun b ↦ Q a b * y_hat b) (mem_univ a)

/-- Subgradient pairing identity `robStdDevGrad Q y_hat ⬝ᵥ y_hat = robStdDev Q y_hat` when
`Q.PosSemidef`. -/
theorem robStdDevGrad_dotProduct {Q : Matrix A A ℝ} (hQ : Q.PosSemidef) (y_hat : A → ℝ) :
    robStdDevGrad Q y_hat ⬝ᵥ y_hat = robStdDev Q y_hat := by
  rcases eq_or_lt_of_le (arrivalVar_nonneg hQ y_hat) with h0 | hy
  · simp [dotProduct, robStdDevGrad_def, robStdDev_def, ← h0]
  · simp_rw [dotProduct, robStdDevGrad_eq_mulVec Q hy, div_mul_eq_mul_div, ← sum_div]
    have hs_eq : (∑ i : A, (Q *ᵥ y_hat) i * y_hat i) = arrivalVar Q y_hat := by
      rw [arrivalVar_def, dotProduct_comm]; rfl
    rw [hs_eq, robStdDev_def]
    calc arrivalVar Q y_hat / √(arrivalVar Q y_hat)
      _ = (√(arrivalVar Q y_hat) * √(arrivalVar Q y_hat)) / √(arrivalVar Q y_hat) := by
          rw [Real.mul_self_sqrt hy.le]
      _ = √(arrivalVar Q y_hat) := by field_simp [(Real.sqrt_pos.mpr hy).ne']

/-- Exact Fréchet gradient of `y ↦ robStdDev Q y.ofLp` at `y_hat` when `Q.PosSemidef` and
`0 < arrivalVar Q y_hat.ofLp`. -/
theorem hasGradientAt_robStdDev {Q : Matrix A A ℝ} (hQ : Q.PosSemidef)
    {y_hat : EuclideanSpace ℝ A} (hy : 0 < arrivalVar Q y_hat.ofLp) :
    HasGradientAt (fun y : EuclideanSpace ℝ A ↦ robStdDev Q y.ofLp)
      (WithLp.toLp 2 (robStdDevGrad Q y_hat.ofLp)) y_hat := by
  let Llin : EuclideanSpace ℝ A →ₗ[ℝ] EuclideanSpace ℝ A :=
    { toFun := fun v ↦ WithLp.toLp 2 (Q *ᵥ v.ofLp)
      map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ by ext i; simp [Matrix.mulVec_smul] }
  let L : EuclideanSpace ℝ A →L[ℝ] EuclideanSpace ℝ A := Llin.toContinuousLinearMap
  have hvar : (fun y : EuclideanSpace ℝ A ↦ arrivalVar Q y.ofLp) =
      fun y ↦ inner ℝ y (L y) := funext fun y ↦ by
    rw [arrivalVar_def, EuclideanSpace.inner_eq_star_dotProduct]
    simp [L, Llin, star_trivial, dotProduct_comm]
  have hfd_var : HasFDerivAt (fun y : EuclideanSpace ℝ A ↦ arrivalVar Q y.ofLp)
      ((fderivInnerCLM ℝ (y_hat, L y_hat)).comp ((ContinuousLinearMap.id ℝ _).prod L)) y_hat := by
    rw [hvar]; exact (hasFDerivAt_id y_hat).inner ℝ L.hasFDerivAt
  have hsymm : ∀ v : EuclideanSpace ℝ A, inner ℝ y_hat (L v) = inner ℝ (L y_hat) v := fun v ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, L, Llin, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.coe_toContinuousLinearMap']
    rw [dotProduct_comm (Q *ᵥ v.ofLp) y_hat.ofLp]
    simpa [star_trivial] using (hQ.isHermitian.star_dotProduct_mulVec_comm v.ofLp y_hat.ofLp).symm
  have hderiv_eq : (fderivInnerCLM ℝ (y_hat, L y_hat)).comp ((ContinuousLinearMap.id ℝ _).prod L) =
      toDual ℝ (EuclideanSpace ℝ A) ((2 : ℝ) • L y_hat) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, hsymm v, toDual_apply_apply,
      real_inner_smul_left]
    rw [real_inner_comm v (L y_hat)]; ring
  rw [hderiv_eq] at hfd_var
  have hsqrt := (Real.hasDerivAt_sqrt hy.ne').comp_hasFDerivAt y_hat hfd_var
  rw [hasGradientAt_iff_hasFDerivAt]
  have hgrad_eq : (1 / (2 * √(arrivalVar Q y_hat.ofLp))) •
      toDual ℝ (EuclideanSpace ℝ A) ((2 : ℝ) • L y_hat) =
      toDual ℝ (EuclideanSpace ℝ A) (WithLp.toLp 2 (robStdDevGrad Q y_hat.ofLp)) := by
    rw [← map_smul]; congr 1
    ext a
    have hL_of : (L y_hat).ofLp a = (Q *ᵥ y_hat.ofLp) a := rfl
    have hR_of : (WithLp.toLp 2 (robStdDevGrad Q y_hat.ofLp)).ofLp a =
        robStdDevGrad Q y_hat.ofLp a := rfl
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hL_of, hR_of,
      robStdDevGrad_eq_mulVec Q hy a, robStdDev_def]
    field_simp [(Real.sqrt_pos.mpr hy).ne']
  rw [show (fun y : EuclideanSpace ℝ A ↦ robStdDev Q y.ofLp) =
      (fun x ↦ √x) ∘ (fun y : EuclideanSpace ℝ A ↦ arrivalVar Q y.ofLp) from rfl, ← hgrad_eq]
  exact hsqrt

/-- Global supporting hyperplane / outer-approximation inequality for `robStdDev Q` at any
`y_hat` when `Q.PosSemidef`. -/
theorem robStdDev_subgrad_cut {Q : Matrix A A ℝ} (hQ : Q.PosSemidef) (y_hat y : A → ℝ) :
    robStdDev Q y_hat + robStdDevGrad Q y_hat ⬝ᵥ (y - y_hat) ≤ robStdDev Q y := by
  rw [dotProduct_sub, robStdDevGrad_dotProduct hQ y_hat]
  have hlt : robStdDevGrad Q y_hat ⬝ᵥ y ≤ robStdDev Q y := by
    rcases eq_or_lt_of_le (arrivalVar_nonneg hQ y_hat) with h0 | hy
    · simp [dotProduct, robStdDevGrad_def, ← h0]
    · simp_rw [dotProduct, robStdDevGrad_eq_mulVec Q hy, div_mul_eq_mul_div, ← sum_div]
      rw [show (∑ i : A, (Q *ᵥ y_hat) i * y i) = y ⬝ᵥ (Q *ᵥ y_hat) from dotProduct_comm _ _,
        robStdDev_def, robStdDev_def]
      change (y ⬝ᵥ (Q *ᵥ y_hat)) / √(arrivalVar Q y_hat) ≤ √(arrivalVar Q y)
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hy)]
      exact arrivalVar_cauchy_schwarz hQ y y_hat
  linarith

end GradAndSubgrad
end StdDevConvexAndGrad

section MPRMModels
variable {V : Type*} [Fintype V] [DecidableEq V]
  (D : Digraph V) [DecidableRel D.Adj] (depot : V)

/-- Feasibility for the outer-approximation master problem `MP(RM)` (`eq:MP(RM-S)`). -/
@[expose] def IsMPRMFeasible (μHat : EuclideanSpace ℝ (NetworkArc D))
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (α₁ α₂ TB : ℝ)
    (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ)
    (ω : Customer depot → ℝ) : Prop :=
  IsRMFeasible D depot μHat CHat α₁ TB x y ∧
    ∀ k, robStdDev (robustCov CHat α₂) (y k) ≤ ω k ∧ 0 ≤ ω k

/-- Definitional unfolding of `IsMPRMFeasible`. -/
lemma isMPRMFeasible_def (μHat : EuclideanSpace ℝ (NetworkArc D))
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (α₁ α₂ TB : ℝ)
    (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ) (ω : Customer depot → ℝ) :
    IsMPRMFeasible D depot μHat CHat α₁ α₂ TB x y ω =
      (IsRMFeasible D depot μHat CHat α₁ TB x y ∧
        ∀ k, robStdDev (robustCov CHat α₂) (y k) ≤ ω k ∧ 0 ≤ ω k) := rfl

/-- Optimality for the outer-approximation master problem `MP(RM)`. -/
@[expose] def IsMPRMOptimal (μHat : EuclideanSpace ℝ (NetworkArc D))
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (w : Customer depot → TimeWindowWeights)
    (α₁ α₂ TB : ℝ) (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ)
    (ω : Customer depot → ℝ) : Prop :=
  IsMPRMFeasible D depot μHat CHat α₁ α₂ TB x y ω ∧
    ∀ x' y' ω', IsMPRMFeasible D depot μHat CHat α₁ α₂ TB x' y' ω' →
      rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y ω ≤
        rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y' ω'

/-- Definitional unfolding of `IsMPRMOptimal`. -/
lemma isMPRMOptimal_def (μHat : EuclideanSpace ℝ (NetworkArc D))
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (w : Customer depot → TimeWindowWeights)
    (α₁ α₂ TB : ℝ) (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ)
    (ω : Customer depot → ℝ) :
    IsMPRMOptimal D depot μHat CHat w α₁ α₂ TB x y ω =
      (IsMPRMFeasible D depot μHat CHat α₁ α₂ TB x y ω ∧
        ∀ x' y' ω', IsMPRMFeasible D depot μHat CHat α₁ α₂ TB x' y' ω' →
          rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y ω ≤
            rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y' ω') := rfl

/-- Exact equivalence of optimal values between `RM` and `MP(RM)`. -/
theorem rm_equiv_mprm (μHat : EuclideanSpace ℝ (NetworkArc D))
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (w : Customer depot → TimeWindowWeights)
    (α₁ α₂ TB : ℝ) :
    sInf {z | ∃ x y, IsRMFeasible D depot μHat CHat α₁ TB x y ∧
        z = rmExactObj D depot w CHat α₁ α₂ y} =
      sInf {z | ∃ x y ω, IsMPRMFeasible D depot μHat CHat α₁ α₂ TB x y ω ∧
        z = rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y ω} := by
  let S₁ := {z | ∃ x y, IsRMFeasible D depot μHat CHat α₁ TB x y ∧
    z = rmExactObj D depot w CHat α₁ α₂ y}
  let S₂ := {z | ∃ x y ω, IsMPRMFeasible D depot μHat CHat α₁ α₂ TB x y ω ∧
    z = rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y ω}
  have hbdd₁ : BddBelow S₁ := ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact rmExactObj_nonneg ..⟩
  have hbdd₂ : BddBelow S₂ := ⟨0, by
    rintro _ ⟨_, _, _, hf, rfl⟩
    exact sum_nonneg fun k _ ↦ add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (w k).aW_nonneg) (Real.sqrt_nonneg _))
      (mul_nonneg (rmExactCoeff_nonneg (w k)) (hf.2 k).2)⟩
  by_cases hne₁ : S₁.Nonempty
  · have hne₂ : S₂.Nonempty := by
      obtain ⟨_, x, y, hf, rfl⟩ := hne₁
      exact ⟨_, x, y, fun k ↦ robStdDev (robustCov CHat α₂) (y k),
        ⟨hf, fun k ↦ ⟨le_rfl, robStdDev_nonneg _ _⟩⟩, rfl⟩
    refine le_antisymm (le_csInf hne₂ ?_) (le_csInf hne₁ ?_)
    · rintro _ ⟨x, y, ω, hf, rfl⟩
      refine (csInf_le hbdd₁ ⟨x, y, hf.1, rfl⟩).trans ?_
      rw [rmExactObj_def, rmPrimeObj_def]
      exact sum_le_sum fun k _ ↦ add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hf.2 k).1 (rmExactCoeff_nonneg (w k)))
    · rintro _ ⟨x, y, hf, rfl⟩
      exact csInf_le hbdd₂ ⟨x, y, fun k ↦ robStdDev (robustCov CHat α₂) (y k),
        ⟨hf, fun k ↦ ⟨le_rfl, robStdDev_nonneg _ _⟩⟩, rfl⟩
  · have hne₂ : ¬ S₂.Nonempty := by
      rintro ⟨_, x, y, ω, hf, rfl⟩; exact hne₁ ⟨_, x, y, hf.1, rfl⟩
    change sInf S₁ = sInf S₂
    rw [Set.not_nonempty_iff_eq_empty.mp hne₁, Set.not_nonempty_iff_eq_empty.mp hne₂]

/-- Every optimal `RM` solution lifts to an optimal `MP(RM)` solution. -/
theorem isMPRMOptimal_of_isRMOptimal (μHat : EuclideanSpace ℝ (NetworkArc D))
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (w : Customer depot → TimeWindowWeights)
    (α₁ α₂ TB : ℝ) {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ}
    (hopt : IsRMOptimal D depot w μHat CHat α₁ α₂ TB x y) :
    IsMPRMOptimal D depot μHat CHat w α₁ α₂ TB x y
      (fun k ↦ robStdDev (robustCov CHat α₂) (y k)) := by
  refine ⟨⟨hopt.1, fun k ↦ ⟨le_rfl, robStdDev_nonneg _ _⟩⟩, fun x' y' ω' hf' ↦ ?_⟩
  have hle : rmExactObj D depot w CHat α₁ α₂ y' ≤
      rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y' ω' := by
    rw [rmExactObj_def, rmPrimeObj_def]
    exact sum_le_sum fun k _ ↦ add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hf'.2 k).1 (rmExactCoeff_nonneg (w k)))
  have heq : rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y
      (fun k ↦ robStdDev (robustCov CHat α₂) (y k)) =
      rmExactObj D depot w CHat α₁ α₂ y := by
    rw [rmPrimeObj_def, rmExactObj_def]; simp_rw [robStdDev_def]
  rw [heq]; exact (hopt.2 x' y' hf'.1).trans hle

/-- Every optimal `MP(RM)` solution projects to an optimal `RM` solution. -/
theorem isRMOptimal_of_isMPRMOptimal (μHat : EuclideanSpace ℝ (NetworkArc D))
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (w : Customer depot → TimeWindowWeights)
    (α₁ α₂ TB : ℝ) {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ}
    {ω : Customer depot → ℝ} (hopt : IsMPRMOptimal D depot μHat CHat w α₁ α₂ TB x y ω) :
    IsRMOptimal D depot w μHat CHat α₁ α₂ TB x y := by
  refine ⟨hopt.1.1, fun x' y' hf' ↦ ?_⟩
  let ω' : Customer depot → ℝ := fun k ↦ robStdDev (robustCov CHat α₂) (y' k)
  have hfeas' : IsMPRMFeasible D depot μHat CHat α₁ α₂ TB x' y' ω' :=
    ⟨hf', fun k ↦ ⟨le_rfl, robStdDev_nonneg _ _⟩⟩
  have hle : rmExactObj D depot w CHat α₁ α₂ y ≤
      rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y ω := by
    rw [rmExactObj_def, rmPrimeObj_def]
    exact sum_le_sum fun k _ ↦ add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hopt.1.2 k).1 (rmExactCoeff_nonneg (w k)))
  have heq : rmPrimeObj D depot (fun k ↦ rmExactCoeff (w k)) CHat w α₁ y' ω' =
      rmExactObj D depot w CHat α₁ α₂ y' := by
    rw [rmPrimeObj_def, rmExactObj_def]; simp_rw [ω', robStdDev_def]
  exact hle.trans ((hopt.2 x' y' ω' hfeas').trans heq.le)

/-- Valid per-customer outer-approximation cut on every feasible `MP(RM)` tuple `(x, y, ω)`. -/
theorem mprm_oaCut_valid {μHat : EuclideanSpace ℝ (NetworkArc D)}
    {CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ} (hCHat : CHat.PosSemidef)
    {α₁ α₂ TB : ℝ} (hα₂ : 0 ≤ α₂) {x : NetworkArc D → ℝ}
    {y : Customer depot → NetworkArc D → ℝ} {ω : Customer depot → ℝ}
    (hf : IsMPRMFeasible D depot μHat CHat α₁ α₂ TB x y ω)
    (y_hat : Customer depot → NetworkArc D → ℝ) (k : Customer depot) :
    robStdDev (robustCov CHat α₂) (y_hat k) +
        robStdDevGrad (robustCov CHat α₂) (y_hat k) ⬝ᵥ (y k - y_hat k) ≤ ω k :=
  (robStdDev_subgrad_cut (posSemidef_robustCov hCHat hα₂) (y_hat k) (y k)).trans (hf.2 k).1

/-- Feasibility for the single-cut aggregated outer-approximation master `MP(RM)`
(`Integrated.tex:223`). -/
@[expose] def IsMPRMSingleCutFeasible (μHat : EuclideanSpace ℝ (NetworkArc D))
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (w : Customer depot → TimeWindowWeights)
    (α₁ α₂ TB : ℝ) (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ)
    (ω : ℝ) : Prop :=
  IsRMFeasible D depot μHat CHat α₁ TB x y ∧
    rmExactObj D depot w CHat α₁ α₂ y ≤ ω ∧ 0 ≤ ω

/-- Definitional unfolding of `IsMPRMSingleCutFeasible`. -/
lemma isMPRMSingleCutFeasible_def (μHat : EuclideanSpace ℝ (NetworkArc D))
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (w : Customer depot → TimeWindowWeights)
    (α₁ α₂ TB : ℝ) (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ) (ω : ℝ) :
    IsMPRMSingleCutFeasible D depot μHat CHat w α₁ α₂ TB x y ω =
      (IsRMFeasible D depot μHat CHat α₁ TB x y ∧
        rmExactObj D depot w CHat α₁ α₂ y ≤ ω ∧ 0 ≤ ω) := rfl

/-- Exact equivalence of optimal values between `RM` and single-cut `MP(RM)`. -/
theorem rm_equiv_mprmSingleCut (μHat : EuclideanSpace ℝ (NetworkArc D))
    (CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ) (w : Customer depot → TimeWindowWeights)
    (α₁ α₂ TB : ℝ) :
    sInf {z | ∃ x y, IsRMFeasible D depot μHat CHat α₁ TB x y ∧
        z = rmExactObj D depot w CHat α₁ α₂ y} =
      sInf {z | ∃ x y ω, IsMPRMSingleCutFeasible D depot μHat CHat w α₁ α₂ TB x y ω ∧
        z = ω} := by
  let S₁ := {z | ∃ x y, IsRMFeasible D depot μHat CHat α₁ TB x y ∧
    z = rmExactObj D depot w CHat α₁ α₂ y}
  let S₂ := {z | ∃ x y ω, IsMPRMSingleCutFeasible D depot μHat CHat w α₁ α₂ TB x y ω ∧ z = ω}
  have hbdd₁ : BddBelow S₁ := ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact rmExactObj_nonneg ..⟩
  have hbdd₂ : BddBelow S₂ := ⟨0, by rintro _ ⟨_, _, _, hf, rfl⟩; exact hf.2.2⟩
  by_cases hne₁ : S₁.Nonempty
  · have hne₂ : S₂.Nonempty := by
      obtain ⟨_, x, y, hf, rfl⟩ := hne₁
      exact ⟨_, x, y, rmExactObj D depot w CHat α₁ α₂ y,
        ⟨hf, le_rfl, rmExactObj_nonneg D depot w CHat α₁ α₂ y⟩, rfl⟩
    refine le_antisymm (le_csInf hne₂ ?_) (le_csInf hne₁ ?_)
    · rintro _ ⟨x, y, ω, hf, rfl⟩
      exact (csInf_le hbdd₁ ⟨x, y, hf.1, rfl⟩).trans hf.2.1
    · rintro _ ⟨x, y, hf, rfl⟩
      exact csInf_le hbdd₂ ⟨x, y, rmExactObj D depot w CHat α₁ α₂ y,
        ⟨hf, le_rfl, rmExactObj_nonneg D depot w CHat α₁ α₂ y⟩, rfl⟩
  · have hne₂ : ¬ S₂.Nonempty := by
      rintro ⟨_, x, y, ω, hf, rfl⟩; exact hne₁ ⟨_, x, y, hf.1, rfl⟩
    change sInf S₁ = sInf S₂
    rw [Set.not_nonempty_iff_eq_empty.mp hne₁, Set.not_nonempty_iff_eq_empty.mp hne₂]

/-- Valid aggregated single outer-approximation cut on `IsMPRMSingleCutFeasible`. -/
theorem mprmSingleCut_oaCut_valid {μHat : EuclideanSpace ℝ (NetworkArc D)}
    {CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ} (hCHat : CHat.PosSemidef)
    {w : Customer depot → TimeWindowWeights} {α₁ α₂ TB : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ} {ω : ℝ}
    (hf : IsMPRMSingleCutFeasible D depot μHat CHat w α₁ α₂ TB x y ω)
    (y_hat : Customer depot → NetworkArc D → ℝ) :
    rmExactObj D depot w CHat α₁ α₂ y_hat + ∑ k : Customer depot,
      ((2 * (w k).aW * √α₁) • robStdDevGrad CHat (y_hat k) +
        rmExactCoeff (w k) • robStdDevGrad (robustCov CHat α₂) (y_hat k)) ⬝ᵥ
        (y k - y_hat k) ≤ ω := by
  have hsum : rmExactObj D depot w CHat α₁ α₂ y_hat + ∑ k : Customer depot,
        ((2 * (w k).aW * √α₁) • robStdDevGrad CHat (y_hat k) +
          rmExactCoeff (w k) • robStdDevGrad (robustCov CHat α₂) (y_hat k)) ⬝ᵥ
          (y k - y_hat k) ≤
      rmExactObj D depot w CHat α₁ α₂ y := by
    rw [rmExactObj_def, rmExactObj_def, ← sum_add_distrib]
    refine sum_le_sum fun k _ ↦ ?_
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      Real.sqrt_mul hα₁, Real.sqrt_mul hα₁]
    have h1 := mul_le_mul_of_nonneg_left (robStdDev_subgrad_cut hCHat (y_hat k) (y k))
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (w k).aW_nonneg)
        (Real.sqrt_nonneg α₁))
    have h2 := mul_le_mul_of_nonneg_left
      (robStdDev_subgrad_cut (posSemidef_robustCov hCHat hα₂) (y_hat k) (y k))
      (rmExactCoeff_nonneg (w k))
    rw [robStdDev_def, robStdDev_def] at h1 h2
    linarith
  exact hsum.trans hf.2.1

/-- Valid supporting-hyperplane linearization cut for the budget constraint `eq:RM2_budget`
(`Integrated.tex:223`). -/
theorem rm_budgetCut_valid {μHat : EuclideanSpace ℝ (NetworkArc D)}
    {CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ} (hCHat : CHat.PosSemidef)
    {α₁ TB : ℝ} (hα₁ : 0 ≤ α₁) {x : NetworkArc D → ℝ}
    {y : Customer depot → NetworkArc D → ℝ} (hf : IsRMFeasible D depot μHat CHat α₁ TB x y)
    (x_hat : NetworkArc D → ℝ) :
    x ⬝ᵥ μHat.ofLp + √(α₁ * arrivalVar CHat x_hat) +
      √α₁ * (robStdDevGrad CHat x_hat ⬝ᵥ (x - x_hat)) ≤ TB := by
  have hcut := mul_le_mul_of_nonneg_left (robStdDev_subgrad_cut hCHat x_hat x)
    (Real.sqrt_nonneg α₁)
  rw [robStdDev_def, robStdDev_def, mul_add, ← Real.sqrt_mul hα₁, ← Real.sqrt_mul hα₁] at hcut
  linarith [hf.2]

end MPRMModels
end OuterApproximationMPRM

/-! ### Section 4: Intended-Domain Non-Vacuity Witness -/

section Witnesses

/-- Decidable adjacency instance for `Digraph.completeDigraph` in witness proofs. -/
local instance instDecidableRelCompleteDigraphIR (V : Type*) :
    DecidableRel (Digraph.completeDigraph V).Adj :=
  Digraph.Top.adjDecidable V

/-- Correlated positive-definite matrix `2 I + 1 1ᵀ` on any finite index type `A`. -/
@[expose] def correlatedPDCov (A : Type*) [DecidableEq A] : Matrix A A ℝ :=
  (2 : ℝ) • (1 : Matrix A A ℝ) + Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)

/-- Definitional unfolding of `correlatedPDCov`. -/
lemma correlatedPDCov_def (A : Type*) [DecidableEq A] :
    correlatedPDCov A =
      (2 : ℝ) • (1 : Matrix A A ℝ) + Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) := rfl

/-- `correlatedPDCov A` is strictly positive definite when `[DecidableEq A]`. -/
theorem correlatedPDCov_posDef (A : Type*) [DecidableEq A] :
    (correlatedPDCov A).PosDef :=
  (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)).add_posSemidef
    (by simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (fun _ : A ↦ (1 : ℝ)))

/-- Closed-form variance `2 ‖v‖₂² + (∑ a, v a)²` for `correlatedPDCov A`. -/
theorem arrivalVar_correlatedPDCov {A : Type*} [Fintype A] [DecidableEq A] (v : A → ℝ) :
    arrivalVar (correlatedPDCov A) v = 2 * (v ⬝ᵥ v) + (∑ a : A, v a) ^ 2 := by
  rw [arrivalVar_def, correlatedPDCov_def, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, mul_one, one_mul,
    ← sum_mul, sq]

private def cd3ArcEquiv : NetworkArc (Digraph.completeDigraph (Fin 3)) ≃ Fin 3 × Fin 3 where
  toFun a := a.1
  invFun p := ⟨p, by simp [Digraph.completeDigraph]⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sum_cd3 (g : NetworkArc (Digraph.completeDigraph (Fin 3)) → ℝ) :
    (∑ a : NetworkArc (Digraph.completeDigraph (Fin 3)), g a) =
      g ⟨(0, 0), by simp [Digraph.completeDigraph]⟩ +
      g ⟨(0, 1), by simp [Digraph.completeDigraph]⟩ +
      g ⟨(0, 2), by simp [Digraph.completeDigraph]⟩ +
      g ⟨(1, 0), by simp [Digraph.completeDigraph]⟩ +
      g ⟨(1, 1), by simp [Digraph.completeDigraph]⟩ +
      g ⟨(1, 2), by simp [Digraph.completeDigraph]⟩ +
      g ⟨(2, 0), by simp [Digraph.completeDigraph]⟩ +
      g ⟨(2, 1), by simp [Digraph.completeDigraph]⟩ +
      g ⟨(2, 2), by simp [Digraph.completeDigraph]⟩ := by
  rw [Fintype.sum_equiv cd3ArcEquiv g (fun p ↦ g (cd3ArcEquiv.symm p)) (fun _ ↦ rfl)]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, cd3ArcEquiv, add_assoc]

/-- Concrete `Fin 3` integrated DRO witness on `Digraph.completeDigraph (Fin 3)` with correlated
positive-definite covariance `correlatedPDCov`, verifying `IsOMDROFeasible`, `IsRMPrimeFeasible`,
`ProperCone.secondOrderCone` membership, `HasGradientAt`, strict OA cut separation against the
reverse cycle `[0, 2, 1]`, and an infeasible-budget negative check. -/
theorem integratedRobust_witness_fin3 :
    let C₁ : List (Fin 3) := [0, 1, 2]
    let C₂ : List (Fin 3) := [0, 2, 1]
    let x₁ := routeXOfCycle (D := Digraph.completeDigraph (Fin 3)) C₁
    let y₁ := routeYOfCycle (D := Digraph.completeDigraph (Fin 3)) (depot := (0 : Fin 3)) C₁
    let x₂ := routeXOfCycle (D := Digraph.completeDigraph (Fin 3)) C₂
    let y₂ := routeYOfCycle (D := Digraph.completeDigraph (Fin 3)) (depot := (0 : Fin 3)) C₂
    let μHat : EuclideanSpace ℝ (NetworkArc (Digraph.completeDigraph (Fin 3))) :=
      WithLp.toLp 2 (fun _ ↦ (10 : ℝ))
    let CHat := correlatedPDCov (NetworkArc (Digraph.completeDigraph (Fin 3)))
    let w : Customer (0 : Fin 3) → TimeWindowWeights := fun _ ↦ droWitnessWeights
    let ϑ₁ : Customer (0 : Fin 3) → ℝ := fun k ↦ √(arrivalVar (robustCov CHat (1 / 2)) (y₁ k))
    let l₁ : Customer (0 : Fin 3) → ℝ :=
      fun k ↦ droAmbiguityOptLower (w k) μHat CHat (1 / 4) (1 / 2) (y₁ k)
    let u₁ : Customer (0 : Fin 3) → ℝ :=
      fun k ↦ droAmbiguityOptUpper (w k) μHat CHat (1 / 4) (1 / 2) (y₁ k)
    let k₂ : Customer (0 : Fin 3) := ⟨2, by decide⟩
    IsOMDROFeasible (Digraph.completeDigraph (Fin 3)) 0 μHat CHat (1 / 4) (1 / 2) 40 x₁ y₁ l₁ u₁ ∧
    IsRMPrimeFeasible (Digraph.completeDigraph (Fin 3)) 0 μHat CHat (1 / 4) (1 / 2) 40 x₁ y₁ ϑ₁ ∧
    IsRouteFlow (Digraph.completeDigraph (Fin 3)) 0 x₂ y₂ ∧
    omDROObj (Digraph.completeDigraph (Fin 3)) 0 w μHat CHat (1 / 4) (1 / 2) y₁ l₁ u₁ =
      rmExactObj (Digraph.completeDigraph (Fin 3)) 0 w CHat (1 / 4) (1 / 2) y₁ ∧
    WithLp.toLp 2 (40 - x₁ ⬝ᵥ μHat.ofLp,
        √(1 / 4 : ℝ) • sqrtLinearMap (correlatedPDCov_posDef _).posSemidef x₁) ∈
      ProperCone.secondOrderCone
        (EuclideanSpace ℝ (NetworkArc (Digraph.completeDigraph (Fin 3)))) ∧
    HasGradientAt (fun y : EuclideanSpace ℝ (NetworkArc (Digraph.completeDigraph (Fin 3))) ↦
        robStdDev (robustCov CHat (1 / 2)) y.ofLp)
      (WithLp.toLp 2 (robStdDevGrad (robustCov CHat (1 / 2)) (y₁ k₂)))
      (WithLp.toLp 2 (y₁ k₂)) ∧
    robStdDev (robustCov CHat (1 / 2)) (y₁ k₂) +
        robStdDevGrad (robustCov CHat (1 / 2)) (y₁ k₂) ⬝ᵥ (y₂ k₂ - y₁ k₂) <
      robStdDev (robustCov CHat (1 / 2)) (y₂ k₂) ∧
    ¬ IsRMFeasible (Digraph.completeDigraph (Fin 3)) 0 μHat CHat (1 / 4) 10 x₁ y₁ := by
  intro C₁ C₂ x₁ y₁ x₂ y₂ μHat CHat w ϑ₁ l₁ u₁ k₂
  have hC₁ : (Digraph.completeDigraph (Fin 3)).IsDirectedCycle C₁ := by
    refine ⟨List.cons_ne_nil _ _, by decide, ?_, trivial⟩
    simp [C₁, List.isChain_cons_cons]
  have hC₂ : (Digraph.completeDigraph (Fin 3)).IsDirectedCycle C₂ := by
    refine ⟨List.cons_ne_nil _ _, by decide, ?_, trivial⟩
    simp [C₂, List.isChain_cons_cons]
  have hRF₁ : IsRouteFlow (Digraph.completeDigraph (Fin 3)) 0 x₁ y₁ :=
    isRouteFlow_of_isDirectedCycle hC₁ (by decide) rfl
  have hRF₂ : IsRouteFlow (Digraph.completeDigraph (Fin 3)) 0 x₂ y₂ :=
    isRouteFlow_of_isDirectedCycle hC₂ (by decide) rfl
  have hCHat : CHat.PosDef := correlatedPDCov_posDef _
  have hw_sum : ∀ k, (w k).ratioSum ≤ 1 := fun k ↦ by
    dsimp [w]; rw [TimeWindowWeights.ratioSum_def]
    simp only [droWitnessWeights_aW, droWitnessWeights_aL, droWitnessWeights_aU]; norm_num
  have hwingL : ∀ k, droWingCoeff (w k).aW (w k).aL = 0 := fun k ↦ by
    dsimp [w]; rw [droWingCoeff_def]; norm_num
  have hx1_eval :
      x₁ ⟨(0, 0), trivial⟩ = 0 ∧ x₁ ⟨(0, 1), trivial⟩ = 1 ∧ x₁ ⟨(0, 2), trivial⟩ = 0 ∧
      x₁ ⟨(1, 0), trivial⟩ = 0 ∧ x₁ ⟨(1, 1), trivial⟩ = 0 ∧ x₁ ⟨(1, 2), trivial⟩ = 1 ∧
      x₁ ⟨(2, 0), trivial⟩ = 1 ∧ x₁ ⟨(2, 1), trivial⟩ = 0 ∧ x₁ ⟨(2, 2), trivial⟩ = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · dsimp only [x₁, C₁]; rw [routeXOfCycle_def]; norm_num
  have hy1_1_eval :
      y₁ ⟨1, by decide⟩ ⟨(0, 0), trivial⟩ = 0 ∧ y₁ ⟨1, by decide⟩ ⟨(0, 1), trivial⟩ = 1 ∧
      y₁ ⟨1, by decide⟩ ⟨(0, 2), trivial⟩ = 0 ∧ y₁ ⟨1, by decide⟩ ⟨(1, 0), trivial⟩ = 0 ∧
      y₁ ⟨1, by decide⟩ ⟨(1, 1), trivial⟩ = 0 ∧ y₁ ⟨1, by decide⟩ ⟨(1, 2), trivial⟩ = 0 ∧
      y₁ ⟨1, by decide⟩ ⟨(2, 0), trivial⟩ = 0 ∧ y₁ ⟨1, by decide⟩ ⟨(2, 1), trivial⟩ = 0 ∧
      y₁ ⟨1, by decide⟩ ⟨(2, 2), trivial⟩ = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · dsimp only [y₁, C₁]; rw [routeYOfCycle_def]; norm_num
  have hy1_2_eval :
      y₁ k₂ ⟨(0, 0), trivial⟩ = 0 ∧ y₁ k₂ ⟨(0, 1), trivial⟩ = 1 ∧ y₁ k₂ ⟨(0, 2), trivial⟩ = 0 ∧
      y₁ k₂ ⟨(1, 0), trivial⟩ = 0 ∧ y₁ k₂ ⟨(1, 1), trivial⟩ = 0 ∧ y₁ k₂ ⟨(1, 2), trivial⟩ = 1 ∧
      y₁ k₂ ⟨(2, 0), trivial⟩ = 0 ∧ y₁ k₂ ⟨(2, 1), trivial⟩ = 0 ∧ y₁ k₂ ⟨(2, 2), trivial⟩ = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · dsimp only [y₁, k₂, C₁]; rw [routeYOfCycle_def]; norm_num
  have hy2_2_eval :
      y₂ k₂ ⟨(0, 0), trivial⟩ = 0 ∧ y₂ k₂ ⟨(0, 1), trivial⟩ = 0 ∧ y₂ k₂ ⟨(0, 2), trivial⟩ = 1 ∧
      y₂ k₂ ⟨(1, 0), trivial⟩ = 0 ∧ y₂ k₂ ⟨(1, 1), trivial⟩ = 0 ∧ y₂ k₂ ⟨(1, 2), trivial⟩ = 0 ∧
      y₂ k₂ ⟨(2, 0), trivial⟩ = 0 ∧ y₂ k₂ ⟨(2, 1), trivial⟩ = 0 ∧ y₂ k₂ ⟨(2, 2), trivial⟩ = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · dsimp only [y₂, k₂, C₂]; rw [routeYOfCycle_def]; norm_num
  have hx1_sum : (∑ a, x₁ a) = 3 := by rw [sum_cd3]; linarith
  have hx1_sq : x₁ ⬝ᵥ x₁ = 3 := by rw [dotProduct, sum_cd3]; norm_num [hx1_eval]
  have hx1_mean : x₁ ⬝ᵥ μHat.ofLp = 30 := by
    rw [dotProduct, sum_cd3]; simp only [μHat]; linarith
  have hx1_var : arrivalVar CHat x₁ = 15 := by
    dsimp only [CHat]; rw [arrivalVar_correlatedPDCov, hx1_sq, hx1_sum]; norm_num
  have hbudget40 : x₁ ⬝ᵥ μHat.ofLp + √((1 / 4 : ℝ) * arrivalVar CHat x₁) ≤ 40 := by
    rw [hx1_mean, hx1_var]
    have hs : √((1 / 4 : ℝ) * 15) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hy1_1_sum : (∑ a, y₁ ⟨1, by decide⟩ a) = 1 := by rw [sum_cd3]; linarith
  have hy1_1_sq : y₁ ⟨1, by decide⟩ ⬝ᵥ y₁ ⟨1, by decide⟩ = 1 := by
    rw [dotProduct, sum_cd3]; norm_num [hy1_1_eval]
  have hy1_1_mean : y₁ ⟨1, by decide⟩ ⬝ᵥ μHat.ofLp = 10 := by
    rw [dotProduct, sum_cd3]; simp only [μHat]; linarith
  have hy1_1_var : arrivalVar CHat (y₁ ⟨1, by decide⟩) = 3 := by
    dsimp only [CHat]; rw [arrivalVar_correlatedPDCov, hy1_1_sq, hy1_1_sum]; norm_num
  have hy1_2_sum : (∑ a, y₁ k₂ a) = 2 := by rw [sum_cd3]; linarith
  have hy1_2_sq : y₁ k₂ ⬝ᵥ y₁ k₂ = 2 := by rw [dotProduct, sum_cd3]; norm_num [hy1_2_eval]
  have hy1_2_mean : y₁ k₂ ⬝ᵥ μHat.ofLp = 20 := by
    rw [dotProduct, sum_cd3]; simp only [μHat]; linarith
  have hy1_2_var : arrivalVar CHat (y₁ k₂) = 8 := by
    dsimp only [CHat]; rw [arrivalVar_correlatedPDCov, hy1_2_sq, hy1_2_sum]; norm_num
  have hy2_2_sum : (∑ a, y₂ k₂ a) = 1 := by rw [sum_cd3]; linarith
  have hy2_2_sq : y₂ k₂ ⬝ᵥ y₂ k₂ = 1 := by rw [dotProduct, sum_cd3]; norm_num [hy2_2_eval]
  have hy_disj : y₂ k₂ ⬝ᵥ y₁ k₂ = 0 := by
    rw [dotProduct, sum_cd3]; simp [hy1_2_eval, hy2_2_eval]
  have hl1_nonneg : ∀ k : Customer (0 : Fin 3), 0 ≤ l₁ k := by
    rintro ⟨⟨k, hk_lt⟩, hk⟩
    interval_cases k
    · exact False.elim (hk rfl)
    · have hk1 : (⟨⟨1, hk_lt⟩, hk⟩ : Customer (0 : Fin 3)) = ⟨1, by decide⟩ := Subtype.ext rfl
      dsimp only [l₁]
      rw [hk1, droAmbiguityOptLower_def, hwingL ⟨1, by decide⟩, zero_mul, sub_zero,
        hy1_1_mean, hy1_1_var]
      have hs : √((1 / 4 : ℝ) * 3) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
    · have hk2 : (⟨⟨2, hk_lt⟩, hk⟩ : Customer (0 : Fin 3)) = k₂ := Subtype.ext rfl
      dsimp only [l₁]
      rw [hk2, droAmbiguityOptLower_def, hwingL k₂, zero_mul, sub_zero, hy1_2_mean, hy1_2_var]
      have hs : √((1 / 4 : ℝ) * 8) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
  have hRM : IsRMFeasible (Digraph.completeDigraph (Fin 3)) 0 μHat CHat (1 / 4) 40 x₁ y₁ :=
    ⟨hRF₁, hbudget40⟩
  have hQ_psd : (robustCov CHat (1 / 2)).PosSemidef :=
    posSemidef_robustCov hCHat.posSemidef (by norm_num)
  have hQ_y1 : arrivalVar (robustCov CHat (1 / 2)) (y₁ k₂) = 9 := by
    rw [arrivalVar_robustCov, hy1_2_var, hy1_2_sq]; norm_num
  have hQ_y1_pos : 0 < arrivalVar (robustCov CHat (1 / 2)) (y₁ k₂) := by rw [hQ_y1]; norm_num
  have hQ_y2 : arrivalVar (robustCov CHat (1 / 2)) (y₂ k₂) = 7 / 2 := by
    dsimp only [CHat]; rw [arrivalVar_robustCov, arrivalVar_correlatedPDCov, hy2_2_sq, hy2_2_sum]
    norm_num
  have hQ_cross : y₂ k₂ ⬝ᵥ (robustCov CHat (1 / 2) *ᵥ y₁ k₂) = 2 := by
    rw [robustCov_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hy_disj, mul_zero, add_zero]
    dsimp only [CHat]; rw [correlatedPDCov_def, Matrix.add_mulVec, dotProduct_add,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hy_disj, mul_zero,
      zero_add]
    have hvec : y₂ k₂ ⬝ᵥ (Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) *ᵥ y₁ k₂) =
        (∑ a, y₂ k₂ a) * (∑ a, y₁ k₂ a) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, mul_one, one_mul,
        ← sum_mul]
    rw [hvec, hy2_2_sum, hy1_2_sum]; norm_num
  refine ⟨?_, ?_, hRF₂, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isOMDROFeasible_iff (Digraph.completeDigraph (Fin 3)) 0 hCHat (by norm_num)
      (by norm_num)).mpr ⟨hRF₁, fun k ↦ (isMin_droAmbiguityCost_droAmbiguityOpt_feasible
        (hw_sum k) μHat hCHat.posSemidef (by norm_num) (y₁ k) (hl1_nonneg k)).1, hbudget40⟩
  · exact ⟨hRM, fun k ↦ ⟨Real.sqrt_nonneg _, (Real.sq_sqrt (arrivalVar_nonneg
      hQ_psd _)).ge⟩⟩
  · exact omDROObj_droAmbiguityOpt_eq_rmExactObj (Digraph.completeDigraph (Fin 3)) 0 hw_sum μHat
      hCHat (by norm_num) (by norm_num) y₁
  · exact (budget_iff_mem_secondOrderCone μHat hCHat.posSemidef (by norm_num) x₁).mp hbudget40
  · convert hasGradientAt_robStdDev hQ_psd (y_hat := WithLp.toLp 2 (y₁ k₂)) hQ_y1_pos
  · rw [dotProduct_sub, robStdDevGrad_dotProduct hQ_psd (y₁ k₂)]
    have hlhs : robStdDev (robustCov CHat (1 / 2)) (y₁ k₂) +
        (robStdDevGrad (robustCov CHat (1 / 2)) (y₁ k₂) ⬝ᵥ y₂ k₂ -
          robStdDev (robustCov CHat (1 / 2)) (y₁ k₂)) = 2 / 3 := by
      simp_rw [add_sub_cancel, dotProduct, robStdDevGrad_eq_mulVec _ hQ_y1_pos, div_mul_eq_mul_div,
        ← sum_div]
      have hdot_eq : (∑ i, (robustCov CHat (1 / 2) *ᵥ y₁ k₂) i * y₂ k₂ i) =
          y₂ k₂ ⬝ᵥ (robustCov CHat (1 / 2) *ᵥ y₁ k₂) := by
        rw [dotProduct_comm]; rfl
      rw [hdot_eq, hQ_cross, robStdDev_def, hQ_y1, show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hlhs, robStdDev_def, hQ_y2]
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · intro hf
    have hpos : 0 ≤ √((1 / 4 : ℝ) * arrivalVar CHat x₁) := Real.sqrt_nonneg _
    have htb := hf.2
    rw [hx1_mean] at htb
    linarith

end Witnesses

end Papers.arxiv_2508_01032

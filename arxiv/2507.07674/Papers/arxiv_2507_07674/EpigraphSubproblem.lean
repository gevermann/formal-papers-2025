module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Barsha Shaw and Md Abu Talhamainuddin Ansary,
"An Adaptive Order Caputo Fractional Gradient Descent Method for Multi-objective Optimization
Problems", arXiv:2507.07674 (v1), https://arxiv.org/abs/2507.07674. Original paper copyright (c)
2025 Barsha Shaw and Md Abu Talhamainuddin Ansary, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.Multiobjective.SteepestDescent

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Epigraph Steepest-Descent Subproblem and KKT Equivalence (`arxiv-2507.07674`)

This module formalizes the Section 3 epigraph steepest-descent quadratic subproblem and KKT
characterization from Barsha Shaw and Md Abu Talhamainuddin Ansary, *An Adaptive Order Caputo
Fractional Gradient Descent Method for Multi-objective Optimization Problems*
(`arXiv:2507.07674v1`):

- **Epigraph subproblem `SP₁(x)` and Slater strict feasibility**: `epigraphSubFeasible`,
  `epigraphSubObj`, convexity of both the feasible set and quadratic objective, Slater strict
  feasibility at `(1, 0)`, optimal auxiliary value `steepestDescentVal`, and unique global
  minimizer `(steepestDescentVal g, steepestDescentDir g)` (`isMinOn_epigraphSubObj_iff`).
- **KKT optimality conditions and equivalence**: `IsEpigraphKKT` encoding simplex normalization,
  stationarity, multiplier nonnegativity, complementary slackness, and primal feasibility;
  full necessary-and-sufficient KKT theorem `isMinOn_epigraphSubObj_iff_exists_kkt`; descent
  bounds (`steepestDescentVal_add_half_norm_sq_nonpos`, `steepestDescentVal_le_neg_half_norm_sq`,
  `steepestDescentVal_neg_of_ne_zero`); and concrete `EuclideanSpace ℝ (Fin 2)` benchmarks.

## Main declarations

- `Papers.arxiv_2507_07674.epigraphSubFeasible`,
  `Papers.arxiv_2507_07674.epigraphSubFeasible_def`,
  `Papers.arxiv_2507_07674.mem_epigraphSubFeasible_iff`,
  `Papers.arxiv_2507_07674.convex_epigraphSubFeasible`,
  `Papers.arxiv_2507_07674.epigraphSubObj`,
  `Papers.arxiv_2507_07674.epigraphSubObj_def`,
  `Papers.arxiv_2507_07674.epigraphSubObj_apply`,
  `Papers.arxiv_2507_07674.convexOn_epigraphSubObj`,
  `Papers.arxiv_2507_07674.slater_epigraphSubFeasible`,
  `Papers.arxiv_2507_07674.one_zero_mem_epigraphSubFeasible`.
- `Papers.arxiv_2507_07674.steepestDescentVal`,
  `Papers.arxiv_2507_07674.steepestDescentVal_def`,
  `Papers.arxiv_2507_07674.steepestDescentVal_apply`,
  `Papers.arxiv_2507_07674.steepestDescentVal_eq_sup'_inner`,
  `Papers.arxiv_2507_07674.steepestDescentPair_mem_epigraphSubFeasible`,
  `Papers.arxiv_2507_07674.epigraphSubObj_steepestDescentPair`,
  `Papers.arxiv_2507_07674.epigraphSubObj_steepestDescentPair_eq`,
  `Papers.arxiv_2507_07674.isMinOn_epigraphSubObj_iff`.
- `Papers.arxiv_2507_07674.IsEpigraphKKT`,
  `Papers.arxiv_2507_07674.isEpigraphKKT_def`,
  `Papers.arxiv_2507_07674.isEpigraphKKT_iff`,
  `Papers.arxiv_2507_07674.IsEpigraphKKT.dStar_eq_neg_sum`,
  `Papers.arxiv_2507_07674.IsEpigraphKKT.tStar_eq_neg_norm_sq`,
  `Papers.arxiv_2507_07674.isMinOn_epigraphSubObj_iff_exists_kkt`.
- `Papers.arxiv_2507_07674.steepestDescentVal_add_half_norm_sq_nonpos`,
  `Papers.arxiv_2507_07674.steepestDescentVal_le_neg_half_norm_sq`,
  `Papers.arxiv_2507_07674.steepestDescentVal_neg_of_ne_zero`.
- `Papers.arxiv_2507_07674.epigraphKKT_active_benchmark`,
  `Papers.arxiv_2507_07674.epigraphKKT_inactive_benchmark`,
  `Papers.arxiv_2507_07674.not_epigraphKKT_nonstationary_benchmark`.

## Source correspondence

Anchored to `AOCFGD.tex` (Section 3, lines 150–180):

- Subproblems $P_1(x)$ and $SP_1(x)$, Slater point `(1, 0)` (lines 150–165):
  `epigraphSubFeasible`, `epigraphSubObj`, `convex_epigraphSubFeasible`, `convexOn_epigraphSubObj`,
  `slater_epigraphSubFeasible`, `one_zero_mem_epigraphSubFeasible`, `steepestDescentVal`,
  `steepestDescentVal_eq_sup'_inner`, `steepestDescentPair_mem_epigraphSubFeasible`,
  `epigraphSubObj_steepestDescentPair`, `isMinOn_epigraphSubObj_iff`.
- `\label{kkt1}`, `\label{eq3.5}`, `\label{kkt3}`, `\label{feas_kkt}`, `\label{d}` (lines 166–176):
  `IsEpigraphKKT`, `IsEpigraphKKT.dStar_eq_neg_sum`, `IsEpigraphKKT.tStar_eq_neg_norm_sq`,
  `isMinOn_epigraphSubObj_iff_exists_kkt`.
- Descent bounds (line 177): `steepestDescentVal_add_half_norm_sq_nonpos`,
  `steepestDescentVal_le_neg_half_norm_sq`, `steepestDescentVal_neg_of_ne_zero`.

-/

@[expose] public section

namespace Papers.arxiv_2507_07674

open Multiobjective
open scoped RealInnerProductSpace

/-! ### Section 3: Epigraph descent subproblem and KKT characterization -/

section EpigraphSubproblem

section FeasibleAndObj

variable {E ι : Type*}

/-- Feasible set `{(t, d) | ∀ j, ⟪g j, d⟫ - t ≤ 0}` of the epigraph descent subproblem
associated with the vector family `g : ι → E`. -/
def epigraphSubFeasible [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : ι → E) : Set (ℝ × E) :=
  {p | ∀ j, ⟪g j, p.2⟫ - p.1 ≤ 0}

/-- Definitional equality for `epigraphSubFeasible`. -/
theorem epigraphSubFeasible_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : ι → E) :
    epigraphSubFeasible g = {p | ∀ j, ⟪g j, p.2⟫ - p.1 ≤ 0} := rfl

/-- Membership characterization for `epigraphSubFeasible`. -/
@[simp, grind =]
theorem mem_epigraphSubFeasible_iff [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : ι → E} {p : ℝ × E} :
    p ∈ epigraphSubFeasible g ↔ ∀ j, ⟪g j, p.2⟫ - p.1 ≤ 0 := Iff.rfl

/-- Convexity of the epigraph subproblem feasible set `epigraphSubFeasible g`. -/
theorem convex_epigraphSubFeasible [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : ι → E) :
    Convex ℝ (epigraphSubFeasible g) := by
  rintro p hp q hq a b ha hb _ j
  have hpj : ⟪g j, p.2⟫ - p.1 ≤ 0 := mem_epigraphSubFeasible_iff.mp hp j
  have hqj : ⟪g j, q.2⟫ - q.1 ≤ 0 := mem_epigraphSubFeasible_iff.mp hq j
  change ⟪g j, a • p.2 + b • q.2⟫ - (a * p.1 + b * q.1) ≤ 0
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  nlinarith

/-- Objective function `(t, d) ↦ t + (1 / 2) * ‖d‖ ^ 2` of the epigraph descent subproblem. -/
noncomputable def epigraphSubObj [NormedAddCommGroup E] (p : ℝ × E) : ℝ :=
  p.1 + (1 / 2 : ℝ) * ‖p.2‖ ^ 2

/-- Definitional equality for `epigraphSubObj`. -/
theorem epigraphSubObj_def [NormedAddCommGroup E] (p : ℝ × E) :
    epigraphSubObj p = p.1 + (1 / 2 : ℝ) * ‖p.2‖ ^ 2 := rfl

/-- Evaluation formula for `epigraphSubObj`. -/
@[simp, grind =]
theorem epigraphSubObj_apply [NormedAddCommGroup E] (p : ℝ × E) :
    epigraphSubObj p = p.1 + (1 / 2 : ℝ) * ‖p.2‖ ^ 2 := rfl

/-- Convexity of `epigraphSubObj` on `Set.univ`. -/
theorem convexOn_epigraphSubObj [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (epigraphSubObj (E := E)) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  change (a * p.1 + b * q.1) + (1 / 2 : ℝ) * ‖a • p.2 + b • q.2‖ ^ 2 ≤
    a * (p.1 + (1 / 2 : ℝ) * ‖p.2‖ ^ 2) + b * (q.1 + (1 / 2 : ℝ) * ‖q.2‖ ^ 2)
  have hnorm_le : ‖a • p.2 + b • q.2‖ ≤ a * ‖p.2‖ + b * ‖q.2‖ := by
    calc
      ‖a • p.2 + b • q.2‖ ≤ ‖a • p.2‖ + ‖b • q.2‖ := norm_add_le _ _
      _ = a * ‖p.2‖ + b * ‖q.2‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq1 : ‖a • p.2 + b • q.2‖ ^ 2 ≤ (a * ‖p.2‖ + b * ‖q.2‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hsq2 : (a * ‖p.2‖ + b * ‖q.2‖) ^ 2 ≤ a * ‖p.2‖ ^ 2 + b * ‖q.2‖ ^ 2 := by
    have hdiff : a * ‖p.2‖ ^ 2 + b * ‖q.2‖ ^ 2 - (a * ‖p.2‖ + b * ‖q.2‖) ^ 2 =
        a * b * (‖p.2‖ - ‖q.2‖) ^ 2 := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]
      ring
    have hnn : 0 ≤ a * b * (‖p.2‖ - ‖q.2‖) ^ 2 := by positivity
    linarith
  linarith [hsq1.trans hsq2]

/-- Slater strict feasibility at `(1, 0)`: every inequality `⟪g j, 0⟫ - 1 < 0` holds strictly. -/
theorem slater_epigraphSubFeasible [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : ι → E) (j : ι) :
    ⟪g j, (0 : E)⟫ - (1 : ℝ) < 0 := by
  simp only [inner_zero_right, zero_sub, Left.neg_neg_iff, zero_lt_one]

/-- The Slater witness `((1 : ℝ), (0 : E))` belongs to `epigraphSubFeasible g`. -/
theorem one_zero_mem_epigraphSubFeasible [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : ι → E) :
    ((1 : ℝ), (0 : E)) ∈ epigraphSubFeasible g :=
  mem_epigraphSubFeasible_iff.mpr fun j ↦ (slater_epigraphSubFeasible g j).le

end FeasibleAndObj

section EpigraphOptimality

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [Nonempty ι]

/-- Optimal epigraph auxiliary scalar `t*(g) := -‖steepestDescentDir g‖ ^ 2` for the epigraph
descent subproblem. -/
noncomputable def steepestDescentVal (g : ι → E) : ℝ := -‖steepestDescentDir g‖ ^ 2

/-- Definitional equality for `steepestDescentVal`. -/
theorem steepestDescentVal_def (g : ι → E) :
    steepestDescentVal g = -‖steepestDescentDir g‖ ^ 2 := rfl

/-- Evaluation formula for `steepestDescentVal`. -/
@[simp, grind =]
theorem steepestDescentVal_apply (g : ι → E) :
    steepestDescentVal g = -‖steepestDescentDir g‖ ^ 2 := rfl

/-- Identification of `steepestDescentVal g` with the maximum inner product
`sup' j, ⟪g j, steepestDescentDir g⟫`. -/
theorem steepestDescentVal_eq_sup'_inner (g : ι → E) :
    steepestDescentVal g =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪g j, steepestDescentDir g⟫ := by
  rw [steepestDescentVal_apply, sup'_inner_steepestDescentDir]

/-- The canonical pair `(steepestDescentVal g, steepestDescentDir g)` is feasible for
`epigraphSubFeasible g`. -/
theorem steepestDescentPair_mem_epigraphSubFeasible (g : ι → E) :
    (steepestDescentVal g, steepestDescentDir g) ∈ epigraphSubFeasible g := by
  rw [mem_epigraphSubFeasible_iff]
  intro j
  rw [steepestDescentVal_apply, sub_nonpos]
  exact inner_le_neg_norm_sq_steepestDescentDir g j

/-- Evaluation of `epigraphSubObj` at `(steepestDescentVal g, steepestDescentDir g)` equals
`steepestDescentSubObj g (steepestDescentDir g)`. -/
theorem epigraphSubObj_steepestDescentPair (g : ι → E) :
    epigraphSubObj (steepestDescentVal g, steepestDescentDir g) =
      steepestDescentSubObj g (steepestDescentDir g) := by
  rw [epigraphSubObj_apply, steepestDescentVal_apply, steepestDescentSubObj_steepestDescentDir]
  ring

/-- Closed-form optimal value `-(1 / 2) * ‖steepestDescentDir g‖ ^ 2` of `epigraphSubObj`
at `(steepestDescentVal g, steepestDescentDir g)`. -/
theorem epigraphSubObj_steepestDescentPair_eq (g : ι → E) :
    epigraphSubObj (steepestDescentVal g, steepestDescentDir g) =
      -(1 / 2 : ℝ) * ‖steepestDescentDir g‖ ^ 2 := by
  rw [epigraphSubObj_steepestDescentPair, steepestDescentSubObj_steepestDescentDir]

/-- **Exact optimality and uniqueness equivalence** for the epigraph descent subproblem:
`p` is feasible and minimizes `epigraphSubObj` over `epigraphSubFeasible g` if and only if
`p = (steepestDescentVal g, steepestDescentDir g)`. -/
theorem isMinOn_epigraphSubObj_iff {g : ι → E} {p : ℝ × E} :
    (p ∈ epigraphSubFeasible g ∧ IsMinOn epigraphSubObj (epigraphSubFeasible g) p) ↔
      p = (steepestDescentVal g, steepestDescentDir g) := by
  constructor
  · rintro ⟨hp_mem, hp_min⟩
    have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪g j, p.2⟫) ≤ p.1 :=
      Finset.sup'_le _ _ fun j _ ↦ sub_nonpos.mp (mem_epigraphSubFeasible_iff.mp hp_mem j)
    have hsub_le : steepestDescentSubObj g p.2 ≤ epigraphSubObj p := by
      rw [steepestDescentSubObj_apply, epigraphSubObj_apply]
      linarith
    have hgrowth := steepestDescentSubObj_ge_add_half_norm_sub_sq g p.2
    have hopt_le : epigraphSubObj p ≤ epigraphSubObj (steepestDescentVal g, steepestDescentDir g) :=
      hp_min (steepestDescentPair_mem_epigraphSubFeasible g)
    rw [epigraphSubObj_steepestDescentPair] at hopt_le
    have hsq : (1 / 2 : ℝ) * ‖p.2 - steepestDescentDir g‖ ^ 2 ≤ 0 := by linarith
    have hd : p.2 = steepestDescentDir g := by
      have hnorm0 : ‖p.2 - steepestDescentDir g‖ ^ 2 ≤ 0 := by linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))))
    have ht_ge : steepestDescentVal g ≤ p.1 := by
      rw [steepestDescentVal_eq_sup'_inner, ← hd]
      exact hsup_le
    have ht_le : p.1 ≤ steepestDescentVal g := by
      rw [epigraphSubObj_apply, steepestDescentSubObj_steepestDescentDir, ← hd] at hopt_le
      rw [steepestDescentVal_apply, ← hd]
      linarith
    exact Prod.ext (le_antisymm ht_le ht_ge) hd
  · rintro rfl
    refine ⟨steepestDescentPair_mem_epigraphSubFeasible g, fun q hq ↦ ?_⟩
    have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪g j, q.2⟫) ≤ q.1 :=
      Finset.sup'_le _ _ fun j _ ↦ sub_nonpos.mp (mem_epigraphSubFeasible_iff.mp hq j)
    have hsub_le : steepestDescentSubObj g q.2 ≤ epigraphSubObj q := by
      rw [steepestDescentSubObj_apply, epigraphSubObj_apply]
      linarith
    have hmin_sub : steepestDescentSubObj g (steepestDescentDir g) ≤ steepestDescentSubObj g q.2 :=
      isMinOn_steepestDescentSubObj g (Set.mem_univ q.2)
    rw [epigraphSubObj_steepestDescentPair]
    exact hmin_sub.trans hsub_le

/-- Descent-value identity `steepestDescentVal g + (1 / 2) * ‖steepestDescentDir g‖ ^ 2 ≤ 0`. -/
theorem steepestDescentVal_add_half_norm_sq_nonpos (g : ι → E) :
    steepestDescentVal g + (1 / 2 : ℝ) * ‖steepestDescentDir g‖ ^ 2 ≤ 0 := by
  rw [steepestDescentVal_apply]
  have hsq : 0 ≤ ‖steepestDescentDir g‖ ^ 2 := sq_nonneg _
  linarith

/-- Descent-value upper bound `steepestDescentVal g ≤ -(1 / 2) * ‖steepestDescentDir g‖ ^ 2`. -/
theorem steepestDescentVal_le_neg_half_norm_sq (g : ι → E) :
    steepestDescentVal g ≤ -(1 / 2 : ℝ) * ‖steepestDescentDir g‖ ^ 2 := by
  linarith [steepestDescentVal_add_half_norm_sq_nonpos g]

/-- Strict negativity `steepestDescentVal g < 0` whenever `steepestDescentDir g ≠ 0`. -/
theorem steepestDescentVal_neg_of_ne_zero {g : ι → E} (hd : steepestDescentDir g ≠ 0) :
    steepestDescentVal g < 0 := by
  have hsq : 0 < ‖steepestDescentDir g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  linarith [steepestDescentVal_le_neg_half_norm_sq g]

end EpigraphOptimality

section EpigraphKKT

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Karush–Kuhn–Tucker optimality predicate for the epigraph descent subproblem: multiplier
vector `lam : ι → ℝ` satisfies simplex normalization `∑ j, lam j = 1`, stationarity
`∑ j, lam j • g j + dStar = 0`, nonnegativity `∀ j, 0 ≤ lam j`, complementary slackness
`∀ j, lam j * (⟪g j, dStar⟫ - tStar) = 0`, and primal feasibility `∀ j, ⟪g j, dStar⟫ ≤ tStar`. -/
def IsEpigraphKKT (g : ι → E) (tStar : ℝ) (dStar : E) (lam : ι → ℝ) : Prop :=
  (∑ j, lam j = 1) ∧
    (∑ j, lam j • g j + dStar = 0) ∧
    (∀ j, 0 ≤ lam j) ∧
    (∀ j, lam j * (⟪g j, dStar⟫ - tStar) = 0) ∧
    (∀ j, ⟪g j, dStar⟫ ≤ tStar)

/-- Definitional equality for `IsEpigraphKKT`. -/
theorem isEpigraphKKT_def (g : ι → E) (tStar : ℝ) (dStar : E) (lam : ι → ℝ) :
    IsEpigraphKKT g tStar dStar lam =
      ((∑ j, lam j = 1) ∧
        (∑ j, lam j • g j + dStar = 0) ∧
        (∀ j, 0 ≤ lam j) ∧
        (∀ j, lam j * (⟪g j, dStar⟫ - tStar) = 0) ∧
        (∀ j, ⟪g j, dStar⟫ ≤ tStar)) := rfl

/-- Logical characterization of `IsEpigraphKKT`. -/
@[simp, grind =]
theorem isEpigraphKKT_iff {g : ι → E} {tStar : ℝ} {dStar : E} {lam : ι → ℝ} :
    IsEpigraphKKT g tStar dStar lam ↔
      (∑ j, lam j = 1) ∧
        (∑ j, lam j • g j + dStar = 0) ∧
        (∀ j, 0 ≤ lam j) ∧
        (∀ j, lam j * (⟪g j, dStar⟫ - tStar) = 0) ∧
        (∀ j, ⟪g j, dStar⟫ ≤ tStar) := Iff.rfl

/-- Simplex normalization projection from `IsEpigraphKKT`. -/
theorem IsEpigraphKKT.sum_eq_one {g : ι → E} {tStar : ℝ} {dStar : E} {lam : ι → ℝ}
    (h : IsEpigraphKKT g tStar dStar lam) : ∑ j, lam j = 1 := h.1

/-- Stationarity projection from `IsEpigraphKKT`. -/
theorem IsEpigraphKKT.stationarity {g : ι → E} {tStar : ℝ} {dStar : E} {lam : ι → ℝ}
    (h : IsEpigraphKKT g tStar dStar lam) : ∑ j, lam j • g j + dStar = 0 := h.2.1

/-- Multiplier nonnegativity projection from `IsEpigraphKKT`. -/
theorem IsEpigraphKKT.nonneg {g : ι → E} {tStar : ℝ} {dStar : E} {lam : ι → ℝ}
    (h : IsEpigraphKKT g tStar dStar lam) : ∀ j, 0 ≤ lam j := h.2.2.1

/-- Complementary slackness projection from `IsEpigraphKKT`. -/
theorem IsEpigraphKKT.complementary {g : ι → E} {tStar : ℝ} {dStar : E} {lam : ι → ℝ}
    (h : IsEpigraphKKT g tStar dStar lam) : ∀ j, lam j * (⟪g j, dStar⟫ - tStar) = 0 := h.2.2.2.1

/-- Primal feasibility projection from `IsEpigraphKKT`. -/
theorem IsEpigraphKKT.primal_feasible {g : ι → E} {tStar : ℝ} {dStar : E} {lam : ι → ℝ}
    (h : IsEpigraphKKT g tStar dStar lam) : ∀ j, ⟪g j, dStar⟫ ≤ tStar := h.2.2.2.2

/-- Explicit representation `dStar = -∑ j, lam j • g j` implied by KKT stationarity. -/
theorem IsEpigraphKKT.dStar_eq_neg_sum {g : ι → E} {tStar : ℝ} {dStar : E} {lam : ι → ℝ}
    (h : IsEpigraphKKT g tStar dStar lam) : dStar = -∑ j, lam j • g j :=
  eq_neg_of_add_eq_zero_right h.stationarity

/-- Optimal epigraph scalar identity `tStar = -‖dStar‖ ^ 2` implied by the KKT conditions. -/
theorem IsEpigraphKKT.tStar_eq_neg_norm_sq {g : ι → E} {tStar : ℝ} {dStar : E} {lam : ι → ℝ}
    (h : IsEpigraphKKT g tStar dStar lam) : tStar = -‖dStar‖ ^ 2 := by
  have hsum_comp : ∑ j, lam j * (⟪g j, dStar⟫ - tStar) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ h.complementary j
  have hsplit : ∑ j, lam j * (⟪g j, dStar⟫ - tStar) =
      (∑ j, lam j * ⟪g j, dStar⟫) - (∑ j, lam j) * tStar := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have hinner : ∑ j, lam j * ⟪g j, dStar⟫ = -‖dStar‖ ^ 2 := by
    calc
      ∑ j, lam j * ⟪g j, dStar⟫
          = ∑ j, ⟪lam j • g j, dStar⟫ :=
            Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_left (g j) dStar (lam j)).symm
      _ = ⟪∑ j, lam j • g j, dStar⟫ := (sum_inner Finset.univ (fun j ↦ lam j • g j) dStar).symm
      _ = ⟪-dStar, dStar⟫ := by rw [eq_neg_of_add_eq_zero_left h.stationarity]
      _ = -‖dStar‖ ^ 2 := by rw [inner_neg_left, real_inner_self_eq_norm_sq]
  rw [hsplit, hinner, h.sum_eq_one, one_mul] at hsum_comp
  linarith

/-- **Necessary and sufficient KKT theorem** for the epigraph descent subproblem: a pair `p : ℝ × E`
is feasible and minimizes `epigraphSubObj` on `epigraphSubFeasible g` if and only if there exists
a multiplier vector `lam : ι → ℝ` satisfying `IsEpigraphKKT g p.1 p.2 lam`. -/
theorem isMinOn_epigraphSubObj_iff_exists_kkt [Nonempty ι] {g : ι → E} {p : ℝ × E} :
    (p ∈ epigraphSubFeasible g ∧ IsMinOn epigraphSubObj (epigraphSubFeasible g) p) ↔
      ∃ lam : ι → ℝ, IsEpigraphKKT g p.1 p.2 lam := by
  constructor
  · intro hp
    have hpair := isMinOn_epigraphSubObj_iff.mp hp
    have hp1 : p.1 = steepestDescentVal g := congrArg Prod.fst hpair
    have hp2 : p.2 = steepestDescentDir g := congrArg Prod.snd hpair
    obtain ⟨lam, hlam_nn, hlam_sum, hdir, -⟩ := exists_simplex_steepestDescentDir g
    have hstat : ∑ j, lam j • g j + p.2 = 0 := by
      rw [hp2, hdir, add_neg_cancel]
    have hfeas : ∀ j, ⟪g j, p.2⟫ ≤ p.1 := fun j ↦ by
      rw [hp1, hp2, steepestDescentVal_apply]
      exact inner_le_neg_norm_sq_steepestDescentDir g j
    have hsum_zero : ∑ j, lam j * (⟪g j, p.2⟫ - p.1) = 0 := by
      calc
        ∑ j, lam j * (⟪g j, p.2⟫ - p.1)
            = (∑ j, lam j * ⟪g j, p.2⟫) - (∑ j, lam j) * p.1 := by
              simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = ⟪∑ j, lam j • g j, p.2⟫ - 1 * p.1 := by
              rw [hlam_sum, sum_inner]
              congr 1
              exact Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_left (g j) p.2 (lam j)).symm
        _ = ⟪-p.2, p.2⟫ - p.1 := by
              have hneg : ∑ j, lam j • g j = -p.2 := eq_neg_of_add_eq_zero_left hstat
              rw [hneg, one_mul]
        _ = -‖p.2‖ ^ 2 - (-‖p.2‖ ^ 2) := by
              rw [inner_neg_left, real_inner_self_eq_norm_sq, hp1, hp2, steepestDescentVal_apply]
        _ = 0 := by ring
    have hcomp : ∀ j, lam j * (⟪g j, p.2⟫ - p.1) = 0 := by
      have hneg_sum : ∑ j, -(lam j * (⟪g j, p.2⟫ - p.1)) = 0 := by
        rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
      have hneg_nn : ∀ j ∈ Finset.univ, 0 ≤ -(lam j * (⟪g j, p.2⟫ - p.1)) := fun j _ ↦
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hlam_nn j) (sub_nonpos.mpr (hfeas j)))
      intro j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg hneg_nn).mp hneg_sum j (Finset.mem_univ j)
      exact neg_eq_zero.mp hj
    exact ⟨lam, hlam_sum, hstat, hlam_nn, hcomp, hfeas⟩
  · rintro ⟨lam, hkkt⟩
    rw [isMinOn_epigraphSubObj_iff]
    have hdir : steepestDescentDir g = p.2 := by
      rw [steepestDescentDir_eq_iff]
      refine ⟨mem_convexHull_range_iff_simplex.mpr ⟨lam, hkkt.nonneg, hkkt.sum_eq_one, ?_⟩, ?_⟩
      · exact neg_eq_iff_eq_neg.mpr hkkt.dStar_eq_neg_sum
      · intro j
        rw [← hkkt.tStar_eq_neg_norm_sq]
        exact hkkt.primal_feasible j
    have ht : p.1 = steepestDescentVal g := by
      rw [hkkt.tStar_eq_neg_norm_sq, steepestDescentVal_apply, hdir]
    exact Prod.ext ht hdir.symm

end EpigraphKKT

end EpigraphSubproblem

/-! ### Concrete `EuclideanSpace ℝ (Fin 2)` KKT benchmark checks -/

section KKTBenchmarks

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, mul_comm]

/-- Concrete non-degenerate `EuclideanSpace ℝ (Fin 2)` benchmark for `IsEpigraphKKT` with both
constraints active: gradients `(1, 1)` and `(1, -1)` admit KKT triple `(-1, (-1, 0), (1/2, 1/2))`,
uniquely solving the epigraph descent subproblem. -/
theorem epigraphKKT_active_benchmark :
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 1], WithLp.toLp 2 ![(1 : ℝ), -1]]
    let dStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 0]
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    IsEpigraphKKT g (-1) dStar lam ∧
      ((-1 : ℝ), dStar) ∈ epigraphSubFeasible g ∧
      IsMinOn epigraphSubObj (epigraphSubFeasible g) (-1, dStar) ∧
      steepestDescentVal g = -1 ∧
      steepestDescentDir g = dStar := by
  intro g dStar lam
  have hkkt : IsEpigraphKKT g (-1) dStar lam := by
    refine isEpigraphKKT_iff.mpr ⟨?_, ?_, fun j ↦ ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_two]; simp [lam]; norm_num
    · ext k
      rw [PiLp.add_apply, Fin.sum_univ_two]
      fin_cases k <;> simp [g, dStar, lam]
      norm_num
    · fin_cases j <;> simp [lam]
    · intro j
      rw [inner_fin2]
      fin_cases j <;> simp [g, dStar, lam]
    · intro j
      rw [inner_fin2]
      fin_cases j <;> simp [g, dStar]
  have hmin := (isMinOn_epigraphSubObj_iff_exists_kkt (g := g) (p := (-1, dStar))).mpr ⟨lam, hkkt⟩
  have hpair := isMinOn_epigraphSubObj_iff.mp hmin
  exact ⟨hkkt, hmin.1, hmin.2, (congrArg Prod.fst hpair).symm, (congrArg Prod.snd hpair).symm⟩

/-- Concrete asymmetric `EuclideanSpace ℝ (Fin 2)` benchmark for `IsEpigraphKKT` exercising
complementary slackness with one active constraint (`lam 0 = 1`) and one strictly inactive
constraint (`lam 1 = 0`, `⟪g 1, dStar⟫ = -2 < -1`). -/
theorem epigraphKKT_inactive_benchmark :
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(2 : ℝ), 1]]
    let dStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 0]
    let lam : Fin 2 → ℝ := ![1, 0]
    IsEpigraphKKT g (-1) dStar lam ∧
      ⟪g 1, dStar⟫ < (-1 : ℝ) ∧
      ((-1 : ℝ), dStar) ∈ epigraphSubFeasible g ∧
      IsMinOn epigraphSubObj (epigraphSubFeasible g) (-1, dStar) := by
  intro g dStar lam
  have hin1 : ⟪g 1, dStar⟫ = -2 := by
    rw [inner_fin2]; simp [g, dStar]
  have hkkt : IsEpigraphKKT g (-1) dStar lam := by
    refine isEpigraphKKT_iff.mpr ⟨?_, ?_, fun j ↦ ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_two]; simp [lam]
    · ext k
      rw [PiLp.add_apply, Fin.sum_univ_two]
      fin_cases k <;> simp [g, dStar, lam]
    · fin_cases j <;> simp [lam]
    · intro j
      rw [inner_fin2]
      fin_cases j <;> simp [g, dStar, lam]
    · intro j
      rw [inner_fin2]
      fin_cases j <;> simp [g, dStar]
  have hmin := (isMinOn_epigraphSubObj_iff_exists_kkt (g := g) (p := (-1, dStar))).mpr ⟨lam, hkkt⟩
  exact ⟨hkkt, by linarith, hmin.1, hmin.2⟩

/-- Negative `EuclideanSpace ℝ (Fin 2)` benchmark for `IsEpigraphKKT`: at the non-critical family
`[(1, 1), (1, -1)]`, the zero pair `(0, 0)` fails the KKT stationarity condition. -/
theorem not_epigraphKKT_nonstationary_benchmark :
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 1], WithLp.toLp 2 ![(1 : ℝ), -1]]
    ¬ IsEpigraphKKT g 0 (0 : EuclideanSpace ℝ (Fin 2)) ![1 / 2, 1 / 2] := by
  intro g hkkt
  have hstat := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hkkt.stationarity
  rw [PiLp.add_apply, Fin.sum_univ_two] at hstat
  simp [g] at hstat

end KKTBenchmarks

end Papers.arxiv_2507_07674

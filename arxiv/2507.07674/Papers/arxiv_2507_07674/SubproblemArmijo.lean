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

public import Papers.arxiv_2507_07674.Criticality
public import Papers.arxiv_2507_07674.EpigraphSubproblem
public import Papers.arxiv_2507_07674.FractionalTaylor

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Smoothed Caputo Steepest-Descent Subproblem and Criticality (`arxiv-2507.07674`)

This module formalizes the Section 3 smoothed Caputo fractional steepest-descent subproblems
$P_1(x)$ and $SP_1(x)$ and criticality analysis from Barsha Shaw and Md Abu Talhamainuddin Ansary,
*An Adaptive Order Caputo Fractional Gradient Descent Method for Multi-objective Optimization
Problems* (`arXiv:2507.07674v1`):

- **Smoothed Caputo fractional subproblem (`P₁(x)` and `SP₁(x)`)**: `moaocfgdGradFamily`,
  `moaocfgdDir`, `moaocfgdVal`, unique optimality for both the minimax subproblem and its epigraph
  reformulation (`isMinOn_steepestDescentSubObj_moaocfgd_iff`,
  `isMinOn_epigraphSubObj_moaocfgd_iff`), KKT optimality (`exists_isEpigraphKKT_moaocfgd`), and
  strict descent bounds (`moaocfgdVal_add_half_norm_sq_nonpos`, `moaocfgdVal_lt_zero_of_ne_zero`).
- **Criticality analysis and compiling counterexample**: `lemma3_1_counterexample` refuting both
  implications between classical Pareto criticality and `moaocfgdDir = 0` at generic `(α, β)` on a
  smooth strongly convex scalar quadratic, paired with three sharp characterizations:
  1. Fractional Gordan/convex-hull criticality
     (`moaocfgd_epigraph_opt_eq_zero_iff_fractionalCritical`,
     `moaocfgdDir_eq_zero_iff_mem_convexHull`);
  2. Exact equivalence with classical Pareto criticality of the diagonal Tikhonov-regularized
     quadratic objective (`moaocfgdDir_quadratic_eq_zero_iff_isParetoCritical_diagTikhonov`);
  3. Exact equivalence with classical Pareto criticality of the unregularized quadratic objective
     when `tikhonovWeight α β = 0` (`moaocfgdDir_quadratic_eq_zero_iff_isParetoCritical`).

## Main declarations

- `Papers.arxiv_2507_07674.moaocfgdGradFamily`,
  `Papers.arxiv_2507_07674.moaocfgdDir`,
  `Papers.arxiv_2507_07674.moaocfgdVal`,
  `Papers.arxiv_2507_07674.moaocfgdVal_eq_neg_norm_sq`,
  `Papers.arxiv_2507_07674.isMinOn_steepestDescentSubObj_moaocfgd_iff`,
  `Papers.arxiv_2507_07674.isMinOn_epigraphSubObj_moaocfgd_iff`,
  `Papers.arxiv_2507_07674.exists_isEpigraphKKT_moaocfgd`,
  `Papers.arxiv_2507_07674.moaocfgdVal_add_half_norm_sq_nonpos`,
  `Papers.arxiv_2507_07674.moaocfgdVal_lt_zero_of_ne_zero`.
- `Papers.arxiv_2507_07674.lemma3_1_counterexample`,
  `Papers.arxiv_2507_07674.moaocfgdDir_eq_zero_iff_mem_convexHull`,
  `Papers.arxiv_2507_07674.moaocfgdDir_eq_zero_iff_forall_sup'_inner_nonneg`,
  `Papers.arxiv_2507_07674.moaocfgd_epigraph_opt_eq_zero_iff_fractionalCritical`,
  `Papers.arxiv_2507_07674.moaocfgdDir_quadratic_eq_zero_iff_isParetoCritical_diagTikhonov`,
  `Papers.arxiv_2507_07674.moaocfgdDir_quadratic_eq_zero_iff_isParetoCritical`.

## Source correspondence

Anchored to `AOCFGD.tex` (`arXiv:2507.07674v1`, Section 3,
lines 149–209):

- Section 3 (`\label{sec3}`), subproblems $P_1(x)$ and $SP_1(x)$, KKT conditions `\label{kkt1}`,
  `\label{eq3.5}`, `\label{kkt3}`, `\label{feas_kkt}`, `\label{d}`, and descent bounds
  (lines 150–177): `moaocfgdGradFamily`, `moaocfgdDir`, `moaocfgdVal`,
  `moaocfgdVal_eq_neg_norm_sq`, `isMinOn_steepestDescentSubObj_moaocfgd_iff`,
  `isMinOn_epigraphSubObj_moaocfgd_iff`, `exists_isEpigraphKKT_moaocfgd`,
  `moaocfgdVal_add_half_norm_sq_nonpos`, `moaocfgdVal_lt_zero_of_ne_zero`.
- Section 3, Lemma 3.1 (`\label{lemma 3.1}`, lines 178–209): `lemma3_1_counterexample`,
  `moaocfgdDir_eq_zero_iff_mem_convexHull`,
  `moaocfgdDir_eq_zero_iff_forall_sup'_inner_nonneg`,
  `moaocfgd_epigraph_opt_eq_zero_iff_fractionalCritical`,
  `moaocfgdDir_quadratic_eq_zero_iff_isParetoCritical_diagTikhonov`,
  `moaocfgdDir_quadratic_eq_zero_iff_isParetoCritical`.

-/

@[expose] public section

namespace Papers.arxiv_2507_07674

open Multiobjective
open scoped RealInnerProductSpace

/-! ### Smoothed Caputo fractional subproblems `P₁(x)` and `SP₁(x)` -/

section Subproblem

section GradFamily

variable {d ι : Type*} [DecidableEq d]

/-- Family of normalized smoothed Caputo fractional gradients
`j ↦ smoothedCaputoGrad α β c (fun y ↦ J y j) x` of the coordinate objectives of `J` at `x`. -/
noncomputable def moaocfgdGradFamily (α β : ℝ) (c : EuclideanSpace ℝ d)
    (J : EuclideanSpace ℝ d → ι → ℝ) (x : EuclideanSpace ℝ d) (j : ι) : EuclideanSpace ℝ d :=
  smoothedCaputoGrad α β c (fun y ↦ J y j) x

/-- Definitional equality for `moaocfgdGradFamily`. -/
theorem moaocfgdGradFamily_def (α β : ℝ) (c : EuclideanSpace ℝ d)
    (J : EuclideanSpace ℝ d → ι → ℝ) (x : EuclideanSpace ℝ d) :
    moaocfgdGradFamily α β c J x =
      fun j ↦ smoothedCaputoGrad α β c (fun y ↦ J y j) x := rfl

/-- Coordinatewise evaluation of `moaocfgdGradFamily`. -/
@[simp, grind =]
theorem moaocfgdGradFamily_apply (α β : ℝ) (c : EuclideanSpace ℝ d)
    (J : EuclideanSpace ℝ d → ι → ℝ) (x : EuclideanSpace ℝ d) (j : ι) :
    moaocfgdGradFamily α β c J x j =
      smoothedCaputoGrad α β c (fun y ↦ J y j) x := rfl

end GradFamily

section OptimalDirectionAndValue

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [Nonempty ι]

/-- Smoothed Caputo fractional steepest-descent direction `d(x)` obtained by solving the quadratic
minimax subproblem for `moaocfgdGradFamily α β c J x`. -/
noncomputable def moaocfgdDir (α β : ℝ) (c : EuclideanSpace ℝ d)
    (J : EuclideanSpace ℝ d → ι → ℝ) (x : EuclideanSpace ℝ d) : EuclideanSpace ℝ d :=
  steepestDescentDir (moaocfgdGradFamily α β c J x)

/-- Definitional equality for `moaocfgdDir`. -/
theorem moaocfgdDir_def (α β : ℝ) (c : EuclideanSpace ℝ d)
    (J : EuclideanSpace ℝ d → ι → ℝ) (x : EuclideanSpace ℝ d) :
    moaocfgdDir α β c J x = steepestDescentDir (moaocfgdGradFamily α β c J x) := rfl

/-- Optimal epigraph scalar `t(x)` of the smoothed Caputo fractional subproblem at `x`. -/
noncomputable def moaocfgdVal (α β : ℝ) (c : EuclideanSpace ℝ d)
    (J : EuclideanSpace ℝ d → ι → ℝ) (x : EuclideanSpace ℝ d) : ℝ :=
  steepestDescentVal (moaocfgdGradFamily α β c J x)

/-- Definitional equality for `moaocfgdVal`. -/
theorem moaocfgdVal_def (α β : ℝ) (c : EuclideanSpace ℝ d)
    (J : EuclideanSpace ℝ d → ι → ℝ) (x : EuclideanSpace ℝ d) :
    moaocfgdVal α β c J x = steepestDescentVal (moaocfgdGradFamily α β c J x) := rfl

/-- Exact norm-square identity `moaocfgdVal α β c J x = -‖moaocfgdDir α β c J x‖ ^ 2`. -/
theorem moaocfgdVal_eq_neg_norm_sq (α β : ℝ) (c : EuclideanSpace ℝ d)
    (J : EuclideanSpace ℝ d → ι → ℝ) (x : EuclideanSpace ℝ d) :
    moaocfgdVal α β c J x = -‖moaocfgdDir α β c J x‖ ^ 2 := by
  rw [moaocfgdVal_def, steepestDescentVal_apply, moaocfgdDir_def]

/-- Unique global optimality of `moaocfgdDir α β c J x` for the minimax quadratic subproblem
objective `steepestDescentSubObj (moaocfgdGradFamily α β c J x)`. -/
theorem isMinOn_steepestDescentSubObj_moaocfgd_iff {α β : ℝ} {c : EuclideanSpace ℝ d}
    {J : EuclideanSpace ℝ d → ι → ℝ} {x v : EuclideanSpace ℝ d} :
    IsMinOn (steepestDescentSubObj (moaocfgdGradFamily α β c J x)) Set.univ v ↔
      v = moaocfgdDir α β c J x := by
  rw [isMinOn_steepestDescentSubObj_iff, moaocfgdDir_def]

/-- Feasibility of `(moaocfgdVal α β c J x, moaocfgdDir α β c J x)` for the epigraph subproblem. -/
theorem moaocfgdPair_mem_epigraphSubFeasible (α β : ℝ) (c : EuclideanSpace ℝ d)
    (J : EuclideanSpace ℝ d → ι → ℝ) (x : EuclideanSpace ℝ d) :
    (moaocfgdVal α β c J x, moaocfgdDir α β c J x) ∈
      epigraphSubFeasible (moaocfgdGradFamily α β c J x) := by
  rw [moaocfgdVal_def, moaocfgdDir_def]
  exact steepestDescentPair_mem_epigraphSubFeasible (moaocfgdGradFamily α β c J x)

/-- Exact optimality and uniqueness characterization for the smoothed Caputo epigraph subproblem:
`p` is feasible and minimizes `epigraphSubObj` over
`epigraphSubFeasible (moaocfgdGradFamily α β c J x)` if and only if
`p = (moaocfgdVal α β c J x, moaocfgdDir α β c J x)`. -/
theorem isMinOn_epigraphSubObj_moaocfgd_iff {α β : ℝ} {c : EuclideanSpace ℝ d}
    {J : EuclideanSpace ℝ d → ι → ℝ} {x : EuclideanSpace ℝ d}
    {p : ℝ × EuclideanSpace ℝ d} :
    (p ∈ epigraphSubFeasible (moaocfgdGradFamily α β c J x) ∧
        IsMinOn epigraphSubObj (epigraphSubFeasible (moaocfgdGradFamily α β c J x)) p) ↔
      p = (moaocfgdVal α β c J x, moaocfgdDir α β c J x) := by
  rw [isMinOn_epigraphSubObj_iff, moaocfgdVal_def, moaocfgdDir_def]

/-- Existence of Karush–Kuhn–Tucker multipliers `lam : ι → ℝ` certifying optimality of
`(moaocfgdVal α β c J x, moaocfgdDir α β c J x)` for the smoothed Caputo epigraph subproblem. -/
theorem exists_isEpigraphKKT_moaocfgd (α β : ℝ) (c : EuclideanSpace ℝ d)
    (J : EuclideanSpace ℝ d → ι → ℝ) (x : EuclideanSpace ℝ d) :
    ∃ lam : ι → ℝ,
      IsEpigraphKKT (moaocfgdGradFamily α β c J x)
        (moaocfgdVal α β c J x) (moaocfgdDir α β c J x) lam :=
  isMinOn_epigraphSubObj_iff_exists_kkt.mp (isMinOn_epigraphSubObj_moaocfgd_iff.mpr rfl)

/-- Primal epigraph bound `⟪moaocfgdGradFamily α β c J x j, moaocfgdDir α β c J x⟫ ≤
moaocfgdVal α β c J x` for every criterion `j : ι`. -/
theorem inner_moaocfgdGradFamily_le_moaocfgdVal (α β : ℝ) (c : EuclideanSpace ℝ d)
    (J : EuclideanSpace ℝ d → ι → ℝ) (x : EuclideanSpace ℝ d) (j : ι) :
    ⟪moaocfgdGradFamily α β c J x j, moaocfgdDir α β c J x⟫ ≤ moaocfgdVal α β c J x := by
  rw [moaocfgdVal_eq_neg_norm_sq, moaocfgdDir_def]
  exact inner_le_neg_norm_sq_steepestDescentDir (moaocfgdGradFamily α β c J x) j

/-- Nonpositivity of the optimal epigraph objective value
`moaocfgdVal α β c J x + (1 / 2) * ‖moaocfgdDir α β c J x‖ ^ 2 ≤ 0`. -/
theorem moaocfgdVal_add_half_norm_sq_nonpos (α β : ℝ) (c : EuclideanSpace ℝ d)
    (J : EuclideanSpace ℝ d → ι → ℝ) (x : EuclideanSpace ℝ d) :
    moaocfgdVal α β c J x + (1 / 2 : ℝ) * ‖moaocfgdDir α β c J x‖ ^ 2 ≤ 0 := by
  rw [moaocfgdVal_def, moaocfgdDir_def]
  exact steepestDescentVal_add_half_norm_sq_nonpos (moaocfgdGradFamily α β c J x)

/-- Whenever `moaocfgdDir α β c J x ≠ 0`, the optimal epigraph scalar satisfies
`moaocfgdVal α β c J x ≤ -(1 / 2) * ‖moaocfgdDir α β c J x‖ ^ 2` and is strictly negative. -/
theorem moaocfgdVal_lt_zero_of_ne_zero {α β : ℝ} {c : EuclideanSpace ℝ d}
    {J : EuclideanSpace ℝ d → ι → ℝ} {x : EuclideanSpace ℝ d}
    (hd : moaocfgdDir α β c J x ≠ 0) :
    moaocfgdVal α β c J x ≤ -(1 / 2 : ℝ) * ‖moaocfgdDir α β c J x‖ ^ 2 ∧
      moaocfgdVal α β c J x < 0 := by
  rw [moaocfgdDir_def] at hd
  rw [moaocfgdVal_def, moaocfgdDir_def]
  exact ⟨steepestDescentVal_le_neg_half_norm_sq (moaocfgdGradFamily α β c J x),
    steepestDescentVal_neg_of_ne_zero hd⟩

end OptimalDirectionAndValue

end Subproblem

/-! ### Criticality characterizations and one-dimensional quadratic counterexample -/

section Criticality

/-! #### Private helpers for the one-dimensional shifted quadratic benchmark -/

private lemma steepestDescentDir_const {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] [Nonempty ι] (u : E) :
    steepestDescentDir (fun _ : ι ↦ u) = -u := by
  rw [steepestDescentDir_eq_iff]
  refine ⟨?_, fun _ ↦ ?_⟩
  · rw [neg_neg]
    exact subset_convexHull ℝ _ ⟨Classical.arbitrary ι, rfl⟩
  · rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]

private lemma shiftedQuad_eq_quadraticTaylorObj (x : EuclideanSpace ℝ (Fin 1)) :
    (1 / 2 : ℝ) * (x 0 - 1) ^ 2 =
      quadraticTaylorObj 0 (1 / 2)
        (WithLp.toLp 2 ![(-1 : ℝ)]) (1 : Matrix (Fin 1) (Fin 1) ℝ) x := by
  rw [quadraticTaylorObj_def, sub_zero,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, dotProduct, Fin.sum_univ_one, Fin.sum_univ_one,
    Matrix.toLpLin_apply, Matrix.one_mulVec]
  simp only [Fin.isValue, Matrix.cons_val_zero]
  ring

private lemma continuous_shiftedQuad :
    Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (x 0 - 1) ^ 2) :=
  continuous_const.mul (((PiLp.continuous_apply 2 _ 0).sub continuous_const).pow 2)

private lemma hasFDerivAt_shiftedQuad (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0 - 1) ^ 2)
      (innerSL ℝ (WithLp.toLp 2 ![x 0 - 1])) x := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0 - 1) ^ 2) =
      quadraticTaylorObj 0 (1 / 2)
        (WithLp.toLp 2 ![(-1 : ℝ)]) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext y
    exact shiftedQuad_eq_quadraticTaylorObj y
  have hgrad : (WithLp.toLp 2 ![(-1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) +
      (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (x - 0) =
      WithLp.toLp 2 ![x 0 - 1] := by
    ext i
    fin_cases i
    rw [PiLp.add_apply, sub_zero, Matrix.toLpLin_apply, Matrix.one_mulVec]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    ring
  rw [hfun, ← hgrad]
  exact hasFDerivAt_quadraticTaylorObj Matrix.isSymm_one

private lemma isParetoCritical_shiftedQuad_iff (x : EuclideanSpace ℝ (Fin 1)) :
    IsParetoCritical
        (fun (y : EuclideanSpace ℝ (Fin 1)) (_ : Fin 1) ↦ (1 / 2 : ℝ) * (y 0 - 1) ^ 2) x ↔
      x 0 = 1 := by
  constructor
  · intro hcrit
    obtain ⟨w, _, hw_sum, hw0⟩ := isParetoCritical_iff.mp hcrit
    rw [Fin.sum_univ_one] at hw_sum hw0
    rw [hw_sum, one_smul, (hasFDerivAt_shiftedQuad x).fderiv] at hw0
    have hval := DFunLike.congr_fun hw0 (WithLp.toLp 2 ![(1 : ℝ)])
    rw [innerSL_apply_apply, zero_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one] at hval
    simp only [Fin.isValue, Matrix.cons_val_zero] at hval
    linarith
  · intro hx
    refine isParetoCritical_iff.mpr ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, ?_⟩
    rw [Fin.sum_univ_one, one_smul, (hasFDerivAt_shiftedQuad x).fderiv]
    have hvec : (WithLp.toLp 2 ![x 0 - 1] : EuclideanSpace ℝ (Fin 1)) = 0 := by
      ext i
      fin_cases i
      simp [hx]
    rw [hvec, map_zero]

private lemma moaocfgdDir_shiftedQuad_eq {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ≠ 0) :
    moaocfgdDir (1 / 2) 1 0
        (fun (y : EuclideanSpace ℝ (Fin 1)) (_ : Fin 1) ↦ (1 / 2 : ℝ) * (y 0 - 1) ^ 2) x =
      WithLp.toLp 2 ![1 - (5 / 3 : ℝ) * x 0] := by
  let J : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun y _ ↦ (1 / 2 : ℝ) * (y 0 - 1) ^ 2
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ J y 0) =
      quadraticTaylorObj 0 (1 / 2)
        (WithLp.toLp 2 ![(-1 : ℝ)]) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext y
    exact shiftedQuad_eq_quadraticTaylorObj y
  have hx' : ∀ i : Fin 1, x i ≠ (0 : EuclideanSpace ℝ (Fin 1)) i := by
    intro i
    fin_cases i
    simpa using hx
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hgrad : smoothedCaputoGrad (1 / 2) 1 0 (fun y ↦ J y 0) x =
      WithLp.toLp 2 ![(5 / 3 : ℝ) * x 0 - 1] := by
    rw [hfun, smoothedCaputoGrad_quadraticTaylorObj Matrix.isSymm_one hα hx']
    ext i
    fin_cases i
    rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sub_zero,
      Matrix.toLpLin_apply, Matrix.one_mulVec, Matrix.toLpLin_apply,
      tikhonovWeight_def]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.mulVec_diagonal,
      Matrix.diag_one, Pi.one_apply]
    ring
  have hfam : moaocfgdGradFamily (1 / 2) 1 0 J x =
      fun _ : Fin 1 ↦ WithLp.toLp 2 ![(5 / 3 : ℝ) * x 0 - 1] := by
    ext j i
    fin_cases j
    rw [moaocfgdGradFamily_apply, hgrad]
  change moaocfgdDir (1 / 2) 1 0 J x = _
  rw [moaocfgdDir_def, hfam, steepestDescentDir_const]
  ext i
  fin_cases i
  simp only [Fin.zero_eta, Fin.isValue, PiLp.neg_apply, Matrix.cons_val_zero]
  ring

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` with `ι = Fin 1`, smooth convex quadratic
objective `J x j = (1 / 2) * (x 0 - 1) ^ 2`, anchor `c = 0`, fractional order `α = 1 / 2`, and
smoothing parameter `β = 1`, refuting both directions of equivalence between classical
`IsParetoCritical J x` and `moaocfgdDir (1 / 2) 1 c J x = 0`:
1. Every coordinate objective is continuous;
2. At `x₁ = (1)`, `x₁ 0 ≠ c 0`, `(moaocfgdVal, moaocfgdDir)` uniquely solves the epigraph
   subproblem, and `IsParetoCritical J x₁` holds, yet `moaocfgdDir (1 / 2) 1 c J x₁ = (-2 / 3) ≠ 0`;
3. At `x₂ = (3 / 5)`, `x₂ 0 ≠ c 0`, `(moaocfgdVal, moaocfgdDir)` uniquely solves the epigraph
   subproblem, and `moaocfgdDir (1 / 2) 1 c J x₂ = 0`, yet `¬ IsParetoCritical J x₂`. -/
theorem lemma3_1_counterexample :
    let J : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun x _ ↦ (1 / 2 : ℝ) * (x 0 - 1) ^ 2
    let c : EuclideanSpace ℝ (Fin 1) := 0
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
    let x₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(3 / 5 : ℝ)]
    (∀ j, Continuous (fun y ↦ J y j)) ∧
      (∀ i, x₁ i ≠ c i) ∧
      (∀ p : ℝ × EuclideanSpace ℝ (Fin 1),
        (p ∈ epigraphSubFeasible (moaocfgdGradFamily (1 / 2) 1 c J x₁) ∧
          IsMinOn epigraphSubObj (epigraphSubFeasible (moaocfgdGradFamily (1 / 2) 1 c J x₁)) p) ↔
        p = (moaocfgdVal (1 / 2) 1 c J x₁, moaocfgdDir (1 / 2) 1 c J x₁)) ∧
      IsParetoCritical J x₁ ∧
      moaocfgdDir (1 / 2) 1 c J x₁ = WithLp.toLp 2 ![(-2 / 3 : ℝ)] ∧
      moaocfgdDir (1 / 2) 1 c J x₁ ≠ 0 ∧
      (∀ i, x₂ i ≠ c i) ∧
      (∀ p : ℝ × EuclideanSpace ℝ (Fin 1),
        (p ∈ epigraphSubFeasible (moaocfgdGradFamily (1 / 2) 1 c J x₂) ∧
          IsMinOn epigraphSubObj (epigraphSubFeasible (moaocfgdGradFamily (1 / 2) 1 c J x₂)) p) ↔
        p = (moaocfgdVal (1 / 2) 1 c J x₂, moaocfgdDir (1 / 2) 1 c J x₂)) ∧
      moaocfgdDir (1 / 2) 1 c J x₂ = 0 ∧
      ¬ IsParetoCritical J x₂ := by
  intro J c x₁ x₂
  have hx₁_ne : x₁ 0 ≠ 0 := by simp [x₁]
  have hx₂_ne : x₂ 0 ≠ 0 := by simp [x₂]
  have hd₁ : moaocfgdDir (1 / 2) 1 c J x₁ = WithLp.toLp 2 ![(-2 / 3 : ℝ)] := by
    rw [show c = 0 from rfl, moaocfgdDir_shiftedQuad_eq hx₁_ne]
    ext i
    fin_cases i
    simp [x₁]
    norm_num
  have hd₁_ne : moaocfgdDir (1 / 2) 1 c J x₁ ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hd₁.symm.trans h0)
    simp at hcoord
  have hd₂ : moaocfgdDir (1 / 2) 1 c J x₂ = 0 := by
    rw [show c = 0 from rfl, moaocfgdDir_shiftedQuad_eq hx₂_ne]
    ext i
    fin_cases i
    simp [x₂]
  refine ⟨fun _ ↦ continuous_shiftedQuad,
    fun i ↦ by fin_cases i; simpa [c] using hx₁_ne,
    fun _ ↦ isMinOn_epigraphSubObj_moaocfgd_iff,
    (isParetoCritical_shiftedQuad_iff x₁).mpr (by simp [x₁]),
    hd₁, hd₁_ne,
    fun i ↦ by fin_cases i; simpa [c] using hx₂_ne,
    fun _ ↦ isMinOn_epigraphSubObj_moaocfgd_iff,
    hd₂, ?_⟩
  rw [isParetoCritical_shiftedQuad_iff]
  change (3 / 5 : ℝ) ≠ 1
  norm_num

/-! #### Repaired criticality characterizations -/

section RepairedCriticality

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [Nonempty ι]

/-- Convex-hull fractional criticality characterization: `moaocfgdDir α β c J x = 0` if and only if
`0` lies in the convex hull of the smoothed Caputo gradient family
`Set.range (moaocfgdGradFamily α β c J x)`. -/
theorem moaocfgdDir_eq_zero_iff_mem_convexHull (α β : ℝ) (c : EuclideanSpace ℝ d)
    (J : EuclideanSpace ℝ d → ι → ℝ) (x : EuclideanSpace ℝ d) :
    moaocfgdDir α β c J x = 0 ↔
      (0 : EuclideanSpace ℝ d) ∈ convexHull ℝ (Set.range (moaocfgdGradFamily α β c J x)) := by
  rw [moaocfgdDir_def, steepestDescentDir_eq_zero_iff]

/-- Minimax fractional criticality characterization: `moaocfgdDir α β c J x = 0` if and only if
every direction `v` satisfies `0 ≤ sup' j, ⟪moaocfgdGradFamily α β c J x j, v⟫`. -/
theorem moaocfgdDir_eq_zero_iff_forall_sup'_inner_nonneg (α β : ℝ) (c : EuclideanSpace ℝ d)
    (J : EuclideanSpace ℝ d → ι → ℝ) (x : EuclideanSpace ℝ d) :
    moaocfgdDir α β c J x = 0 ↔
      ∀ v : EuclideanSpace ℝ d,
        0 ≤ Finset.univ.sup' Finset.univ_nonempty
          fun j ↦ ⟪moaocfgdGradFamily α β c J x j, v⟫ := by
  rw [moaocfgdDir_eq_zero_iff_mem_convexHull,
    zero_mem_convexHull_range_iff_forall_sup'_inner_nonneg]

/-- Minimax fractional criticality characterization for any optimal solution `p` of the smoothed
Caputo epigraph subproblem: `p.2 = 0` if and only if every direction `v` satisfies
`0 ≤ sup' j, ⟪moaocfgdGradFamily α β c J x j, v⟫`. -/
theorem moaocfgd_epigraph_opt_eq_zero_iff_fractionalCritical {α β : ℝ}
    {c : EuclideanSpace ℝ d} {J : EuclideanSpace ℝ d → ι → ℝ} {x : EuclideanSpace ℝ d}
    {p : ℝ × EuclideanSpace ℝ d}
    (hp_feas : p ∈ epigraphSubFeasible (moaocfgdGradFamily α β c J x))
    (hp_min : IsMinOn epigraphSubObj (epigraphSubFeasible (moaocfgdGradFamily α β c J x)) p) :
    p.2 = 0 ↔
      ∀ v : EuclideanSpace ℝ d,
        0 ≤ Finset.univ.sup' Finset.univ_nonempty
          fun j ↦ ⟪moaocfgdGradFamily α β c J x j, v⟫ := by
  have hp2 : p.2 = moaocfgdDir α β c J x :=
    congrArg Prod.snd (isMinOn_epigraphSubObj_moaocfgd_iff.mp ⟨hp_feas, hp_min⟩)
  rw [hp2, moaocfgdDir_eq_zero_iff_forall_sup'_inner_nonneg]

/-- **Tikhonov-regularized Pareto criticality equivalence**: for symmetric Hessians `H j`,
`α ∈ (0, 1)`, `β : ℝ`, and `∀ i, x i ≠ c i`, the fractional steepest-descent direction of the
quadratic family `quadraticTaylorObj c (f₀ j) (g₀ j) (H j)` vanishes at `x` if and only if `x` is
classical Pareto critical for the diagonal Tikhonov-perturbed family
`diagTikhonovTaylorObj α β c (f₀ j) (g₀ j) (H j)`. -/
theorem moaocfgdDir_quadratic_eq_zero_iff_isParetoCritical_diagTikhonov
    {α β : ℝ} {c x : EuclideanSpace ℝ d} {f₀ : ι → ℝ} {g₀ : ι → EuclideanSpace ℝ d}
    {H : ι → Matrix d d ℝ} (hH : ∀ j, (H j).IsSymm) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hx : ∀ i, x i ≠ c i) :
    moaocfgdDir α β c
        (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x = 0 ↔
      IsParetoCritical
        (fun y j ↦ diagTikhonovTaylorObj α β c (f₀ j) (g₀ j) (H j) y) x := by
  have hfam : moaocfgdGradFamily α β c
      (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x =
      fun j ↦ gradient
        (fun y ↦ diagTikhonovTaylorObj α β c (f₀ j) (g₀ j) (H j) y) x := by
    ext j i
    rw [moaocfgdGradFamily_apply,
      smoothedCaputoGrad_eq_gradient_diagTikhonovTaylorObj (hH j) hα hx]
  rw [moaocfgdDir_eq_zero_iff_mem_convexHull, hfam,
    ← isParetoCritical_iff_mem_convexHull_gradient]

/-- **Unregularized Pareto criticality equivalence under `tikhonovWeight α β = 0`**: when
`tikhonovWeight α β = 0` (i.e., `β = (1 - α) / (2 - α)`), symmetric Hessians `H j`,
`α ∈ (0, 1)`, and `∀ i, x i ≠ c i`, vanishing of `moaocfgdDir` is equivalent to classical Pareto
criticality of the original quadratic multi-objective problem. -/
theorem moaocfgdDir_quadratic_eq_zero_iff_isParetoCritical
    {α β : ℝ} {c x : EuclideanSpace ℝ d} {f₀ : ι → ℝ} {g₀ : ι → EuclideanSpace ℝ d}
    {H : ι → Matrix d d ℝ} (hH : ∀ j, (H j).IsSymm) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hβ : tikhonovWeight α β = 0) (hx : ∀ i, x i ≠ c i) :
    moaocfgdDir α β c
        (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x = 0 ↔
      IsParetoCritical
        (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x := by
  have hfam : moaocfgdGradFamily α β c
      (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x =
      fun j ↦ gradient
        (fun y ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x := by
    ext j i
    rw [moaocfgdGradFamily_apply,
      smoothedCaputoGrad_eq_gradient_of_tikhonovWeight_eq_zero (hH j) hα hβ hx]
  rw [moaocfgdDir_eq_zero_iff_mem_convexHull, hfam,
    ← isParetoCritical_iff_mem_convexHull_gradient]

end RepairedCriticality

end Criticality

end Papers.arxiv_2507_07674

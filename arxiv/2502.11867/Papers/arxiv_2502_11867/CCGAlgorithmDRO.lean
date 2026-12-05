module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Li, Neil Yorke-Smith, Tamas Keviczky,
   "On Data-Driven Robust Optimization With Multiple Uncertainty Subsets: Unified Uncertainty
   Set Representation and Mitigating Conservatism", arXiv:2502.11867,
   https://arxiv.org/abs/2502.11867. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11867.ConservatismDRO

import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Column-and-Constraint Generation Algorithm for Multi-Subset KL-DRO

Formalization of Section 4.2 (`\eqref{eq:mp}`, `\eqref{eq:sp}`, Algorithm 2 `\ref{alg:ccg_dro}`,
Theorem 2, Remark 6 `\eqref{eq:mp_exp_reform}`, Remark 7) and Appendix "Proof of Theorem 2" and
"Proof of the Convexity of Constraint `\eqref{eq:mp_exp}`" of Yun Li, Neil Yorke-Smith, and
Tamas Keviczky, *"On Data-Driven Robust Optimization With Multiple Uncertainty Subsets: Unified
Uncertainty Set Representation and Mitigating Conservatism"* (`arXiv:2502.11867`). All results
are proved under standard Lean axioms.

## Main declarations

- **Master problem `MP_DRO` (`\eqref{eq:mp}`) and subproblems `SP_DRO^k` (`\eqref{eq:sp}`)**:
  `CCGDROMasterFeasible`, `CCGDROMasterFeasibleClosed`, `ccgDROLB`, `spDROOptimal`,
  `PolyhedralMultiSubsetDRO.exists_spDROOptimal_vertexSet`, and `ccgDROUBCandidate`.
- **Algorithm 2 (`\ref{alg:ccg_dro}`) bounds and Theorem 2 finite-iteration convergence**:
  `ccgDROLB_le_droOptVal`, `PolyhedralMultiSubsetDRO.ccgDROLB_le_droOptVal`,
  `ccgDROLB_mono_reindex`, `ccgDROLB_mono_append`, `droObjective_le_ccgDROUBCandidate`,
  `droOptVal_le_ccgDROUBCandidate`, `droObjective_le_droOptVal_add_eps`,
  `droObjective_le_droOptVal_add_eps_of_abs`, `jointVertexTuples`, `finite_jointVertexTuples`,
  `nonempty_jointVertexTuples`, `exists_repeated_jointVertexTuple_le_ncard`,
  `theorem2_ccg_dro_finite_convergence`, and `theorem2_ccg_dro_termination_within_ncard`.
- **Remark 6 single-nonlinear-constraint epigraph reformulation (`\eqref{eq:mp_exp_reform}`)**:
  `CCGDROMasterEpigraphFeasible`, `CCGDROMasterEpigraphFeasible.toMasterFeasible`,
  `ccgDROLB_le_epigraph_sInf`, `ccgDROMasterFeasible_iff_exists_epigraph_of_dom`,
  `ccgDROMasterFeasible_iff_exists_epigraph_one`, and
  `not_forall_ccgDROMasterFeasible_imp_exists_epigraph`.
- **Remark 7 and Appendix convexity of `\eqref{eq:mp_exp}` and `\eqref{eq:17a}`**:
  `mpExpConstraintFn`, `convexOn_mpExpConstraintFn`, `convexOn_mpExpConstraintFn_recourse`,
  `convex_mp17aSublevel`, `convex_mpExpSublevel`,
  `convex_ccgDROMasterFeasibleSet_of_continuous`,
  `convex_ccgDROMasterEpigraphFeasibleSet_of_continuous`, `expPerspectiveHessian`, and
  `expPerspectiveHessian_posSemidef`.

## Source correspondence

Corresponds to `main.tex`, Section 4.2 (`\eqref{eq:mp}`,
`\eqref{eq:sp}`, Algorithm 2 `\ref{alg:ccg_dro}`, Theorem 2, Remark 6 `\eqref{eq:mp_exp_reform}`,
Remark 7) and Appendix "Proof of Theorem 2" and "Proof of the Convexity of Constraint
`\eqref{eq:mp_exp}`" (`\eqref{eq:hessian}`).
-/

public section

namespace Papers.arxiv_2502_11867

open Matrix

/-! ### 1. Master problem `MP_DRO` (`\eqref{eq:mp}`) and subproblems `SP_DRO^k` (`\eqref{eq:sp}`) -/

section MasterAndSubproblem

variable {ιx ιy ιv ιA ιH : Type*}
  [Fintype ιx] [Fintype ιy] [Fintype ιv] [Fintype ιA] [Fintype ιH]

private lemma klDualObj_eq_exp_sum {κ : Type*} [Fintype κ] (pBar : κ → ℝ) (ρ : ℝ)
    (c : κ → ℝ) (μ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    Optimization.klDualObj pBar ρ c μ ν =
      μ + ρ * ν + ν * ∑ k, pBar k * Real.exp ((c k - μ) / ν - 1) := by
  rw [Optimization.klDualObj_of_pos pBar ρ c μ hν, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma klDualObj_mono_right {κ : Type*} [Fintype κ] {pBar : κ → ℝ}
    (hpBar_nn : ∀ k, 0 ≤ pBar k) (ρ : ℝ) {c₁ c₂ : κ → ℝ} (hc : ∀ k, c₁ k ≤ c₂ k)
    (μ : ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    Optimization.klDualObj pBar ρ c₁ μ ν ≤ Optimization.klDualObj pBar ρ c₂ μ ν := by
  rw [Optimization.klDualObj_def, Optimization.klDualObj_def]
  gcongr with k _
  · exact hpBar_nn k
  · exact Optimization.monotone_expPerspective_right hν (sub_le_sub_right (hc k) μ)

/-- Feasibility predicate of the CCG master problem `\mathbf{MP}_{\mathrm{DRO}}` (`\eqref{eq:mp}`)
at iteration `r` with recorded scenario tuples `scenarios : Fin r → (D.κ → (ιv → ℝ))` and
strictly positive perspective variable `0 < ν`. -/
def CCGDROMasterFeasible (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (D.κ → (ιv → ℝ)))
    (x : ιx → ℝ) (y : Fin r → D.κ → (ιy → ℝ)) (η μ ν : ℝ) : Prop :=
  D.P.FirstStageFeasible x ∧
    0 < ν ∧
    (∀ (i : Fin r) (k : D.κ), y i k ∈ D.P.recourseSet x (scenarios i k)) ∧
    ∀ i : Fin r, Optimization.klDualObj D.pBar D.ρ (fun k ↦ D.P.b ⬝ᵥ y i k) μ ν ≤ η

/-- Definitional equality for `CCGDROMasterFeasible`. -/
lemma ccgDROMasterFeasible_def (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (D.κ → (ιv → ℝ)))
    (x : ιx → ℝ) (y : Fin r → D.κ → (ιy → ℝ)) (η μ ν : ℝ) :
    CCGDROMasterFeasible D scenarios x y η μ ν =
      (D.P.FirstStageFeasible x ∧
        0 < ν ∧
        (∀ (i : Fin r) (k : D.κ), y i k ∈ D.P.recourseSet x (scenarios i k)) ∧
        ∀ i : Fin r, Optimization.klDualObj D.pBar D.ρ (fun k ↦ D.P.b ⬝ᵥ y i k) μ ν ≤ η) := by
  simp only [CCGDROMasterFeasible]

/-- Characterization of `CCGDROMasterFeasible`. -/
@[simp, grind =]
lemma ccgDROMasterFeasible_iff (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (D.κ → (ιv → ℝ)))
    (x : ιx → ℝ) (y : Fin r → D.κ → (ιy → ℝ)) (η μ ν : ℝ) :
    CCGDROMasterFeasible D scenarios x y η μ ν ↔
      D.P.FirstStageFeasible x ∧
        0 < ν ∧
        (∀ (i : Fin r) (k : D.κ), y i k ∈ D.P.recourseSet x (scenarios i k)) ∧
        ∀ i : Fin r, Optimization.klDualObj D.pBar D.ρ (fun k ↦ D.P.b ⬝ᵥ y i k) μ ν ≤ η := by
  simp only [CCGDROMasterFeasible]

/-- Explicit exponential-sum characterization of `CCGDROMasterFeasible` matching
`\eqref{eq:mp_exp}`. -/
lemma ccgDROMasterFeasible_iff_exp (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (D.κ → (ιv → ℝ)))
    (x : ιx → ℝ) (y : Fin r → D.κ → (ιy → ℝ)) (η μ ν : ℝ) :
    CCGDROMasterFeasible D scenarios x y η μ ν ↔
      D.P.FirstStageFeasible x ∧
        0 < ν ∧
        (∀ (i : Fin r) (k : D.κ), y i k ∈ D.P.recourseSet x (scenarios i k)) ∧
        ∀ i : Fin r,
          μ + D.ρ * ν +
            ν * ∑ k, D.pBar k * Real.exp ((D.P.b ⬝ᵥ y i k - μ) / ν - 1) ≤ η := by
  rw [ccgDROMasterFeasible_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hν, hrec, hexp⟩
    refine ⟨hν, hrec, fun i ↦ ?_⟩
    rw [← klDualObj_eq_exp_sum D.pBar D.ρ _ μ hν]
    exact hexp i
  · rintro ⟨hν, hrec, hexp⟩
    refine ⟨hν, hrec, fun i ↦ ?_⟩
    rw [klDualObj_eq_exp_sum D.pBar D.ρ _ μ hν]
    exact hexp i

/-- Perspective-closure feasibility predicate of `\mathbf{MP}_{\mathrm{DRO}}` (`\eqref{eq:mp}`)
with `0 ≤ ν`, extending `CCGDROMasterFeasible` to the boundary `ν = 0` via the support bound
`ν = 0 → ∀ i k, 0 < D.pBar k → D.P.b ⬝ᵥ y i k ≤ μ`. -/
def CCGDROMasterFeasibleClosed (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (D.κ → (ιv → ℝ)))
    (x : ιx → ℝ) (y : Fin r → D.κ → (ιy → ℝ)) (η μ ν : ℝ) : Prop :=
  D.P.FirstStageFeasible x ∧
    0 ≤ ν ∧
    (ν = 0 → ∀ (i : Fin r) (k : D.κ), 0 < D.pBar k → D.P.b ⬝ᵥ y i k ≤ μ) ∧
    (∀ (i : Fin r) (k : D.κ), y i k ∈ D.P.recourseSet x (scenarios i k)) ∧
    ∀ i : Fin r, Optimization.klDualObj D.pBar D.ρ (fun k ↦ D.P.b ⬝ᵥ y i k) μ ν ≤ η

/-- Definitional equality for `CCGDROMasterFeasibleClosed`. -/
lemma ccgDROMasterFeasibleClosed_def (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (D.κ → (ιv → ℝ)))
    (x : ιx → ℝ) (y : Fin r → D.κ → (ιy → ℝ)) (η μ ν : ℝ) :
    CCGDROMasterFeasibleClosed D scenarios x y η μ ν =
      (D.P.FirstStageFeasible x ∧
        0 ≤ ν ∧
        (ν = 0 → ∀ (i : Fin r) (k : D.κ), 0 < D.pBar k → D.P.b ⬝ᵥ y i k ≤ μ) ∧
        (∀ (i : Fin r) (k : D.κ), y i k ∈ D.P.recourseSet x (scenarios i k)) ∧
        ∀ i : Fin r, Optimization.klDualObj D.pBar D.ρ (fun k ↦ D.P.b ⬝ᵥ y i k) μ ν ≤ η) := by
  simp only [CCGDROMasterFeasibleClosed]

/-- Characterization of `CCGDROMasterFeasibleClosed`. -/
@[simp, grind =]
lemma ccgDROMasterFeasibleClosed_iff (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (D.κ → (ιv → ℝ)))
    (x : ιx → ℝ) (y : Fin r → D.κ → (ιy → ℝ)) (η μ ν : ℝ) :
    CCGDROMasterFeasibleClosed D scenarios x y η μ ν ↔
      D.P.FirstStageFeasible x ∧
        0 ≤ ν ∧
        (ν = 0 → ∀ (i : Fin r) (k : D.κ), 0 < D.pBar k → D.P.b ⬝ᵥ y i k ≤ μ) ∧
        (∀ (i : Fin r) (k : D.κ), y i k ∈ D.P.recourseSet x (scenarios i k)) ∧
        ∀ i : Fin r, Optimization.klDualObj D.pBar D.ρ (fun k ↦ D.P.b ⬝ᵥ y i k) μ ν ≤ η := by
  simp only [CCGDROMasterFeasibleClosed]

/-- Every strictly positive master solution `CCGDROMasterFeasible` is also feasible for the
perspective closure `CCGDROMasterFeasibleClosed`. -/
theorem CCGDROMasterFeasible.toClosed {D : MultiSubsetDRO ιx ιy ιv ιA ιH}
    {r : ℕ} {scenarios : Fin r → (D.κ → (ιv → ℝ))}
    {x : ιx → ℝ} {y : Fin r → D.κ → (ιy → ℝ)} {η μ ν : ℝ}
    (h : CCGDROMasterFeasible D scenarios x y η μ ν) :
    CCGDROMasterFeasibleClosed D scenarios x y η μ ν := by
  rcases h with ⟨hx, hν, hrec, hexp⟩
  exact ⟨hx, hν.le, fun h0 ↦ (hν.ne' h0).elim, hrec, hexp⟩

/-- Optimal value `LB` of the CCG master problem `\mathbf{MP}_{\mathrm{DRO}}` (`\eqref{eq:mp}`)
at iteration `r` (`Algorithm 2`, Step 3). -/
noncomputable def ccgDROLB (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (D.κ → (ιv → ℝ))) : ℝ :=
  sInf {val : ℝ | ∃ x y η μ ν,
    CCGDROMasterFeasible D scenarios x y η μ ν ∧ D.P.c ⬝ᵥ x + η = val}

/-- Definitional equality for `ccgDROLB`. -/
lemma ccgDROLB_def (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (D.κ → (ιv → ℝ))) :
    ccgDROLB D scenarios =
      sInf {val : ℝ | ∃ x y η μ ν,
        CCGDROMasterFeasible D scenarios x y η μ ν ∧ D.P.c ⬝ᵥ x + η = val} := by
  simp only [ccgDROLB]

/-- Optimality predicate for the `k`-th CCG subproblem `\mathbf{SP}_{\mathrm{DRO}}^k`
(`\eqref{eq:sp}`) at first-stage solution `x`: `vStar ∈ D.Vsub k` and `yStar` attain the
subset worst-case recourse value `D.subsetWorstCaseRecourse x k`. -/
def spDROOptimal (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (x : ιx → ℝ) (k : D.κ) (vStar : ιv → ℝ) (yStar : ιy → ℝ) : Prop :=
  vStar ∈ D.Vsub k ∧
    yStar ∈ D.P.recourseSet x vStar ∧
    D.P.b ⬝ᵥ yStar = D.P.recourseVal x vStar ∧
    D.P.recourseVal x vStar = D.subsetWorstCaseRecourse x k

/-- Definitional equality for `spDROOptimal`. -/
lemma spDROOptimal_def (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (x : ιx → ℝ) (k : D.κ) (vStar : ιv → ℝ) (yStar : ιy → ℝ) :
    spDROOptimal D x k vStar yStar =
      (vStar ∈ D.Vsub k ∧
        yStar ∈ D.P.recourseSet x vStar ∧
        D.P.b ⬝ᵥ yStar = D.P.recourseVal x vStar ∧
        D.P.recourseVal x vStar = D.subsetWorstCaseRecourse x k) := by
  simp only [spDROOptimal]

/-- Characterization of `spDROOptimal`. -/
@[simp, grind =]
lemma spDROOptimal_iff (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (x : ιx → ℝ) (k : D.κ) (vStar : ιv → ℝ) (yStar : ιy → ℝ) :
    spDROOptimal D x k vStar yStar ↔
      vStar ∈ D.Vsub k ∧
        yStar ∈ D.P.recourseSet x vStar ∧
        D.P.b ⬝ᵥ yStar = D.P.recourseVal x vStar ∧
        D.P.recourseVal x vStar = D.subsetWorstCaseRecourse x k := by
  simp only [spDROOptimal]

/-- Any optimal solution `(vStar, yStar)` of `\mathbf{SP}_{\mathrm{DRO}}^k` satisfies
`D.P.b ⬝ᵥ yStar = D.subsetWorstCaseRecourse x k`. -/
lemma spDROOptimal.dotProduct_eq_subsetWorstCaseRecourse {D : MultiSubsetDRO ιx ιy ιv ιA ιH}
    {x : ιx → ℝ} {k : D.κ} {vStar : ιv → ℝ} {yStar : ιy → ℝ}
    (hsp : spDROOptimal D x k vStar yStar) :
    D.P.b ⬝ᵥ yStar = D.subsetWorstCaseRecourse x k :=
  hsp.2.2.1.trans hsp.2.2.2

/-- Under Assumption 2 (`PD.IsValid`), recourse feasibility on `PD.D.P.V`, and recourse dual
feasibility, each subproblem `\mathbf{SP}_{\mathrm{DRO}}^k` (`\eqref{eq:sp}`) admits an optimal
extreme-point solution `(vStar, yStar)` with `vStar ∈ PD.vertexSet k`. -/
theorem PolyhedralMultiSubsetDRO.exists_spDROOptimal_vertexSet
    (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) (hval : PD.IsValid)
    {x : ιx → ℝ} (hrc_x : ∀ v ∈ PD.D.P.V, (PD.D.P.recourseSet x v).Nonempty)
    (hdual : PD.D.P.RecourseDualFeasible) (k : PD.D.κ) :
    ∃ vStar ∈ PD.vertexSet k, ∃ yStar : ιy → ℝ, spDROOptimal PD.D x k vStar yStar := by
  obtain ⟨vStar, hvStar_vert, hvStar_eq⟩ :=
    PD.exists_subsetWorstCaseRecourse_attained_vertexSet hval hrc_x hdual k
  have hvStar_sub : vStar ∈ PD.D.Vsub k := PD.vertexSet_subset k hvStar_vert
  have hvStar_V : vStar ∈ PD.D.P.V :=
    PD.D.hV ▸ subset_unionUncertaintySet PD.D.Vsub k hvStar_sub
  obtain ⟨yStar, hyStar_feas, hyStar_val⟩ :=
    PD.D.P.exists_recourseVal_attained (hrc_x vStar hvStar_V) hdual
  exact ⟨vStar, hvStar_vert, yStar, hvStar_sub, hyStar_feas, hyStar_val, hvStar_eq.symm⟩

/-- Upper-bound candidate objective evaluated at `(xStar, μStar, νStar, yStar)` in Step 4 of
Algorithm 2 (`\ref{alg:ccg_dro}`, `main.tex:523`). -/
noncomputable def ccgDROUBCandidate (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (xStar : ιx → ℝ) (μStar νStar : ℝ) (yStar : D.κ → (ιy → ℝ)) : ℝ :=
  D.P.c ⬝ᵥ xStar +
    Optimization.klDualObj D.pBar D.ρ (fun k ↦ D.P.b ⬝ᵥ yStar k) μStar νStar

/-- Definitional equality for `ccgDROUBCandidate`. -/
lemma ccgDROUBCandidate_def (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (xStar : ιx → ℝ) (μStar νStar : ℝ) (yStar : D.κ → (ιy → ℝ)) :
    ccgDROUBCandidate D xStar μStar νStar yStar =
      D.P.c ⬝ᵥ xStar +
        Optimization.klDualObj D.pBar D.ρ (fun k ↦ D.P.b ⬝ᵥ yStar k) μStar νStar := by
  simp only [ccgDROUBCandidate]

/-- Explicit exponential-sum expansion of `ccgDROUBCandidate` for `0 < νStar` matching Step 4 of
Algorithm 2 (`main.tex:523`). -/
lemma ccgDROUBCandidate_of_pos (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (xStar : ιx → ℝ) (μStar : ℝ) {νStar : ℝ} (hν : 0 < νStar) (yStar : D.κ → (ιy → ℝ)) :
    ccgDROUBCandidate D xStar μStar νStar yStar =
      D.P.c ⬝ᵥ xStar + μStar + D.ρ * νStar +
        νStar * ∑ k, D.pBar k * Real.exp ((D.P.b ⬝ᵥ yStar k - μStar) / νStar - 1) := by
  rw [ccgDROUBCandidate_def, klDualObj_eq_exp_sum D.pBar D.ρ _ μStar hν]
  ring

end MasterAndSubproblem

/-! ### 2. Algorithm 2 (`\ref{alg:ccg_dro}`) bounds and Theorem 2 finite convergence -/

section Algorithm2AndTheorem2

variable {ιx ιy ιv ιA ιH : Type*}
  [Fintype ιx] [Fintype ιy] [Fintype ιv] [Fintype ιA] [Fintype ιH]

private lemma exists_master_feasible_approx (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (hρ : 0 ≤ D.ρ) (hrc : D.P.RelativelyCompleteRecourse)
    (hdual : D.P.RecourseDualFeasible)
    (hbdd_sub : ∀ x, D.P.FirstStageFeasible x →
      ∀ k, BddAbove ((fun v ↦ D.P.recourseVal x v) '' D.Vsub k))
    {r : ℕ} {scenarios : Fin r → (D.κ → (ιv → ℝ))}
    (hscen : ∀ (i : Fin r) (k : D.κ), scenarios i k ∈ D.Vsub k)
    {x : ιx → ℝ} (hx : D.P.FirstStageFeasible x) {ε : ℝ} (hε : 0 < ε) :
    ∃ y η μ ν, CCGDROMasterFeasible D scenarios x y η μ ν ∧
      D.P.c ⬝ᵥ x + η ≤ D.droObjective x + ε := by
  let η : ℝ := D.droWorstCaseExpectation x + ε
  have hlt : D.droWorstCaseExpectation x < η := by dsimp [η]; linarith
  obtain ⟨μ, ν, hdual_c⟩ := D.exists_droDualConstraint_of_lt hρ hlt
  obtain ⟨hν, hdual_ineq⟩ := (D.droDualConstraint_iff_klDualObj x η μ ν).1 hdual_c
  have hrc_x : ∀ v ∈ D.P.V, (D.P.recourseSet x v).Nonempty :=
    (D.P.relativelyCompleteRecourse_iff.1 hrc) x hx
  have hy_att : ∀ (i : Fin r) (k : D.κ),
      ∃ y_ik ∈ D.P.recourseSet x (scenarios i k),
        D.P.b ⬝ᵥ y_ik = D.P.recourseVal x (scenarios i k) := by
    intro i k
    have hv_V : scenarios i k ∈ D.P.V :=
      D.hV ▸ subset_unionUncertaintySet D.Vsub k (hscen i k)
    exact D.P.exists_recourseVal_attained (hrc_x (scenarios i k) hv_V) hdual
  choose y hy_feas hy_val using hy_att
  refine ⟨y, η, μ, ν, ⟨hx, hν, hy_feas, fun i ↦ ?_⟩, ?_⟩
  · have hc_le : ∀ k : D.κ, D.P.b ⬝ᵥ y i k ≤ D.subsetWorstCaseRecourse x k := by
      intro k
      rw [hy_val i k, MultiSubsetDRO.subsetWorstCaseRecourse_def]
      exact le_csSup (hbdd_sub x hx k) ⟨scenarios i k, hscen i k, rfl⟩
    exact (klDualObj_mono_right D.hpBar_nonneg D.ρ hc_le μ hν.le).trans hdual_ineq
  · dsimp [η]
    rw [MultiSubsetDRO.droObjective_def]
    linarith

/-- **Lower-bound validity of `MP_DRO`**: when every recorded scenario tuple lies in
`\prod_{k} \mathcal{V}_k`, `ccgDROLB D scenarios` lower-bounds the true optimal KL-DRO value
`D.droOptVal`. -/
theorem ccgDROLB_le_droOptVal (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (hρ : 0 ≤ D.ρ) (hrc : D.P.RelativelyCompleteRecourse)
    (hdual : D.P.RecourseDualFeasible)
    (hbdd_sub : ∀ x, D.P.FirstStageFeasible x →
      ∀ k, BddAbove ((fun v ↦ D.P.recourseVal x v) '' D.Vsub k))
    {r : ℕ} {scenarios : Fin r → (D.κ → (ιv → ℝ))}
    (hscen : ∀ (i : Fin r) (k : D.κ), scenarios i k ∈ D.Vsub k)
    (hbdd_lb : BddBelow {val : ℝ | ∃ x y η μ ν,
      CCGDROMasterFeasible D scenarios x y η μ ν ∧ D.P.c ⬝ᵥ x + η = val}) :
    ccgDROLB D scenarios ≤ D.droOptVal := by
  rw [ccgDROLB_def, MultiSubsetDRO.droOptVal_def]
  let S₁ : Set ℝ := (fun x ↦ D.droObjective x) '' {x | D.P.FirstStageFeasible x}
  let S₂ : Set ℝ := {val : ℝ | ∃ x y η μ ν,
    CCGDROMasterFeasible D scenarios x y η μ ν ∧ D.P.c ⬝ᵥ x + η = val}
  change sInf S₂ ≤ sInf S₁
  by_cases hne₁ : S₁.Nonempty
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hsub_le : sInf S₂ - ε ≤ sInf S₁ := by
      refine le_csInf hne₁ fun z hz ↦ sub_le_iff_le_add.2 ?_
      rcases hz with ⟨x, hx, rfl⟩
      obtain ⟨y, η, μ, ν, hfeas, hval_le⟩ :=
        exists_master_feasible_approx D hρ hrc hdual hbdd_sub hscen hx hε
      exact (csInf_le hbdd_lb ⟨x, y, η, μ, ν, hfeas, rfl⟩).trans hval_le
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne₁
    have hemp₂ : S₂ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨x, y, η, μ, ν, hfeas, rfl⟩
      have hx_mem : D.droObjective x ∈ S₁ := ⟨x, hfeas.1, rfl⟩
      rw [hne₁] at hx_mem
      exact hx_mem
    rw [hne₁, hemp₂]

/-- **Polyhedral lower-bound validity of `MP_DRO`**: under Assumption 2 (`PD.IsValid`),
`ccgDROLB PD.D scenarios ≤ PD.D.droOptVal`. -/
theorem PolyhedralMultiSubsetDRO.ccgDROLB_le_droOptVal
    (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) (hval : PD.IsValid)
    (hρ : 0 ≤ PD.D.ρ) (hrc : PD.D.P.RelativelyCompleteRecourse)
    (hdual : PD.D.P.RecourseDualFeasible)
    {r : ℕ} {scenarios : Fin r → (PD.D.κ → (ιv → ℝ))}
    (hscen : ∀ (i : Fin r) (k : PD.D.κ), scenarios i k ∈ PD.D.Vsub k)
    (hbdd_lb : BddBelow {val : ℝ | ∃ x y η μ ν,
      CCGDROMasterFeasible PD.D scenarios x y η μ ν ∧ PD.D.P.c ⬝ᵥ x + η = val}) :
    ccgDROLB PD.D scenarios ≤ PD.D.droOptVal :=
  Papers.arxiv_2502_11867.ccgDROLB_le_droOptVal PD.D hρ hrc hdual
    (fun _ hx k ↦
      PD.bddAbove_subsetRecourse hval ((PD.D.P.relativelyCompleteRecourse_iff.1 hrc) _ hx)
        hdual k)
    hscen hbdd_lb

/-- **Lower-bound monotonicity under scenario reindexing**: if every scenario tuple in
`scenarios₁` appears in `scenarios₂` via `f : Fin r₁ → Fin r₂`, then
`ccgDROLB D scenarios₁ ≤ ccgDROLB D scenarios₂`. -/
theorem ccgDROLB_mono_reindex (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {r₁ r₂ : ℕ} (scenarios₁ : Fin r₁ → (D.κ → (ιv → ℝ)))
    (scenarios₂ : Fin r₂ → (D.κ → (ιv → ℝ)))
    (f : Fin r₁ → Fin r₂) (hf : ∀ i, scenarios₂ (f i) = scenarios₁ i)
    (hne₂ : {val : ℝ | ∃ x y η μ ν,
      CCGDROMasterFeasible D scenarios₂ x y η μ ν ∧ D.P.c ⬝ᵥ x + η = val}.Nonempty)
    (hbdd₁ : BddBelow {val : ℝ | ∃ x y η μ ν,
      CCGDROMasterFeasible D scenarios₁ x y η μ ν ∧ D.P.c ⬝ᵥ x + η = val}) :
    ccgDROLB D scenarios₁ ≤ ccgDROLB D scenarios₂ := by
  rw [ccgDROLB_def, ccgDROLB_def]
  refine csInf_le_csInf hbdd₁ hne₂ ?_
  rintro val ⟨x, y, η, μ, ν, ⟨hx, hν, hrec, hexp⟩, rfl⟩
  refine ⟨x, fun i ↦ y (f i), η, μ, ν, ⟨hx, hν, fun i k ↦ ?_, fun i ↦ hexp (f i)⟩, rfl⟩
  rw [← hf i]
  exact hrec (f i) k

/-- **Lower-bound monotonicity of Algorithm 2**: appending a newly generated scenario tuple `vNew`
to `scenarios` via `Fin.snoc` monotonically tightens (non-decreases) the master lower bound. -/
theorem ccgDROLB_mono_append (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (D.κ → (ιv → ℝ))) (vNew : D.κ → (ιv → ℝ))
    (hne_next : {val : ℝ | ∃ x y η μ ν,
      CCGDROMasterFeasible D (Fin.snoc scenarios vNew) x y η μ ν ∧
        D.P.c ⬝ᵥ x + η = val}.Nonempty)
    (hbdd_curr : BddBelow {val : ℝ | ∃ x y η μ ν,
      CCGDROMasterFeasible D scenarios x y η μ ν ∧ D.P.c ⬝ᵥ x + η = val}) :
    ccgDROLB D scenarios ≤ ccgDROLB D (Fin.snoc scenarios vNew) :=
  ccgDROLB_mono_reindex D scenarios (Fin.snoc scenarios vNew) Fin.castSucc
    (fun i ↦ by simp) hne_next hbdd_curr

/-- **Objective upper-bound validity (Algorithm 2, Step 4)**: if `0 < νStar` and
`(vStar k, yStar k)` solves `\mathbf{SP}_{\mathrm{DRO}}^k` (`\eqref{eq:sp}`) at `xStar` for every
`k : D.κ`, then `D.droObjective xStar ≤ ccgDROUBCandidate D xStar μStar νStar yStar`. -/
theorem droObjective_le_ccgDROUBCandidate (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (hρ : 0 ≤ D.ρ) {xStar : ιx → ℝ} {μStar νStar : ℝ} (hν : 0 < νStar)
    {vStar : D.κ → (ιv → ℝ)} {yStar : D.κ → (ιy → ℝ)}
    (hsp : ∀ k : D.κ, spDROOptimal D xStar k (vStar k) (yStar k)) :
    D.droObjective xStar ≤ ccgDROUBCandidate D xStar μStar νStar yStar := by
  let ηCand : ℝ := Optimization.klDualObj D.pBar D.ρ (fun k ↦ D.P.b ⬝ᵥ yStar k) μStar νStar
  have hfun_eq : (fun k ↦ D.P.b ⬝ᵥ yStar k) = fun k ↦ D.subsetWorstCaseRecourse xStar k :=
    funext fun k ↦ (hsp k).dotProduct_eq_subsetWorstCaseRecourse
  have hdual_c : D.droDualConstraint xStar ηCand μStar νStar := by
    rw [D.droDualConstraint_iff_klDualObj]
    refine ⟨hν, ?_⟩
    dsimp [ηCand]
    rw [hfun_eq]
  rw [MultiSubsetDRO.droObjective_def, ccgDROUBCandidate_def]
  linarith [D.droWorstCaseExpectation_le_of_droDualConstraint hρ hdual_c]

/-- **Optimal-value upper-bound validity (Algorithm 2, Step 4)**: if `xStar` is first-stage
feasible, `0 < νStar`, and `(vStar k, yStar k)` solves `\mathbf{SP}_{\mathrm{DRO}}^k` for all `k`,
then `D.droOptVal ≤ ccgDROUBCandidate D xStar μStar νStar yStar`. -/
theorem droOptVal_le_ccgDROUBCandidate (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (hρ : 0 ≤ D.ρ) {xStar : ιx → ℝ} (hx : D.P.FirstStageFeasible xStar)
    {μStar νStar : ℝ} (hν : 0 < νStar)
    {vStar : D.κ → (ιv → ℝ)} {yStar : D.κ → (ιy → ℝ)}
    (hsp : ∀ k : D.κ, spDROOptimal D xStar k (vStar k) (yStar k))
    (hbdd : BddBelow ((fun x ↦ D.droObjective x) '' {x | D.P.FirstStageFeasible x})) :
    D.droOptVal ≤ ccgDROUBCandidate D xStar μStar νStar yStar := by
  rw [MultiSubsetDRO.droOptVal_def]
  exact (csInf_le hbdd ⟨xStar, hx, rfl⟩).trans
    (droObjective_le_ccgDROUBCandidate D hρ hν hsp)

/-- **$\varepsilon$-optimality upon Algorithm 2 termination**: if `LB ≤ D.droOptVal`,
`D.droObjective xStar ≤ UB`, and `UB - LB ≤ ε`, then `D.droObjective xStar ≤ D.droOptVal + ε`. -/
theorem droObjective_le_droOptVal_add_eps (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {xStar : ιx → ℝ} {LB UB ε : ℝ}
    (hLB : LB ≤ D.droOptVal) (hUB : D.droObjective xStar ≤ UB) (hgap : UB - LB ≤ ε) :
    D.droObjective xStar ≤ D.droOptVal + ε := by
  linarith

/-- **$\varepsilon$-optimality from absolute gap `|UB - LB| ≤ ε`** (Algorithm 2, Line 2). -/
theorem droObjective_le_droOptVal_add_eps_of_abs (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {xStar : ιx → ℝ} {LB UB ε : ℝ}
    (hLB : LB ≤ D.droOptVal) (hUB : D.droObjective xStar ≤ UB) (hgap : |UB - LB| ≤ ε) :
    D.droObjective xStar ≤ D.droOptVal + ε :=
  droObjective_le_droOptVal_add_eps D hLB hUB ((le_abs_self (UB - LB)).trans hgap)

/-- Cartesian product `\prod_{k \in \kappa} \mathrm{ext}(\mathcal{V}_k)` of the extreme-point
sets of all `K` polyhedral uncertainty subsets (`Appendix Proof of Theorem 2`). -/
def jointVertexTuples (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) :
    Set (PD.D.κ → (ιv → ℝ)) :=
  {vTup | ∀ k, vTup k ∈ PD.vertexSet k}

/-- Definitional equality for `jointVertexTuples`. -/
lemma jointVertexTuples_def (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) :
    jointVertexTuples PD = {vTup | ∀ k, vTup k ∈ PD.vertexSet k} := by
  simp only [jointVertexTuples]

/-- Membership characterization for `jointVertexTuples`. -/
@[simp, grind =]
lemma mem_jointVertexTuples_iff (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH)
    {vTup : PD.D.κ → (ιv → ℝ)} :
    vTup ∈ jointVertexTuples PD ↔ ∀ k, vTup k ∈ PD.vertexSet k := by
  simp only [jointVertexTuples, Set.mem_ofPred_eq]

/-- Under Assumption 2, the product set `jointVertexTuples PD` of extreme-point scenario tuples is
finite. -/
theorem finite_jointVertexTuples (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) :
    (jointVertexTuples PD).Finite := by
  have heq : jointVertexTuples PD = Set.univ.pi (fun k ↦ PD.vertexSet k) := by
    ext vTup
    simp [jointVertexTuples_def]
  rw [heq]
  exact Set.Finite.pi fun k ↦ PD.finite_vertexSet k

/-- Under Assumption 2 (`PD.IsValid`), `jointVertexTuples PD` is nonempty. -/
theorem nonempty_jointVertexTuples (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH)
    (hval : PD.IsValid) :
    (jointVertexTuples PD).Nonempty := by
  choose v hv using fun k ↦ PD.vertexSet_nonempty hval k
  exact ⟨v, hv⟩

/-- **Finite-iteration pigeonhole principle on `jointVertexTuples PD`**: any sequence of
`(jointVertexTuples PD).ncard + 1` joint extreme-point scenario tuples contains a repeated
tuple `seq r = seq t` at some iteration `r ≤ (jointVertexTuples PD).ncard` with `t < r`. -/
theorem exists_repeated_jointVertexTuple_le_ncard
    (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH)
    (seq : Fin ((jointVertexTuples PD).ncard + 1) → (PD.D.κ → (ιv → ℝ)))
    (hseq : ∀ i, seq i ∈ jointVertexTuples PD) :
    ∃ t r : Fin ((jointVertexTuples PD).ncard + 1), t < r ∧ seq r = seq t := by
  classical
  let SFin : Finset (PD.D.κ → (ιv → ℝ)) := (finite_jointVertexTuples PD).toFinset
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin ((jointVertexTuples PD).ncard + 1))),
      seq i ∈ SFin := fun i _ ↦ (finite_jointVertexTuples PD).mem_toFinset.2 (hseq i)
  have hcard :
      SFin.card < (Finset.univ : Finset (Fin ((jointVertexTuples PD).ncard + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hncard : SFin.card = (jointVertexTuples PD).ncard :=
      (Set.ncard_eq_toFinset_card _ (finite_jointVertexTuples PD)).symm
    omega
  obtain ⟨i₁, _, i₂, _, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨i₁, i₂, hlt, heq.symm⟩
  · exact ⟨i₂, i₁, hgt, heq⟩

/-- **Theorem 2 (`main.tex:478`, Appendix Proof of Theorem 2 `main.tex:748–760`)**:
Suppose at iteration `r` of Algorithm 2 (`\ref{alg:ccg_dro}`), `(xStar, yHist, ηStar, μStar, νStar)`
solves the master problem `\mathbf{MP}_{\mathrm{DRO}}` (`\eqref{eq:mp}`) and `(vStar k, yStar k)`
solves the `k`-th subproblem `\mathbf{SP}_{\mathrm{DRO}}^k` (`\eqref{eq:sp}`) for every `k : D.κ`.
Then:
1. `ccgDROLB PD.D scenarios ≤ ccgDROUBCandidate PD.D xStar μStar νStar yStar`, and
2. If the scenario tuple `vStar` was already observed at a previous iteration (`vStar ∈ Set.range
   scenarios`), then after appending `vStar` at iteration `r + 1`, the updated master lower bound
   equals the upper bound candidate and the true optimal KL-DRO value (`LB = UB = droOptVal`),
   and `xStar` is an exact optimal solution of `\eqref{eq:two_stage_dro}`. -/
theorem theorem2_ccg_dro_finite_convergence
    (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) (hval : PD.IsValid)
    (hρ : 0 ≤ PD.D.ρ) (hrc : PD.D.P.RelativelyCompleteRecourse)
    (hdual : PD.D.P.RecourseDualFeasible)
    (hbdd_dro : BddBelow ((fun x ↦ PD.D.droObjective x) '' {x | PD.D.P.FirstStageFeasible x}))
    {r : ℕ} {scenarios : Fin r → (PD.D.κ → (ιv → ℝ))}
    (hscen : ∀ (i : Fin r) (k : PD.D.κ), scenarios i k ∈ PD.D.Vsub k)
    (hbdd_mp : BddBelow {val : ℝ | ∃ x y η μ ν,
      CCGDROMasterFeasible PD.D scenarios x y η μ ν ∧ PD.D.P.c ⬝ᵥ x + η = val})
    {xStar : ιx → ℝ} {yHist : Fin r → PD.D.κ → (ιy → ℝ)} {ηStar μStar νStar : ℝ}
    (hmp_feas : CCGDROMasterFeasible PD.D scenarios xStar yHist ηStar μStar νStar)
    (hmp_opt : PD.D.P.c ⬝ᵥ xStar + ηStar = ccgDROLB PD.D scenarios)
    {vStar : PD.D.κ → (ιv → ℝ)} {yStar : PD.D.κ → (ιy → ℝ)}
    (hsp : ∀ k : PD.D.κ, spDROOptimal PD.D xStar k (vStar k) (yStar k)) :
    ccgDROLB PD.D scenarios ≤ ccgDROUBCandidate PD.D xStar μStar νStar yStar ∧
      (vStar ∈ Set.range scenarios →
        ccgDROLB PD.D (Fin.snoc scenarios vStar) =
          ccgDROUBCandidate PD.D xStar μStar νStar yStar ∧
        ccgDROUBCandidate PD.D xStar μStar νStar yStar = PD.D.droOptVal ∧
        PD.D.droObjective xStar = PD.D.droOptVal) := by
  have hlb_le_opt : ccgDROLB PD.D scenarios ≤ PD.D.droOptVal :=
    PD.ccgDROLB_le_droOptVal hval hρ hrc hdual hscen hbdd_mp
  have hopt_le_obj : PD.D.droOptVal ≤ PD.D.droObjective xStar := by
    rw [MultiSubsetDRO.droOptVal_def]
    exact csInf_le hbdd_dro ⟨xStar, hmp_feas.1, rfl⟩
  have hobj_le_ub : PD.D.droObjective xStar ≤ ccgDROUBCandidate PD.D xStar μStar νStar yStar :=
    droObjective_le_ccgDROUBCandidate PD.D hρ hmp_feas.2.1 hsp
  refine ⟨hlb_le_opt.trans (hopt_le_obj.trans hobj_le_ub), ?_⟩
  rintro ⟨t, ht_eq⟩
  have hy_feas_v : ∀ k : PD.D.κ, yHist t k ∈ PD.D.P.recourseSet xStar (vStar k) := by
    intro k
    rw [← ht_eq]
    exact hmp_feas.2.2.1 t k
  have hb_le : ∀ k : PD.D.κ, PD.D.P.b ⬝ᵥ yStar k ≤ PD.D.P.b ⬝ᵥ yHist t k := by
    intro k
    rw [(hsp k).2.2.1]
    exact PD.D.P.recourseVal_le_dotProduct hdual (hy_feas_v k)
  have hub_le_lb : ccgDROUBCandidate PD.D xStar μStar νStar yStar ≤ ccgDROLB PD.D scenarios := by
    rw [ccgDROUBCandidate_def, ← hmp_opt]
    have hkl_le := klDualObj_mono_right PD.D.hpBar_nonneg PD.D.ρ hb_le μStar hmp_feas.2.1.le
    linarith [hmp_feas.2.2.2 t]
  have hnext_feas :
      CCGDROMasterFeasible PD.D (Fin.snoc scenarios vStar)
        xStar (Fin.snoc yHist (yHist t)) ηStar μStar νStar := by
    refine ⟨hmp_feas.1, hmp_feas.2.1, fun i k ↦ ?_, fun i ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]
        exact hy_feas_v k
      · simp only [Fin.snoc_castSucc]
        exact hmp_feas.2.2.1 j k
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]
        exact hmp_feas.2.2.2 t
      · simp only [Fin.snoc_castSucc]
        exact hmp_feas.2.2.2 j
  have hne_next : {val : ℝ | ∃ x y η μ ν,
      CCGDROMasterFeasible PD.D (Fin.snoc scenarios vStar) x y η μ ν ∧
        PD.D.P.c ⬝ᵥ x + η = val}.Nonempty :=
    ⟨PD.D.P.c ⬝ᵥ xStar + ηStar, xStar, Fin.snoc yHist (yHist t), ηStar, μStar, νStar,
      hnext_feas, rfl⟩
  have hlb_next_le : ccgDROLB PD.D (Fin.snoc scenarios vStar) ≤ ccgDROLB PD.D scenarios := by
    rw [ccgDROLB_def, ← hmp_opt]
    refine csInf_le ?_ ⟨xStar, Fin.snoc yHist (yHist t), ηStar, μStar, νStar, hnext_feas, rfl⟩
    refine hbdd_mp.mono ?_
    rintro val ⟨x, y, η, μ, ν, ⟨hx, hν, hrec, hexp⟩, rfl⟩
    refine ⟨x, fun j ↦ y j.castSucc, η, μ, ν,
      ⟨hx, hν, fun j k ↦ ?_, fun j ↦ hexp j.castSucc⟩, rfl⟩
    have hj := hrec j.castSucc k
    simpa only [Fin.snoc_castSucc] using hj
  have hlb_next_ge : ccgDROLB PD.D scenarios ≤ ccgDROLB PD.D (Fin.snoc scenarios vStar) :=
    ccgDROLB_mono_append PD.D scenarios vStar hne_next hbdd_mp
  have hlb_eq : ccgDROLB PD.D (Fin.snoc scenarios vStar) = ccgDROLB PD.D scenarios :=
    le_antisymm hlb_next_le hlb_next_ge
  have hub_eq_opt : ccgDROUBCandidate PD.D xStar μStar νStar yStar = PD.D.droOptVal := by
    linarith
  have hobj_eq_opt : PD.D.droObjective xStar = PD.D.droOptVal := by
    linarith
  exact ⟨hlb_eq.trans (by linarith), hub_eq_opt, hobj_eq_opt⟩

/-- **Finite-iteration termination bound of Theorem 2 (`≤ (jointVertexTuples PD).ncard + 1`
iterations)**: along any sequence of extreme-point scenario tuples `seq : Fin (N + 1) →
(PD.D.κ → (ιv → ℝ))` generated by Algorithm 2 (where `N = (jointVertexTuples PD).ncard`), there
exists an iteration `r : Fin (N + 1)` (at most `N + 1` iterations) at which `seq r` repeats an
earlier scenario tuple `seq t` (`t < r`), so `LB = UB = PD.D.droOptVal` holds after appending
`seq r`. -/
theorem theorem2_ccg_dro_termination_within_ncard
    (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) (hval : PD.IsValid)
    (hρ : 0 ≤ PD.D.ρ) (hrc : PD.D.P.RelativelyCompleteRecourse)
    (hdual : PD.D.P.RecourseDualFeasible)
    (hbdd_dro : BddBelow ((fun x ↦ PD.D.droObjective x) '' {x | PD.D.P.FirstStageFeasible x}))
    (seq : Fin ((jointVertexTuples PD).ncard + 1) → (PD.D.κ → (ιv → ℝ)))
    (hseq : ∀ i, seq i ∈ jointVertexTuples PD)
    (xIter : Fin ((jointVertexTuples PD).ncard + 1) → (ιx → ℝ))
    (yHistIter : ∀ r : Fin ((jointVertexTuples PD).ncard + 1),
      Fin r.1 → PD.D.κ → (ιy → ℝ))
    (ηIter μIter νIter : Fin ((jointVertexTuples PD).ncard + 1) → ℝ)
    (ySubIter : Fin ((jointVertexTuples PD).ncard + 1) → PD.D.κ → (ιy → ℝ))
    (hbdd_mp : ∀ r : Fin ((jointVertexTuples PD).ncard + 1),
      BddBelow {val : ℝ | ∃ x y η μ ν,
        CCGDROMasterFeasible PD.D (fun j : Fin r.1 ↦ seq ⟨j.1, lt_trans j.2 r.2⟩) x y η μ ν ∧
          PD.D.P.c ⬝ᵥ x + η = val})
    (hmp_feas : ∀ r : Fin ((jointVertexTuples PD).ncard + 1),
      CCGDROMasterFeasible PD.D (fun j : Fin r.1 ↦ seq ⟨j.1, lt_trans j.2 r.2⟩)
        (xIter r) (yHistIter r) (ηIter r) (μIter r) (νIter r))
    (hmp_opt : ∀ r : Fin ((jointVertexTuples PD).ncard + 1),
      PD.D.P.c ⬝ᵥ xIter r + ηIter r =
        ccgDROLB PD.D (fun j : Fin r.1 ↦ seq ⟨j.1, lt_trans j.2 r.2⟩))
    (hsp : ∀ r : Fin ((jointVertexTuples PD).ncard + 1), ∀ k : PD.D.κ,
      spDROOptimal PD.D (xIter r) k (seq r k) (ySubIter r k)) :
    ∃ r : Fin ((jointVertexTuples PD).ncard + 1),
      let prevScen : Fin r.1 → (PD.D.κ → (ιv → ℝ)) :=
        fun j ↦ seq ⟨j.1, lt_trans j.2 r.2⟩
      ccgDROLB PD.D (Fin.snoc prevScen (seq r)) =
        ccgDROUBCandidate PD.D (xIter r) (μIter r) (νIter r) (ySubIter r) ∧
      ccgDROUBCandidate PD.D (xIter r) (μIter r) (νIter r) (ySubIter r) = PD.D.droOptVal ∧
      PD.D.droObjective (xIter r) = PD.D.droOptVal := by
  obtain ⟨t, r, htr, heq⟩ := exists_repeated_jointVertexTuple_le_ncard PD seq hseq
  refine ⟨r, ?_⟩
  dsimp only
  have hscen : ∀ (j : Fin r.1) (k : PD.D.κ),
      seq ⟨j.1, lt_trans j.2 r.2⟩ k ∈ PD.D.Vsub k := fun j k ↦
    PD.vertexSet_subset k (hseq ⟨j.1, lt_trans j.2 r.2⟩ k)
  have hrange : seq r ∈ Set.range (fun j : Fin r.1 ↦ seq ⟨j.1, lt_trans j.2 r.2⟩) :=
    ⟨⟨t.1, htr⟩, heq.symm⟩
  exact (theorem2_ccg_dro_finite_convergence PD hval hρ hrc hdual hbdd_dro hscen
    (hbdd_mp r) (hmp_feas r) (hmp_opt r) (hsp r)).2 hrange

end Algorithm2AndTheorem2

/-! ### 3. Remark 6: Single-nonlinear-constraint epigraph reformulation -/

section Remark6EpigraphReformulation

variable {ιx ιy ιv ιA ιH : Type*}
  [Fintype ιx] [Fintype ιy] [Fintype ιv] [Fintype ιA] [Fintype ιH]

/-- Feasibility predicate of the Remark 6 single-nonlinear-constraint epigraph reformulation
(`\eqref{eq:mp_exp_reform}`, `main.tex:503–508`) with auxiliary subset epigraph variables
`φ : D.κ → ℝ` satisfying `\eqref{eq:17a}` and `D.P.b ⬝ᵥ y i k ≤ φ k` (`\eqref{eq:mp_exp_reform1}`).
-/
def CCGDROMasterEpigraphFeasible (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (D.κ → (ιv → ℝ)))
    (x : ιx → ℝ) (y : Fin r → D.κ → (ιy → ℝ)) (φ : D.κ → ℝ) (η μ ν : ℝ) : Prop :=
  D.P.FirstStageFeasible x ∧
    0 < ν ∧
    (∀ (i : Fin r) (k : D.κ), y i k ∈ D.P.recourseSet x (scenarios i k)) ∧
    Optimization.klDualObj D.pBar D.ρ φ μ ν ≤ η ∧
    ∀ (i : Fin r) (k : D.κ), D.P.b ⬝ᵥ y i k ≤ φ k

/-- Definitional equality for `CCGDROMasterEpigraphFeasible`. -/
lemma ccgDROMasterEpigraphFeasible_def (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (D.κ → (ιv → ℝ)))
    (x : ιx → ℝ) (y : Fin r → D.κ → (ιy → ℝ)) (φ : D.κ → ℝ) (η μ ν : ℝ) :
    CCGDROMasterEpigraphFeasible D scenarios x y φ η μ ν =
      (D.P.FirstStageFeasible x ∧
        0 < ν ∧
        (∀ (i : Fin r) (k : D.κ), y i k ∈ D.P.recourseSet x (scenarios i k)) ∧
        Optimization.klDualObj D.pBar D.ρ φ μ ν ≤ η ∧
        ∀ (i : Fin r) (k : D.κ), D.P.b ⬝ᵥ y i k ≤ φ k) := by
  simp only [CCGDROMasterEpigraphFeasible]

/-- Characterization of `CCGDROMasterEpigraphFeasible`. -/
@[simp, grind =]
lemma ccgDROMasterEpigraphFeasible_iff (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (D.κ → (ιv → ℝ)))
    (x : ιx → ℝ) (y : Fin r → D.κ → (ιy → ℝ)) (φ : D.κ → ℝ) (η μ ν : ℝ) :
    CCGDROMasterEpigraphFeasible D scenarios x y φ η μ ν ↔
      D.P.FirstStageFeasible x ∧
        0 < ν ∧
        (∀ (i : Fin r) (k : D.κ), y i k ∈ D.P.recourseSet x (scenarios i k)) ∧
        Optimization.klDualObj D.pBar D.ρ φ μ ν ≤ η ∧
        ∀ (i : Fin r) (k : D.κ), D.P.b ⬝ᵥ y i k ≤ φ k := by
  simp only [CCGDROMasterEpigraphFeasible]

/-- Explicit exponential-sum characterization of `CCGDROMasterEpigraphFeasible` matching
`\eqref{eq:17a}` and `\eqref{eq:mp_exp_reform1}`. -/
lemma ccgDROMasterEpigraphFeasible_iff_exp (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (D.κ → (ιv → ℝ)))
    (x : ιx → ℝ) (y : Fin r → D.κ → (ιy → ℝ)) (φ : D.κ → ℝ) (η μ ν : ℝ) :
    CCGDROMasterEpigraphFeasible D scenarios x y φ η μ ν ↔
      D.P.FirstStageFeasible x ∧
        0 < ν ∧
        (∀ (i : Fin r) (k : D.κ), y i k ∈ D.P.recourseSet x (scenarios i k)) ∧
        (μ + D.ρ * ν + ν * ∑ k, D.pBar k * Real.exp ((φ k - μ) / ν - 1) ≤ η) ∧
        ∀ (i : Fin r) (k : D.κ), D.P.b ⬝ᵥ y i k ≤ φ k := by
  rw [ccgDROMasterEpigraphFeasible_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hν, hrec, h17a, hlin⟩
    refine ⟨hν, hrec, ?_, hlin⟩
    rw [← klDualObj_eq_exp_sum D.pBar D.ρ φ μ hν]
    exact h17a
  · rintro ⟨hν, hrec, h17a, hlin⟩
    refine ⟨hν, hrec, ?_, hlin⟩
    rw [klDualObj_eq_exp_sum D.pBar D.ρ φ μ hν]
    exact h17a

/-- **Soundness of the Remark 6 epigraph reformulation (`\eqref{eq:mp_exp_reform}`)**: every
feasible solution `(x, y, φ, η, μ, ν)` of `CCGDROMasterEpigraphFeasible` projects to a feasible
solution `(x, y, η, μ, ν)` of `CCGDROMasterFeasible` (`\eqref{eq:mp}`) by monotonicity of
`Optimization.klDualObj`. -/
theorem CCGDROMasterEpigraphFeasible.toMasterFeasible {D : MultiSubsetDRO ιx ιy ιv ιA ιH}
    {r : ℕ} {scenarios : Fin r → (D.κ → (ιv → ℝ))}
    {x : ιx → ℝ} {y : Fin r → D.κ → (ιy → ℝ)} {φ : D.κ → ℝ} {η μ ν : ℝ}
    (h : CCGDROMasterEpigraphFeasible D scenarios x y φ η μ ν) :
    CCGDROMasterFeasible D scenarios x y η μ ν := by
  rcases h with ⟨hx, hν, hrec, h17a, hlin⟩
  refine ⟨hx, hν, hrec, fun i ↦ ?_⟩
  exact (klDualObj_mono_right D.hpBar_nonneg D.ρ (hlin i) μ hν.le).trans h17a

/-- The optimal value of the Remark 6 single-nonlinear-constraint reformulation
(`\eqref{eq:mp_exp_reform}`) upper-bounds `ccgDROLB D scenarios`. -/
theorem ccgDROLB_le_epigraph_sInf (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (D.κ → (ιv → ℝ)))
    (hne_epi : {val : ℝ | ∃ x y φ η μ ν,
      CCGDROMasterEpigraphFeasible D scenarios x y φ η μ ν ∧ D.P.c ⬝ᵥ x + η = val}.Nonempty)
    (hbdd_lb : BddBelow {val : ℝ | ∃ x y η μ ν,
      CCGDROMasterFeasible D scenarios x y η μ ν ∧ D.P.c ⬝ᵥ x + η = val}) :
    ccgDROLB D scenarios ≤
      sInf {val : ℝ | ∃ x y φ η μ ν,
        CCGDROMasterEpigraphFeasible D scenarios x y φ η μ ν ∧ D.P.c ⬝ᵥ x + η = val} := by
  rw [ccgDROLB_def]
  refine csInf_le_csInf hbdd_lb hne_epi ?_
  rintro val ⟨x, y, φ, η, μ, ν, hepi, rfl⟩
  exact ⟨x, y, η, μ, ν, hepi.toMasterFeasible, rfl⟩

/-- **Exact equivalence with `\eqref{eq:mp_exp_reform}` under a componentwise-dominant scenario**:
when a single scenario index `i₀ : Fin r` dominates the recourse costs across all `i : Fin r` and
`k : D.κ`, `CCGDROMasterFeasible` holds if and only if there exists `φ : D.κ → ℝ` satisfying
`CCGDROMasterEpigraphFeasible`. -/
theorem ccgDROMasterFeasible_iff_exists_epigraph_of_dom (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (D.κ → (ιv → ℝ)))
    (x : ιx → ℝ) (y : Fin r → D.κ → (ιy → ℝ)) (η μ ν : ℝ)
    (hdom : ∃ i₀ : Fin r, ∀ (i : Fin r) (k : D.κ), D.P.b ⬝ᵥ y i k ≤ D.P.b ⬝ᵥ y i₀ k) :
    CCGDROMasterFeasible D scenarios x y η μ ν ↔
      ∃ φ : D.κ → ℝ, CCGDROMasterEpigraphFeasible D scenarios x y φ η μ ν := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hepi⟩ ↦ hepi.toMasterFeasible⟩
  obtain ⟨i₀, hi₀⟩ := hdom
  exact ⟨fun k ↦ D.P.b ⬝ᵥ y i₀ k, h.1, h.2.1, h.2.2.1, h.2.2.2 i₀, hi₀⟩

/-- **Exact equivalence with `\eqref{eq:mp_exp_reform}` at iteration `r = 1`**: for a single
scenario tuple (`scenarios : Fin 1 → (D.κ → (ιv → ℝ))`), `∃ y, CCGDROMasterFeasible` is
equivalent to `∃ y φ, CCGDROMasterEpigraphFeasible`. -/
theorem ccgDROMasterFeasible_iff_exists_epigraph_one (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (scenarios : Fin 1 → (D.κ → (ιv → ℝ))) (x : ιx → ℝ) (η μ ν : ℝ) :
    (∃ y, CCGDROMasterFeasible D scenarios x y η μ ν) ↔
      ∃ y φ, CCGDROMasterEpigraphFeasible D scenarios x y φ η μ ν := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨y, _, hepi⟩ ↦ ⟨y, hepi.toMasterFeasible⟩⟩
  have hdom : ∃ i₀ : Fin 1, ∀ (i : Fin 1) (k : D.κ), D.P.b ⬝ᵥ y i k ≤ D.P.b ⬝ᵥ y i₀ k :=
    ⟨0, fun i k ↦ by rw [Fin.eq_zero i]⟩
  obtain ⟨φ, hepi⟩ :=
    (ccgDROMasterFeasible_iff_exists_epigraph_of_dom D scenarios x y η μ ν hdom).1 hy
  exact ⟨y, φ, hepi⟩

/-- **Counterexample to unrestricted equivalence in Remark 6 for `r ≥ 2`**: for `r = 2`
iterations and `κ = Fin 2` subsets with uniform `pBar = (1/2, 1/2)` and `ρ = 0`, replacing
`\eqref{eq:mp_exp}` (`max_i sup_{p ∈ P} E_p[bᵀ y_{·,i}] ≤ η`) by `\eqref{eq:mp_exp_reform}`
(`sup_{p ∈ P} E_p[max_i bᵀ y_{·,i}] ≤ η`) exchanges `max_i` with `sup_{p ∈ P} E_p` and is a
strictly tighter inner approximation rather than an equivalence. -/
theorem not_forall_ccgDROMasterFeasible_imp_exists_epigraph :
    ¬ ∀ (D : MultiSubsetDRO.{0, 0, 0, 0, 0, 0} Unit (Fin 1) (Fin 1) Unit (Fin 2))
        (scenarios : Fin 2 → (D.κ → (Fin 1 → ℝ)))
        (x : Unit → ℝ) (η μ ν : ℝ),
        (∃ y, CCGDROMasterFeasible D scenarios x y η μ ν) →
          ∃ y φ, CCGDROMasterEpigraphFeasible D scenarios x y φ η μ ν := by
  intro hall
  let P : TwoStageLinearRO Unit (Fin 1) (Fin 1) Unit (Fin 2) := {
    c := 0
    b := fun _ ↦ 1
    A := 0
    q := 0
    binIdx := ∅
    T := 0
    W := !![1; -1]
    M := !![-1; 1]
    h := 0
    V := Set.univ
  }
  let D : MultiSubsetDRO.{0, 0, 0, 0, 0, 0} Unit (Fin 1) (Fin 1) Unit (Fin 2) := {
    P := P
    κ := Fin 2
    Vsub := fun _ ↦ Set.univ
    hV := by
      ext v
      rw [mem_unionUncertaintySet_iff]
      simp [P]
    pBar := fun _ ↦ (1 : ℝ) / 2
    hpBar_nonneg := fun _ ↦ by norm_num
    hpBar_sum := by simp
    ρ := 0
  }
  let scenarios : Fin 2 → (Fin 2 → (Fin 1 → ℝ)) := fun i k _ ↦ if i = k then 1 else 0
  let x : Unit → ℝ := fun _ ↦ 0
  let η : ℝ := (1 + Real.exp (-1)) / 2
  have hrec_eq : ∀ (y' : Fin 1 → ℝ) (v : Fin 1 → ℝ),
      y' ∈ P.recourseSet x v ↔ y' 0 = v 0 := by
    intro y' v
    rw [P.mem_recourseSet_iff_add_le]
    simp only [P, Pi.le_def, Fin.forall_fin_two, Pi.add_apply, Pi.zero_apply, mulVec,
      dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    constructor
    · rintro ⟨h1, h2⟩
      linarith
    · intro heq
      constructor <;> linarith
  have hfeas : CCGDROMasterFeasible D scenarios x scenarios η 0 1 := by
    rw [ccgDROMasterFeasible_iff_exp]
    refine ⟨(P.firstStageFeasible_iff x).2
        ⟨fun _ ↦ by simp [P], fun _ hi ↦ by simp [P] at hi⟩,
      zero_lt_one, fun i k ↦ (hrec_eq (scenarios i k) (scenarios i k)).2 rfl, fun i ↦ ?_⟩
    fin_cases i <;>
    · simp [D, P, scenarios, η, Fin.sum_univ_two, dotProduct]
      linarith
  obtain ⟨y', φ, _, _, hrec', h17a, hlin⟩ := hall D scenarios x η 0 1 ⟨scenarios, hfeas⟩
  have hy00 : y' 0 0 0 = 1 := by
    have h0 := (hrec_eq (y' 0 0) (scenarios 0 0)).1 (hrec' 0 0)
    simpa [scenarios] using h0
  have hy11 : y' 1 1 0 = 1 := by
    have h1 := (hrec_eq (y' 1 1) (scenarios 1 1)).1 (hrec' 1 1)
    simpa [scenarios] using h1
  have hφ0 : 1 ≤ φ 0 := by
    have h := hlin 0 0
    simpa [D, P, dotProduct, hy00] using h
  have hφ1 : 1 ≤ φ 1 := by
    have h := hlin 1 1
    simpa [D, P, dotProduct, hy11] using h
  rw [Optimization.klDualObj_of_pos D.pBar D.ρ φ 0 zero_lt_one] at h17a
  simp only [D, Fin.sum_univ_two, zero_add, zero_mul, sub_zero, div_one, one_mul] at h17a
  have hexp0 : 1 ≤ Real.exp (φ 0 - 1) := Real.one_le_exp (by linarith)
  have hexp1 : 1 ≤ Real.exp (φ 1 - 1) := Real.one_le_exp (by linarith)
  have hexp_lt_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  dsimp [η] at h17a
  linarith

end Remark6EpigraphReformulation

/-! ### 4. Remark 7 and Appendix: Convexity of `\eqref{eq:mp_exp}` and `\eqref{eq:17a}` -/

section Remark7Convexity

variable {ιx ιy ιv ιA ιH : Type*}
  [Fintype ιx] [Fintype ιy] [Fintype ιv] [Fintype ιA] [Fintype ιH]

/-- Nonlinear master constraint function `(ν, μ, cVec) ↦ Optimization.klDualObj D.pBar D.ρ cVec μ ν`
appearing in `\eqref{eq:mp_exp}` (`cVec k = D.P.b ⬝ᵥ y i k`) and `\eqref{eq:17a}`
(`cVec k = φ k`). -/
noncomputable def mpExpConstraintFn (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (ν μ : ℝ) (cVec : D.κ → ℝ) : ℝ :=
  Optimization.klDualObj D.pBar D.ρ cVec μ ν

/-- Definitional equality for `mpExpConstraintFn`. -/
lemma mpExpConstraintFn_def (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (ν μ : ℝ) (cVec : D.κ → ℝ) :
    mpExpConstraintFn D ν μ cVec = Optimization.klDualObj D.pBar D.ρ cVec μ ν := by
  simp only [mpExpConstraintFn]

/-- Explicit exponential-sum formula for `mpExpConstraintFn` when `0 < ν`. -/
lemma mpExpConstraintFn_of_pos (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {ν : ℝ} (hν : 0 < ν) (μ : ℝ) (cVec : D.κ → ℝ) :
    mpExpConstraintFn D ν μ cVec =
      μ + D.ρ * ν + ν * ∑ k, D.pBar k * Real.exp ((cVec k - μ) / ν - 1) :=
  klDualObj_eq_exp_sum D.pBar D.ρ cVec μ hν

private lemma convex_posFirst {α : Type*} [AddCommMonoid α] [Module ℝ α] :
    Convex ℝ {p : ℝ × α | 0 < p.1} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hp₁ hp₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab
    simp [hab, hp₂]
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hp₁) (mul_nonneg hb hp₂.le)

/-- **Joint convexity of `mpExpConstraintFn` (`Appendix Proof of the Convexity of Constraint
\eqref{eq:mp_exp}`, `main.tex:761–778`)**: `(ν, μ, cVec) ↦ mpExpConstraintFn D ν μ cVec`
is jointly convex on the open half-space `{(ν, μ, cVec) | 0 < ν}`. -/
theorem convexOn_mpExpConstraintFn (D : MultiSubsetDRO ιx ιy ιv ιA ιH) :
    ConvexOn ℝ {p : ℝ × ℝ × (D.κ → ℝ) | 0 < p.1}
      (fun p ↦ mpExpConstraintFn D p.1 p.2.1 p.2.2) := by
  refine ⟨convex_posFirst, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  rcases p₁ with ⟨ν₁, μ₁, c₁⟩
  rcases p₂ with ⟨ν₂, μ₂, c₂⟩
  simp only [Set.mem_ofPred_eq] at hp₁ hp₂
  simp only [mpExpConstraintFn_def, Optimization.klDualObj_def, Prod.smul_mk, Prod.mk_add_mk,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ k : D.κ, D.pBar k *
        Optimization.expPerspective (a * ν₁ + b * ν₂)
          ((a * c₁ k + b * c₂ k) - (a * μ₁ + b * μ₂)) ≤
      ∑ k : D.κ, (a * (D.pBar k * Optimization.expPerspective ν₁ (c₁ k - μ₁)) +
        b * (D.pBar k * Optimization.expPerspective ν₂ (c₂ k - μ₂))) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hpersp := Optimization.convexOn_expPerspective.2
      (x := (ν₁, c₁ k - μ₁)) (y := (ν₂, c₂ k - μ₂)) hp₁ hp₂ ha hb hab
    dsimp only at hpersp
    have hfst : (a • (ν₁, c₁ k - μ₁) + b • (ν₂, c₂ k - μ₂)).1 = a * ν₁ + b * ν₂ := by
      simp [smul_eq_mul]
    have hsnd : (a • (ν₁, c₁ k - μ₁) + b • (ν₂, c₂ k - μ₂)).2 =
        (a * c₁ k + b * c₂ k) - (a * μ₁ + b * μ₂) := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hfst, hsnd] at hpersp
    have hmul := mul_le_mul_of_nonneg_left hpersp (D.hpBar_nonneg k)
    simp only [smul_eq_mul] at hmul
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith

/-- **Joint convexity in `(ν, μ, y_i)` (`\eqref{eq:mp_exp}`)**: composing `mpExpConstraintFn`
with the linear map `y_i ↦ (fun k ↦ D.P.b ⬝ᵥ y_i k)` preserves joint convexity on `0 < ν`. -/
theorem convexOn_mpExpConstraintFn_recourse (D : MultiSubsetDRO ιx ιy ιv ιA ιH) :
    ConvexOn ℝ {q : ℝ × ℝ × (D.κ → (ιy → ℝ)) | 0 < q.1}
      (fun q ↦ mpExpConstraintFn D q.1 q.2.1 (fun k ↦ D.P.b ⬝ᵥ q.2.2 k)) := by
  refine ⟨convex_posFirst, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩
  rcases q₁ with ⟨ν₁, μ₁, y₁⟩
  rcases q₂ with ⟨ν₂, μ₂, y₂⟩
  simp only [Set.mem_ofPred_eq] at hq₁ hq₂
  have hlin : (fun k ↦ D.P.b ⬝ᵥ (a • y₁ + b • y₂) k) =
      a • (fun k ↦ D.P.b ⬝ᵥ y₁ k) + b • (fun k ↦ D.P.b ⬝ᵥ y₂ k) := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, dotProduct_smul, dotProduct_add, smul_eq_mul]
  have hineq := (convexOn_mpExpConstraintFn D).2
    (x := (ν₁, μ₁, fun k ↦ D.P.b ⬝ᵥ y₁ k)) (y := (ν₂, μ₂, fun k ↦ D.P.b ⬝ᵥ y₂ k))
    hq₁ hq₂ ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hineq ⊢
  rw [hlin]
  exact hineq

/-- **Convexity of constraint `\eqref{eq:17a}` (Remark 7)**: the sublevel set
`{(φ, η, μ, ν) | 0 < ν ∧ mpExpConstraintFn D ν μ φ ≤ η}` is convex. -/
theorem convex_mp17aSublevel (D : MultiSubsetDRO ιx ιy ιv ιA ιH) :
    Convex ℝ {z : (D.κ → ℝ) × ℝ × ℝ × ℝ |
      0 < z.2.2.2 ∧ mpExpConstraintFn D z.2.2.2 z.2.2.1 z.1 ≤ z.2.1} := by
  rintro ⟨φ₁, η₁, μ₁, ν₁⟩ ⟨hν₁, hle₁⟩ ⟨φ₂, η₂, μ₂, ν₂⟩ ⟨hν₂, hle₂⟩ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hν₁ hle₁ hν₂ hle₂ ⊢
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab
      simp [hab, hν₂]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hν₁) (mul_nonneg hb hν₂.le)
  · have hineq := (convexOn_mpExpConstraintFn D).2
      (x := (ν₁, μ₁, φ₁)) (y := (ν₂, μ₂, φ₂)) hν₁ hν₂ ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hineq
    exact hineq.trans (by nlinarith)

/-- **Convexity of each nonlinear master constraint `\eqref{eq:mp_exp}` (Remark 7)**: the sublevel
set `{(y_i, η, μ, ν) | 0 < ν ∧ mpExpConstraintFn D ν μ (fun k ↦ D.P.b ⬝ᵥ y_i k) ≤ η}` is convex.
-/
theorem convex_mpExpSublevel (D : MultiSubsetDRO ιx ιy ιv ιA ιH) :
    Convex ℝ {z : (D.κ → (ιy → ℝ)) × ℝ × ℝ × ℝ |
      0 < z.2.2.2 ∧ mpExpConstraintFn D z.2.2.2 z.2.2.1 (fun k ↦ D.P.b ⬝ᵥ z.1 k) ≤ z.2.1} := by
  rintro ⟨y₁, η₁, μ₁, ν₁⟩ ⟨hν₁, hle₁⟩ ⟨y₂, η₂, μ₂, ν₂⟩ ⟨hν₂, hle₂⟩ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hν₁ hle₁ hν₂ hle₂ ⊢
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab
      simp [hab, hν₂]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hν₁) (mul_nonneg hb hν₂.le)
  · have hineq := (convexOn_mpExpConstraintFn_recourse D).2
      (x := (ν₁, μ₁, y₁)) (y := (ν₂, μ₂, y₂)) hν₁ hν₂ ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hineq
    exact hineq.trans (by nlinarith)

/-- **Joint convexity of `MP_DRO` (`\eqref{eq:mp}`) for continuous first-stage variables
(Remark 7, `main.tex:539`)**: when `D.P.binIdx = ∅`, the entire joint feasible set
`{(x, y, η, μ, ν) | CCGDROMasterFeasible D scenarios x y η μ ν}` is convex. -/
theorem convex_ccgDROMasterFeasibleSet_of_continuous (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (hcont : D.P.binIdx = ∅) {r : ℕ} (scenarios : Fin r → (D.κ → (ιv → ℝ))) :
    Convex ℝ {z : (ιx → ℝ) × (Fin r → D.κ → (ιy → ℝ)) × ℝ × ℝ × ℝ |
      CCGDROMasterFeasible D scenarios z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2} := by
  rintro ⟨x₁, y₁, η₁, μ₁, ν₁⟩ ⟨hx₁, hν₁, hrec₁, hexp₁⟩
    ⟨x₂, y₂, η₂, μ₂, ν₂⟩ ⟨hx₂, hν₂, hrec₂, hexp₂⟩ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    ccgDROMasterFeasible_iff] at hx₁ hν₁ hrec₁ hexp₁ hx₂ hν₂ hrec₂ hexp₂ ⊢
  have hx₁_lin : D.P.A *ᵥ x₁ ≤ D.P.q := ((D.P.firstStageFeasible_iff x₁).1 hx₁).1
  have hx₂_lin : D.P.A *ᵥ x₂ ≤ D.P.q := ((D.P.firstStageFeasible_iff x₂).1 hx₂).1
  refine ⟨(D.P.firstStageFeasible_iff _).2 ⟨?_, fun _ hi ↦ by simp [hcont] at hi⟩,
    ?_, fun i k ↦ ?_, fun i ↦ ?_⟩
  · exact D.P.A.convex_halfspacePolyhedron D.P.q hx₁_lin hx₂_lin ha hb hab
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab
      simp [hab, hν₂]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hν₁) (mul_nonneg hb hν₂.le)
  · rw [D.P.mem_recourseSet_iff_add_le]
    intro row
    have h1 := mul_le_mul_of_nonneg_left
      ((D.P.mem_recourseSet_iff_add_le.1 (hrec₁ i k)) row) ha
    have h2 := mul_le_mul_of_nonneg_left
      ((D.P.mem_recourseSet_iff_add_le.1 (hrec₂ i k)) row) hb
    have hh : D.P.h row = a * D.P.h row + b * D.P.h row := by
      calc D.P.h row = (a + b) * D.P.h row := by rw [hab, one_mul]
        _ = a * D.P.h row + b * D.P.h row := add_mul a b (D.P.h row)
    have hM : (D.P.M *ᵥ scenarios i k) row =
        a * (D.P.M *ᵥ scenarios i k) row + b * (D.P.M *ᵥ scenarios i k) row := by
      calc (D.P.M *ᵥ scenarios i k) row
          = (a + b) * (D.P.M *ᵥ scenarios i k) row := by rw [hab, one_mul]
        _ = a * (D.P.M *ᵥ scenarios i k) row + b * (D.P.M *ᵥ scenarios i k) row := add_mul _ _ _
    simp only [Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul, smul_eq_mul] at h1 h2 ⊢
    linarith
  · have hsub := convex_mpExpSublevel D (x := (y₁ i, η₁, μ₁, ν₁)) ⟨hν₁, hexp₁ i⟩
      (y := (y₂ i, η₂, μ₂, ν₂)) ⟨hν₂, hexp₂ i⟩ ha hb hab
    exact hsub.2

/-- **Joint convexity of the Remark 6 epigraph master problem (`\eqref{eq:mp_exp_reform}`) for
continuous first-stage variables (Remark 7)**: when `D.P.binIdx = ∅`, the entire joint feasible set
`{(x, y, φ, η, μ, ν) | CCGDROMasterEpigraphFeasible D scenarios x y φ η μ ν}` is convex. -/
theorem convex_ccgDROMasterEpigraphFeasibleSet_of_continuous (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (hcont : D.P.binIdx = ∅) {r : ℕ} (scenarios : Fin r → (D.κ → (ιv → ℝ))) :
    Convex ℝ {z : (ιx → ℝ) × (Fin r → D.κ → (ιy → ℝ)) × (D.κ → ℝ) × ℝ × ℝ × ℝ |
      CCGDROMasterEpigraphFeasible D scenarios z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1
        z.2.2.2.2.2} := by
  rintro ⟨x₁, y₁, φ₁, η₁, μ₁, ν₁⟩ ⟨hx₁, hν₁, hrec₁, h17a₁, hlin₁⟩
    ⟨x₂, y₂, φ₂, η₂, μ₂, ν₂⟩ ⟨hx₂, hν₂, hrec₂, h17a₂, hlin₂⟩ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    ccgDROMasterEpigraphFeasible_iff] at hx₁ hν₁ hrec₁ h17a₁ hlin₁ hx₂ hν₂ hrec₂ h17a₂ hlin₂ ⊢
  have hbase := convex_ccgDROMasterFeasibleSet_of_continuous D hcont scenarios
    (x := (x₁, y₁, η₁, μ₁, ν₁)) ⟨hx₁, hν₁, hrec₁, fun i ↦
      (klDualObj_mono_right D.hpBar_nonneg D.ρ (hlin₁ i) μ₁ hν₁.le).trans h17a₁⟩
    (y := (x₂, y₂, η₂, μ₂, ν₂)) ⟨hx₂, hν₂, hrec₂, fun i ↦
      (klDualObj_mono_right D.hpBar_nonneg D.ρ (hlin₂ i) μ₂ hν₂.le).trans h17a₂⟩ ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    ccgDROMasterFeasible_iff] at hbase
  have h17a_comb := convex_mp17aSublevel D (x := (φ₁, η₁, μ₁, ν₁)) ⟨hν₁, h17a₁⟩
    (y := (φ₂, η₂, μ₂, ν₂)) ⟨hν₂, h17a₂⟩ ha hb hab
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, h17a_comb.2, fun i k ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hlin₁ i k) ha)
    (mul_le_mul_of_nonneg_left (hlin₂ i k) hb)

/-- Explicit `2 × 2` Hessian matrix `\nabla^2 f(x, y)` of the exponential perspective function
`f(x, y) = x \exp(y / x - 1)` (`\eqref{eq:hessian}`, `main.tex:771–777`). -/
noncomputable def expPerspectiveHessian (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![y ^ 2 / x ^ 3 * Real.exp (y / x - 1), -y / x ^ 2 * Real.exp (y / x - 1);
    -y / x ^ 2 * Real.exp (y / x - 1), 1 / x * Real.exp (y / x - 1)]

/-- Definitional equality for `expPerspectiveHessian`. -/
lemma expPerspectiveHessian_def (x y : ℝ) :
    expPerspectiveHessian x y =
      !![y ^ 2 / x ^ 3 * Real.exp (y / x - 1), -y / x ^ 2 * Real.exp (y / x - 1);
        -y / x ^ 2 * Real.exp (y / x - 1), 1 / x * Real.exp (y / x - 1)] := by
  simp only [expPerspectiveHessian]

/-- Symmetry of `expPerspectiveHessian x y`. -/
lemma expPerspectiveHessian_isSymm (x y : ℝ) : (expPerspectiveHessian x y).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [expPerspectiveHessian]

/-- Quadratic form identity for `expPerspectiveHessian x y` (`\eqref{eq:hessian}`). -/
lemma expPerspectiveHessian_quadForm_eq (x y : ℝ) (v : Fin 2 → ℝ) :
    star v ⬝ᵥ (expPerspectiveHessian x y *ᵥ v) =
      (v 0) ^ 2 * (y ^ 2 / x ^ 3 * Real.exp (y / x - 1)) +
        2 * (v 0) * (v 1) * (-y / x ^ 2 * Real.exp (y / x - 1)) +
        (v 1) ^ 2 * (1 / x * Real.exp (y / x - 1)) := by
  simp only [expPerspectiveHessian, dotProduct, mulVec, star_trivial, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  ring

/-- **Positive semidefiniteness of the Hessian matrix `\nabla^2 f(x, y)` (`\eqref{eq:hessian}`,
`main.tex:771–778`)**: for every `0 < x` and `y : ℝ`, `expPerspectiveHessian x y` is positive
semidefinite (`Matrix.PosSemidef`). -/
theorem expPerspectiveHessian_posSemidef {x : ℝ} (hx : 0 < x) (y : ℝ) :
    (expPerspectiveHessian x y).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨expPerspectiveHessian_isSymm x y, fun v ↦ ?_⟩
  rw [expPerspectiveHessian_quadForm_eq]
  exact Optimization.expPerspective_hessian_quadForm_nonneg hx y (v 0) (v 1)

end Remark7Convexity

end Papers.arxiv_2502_11867

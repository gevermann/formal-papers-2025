module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Gioni Mexi, Ksenia Bestuzheva,
   "Sparsity-driven Aggregation of Mixed Integer Programs", arXiv:2502.01192,
   https://arxiv.org/abs/2502.01192. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01192.Defs
public import Papers.arxiv_2502_01192.MarchandWolsey

/-!
# Optimization-Driven LP Aggregation Algorithm, Example 2, and Theoretical Properties

This module formalizes Sections 5 and 6 of Liding Xu, Gioni Mexi, and Ksenia Bestuzheva,
*Sparsity-driven Aggregation of Mixed Integer Programs* (`arXiv:2502.01192`,
`lipics-v2021-sample-article.tex`, lines 427–428 and 582–764) under standard Lean axioms:

- **Unified constraint aggregation** (`section UnifiedAggregation`): models normal constraints,
  explicit variable upper bounds, and implied variable upper bounds over a single sum index
  `UnifiedRow`, proves feasible-region equivalence (`mem_milpNonnegRegion_unified_iff`),
  surrogate validity (`unified_surrogate_valid`), exact realization of nonpositive-coefficient
  bound substitution (`boundSubst_neg_eq_unified_surrogate`), and a nontrivial witness of
  simultaneous positive fractional bound multipliers (`unified_free_bound_multipliers_witness`).
- **Stage 1 active support and Stage 2 iterative reweighted LP** (`section Algorithm3`): defines
  `activeRows`, proves support-restriction equivalence (`restrict_activeRows_equiv`), defines
  `badDensity` and the reweighted LP `reweightedProb` with unconditional attainment
  (`reweightedProb_attainment`), defines `cwbReweight`/`cwbVectorReweight` and proves positivity
  and relative boost (`cwbReweight_pos`, `cwbReweight_relative_boost`), and constructs valid
  bounded multi-round algorithm executions (`LpAggrTrace`, `exists_lpAggrTrace`,
  `lpAggrTrace_valid_milpNonneg`).
- **Example 2** (`section Example2`): establishes the explicit eq. (16) lasso objective on
  `ex1A` (`ex2_obj_formula`), perturbation stability of `ex1Sol = (1, 1, 2)` for all nonnegative
  weights (`ex2_sol_optimal_all_nonneg_weights`), and strict elimination of both bad variables for
  all positive weights in contrast with `ex1_mw_always_fails`
  (`ex2_minimizer_eliminates_all_pos_weights`).
- **Section 6 properties** (`section Section6Properties`): positive-scale invariance of halfspaces,
  bad-variable support, and c-MIR cuts (`surrogate_pos_scale_invariant`), pure-ILP cosparsity and
  projected CG cuts (`pureIlp_cosparsity_zero`), active-row nonzero bounds
  (`activeRows_surrogate_nnz_le`), and bad-column sparsity ratios
  (`badColsInAggr_subset_totalBadColsInRows`, `badColsInAggr_card_le`, `badCols_ratio_mem_Icc`).

## Main declarations

- `UnifiedRow`, `unifiedMatrix`, `unifiedRhs`, `mem_milpNonnegRegion_unified_iff`,
  `unified_surrogate_valid`, `boundSubst_neg_eq_unified_surrogate`,
  `unified_free_bound_multipliers_witness`.
- `activeRows`, `restrict_activeRows_equiv`, `badDensity`, `reweightedProb`,
  `reweightedProb_attainment`, `cwbReweight`, `cwbVectorReweight`, `cwbReweight_pos`,
  `cwbReweight_relative_boost`, `LpAggrTrace`, `exists_lpAggrTrace`,
  `lpAggrTrace_valid_milpNonneg`.
- `ex2Weights`, `ex2LassoProb`, `ex2_obj_formula`, `ex2_sol_optimal_all_nonneg_weights`,
  `ex2_minimizer_eliminates_all_pos_weights`.
- `badColsInAggr`, `totalBadColsInRows`, `badColsRatio`,
  `badColsInAggr_subset_totalBadColsInRows`, `badColsInAggr_card_le`, `badCols_ratio_mem_Icc`,
  `surrogate_pos_scale_invariant`, `pureIlp_cosparsity_zero`, `activeRows_surrogate_nnz_le`.

## Source correspondence

- `lipics-v2021-sample-article.tex`:
  - Section 3 (lines 427–428) and Section 5 (line 588): unified constraint aggregation.
  - Section 5 (lines 591–652): Stage 1 active support, Stage 2 reweighted LP `\eqref{lp.iter}`,
    reweighting rule, and `\Cref{algo.lp}`.
  - Section 5 (lines 655–661): Example 2 and weight-perturbation stability.
  - Section 6 (lines 678–764): starting-row scaling invariance, pure-ILP behavior, and sparsity
    metrics (`\Cref{tab:metrics}`).

## Formalization Notes

See `Papers/arxiv_2502_01192/Errata.lean` and `README.md#formalization-notes` for the
iterative reweighting update rule discrepancy resolved via `cwbReweight`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2502_01192

/-! ### Section 5.1: Unified Constraint Aggregation -/

section UnifiedAggregation

/-- Unified row index type combining normal constraints (`RowBar`), explicit variable upper
bounds (`Cont ⊕ IntVar`), and implied continuous variable upper bounds (`Σ j : Cont, J j`). -/
abbrev UnifiedRow (RowBar Cont IntVar : Type*) (J : Cont → Finset IntVar) : Type _ :=
  RowBar ⊕ (Cont ⊕ IntVar) ⊕ (Σ j : Cont, J j)

/-- Unified constraint matrix stacking normal rows `A'`, explicit upper-bound rows
`e_k^T`, and implied upper-bound rows `e_j^T - dImp j j' e_{j'}^T`. -/
noncomputable def unifiedMatrix {RowBar Cont IntVar : Type*} {J : Cont → Finset IntVar}
    [DecidableEq Cont] [DecidableEq IntVar]
    (A' : Matrix RowBar (Cont ⊕ IntVar) ℝ) (dImp : Cont → IntVar → ℝ) :
    Matrix (UnifiedRow RowBar Cont IntVar J) (Cont ⊕ IntVar) ℝ :=
  Matrix.of fun r col ↦
    match r with
    | .inl r₀ => A' r₀ col
    | .inr (.inl k) => Pi.single (M := fun _ : Cont ⊕ IntVar ↦ ℝ) k 1 col
    | .inr (.inr ⟨j, j'⟩) =>
      Pi.single (M := fun _ : Cont ⊕ IntVar ↦ ℝ) (Sum.inl j) 1 col -
        dImp j j'.1 * Pi.single (M := fun _ : Cont ⊕ IntVar ↦ ℝ) (Sum.inr j'.1) 1 col

/-- Definitional equality for `unifiedMatrix`. -/
lemma unifiedMatrix_def {RowBar Cont IntVar : Type*} {J : Cont → Finset IntVar}
    [DecidableEq Cont] [DecidableEq IntVar]
    (A' : Matrix RowBar (Cont ⊕ IntVar) ℝ) (dImp : Cont → IntVar → ℝ) :
    unifiedMatrix (J := J) A' dImp =
      Matrix.of fun r col ↦
        match r with
        | .inl r₀ => A' r₀ col
        | .inr (.inl k) => Pi.single (M := fun _ : Cont ⊕ IntVar ↦ ℝ) k 1 col
        | .inr (.inr ⟨j, j'⟩) =>
          Pi.single (M := fun _ : Cont ⊕ IntVar ↦ ℝ) (Sum.inl j) 1 col -
            dImp j j'.1 * Pi.single (M := fun _ : Cont ⊕ IntVar ↦ ℝ) (Sum.inr j'.1) 1 col :=
  rfl

@[simp, grind =]
lemma unifiedMatrix_inl {RowBar Cont IntVar : Type*} {J : Cont → Finset IntVar}
    [DecidableEq Cont] [DecidableEq IntVar]
    (A' : Matrix RowBar (Cont ⊕ IntVar) ℝ) (dImp : Cont → IntVar → ℝ)
    (r₀ : RowBar) (col : Cont ⊕ IntVar) :
    unifiedMatrix (J := J) A' dImp (.inl r₀) col = A' r₀ col :=
  rfl

@[simp, grind =]
lemma unifiedMatrix_inr_inl {RowBar Cont IntVar : Type*} {J : Cont → Finset IntVar}
    [DecidableEq Cont] [DecidableEq IntVar]
    (A' : Matrix RowBar (Cont ⊕ IntVar) ℝ) (dImp : Cont → IntVar → ℝ)
    (k col : Cont ⊕ IntVar) :
    unifiedMatrix (J := J) A' dImp (.inr (.inl k)) col =
      Pi.single (M := fun _ : Cont ⊕ IntVar ↦ ℝ) k 1 col :=
  rfl

@[simp, grind =]
lemma unifiedMatrix_inr_inr {RowBar Cont IntVar : Type*} {J : Cont → Finset IntVar}
    [DecidableEq Cont] [DecidableEq IntVar]
    (A' : Matrix RowBar (Cont ⊕ IntVar) ℝ) (dImp : Cont → IntVar → ℝ)
    (j : Cont) (j' : J j) (col : Cont ⊕ IntVar) :
    unifiedMatrix (J := J) A' dImp (.inr (.inr ⟨j, j'⟩)) col =
      Pi.single (M := fun _ : Cont ⊕ IntVar ↦ ℝ) (Sum.inl j) 1 col -
        dImp j j'.1 * Pi.single (M := fun _ : Cont ⊕ IntVar ↦ ℝ) (Sum.inr j'.1) 1 col :=
  rfl

/-- Unified right-hand side stacking `b'`, explicit upper bounds `u`, and implied upper bounds
`uImp`. -/
def unifiedRhs {RowBar Cont IntVar : Type*} {J : Cont → Finset IntVar}
    (b' : RowBar → ℝ) (u : Cont ⊕ IntVar → ℝ) (uImp : Cont → IntVar → ℝ) :
    UnifiedRow RowBar Cont IntVar J → ℝ
  | .inl r₀ => b' r₀
  | .inr (.inl k) => u k
  | .inr (.inr ⟨j, j'⟩) => uImp j j'.1

/-- Definitional equality for `unifiedRhs`. -/
lemma unifiedRhs_def {RowBar Cont IntVar : Type*} {J : Cont → Finset IntVar}
    (b' : RowBar → ℝ) (u : Cont ⊕ IntVar → ℝ) (uImp : Cont → IntVar → ℝ) :
    unifiedRhs (J := J) b' u uImp = fun
      | .inl r₀ => b' r₀
      | .inr (.inl k) => u k
      | .inr (.inr ⟨j, j'⟩) => uImp j j'.1 :=
  rfl

@[simp, grind =]
lemma unifiedRhs_inl {RowBar Cont IntVar : Type*} {J : Cont → Finset IntVar}
    (b' : RowBar → ℝ) (u : Cont ⊕ IntVar → ℝ) (uImp : Cont → IntVar → ℝ) (r₀ : RowBar) :
    unifiedRhs (J := J) b' u uImp (.inl r₀) = b' r₀ :=
  rfl

@[simp, grind =]
lemma unifiedRhs_inr_inl {RowBar Cont IntVar : Type*} {J : Cont → Finset IntVar}
    (b' : RowBar → ℝ) (u : Cont ⊕ IntVar → ℝ) (uImp : Cont → IntVar → ℝ)
    (k : Cont ⊕ IntVar) :
    unifiedRhs (J := J) b' u uImp (.inr (.inl k)) = u k :=
  rfl

@[simp, grind =]
lemma unifiedRhs_inr_inr {RowBar Cont IntVar : Type*} {J : Cont → Finset IntVar}
    (b' : RowBar → ℝ) (u : Cont ⊕ IntVar → ℝ) (uImp : Cont → IntVar → ℝ)
    (j : Cont) (j' : J j) :
    unifiedRhs (J := J) b' u uImp (.inr (.inr ⟨j, j'⟩)) = uImp j j'.1 :=
  rfl

private lemma unifiedMatrix_mulVec_inl {RowBar Cont IntVar : Type*} {J : Cont → Finset IntVar}
    [Fintype Cont] [Fintype IntVar] [DecidableEq Cont] [DecidableEq IntVar]
    (A' : Matrix RowBar (Cont ⊕ IntVar) ℝ) (dImp : Cont → IntVar → ℝ)
    (x : Cont ⊕ IntVar → ℝ) (r₀ : RowBar) :
    (unifiedMatrix (J := J) A' dImp *ᵥ x) (.inl r₀) = (A' *ᵥ x) r₀ := by
  simp [Matrix.mulVec, dotProduct]

private lemma unifiedMatrix_mulVec_inr_inl {RowBar Cont IntVar : Type*} {J : Cont → Finset IntVar}
    [Fintype Cont] [Fintype IntVar] [DecidableEq Cont] [DecidableEq IntVar]
    (A' : Matrix RowBar (Cont ⊕ IntVar) ℝ) (dImp : Cont → IntVar → ℝ)
    (x : Cont ⊕ IntVar → ℝ) (k : Cont ⊕ IntVar) :
    (unifiedMatrix (J := J) A' dImp *ᵥ x) (.inr (.inl k)) = x k := by
  rw [Matrix.mulVec, dotProduct]
  simp only [unifiedMatrix_inr_inl, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma unifiedMatrix_mulVec_inr_inr {RowBar Cont IntVar : Type*} {J : Cont → Finset IntVar}
    [Fintype Cont] [Fintype IntVar] [DecidableEq Cont] [DecidableEq IntVar]
    (A' : Matrix RowBar (Cont ⊕ IntVar) ℝ) (dImp : Cont → IntVar → ℝ)
    (x : Cont ⊕ IntVar → ℝ) (j : Cont) (j' : J j) :
    (unifiedMatrix (J := J) A' dImp *ᵥ x) (.inr (.inr ⟨j, j'⟩)) =
      x (.inl j) - dImp j j'.1 * x (.inr j'.1) := by
  rw [Matrix.mulVec, dotProduct]
  simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, Finset.sum_ite_eq']

/-- **Feasible-region equivalence for unified constraint aggregation**: the nonnegative MILP
feasible region of the unified system `(unifiedMatrix A' dImp, unifiedRhs b' u uImp)` coincides
with `milpNonnegRegion A' b' ∩ boundRegion u J uImp dImp`. -/
theorem mem_milpNonnegRegion_unified_iff {RowBar Cont IntVar : Type*}
    [Fintype Cont] [Fintype IntVar] [DecidableEq Cont] [DecidableEq IntVar]
    (A' : Matrix RowBar (Cont ⊕ IntVar) ℝ) (b' : RowBar → ℝ)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (x : Cont ⊕ IntVar → ℝ) :
    x ∈ milpNonnegRegion (unifiedMatrix (J := J) A' dImp) (unifiedRhs (J := J) b' u uImp) ↔
      x ∈ milpNonnegRegion A' b' ∩ boundRegion u J uImp dImp := by
  rw [Set.mem_inter_iff, mem_milpNonnegRegion_iff, mem_milpNonnegRegion_iff, mem_boundRegion_iff]
  constructor
  · rintro ⟨hUx, hx0, hxZ⟩
    refine ⟨⟨fun r₀ ↦ ?_, hx0, hxZ⟩, fun k ↦ ?_, fun j j' hj' ↦ ?_⟩
    · simpa only [unifiedMatrix_mulVec_inl, unifiedRhs_inl] using hUx (.inl r₀)
    · simpa only [unifiedMatrix_mulVec_inr_inl, unifiedRhs_inr_inl] using hUx (.inr (.inl k))
    · have himp := hUx (.inr (.inr ⟨j, ⟨j', hj'⟩⟩))
      rw [unifiedMatrix_mulVec_inr_inr, unifiedRhs_inr_inr] at himp
      linarith
  · rintro ⟨⟨hAx, hx0, hxZ⟩, hu, himp⟩
    refine ⟨fun r ↦ ?_, hx0, hxZ⟩
    rcases r with r₀ | (k | ⟨j, ⟨j', hj'⟩⟩)
    · rw [unifiedMatrix_mulVec_inl, unifiedRhs_inl]; exact hAx r₀
    · rw [unifiedMatrix_mulVec_inr_inl, unifiedRhs_inr_inl]; exact hu k
    · rw [unifiedMatrix_mulVec_inr_inr, unifiedRhs_inr_inr]; linarith [himp j j' hj']

/-- **Unified surrogate inequality validity**: every nonnegative multiplier vector `lamU ≥ 0` on
`UnifiedRow RowBar Cont IntVar J` yields a valid surrogate inequality on
`milpNonnegRegion A' b' ∩ boundRegion u J uImp dImp`. -/
theorem unified_surrogate_valid {RowBar Cont IntVar : Type*}
    [Fintype RowBar] [Fintype Cont] [Fintype IntVar] [DecidableEq Cont] [DecidableEq IntVar]
    (A' : Matrix RowBar (Cont ⊕ IntVar) ℝ) (b' : RowBar → ℝ)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    {lamU : UnifiedRow RowBar Cont IntVar J → ℝ} (hlamU : 0 ≤ lamU)
    {x : Cont ⊕ IntVar → ℝ}
    (hx : x ∈ milpNonnegRegion A' b' ∩ boundRegion u J uImp dImp) :
    LinearProgramming.surrogateRow (unifiedMatrix A' dImp) lamU ⬝ᵥ x ≤
      LinearProgramming.surrogateRhs (unifiedRhs b' u uImp) lamU :=
  surrogate_valid_milpNonneg (unifiedMatrix A' dImp) (unifiedRhs b' u uImp) hlamU
    ((mem_milpNonnegRegion_unified_iff A' b' u J uImp dImp x).mpr hx)

/-- **Unified realization of nonpositive-coefficient bound substitution**: given normal multipliers
`0 ≤ lam'` whose surrogate row `α = surrogateRow A' lam'` satisfies `∀ j : Cont, α (.inl j) ≤ 0`
and a valid bound choice `choice`, there is a nonnegative unified multiplier `lamU ≥ 0` supported on
normal rows plus the single chosen bound per continuous variable whose unified surrogate row
eliminates all continuous variables, equals `boundSubstCoeff α dImp choice` on integer variables,
and has unified surrogate right-hand side `boundSubstRhs α β u uImp choice`. -/
theorem boundSubst_neg_eq_unified_surrogate {RowBar Cont IntVar : Type*}
    [Fintype RowBar] [Fintype Cont] [Fintype IntVar] [DecidableEq Cont] [DecidableEq IntVar]
    (A' : Matrix RowBar (Cont ⊕ IntVar) ℝ) (b' : RowBar → ℝ)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    {lam' : RowBar → ℝ} (hlam' : 0 ≤ lam')
    (hα : ∀ j : Cont, LinearProgramming.surrogateRow A' lam' (.inl j) ≤ 0)
    {choice : Cont → Option IntVar} (hchoice : ∀ j j', choice j = some j' → j' ∈ J j) :
    let α := LinearProgramming.surrogateRow A' lam'
    let β := LinearProgramming.surrogateRhs b' lam'
    ∃ lamU : UnifiedRow RowBar Cont IntVar J → ℝ,
      0 ≤ lamU ∧
      (∀ r₀ : RowBar, lamU (.inl r₀) = lam' r₀) ∧
      (∀ k : IntVar, lamU (.inr (.inl (.inr k))) = 0) ∧
      (∀ j : Cont, lamU (.inr (.inl (.inl j))) ≠ 0 → choice j = none) ∧
      (∀ j : Cont, ∀ p : J j, lamU (.inr (.inr ⟨j, p⟩)) ≠ 0 → choice j = some p.1) ∧
      (∀ j : Cont, LinearProgramming.surrogateRow (unifiedMatrix A' dImp) lamU (.inl j) = 0) ∧
      (∀ k : IntVar, LinearProgramming.surrogateRow (unifiedMatrix A' dImp) lamU (.inr k) =
        boundSubstCoeff α dImp choice k) ∧
      LinearProgramming.surrogateRhs (unifiedRhs b' u uImp) lamU =
        boundSubstRhs α β u uImp choice := by
  classical
  dsimp only
  set α := LinearProgramming.surrogateRow A' lam'
  set β := LinearProgramming.surrogateRhs b' lam'
  let lamU : UnifiedRow RowBar Cont IntVar J → ℝ := fun
    | .inl r₀ => lam' r₀
    | .inr (.inl (.inl j)) => if choice j = none then -α (.inl j) else 0
    | .inr (.inl (.inr _)) => 0
    | .inr (.inr ⟨j, p⟩) => if choice j = some p.1 then -α (.inl j) else 0
  have hlamU : 0 ≤ lamU := by
    rintro (r₀ | ((j | k) | ⟨j, p⟩))
    · exact hlam' r₀
    · dsimp only [lamU]; split_ifs
      · exact neg_nonneg.mpr (hα j)
      · exact le_rfl
    · exact le_rfl
    · dsimp only [lamU]; split_ifs
      · exact neg_nonneg.mpr (hα j)
      · exact le_rfl
  have hrow_eq : ∀ col : Cont ⊕ IntVar,
      LinearProgramming.surrogateRow (unifiedMatrix (J := J) A' dImp) lamU col =
        α col +
          (∑ j : Cont, (if choice j = none then -α (.inl j) else 0) *
            Pi.single (M := fun _ : Cont ⊕ IntVar ↦ ℝ) (Sum.inl j) 1 col) +
          ∑ j : Cont, ∑ p : J j, (if choice j = some p.1 then -α (.inl j) else 0) *
            (Pi.single (M := fun _ : Cont ⊕ IntVar ↦ ℝ) (Sum.inl j) 1 col -
              dImp j p.1 * Pi.single (M := fun _ : Cont ⊕ IntVar ↦ ℝ) (Sum.inr p.1) 1 col) := by
    intro col
    rw [LinearProgramming.surrogateRow_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sigma]
    have hnor : ∑ r₀ : RowBar, unifiedMatrix (J := J) A' dImp (.inl r₀) col * lamU (.inl r₀) =
        α col := by
      simp only [unifiedMatrix_inl, lamU, α, LinearProgramming.surrogateRow_apply]
    have hint0 : ∑ k : IntVar,
        unifiedMatrix (J := J) A' dImp (.inr (.inl (.inr k))) col *
          lamU (.inr (.inl (.inr k))) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ by simp [lamU]
    rw [hnor, hint0, add_zero, add_assoc]
    congr 1
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [unifiedMatrix_inr_inl, lamU, mul_comm]
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      simp [unifiedMatrix_inr_inr, lamU, mul_comm]
  have hinner_cont : ∀ j j₀ : Cont,
      (∑ p : J j, (if choice j = some p.1 then -α (.inl j) else 0) *
        (Pi.single (M := fun _ : Cont ⊕ IntVar ↦ ℝ) (Sum.inl j) 1 (.inl j₀) -
          dImp j p.1 * Pi.single (M := fun _ : Cont ⊕ IntVar ↦ ℝ) (Sum.inr p.1) 1 (.inl j₀))) =
        if j = j₀ then (match choice j with | none => 0 | some _ => -α (.inl j)) else 0 := by
    intro j j₀
    by_cases hjj : j = j₀
    · subst hjj
      simp only [↓reduceIte, Pi.single_eq_same, Pi.single_eq_of_ne Sum.inl_ne_inr, mul_zero,
        sub_zero, mul_one]
      cases hc : choice j with
      | none => simp
      | some j' =>
        have hj' : j' ∈ J j := hchoice j j' hc
        rw [Finset.sum_eq_single (⟨j', hj'⟩ : J j)]
        · simp
        · intro p _ hp
          have hne : p.1 ≠ j' := fun h ↦ hp (Subtype.ext h)
          simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ (⟨j', hj'⟩ : J j)) hmem
    · simp only [hjj, ↓reduceIte, Pi.single_eq_of_ne (Sum.inl_injective.ne hjj).symm,
        Pi.single_eq_of_ne Sum.inl_ne_inr, mul_zero, sub_self, Finset.sum_const_zero]
  have hcont : ∀ j₀ : Cont,
      LinearProgramming.surrogateRow (unifiedMatrix (J := J) A' dImp) lamU (.inl j₀) = 0 := by
    intro j₀
    rw [hrow_eq]
    have h1 : (∑ j : Cont, (if choice j = none then -α (.inl j) else 0) *
        Pi.single (M := fun _ : Cont ⊕ IntVar ↦ ℝ) (Sum.inl j) 1 (.inl j₀)) =
        if choice j₀ = none then -α (.inl j₀) else 0 := by
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne (Sum.inl_injective.ne hj).symm]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    have h2 : (∑ j : Cont, ∑ p : J j, (if choice j = some p.1 then -α (.inl j) else 0) *
        (Pi.single (M := fun _ : Cont ⊕ IntVar ↦ ℝ) (Sum.inl j) 1 (.inl j₀) -
          dImp j p.1 * Pi.single (M := fun _ : Cont ⊕ IntVar ↦ ℝ) (Sum.inr p.1) 1 (.inl j₀))) =
        match choice j₀ with | none => 0 | some _ => -α (.inl j₀) := by
      simp_rw [fun j ↦ hinner_cont j j₀]
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    rw [h1, h2]
    cases choice j₀ <;> simp
  have hint : ∀ k : IntVar,
      LinearProgramming.surrogateRow (unifiedMatrix (J := J) A' dImp) lamU (.inr k) =
        boundSubstCoeff α dImp choice k := by
    intro k
    rw [hrow_eq, boundSubstCoeff_apply]
    have h1 : (∑ j : Cont, (if choice j = none then -α (.inl j) else 0) *
        Pi.single (M := fun _ : Cont ⊕ IntVar ↦ ℝ) (Sum.inl j) 1 (.inr k)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp
    have h2 : (∑ j : Cont, ∑ p : J j, (if choice j = some p.1 then -α (.inl j) else 0) *
        (Pi.single (M := fun _ : Cont ⊕ IntVar ↦ ℝ) (Sum.inl j) 1 (.inr k) -
          dImp j p.1 * Pi.single (M := fun _ : Cont ⊕ IntVar ↦ ℝ) (Sum.inr p.1) 1 (.inr k))) =
        ∑ j : Cont, if choice j = some k then α (.inl j) * dImp j k else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.single_eq_of_ne Sum.inr_ne_inl, zero_sub]
      cases hc : choice j with
      | none => simp
      | some j' =>
        by_cases hk : j' = k
        · subst hk
          simp only [↓reduceIte]
          have hj' : j' ∈ J j := hchoice j j' hc
          rw [Finset.sum_eq_single (⟨j', hj'⟩ : J j)]
          · simp
          · intro p _ hp
            have hne : p.1 ≠ j' := fun h ↦ hp (Subtype.ext h)
            simp [hne.symm]
          · intro hmem; exact absurd (Finset.mem_univ (⟨j', hj'⟩ : J j)) hmem
        · simp only [hk, ↓reduceIte, Option.some.injEq]
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          by_cases hp : j' = p.1
          · rw [← hp, Pi.single_eq_of_ne (Sum.inr_injective.ne hk).symm]; ring
          · simp [hp]
    rw [h1, add_zero, h2]
  have hrhs : LinearProgramming.surrogateRhs (unifiedRhs (J := J) b' u uImp) lamU =
      boundSubstRhs α β u uImp choice := by
    rw [LinearProgramming.surrogateRhs_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sigma, boundSubstRhs_def]
    have hnor : ∑ r₀ : RowBar, lamU (.inl r₀) * unifiedRhs (J := J) b' u uImp (.inl r₀) = β := by
      simp [lamU, β, LinearProgramming.surrogateRhs_apply]
    have hint0 : ∑ k : IntVar, lamU (.inr (.inl (.inr k))) *
        unifiedRhs (J := J) b' u uImp (.inr (.inl (.inr k))) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ by simp [lamU]
    have himp : (∑ j : Cont, ∑ p : J j, lamU (.inr (.inr ⟨j, p⟩)) *
        unifiedRhs (J := J) b' u uImp (.inr (.inr ⟨j, p⟩))) =
        ∑ j : Cont, match choice j with | none => 0 | some j' => -α (.inl j) * uImp j j' := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases hc : choice j with
      | none => simp [lamU, hc]
      | some j' =>
        have hj' : j' ∈ J j := hchoice j j' hc
        rw [Finset.sum_eq_single (⟨j', hj'⟩ : J j)]
        · simp [lamU, hc]
        · intro p _ hp
          have hne : p.1 ≠ j' := fun h ↦ hp (Subtype.ext h)
          simp [lamU, hc, hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ (⟨j', hj'⟩ : J j)) hmem
    have hexp : (∑ j : Cont, lamU (.inr (.inl (.inl j))) *
        unifiedRhs (J := J) b' u uImp (.inr (.inl (.inl j)))) =
        ∑ j : Cont, match choice j with | none => -α (.inl j) * u (.inl j) | some _ => 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases hc : choice j with
      | none => simp [lamU, hc]
      | some _ => simp [lamU, hc]
    rw [hnor, hint0, add_zero, hexp, himp, ← Finset.sum_add_distrib, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases choice j <;> simp
  refine ⟨lamU, hlamU, fun _ ↦ rfl, fun _ ↦ rfl, fun j hj ↦ ?_, fun j p hp ↦ ?_, hcont, hint,
    hrhs⟩
  · by_contra hne
    simp [lamU, hne] at hj
  · by_contra hne
    simp [lamU, hne] at hp

/-- **Witness of unrestricted fractional bound multipliers in unified aggregation**: on a concrete
nonempty MILP with one normal constraint, one continuous variable, one integer variable, and both an
explicit upper bound `u` and an implied upper bound `uImp`, any pair of positive multipliers
`t₁, t₂ > 0` can be placed simultaneously on the explicit and implied bound rows of the same
continuous variable (for example `t₁ = 1/3`, `t₂ = 2/3` outside `{0, 1}`), projecting out the
continuous variable and yielding a valid surrogate inequality. -/
theorem unified_free_bound_multipliers_witness :
    let A' : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.of fun _ col ↦
      match col with | .inl _ => -1 | .inr _ => 1
    let b' : Fin 1 → ℝ := fun _ ↦ 0
    let u : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 2) (fun _ ↦ 1)
    let J : Fin 1 → Finset (Fin 1) := fun _ ↦ {0}
    let uImp : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let dImp : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) ∈
      milpNonnegRegion A' b' ∩ boundRegion u J uImp dImp) ∧
    (∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ →
      ∃ lamU : UnifiedRow (Fin 1) (Fin 1) (Fin 1) J → ℝ,
        0 ≤ lamU ∧
        lamU (.inr (.inl (.inl 0))) = t₁ ∧
        lamU (.inr (.inr ⟨0, ⟨0, Finset.mem_singleton_self 0⟩⟩)) = t₂ ∧
        LinearProgramming.surrogateRow (unifiedMatrix A' dImp) lamU (.inl 0) = 0 ∧
        LinearProgramming.surrogateRow (unifiedMatrix A' dImp) lamU (.inr 0) = t₁ ∧
        LinearProgramming.surrogateRhs (unifiedRhs b' u uImp) lamU = 2 * t₁ + t₂ ∧
        ∀ x ∈ milpNonnegRegion A' b' ∩ boundRegion u J uImp dImp,
          t₁ * x (.inr 0) ≤ 2 * t₁ + t₂) := by
  dsimp only
  let A' : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.of fun _ col ↦
    match col with | .inl _ => -1 | .inr _ => 1
  let b' : Fin 1 → ℝ := fun _ ↦ 0
  let u : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 2) (fun _ ↦ 1)
  let J : Fin 1 → Finset (Fin 1) := fun _ ↦ {0}
  let uImp : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let dImp : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hfeas : Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) ∈
      milpNonnegRegion A' b' ∩ boundRegion u J uImp dImp := by
    rw [Set.mem_inter_iff, mem_milpNonnegRegion_iff, mem_boundRegion_iff]
    refine ⟨⟨fun i ↦ ?_, fun k ↦ ?_, fun k ↦ ⟨1, by simp⟩⟩, fun k ↦ ?_, fun j j' hj' ↦ ?_⟩
    · fin_cases i; simp [A', b', Matrix.mulVec, dotProduct]
    · rcases k with j | k <;> simp
    · rcases k with j | k <;> norm_num [u]
    · norm_num [uImp, dImp]
  refine ⟨hfeas, fun t₁ t₂ ht₁ ht₂ ↦ ?_⟩
  let lamU : UnifiedRow (Fin 1) (Fin 1) (Fin 1) J → ℝ := fun
    | .inl _ => t₁ + t₂
    | .inr (.inl (.inl _)) => t₁
    | .inr (.inl (.inr _)) => 0
    | .inr (.inr _) => t₂
  have hlamU : 0 ≤ lamU := by
    rintro (r₀ | ((j | k) | ⟨j, p⟩)) <;> simp only [Pi.zero_apply, lamU] <;> linarith
  have huniq : (Finset.univ : Finset (J 0)) = {⟨0, Finset.mem_singleton_self 0⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    exact Finset.mem_singleton.mp (by simpa [J] using hx)
  have hcont :
      LinearProgramming.surrogateRow (unifiedMatrix (J := J) A' dImp) lamU (.inl 0) = 0 := by
    rw [LinearProgramming.surrogateRow_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one,
      Fin.sum_univ_one, Fin.sum_univ_one, huniq, Finset.sum_singleton]
    simp [unifiedMatrix_inl, unifiedMatrix_inr_inl, unifiedMatrix_inr_inr, lamU, A', dImp]
  have hint :
      LinearProgramming.surrogateRow (unifiedMatrix (J := J) A' dImp) lamU (.inr 0) = t₁ := by
    rw [LinearProgramming.surrogateRow_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one,
      Fin.sum_univ_one, Fin.sum_univ_one, huniq, Finset.sum_singleton]
    simp [unifiedMatrix_inl, unifiedMatrix_inr_inl, unifiedMatrix_inr_inr, lamU, A', dImp]
  have hrhs : LinearProgramming.surrogateRhs (unifiedRhs (J := J) b' u uImp) lamU =
      2 * t₁ + t₂ := by
    rw [LinearProgramming.surrogateRhs_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one,
      Fin.sum_univ_one, Fin.sum_univ_one, huniq, Finset.sum_singleton]
    simp [unifiedRhs_inl, unifiedRhs_inr_inl, unifiedRhs_inr_inr, lamU, b', u, uImp]
    ring
  refine ⟨lamU, hlamU, rfl, rfl, hcont, hint, hrhs, fun x hx ↦ ?_⟩
  have hval := unified_surrogate_valid A' b' u J uImp dImp hlamU hx
  rw [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one, hcont, hint, hrhs]
    at hval
  linarith

end UnifiedAggregation

/-! ### Section 5.2: Stage 1 Active Support, Stage 2 Reweighted LP, and Algorithm 3 -/

section Algorithm3

/-- Active row support `{r ∈ I | 0 < lam r}` extracted from Stage 1 multipliers `lam : I → ℝ`. -/
noncomputable def activeRows {Row : Type*} {I : Finset Row} (lam : I → ℝ) : Finset Row :=
  let _ := Classical.decEq Row
  let _ := Classical.decPred fun i : I ↦ 0 < lam i
  (Finset.univ.filter (fun i : I ↦ 0 < lam i)).image Subtype.val

/-- Definitional equality for `activeRows`. -/
lemma activeRows_def {Row : Type*} {I : Finset Row} (lam : I → ℝ) :
    activeRows lam =
      let _ := Classical.decEq Row
      let _ := Classical.decPred fun i : I ↦ 0 < lam i
      (Finset.univ.filter (fun i : I ↦ 0 < lam i)).image Subtype.val :=
  rfl

/-- Every active row belongs to the original row set `I`. -/
theorem activeRows_subset {Row : Type*} {I : Finset Row} (lam : I → ℝ) :
    activeRows lam ⊆ I := by
  classical
  intro r hr
  rw [activeRows_def, Finset.mem_image] at hr
  rcases hr with ⟨i, _, rfl⟩
  exact i.2

/-- Membership characterization for `activeRows`. -/
@[simp, grind =]
lemma mem_activeRows_iff {Row : Type*} {I : Finset Row} {lam : I → ℝ} {r : Row} :
    r ∈ activeRows lam ↔ ∃ h : r ∈ I, 0 < lam ⟨r, h⟩ := by
  classical
  rw [activeRows_def, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    exact ⟨i.2, hi.2⟩
  · rintro ⟨hr, hpos⟩
    exact ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, rfl⟩

/-- Any aggregation factor `lam` for `i₀ : I` keeps `i₀.1` in `activeRows lam`. -/
theorem start_mem_activeRows {Row : Type*} {I : Finset Row} {i₀ : I} {lam : I → ℝ}
    (hlam : LinearProgramming.IsAggrFactor i₀ lam) :
    i₀.1 ∈ activeRows lam :=
  mem_activeRows_iff.mpr ⟨i₀.2, lt_of_lt_of_le zero_lt_one hlam.one_le⟩

private lemma sum_restrict_activeRows {Row : Type*} {I : Finset Row} {lam : I → ℝ}
    (hlam : 0 ≤ lam) (f : Row → ℝ) :
    (∑ i : activeRows lam, lam ⟨i.1, activeRows_subset lam i.2⟩ * f i.1) =
      ∑ i : I, lam i * f i.1 := by
  classical
  have h1 :
      (∑ i : activeRows lam, lam ⟨i.1, activeRows_subset lam i.2⟩ * f i.1) =
        ∑ r ∈ activeRows lam,
          (if h : r ∈ I then lam ⟨r, h⟩ * f r else 0) := by
    rw [← Finset.sum_coe_sort (activeRows lam)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [activeRows_subset lam r.2]
  have h2 :
      (∑ r ∈ activeRows lam, if h : r ∈ I then lam ⟨r, h⟩ * f r else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : I ↦ 0 < lam i), lam i * f i.1 := by
    rw [activeRows_def, Finset.sum_image]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.2]
    · intro a _ b _ hab
      exact Subtype.ext hab
  have h3 :
      (∑ i ∈ Finset.univ.filter (fun i : I ↦ 0 < lam i), lam i * f i.1) =
        ∑ i : I, lam i * f i.1 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hpos
    · rfl
    · have hzero : lam i = 0 := le_antisymm (not_lt.mp hpos) (hlam i)
      simp [hzero]
  exact h1.trans (h2.trans h3)

/-- **Support-restriction equivalence**: restricting a Stage 1 aggregation factor `lam : I → ℝ`
to `activeRows lam` preserves `IsAggrFactor`, full surrogate row and right-hand side,
cosparsity objective, lasso objective, and validity on `milpNonnegRegion A b`. -/
theorem restrict_activeRows_equiv {Row Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ)
    (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) {i₀ : I} {lam : I → ℝ}
    (hlam : LinearProgramming.IsAggrFactor i₀ lam) :
    let I' := activeRows lam
    let i₀' : I' := ⟨i₀.1, start_mem_activeRows hlam⟩
    let lam' : I' → ℝ := fun i ↦ lam ⟨i.1, activeRows_subset lam i.2⟩
    LinearProgramming.IsAggrFactor i₀' lam' ∧
      LinearProgramming.surrogateRow (A.submatrix (Subtype.val : I' → Row) id) lam' =
        LinearProgramming.surrogateRow (A.submatrix (Subtype.val : I → Row) id) lam ∧
      LinearProgramming.surrogateRhs (fun i : I' ↦ b i.1) lam' =
        LinearProgramming.surrogateRhs (fun i : I ↦ b i.1) lam ∧
      LinearProgramming.cosparsityObj (aggrSubmatrix A I' badJ)
          (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1) lam' =
        LinearProgramming.cosparsityObj (aggrSubmatrix A I badJ)
          (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1) lam ∧
      LinearProgramming.lassoAggrObj (aggrSubmatrix A I' badJ)
          (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1)
          (fun i : I' ↦ slackPenalties A b xTilde i.1) lam' =
        LinearProgramming.lassoAggrObj (aggrSubmatrix A I badJ)
          (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1)
          (fun i : I ↦ slackPenalties A b xTilde i.1) lam ∧
      ∀ x ∈ milpNonnegRegion A b,
        LinearProgramming.surrogateRow (A.submatrix (Subtype.val : I' → Row) id) lam' ⬝ᵥ x ≤
          LinearProgramming.surrogateRhs (fun i : I' ↦ b i.1) lam' := by
  dsimp only
  let I' := activeRows lam
  let i₀' : I' := ⟨i₀.1, start_mem_activeRows hlam⟩
  let lam' : I' → ℝ := fun i ↦ lam ⟨i.1, activeRows_subset lam i.2⟩
  have hlam' : LinearProgramming.IsAggrFactor i₀' lam' := by
    refine ⟨fun i ↦ hlam.nonneg _, ?_⟩
    exact hlam.one_le
  have hsurrRow :
      LinearProgramming.surrogateRow (A.submatrix (Subtype.val : I' → Row) id) lam' =
        LinearProgramming.surrogateRow (A.submatrix (Subtype.val : I → Row) id) lam := by
    ext col
    simp only [LinearProgramming.surrogateRow_apply, Matrix.submatrix_apply, id_eq]
    have hs := sum_restrict_activeRows hlam.nonneg (fun r ↦ A r col)
    simpa only [mul_comm] using hs
  have hsurrRhs :
      LinearProgramming.surrogateRhs (fun i : I' ↦ b i.1) lam' =
        LinearProgramming.surrogateRhs (fun i : I ↦ b i.1) lam := by
    simp only [LinearProgramming.surrogateRhs_apply]
    exact sum_restrict_activeRows hlam.nonneg b
  have hsubMul :
      (aggrSubmatrix A I' badJ)ᵀ *ᵥ lam' = (aggrSubmatrix A I badJ)ᵀ *ᵥ lam := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, aggrSubmatrix_apply]
    have hs := sum_restrict_activeRows hlam.nonneg (fun r ↦ A r (.inl j.1))
    simpa only [mul_comm] using hs
  have hcosp :
      LinearProgramming.cosparsityObj (aggrSubmatrix A I' badJ)
          (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1) lam' =
        LinearProgramming.cosparsityObj (aggrSubmatrix A I badJ)
          (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1) lam := by
    rw [LinearProgramming.cosparsityObj_def, LinearProgramming.cosparsityObj_def, hsubMul]
  have hlasso :
      LinearProgramming.lassoAggrObj (aggrSubmatrix A I' badJ)
          (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1)
          (fun i : I' ↦ slackPenalties A b xTilde i.1) lam' =
        LinearProgramming.lassoAggrObj (aggrSubmatrix A I badJ)
          (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1)
          (fun i : I ↦ slackPenalties A b xTilde i.1) lam := by
    rw [LinearProgramming.lassoAggrObj_eq_of_nonneg _ _ _ hlam'.nonneg,
      LinearProgramming.lassoAggrObj_eq_of_nonneg _ _ _ hlam.nonneg, hsubMul]
    congr 1
    exact sum_restrict_activeRows hlam.nonneg (fun r ↦ slackPenalties A b xTilde r)
  have hvalid : ∀ x ∈ milpNonnegRegion A b,
      LinearProgramming.surrogateRow (A.submatrix (Subtype.val : I' → Row) id) lam' ⬝ᵥ x ≤
        LinearProgramming.surrogateRhs (fun i : I' ↦ b i.1) lam' := by
    intro x hx
    have hAx : (A.submatrix (Subtype.val : I' → Row) id) *ᵥ x ≤ fun i : I' ↦ b i.1 := by
      intro i
      simpa [Matrix.mulVec, dotProduct] using (mem_milpNonnegRegion_iff.mp hx).1 i.1
    exact LinearProgramming.surrogateRow_valid hlam'.nonneg hAx
  exact ⟨hlam', hsurrRow, hsurrRhs, hcosp, hlasso, hvalid⟩

/-- Density of nonzero bad continuous variables remaining in surrogate row `a`:
`|(badJ.filter (fun j ↦ a (.inl j) ≠ 0))| / |badJ|`. -/
noncomputable def badDensity {Cont IntVar : Type*} (badJ : Finset Cont)
    (a : Cont ⊕ IntVar → ℝ) : ℝ :=
  let _ := Classical.decPred fun j : Cont ↦ a (.inl j) ≠ 0
  ((badJ.filter (fun j ↦ a (.inl j) ≠ 0)).card : ℝ) / (badJ.card : ℝ)

/-- Definitional equality for `badDensity`. -/
lemma badDensity_def {Cont IntVar : Type*} (badJ : Finset Cont) (a : Cont ⊕ IntVar → ℝ) :
    badDensity badJ a =
      let _ := Classical.decPred fun j : Cont ↦ a (.inl j) ≠ 0
      ((badJ.filter (fun j ↦ a (.inl j) ≠ 0)).card : ℝ) / (badJ.card : ℝ) :=
  rfl

/-- Nonnegativity of `badDensity`. -/
theorem badDensity_nonneg {Cont IntVar : Type*} (badJ : Finset Cont) (a : Cont ⊕ IntVar → ℝ) :
    0 ≤ badDensity badJ a := by
  rw [badDensity_def]
  positivity

/-- Upper bound `badDensity badJ a ≤ 1`. -/
theorem badDensity_le_one {Cont IntVar : Type*} (badJ : Finset Cont) (a : Cont ⊕ IntVar → ℝ) :
    badDensity badJ a ≤ 1 := by
  classical
  rw [badDensity_def]
  by_cases hJ : badJ.Nonempty
  · have hpos : (0 : ℝ) < (badJ.card : ℝ) := by exact_mod_cast hJ.card_pos
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le _ _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ]
    simp

/-- When `badJ = ∅`, `badDensity badJ a = 0`. -/
@[simp, grind =]
lemma badDensity_empty {Cont IntVar : Type*} (a : Cont ⊕ IntVar → ℝ) :
    badDensity (∅ : Finset Cont) a = 0 := by
  simp [badDensity_def]

/-- When `badJ.Nonempty`, `badDensity badJ a = 0` iff every variable in `badJ` is eliminated. -/
theorem badDensity_eq_zero_iff {Cont IntVar : Type*} {badJ : Finset Cont} (hJ : badJ.Nonempty)
    (a : Cont ⊕ IntVar → ℝ) :
    badDensity badJ a = 0 ↔ ∀ j ∈ badJ, a (.inl j) = 0 := by
  classical
  rw [badDensity_def]
  have hpos : (badJ.card : ℝ) ≠ 0 := by exact_mod_cast hJ.card_pos.ne'
  rw [div_eq_zero_iff]
  simp [hpos, Finset.filter_eq_empty_iff]

/-- Guarded threshold equivalence `badDensity badJ a ≤ η` for `badJ.Nonempty`. -/
theorem badDensity_le_iff {Cont IntVar : Type*} {badJ : Finset Cont} (hJ : badJ.Nonempty)
    (a : Cont ⊕ IntVar → ℝ) (η : ℝ) :
    badDensity badJ a ≤ η ↔
      ((badJ.filter (fun j ↦ a (.inl j) ≠ 0)).card : ℝ) ≤ η * (badJ.card : ℝ) := by
  classical
  rw [badDensity_def]
  have hpos : (0 : ℝ) < (badJ.card : ℝ) := by exact_mod_cast hJ.card_pos
  convert div_le_iff₀ hpos

/-- Feasible objective values of the Stage 2 reweighted $\ell_1$ LP
$\min_{\lambda_{I'} \ge 0,\, \lambda_{i_0} \ge 1} \|W \lambda_{I'}^\top A_{I', J}\|_1$. -/
noncomputable def reweightedProb {Row Cont IntVar : Type*}
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (I' : Finset Row) (badJ : Finset Cont)
    (w : Cont → ℝ) (i₀ : I') : Set ℝ :=
  (fun lam : I' → ℝ ↦
    LinearProgramming.weightedL1 (fun j : badJ ↦ w j.1) ((aggrSubmatrix A I' badJ)ᵀ *ᵥ lam)) ''
    {lam : I' → ℝ | LinearProgramming.IsAggrFactor i₀ lam}

/-- Definitional equality for `reweightedProb`. -/
lemma reweightedProb_def {Row Cont IntVar : Type*}
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (I' : Finset Row) (badJ : Finset Cont)
    (w : Cont → ℝ) (i₀ : I') :
    reweightedProb A I' badJ w i₀ =
      (fun lam : I' → ℝ ↦
        LinearProgramming.weightedL1 (fun j : badJ ↦ w j.1)
          ((aggrSubmatrix A I' badJ)ᵀ *ᵥ lam)) ''
        {lam : I' → ℝ | LinearProgramming.IsAggrFactor i₀ lam} :=
  rfl

/-- Membership characterization for `reweightedProb`. -/
@[simp, grind =]
lemma mem_reweightedProb_iff {Row Cont IntVar : Type*}
    {A : Matrix Row (Cont ⊕ IntVar) ℝ} {I' : Finset Row} {badJ : Finset Cont}
    {w : Cont → ℝ} {i₀ : I'} {r : ℝ} :
    r ∈ reweightedProb A I' badJ w i₀ ↔
      ∃ lam : I' → ℝ, LinearProgramming.IsAggrFactor i₀ lam ∧
        LinearProgramming.weightedL1 (fun j : badJ ↦ w j.1)
          ((aggrSubmatrix A I' badJ)ᵀ *ᵥ lam) = r :=
  Iff.rfl

/-- `reweightedProb` is always nonempty. -/
theorem reweightedProb_nonempty {Row Cont IntVar : Type*}
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (I' : Finset Row) (badJ : Finset Cont)
    (w : Cont → ℝ) (i₀ : I') :
    (reweightedProb A I' badJ w i₀).Nonempty := by
  classical
  exact ⟨_, Pi.single i₀ 1, LinearProgramming.isAggrFactor_single zero_le_one i₀, rfl⟩

/-- **Global LP attainment for the Stage 2 reweighted LP**: whenever `∀ j ∈ badJ, 0 ≤ w j`,
`reweightedProb` attains its global minimum over `IsAggrFactor i₀`. -/
theorem reweightedProb_attainment {Row Cont IntVar : Type*}
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (I' : Finset Row) (badJ : Finset Cont)
    {w : Cont → ℝ} (hw : ∀ j ∈ badJ, 0 ≤ w j) (i₀ : I') :
    ∃ lamStar : I' → ℝ,
      LinearProgramming.IsAggrFactor i₀ lamStar ∧
      IsLeast (reweightedProb A I' badJ w i₀)
        (LinearProgramming.weightedL1 (fun j : badJ ↦ w j.1)
          ((aggrSubmatrix A I' badJ)ᵀ *ᵥ lamStar)) := by
  have hwSub : (0 : badJ → ℝ) ≤ fun j : badJ ↦ w j.1 := fun j ↦ hw j.1 j.2
  exact LinearProgramming.exists_isLeast_reweightedAggrObj (aggrSubmatrix A I' badJ) hwSub i₀

/-- Candès–Wakin–Boyd inverse-magnitude reweighting rule restricted to the continuous
coordinates of a variable vector `a : Cont ⊕ IntVar → ℝ`. -/
noncomputable def cwbReweight {Cont IntVar : Type*} (w : Cont → ℝ) (ε : ℝ) (a : Cont ⊕ IntVar → ℝ)
    (j : Cont) : ℝ :=
  w j / (ε + |a (.inl j)|)

/-- Definitional equality for `cwbReweight`. -/
lemma cwbReweight_def {Cont IntVar : Type*} (w : Cont → ℝ) (ε : ℝ) (a : Cont ⊕ IntVar → ℝ) :
    cwbReweight w ε a = fun j ↦ w j / (ε + |a (.inl j)|) := rfl

/-- Coordinate evaluation of `cwbReweight`. -/
@[simp, grind =]
lemma cwbReweight_apply {Cont IntVar : Type*} (w : Cont → ℝ) (ε : ℝ)
    (a : Cont ⊕ IntVar → ℝ) (j : Cont) :
    cwbReweight w ε a j = w j / (ε + |a (.inl j)|) := rfl

/-- Candès–Wakin–Boyd inverse-magnitude reweighting rule `w j / (ε + |a j|)` on `a : α → ℝ`. -/
noncomputable def cwbVectorReweight {α : Type*} (w : α → ℝ) (ε : ℝ) (a : α → ℝ) (j : α) : ℝ :=
  w j / (ε + |a j|)

/-- Definitional equality for `cwbVectorReweight`. -/
lemma cwbVectorReweight_def {α : Type*} (w : α → ℝ) (ε : ℝ) (a : α → ℝ) :
    cwbVectorReweight w ε a = fun j ↦ w j / (ε + |a j|) := rfl

/-- Coordinate evaluation of `cwbVectorReweight`. -/
@[simp, grind =]
lemma cwbVectorReweight_apply {α : Type*} (w : α → ℝ) (ε : ℝ) (a : α → ℝ) (j : α) :
    cwbVectorReweight w ε a j = w j / (ε + |a j|) := rfl

/-- `cwbReweight` on `a` equals `cwbVectorReweight` on `fun j ↦ a (.inl j)`. -/
lemma cwbReweight_eq_cwbVectorReweight {Cont IntVar : Type*} (w : Cont → ℝ) (ε : ℝ)
    (a : Cont ⊕ IntVar → ℝ) :
    cwbReweight w ε a = cwbVectorReweight w ε (fun j ↦ a (.inl j)) := rfl

/-- Nonnegativity of `cwbVectorReweight` when `0 ≤ w` and `0 ≤ ε`. -/
lemma cwbVectorReweight_nonneg {α : Type*} {w : α → ℝ} (hw : 0 ≤ w) {ε : ℝ} (hε : 0 ≤ ε)
    (a : α → ℝ) :
    0 ≤ cwbVectorReweight w ε a := by
  intro j
  rw [cwbVectorReweight_apply]
  exact div_nonneg (hw j) (add_nonneg hε (abs_nonneg _))

/-- Nonnegativity of `cwbReweight` when `0 ≤ w` and `0 ≤ ε`. -/
theorem cwbReweight_nonneg {Cont IntVar : Type*} {w : Cont → ℝ} (hw : 0 ≤ w) {ε : ℝ}
    (hε : 0 ≤ ε) (a : Cont ⊕ IntVar → ℝ) :
    0 ≤ cwbReweight w ε a := by
  rw [cwbReweight_eq_cwbVectorReweight]
  exact cwbVectorReweight_nonneg hw hε _

/-- Strict positivity of `cwbReweight` at coordinate `j` when `0 < ε` and `0 < w j`. -/
theorem cwbReweight_pos {Cont IntVar : Type*} {w : Cont → ℝ} {ε : ℝ}
    (a : Cont ⊕ IntVar → ℝ) {j : Cont} (hε : 0 < ε) (hw : 0 < w j) :
    0 < cwbReweight w ε a j := by
  rw [cwbReweight_apply]
  exact div_pos hw (add_pos_of_pos_of_nonneg hε (abs_nonneg _))

/-- **Candès–Wakin–Boyd relative boost**: an eliminated variable (`a (.inl j₁) = 0`) receives
strictly higher updated weight than an uneliminated variable (`a (.inl j₂) ≠ 0`) with the same
positive prior weight (`0 < w j₁`, `w j₁ = w j₂`) when `0 < ε`. -/
theorem cwbReweight_relative_boost {Cont IntVar : Type*} {w : Cont → ℝ} {ε : ℝ}
    {a : Cont ⊕ IntVar → ℝ} {j₁ j₂ : Cont}
    (h₁ : a (.inl j₁) = 0) (h₂ : a (.inl j₂) ≠ 0) (hw₁ : 0 < w j₁) (hweq : w j₁ = w j₂)
    (hε : 0 < ε) :
    cwbReweight w ε a j₂ < cwbReweight w ε a j₁ := by
  rw [cwbReweight_apply, cwbReweight_apply, h₁, abs_zero, add_zero, ← hweq]
  have habs : 0 < |a (.inl j₂)| := abs_pos.mpr h₂
  exact div_lt_div_of_pos_left hw₁ hε (lt_add_of_pos_right ε habs)

/-- Valid finite execution trace of the two-stage LP aggregation algorithm (`lassoProb` Stage 1
followed by `rounds ≤ maxAggr` Candès–Wakin–Boyd reweighting rounds of `reweightedProb` on
`activeRows lamInit`). -/
structure LpAggrTrace {Row Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ)
    (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (i₀ : I) (maxAggr : ℕ) (η ε : ℝ) where
  /-- Stage 1 aggregation multipliers on `I`. -/
  lamInit : I → ℝ
  /-- `lamInit` is a valid aggregation factor for starting row `i₀`. -/
  lamInit_aggr : LinearProgramming.IsAggrFactor i₀ lamInit
  /-- `lamInit` globally minimizes Stage 1 `lassoProb`. -/
  lamInit_opt :
    IsLeast (lassoProb A b I badJ u J uImp dImp xTilde i₀)
      (LinearProgramming.lassoAggrObj (aggrSubmatrix A I badJ)
        (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1)
        (fun i : I ↦ slackPenalties A b xTilde i.1) lamInit)
  /-- Number of Stage 2 reweighting rounds executed before termination. -/
  rounds : ℕ
  /-- Round budget bound `rounds ≤ maxAggr`. -/
  rounds_le : rounds ≤ maxAggr
  /-- Weight trajectory across Stage 2 iterates. -/
  weightSeq : Fin (rounds + 1) → Cont → ℝ
  /-- Multiplier trajectory supported on `activeRows lamInit`. -/
  lamSeq : Fin (rounds + 1) → activeRows lamInit → ℝ
  /-- Initial weights equal `boundWeights`. -/
  weight_zero : weightSeq 0 = boundWeights u J uImp dImp xTilde
  /-- Initial Stage 2 multipliers equal the restriction of `lamInit` to `activeRows lamInit`. -/
  lam_zero : ∀ i : activeRows lamInit, lamSeq 0 i = lamInit ⟨i.1, activeRows_subset lamInit i.2⟩
  /-- Every iterate maintains `IsAggrFactor` on the active row set containing `i₀.1`. -/
  lam_aggr : ∀ k : Fin (rounds + 1),
    LinearProgramming.IsAggrFactor ⟨i₀.1, start_mem_activeRows lamInit_aggr⟩ (lamSeq k)
  /-- Every non-terminal round has density strictly exceeding `η`. -/
  continue_cond : ∀ (k : ℕ) (hk : k < rounds),
    η < badDensity badJ
      (LinearProgramming.surrogateRow (A.submatrix (Subtype.val : activeRows lamInit → Row) id)
        (lamSeq ⟨k, Nat.lt_succ_of_lt hk⟩))
  /-- Weights update at each round via `cwbReweight`. -/
  weight_step : ∀ (k : ℕ) (hk : k < rounds),
    weightSeq ⟨k + 1, Nat.succ_lt_succ hk⟩ =
      cwbReweight (weightSeq ⟨k, Nat.lt_succ_of_lt hk⟩) ε
        (LinearProgramming.surrogateRow (A.submatrix (Subtype.val : activeRows lamInit → Row) id)
          (lamSeq ⟨k, Nat.lt_succ_of_lt hk⟩))
  /-- Each Stage 2 iterate globally minimizes `reweightedProb` under the updated weights. -/
  lam_step_opt : ∀ (k : ℕ) (hk : k < rounds),
    IsLeast
      (reweightedProb A (activeRows lamInit) badJ (weightSeq ⟨k + 1, Nat.succ_lt_succ hk⟩)
        ⟨i₀.1, start_mem_activeRows lamInit_aggr⟩)
      (LinearProgramming.weightedL1
        (fun j : badJ ↦ weightSeq ⟨k + 1, Nat.succ_lt_succ hk⟩ j.1)
        ((aggrSubmatrix A (activeRows lamInit) badJ)ᵀ *ᵥ
          lamSeq ⟨k + 1, Nat.succ_lt_succ hk⟩))
  /-- Termination occurs at the round budget or once `badDensity ≤ η`. -/
  stop_cond :
    rounds = maxAggr ∨
      badDensity badJ
        (LinearProgramming.surrogateRow (A.submatrix (Subtype.val : activeRows lamInit → Row) id)
          (lamSeq ⟨rounds, Nat.lt_succ_self rounds⟩)) ≤ η

/-- **Existence of a valid finite two-stage LP aggregation trace**: whenever `xTilde` is LP-feasible
(`A *ᵥ xTilde ≤ b`, `xTilde ∈ boundRegion u J uImp dImp`) and `0 < ε`, there exists a valid
`LpAggrTrace` terminating in at most `maxAggr` rounds. -/
theorem exists_lpAggrTrace {Row Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ)
    (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    {xTilde : Cont ⊕ IntVar → ℝ}
    (hAx : A *ᵥ xTilde ≤ b) (hxBnd : xTilde ∈ boundRegion u J uImp dImp)
    (i₀ : I) (maxAggr : ℕ) (η : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (LpAggrTrace A b I badJ u J uImp dImp xTilde i₀ maxAggr η ε) := by
  classical
  obtain ⟨lam₀, hlam₀, hopt₀⟩ := lasso_attainment_of_feasible A b I badJ u J uImp dImp hAx hxBnd i₀
  let I' := activeRows lam₀
  let i₀' : I' := ⟨i₀.1, start_mem_activeRows hlam₀⟩
  let A' : Matrix I' (Cont ⊕ IntVar) ℝ := A.submatrix Subtype.val id
  let w₀ : Cont → ℝ := boundWeights u J uImp dImp xTilde
  have hw₀ : 0 ≤ w₀ := boundWeights_nonneg_of_mem_boundRegion u J uImp dImp hxBnd
  let lam₀' : I' → ℝ := fun i ↦ lam₀ ⟨i.1, activeRows_subset lam₀ i.2⟩
  have hlam₀' : LinearProgramming.IsAggrFactor i₀' lam₀' := ⟨fun i ↦ hlam₀.nonneg _, hlam₀.one_le⟩
  let step :
      (Σ' (w : Cont → ℝ) (lam : I' → ℝ),
        0 ≤ w ∧ LinearProgramming.IsAggrFactor i₀' lam) →
      (Σ' (w' : Cont → ℝ) (lam' : I' → ℝ),
        0 ≤ w' ∧ LinearProgramming.IsAggrFactor i₀' lam') := fun s ↦
    let a := LinearProgramming.surrogateRow A' s.2.1
    let w' := cwbReweight s.1 ε a
    have hw' : 0 ≤ w' := cwbReweight_nonneg s.2.2.1 hε.le a
    let hnext := reweightedProb_attainment A I' badJ (fun j _ ↦ hw' j) i₀'
    ⟨w', Classical.choose hnext, hw', (Classical.choose_spec hnext).1⟩
  let seq : ℕ →
      (Σ' (w : Cont → ℝ) (lam : I' → ℝ),
        0 ≤ w ∧ LinearProgramming.IsAggrFactor i₀' lam) :=
    Nat.rec ⟨w₀, lam₀', hw₀, hlam₀'⟩ (fun _ s ↦ step s)
  have hexStop : ∃ k : ℕ,
      k = maxAggr ∨ badDensity badJ (LinearProgramming.surrogateRow A' (seq k).2.1) ≤ η :=
    ⟨maxAggr, Or.inl rfl⟩
  let r := Nat.find hexStop
  have hr_le : r ≤ maxAggr := Nat.find_min' hexStop (Or.inl rfl)
  have hr_spec :
      r = maxAggr ∨ badDensity badJ (LinearProgramming.surrogateRow A' (seq r).2.1) ≤ η :=
    Nat.find_spec hexStop
  refine ⟨{
    lamInit := lam₀
    lamInit_aggr := hlam₀
    lamInit_opt := hopt₀
    rounds := r
    rounds_le := hr_le
    weightSeq := fun k ↦ (seq k.1).1
    lamSeq := fun k ↦ (seq k.1).2.1
    weight_zero := rfl
    lam_zero := fun _ ↦ rfl
    lam_aggr := fun k ↦ (seq k.1).2.2.2
    continue_cond := fun k hk ↦ by
      have hnot := Nat.find_min hexStop hk
      push Not at hnot
      exact hnot.2
    weight_step := fun _ _ ↦ rfl
    lam_step_opt := fun k _ ↦ by
      dsimp only
      let s := seq k
      let a := LinearProgramming.surrogateRow A' s.2.1
      let w' := cwbReweight s.1 ε a
      have hw' : 0 ≤ w' := cwbReweight_nonneg s.2.2.1 hε.le a
      exact (Classical.choose_spec
        (reweightedProb_attainment A I' badJ (fun j _ ↦ hw' j) i₀')).2
    stop_cond := hr_spec }⟩

/-- **Validity of every LP aggregation iterate on `milpNonnegRegion A b`**: starting row `i₀.1`
always lies in `activeRows tr.lamInit ⊆ I`, and every iterate `tr.lamSeq k` yields a valid surrogate
inequality on `milpNonnegRegion A b`. -/
theorem lpAggrTrace_valid_milpNonneg {Row Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    {A : Matrix Row (Cont ⊕ IntVar) ℝ} {b : Row → ℝ}
    {I : Finset Row} {badJ : Finset Cont}
    {u : Cont ⊕ IntVar → ℝ} {J : Cont → Finset IntVar} {uImp dImp : Cont → IntVar → ℝ}
    {xTilde : Cont ⊕ IntVar → ℝ} {i₀ : I} {maxAggr : ℕ} {η ε : ℝ}
    (tr : LpAggrTrace A b I badJ u J uImp dImp xTilde i₀ maxAggr η ε) :
    i₀.1 ∈ activeRows tr.lamInit ∧
      activeRows tr.lamInit ⊆ I ∧
      ∀ (k : Fin (tr.rounds + 1)) {x : Cont ⊕ IntVar → ℝ},
        x ∈ milpNonnegRegion A b →
        LinearProgramming.surrogateRow
            (A.submatrix (Subtype.val : activeRows tr.lamInit → Row) id) (tr.lamSeq k) ⬝ᵥ x ≤
          LinearProgramming.surrogateRhs
            (fun i : activeRows tr.lamInit ↦ b i.1) (tr.lamSeq k) := by
  refine ⟨start_mem_activeRows tr.lamInit_aggr, activeRows_subset tr.lamInit, fun k x hx ↦ ?_⟩
  have hAx : (A.submatrix (Subtype.val : activeRows tr.lamInit → Row) id) *ᵥ x ≤
      fun i : activeRows tr.lamInit ↦ b i.1 := by
    intro i
    simpa [Matrix.mulVec, dotProduct] using (mem_milpNonnegRegion_iff.mp hx).1 i.1
  exact LinearProgramming.surrogateRow_valid (tr.lam_aggr k).nonneg hAx

end Algorithm3

/-! ### Section 5.3: Example 2 and Weight-Perturbation Stability -/

section Example2

/-- Two-parameter bad-variable weight vector `(w₂, w₃)` on `ex1BadVars = {1, 2}`. -/
def ex2Weights (w₂ w₃ : ℝ) : ex1BadVars → ℝ :=
  fun j ↦ if j.1 = 1 then w₂ else w₃

/-- Definitional equality for `ex2Weights`. -/
lemma ex2Weights_def (w₂ w₃ : ℝ) :
    ex2Weights w₂ w₃ = fun j : ex1BadVars ↦ if j.1 = 1 then w₂ else w₃ :=
  rfl

@[simp, grind =]
lemma ex2Weights_one (w₂ w₃ : ℝ) :
    ex2Weights w₂ w₃ ⟨1, by decide⟩ = w₂ := by
  simp [ex2Weights_def]

@[simp, grind =]
lemma ex2Weights_two (w₂ w₃ : ℝ) :
    ex2Weights w₂ w₃ ⟨2, by decide⟩ = w₃ := by
  simp [ex2Weights_def]

/-- Zero-slack lasso LP feasible value set for the three-row four-variable MILP example
starting from row `i₀`. -/
noncomputable def ex2LassoProb (w₂ w₃ : ℝ) (i₀ : (Finset.univ : Finset (Fin 3))) : Set ℝ :=
  LinearProgramming.lassoAggrObj (aggrSubmatrix ex1A Finset.univ ex1BadVars)
      (ex2Weights w₂ w₃) 0 ''
    {lam | LinearProgramming.IsAggrFactor i₀ lam}

/-- Definitional equality for `ex2LassoProb`. -/
lemma ex2LassoProb_def (w₂ w₃ : ℝ) (i₀ : (Finset.univ : Finset (Fin 3))) :
    ex2LassoProb w₂ w₃ i₀ =
      LinearProgramming.lassoAggrObj (aggrSubmatrix ex1A Finset.univ ex1BadVars)
          (ex2Weights w₂ w₃) 0 ''
        {lam | LinearProgramming.IsAggrFactor i₀ lam} :=
  rfl

/-- Membership characterization for `ex2LassoProb`. -/
@[simp, grind =]
lemma mem_ex2LassoProb_iff {w₂ w₃ : ℝ} {i₀ : (Finset.univ : Finset (Fin 3))} {r : ℝ} :
    r ∈ ex2LassoProb w₂ w₃ i₀ ↔
      ∃ lam : ↥(Finset.univ : Finset (Fin 3)) → ℝ,
        LinearProgramming.IsAggrFactor i₀ lam ∧
          LinearProgramming.lassoAggrObj (aggrSubmatrix ex1A Finset.univ ex1BadVars)
            (ex2Weights w₂ w₃) 0 lam = r :=
  Iff.rfl

private lemma ex2_ex1A_col1 :
    ex1A 0 (.inl 1) = 1 ∧ ex1A 1 (.inl 1) = -(1 / 3) ∧ ex1A 2 (.inl 1) = -(1 / 3) :=
  ⟨rfl, rfl, rfl⟩

private lemma ex2_ex1A_col2 :
    ex1A 0 (.inl 2) = -(2 / 3) ∧ ex1A 1 (.inl 2) = -(4 / 3) ∧ ex1A 2 (.inl 2) = 1 :=
  ⟨rfl, rfl, rfl⟩

private lemma ex2_ex1Sol_vals : ex1Sol 0 = 1 ∧ ex1Sol 1 = 1 ∧ ex1Sol 2 = 2 :=
  ⟨rfl, rfl, rfl⟩

private lemma ex2_fin3_univ :
    (Finset.univ : Finset ↥(Finset.univ : Finset (Fin 3))) =
      {⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩, ⟨2, Finset.mem_univ 2⟩} := by
  decide

private lemma ex2_bad_univ :
    (Finset.univ : Finset ex1BadVars) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
  decide

/-- **Explicit zero-slack lasso objective formula for the three-row four-variable example**:
`w₂ * |lam 0 - 1/3 * lam 1 - 1/3 * lam 2| + w₃ * |-2/3 * lam 0 - 4/3 * lam 1 + lam 2|`. -/
theorem ex2_obj_formula (w₂ w₃ : ℝ) (lam : ↥(Finset.univ : Finset (Fin 3)) → ℝ) :
    LinearProgramming.lassoAggrObj (aggrSubmatrix ex1A Finset.univ ex1BadVars)
        (ex2Weights w₂ w₃) 0 lam =
      w₂ * |lam ⟨0, Finset.mem_univ 0⟩ - 1 / 3 * lam ⟨1, Finset.mem_univ 1⟩ -
          1 / 3 * lam ⟨2, Finset.mem_univ 2⟩| +
        w₃ * |-(2 / 3) * lam ⟨0, Finset.mem_univ 0⟩ - 4 / 3 * lam ⟨1, Finset.mem_univ 1⟩ +
          lam ⟨2, Finset.mem_univ 2⟩| := by
  rw [LinearProgramming.lassoAggrObj_def, LinearProgramming.weightedL1_def,
    LinearProgramming.weightedL1_def]
  have hpen : ∑ i : ↥(Finset.univ : Finset (Fin 3)),
      (0 : ↥(Finset.univ : Finset (Fin 3)) → ℝ) i * |lam i| = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ by simp
  rw [hpen, add_zero, ex2_bad_univ, Finset.sum_pair (by decide), ex2Weights_one, ex2Weights_two]
  have hcol1 :
      ((aggrSubmatrix ex1A Finset.univ ex1BadVars)ᵀ *ᵥ lam) ⟨1, by decide⟩ =
        lam ⟨0, Finset.mem_univ 0⟩ - 1 / 3 * lam ⟨1, Finset.mem_univ 1⟩ -
          1 / 3 * lam ⟨2, Finset.mem_univ 2⟩ := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, aggrSubmatrix_apply,
      ex2_fin3_univ]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      ex2_ex1A_col1.1, ex2_ex1A_col1.2.1, ex2_ex1A_col1.2.2]
    ring
  have hcol2 :
      ((aggrSubmatrix ex1A Finset.univ ex1BadVars)ᵀ *ᵥ lam) ⟨2, by decide⟩ =
        -(2 / 3) * lam ⟨0, Finset.mem_univ 0⟩ - 4 / 3 * lam ⟨1, Finset.mem_univ 1⟩ +
          lam ⟨2, Finset.mem_univ 2⟩ := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, aggrSubmatrix_apply,
      ex2_fin3_univ]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      ex2_ex1A_col2.1, ex2_ex1A_col2.2.1, ex2_ex1A_col2.2.2]
    ring
  rw [hcol1, hcol2]

/-- **Perturbation stability of `ex1Sol = (1, 1, 2)`**: for every starting row `i₀ : Fin 3` and
every nonnegative weight pair `w₂ ≥ 0, w₃ ≥ 0`, `lamSol := fun i ↦ ex1Sol i.1` is an aggregation
factor for `i₀`, achieves objective `0`, and globally minimizes `ex2LassoProb w₂ w₃`. -/
theorem ex2_sol_optimal_all_nonneg_weights (i₀ : Fin 3) {w₂ w₃ : ℝ}
    (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) :
    let lamSol : ↥(Finset.univ : Finset (Fin 3)) → ℝ := fun i ↦ ex1Sol i.1
    LinearProgramming.IsAggrFactor ⟨i₀, Finset.mem_univ i₀⟩ lamSol ∧
      LinearProgramming.lassoAggrObj (aggrSubmatrix ex1A Finset.univ ex1BadVars)
          (ex2Weights w₂ w₃) 0 lamSol = 0 ∧
      IsLeast (ex2LassoProb w₂ w₃ ⟨i₀, Finset.mem_univ i₀⟩)
        (LinearProgramming.lassoAggrObj (aggrSubmatrix ex1A Finset.univ ex1BadVars)
          (ex2Weights w₂ w₃) 0 lamSol) := by
  dsimp only
  let lamSol : ↥(Finset.univ : Finset (Fin 3)) → ℝ := fun i ↦ ex1Sol i.1
  have hfactor : LinearProgramming.IsAggrFactor ⟨i₀, Finset.mem_univ i₀⟩ lamSol := by
    have hsol := (ex1_sol_aggrFactor i₀).1
    exact ⟨fun i ↦ hsol.nonneg i.1, hsol.one_le⟩
  have hzero :
      LinearProgramming.lassoAggrObj (aggrSubmatrix ex1A Finset.univ ex1BadVars)
          (ex2Weights w₂ w₃) 0 lamSol = 0 := by
    rw [ex2_obj_formula]
    simp only [lamSol, ex2_ex1Sol_vals.1, ex2_ex1Sol_vals.2.1, ex2_ex1Sol_vals.2.2]
    norm_num
  refine ⟨hfactor, hzero, ⟨lamSol, hfactor, rfl⟩, ?_⟩
  rintro r ⟨lam, _, rfl⟩
  rw [hzero, ex2_obj_formula]
  positivity

/-- **Universal elimination on the three-row four-variable MILP example vs. unconditional
Marchand–Wolsey failure**: for every starting row `i₀ : Fin 3` and every strictly positive
weight pair `w₂ > 0, w₃ > 0`, any global minimizer `lamStar` of `ex2LassoProb w₂ w₃` is a
strictly positive scalar multiple of `ex1Sol`, eliminates both bad variables `x₂` and `x₃`,
whereas `runMw` fails for all parameter choices. -/
theorem ex2_minimizer_eliminates_all_pos_weights (i₀ : Fin 3) {w₂ w₃ : ℝ}
    (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    {lamStar : ↥(Finset.univ : Finset (Fin 3)) → ℝ}
    (hfac : LinearProgramming.IsAggrFactor ⟨i₀, Finset.mem_univ i₀⟩ lamStar)
    (hmin : IsLeast (ex2LassoProb w₂ w₃ ⟨i₀, Finset.mem_univ i₀⟩)
      (LinearProgramming.lassoAggrObj (aggrSubmatrix ex1A Finset.univ ex1BadVars)
        (ex2Weights w₂ w₃) 0 lamStar)) :
    (fun i : Fin 3 ↦ lamStar ⟨i, Finset.mem_univ i⟩) =
        lamStar ⟨0, Finset.mem_univ 0⟩ • ex1Sol ∧
      0 < lamStar ⟨0, Finset.mem_univ 0⟩ ∧
      LinearProgramming.surrogateRow ex1A
          (fun i : Fin 3 ↦ lamStar ⟨i, Finset.mem_univ i⟩) (.inl 1) = 0 ∧
      LinearProgramming.surrogateRow ex1A
          (fun i : Fin 3 ↦ lamStar ⟨i, Finset.mem_univ i⟩) (.inl 2) = 0 ∧
      ∀ (maxAggr : ℕ) {badOrder : List (Fin 4)}, (∀ j ∈ badOrder, j ∈ ex1BadVars) →
        ∀ (rowOrder : List (Fin 3)),
          ¬ ((runMw ex1A ex1b i₀ maxAggr badOrder rowOrder).alpha (.inl 1) = 0 ∧
            (runMw ex1A ex1b i₀ maxAggr badOrder rowOrder).alpha (.inl 2) = 0) := by
  have hopt := ex2_sol_optimal_all_nonneg_weights i₀ hw₂.le hw₃.le
  have hle0 :
      LinearProgramming.lassoAggrObj (aggrSubmatrix ex1A Finset.univ ex1BadVars)
          (ex2Weights w₂ w₃) 0 lamStar ≤ 0 := by
    simpa only [hopt.2.1] using hmin.2 hopt.2.2.1
  rw [ex2_obj_formula] at hle0
  have ht1_nn : 0 ≤ w₂ * |lamStar ⟨0, Finset.mem_univ 0⟩ - 1 / 3 * lamStar ⟨1, Finset.mem_univ 1⟩ -
      1 / 3 * lamStar ⟨2, Finset.mem_univ 2⟩| := by positivity
  have ht2_nn : 0 ≤ w₃ * |-(2 / 3) * lamStar ⟨0, Finset.mem_univ 0⟩ -
      4 / 3 * lamStar ⟨1, Finset.mem_univ 1⟩ + lamStar ⟨2, Finset.mem_univ 2⟩| := by positivity
  have ht1_z :
      |lamStar ⟨0, Finset.mem_univ 0⟩ - 1 / 3 * lamStar ⟨1, Finset.mem_univ 1⟩ -
          1 / 3 * lamStar ⟨2, Finset.mem_univ 2⟩| = 0 := by
    have hmul : w₂ * |lamStar ⟨0, Finset.mem_univ 0⟩ - 1 / 3 * lamStar ⟨1, Finset.mem_univ 1⟩ -
        1 / 3 * lamStar ⟨2, Finset.mem_univ 2⟩| = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hw₂.ne'
  have ht2_z :
      |-(2 / 3) * lamStar ⟨0, Finset.mem_univ 0⟩ - 4 / 3 * lamStar ⟨1, Finset.mem_univ 1⟩ +
          lamStar ⟨2, Finset.mem_univ 2⟩| = 0 := by
    have hmul : w₃ * |-(2 / 3) * lamStar ⟨0, Finset.mem_univ 0⟩ -
        4 / 3 * lamStar ⟨1, Finset.mem_univ 1⟩ + lamStar ⟨2, Finset.mem_univ 2⟩| = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hw₃.ne'
  rw [abs_eq_zero] at ht1_z ht2_z
  have h1 : lamStar ⟨1, Finset.mem_univ 1⟩ = lamStar ⟨0, Finset.mem_univ 0⟩ := by linarith
  have h2 : lamStar ⟨2, Finset.mem_univ 2⟩ = 2 * lamStar ⟨0, Finset.mem_univ 0⟩ := by linarith
  have hvec : (fun i : Fin 3 ↦ lamStar ⟨i, Finset.mem_univ i⟩) =
      lamStar ⟨0, Finset.mem_univ 0⟩ • ex1Sol := by
    ext i
    fin_cases i <;>
      simp [ex2_ex1Sol_vals.1, ex2_ex1Sol_vals.2.1, ex2_ex1Sol_vals.2.2, h1, h2]; ring
  have hpos0 : 0 < lamStar ⟨0, Finset.mem_univ 0⟩ := by
    have hge1 := hfac.one_le
    fin_cases i₀
    · exact lt_of_lt_of_le zero_lt_one (by simpa using hge1)
    · rw [← h1]; exact lt_of_lt_of_le zero_lt_one (by simpa using hge1)
    · have h2le : 1 ≤ lamStar ⟨2, Finset.mem_univ 2⟩ := by simpa using hge1
      rw [h2] at h2le
      linarith
  have helim1 :
      LinearProgramming.surrogateRow ex1A
          (fun i : Fin 3 ↦ lamStar ⟨i, Finset.mem_univ i⟩) (.inl 1) = 0 := by
    simp only [LinearProgramming.surrogateRow_apply, Fin.sum_univ_three, ex2_ex1A_col1.1,
      ex2_ex1A_col1.2.1, ex2_ex1A_col1.2.2]
    linarith
  have helim2 :
      LinearProgramming.surrogateRow ex1A
          (fun i : Fin 3 ↦ lamStar ⟨i, Finset.mem_univ i⟩) (.inl 2) = 0 := by
    simp only [LinearProgramming.surrogateRow_apply, Fin.sum_univ_three, ex2_ex1A_col2.1,
      ex2_ex1A_col2.2.1, ex2_ex1A_col2.2.2]
    linarith
  exact ⟨hvec, hpos0, helim1, helim2,
    fun maxAggr badOrder hbad rowOrder ↦ ex1_mw_always_fails i₀ maxAggr hbad rowOrder⟩

end Example2

/-! ### Section 6: Scaling Invariance, Pure-ILP Behavior, and Sparsity Metrics -/

section Section6Properties

/-- Bad continuous columns present with nonzero coefficient in surrogate row `a`. -/
noncomputable def badColsInAggr {Cont IntVar : Type*} (badJ : Finset Cont)
    (a : Cont ⊕ IntVar → ℝ) : Finset Cont :=
  let _ := Classical.decPred fun j : Cont ↦ a (.inl j) ≠ 0
  badJ.filter fun j ↦ a (.inl j) ≠ 0

/-- Definitional equality for `badColsInAggr`. -/
lemma badColsInAggr_def {Cont IntVar : Type*} (badJ : Finset Cont) (a : Cont ⊕ IntVar → ℝ) :
    badColsInAggr badJ a =
      let _ := Classical.decPred fun j : Cont ↦ a (.inl j) ≠ 0
      badJ.filter fun j ↦ a (.inl j) ≠ 0 :=
  rfl

/-- Membership characterization for `badColsInAggr`. -/
@[simp, grind =]
lemma mem_badColsInAggr_iff {Cont IntVar : Type*} {badJ : Finset Cont}
    {a : Cont ⊕ IntVar → ℝ} {j : Cont} :
    j ∈ badColsInAggr badJ a ↔ j ∈ badJ ∧ a (.inl j) ≠ 0 := by
  classical
  simp [badColsInAggr_def]

@[simp, grind =]
lemma badColsInAggr_empty {Cont IntVar : Type*} (a : Cont ⊕ IntVar → ℝ) :
    badColsInAggr (∅ : Finset Cont) a = ∅ := by
  simp [badColsInAggr_def]

/-- Distinct bad continuous columns appearing with nonzero coefficient across row set `S`. -/
noncomputable def totalBadColsInRows {Row Cont IntVar : Type*}
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (badJ : Finset Cont) (S : Finset Row) : Finset Cont :=
  let _ := Classical.decPred fun j : Cont ↦ ∃ i ∈ S, A i (.inl j) ≠ 0
  badJ.filter fun j ↦ ∃ i ∈ S, A i (.inl j) ≠ 0

/-- Definitional equality for `totalBadColsInRows`. -/
lemma totalBadColsInRows_def {Row Cont IntVar : Type*}
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (badJ : Finset Cont) (S : Finset Row) :
    totalBadColsInRows A badJ S =
      let _ := Classical.decPred fun j : Cont ↦ ∃ i ∈ S, A i (.inl j) ≠ 0
      badJ.filter fun j ↦ ∃ i ∈ S, A i (.inl j) ≠ 0 :=
  rfl

/-- Membership characterization for `totalBadColsInRows`. -/
@[simp, grind =]
lemma mem_totalBadColsInRows_iff {Row Cont IntVar : Type*}
    {A : Matrix Row (Cont ⊕ IntVar) ℝ} {badJ : Finset Cont} {S : Finset Row} {j : Cont} :
    j ∈ totalBadColsInRows A badJ S ↔ j ∈ badJ ∧ ∃ i ∈ S, A i (.inl j) ≠ 0 := by
  classical
  simp [totalBadColsInRows_def]

/-- Bad-column reduction ratio `|badColsInAggr badJ a| / |totalBadColsInRows A badJ S|`. -/
noncomputable def badColsRatio {Row Cont IntVar : Type*}
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (badJ : Finset Cont) (S : Finset Row)
    (a : Cont ⊕ IntVar → ℝ) : ℝ :=
  ((badColsInAggr badJ a).card : ℝ) / ((totalBadColsInRows A badJ S).card : ℝ)

/-- Definitional equality for `badColsRatio`. -/
lemma badColsRatio_def {Row Cont IntVar : Type*}
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (badJ : Finset Cont) (S : Finset Row)
    (a : Cont ⊕ IntVar → ℝ) :
    badColsRatio A badJ S a =
      ((badColsInAggr badJ a).card : ℝ) / ((totalBadColsInRows A badJ S).card : ℝ) :=
  rfl

/-- Every nonzero bad column in `surrogateRow A lam` belongs to `totalBadColsInRows A badJ S`
whenever `lam` is supported in `S`. -/
theorem badColsInAggr_subset_totalBadColsInRows {Row Cont IntVar : Type*} [Fintype Row]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (badJ : Finset Cont) (S : Finset Row)
    {lam : Row → ℝ} (hS : ∀ i, lam i ≠ 0 → i ∈ S) :
    badColsInAggr badJ (LinearProgramming.surrogateRow A lam) ⊆ totalBadColsInRows A badJ S := by
  intro j hj
  rw [mem_badColsInAggr_iff] at hj
  rw [mem_totalBadColsInRows_iff]
  refine ⟨hj.1, ?_⟩
  by_contra hnone
  push Not at hnone
  apply hj.2
  rw [LinearProgramming.surrogateRow_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : lam i = 0
  · simp [hi]
  · simp [hnone i (hS i hi)]

/-- Cardinality bound `|badColsInAggr| ≤ |totalBadColsInRows|` when `lam` is supported in `S`. -/
theorem badColsInAggr_card_le {Row Cont IntVar : Type*} [Fintype Row]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (badJ : Finset Cont) (S : Finset Row)
    {lam : Row → ℝ} (hS : ∀ i, lam i ≠ 0 → i ∈ S) :
    (badColsInAggr badJ (LinearProgramming.surrogateRow A lam)).card ≤
      (totalBadColsInRows A badJ S).card :=
  Finset.card_le_card (badColsInAggr_subset_totalBadColsInRows A badJ S hS)

/-- The bad-column ratio lies in `[0, 1]` whenever `lam` is supported in `S` and
`0 < (totalBadColsInRows A badJ S).card`. -/
theorem badCols_ratio_mem_Icc {Row Cont IntVar : Type*} [Fintype Row]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (badJ : Finset Cont) (S : Finset Row)
    {lam : Row → ℝ} (hS : ∀ i, lam i ≠ 0 → i ∈ S)
    (hpos : 0 < (totalBadColsInRows A badJ S).card) :
    badColsRatio A badJ S (LinearProgramming.surrogateRow A lam) ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc, badColsRatio_def]
  have hden : (0 : ℝ) < ((totalBadColsInRows A badJ S).card : ℝ) := by exact_mod_cast hpos
  refine ⟨by positivity, (div_le_one hden).mpr ?_⟩
  exact_mod_cast badColsInAggr_card_le A badJ S hS

/-- **Positive scaling invariance for starting-row deduplication**: scaling a surrogate `(a, rhs)`
by `0 < c` preserves the feasible halfspace, bad-variable support, bound-substituted coefficients,
RHS, and slacks, and leaves the c-MIR inequality identical under `δ' = c * δ`. -/
theorem surrogate_pos_scale_invariant {Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    (a : Cont ⊕ IntVar → ℝ) (rhs : ℝ) {c : ℝ} (hc : 0 < c) :
    {x : Cont ⊕ IntVar → ℝ | (c • a) ⬝ᵥ x ≤ c * rhs} = {x | a ⬝ᵥ x ≤ rhs} ∧
      {j : Cont | (c • a) (.inl j) ≠ 0} = {j : Cont | a (.inl j) ≠ 0} ∧
      (∀ (aEff : IntVar → ℝ) (uInt : IntVar → ℤ) (bEff δ s : ℝ) (T U : Finset IntVar)
          (z : IntVar → ℤ), 0 < δ →
        let β₁ := (bEff - ∑ k ∈ U, aEff k * (uInt k : ℝ)) / δ
        let f₁ := Int.fract β₁
        let β₂ := (c * bEff - ∑ k ∈ U, (c • aEff) k * (uInt k : ℝ)) / (c * δ)
        let f₂ := Int.fract β₂
        (∑ k ∈ T, Optimization.mirFun f₂ ((c • aEff) k / (c * δ)) * (z k : ℝ) +
            ∑ k ∈ U, Optimization.mirFun f₂ (-(c • aEff) k / (c * δ)) *
              ((uInt k : ℝ) - (z k : ℝ)) =
          ∑ k ∈ T, Optimization.mirFun f₁ (aEff k / δ) * (z k : ℝ) +
            ∑ k ∈ U, Optimization.mirFun f₁ (-aEff k / δ) * ((uInt k : ℝ) - (z k : ℝ))) ∧
        ((⌊β₂⌋ : ℝ) + (c * s) / ((c * δ) * (1 - f₂)) =
          (⌊β₁⌋ : ℝ) + s / (δ * (1 - f₁)))) := by
  refine ⟨?_, ?_, fun aEff uInt bEff δ s T U z _ ↦ ?_⟩
  · ext x
    simp only [Set.mem_ofPred_eq, smul_dotProduct, smul_eq_mul]
    exact mul_le_mul_iff_right₀ hc
  · ext j
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hc.ne',
      false_or]
  · dsimp only
    have hc0 : c ≠ 0 := hc.ne'
    have hβ :
        (c * bEff - ∑ k ∈ U, (c • aEff) k * (uInt k : ℝ)) / (c * δ) =
          (bEff - ∑ k ∈ U, aEff k * (uInt k : ℝ)) / δ := by
      have hsum : ∑ k ∈ U, (c • aEff) k * (uInt k : ℝ) =
          c * ∑ k ∈ U, aEff k * (uInt k : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [mul_assoc]
      rw [hsum, ← mul_sub, mul_div_mul_left _ _ hc0]
    have ha : ∀ k : IntVar, (c • aEff) k / (c * δ) = aEff k / δ := fun k ↦ by
      simp [mul_div_mul_left _ _ hc0]
    have hna : ∀ k : IntVar, -(c • aEff) k / (c * δ) = -aEff k / δ := fun k ↦ by
      simp [Pi.smul_apply, smul_eq_mul, ← mul_neg, mul_div_mul_left _ _ hc0]
    rw [hβ]
    refine ⟨?_, ?_⟩
    · congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
      · rw [ha k]
      · rw [hna k]
    · congr 1
      rw [show (c * δ) * (1 - Int.fract ((bEff - ∑ k ∈ U, aEff k * (uInt k : ℝ)) / δ)) =
          c * (δ * (1 - Int.fract ((bEff - ∑ k ∈ U, aEff k * (uInt k : ℝ)) / δ))) by ring,
        mul_div_mul_left _ _ hc0]

/-- Scaling invariance of bound substitution under `0 < c`: `(c • α, c * β)` scales
`boundSubstCoeff`, `boundSubstRhs`, and `boundSubstSlack` by `c`. -/
theorem boundSubst_smul {Cont IntVar : Type*} [Fintype Cont] [DecidableEq IntVar]
    (c : ℝ) (α : Cont ⊕ IntVar → ℝ) (β : ℝ) (u : Cont ⊕ IntVar → ℝ)
    (uImp dImp : Cont → IntVar → ℝ) (choice : Cont → Option IntVar)
    (x : Cont ⊕ IntVar → ℝ) :
    boundSubstCoeff (c • α) dImp choice = c • boundSubstCoeff α dImp choice ∧
      boundSubstRhs (c • α) (c * β) u uImp choice = c * boundSubstRhs α β u uImp choice ∧
      boundSubstSlack (c • α) u uImp dImp choice x =
        c * boundSubstSlack α u uImp dImp choice x := by
  refine ⟨?_, ?_, ?_⟩
  · ext k
    rw [Pi.smul_apply, smul_eq_mul, boundSubstCoeff_apply, boundSubstCoeff_apply, mul_add,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [mul_assoc]
  · rw [boundSubstRhs_def, boundSubstRhs_def, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases choice j <;> simp [mul_assoc]
  · rw [boundSubstSlack_def, boundSubstSlack_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_assoc]

/-- **Pure-ILP behavior**: when `badJ = ∅` and every continuous column of `A` vanishes,
`cosparsityProb = {0}`, `badColsInAggr = ∅`, and the `activeRows lam` surrogate produces a valid
pure-integer projected CG cut on `milpNonnegRegion A b`. -/
theorem pureIlp_cosparsity_zero {Row Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (i₀ : I) {lam : I → ℝ}
    (hlam : LinearProgramming.IsAggrFactor i₀ lam)
    (hbad : badJ = ∅) (hPure : ∀ (r : Row) (j : Cont), A r (.inl j) = 0) :
    let I' := activeRows lam
    let lam' : I' → ℝ := fun i ↦ lam ⟨i.1, activeRows_subset lam i.2⟩
    cosparsityProb A I badJ u J uImp dImp xTilde i₀ = {0} ∧
      badColsInAggr badJ
          (LinearProgramming.surrogateRow (A.submatrix (Subtype.val : I' → Row) id) lam') = ∅ ∧
      ∀ x ∈ milpNonnegRegion A b,
        ∑ k : IntVar,
            (⌊LinearProgramming.surrogateRow
              (A.submatrix (Subtype.val : I' → Row) id) lam' (.inr k)⌋ : ℝ) * x (.inr k) ≤
          (⌊LinearProgramming.surrogateRhs (fun i : I' ↦ b i.1) lam'⌋ : ℝ) := by
  dsimp only
  subst hbad
  let I' := activeRows lam
  let lam' : I' → ℝ := fun i ↦ lam ⟨i.1, activeRows_subset lam i.2⟩
  refine ⟨?_, badColsInAggr_empty _, fun x hx ↦ ?_⟩
  · ext r
    simp only [mem_cosparsityProb_iff, Set.mem_singleton_iff, LinearProgramming.cosparsityObj_def,
      LinearProgramming.weightedL0_def]
    constructor
    · rintro ⟨lam₁, _, rfl⟩
      exact Finset.sum_eq_zero fun j _ ↦ absurd j.2 (Finset.notMem_empty _)
    · rintro rfl
      refine ⟨lam, hlam, Finset.sum_eq_zero fun j _ ↦ absurd j.2 (Finset.notMem_empty _)⟩
  · have hlam' : 0 ≤ lam' := fun i ↦ hlam.nonneg _
    have hproj : ∀ j : Cont,
        LinearProgramming.surrogateRow (A.submatrix (Subtype.val : I' → Row) id) lam' (.inl j) =
          0 := by
      intro j
      rw [LinearProgramming.surrogateRow_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [hPure i.1 j]
    have hx' :
        x ∈ milpNonnegRegion (A.submatrix (Subtype.val : I' → Row) id) (fun i : I' ↦ b i.1) := by
      rw [mem_milpNonnegRegion_iff] at hx ⊢
      exact ⟨fun i ↦ by simpa [Matrix.mulVec, dotProduct] using hx.1 i.1, hx.2.1, hx.2.2⟩
    exact projCgCut_valid_milpNonneg (A.submatrix (Subtype.val : I' → Row) id)
      (fun i : I' ↦ b i.1) hlam' hproj hx'

/-- Pure-ILP specialization when `Cont` is empty (`[IsEmpty Cont]`), where `badJ = ∅` and
continuous-column vanishing hold automatically. -/
theorem pureIlp_cosparsity_zero_of_isEmpty {Row Cont IntVar : Type*}
    [IsEmpty Cont] [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) (I : Finset Row)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (i₀ : I) {lam : I → ℝ}
    (hlam : LinearProgramming.IsAggrFactor i₀ lam) :
    let I' := activeRows lam
    let lam' : I' → ℝ := fun i ↦ lam ⟨i.1, activeRows_subset lam i.2⟩
    cosparsityProb A I (badVars u J uImp dImp xTilde) u J uImp dImp xTilde i₀ = {0} ∧
      badColsInAggr (badVars u J uImp dImp xTilde)
          (LinearProgramming.surrogateRow (A.submatrix (Subtype.val : I' → Row) id) lam') = ∅ ∧
      ∀ x ∈ milpNonnegRegion A b,
        ∑ k : IntVar,
            (⌊LinearProgramming.surrogateRow
              (A.submatrix (Subtype.val : I' → Row) id) lam' (.inr k)⌋ : ℝ) * x (.inr k) ≤
          (⌊LinearProgramming.surrogateRhs (fun i : I' ↦ b i.1) lam'⌋ : ℝ) :=
  pureIlp_cosparsity_zero A b I (badVars u J uImp dImp xTilde) u J uImp dImp xTilde i₀ hlam
    (Finset.eq_empty_of_isEmpty _) (fun _ j ↦ isEmptyElim j)

/-- **Active-row nonzero bound**: whenever `lam` is supported in `S`, the number of nonzeros in
`surrogateRow A lam` is at most `∑ i ∈ S, A.rowNnz i`. -/
theorem activeRows_surrogate_nnz_le {Row Col : Type*} [Fintype Row] [Finite Col]
    (A : Matrix Row Col ℝ) {lam : Row → ℝ} {S : Finset Row} (hS : ∀ i, lam i ≠ 0 → i ∈ S) :
    (Function.support (LinearProgramming.surrogateRow A lam)).ncard ≤ ∑ i ∈ S, A.rowNnz i :=
  LinearProgramming.card_support_surrogateRow_le_sum_rowNnz_of_subset A lam hS

end Section6Properties

end Papers.arxiv_2502_01192

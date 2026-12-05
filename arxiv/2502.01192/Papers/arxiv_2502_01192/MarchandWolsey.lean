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
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.List.Sort

/-!
# Marchand–Wolsey Heuristic, Preprocessing, Algorithms 1–2, and Example 1

This module formalizes the algorithmic and polyhedral components of Sections 3–4 of Liding Xu,
Gioni Mexi, and Ksenia Bestuzheva, *Sparsity-driven Aggregation of Mixed Integer Programs*
(`arXiv:2502.01192`, `lipics-v2021-sample-article.tex`, lines 376–580) in Lean with standard
axioms:

- **End-to-end 3-step Marchand–Wolsey c-MIR pipeline and split-cut violation** (`section Pipeline`):
  composes surrogate aggregation on `milpNonnegRegion`, bound substitution via
  `boundSubst_sound_nonneg` into `Optimization.mixedKnapsackSet`, and c-MIR separation into
  `mwPipeline_mixedKnapsack`, `mwPipeline_cmir_valid`, and `mwPipeline_cmir_valid_zeroSlack_at`,
  plus split-cut violation theorems (`twoVarSplit_zeroSlack_pos_violation`,
  `twoVarSplit_cutoff_iff`, `twoVarSplit_violation_strictAnti`).
- **Extreme-point / basic-solution property of equality-row splitting**
  (`section EqualityRowExtreme`): strengthens equality-row splitting to preserve
  `LinearProgramming.IsAggrFactor i₀` when neither half of the split equality row is the starting
  row (`lassoAggrObj_eqRow_split_le_aggrFactor`, `lasso_eqRow_split_le_aggrFactor`), introduces the
  convex lasso epigraph polyhedron `lassoEpigraphSet`, and proves that every extreme point of
  `lassoEpigraphSet` (`mem_extremePoints_lassoEpigraph_eqRow_zero`) and of any fixed-surrogate face
  (`mem_extremePoints_aggrFactor_eqRow_zero`, `mem_extremePoints_fullAggrFactor_eqRow_zero`)
  vanishes on at least one half of any non-starting split equality row.
- **Preprocessing algorithm** (`section Preprocessing`): defines
  `prepBadVars` and `prepUsefulRows`, proving duplicate-freeness, membership equivalences, and
  decreasing score orderings.
- **Marchand–Wolsey stepwise aggregation heuristic** (`section MwAlgorithm`):
  defines `MwState`, `mwInit`, `mwTryStep`, `mwPickRow`, `mwOuterStep`, and `runMw`, proving
  `MwInvariant` and monotone stepwise-selection / non-backtracking properties.
- **Illustrative limitation example** (`section Example1`,
  `\eqref{eq.example}`): constructs `ex1A`, `ex1b`, `ex1Sol`, `ex1BadVars`, `ex1U`, and
  `ex1XTilde`, proves `ex1Sol = (1, 1, 2)` eliminates both bad variables (`ex1_sol_aggrFactor`),
  verifies the greedy trace `λ = (1, 3, 0)` from row 0 (`ex1_mw_trace_row0_row1`), and proves
  unconditionally that `runMw` fails to eliminate both bad variables (`ex1_mw_always_fails`).

## Main declarations

- `mwPipeline_mixedKnapsack`, `mwPipeline_cmir_valid`, `mwPipeline_cmir_valid_zeroSlack_at`,
  `twoVarSplit_zeroSlack_pos_violation`, `twoVarSplit_cutoff_iff`,
  `twoVarSplit_violation_strictAnti`.
- `lassoAggrObj_eqRow_split_le_aggrFactor`, `lasso_eqRow_split_le_aggrFactor`,
  `lassoEpigraphSet`, `convex_lassoEpigraphSet`, `mem_extremePoints_lassoEpigraph_eqRow_zero`,
  `mem_extremePoints_aggrFactor_eqRow_zero`, `mem_extremePoints_fullAggrFactor_eqRow_zero`.
- `prepBadVars`, `prepBadVars_nodup`, `mem_prepBadVars_iff`, `prepBadVars_pairwise_ge`,
  `prepUsefulRows`, `prepUsefulRows_nodup`, `mem_prepUsefulRows_iff`,
  `prepUsefulRows_pairwise_ge`.
- `MwState`, `mwInit`, `mwTryStep`, `mwPickRow`, `mwOuterStep`, `runMw`, `MwInvariant`,
  `mwInit_invariant`, `mwTryStep_invariant`, `mwStep_invariant`, `runMw_invariant`,
  `mwOuterStep_monotone`, `runMw_monotone`.
- `ex1A`, `ex1b`, `ex1Sol`, `ex1BadVars`, `ex1U`, `ex1XTilde`, `ex1_sol_aggrFactor`,
  `ex1_badVars_eq`, `ex1_usefulRows_eq`, `ex1_mw_trace_row0_row1`, `ex1_mw_always_fails`.

## Source correspondence

- `lipics-v2021-sample-article.tex`:
  - Section 3 (`\section{The Marchand-Wolsey Heuristic}`, lines 376–513): three-step c-MIR
    pipeline, two-variable split-cut justification, Algorithm 1,
    Algorithm 2, and Example 1 (`\label{example.1}`, `\eqref{eq.example}`).
  - Section 4 (`\section{Cardinality Formulation of the Aggregation Problem}`, line 579):
    extreme-point / basic-solution sparsity for split equality rows.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2502_01192

/-! ### Section 1: End-to-End Marchand–Wolsey c-MIR Pipeline and Split-Cut Violation -/

section Pipeline

/-- **End-to-end Marchand–Wolsey bound-substitution reduction**: starting from
`x ∈ milpNonnegRegion A' b' ∩ boundRegion u J uImp dImp`, `0 ≤ lam` with
`∀ j, 0 ≤ surrogateRow A' lam (.inl j)`, and a valid `choice`, the bound-substituted continuous
slack and integral coordinates form a point of `Optimization.mixedKnapsackSet`. -/
theorem mwPipeline_mixedKnapsack {Row Cont IntVar : Type*}
    [Fintype Row] [Fintype Cont] [Fintype IntVar] [DecidableEq IntVar]
    (A' : Matrix Row (Cont ⊕ IntVar) ℝ) (b' : Row → ℝ)
    {lam : Row → ℝ} (hlam : 0 ≤ lam)
    (hα : ∀ j : Cont, 0 ≤ LinearProgramming.surrogateRow A' lam (.inl j))
    {u : Cont ⊕ IntVar → ℝ} {J : Cont → Finset IntVar} {uImp dImp : Cont → IntVar → ℝ}
    {choice : Cont → Option IntVar} (hchoice : ∀ j j', choice j = some j' → j' ∈ J j)
    {x : Cont ⊕ IntVar → ℝ} (hx : x ∈ milpNonnegRegion A' b' ∩ boundRegion u J uImp dImp) :
    let α := LinearProgramming.surrogateRow A' lam
    let β := LinearProgramming.surrogateRhs b' lam
    ∃ z : IntVar → ℤ,
      (∀ k : IntVar, (z k : ℝ) = x (.inr k)) ∧
      (boundSubstSlack α u uImp dImp choice x, z) ∈
        Optimization.mixedKnapsackSet (boundSubstCoeff α dImp choice)
          (fun k ↦ (⌊u (.inr k)⌋ : ℝ)) (boundSubstRhs α β u uImp choice) := by
  classical
  have hx_ineq := surrogate_valid_milpNonneg A' b' hlam hx.1
  rcases mem_milpNonnegRegion_iff.mp hx.1 with ⟨_, hx0, hxZ⟩
  choose z hz using hxZ
  exact ⟨z, hz, boundSubst_sound_nonneg hα hchoice hx_ineq hx.2 (fun k ↦ hx0 (.inr k)) hz⟩

/-- **End-to-end 3-step Marchand–Wolsey c-MIR validity**: aggregating `A' x ≤ b'` with `0 ≤ lam`,
substituting continuous variables via `choice`, and applying c-MIR separation with `δ > 0` and
partition `(T, U)` yields a valid cut on `milpNonnegRegion A' b' ∩ boundRegion u J uImp dImp`. -/
theorem mwPipeline_cmir_valid {Row Cont IntVar : Type*}
    [Fintype Row] [Fintype Cont] [Fintype IntVar] [DecidableEq IntVar]
    (A' : Matrix Row (Cont ⊕ IntVar) ℝ) (b' : Row → ℝ)
    {lam : Row → ℝ} (hlam : 0 ≤ lam)
    (hα : ∀ j : Cont, 0 ≤ LinearProgramming.surrogateRow A' lam (.inl j))
    {u : Cont ⊕ IntVar → ℝ} {J : Cont → Finset IntVar} {uImp dImp : Cont → IntVar → ℝ}
    {choice : Cont → Option IntVar} (hchoice : ∀ j j', choice j = some j' → j' ∈ J j)
    {δ : ℝ} (hδ : 0 < δ) {T U : Finset IntVar}
    (hTU : Disjoint T U) (hcov : T ∪ U = Finset.univ)
    {x : Cont ⊕ IntVar → ℝ} (hx : x ∈ milpNonnegRegion A' b' ∩ boundRegion u J uImp dImp) :
    let α := LinearProgramming.surrogateRow A' lam
    let β := LinearProgramming.surrogateRhs b' lam
    let aEff := boundSubstCoeff α dImp choice
    let uInt : IntVar → ℤ := fun k ↦ ⌊u (.inr k)⌋
    let bEff := boundSubstRhs α β u uImp choice
    let s := boundSubstSlack α u uImp dImp choice x
    let β' : ℝ := (bEff - ∑ k ∈ U, aEff k * (uInt k : ℝ)) / δ
    let f' : ℝ := Int.fract β'
    ∑ k ∈ T, Optimization.mirFun f' (aEff k / δ) * x (.inr k) +
        ∑ k ∈ U, Optimization.mirFun f' (-aEff k / δ) * ((uInt k : ℝ) - x (.inr k)) ≤
      (⌊β'⌋ : ℝ) + s / (δ * (1 - f')) := by
  dsimp only
  obtain ⟨z, hz, hmem⟩ := mwPipeline_mixedKnapsack A' b' hlam hα hchoice hx
  have hcmir := Optimization.cmir_valid_mixedKnapsackSet
    (boundSubstCoeff (LinearProgramming.surrogateRow A' lam) dImp choice)
    (fun k ↦ ⌊u (.inr k)⌋)
    (boundSubstRhs (LinearProgramming.surrogateRow A' lam)
      (LinearProgramming.surrogateRhs b' lam) u uImp choice)
    hδ hTU hcov hmem
  simpa only [hz] using hcmir

/-- **Zero-slack c-MIR separation choice from bad-variable elimination**: when all bad continuous
variables at `xTilde` are projected out, there exists a bound choice giving zero continuous slack
at `xTilde` while yielding a valid c-MIR cut on
`milpNonnegRegion A' b' ∩ boundRegion u J uImp dImp`. -/
theorem mwPipeline_cmir_valid_zeroSlack_at {Row Cont IntVar : Type*}
    [Fintype Row] [Fintype Cont] [Fintype IntVar] [DecidableEq IntVar]
    (A' : Matrix Row (Cont ⊕ IntVar) ℝ) (b' : Row → ℝ)
    {lam : Row → ℝ} (hlam : 0 ≤ lam)
    (hα : ∀ j : Cont, 0 ≤ LinearProgramming.surrogateRow A' lam (.inl j))
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ)
    (helim : ∀ j ∈ badVars u J uImp dImp xTilde,
      LinearProgramming.surrogateRow A' lam (.inl j) = 0)
    {δ : ℝ} (hδ : 0 < δ) {T U : Finset IntVar}
    (hTU : Disjoint T U) (hcov : T ∪ U = Finset.univ) :
    let α := LinearProgramming.surrogateRow A' lam
    let β := LinearProgramming.surrogateRhs b' lam
    ∃ choice : Cont → Option IntVar,
      (∀ j j', choice j = some j' → j' ∈ J j) ∧
      boundSubstSlack α u uImp dImp choice xTilde = 0 ∧
      ∀ x ∈ milpNonnegRegion A' b' ∩ boundRegion u J uImp dImp,
        let aEff := boundSubstCoeff α dImp choice
        let uInt : IntVar → ℤ := fun k ↦ ⌊u (.inr k)⌋
        let bEff := boundSubstRhs α β u uImp choice
        let s := boundSubstSlack α u uImp dImp choice x
        let β' : ℝ := (bEff - ∑ k ∈ U, aEff k * (uInt k : ℝ)) / δ
        let f' : ℝ := Int.fract β'
        ∑ k ∈ T, Optimization.mirFun f' (aEff k / δ) * x (.inr k) +
            ∑ k ∈ U, Optimization.mirFun f' (-aEff k / δ) * ((uInt k : ℝ) - x (.inr k)) ≤
          (⌊β'⌋ : ℝ) + s / (δ * (1 - f')) := by
  dsimp only
  obtain ⟨choice, hchoice, _, hzero⟩ :=
    exists_choice_boundSubstSlack_eq_sum_boundDist
      (LinearProgramming.surrogateRow A' lam) u J uImp dImp xTilde
  exact ⟨choice, hchoice, hzero helim,
    fun x hx ↦ mwPipeline_cmir_valid A' b' hlam hα hchoice hδ hTU hcov hx⟩

/-- **Positive split-cut violation bridge**: for `0 < Int.fract β`, every integer point
`(σ', ζ') ∈ Optimization.twoVarMixedSet β` satisfies `twoVarSplit_valid`, whereas any zero-slack
relaxation point `(σ, β + σ)` with `0 ≤ σ < 1 - Int.fract β` is LP-feasible and strictly cut off
with violation `Int.fract β * (1 - σ / (1 - Int.fract β)) ≤ Int.fract β`. -/
theorem twoVarSplit_zeroSlack_pos_violation {β σ ζ : ℝ}
    (hf : 0 < Int.fract β) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1 - Int.fract β) (hζ : ζ = β + σ) :
    (∀ σ' : ℝ, ∀ ζ' : ℤ, (σ', ζ') ∈ Optimization.twoVarMixedSet β →
        (ζ' : ℝ) ≤ (⌊β⌋ : ℝ) + σ' / (1 - Int.fract β)) ∧
      (0 ≤ σ ∧ ζ ≤ β + σ) ∧
      0 < ζ - ((⌊β⌋ : ℝ) + σ / (1 - Int.fract β)) ∧
      ζ - ((⌊β⌋ : ℝ) + σ / (1 - Int.fract β)) =
        Int.fract β * (1 - σ / (1 - Int.fract β)) ∧
      ζ - ((⌊β⌋ : ℝ) + σ / (1 - Int.fract β)) ≤ Int.fract β := by
  have h1f : 0 < 1 - Int.fract β := sub_pos.mpr (Int.fract_lt_one β)
  have hcut := Optimization.splitIneq_cuts_zero_slack hf hσ1 hζ
  have heq :
      ζ - ((⌊β⌋ : ℝ) + σ / (1 - Int.fract β)) =
        Int.fract β * (1 - σ / (1 - Int.fract β)) := by
    rw [hζ, Optimization.splitIneq_zeroSlack_violation_eq]
  have hle : Int.fract β * (1 - σ / (1 - Int.fract β)) ≤ Int.fract β := by
    have hdiv0 : 0 ≤ σ / (1 - Int.fract β) := div_nonneg hσ0 h1f.le
    nlinarith
  exact ⟨fun _ _ hmem ↦ twoVarSplit_valid hmem, ⟨hσ0, hζ.le⟩, sub_pos.mpr hcut, heq,
    heq ▸ hle⟩

/-- **Split-cut cutoff characterization**: any relaxation point `(σ, ζ)` with `ζ ≤ β + σ`
violating `(⌊β⌋ : ℝ) + σ / (1 - Int.fract β) < ζ` satisfies `0 < Int.fract β` and
`σ < 1 - Int.fract β`; at zero slack (`ζ = β + σ`), the converse holds. -/
theorem twoVarSplit_cutoff_iff (β σ : ℝ) :
    (∀ ζ : ℝ, ζ ≤ β + σ → (⌊β⌋ : ℝ) + σ / (1 - Int.fract β) < ζ →
      0 < Int.fract β ∧ σ < 1 - Int.fract β) ∧
    ((⌊β⌋ : ℝ) + σ / (1 - Int.fract β) < β + σ ↔
      0 < Int.fract β ∧ σ < 1 - Int.fract β) := by
  have h1f : 0 < 1 - Int.fract β := sub_pos.mpr (Int.fract_lt_one β)
  have hzero_slack :
      (⌊β⌋ : ℝ) + σ / (1 - Int.fract β) < β + σ ↔
        0 < Int.fract β ∧ σ < 1 - Int.fract β := by
    constructor
    · intro hlt
      have hpos : 0 < Int.fract β * (1 - σ / (1 - Int.fract β)) := by
        linarith [Optimization.splitIneq_zeroSlack_violation_eq β σ]
      have hf_nn : 0 ≤ Int.fract β := Int.fract_nonneg β
      have hf_pos : 0 < Int.fract β :=
        lt_of_le_of_ne hf_nn fun hf0 ↦ by rw [← hf0, zero_mul] at hpos; exact lt_irrefl 0 hpos
      exact ⟨hf_pos, (div_lt_one h1f).mp (sub_pos.mp (pos_of_mul_pos_right hpos hf_nn))⟩
    · rintro ⟨hf, hσ1⟩
      exact Optimization.splitIneq_cuts_zero_slack hf hσ1 rfl
  refine ⟨fun ζ hζ hlt ↦ hzero_slack.mp (hlt.trans_le hζ), hzero_slack⟩

/-- **Strict monotonicity of zero-slack violation**: when `0 < Int.fract β` and `0 ≤ σ₁ < σ₂`,
smaller continuous slack `σ₁` strictly increases the split-cut violation. -/
theorem twoVarSplit_violation_strictAnti {β σ₁ σ₂ : ℝ}
    (hf : 0 < Int.fract β) (hσ₁ : 0 ≤ σ₁) (hlt : σ₁ < σ₂) :
    (β + σ₂) - ((⌊β⌋ : ℝ) + σ₂ / (1 - Int.fract β)) <
      (β + σ₁) - ((⌊β⌋ : ℝ) + σ₁ / (1 - Int.fract β)) :=
  twoVarSplit_cutInterval_strictAntiOn hf (Set.mem_Ici.mpr hσ₁)
    (Set.mem_Ici.mpr (hσ₁.trans hlt.le)) hlt

end Pipeline

/-! ### Section 2: Extreme-Point / Basic-Solution Property of Equality-Row Splitting -/

section EqualityRowExtreme

/-- **Equality-row splitting preserving `IsAggrFactor`**: when neither half `i₁`, `i₂` of a split
equality row (`A i₂ = -A i₁`, `b i₂ = -b i₁`, `i₁ ≠ i₂`) equals the starting row `i₀`, any
`LinearProgramming.IsAggrFactor i₀ lam` reduces to an aggregation factor `lam'` vanishing on at
least one of `i₁, i₂`, preserving `surrogateRow` and `surrogateRhs`, and weakly decreasing
`lassoAggrObj`. -/
theorem lassoAggrObj_eqRow_split_le_aggrFactor {I J : Type*} [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {b : I → ℝ} {w : J → ℝ} {w' : I → ℝ} (hw' : 0 ≤ w')
    {i₀ i₁ i₂ : I} (hi₁ : i₁ ≠ i₀) (hi₂ : i₂ ≠ i₀) (hne : i₁ ≠ i₂)
    (hrow : A i₂ = -A i₁) (hb : b i₂ = -b i₁)
    {lam : I → ℝ} (hlam : LinearProgramming.IsAggrFactor i₀ lam) :
    ∃ lam' : I → ℝ, LinearProgramming.IsAggrFactor i₀ lam' ∧ (lam' i₁ = 0 ∨ lam' i₂ = 0) ∧
      (∀ i, i ≠ i₁ → i ≠ i₂ → lam' i = lam i) ∧
      LinearProgramming.surrogateRow A lam' = LinearProgramming.surrogateRow A lam ∧
      LinearProgramming.surrogateRhs b lam' = LinearProgramming.surrogateRhs b lam ∧
      LinearProgramming.lassoAggrObj A w w' lam' ≤ LinearProgramming.lassoAggrObj A w w' lam := by
  obtain ⟨lam', hlam'_nn, hzero, hrest, hrow', hrhs', hle⟩ :=
    LinearProgramming.lassoAggrObj_eqRow_split_le (w := w) hw' hne hrow hb hlam.nonneg
  have h1 : 1 ≤ lam' i₀ := by rw [hrest i₀ hi₁.symm hi₂.symm]; exact hlam.one_le
  exact ⟨lam', ⟨hlam'_nn, h1⟩, hzero, hrest, hrow', hrhs', hle⟩

/-- **Equality-row splitting for the lasso subproblem preserving `IsAggrFactor`**: when neither half
`i₁`, `i₂` of a split equality row equals `i₀`, `lasso_eqRow_split_le` preserves
`LinearProgramming.IsAggrFactor i₀`. -/
theorem lasso_eqRow_split_le_aggrFactor {Row Cont IntVar : Type*}
    [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ)
    (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    {xTilde : Cont ⊕ IntVar → ℝ} (hAx : A *ᵥ xTilde ≤ b)
    {i₀ i₁ i₂ : I} (hi₁ : i₁ ≠ i₀) (hi₂ : i₂ ≠ i₀) (hne : i₁ ≠ i₂)
    (hrow : A i₂.1 = -A i₁.1) (hb : b i₂.1 = -b i₁.1)
    {lam : I → ℝ} (hlam : LinearProgramming.IsAggrFactor i₀ lam) :
    ∃ lam' : I → ℝ, LinearProgramming.IsAggrFactor i₀ lam' ∧ (lam' i₁ = 0 ∨ lam' i₂ = 0) ∧
      (∀ i, i ≠ i₁ → i ≠ i₂ → lam' i = lam i) ∧
      LinearProgramming.surrogateRow (A.submatrix Subtype.val id) lam' =
        LinearProgramming.surrogateRow (A.submatrix Subtype.val id) lam ∧
      LinearProgramming.surrogateRhs (fun i : I ↦ b i.1) lam' =
        LinearProgramming.surrogateRhs (fun i : I ↦ b i.1) lam ∧
      LinearProgramming.lassoAggrObj (aggrSubmatrix A I badJ)
          (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1)
          (fun i : I ↦ slackPenalties A b xTilde i.1) lam' ≤
        LinearProgramming.lassoAggrObj (aggrSubmatrix A I badJ)
          (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1)
          (fun i : I ↦ slackPenalties A b xTilde i.1) lam := by
  obtain ⟨lam', hlam'_nn, hzero, hrest, hrow', hrhs', hle⟩ :=
    lasso_eqRow_split_le A b I badJ u J uImp dImp hAx hne hrow hb hlam.nonneg
  have h1 : 1 ≤ lam' i₀ := by rw [hrest i₀ hi₁.symm hi₂.symm]; exact hlam.one_le
  exact ⟨lam', ⟨hlam'_nn, h1⟩, hzero, hrest, hrow', hrhs', hle⟩

/-- Epigraph polyhedron of the lasso aggregation LP over `I` and `badJ`. -/
def lassoEpigraphSet {Row Cont IntVar : Type*}
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (I : Finset Row) (badJ : Finset Cont) (i₀ : I) :
    Set ((I → ℝ) × (badJ → ℝ)) :=
  {p | LinearProgramming.IsAggrFactor i₀ p.1 ∧
    ∀ j : badJ, |((aggrSubmatrix A I badJ)ᵀ *ᵥ p.1) j| ≤ p.2 j}

/-- Definitional equality for `lassoEpigraphSet`. -/
lemma lassoEpigraphSet_def {Row Cont IntVar : Type*}
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (I : Finset Row) (badJ : Finset Cont) (i₀ : I) :
    lassoEpigraphSet A I badJ i₀ =
      {p | LinearProgramming.IsAggrFactor i₀ p.1 ∧
        ∀ j : badJ, |((aggrSubmatrix A I badJ)ᵀ *ᵥ p.1) j| ≤ p.2 j} := rfl

/-- Membership characterization for `lassoEpigraphSet`. -/
@[simp, grind =]
lemma mem_lassoEpigraphSet_iff {Row Cont IntVar : Type*}
    {A : Matrix Row (Cont ⊕ IntVar) ℝ} {I : Finset Row} {badJ : Finset Cont} {i₀ : I}
    {p : (I → ℝ) × (badJ → ℝ)} :
    p ∈ lassoEpigraphSet A I badJ i₀ ↔
      LinearProgramming.IsAggrFactor i₀ p.1 ∧
        ∀ j : badJ, |((aggrSubmatrix A I badJ)ᵀ *ᵥ p.1) j| ≤ p.2 j := Iff.rfl

/-- Convexity of the lasso epigraph polyhedron `lassoEpigraphSet A I badJ i₀`. -/
theorem convex_lassoEpigraphSet {Row Cont IntVar : Type*}
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (I : Finset Row) (badJ : Finset Cont) (i₀ : I) :
    Convex ℝ (lassoEpigraphSet A I badJ i₀) := by
  rintro ⟨lam₁, z₁⟩ h₁ ⟨lam₂, z₂⟩ h₂ a b ha hb hab
  rw [mem_lassoEpigraphSet_iff] at h₁ h₂ ⊢
  refine ⟨⟨fun i ↦ add_nonneg (mul_nonneg ha (h₁.1.nonneg i))
      (mul_nonneg hb (h₂.1.nonneg i)), ?_⟩, fun j ↦ ?_⟩
  · have h1 : a * 1 + b * 1 ≤ a * lam₁ i₀ + b * lam₂ i₀ :=
      add_le_add (mul_le_mul_of_nonneg_left h₁.1.one_le ha)
        (mul_le_mul_of_nonneg_left h₂.1.one_le hb)
    simpa [hab] using h1
  · change |((aggrSubmatrix A I badJ)ᵀ *ᵥ (a • lam₁ + b • lam₂)) j| ≤ a * z₁ j + b * z₂ j
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      |a * ((aggrSubmatrix A I badJ)ᵀ *ᵥ lam₁) j +
          b * ((aggrSubmatrix A I badJ)ᵀ *ᵥ lam₂) j|
        ≤ |a * ((aggrSubmatrix A I badJ)ᵀ *ᵥ lam₁) j| +
            |b * ((aggrSubmatrix A I badJ)ᵀ *ᵥ lam₂) j| := abs_add_le _ _
      _ = a * |((aggrSubmatrix A I badJ)ᵀ *ᵥ lam₁) j| +
            b * |((aggrSubmatrix A I badJ)ᵀ *ᵥ lam₂) j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * z₁ j + b * z₂ j :=
          add_le_add (mul_le_mul_of_nonneg_left (h₁.2 j) ha)
            (mul_le_mul_of_nonneg_left (h₂.2 j) hb)

private lemma eqRow_perturbation_surrogate_zero {I Col : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I Col ℝ} {i₁ i₂ : I} (hrow : M i₂ = -M i₁) (ε : ℝ) :
    Mᵀ *ᵥ (Pi.single i₁ ε + Pi.single i₂ ε) = 0 := by
  ext k
  simp only [Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply]
  change LinearProgramming.surrogateRow M (Pi.single i₁ ε) k +
      LinearProgramming.surrogateRow M (Pi.single i₂ ε) k = 0
  rw [LinearProgramming.surrogateRow_single M i₁ ε k,
    LinearProgramming.surrogateRow_single M i₂ ε k, congrFun hrow k, Pi.neg_apply]
  ring

private lemma eqRow_perturbation_aggrFactor {I : Type*} [DecidableEq I]
    {i₀ i₁ i₂ : I} (hi₁ : i₁ ≠ i₀) (hi₂ : i₂ ≠ i₀) (hne : i₁ ≠ i₂)
    {lam : I → ℝ} (hlam : LinearProgramming.IsAggrFactor i₀ lam)
    (h1 : lam i₁ ≠ 0) (h2 : lam i₂ ≠ 0) :
    let ε := min (lam i₁) (lam i₂) / 2
    let d : I → ℝ := Pi.single i₁ ε + Pi.single i₂ ε
    0 < ε ∧ d ≠ 0 ∧
      LinearProgramming.IsAggrFactor i₀ (lam - d) ∧
      LinearProgramming.IsAggrFactor i₀ (lam + d) := by
  intro ε d
  have hl1 : 0 < lam i₁ := lt_of_le_of_ne (hlam.nonneg i₁) h1.symm
  have hl2 : 0 < lam i₂ := lt_of_le_of_ne (hlam.nonneg i₂) h2.symm
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ lam i₁ := by
    have hmin := min_le_left (lam i₁) (lam i₂); dsimp only [ε]; linarith
  have hε2 : ε ≤ lam i₂ := by
    have hmin := min_le_right (lam i₁) (lam i₂); dsimp only [ε]; linarith
  have hd0 : d i₀ = 0 := by
    simp [d, Pi.single_eq_of_ne hi₁.symm, Pi.single_eq_of_ne hi₂.symm]
  have hd1 : d i₁ = ε := by simp [d, Pi.single_eq_same, Pi.single_eq_of_ne hne]
  have hd_ne : d ≠ 0 := fun hz ↦ by
    have h0 : d i₁ = 0 := congrFun hz i₁
    linarith [hd1]
  refine ⟨hε, hd_ne, ⟨fun i ↦ ?_, ?_⟩, ⟨fun i ↦ ?_, ?_⟩⟩
  · by_cases hia : i = i₁
    · subst hia; simp [Pi.sub_apply, hd1, hε1]
    · by_cases hib : i = i₂
      · subst hib
        have hd2 : d i = ε := by simp [d, Pi.single_eq_of_ne hne.symm, Pi.single_eq_same]
        simp [Pi.sub_apply, hd2, hε2]
      · simp [Pi.sub_apply, d, Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, hlam.nonneg i]
  · simp [Pi.sub_apply, hd0, hlam.one_le]
  · refine add_nonneg (hlam.nonneg i) (add_nonneg ?_ ?_)
    · by_cases h : i = i₁ <;> simp [h, hε.le]
    · by_cases h : i = i₂ <;> simp [h, hε.le]
  · simp [Pi.add_apply, hd0, hlam.one_le]

private lemma extremePoints_aggrFactor_eqRow_zero_aux {I Col : Type*} [Fintype I]
    {M : Matrix I Col ℝ} {S : Set (I → ℝ)} {i₀ i₁ i₂ : I}
    (hi₁ : i₁ ≠ i₀) (hi₂ : i₂ ≠ i₀) (hne : i₁ ≠ i₂) (hrow : M i₂ = -M i₁)
    {lam : I → ℝ} (hExt : lam ∈ Set.extremePoints ℝ S)
    (hinv : LinearProgramming.IsAggrFactor i₀ lam)
    (hclosed : ∀ d : I → ℝ, Mᵀ *ᵥ d = 0 →
      LinearProgramming.IsAggrFactor i₀ (lam - d) →
      LinearProgramming.IsAggrFactor i₀ (lam + d) →
      lam - d ∈ S ∧ lam + d ∈ S) :
    lam i₁ = 0 ∨ lam i₂ = 0 := by
  classical
  by_contra hboth
  push Not at hboth
  obtain ⟨_, hd_ne, hminus, hplus⟩ :=
    eqRow_perturbation_aggrFactor hi₁ hi₂ hne hinv hboth.1 hboth.2
  set ε := min (lam i₁) (lam i₂) / 2
  set d : I → ℝ := Pi.single i₁ ε + Pi.single i₂ ε
  obtain ⟨hp_minus, hp_plus⟩ :=
    hclosed d (eqRow_perturbation_surrogate_zero hrow ε) hminus hplus
  have heq := (mem_extremePoints.mp hExt).2 (lam - d) hp_minus (lam + d) hp_plus
    (mem_openSegment_sub_add (𝕜 := ℝ) lam d)
  exact hd_ne (sub_eq_self.mp heq.1)

/-- **Extreme-point sparsity for split equality rows (epigraph)**: every extreme point `(lam, z)`
of `lassoEpigraphSet A I badJ i₀` puts zero multiplier on at least one half of any non-starting
split equality row `i₁ ≠ i₂` (`i₁, i₂ ≠ i₀`, `A i₂.1 = -A i₁.1`). -/
theorem mem_extremePoints_lassoEpigraph_eqRow_zero {Row Cont IntVar : Type*}
    {A : Matrix Row (Cont ⊕ IntVar) ℝ} {I : Finset Row} {badJ : Finset Cont} {i₀ : I}
    {lam : I → ℝ} {z : badJ → ℝ}
    (hExt : (lam, z) ∈ Set.extremePoints ℝ (lassoEpigraphSet A I badJ i₀))
    {i₁ i₂ : I} (hne : i₁ ≠ i₂) (hi₁ : i₁ ≠ i₀) (hi₂ : i₂ ≠ i₀)
    (hrow : A i₂.1 = -A i₁.1) :
    lam i₁ = 0 ∨ lam i₂ = 0 := by
  classical
  by_contra hboth
  push Not at hboth
  have hmem := mem_lassoEpigraphSet_iff.mp hExt.1
  set ε := min (lam i₁) (lam i₂) / 2
  set d : I → ℝ := Pi.single i₁ ε + Pi.single i₂ ε
  obtain ⟨_, hd_ne, hminus, hplus⟩ :=
    eqRow_perturbation_aggrFactor hi₁ hi₂ hne hmem.1 hboth.1 hboth.2
  have hsub_row : (aggrSubmatrix A I badJ) i₂ = -(aggrSubmatrix A I badJ) i₁ := by
    ext j; simp [aggrSubmatrix_apply, hrow]
  have hmul_d : (aggrSubmatrix A I badJ)ᵀ *ᵥ d = 0 :=
    eqRow_perturbation_surrogate_zero hsub_row ε
  have hp_minus : (lam - d, z) ∈ lassoEpigraphSet A I badJ i₀ :=
    ⟨hminus, fun j ↦ by rw [Matrix.mulVec_sub, hmul_d, sub_zero]; exact hmem.2 j⟩
  have hp_plus : (lam + d, z) ∈ lassoEpigraphSet A I badJ i₀ :=
    ⟨hplus, fun j ↦ by rw [Matrix.mulVec_add, hmul_d, add_zero]; exact hmem.2 j⟩
  have hseg : (lam, z) ∈ openSegment ℝ (lam - d, z) (lam + d, z) := by
    simpa only [Prod.mk_sub_mk, Prod.mk_add_mk, sub_zero, add_zero] using
      mem_openSegment_sub_add (𝕜 := ℝ) (lam, z) (d, (0 : badJ → ℝ))
  have heq := (mem_extremePoints.mp hExt).2 (lam - d, z) hp_minus (lam + d, z) hp_plus hseg
  exact hd_ne (sub_eq_self.mp (congrArg Prod.fst heq.1))

/-- **Extreme-point sparsity for fixed reduced surrogate vector**: every extreme point `lam` of
`{lam | IsAggrFactor i₀ lam ∧ (aggrSubmatrix A I badJ)ᵀ *ᵥ lam = μ}` vanishes on at least one half
of any non-starting split equality row `i₁ ≠ i₂` (`i₁, i₂ ≠ i₀`, `A i₂.1 = -A i₁.1`). -/
theorem mem_extremePoints_aggrFactor_eqRow_zero {Row Cont IntVar : Type*}
    {A : Matrix Row (Cont ⊕ IntVar) ℝ} {I : Finset Row} {badJ : Finset Cont} {i₀ : I}
    {μ : badJ → ℝ} {lam : I → ℝ}
    (hExt : lam ∈ Set.extremePoints ℝ
      {lam : I → ℝ | LinearProgramming.IsAggrFactor i₀ lam ∧
        (aggrSubmatrix A I badJ)ᵀ *ᵥ lam = μ})
    {i₁ i₂ : I} (hne : i₁ ≠ i₂) (hi₁ : i₁ ≠ i₀) (hi₂ : i₂ ≠ i₀)
    (hrow : A i₂.1 = -A i₁.1) :
    lam i₁ = 0 ∨ lam i₂ = 0 := by
  have hsub_row : (aggrSubmatrix A I badJ) i₂ = -(aggrSubmatrix A I badJ) i₁ := by
    ext j; simp [aggrSubmatrix_apply, hrow]
  refine extremePoints_aggrFactor_eqRow_zero_aux hi₁ hi₂ hne hsub_row hExt hExt.1.1
    fun d hmul_d hminus hplus ↦ ?_
  exact ⟨⟨hminus, by rw [Matrix.mulVec_sub, hmul_d, sub_zero, hExt.1.2]⟩,
    ⟨hplus, by rw [Matrix.mulVec_add, hmul_d, add_zero, hExt.1.2]⟩⟩

/-- **Extreme-point sparsity for fixed full surrogate row**: every extreme point `lam` of
`{lam | IsAggrFactor i₀ lam ∧ surrogateRow (A.submatrix Subtype.val id) lam = α}` vanishes on at
least one half of any non-starting split equality row `i₁ ≠ i₂` (`i₁, i₂ ≠ i₀`,
`A i₂.1 = -A i₁.1`). -/
theorem mem_extremePoints_fullAggrFactor_eqRow_zero {Row Cont IntVar : Type*}
    {A : Matrix Row (Cont ⊕ IntVar) ℝ} {I : Finset Row} {i₀ : I}
    {α : Cont ⊕ IntVar → ℝ} {lam : I → ℝ}
    (hExt : lam ∈ Set.extremePoints ℝ
      {lam : I → ℝ | LinearProgramming.IsAggrFactor i₀ lam ∧
        LinearProgramming.surrogateRow (A.submatrix Subtype.val id) lam = α})
    {i₁ i₂ : I} (hne : i₁ ≠ i₂) (hi₁ : i₁ ≠ i₀) (hi₂ : i₂ ≠ i₀)
    (hrow : A i₂.1 = -A i₁.1) :
    lam i₁ = 0 ∨ lam i₂ = 0 := by
  let M : Matrix I (Cont ⊕ IntVar) ℝ := A.submatrix Subtype.val id
  have hsub_row : M i₂ = -M i₁ := by ext k; simp [M, hrow]
  refine extremePoints_aggrFactor_eqRow_zero_aux hi₁ hi₂ hne hsub_row hExt hExt.1.1
    fun d hmul_d hminus hplus ↦ ?_
  refine ⟨⟨hminus, ?_⟩, ⟨hplus, ?_⟩⟩
  · rw [LinearProgramming.surrogateRow_def, Matrix.mulVec_sub, hmul_d, sub_zero]
    simpa only [LinearProgramming.surrogateRow_def] using hExt.1.2
  · rw [LinearProgramming.surrogateRow_def, Matrix.mulVec_add, hmul_d, add_zero]
    simpa only [LinearProgramming.surrogateRow_def] using hExt.1.2

end EqualityRowExtreme

/-! ### Section 3: Preprocessing Algorithm -/

section Preprocessing

private lemma scoreGe_total {α : Type*} (f : α → ℝ) : Std.Total (fun a b ↦ f b ≤ f a) :=
  ⟨fun a b ↦ le_total (f b) (f a)⟩

private lemma scoreGe_trans {α : Type*} (f : α → ℝ) : IsTrans α (fun a b ↦ f b ≤ f a) :=
  ⟨fun _ _ _ hab hbc ↦ hbc.trans hab⟩

/-- Sorted list of bad continuous variable indices `badVars u J uImp dImp xTilde`, ordered in
decreasing order of bound distance `boundDist u J uImp dImp xTilde`. -/
noncomputable def prepBadVars {Cont IntVar : Type*} [Fintype Cont]
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar)
    (uImp dImp : Cont → IntVar → ℝ) (xTilde : Cont ⊕ IntVar → ℝ) : List Cont :=
  let r : Cont → Cont → Prop :=
    fun j₁ j₂ ↦ boundDist u J uImp dImp xTilde j₂ ≤ boundDist u J uImp dImp xTilde j₁
  let _ : DecidableRel r := Classical.decRel r
  (badVars u J uImp dImp xTilde).toList.insertionSort r

/-- Definitional equality for `prepBadVars`. -/
lemma prepBadVars_def {Cont IntVar : Type*} [Fintype Cont]
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar)
    (uImp dImp : Cont → IntVar → ℝ) (xTilde : Cont ⊕ IntVar → ℝ) :
    prepBadVars u J uImp dImp xTilde =
      let r : Cont → Cont → Prop :=
        fun j₁ j₂ ↦ boundDist u J uImp dImp xTilde j₂ ≤ boundDist u J uImp dImp xTilde j₁
      let _ : DecidableRel r := Classical.decRel r
      (badVars u J uImp dImp xTilde).toList.insertionSort r := rfl

/-- `prepBadVars` is a permutation of `(badVars u J uImp dImp xTilde).toList`. -/
theorem prepBadVars_perm {Cont IntVar : Type*} [Fintype Cont]
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar)
    (uImp dImp : Cont → IntVar → ℝ) (xTilde : Cont ⊕ IntVar → ℝ) :
    List.Perm (prepBadVars u J uImp dImp xTilde) (badVars u J uImp dImp xTilde).toList := by
  classical
  exact List.perm_insertionSort _ _

/-- `prepBadVars` contains no duplicate indices. -/
theorem prepBadVars_nodup {Cont IntVar : Type*} [Fintype Cont]
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar)
    (uImp dImp : Cont → IntVar → ℝ) (xTilde : Cont ⊕ IntVar → ℝ) :
    (prepBadVars u J uImp dImp xTilde).Nodup :=
  (prepBadVars_perm u J uImp dImp xTilde).nodup_iff.mpr (Finset.nodup_toList _)

/-- Membership characterization for `prepBadVars`. -/
@[simp, grind =]
lemma mem_prepBadVars_iff {Cont IntVar : Type*} [Fintype Cont]
    {u : Cont ⊕ IntVar → ℝ} {J : Cont → Finset IntVar}
    {uImp dImp : Cont → IntVar → ℝ} {xTilde : Cont ⊕ IntVar → ℝ} {j : Cont} :
    j ∈ prepBadVars u J uImp dImp xTilde ↔ j ∈ badVars u J uImp dImp xTilde :=
  (prepBadVars_perm u J uImp dImp xTilde).mem_iff.trans Finset.mem_toList

/-- The finset of elements of `prepBadVars` equals `badVars`. -/
@[simp, grind =]
lemma prepBadVars_toFinset {Cont IntVar : Type*} [Fintype Cont] [DecidableEq Cont]
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar)
    (uImp dImp : Cont → IntVar → ℝ) (xTilde : Cont ⊕ IntVar → ℝ) :
    (prepBadVars u J uImp dImp xTilde).toFinset = badVars u J uImp dImp xTilde := by
  ext j; simp only [List.mem_toFinset, mem_prepBadVars_iff]

/-- Decreasing bound-distance order on `prepBadVars`: earlier elements have bound distance at least
as large as later elements. -/
theorem prepBadVars_pairwise_ge {Cont IntVar : Type*} [Fintype Cont]
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar)
    (uImp dImp : Cont → IntVar → ℝ) (xTilde : Cont ⊕ IntVar → ℝ) :
    List.Pairwise
      (fun j₁ j₂ ↦ boundDist u J uImp dImp xTilde j₂ ≤ boundDist u J uImp dImp xTilde j₁)
      (prepBadVars u J uImp dImp xTilde) := by
  classical
  have _ := scoreGe_total (boundDist u J uImp dImp xTilde)
  have _ := scoreGe_trans (boundDist u J uImp dImp xTilde)
  simpa only [prepBadVars_def] using List.pairwise_insertionSort
    (fun j₁ j₂ ↦ boundDist u J uImp dImp xTilde j₂ ≤ boundDist u J uImp dImp xTilde j₁)
    (badVars u J uImp dImp xTilde).toList

/-- Sorted list of useful row indices `usefulRows A badJ`, ordered in decreasing order of
`score`. -/
noncomputable def prepUsefulRows {Row Cont IntVar : Type*} [Fintype Row]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (badJ : Finset Cont) (score : Row → ℝ) : List Row :=
  let r : Row → Row → Prop := fun i₁ i₂ ↦ score i₂ ≤ score i₁
  let _ : DecidableRel r := Classical.decRel r
  (usefulRows A badJ).toList.insertionSort r

/-- Definitional equality for `prepUsefulRows`. -/
lemma prepUsefulRows_def {Row Cont IntVar : Type*} [Fintype Row]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (badJ : Finset Cont) (score : Row → ℝ) :
    prepUsefulRows A badJ score =
      let r : Row → Row → Prop := fun i₁ i₂ ↦ score i₂ ≤ score i₁
      let _ : DecidableRel r := Classical.decRel r
      (usefulRows A badJ).toList.insertionSort r := rfl

/-- `prepUsefulRows` is a permutation of `(usefulRows A badJ).toList`. -/
theorem prepUsefulRows_perm {Row Cont IntVar : Type*} [Fintype Row]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (badJ : Finset Cont) (score : Row → ℝ) :
    List.Perm (prepUsefulRows A badJ score) (usefulRows A badJ).toList := by
  classical
  exact List.perm_insertionSort _ _

/-- `prepUsefulRows` contains no duplicate row indices. -/
theorem prepUsefulRows_nodup {Row Cont IntVar : Type*} [Fintype Row]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (badJ : Finset Cont) (score : Row → ℝ) :
    (prepUsefulRows A badJ score).Nodup :=
  (prepUsefulRows_perm A badJ score).nodup_iff.mpr (Finset.nodup_toList _)

/-- Membership characterization for `prepUsefulRows`. -/
@[simp, grind =]
lemma mem_prepUsefulRows_iff {Row Cont IntVar : Type*} [Fintype Row]
    {A : Matrix Row (Cont ⊕ IntVar) ℝ} {badJ : Finset Cont} {score : Row → ℝ} {i : Row} :
    i ∈ prepUsefulRows A badJ score ↔ i ∈ usefulRows A badJ :=
  (prepUsefulRows_perm A badJ score).mem_iff.trans Finset.mem_toList

/-- The finset of elements of `prepUsefulRows` equals `usefulRows`. -/
@[simp, grind =]
lemma prepUsefulRows_toFinset {Row Cont IntVar : Type*} [Fintype Row] [DecidableEq Row]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (badJ : Finset Cont) (score : Row → ℝ) :
    (prepUsefulRows A badJ score).toFinset = usefulRows A badJ := by
  ext i; simp only [List.mem_toFinset, mem_prepUsefulRows_iff]

/-- Decreasing score order on `prepUsefulRows`: earlier rows have score at least as large as later
rows. -/
theorem prepUsefulRows_pairwise_ge {Row Cont IntVar : Type*} [Fintype Row]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (badJ : Finset Cont) (score : Row → ℝ) :
    List.Pairwise (fun i₁ i₂ ↦ score i₂ ≤ score i₁) (prepUsefulRows A badJ score) := by
  classical
  have _ := scoreGe_total score
  have _ := scoreGe_trans score
  simpa only [prepUsefulRows_def] using List.pairwise_insertionSort
    (fun i₁ i₂ ↦ score i₂ ≤ score i₁) (usefulRows A badJ).toList

end Preprocessing

/-! ### Section 4: Marchand–Wolsey Stepwise Aggregation Algorithm -/

section MwAlgorithm

/-- Mutable state tracked across iterations of the Marchand–Wolsey greedy stepwise aggregation
loop. -/
@[ext]
structure MwState (Row Cont IntVar : Type*) where
  /-- Current row aggregation multipliers. -/
  lam : Row → ℝ
  /-- Current aggregated row coefficient vector. -/
  alpha : Cont ⊕ IntVar → ℝ
  /-- Current aggregated right-hand side. -/
  beta : ℝ
  /-- Set of row indices already included in the aggregation. -/
  usedRows : Finset Row
  /-- Set of bad continuous variables already eliminated. -/
  elimBad : Finset Cont
  /-- Number of accepted aggregation rounds so far. -/
  counter : ℕ

/-- Initial state of the Marchand–Wolsey aggregation procedure starting from row `i₀`. -/
def mwInit {Row Cont IntVar : Type*} [DecidableEq Row]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) (i₀ : Row) :
    MwState Row Cont IntVar where
  lam := Pi.single i₀ 1
  alpha := A i₀
  beta := b i₀
  usedRows := {i₀}
  elimBad := ∅
  counter := 0

@[simp, grind =] lemma mwInit_lam {Row Cont IntVar : Type*} [DecidableEq Row]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) (i₀ : Row) :
    (mwInit A b i₀).lam = Pi.single i₀ 1 := rfl

@[simp, grind =] lemma mwInit_alpha {Row Cont IntVar : Type*} [DecidableEq Row]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) (i₀ : Row) :
    (mwInit A b i₀).alpha = A i₀ := rfl

@[simp, grind =] lemma mwInit_beta {Row Cont IntVar : Type*} [DecidableEq Row]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) (i₀ : Row) :
    (mwInit A b i₀).beta = b i₀ := rfl

@[simp, grind =] lemma mwInit_usedRows {Row Cont IntVar : Type*} [DecidableEq Row]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) (i₀ : Row) :
    (mwInit A b i₀).usedRows = {i₀} := rfl

@[simp, grind =] lemma mwInit_elimBad {Row Cont IntVar : Type*} [DecidableEq Row]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) (i₀ : Row) :
    (mwInit A b i₀).elimBad = ∅ := rfl

@[simp, grind =] lemma mwInit_counter {Row Cont IntVar : Type*} [DecidableEq Row]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) (i₀ : Row) :
    (mwInit A b i₀).counter = 0 := rfl

/-- Single inner-loop trial of candidate row `i` to eliminate bad continuous variable `j` from
state `st`: requires `i ∉ st.usedRows`, `A i (.inl j) ≠ 0`, sets
`λ_i = -st.alpha (.inl j) / A i (.inl j)`, and rejects the step if any already-eliminated variable
`j' ∈ st.elimBad` becomes nonzero in `alphaNew`. -/
noncomputable def mwTryStep {Row Cont IntVar : Type*} [DecidableEq Row] [DecidableEq Cont]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ)
    (st : MwState Row Cont IntVar) (j : Cont) (i : Row) :
    Option (MwState Row Cont IntVar) :=
  let lamI := -(st.alpha (.inl j)) / A i (.inl j)
  let alphaNew := st.alpha + lamI • A i
  let _ := Classical.decPred fun j' : Cont ↦ alphaNew (.inl j') = 0
  let _ := Classical.dec (A i (.inl j) ≠ 0)
  if i ∉ st.usedRows ∧ A i (.inl j) ≠ 0 ∧ ∀ j' ∈ st.elimBad, alphaNew (.inl j') = 0 then
    some
      { lam := Function.update st.lam i lamI
        alpha := alphaNew
        beta := st.beta + lamI * b i
        usedRows := insert i st.usedRows
        elimBad := insert j st.elimBad
        counter := st.counter + 1 }
  else
    none

/-- Definitional equality for `mwTryStep`. -/
lemma mwTryStep_def {Row Cont IntVar : Type*} [DecidableEq Row] [DecidableEq Cont]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ)
    (st : MwState Row Cont IntVar) (j : Cont) (i : Row) :
    mwTryStep A b st j i =
      let lamI := -(st.alpha (.inl j)) / A i (.inl j)
      let alphaNew := st.alpha + lamI • A i
      let _ := Classical.decPred fun j' : Cont ↦ alphaNew (.inl j') = 0
      let _ := Classical.dec (A i (.inl j) ≠ 0)
      if i ∉ st.usedRows ∧ A i (.inl j) ≠ 0 ∧ ∀ j' ∈ st.elimBad, alphaNew (.inl j') = 0 then
        some
          { lam := Function.update st.lam i lamI
            alpha := alphaNew
            beta := st.beta + lamI * b i
            usedRows := insert i st.usedRows
            elimBad := insert j st.elimBad
            counter := st.counter + 1 }
      else
        none := rfl

/-- Characterization of `mwTryStep` returning `some st'`. -/
lemma mwTryStep_eq_some_iff {Row Cont IntVar : Type*} [DecidableEq Row] [DecidableEq Cont]
    {A : Matrix Row (Cont ⊕ IntVar) ℝ} {b : Row → ℝ}
    {st st' : MwState Row Cont IntVar} {j : Cont} {i : Row} :
    mwTryStep A b st j i = some st' ↔
      i ∉ st.usedRows ∧ A i (.inl j) ≠ 0 ∧
      (∀ j' ∈ st.elimBad,
        (st.alpha + (-(st.alpha (.inl j)) / A i (.inl j)) • A i) (.inl j') = 0) ∧
      st' =
        { lam := Function.update st.lam i (-(st.alpha (.inl j)) / A i (.inl j))
          alpha := st.alpha + (-(st.alpha (.inl j)) / A i (.inl j)) • A i
          beta := st.beta + (-(st.alpha (.inl j)) / A i (.inl j)) * b i
          usedRows := insert i st.usedRows
          elimBad := insert j st.elimBad
          counter := st.counter + 1 } := by
  classical
  simp only [mwTryStep_def]
  split_ifs with h
  · constructor
    · intro hs; cases hs; exact ⟨h.1, h.2.1, h.2.2, rfl⟩
    · rintro ⟨_, _, _, rfl⟩; rfl
  · constructor
    · intro hs; cases hs
    · rintro ⟨hi, hA, hno, _⟩; exact absurd ⟨hi, hA, hno⟩ h

/-- Characterization of `mwTryStep` returning `none`. -/
lemma mwTryStep_eq_none_iff {Row Cont IntVar : Type*} [DecidableEq Row] [DecidableEq Cont]
    {A : Matrix Row (Cont ⊕ IntVar) ℝ} {b : Row → ℝ}
    {st : MwState Row Cont IntVar} {j : Cont} {i : Row} :
    mwTryStep A b st j i = none ↔
      i ∈ st.usedRows ∨ A i (.inl j) = 0 ∨
      ∃ j' ∈ st.elimBad,
        (st.alpha + (-(st.alpha (.inl j)) / A i (.inl j)) • A i) (.inl j') ≠ 0 := by
  classical
  simp only [mwTryStep_def]
  split_ifs with h
  · constructor
    · intro hne; cases hne
    · rintro (hi | hA | ⟨j', hj', hne⟩)
      · exact absurd hi h.1
      · exact absurd hA h.2.1
      · exact absurd (h.2.2 j' hj') hne
  · simp only [true_iff]
    by_contra hnone
    push Not at hnone
    exact h ⟨hnone.1, hnone.2.1, hnone.2.2⟩

/-- Inner-loop row selection over `rowOrder`: picks the first row `i ∈ rowOrder` accepted by
`mwTryStep`. -/
noncomputable def mwPickRow {Row Cont IntVar : Type*} [DecidableEq Row] [DecidableEq Cont]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ)
    (st : MwState Row Cont IntVar) (j : Cont) (rowOrder : List Row) :
    Option (MwState Row Cont IntVar) :=
  rowOrder.findSome? (mwTryStep A b st j)

/-- Definitional equality for `mwPickRow`. -/
lemma mwPickRow_def {Row Cont IntVar : Type*} [DecidableEq Row] [DecidableEq Cont]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ)
    (st : MwState Row Cont IntVar) (j : Cont) (rowOrder : List Row) :
    mwPickRow A b st j rowOrder = rowOrder.findSome? (mwTryStep A b st j) := rfl

@[simp, grind =] lemma mwPickRow_nil {Row Cont IntVar : Type*} [DecidableEq Row] [DecidableEq Cont]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ)
    (st : MwState Row Cont IntVar) (j : Cont) :
    mwPickRow A b st j [] = none := rfl

@[simp, grind =] lemma mwPickRow_cons {Row Cont IntVar : Type*} [DecidableEq Row] [DecidableEq Cont]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ)
    (st : MwState Row Cont IntVar) (j : Cont) (i : Row) (is : List Row) :
    mwPickRow A b st j (i :: is) =
      match mwTryStep A b st j i with
      | some st' => some st'
      | none => mwPickRow A b st j is := by
  simp only [mwPickRow_def, List.findSome?_cons]
  cases mwTryStep A b st j i <;> rfl

/-- If `mwPickRow` returns `some st'`, then some row `i ∈ rowOrder` succeeded in `mwTryStep`. -/
lemma mwPickRow_eq_some_exists {Row Cont IntVar : Type*} [DecidableEq Row] [DecidableEq Cont]
    {A : Matrix Row (Cont ⊕ IntVar) ℝ} {b : Row → ℝ}
    {st st' : MwState Row Cont IntVar} {j : Cont} {rowOrder : List Row}
    (h : mwPickRow A b st j rowOrder = some st') :
    ∃ i ∈ rowOrder, mwTryStep A b st j i = some st' := by
  induction rowOrder with
  | nil => simp at h
  | cons i is ih =>
    rw [mwPickRow_cons] at h
    cases htry : mwTryStep A b st j i with
    | some st'' => rw [htry] at h; cases h; exact ⟨i, List.mem_cons_self, htry⟩
    | none =>
      rw [htry] at h
      obtain ⟨i', hi', hsome⟩ := ih h
      exact ⟨i', List.mem_cons_of_mem _ hi', hsome⟩

/-- Outer-loop step of the Marchand–Wolsey heuristic for bad variable `j`. -/
noncomputable def mwOuterStep {Row Cont IntVar : Type*} [DecidableEq Row] [DecidableEq Cont]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) (maxAggr : ℕ)
    (rowOrder : List Row) (st : MwState Row Cont IntVar) (j : Cont) :
    MwState Row Cont IntVar :=
  if st.counter < maxAggr ∧ j ∉ st.elimBad then (mwPickRow A b st j rowOrder).getD st else st

/-- Definitional equality for `mwOuterStep`. -/
lemma mwOuterStep_def {Row Cont IntVar : Type*} [DecidableEq Row] [DecidableEq Cont]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) (maxAggr : ℕ)
    (rowOrder : List Row) (st : MwState Row Cont IntVar) (j : Cont) :
    mwOuterStep A b maxAggr rowOrder st j =
      if st.counter < maxAggr ∧ j ∉ st.elimBad then
        (mwPickRow A b st j rowOrder).getD st
      else st := rfl

/-- Case split on `mwOuterStep`. -/
lemma mwOuterStep_cases {Row Cont IntVar : Type*} [DecidableEq Row] [DecidableEq Cont]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) (maxAggr : ℕ)
    (rowOrder : List Row) (st : MwState Row Cont IntVar) (j : Cont) :
    mwOuterStep A b maxAggr rowOrder st j = st ∨
      (st.counter < maxAggr ∧ j ∉ st.elimBad ∧
        ∃ i ∈ rowOrder, mwTryStep A b st j i = some (mwOuterStep A b maxAggr rowOrder st j)) := by
  rw [mwOuterStep_def]
  split_ifs with h
  · cases hpick : mwPickRow A b st j rowOrder with
    | none => left; simp
    | some st' =>
      right
      obtain ⟨i, hi, htry⟩ := mwPickRow_eq_some_exists hpick
      exact ⟨h.1, h.2, i, hi, by simp [htry]⟩
  · left; rfl

/-- Full Marchand–Wolsey greedy stepwise aggregation algorithm starting from `i₀`, iterating over
ordered bad variables `badOrder` and candidate rows `rowOrder` up to `maxAggr` rounds. -/
noncomputable def runMw {Row Cont IntVar : Type*} [DecidableEq Row] [DecidableEq Cont]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) (i₀ : Row) (maxAggr : ℕ)
    (badOrder : List Cont) (rowOrder : List Row) : MwState Row Cont IntVar :=
  badOrder.foldl (mwOuterStep A b maxAggr rowOrder) (mwInit A b i₀)

/-- Definitional equality for `runMw`. -/
lemma runMw_def {Row Cont IntVar : Type*} [DecidableEq Row] [DecidableEq Cont]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) (i₀ : Row) (maxAggr : ℕ)
    (badOrder : List Cont) (rowOrder : List Row) :
    runMw A b i₀ maxAggr badOrder rowOrder =
      badOrder.foldl (mwOuterStep A b maxAggr rowOrder) (mwInit A b i₀) := rfl

@[simp, grind =] lemma runMw_nil {Row Cont IntVar : Type*} [DecidableEq Row] [DecidableEq Cont]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) (i₀ : Row) (maxAggr : ℕ)
    (rowOrder : List Row) :
    runMw A b i₀ maxAggr [] rowOrder = mwInit A b i₀ := rfl

/-- Structural invariant maintained throughout the Marchand–Wolsey aggregation procedure. -/
structure MwInvariant {Row Cont IntVar : Type*} [Fintype Row]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) (i₀ : Row) (maxAggr : ℕ)
    (st : MwState Row Cont IntVar) : Prop where
  /-- Current coefficient vector equals `surrogateRow A st.lam`. -/
  alpha_eq : st.alpha = LinearProgramming.surrogateRow A st.lam
  /-- Current right-hand side equals `surrogateRhs b st.lam`. -/
  beta_eq : st.beta = LinearProgramming.surrogateRhs b st.lam
  /-- Every eliminated bad variable remains zero in `st.alpha`. -/
  elimBad_zero : ∀ j' ∈ st.elimBad, st.alpha (.inl j') = 0
  /-- Multipliers are supported inside `st.usedRows`. -/
  lam_support : ∀ i ∉ st.usedRows, st.lam i = 0
  /-- The starting row `i₀` always lies in `st.usedRows`. -/
  start_mem : i₀ ∈ st.usedRows
  /-- The starting row multiplier always remains `1`. -/
  lam_start : st.lam i₀ = 1
  /-- Exactly `st.counter + 1` rows are used. -/
  usedRows_card : st.usedRows.card = st.counter + 1
  /-- Exactly `st.counter` bad variables have been eliminated. -/
  elimBad_card : st.elimBad.card = st.counter
  /-- The aggregation counter never exceeds `maxAggr`. -/
  counter_le : st.counter ≤ maxAggr

/-- The initial state `mwInit A b i₀` satisfies `MwInvariant`. -/
theorem mwInit_invariant {Row Cont IntVar : Type*} [Fintype Row] [DecidableEq Row]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) (i₀ : Row) (maxAggr : ℕ) :
    MwInvariant A b i₀ maxAggr (mwInit A b i₀) where
  alpha_eq := by
    ext k; rw [mwInit_alpha, mwInit_lam, LinearProgramming.surrogateRow_single, mul_one]
  beta_eq := by simp [LinearProgramming.surrogateRhs_apply, Pi.single_apply]
  elimBad_zero := fun _ hj' ↦ absurd hj' (Finset.notMem_empty _)
  lam_support := fun i hi ↦ by
    simp only [mwInit_usedRows, Finset.mem_singleton] at hi
    simp [Pi.single_eq_of_ne hi]
  start_mem := by simp
  lam_start := by simp
  usedRows_card := by simp
  elimBad_card := by simp
  counter_le := Nat.zero_le _

/-- `mwTryStep` preserves `MwInvariant` whenever `st.counter < maxAggr` and `j ∉ st.elimBad`. -/
theorem mwTryStep_invariant {Row Cont IntVar : Type*}
    [Fintype Row] [DecidableEq Row] [DecidableEq Cont]
    {A : Matrix Row (Cont ⊕ IntVar) ℝ} {b : Row → ℝ} {i₀ : Row} {maxAggr : ℕ}
    {st st' : MwState Row Cont IntVar} {j : Cont} {i : Row}
    (hinv : MwInvariant A b i₀ maxAggr st)
    (hcnt : st.counter < maxAggr) (hj : j ∉ st.elimBad)
    (htry : mwTryStep A b st j i = some st') :
    MwInvariant A b i₀ maxAggr st' := by
  obtain ⟨hi_not, hA, hno_reintro, rfl⟩ := mwTryStep_eq_some_iff.mp htry
  set lamI := -(st.alpha (.inl j)) / A i (.inl j)
  have hst_i : st.lam i = 0 := hinv.lam_support i hi_not
  have hlam_upd : Function.update st.lam i lamI = st.lam + Pi.single i lamI := by
    ext r
    by_cases hr : r = i
    · subst hr; simp [Function.update_self, hst_i]
    · simp [Function.update_of_ne hr, Pi.single_eq_of_ne hr]
  have hineq : i ≠ i₀ := fun h ↦ hi_not (h ▸ hinv.start_mem)
  refine
    { alpha_eq := ?_, beta_eq := ?_, elimBad_zero := ?_, lam_support := ?_,
      start_mem := Finset.mem_insert_of_mem hinv.start_mem,
      lam_start := by simp [Function.update_of_ne hineq.symm, hinv.lam_start],
      usedRows_card := by rw [Finset.card_insert_of_notMem hi_not, hinv.usedRows_card],
      elimBad_card := by rw [Finset.card_insert_of_notMem hj, hinv.elimBad_card],
      counter_le := Nat.succ_le_of_lt hcnt }
  · rw [hlam_upd, LinearProgramming.surrogateRow_add, ← hinv.alpha_eq]
    ext k
    dsimp only
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      LinearProgramming.surrogateRow_single, mul_comm]
  · rw [hlam_upd, LinearProgramming.surrogateRhs_add_right, ← hinv.beta_eq]
    simp [LinearProgramming.surrogateRhs_apply, Pi.single_apply]
  · intro j' hj'
    rcases Finset.mem_insert.mp hj' with rfl | hj'_old
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lamI]
      field_simp [hA]
      ring
    · exact hno_reintro j' hj'_old
  · intro r hr
    rw [Finset.mem_insert, not_or] at hr
    simp [Function.update_of_ne hr.1, hinv.lam_support r hr.2]

/-- Single outer-loop step `mwOuterStep` preserves `MwInvariant`. -/
theorem mwStep_invariant {Row Cont IntVar : Type*}
    [Fintype Row] [DecidableEq Row] [DecidableEq Cont]
    {A : Matrix Row (Cont ⊕ IntVar) ℝ} {b : Row → ℝ} {i₀ : Row} {maxAggr : ℕ}
    {rowOrder : List Row} {st : MwState Row Cont IntVar} {j : Cont}
    (hinv : MwInvariant A b i₀ maxAggr st) :
    MwInvariant A b i₀ maxAggr (mwOuterStep A b maxAggr rowOrder st j) := by
  rcases mwOuterStep_cases A b maxAggr rowOrder st j with heq | ⟨hcnt, hj, i, _, htry⟩
  · simpa only [heq] using hinv
  · exact mwTryStep_invariant hinv hcnt hj htry

/-- Full execution `runMw` satisfies `MwInvariant`. -/
theorem runMw_invariant {Row Cont IntVar : Type*}
    [Fintype Row] [DecidableEq Row] [DecidableEq Cont]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) (i₀ : Row) (maxAggr : ℕ)
    (badOrder : List Cont) (rowOrder : List Row) :
    MwInvariant A b i₀ maxAggr (runMw A b i₀ maxAggr badOrder rowOrder) := by
  have hfold : ∀ (bs : List Cont) (st : MwState Row Cont IntVar),
      MwInvariant A b i₀ maxAggr st →
      MwInvariant A b i₀ maxAggr (bs.foldl (mwOuterStep A b maxAggr rowOrder) st) := by
    intro bs
    induction bs with
    | nil => intro st h; exact h
    | cons j js ih => intro st h; exact ih _ (mwStep_invariant h)
  exact hfold badOrder (mwInit A b i₀) (mwInit_invariant A b i₀ maxAggr)

/-- Monotone stepwise-selection and non-backtracking property of `mwOuterStep`: `usedRows` grows
monotonically by at most one row without modifying `lam` on previously used rows, and `elimBad`
grows monotonically without reintroducing any previously eliminated bad variable. -/
theorem mwOuterStep_monotone {Row Cont IntVar : Type*}
    [Fintype Row] [DecidableEq Row] [DecidableEq Cont]
    {A : Matrix Row (Cont ⊕ IntVar) ℝ} {b : Row → ℝ} {i₀ : Row} {maxAggr : ℕ}
    {rowOrder : List Row} {st : MwState Row Cont IntVar} (j : Cont)
    (hinv : MwInvariant A b i₀ maxAggr st) :
    let st' := mwOuterStep A b maxAggr rowOrder st j
    st.usedRows ⊆ st'.usedRows ∧
      st'.usedRows.card ≤ st.usedRows.card + 1 ∧
      (∀ r ∈ st.usedRows, st'.lam r = st.lam r) ∧
      st.elimBad ⊆ st'.elimBad ∧
      st.counter ≤ st'.counter ∧ st'.counter ≤ st.counter + 1 ∧
      (∀ j' ∈ st.elimBad, j' ∈ st'.elimBad ∧ st'.alpha (.inl j') = 0) := by
  dsimp only
  have hinv' := mwStep_invariant (rowOrder := rowOrder) (j := j) hinv
  rcases mwOuterStep_cases A b maxAggr rowOrder st j with heq | ⟨_, _, i, _, htry⟩
  · rw [heq]
    exact ⟨Finset.Subset.rfl, Nat.le_succ _, fun _ _ ↦ rfl, Finset.Subset.rfl, le_rfl,
      Nat.le_succ _, fun j' hj' ↦ ⟨hj', hinv.elimBad_zero j' hj'⟩⟩
  · obtain ⟨hi_not, _, _, hst'⟩ := mwTryStep_eq_some_iff.mp htry
    have hsub_rows : st.usedRows ⊆ (mwOuterStep A b maxAggr rowOrder st j).usedRows := by
      rw [hst']; exact Finset.subset_insert i st.usedRows
    have hcard_rows :
        (mwOuterStep A b maxAggr rowOrder st j).usedRows.card ≤ st.usedRows.card + 1 := by
      rw [hst', Finset.card_insert_of_notMem hi_not]
    have hlam_lock : ∀ r ∈ st.usedRows, (mwOuterStep A b maxAggr rowOrder st j).lam r = st.lam r :=
      fun r hr ↦ by
        have hne : r ≠ i := fun h ↦ hi_not (h ▸ hr)
        rw [hst']; simp [Function.update_of_ne hne]
    have hsub_elim : st.elimBad ⊆ (mwOuterStep A b maxAggr rowOrder st j).elimBad := by
      rw [hst']; exact Finset.subset_insert j st.elimBad
    have hcnt_le :
        st.counter ≤ (mwOuterStep A b maxAggr rowOrder st j).counter ∧
        (mwOuterStep A b maxAggr rowOrder st j).counter ≤ st.counter + 1 := by
      rw [hst']; dsimp only; omega
    exact ⟨hsub_rows, hcard_rows, hlam_lock, hsub_elim, hcnt_le.1, hcnt_le.2,
      fun j' hj' ↦ ⟨hsub_elim hj', hinv'.elimBad_zero j' (hsub_elim hj')⟩⟩

private lemma foldl_mwOuterStep_monotone {Row Cont IntVar : Type*}
    [Fintype Row] [DecidableEq Row] [DecidableEq Cont]
    {A : Matrix Row (Cont ⊕ IntVar) ℝ} {b : Row → ℝ} {i₀ : Row} {maxAggr : ℕ}
    {rowOrder : List Row} (bs : List Cont) :
    ∀ st : MwState Row Cont IntVar, MwInvariant A b i₀ maxAggr st →
      let st' := bs.foldl (mwOuterStep A b maxAggr rowOrder) st
      st.usedRows ⊆ st'.usedRows ∧
        (∀ r ∈ st.usedRows, st'.lam r = st.lam r) ∧
        st.elimBad ⊆ st'.elimBad ∧
        st.counter ≤ st'.counter ∧
        (∀ j' ∈ st.elimBad, j' ∈ st'.elimBad ∧ st'.alpha (.inl j') = 0) ∧
        (∀ j' ∈ st'.elimBad, j' ∈ st.elimBad ∨ j' ∈ bs) := by
  induction bs with
  | nil =>
    intro st hinv
    exact ⟨Finset.Subset.rfl, fun _ _ ↦ rfl, Finset.Subset.rfl, le_rfl,
      fun j' hj' ↦ ⟨hj', hinv.elimBad_zero j' hj'⟩, fun _ hj' ↦ Or.inl hj'⟩
  | cons j js ih =>
    intro st hinv
    set st1 := mwOuterStep A b maxAggr rowOrder st j
    have hstep := mwOuterStep_monotone (rowOrder := rowOrder) j hinv
    have hinv1 := mwStep_invariant (rowOrder := rowOrder) (j := j) hinv
    have htail := ih st1 hinv1
    have hstep_mem : ∀ j' ∈ st1.elimBad, j' ∈ st.elimBad ∨ j' = j := by
      rcases mwOuterStep_cases A b maxAggr rowOrder st j with heq | ⟨_, _, _, _, htry⟩
      · intro j' hj'; left; rwa [← heq]
      · obtain ⟨_, _, _, hst1⟩ := mwTryStep_eq_some_iff.mp htry
        intro j' hj'
        have h1 : st1 = _ := hst1
        rw [h1] at hj'
        exact (Finset.mem_insert.mp hj').symm
    refine ⟨hstep.1.trans htail.1, fun r hr ↦ (htail.2.1 r (hstep.1 hr)).trans (hstep.2.2.1 r hr),
      hstep.2.2.2.1.trans htail.2.2.1, hstep.2.2.2.2.1.trans htail.2.2.2.1,
      fun j' hj' ↦ htail.2.2.2.2.1 j' (hstep.2.2.2.1 hj'), fun j' hj' ↦ ?_⟩
    rcases htail.2.2.2.2.2 j' hj' with hj1 | hj_js
    · rcases hstep_mem j' hj1 with hj_st | rfl
      · exact Or.inl hj_st
      · exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ hj_js)

/-- Global monotone stepwise-selection property across `runMw`: `i₀ ∈ usedRows`, `lam i₀ = 1`,
every variable in `elimBad` comes from `badOrder` and stays zero in `alpha`, and every prefix
execution embeds monotonically into the full run without changing multipliers on already-used
rows. -/
theorem runMw_monotone {Row Cont IntVar : Type*}
    [Finite Row] [DecidableEq Row] [DecidableEq Cont]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) (i₀ : Row) (maxAggr : ℕ)
    (bs₁ bs₂ : List Cont) (rowOrder : List Row) :
    let st₁ := runMw A b i₀ maxAggr bs₁ rowOrder
    let st₂ := runMw A b i₀ maxAggr (bs₁ ++ bs₂) rowOrder
    st₁.usedRows ⊆ st₂.usedRows ∧
      (∀ r ∈ st₁.usedRows, st₂.lam r = st₁.lam r) ∧
      st₁.elimBad ⊆ st₂.elimBad ∧
      st₁.counter ≤ st₂.counter ∧
      (∀ j' ∈ st₁.elimBad, j' ∈ st₂.elimBad ∧ st₂.alpha (.inl j') = 0) ∧
      (∀ j' ∈ st₁.elimBad, j' ∈ bs₁) := by
  have := Fintype.ofFinite Row
  have hpref := foldl_mwOuterStep_monotone (A := A) (b := b) (i₀ := i₀) (maxAggr := maxAggr)
    (rowOrder := rowOrder) bs₁ (mwInit A b i₀) (mwInit_invariant A b i₀ maxAggr)
  have hinv₁ := runMw_invariant A b i₀ maxAggr bs₁ rowOrder
  have hsuff := foldl_mwOuterStep_monotone (A := A) (b := b) (i₀ := i₀) (maxAggr := maxAggr)
    (rowOrder := rowOrder) bs₂ (runMw A b i₀ maxAggr bs₁ rowOrder) hinv₁
  have happ :
      runMw A b i₀ maxAggr (bs₁ ++ bs₂) rowOrder =
        bs₂.foldl (mwOuterStep A b maxAggr rowOrder) (runMw A b i₀ maxAggr bs₁ rowOrder) := by
    simp only [runMw_def, List.foldl_append]
  rw [happ]
  refine ⟨hsuff.1, hsuff.2.1, hsuff.2.2.1, hsuff.2.2.2.1, hsuff.2.2.2.2.1, fun j' hj' ↦ ?_⟩
  rcases hpref.2.2.2.2.2 j' hj' with h_empty | h_mem
  · exact absurd h_empty (Finset.notMem_empty _)
  · exact h_mem

end MwAlgorithm

/-! ### Section 5: Illustrative Limitation Example -/

section Example1

/-- Constraint matrix of the three-row four-variable MILP example:
row 0: `1/3 x₁ + x₂ - 2/3 x₃ ≤ 1`,
row 1: `2/3 x₁ - 1/3 x₂ - 4/3 x₃ + x₄ ≤ 1`,
row 2: `-1/3 x₂ + x₃ ≤ 1`. -/
noncomputable def ex1A : Matrix (Fin 3) (Fin 4 ⊕ Fin 0) ℝ :=
  Matrix.of fun i k ↦
    match k with
    | .inl j =>
      ((match i with
      | 0 => ![1 / 3, 1, -(2 / 3), 0]
      | 1 => ![2 / 3, -(1 / 3), -(4 / 3), 1]
      | 2 => ![0, -(1 / 3), 1, 0]) : Fin 4 → ℝ) j
    | .inr z => Fin.elim0 z

@[simp] private lemma ex1A_inl_row0 (j : Fin 4) :
    ex1A 0 (.inl j) = (![1 / 3, 1, -(2 / 3), 0] : Fin 4 → ℝ) j := rfl

@[simp] private lemma ex1A_inl_row1 (j : Fin 4) :
    ex1A 1 (.inl j) = (![2 / 3, -(1 / 3), -(4 / 3), 1] : Fin 4 → ℝ) j := rfl

@[simp] private lemma ex1A_inl_row2 (j : Fin 4) :
    ex1A 2 (.inl j) = (![0, -(1 / 3), 1, 0] : Fin 4 → ℝ) j := rfl

/-- Right-hand side vector `b = (1, 1, 1)` of the three-row four-variable MILP example. -/
def ex1b : Fin 3 → ℝ := ![1, 1, 1]

/-- Exact sparse aggregation multiplier `λ = (1, 1, 2)` eliminating both bad variables `x₂, x₃`. -/
def ex1Sol : Fin 3 → ℝ := ![1, 1, 2]

/-- The set `{1, 2}` of bad continuous variables (`x₂, x₃`) in the example. -/
def ex1BadVars : Finset (Fin 4) := {1, 2}

/-- Explicit variable upper bounds `u = (0, 2, 1, 0)` witnessing `badVars = {1, 2}` at
`ex1XTilde = 0`. -/
def ex1U : Fin 4 ⊕ Fin 0 → ℝ := Sum.elim ![0, 2, 1, 0] Fin.elim0

/-- Feasible LP point `x̃ = 0` at which `x₁, x₄` are at their upper bounds and `x₂, x₃` are bad. -/
def ex1XTilde : Fin 4 ⊕ Fin 0 → ℝ := 0

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-- The multiplier vector `ex1Sol = (1, 1, 2)` is an aggregation factor for every starting row
`i₀ : Fin 3`, yields the projected surrogate inequality `x₁ + x₄ ≤ 4` eliminating `x₂` and `x₃`,
and holds on every point of `milpNonnegRegion ex1A ex1b`. -/
theorem ex1_sol_aggrFactor (i₀ : Fin 3) :
    LinearProgramming.IsAggrFactor i₀ ex1Sol ∧
      LinearProgramming.surrogateRow ex1A ex1Sol = Sum.elim ![1, 0, 0, 1] Fin.elim0 ∧
      LinearProgramming.surrogateRhs ex1b ex1Sol = 4 ∧
      ∀ x ∈ milpNonnegRegion ex1A ex1b, x (.inl 0) + x (.inl 3) ≤ 4 := by
  have hnonneg : ∀ i : Fin 3, 0 ≤ ex1Sol i := fun i ↦ by fin_cases i <;> norm_num [ex1Sol]
  have hone : 1 ≤ ex1Sol i₀ := by fin_cases i₀ <;> norm_num [ex1Sol]
  have hrow : LinearProgramming.surrogateRow ex1A ex1Sol = Sum.elim ![1, 0, 0, 1] Fin.elim0 := by
    ext k
    rcases k with j | z
    · simp only [LinearProgramming.surrogateRow_apply, Fin.sum_univ_three, ex1A_inl_row0,
        ex1A_inl_row1, ex1A_inl_row2, Sum.elim_inl]
      fin_cases j <;> norm_num [ex1Sol]
    · exact Fin.elim0 z
  have hrhs : LinearProgramming.surrogateRhs ex1b ex1Sol = 4 := by
    simp [LinearProgramming.surrogateRhs_apply, Fin.sum_univ_three, ex1b, ex1Sol]; norm_num
  refine ⟨⟨hnonneg, hone⟩, hrow, hrhs, fun x hx ↦ ?_⟩
  have hvalid := surrogate_valid_milpNonneg ex1A ex1b hnonneg hx
  rw [hrow, hrhs, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_zero] at hvalid
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_zero] at hvalid
  linarith

/-- Feasibility of `ex1XTilde` in `milpNonnegRegion ex1A ex1b ∩ boundRegion ex1U (fun _ ↦ ∅) 0 0`.
-/
theorem ex1_xTilde_feasible :
    ex1XTilde ∈ milpNonnegRegion ex1A ex1b ∩ boundRegion ex1U (fun _ ↦ ∅) 0 0 := by
  refine ⟨?_, ?_⟩
  · rw [mem_milpNonnegRegion_iff]
    refine ⟨fun i ↦ ?_, le_rfl, fun z ↦ Fin.elim0 z⟩
    fin_cases i <;> simp [ex1XTilde, ex1b, Matrix.mulVec]
  · rw [mem_boundRegion_iff]
    refine ⟨fun k ↦ ?_, fun j j' hj' ↦ absurd hj' (Finset.notMem_empty _)⟩
    rcases k with j | z
    · fin_cases j <;> simp [ex1XTilde, ex1U]
    · exact Fin.elim0 z

/-- Preprocessing identifies `ex1BadVars = {1, 2}` and orders them as `[1, 2]` (by decreasing
bound distances `2` and `1`). -/
theorem ex1_badVars_eq :
    badVars ex1U (fun _ ↦ ∅) 0 0 ex1XTilde = ex1BadVars ∧
      prepBadVars ex1U (fun _ ↦ ∅) 0 0 ex1XTilde = [1, 2] := by
  have hbd : ∀ j : Fin 4,
      boundDist ex1U (fun _ ↦ ∅) 0 0 ex1XTilde j = (![0, 2, 1, 0] : Fin 4 → ℝ) j := by
    intro j
    rw [boundDist_eq_of_not_nonempty _ _ _ _ _ (by simp)]
    fin_cases j <;> simp [ex1U, ex1XTilde]
  have hset : badVars ex1U (fun _ ↦ ∅) 0 0 ex1XTilde = ex1BadVars := by
    ext j; rw [mem_badVars_iff, hbd j]; fin_cases j <;> simp [ex1BadVars]
  refine ⟨hset, ?_⟩
  have hnodup := prepBadVars_nodup ex1U (fun _ ↦ ∅) 0 0 ex1XTilde
  have hlen : (prepBadVars ex1U (fun _ ↦ ∅) 0 0 ex1XTilde).length = 2 := by
    rw [(prepBadVars_perm ex1U (fun _ ↦ ∅) 0 0 ex1XTilde).length_eq, Finset.length_toList, hset]
    decide
  have hpair := prepBadVars_pairwise_ge ex1U (fun _ ↦ ∅) 0 0 ex1XTilde
  rcases h_eq : prepBadVars ex1U (fun _ ↦ ∅) 0 0 ex1XTilde with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp [h_eq] at hlen
  · simp [h_eq] at hlen
  · rw [h_eq] at hnodup hpair
    have ha_mem : a ∈ ex1BadVars :=
      hset ▸ mem_prepBadVars_iff.mp (h_eq ▸ List.mem_cons_self)
    have hb_mem : b ∈ ex1BadVars :=
      hset ▸ mem_prepBadVars_iff.mp (h_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hne : a ≠ b := (List.nodup_cons.mp hnodup).1 ∘ fun h ↦ h ▸ List.mem_cons_self
    have hge : boundDist ex1U (fun _ ↦ ∅) 0 0 ex1XTilde b ≤
        boundDist ex1U (fun _ ↦ ∅) 0 0 ex1XTilde a :=
      (List.pairwise_cons.mp hpair).1 b List.mem_cons_self
    rw [hbd a, hbd b] at hge
    simp only [ex1BadVars, Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
    rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
    · exact absurd rfl hne
    · rfl
    · norm_num at hge
    · exact absurd rfl hne
  · simp [h_eq] at hlen

/-- All three rows of `ex1A` are useful with respect to `ex1BadVars = {1, 2}`. -/
theorem ex1_usefulRows_eq : usefulRows ex1A ex1BadVars = Finset.univ := by
  ext i; rw [mem_usefulRows_iff]; simp only [Finset.mem_univ, iff_true]
  refine ⟨1, by simp [ex1BadVars], ?_⟩; fin_cases i <;> norm_num

/-- Greedy trace of the Marchand–Wolsey heuristic starting from row 0 with bad-variable order
`[1, 2]` and row order `rowOrder ∈ ({[1, 2], [0, 1, 2]} : Set (List (Fin 3)))`:
for any `maxAggr ≥ 1`, `runMw` selects `λ = (1, 3, 0)` giving `7/3 x₁ - 14/3 x₃ + 3 x₄ ≤ 4`, and
trying row 2 on `x₃` is rejected because it reintroduces `x₂` with coefficient `-14/9 ≠ 0`. -/
theorem ex1_mw_trace_row0_row1 {maxAggr : ℕ} (hmax : 1 ≤ maxAggr)
    {rowOrder : List (Fin 3)} (hro : rowOrder = [1, 2] ∨ rowOrder = [0, 1, 2]) :
    let st := runMw ex1A ex1b 0 maxAggr [1, 2] rowOrder
    st.lam = ![1, 3, 0] ∧
      st.alpha = Sum.elim ![7 / 3, 0, -(14 / 3), 3] Fin.elim0 ∧
      st.beta = 4 ∧ st.usedRows = {0, 1} ∧ st.elimBad = {1} ∧ st.counter = 1 ∧
      (∀ x ∈ milpNonnegRegion ex1A ex1b,
        (7 / 3 : ℝ) * x (.inl 0) - (14 / 3 : ℝ) * x (.inl 2) + 3 * x (.inl 3) ≤ 4) ∧
      mwTryStep ex1A ex1b st 2 2 = none ∧
      (st.alpha + (-(st.alpha (.inl 2)) / ex1A 2 (.inl 2)) • ex1A 2) (.inl 1) = -(14 / 9) := by
  let st₁ : MwState (Fin 3) (Fin 4) (Fin 0) :=
    { lam := ![1, 3, 0], alpha := Sum.elim ![7 / 3, 0, -(14 / 3), 3] Fin.elim0,
      beta := 4, usedRows := {0, 1}, elimBad := {1}, counter := 1 }
  have htry1 : mwTryStep ex1A ex1b (mwInit ex1A ex1b 0) 1 1 = some st₁ := by
    rw [mwTryStep_eq_some_iff]
    refine ⟨by decide, by norm_num, fun j' hj' ↦ absurd hj' (Finset.notMem_empty _), ?_⟩
    rw [MwState.ext_iff]
    refine ⟨?_, ?_, ?_, by decide, by decide, rfl⟩
    · ext k; fin_cases k <;> simp [st₁]
    · ext k; rcases k with j | z
      · fin_cases j <;>
          (simp only [st₁, mwInit_alpha, ex1A_inl_row0, ex1A_inl_row1, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Matrix.cons_val_zero,
            Matrix.cons_val_one]; norm_num)
      · exact Fin.elim0 z
    · simp only [mwInit_beta, mwInit_alpha, ex1A_inl_row0, ex1A_inl_row1, ex1b]; norm_num [st₁]
  have htry2 : mwTryStep ex1A ex1b st₁ 2 2 = none := by
    rw [mwTryStep_eq_none_iff]; right; right; refine ⟨1, by simp [st₁], ?_⟩; norm_num [st₁]
  have hpick1 : mwPickRow ex1A ex1b (mwInit ex1A ex1b 0) 1 rowOrder = some st₁ := by
    rcases hro with rfl | rfl
    · rw [mwPickRow_cons, htry1]
    · have htry0 : mwTryStep ex1A ex1b (mwInit ex1A ex1b 0) 1 0 = none := by
        rw [mwTryStep_eq_none_iff]; left; simp
      rw [mwPickRow_cons, htry0, mwPickRow_cons, htry1]
  have hstep1 : mwOuterStep ex1A ex1b maxAggr rowOrder (mwInit ex1A ex1b 0) 1 = st₁ := by
    have hcond :
        (mwInit ex1A ex1b 0).counter < maxAggr ∧ (1 : Fin 4) ∉ (mwInit ex1A ex1b 0).elimBad :=
      ⟨Nat.succ_le_iff.mp hmax, by simp⟩
    rw [mwOuterStep_def, ite_eq_left hcond, hpick1, Option.getD_some]
  have hstep2 : mwOuterStep ex1A ex1b maxAggr rowOrder st₁ 2 = st₁ := by
    rw [mwOuterStep_def]
    split_ifs with hcond
    · have hpick2 : mwPickRow ex1A ex1b st₁ 2 rowOrder = none := by
        have h20 : mwTryStep ex1A ex1b st₁ 2 0 = none := by
          rw [mwTryStep_eq_none_iff]; left; simp [st₁]
        have h21 : mwTryStep ex1A ex1b st₁ 2 1 = none := by
          rw [mwTryStep_eq_none_iff]; left; simp [st₁]
        rcases hro with rfl | rfl
        · rw [mwPickRow_cons, h21, mwPickRow_cons, htry2, mwPickRow_nil]
        · rw [mwPickRow_cons, h20, mwPickRow_cons, h21, mwPickRow_cons, htry2, mwPickRow_nil]
      rw [hpick2, Option.getD_none]
    · rfl
  have hrun : runMw ex1A ex1b 0 maxAggr [1, 2] rowOrder = st₁ := by
    simp only [runMw_def, List.foldl_cons, List.foldl_nil, hstep1, hstep2]
  rw [hrun]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun x hx ↦ ?_, htry2, by norm_num [st₁]⟩
  have hinv := runMw_invariant ex1A ex1b 0 maxAggr [1, 2] rowOrder
  rw [hrun] at hinv
  have hlam_nn : 0 ≤ st₁.lam := fun i ↦ by fin_cases i <;> norm_num [st₁]
  have hvalid := surrogate_valid_milpNonneg ex1A ex1b hlam_nn hx
  rw [← hinv.alpha_eq, ← hinv.beta_eq, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four,
    Fin.sum_univ_zero] at hvalid
  simp only [st₁, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_zero] at hvalid
  linarith

private lemma ex1_ker_eq {lam : Fin 3 → ℝ}
    (h1 : LinearProgramming.surrogateRow ex1A lam (.inl 1) = 0)
    (h2 : LinearProgramming.surrogateRow ex1A lam (.inl 2) = 0) :
    lam 1 = lam 0 ∧ lam 2 = 2 * lam 0 := by
  simp only [LinearProgramming.surrogateRow_apply, Fin.sum_univ_three, ex1A_inl_row0,
    ex1A_inl_row1, ex1A_inl_row2, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
  constructor <;> linarith

private lemma ex1_step1_ne_ker {i₀ i₁ : Fin 3} (hne : i₁ ≠ i₀)
    {j₁ : Fin 4} (hj₁ : j₁ ∈ ex1BadVars)
    {lam : Fin 3 → ℝ} (hi₀ : lam i₀ = 1)
    (h1 : LinearProgramming.surrogateRow ex1A lam (.inl 1) = 0)
    (h2 : LinearProgramming.surrogateRow ex1A lam (.inl 2) = 0) :
    lam i₁ ≠ -ex1A i₀ (.inl j₁) / ex1A i₁ (.inl j₁) := by
  obtain ⟨hl1, hl2⟩ := ex1_ker_eq h1 h2
  simp only [ex1BadVars, Finset.mem_insert, Finset.mem_singleton] at hj₁
  rcases fin3_cases i₀ with rfl | rfl | rfl <;>
    rcases fin3_cases i₁ with rfl | rfl | rfl <;>
    rcases hj₁ with rfl | rfl <;>
    first
    | exact absurd rfl hne
    | (norm_num; linarith)

/-- On `ex1A`, `runMw` can never execute more than one aggregation round (`counter ≤ 1`) for any
starting row `i₀`, any list of bad variables `badOrder ⊆ {1, 2}`, any `rowOrder`, and any round
budget `maxAggr`. -/
theorem ex1_mw_counter_le_one (i₀ : Fin 3) (maxAggr : ℕ)
    {badOrder : List (Fin 4)} (hbad : ∀ j ∈ badOrder, j ∈ ex1BadVars)
    (rowOrder : List (Fin 3)) :
    (runMw ex1A ex1b i₀ maxAggr badOrder rowOrder).counter ≤ 1 := by
  let P (st : MwState (Fin 3) (Fin 4) (Fin 0)) : Prop :=
    MwInvariant ex1A ex1b i₀ maxAggr st ∧ st.elimBad ⊆ ex1BadVars ∧
      (st.counter = 0 ∨
        ∃ i₁ : Fin 3, ∃ j₁ : Fin 4, i₁ ≠ i₀ ∧ j₁ ∈ ex1BadVars ∧
          st.usedRows = {i₀, i₁} ∧ st.lam i₁ = -ex1A i₀ (.inl j₁) / ex1A i₁ (.inl j₁))
  have hstep : ∀ (st : MwState (Fin 3) (Fin 4) (Fin 0)) (j : Fin 4),
      P st → j ∈ ex1BadVars → P (mwOuterStep ex1A ex1b maxAggr rowOrder st j) := by
    rintro st j ⟨hinv, hsub, hstate⟩ hj
    have hinv' := mwStep_invariant (rowOrder := rowOrder) (j := j) hinv
    rcases mwOuterStep_cases ex1A ex1b maxAggr rowOrder st j with heq | ⟨_, hj_not, i, _, htry⟩
    · rw [heq]; exact ⟨hinv, hsub, hstate⟩
    · obtain ⟨hi_not, _, _, hst'⟩ := mwTryStep_eq_some_iff.mp htry
      have hsub' : (mwOuterStep ex1A ex1b maxAggr rowOrder st j).elimBad ⊆ ex1BadVars := by
        rw [hst']; exact Finset.insert_subset hj hsub
      rcases hstate with hc0 | ⟨i₁, j₁, hi₁, hj₁, hused₁, hlam₁⟩
      · have hused0 : st.usedRows = {i₀} :=
          Finset.card_eq_one.mp (by rw [hinv.usedRows_card, hc0]) |>.elim fun x hx ↦ by
            have hmem : i₀ ∈ ({x} : Finset (Fin 3)) := hx ▸ hinv.start_mem
            rw [Finset.mem_singleton] at hmem; rw [hx, hmem]
        have heq_init : st.alpha = ex1A i₀ := by
          rw [hinv.alpha_eq]; ext k; rw [LinearProgramming.surrogateRow_apply]
          have hsum : ∑ r : Fin 3, ex1A r k * st.lam r = ex1A i₀ k * st.lam i₀ := by
            refine Finset.sum_eq_single i₀ (fun r _ hr ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
            have hr_not : r ∉ st.usedRows := by simp [hused0, hr]
            rw [hinv.lam_support r hr_not, mul_zero]
          rw [hsum, hinv.lam_start, mul_one]
        have hi_ne : i ≠ i₀ := fun h ↦ hi_not (h ▸ hinv.start_mem)
        refine ⟨hinv', hsub', Or.inr ⟨i, j, hi_ne, hj, ?_, ?_⟩⟩
        · rw [hst', hused0, Finset.pair_comm]
        · rw [hst']; simp [Function.update_self, heq_init]
      · exfalso
        have hcard2 : st.usedRows.card = 2 := by rw [hused₁, Finset.card_pair hi₁.symm]
        have hc1 : st.counter = 1 := by have huc := hinv.usedRows_card; omega
        have helim1 : st.elimBad.card = 1 := by rw [hinv.elimBad_card, hc1]
        obtain ⟨j', hj'⟩ := Finset.card_pos.mp (by omega : 0 < st.elimBad.card)
        have hj'_bad : j' ∈ ex1BadVars := hsub hj'
        have hzero_j' : (mwOuterStep ex1A ex1b maxAggr rowOrder st j).alpha (.inl j') = 0 :=
          hinv'.elimBad_zero j' (by rw [hst']; exact Finset.mem_insert_of_mem hj')
        have hzero_j : (mwOuterStep ex1A ex1b maxAggr rowOrder st j).alpha (.inl j) = 0 :=
          hinv'.elimBad_zero j (by rw [hst']; exact Finset.mem_insert_self j st.elimBad)
        have hne_jj' : j ≠ j' := fun h ↦ hj_not (h ▸ hj')
        have h1 : LinearProgramming.surrogateRow ex1A
            (mwOuterStep ex1A ex1b maxAggr rowOrder st j).lam (.inl 1) = 0 := by
          rw [← hinv'.alpha_eq]
          simp only [ex1BadVars, Finset.mem_insert, Finset.mem_singleton] at hj hj'_bad
          rcases hj with rfl | rfl <;> rcases hj'_bad with rfl | rfl
          · exact absurd rfl hne_jj'
          · exact hzero_j
          · exact hzero_j'
          · exact absurd rfl hne_jj'
        have h2 : LinearProgramming.surrogateRow ex1A
            (mwOuterStep ex1A ex1b maxAggr rowOrder st j).lam (.inl 2) = 0 := by
          rw [← hinv'.alpha_eq]
          simp only [ex1BadVars, Finset.mem_insert, Finset.mem_singleton] at hj hj'_bad
          rcases hj with rfl | rfl <;> rcases hj'_bad with rfl | rfl
          · exact absurd rfl hne_jj'
          · exact hzero_j'
          · exact hzero_j
          · exact absurd rfl hne_jj'
        have hi_ne_i1 : i ≠ i₁ := fun h ↦ hi_not (h ▸ hused₁ ▸ by simp)
        have hlam_i1 : (mwOuterStep ex1A ex1b maxAggr rowOrder st j).lam i₁ =
            -ex1A i₀ (.inl j₁) / ex1A i₁ (.inl j₁) := by
          rw [hst']; simp [Function.update_of_ne hi_ne_i1.symm, hlam₁]
        exact ex1_step1_ne_ker hi₁ hj₁ hinv'.lam_start h1 h2 hlam_i1
  have hfold : ∀ (bs : List (Fin 4)) (st : MwState (Fin 3) (Fin 4) (Fin 0)),
      P st → (∀ j ∈ bs, j ∈ ex1BadVars) →
      P (bs.foldl (mwOuterStep ex1A ex1b maxAggr rowOrder) st) := by
    intro bs
    induction bs with
    | nil => intro st hp _; exact hp
    | cons j js ih =>
      intro st hp hbs
      exact ih _ (hstep st j hp (hbs j List.mem_cons_self))
        (fun j' hj' ↦ hbs j' (List.mem_cons_of_mem _ hj'))
  have hP0 : P (mwInit ex1A ex1b i₀) :=
    ⟨mwInit_invariant ex1A ex1b i₀ maxAggr, Finset.empty_subset _, Or.inl rfl⟩
  have hP := hfold badOrder (mwInit ex1A ex1b i₀) hP0 hbad
  rcases hP.2.2 with hc0 | ⟨i₁, _, hi₁, _, hused, _⟩
  · have hc0' : (runMw ex1A ex1b i₀ maxAggr badOrder rowOrder).counter = 0 := hc0; omega
  · have hcard : (runMw ex1A ex1b i₀ maxAggr badOrder rowOrder).usedRows.card =
        (runMw ex1A ex1b i₀ maxAggr badOrder rowOrder).counter + 1 := hP.1.usedRows_card
    have hused' : (runMw ex1A ex1b i₀ maxAggr badOrder rowOrder).usedRows = {i₀, i₁} := hused
    rw [hused', Finset.card_pair hi₁.symm] at hcard; omega

/-- **Unconditional failure of the Marchand–Wolsey heuristic on the three-row four-variable MILP
example**: for every starting row `i₀ : Fin 3`, every bad-variable ordering `badOrder` contained in
`{1, 2}`, every row ordering `rowOrder`, and every round limit `maxAggr`, `runMw` fails to
eliminate both bad variables `x₂` and `x₃`. -/
theorem ex1_mw_always_fails (i₀ : Fin 3) (maxAggr : ℕ)
    {badOrder : List (Fin 4)} (hbad : ∀ j ∈ badOrder, j ∈ ex1BadVars)
    (rowOrder : List (Fin 3)) :
    let st := runMw ex1A ex1b i₀ maxAggr badOrder rowOrder
    ¬ (st.alpha (.inl 1) = 0 ∧ st.alpha (.inl 2) = 0) := by
  intro st ⟨h1, h2⟩
  have hinv := runMw_invariant ex1A ex1b i₀ maxAggr badOrder rowOrder
  have hcnt : st.counter ≤ 1 := ex1_mw_counter_le_one i₀ maxAggr hbad rowOrder
  have huc : st.usedRows.card = st.counter + 1 := hinv.usedRows_card
  have hcard : st.usedRows.card ≤ 2 := by omega
  have hnot_univ : st.usedRows ≠ Finset.univ := fun huniv ↦ by
    have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    rw [huniv, h3] at hcard; omega
  obtain ⟨i₂, hi₂⟩ : ∃ i₂ : Fin 3, i₂ ∉ st.usedRows := by
    by_contra hnone; push Not at hnone; exact hnot_univ (Finset.eq_univ_iff_forall.mpr hnone)
  have hlam2 : st.lam i₂ = 0 := hinv.lam_support i₂ hi₂
  have hs1 : LinearProgramming.surrogateRow ex1A st.lam (.inl 1) = 0 := by
    rw [← hinv.alpha_eq]; exact h1
  have hs2 : LinearProgramming.surrogateRow ex1A st.lam (.inl 2) = 0 := by
    rw [← hinv.alpha_eq]; exact h2
  obtain ⟨hl1, hl2⟩ := ex1_ker_eq hs1 hs2
  have hlam_start : st.lam i₀ = 1 := hinv.lam_start
  rcases fin3_cases i₀ with rfl | rfl | rfl <;>
    rcases fin3_cases i₂ with rfl | rfl | rfl <;>
    linarith

end Example1

end Papers.arxiv_2502_01192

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

public import PaperLib.Optimization.IntegerProgramming.ChvatalGomory
public import PaperLib.Optimization.IntegerProgramming.MixedIntegerRounding
public import PaperLib.Optimization.LinearProgramming.SparseAggregation
public import PaperLib.Optimization.IntegerProgramming.SplitCuts.Basic

/-!
# Sparsity-driven Aggregation of Mixed Integer Programs: Core Definitions and Theory

This module formalizes the mathematical foundations of Sections 1–4 of Liding Xu, Gioni Mexi, and
Ksenia Bestuzheva, *Sparsity-driven Aggregation of Mixed Integer Programs* (`arXiv:2502.01192`),
under standard Lean axioms:

- **Section 1 (MILPs, surrogate relaxations, and CG-type cuts)**: unrestricted and nonnegative
  mixed-integer linear programming feasible regions `milpUnrestrictedRegion` and `milpNonnegRegion`,
  surrogate relaxation validity (`surrogate_valid_milpUnrestricted`, `surrogate_valid_milpNonneg`),
  Chvátal–Gomory cuts on pure integer regions (`cgCut_valid_pureInt`) and `Matrix.cgClosure`
  bridge (`cgCut_valid_of_mem_cgClosure`), zero-half and mod-$k$ factor subclasses
  (`IsZeroHalfFactor`, `zeroHalfCut_valid`, `IsModKFactor`, `modKCut_valid`), and projected CG
  cuts (`projCgCut_valid_milpNonneg`).
- **Section 2 (c-MIR cuts)**: bridges to `Optimization.mixedKnapsackSet`,
  `Optimization.complKnapsackSet`, `Optimization.mirFun`, and c-MIR / MIR inequality validity
  (`cmir_valid_complKnapsack`, `cmir_valid_mixedKnapsack`, `cmir_valid_mixedKnapsack_floor`,
  `mir_valid_mixedKnapsack`).
- **Section 3 (Bound constraints, bound distance, bound substitution, and two-variable split
  cuts)**: explicit and implied bound constraint regions (`boundRegion`), continuous variable bound
  distances (`boundDist`) with upper/implied bounds, nonnegativity, and attainment
  (`boundDist_le_upper`, `boundDist_le_implied`, `boundDist_nonneg_of_mem_boundRegion`,
  `exists_attains_boundDist`), bad variables (`badVars`), useful rows (`usefulRows`), soundness of
  `Optimization.mixedKnapsackSet` (`boundSubst_sound_nonneg`, `cmir_valid_after_boundSubst`,
  `exists_choice_boundSubstSlack_eq_sum_boundDist`), and two-variable split-cut justification
  (`twoVarSplit_valid`, `twoVarSplit_cuts_zero_slack_at_zero_iff`,
  `twoVarSplit_cutInterval_strictAntiOn`).
- **Section 4 (Cosparsity, regularized cosparsity, and lasso LP formulation)**: aggregation
  submatrix (`aggrSubmatrix`), bound-distance weights (`boundWeights`), row slack penalties
  (`slackPenalties`), cosparsity and lasso problems (`cosparsityProb`, `regCosparsityProb`,
  `lassoProb`), lifted formulations (`lifted_regCosparsity_eq`, `lifted_lasso_eq`), global LP
  attainment (`lasso_attainment_of_feasible`), the surrogate slack penalty identity
  (`lasso_penalty_eq_surrogate_slack`), and equality-row splitting reductions
  (`lasso_eqRow_split_le`, `lasso_eqRow_split_lt`).

## Main declarations

- `milpUnrestrictedRegion`, `milpNonnegRegion`, `surrogate_valid_milpUnrestricted`,
  `surrogate_valid_milpNonneg`, `cgCut_valid_pureInt`, `IsZeroHalfFactor`, `zeroHalfCut_valid`,
  `IsModKFactor`, `modKCut_valid`, `projCgCut_valid_milpNonneg`.
- `mirFun_eq_paper`, `mixedKnapsack_subset_complKnapsack`, `cmir_valid_complKnapsack`,
  `cmir_valid_mixedKnapsack`, `cmir_valid_mixedKnapsack_floor`, `mir_valid_mixedKnapsack`.
- `boundRegion`, `boundDist`, `boundDist_le_upper`, `boundDist_le_implied`,
  `boundDist_nonneg_of_mem_boundRegion`, `exists_attains_boundDist`, `badVars`, `usefulRows`,
  `boundSubstVal`, `boundSubstSlack`, `boundSubstCoeff`, `boundSubstRhs`,
  `boundSubst_sound_nonneg`, `cmir_valid_after_boundSubst`, `twoVarSplit_valid`,
  `twoVarSplit_cuts_zero_slack_at_zero_iff`, `twoVarSplit_cutInterval_strictAntiOn`.
- `aggrSubmatrix`, `boundWeights`, `slackPenalties`, `cosparsityProb`, `regCosparsityProb`,
  `lassoProb`, `lifted_regCosparsity_eq`, `lifted_lasso_eq`, `lasso_attainment_of_feasible`,
  `lasso_penalty_eq_surrogate_slack`, `lasso_eqRow_split_le`, `lasso_eqRow_split_lt`.

## Source correspondence

- `lipics-v2021-sample-article.tex`:
  - Section 1 (`\section{Introduction}`): MILP feasible regions, surrogate relaxations, CG cuts,
    zero-half cuts, mod-$k$ cuts, and projected CG cuts.
  - Section 2 (`\section{Notation and c-MIR cuts}`): mixed knapsack set, complemented relaxation,
    and c-MIR / MIR inequalities.
  - Section 3 (`\section{The Marchand-Wolsey Heuristic}`): bound constraints, bound distance, bad
    variables, useful rows, bound substitution, and two-variable split-cut intuition.
  - Section 4 (`\section{Cardinality Formulation of the Aggregation Problem}`): cosparsity,
    regularized cosparsity, lifted forms, lasso LP approximation, surrogate slack identity, and
    equality-row splitting.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2502_01192

/-! ### Section 1: MILP Feasible Regions, Surrogate Relaxations, and CG-Type Cuts -/

section Section1

/-- The unrestricted mixed-integer linear programming feasible region
$\{x \in \mathbb{R}^{\mathrm{Cont}} \times \mathbb{Z}^{\mathrm{IntVar}} \mid A x \le b\}$. -/
def milpUnrestrictedRegion {Row Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) : Set (Cont ⊕ IntVar → ℝ) :=
  A.halfspacePolyhedron b ∩ mixedIntPoints (Set.range Sum.inr)

/-- Definitional equality for `milpUnrestrictedRegion`. -/
lemma milpUnrestrictedRegion_def {Row Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) :
    milpUnrestrictedRegion A b = A.halfspacePolyhedron b ∩ mixedIntPoints (Set.range Sum.inr) :=
  rfl

/-- Membership characterization for `milpUnrestrictedRegion`. -/
@[simp, grind =]
lemma mem_milpUnrestrictedRegion_iff {Row Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    {A : Matrix Row (Cont ⊕ IntVar) ℝ} {b : Row → ℝ} {x : Cont ⊕ IntVar → ℝ} :
    x ∈ milpUnrestrictedRegion A b ↔
      A *ᵥ x ≤ b ∧ ∀ k : IntVar, ∃ z : ℤ, (z : ℝ) = x (.inr k) := by
  simp only [milpUnrestrictedRegion_def, Set.mem_inter_iff, Matrix.mem_halfspacePolyhedron_iff,
    mem_mixedIntPoints_iff, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- The nonnegative mixed-integer linear programming feasible region
$\{x \in \mathbb{R}_+^{\mathrm{Cont}} \times \mathbb{Z}_+^{\mathrm{IntVar}} \mid A x \le b\}$. -/
def milpNonnegRegion {Row Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) : Set (Cont ⊕ IntVar → ℝ) :=
  PaperLib.Optimization.SplitCuts.mipRegion A b (Set.range Sum.inr)

/-- Definitional equality for `milpNonnegRegion`. -/
lemma milpNonnegRegion_def {Row Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) :
    milpNonnegRegion A b = PaperLib.Optimization.SplitCuts.mipRegion A b (Set.range Sum.inr) :=
  rfl

/-- Membership characterization for `milpNonnegRegion`. -/
@[simp, grind =]
lemma mem_milpNonnegRegion_iff {Row Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    {A : Matrix Row (Cont ⊕ IntVar) ℝ} {b : Row → ℝ} {x : Cont ⊕ IntVar → ℝ} :
    x ∈ milpNonnegRegion A b ↔
      A *ᵥ x ≤ b ∧ 0 ≤ x ∧ ∀ k : IntVar, ∃ z : ℤ, (z : ℝ) = x (.inr k) := by
  simp only [milpNonnegRegion_def, PaperLib.Optimization.SplitCuts.mem_mipRegion_iff,
    Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- Every point of `milpNonnegRegion A b` lies in `milpUnrestrictedRegion A b`. -/
theorem milpNonnegRegion_subset_unrestricted {Row Cont IntVar : Type*}
    [Fintype Cont] [Fintype IntVar] (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) :
    milpNonnegRegion A b ⊆ milpUnrestrictedRegion A b := by
  intro x hx
  rcases mem_milpNonnegRegion_iff.mp hx with ⟨hAx, _, hxZ⟩
  exact mem_milpUnrestrictedRegion_iff.mpr ⟨hAx, hxZ⟩

/-- Surrogate row aggregation yields a valid inequality on `milpUnrestrictedRegion A b` whenever
`0 ≤ lam`. -/
theorem surrogate_valid_milpUnrestricted {Row Cont IntVar : Type*}
    [Fintype Row] [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) {lam : Row → ℝ} (hlam : 0 ≤ lam)
    {x : Cont ⊕ IntVar → ℝ} (hx : x ∈ milpUnrestrictedRegion A b) :
    LinearProgramming.surrogateRow A lam ⬝ᵥ x ≤ LinearProgramming.surrogateRhs b lam :=
  LinearProgramming.surrogateRow_valid hlam (mem_milpUnrestrictedRegion_iff.mp hx).1

/-- Surrogate row aggregation yields a valid inequality on `milpNonnegRegion A b` whenever
`0 ≤ lam`. -/
theorem surrogate_valid_milpNonneg {Row Cont IntVar : Type*}
    [Fintype Row] [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) {lam : Row → ℝ} (hlam : 0 ≤ lam)
    {x : Cont ⊕ IntVar → ℝ} (hx : x ∈ milpNonnegRegion A b) :
    LinearProgramming.surrogateRow A lam ⬝ᵥ x ≤ LinearProgramming.surrogateRhs b lam :=
  surrogate_valid_milpUnrestricted A b hlam (milpNonnegRegion_subset_unrestricted A b hx)

/-- **Chvátal–Gomory (CG) cut validity for pure integer programs with nonnegativity**: for any
nonnegative multiplier vector `lam ≥ 0` and any
`x ∈ PaperLib.Optimization.SplitCuts.pureIntRegion A b`,
the rounded inequality `⌊surrogateRow A lam⌋ ⬝ᵥ x ≤ ⌊surrogateRhs b lam⌋` holds. -/
theorem cgCut_valid_pureInt {Row IntVar : Type*} [Fintype Row] [Fintype IntVar]
    (A : Matrix Row IntVar ℝ) (b : Row → ℝ) {lam : Row → ℝ} (hlam : 0 ≤ lam)
    {x : IntVar → ℝ} (hx : x ∈ PaperLib.Optimization.SplitCuts.pureIntRegion A b) :
    (fun k : IntVar ↦ (⌊LinearProgramming.surrogateRow A lam k⌋ : ℝ)) ⬝ᵥ x ≤
      (⌊LinearProgramming.surrogateRhs b lam⌋ : ℝ) := by
  classical
  rw [PaperLib.Optimization.SplitCuts.mem_pureIntRegion_iff] at hx
  rcases hx with ⟨hAx, hx0, hxZ⟩
  choose z hz using mem_intPoints_iff.mp hxZ
  have hsurr :
      LinearProgramming.surrogateRow A lam ⬝ᵥ x ≤ LinearProgramming.surrogateRhs b lam :=
    LinearProgramming.surrogateRow_valid hlam hAx
  have hle :
      (fun k : IntVar ↦ (⌊LinearProgramming.surrogateRow A lam k⌋ : ℝ)) ⬝ᵥ x ≤
        LinearProgramming.surrogateRow A lam ⬝ᵥ x := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (Int.floor_le _) (hx0 k)
  have hint :
      (fun k : IntVar ↦ (⌊LinearProgramming.surrogateRow A lam k⌋ : ℝ)) ⬝ᵥ x =
        ((∑ k : IntVar, ⌊LinearProgramming.surrogateRow A lam k⌋ * z k : ℤ) : ℝ) := by
    simp only [dotProduct, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [hz k]
  rw [hint]
  exact Int.cast_le.mpr (Int.le_floor.mpr (hint ▸ hle.trans hsurr))

/-- Bridge to `Matrix.cgClosure`: when an integer system `A *ᵥ x ≤ b` and multiplier `lam ≥ 0`
yield an integer surrogate normal `(A_ℝ)ᵀ *ᵥ lam = c`, every point in `A.cgClosure b` satisfies
the rounded CG inequality `⌊surrogateRow (A.map Int.cast) lam⌋ ⬝ᵥ x ≤ ⌊surrogateRhs b_ℝ lam⌋`
even without `0 ≤ x`. -/
theorem cgCut_valid_of_mem_cgClosure {Row IntVar : Type*} [Fintype Row] [Fintype IntVar]
    (A : Matrix Row IntVar ℤ) (b : Row → ℤ) {lam : Row → ℝ} {c : IntVar → ℤ}
    (hlam : 0 ≤ lam) (hAu : (A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ lam = fun j ↦ (c j : ℝ))
    {x : IntVar → ℝ} (hx : x ∈ A.cgClosure b) :
    (fun k : IntVar ↦
        (⌊LinearProgramming.surrogateRow (A.map (Int.cast : ℤ → ℝ)) lam k⌋ : ℝ)) ⬝ᵥ x ≤
      (⌊LinearProgramming.surrogateRhs (fun i ↦ (b i : ℝ)) lam⌋ : ℝ) := by
  have hcut := (Matrix.mem_cgClosure_iff.mp hx).2 lam c hlam hAu
  have hc :
      (fun k : IntVar ↦
        (⌊LinearProgramming.surrogateRow (A.map (Int.cast : ℤ → ℝ)) lam k⌋ : ℝ)) =
        fun k ↦ (c k : ℝ) := by
    ext k
    have hk := congrFun hAu k
    rw [LinearProgramming.surrogateRow_def, hk, Int.floor_intCast]
  rw [hc, LinearProgramming.surrogateRhs_def]
  exact hcut

/-- Zero-half multiplier predicate: every entry of `lam` is either `0` or `1 / 2`. -/
def IsZeroHalfFactor {Row : Type*} (lam : Row → ℝ) : Prop :=
  ∀ i, lam i = 0 ∨ lam i = 1 / 2

/-- Definitional equality for `IsZeroHalfFactor`. -/
lemma isZeroHalfFactor_def {Row : Type*} (lam : Row → ℝ) :
    IsZeroHalfFactor lam = (∀ i, lam i = 0 ∨ lam i = 1 / 2) :=
  rfl

/-- Unfolding equivalence for `IsZeroHalfFactor`. -/
@[simp, grind =]
lemma isZeroHalfFactor_iff {Row : Type*} {lam : Row → ℝ} :
    IsZeroHalfFactor lam ↔ ∀ i, lam i = 0 ∨ lam i = 1 / 2 :=
  Iff.rfl

/-- Every zero-half multiplier vector is coordinatewise nonnegative. -/
lemma IsZeroHalfFactor.nonneg {Row : Type*} {lam : Row → ℝ} (h : IsZeroHalfFactor lam) :
    0 ≤ lam := by
  intro i
  rcases h i with hi | hi <;> simp only [Pi.zero_apply, hi] <;> norm_num

/-- Every entry of a zero-half multiplier vector lies in `[0, 1)`. -/
lemma IsZeroHalfFactor.mem_Ico {Row : Type*} {lam : Row → ℝ} (h : IsZeroHalfFactor lam)
    (i : Row) :
    0 ≤ lam i ∧ lam i < 1 := by
  rcases h i with hi | hi <;> exact ⟨by linarith, by linarith⟩

/-- **Zero-half cut validity**: for any zero-half multiplier `lam`, the rounded CG cut holds on
`PaperLib.Optimization.SplitCuts.pureIntRegion A b`. -/
theorem zeroHalfCut_valid {Row IntVar : Type*} [Fintype Row] [Fintype IntVar]
    (A : Matrix Row IntVar ℝ) (b : Row → ℝ) {lam : Row → ℝ} (hlam : IsZeroHalfFactor lam)
    {x : IntVar → ℝ} (hx : x ∈ PaperLib.Optimization.SplitCuts.pureIntRegion A b) :
    (fun k : IntVar ↦ (⌊LinearProgramming.surrogateRow A lam k⌋ : ℝ)) ⬝ᵥ x ≤
      (⌊LinearProgramming.surrogateRhs b lam⌋ : ℝ) :=
  cgCut_valid_pureInt A b hlam.nonneg hx

/-- Mod-`k` multiplier predicate (`k ≥ 1`): every entry of `lam` lies in
`{0, 1 / k, ..., (k - 1) / k}`. -/
def IsModKFactor {Row : Type*} (k : ℕ) (lam : Row → ℝ) : Prop :=
  1 ≤ k ∧ ∀ i, ∃ t : ℕ, t < k ∧ lam i = (t : ℝ) / (k : ℝ)

/-- Definitional equality for `IsModKFactor`. -/
lemma isModKFactor_def {Row : Type*} (k : ℕ) (lam : Row → ℝ) :
    IsModKFactor k lam = (1 ≤ k ∧ ∀ i, ∃ t : ℕ, t < k ∧ lam i = (t : ℝ) / (k : ℝ)) :=
  rfl

/-- Unfolding equivalence for `IsModKFactor`. -/
@[simp, grind =]
lemma isModKFactor_iff {Row : Type*} {k : ℕ} {lam : Row → ℝ} :
    IsModKFactor k lam ↔ 1 ≤ k ∧ ∀ i, ∃ t : ℕ, t < k ∧ lam i = (t : ℝ) / (k : ℝ) :=
  Iff.rfl

/-- Every `IsModKFactor k lam` enforces `1 ≤ k`. -/
lemma IsModKFactor.one_le {Row : Type*} {k : ℕ} {lam : Row → ℝ} (h : IsModKFactor k lam) :
    1 ≤ k :=
  h.1

/-- Every mod-`k` multiplier vector is coordinatewise nonnegative. -/
lemma IsModKFactor.nonneg {Row : Type*} {k : ℕ} {lam : Row → ℝ} (h : IsModKFactor k lam) :
    0 ≤ lam := by
  intro i
  obtain ⟨t, _, ht⟩ := h.2 i
  rw [ht]
  positivity

/-- Every entry of a mod-`k` multiplier vector lies in `[0, 1)`. -/
lemma IsModKFactor.mem_Ico {Row : Type*} {k : ℕ} {lam : Row → ℝ} (h : IsModKFactor k lam)
    (i : Row) :
    0 ≤ lam i ∧ lam i < 1 := by
  obtain ⟨t, htk, ht⟩ := h.2 i
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h.1
  rw [ht]
  refine ⟨by positivity, (div_lt_one hk_pos).mpr ?_⟩
  exact_mod_cast htk

/-- Every zero-half multiplier vector is a mod-`2` multiplier vector. -/
lemma IsZeroHalfFactor.isModKFactor_two {Row : Type*} {lam : Row → ℝ}
    (h : IsZeroHalfFactor lam) :
    IsModKFactor 2 lam := by
  refine ⟨by decide, fun i ↦ ?_⟩
  rcases h i with hi | hi
  · exact ⟨0, by decide, by simp [hi]⟩
  · exact ⟨1, by decide, by norm_num [hi]⟩

/-- **Mod-`k` cut validity**: for any mod-`k` multiplier `lam` (`k ≥ 1`), the rounded CG cut holds
on `PaperLib.Optimization.SplitCuts.pureIntRegion A b`. -/
theorem modKCut_valid {Row IntVar : Type*} [Fintype Row] [Fintype IntVar]
    (A : Matrix Row IntVar ℝ) (b : Row → ℝ) {k : ℕ} {lam : Row → ℝ} (hlam : IsModKFactor k lam)
    {x : IntVar → ℝ} (hx : x ∈ PaperLib.Optimization.SplitCuts.pureIntRegion A b) :
    (fun k' : IntVar ↦ (⌊LinearProgramming.surrogateRow A lam k'⌋ : ℝ)) ⬝ᵥ x ≤
      (⌊LinearProgramming.surrogateRhs b lam⌋ : ℝ) :=
  cgCut_valid_pureInt A b hlam.nonneg hx

/-- **Projected CG cut validity**: when `lam ≥ 0` projects out every continuous variable
(`∀ j : Cont, surrogateRow A lam (.inl j) = 0`), the rounded pure-integer CG inequality
`∑ k : IntVar, ⌊surrogateRow A lam (.inr k)⌋ * x (.inr k) ≤ ⌊surrogateRhs b lam⌋` holds on
`milpNonnegRegion A b`. -/
theorem projCgCut_valid_milpNonneg {Row Cont IntVar : Type*}
    [Fintype Row] [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) {lam : Row → ℝ} (hlam : 0 ≤ lam)
    (hproj : ∀ j : Cont, LinearProgramming.surrogateRow A lam (.inl j) = 0)
    {x : Cont ⊕ IntVar → ℝ} (hx : x ∈ milpNonnegRegion A b) :
    ∑ k : IntVar, (⌊LinearProgramming.surrogateRow A lam (.inr k)⌋ : ℝ) * x (.inr k) ≤
      (⌊LinearProgramming.surrogateRhs b lam⌋ : ℝ) := by
  classical
  rcases mem_milpNonnegRegion_iff.mp hx with ⟨hAx, hx0, hxZ⟩
  choose z hz using hxZ
  have hsurr :
      LinearProgramming.surrogateRow A lam ⬝ᵥ x ≤ LinearProgramming.surrogateRhs b lam :=
    LinearProgramming.surrogateRow_valid hlam hAx
  have hdot_eq :
      LinearProgramming.surrogateRow A lam ⬝ᵥ x =
        ∑ k : IntVar, LinearProgramming.surrogateRow A lam (.inr k) * x (.inr k) := by
    rw [dotProduct, Fintype.sum_sum_type]
    have hcont : ∑ j : Cont, LinearProgramming.surrogateRow A lam (.inl j) * x (.inl j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hproj j, zero_mul]
    rw [hcont, zero_add]
  have hle :
      ∑ k : IntVar, (⌊LinearProgramming.surrogateRow A lam (.inr k)⌋ : ℝ) * x (.inr k) ≤
        LinearProgramming.surrogateRow A lam ⬝ᵥ x := by
    rw [hdot_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (Int.floor_le _) (hx0 (.inr k))
  have hint :
      ∑ k : IntVar, (⌊LinearProgramming.surrogateRow A lam (.inr k)⌋ : ℝ) * x (.inr k) =
        ((∑ k : IntVar, ⌊LinearProgramming.surrogateRow A lam (.inr k)⌋ * z k : ℤ) : ℝ) := by
    simp only [Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [hz k]
  rw [hint]
  exact Int.cast_le.mpr (Int.le_floor.mpr (hint ▸ hle.trans hsurr))

end Section1

/-! ### Section 2: Complemented Mixed-Integer Rounding (c-MIR) Cuts -/

section Section2

/-- Formula for `Optimization.mirFun` matching the paper's cut-generating function
$G(d) = \lfloor d \rfloor + \frac{(f_d - f)^+}{1 - f}$. -/
theorem mirFun_eq_paper (f d : ℝ) :
    Optimization.mirFun f d = (⌊d⌋ : ℝ) + max (Int.fract d - f) 0 / (1 - f) :=
  Optimization.mirFun_def f d

/-- For `δ > 0` and any partition `(T, U)` of `Finset.univ`, `Optimization.mixedKnapsackSet` is
contained in `Optimization.complKnapsackSet`. -/
theorem mixedKnapsack_subset_complKnapsack {q : Type*} [Fintype q] [DecidableEq q]
    (a u : q → ℝ) (b : ℝ) {δ : ℝ} (hδ : 0 < δ) {T U : Finset q}
    (hTU : Disjoint T U) (hcov : T ∪ U = Finset.univ) :
    Optimization.mixedKnapsackSet a u b ⊆ Optimization.complKnapsackSet a u b δ T U :=
  Optimization.mixedKnapsackSet_subset_complKnapsackSet a u b hδ hTU hcov

/-- Complemented MIR inequality validity on `Optimization.complKnapsackSet`. -/
theorem cmir_valid_complKnapsack {q : Type*} (a : q → ℝ) (u : q → ℤ) (b : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (T U : Finset q) {s : ℝ} {z : q → ℤ}
    (hmem : (s, z) ∈ Optimization.complKnapsackSet a (fun j ↦ (u j : ℝ)) b δ T U)
    (hU : ∀ j ∈ U, z j ≤ u j) :
    let β : ℝ := (b - ∑ j ∈ U, a j * (u j : ℝ)) / δ
    let f : ℝ := Int.fract β
    ∑ j ∈ T, Optimization.mirFun f (a j / δ) * (z j : ℝ) +
        ∑ j ∈ U, Optimization.mirFun f (-a j / δ) * ((u j : ℝ) - (z j : ℝ)) ≤
      (⌊β⌋ : ℝ) + s / (δ * (1 - f)) :=
  Optimization.cmir_valid_complKnapsackSet a u b hδ T U hmem hU

/-- Complemented MIR inequality validity on `Optimization.mixedKnapsackSet` with integer upper
bounds `u : q → ℤ`. -/
theorem cmir_valid_mixedKnapsack {q : Type*} [Fintype q] [DecidableEq q]
    (a : q → ℝ) (u : q → ℤ) (b : ℝ) {δ : ℝ} (hδ : 0 < δ) {T U : Finset q}
    (hTU : Disjoint T U) (hcov : T ∪ U = Finset.univ)
    {s : ℝ} {z : q → ℤ}
    (hmem : (s, z) ∈ Optimization.mixedKnapsackSet a (fun j ↦ (u j : ℝ)) b) :
    let β : ℝ := (b - ∑ j ∈ U, a j * (u j : ℝ)) / δ
    let f : ℝ := Int.fract β
    ∑ j ∈ T, Optimization.mirFun f (a j / δ) * (z j : ℝ) +
        ∑ j ∈ U, Optimization.mirFun f (-a j / δ) * ((u j : ℝ) - (z j : ℝ)) ≤
      (⌊β⌋ : ℝ) + s / (δ * (1 - f)) :=
  Optimization.cmir_valid_mixedKnapsackSet a u b hδ hTU hcov hmem

/-- Rounding real upper bounds `u : q → ℝ` down to `⌊u j⌋` preserves `Optimization.mixedKnapsackSet`
membership because `z : q → ℤ` is integral. -/
theorem mem_mixedKnapsackSet_floor_iff {q : Type*} [Fintype q] {a u : q → ℝ} {b : ℝ}
    {s : ℝ} {z : q → ℤ} :
    (s, z) ∈ Optimization.mixedKnapsackSet a u b ↔
      (s, z) ∈ Optimization.mixedKnapsackSet a (fun j ↦ (⌊u j⌋ : ℝ)) b := by
  simp only [Optimization.mem_mixedKnapsackSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact forall_congr' fun j ↦
    ⟨fun h ↦ Int.cast_le.mpr (Int.le_floor.mpr h), fun h ↦ h.trans (Int.floor_le (u j))⟩

/-- Complemented MIR inequality validity on `Optimization.mixedKnapsackSet` for arbitrary real
upper bounds `u : q → ℝ`, complementing with the floored integer upper bounds `⌊u j⌋`. -/
theorem cmir_valid_mixedKnapsack_floor {q : Type*} [Fintype q] [DecidableEq q]
    (a u : q → ℝ) (b : ℝ) {δ : ℝ} (hδ : 0 < δ) {T U : Finset q}
    (hTU : Disjoint T U) (hcov : T ∪ U = Finset.univ)
    {s : ℝ} {z : q → ℤ} (hmem : (s, z) ∈ Optimization.mixedKnapsackSet a u b) :
    let uInt : q → ℤ := fun j ↦ ⌊u j⌋
    let β : ℝ := (b - ∑ j ∈ U, a j * (uInt j : ℝ)) / δ
    let f : ℝ := Int.fract β
    ∑ j ∈ T, Optimization.mirFun f (a j / δ) * (z j : ℝ) +
        ∑ j ∈ U, Optimization.mirFun f (-a j / δ) * ((uInt j : ℝ) - (z j : ℝ)) ≤
      (⌊β⌋ : ℝ) + s / (δ * (1 - f)) :=
  Optimization.cmir_valid_mixedKnapsackSet a (fun j ↦ ⌊u j⌋) b hδ hTU hcov
    (mem_mixedKnapsackSet_floor_iff.mp hmem)

/-- Uncomplemented MIR inequality validity (`U = ∅`, `δ = 1`) on `Optimization.mixedKnapsackSet`. -/
theorem mir_valid_mixedKnapsack {q : Type*} [Fintype q] (a u : q → ℝ) (b : ℝ)
    {s : ℝ} {z : q → ℤ} (hmem : (s, z) ∈ Optimization.mixedKnapsackSet a u b) :
    ∑ j : q, Optimization.mirFun (Int.fract b) (a j) * (z j : ℝ) ≤
      (⌊b⌋ : ℝ) + s / (1 - Int.fract b) :=
  Optimization.mir_valid_mixedKnapsackSet a u b hmem

end Section2

/-! ### Section 3: Bound Constraints, Bound Distance, Bound Substitution, and Split Cuts -/

section Section3

/-- The bound constraint region $X_1$: variable upper bounds `x k ≤ u k` together with implied
variable upper bounds `x (.inl j) ≤ uImp j j' + dImp j j' * x (.inr j')` for `j' ∈ J j`. -/
def boundRegion {Cont IntVar : Type*} (u : Cont ⊕ IntVar → ℝ)
    (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ) : Set (Cont ⊕ IntVar → ℝ) :=
  {x | (∀ k, x k ≤ u k) ∧
    ∀ j : Cont, ∀ j' ∈ J j, x (.inl j) ≤ uImp j j' + dImp j j' * x (.inr j')}

/-- Definitional equality for `boundRegion`. -/
lemma boundRegion_def {Cont IntVar : Type*} (u : Cont ⊕ IntVar → ℝ)
    (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ) :
    boundRegion u J uImp dImp =
      {x | (∀ k, x k ≤ u k) ∧
        ∀ j : Cont, ∀ j' ∈ J j, x (.inl j) ≤ uImp j j' + dImp j j' * x (.inr j')} :=
  rfl

/-- Membership characterization for `boundRegion`. -/
@[simp, grind =]
lemma mem_boundRegion_iff {Cont IntVar : Type*} {u : Cont ⊕ IntVar → ℝ}
    {J : Cont → Finset IntVar} {uImp dImp : Cont → IntVar → ℝ} {x : Cont ⊕ IntVar → ℝ} :
    x ∈ boundRegion u J uImp dImp ↔
      (∀ k, x k ≤ u k) ∧
        ∀ j : Cont, ∀ j' ∈ J j, x (.inl j) ≤ uImp j j' + dImp j j' * x (.inr j') :=
  Iff.rfl

/-- The bound distance of continuous coordinate `j : Cont` at `xTilde`:
$\min(\{u_j\} \cup \{u_{jj'} + d_{jj'} \tilde{x}_{j'}\}_{j' \in J_j}) - \tilde{x}_j$. -/
noncomputable def boundDist {Cont IntVar : Type*} (u : Cont ⊕ IntVar → ℝ)
    (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (j : Cont) : ℝ :=
  min (u (.inl j))
      (if h : (J j).Nonempty then
        (J j).inf' h (fun j' ↦ uImp j j' + dImp j j' * xTilde (.inr j'))
      else u (.inl j)) -
    xTilde (.inl j)

/-- Definitional equality for `boundDist`. -/
lemma boundDist_def {Cont IntVar : Type*} (u : Cont ⊕ IntVar → ℝ)
    (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (j : Cont) :
    boundDist u J uImp dImp xTilde j =
      min (u (.inl j))
          (if h : (J j).Nonempty then
            (J j).inf' h (fun j' ↦ uImp j j' + dImp j j' * xTilde (.inr j'))
          else u (.inl j)) -
        xTilde (.inl j) :=
  rfl

/-- When `J j` is not nonempty, `boundDist` reduces to `u (.inl j) - xTilde (.inl j)`. -/
@[simp, grind =]
lemma boundDist_eq_of_not_nonempty {Cont IntVar : Type*} (u : Cont ⊕ IntVar → ℝ)
    (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) {j : Cont} (h : ¬ (J j).Nonempty) :
    boundDist u J uImp dImp xTilde j = u (.inl j) - xTilde (.inl j) := by
  simp [boundDist_def, h]

/-- When `J j = ∅`, `boundDist` reduces to `u (.inl j) - xTilde (.inl j)`. -/
lemma boundDist_eq_empty {Cont IntVar : Type*} (u : Cont ⊕ IntVar → ℝ)
    (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) {j : Cont} (h : J j = ∅) :
    boundDist u J uImp dImp xTilde j = u (.inl j) - xTilde (.inl j) :=
  boundDist_eq_of_not_nonempty u J uImp dImp xTilde (by simp [h])

/-- When `(J j).Nonempty`, `boundDist` is the minimum of `u (.inl j)` and the `inf'` of implied
bounds over `J j`, minus `xTilde (.inl j)`. -/
lemma boundDist_eq_of_nonempty {Cont IntVar : Type*} (u : Cont ⊕ IntVar → ℝ)
    (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) {j : Cont} (h : (J j).Nonempty) :
    boundDist u J uImp dImp xTilde j =
      min (u (.inl j)) ((J j).inf' h (fun j' ↦ uImp j j' + dImp j j' * xTilde (.inr j'))) -
        xTilde (.inl j) := by
  simp [boundDist_def, h]

/-- Adding `xTilde (.inl j)` to `boundDist` recovers the minimum bound value at `j`. -/
@[simp, grind =]
lemma boundDist_add_xTilde {Cont IntVar : Type*} (u : Cont ⊕ IntVar → ℝ)
    (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (j : Cont) :
    boundDist u J uImp dImp xTilde j + xTilde (.inl j) =
      min (u (.inl j))
        (if h : (J j).Nonempty then
          (J j).inf' h (fun j' ↦ uImp j j' + dImp j j' * xTilde (.inr j'))
        else u (.inl j)) := by
  rw [boundDist_def, sub_add_cancel]

/-- Upper bound `boundDist u J uImp dImp xTilde j ≤ u (.inl j) - xTilde (.inl j)`. -/
theorem boundDist_le_upper {Cont IntVar : Type*} (u : Cont ⊕ IntVar → ℝ)
    (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (j : Cont) :
    boundDist u J uImp dImp xTilde j ≤ u (.inl j) - xTilde (.inl j) := by
  rw [boundDist_def]
  exact sub_le_sub_right (min_le_left _ _) _

/-- Implied upper bound: for every `j' ∈ J j`,
`boundDist u J uImp dImp xTilde j ≤ (uImp j j' + dImp j j' * xTilde (.inr j')) -
xTilde (.inl j)`. -/
theorem boundDist_le_implied {Cont IntVar : Type*} (u : Cont ⊕ IntVar → ℝ)
    (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) {j : Cont} {j' : IntVar} (hj' : j' ∈ J j) :
    boundDist u J uImp dImp xTilde j ≤
      (uImp j j' + dImp j j' * xTilde (.inr j')) - xTilde (.inl j) := by
  have hne : (J j).Nonempty := ⟨j', hj'⟩
  rw [boundDist_eq_of_nonempty u J uImp dImp xTilde hne]
  exact sub_le_sub_right ((min_le_right _ _).trans (Finset.inf'_le _ hj')) _

/-- Nonnegativity of `boundDist` whenever `xTilde ∈ boundRegion u J uImp dImp`. -/
theorem boundDist_nonneg_of_mem_boundRegion {Cont IntVar : Type*} (u : Cont ⊕ IntVar → ℝ)
    (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    {xTilde : Cont ⊕ IntVar → ℝ} (hx : xTilde ∈ boundRegion u J uImp dImp) (j : Cont) :
    0 ≤ boundDist u J uImp dImp xTilde j := by
  rw [mem_boundRegion_iff] at hx
  rw [boundDist_def, sub_nonneg]
  refine le_min (hx.1 (.inl j)) ?_
  split_ifs with h
  · exact Finset.le_inf' h _ fun j' hj' ↦ hx.2 j j' hj'
  · exact hx.1 (.inl j)

/-- Attainment of `boundDist`: the bound distance equals either the explicit upper-bound slack
`u (.inl j) - xTilde (.inl j)` or an implied-bound slack for some `j' ∈ J j`. -/
theorem exists_attains_boundDist {Cont IntVar : Type*} (u : Cont ⊕ IntVar → ℝ)
    (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (j : Cont) :
    boundDist u J uImp dImp xTilde j = u (.inl j) - xTilde (.inl j) ∨
      ∃ j' ∈ J j, boundDist u J uImp dImp xTilde j =
        (uImp j j' + dImp j j' * xTilde (.inr j')) - xTilde (.inl j) := by
  by_cases hne : (J j).Nonempty
  · rw [boundDist_eq_of_nonempty u J uImp dImp xTilde hne]
    rcases min_cases (u (.inl j))
        ((J j).inf' hne (fun j' ↦ uImp j j' + dImp j j' * xTilde (.inr j'))) with ⟨hmin, _⟩ |
      ⟨hmin, _⟩
    · exact Or.inl (by rw [hmin])
    · obtain ⟨j', hj', hinf⟩ :=
        Finset.exists_mem_eq_inf' hne (fun j' ↦ uImp j j' + dImp j j' * xTilde (.inr j'))
      exact Or.inr ⟨j', hj', by rw [hmin, ← hinf]⟩
  · exact Or.inl (boundDist_eq_of_not_nonempty u J uImp dImp xTilde hne)

/-- The set of "bad" continuous variables at `xTilde`, namely those with nonzero bound
distance. -/
noncomputable def badVars {Cont IntVar : Type*} [Fintype Cont]
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar)
    (uImp dImp : Cont → IntVar → ℝ) (xTilde : Cont ⊕ IntVar → ℝ) : Finset Cont :=
  let _ := Classical.decPred fun j : Cont ↦ boundDist u J uImp dImp xTilde j ≠ 0
  Finset.univ.filter fun j : Cont ↦ boundDist u J uImp dImp xTilde j ≠ 0

/-- Definitional equality for `badVars`. -/
lemma badVars_def {Cont IntVar : Type*} [Fintype Cont] (u : Cont ⊕ IntVar → ℝ)
    (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ) (xTilde : Cont ⊕ IntVar → ℝ) :
    badVars u J uImp dImp xTilde =
      let _ := Classical.decPred fun j : Cont ↦ boundDist u J uImp dImp xTilde j ≠ 0
      Finset.univ.filter fun j : Cont ↦ boundDist u J uImp dImp xTilde j ≠ 0 :=
  rfl

/-- Membership characterization for `badVars`. -/
@[simp, grind =]
lemma mem_badVars_iff {Cont IntVar : Type*} [Fintype Cont] {u : Cont ⊕ IntVar → ℝ}
    {J : Cont → Finset IntVar} {uImp dImp : Cont → IntVar → ℝ}
    {xTilde : Cont ⊕ IntVar → ℝ} {j : Cont} :
    j ∈ badVars u J uImp dImp xTilde ↔ boundDist u J uImp dImp xTilde j ≠ 0 := by
  classical
  simp [badVars_def]

/-- Every bad variable at a point `xTilde ∈ boundRegion u J uImp dImp` has strictly positive bound
distance. -/
theorem boundDist_pos_of_mem_badVars {Cont IntVar : Type*} [Fintype Cont]
    {u : Cont ⊕ IntVar → ℝ} {J : Cont → Finset IntVar} {uImp dImp : Cont → IntVar → ℝ}
    {xTilde : Cont ⊕ IntVar → ℝ} (hx : xTilde ∈ boundRegion u J uImp dImp) {j : Cont}
    (hj : j ∈ badVars u J uImp dImp xTilde) :
    0 < boundDist u J uImp dImp xTilde j :=
  lt_of_le_of_ne (boundDist_nonneg_of_mem_boundRegion u J uImp dImp hx j)
    (mem_badVars_iff.mp hj).symm

/-- Every continuous variable outside `badVars` has zero bound distance. -/
lemma boundDist_eq_zero_of_notMem_badVars {Cont IntVar : Type*} [Fintype Cont]
    {u : Cont ⊕ IntVar → ℝ} {J : Cont → Finset IntVar} {uImp dImp : Cont → IntVar → ℝ}
    {xTilde : Cont ⊕ IntVar → ℝ} {j : Cont} (hj : j ∉ badVars u J uImp dImp xTilde) :
    boundDist u J uImp dImp xTilde j = 0 :=
  not_not.mp (mt mem_badVars_iff.mpr hj)

/-- Useful rows of `A'` with respect to a set of bad continuous variables `badJ`: rows having at
least one nonzero entry in `badJ`. -/
noncomputable def usefulRows {Row Cont IntVar : Type*} [Fintype Row]
    (A' : Matrix Row (Cont ⊕ IntVar) ℝ) (badJ : Finset Cont) : Finset Row :=
  let _ := Classical.decPred fun i : Row ↦ ∃ j ∈ badJ, A' i (.inl j) ≠ 0
  Finset.univ.filter fun i : Row ↦ ∃ j ∈ badJ, A' i (.inl j) ≠ 0

/-- Definitional equality for `usefulRows`. -/
lemma usefulRows_def {Row Cont IntVar : Type*} [Fintype Row]
    (A' : Matrix Row (Cont ⊕ IntVar) ℝ) (badJ : Finset Cont) :
    usefulRows A' badJ =
      let _ := Classical.decPred fun i : Row ↦ ∃ j ∈ badJ, A' i (.inl j) ≠ 0
      Finset.univ.filter fun i : Row ↦ ∃ j ∈ badJ, A' i (.inl j) ≠ 0 :=
  rfl

/-- Membership characterization for `usefulRows`. -/
@[simp, grind =]
lemma mem_usefulRows_iff {Row Cont IntVar : Type*} [Fintype Row]
    {A' : Matrix Row (Cont ⊕ IntVar) ℝ} {badJ : Finset Cont} {i : Row} :
    i ∈ usefulRows A' badJ ↔ ∃ j ∈ badJ, A' i (.inl j) ≠ 0 := by
  classical
  simp [usefulRows_def]

/-- Rows outside `usefulRows A' badJ` vanish on all bad variables in `badJ`. -/
lemma coeff_eq_zero_of_notMem_usefulRows {Row Cont IntVar : Type*} [Fintype Row]
    {A' : Matrix Row (Cont ⊕ IntVar) ℝ} {badJ : Finset Cont} {i : Row}
    (hi : i ∉ usefulRows A' badJ) {j : Cont} (hj : j ∈ badJ) :
    A' i (.inl j) = 0 := by
  by_contra hne
  exact hi (mem_usefulRows_iff.mpr ⟨j, hj, hne⟩)

/-- Selected upper-bound expression for continuous variable `j : Cont` under `choice`: either the
variable upper bound `u (.inl j)` (`none`) or an implied bound `uImp j j' + dImp j j' * x (.inr j')`
(`some j'`). -/
def boundSubstVal {Cont IntVar : Type*} (u : Cont ⊕ IntVar → ℝ)
    (uImp dImp : Cont → IntVar → ℝ) (choice : Cont → Option IntVar)
    (x : Cont ⊕ IntVar → ℝ) (j : Cont) : ℝ :=
  match choice j with
  | none => u (.inl j)
  | some j' => uImp j j' + dImp j j' * x (.inr j')

/-- Definitional equality for `boundSubstVal`. -/
lemma boundSubstVal_def {Cont IntVar : Type*} (u : Cont ⊕ IntVar → ℝ)
    (uImp dImp : Cont → IntVar → ℝ) (choice : Cont → Option IntVar)
    (x : Cont ⊕ IntVar → ℝ) (j : Cont) :
    boundSubstVal u uImp dImp choice x j =
      match choice j with
      | none => u (.inl j)
      | some j' => uImp j j' + dImp j j' * x (.inr j') :=
  rfl

/-- Evaluation of `boundSubstVal` when `choice j = none`. -/
@[simp, grind =]
lemma boundSubstVal_none {Cont IntVar : Type*} (u : Cont ⊕ IntVar → ℝ)
    (uImp dImp : Cont → IntVar → ℝ) {choice : Cont → Option IntVar}
    (x : Cont ⊕ IntVar → ℝ) {j : Cont} (hc : choice j = none) :
    boundSubstVal u uImp dImp choice x j = u (.inl j) := by
  simp [boundSubstVal_def, hc]

/-- Evaluation of `boundSubstVal` when `choice j = some j'`. -/
lemma boundSubstVal_some {Cont IntVar : Type*} (u : Cont ⊕ IntVar → ℝ)
    (uImp dImp : Cont → IntVar → ℝ) {choice : Cont → Option IntVar}
    (x : Cont ⊕ IntVar → ℝ) {j : Cont} {j' : IntVar} (hc : choice j = some j') :
    boundSubstVal u uImp dImp choice x j = uImp j j' + dImp j j' * x (.inr j') := by
  simp [boundSubstVal_def, hc]

/-- Aggregated continuous slack variable `s = ∑ j, α (.inl j) * (bound_j - x (.inl j))` produced by
bound substitution. -/
def boundSubstSlack {Cont IntVar : Type*} [Fintype Cont] (α : Cont ⊕ IntVar → ℝ)
    (u : Cont ⊕ IntVar → ℝ) (uImp dImp : Cont → IntVar → ℝ) (choice : Cont → Option IntVar)
    (x : Cont ⊕ IntVar → ℝ) : ℝ :=
  ∑ j : Cont, α (.inl j) * (boundSubstVal u uImp dImp choice x j - x (.inl j))

/-- Definitional equality for `boundSubstSlack`. -/
lemma boundSubstSlack_def {Cont IntVar : Type*} [Fintype Cont] (α : Cont ⊕ IntVar → ℝ)
    (u : Cont ⊕ IntVar → ℝ) (uImp dImp : Cont → IntVar → ℝ) (choice : Cont → Option IntVar)
    (x : Cont ⊕ IntVar → ℝ) :
    boundSubstSlack α u uImp dImp choice x =
      ∑ j : Cont, α (.inl j) * (boundSubstVal u uImp dImp choice x j - x (.inl j)) :=
  rfl

/-- Effective integer-variable coefficient after bound substitution. -/
def boundSubstCoeff {Cont IntVar : Type*} [Fintype Cont] [DecidableEq IntVar]
    (α : Cont ⊕ IntVar → ℝ) (dImp : Cont → IntVar → ℝ) (choice : Cont → Option IntVar)
    (k : IntVar) : ℝ :=
  α (.inr k) + ∑ j : Cont, if choice j = some k then α (.inl j) * dImp j k else 0

/-- Definitional equality for `boundSubstCoeff`. -/
lemma boundSubstCoeff_def {Cont IntVar : Type*} [Fintype Cont] [DecidableEq IntVar]
    (α : Cont ⊕ IntVar → ℝ) (dImp : Cont → IntVar → ℝ) (choice : Cont → Option IntVar)
    (k : IntVar) :
    boundSubstCoeff α dImp choice k =
      α (.inr k) + ∑ j : Cont, if choice j = some k then α (.inl j) * dImp j k else 0 :=
  rfl

/-- Coordinate evaluation of `boundSubstCoeff`. -/
@[simp, grind =]
lemma boundSubstCoeff_apply {Cont IntVar : Type*} [Fintype Cont] [DecidableEq IntVar]
    (α : Cont ⊕ IntVar → ℝ) (dImp : Cont → IntVar → ℝ) (choice : Cont → Option IntVar)
    (k : IntVar) :
    boundSubstCoeff α dImp choice k =
      α (.inr k) + ∑ j : Cont, if choice j = some k then α (.inl j) * dImp j k else 0 :=
  rfl

/-- Effective right-hand side after bound substitution. -/
def boundSubstRhs {Cont IntVar : Type*} [Fintype Cont]
    (α : Cont ⊕ IntVar → ℝ) (β : ℝ) (u : Cont ⊕ IntVar → ℝ) (uImp : Cont → IntVar → ℝ)
    (choice : Cont → Option IntVar) : ℝ :=
  β - ∑ j : Cont, match choice j with
    | none => α (.inl j) * u (.inl j)
    | some j' => α (.inl j) * uImp j j'

/-- Definitional equality for `boundSubstRhs`. -/
lemma boundSubstRhs_def {Cont IntVar : Type*} [Fintype Cont]
    (α : Cont ⊕ IntVar → ℝ) (β : ℝ) (u : Cont ⊕ IntVar → ℝ) (uImp : Cont → IntVar → ℝ)
    (choice : Cont → Option IntVar) :
    boundSubstRhs α β u uImp choice =
      β - ∑ j : Cont, match choice j with
        | none => α (.inl j) * u (.inl j)
        | some j' => α (.inl j) * uImp j j' :=
  rfl

/-- Exact algebraic identity underlying bound substitution: moving the bound-substituted
continuous terms from `α ⬝ᵥ x` gives the effective integer linear form plus the slack
`boundSubstSlack`. -/
theorem boundSubst_identity {Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    [DecidableEq IntVar] (α : Cont ⊕ IntVar → ℝ) (β : ℝ) (u : Cont ⊕ IntVar → ℝ)
    (uImp dImp : Cont → IntVar → ℝ) (choice : Cont → Option IntVar)
    (x : Cont ⊕ IntVar → ℝ) :
    ∑ k : IntVar, boundSubstCoeff α dImp choice k * x (.inr k) =
      α ⬝ᵥ x - (β - boundSubstRhs α β u uImp choice) +
        boundSubstSlack α u uImp dImp choice x := by
  have hsum_swap :
      ∑ k : IntVar,
          (∑ j : Cont, if choice j = some k then α (.inl j) * dImp j k else 0) * x (.inr k) =
        ∑ j : Cont, match choice j with
          | none => 0
          | some j' => α (.inl j) * dImp j j' * x (.inr j') := by
    calc
      ∑ k : IntVar,
          (∑ j : Cont, if choice j = some k then α (.inl j) * dImp j k else 0) * x (.inr k)
        = ∑ k : IntVar, ∑ j : Cont,
            if choice j = some k then α (.inl j) * dImp j k * x (.inr k) else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ j : Cont, ∑ k : IntVar,
            if choice j = some k then α (.inl j) * dImp j k * x (.inr k) else 0 :=
          Finset.sum_comm
      _ = ∑ j : Cont, match choice j with
            | none => 0
            | some j' => α (.inl j) * dImp j j' * x (.inr j') := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          cases hc : choice j with
          | none => simp
          | some j' => simp
  have hcont_match :
      (∑ j : Cont, match choice j with
          | none => 0
          | some j' => α (.inl j) * dImp j j' * x (.inr j')) +
        (∑ j : Cont, match choice j with
          | none => α (.inl j) * u (.inl j)
          | some j' => α (.inl j) * uImp j j') -
        boundSubstSlack α u uImp dImp choice x =
      ∑ j : Cont, α (.inl j) * x (.inl j) := by
    rw [boundSubstSlack_def, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases hc : choice j with
    | none =>
      rw [boundSubstVal_none u uImp dImp x hc]
      ring
    | some j' =>
      rw [boundSubstVal_some u uImp dImp x hc]
      ring
  have hleft :
      ∑ k : IntVar, boundSubstCoeff α dImp choice k * x (.inr k) =
        (∑ k : IntVar, α (.inr k) * x (.inr k)) +
          ∑ j : Cont, match choice j with
            | none => 0
            | some j' => α (.inl j) * dImp j j' * x (.inr j') := by
    simp only [boundSubstCoeff_apply, add_mul, Finset.sum_add_distrib, hsum_swap]
  have hdot :
      α ⬝ᵥ x = (∑ j : Cont, α (.inl j) * x (.inl j)) + ∑ k : IntVar, α (.inr k) * x (.inr k) := by
    rw [dotProduct, Fintype.sum_sum_type]
  rw [boundSubstRhs_def, hleft, hdot]
  linarith [hcont_match]

/-- **Soundness of upper-bound substitution (Step 2 of the Marchand–Wolsey procedure)**: given a
valid surrogate inequality `α ⬝ᵥ x ≤ β` with `∀ j : Cont, 0 ≤ α (.inl j)`, a point
`x ∈ boundRegion u J uImp dImp` with `∀ k : IntVar, 0 ≤ x (.inr k)` and integer coordinates
`(z k : ℝ) = x (.inr k)`, and a valid bound choice `choice : Cont → Option IntVar`, substituting
`x (.inl j) = bound_j - y_j` produces `(s, z) ∈ Optimization.mixedKnapsackSet` with
`s = boundSubstSlack α u uImp dImp choice x ≥ 0`. -/
theorem boundSubst_sound_nonneg {Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    [DecidableEq IntVar] {α : Cont ⊕ IntVar → ℝ} {β : ℝ} (hα : ∀ j : Cont, 0 ≤ α (.inl j))
    {u : Cont ⊕ IntVar → ℝ} {J : Cont → Finset IntVar} {uImp dImp : Cont → IntVar → ℝ}
    {choice : Cont → Option IntVar} (hchoice : ∀ j j', choice j = some j' → j' ∈ J j)
    {x : Cont ⊕ IntVar → ℝ} (hx_ineq : α ⬝ᵥ x ≤ β) (hx_bnd : x ∈ boundRegion u J uImp dImp)
    (hx_nonneg : ∀ k : IntVar, 0 ≤ x (.inr k))
    {z : IntVar → ℤ} (hz : ∀ k : IntVar, (z k : ℝ) = x (.inr k)) :
    (boundSubstSlack α u uImp dImp choice x, z) ∈
      Optimization.mixedKnapsackSet (boundSubstCoeff α dImp choice)
        (fun k ↦ (⌊u (.inr k)⌋ : ℝ)) (boundSubstRhs α β u uImp choice) := by
  rw [Optimization.mem_mixedKnapsackSet_iff]
  have hbnd := mem_boundRegion_iff.mp hx_bnd
  have hs_nonneg : 0 ≤ boundSubstSlack α u uImp dImp choice x := by
    rw [boundSubstSlack_def]
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hα j) (sub_nonneg.mpr ?_)
    cases hc : choice j with
    | none =>
      rw [boundSubstVal_none u uImp dImp x hc]
      exact hbnd.1 (.inl j)
    | some j' =>
      rw [boundSubstVal_some u uImp dImp x hc]
      exact hbnd.2 j j' (hchoice j j' hc)
  have hz_nonneg : ∀ k : IntVar, 0 ≤ z k := fun k ↦ by
    exact_mod_cast (hz k).symm ▸ hx_nonneg k
  have hz_upper : ∀ k : IntVar, (z k : ℝ) ≤ (⌊u (.inr k)⌋ : ℝ) := fun k ↦ by
    exact Int.cast_le.mpr (Int.le_floor.mpr ((hz k).symm ▸ hbnd.1 (.inr k)))
  have hid := boundSubst_identity α β u uImp dImp choice x
  have hsum_z :
      ∑ k : IntVar, boundSubstCoeff α dImp choice k * (z k : ℝ) =
        ∑ k : IntVar, boundSubstCoeff α dImp choice k * x (.inr k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hz k]
  refine ⟨hs_nonneg, hz_nonneg, ?_, hz_upper⟩
  rw [hsum_z, hid]
  linarith

/-- **c-MIR cut after bound substitution**: applying `Optimization.cmir_valid_mixedKnapsackSet`
to the mixed knapsack set produced by `boundSubst_sound_nonneg` yields a valid c-MIR inequality. -/
theorem cmir_valid_after_boundSubst {Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    [DecidableEq IntVar] {α : Cont ⊕ IntVar → ℝ} {β : ℝ} (hα : ∀ j : Cont, 0 ≤ α (.inl j))
    {u : Cont ⊕ IntVar → ℝ} {J : Cont → Finset IntVar} {uImp dImp : Cont → IntVar → ℝ}
    {choice : Cont → Option IntVar} (hchoice : ∀ j j', choice j = some j' → j' ∈ J j)
    {x : Cont ⊕ IntVar → ℝ} (hx_ineq : α ⬝ᵥ x ≤ β) (hx_bnd : x ∈ boundRegion u J uImp dImp)
    (hx_nonneg : ∀ k : IntVar, 0 ≤ x (.inr k))
    {z : IntVar → ℤ} (hz : ∀ k : IntVar, (z k : ℝ) = x (.inr k))
    {δ : ℝ} (hδ : 0 < δ) {T U : Finset IntVar}
    (hTU : Disjoint T U) (hcov : T ∪ U = Finset.univ) :
    let aEff := boundSubstCoeff α dImp choice
    let uInt : IntVar → ℤ := fun k ↦ ⌊u (.inr k)⌋
    let bEff := boundSubstRhs α β u uImp choice
    let s := boundSubstSlack α u uImp dImp choice x
    let β' : ℝ := (bEff - ∑ k ∈ U, aEff k * (uInt k : ℝ)) / δ
    let f' : ℝ := Int.fract β'
    ∑ k ∈ T, Optimization.mirFun f' (aEff k / δ) * (z k : ℝ) +
        ∑ k ∈ U, Optimization.mirFun f' (-aEff k / δ) * ((uInt k : ℝ) - (z k : ℝ)) ≤
      (⌊β'⌋ : ℝ) + s / (δ * (1 - f')) :=
  Optimization.cmir_valid_mixedKnapsackSet (boundSubstCoeff α dImp choice)
    (fun k ↦ ⌊u (.inr k)⌋) (boundSubstRhs α β u uImp choice) hδ hTU hcov
    (boundSubst_sound_nonneg hα hchoice hx_ineq hx_bnd hx_nonneg hz)

/-- Existence of a bound-distance-attaining choice `choice : Cont → Option IntVar`: at `xTilde`,
each continuous slack equals `boundDist`, so `boundSubstSlack` equals the `boundDist`-weighted
sum of continuous coefficients and vanishes whenever all bad variables are eliminated. -/
theorem exists_choice_boundSubstSlack_eq_sum_boundDist {Cont IntVar : Type*} [Fintype Cont]
    (α : Cont ⊕ IntVar → ℝ) (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar)
    (uImp dImp : Cont → IntVar → ℝ) (xTilde : Cont ⊕ IntVar → ℝ) :
    ∃ choice : Cont → Option IntVar,
      (∀ j j', choice j = some j' → j' ∈ J j) ∧
      boundSubstSlack α u uImp dImp choice xTilde =
        ∑ j : Cont, α (.inl j) * boundDist u J uImp dImp xTilde j ∧
      ((∀ j ∈ badVars u J uImp dImp xTilde, α (.inl j) = 0) →
        boundSubstSlack α u uImp dImp choice xTilde = 0) := by
  have hpoint : ∀ j : Cont, ∃ opt : Option IntVar,
      (∀ j', opt = some j' → j' ∈ J j) ∧
      (match opt with
        | none => u (.inl j)
        | some j' => uImp j j' + dImp j j' * xTilde (.inr j')) - xTilde (.inl j) =
        boundDist u J uImp dImp xTilde j := by
    intro j
    rcases exists_attains_boundDist u J uImp dImp xTilde j with heq | ⟨j', hj', heq⟩
    · exact ⟨none, fun _ h ↦ absurd h (by simp), heq.symm⟩
    · refine ⟨some j', fun k hk ↦ ?_, heq.symm⟩
      cases hk
      exact hj'
  choose choice hchoice hval using hpoint
  refine ⟨choice, hchoice, ?_, ?_⟩
  · rw [boundSubstSlack_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [boundSubstVal_def, hval j]
  · intro helim
    rw [boundSubstSlack_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [boundSubstVal_def, hval j]
    by_cases hj : j ∈ badVars u J uImp dImp xTilde
    · rw [helim j hj, zero_mul]
    · rw [boundDist_eq_zero_of_notMem_badVars hj, mul_zero]

/-- **Two-variable split inequality validity**: every `(σ, ζ) ∈ Optimization.twoVarMixedSet β`
satisfies `(ζ : ℝ) ≤ ⌊β⌋ + σ / (1 - Int.fract β)`. -/
theorem twoVarSplit_valid {β σ : ℝ} {ζ : ℤ}
    (hmem : (σ, ζ) ∈ Optimization.twoVarMixedSet β) :
    (ζ : ℝ) ≤ (⌊β⌋ : ℝ) + σ / (1 - Int.fract β) :=
  Optimization.splitIneq_valid_twoVarMixedSet hmem

/-- **Zero-slack separation at `σ = 0`**: the two-variable split inequality strictly separates
`(0, β)` if and only if `0 < Int.fract β`. -/
theorem twoVarSplit_cuts_zero_slack_at_zero_iff (β : ℝ) :
    (⌊β⌋ : ℝ) + (0 : ℝ) / (1 - Int.fract β) < β ↔ 0 < Int.fract β :=
  Optimization.splitIneq_cuts_zero_slack_at_zero_iff β

/-- **Strict antitonicity of the zero-slack split violation**: when `0 < Int.fract β`, smaller
nonnegative continuous slack `σ` yields strictly larger cut-off violation
`(β + σ) - (⌊β⌋ + σ / (1 - f))`. -/
theorem twoVarSplit_cutInterval_strictAntiOn {β : ℝ} (hf : 0 < Int.fract β) :
    StrictAntiOn (fun σ : ℝ ↦ (β + σ) - ((⌊β⌋ : ℝ) + σ / (1 - Int.fract β))) (Set.Ici 0) :=
  Optimization.splitIneq_cutInterval_strictAntiOn hf

/-- Reduction of `Optimization.complKnapsackSet` to `Optimization.twoVarMixedSet` when scaled
coefficients are integral: setting `σ = s / δ` and aggregating the integer terms yields a valid
point in `Optimization.twoVarMixedSet β` and hence the two-variable split inequality. -/
theorem complKnapsack_twoVarSplit_of_intCoeffs {q : Type*}
    {a u : q → ℝ} {b δ : ℝ} (hδ : 0 < δ) {T U : Finset q}
    {cT cU : q → ℤ} {uInt : q → ℤ}
    (hT : ∀ j ∈ T, a j / δ = (cT j : ℝ))
    (hU : ∀ j ∈ U, -a j / δ = (cU j : ℝ))
    (hu : ∀ j ∈ U, u j = (uInt j : ℝ))
    {s : ℝ} {z : q → ℤ} (hmem : (s, z) ∈ Optimization.complKnapsackSet a u b δ T U) :
    let β : ℝ := (b - ∑ j ∈ U, a j * u j) / δ
    let ζ : ℤ := (∑ j ∈ T, cT j * z j) + ∑ j ∈ U, cU j * (uInt j - z j)
    (s / δ, ζ) ∈ Optimization.twoVarMixedSet β ∧
      (ζ : ℝ) ≤ (⌊β⌋ : ℝ) + (s / δ) / (1 - Int.fract β) := by
  rw [Optimization.mem_complKnapsackSet_iff] at hmem
  rcases hmem with ⟨hs, _, hineq⟩
  set β : ℝ := (b - ∑ j ∈ U, a j * u j) / δ
  set ζ : ℤ := (∑ j ∈ T, cT j * z j) + ∑ j ∈ U, cU j * (uInt j - z j)
  have hζ_eq :
      (ζ : ℝ) =
        (∑ j ∈ T, (a j / δ) * (z j : ℝ)) +
          ∑ j ∈ U, (-a j / δ) * (u j - (z j : ℝ)) := by
    simp only [ζ, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_sub]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ by rw [hT j hj]
    · refine Finset.sum_congr rfl fun j hj ↦ by rw [hU j hj, hu j hj]
  have htwo : (s / δ, ζ) ∈ Optimization.twoVarMixedSet β :=
    Optimization.mem_twoVarMixedSet_iff.mpr ⟨div_nonneg hs hδ.le, hζ_eq ▸ hineq⟩
  exact ⟨htwo, twoVarSplit_valid htwo⟩

end Section3

/-! ### Section 4: Cosparsity, Regularized Cosparsity, and Lasso LP Formulation -/

section Section4

/-- The aggregation submatrix $A_{I, J}$ restricting `A : Matrix Row (Cont ⊕ IntVar) ℝ` to useful
rows `I : Finset Row` and bad continuous variables `J : Finset Cont`. -/
def aggrSubmatrix {Row Cont IntVar : Type*} (A : Matrix Row (Cont ⊕ IntVar) ℝ)
    (I : Finset Row) (J : Finset Cont) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ A i.1 (.inl j.1)

/-- Definitional equality for `aggrSubmatrix`. -/
lemma aggrSubmatrix_def {Row Cont IntVar : Type*} (A : Matrix Row (Cont ⊕ IntVar) ℝ)
    (I : Finset Row) (J : Finset Cont) :
    aggrSubmatrix A I J = Matrix.of fun i j ↦ A i.1 (.inl j.1) :=
  rfl

/-- Entry evaluation for `aggrSubmatrix`. -/
@[simp, grind =]
lemma aggrSubmatrix_apply {Row Cont IntVar : Type*} (A : Matrix Row (Cont ⊕ IntVar) ℝ)
    (I : Finset Row) (J : Finset Cont) (i : I) (j : J) :
    aggrSubmatrix A I J i j = A i.1 (.inl j.1) :=
  rfl

/-- Bound-distance weights $w_j = \mathrm{bdd}(\tilde{x}_j)$ for continuous variables `j : Cont`. -/
noncomputable def boundWeights {Cont IntVar : Type*} (u : Cont ⊕ IntVar → ℝ)
    (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) : Cont → ℝ :=
  fun j ↦ boundDist u J uImp dImp xTilde j

/-- Definitional equality for `boundWeights`. -/
lemma boundWeights_def {Cont IntVar : Type*} (u : Cont ⊕ IntVar → ℝ)
    (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) :
    boundWeights u J uImp dImp xTilde = fun j ↦ boundDist u J uImp dImp xTilde j :=
  rfl

/-- Coordinate evaluation of `boundWeights`. -/
@[simp, grind =]
lemma boundWeights_apply {Cont IntVar : Type*} (u : Cont ⊕ IntVar → ℝ)
    (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (j : Cont) :
    boundWeights u J uImp dImp xTilde j = boundDist u J uImp dImp xTilde j :=
  rfl

/-- Nonnegativity of `boundWeights` whenever `xTilde ∈ boundRegion u J uImp dImp`. -/
theorem boundWeights_nonneg_of_mem_boundRegion {Cont IntVar : Type*} (u : Cont ⊕ IntVar → ℝ)
    (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    {xTilde : Cont ⊕ IntVar → ℝ} (hx : xTilde ∈ boundRegion u J uImp dImp) :
    0 ≤ boundWeights u J uImp dImp xTilde :=
  fun j ↦ boundDist_nonneg_of_mem_boundRegion u J uImp dImp hx j

/-- Row slack penalties $b_i - (A \tilde{x})_i$ for linear constraints `A *ᵥ x ≤ b` at
`xTilde`. -/
def slackPenalties {Row Col : Type*} [Fintype Col] (A : Matrix Row Col ℝ) (b : Row → ℝ)
    (xTilde : Col → ℝ) : Row → ℝ :=
  fun i ↦ b i - (A *ᵥ xTilde) i

/-- Definitional equality for `slackPenalties`. -/
lemma slackPenalties_def {Row Col : Type*} [Fintype Col] (A : Matrix Row Col ℝ) (b : Row → ℝ)
    (xTilde : Col → ℝ) :
    slackPenalties A b xTilde = fun i ↦ b i - (A *ᵥ xTilde) i :=
  rfl

/-- Coordinate evaluation of `slackPenalties`. -/
@[simp, grind =]
lemma slackPenalties_apply {Row Col : Type*} [Fintype Col] (A : Matrix Row Col ℝ) (b : Row → ℝ)
    (xTilde : Col → ℝ) (i : Row) :
    slackPenalties A b xTilde i = b i - (A *ᵥ xTilde) i :=
  rfl

/-- Nonnegativity of `slackPenalties` whenever `A *ᵥ xTilde ≤ b`. -/
theorem slackPenalties_nonneg_of_le {Row Col : Type*} [Fintype Col] {A : Matrix Row Col ℝ}
    {b : Row → ℝ} {xTilde : Col → ℝ} (hx : A *ᵥ xTilde ≤ b) :
    0 ≤ slackPenalties A b xTilde :=
  fun i ↦ sub_nonneg.mpr (hx i)

/-- Feasible objective values of the cosparsity aggregation problem
$\min_{\lambda_I \ge 0,\, \lambda_{i_0} \ge 1} \|W \lambda_I^\top A_{I,J}\|_0$. -/
noncomputable def cosparsityProb {Row Cont IntVar : Type*}
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (i₀ : I) : Set ℝ :=
  LinearProgramming.cosparsityObj (aggrSubmatrix A I badJ)
      (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1) ''
    {lam : I → ℝ | LinearProgramming.IsAggrFactor i₀ lam}

/-- Definitional equality for `cosparsityProb`. -/
lemma cosparsityProb_def {Row Cont IntVar : Type*}
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (i₀ : I) :
    cosparsityProb A I badJ u J uImp dImp xTilde i₀ =
      LinearProgramming.cosparsityObj (aggrSubmatrix A I badJ)
          (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1) ''
        {lam : I → ℝ | LinearProgramming.IsAggrFactor i₀ lam} :=
  rfl

/-- Membership characterization for `cosparsityProb`. -/
@[simp, grind =]
lemma mem_cosparsityProb_iff {Row Cont IntVar : Type*}
    {A : Matrix Row (Cont ⊕ IntVar) ℝ} {I : Finset Row} {badJ : Finset Cont}
    {u : Cont ⊕ IntVar → ℝ} {J : Cont → Finset IntVar} {uImp dImp : Cont → IntVar → ℝ}
    {xTilde : Cont ⊕ IntVar → ℝ} {i₀ : I} {r : ℝ} :
    r ∈ cosparsityProb A I badJ u J uImp dImp xTilde i₀ ↔
      ∃ lam : I → ℝ, LinearProgramming.IsAggrFactor i₀ lam ∧
        LinearProgramming.cosparsityObj (aggrSubmatrix A I badJ)
          (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1) lam = r :=
  Iff.rfl

/-- `cosparsityProb` is always nonempty (witnessed by `Pi.single i₀ 1`). -/
theorem cosparsityProb_nonempty {Row Cont IntVar : Type*}
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (i₀ : I) :
    (cosparsityProb A I badJ u J uImp dImp xTilde i₀).Nonempty := by
  classical
  exact ⟨_, Pi.single i₀ 1, LinearProgramming.isAggrFactor_single zero_le_one i₀, rfl⟩

/-- Feasible objective values of the regularized cosparsity aggregation problem
$\min_{\lambda_I \ge 0,\, \lambda_{i_0} \ge 1}
\|W \lambda_I^\top A_{I,J}\|_0 + \|W' \lambda_I\|_0$. -/
noncomputable def regCosparsityProb {Row Cont IntVar : Type*}
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (w' : I → ℝ) (i₀ : I) : Set ℝ :=
  LinearProgramming.regCosparsityObj (aggrSubmatrix A I badJ)
      (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1) w' ''
    {lam : I → ℝ | LinearProgramming.IsAggrFactor i₀ lam}

/-- Definitional equality for `regCosparsityProb`. -/
lemma regCosparsityProb_def {Row Cont IntVar : Type*}
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (w' : I → ℝ) (i₀ : I) :
    regCosparsityProb A I badJ u J uImp dImp xTilde w' i₀ =
      LinearProgramming.regCosparsityObj (aggrSubmatrix A I badJ)
          (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1) w' ''
        {lam : I → ℝ | LinearProgramming.IsAggrFactor i₀ lam} :=
  rfl

/-- Membership characterization for `regCosparsityProb`. -/
@[simp, grind =]
lemma mem_regCosparsityProb_iff {Row Cont IntVar : Type*}
    {A : Matrix Row (Cont ⊕ IntVar) ℝ} {I : Finset Row} {badJ : Finset Cont}
    {u : Cont ⊕ IntVar → ℝ} {J : Cont → Finset IntVar} {uImp dImp : Cont → IntVar → ℝ}
    {xTilde : Cont ⊕ IntVar → ℝ} {w' : I → ℝ} {i₀ : I} {r : ℝ} :
    r ∈ regCosparsityProb A I badJ u J uImp dImp xTilde w' i₀ ↔
      ∃ lam : I → ℝ, LinearProgramming.IsAggrFactor i₀ lam ∧
        LinearProgramming.regCosparsityObj (aggrSubmatrix A I badJ)
          (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1) w' lam = r :=
  Iff.rfl

/-- `regCosparsityProb` is always nonempty. -/
theorem regCosparsityProb_nonempty {Row Cont IntVar : Type*}
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (w' : I → ℝ) (i₀ : I) :
    (regCosparsityProb A I badJ u J uImp dImp xTilde w' i₀).Nonempty := by
  classical
  exact ⟨_, Pi.single i₀ 1, LinearProgramming.isAggrFactor_single zero_le_one i₀, rfl⟩

/-- Feasible objective values of the lasso LP aggregation problem
$\min_{\lambda_I \ge 0,\, \lambda_{i_0} \ge 1}
\|W \lambda_I^\top A_{I,J}\|_1 + \sum_{i \in I} \lambda_i (b_i - (A \tilde{x})_i)$. -/
noncomputable def lassoProb {Row Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ)
    (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (i₀ : I) : Set ℝ :=
  LinearProgramming.lassoAggrObj (aggrSubmatrix A I badJ)
      (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1)
      (fun i : I ↦ slackPenalties A b xTilde i.1) ''
    {lam : I → ℝ | LinearProgramming.IsAggrFactor i₀ lam}

/-- Definitional equality for `lassoProb`. -/
lemma lassoProb_def {Row Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ)
    (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (i₀ : I) :
    lassoProb A b I badJ u J uImp dImp xTilde i₀ =
      LinearProgramming.lassoAggrObj (aggrSubmatrix A I badJ)
          (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1)
          (fun i : I ↦ slackPenalties A b xTilde i.1) ''
        {lam : I → ℝ | LinearProgramming.IsAggrFactor i₀ lam} :=
  rfl

/-- Membership characterization for `lassoProb`. -/
@[simp, grind =]
lemma mem_lassoProb_iff {Row Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    {A : Matrix Row (Cont ⊕ IntVar) ℝ} {b : Row → ℝ}
    {I : Finset Row} {badJ : Finset Cont}
    {u : Cont ⊕ IntVar → ℝ} {J : Cont → Finset IntVar} {uImp dImp : Cont → IntVar → ℝ}
    {xTilde : Cont ⊕ IntVar → ℝ} {i₀ : I} {r : ℝ} :
    r ∈ lassoProb A b I badJ u J uImp dImp xTilde i₀ ↔
      ∃ lam : I → ℝ, LinearProgramming.IsAggrFactor i₀ lam ∧
        LinearProgramming.lassoAggrObj (aggrSubmatrix A I badJ)
          (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1)
          (fun i : I ↦ slackPenalties A b xTilde i.1) lam = r :=
  Iff.rfl

/-- `lassoProb` is always nonempty. -/
theorem lassoProb_nonempty {Row Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ)
    (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (i₀ : I) :
    (lassoProb A b I badJ u J uImp dImp xTilde i₀).Nonempty := by
  classical
  exact ⟨_, Pi.single i₀ 1, LinearProgramming.isAggrFactor_single zero_le_one i₀, rfl⟩

/-- Lifted equivalence for `regCosparsityProb` introducing auxiliary variable
`μ = (aggrSubmatrix A I badJ)ᵀ *ᵥ lam`. -/
theorem lifted_regCosparsity_eq {Row Cont IntVar : Type*}
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (w' : I → ℝ) (i₀ : I) :
    regCosparsityProb A I badJ u J uImp dImp xTilde w' i₀ =
      (fun p : (I → ℝ) × (badJ → ℝ) ↦
        LinearProgramming.weightedL0 (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1) p.2 +
          LinearProgramming.weightedL0 w' p.1) ''
        {p | LinearProgramming.IsAggrFactor i₀ p.1 ∧ (aggrSubmatrix A I badJ)ᵀ *ᵥ p.1 = p.2} :=
  LinearProgramming.regCosparsityObj_image_eq (aggrSubmatrix A I badJ)
    (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1) w' i₀

/-- `sInf` equality between `regCosparsityProb` and its lifted formulation. -/
theorem sInf_regCosparsityProb_eq_lifted {Row Cont IntVar : Type*}
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (w' : I → ℝ) (i₀ : I) :
    sInf (regCosparsityProb A I badJ u J uImp dImp xTilde w' i₀) =
      sInf ((fun p : (I → ℝ) × (badJ → ℝ) ↦
        LinearProgramming.weightedL0 (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1) p.2 +
          LinearProgramming.weightedL0 w' p.1) ''
        {p | LinearProgramming.IsAggrFactor i₀ p.1 ∧ (aggrSubmatrix A I badJ)ᵀ *ᵥ p.1 = p.2}) :=
  congrArg sInf (lifted_regCosparsity_eq A I badJ u J uImp dImp xTilde w' i₀)

/-- Lifted equivalence for `lassoProb` introducing `μ = (aggrSubmatrix A I badJ)ᵀ *ᵥ lam` and
linearizing the nonnegative multiplier penalty as
`∑ i : I, lam i * slackPenalties A b xTilde i.1`. -/
theorem lifted_lasso_eq {Row Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ)
    (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (i₀ : I) :
    lassoProb A b I badJ u J uImp dImp xTilde i₀ =
      (fun p : (I → ℝ) × (badJ → ℝ) ↦
        LinearProgramming.weightedL1 (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1) p.2 +
          ∑ i : I, p.1 i * slackPenalties A b xTilde i.1) ''
        {p | LinearProgramming.IsAggrFactor i₀ p.1 ∧ (aggrSubmatrix A I badJ)ᵀ *ᵥ p.1 = p.2} := by
  rw [lassoProb_def, LinearProgramming.lassoAggrObj_image_eq]
  ext r
  constructor
  · rintro ⟨⟨lam, μ⟩, ⟨hlam, hμ⟩, rfl⟩
    refine ⟨(lam, μ), ⟨hlam, hμ⟩, ?_⟩
    dsimp only
    rw [LinearProgramming.weightedL1_eq_sum_of_nonneg _ hlam.1]
  · rintro ⟨⟨lam, μ⟩, ⟨hlam, hμ⟩, rfl⟩
    refine ⟨(lam, μ), ⟨hlam, hμ⟩, ?_⟩
    dsimp only
    rw [LinearProgramming.weightedL1_eq_sum_of_nonneg _ hlam.1]

/-- `sInf` equality between `lassoProb` and its lifted formulation. -/
theorem sInf_lassoProb_eq_lifted {Row Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ)
    (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) (i₀ : I) :
    sInf (lassoProb A b I badJ u J uImp dImp xTilde i₀) =
      sInf ((fun p : (I → ℝ) × (badJ → ℝ) ↦
        LinearProgramming.weightedL1 (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1) p.2 +
          ∑ i : I, p.1 i * slackPenalties A b xTilde i.1) ''
        {p | LinearProgramming.IsAggrFactor i₀ p.1 ∧ (aggrSubmatrix A I badJ)ᵀ *ᵥ p.1 = p.2}) :=
  congrArg sInf (lifted_lasso_eq A b I badJ u J uImp dImp xTilde i₀)

/-- **LP attainment for the lasso aggregation problem**: whenever `xTilde` is LP-feasible
(`A *ᵥ xTilde ≤ b` and `xTilde ∈ boundRegion u J uImp dImp`), `lassoProb` attains its global
minimum via `LinearProgramming.exists_isLeast_lassoAggrObj`. -/
theorem lasso_attainment_of_feasible {Row Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ)
    (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    {xTilde : Cont ⊕ IntVar → ℝ}
    (hAx : A *ᵥ xTilde ≤ b) (hxBnd : xTilde ∈ boundRegion u J uImp dImp) (i₀ : I) :
    ∃ lamStar : I → ℝ,
      LinearProgramming.IsAggrFactor i₀ lamStar ∧
      IsLeast (lassoProb A b I badJ u J uImp dImp xTilde i₀)
        (LinearProgramming.lassoAggrObj (aggrSubmatrix A I badJ)
          (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1)
          (fun i : I ↦ slackPenalties A b xTilde i.1) lamStar) := by
  have hw : (0 : badJ → ℝ) ≤ fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1 :=
    fun j ↦ boundWeights_nonneg_of_mem_boundRegion u J uImp dImp hxBnd j.1
  have hw' : (0 : I → ℝ) ≤ fun i : I ↦ slackPenalties A b xTilde i.1 :=
    fun i ↦ slackPenalties_nonneg_of_le hAx i.1
  exact LinearProgramming.exists_isLeast_lassoAggrObj (aggrSubmatrix A I badJ) hw hw' i₀

/-- **Surrogate slack penalty identity**: the lasso row-penalty sum over `I` equals the slack of
the aggregated base inequality over `I`:
$\sum_{i \in I} \lambda_i (b_i - A_{i,:}^\top \tilde{x}) =
\lambda_I^\top b_I - (\lambda_I^\top A_{I,:}) \tilde{x}$. -/
theorem lasso_penalty_eq_surrogate_slack {Row Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ) (I : Finset Row)
    (lam : I → ℝ) (xTilde : Cont ⊕ IntVar → ℝ) :
    ∑ i : I, lam i * slackPenalties A b xTilde i.1 =
      LinearProgramming.surrogateRhs (fun i : I ↦ b i.1) lam -
        LinearProgramming.surrogateRow (A.submatrix Subtype.val id) lam ⬝ᵥ xTilde := by
  rw [LinearProgramming.surrogate_slack_eq (A.submatrix Subtype.val id) (fun i : I ↦ b i.1) lam
    xTilde]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : ((A.submatrix Subtype.val id) *ᵥ xTilde) i = (A *ᵥ xTilde) i.1 := by
    simp [Matrix.mulVec, dotProduct]
  rw [slackPenalties_apply, hrow]

private noncomputable def fullBadWeights {Cont IntVar : Type*}
    (badJ : Finset Cont) (w : Cont → ℝ) : Cont ⊕ IntVar → ℝ :=
  fun k ↦ match k with
    | .inl j => let _ := Classical.dec (j ∈ badJ); if j ∈ badJ then w j else 0
    | .inr _ => 0

private lemma weightedL1_submatrix_eq_aggrSubmatrix {Row Cont IntVar : Type*}
    [Fintype Cont] [Fintype IntVar] (A : Matrix Row (Cont ⊕ IntVar) ℝ)
    (I : Finset Row) (badJ : Finset Cont) (w : Cont → ℝ) (lam : I → ℝ) :
    LinearProgramming.weightedL1 (fullBadWeights badJ w)
        ((A.submatrix Subtype.val id)ᵀ *ᵥ lam) =
      LinearProgramming.weightedL1 (fun j : badJ ↦ w j.1)
        ((aggrSubmatrix A I badJ)ᵀ *ᵥ lam) := by
  classical
  rw [LinearProgramming.weightedL1_def, LinearProgramming.weightedL1_def, Fintype.sum_sum_type]
  have hinr :
      ∑ k : IntVar,
          fullBadWeights badJ w (.inr k) * |((A.submatrix Subtype.val id)ᵀ *ᵥ lam) (.inr k)| =
        0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [fullBadWeights]
  rw [hinr, add_zero]
  have hinl :
      ∑ j : Cont,
          fullBadWeights (IntVar := IntVar) badJ w (.inl j) *
            |((A.submatrix Subtype.val id)ᵀ *ᵥ lam) (.inl j)| =
        ∑ j ∈ badJ, w j * |((A.submatrix Subtype.val id)ᵀ *ᵥ lam) (.inl j)| := by
    rw [← Finset.sum_subset (Finset.subset_univ badJ) fun j _ hj ↦ by
      simp [fullBadWeights, hj]]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [fullBadWeights, hj]
  rw [hinl, ← Finset.sum_coe_sort badJ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmv :
      ((A.submatrix Subtype.val id)ᵀ *ᵥ lam) (.inl j.1) =
        ((aggrSubmatrix A I badJ)ᵀ *ᵥ lam) j := by
    simp [Matrix.mulVec, dotProduct]
  rw [hmv]

/-- **Equality-row splitting reduction (weak inequality)**: if rows `i₁ ≠ i₂` in `I` represent a
split equality row (`A i₂.1 = -A i₁.1`, `b i₂.1 = -b i₁.1`) and `A *ᵥ xTilde ≤ b`, then any
nonnegative multiplier `lam` reduces to a nonnegative multiplier `lam'` with
`lam' i₁ = 0 ∨ lam' i₂ = 0`, identical full surrogate row and right-hand side over `I`, and no
larger lasso objective. -/
theorem lasso_eqRow_split_le {Row Cont IntVar : Type*} [Fintype Cont] [Fintype IntVar]
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ)
    (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    {xTilde : Cont ⊕ IntVar → ℝ} (hAx : A *ᵥ xTilde ≤ b)
    {i₁ i₂ : I} (hne : i₁ ≠ i₂) (hrow : A i₂.1 = -A i₁.1) (hb : b i₂.1 = -b i₁.1)
    {lam : I → ℝ} (hlam : 0 ≤ lam) :
    ∃ lam' : I → ℝ, 0 ≤ lam' ∧ (lam' i₁ = 0 ∨ lam' i₂ = 0) ∧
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
  let A_I := A.submatrix (Subtype.val : I → Row) id
  let b_I : I → ℝ := fun i ↦ b i.1
  let wFull := fullBadWeights (IntVar := IntVar) badJ (boundWeights u J uImp dImp xTilde)
  let w' : I → ℝ := fun i ↦ slackPenalties A b xTilde i.1
  have hw' : 0 ≤ w' := fun i ↦ slackPenalties_nonneg_of_le hAx i.1
  have hrow_I : A_I i₂ = -A_I i₁ := by
    ext k
    simp [A_I, hrow]
  have hb_I : b_I i₂ = -b_I i₁ := hb
  obtain ⟨lam', hlam', hzero, hrest, hsurrRow, hsurrRhs, hle⟩ :=
    LinearProgramming.lassoAggrObj_eqRow_split_le (w := wFull) hw' hne hrow_I hb_I hlam
  refine ⟨lam', hlam', hzero, hrest, hsurrRow, hsurrRhs, ?_⟩
  rw [LinearProgramming.lassoAggrObj_def, LinearProgramming.lassoAggrObj_def] at hle ⊢
  rw [← weightedL1_submatrix_eq_aggrSubmatrix A I badJ (boundWeights u J uImp dImp xTilde) lam',
    ← weightedL1_submatrix_eq_aggrSubmatrix A I badJ (boundWeights u J uImp dImp xTilde) lam]
  exact hle

/-- **Equality-row splitting strict improvement**: for positive row weights `0 < w' i₁` and
`0 < w' i₂`, if rows `i₁ ≠ i₂` in `I` represent a split equality row (`A i₂.1 = -A i₁.1`,
`b i₂.1 = -b i₁.1`) and `lam ≥ 0` places positive weight on both (`0 < lam i₁`, `0 < lam i₂`),
there is a reduced multiplier `lam'` with `lam' i₁ = 0 ∨ lam' i₂ = 0`, identical full surrogate
row and right-hand side over `I`, and strictly smaller lasso objective. -/
theorem lasso_eqRow_split_lt {Row Cont IntVar : Type*}
    (A : Matrix Row (Cont ⊕ IntVar) ℝ) (b : Row → ℝ)
    (I : Finset Row) (badJ : Finset Cont)
    (u : Cont ⊕ IntVar → ℝ) (J : Cont → Finset IntVar) (uImp dImp : Cont → IntVar → ℝ)
    (xTilde : Cont ⊕ IntVar → ℝ) {w' : I → ℝ}
    {i₁ i₂ : I} (hw₁ : 0 < w' i₁) (hw₂ : 0 < w' i₂)
    (hne : i₁ ≠ i₂) (hrow : A i₂.1 = -A i₁.1) (hb : b i₂.1 = -b i₁.1)
    {lam : I → ℝ} (hlam : 0 ≤ lam) (h₁ : 0 < lam i₁) (h₂ : 0 < lam i₂) :
    ∃ lam' : I → ℝ, 0 ≤ lam' ∧ (lam' i₁ = 0 ∨ lam' i₂ = 0) ∧
      (∀ i, i ≠ i₁ → i ≠ i₂ → lam' i = lam i) ∧
      LinearProgramming.surrogateRow (A.submatrix (Subtype.val : I → Row) id) lam' =
        LinearProgramming.surrogateRow (A.submatrix (Subtype.val : I → Row) id) lam ∧
      LinearProgramming.surrogateRhs (fun i : I ↦ b i.1) lam' =
        LinearProgramming.surrogateRhs (fun i : I ↦ b i.1) lam ∧
      LinearProgramming.lassoAggrObj (aggrSubmatrix A I badJ)
          (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1) w' lam' <
        LinearProgramming.lassoAggrObj (aggrSubmatrix A I badJ)
          (fun j : badJ ↦ boundWeights u J uImp dImp xTilde j.1) w' lam := by
  classical
  let A_I : Matrix I (Cont ⊕ IntVar) ℝ := A.submatrix (Subtype.val : I → Row) id
  let t := min (lam i₁) (lam i₂)
  let lam' : I → ℝ := fun i ↦
    if i = i₁ then lam i₁ - t else if i = i₂ then lam i₂ - t else lam i
  have hlam' : 0 ≤ lam' := fun i ↦ by
    simp only [lam']
    split_ifs
    · exact sub_nonneg.mpr (min_le_left _ _)
    · exact sub_nonneg.mpr (min_le_right _ _)
    · exact hlam i
  have hzero : lam' i₁ = 0 ∨ lam' i₂ = 0 := by
    simp only [lam', ↓reduceIte, hne.symm]
    rcases le_total (lam i₁) (lam i₂) with h | h
    · left; simp [t, min_eq_left h]
    · right; simp [t, min_eq_right h]
  have hrest : ∀ i, i ≠ i₁ → i ≠ i₂ → lam' i = lam i := fun i hi1 hi2 ↦ by
    simp [lam', hi1, hi2]
  have hsplit : ∀ f : I → ℝ,
      ∑ i : I, f i = f i₁ + f i₂ + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, f i := fun f ↦ by
    have h12 : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), ← Finset.add_sum_erase _ _ h12,
      add_assoc]
  have hsurrRow : LinearProgramming.surrogateRow A_I lam' =
      LinearProgramming.surrogateRow A_I lam := by
    ext k
    simp only [LinearProgramming.surrogateRow_apply]
    rw [hsplit, hsplit]
    have hi₂ : A_I i₂ k = -A_I i₁ k := congrFun hrow k
    have hsum_rest :
        ∑ i ∈ (Finset.univ.erase i₁).erase i₂, A_I i k * lam' i =
          ∑ i ∈ (Finset.univ.erase i₁).erase i₂, A_I i k * lam i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
      have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [hrest i hi1 hi2]
    rw [hsum_rest]
    simp only [lam', ↓reduceIte, hne.symm, hi₂]
    ring
  have hsurrRhs : LinearProgramming.surrogateRhs (fun i : I ↦ b i.1) lam' =
      LinearProgramming.surrogateRhs (fun i : I ↦ b i.1) lam := by
    simp only [LinearProgramming.surrogateRhs_apply]
    rw [hsplit, hsplit]
    have hsum_rest :
        ∑ i ∈ (Finset.univ.erase i₁).erase i₂, lam' i * b i.1 =
          ∑ i ∈ (Finset.univ.erase i₁).erase i₂, lam i * b i.1 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
      have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [hrest i hi1 hi2]
    rw [hsum_rest]
    simp only [lam', ↓reduceIte, hne.symm, hb]
    ring
  have haggr_row : (aggrSubmatrix A I badJ)ᵀ *ᵥ lam' = (aggrSubmatrix A I badJ)ᵀ *ᵥ lam := by
    ext j
    exact congrFun hsurrRow (.inl j.1)
  refine ⟨lam', hlam', hzero, hrest, hsurrRow, hsurrRhs, ?_⟩
  rw [LinearProgramming.lassoAggrObj_def, LinearProgramming.lassoAggrObj_def, haggr_row]
  refine add_lt_add_of_le_of_lt le_rfl ?_
  rw [LinearProgramming.weightedL1_def, LinearProgramming.weightedL1_def, hsplit, hsplit]
  have hsum_rest :
      ∑ i ∈ (Finset.univ.erase i₁).erase i₂, w' i * |lam' i| =
        ∑ i ∈ (Finset.univ.erase i₁).erase i₂, w' i * |lam i| := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [hrest i hi1 hi2]
  have hpair : w' i₁ * |lam' i₁| + w' i₂ * |lam' i₂| < w' i₁ * |lam i₁| + w' i₂ * |lam i₂| := by
    simp only [lam', ↓reduceIte, hne.symm]
    exact LinearProgramming.eqRow_split_weightedL1_lt hw₁ hw₂ (lt_min h₁ h₂)
  linarith

end Section4

end Papers.arxiv_2502_01192

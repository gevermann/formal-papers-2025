module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Montemanni and Derek H. Smith,
   "On Solving the Set Covering Problem with Conflicts on Sets", arXiv:2504.14506 (v1),
   https://arxiv.org/abs/2504.14506. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2504_14506.Problem

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Benchmark Instance Generation and Experimental Analysis for SCP-CS

Formalization of the Carrabs et al. benchmark generation pipeline, overlap-threshold monotonicity
theory, percentage-deviation comparison metrics, and computational-table discrepancy witnesses for
the Set Covering Problem with Conflicts on Sets (SCP-CS) from Section IV of Roberto Montemanni and
Derek H. Smith, *On Solving the Set Covering Problem with Conflicts on Sets*, `arXiv:2504.14506v1`.

Starting from a classical Set Covering instance `(subset₀, cost₀)` on `n₀` subsets, the benchmark
construction merges consecutive blocks of three subsets into `mergedCount n₀ = (n₀ + 2) / 3`
subsets with summed selection costs, computes the rounded maximum cost-to-cardinality density
$\gamma = \lfloor \max_{j \in N} \{c_j / |S_j|, 1\} \rceil$, and assigns pairwise conflict cost
$d_{ij} = \gamma \max\{|S_i \cap S_j| - \kappa, 0\}$ for an integer overlap threshold $\kappa$.

## Main declarations

- **Three-consecutive subset merging**:
  - `Papers.arxiv_2504_14506.mergedCount`, `Papers.arxiv_2504_14506.le_three_mul_mergedCount`,
    `Papers.arxiv_2504_14506.div_three_lt_mergedCount`,
    `Papers.arxiv_2504_14506.mergedCount_beasley_sizes`:
    merged subset count $\lceil n_0 / 3 \rceil = (n_0 + 2) / 3$ and verification of the seven
    Beasley OR-Library merged column counts `(167, 334, 667, 1000, 1334, 1667, 3334)`.
  - `Papers.arxiv_2504_14506.tripleBlock`, `Papers.arxiv_2504_14506.mergedSubset`,
    `Papers.arxiv_2504_14506.mergedCost`, `Papers.arxiv_2504_14506.sum_univ_mergedCost_eq`:
    partition of `Fin n₀` into blocks of size at most `3`, merged subset unions, and summed costs.
  - `Papers.arxiv_2504_14506.mergeTriplesSetCover`,
    `Papers.arxiv_2504_14506.expandMergedSelection`,
    `Papers.arxiv_2504_14506.isSetCover_expandMergedSelection_iff`,
    `Papers.arxiv_2504_14506.coverCost_expandMergedSelection`,
    `Papers.arxiv_2504_14506.hasCover_mergeTriplesSetCover_iff`,
    `Papers.arxiv_2504_14506.optCoverCost_le_optCoverCost_mergeTriplesSetCover`:
    merged Set Covering instance, lift of merged covers to the original index set preserving linear
    cost, equivalence of feasibility, and lower bound by the original optimal Set Covering cost.
- **Cost-density calibration parameter $\gamma$**:
  - `Papers.arxiv_2504_14506.roundHalfUp`, `Papers.arxiv_2504_14506.maxCostDensity`,
    `Papers.arxiv_2504_14506.benchmarkGamma`:
    half-up rounding $\lfloor q + 1/2 \rfloor_+$ on $\mathbb{Q}$, maximum cost-to-cardinality
    ratio floored at `1`, and calibrated penalty multiplier $\gamma$.
  - `Papers.arxiv_2504_14506.one_le_maxCostDensity`,
    `Papers.arxiv_2504_14506.div_card_le_maxCostDensity`,
    `Papers.arxiv_2504_14506.maxCostDensity_eq_sup_of_nonempty`,
    `Papers.arxiv_2504_14506.one_le_benchmarkGamma`,
    `Papers.arxiv_2504_14506.benchmarkGamma_pos`,
    `Papers.arxiv_2504_14506.benchmarkGamma_mono_cost`:
    positivity ($\gamma \ge 1$), `Finset.sup'` representation over nonempty index sets, and cost
    monotonicity.
- **Overlap conflict penalties and $\kappa$-monotonicity**:
  - `Papers.arxiv_2504_14506.overlapConflictCost`,
    `Papers.arxiv_2504_14506.overlapConflictCost_intCast_eq_max`,
    `Papers.arxiv_2504_14506.carrabsInstance`,
    `Papers.arxiv_2504_14506.beasleyBenchmarkInstance`:
    overlap conflict cost $\gamma (|S_i \cap S_j| - \kappa)$, exact `ℤ`-cast `max` identity,
    generated SCP-CS benchmark instance, and full Beasley-to-SCP-CS benchmark pipeline.
  - `Papers.arxiv_2504_14506.mem_activeConflicts_carrabsInstance_iff`,
    `Papers.arxiv_2504_14506.activeConflicts_carrabsInstance_anti`,
    `Papers.arxiv_2504_14506.card_activeConflicts_carrabsInstance_anti`,
    `Papers.arxiv_2504_14506.exactOverlapPairs`,
    `Papers.arxiv_2504_14506.card_activeConflicts_carrabsInstance_one_eq`,
    `Papers.arxiv_2504_14506.card_activeConflicts_carrabsInstance_one_eq_two_iff`,
    `Papers.arxiv_2504_14506.totalCost_carrabsInstance_anti`,
    `Papers.arxiv_2504_14506.optTotalCost_carrabsInstance_anti`:
    characterization $D(\kappa) = \{\{i, j\} \mid i \neq j,\, |S_i \cap S_j| > \kappa\}$, exact
    $|D(1)| - |D(2)|$ decomposition via size-$2$ overlaps, and antitonicity of $|D(\kappa)|$,
    `totalCost`, and `optTotalCost` in $\kappa$.
  - `Papers.arxiv_2504_14506.kappaStrictSeparationSubset`,
    `Papers.arxiv_2504_14506.kappaStrictSeparationCost`,
    `Papers.arxiv_2504_14506.exists_carrabsInstance_strict_kappa_separation`:
    concrete feasible instance on `(Fin 4, Fin 3)` where both `activeConflicts.card` and
    `optTotalCost` drop strictly from $\kappa = 1$ to $\kappa = 2$.
- **Percentage deviations and computational-table analysis**:
  - `Papers.arxiv_2504_14506.lbPctDev`, `Papers.arxiv_2504_14506.ubPctDev`,
    `Papers.arxiv_2504_14506.ubPctDev_neg_iff`, `Papers.arxiv_2504_14506.lbPctDev_neg_iff`:
    lower- and upper-bound percentage deviations relative to best-known literature values and
    sign characterizations when reference bounds are strictly positive.
  - `Papers.arxiv_2504_14506.table2ImprovedBounds`,
    `Papers.arxiv_2504_14506.table2ImprovedBounds_length`,
    `Papers.arxiv_2504_14506.table2ImprovedBounds_length_ne_nine`,
    `Papers.arxiv_2504_14506.forall_table2ImprovedBounds_lt`,
    `Papers.arxiv_2504_14506.forall_table2ImprovedBounds_ubPctDev_neg`:
    the eight improved upper-bound pairs `(Old, New)` reported in the summary table and
    verification of strict improvement and negative upper-bound percentage deviation on each entry.
  - `Papers.arxiv_2504_14506.not_validBounds_scpe2_kappa2`,
    `Papers.arxiv_2504_14506.not_validBounds_scpe3_kappa2`,
    `Papers.arxiv_2504_14506.ubPctDev_scpe2_kappa2`,
    `Papers.arxiv_2504_14506.ubPctDev_scpe3_kappa2`,
    `Papers.arxiv_2504_14506.table1_grossman_wool_range_and_conflict_bounds`:
    impossibility of the reported `LB > UB` pairs on `scpe2` and `scpe3` ($\kappa = 2$) on any
    `ConflictSetCover` instance, matching deviation check under swapped bounds, and Grossman-Wool
    dimension and conflict-count bounds.

## Source correspondence

- **Section IV-A** (Benchmark Instances, Equations (6)–(7)) and **Table I**:
  three-consecutive subset merging (`mergedCount`, `mergedCount_beasley_sizes`, `tripleBlock`,
  `mergedSubset`, `mergedCost`, `mergeTriplesSetCover`, `beasleyBenchmarkInstance`), calibration
  multiplier $\gamma$ (`roundHalfUp`, `maxCostDensity`, `benchmarkGamma`, `one_le_benchmarkGamma`),
  overlap conflict cost and $\kappa \in \{1, 2\}$ conflict counts (`overlapConflictCost`,
  `overlapConflictCost_intCast_eq_max`, `carrabsInstance`, `exactOverlapPairs`,
  `card_activeConflicts_carrabsInstance_one_eq`, `exists_carrabsInstance_strict_kappa_separation`),
  and Table I instance dimensions (`table1_grossman_wool_range_and_conflict_bounds`).
- **Section IV-B** (Experimental Results), **Table II** (Improved upper bounds), **Table III**
  ($\kappa = 1$), and **Table IV** ($\kappa = 2$): percentage-deviation formulas (`lbPctDev`,
  `ubPctDev`), improved upper bounds (`table2ImprovedBounds`,
  `forall_table2ImprovedBounds_ubPctDev_neg`), and $\kappa = 2$ bound consistency analysis
  (`not_validBounds_scpe2_kappa2`, `not_validBounds_scpe3_kappa2`, `ubPctDev_scpe2_kappa2`,
  `ubPctDev_scpe3_kappa2`). See `README.md#formalization-notes` for notes on Section IV tabular
  and summary-count discrepancies.
-/

@[expose] public section

namespace Papers.arxiv_2504_14506

/-! ### 1. Three-consecutive subset merging -/

section Merging

/-- Number of merged subsets $\lceil n_0 / 3 \rceil = (n_0 + 2) / 3$ obtained by grouping `n₀`
consecutive subsets in blocks of three. -/
def mergedCount (n₀ : ℕ) : ℕ := (n₀ + 2) / 3

theorem mergedCount_def (n₀ : ℕ) : mergedCount n₀ = (n₀ + 2) / 3 := rfl

/-- Three times `mergedCount n₀` is at least `n₀`. -/
theorem le_three_mul_mergedCount (n₀ : ℕ) : n₀ ≤ 3 * mergedCount n₀ := by
  rw [mergedCount_def]; omega

/-- Every original subset index `r < n₀` maps under division by `3` into `Fin (mergedCount n₀)`. -/
theorem div_three_lt_mergedCount {n₀ r : ℕ} (hr : r < n₀) : r / 3 < mergedCount n₀ := by
  rw [mergedCount_def]; omega

/-- Evaluation of `mergedCount` on the seven Beasley OR-Library original subset counts
`(500, 1000, 2000, 3000, 4000, 5000, 10000)`. -/
theorem mergedCount_beasley_sizes :
    (mergedCount 500, mergedCount 1000, mergedCount 2000, mergedCount 3000,
      mergedCount 4000, mergedCount 5000, mergedCount 10000) =
      (167, 334, 667, 1000, 1334, 1667, 3334) := by decide

/-- The block of original subset indices `r : Fin n₀` merged into the `q`-th merged subset,
consisting of all `r` satisfying `r.1 / 3 = q.1`. -/
def tripleBlock (n₀ : ℕ) (q : Fin (mergedCount n₀)) : Finset (Fin n₀) :=
  Finset.univ.filter fun r : Fin n₀ ↦ r.1 / 3 = q.1

theorem tripleBlock_def (n₀ : ℕ) (q : Fin (mergedCount n₀)) :
    tripleBlock n₀ q = Finset.univ.filter fun r : Fin n₀ ↦ r.1 / 3 = q.1 := rfl

@[simp, grind =] theorem mem_tripleBlock_iff {n₀ : ℕ} {q : Fin (mergedCount n₀)} {r : Fin n₀} :
    r ∈ tripleBlock n₀ q ↔ r.1 / 3 = q.1 := by simp [tripleBlock]

/-- Each merged block `tripleBlock n₀ q` contains at most `3` original subset indices. -/
theorem card_tripleBlock_le_three (n₀ : ℕ) (q : Fin (mergedCount n₀)) :
    (tripleBlock n₀ q).card ≤ 3 := by
  have hcard : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun r : Fin n₀ ↦ ⟨r.1 % 3, Nat.mod_lt _ (by omega)⟩)
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) (fun r₁ hr₁ r₂ hr₂ hmod ↦ ?_)
  rw [Finset.mem_coe, mem_tripleBlock_iff] at hr₁ hr₂
  have hmod' : r₁.1 % 3 = r₂.1 % 3 := congr_arg Fin.val hmod
  exact Fin.ext (by omega)

/-- Distinct merged indices have disjoint original index blocks. -/
theorem pairwise_disjoint_tripleBlock (n₀ : ℕ) :
    Pairwise (Function.onFun Disjoint (tripleBlock n₀)) := by
  intro q₁ q₂ hne
  change Disjoint (tripleBlock n₀ q₁) (tripleBlock n₀ q₂)
  rw [Finset.disjoint_left]
  intro r hr₁ hr₂
  rw [mem_tripleBlock_iff] at hr₁ hr₂
  exact hne (Fin.ext (hr₁.symm.trans hr₂))

/-- The blocks `tripleBlock n₀ q` partition `Finset.univ : Finset (Fin n₀)`. -/
@[simp] theorem biUnion_tripleBlock_eq_univ (n₀ : ℕ) :
    (Finset.univ : Finset (Fin (mergedCount n₀))).biUnion (tripleBlock n₀) = Finset.univ := by
  ext r
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_tripleBlock_iff, true_and, iff_true]
  exact ⟨⟨r.1 / 3, div_three_lt_mergedCount r.2⟩, rfl⟩

/-- The `q`-th merged candidate subset, equal to the union of up to three consecutive original
subsets over `tripleBlock n₀ q`. -/
noncomputable def mergedSubset {U : Type*} {n₀ : ℕ} (subset₀ : Fin n₀ → Finset U)
    (q : Fin (mergedCount n₀)) : Finset U := by
  classical
  exact (tripleBlock n₀ q).biUnion subset₀

@[simp, grind =] theorem mem_mergedSubset_iff {U : Type*} {n₀ : ℕ} {subset₀ : Fin n₀ → Finset U}
    {q : Fin (mergedCount n₀)} {k : U} :
    k ∈ mergedSubset subset₀ q ↔ ∃ r : Fin n₀, r.1 / 3 = q.1 ∧ k ∈ subset₀ r := by
  classical
  simp [mergedSubset]

/-- Explicit `Finset.biUnion` formula for `mergedSubset` under decidable equality on `U`. -/
theorem mergedSubset_eq_biUnion {U : Type*} [DecidableEq U] {n₀ : ℕ}
    (subset₀ : Fin n₀ → Finset U) (q : Fin (mergedCount n₀)) :
    mergedSubset subset₀ q = (tripleBlock n₀ q).biUnion subset₀ := by ext k; simp

/-- Selection cost of the `q`-th merged subset, equal to the sum of original selection costs over
`tripleBlock n₀ q`. -/
def mergedCost {n₀ : ℕ} (cost₀ : Fin n₀ → ℕ) (q : Fin (mergedCount n₀)) : ℕ :=
  ∑ r ∈ tripleBlock n₀ q, cost₀ r

theorem mergedCost_def {n₀ : ℕ} (cost₀ : Fin n₀ → ℕ) (q : Fin (mergedCount n₀)) :
    mergedCost cost₀ q = ∑ r ∈ tripleBlock n₀ q, cost₀ r := rfl

/-- Summing `mergedCost` over all merged indices equals the sum of all original subset costs. -/
theorem sum_univ_mergedCost_eq {n₀ : ℕ} (cost₀ : Fin n₀ → ℕ) :
    ∑ q : Fin (mergedCount n₀), mergedCost cost₀ q = ∑ r : Fin n₀, cost₀ r := by
  simp only [mergedCost_def]
  rw [← Finset.sum_biUnion ((pairwise_disjoint_tripleBlock n₀).set_pairwise _),
    biUnion_tripleBlock_eq_univ]

/-- Classical conflict-free Set Covering instance obtained by merging consecutive triples of
`(subset₀, cost₀)`. -/
noncomputable def mergeTriplesSetCover {U : Type*} {n₀ : ℕ} (subset₀ : Fin n₀ → Finset U)
    (cost₀ : Fin n₀ → ℕ) : ConflictSetCover U (Fin (mergedCount n₀)) :=
  ConflictSetCover.ofSetCover (mergedSubset subset₀) (mergedCost cost₀)

theorem mergeTriplesSetCover_def {U : Type*} {n₀ : ℕ} (subset₀ : Fin n₀ → Finset U)
    (cost₀ : Fin n₀ → ℕ) :
    mergeTriplesSetCover subset₀ cost₀ =
      ConflictSetCover.ofSetCover (mergedSubset subset₀) (mergedCost cost₀) := rfl

@[simp, grind =] theorem subset_mergeTriplesSetCover {U : Type*} {n₀ : ℕ}
    (subset₀ : Fin n₀ → Finset U) (cost₀ : Fin n₀ → ℕ) :
    (mergeTriplesSetCover subset₀ cost₀).subset = mergedSubset subset₀ := rfl

@[simp, grind =] theorem cost_mergeTriplesSetCover {U : Type*} {n₀ : ℕ}
    (subset₀ : Fin n₀ → Finset U) (cost₀ : Fin n₀ → ℕ) :
    (mergeTriplesSetCover subset₀ cost₀).cost = mergedCost cost₀ := rfl

@[simp, grind =] theorem conflictCost_mergeTriplesSetCover {U : Type*} {n₀ : ℕ}
    (subset₀ : Fin n₀ → Finset U) (cost₀ : Fin n₀ → ℕ) :
    (mergeTriplesSetCover subset₀ cost₀).conflictCost = 0 := rfl

/-- Expands a selection `J` of merged subset indices into the union of their corresponding
`tripleBlock`s in `Fin n₀`. -/
def expandMergedSelection {n₀ : ℕ} (J : Finset (Fin (mergedCount n₀))) : Finset (Fin n₀) :=
  J.biUnion (tripleBlock n₀)

theorem expandMergedSelection_def {n₀ : ℕ} (J : Finset (Fin (mergedCount n₀))) :
    expandMergedSelection J = J.biUnion (tripleBlock n₀) := rfl

@[simp, grind =] theorem mem_expandMergedSelection_iff {n₀ : ℕ}
    {J : Finset (Fin (mergedCount n₀))} {r : Fin n₀} :
    r ∈ expandMergedSelection J ↔ ∃ q ∈ J, r.1 / 3 = q.1 := by simp [expandMergedSelection]

@[simp] theorem expandMergedSelection_univ (n₀ : ℕ) :
    expandMergedSelection (Finset.univ : Finset (Fin (mergedCount n₀))) = Finset.univ :=
  biUnion_tripleBlock_eq_univ n₀

/-- Expanding a merged selection `J` covers `U` in the original instance if and only if `J` covers
`U` in `mergeTriplesSetCover subset₀ cost₀`. -/
theorem isSetCover_expandMergedSelection_iff {U : Type*} {n₀ : ℕ} (subset₀ : Fin n₀ → Finset U)
    (cost₀ : Fin n₀ → ℕ) (J : Finset (Fin (mergedCount n₀))) :
    (ConflictSetCover.ofSetCover subset₀ cost₀).IsSetCover (expandMergedSelection J) ↔
      (mergeTriplesSetCover subset₀ cost₀).IsSetCover J := by
  simp only [ConflictSetCover.isSetCover_iff, ConflictSetCover.subset_ofSetCover,
    subset_mergeTriplesSetCover, mem_expandMergedSelection_iff, mem_mergedSubset_iff]
  exact ⟨fun h k ↦ let ⟨r, ⟨q, hq, hrq⟩, hk⟩ := h k; ⟨q, hq, r, hrq, hk⟩,
    fun h k ↦ let ⟨q, hq, r, hrq, hk⟩ := h k; ⟨r, ⟨q, hq, hrq⟩, hk⟩⟩

/-- Expanding a merged selection `J` preserves linear covering cost exactly. -/
theorem coverCost_expandMergedSelection {U : Type*} {n₀ : ℕ} (subset₀ : Fin n₀ → Finset U)
    (cost₀ : Fin n₀ → ℕ) (J : Finset (Fin (mergedCount n₀))) :
    (ConflictSetCover.ofSetCover subset₀ cost₀).coverCost (expandMergedSelection J) =
      (mergeTriplesSetCover subset₀ cost₀).coverCost J := by
  rw [ConflictSetCover.coverCost_ofSetCover, ConflictSetCover.coverCost_def,
    cost_mergeTriplesSetCover, expandMergedSelection_def,
    Finset.sum_biUnion ((pairwise_disjoint_tripleBlock n₀).set_pairwise _)]
  rfl

/-- Merging consecutive triples preserves instance feasibility (`HasCover`). -/
theorem hasCover_mergeTriplesSetCover_iff {U : Type*} {n₀ : ℕ} (subset₀ : Fin n₀ → Finset U)
    (cost₀ : Fin n₀ → ℕ) :
    (mergeTriplesSetCover subset₀ cost₀).HasCover ↔
      (ConflictSetCover.ofSetCover subset₀ cost₀).HasCover := by
  rw [ConflictSetCover.hasCover_iff_isSetCover_univ,
    ConflictSetCover.hasCover_iff_isSetCover_univ,
    ← isSetCover_expandMergedSelection_iff subset₀ cost₀ Finset.univ, expandMergedSelection_univ]

/-- For any feasible Set Covering instance, merging triples can only increase or preserve the
optimal linear covering cost because every merged cover expands to an original cover of equal cost.
-/
theorem optCoverCost_le_optCoverCost_mergeTriplesSetCover {U : Type*} {n₀ : ℕ}
    {subset₀ : Fin n₀ → Finset U} {cost₀ : Fin n₀ → ℕ}
    (h : (ConflictSetCover.ofSetCover subset₀ cost₀).HasCover) :
    (ConflictSetCover.ofSetCover subset₀ cost₀).optCoverCost ≤
      (mergeTriplesSetCover subset₀ cost₀).optCoverCost := by
  have hmerged : (mergeTriplesSetCover subset₀ cost₀).HasCover :=
    (hasCover_mergeTriplesSetCover_iff subset₀ cost₀).mpr h
  obtain ⟨J, hJ, heq⟩ := ConflictSetCover.exists_isSetCover_coverCost_eq_optCoverCost hmerged
  have hcov₀ : (ConflictSetCover.ofSetCover subset₀ cost₀).IsSetCover (expandMergedSelection J) :=
    (isSetCover_expandMergedSelection_iff subset₀ cost₀ J).mpr hJ
  calc
    (ConflictSetCover.ofSetCover subset₀ cost₀).optCoverCost
      ≤ (ConflictSetCover.ofSetCover subset₀ cost₀).coverCost (expandMergedSelection J) :=
        ConflictSetCover.optCoverCost_le_coverCost hcov₀
    _ = (mergeTriplesSetCover subset₀ cost₀).coverCost J :=
        coverCost_expandMergedSelection subset₀ cost₀ J
    _ = (mergeTriplesSetCover subset₀ cost₀).optCoverCost := heq

end Merging

/-! ### 2. Calibration parameter $\gamma$ -/

section Calibration

/-- Half-up rounding $\lfloor q + 1/2 \rfloor_+$ of a rational number `q` to `ℕ`. -/
def roundHalfUp (q : ℚ) : ℕ := ⌊q + 1 / 2⌋₊

theorem roundHalfUp_def (q : ℚ) : roundHalfUp q = ⌊q + 1 / 2⌋₊ := rfl

@[simp] theorem roundHalfUp_natCast (n : ℕ) : roundHalfUp (n : ℚ) = n := by
  rw [roundHalfUp_def, Nat.floor_eq_iff (by positivity)]
  exact ⟨by linarith, by linarith⟩

/-- `roundHalfUp` is monotone on `ℚ`. -/
theorem roundHalfUp_mono {q₁ q₂ : ℚ} (h : q₁ ≤ q₂) : roundHalfUp q₁ ≤ roundHalfUp q₂ := by
  rw [roundHalfUp_def, roundHalfUp_def]; exact Nat.floor_mono (by linarith)

/-- Any rational `q ≥ 1` rounds under `roundHalfUp` to at least `1`. -/
theorem one_le_roundHalfUp_of_one_le {q : ℚ} (hq : 1 ≤ q) : 1 ≤ roundHalfUp q := by
  rw [← roundHalfUp_natCast 1]; exact roundHalfUp_mono (by simpa using hq)

variable {U N : Type*}

/-- Maximum subset cost-to-cardinality density $\max (\{1\} \cup \{c_j / |S_j| \mid j \in N\})$
floored at `1`. -/
noncomputable def maxCostDensity [Fintype N] (subset : N → Finset U) (cost : N → ℕ) : ℚ :=
  Finset.max'
    (insert (1 : ℚ) (Finset.univ.image fun j : N ↦ (cost j : ℚ) / ((subset j).card : ℚ)))
    (Finset.insert_nonempty _ _)

/-- `maxCostDensity` is bounded below by `1`. -/
theorem one_le_maxCostDensity [Fintype N] (subset : N → Finset U) (cost : N → ℕ) :
    1 ≤ maxCostDensity subset cost :=
  Finset.le_max' _ (1 : ℚ) (Finset.mem_insert_self (1 : ℚ) _)

/-- Every subset's cost-to-cardinality ratio `c_j / |S_j|` is at most `maxCostDensity subset cost`.
-/
theorem div_card_le_maxCostDensity [Fintype N] (subset : N → Finset U) (cost : N → ℕ) (j : N) :
    (cost j : ℚ) / ((subset j).card : ℚ) ≤ maxCostDensity subset cost :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem (fun k : N ↦ (cost k : ℚ) / ((subset k).card : ℚ))
      (Finset.mem_univ j)))

/-- For every nonempty candidate subset `S_j`, its cost `c_j` is bounded above by
`maxCostDensity subset cost * |S_j|`. -/
theorem cost_le_maxCostDensity_mul_card [Fintype N] (subset : N → Finset U) (cost : N → ℕ)
    {j : N} (hj : (subset j).Nonempty) :
    (cost j : ℚ) ≤ maxCostDensity subset cost * ((subset j).card : ℚ) := by
  have hpos : (0 : ℚ) < ((subset j).card : ℚ) := Nat.cast_pos.mpr hj.card_pos
  exact (div_le_iff₀ hpos).mp (div_card_le_maxCostDensity subset cost j)

/-- Over a nonempty finite index set `N`, `maxCostDensity subset cost` equals
$\max_{j \in N} \max(c_j / |S_j|, 1)$. -/
theorem maxCostDensity_eq_sup_of_nonempty [Fintype N] [Nonempty N] (subset : N → Finset U)
    (cost : N → ℕ) :
    maxCostDensity subset cost =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : N ↦ max ((cost j : ℚ) / ((subset j).card : ℚ)) 1) := by
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · obtain ⟨j₀⟩ := ‹Nonempty N›
      exact le_trans (le_max_right _ _)
        (Finset.le_sup' (f := fun j : N ↦ max ((cost j : ℚ) / ((subset j).card : ℚ)) 1)
          (Finset.mem_univ j₀))
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx'
      exact le_trans (le_max_left _ _)
        (Finset.le_sup' (f := fun j : N ↦ max ((cost j : ℚ) / ((subset j).card : ℚ)) 1)
          (Finset.mem_univ j))
  · exact Finset.sup'_le _ _ fun j _ ↦
      max_le (div_card_le_maxCostDensity subset cost j) (one_le_maxCostDensity subset cost)

/-- `maxCostDensity` is monotone with respect to pointwise subset selection costs. -/
theorem maxCostDensity_mono_cost [Fintype N] (subset : N → Finset U) {cost₁ cost₂ : N → ℕ}
    (hc : cost₁ ≤ cost₂) :
    maxCostDensity subset cost₁ ≤ maxCostDensity subset cost₂ := by
  refine Finset.max'_le _ _ _ fun x hx ↦ ?_
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact one_le_maxCostDensity subset cost₂
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx'
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hc j)) (Nat.cast_nonneg _)).trans
      (div_card_le_maxCostDensity subset cost₂ j)

/-- Calibrated conflict-cost multiplier $\gamma = \lfloor \max_{j \in N} \{c_j / |S_j|, 1\} \rceil$.
-/
noncomputable def benchmarkGamma [Fintype N] (subset : N → Finset U) (cost : N → ℕ) : ℕ :=
  roundHalfUp (maxCostDensity subset cost)

theorem benchmarkGamma_def [Fintype N] (subset : N → Finset U) (cost : N → ℕ) :
    benchmarkGamma subset cost = roundHalfUp (maxCostDensity subset cost) := rfl

/-- The calibration multiplier `benchmarkGamma subset cost` is always at least `1`. -/
theorem one_le_benchmarkGamma [Fintype N] (subset : N → Finset U) (cost : N → ℕ) :
    1 ≤ benchmarkGamma subset cost :=
  one_le_roundHalfUp_of_one_le (one_le_maxCostDensity subset cost)

/-- The calibration multiplier `benchmarkGamma subset cost` is strictly positive. -/
theorem benchmarkGamma_pos [Fintype N] (subset : N → Finset U) (cost : N → ℕ) :
    0 < benchmarkGamma subset cost :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_benchmarkGamma subset cost)

/-- Increasing subset selection costs monotonically increases `benchmarkGamma`. -/
theorem benchmarkGamma_mono_cost [Fintype N] (subset : N → Finset U) {cost₁ cost₂ : N → ℕ}
    (hc : cost₁ ≤ cost₂) :
    benchmarkGamma subset cost₁ ≤ benchmarkGamma subset cost₂ :=
  roundHalfUp_mono (maxCostDensity_mono_cost subset hc)

end Calibration

/-! ### 3. Overlap conflict penalty and $\kappa$-monotonicity -/

section OverlapConflicts

/-- Pairwise overlap conflict cost $\gamma \max\{|S_i \cap S_j| - \kappa, 0\}$ on unordered pairs
`e : Sym2 N`, vanishing on diagonal pairs. -/
noncomputable def overlapConflictCost {U N : Type*} (subset : N → Finset U) (γ κ : ℕ)
    (e : Sym2 N) : ℕ := by
  classical
  exact if e.IsDiag then 0 else γ * (pairInterCard subset e - κ)

theorem overlapConflictCost_def {U N : Type*} [DecidableEq U] [DecidableEq N]
    (subset : N → Finset U) (γ κ : ℕ) (e : Sym2 N) :
    overlapConflictCost subset γ κ e =
      if e.IsDiag then 0 else γ * (pairInterCard subset e - κ) := by
  unfold overlapConflictCost; convert rfl

@[simp] theorem overlapConflictCost_of_isDiag {U N : Type*} (subset : N → Finset U) (γ κ : ℕ)
    {e : Sym2 N} (he : e.IsDiag) :
    overlapConflictCost subset γ κ e = 0 := by classical simp [overlapConflictCost, he]

@[simp, grind =] theorem overlapConflictCost_mk_of_ne {U N : Type*} [DecidableEq U]
    (subset : N → Finset U) (γ κ : ℕ) {i j : N} (hij : i ≠ j) :
    overlapConflictCost subset γ κ s(i, j) = γ * ((subset i ∩ subset j).card - κ) := by
  classical
  rw [overlapConflictCost_def]
  simp only [Sym2.mk_isDiag_iff, hij, ↓reduceIte, pairInterCard_mk]

/-- Over `ℤ`, `overlapConflictCost` on distinct subset indices `i ≠ j` equals the signed maximum
`γ * max (|S_i \cap S_j| - κ) 0`. -/
theorem overlapConflictCost_intCast_eq_max {U N : Type*} [DecidableEq U] (subset : N → Finset U)
    (γ κ : ℕ) {i j : N} (hij : i ≠ j) :
    (overlapConflictCost subset γ κ s(i, j) : ℤ) =
      (γ : ℤ) * max ((pairInterCard subset s(i, j) : ℤ) - (κ : ℤ)) 0 := by
  rw [overlapConflictCost_mk_of_ne subset γ κ hij, pairInterCard_mk, Nat.cast_mul]
  congr 1; omega

/-- `overlapConflictCost` is antitone in the overlap threshold `κ`. -/
theorem overlapConflictCost_anti_kappa {U N : Type*} (subset : N → Finset U) (γ : ℕ) {κ₁ κ₂ : ℕ}
    (hκ : κ₁ ≤ κ₂) (e : Sym2 N) :
    overlapConflictCost subset γ κ₂ e ≤ overlapConflictCost subset γ κ₁ e := by
  classical
  rw [overlapConflictCost_def, overlapConflictCost_def]
  split_ifs
  · exact le_rfl
  · exact Nat.mul_le_mul_left γ (Nat.sub_le_sub_left hκ _)

/-- Benchmark `ConflictSetCover` instance generated from `(subset, cost)` at overlap threshold `κ`,
with pairwise overlap conflict costs calibrated by `benchmarkGamma subset cost`. -/
noncomputable def carrabsInstance {U N : Type*} [Fintype N] (subset : N → Finset U)
    (cost : N → ℕ) (κ : ℕ) : ConflictSetCover U N :=
  ⟨subset, cost, overlapConflictCost subset (benchmarkGamma subset cost) κ⟩

theorem carrabsInstance_def {U N : Type*} [Fintype N] (subset : N → Finset U) (cost : N → ℕ)
    (κ : ℕ) :
    carrabsInstance subset cost κ =
      ⟨subset, cost, overlapConflictCost subset (benchmarkGamma subset cost) κ⟩ := rfl

@[simp, grind =] theorem subset_carrabsInstance {U N : Type*} [Fintype N] (subset : N → Finset U)
    (cost : N → ℕ) (κ : ℕ) : (carrabsInstance subset cost κ).subset = subset := rfl

@[simp, grind =] theorem cost_carrabsInstance {U N : Type*} [Fintype N] (subset : N → Finset U)
    (cost : N → ℕ) (κ : ℕ) : (carrabsInstance subset cost κ).cost = cost := rfl

@[simp, grind =] theorem conflictCost_carrabsInstance {U N : Type*} [Fintype N]
    (subset : N → Finset U) (cost : N → ℕ) (κ : ℕ) :
    (carrabsInstance subset cost κ).conflictCost =
      overlapConflictCost subset (benchmarkGamma subset cost) κ := rfl

/-- Because `0 < benchmarkGamma subset cost`, an unordered pair `e` is an active conflict in
`carrabsInstance subset cost κ` if and only if `e` is off-diagonal and its overlap strictly exceeds
`κ`. -/
theorem mem_activeConflicts_carrabsInstance_iff {U N : Type*} [DecidableEq U] [Fintype N]
    {subset : N → Finset U} {cost : N → ℕ} {κ : ℕ} {e : Sym2 N} :
    e ∈ (carrabsInstance subset cost κ).activeConflicts ↔
      ¬ e.IsDiag ∧ κ < pairInterCard subset e := by
  classical
  rw [ConflictSetCover.mem_activeConflicts_iff, conflictCost_carrabsInstance,
    overlapConflictCost_def]
  constructor
  · rintro ⟨hdiag, hpos⟩
    simp only [hdiag, ↓reduceIte,
      Nat.mul_pos_iff_of_pos_left (benchmarkGamma_pos subset cost), Nat.sub_pos_iff_lt] at hpos
    exact ⟨hdiag, hpos⟩
  · rintro ⟨hdiag, hlt⟩
    refine ⟨hdiag, ?_⟩
    simp only [hdiag, ↓reduceIte]
    exact Nat.mul_pos (benchmarkGamma_pos subset cost) (Nat.sub_pos_iff_lt.mpr hlt)

/-- An unordered pair `s(i, j)` is an active conflict in `carrabsInstance subset cost κ` if and
only if `i ≠ j` and `κ < |S_i ∩ S_j|`. -/
theorem mk_mem_activeConflicts_carrabsInstance_iff {U N : Type*} [DecidableEq U] [Fintype N]
    {subset : N → Finset U} {cost : N → ℕ} {κ : ℕ} {i j : N} :
    s(i, j) ∈ (carrabsInstance subset cost κ).activeConflicts ↔
      i ≠ j ∧ κ < (subset i ∩ subset j).card := by
  rw [mem_activeConflicts_carrabsInstance_iff, Sym2.mk_isDiag_iff, pairInterCard_mk]

/-- Increasing the overlap threshold `κ` shrinks the active conflict set `D(κ)` monotonically. -/
theorem activeConflicts_carrabsInstance_anti {U N : Type*} [Fintype N] (subset : N → Finset U)
    (cost : N → ℕ) {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂) :
    (carrabsInstance subset cost κ₂).activeConflicts ⊆
      (carrabsInstance subset cost κ₁).activeConflicts := by
  classical
  intro e he
  rw [mem_activeConflicts_carrabsInstance_iff] at he ⊢
  exact ⟨he.1, lt_of_le_of_lt hκ he.2⟩

/-- Increasing `κ` monotonically decreases the number of active conflicts `|D(κ)|`. -/
theorem card_activeConflicts_carrabsInstance_anti {U N : Type*} [Fintype N]
    (subset : N → Finset U) (cost : N → ℕ) {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂) :
    (carrabsInstance subset cost κ₂).activeConflicts.card ≤
      (carrabsInstance subset cost κ₁).activeConflicts.card :=
  Finset.card_le_card (activeConflicts_carrabsInstance_anti subset cost hκ)

/-- Unordered off-diagonal pairs of subset indices whose subsets intersect in exactly `m` elements.
-/
noncomputable def exactOverlapPairs {U N : Type*} [Fintype N] (subset : N → Finset U) (m : ℕ) :
    Finset (Sym2 N) := by
  classical
  exact Finset.univ.filter fun e ↦ ¬ e.IsDiag ∧ pairInterCard subset e = m

@[simp, grind =] theorem mem_exactOverlapPairs_iff {U N : Type*} [DecidableEq U] [Fintype N]
    {subset : N → Finset U} {m : ℕ} {e : Sym2 N} :
    e ∈ exactOverlapPairs subset m ↔ ¬ e.IsDiag ∧ pairInterCard subset e = m := by
  classical
  unfold exactOverlapPairs
  rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]; convert Iff.rfl

/-- Exact conflict-count decomposition between `κ = 1` and `κ = 2`: `|D(1)|` equals `|D(2)|` plus
the number of unordered distinct pairs intersecting in exactly `2` elements. -/
theorem card_activeConflicts_carrabsInstance_one_eq {U N : Type*} [Fintype N]
    (subset : N → Finset U) (cost : N → ℕ) :
    (carrabsInstance subset cost 1).activeConflicts.card =
      (carrabsInstance subset cost 2).activeConflicts.card +
        (exactOverlapPairs subset 2).card := by
  classical
  have hdisj : Disjoint (carrabsInstance subset cost 2).activeConflicts
      (exactOverlapPairs subset 2) := by
    rw [Finset.disjoint_left]
    intro e he₂ hex
    rw [mem_activeConflicts_carrabsInstance_iff] at he₂
    rw [mem_exactOverlapPairs_iff] at hex
    omega
  have hunion : (carrabsInstance subset cost 1).activeConflicts =
      (carrabsInstance subset cost 2).activeConflicts ∪ exactOverlapPairs subset 2 := by
    ext e
    rw [Finset.mem_union, mem_activeConflicts_carrabsInstance_iff,
      mem_activeConflicts_carrabsInstance_iff, mem_exactOverlapPairs_iff]
    constructor
    · rintro ⟨hd, h1⟩
      rcases Nat.lt_or_eq_of_le h1 with h2 | heq
      · exact Or.inl ⟨hd, h2⟩
      · exact Or.inr ⟨hd, heq.symm⟩
    · rintro (⟨hd, h2⟩ | ⟨hd, heq⟩) <;> exact ⟨hd, by omega⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- The active conflict counts at `κ = 1` and `κ = 2` coincide if and only if no two distinct
subsets intersect in exactly `2` elements. -/
theorem card_activeConflicts_carrabsInstance_one_eq_two_iff {U N : Type*} [DecidableEq U]
    [Fintype N] (subset : N → Finset U) (cost : N → ℕ) :
    (carrabsInstance subset cost 1).activeConflicts.card =
        (carrabsInstance subset cost 2).activeConflicts.card ↔
      ∀ i j : N, i ≠ j → (subset i ∩ subset j).card ≠ 2 := by
  rw [card_activeConflicts_carrabsInstance_one_eq, Nat.add_eq_left, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun h i j hij ↦ by simpa [hij] using h s(i, j),
    fun h e ↦ Sym2.ind (fun i j ↦ by simpa using h i j) e⟩

/-- Increasing `κ` monotonically decreases `totalCost` on every subset selection `J`. -/
theorem totalCost_carrabsInstance_anti {U N : Type*} [Fintype N] (subset : N → Finset U)
    (cost : N → ℕ) {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂) (J : Finset N) :
    (carrabsInstance subset cost κ₂).totalCost J ≤
      (carrabsInstance subset cost κ₁).totalCost J :=
  ConflictSetCover.totalCost_le_of_le (P₁ := carrabsInstance subset cost κ₂)
    (P₂ := carrabsInstance subset cost κ₁) le_rfl
    (fun e _ ↦ overlapConflictCost_anti_kappa subset (benchmarkGamma subset cost) hκ e) J

/-- Increasing `κ` monotonically decreases `optTotalCost`. -/
theorem optTotalCost_carrabsInstance_anti {U N : Type*} [Fintype N] (subset : N → Finset U)
    (cost : N → ℕ) {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂) :
    (carrabsInstance subset cost κ₂).optTotalCost ≤
      (carrabsInstance subset cost κ₁).optTotalCost := by
  by_cases hcov : (carrabsInstance subset cost κ₁).HasCover
  · exact ConflictSetCover.optTotalCost_le_of_le (P₁ := carrabsInstance subset cost κ₂)
      (P₂ := carrabsInstance subset cost κ₁) hcov rfl le_rfl
      fun e _ ↦ overlapConflictCost_anti_kappa subset (benchmarkGamma subset cost) hκ e
  · have hcov₂ : ¬ (carrabsInstance subset cost κ₂).HasCover := by
      simpa [ConflictSetCover.hasCover_iff] using hcov
    have hemp₂ : {J : Finset N | (carrabsInstance subset cost κ₂).IsSetCover J} = ∅ := by
      ext J; exact ⟨fun hJ ↦ hcov₂ ⟨J, hJ⟩, False.elim⟩
    rw [ConflictSetCover.optTotalCost_def, hemp₂, Set.image_empty, Nat.sInf_empty]
    exact Nat.zero_le _

/-- Full Beasley-to-SCP-CS benchmark pipeline: merges consecutive triples of `(subset₀, cost₀)` and
attaches calibrated pairwise overlap conflict costs at threshold `κ`. -/
noncomputable def beasleyBenchmarkInstance {U : Type*} {n₀ : ℕ} (subset₀ : Fin n₀ → Finset U)
    (cost₀ : Fin n₀ → ℕ) (κ : ℕ) : ConflictSetCover U (Fin (mergedCount n₀)) :=
  carrabsInstance (mergedSubset subset₀) (mergedCost cost₀) κ

theorem beasleyBenchmarkInstance_def {U : Type*} {n₀ : ℕ} (subset₀ : Fin n₀ → Finset U)
    (cost₀ : Fin n₀ → ℕ) (κ : ℕ) :
    beasleyBenchmarkInstance subset₀ cost₀ κ =
      carrabsInstance (mergedSubset subset₀) (mergedCost cost₀) κ := rfl

/-- Feasibility of `beasleyBenchmarkInstance subset₀ cost₀ κ` is equivalent to feasibility of the
original classical Set Covering instance `(subset₀, cost₀)`. -/
theorem hasCover_beasleyBenchmarkInstance_iff {U : Type*} {n₀ : ℕ} (subset₀ : Fin n₀ → Finset U)
    (cost₀ : Fin n₀ → ℕ) (κ : ℕ) :
    (beasleyBenchmarkInstance subset₀ cost₀ κ).HasCover ↔
      (ConflictSetCover.ofSetCover subset₀ cost₀).HasCover := by
  rw [← hasCover_mergeTriplesSetCover_iff subset₀ cost₀]
  simp [beasleyBenchmarkInstance_def]

/-- For any feasible original Set Covering instance `(subset₀, cost₀)`, its optimal linear covering
cost is a lower bound on the optimal total cost of `beasleyBenchmarkInstance subset₀ cost₀ κ`. -/
theorem optCoverCost_le_optTotalCost_beasleyBenchmarkInstance {U : Type*} {n₀ : ℕ}
    {subset₀ : Fin n₀ → Finset U} {cost₀ : Fin n₀ → ℕ}
    (h : (ConflictSetCover.ofSetCover subset₀ cost₀).HasCover) (κ : ℕ) :
    (ConflictSetCover.ofSetCover subset₀ cost₀).optCoverCost ≤
      (beasleyBenchmarkInstance subset₀ cost₀ κ).optTotalCost := by
  have hcov : (beasleyBenchmarkInstance subset₀ cost₀ κ).HasCover :=
    (hasCover_beasleyBenchmarkInstance_iff subset₀ cost₀ κ).mpr h
  have hcc : (mergeTriplesSetCover subset₀ cost₀).coverCost =
      (beasleyBenchmarkInstance subset₀ cost₀ κ).coverCost := by
    ext J; simp [ConflictSetCover.coverCost_def, beasleyBenchmarkInstance_def]
  have hsc : ∀ J, (mergeTriplesSetCover subset₀ cost₀).IsSetCover J ↔
      (beasleyBenchmarkInstance subset₀ cost₀ κ).IsSetCover J := fun J ↦ by
    simp [beasleyBenchmarkInstance_def]
  have heq : (mergeTriplesSetCover subset₀ cost₀).optCoverCost =
      (beasleyBenchmarkInstance subset₀ cost₀ κ).optCoverCost := by
    rw [ConflictSetCover.optCoverCost_def, ConflictSetCover.optCoverCost_def, hcc]
    simp only [hsc]
  exact (optCoverCost_le_optCoverCost_mergeTriplesSetCover h).trans
    (heq.trans_le (ConflictSetCover.optCoverCost_le_optTotalCost hcov))

/-- Increasing `κ` monotonically decreases the optimal total cost of `beasleyBenchmarkInstance`. -/
theorem optTotalCost_beasleyBenchmarkInstance_anti {U : Type*} {n₀ : ℕ}
    (subset₀ : Fin n₀ → Finset U) (cost₀ : Fin n₀ → ℕ) {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂) :
    (beasleyBenchmarkInstance subset₀ cost₀ κ₂).optTotalCost ≤
      (beasleyBenchmarkInstance subset₀ cost₀ κ₁).optTotalCost :=
  optTotalCost_carrabsInstance_anti (mergedSubset subset₀) (mergedCost cost₀) hκ

end OverlapConflicts

/-! ### 4. Concrete strict $\kappa$-separation witness -/

section StrictKappaSeparation

/-- Three-subset family on `Fin 4` witnessing strict separation between `κ = 1` and `κ = 2`:
`0 ↦ {0, 1, 2}`, `1 ↦ {1, 2, 3}`, `2 ↦ {0, 3}`. -/
def kappaStrictSeparationSubset : Fin 3 → Finset (Fin 4)
  | 0 => {0, 1, 2}
  | 1 => {1, 2, 3}
  | 2 => {0, 3}

/-- Selection costs `0 ↦ 1`, `1 ↦ 1`, `2 ↦ 4` paired with `kappaStrictSeparationSubset`. -/
def kappaStrictSeparationCost : Fin 3 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 4

private lemma benchmarkGamma_kappaStrictSeparation :
    benchmarkGamma kappaStrictSeparationSubset kappaStrictSeparationCost = 2 := by
  have hmax : maxCostDensity kappaStrictSeparationSubset kappaStrictSeparationCost = 2 := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · norm_num
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx'
        fin_cases j <;> simp [kappaStrictSeparationSubset, kappaStrictSeparationCost] <;> norm_num
    · have h2 := div_card_le_maxCostDensity kappaStrictSeparationSubset kappaStrictSeparationCost 2
      simp only [kappaStrictSeparationSubset, kappaStrictSeparationCost] at h2
      norm_num at h2; exact h2
  rw [benchmarkGamma_def, hmax]
  exact roundHalfUp_natCast 2

private lemma isSetCover_pair_kappaStrictSeparation :
    ∀ k : Fin 4, ∃ j ∈ ({0, 1} : Finset (Fin 3)), k ∈ kappaStrictSeparationSubset j := by decide

private lemma lower_bound_coverCost_kappaStrictSeparation :
    ∀ J : Finset (Fin 3),
      (∀ k : Fin 4, ∃ j ∈ J, k ∈ kappaStrictSeparationSubset j) →
      J = {0, 1} ∨ 5 ≤ ∑ j ∈ J, kappaStrictSeparationCost j := by decide

/-- Concrete feasible benchmark instance on `(Fin 4, Fin 3)` for which increasing `κ` from `1` to
`2` strictly reduces both the active conflict count (`1` to `0`) and the optimal total cost (`4` to
`2`). -/
theorem exists_carrabsInstance_strict_kappa_separation :
    ∃ (subset : Fin 3 → Finset (Fin 4)) (cost : Fin 3 → ℕ),
      (carrabsInstance subset cost 1).HasCover ∧
      (carrabsInstance subset cost 2).activeConflicts.card <
        (carrabsInstance subset cost 1).activeConflicts.card ∧
      (carrabsInstance subset cost 2).optTotalCost <
        (carrabsInstance subset cost 1).optTotalCost := by
  refine ⟨kappaStrictSeparationSubset, kappaStrictSeparationCost,
    ⟨{0, 1}, isSetCover_pair_kappaStrictSeparation⟩, ?_, ?_⟩
  · have hmem₁ : s((0 : Fin 3), 1) ∈
        (carrabsInstance kappaStrictSeparationSubset kappaStrictSeparationCost
          1).activeConflicts := by
      rw [mk_mem_activeConflicts_carrabsInstance_iff]; decide
    have hemp₂ :
        (carrabsInstance kappaStrictSeparationSubset kappaStrictSeparationCost 2).activeConflicts =
          ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      refine fun e ↦ Sym2.ind (fun i j ↦ ?_) e
      rw [mk_mem_activeConflicts_carrabsInstance_iff]
      fin_cases i <;> fin_cases j <;> decide
    rw [hemp₂, Finset.card_empty]
    exact Finset.card_pos.mpr ⟨_, hmem₁⟩
  · have htot₂_le :
        (carrabsInstance kappaStrictSeparationSubset kappaStrictSeparationCost 2).optTotalCost ≤
          2 := by
      have hcov₂ :
          (carrabsInstance kappaStrictSeparationSubset kappaStrictSeparationCost 2).IsSetCover
            {0, 1} := isSetCover_pair_kappaStrictSeparation
      calc
        (carrabsInstance kappaStrictSeparationSubset kappaStrictSeparationCost 2).optTotalCost
          ≤ (carrabsInstance kappaStrictSeparationSubset kappaStrictSeparationCost 2).totalCost
              {0, 1} := ConflictSetCover.optTotalCost_le_totalCost hcov₂
        _ = 2 := by
          rw [ConflictSetCover.totalCost_def,
            ConflictSetCover.conflictPenalty_pair _ (by decide), ConflictSetCover.coverCost_def,
            cost_carrabsInstance, conflictCost_carrabsInstance,
            benchmarkGamma_kappaStrictSeparation, overlapConflictCost_mk_of_ne _ _ _ (by decide)]
          decide
    have htot₁_ge :
        4 ≤ (carrabsInstance kappaStrictSeparationSubset kappaStrictSeparationCost
          1).optTotalCost := by
      have hhas₁ :
          (carrabsInstance kappaStrictSeparationSubset kappaStrictSeparationCost 1).HasCover :=
        ⟨{0, 1}, isSetCover_pair_kappaStrictSeparation⟩
      obtain ⟨J, hJ, heq⟩ := ConflictSetCover.exists_isSetCover_totalCost_eq_optTotalCost hhas₁
      rw [← heq]
      rcases lower_bound_coverCost_kappaStrictSeparation J hJ with rfl | hge5
      · rw [ConflictSetCover.totalCost_def,
          ConflictSetCover.conflictPenalty_pair _ (by decide), ConflictSetCover.coverCost_def,
          cost_carrabsInstance, conflictCost_carrabsInstance,
          benchmarkGamma_kappaStrictSeparation, overlapConflictCost_mk_of_ne _ _ _ (by decide)]
        decide
      · exact le_trans (by omega) (le_trans hge5
          ((carrabsInstance kappaStrictSeparationSubset kappaStrictSeparationCost
            1).coverCost_le_totalCost J))
    omega

end StrictKappaSeparation

/-! ### 5. Percentage deviations, improved upper bounds, and source discrepancy witnesses -/

section ExperimentalComparison

/-- Lower-bound percentage deviation $100 \cdot (\mathrm{lbBK} - \mathrm{lbM}) / \mathrm{lbBK}$
of a method's lower bound `lbM` relative to the best-known lower bound `lbBK`. -/
noncomputable def lbPctDev (lbBK lbM : ℝ) : ℝ := 100 * (lbBK - lbM) / lbBK

theorem lbPctDev_def (lbBK lbM : ℝ) : lbPctDev lbBK lbM = 100 * (lbBK - lbM) / lbBK := rfl

/-- Upper-bound percentage deviation $100 \cdot (\mathrm{ubM} - \mathrm{ubBK}) / \mathrm{ubBK}$
of a method's upper bound `ubM` relative to the best-known upper bound `ubBK`. -/
noncomputable def ubPctDev (ubBK ubM : ℝ) : ℝ := 100 * (ubM - ubBK) / ubBK

theorem ubPctDev_def (ubBK ubM : ℝ) : ubPctDev ubBK ubM = 100 * (ubM - ubBK) / ubBK := rfl

/-- For a strictly positive reference bound `0 < ubBK`, `ubPctDev ubBK ubM < 0` holds if and only
if `ubM < ubBK` (strictly improved upper bound). -/
theorem ubPctDev_neg_iff {ubBK ubM : ℝ} (hub : 0 < ubBK) :
    ubPctDev ubBK ubM < 0 ↔ ubM < ubBK := by
  rw [ubPctDev_def, div_lt_iff₀ hub]; constructor <;> intro h <;> linarith

/-- For `0 < ubBK`, `ubPctDev ubBK ubM = 0` holds if and only if `ubM = ubBK`. -/
theorem ubPctDev_eq_zero_iff {ubBK ubM : ℝ} (hub : 0 < ubBK) :
    ubPctDev ubBK ubM = 0 ↔ ubM = ubBK := by
  rw [ubPctDev_def, div_eq_zero_iff]
  have hne : ubBK ≠ 0 := ne_of_gt hub
  exact ⟨fun h ↦ h.elim (fun h₀ ↦ by linarith) (fun h₀ ↦ (hne h₀).elim),
    fun h ↦ Or.inl (by linarith)⟩

/-- For `0 < ubBK`, `0 ≤ ubPctDev ubBK ubM` holds if and only if `ubBK ≤ ubM`. -/
theorem ubPctDev_nonneg_iff {ubBK ubM : ℝ} (hub : 0 < ubBK) :
    0 ≤ ubPctDev ubBK ubM ↔ ubBK ≤ ubM := by
  rw [ubPctDev_def, le_div_iff₀ hub]; constructor <;> intro h <;> linarith

/-- For a strictly positive reference bound `0 < lbBK`, `lbPctDev lbBK lbM < 0` holds if and only
if `lbBK < lbM` (strictly improved lower bound). -/
theorem lbPctDev_neg_iff {lbBK lbM : ℝ} (hlb : 0 < lbBK) :
    lbPctDev lbBK lbM < 0 ↔ lbBK < lbM := by
  rw [lbPctDev_def, div_lt_iff₀ hlb]; constructor <;> intro h <;> linarith

/-- For `0 < lbBK`, `lbPctDev lbBK lbM = 0` holds if and only if `lbM = lbBK`. -/
theorem lbPctDev_eq_zero_iff {lbBK lbM : ℝ} (hlb : 0 < lbBK) :
    lbPctDev lbBK lbM = 0 ↔ lbM = lbBK := by
  rw [lbPctDev_def, div_eq_zero_iff]
  have hne : lbBK ≠ 0 := ne_of_gt hlb
  exact ⟨fun h ↦ h.elim (fun h₀ ↦ by linarith) (fun h₀ ↦ (hne h₀).elim),
    fun h ↦ Or.inl (by linarith)⟩

/-- For `0 < lbBK`, `0 ≤ lbPctDev lbBK lbM` holds if and only if `lbM ≤ lbBK`. -/
theorem lbPctDev_nonneg_iff {lbBK lbM : ℝ} (hlb : 0 < lbBK) :
    0 ≤ lbPctDev lbBK lbM ↔ lbM ≤ lbBK := by
  rw [lbPctDev_def, le_div_iff₀ hlb]; constructor <;> intro h <;> linarith

/-- The `(Old, New)` upper-bound pairs listed in the improved-upper-bounds summary table:
`scp54 (κ = 1)`, `scpcyc08 (κ = 1)`, `scpcyc10 (κ = 1)`, `scpc1 (κ = 2)`, `scpcyc08 (κ = 2)`,
`scpcyc09 (κ = 2)`, `scpcyc10 (κ = 2)`, and `scpcyc11 (κ = 2)`. -/
def table2ImprovedBounds : List (ℕ × ℕ) :=
  [(1360, 1348), (908, 907), (5728, 5684), (1583, 1518),
   (659, 645), (1721, 1659), (4441, 4240), (11391, 10476)]

theorem table2ImprovedBounds_def :
    table2ImprovedBounds =
      [(1360, 1348), (908, 907), (5728, 5684), (1583, 1518),
       (659, 645), (1721, 1659), (4441, 4240), (11391, 10476)] := rfl

/-- The improved-upper-bounds summary table contains exactly `8` entries. -/
@[simp] theorem table2ImprovedBounds_length : table2ImprovedBounds.length = 8 := rfl

/-- The improved-upper-bounds summary table count (`8`) differs from the prose count (`9`). -/
theorem table2ImprovedBounds_length_ne_nine : table2ImprovedBounds.length ≠ 9 := by decide

/-- Every `(Old, New)` entry in `table2ImprovedBounds` satisfies `New < Old`. -/
theorem forall_table2ImprovedBounds_lt : ∀ p ∈ table2ImprovedBounds, p.2 < p.1 := by decide

/-- Every `(Old, New)` entry in `table2ImprovedBounds` has strictly negative `ubPctDev`. -/
theorem forall_table2ImprovedBounds_ubPctDev_neg :
    ∀ p ∈ table2ImprovedBounds, ubPctDev (p.1 : ℝ) (p.2 : ℝ) < 0 := by
  intro p hp
  have hlt : p.2 < p.1 := forall_table2ImprovedBounds_lt p hp
  have hpos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hlt)
  exact (ubPctDev_neg_iff hpos).mpr (Nat.cast_lt.mpr hlt)

/-- No `ConflictSetCover` instance admits `25` as a valid lower bound and `23` as a valid upper
bound (`scpe2`, `κ = 2`). -/
theorem not_validBounds_scpe2_kappa2 :
    ∀ {U N : Type*} (P : ConflictSetCover U N),
      ¬ (P.IsValidLowerBound 25 ∧ P.IsValidUpperBound 23) := by
  intro U N P ⟨hlb, hub⟩
  have hle : (25 : ℝ) ≤ 23 := P.validLowerBound_le_validUpperBound hlb hub
  norm_num at hle

/-- No `ConflictSetCover` instance admits `23` as a valid lower bound and `22` as a valid upper
bound (`scpe3`, `κ = 2`). -/
theorem not_validBounds_scpe3_kappa2 :
    ∀ {U N : Type*} (P : ConflictSetCover U N),
      ¬ (P.IsValidLowerBound 23 ∧ P.IsValidUpperBound 22) := by
  intro U N P ⟨hlb, hub⟩
  have hle : (23 : ℝ) ≤ 22 := P.validLowerBound_le_validUpperBound hlb hub
  norm_num at hle

/-- Treating `23` as the best-known upper bound and `25` as the method upper bound on `scpe2`
(`κ = 2`) yields `ubPctDev 23 25 = 200 / 23 ∈ (8.69, 8.70)`, matching the reported `8.7` deviation.
-/
theorem ubPctDev_scpe2_kappa2 :
    ubPctDev 23 25 = 200 / 23 ∧ (8.69 : ℝ) < ubPctDev 23 25 ∧ ubPctDev 23 25 < 8.70 := by
  rw [ubPctDev_def]; norm_num

/-- Treating `22` as the best-known upper bound and `23` as the method upper bound on `scpe3`
(`κ = 2`) yields `ubPctDev 22 23 = 100 / 22 ∈ (4.54, 4.55)`, matching the reported `4.5` deviation.
-/
theorem ubPctDev_scpe3_kappa2 :
    ubPctDev 22 23 = 100 / 22 ∧ (4.54 : ℝ) < ubPctDev 22 23 ∧ ubPctDev 22 23 < 4.55 := by
  rw [ubPctDev_def]; norm_num

/-- Dimension and conflict-count comparisons for the extremal Grossman-Wool instances `scpcyc06`
(`|U| = 240, |N| = 64, |D|_1 = 281, |D|_2 = 153`) and `scpcyc11`
(`|U| = 28160, |N| = 3755, |D|_1 = 35487, |D|_2 = 21072`) relative to `(167, 1000, 3334)` and
$\binom{|N|}{2}$. -/
theorem table1_grossman_wool_range_and_conflict_bounds :
    (64 < 167 ∧ 1000 < 28160 ∧ 3334 < 3755) ∧
      (153 ≤ 281 ∧ 281 ≤ Nat.choose 64 2) ∧
      (21072 ≤ 35487 ∧ 35487 ≤ Nat.choose 3755 2) := by
  rw [Nat.choose_two_right, Nat.choose_two_right]; omega

end ExperimentalComparison

end Papers.arxiv_2504_14506

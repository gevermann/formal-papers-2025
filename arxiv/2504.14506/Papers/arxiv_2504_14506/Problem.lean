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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The Set Covering Problem with Conflicts on Sets: Problem Formulation and Combinatorial Structure

Formalization of the combinatorial formulation, optimality theory, dominance properties,
conflict-free specialization, and worked six-element and positive-penalty instances for the Set
Covering Problem with Conflicts on Sets (SCP-CS) from Roberto Montemanni and Derek H. Smith,
*On Solving the Set Covering Problem with Conflicts on Sets*, `arXiv:2504.14506v1`.

Given a universe $U$ of elements, an index type $N$ of candidate subsets $S_j \subseteq U$ with
selection costs $c_j \in \mathbb{N}$, and symmetric pairwise conflict penalties
$d_{ij} \in \mathbb{N}$ paid whenever two distinct subsets $S_i$ and $S_j$ are selected
simultaneously, the Set Covering Problem with Conflicts on Sets seeks a subset selection covering
$U$ that minimizes the sum of selection costs and pairwise conflict penalties.

## Main declarations

- **Core carrier and classical Set Covering specialization**:
  - `Papers.arxiv_2504_14506.ConflictSetCover`: problem instance bundling `subset : N → Finset U`,
    `cost : N → ℕ`, and symmetric pairwise `conflictCost : Sym2 N → ℕ`.
  - `Papers.arxiv_2504_14506.ConflictSetCover.IsSetCover`,
    `Papers.arxiv_2504_14506.ConflictSetCover.HasCover`,
    `Papers.arxiv_2504_14506.ConflictSetCover.coverCost`,
    `Papers.arxiv_2504_14506.ConflictSetCover.ofSetCover`:
    universe coverage predicate, feasibility predicate, linear covering cost, and zero-conflict
    embedding of classical Set Covering instances.
- **Active conflict set, pairwise conflict penalty, and total objective**:
  - `Papers.arxiv_2504_14506.ConflictSetCover.activeConflicts`,
    `Papers.arxiv_2504_14506.ConflictSetCover.selectedActiveConflicts`,
    `Papers.arxiv_2504_14506.ConflictSetCover.card_activeConflicts_le_choose_two`:
    the active conflict set $D = \{\{i, j\} \mid i \neq j,\, d_{ij} > 0\}$, its restriction to a
    selection $J$, and the $\binom{|N|}{2}$ cardinality bound.
  - `Papers.arxiv_2504_14506.ConflictSetCover.conflictPenalty`,
    `Papers.arxiv_2504_14506.ConflictSetCover.conflictPenalty_eq_sum_activeConflicts`,
    `Papers.arxiv_2504_14506.ConflictSetCover.conflictPenalty_eq_sum_lt`,
    `Papers.arxiv_2504_14506.ConflictSetCover.totalCost`:
    unordered off-diagonal conflict penalty, equivalence with summing over active conflicts in $D$
    and with the ordered double sum $\sum_{i \in J} \sum_{j \in J,\, i < j} d_{ij}$, and total
    objective cost.
- **Optimality and primal-dual bounds**:
  - `Papers.arxiv_2504_14506.ConflictSetCover.IsOptimalCover`,
    `Papers.arxiv_2504_14506.ConflictSetCover.exists_isOptimalCover`,
    `Papers.arxiv_2504_14506.ConflictSetCover.optTotalCost`,
    `Papers.arxiv_2504_14506.ConflictSetCover.optCoverCost`:
    optimal set covers, existence of optimal covers under feasibility, and optimal total and linear
    covering values.
  - `Papers.arxiv_2504_14506.ConflictSetCover.IsValidLowerBound`,
    `Papers.arxiv_2504_14506.ConflictSetCover.IsValidUpperBound`,
    `Papers.arxiv_2504_14506.ConflictSetCover.validLowerBound_le_validUpperBound`,
    `Papers.arxiv_2504_14506.ConflictSetCover.isOptimalCover_of_isValidLowerBound_lt_add_one`:
    real-valued primal-dual bounding predicates, weak duality inequality, and integrality gap `< 1`
    optimality certificate.
- **Subset-collection representation and dominance elimination**:
  - `Papers.arxiv_2504_14506.ConflictSetCover.subsetCollection`,
    `Papers.arxiv_2504_14506.ConflictSetCover.selectedSubsets`,
    `Papers.arxiv_2504_14506.ConflictSetCover.isSetCover_iff_selectedSubsets_biUnion`:
    collection $S = \{S_j \mid j \in N\}$ and selected subcollection $W \subseteq S$.
  - `Papers.arxiv_2504_14506.ConflictSetCover.IsSetCover.erase_of_subset`,
    `Papers.arxiv_2504_14506.ConflictSetCover.totalCost_erase_le`,
    `Papers.arxiv_2504_14506.ConflictSetCover.exists_isOptimalCover_injOn_subset`:
    dominated/duplicate subset elimination and existence of an optimal index selection injective on
    subsets.
- **Conflict-free Set Cover specialization**:
  - `Papers.arxiv_2504_14506.ConflictSetCover.conflictGraph`,
    `Papers.arxiv_2504_14506.ConflictSetCover.conflictPenalty_eq_zero_iff_isIndepSet`,
    `Papers.arxiv_2504_14506.ConflictSetCover.IsOptimalCover.isIndepSet_of_sum_cost_lt`:
    conflict graph on $N$, equivalence between zero conflict penalty and graph independence, and
    reduction to conflict-free Set Cover under large conflict penalties.
- **Worked Figure 1 instance and positive-penalty optimal witness**:
  - `Papers.arxiv_2504_14506.pairInterCard`, `Papers.arxiv_2504_14506.fig1Subset`,
    `Papers.arxiv_2504_14506.fig1Instance`, `Papers.arxiv_2504_14506.fig1OptSelection`,
    `Papers.arxiv_2504_14506.not_isSetCover_fig1Instance_of_card_le_two`,
    `Papers.arxiv_2504_14506.isOptimalCover_fig1OptSelection`,
    `Papers.arxiv_2504_14506.optTotalCost_fig1Instance`,
    `Papers.arxiv_2504_14506.isOptimalCover_fig1Instance_iff`:
    complete analysis of the six-element, six-subset example with optimal cost $3\alpha$ and unique
    optimal selection `{0, 4, 5}` for $\alpha, \beta > 0$.
  - `Papers.arxiv_2504_14506.positivePenaltyOptWitness`,
    `Papers.arxiv_2504_14506.hasCover_positivePenaltyOptWitness`,
    `Papers.arxiv_2504_14506.optTotalCost_positivePenaltyOptWitness`,
    `Papers.arxiv_2504_14506.conflictPenalty_pos_of_isSetCover_positivePenaltyOptWitness`:
    concrete instance confirming that every feasible and optimal set cover may incur a strictly
    positive conflict penalty.

## Source correspondence

- **Section I** (Introduction): classical Set Covering Problem (`IsSetCover`, `coverCost`,
  `ofSetCover`, `optCoverCost`) and Conflict-Free Set Covering specialization (`conflictGraph`,
  `conflictPenalty_eq_zero_iff_isIndepSet`, `IsOptimalCover.isIndepSet_of_sum_cost_lt`).
- **Section II** (Problem Description): formal SCP-CS instance (`ConflictSetCover`),
  active conflict set $D$ (`activeConflicts`), pairwise conflict penalty and total cost
  (`conflictPenalty`, `conflictPenalty_eq_sum_activeConflicts`, `conflictPenalty_eq_sum_lt`,
  `totalCost`), subset collection $W \subseteq S$ (`subsetCollection`, `selectedSubsets`,
  `isSetCover_iff_selectedSubsets_biUnion`, `exists_isOptimalCover_injOn_subset`), and primal-dual
  optimality theory (`IsOptimalCover`, `optTotalCost`, `IsValidLowerBound`, `IsValidUpperBound`).
- **Figure 1**: six-element overlap-penalty example with optimal cost $3\alpha$
  (`pairInterCard`, `fig1Subset`, `fig1Instance`, `fig1OptSelection`,
  `isOptimalCover_fig1OptSelection`, `optTotalCost_fig1Instance`, `isOptimalCover_fig1Instance_iff`)
  and positive-penalty optimal cost witness (`positivePenaltyOptWitness`,
  `optTotalCost_positivePenaltyOptWitness`,
  `conflictPenalty_pos_of_isSetCover_positivePenaltyOptWitness`).
-/

@[expose] public section

namespace Papers.arxiv_2504_14506

/-! ### 1. Core carrier and classical Set Covering specialization -/

/-- An instance of the Set Covering Problem with Conflicts on Sets (SCP-CS) over a universe `U` of
elements and an index type `N` of candidate subsets. -/
@[ext]
structure ConflictSetCover (U N : Type*) where
  /-- The candidate subset $S_j \subseteq U$ associated with index $j \in N$. -/
  subset : N → Finset U
  /-- The non-negative integer selection cost $c_j$ incurred when subset $j \in N$ is selected. -/
  cost : N → ℕ
  /-- The symmetric pairwise conflict penalty $d_{ij}$ on unordered pairs in $\mathrm{Sym}^2(N)$. -/
  conflictCost : Sym2 N → ℕ

namespace ConflictSetCover

section Coverage

variable {U N : Type*}

/-- A finite index selection `J` is a set cover for `P` if every element of `U` belongs to
`P.subset j` for at least one `j ∈ J`. -/
def IsSetCover (P : ConflictSetCover U N) (J : Finset N) : Prop :=
  ∀ k : U, ∃ j ∈ J, k ∈ P.subset j

theorem isSetCover_def (P : ConflictSetCover U N) (J : Finset N) :
    P.IsSetCover J = ∀ k : U, ∃ j ∈ J, k ∈ P.subset j := rfl

@[simp, grind =] theorem isSetCover_iff {P : ConflictSetCover U N} {J : Finset N} :
    P.IsSetCover J ↔ ∀ k : U, ∃ j ∈ J, k ∈ P.subset j := Iff.rfl

/-- Superset selections preserve the set-covering property. -/
theorem IsSetCover.mono {P : ConflictSetCover U N} {J₁ J₂ : Finset N}
    (hcov : P.IsSetCover J₁) (hsub : J₁ ⊆ J₂) : P.IsSetCover J₂ :=
  fun k ↦ let ⟨j, hj, hk⟩ := hcov k; ⟨j, hsub hj, hk⟩

/-- Instances with identical subset families have identical set covers. -/
theorem isSetCover_congr {P₁ P₂ : ConflictSetCover U N} (hs : P₁.subset = P₂.subset)
    {J : Finset N} : P₁.IsSetCover J ↔ P₂.IsSetCover J := by simp [hs]

/-- Over a finite decidable universe, `J` is a set cover if and only if the union
$\bigcup_{j \in J} S_j$ equals `Finset.univ`. -/
theorem isSetCover_iff_biUnion_eq_univ [Fintype U] [DecidableEq U]
    {P : ConflictSetCover U N} {J : Finset N} :
    P.IsSetCover J ↔ J.biUnion P.subset = Finset.univ := by simp [Finset.ext_iff]

/-- Over a nonempty ground set `U`, the empty selection `∅` is never a set cover. -/
theorem not_isSetCover_empty [Nonempty U] (P : ConflictSetCover U N) :
    ¬ P.IsSetCover ∅ := by
  obtain ⟨k⟩ := ‹Nonempty U›
  exact fun h ↦ let ⟨_, hj, _⟩ := h k; Finset.notMem_empty _ hj

/-- An instance `P` is feasible if it admits at least one finite set cover. -/
def HasCover (P : ConflictSetCover U N) : Prop := ∃ J : Finset N, P.IsSetCover J

theorem hasCover_def (P : ConflictSetCover U N) :
    P.HasCover = ∃ J : Finset N, P.IsSetCover J := rfl

@[simp, grind =] theorem hasCover_iff {P : ConflictSetCover U N} :
    P.HasCover ↔ ∃ J : Finset N, P.IsSetCover J := Iff.rfl

/-- Any set cover witnesses feasibility of `P`. -/
theorem IsSetCover.hasCover {P : ConflictSetCover U N} {J : Finset N} (hJ : P.IsSetCover J) :
    P.HasCover := ⟨J, hJ⟩

/-- Over a finite index set, `P` admits a finite set cover if and only if `Finset.univ` covers
`U`. -/
theorem hasCover_iff_isSetCover_univ [Fintype N] {P : ConflictSetCover U N} :
    P.HasCover ↔ P.IsSetCover Finset.univ :=
  ⟨fun ⟨J, hJ⟩ ↦ hJ.mono (Finset.subset_univ J), fun h ↦ ⟨Finset.univ, h⟩⟩

/-- Linear subset-selection cost $\sum_{j \in J} c_j$ of an index selection `J`. -/
def coverCost (P : ConflictSetCover U N) (J : Finset N) : ℕ := ∑ j ∈ J, P.cost j

theorem coverCost_def (P : ConflictSetCover U N) (J : Finset N) :
    P.coverCost J = ∑ j ∈ J, P.cost j := rfl

@[simp] theorem coverCost_empty (P : ConflictSetCover U N) : P.coverCost ∅ = 0 := Finset.sum_empty

@[simp] theorem coverCost_singleton (P : ConflictSetCover U N) (j : N) :
    P.coverCost {j} = P.cost j := Finset.sum_singleton _ _

/-- Linear covering cost is monotone with respect to subset inclusion. -/
theorem coverCost_mono (P : ConflictSetCover U N) {J₁ J₂ : Finset N} (h : J₁ ⊆ J₂) :
    P.coverCost J₁ ≤ P.coverCost J₂ := Finset.sum_le_sum_of_subset h

/-- Linear covering cost is monotone with respect to pointwise subset costs. -/
theorem coverCost_le_of_le {P₁ P₂ : ConflictSetCover U N} (hc : P₁.cost ≤ P₂.cost)
    (J : Finset N) : P₁.coverCost J ≤ P₂.coverCost J := Finset.sum_le_sum fun j _ ↦ hc j

/-- Embeds a classical conflict-free Set Covering Problem instance `(subset, cost)` into
`ConflictSetCover` with zero pairwise conflict penalties. -/
def ofSetCover (subset : N → Finset U) (cost : N → ℕ) : ConflictSetCover U N := ⟨subset, cost, 0⟩

theorem ofSetCover_def (subset : N → Finset U) (cost : N → ℕ) :
    ofSetCover subset cost = ⟨subset, cost, 0⟩ := rfl

@[simp, grind =] theorem subset_ofSetCover (subset : N → Finset U) (cost : N → ℕ) :
    (ofSetCover subset cost).subset = subset := rfl

@[simp, grind =] theorem cost_ofSetCover (subset : N → Finset U) (cost : N → ℕ) :
    (ofSetCover subset cost).cost = cost := rfl

@[simp, grind =] theorem conflictCost_ofSetCover (subset : N → Finset U) (cost : N → ℕ) :
    (ofSetCover subset cost).conflictCost = 0 := rfl

@[simp] theorem coverCost_ofSetCover (subset : N → Finset U) (cost : N → ℕ) (J : Finset N) :
    (ofSetCover subset cost).coverCost J = ∑ j ∈ J, cost j := rfl

end Coverage

/-! ### 2. Active conflict set, conflict penalty, and total objective cost -/

section Conflicts

variable {U N : Type*}

/-- The active conflict set $D$ consisting of unordered pairs of distinct subset indices with
strictly positive pairwise conflict cost. -/
noncomputable def activeConflicts [Fintype N] (P : ConflictSetCover U N) : Finset (Sym2 N) := by
  classical
  exact Finset.univ.filter fun e ↦ ¬ e.IsDiag ∧ 0 < P.conflictCost e

@[simp, grind =] theorem mem_activeConflicts_iff [Fintype N] {P : ConflictSetCover U N}
    {e : Sym2 N} : e ∈ P.activeConflicts ↔ ¬ e.IsDiag ∧ 0 < P.conflictCost e := by
  classical
  simp [activeConflicts]

/-- An unordered pair `s(i, j)` belongs to `P.activeConflicts` if and only if `i ≠ j` and
`0 < P.conflictCost s(i, j)`. -/
@[grind =] theorem mk_mem_activeConflicts_iff [Fintype N] {P : ConflictSetCover U N} {i j : N} :
    s(i, j) ∈ P.activeConflicts ↔ i ≠ j ∧ 0 < P.conflictCost s(i, j) := by simp

/-- Every active conflict is off-diagonal. -/
theorem not_isDiag_of_mem_activeConflicts [Fintype N] {P : ConflictSetCover U N} {e : Sym2 N}
    (he : e ∈ P.activeConflicts) : ¬ e.IsDiag := (mem_activeConflicts_iff.mp he).1

/-- Every active conflict has strictly positive conflict cost. -/
theorem conflictCost_pos_of_mem_activeConflicts [Fintype N] {P : ConflictSetCover U N} {e : Sym2 N}
    (he : e ∈ P.activeConflicts) : 0 < P.conflictCost e := (mem_activeConflicts_iff.mp he).2

@[simp] theorem activeConflicts_ofSetCover [Fintype N] (subset : N → Finset U) (cost : N → ℕ) :
    (ofSetCover subset cost).activeConflicts = ∅ := by ext e; simp

/-- The number of active conflicts $|D|$ is at most $\binom{|N|}{2}$. -/
theorem card_activeConflicts_le_choose_two [Fintype N] (P : ConflictSetCover U N) :
    P.activeConflicts.card ≤ (Fintype.card N).choose 2 := by
  classical
  have hcard : ((Finset.univ : Finset N).powersetCard 2).card = (Fintype.card N).choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn Sym2.toFinset (fun e he ↦ ?_) (fun e₁ _ e₂ _ h ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _,
      Sym2.card_toFinset_of_not_isDiag e (not_isDiag_of_mem_activeConflicts he)⟩
  · ext x
    simpa [Sym2.mem_toFinset] using Finset.ext_iff.mp h x

/-- The active conflicts in $D$ whose endpoints both lie in the selection `J`. -/
noncomputable def selectedActiveConflicts [Fintype N] (P : ConflictSetCover U N)
    (J : Finset N) : Finset (Sym2 N) := by
  classical
  exact P.activeConflicts.filter fun e ↦ ∀ a ∈ e, a ∈ J

@[simp, grind =] theorem mem_selectedActiveConflicts_iff [Fintype N] {P : ConflictSetCover U N}
    {J : Finset N} {e : Sym2 N} :
    e ∈ P.selectedActiveConflicts J ↔ e ∈ P.activeConflicts ∧ ∀ a ∈ e, a ∈ J := by
  classical
  simp [selectedActiveConflicts]

/-- Characterization of `s(i, j) ∈ P.selectedActiveConflicts J`. -/
@[grind =] theorem mk_mem_selectedActiveConflicts_iff [Fintype N] {P : ConflictSetCover U N}
    {J : Finset N} {i j : N} :
    s(i, j) ∈ P.selectedActiveConflicts J ↔
      s(i, j) ∈ P.activeConflicts ∧ i ∈ J ∧ j ∈ J := by simp

/-- Every selected active conflict is an active conflict. -/
theorem selectedActiveConflicts_subset_activeConflicts [Fintype N] (P : ConflictSetCover U N)
    (J : Finset N) : P.selectedActiveConflicts J ⊆ P.activeConflicts :=
  fun _ he ↦ (mem_selectedActiveConflicts_iff.mp he).1

@[simp] theorem selectedActiveConflicts_empty [Fintype N] (P : ConflictSetCover U N) :
    P.selectedActiveConflicts ∅ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e
  induction e using Sym2.ind with
  | _ i j => rw [mk_mem_selectedActiveConflicts_iff]; simp

@[simp] theorem selectedActiveConflicts_univ [Fintype N] (P : ConflictSetCover U N) :
    P.selectedActiveConflicts Finset.univ = P.activeConflicts := by ext e; simp

/-- Pairwise conflict penalty incurred by selecting subset indices `J`, summing `P.conflictCost e`
over all unordered pairs of distinct elements in `J`. -/
noncomputable def conflictPenalty (P : ConflictSetCover U N) (J : Finset N) : ℕ := by
  classical
  exact ∑ e ∈ J.sym2.filter (fun e ↦ ¬ e.IsDiag), P.conflictCost e

/-- Explicit filtered-sum formula for `conflictPenalty` under decidable equality on `N`. -/
theorem conflictPenalty_eq_sum_filter [DecidableEq N] (P : ConflictSetCover U N) (J : Finset N) :
    P.conflictPenalty J = ∑ e ∈ J.sym2.filter (fun e ↦ ¬ e.IsDiag), P.conflictCost e := by
  unfold conflictPenalty
  congr 1
  apply Finset.filter_congr_decidable

@[simp]
theorem conflictPenalty_empty (P : ConflictSetCover U N) : P.conflictPenalty ∅ = 0 := by
  classical
  simp [conflictPenalty]

@[simp]
theorem conflictPenalty_singleton (P : ConflictSetCover U N) (j : N) :
    P.conflictPenalty {j} = 0 := by
  classical
  unfold conflictPenalty
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [Finset.mem_filter, Finset.mem_sym2_iff] at he
  rcases e with ⟨a, b⟩
  have ha : a = j := Finset.mem_singleton.mp (he.1 a (Sym2.mem_mk_left a b))
  have hb : b = j := Finset.mem_singleton.mp (he.1 b (Sym2.mem_mk_right a b))
  exact (he.2 (Sym2.mk_isDiag_iff.mpr (ha.trans hb.symm))).elim

/-- On a two-element selection `{i, j}` with `i ≠ j`, the conflict penalty equals `d_{ij}`. -/
theorem conflictPenalty_pair [DecidableEq N] (P : ConflictSetCover U N) {i j : N} (hij : i ≠ j) :
    P.conflictPenalty ({i, j} : Finset N) = P.conflictCost s(i, j) := by
  rw [conflictPenalty_eq_sum_filter]
  have hfilter : ({i, j} : Finset N).sym2.filter (fun e ↦ ¬ e.IsDiag) = {s(i, j)} := by
    ext e
    rcases e with ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, Finset.mem_insert,
      Finset.mem_singleton, Sym2.mk_isDiag_iff, Sym2.eq_iff]
    grind
  rw [hfilter, Finset.sum_singleton]

/-- Pairwise conflict penalty is monotone with respect to subset inclusion. -/
theorem conflictPenalty_mono (P : ConflictSetCover U N) {J₁ J₂ : Finset N} (h : J₁ ⊆ J₂) :
    P.conflictPenalty J₁ ≤ P.conflictPenalty J₂ := by
  classical
  unfold conflictPenalty
  refine Finset.sum_le_sum_of_subset ?_
  exact Finset.filter_subset_filter _ (Finset.sym2_mono h)

/-- Pairwise conflict penalty is monotone with respect to off-diagonal conflict costs. -/
theorem conflictPenalty_le_of_le {P₁ P₂ : ConflictSetCover U N}
    (hd : ∀ e, ¬ e.IsDiag → P₁.conflictCost e ≤ P₂.conflictCost e) (J : Finset N) :
    P₁.conflictPenalty J ≤ P₂.conflictPenalty J := by
  classical
  unfold conflictPenalty
  refine Finset.sum_le_sum fun e he ↦ hd e (Finset.mem_filter.mp he).2

@[simp]
theorem conflictPenalty_ofSetCover (subset : N → Finset U) (cost : N → ℕ) (J : Finset N) :
    (ofSetCover subset cost).conflictPenalty J = 0 := by
  classical
  simp [conflictPenalty]

/-- Over a finite index set, the conflict penalty equals the sum of conflict costs over active
conflicts in $D$ whose endpoints both lie in `J`. -/
theorem conflictPenalty_eq_sum_activeConflicts [Fintype N] (P : ConflictSetCover U N)
    (J : Finset N) :
    P.conflictPenalty J = ∑ e ∈ P.selectedActiveConflicts J, P.conflictCost e := by
  classical
  rw [conflictPenalty_eq_sum_filter]
  symm
  refine Finset.sum_subset (fun e he ↦ ?_) (fun e he hnot ↦ ?_)
  · rw [mem_selectedActiveConflicts_iff, mem_activeConflicts_iff] at he
    exact Finset.mem_filter.mpr ⟨Finset.mem_sym2_iff.mpr he.2, he.1.1⟩
  · rw [Finset.mem_filter, Finset.mem_sym2_iff] at he
    by_contra hne
    exact hnot (mem_selectedActiveConflicts_iff.mpr
      ⟨mem_activeConflicts_iff.mpr ⟨he.2, Nat.pos_of_ne_zero hne⟩, he.1⟩)

/-- Over a linearly ordered index set, the conflict penalty equals the ordered double sum
$\sum_{i \in J} \sum_{j \in J,\, i < j} d_{ij}$. -/
theorem conflictPenalty_eq_sum_lt [LinearOrder N] (P : ConflictSetCover U N) (J : Finset N) :
    P.conflictPenalty J = ∑ i ∈ J, ∑ j ∈ J.filter (i < ·), P.conflictCost s(i, j) := by
  rw [conflictPenalty_eq_sum_filter,
    Finset.sum_sigma' J (fun i ↦ J.filter (i < ·)) (fun i j ↦ P.conflictCost s(i, j))]
  symm
  refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun e he ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_filter] at hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mk_mem_sym2_iff.mpr ⟨hp.1, hp.2.1⟩, Sym2.mk_isDiag_iff.not.mpr (ne_of_lt hp.2.2)⟩
  · simp only [Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sigma.ext h1 (heq_of_eq h2)
    · exact (lt_asymm hp₁.2.2 (h1 ▸ h2 ▸ hp₂.2.2)).elim
  · rcases e with ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff] at he
    rcases lt_or_gt_of_ne he.2 with hab | hba
    · exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨he.1.1, Finset.mem_filter.mpr ⟨he.1.2, hab⟩⟩, rfl⟩
    · exact ⟨⟨b, a⟩, Finset.mem_sigma.mpr ⟨he.1.2, Finset.mem_filter.mpr ⟨he.1.1, hba⟩⟩,
        Sym2.eq_swap⟩

/-- Total SCP-CS objective cost of a subset selection `J`, equal to the sum of linear covering
costs and pairwise conflict penalties. -/
noncomputable def totalCost (P : ConflictSetCover U N) (J : Finset N) : ℕ :=
  P.coverCost J + P.conflictPenalty J

theorem totalCost_def (P : ConflictSetCover U N) (J : Finset N) :
    P.totalCost J = P.coverCost J + P.conflictPenalty J := rfl

@[simp] theorem totalCost_empty (P : ConflictSetCover U N) : P.totalCost ∅ = 0 := by
  simp [totalCost]

@[simp] theorem totalCost_singleton (P : ConflictSetCover U N) (j : N) :
    P.totalCost {j} = P.cost j := by simp [totalCost]

/-- Linear covering cost is bounded above by total cost. -/
theorem coverCost_le_totalCost (P : ConflictSetCover U N) (J : Finset N) :
    P.coverCost J ≤ P.totalCost J := Nat.le_add_right _ _

/-- Pairwise conflict penalty is bounded above by total cost. -/
theorem conflictPenalty_le_totalCost (P : ConflictSetCover U N) (J : Finset N) :
    P.conflictPenalty J ≤ P.totalCost J := Nat.le_add_left _ _

/-- Total objective cost is monotone with respect to subset inclusion. -/
theorem totalCost_mono (P : ConflictSetCover U N) {J₁ J₂ : Finset N} (h : J₁ ⊆ J₂) :
    P.totalCost J₁ ≤ P.totalCost J₂ :=
  Nat.add_le_add (P.coverCost_mono h) (P.conflictPenalty_mono h)

@[simp] theorem totalCost_ofSetCover (subset : N → Finset U) (cost : N → ℕ) (J : Finset N) :
    (ofSetCover subset cost).totalCost J = ∑ j ∈ J, cost j := by simp [totalCost]

/-- Total objective cost is monotone with respect to subset costs and off-diagonal conflict
costs. -/
theorem totalCost_le_of_le {P₁ P₂ : ConflictSetCover U N} (hc : P₁.cost ≤ P₂.cost)
    (hd : ∀ e, ¬ e.IsDiag → P₁.conflictCost e ≤ P₂.conflictCost e) (J : Finset N) :
    P₁.totalCost J ≤ P₂.totalCost J :=
  Nat.add_le_add (coverCost_le_of_le hc J) (conflictPenalty_le_of_le hd J)

end Conflicts

/-! ### 3. Optimality and primal-dual bounds -/

section Optimality

variable {U N : Type*}

/-- A finite index selection `J` is an optimal set cover for `P` if it covers `U` and achieves the
minimum `totalCost` among all finite set covers. -/
def IsOptimalCover (P : ConflictSetCover U N) (J : Finset N) : Prop :=
  P.IsSetCover J ∧ ∀ J' : Finset N, P.IsSetCover J' → P.totalCost J ≤ P.totalCost J'

theorem isOptimalCover_def (P : ConflictSetCover U N) (J : Finset N) :
    P.IsOptimalCover J =
      (P.IsSetCover J ∧ ∀ J' : Finset N, P.IsSetCover J' → P.totalCost J ≤ P.totalCost J') := rfl

@[simp, grind =] theorem isOptimalCover_iff {P : ConflictSetCover U N} {J : Finset N} :
    P.IsOptimalCover J ↔
      P.IsSetCover J ∧ ∀ J' : Finset N, P.IsSetCover J' → P.totalCost J ≤ P.totalCost J' := Iff.rfl

/-- Every optimal set cover is a valid set cover. -/
theorem IsOptimalCover.isSetCover {P : ConflictSetCover U N} {J : Finset N}
    (h : P.IsOptimalCover J) : P.IsSetCover J := h.1

/-- An optimal set cover has total cost at most that of any valid set cover. -/
theorem IsOptimalCover.totalCost_le {P : ConflictSetCover U N} {J J' : Finset N}
    (h : P.IsOptimalCover J) (hJ' : P.IsSetCover J') : P.totalCost J ≤ P.totalCost J' := h.2 J' hJ'

/-- Optimal total cost of `P`, defined as the infimum of `P.totalCost` over all finite set
covers. -/
noncomputable def optTotalCost (P : ConflictSetCover U N) : ℕ :=
  sInf (P.totalCost '' {J : Finset N | P.IsSetCover J})

theorem optTotalCost_def (P : ConflictSetCover U N) :
    P.optTotalCost = sInf (P.totalCost '' {J : Finset N | P.IsSetCover J}) := rfl

/-- Optimal conflict-free covering cost of `P`, defined as the infimum of `P.coverCost` over all
finite set covers. -/
noncomputable def optCoverCost (P : ConflictSetCover U N) : ℕ :=
  sInf (P.coverCost '' {J : Finset N | P.IsSetCover J})

theorem optCoverCost_def (P : ConflictSetCover U N) :
    P.optCoverCost = sInf (P.coverCost '' {J : Finset N | P.IsSetCover J}) := rfl

/-- The optimal total cost is at most the total cost of any valid set cover. -/
theorem optTotalCost_le_totalCost {P : ConflictSetCover U N} {J : Finset N}
    (hJ : P.IsSetCover J) : P.optTotalCost ≤ P.totalCost J := Nat.sInf_le ⟨J, hJ, rfl⟩

/-- Every feasible SCP-CS instance attains its `optTotalCost` on some finite set cover. -/
theorem exists_isSetCover_totalCost_eq_optTotalCost {P : ConflictSetCover U N} (h : P.HasCover) :
    ∃ J : Finset N, P.IsSetCover J ∧ P.totalCost J = P.optTotalCost :=
  Nat.sInf_mem (Set.Nonempty.image P.totalCost (s := {J | P.IsSetCover J}) h)

/-- Every feasible SCP-CS instance admits an optimal set cover. -/
theorem exists_isOptimalCover {P : ConflictSetCover U N} (h : P.HasCover) :
    ∃ J : Finset N, P.IsOptimalCover J := by
  obtain ⟨J, hJ, heq⟩ := exists_isSetCover_totalCost_eq_optTotalCost h
  exact ⟨J, hJ, fun J' hJ' ↦ heq ▸ optTotalCost_le_totalCost hJ'⟩

/-- Every optimal set cover has total cost equal to `P.optTotalCost`. -/
theorem IsOptimalCover.totalCost_eq_optTotalCost {P : ConflictSetCover U N} {J : Finset N}
    (hJ : P.IsOptimalCover J) : P.totalCost J = P.optTotalCost := by
  obtain ⟨J', hJ', heq⟩ := exists_isSetCover_totalCost_eq_optTotalCost hJ.1.hasCover
  exact le_antisymm (heq ▸ hJ.2 J' hJ') (optTotalCost_le_totalCost hJ.1)

/-- Characterization of optimal set covers as set covers achieving `P.optTotalCost`. -/
theorem isOptimalCover_iff_totalCost_eq_optTotalCost {P : ConflictSetCover U N} {J : Finset N} :
    P.IsOptimalCover J ↔ P.IsSetCover J ∧ P.totalCost J = P.optTotalCost :=
  ⟨fun h ↦ ⟨h.1, h.totalCost_eq_optTotalCost⟩,
    fun ⟨hcov, heq⟩ ↦ ⟨hcov, fun _ hJ' ↦ heq ▸ optTotalCost_le_totalCost hJ'⟩⟩

/-- The optimal linear covering cost is at most the linear covering cost of any valid set cover. -/
theorem optCoverCost_le_coverCost {P : ConflictSetCover U N} {J : Finset N}
    (hJ : P.IsSetCover J) : P.optCoverCost ≤ P.coverCost J := Nat.sInf_le ⟨J, hJ, rfl⟩

/-- Every feasible SCP-CS instance attains its `optCoverCost` on some finite set cover. -/
theorem exists_isSetCover_coverCost_eq_optCoverCost {P : ConflictSetCover U N} (h : P.HasCover) :
    ∃ J : Finset N, P.IsSetCover J ∧ P.coverCost J = P.optCoverCost :=
  Nat.sInf_mem (Set.Nonempty.image P.coverCost (s := {J | P.IsSetCover J}) h)

/-- For any feasible instance, the optimal linear covering cost is bounded above by the optimal
total cost. -/
theorem optCoverCost_le_optTotalCost {P : ConflictSetCover U N} (h : P.HasCover) :
    P.optCoverCost ≤ P.optTotalCost := by
  obtain ⟨J, hJ, heq⟩ := exists_isSetCover_totalCost_eq_optTotalCost h
  exact (optCoverCost_le_coverCost hJ).trans (heq ▸ P.coverCost_le_totalCost J)

/-- Monotonicity of `optTotalCost` under pointwise domination of subset and off-diagonal conflict
costs on instances sharing the same subset family. -/
theorem optTotalCost_le_of_le {P₁ P₂ : ConflictSetCover U N} (h : P₂.HasCover)
    (hs : P₁.subset = P₂.subset) (hc : P₁.cost ≤ P₂.cost)
    (hd : ∀ e, ¬ e.IsDiag → P₁.conflictCost e ≤ P₂.conflictCost e) :
    P₁.optTotalCost ≤ P₂.optTotalCost := by
  obtain ⟨J, hJ, heq⟩ := exists_isSetCover_totalCost_eq_optTotalCost h
  exact (optTotalCost_le_totalCost ((isSetCover_congr hs).mpr hJ)).trans
    (heq ▸ totalCost_le_of_le hc hd J)

/-- A real number `lb` is a valid lower bound on `P` if `lb ≤ P.totalCost J` for every finite set
cover `J`. -/
def IsValidLowerBound (P : ConflictSetCover U N) (lb : ℝ) : Prop :=
  ∀ J : Finset N, P.IsSetCover J → lb ≤ (P.totalCost J : ℝ)

theorem isValidLowerBound_def (P : ConflictSetCover U N) (lb : ℝ) :
    P.IsValidLowerBound lb = ∀ J : Finset N, P.IsSetCover J → lb ≤ (P.totalCost J : ℝ) := rfl

@[simp, grind =] theorem isValidLowerBound_iff {P : ConflictSetCover U N} {lb : ℝ} :
    P.IsValidLowerBound lb ↔ ∀ J : Finset N, P.IsSetCover J → lb ≤ (P.totalCost J : ℝ) := Iff.rfl

/-- A real number `ub` is a valid primal upper bound on `P` if some finite set cover `J` satisfies
`P.totalCost J ≤ ub`. -/
def IsValidUpperBound (P : ConflictSetCover U N) (ub : ℝ) : Prop :=
  ∃ J : Finset N, P.IsSetCover J ∧ (P.totalCost J : ℝ) ≤ ub

theorem isValidUpperBound_def (P : ConflictSetCover U N) (ub : ℝ) :
    P.IsValidUpperBound ub = ∃ J : Finset N, P.IsSetCover J ∧ (P.totalCost J : ℝ) ≤ ub := rfl

@[simp, grind =] theorem isValidUpperBound_iff {P : ConflictSetCover U N} {ub : ℝ} :
    P.IsValidUpperBound ub ↔ ∃ J : Finset N, P.IsSetCover J ∧ (P.totalCost J : ℝ) ≤ ub := Iff.rfl

/-- The optimal total cost is always a valid lower bound on `P`. -/
theorem isValidLowerBound_optTotalCost (P : ConflictSetCover U N) :
    P.IsValidLowerBound (P.optTotalCost : ℝ) :=
  fun _ hJ ↦ Nat.cast_le.mpr (optTotalCost_le_totalCost hJ)

/-- Any valid set cover `J` yields `P.totalCost J` as a valid upper bound. -/
theorem IsSetCover.isValidUpperBound_totalCost {P : ConflictSetCover U N} {J : Finset N}
    (hJ : P.IsSetCover J) : P.IsValidUpperBound (P.totalCost J : ℝ) := ⟨J, hJ, le_rfl⟩

/-- Any valid lower bound on a feasible instance is at most `P.optTotalCost`. -/
theorem IsValidLowerBound.le_optTotalCost {P : ConflictSetCover U N} {lb : ℝ}
    (hlb : P.IsValidLowerBound lb) (h : P.HasCover) : lb ≤ (P.optTotalCost : ℝ) := by
  obtain ⟨J, hJ, heq⟩ := exists_isSetCover_totalCost_eq_optTotalCost h
  exact heq ▸ hlb J hJ

/-- Any valid upper bound witnesses feasibility of `P`. -/
theorem IsValidUpperBound.hasCover {P : ConflictSetCover U N} {ub : ℝ}
    (hub : P.IsValidUpperBound ub) : P.HasCover := let ⟨J, hJ, _⟩ := hub; ⟨J, hJ⟩

/-- The optimal total cost is bounded above by any valid upper bound. -/
theorem IsValidUpperBound.optTotalCost_le {P : ConflictSetCover U N} {ub : ℝ}
    (hub : P.IsValidUpperBound ub) : (P.optTotalCost : ℝ) ≤ ub := by
  obtain ⟨J, hJ, hubJ⟩ := hub
  exact (Nat.cast_le.mpr (optTotalCost_le_totalCost hJ)).trans hubJ

/-- Every valid lower bound is less than or equal to every valid upper bound. -/
theorem validLowerBound_le_validUpperBound {P : ConflictSetCover U N} {lb ub : ℝ}
    (hlb : P.IsValidLowerBound lb) (hub : P.IsValidUpperBound ub) : lb ≤ ub := by
  obtain ⟨J, hJ, hubJ⟩ := hub
  exact (hlb J hJ).trans hubJ

/-- Integrality optimality certificate: if `J` is a set cover, `lb` is a valid lower bound, and
`P.totalCost J < lb + 1`, then `J` is an optimal set cover. -/
theorem isOptimalCover_of_isValidLowerBound_lt_add_one {P : ConflictSetCover U N}
    {J : Finset N} {lb : ℝ} (hJ : P.IsSetCover J) (hlb : P.IsValidLowerBound lb)
    (hlt : (P.totalCost J : ℝ) < lb + 1) : P.IsOptimalCover J := by
  refine ⟨hJ, fun J' hJ' ↦ ?_⟩
  have hlt' : (P.totalCost J : ℝ) < ((P.totalCost J' + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact hlt.trans_le (add_le_add_left (hlb J' hJ') 1)
  exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt')

end Optimality

/-! ### 4. Subset-collection representation and dominance / duplicate-set elimination -/

section SubsetCollection

variable {U N : Type*}

/-- The collection $S = \{S_j \mid j \in N\}$ of distinct candidate subsets of `U`. -/
noncomputable def subsetCollection [Fintype N] (P : ConflictSetCover U N) :
    Finset (Finset U) := by
  classical
  exact Finset.univ.image P.subset

@[simp, grind =] theorem mem_subsetCollection_iff [Fintype N] {P : ConflictSetCover U N}
    {s : Finset U} : s ∈ P.subsetCollection ↔ ∃ j : N, P.subset j = s := by
  classical
  simp [subsetCollection]

/-- The subcollection $W = \{S_j \mid j \in J\} \subseteq S$ selected by `J`. -/
noncomputable def selectedSubsets (P : ConflictSetCover U N) (J : Finset N) :
    Finset (Finset U) := by
  classical
  exact J.image P.subset

@[simp, grind =] theorem mem_selectedSubsets_iff {P : ConflictSetCover U N} {J : Finset N}
    {s : Finset U} : s ∈ P.selectedSubsets J ↔ ∃ j ∈ J, P.subset j = s := by
  classical
  simp [selectedSubsets]

/-- Every selected subcollection `W` is contained in `P.subsetCollection`. -/
theorem selectedSubsets_subset_subsetCollection [Fintype N] (P : ConflictSetCover U N)
    (J : Finset N) : P.selectedSubsets J ⊆ P.subsetCollection := by
  intro s hs
  obtain ⟨j, _, rfl⟩ := mem_selectedSubsets_iff.mp hs
  exact mem_subsetCollection_iff.mpr ⟨j, rfl⟩

@[simp] theorem selectedSubsets_empty (P : ConflictSetCover U N) : P.selectedSubsets ∅ = ∅ := by
  ext s; simp

@[simp] theorem selectedSubsets_univ [Fintype N] (P : ConflictSetCover U N) :
    P.selectedSubsets Finset.univ = P.subsetCollection := by ext s; simp

/-- Over a finite decidable universe, `J` is a set cover if and only if the union
$\bigcup_{S_j \in W} S_j$ of `W = P.selectedSubsets J` equals `Finset.univ`. -/
theorem isSetCover_iff_selectedSubsets_biUnion [Fintype U] [DecidableEq U]
    {P : ConflictSetCover U N} {J : Finset N} :
    P.IsSetCover J ↔ (P.selectedSubsets J).biUnion id = Finset.univ := by
  rw [isSetCover_iff, Finset.eq_univ_iff_forall]
  simp only [Finset.mem_biUnion, mem_selectedSubsets_iff, id_eq]
  exact ⟨fun h k ↦ let ⟨j, hj, hk⟩ := h k; ⟨P.subset j, ⟨j, hj, rfl⟩, hk⟩,
    fun h k ↦ let ⟨_, ⟨j, hj, rfl⟩, hk⟩ := h k; ⟨j, hj, hk⟩⟩

/-- Eliminating an index `j₂` dominated in coverage by another selected index `j₁ ∈ J` (`j₁ ≠ j₂`,
`P.subset j₂ ⊆ P.subset j₁`) preserves the set-covering property. -/
theorem IsSetCover.erase_of_subset [DecidableEq N] {P : ConflictSetCover U N} {J : Finset N}
    {j₁ j₂ : N} (hcov : P.IsSetCover J) (hj₁ : j₁ ∈ J) (hne : j₁ ≠ j₂)
    (hsub : P.subset j₂ ⊆ P.subset j₁) : P.IsSetCover (J.erase j₂) := by
  intro k
  obtain ⟨j, hj, hk⟩ := hcov k
  by_cases hjj₂ : j = j₂
  · subst hjj₂; exact ⟨j₁, Finset.mem_erase.mpr ⟨hne, hj₁⟩, hsub hk⟩
  · exact ⟨j, Finset.mem_erase.mpr ⟨hjj₂, hj⟩, hk⟩

/-- Erasing an index from `J` never increases `totalCost` because selection and conflict costs are
non-negative. -/
theorem totalCost_erase_le [DecidableEq N] (P : ConflictSetCover U N) (J : Finset N) (j : N) :
    P.totalCost (J.erase j) ≤ P.totalCost J := P.totalCost_mono (Finset.erase_subset j J)

/-- Eliminating a coverage-dominated index from an optimal set cover yields another optimal set
cover. -/
theorem IsOptimalCover.erase_of_subset [DecidableEq N] {P : ConflictSetCover U N} {J : Finset N}
    {j₁ j₂ : N} (hopt : P.IsOptimalCover J) (hj₁ : j₁ ∈ J) (hne : j₁ ≠ j₂)
    (hsub : P.subset j₂ ⊆ P.subset j₁) : P.IsOptimalCover (J.erase j₂) :=
  ⟨hopt.1.erase_of_subset hj₁ hne hsub,
    fun J' hJ' ↦ (P.totalCost_erase_le J j₂).trans (hopt.2 J' hJ')⟩

/-- Duplicate-set elimination: every feasible SCP-CS instance admits an optimal set cover `J` on
which `P.subset` is injective (no two distinct selected indices represent the same subset of `U`).
-/
theorem exists_isOptimalCover_injOn_subset {P : ConflictSetCover U N} (h : P.HasCover) :
    ∃ J : Finset N, P.IsOptimalCover J ∧ Set.InjOn P.subset (J : Set N) := by
  classical
  obtain ⟨J₀, hJ₀⟩ := exists_isOptimalCover h
  suffices ∀ n : ℕ, ∀ J : Finset N, J.card = n → P.IsOptimalCover J →
      ∃ J' : Finset N, P.IsOptimalCover J' ∧ Set.InjOn P.subset (J' : Set N) from
    this J₀.card J₀ rfl hJ₀
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro J hcard hopt
    by_cases hinj : Set.InjOn P.subset (J : Set N)
    · exact ⟨J, hopt, hinj⟩
    · simp only [Set.InjOn, Finset.mem_coe] at hinj
      push Not at hinj
      obtain ⟨j₁, hj₁, j₂, hj₂, heq, hne⟩ := hinj
      have hlt : (J.erase j₂).card < n := hcard ▸ Finset.card_erase_lt_of_mem hj₂
      exact ih (J.erase j₂).card hlt (J.erase j₂) rfl
        (hopt.erase_of_subset hj₁ hne (heq.symm.subset))

/-- When `P.subset` is injective on `J`, the selected subset collection `W = P.selectedSubsets J`
has the same cardinality as `J`. -/
theorem card_selectedSubsets_eq_card_of_injOn {P : ConflictSetCover U N} {J : Finset N}
    (hinj : Set.InjOn P.subset (J : Set N)) : (P.selectedSubsets J).card = J.card := by
  classical
  simpa [selectedSubsets] using Finset.card_image_of_injOn hinj

end SubsetCollection

/-! ### 5. Conflict-free Set Cover specialization (`SimpleGraph N`) -/

section ConflictGraph

variable {U N : Type*}

/-- The undirected conflict graph on subset indices `N`, with an edge between distinct indices
`i ≠ j` whenever `0 < P.conflictCost s(i, j)`. -/
def conflictGraph (P : ConflictSetCover U N) : SimpleGraph N where
  Adj i j := i ≠ j ∧ 0 < P.conflictCost s(i, j)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] theorem conflictGraph_adj {P : ConflictSetCover U N} {i j : N} :
    P.conflictGraph.Adj i j ↔ i ≠ j ∧ 0 < P.conflictCost s(i, j) := Iff.rfl

/-- Over a finite index set, two indices are adjacent in `P.conflictGraph` if and only if their
unordered pair belongs to `P.activeConflicts`. -/
theorem conflictGraph_adj_iff_mem_activeConflicts [Fintype N] {P : ConflictSetCover U N}
    {i j : N} : P.conflictGraph.Adj i j ↔ s(i, j) ∈ P.activeConflicts := by simp

@[simp] theorem conflictGraph_ofSetCover (subset : N → Finset U) (cost : N → ℕ) :
    (ofSetCover subset cost).conflictGraph = ⊥ := by ext i j; simp

/-- A selection `J` incurs zero conflict penalty if and only if `J` is an independent set in
`P.conflictGraph`. -/
theorem conflictPenalty_eq_zero_iff_isIndepSet {P : ConflictSetCover U N} {J : Finset N} :
    P.conflictPenalty J = 0 ↔ P.conflictGraph.IsIndepSet (J : Set N) := by
  classical
  rw [conflictPenalty_eq_sum_filter, Finset.sum_eq_zero_iff, SimpleGraph.isIndepSet_iff]
  constructor
  · intro h i hi j hj hij hadj
    have hmem : s(i, j) ∈ J.sym2.filter (fun e ↦ ¬ e.IsDiag) :=
      Finset.mem_filter.mpr
        ⟨Finset.mk_mem_sym2_iff.mpr ⟨hi, hj⟩, Sym2.mk_isDiag_iff.not.mpr hij⟩
    exact absurd (h s(i, j) hmem) (ne_of_gt hadj.2)
  · intro hind e he
    rcases e with ⟨i, j⟩
    rw [Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff] at he
    by_contra hpos
    exact hind he.1.1 he.1.2 he.2 ⟨he.2, Nat.pos_of_ne_zero hpos⟩

/-- Reduction of Conflict-Free Set Cover to SCP-CS: if a conflict-free set cover `J₀` exists and
every active conflict cost strictly exceeds the sum of all selection costs $\sum_{j \in N} c_j$,
then every optimal SCP-CS cover `J` is an independent set in `P.conflictGraph` with zero conflict
penalty. -/
theorem IsOptimalCover.isIndepSet_of_sum_cost_lt [Fintype N] {P : ConflictSetCover U N}
    {J J₀ : Finset N} (hopt : P.IsOptimalCover J) (hcov₀ : P.IsSetCover J₀)
    (hind₀ : P.conflictGraph.IsIndepSet (J₀ : Set N))
    (hbig : ∀ e ∈ P.activeConflicts, (∑ j : N, P.cost j) < P.conflictCost e) :
    P.conflictGraph.IsIndepSet (J : Set N) ∧ P.conflictPenalty J = 0 := by
  suffices hzero : P.conflictPenalty J = 0 from
    ⟨conflictPenalty_eq_zero_iff_isIndepSet.mp hzero, hzero⟩
  by_contra hne
  have hpos : 0 < P.conflictPenalty J := Nat.pos_of_ne_zero hne
  rw [conflictPenalty_eq_sum_activeConflicts] at hpos
  obtain ⟨e, he, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
  have he_act : e ∈ P.activeConflicts := P.selectedActiveConflicts_subset_activeConflicts J he
  have hle_pen : P.conflictCost e ≤ P.conflictPenalty J := by
    rw [conflictPenalty_eq_sum_activeConflicts]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) he
  have hlt_tot : (∑ j : N, P.cost j) < P.totalCost J :=
    (hbig e he_act).trans_le (hle_pen.trans (P.conflictPenalty_le_totalCost J))
  have hpen₀ : P.conflictPenalty J₀ = 0 := conflictPenalty_eq_zero_iff_isIndepSet.mpr hind₀
  have htot₀ : P.totalCost J₀ ≤ ∑ j : N, P.cost j := by
    rw [totalCost_def, hpen₀, add_zero, coverCost_def]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ J₀)
  exact lt_irrefl _ (hlt_tot.trans_le ((hopt.totalCost_le hcov₀).trans htot₀))

end ConflictGraph

end ConflictSetCover

/-! ### 6. Overlap helper, six-element worked instance, and positive-penalty witness -/

/-- Cardinality $|S_i \cap S_j|$ of the overlap of two subsets indexed by an unordered pair
`e : Sym2 N`. -/
def pairInterCard {U N : Type*} [DecidableEq U] (subset : N → Finset U) (e : Sym2 N) : ℕ :=
  Sym2.lift ⟨fun i j ↦ (subset i ∩ subset j).card,
    fun i j ↦ congr_arg Finset.card (Finset.inter_comm (subset i) (subset j))⟩ e

theorem pairInterCard_def {U N : Type*} [DecidableEq U] (subset : N → Finset U) (e : Sym2 N) :
    pairInterCard subset e =
      Sym2.lift ⟨fun i j ↦ (subset i ∩ subset j).card,
        fun i j ↦ congr_arg Finset.card (Finset.inter_comm (subset i) (subset j))⟩ e :=
  rfl

@[simp, grind =]
theorem pairInterCard_mk {U N : Type*} [DecidableEq U] (subset : N → Finset U) (i j : N) :
    pairInterCard subset s(i, j) = (subset i ∩ subset j).card := rfl

/-- The six candidate subsets of `Fin 6` in the six-element worked example:
`0 ↦ {0, 3}` (red), `1 ↦ {0, 1, 2}` (black), `2 ↦ {3, 4}` (magenta),
`3 ↦ {2, 5}` (cyan), `4 ↦ {1, 5}` (blue), `5 ↦ {2, 4}` (green). -/
def fig1Subset : Fin 6 → Finset (Fin 6)
  | 0 => {0, 3}
  | 1 => {0, 1, 2}
  | 2 => {3, 4}
  | 3 => {2, 5}
  | 4 => {1, 5}
  | 5 => {2, 4}

/-- Parametric six-element, six-subset `ConflictSetCover` instance with uniform subset cost `α` and
overlap-proportional pairwise conflict cost `β * |S_i ∩ S_j|` for distinct subsets `i ≠ j`. -/
def fig1Instance (α β : ℕ) : ConflictSetCover (Fin 6) (Fin 6) where
  subset := fig1Subset
  cost := fun _ ↦ α
  conflictCost := fun e ↦ if e.IsDiag then 0 else β * pairInterCard fig1Subset e

/-- The three-subset conflict-free optimal selection `{0, 4, 5}` (red `{0, 3}`, blue `{1, 5}`,
green `{2, 4}`) partitioning `Fin 6`. -/
def fig1OptSelection : Finset (Fin 6) := {0, 4, 5}

private lemma fig1Subset_not_cover_of_card_le_two :
    ∀ J : Finset (Fin 6), J.card ≤ 2 → ¬ ∀ k : Fin 6, ∃ j ∈ J, k ∈ fig1Subset j := by decide

/-- No selection of at most two candidate subsets covers all six elements in `fig1Instance α β`. -/
theorem not_isSetCover_fig1Instance_of_card_le_two {α β : ℕ} {J : Finset (Fin 6)}
    (hcard : J.card ≤ 2) : ¬ (fig1Instance α β).IsSetCover J :=
  fig1Subset_not_cover_of_card_le_two J hcard

private lemma fig1Subset_cover_optSelection :
    ∀ k : Fin 6, ∃ j ∈ fig1OptSelection, k ∈ fig1Subset j := by decide

/-- The three-subset selection `{0, 4, 5}` covers all six elements of `fig1Instance α β`. -/
theorem isSetCover_fig1OptSelection (α β : ℕ) :
    (fig1Instance α β).IsSetCover fig1OptSelection := fig1Subset_cover_optSelection

private lemma fig1OptSelection_disjoint :
    ∀ i ∈ fig1OptSelection, ∀ j ∈ fig1OptSelection, i ≠ j →
      (fig1Subset i ∩ fig1Subset j).card = 0 := by decide

/-- The pairwise-disjoint selection `{0, 4, 5}` incurs zero conflict penalty in
`fig1Instance α β`. -/
@[simp] theorem conflictPenalty_fig1OptSelection (α β : ℕ) :
    (fig1Instance α β).conflictPenalty fig1OptSelection = 0 := by
  rw [ConflictSetCover.conflictPenalty_eq_zero_iff_isIndepSet, SimpleGraph.isIndepSet_iff]
  intro i hi j hj hij hadj
  have h0 : (fig1Subset i ∩ fig1Subset j).card = 0 := fig1OptSelection_disjoint i hi j hj hij
  have hpos : 0 < β * (fig1Subset i ∩ fig1Subset j).card := by
    simpa [fig1Instance, hij] using hadj.2
  rw [h0, mul_zero] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- The selection `{0, 4, 5}` has total cost `3 * α` in `fig1Instance α β`. -/
@[simp] theorem totalCost_fig1OptSelection (α β : ℕ) :
    (fig1Instance α β).totalCost fig1OptSelection = 3 * α := by
  have hcard : fig1OptSelection.card = 3 := by decide
  rw [ConflictSetCover.totalCost_def, conflictPenalty_fig1OptSelection, add_zero,
    ConflictSetCover.coverCost_def]
  simp [fig1Instance, hcard]

/-- The selection `{0, 4, 5}` is an optimal set cover for `fig1Instance α β` for all `α, β : ℕ`. -/
theorem isOptimalCover_fig1OptSelection (α β : ℕ) :
    (fig1Instance α β).IsOptimalCover fig1OptSelection := by
  refine ⟨isSetCover_fig1OptSelection α β, fun J hJ ↦ ?_⟩
  have hcard : 3 ≤ J.card := by
    by_contra hlt
    exact not_isSetCover_fig1Instance_of_card_le_two (by omega) hJ
  calc
    (fig1Instance α β).totalCost fig1OptSelection = 3 * α := totalCost_fig1OptSelection α β
    _ ≤ J.card * α := Nat.mul_le_mul_right α hcard
    _ = (fig1Instance α β).coverCost J := by simp [ConflictSetCover.coverCost_def, fig1Instance]
    _ ≤ (fig1Instance α β).totalCost J := (fig1Instance α β).coverCost_le_totalCost J

/-- The optimal total cost of `fig1Instance α β` equals `3 * α`. -/
@[simp] theorem optTotalCost_fig1Instance (α β : ℕ) :
    (fig1Instance α β).optTotalCost = 3 * α :=
  (isOptimalCover_fig1OptSelection α β).totalCost_eq_optTotalCost.symm.trans
    (totalCost_fig1OptSelection α β)

private lemma fig1Subset_eq_optSelection_of_disjoint_cover :
    ∀ J : Finset (Fin 6),
      (∀ k : Fin 6, ∃ j ∈ J, k ∈ fig1Subset j) →
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → (fig1Subset i ∩ fig1Subset j).card = 0) →
      J = fig1OptSelection := by decide

/-- When `0 < α` and `0 < β`, `{0, 4, 5}` is the unique optimal set cover of `fig1Instance α β`. -/
theorem isOptimalCover_fig1Instance_iff {α β : ℕ} {J : Finset (Fin 6)} (hα : 0 < α) (hβ : 0 < β) :
    (fig1Instance α β).IsOptimalCover J ↔ J = fig1OptSelection := by
  refine ⟨fun hopt ↦ ?_, fun h ↦ h ▸ isOptimalCover_fig1OptSelection α β⟩
  have htot : (fig1Instance α β).totalCost J = 3 * α :=
    hopt.totalCost_eq_optTotalCost.trans (optTotalCost_fig1Instance α β)
  have hcov_eq : (fig1Instance α β).coverCost J = J.card * α := by
    simp [ConflictSetCover.coverCost_def, fig1Instance]
  have hcard_ge : 3 ≤ J.card := by
    by_contra hlt
    exact not_isSetCover_fig1Instance_of_card_le_two (by omega) hopt.1
  have hcard_le : J.card ≤ 3 := by
    have hle : J.card * α ≤ 3 * α :=
      hcov_eq ▸ htot ▸ (fig1Instance α β).coverCost_le_totalCost J
    exact Nat.le_of_mul_le_mul_right hle hα
  have hcard : J.card = 3 := le_antisymm hcard_le hcard_ge
  have hpen : (fig1Instance α β).conflictPenalty J = 0 := by
    have hsum : J.card * α + (fig1Instance α β).conflictPenalty J = 3 * α := by
      rw [← hcov_eq, ← ConflictSetCover.totalCost_def, htot]
    rw [hcard] at hsum
    omega
  have hind := ConflictSetCover.conflictPenalty_eq_zero_iff_isIndepSet.mp hpen
  rw [SimpleGraph.isIndepSet_iff] at hind
  refine fig1Subset_eq_optSelection_of_disjoint_cover J hopt.1 (fun i hi j hj hij ↦ ?_)
  by_contra hne
  have hpos : 0 < β * (fig1Subset i ∩ fig1Subset j).card :=
    Nat.mul_pos hβ (Nat.pos_of_ne_zero hne)
  exact hind hi hj hij ⟨hij, by simpa [fig1Instance, hij] using hpos⟩

/-- Three-element, three-subset `ConflictSetCover` instance (`0 ↦ {0, 1}`, `1 ↦ {1, 2}`,
`2 ↦ {0, 2}`, unit selection costs, and unit off-diagonal conflict penalties) in which every
feasible and optimal set cover incurs a strictly positive conflict penalty. -/
def positivePenaltyOptWitness : ConflictSetCover (Fin 3) (Fin 3) where
  subset
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {0, 2}
  cost := fun _ ↦ 1
  conflictCost := fun e ↦ if e.IsDiag then 0 else 1

private lemma isSetCover_pair_positivePenaltyOptWitness :
    ∀ k : Fin 3, ∃ j ∈ ({0, 1} : Finset (Fin 3)), k ∈ positivePenaltyOptWitness.subset j := by
  decide

private lemma not_cover_of_card_le_one_positivePenaltyOptWitness :
    ∀ J : Finset (Fin 3), J.card ≤ 1 →
      ¬ ∀ k : Fin 3, ∃ j ∈ J, k ∈ positivePenaltyOptWitness.subset j := by
  decide

/-- The instance `positivePenaltyOptWitness` admits a valid set cover. -/
theorem hasCover_positivePenaltyOptWitness : positivePenaltyOptWitness.HasCover :=
  ⟨{0, 1}, isSetCover_pair_positivePenaltyOptWitness⟩

/-- Every valid set cover of `positivePenaltyOptWitness` incurs a strictly positive conflict
penalty. -/
theorem conflictPenalty_pos_of_isSetCover_positivePenaltyOptWitness {J : Finset (Fin 3)}
    (hJ : positivePenaltyOptWitness.IsSetCover J) :
    0 < positivePenaltyOptWitness.conflictPenalty J := by
  have hgt : 1 < J.card := by
    by_contra hle
    exact not_cover_of_card_le_one_positivePenaltyOptWitness J (not_lt.mp hle) hJ
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
  have hsub : ({i, j} : Finset (Fin 3)) ⊆ J :=
    Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩
  have hpair : positivePenaltyOptWitness.conflictPenalty ({i, j} : Finset (Fin 3)) = 1 := by
    rw [ConflictSetCover.conflictPenalty_pair _ hij]
    simp [positivePenaltyOptWitness, hij]
  calc
    0 < 1 := Nat.zero_lt_one
    _ = positivePenaltyOptWitness.conflictPenalty ({i, j} : Finset (Fin 3)) := hpair.symm
    _ ≤ positivePenaltyOptWitness.conflictPenalty J :=
        positivePenaltyOptWitness.conflictPenalty_mono hsub

/-- The optimal total cost of `positivePenaltyOptWitness` equals `3` (`2` in selection costs plus
`1` in conflict penalty). -/
@[simp] theorem optTotalCost_positivePenaltyOptWitness :
    positivePenaltyOptWitness.optTotalCost = 3 := by
  have htot₀ : positivePenaltyOptWitness.totalCost ({0, 1} : Finset (Fin 3)) = 3 := by
    rw [ConflictSetCover.totalCost_def, ConflictSetCover.conflictPenalty_pair _ (by decide),
      ConflictSetCover.coverCost_def]
    decide
  have hopt₀ : positivePenaltyOptWitness.IsOptimalCover ({0, 1} : Finset (Fin 3)) := by
    refine ⟨isSetCover_pair_positivePenaltyOptWitness, fun J hJ ↦ ?_⟩
    have hpen : 1 ≤ positivePenaltyOptWitness.conflictPenalty J :=
      conflictPenalty_pos_of_isSetCover_positivePenaltyOptWitness hJ
    have hcard : 2 ≤ J.card := by
      by_contra hlt
      exact not_cover_of_card_le_one_positivePenaltyOptWitness J (by omega) hJ
    have hcov_cost : 2 ≤ positivePenaltyOptWitness.coverCost J := by
      simpa [ConflictSetCover.coverCost_def, positivePenaltyOptWitness] using hcard
    rw [htot₀, ConflictSetCover.totalCost_def]
    omega
  exact hopt₀.totalCost_eq_optTotalCost.symm.trans htot₀

end Papers.arxiv_2504_14506

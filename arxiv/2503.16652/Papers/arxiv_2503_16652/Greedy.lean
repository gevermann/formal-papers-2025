module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yasuyuki Ihara, "A Unified Column Generation and Elimination Method for Solving Large-Scale Set
Partitioning Problems", arXiv:2503.16652 (v1), https://arxiv.org/abs/2503.16652v1. Original paper
copyright (c) 2025 Yasuyuki Ihara, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2503_16652.SetPartitioning

/-!
# Greedy Initialization Algorithm for Set Partitioning

Formalization under standard Lean axioms of the greedy initialization heuristic and its
feasibility analysis for Yasuyuki Ihara, *A Unified Column Generation and Elimination Method for
Solving Large-Scale Set Partitioning Problems* (`arXiv:2503.16652v1`), covering Appendix A and
Subsection 2.2's discussion of when greedy
initialization yields a feasible 0-1 Set Partitioning solution.

## Main declarations

- **Disjoint-candidate column set**:
  `greedyCompatCols`, `mem_greedyCompatCols_iff`,
  `mem_greedyCompatCols_iff_disjoint_biUnion`, `greedyCompatCols_empty`,
  `greedyCompatCols_anti`, `greedyCompatCols_eq_empty_iff`,
  `greedyCompatCols_nonempty_iff`, `notMem_of_mem_greedyCompatCols`,
  `greedyCompatCols_subset_sdiff`, `card_greedyCompatCols_le_sub`,
  `greedyCompatCols_univ_eq_empty`, `mem_greedyCompatCols_of_eq_empty`,
  `greedyCompatCols_nonempty_of_eq_empty`.
- **Coverage-per-cost score, greedy `argmax` selection, and packing step preservation**:
  `greedyScore`, `greedyScore_nonneg`, `greedyScore_pos`,
  `greedyScore_of_cost_one`, `IsGreedyChoice`,
  `exists_isGreedyChoice_of_nonempty`,
  `exists_isGreedyChoice_iff_nonempty`,
  `isGreedyChoice_iff_eq_of_strict_max`, `greedyStepCols`,
  `greedyStepCols_eq_insert`, `greedyStepCols_eq_union_singleton`,
  `card_greedyStepCols_of_mem_greedyCompatCols`,
  `card_union_singleton_of_mem_greedyCompatCols`,
  `isSetPacking_greedyStepCols_of_mem_greedyCompatCols`,
  `isSetPacking_insert_of_mem_greedyCompatCols`,
  `isSetPacking_union_singleton_of_mem_greedyCompatCols`,
  `mem_greedyCompatCols_greedyStepCols_iff`.
- **Execution traces, termination bounds, maximal set packings, and canonical greedy output**:
  `IsGreedyTrace`, `not_isGreedyTrace_of_eq_empty`,
  `IsGreedyTrace.isSetPacking`, `IsGreedyTrace.card_eq`,
  `IsGreedyTrace.steps_le_card_cols`,
  `IsGreedyTrace.steps_le_card_rows`, `IsGreedyTrace.steps_le_min_card`,
  `IsGreedyTrace.incidenceMatrix_mulVec_le_one`,
  `IsGreedyTrace.not_disjoint_biUnion`,
  `IsGreedyTrace.not_isSetPacking_superset`,
  `IsGreedyTrace.isSPPFeasible_iff_isSetCover`,
  `IsGreedyTrace.isSPPFeasible_iff_sum_ncard_eq`,
  `IsGreedyTrace.isSPPFeasible_of_uncovered_singleton`,
  `IsGreedyTrace.isSPPFeasible_of_forall_singleton`,
  `greedyColSetFrom`, `greedyColSet`,
  `isSetPacking_greedyColSet`, `exists_isGreedyTrace_eq_greedyColSet`,
  `exists_isGreedyTrace_iff_forall_nonempty`,
  `IsGreedyTrace.eq_greedyColSet_of_unique`,
  `greedyCompatCols_greedyColSet_eq_empty`,
  `not_disjoint_biUnion_greedyColSet`, `greedyInitVec`,
  `isBinaryVec_greedyInitVec`, `binarySupport_greedyInitVec`,
  `incidenceMatrix_mulVec_greedyInitVec_le_one`,
  `isSPPFeasible_greedyInitVec_iff_isSetCover`,
  `isSPPFeasible_greedyInitVec_iff_sum_ncard_eq`,
  `isSPPFeasible_greedyInitVec_of_forall_singleton`.
- **Concrete feasibility and infeasibility witnesses on `Fin 3`**:
  `exists_greedy_feasible_witness`,
  `exists_greedy_infeasible_despite_partition_witness`.

## Source correspondence

Corresponds to `arXiv:2503.16652v1` (`CGD_SPP_main.tex`):
- `\label{sec:greedy}`, `\label{alg:greedy}`: Step 1 empty initialization, Step 2a disjoint
  candidate column set $L := \{j \in J \mid U_j \cap U_k = \emptyset \;\forall k \in K\}$
  (`greedyCompatCols`), Step 2b empty-$L$ termination check, Step 2c coverage-per-cost ratio
  $\#U_j / c_j$ (`greedyScore`) and $\mathrm{argmax}_{j \in L} \#U_j / c_j$ selection
  (`IsGreedyChoice`), Step 2d column-set update $K \gets K \cup \{\widehat{j}\}$ (`greedyStepCols`,
  `IsGreedyTrace`, `greedyColSet`), and Step 3 binary indicator output $\bm{x}_{\mathrm{ini}}$
  (`greedyInitVec`), feeding into Step 1 of `\label{alg:ColGen}` and `\label{alg:ColGenEli}` via
  `binarySupport_greedyInitVec`.
- `\label{sec:RelatedWorks}` (Subsection 2.2): formalizes the observation that the greedy heuristic
  does not always produce a feasible 0-1 Set Partitioning solution even when a partition exists,
  proving exact coverage characterizations (`IsGreedyTrace.isSPPFeasible_iff_isSetCover`,
  `isSPPFeasible_greedyInitVec_iff_isSetCover`), singleton-availability sufficiency
  (`IsGreedyTrace.isSPPFeasible_of_forall_singleton`), and separating `Fin 3` instances
  (`exists_greedy_feasible_witness`, `exists_greedy_infeasible_despite_partition_witness`).

## Formalization Notes

- In Step 2a of `\label{alg:greedy}`, the formula
  $L := \{j \in J \mid U_j \cap U_k = \emptyset \;\forall k \in K\}$ does not explicitly exclude
  empty candidate subsets $U_j = \emptyset$ (nor does Step 1 state $U_j \neq \emptyset$). Because
  $\emptyset \cap U_k = \emptyset$ for every $k \in K$, any index $j$ with $U_j = \emptyset$
  remains in $L$ for all $K \subseteq J$ (`mem_greedyCompatCols_of_eq_empty`), preventing the
  `while True` loop from ever reaching $L = \emptyset$ (`not_isGreedyTrace_of_eq_empty`). A
  terminating execution trace exists if and only if every candidate subset is nonempty
  (`exists_isGreedyTrace_iff_forall_nonempty`), while `greedyColSet` also guards against stationary
  selections so it is well-defined unconditionally.
- Step 3 of `\label{alg:greedy}` refers to the returned binary vector $\bm{x}_{\mathrm{ini}}$ as
  "the initial feasible solution", whereas Subsection 2.2 explicitly notes that the greedy
  algorithm does not always yield a feasible solution. Every execution produces a maximal set
  packing (`IsGreedyTrace.isSetPacking`, `IsGreedyTrace.not_isSetPacking_superset`), which is
  feasible for the 0-1 Set Partitioning Problem if and only if it covers the ground set
  (`IsGreedyTrace.isSPPFeasible_iff_isSetCover`), and can fail feasibility even when the instance
  admits an exact set partition (`exists_greedy_infeasible_despite_partition_witness`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2503_16652

open Optimization

/-! ### Disjoint-candidate column set -/

section GreedyCompatCols

variable {I J : Type*} [Fintype J]

/-- Disjoint-candidate column set `L = {j ∈ J | ∀ k ∈ K, Disjoint (U j) (U k)}` of columns whose
subsets are disjoint from all subsets currently selected in `K`. -/
noncomputable def greedyCompatCols (U : J → Set I) (K : Finset J) : Finset J :=
  @Finset.filter J (fun j ↦ ∀ k ∈ K, Disjoint (U j) (U k)) (Classical.decPred _) Finset.univ

lemma greedyCompatCols_def (U : J → Set I) (K : Finset J) :
    greedyCompatCols U K =
      @Finset.filter J (fun j ↦ ∀ k ∈ K, Disjoint (U j) (U k))
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_greedyCompatCols_iff {U : J → Set I} {K : Finset J} {j : J} :
    j ∈ greedyCompatCols U K ↔ ∀ k ∈ K, Disjoint (U j) (U k) := by
  simp [greedyCompatCols]

/-- A column `j` belongs to `greedyCompatCols U K` if and only if `U j` is disjoint from the union
`⋃ k ∈ K, U k` of already-selected subsets. -/
theorem mem_greedyCompatCols_iff_disjoint_biUnion {U : J → Set I} {K : Finset J} {j : J} :
    j ∈ greedyCompatCols U K ↔ Disjoint (U j) (⋃ k ∈ K, U k) := by
  rw [mem_greedyCompatCols_iff, Set.disjoint_iUnion₂_right]

/-- When no columns have been selected (`K = ∅`), every column belongs to `greedyCompatCols U ∅`. -/
@[simp]
theorem greedyCompatCols_empty (U : J → Set I) :
    greedyCompatCols U ∅ = Finset.univ := by
  ext j; simp

/-- Enlarging the selected column set `K₁ ⊆ K₂` shrinks `greedyCompatCols U`. -/
theorem greedyCompatCols_anti (U : J → Set I) {K₁ K₂ : Finset J} (hSub : K₁ ⊆ K₂) :
    greedyCompatCols U K₂ ⊆ greedyCompatCols U K₁ := by
  intro j hj
  rw [mem_greedyCompatCols_iff] at hj ⊢
  exact fun k hk ↦ hj k (hSub hk)

/-- `greedyCompatCols U K` is empty if and only if every candidate subset `U j` intersects the
currently covered union `⋃ k ∈ K, U k`. -/
theorem greedyCompatCols_eq_empty_iff {U : J → Set I} {K : Finset J} :
    greedyCompatCols U K = ∅ ↔ ∀ j : J, ¬ Disjoint (U j) (⋃ k ∈ K, U k) := by
  rw [Finset.eq_empty_iff_forall_notMem]
  exact forall_congr' fun _ ↦ not_congr mem_greedyCompatCols_iff_disjoint_biUnion

/-- `greedyCompatCols U K` is nonempty if and only if some column is disjoint from all `U k` for
`k ∈ K`. -/
theorem greedyCompatCols_nonempty_iff {U : J → Set I} {K : Finset J} :
    (greedyCompatCols U K).Nonempty ↔ ∃ j : J, ∀ k ∈ K, Disjoint (U j) (U k) := by
  simp [Finset.Nonempty]

/-- Any column `j ∈ greedyCompatCols U K` whose subset `U j` is nonempty cannot already belong to
`K`. -/
theorem notMem_of_mem_greedyCompatCols {U : J → Set I} {K : Finset J} {j : J}
    (hU : (U j).Nonempty) (hj : j ∈ greedyCompatCols U K) : j ∉ K := by
  intro hjK
  have hDisj : Disjoint (U j) (U j) := mem_greedyCompatCols_iff.mp hj j hjK
  exact hU.ne_empty (disjoint_self.mp hDisj)

/-- When all candidate subsets are nonempty, `greedyCompatCols U K` is contained in the unselected
columns `Finset.univ \ K`. -/
theorem greedyCompatCols_subset_sdiff [DecidableEq J] {U : J → Set I}
    (hU : ∀ j, (U j).Nonempty) (K : Finset J) :
    greedyCompatCols U K ⊆ Finset.univ \ K := by
  intro j hj
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, notMem_of_mem_greedyCompatCols (hU j) hj⟩

/-- When all candidate subsets are nonempty, the number of compatible columns is at most
`Fintype.card J - K.card`. -/
theorem card_greedyCompatCols_le_sub {U : J → Set I} (hU : ∀ j, (U j).Nonempty)
    (K : Finset J) : (greedyCompatCols U K).card ≤ Fintype.card J - K.card := by
  classical
  calc (greedyCompatCols U K).card
      ≤ (Finset.univ \ K).card := Finset.card_le_card (greedyCompatCols_subset_sdiff hU K)
    _ = Fintype.card J - K.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ]

/-- When all candidate subsets are nonempty, selecting all columns leaves no compatible columns. -/
theorem greedyCompatCols_univ_eq_empty {U : J → Set I} (hU : ∀ j, (U j).Nonempty) :
    greedyCompatCols U Finset.univ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj
  exact notMem_of_mem_greedyCompatCols (hU j) hj (Finset.mem_univ j)

/-- An empty candidate subset `U j = ∅` belongs to `greedyCompatCols U K` for every selection `K`,
including selections that already contain `j`. -/
theorem mem_greedyCompatCols_of_eq_empty {U : J → Set I} {j : J} (hEmpty : U j = ∅)
    (K : Finset J) : j ∈ greedyCompatCols U K := by
  rw [mem_greedyCompatCols_iff]
  intro k _
  simp [hEmpty]

/-- If at least one candidate subset `U j` is empty, `greedyCompatCols U K` is nonempty for every
selection `K : Finset J`. -/
theorem greedyCompatCols_nonempty_of_eq_empty {U : J → Set I} {j : J} (hEmpty : U j = ∅)
    (K : Finset J) : (greedyCompatCols U K).Nonempty :=
  ⟨j, mem_greedyCompatCols_of_eq_empty hEmpty K⟩

end GreedyCompatCols

/-! ### Coverage-per-cost score, greedy `argmax` choice, and step preservation -/

section GreedyScore

variable {I J : Type*}

/-- Coverage-per-cost greedy score `((U j).ncard : ℝ) / c j` of column `j : J`. -/
noncomputable def greedyScore (U : J → Set I) (c : J → ℝ) (j : J) : ℝ :=
  ((U j).ncard : ℝ) / c j

lemma greedyScore_def (U : J → Set I) (c : J → ℝ) (j : J) :
    greedyScore U c j = ((U j).ncard : ℝ) / c j := rfl

@[simp, grind =]
lemma greedyScore_apply (U : J → Set I) (c : J → ℝ) (j : J) :
    greedyScore U c j = ((U j).ncard : ℝ) / c j := rfl

/-- When `0 ≤ c j`, the greedy score `greedyScore U c j` is nonnegative. -/
theorem greedyScore_nonneg (U : J → Set I) {c : J → ℝ} {j : J} (hc : 0 ≤ c j) :
    0 ≤ greedyScore U c j :=
  div_nonneg (Nat.cast_nonneg _) hc

/-- Under unit cost `c j = 1`, `greedyScore U c j` reduces to the subset cardinality `(U j).ncard`.
-/
theorem greedyScore_of_cost_one (U : J → Set I) {c : J → ℝ} {j : J} (hc : c j = 1) :
    greedyScore U c j = (U j).ncard := by
  rw [greedyScore_apply, hc, div_one]

section FiniteRows

variable [Finite I]

/-- On a finite ground type `I`, any nonempty subset `U j` with strictly positive cost `0 < c j`
has strictly positive greedy score `0 < greedyScore U c j`. -/
theorem greedyScore_pos {U : J → Set I} {c : J → ℝ} {j : J} (hU : (U j).Nonempty)
    (hc : 0 < c j) : 0 < greedyScore U c j := by
  rw [greedyScore_apply]
  have hCard : 0 < (U j).ncard := (Set.ncard_pos (Set.toFinite (U j))).mpr hU
  exact div_pos (Nat.cast_pos.mpr hCard) hc

end FiniteRows
end GreedyScore

section GreedyChoiceAndStep

section Choice

variable {I J : Type*} [Fintype J]

/-- `jHat` is a greedy `argmax` selection at `K` if `jHat ∈ greedyCompatCols U K` and `jHat`
maximizes `greedyScore U c` over `greedyCompatCols U K`. -/
def IsGreedyChoice (U : J → Set I) (c : J → ℝ) (K : Finset J) (jHat : J) : Prop :=
  jHat ∈ greedyCompatCols U K ∧
    ∀ j ∈ greedyCompatCols U K, greedyScore U c j ≤ greedyScore U c jHat

lemma isGreedyChoice_def (U : J → Set I) (c : J → ℝ) (K : Finset J) (jHat : J) :
    IsGreedyChoice U c K jHat =
      (jHat ∈ greedyCompatCols U K ∧
        ∀ j ∈ greedyCompatCols U K, greedyScore U c j ≤ greedyScore U c jHat) := rfl

@[simp, grind =]
lemma isGreedyChoice_iff {U : J → Set I} {c : J → ℝ} {K : Finset J} {jHat : J} :
    IsGreedyChoice U c K jHat ↔
      jHat ∈ greedyCompatCols U K ∧
        ∀ j ∈ greedyCompatCols U K, greedyScore U c j ≤ greedyScore U c jHat := Iff.rfl

/-- Every greedy choice belongs to `greedyCompatCols U K`. -/
theorem IsGreedyChoice.mem_greedyCompatCols {U : J → Set I} {c : J → ℝ} {K : Finset J}
    {jHat : J} (h : IsGreedyChoice U c K jHat) : jHat ∈ greedyCompatCols U K := h.1

/-- Every greedy choice maximizes `greedyScore U c` among compatible columns. -/
theorem IsGreedyChoice.greedyScore_le {U : J → Set I} {c : J → ℝ} {K : Finset J} {jHat j : J}
    (h : IsGreedyChoice U c K jHat) (hj : j ∈ greedyCompatCols U K) :
    greedyScore U c j ≤ greedyScore U c jHat := h.2 j hj

/-- When `U jHat` is nonempty, a greedy choice `jHat` at `K` is not already in `K`. -/
theorem IsGreedyChoice.notMem {U : J → Set I} {c : J → ℝ} {K : Finset J} {jHat : J}
    (h : IsGreedyChoice U c K jHat) (hU : (U jHat).Nonempty) : jHat ∉ K :=
  notMem_of_mem_greedyCompatCols hU h.mem_greedyCompatCols

/-- Whenever `greedyCompatCols U K` is nonempty, at least one greedy `argmax` choice exists. -/
theorem exists_isGreedyChoice_of_nonempty (U : J → Set I) (c : J → ℝ) {K : Finset J}
    (hL : (greedyCompatCols U K).Nonempty) : ∃ jHat, IsGreedyChoice U c K jHat :=
  Finset.exists_max_image (greedyCompatCols U K) (greedyScore U c) hL

/-- A greedy choice exists at `K` if and only if `greedyCompatCols U K` is nonempty. -/
theorem exists_isGreedyChoice_iff_nonempty {U : J → Set I} {c : J → ℝ} {K : Finset J} :
    (∃ jHat, IsGreedyChoice U c K jHat) ↔ (greedyCompatCols U K).Nonempty :=
  ⟨fun ⟨jHat, h⟩ ↦ ⟨jHat, h.mem_greedyCompatCols⟩, exists_isGreedyChoice_of_nonempty U c⟩

/-- Strict-maximizer uniqueness: if `jHat ∈ greedyCompatCols U K` strictly beats every other
compatible column in `greedyScore U c`, then `jHat` is the unique greedy choice at `K`. -/
theorem isGreedyChoice_iff_eq_of_strict_max {U : J → Set I} {c : J → ℝ} {K : Finset J}
    {jHat : J} (hjHat : jHat ∈ greedyCompatCols U K)
    (hStrict : ∀ j ∈ greedyCompatCols U K, j ≠ jHat → greedyScore U c j < greedyScore U c jHat)
    (j : J) : IsGreedyChoice U c K j ↔ j = jHat := by
  refine ⟨fun hj ↦ ?_, fun hEq ↦ ?_⟩
  · by_contra hne
    exact not_lt_of_ge (hj.greedyScore_le hjHat) (hStrict j hj.mem_greedyCompatCols hne)
  · subst hEq
    refine ⟨hjHat, fun k hk ↦ ?_⟩
    by_cases hkj : k = j
    · subst hkj; exact le_rfl
    · exact (hStrict k hk hkj).le

end Choice

section StepCols

variable {I J : Type*}

/-- Column-set update adjoining a selected column `jHat` to `K` without requiring a
`[DecidableEq J]` typeclass parameter on callers. -/
noncomputable def greedyStepCols (K : Finset J) (jHat : J) : Finset J :=
  @insert J (Finset J) (@Finset.instInsert J (Classical.decEq J)) jHat K

lemma greedyStepCols_def (K : Finset J) (jHat : J) :
    greedyStepCols K jHat =
      @insert J (Finset J) (@Finset.instInsert J (Classical.decEq J)) jHat K := rfl

@[simp, grind =]
lemma mem_greedyStepCols_iff {K : Finset J} {jHat j : J} :
    j ∈ greedyStepCols K jHat ↔ j = jHat ∨ j ∈ K := by
  let _ : DecidableEq J := Classical.decEq J
  exact Finset.mem_insert

/-- The adjoined column `jHat` belongs to `greedyStepCols K jHat`. -/
theorem mem_greedyStepCols_self (K : Finset J) (jHat : J) :
    jHat ∈ greedyStepCols K jHat :=
  mem_greedyStepCols_iff.mpr (Or.inl rfl)

/-- `K` is a subset of `greedyStepCols K jHat`. -/
theorem subset_greedyStepCols (K : Finset J) (jHat : J) :
    K ⊆ greedyStepCols K jHat :=
  fun _ hj ↦ mem_greedyStepCols_iff.mpr (Or.inr hj)

/-- When `jHat ∉ K`, adjoining `jHat` increases cardinality by `1`. -/
theorem card_greedyStepCols_of_notMem {K : Finset J} {jHat : J} (hj : jHat ∉ K) :
    (greedyStepCols K jHat).card = K.card + 1 := by
  let _ : DecidableEq J := Classical.decEq J
  exact Finset.card_insert_of_notMem hj

section StepWithFintype

variable [Fintype J]

/-- Adjoining a compatible column `jHat ∈ greedyCompatCols U K` with `(U jHat).Nonempty` strictly
increases the cardinality of `K` by `1`. -/
theorem card_greedyStepCols_of_mem_greedyCompatCols {U : J → Set I} {K : Finset J} {jHat : J}
    (hU : (U jHat).Nonempty) (hj : jHat ∈ greedyCompatCols U K) :
    (greedyStepCols K jHat).card = K.card + 1 :=
  card_greedyStepCols_of_notMem (notMem_of_mem_greedyCompatCols hU hj)

/-- Adjoining any compatible column `jHat ∈ greedyCompatCols U K` to a set packing `K` preserves
`IsSetPacking`. -/
theorem isSetPacking_greedyStepCols_of_mem_greedyCompatCols {U : J → Set I} {K : Finset J}
    {jHat : J} (hPack : IsSetPacking U K) (hj : jHat ∈ greedyCompatCols U K) :
    IsSetPacking U (greedyStepCols K jHat) := by
  rw [isSetPacking_iff]
  intro j₁ hj₁ j₂ hj₂ hne
  rcases mem_greedyStepCols_iff.mp hj₁ with rfl | hj₁K
  · rcases mem_greedyStepCols_iff.mp hj₂ with rfl | hj₂K
    · exact False.elim (hne rfl)
    · exact mem_greedyCompatCols_iff.mp hj j₂ hj₂K
  · rcases mem_greedyStepCols_iff.mp hj₂ with rfl | hj₂K
    · exact (mem_greedyCompatCols_iff.mp hj j₁ hj₁K).symm
    · exact hPack.disjoint hj₁K hj₂K hne

/-- Compatibility after one greedy step: `j` is compatible with `greedyStepCols K jHat` if and only
if `j` is compatible with `K` and `U j` is disjoint from `U jHat`. -/
theorem mem_greedyCompatCols_greedyStepCols_iff {U : J → Set I} {K : Finset J} {jHat j : J} :
    j ∈ greedyCompatCols U (greedyStepCols K jHat) ↔
      j ∈ greedyCompatCols U K ∧ Disjoint (U j) (U jHat) := by
  simp only [mem_greedyCompatCols_iff, mem_greedyStepCols_iff]
  exact ⟨fun h ↦ ⟨fun k hk ↦ h k (Or.inr hk), h jHat (Or.inl rfl)⟩,
    fun ⟨hK, hjHat⟩ k hk ↦ hk.elim (fun hEq ↦ hEq ▸ hjHat) (hK k)⟩

end StepWithFintype

section StepWithDecidableEq

variable [DecidableEq J]

/-- Given `[DecidableEq J]`, `greedyStepCols K jHat` coincides with `insert jHat K`. -/
theorem greedyStepCols_eq_insert (K : Finset J) (jHat : J) :
    greedyStepCols K jHat = insert jHat K := by
  ext j
  simp

/-- Given `[DecidableEq J]`, `greedyStepCols K jHat` coincides with `K ∪ {jHat}`. -/
theorem greedyStepCols_eq_union_singleton (K : Finset J) (jHat : J) :
    greedyStepCols K jHat = K ∪ {jHat} := by
  ext j
  simp

section StepDecidableFintype

variable [Fintype J]

/-- Given `[DecidableEq J]`, inserting a compatible nonempty column increases cardinality by `1`. -/
theorem card_insert_of_mem_greedyCompatCols {U : J → Set I} {K : Finset J} {jHat : J}
    (hU : (U jHat).Nonempty) (hj : jHat ∈ greedyCompatCols U K) :
    (insert jHat K).card = K.card + 1 := by
  rw [← greedyStepCols_eq_insert]
  exact card_greedyStepCols_of_mem_greedyCompatCols hU hj

/-- Given `[DecidableEq J]`, forming `K ∪ {jHat}` for a compatible nonempty column `jHat` increases
cardinality by `1`. -/
theorem card_union_singleton_of_mem_greedyCompatCols {U : J → Set I} {K : Finset J} {jHat : J}
    (hU : (U jHat).Nonempty) (hj : jHat ∈ greedyCompatCols U K) :
    (K ∪ {jHat}).card = K.card + 1 := by
  rw [← greedyStepCols_eq_union_singleton]
  exact card_greedyStepCols_of_mem_greedyCompatCols hU hj

/-- Given `[DecidableEq J]`, inserting any compatible column into a set packing preserves
`IsSetPacking`. -/
theorem isSetPacking_insert_of_mem_greedyCompatCols {U : J → Set I} {K : Finset J} {jHat : J}
    (hPack : IsSetPacking U K) (hj : jHat ∈ greedyCompatCols U K) :
    IsSetPacking U (insert jHat K) := by
  rw [← greedyStepCols_eq_insert]
  exact isSetPacking_greedyStepCols_of_mem_greedyCompatCols hPack hj

/-- Given `[DecidableEq J]`, adjoining `{jHat}` via `K ∪ {jHat}` for a compatible column `jHat`
preserves `IsSetPacking`. -/
theorem isSetPacking_union_singleton_of_mem_greedyCompatCols {U : J → Set I} {K : Finset J}
    {jHat : J} (hPack : IsSetPacking U K) (hj : jHat ∈ greedyCompatCols U K) :
    IsSetPacking U (K ∪ {jHat}) := by
  rw [← greedyStepCols_eq_union_singleton]
  exact isSetPacking_greedyStepCols_of_mem_greedyCompatCols hPack hj

end StepDecidableFintype
end StepWithDecidableEq
end StepCols
end GreedyChoiceAndStep

/-! ### Universal greedy execution traces and maximal set-packing properties -/

section GreedyTrace

variable {I J : Type*} [Fintype J]

/-- `IsGreedyTrace U c T seq` states that `seq : ℕ → Finset J` is a finite terminating execution
trace of the greedy initialization algorithm in `T` steps: `seq 0 = ∅`, each step `t < T` adjoins a
greedy `argmax` column `jHat` to `seq t`, and `greedyCompatCols U (seq T) = ∅`. -/
def IsGreedyTrace (U : J → Set I) (c : J → ℝ) (T : ℕ) (seq : ℕ → Finset J) : Prop :=
  seq 0 = ∅ ∧
    (∀ t < T, ∃ jHat, IsGreedyChoice U c (seq t) jHat ∧
      seq (t + 1) = greedyStepCols (seq t) jHat) ∧
    greedyCompatCols U (seq T) = ∅

lemma isGreedyTrace_def (U : J → Set I) (c : J → ℝ) (T : ℕ) (seq : ℕ → Finset J) :
    IsGreedyTrace U c T seq =
      (seq 0 = ∅ ∧
        (∀ t < T, ∃ jHat, IsGreedyChoice U c (seq t) jHat ∧
          seq (t + 1) = greedyStepCols (seq t) jHat) ∧
        greedyCompatCols U (seq T) = ∅) := rfl

@[simp, grind =]
lemma isGreedyTrace_iff {U : J → Set I} {c : J → ℝ} {T : ℕ} {seq : ℕ → Finset J} :
    IsGreedyTrace U c T seq ↔
      seq 0 = ∅ ∧
        (∀ t < T, ∃ jHat, IsGreedyChoice U c (seq t) jHat ∧
          seq (t + 1) = greedyStepCols (seq t) jHat) ∧
        greedyCompatCols U (seq T) = ∅ := Iff.rfl

/-- Every greedy trace starts from the empty column set `seq 0 = ∅`. -/
theorem IsGreedyTrace.zero_eq {U : J → Set I} {c : J → ℝ} {T : ℕ} {seq : ℕ → Finset J}
    (h : IsGreedyTrace U c T seq) : seq 0 = ∅ := h.1

/-- Transition step of a greedy trace at iteration `t < T`. -/
theorem IsGreedyTrace.step {U : J → Set I} {c : J → ℝ} {T : ℕ} {seq : ℕ → Finset J}
    (h : IsGreedyTrace U c T seq) {t : ℕ} (ht : t < T) :
    ∃ jHat, IsGreedyChoice U c (seq t) jHat ∧ seq (t + 1) = greedyStepCols (seq t) jHat :=
  h.2.1 t ht

/-- Termination condition of a greedy trace at `t = T`: `greedyCompatCols U (seq T) = ∅`. -/
theorem IsGreedyTrace.greedyCompatCols_eq_empty {U : J → Set I} {c : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (h : IsGreedyTrace U c T seq) :
    greedyCompatCols U (seq T) = ∅ := h.2.2

/-- Prior to termination (`t < T`), the compatible column set `greedyCompatCols U (seq t)` is
nonempty. -/
theorem IsGreedyTrace.greedyCompatCols_nonempty_of_lt {U : J → Set I} {c : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (h : IsGreedyTrace U c T seq) {t : ℕ} (ht : t < T) :
    (greedyCompatCols U (seq t)).Nonempty := by
  obtain ⟨jHat, hChoice, -⟩ := h.step ht
  exact ⟨jHat, hChoice.mem_greedyCompatCols⟩

/-- No terminating greedy trace can exist if any candidate subset `U j` is empty. -/
theorem not_isGreedyTrace_of_eq_empty {U : J → Set I} {j : J} (hEmpty : U j = ∅)
    (c : J → ℝ) (T : ℕ) (seq : ℕ → Finset J) : ¬ IsGreedyTrace U c T seq := by
  intro h
  have hMem : j ∈ greedyCompatCols U (seq T) := mem_greedyCompatCols_of_eq_empty hEmpty (seq T)
  rw [h.greedyCompatCols_eq_empty] at hMem
  exact Finset.notMem_empty j hMem

/-- In any terminating greedy trace, every candidate subset `U j` is necessarily nonempty. -/
theorem IsGreedyTrace.nonempty_col {U : J → Set I} {c : J → ℝ} {T : ℕ} {seq : ℕ → Finset J}
    (h : IsGreedyTrace U c T seq) (j : J) : (U j).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hEmpty
  exact not_isGreedyTrace_of_eq_empty hEmpty c T seq h

/-- Selected column sets grow monotonically along `[0, T]` in any greedy trace. -/
theorem IsGreedyTrace.subset_of_le {U : J → Set I} {c : J → ℝ} {T : ℕ} {seq : ℕ → Finset J}
    (h : IsGreedyTrace U c T seq) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2T : t₂ ≤ T) :
    seq t₁ ⊆ seq t₂ := by
  induction t₂ with
  | zero =>
    have ht₁ : t₁ = 0 := Nat.eq_zero_of_le_zero h12
    subst ht₁
    exact Finset.Subset.refl _
  | succ t₂ ih =>
    rcases Nat.of_le_succ h12 with hle | rfl
    · obtain ⟨jHat, -, hNext⟩ := h.step (Nat.lt_of_succ_le h2T)
      rw [hNext]
      exact (ih hle (Nat.le_of_succ_le h2T)).trans (subset_greedyStepCols (seq t₂) jHat)
    · exact Finset.Subset.refl _

/-- Set-packing invariant: at every step `t ≤ T` of a greedy trace, `seq t` is a set packing. -/
theorem IsGreedyTrace.isSetPacking {U : J → Set I} {c : J → ℝ} {T : ℕ} {seq : ℕ → Finset J}
    (h : IsGreedyTrace U c T seq) {t : ℕ} (ht : t ≤ T) : IsSetPacking U (seq t) := by
  induction t with
  | zero =>
    rw [h.zero_eq]
    exact isSetPacking_empty U
  | succ t ih =>
    obtain ⟨jHat, hChoice, hNext⟩ := h.step (Nat.lt_of_succ_le ht)
    rw [hNext]
    exact isSetPacking_greedyStepCols_of_mem_greedyCompatCols (ih (Nat.le_of_succ_le ht))
      hChoice.mem_greedyCompatCols

/-- At termination `t = T`, `seq T` is a set packing for `U`. -/
theorem IsGreedyTrace.isSetPacking_final {U : J → Set I} {c : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (h : IsGreedyTrace U c T seq) : IsSetPacking U (seq T) :=
  h.isSetPacking le_rfl

/-- Exact cardinality invariant: at every step `t ≤ T` of a greedy trace, `(seq t).card = t`. -/
theorem IsGreedyTrace.card_eq {U : J → Set I} {c : J → ℝ} {T : ℕ} {seq : ℕ → Finset J}
    (h : IsGreedyTrace U c T seq) {t : ℕ} (ht : t ≤ T) : (seq t).card = t := by
  induction t with
  | zero => simp [h.zero_eq]
  | succ t ih =>
    obtain ⟨jHat, hChoice, hNext⟩ := h.step (Nat.lt_of_succ_le ht)
    rw [hNext, card_greedyStepCols_of_mem_greedyCompatCols (h.nonempty_col jHat)
      hChoice.mem_greedyCompatCols, ih (Nat.le_of_succ_le ht)]

/-- Column-count termination bound: every greedy trace terminates in `T ≤ Fintype.card J` steps. -/
theorem IsGreedyTrace.steps_le_card_cols {U : J → Set I} {c : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (h : IsGreedyTrace U c T seq) : T ≤ Fintype.card J := by
  rw [← h.card_eq le_rfl]
  exact Finset.card_le_univ (seq T)

/-- At termination `t = T`, every row of `incidenceMatrix U *ᵥ indicatorVec (seq T)` is at most
`1`. -/
theorem IsGreedyTrace.incidenceMatrix_mulVec_le_one {U : J → Set I} {c : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (h : IsGreedyTrace U c T seq) (i : I) :
    (incidenceMatrix U *ᵥ indicatorVec (seq T)) i ≤ 1 :=
  isSetPacking_iff_incidenceMatrix_mulVec_le_one.mp h.isSetPacking_final i

/-- At termination `t = T`, every candidate subset `U j` intersects `⋃ k ∈ seq T, U k`. -/
theorem IsGreedyTrace.not_disjoint_biUnion {U : J → Set I} {c : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (h : IsGreedyTrace U c T seq) (j : J) :
    ¬ Disjoint (U j) (⋃ k ∈ seq T, U k) :=
  greedyCompatCols_eq_empty_iff.mp h.greedyCompatCols_eq_empty j

/-- Inclusion-maximality of `seq T`: no strict superset `seq T ⊂ K'` in `Finset J` is a set packing
for `U`. -/
theorem IsGreedyTrace.not_isSetPacking_superset {U : J → Set I} {c : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (h : IsGreedyTrace U c T seq) {K' : Finset J} (hSub : seq T ⊂ K') :
    ¬ IsSetPacking U K' := by
  obtain ⟨j, hjK', hjNotMem⟩ := Finset.exists_of_ssubset hSub
  intro hPack'
  have hjCompat : j ∈ greedyCompatCols U (seq T) := by
    rw [mem_greedyCompatCols_iff]
    intro k hk
    have hkK' : k ∈ K' := hSub.subset hk
    have hne : j ≠ k := fun hEq ↦ hjNotMem (hEq ▸ hk)
    exact hPack'.disjoint hjK' hkK' hne
  rw [h.greedyCompatCols_eq_empty] at hjCompat
  exact Finset.notMem_empty j hjCompat

/-- Exact feasibility characterization for greedy traces: `indicatorVec (seq T)` is feasible for
the 0-1 Set Partitioning Problem on `incidenceMatrix U` if and only if `seq T` covers `I`. -/
theorem IsGreedyTrace.isSPPFeasible_iff_isSetCover {U : J → Set I} {c : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (h : IsGreedyTrace U c T seq) :
    IsSPPFeasible (incidenceMatrix U) (indicatorVec (seq T)) ↔ IsSetCover U (seq T) := by
  rw [← isSetPartition_iff_isSPPFeasible_indicatorVec, isSetPartition_iff,
    and_iff_left h.isSetPacking_final]

/-- Singleton-availability sufficient condition: if every element `i` left uncovered at termination
appears as a singleton column `U j = {i}`, then `indicatorVec (seq T)` is unconditionally feasible
for the 0-1 Set Partitioning Problem. -/
theorem IsGreedyTrace.isSPPFeasible_of_uncovered_singleton {U : J → Set I} {c : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (h : IsGreedyTrace U c T seq)
    (hSing : ∀ i : I, i ∉ ⋃ k ∈ seq T, U k → ∃ j : J, U j = {i}) :
    IsSPPFeasible (incidenceMatrix U) (indicatorVec (seq T)) := by
  rw [h.isSPPFeasible_iff_isSetCover, isSetCover_iff_forall_exists_mem]
  intro i
  by_contra hNotCov
  have hNotUnion : i ∉ ⋃ k ∈ seq T, U k := by
    simpa [Set.mem_iUnion] using hNotCov
  obtain ⟨j, hjEq⟩ := hSing i hNotUnion
  apply h.not_disjoint_biUnion j
  rw [hjEq, Set.disjoint_singleton_left]
  exact hNotUnion

/-- If every singleton `{i}` (`i : I`) appears in the candidate family `U`, every greedy trace
produces a feasible 0-1 Set Partitioning solution. -/
theorem IsGreedyTrace.isSPPFeasible_of_forall_singleton {U : J → Set I} {c : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (h : IsGreedyTrace U c T seq)
    (hSing : ∀ i : I, ∃ j : J, U j = {i}) :
    IsSPPFeasible (incidenceMatrix U) (indicatorVec (seq T)) :=
  h.isSPPFeasible_of_uncovered_singleton fun i _ ↦ hSing i

section TraceFintypeRows

variable [Fintype I]

/-- Row-count termination bound: on a finite ground type `I`, every greedy trace terminates in
`T ≤ Fintype.card I` steps. -/
theorem IsGreedyTrace.steps_le_card_rows {U : J → Set I} {c : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (h : IsGreedyTrace U c T seq) : T ≤ Fintype.card I := by
  rw [← h.card_eq le_rfl]
  exact h.isSetPacking_final.card_le_card fun j _ ↦ h.nonempty_col j

/-- Combined dimension termination bound: every greedy trace terminates in at most
`min (Fintype.card J) (Fintype.card I)` steps. -/
theorem IsGreedyTrace.steps_le_min_card {U : J → Set I} {c : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (h : IsGreedyTrace U c T seq) :
    T ≤ min (Fintype.card J) (Fintype.card I) :=
  le_min h.steps_le_card_cols h.steps_le_card_rows

/-- Cardinality feasibility characterization: on a finite ground type `I`, `indicatorVec (seq T)`
is feasible for the 0-1 Set Partitioning Problem if and only if
`∑ k ∈ seq T, (U k).ncard = Fintype.card I`. -/
theorem IsGreedyTrace.isSPPFeasible_iff_sum_ncard_eq {U : J → Set I} {c : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (h : IsGreedyTrace U c T seq) :
    IsSPPFeasible (incidenceMatrix U) (indicatorVec (seq T)) ↔
      ∑ k ∈ seq T, (U k).ncard = Fintype.card I := by
  rw [← isSetPartition_iff_isSPPFeasible_indicatorVec,
    h.isSetPacking_final.isSetPartition_iff_sum_ncard_eq]

end TraceFintypeRows
end GreedyTrace

/-! ### Canonical well-founded recursive greedy column set and initial binary vector -/

section CanonicalGreedy

variable {I J : Type*} [Fintype J]

private lemma sub_card_greedyStepCols_lt {U : J → Set I} {c : J → ℝ} {K : Finset J}
    (h : ∃ jHat, IsGreedyChoice U c K jHat ∧ jHat ∉ K) :
    Fintype.card J - (greedyStepCols K h.choose).card < Fintype.card J - K.card := by
  have hCard : (greedyStepCols K h.choose).card = K.card + 1 :=
    card_greedyStepCols_of_notMem h.choose_spec.2
  have hLe : (greedyStepCols K h.choose).card ≤ Fintype.card J := Finset.card_le_univ _
  omega

/-- Canonical well-founded recursive greedy completion starting from column set `K : Finset J`,
repeatedly adjoining a greedy `argmax` choice outside `K` while one exists. -/
noncomputable def greedyColSetFrom (U : J → Set I) (c : J → ℝ) (K : Finset J) : Finset J :=
  @dite (Finset J) (∃ jHat, IsGreedyChoice U c K jHat ∧ jHat ∉ K) (Classical.propDecidable _)
    (fun h ↦ greedyColSetFrom U c (greedyStepCols K h.choose))
    (fun _ ↦ K)
termination_by Fintype.card J - K.card
decreasing_by exact sub_card_greedyStepCols_lt h

lemma greedyColSetFrom_def (U : J → Set I) (c : J → ℝ) (K : Finset J) :
    greedyColSetFrom U c K =
      @dite (Finset J) (∃ jHat, IsGreedyChoice U c K jHat ∧ jHat ∉ K)
        (Classical.propDecidable _)
        (fun h ↦ greedyColSetFrom U c (greedyStepCols K h.choose))
        (fun _ ↦ K) := by
  rw [greedyColSetFrom]

private noncomputable def greedyNextStep (U : J → Set I) (c : J → ℝ) (K : Finset J) : Finset J :=
  @dite (Finset J) (∃ jHat, IsGreedyChoice U c K jHat ∧ jHat ∉ K) (Classical.propDecidable _)
    (fun h ↦ greedyStepCols K h.choose)
    (fun _ ↦ K)

private noncomputable def greedyRemSteps (U : J → Set I) (c : J → ℝ) (K : Finset J) : ℕ :=
  @dite ℕ (∃ jHat, IsGreedyChoice U c K jHat ∧ jHat ∉ K) (Classical.propDecidable _)
    (fun h ↦ greedyRemSteps U c (greedyStepCols K h.choose) + 1)
    (fun _ ↦ 0)
termination_by Fintype.card J - K.card
decreasing_by exact sub_card_greedyStepCols_lt h

private lemma greedyColSetFrom_pos {U : J → Set I} {c : J → ℝ} {K : Finset J}
    (h : ∃ jHat, IsGreedyChoice U c K jHat ∧ jHat ∉ K) :
    greedyColSetFrom U c K = greedyColSetFrom U c (greedyStepCols K h.choose) := by
  rw [greedyColSetFrom]
  simp only [h, ↓reduceDIte]

private lemma greedyColSetFrom_neg {U : J → Set I} {c : J → ℝ} {K : Finset J}
    (h : ¬ ∃ jHat, IsGreedyChoice U c K jHat ∧ jHat ∉ K) :
    greedyColSetFrom U c K = K := by
  rw [greedyColSetFrom]
  simp only [h, ↓reduceDIte]

private lemma greedyNextStep_pos {U : J → Set I} {c : J → ℝ} {K : Finset J}
    (h : ∃ jHat, IsGreedyChoice U c K jHat ∧ jHat ∉ K) :
    greedyNextStep U c K = greedyStepCols K h.choose := by
  rw [greedyNextStep]
  simp only [h, ↓reduceDIte]

private lemma greedyRemSteps_pos {U : J → Set I} {c : J → ℝ} {K : Finset J}
    (h : ∃ jHat, IsGreedyChoice U c K jHat ∧ jHat ∉ K) :
    greedyRemSteps U c K = greedyRemSteps U c (greedyStepCols K h.choose) + 1 := by
  rw [greedyRemSteps]
  simp only [h, ↓reduceDIte]

private lemma greedyRemSteps_neg {U : J → Set I} {c : J → ℝ} {K : Finset J}
    (h : ¬ ∃ jHat, IsGreedyChoice U c K jHat ∧ jHat ∉ K) :
    greedyRemSteps U c K = 0 := by
  rw [greedyRemSteps]
  simp only [h, ↓reduceDIte]

/-- When every compatible column already belongs to `K`, `greedyColSetFrom U c K` halts immediately
at `K`. -/
theorem greedyColSetFrom_of_forall_mem (U : J → Set I) (c : J → ℝ) {K : Finset J}
    (hMem : ∀ j ∈ greedyCompatCols U K, j ∈ K) :
    greedyColSetFrom U c K = K := by
  refine greedyColSetFrom_neg fun ⟨jHat, hChoice, hjNotMem⟩ ↦ ?_
  exact hjNotMem (hMem jHat hChoice.mem_greedyCompatCols)

/-- When `greedyCompatCols U K = ∅`, `greedyColSetFrom U c K` halts immediately at `K`. -/
theorem greedyColSetFrom_of_eq_empty (U : J → Set I) (c : J → ℝ) {K : Finset J}
    (hEmpty : greedyCompatCols U K = ∅) :
    greedyColSetFrom U c K = K :=
  greedyColSetFrom_of_forall_mem U c fun j hj ↦ by
    rw [hEmpty] at hj
    exact False.elim (Finset.notMem_empty j hj)

/-- When `jHat` is the unique greedy choice at `K` and `(U jHat).Nonempty`, `greedyColSetFrom U c K`
steps to `greedyColSetFrom U c (greedyStepCols K jHat)`. -/
theorem greedyColSetFrom_of_unique_choice (U : J → Set I) (c : J → ℝ) {K : Finset J} {jHat : J}
    (hU : (U jHat).Nonempty) (hUnique : ∀ j, IsGreedyChoice U c K j ↔ j = jHat) :
    greedyColSetFrom U c K = greedyColSetFrom U c (greedyStepCols K jHat) := by
  have hChoice : IsGreedyChoice U c K jHat := (hUnique jHat).mpr rfl
  have hEx : ∃ j, IsGreedyChoice U c K j ∧ j ∉ K := ⟨jHat, hChoice, hChoice.notMem hU⟩
  rw [greedyColSetFrom_pos hEx]
  have hChooseEq : hEx.choose = jHat := (hUnique hEx.choose).mp hEx.choose_spec.1
  rw [hChooseEq]

private lemma greedyColSetFrom_induct (U : J → Set I) (c : J → ℝ) (P : Finset J → Prop)
    (hStep : ∀ K (h : ∃ jHat, IsGreedyChoice U c K jHat ∧ jHat ∉ K),
      P (greedyStepCols K h.choose) → P K)
    (hBase : ∀ K, (¬ ∃ jHat, IsGreedyChoice U c K jHat ∧ jHat ∉ K) → P K)
    (K : Finset J) : P K := by
  suffices ∀ (n : ℕ) (K : Finset J), Fintype.card J - K.card ≤ n → P K from
    this (Fintype.card J - K.card) K le_rfl
  intro n
  induction n with
  | zero =>
    intro K hn
    by_cases h : ∃ jHat, IsGreedyChoice U c K jHat ∧ jHat ∉ K
    · exact False.elim (Nat.not_lt_zero _ (lt_of_lt_of_le (sub_card_greedyStepCols_lt h) hn))
    · exact hBase K h
  | succ n ih =>
    intro K hn
    by_cases h : ∃ jHat, IsGreedyChoice U c K jHat ∧ jHat ∉ K
    · exact hStep K h (ih _ (Nat.le_of_lt_succ (lt_of_lt_of_le (sub_card_greedyStepCols_lt h) hn)))
    · exact hBase K h

private lemma isSetPacking_greedyColSetFrom {U : J → Set I} (c : J → ℝ) (K : Finset J) :
    IsSetPacking U K → IsSetPacking U (greedyColSetFrom U c K) := by
  refine greedyColSetFrom_induct U c
    (fun K ↦ IsSetPacking U K → IsSetPacking U (greedyColSetFrom U c K))
    (fun K h ih hPack ↦ ?_) (fun K h hPack ↦ ?_) K
  · rw [greedyColSetFrom_pos h]
    exact ih (isSetPacking_greedyStepCols_of_mem_greedyCompatCols hPack
      h.choose_spec.1.mem_greedyCompatCols)
  · rw [greedyColSetFrom_neg h]
    exact hPack

private lemma iterate_greedyNextStep_greedyRemSteps (U : J → Set I) (c : J → ℝ) (K : Finset J) :
    (greedyNextStep U c)^[greedyRemSteps U c K] K = greedyColSetFrom U c K := by
  refine greedyColSetFrom_induct U c
    (fun K ↦ (greedyNextStep U c)^[greedyRemSteps U c K] K = greedyColSetFrom U c K)
    (fun K h ih ↦ ?_) (fun K h ↦ ?_) K
  · rw [greedyRemSteps_pos h, greedyColSetFrom_pos h, Function.iterate_succ_apply,
      greedyNextStep_pos h, ih]
  · rw [greedyRemSteps_neg h, greedyColSetFrom_neg h, Function.iterate_zero_apply]

private lemma step_iterate_greedyNextStep (U : J → Set I) (c : J → ℝ) :
    ∀ (t : ℕ) (K : Finset J), t < greedyRemSteps U c K →
      ∃ jHat, IsGreedyChoice U c ((greedyNextStep U c)^[t] K) jHat ∧
        (greedyNextStep U c)^[t + 1] K =
          greedyStepCols ((greedyNextStep U c)^[t] K) jHat := by
  intro t
  induction t with
  | zero =>
    intro K ht
    by_cases h : ∃ jHat, IsGreedyChoice U c K jHat ∧ jHat ∉ K
    · refine ⟨h.choose, h.choose_spec.1, ?_⟩
      rw [Function.iterate_zero_apply, Nat.zero_add, Function.iterate_one]
      exact greedyNextStep_pos h
    · rw [greedyRemSteps_neg h] at ht
      exact False.elim (Nat.not_lt_zero 0 ht)
  | succ t ih =>
    intro K ht
    by_cases h : ∃ jHat, IsGreedyChoice U c K jHat ∧ jHat ∉ K
    · rw [greedyRemSteps_pos h] at ht
      have ht' : t < greedyRemSteps U c (greedyStepCols K h.choose) := Nat.lt_of_succ_lt_succ ht
      simpa only [Function.iterate_succ_apply, greedyNextStep_pos h] using
        ih (greedyStepCols K h.choose) ht'
    · rw [greedyRemSteps_neg h] at ht
      exact False.elim (Nat.not_lt_zero _ ht)

private lemma not_exists_choice_greedyColSetFrom (U : J → Set I) (c : J → ℝ) (K : Finset J) :
    ¬ ∃ jHat, IsGreedyChoice U c (greedyColSetFrom U c K) jHat ∧
      jHat ∉ greedyColSetFrom U c K := by
  refine greedyColSetFrom_induct U c
    (fun K ↦ ¬ ∃ jHat, IsGreedyChoice U c (greedyColSetFrom U c K) jHat ∧
      jHat ∉ greedyColSetFrom U c K)
    (fun K h ih ↦ ?_) (fun K h ↦ ?_) K
  · rwa [greedyColSetFrom_pos h]
  · rwa [greedyColSetFrom_neg h]

/-- Canonical column subset `K` produced by the greedy initialization algorithm starting from `∅`.
-/
noncomputable def greedyColSet (U : J → Set I) (c : J → ℝ) : Finset J :=
  greedyColSetFrom U c ∅

lemma greedyColSet_def (U : J → Set I) (c : J → ℝ) :
    greedyColSet U c = greedyColSetFrom U c ∅ := rfl

/-- `greedyColSet U c` is unconditionally a set packing for `U`. -/
theorem isSetPacking_greedyColSet (U : J → Set I) (c : J → ℝ) :
    IsSetPacking U (greedyColSet U c) :=
  isSetPacking_greedyColSetFrom c ∅ (isSetPacking_empty U)

/-- When all candidate subsets are nonempty, `greedyColSet U c` arises as the terminal state
`seq T` of a valid finite greedy execution trace `IsGreedyTrace U c T seq`. -/
theorem exists_isGreedyTrace_eq_greedyColSet {U : J → Set I} (hU : ∀ j, (U j).Nonempty)
    (c : J → ℝ) :
    ∃ T seq, IsGreedyTrace U c T seq ∧ seq T = greedyColSet U c := by
  let T : ℕ := greedyRemSteps U c ∅
  let seq : ℕ → Finset J := fun t ↦ (greedyNextStep U c)^[t] ∅
  have hSeqT : seq T = greedyColSet U c := iterate_greedyNextStep_greedyRemSteps U c ∅
  refine ⟨T, seq, ⟨rfl, fun t ht ↦ step_iterate_greedyNextStep U c t ∅ ht, ?_⟩, hSeqT⟩
  rw [hSeqT, greedyColSet_def]
  by_contra hNeEmpty
  have hNonempty : (greedyCompatCols U (greedyColSetFrom U c ∅)).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr hNeEmpty
  obtain ⟨jHat, hChoice⟩ := exists_isGreedyChoice_of_nonempty U c hNonempty
  exact not_exists_choice_greedyColSetFrom U c ∅ ⟨jHat, hChoice, hChoice.notMem (hU jHat)⟩

/-- Exact termination criterion: a finite terminating greedy execution trace `IsGreedyTrace` exists
if and only if every candidate subset `U j` is nonempty. -/
theorem exists_isGreedyTrace_iff_forall_nonempty {U : J → Set I} {c : J → ℝ} :
    (∃ T seq, IsGreedyTrace U c T seq) ↔ ∀ j, (U j).Nonempty :=
  ⟨fun ⟨_, _, h⟩ j ↦ h.nonempty_col j, fun hU ↦
    let ⟨T, seq, h, _⟩ := exists_isGreedyTrace_eq_greedyColSet hU c; ⟨T, seq, h⟩⟩

/-- Determinism of `greedyColSet`: if along a greedy trace `seq` every step `t < T` has a unique
greedy `argmax` choice, then `seq T = greedyColSet U c`. -/
theorem IsGreedyTrace.eq_greedyColSet_of_unique {U : J → Set I} {c : J → ℝ} {T : ℕ}
    {seq : ℕ → Finset J} (h : IsGreedyTrace U c T seq)
    (hUnique : ∀ t < T, ∀ j₁ j₂,
      IsGreedyChoice U c (seq t) j₁ → IsGreedyChoice U c (seq t) j₂ → j₁ = j₂) :
    seq T = greedyColSet U c := by
  have hInv : ∀ t ≤ T, greedyColSetFrom U c (seq t) = greedyColSet U c := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [h.zero_eq, ← greedyColSet_def]
    | succ t ih =>
      intro ht
      have htLt : t < T := Nat.lt_of_succ_le ht
      obtain ⟨jHat, hjHat, hNext⟩ := h.step htLt
      have hUneq : ∀ j, IsGreedyChoice U c (seq t) j ↔ j = jHat :=
        fun j ↦ ⟨fun hj ↦ hUnique t htLt j jHat hj hjHat, fun hEq ↦ hEq ▸ hjHat⟩
      rw [hNext, ← greedyColSetFrom_of_unique_choice U c (h.nonempty_col jHat) hUneq]
      exact ih (Nat.le_of_succ_le ht)
  rw [← greedyColSetFrom_of_eq_empty U c h.greedyCompatCols_eq_empty]
  exact hInv T le_rfl

/-- When all candidate subsets are nonempty, `greedyCompatCols U (greedyColSet U c) = ∅`. -/
theorem greedyCompatCols_greedyColSet_eq_empty {U : J → Set I} (hU : ∀ j, (U j).Nonempty)
    (c : J → ℝ) : greedyCompatCols U (greedyColSet U c) = ∅ := by
  obtain ⟨T, seq, hTrace, hEq⟩ := exists_isGreedyTrace_eq_greedyColSet hU c
  rw [← hEq]
  exact hTrace.greedyCompatCols_eq_empty

/-- When all candidate subsets are nonempty, every candidate subset `U j` intersects
`⋃ k ∈ greedyColSet U c, U k`. -/
theorem not_disjoint_biUnion_greedyColSet {U : J → Set I} (hU : ∀ j, (U j).Nonempty)
    (c : J → ℝ) (j : J) : ¬ Disjoint (U j) (⋃ k ∈ greedyColSet U c, U k) := by
  obtain ⟨T, seq, hTrace, hEq⟩ := exists_isGreedyTrace_eq_greedyColSet hU c
  rw [← hEq]
  exact hTrace.not_disjoint_biUnion j

/-- Canonical binary vector `x_ini = indicatorVec (greedyColSet U c)` returned by the greedy
initialization algorithm. -/
noncomputable def greedyInitVec (U : J → Set I) (c : J → ℝ) : J → ℝ :=
  indicatorVec (greedyColSet U c)

lemma greedyInitVec_def (U : J → Set I) (c : J → ℝ) :
    greedyInitVec U c = indicatorVec (greedyColSet U c) := rfl

@[simp, grind =]
lemma greedyInitVec_of_mem {U : J → Set I} {c : J → ℝ} {j : J} (hj : j ∈ greedyColSet U c) :
    greedyInitVec U c j = 1 :=
  indicatorVec_of_mem hj

@[simp, grind =]
lemma greedyInitVec_of_notMem {U : J → Set I} {c : J → ℝ} {j : J} (hj : j ∉ greedyColSet U c) :
    greedyInitVec U c j = 0 :=
  indicatorVec_of_notMem hj

/-- `greedyInitVec U c` is unconditionally a `{0, 1}` binary vector. -/
theorem isBinaryVec_greedyInitVec (U : J → Set I) (c : J → ℝ) :
    IsBinaryVec (greedyInitVec U c) :=
  isBinaryVec_indicatorVec (greedyColSet U c)

/-- The `1`-support `binarySupport (greedyInitVec U c)` recovers `greedyColSet U c`. -/
@[simp, grind =]
theorem binarySupport_greedyInitVec (U : J → Set I) (c : J → ℝ) :
    binarySupport (greedyInitVec U c) = greedyColSet U c :=
  binarySupport_indicatorVec (greedyColSet U c)

/-- Every row of `incidenceMatrix U *ᵥ greedyInitVec U c` is unconditionally at most `1`. -/
theorem incidenceMatrix_mulVec_greedyInitVec_le_one (U : J → Set I) (c : J → ℝ) (i : I) :
    (incidenceMatrix U *ᵥ greedyInitVec U c) i ≤ 1 :=
  isSetPacking_iff_incidenceMatrix_mulVec_le_one.mp (isSetPacking_greedyColSet U c) i

/-- `greedyInitVec U c` is feasible for the 0-1 Set Partitioning Problem on `incidenceMatrix U` if
and only if `greedyColSet U c` covers `I`. -/
theorem isSPPFeasible_greedyInitVec_iff_isSetCover (U : J → Set I) (c : J → ℝ) :
    IsSPPFeasible (incidenceMatrix U) (greedyInitVec U c) ↔ IsSetCover U (greedyColSet U c) := by
  rw [greedyInitVec_def, ← isSetPartition_iff_isSPPFeasible_indicatorVec, isSetPartition_iff,
    and_iff_left (isSetPacking_greedyColSet U c)]

/-- If all candidate subsets are nonempty and every singleton `{i}` appears in `U`, then
`greedyInitVec U c` is unconditionally feasible for the 0-1 Set Partitioning Problem. -/
theorem isSPPFeasible_greedyInitVec_of_forall_singleton {U : J → Set I}
    (hU : ∀ j, (U j).Nonempty) (hSing : ∀ i : I, ∃ j : J, U j = {i}) (c : J → ℝ) :
    IsSPPFeasible (incidenceMatrix U) (greedyInitVec U c) := by
  obtain ⟨T, seq, hTrace, hEq⟩ := exists_isGreedyTrace_eq_greedyColSet hU c
  rw [greedyInitVec_def, ← hEq]
  exact hTrace.isSPPFeasible_of_forall_singleton hSing

section CanonicalFintypeRows

variable [Fintype I]

/-- On a finite ground type `I`, `greedyInitVec U c` is feasible for the 0-1 Set Partitioning
Problem if and only if `∑ k ∈ greedyColSet U c, (U k).ncard = Fintype.card I`. -/
theorem isSPPFeasible_greedyInitVec_iff_sum_ncard_eq (U : J → Set I) (c : J → ℝ) :
    IsSPPFeasible (incidenceMatrix U) (greedyInitVec U c) ↔
      ∑ k ∈ greedyColSet U c, (U k).ncard = Fintype.card I := by
  rw [greedyInitVec_def, ← isSetPartition_iff_isSPPFeasible_indicatorVec,
    (isSetPacking_greedyColSet U c).isSetPartition_iff_sum_ncard_eq]

end CanonicalFintypeRows
end CanonicalGreedy

/-! ### Concrete `Fin 3` feasibility and infeasibility witnesses -/

section GreedyWitnesses

private def greedyFeasFamily : Fin 3 → Set (Fin 3)
  | 0 => {0, 1}
  | 1 => {2}
  | 2 => {0}

private noncomputable def greedyFeasCost : Fin 3 → ℝ
  | 0 => 1 / 2
  | 1 => 1
  | 2 => 1

private lemma nonempty_greedyFeasFamily (j : Fin 3) : (greedyFeasFamily j).Nonempty := by
  fin_cases j
  · exact ⟨0, by simp [greedyFeasFamily]⟩
  · exact ⟨2, by simp [greedyFeasFamily]⟩
  · exact ⟨0, by simp [greedyFeasFamily]⟩

private lemma greedyScore_greedyFeas_0 :
    greedyScore greedyFeasFamily greedyFeasCost 0 = 4 := by
  have hCard : (greedyFeasFamily 0).ncard = 2 := by
    change ({(0 : Fin 3), 1} : Set (Fin 3)).ncard = 2
    rw [Set.ncard_pair (by decide)]
  rw [greedyScore_apply, hCard]
  norm_num [greedyFeasCost]

private lemma greedyScore_greedyFeas_1 :
    greedyScore greedyFeasFamily greedyFeasCost 1 = 1 := by
  have hCard : (greedyFeasFamily 1).ncard = 1 := by
    change ({(2 : Fin 3)} : Set (Fin 3)).ncard = 1
    exact Set.ncard_singleton _
  rw [greedyScore_apply, hCard]
  norm_num [greedyFeasCost]

private lemma greedyScore_greedyFeas_2 :
    greedyScore greedyFeasFamily greedyFeasCost 2 = 1 := by
  have hCard : (greedyFeasFamily 2).ncard = 1 := by
    change ({(0 : Fin 3)} : Set (Fin 3)).ncard = 1
    exact Set.ncard_singleton _
  rw [greedyScore_apply, hCard]
  norm_num [greedyFeasCost]

private lemma isGreedyChoice_greedyFeas_empty_iff (j : Fin 3) :
    IsGreedyChoice greedyFeasFamily greedyFeasCost ∅ j ↔ j = 0 := by
  refine isGreedyChoice_iff_eq_of_strict_max (by simp) (fun k _ hk0 ↦ ?_) j
  fin_cases k
  · exact False.elim (hk0 rfl)
  · change greedyScore greedyFeasFamily greedyFeasCost 1 < _
    rw [greedyScore_greedyFeas_1, greedyScore_greedyFeas_0]; norm_num
  · change greedyScore greedyFeasFamily greedyFeasCost 2 < _
    rw [greedyScore_greedyFeas_2, greedyScore_greedyFeas_0]; norm_num

private lemma greedyCompatCols_greedyFeas_singleton0 :
    greedyCompatCols greedyFeasFamily ({0} : Finset (Fin 3)) = {1} := by
  ext j
  rw [mem_greedyCompatCols_iff]
  fin_cases j
  · dsimp only
    refine ⟨fun hDisj ↦ False.elim ?_, fun h ↦ by simp at h⟩
    exact Set.disjoint_left.mp (hDisj 0 (by decide))
      (show (0 : Fin 3) ∈ greedyFeasFamily 0 by simp [greedyFeasFamily])
      (show (0 : Fin 3) ∈ greedyFeasFamily 0 by simp [greedyFeasFamily])
  · dsimp only
    refine ⟨fun _ ↦ by decide, fun _ k hk ↦ ?_⟩
    rw [Finset.mem_singleton] at hk
    subst hk
    rw [Set.disjoint_left]
    intro i hi1 hi0
    fin_cases i <;> simp [greedyFeasFamily] at hi1 hi0
  · dsimp only
    refine ⟨fun hDisj ↦ False.elim ?_, fun h ↦ by simp at h⟩
    exact Set.disjoint_left.mp (hDisj 0 (by decide))
      (show (0 : Fin 3) ∈ greedyFeasFamily 2 by simp [greedyFeasFamily])
      (show (0 : Fin 3) ∈ greedyFeasFamily 0 by simp [greedyFeasFamily])

private lemma isGreedyChoice_greedyFeas_singleton0_iff (j : Fin 3) :
    IsGreedyChoice greedyFeasFamily greedyFeasCost ({0} : Finset (Fin 3)) j ↔ j = 1 := by
  have hj1 : (1 : Fin 3) ∈ greedyCompatCols greedyFeasFamily ({0} : Finset (Fin 3)) := by
    rw [greedyCompatCols_greedyFeas_singleton0]; simp
  refine isGreedyChoice_iff_eq_of_strict_max hj1 (fun k hk hk1 ↦ ?_) j
  rw [greedyCompatCols_greedyFeas_singleton0, Finset.mem_singleton] at hk
  exact False.elim (hk1 hk)

private lemma greedyCompatCols_greedyFeas_01 :
    greedyCompatCols greedyFeasFamily ({0, 1} : Finset (Fin 3)) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj
  have hj0 : j ∈ greedyCompatCols greedyFeasFamily ({0} : Finset (Fin 3)) :=
    greedyCompatCols_anti greedyFeasFamily (by decide : ({0} : Finset (Fin 3)) ⊆ {0, 1}) hj
  rw [greedyCompatCols_greedyFeas_singleton0, Finset.mem_singleton] at hj0
  subst hj0
  exact notMem_of_mem_greedyCompatCols (nonempty_greedyFeasFamily 1) hj (by decide)

private lemma greedyColSet_greedyFeas :
    greedyColSet greedyFeasFamily greedyFeasCost = {0, 1} := by
  rw [greedyColSet_def,
    greedyColSetFrom_of_unique_choice greedyFeasFamily greedyFeasCost
      (nonempty_greedyFeasFamily 0) isGreedyChoice_greedyFeas_empty_iff,
    greedyStepCols_eq_insert]
  have hIns0 : (insert (0 : Fin 3) ∅ : Finset (Fin 3)) = {0} := rfl
  rw [hIns0,
    greedyColSetFrom_of_unique_choice greedyFeasFamily greedyFeasCost
      (nonempty_greedyFeasFamily 1) isGreedyChoice_greedyFeas_singleton0_iff,
    greedyStepCols_eq_insert]
  have hIns1 : (insert (1 : Fin 3) {0} : Finset (Fin 3)) = {0, 1} := by decide
  rw [hIns1, greedyColSetFrom_of_eq_empty _ _ greedyCompatCols_greedyFeas_01]

private lemma isSetCover_greedyFeas_01 :
    IsSetCover greedyFeasFamily ({0, 1} : Finset (Fin 3)) := by
  rw [isSetCover_iff_forall_exists_mem]
  intro i
  fin_cases i
  · exact ⟨0, by decide, by simp [greedyFeasFamily]⟩
  · exact ⟨0, by decide, by simp [greedyFeasFamily]⟩
  · exact ⟨1, by decide, by simp [greedyFeasFamily]⟩

/-- Concrete non-degenerate `Fin 3` instance with nonempty overlapping candidate subsets and
positive costs in `(0, 1]` on which `greedyInitVec` and every `IsGreedyTrace` produce an exact
feasible 0-1 Set Partitioning solution. -/
theorem exists_greedy_feasible_witness :
    ∃ (U : Fin 3 → Set (Fin 3)) (c : Fin 3 → ℝ),
      (∀ j, (U j).Nonempty) ∧
      (∀ j, 0 < c j) ∧
      IsSPPFeasible (incidenceMatrix U) (greedyInitVec U c) ∧
      ∀ T seq, IsGreedyTrace U c T seq →
        IsSPPFeasible (incidenceMatrix U) (indicatorVec (seq T)) := by
  refine ⟨greedyFeasFamily, greedyFeasCost, nonempty_greedyFeasFamily,
    fun j ↦ by fin_cases j <;> norm_num [greedyFeasCost], ?_, ?_⟩
  · rw [isSPPFeasible_greedyInitVec_iff_isSetCover, greedyColSet_greedyFeas]
    exact isSetCover_greedyFeas_01
  · intro T seq hTrace
    have hEq : seq T = greedyColSet greedyFeasFamily greedyFeasCost := by
      refine hTrace.eq_greedyColSet_of_unique fun t ht j₁ j₂ hj₁ hj₂ ↦ ?_
      rcases t with _ | _ | t
      · rw [hTrace.zero_eq] at hj₁ hj₂
        exact ((isGreedyChoice_greedyFeas_empty_iff j₁).mp hj₁).trans
          ((isGreedyChoice_greedyFeas_empty_iff j₂).mp hj₂).symm
      · obtain ⟨j₀, hj₀, hSeq1⟩ := hTrace.step (Nat.zero_lt_of_lt ht)
        rw [hTrace.zero_eq] at hj₀ hSeq1
        have h0 : j₀ = 0 := (isGreedyChoice_greedyFeas_empty_iff j₀).mp hj₀
        subst h0
        rw [greedyStepCols_eq_insert] at hSeq1
        have hSeq1Eq : seq 1 = {0} := hSeq1
        rw [hSeq1Eq] at hj₁ hj₂
        exact ((isGreedyChoice_greedyFeas_singleton0_iff j₁).mp hj₁).trans
          ((isGreedyChoice_greedyFeas_singleton0_iff j₂).mp hj₂).symm
      · obtain ⟨j₀, hj₀, hSeq1⟩ := hTrace.step (Nat.zero_lt_of_lt ht)
        rw [hTrace.zero_eq] at hj₀ hSeq1
        have h0 : j₀ = 0 := (isGreedyChoice_greedyFeas_empty_iff j₀).mp hj₀
        subst h0
        rw [greedyStepCols_eq_insert] at hSeq1
        have hSeq1Eq : seq 1 = {0} := hSeq1
        obtain ⟨j₁', hj₁', hSeq2⟩ := hTrace.step (t := 1) (by omega)
        rw [hSeq1Eq] at hj₁' hSeq2
        have h1 : j₁' = 1 := (isGreedyChoice_greedyFeas_singleton0_iff j₁').mp hj₁'
        subst h1
        rw [greedyStepCols_eq_insert] at hSeq2
        have hSeq2Eq : seq 2 = {0, 1} := hSeq2.trans (by decide)
        have hSub : ({0, 1} : Finset (Fin 3)) ⊆ seq (t + 2) := by
          rw [← hSeq2Eq]
          exact hTrace.subset_of_le (by omega) (Nat.le_of_lt ht)
        have hMem : j₁ ∈ greedyCompatCols greedyFeasFamily ({0, 1} : Finset (Fin 3)) :=
          greedyCompatCols_anti greedyFeasFamily hSub hj₁.mem_greedyCompatCols
        rw [greedyCompatCols_greedyFeas_01] at hMem
        exact False.elim (Finset.notMem_empty j₁ hMem)
    rw [hTrace.isSPPFeasible_iff_isSetCover, hEq, greedyColSet_greedyFeas]
    exact isSetCover_greedyFeas_01

private def greedyInfeasFamily : Fin 3 → Set (Fin 3)
  | 0 => {0, 1}
  | 1 => {0}
  | 2 => {1, 2}

private noncomputable def greedyInfeasCost : Fin 3 → ℝ
  | 0 => 1 / 2
  | 1 => 1
  | 2 => 1

private lemma nonempty_greedyInfeasFamily (j : Fin 3) : (greedyInfeasFamily j).Nonempty := by
  fin_cases j
  · exact ⟨0, by simp [greedyInfeasFamily]⟩
  · exact ⟨0, by simp [greedyInfeasFamily]⟩
  · exact ⟨1, by simp [greedyInfeasFamily]⟩

private lemma greedyScore_greedyInfeas_0 :
    greedyScore greedyInfeasFamily greedyInfeasCost 0 = 4 := by
  have hCard : (greedyInfeasFamily 0).ncard = 2 := by
    change ({(0 : Fin 3), 1} : Set (Fin 3)).ncard = 2
    rw [Set.ncard_pair (by decide)]
  rw [greedyScore_apply, hCard]
  norm_num [greedyInfeasCost]

private lemma greedyScore_greedyInfeas_1 :
    greedyScore greedyInfeasFamily greedyInfeasCost 1 = 1 := by
  have hCard : (greedyInfeasFamily 1).ncard = 1 := by
    change ({(0 : Fin 3)} : Set (Fin 3)).ncard = 1
    exact Set.ncard_singleton _
  rw [greedyScore_apply, hCard]
  norm_num [greedyInfeasCost]

private lemma greedyScore_greedyInfeas_2 :
    greedyScore greedyInfeasFamily greedyInfeasCost 2 = 2 := by
  have hCard : (greedyInfeasFamily 2).ncard = 2 := by
    change ({(1 : Fin 3), 2} : Set (Fin 3)).ncard = 2
    rw [Set.ncard_pair (by decide)]
  rw [greedyScore_apply, hCard]
  norm_num [greedyInfeasCost]

private lemma isGreedyChoice_greedyInfeas_empty_iff (j : Fin 3) :
    IsGreedyChoice greedyInfeasFamily greedyInfeasCost ∅ j ↔ j = 0 := by
  refine isGreedyChoice_iff_eq_of_strict_max (by simp) (fun k _ hk0 ↦ ?_) j
  fin_cases k
  · exact False.elim (hk0 rfl)
  · change greedyScore greedyInfeasFamily greedyInfeasCost 1 < _
    rw [greedyScore_greedyInfeas_1, greedyScore_greedyInfeas_0]; norm_num
  · change greedyScore greedyInfeasFamily greedyInfeasCost 2 < _
    rw [greedyScore_greedyInfeas_2, greedyScore_greedyInfeas_0]; norm_num

private lemma greedyCompatCols_greedyInfeas_singleton0 :
    greedyCompatCols greedyInfeasFamily ({0} : Finset (Fin 3)) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj
  rw [mem_greedyCompatCols_iff] at hj
  have hDisj := hj 0 (Finset.mem_singleton_self 0)
  fin_cases j
  · exact Set.disjoint_left.mp hDisj
      (show (0 : Fin 3) ∈ greedyInfeasFamily 0 by simp [greedyInfeasFamily])
      (show (0 : Fin 3) ∈ greedyInfeasFamily 0 by simp [greedyInfeasFamily])
  · exact Set.disjoint_left.mp hDisj
      (show (0 : Fin 3) ∈ greedyInfeasFamily 1 by simp [greedyInfeasFamily])
      (show (0 : Fin 3) ∈ greedyInfeasFamily 0 by simp [greedyInfeasFamily])
  · exact Set.disjoint_left.mp hDisj
      (show (1 : Fin 3) ∈ greedyInfeasFamily 2 by simp [greedyInfeasFamily])
      (show (1 : Fin 3) ∈ greedyInfeasFamily 0 by simp [greedyInfeasFamily])

private lemma greedyColSet_greedyInfeas :
    greedyColSet greedyInfeasFamily greedyInfeasCost = {0} := by
  rw [greedyColSet_def,
    greedyColSetFrom_of_unique_choice greedyInfeasFamily greedyInfeasCost
      (nonempty_greedyInfeasFamily 0) isGreedyChoice_greedyInfeas_empty_iff,
    greedyStepCols_eq_insert]
  have hIns0 : (insert (0 : Fin 3) ∅ : Finset (Fin 3)) = {0} := rfl
  rw [hIns0, greedyColSetFrom_of_eq_empty _ _ greedyCompatCols_greedyInfeas_singleton0]

private lemma not_isSetCover_greedyInfeas_singleton0 :
    ¬ IsSetCover greedyInfeasFamily ({0} : Finset (Fin 3)) := by
  rw [isSetCover_iff_forall_exists_mem]
  intro hCov
  obtain ⟨j, hjMem, hj2⟩ := hCov 2
  rw [Finset.mem_singleton] at hjMem
  subst hjMem
  simp [greedyInfeasFamily] at hj2

/-- Concrete `Fin 3` instance (`U 0 = {0, 1}` with cost `1/2`, `U 1 = {0}` with cost `1`,
`U 2 = {1, 2}` with cost `1`) admitting a valid 0-1 Set Partitioning solution (`{1, 2}`), on which
the greedy initialization algorithm uniquely selects column `0` first and immediately halts at `{0}`
with element `2` uncovered, yielding an infeasible vector for both `greedyInitVec` and every
`IsGreedyTrace`. -/
theorem exists_greedy_infeasible_despite_partition_witness :
    ∃ (U : Fin 3 → Set (Fin 3)) (c : Fin 3 → ℝ),
      (∀ j, (U j).Nonempty) ∧
      (∀ j, 0 < c j ∧ c j ≤ 1) ∧
      (∃ x, IsSPPFeasible (incidenceMatrix U) x) ∧
      greedyColSet U c = {0} ∧
      ¬ IsSPPFeasible (incidenceMatrix U) (greedyInitVec U c) ∧
      ∀ T seq, IsGreedyTrace U c T seq →
        T = 1 ∧ seq T = {0} ∧
          ¬ IsSPPFeasible (incidenceMatrix U) (indicatorVec (seq T)) := by
  refine ⟨greedyInfeasFamily, greedyInfeasCost, nonempty_greedyInfeasFamily,
    fun j ↦ by fin_cases j <;> norm_num [greedyInfeasCost], ?_, greedyColSet_greedyInfeas, ?_, ?_⟩
  · refine ⟨indicatorVec ({1, 2} : Finset (Fin 3)), ?_⟩
    rw [← isSetPartition_iff_isSPPFeasible_indicatorVec, isSetPartition_iff_forall_existsUnique]
    intro i
    fin_cases i
    · refine ⟨1, ⟨by decide, by simp [greedyInfeasFamily]⟩, ?_⟩
      rintro j ⟨hjK, hiU⟩; fin_cases j <;> simp [greedyInfeasFamily] at hjK hiU ⊢
    · refine ⟨2, ⟨by decide, by simp [greedyInfeasFamily]⟩, ?_⟩
      rintro j ⟨hjK, hiU⟩; fin_cases j <;> simp [greedyInfeasFamily] at hjK hiU ⊢
    · refine ⟨2, ⟨by decide, by simp [greedyInfeasFamily]⟩, ?_⟩
      rintro j ⟨hjK, hiU⟩; fin_cases j <;> simp [greedyInfeasFamily] at hjK hiU ⊢
  · rw [isSPPFeasible_greedyInitVec_iff_isSetCover, greedyColSet_greedyInfeas]
    exact not_isSetCover_greedyInfeas_singleton0
  · intro T seq hTrace
    have hEq : seq T = {0} := by
      rw [← greedyColSet_greedyInfeas]
      refine hTrace.eq_greedyColSet_of_unique fun t ht j₁ j₂ hj₁ hj₂ ↦ ?_
      rcases t with _ | t
      · rw [hTrace.zero_eq] at hj₁ hj₂
        exact ((isGreedyChoice_greedyInfeas_empty_iff j₁).mp hj₁).trans
          ((isGreedyChoice_greedyInfeas_empty_iff j₂).mp hj₂).symm
      · obtain ⟨j₀, hj₀, hSeq1⟩ := hTrace.step (Nat.zero_lt_of_lt ht)
        rw [hTrace.zero_eq] at hj₀ hSeq1
        have h0 : j₀ = 0 := (isGreedyChoice_greedyInfeas_empty_iff j₀).mp hj₀
        subst h0
        rw [greedyStepCols_eq_insert] at hSeq1
        have hSeq1Eq : seq 1 = {0} := hSeq1
        have hSub : ({0} : Finset (Fin 3)) ⊆ seq (t + 1) := by
          rw [← hSeq1Eq]
          exact hTrace.subset_of_le (by omega) (Nat.le_of_lt ht)
        have hMem : j₁ ∈ greedyCompatCols greedyInfeasFamily ({0} : Finset (Fin 3)) :=
          greedyCompatCols_anti greedyInfeasFamily hSub hj₁.mem_greedyCompatCols
        rw [greedyCompatCols_greedyInfeas_singleton0] at hMem
        exact False.elim (Finset.notMem_empty j₁ hMem)
    have hT1 : T = 1 := by
      rw [← hTrace.card_eq le_rfl, hEq]
      rfl
    refine ⟨hT1, hEq, ?_⟩
    rw [hTrace.isSPPFeasible_iff_isSetCover, hEq]
    exact not_isSetCover_greedyInfeas_singleton0

end GreedyWitnesses

end Papers.arxiv_2503_16652

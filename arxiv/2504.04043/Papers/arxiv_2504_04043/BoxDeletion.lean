module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikram Singh, Min Sun, "An Algorithm to
   Solve Cardinality Constrained Quadratic Optimization Problem with an Application to the Best
   Subset Selection in Regression", arXiv:2504.04043v1, https://arxiv.org/abs/2504.04043, DOI:
   https://doi.org/10.14736/kyb-2026-3-0373. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04043.ProblemFormulation

import Mathlib.Tactic.Linarith

/-!
# Interval 0-Partition, Deletion Rules, and Coordinate Flags

Formalization of interval 0-partitioning, deletion conditions `(D1)`–`(D4)`, three-valued flag
vector interpretation, and tight box minimizers from Section 3 and Subsection 4.3 of Singh and
Sun (`arXiv:2504.04043v1`), carried out under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_04043.disjoint_Ico_zero`,
  `Papers.arxiv_2504_04043.disjoint_zero_Ioc`,
  `Papers.arxiv_2504_04043.disjoint_Ico_Ioc`,
  `Papers.arxiv_2504_04043.splitAtZero_of_lt_of_pos`,
  `Papers.arxiv_2504_04043.splitAtZero_of_eq_left`,
  `Papers.arxiv_2504_04043.splitAtZero_of_eq_right`: exact interval 0-partition identities
  and disjointness lemmas.
- `Papers.arxiv_2504_04043.DeletionCond1`, `Papers.arxiv_2504_04043.DeletionCond2`,
  `Papers.arxiv_2504_04043.DeletionCond3`, `Papers.arxiv_2504_04043.DeletionCond4`: deletion
  conditions `(D1)`–`(D4)` on coordinate boxes, with infeasibility of `(D1)`
  (`infeasible_of_deletionCond1`, `not_mem_ccqoFeasibleSet_of_deletionCond1`) and feasibility of
  `(D4)` and `(D2)` (`feasible_of_deletionCond4`, `feasible_of_deletionCond2`).
- `Papers.arxiv_2504_04043.CoordFlag`, `Papers.arxiv_2504_04043.flagBoxSet`,
  `Papers.arxiv_2504_04043.activeSet`, `Papers.arxiv_2504_04043.nonzeroSet`,
  `Papers.arxiv_2504_04043.zeroSet`, `Papers.arxiv_2504_04043.oneSet`,
  `Papers.arxiv_2504_04043.initialFlag`, `Papers.arxiv_2504_04043.collapseToZero`: flag
  interpretation of partitioned coordinate boxes, cardinality identities, and branching union and
  disjointness lemmas.
- `Papers.arxiv_2504_04043.boxArgMin`,
  `Papers.arxiv_2504_04043.boxArgMin_mem_subBoxSet`,
  `Papers.arxiv_2504_04043.boxArgMin_isMinOn`,
  `Papers.arxiv_2504_04043.ccqoObj_boxArgMin_eq_subsetBoxMin`,
  `Papers.arxiv_2504_04043.boxArgMin_mem_ccqoFeasibleSet`,
  `Papers.arxiv_2504_04043.flagBoxSet_d3_fathom`,
  `Papers.arxiv_2504_04043.flagBoxSet_d24_fathom`: chosen tight box minimizers and terminal
  fathoming theorems for `(D3)` and `(D2)`/`(D4)`.

## Source correspondence

From `main.tex` (Section 3 and Subsection 4.3):

- Subsection 3.1 (Branching): `disjoint_Ico_zero`, `disjoint_zero_Ioc`, `disjoint_Ico_Ioc`,
  `splitAtZero_of_lt_of_pos`, `splitAtZero_of_eq_left`, `splitAtZero_of_eq_right`.
- Subsection 3.3 (Deletion): `DeletionCond1`, `DeletionCond2`, `DeletionCond3`, `DeletionCond4`,
  `deletionCond1_iff`, `deletionCond2_iff`, `deletionCond3_iff`, `deletionCond4_iff`,
  `infeasible_of_deletionCond1`, `not_mem_ccqoFeasibleSet_of_deletionCond1`,
  `l0Norm_le_of_card_sub_le_zeroBoxes`, `feasible_of_deletionCond4`, `feasible_of_deletionCond2`.
- Section 3 (Flag vector interpretation): `CoordFlag`, `CoordFlag.toNat`, `CoordFlag.toSet`,
  `flagBoxSet`, `initialFlag`, `collapseToZero`, `activeSet`, `nonzeroSet`, `zeroSet`, `oneSet`,
  `activeSet_card_add_zeroSet_card`, `oneSet_card_add_nonzeroSet_card_eq_activeSet_card`,
  `oneSet_update_zero_card`, `oneSet_update_nonzero_card`, `flagBoxSet_initialFlag`,
  `flagBoxSet_subset_boxSet`, `flagBoxSet_subset_subBoxSet`, `flagBoxSet_branch_eq_union`,
  `flagBoxSet_branch_disjoint`, `flagBoxSet_infeasible_of_d1`,
  `not_mem_ccqoFeasibleSet_of_flag_d1`.
- Section 3 and Subsection 4.3 (Tight box minimizers and terminal fathoming): `boxArgMin`,
  `boxArgMin_mem_subBoxSet`, `boxArgMin_isMinOn`, `ccqoObj_boxArgMin_eq_subsetBoxMin`,
  `boxArgMin_mem_ccqoFeasibleSet`, `flagBoxSet_d3_fathom`, `flagBoxSet_d24_fathom`.

## Formalization Notes

- Deletion condition `(D2, V)` (`p - k < #{i | V_i = [0, 0]}`): Subsection 3.3 lists `(D2, V)`
  as a condition under which `V` or all its sub-boxes are infeasible, and Algorithm `IBB+`
  discards `V_j` when `(D2, V_j)` holds. In fact, `(D2, V)` bounds the number of potentially
  nonzero coordinates by `< k`, so every point in `V` (within the search box when `k ≤ p`) is
  feasible (`feasible_of_deletionCond2`), and on arbitrary sub-boxes `(D2, V)` must be fathomed
  like `(D4, V)` (`flagBoxSet_d24_fathom`) rather than discarded without updating the incumbent.
  In `IBB+` starting from `initialFlag` with `k < p` and single-coordinate branching, `(D4, V)`
  triggers before the count of `0` flags can exceed `p - k`, so `(D2, V)` is avoided along
  single-coordinate paths.
- Deletion condition `(D3, V)` (`#{i | 0 ∉ V_i} = k`): Algorithm `IBB+` requests a feasible point
  `ṽ_j` in `V_j` achieving `f(ṽ_j) = lb f(V_j)`. Before collapsing remaining flag-`1`
  coordinates to `0`, minimizing over all of `V_j` allows more than `k` nonzero entries, so
  `lb f(V_j)` can be strictly smaller than the objective at every feasible point in `V_j`.
  Collapsing remaining `1` flags to `0` (`collapseToZero`, matching Subsection 4.3) restricts
  `V_j` to its feasible support `nonzeroSet V_j` of size `k` (`flagBoxSet_d3_fathom`), yielding
  a feasible minimizer over all feasible points in `V_j`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2504_04043

/-! ### Interval 0-Partition (§3.1) -/

section IntervalPartition

/-- The half-open interval `[a, 0)` is disjoint from the singleton `{0}`. -/
theorem disjoint_Ico_zero (a : ℝ) : Disjoint (Set.Ico a (0 : ℝ)) ({0} : Set ℝ) := by
  rw [Set.disjoint_left]
  intro x hx h0; rw [Set.mem_singleton_iff] at h0; subst h0; exact (lt_irrefl (0 : ℝ)) hx.2

/-- The singleton `{0}` is disjoint from the half-open interval `(0, b]`. -/
theorem disjoint_zero_Ioc (b : ℝ) : Disjoint ({0} : Set ℝ) (Set.Ioc (0 : ℝ) b) := by
  rw [Set.disjoint_left]
  intro x h0 hx; rw [Set.mem_singleton_iff] at h0; subst h0; exact (lt_irrefl (0 : ℝ)) hx.1

/-- The half-open intervals `[a, 0)` and `(0, b]` are disjoint. -/
theorem disjoint_Ico_Ioc (a b : ℝ) : Disjoint (Set.Ico a (0 : ℝ)) (Set.Ioc (0 : ℝ) b) := by
  rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]

/-- When `a < 0 < b`, the closed interval `[a, b]` partitions into `[a, 0)`, `{0}`, and
`(0, b]`. -/
theorem splitAtZero_of_lt_of_pos {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    Set.Icc a b = Set.Ico a 0 ∪ ({0} ∪ Set.Ioc 0 b) := by
  ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff, Set.mem_Ioc]
  constructor
  · intro ⟨hax, hxb⟩
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact Or.inl ⟨hax, hlt⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hgt, hxb⟩)
  · rintro (⟨hax, hx0⟩ | rfl | ⟨hx0, hxb⟩) <;> [exact ⟨hax, hx0.le.trans hb.le⟩;
      exact ⟨ha.le, hb.le⟩; exact ⟨ha.le.trans hx0.le, hxb⟩]

/-- When `0 ≤ b`, the closed interval `[0, b]` partitions into `{0}` and `(0, b]`. -/
theorem splitAtZero_of_eq_left {b : ℝ} (hb : 0 ≤ b) :
    Set.Icc (0 : ℝ) b = {0} ∪ Set.Ioc 0 b := by
  ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
  constructor
  · intro ⟨h0x, _⟩
    rcases eq_or_lt_of_le h0x with rfl | hlt <;> [exact Or.inl rfl; exact Or.inr ⟨hlt, ‹_›⟩]
  · rintro (rfl | ⟨hx0, hxb⟩) <;> [exact ⟨le_rfl, hb⟩; exact ⟨hx0.le, hxb⟩]

/-- When `a ≤ 0`, the closed interval `[a, 0]` partitions into `[a, 0)` and `{0}`. -/
theorem splitAtZero_of_eq_right {a : ℝ} (ha : a ≤ 0) :
    Set.Icc a (0 : ℝ) = Set.Ico a 0 ∪ {0} := by
  ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff]
  constructor
  · intro ⟨_, hx0⟩
    rcases eq_or_lt_of_le hx0 with rfl | hlt <;> [exact Or.inr rfl; exact Or.inl ⟨‹_›, hlt⟩]
  · rintro (⟨hax, hx0⟩ | rfl) <;> [exact ⟨hax, hx0.le⟩; exact ⟨ha, le_rfl⟩]

end IntervalPartition

/-! ### Deletion Conditions `(D1)`–`(D4)` (§3.3) -/

section DeletionConditions

variable {κ : Type*} [Fintype κ]

/-- Deletion condition `(D1, V)`: strictly more than `k` coordinate intervals do not
contain `0`. -/
def DeletionCond1 (k : ℕ) (V : κ → Set ℝ) : Prop := by
  classical
  exact k < (Finset.univ.filter fun i ↦ (0 : ℝ) ∉ V i).card

lemma deletionCond1_def (k : ℕ) (V : κ → Set ℝ) [DecidablePred fun i ↦ (0 : ℝ) ∉ V i] :
    DeletionCond1 k V ↔ k < (Finset.univ.filter fun i ↦ (0 : ℝ) ∉ V i).card := by
  unfold DeletionCond1; rw [Finset.filter_congr_decidable]

/-- `DeletionCond1 k V` holds if and only if some `Finset` `I` of cardinality `> k` avoids `0`
on every coordinate in `I`. -/
theorem deletionCond1_iff (k : ℕ) (V : κ → Set ℝ) :
    DeletionCond1 k V ↔ ∃ I : Finset κ, k < I.card ∧ ∀ i ∈ I, (0 : ℝ) ∉ V i := by
  classical
  rw [deletionCond1_def]
  exact ⟨fun hk ↦ ⟨_, hk, fun _ hi ↦ (Finset.mem_filter.mp hi).2⟩,
    fun ⟨_, hk, hI⟩ ↦ hk.trans_le (Finset.card_le_card fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI i hi⟩)⟩

/-- Deletion condition `(D2, V)`: strictly more than `|κ| - k` coordinate intervals equal the
degenerate singleton `{0}`. -/
def DeletionCond2 (k : ℕ) (V : κ → Set ℝ) : Prop := by
  classical
  exact Fintype.card κ - k < (Finset.univ.filter fun i ↦ V i = ({0} : Set ℝ)).card

lemma deletionCond2_def (k : ℕ) (V : κ → Set ℝ) [DecidablePred fun i ↦ V i = ({0} : Set ℝ)] :
    DeletionCond2 k V ↔
      Fintype.card κ - k < (Finset.univ.filter fun i ↦ V i = ({0} : Set ℝ)).card := by
  unfold DeletionCond2; rw [Finset.filter_congr_decidable]

/-- `DeletionCond2 k V` holds if and only if some `Finset` `I` of cardinality
`> Fintype.card κ - k` consists solely of `{0}` coordinates. -/
theorem deletionCond2_iff (k : ℕ) (V : κ → Set ℝ) :
    DeletionCond2 k V ↔
      ∃ I : Finset κ, Fintype.card κ - k < I.card ∧ ∀ i ∈ I, V i = ({0} : Set ℝ) := by
  classical
  rw [deletionCond2_def]
  exact ⟨fun hk ↦ ⟨_, hk, fun _ hi ↦ (Finset.mem_filter.mp hi).2⟩,
    fun ⟨_, hk, hI⟩ ↦ hk.trans_le (Finset.card_le_card fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI i hi⟩)⟩

/-- Deletion condition `(D3, V)`: exactly `k` coordinate intervals do not contain `0`. -/
def DeletionCond3 (k : ℕ) (V : κ → Set ℝ) : Prop := by
  classical
  exact (Finset.univ.filter fun i ↦ (0 : ℝ) ∉ V i).card = k

lemma deletionCond3_def (k : ℕ) (V : κ → Set ℝ) [DecidablePred fun i ↦ (0 : ℝ) ∉ V i] :
    DeletionCond3 k V ↔ (Finset.univ.filter fun i ↦ (0 : ℝ) ∉ V i).card = k := by
  unfold DeletionCond3; rw [Finset.filter_congr_decidable]

/-- `DeletionCond3 k V` holds if and only if the coordinates whose intervals avoid `0` form a
`Finset` of cardinality `k`. -/
theorem deletionCond3_iff (k : ℕ) (V : κ → Set ℝ) :
    DeletionCond3 k V ↔ ∃ I : Finset κ, I.card = k ∧ ∀ i, i ∈ I ↔ (0 : ℝ) ∉ V i := by
  classical
  rw [deletionCond3_def]
  refine ⟨fun hk ↦ ⟨_, hk, fun i ↦ by simp⟩, fun ⟨I, hk, hI⟩ ↦ ?_⟩
  have heq : Finset.univ.filter (fun i ↦ (0 : ℝ) ∉ V i) = I := by ext i; simp [hI i]
  rw [heq, hk]

/-- Deletion condition `(D4, V)`: exactly `|κ| - k` coordinate intervals equal the degenerate
singleton `{0}`. -/
def DeletionCond4 (k : ℕ) (V : κ → Set ℝ) : Prop := by
  classical
  exact Fintype.card κ - k = (Finset.univ.filter fun i ↦ V i = ({0} : Set ℝ)).card

lemma deletionCond4_def (k : ℕ) (V : κ → Set ℝ) [DecidablePred fun i ↦ V i = ({0} : Set ℝ)] :
    DeletionCond4 k V ↔
      Fintype.card κ - k = (Finset.univ.filter fun i ↦ V i = ({0} : Set ℝ)).card := by
  unfold DeletionCond4; rw [Finset.filter_congr_decidable]

/-- `DeletionCond4 k V` holds if and only if the `{0}`-fixed coordinates form a `Finset` of
cardinality `Fintype.card κ - k`. -/
theorem deletionCond4_iff (k : ℕ) (V : κ → Set ℝ) :
    DeletionCond4 k V ↔
      ∃ I : Finset κ, Fintype.card κ - k = I.card ∧ ∀ i, i ∈ I ↔ V i = ({0} : Set ℝ) := by
  classical
  rw [deletionCond4_def]
  refine ⟨fun hk ↦ ⟨_, hk, fun i ↦ by simp⟩, fun ⟨I, hk, hI⟩ ↦ ?_⟩
  have heq : Finset.univ.filter (fun i ↦ V i = ({0} : Set ℝ)) = I := by ext i; simp [hI i]
  rw [heq, hk]

/-- Every vector in a coordinate box satisfying `(D1, V)` has $\ell_0$ support strictly larger
than `k`. -/
theorem infeasible_of_deletionCond1 {k : ℕ} {V : κ → Set ℝ} (hD1 : DeletionCond1 k V) :
    ∀ x ∈ Set.pi Set.univ V, k < l0Norm x := by
  classical
  intro x hx; rw [deletionCond1_def] at hD1; rw [l0Norm_def]
  refine hD1.trans_le (Finset.card_le_card fun i hi ↦ ?_)
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨Finset.mem_univ i, fun hxi ↦ hi.2 (hxi ▸ hx i (Set.mem_univ i))⟩

/-- Under `(D1, V)`, no point of the coordinate box belongs to `ccqoFeasibleSet lb ub k`. -/
theorem not_mem_ccqoFeasibleSet_of_deletionCond1 {lb ub : κ → ℝ} {k : ℕ} {V : κ → Set ℝ}
    (hD1 : DeletionCond1 k V) : ∀ x ∈ Set.pi Set.univ V, x ∉ ccqoFeasibleSet lb ub k := by
  intro x hx hfeas; rw [mem_ccqoFeasibleSet_iff] at hfeas
  exact (not_le_of_gt (infeasible_of_deletionCond1 hD1 x hx)) hfeas.2

/-- When `k ≤ Fintype.card κ` and at least `Fintype.card κ - k` coordinate intervals equal
`{0}`, every vector in the box has `l0Norm x ≤ k`. -/
theorem l0Norm_le_of_card_sub_le_zeroBoxes {k : ℕ} {V : κ → Set ℝ}
    [DecidablePred fun i ↦ V i = ({0} : Set ℝ)]
    (hcard : Fintype.card κ - k ≤ (Finset.univ.filter fun i ↦ V i = ({0} : Set ℝ)).card)
    (hk : k ≤ Fintype.card κ) :
    ∀ x ∈ Set.pi Set.univ V, l0Norm x ≤ k := by
  classical
  intro x hx
  let Z : Finset κ := Finset.univ.filter fun i ↦ V i = ({0} : Set ℝ)
  let I : Finset κ := Finset.univ.filter fun i ↦ ¬(V i = ({0} : Set ℝ))
  have hI : ∀ i, i ∉ I → x i = 0 := by
    intro i hi
    have hVi : V i = ({0} : Set ℝ) := by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    have hxi : x i ∈ V i := hx i (Set.mem_univ i)
    rwa [hVi, Set.mem_singleton_iff] at hxi
  have hpart : I.card + Z.card = Fintype.card κ := by
    simp only [I, Z, Finset.card_filter, ← Finset.sum_add_distrib]
    trans ∑ _i : κ, 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> omega
    · simp
  have hZeq : Z = @Finset.filter κ (fun i ↦ V i = ({0} : Set ℝ)) ‹_› Finset.univ := by
    rw [Finset.filter_congr_decidable]
  have hcard' : Fintype.card κ - k ≤ Z.card := by
    rwa [hZeq]
  exact (l0Norm_le_of_eq_zero hI).trans (by omega)

/-- When `k ≤ Fintype.card κ`, a sub-box of `boxSet lb ub` satisfying `(D4, V)` lies entirely
within `ccqoFeasibleSet lb ub k`. -/
theorem feasible_of_deletionCond4 {lb ub : κ → ℝ} {k : ℕ} {V : κ → Set ℝ}
    (hk : k ≤ Fintype.card κ) (hD4 : DeletionCond4 k V)
    (hsub : Set.pi Set.univ V ⊆ boxSet lb ub) :
    ∀ x ∈ Set.pi Set.univ V, x ∈ ccqoFeasibleSet lb ub k := by
  classical
  intro x hx
  rw [mem_ccqoFeasibleSet_iff]
  refine ⟨hsub hx, l0Norm_le_of_card_sub_le_zeroBoxes ?_ hk x hx⟩
  rw [deletionCond4_def] at hD4
  exact hD4.le

/-- When `k ≤ Fintype.card κ`, a sub-box of `boxSet lb ub` satisfying `(D2, V)` lies entirely
within `ccqoFeasibleSet lb ub k`. -/
theorem feasible_of_deletionCond2 {lb ub : κ → ℝ} {k : ℕ} {V : κ → Set ℝ}
    (hk : k ≤ Fintype.card κ) (hD2 : DeletionCond2 k V)
    (hsub : Set.pi Set.univ V ⊆ boxSet lb ub) :
    ∀ x ∈ Set.pi Set.univ V, x ∈ ccqoFeasibleSet lb ub k := by
  classical
  intro x hx
  rw [mem_ccqoFeasibleSet_iff]
  refine ⟨hsub hx, l0Norm_le_of_card_sub_le_zeroBoxes ?_ hk x hx⟩
  rw [deletionCond2_def] at hD2
  exact hD2.le

end DeletionConditions

/-! ### Flag Vector Interpretation and Tight Box Minimizers (§3) -/

section CoordFlagSection

/-- Three-valued coordinate flag used by `IBB+`: `.zero` (`0`) fixes `[0, 0]`,
`.containsZero` (`1`) keeps `[lb_i, ub_i]`, and `.nonzero` (`2`) restricts to
`[lb_i, ub_i] \ {0}`. -/
inductive CoordFlag : Type
  | zero
  | containsZero
  | nonzero
  deriving DecidableEq, Repr

/-- Integer encoding of a coordinate flag (`0`, `1`, `2`). -/
def CoordFlag.toNat : CoordFlag → ℕ
  | .zero => 0
  | .containsZero => 1
  | .nonzero => 2

lemma CoordFlag.toNat_def (f : CoordFlag) :
    f.toNat = match f with | .zero => 0 | .containsZero => 1 | .nonzero => 2 := by
  cases f <;> rfl

@[simp, grind =]
lemma CoordFlag.toNat_zero : CoordFlag.zero.toNat = 0 := by
  simp [CoordFlag.toNat]

@[simp, grind =]
lemma CoordFlag.toNat_containsZero : CoordFlag.containsZero.toNat = 1 := by
  simp [CoordFlag.toNat]

@[simp, grind =]
lemma CoordFlag.toNat_nonzero : CoordFlag.nonzero.toNat = 2 := by
  simp [CoordFlag.toNat]

/-- Coordinate interval interpretation of a flag within `[a, b]`. -/
def CoordFlag.toSet (a b : ℝ) : CoordFlag → Set ℝ
  | .zero => {0}
  | .containsZero => Set.Icc a b
  | .nonzero => Set.Icc a b \ {0}

lemma CoordFlag.toSet_def (a b : ℝ) (f : CoordFlag) :
    f.toSet a b = match f with
      | .zero => {0} | .containsZero => Set.Icc a b | .nonzero => Set.Icc a b \ {0} := by
  cases f <;> rfl

@[simp, grind =]
lemma CoordFlag.toSet_zero (a b : ℝ) : CoordFlag.zero.toSet a b = {0} := by
  simp [CoordFlag.toSet]

@[simp, grind =]
lemma CoordFlag.toSet_containsZero (a b : ℝ) :
    CoordFlag.containsZero.toSet a b = Set.Icc a b := by
  simp [CoordFlag.toSet]

@[simp, grind =]
lemma CoordFlag.toSet_nonzero (a b : ℝ) :
    CoordFlag.nonzero.toSet a b = Set.Icc a b \ {0} := by
  simp [CoordFlag.toSet]

/-- Working box subset of `κ → ℝ` determined by bounding vectors `lb`, `ub` and a coordinate
flag vector `V`. -/
def flagBoxSet {κ : Type*} (lb ub : κ → ℝ) (V : κ → CoordFlag) : Set (κ → ℝ) :=
  Set.pi Set.univ fun i ↦ (V i).toSet (lb i) (ub i)

lemma flagBoxSet_def {κ : Type*} (lb ub : κ → ℝ) (V : κ → CoordFlag) :
    flagBoxSet lb ub V = Set.pi Set.univ fun i ↦ (V i).toSet (lb i) (ub i) := by
  simp [flagBoxSet]

@[simp, grind =]
lemma mem_flagBoxSet_iff {κ : Type*} (lb ub : κ → ℝ) (V : κ → CoordFlag) (x : κ → ℝ) :
    x ∈ flagBoxSet lb ub V ↔ ∀ i, x i ∈ (V i).toSet (lb i) (ub i) := by
  simp [flagBoxSet_def]

/-- Initial all-`containsZero` (`1`) flag vector representing the full search box. -/
def initialFlag (κ : Type*) : κ → CoordFlag :=
  fun _ ↦ .containsZero

lemma initialFlag_def (κ : Type*) : initialFlag κ = fun _ ↦ .containsZero := by
  funext i
  simp [initialFlag]

@[simp, grind =]
lemma initialFlag_apply (κ : Type*) (i : κ) : initialFlag κ i = .containsZero := by
  simp [initialFlag]

/-- Collapsing remaining `.containsZero` (`1`) flags to `.zero` (`0`), leaving `.zero` and
`.nonzero` unchanged. -/
def collapseToZero {κ : Type*} (V : κ → CoordFlag) : κ → CoordFlag :=
  fun i ↦ match V i with
    | .containsZero => .zero
    | f => f

lemma collapseToZero_def {κ : Type*} (V : κ → CoordFlag) :
    collapseToZero V = fun i ↦ match V i with | .containsZero => .zero | f => f := by
  unfold collapseToZero
  rfl

@[simp, grind =]
lemma collapseToZero_apply {κ : Type*} (V : κ → CoordFlag) (i : κ) :
    collapseToZero V i = match V i with | .containsZero => .zero | f => f := by
  unfold collapseToZero
  rfl

lemma collapseToZero_of_zero {κ : Type*} {V : κ → CoordFlag} {i : κ} (h : V i = .zero) :
    collapseToZero V i = .zero := by
  simp [h]

lemma collapseToZero_of_containsZero {κ : Type*} {V : κ → CoordFlag} {i : κ}
    (h : V i = .containsZero) : collapseToZero V i = .zero := by
  simp [h]

lemma collapseToZero_of_nonzero {κ : Type*} {V : κ → CoordFlag} {i : κ} (h : V i = .nonzero) :
    collapseToZero V i = .nonzero := by
  simp [h]

section FlagSets

variable {κ : Type*} [Fintype κ]

/-- Indices whose flag is not `.zero` (either `.containsZero` or `.nonzero`). -/
def activeSet (V : κ → CoordFlag) : Finset κ :=
  Finset.univ.filter fun i ↦ V i ≠ .zero

lemma activeSet_def (V : κ → CoordFlag) :
    activeSet V = Finset.univ.filter fun i ↦ V i ≠ .zero := by
  simp [activeSet]

@[simp, grind =]
lemma mem_activeSet_iff (V : κ → CoordFlag) (i : κ) :
    i ∈ activeSet V ↔ V i ≠ .zero := by
  simp [activeSet_def]

/-- Indices strictly separated from zero (`V i = .nonzero`). -/
def nonzeroSet (V : κ → CoordFlag) : Finset κ :=
  Finset.univ.filter fun i ↦ V i = .nonzero

lemma nonzeroSet_def (V : κ → CoordFlag) :
    nonzeroSet V = Finset.univ.filter fun i ↦ V i = .nonzero := by
  simp [nonzeroSet]

@[simp, grind =]
lemma mem_nonzeroSet_iff (V : κ → CoordFlag) (i : κ) :
    i ∈ nonzeroSet V ↔ V i = .nonzero := by
  simp [nonzeroSet_def]

/-- Indices fixed to zero (`V i = .zero`). -/
def zeroSet (V : κ → CoordFlag) : Finset κ :=
  Finset.univ.filter fun i ↦ V i = .zero

lemma zeroSet_def (V : κ → CoordFlag) :
    zeroSet V = Finset.univ.filter fun i ↦ V i = .zero := by
  simp [zeroSet]

@[simp, grind =]
lemma mem_zeroSet_iff (V : κ → CoordFlag) (i : κ) :
    i ∈ zeroSet V ↔ V i = .zero := by
  simp [zeroSet_def]

/-- Indices still containing zero as an unbranched coordinate (`V i = .containsZero`). -/
def oneSet (V : κ → CoordFlag) : Finset κ :=
  Finset.univ.filter fun i ↦ V i = .containsZero

lemma oneSet_def (V : κ → CoordFlag) :
    oneSet V = Finset.univ.filter fun i ↦ V i = .containsZero := by
  simp [oneSet]

@[simp, grind =]
lemma mem_oneSet_iff (V : κ → CoordFlag) (i : κ) :
    i ∈ oneSet V ↔ V i = .containsZero := by
  simp [oneSet_def]

@[simp, grind =]
lemma oneSet_initialFlag : oneSet (initialFlag κ) = Finset.univ := by
  ext i; simp

@[simp, grind =]
lemma activeSet_collapseToZero (V : κ → CoordFlag) :
    activeSet (collapseToZero V) = nonzeroSet V := by
  ext i
  cases h : V i <;> simp [h]

@[simp, grind =]
lemma oneSet_collapseToZero (V : κ → CoordFlag) :
    oneSet (collapseToZero V) = ∅ := by
  ext i
  cases h : V i <;> simp [h]

/-- The cardinalities of `activeSet V` and `zeroSet V` partition `Fintype.card κ`. -/
theorem activeSet_card_add_zeroSet_card (V : κ → CoordFlag) :
    (activeSet V).card + (zeroSet V).card = Fintype.card κ := by
  simp only [activeSet_def, zeroSet_def, Finset.card_filter, ← Finset.sum_add_distrib]
  trans ∑ _i : κ, 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : V i = .zero <;> simp [h]
  · simp

/-- The cardinalities of `oneSet V` and `nonzeroSet V` sum to the cardinality of
`activeSet V`. -/
theorem oneSet_card_add_nonzeroSet_card_eq_activeSet_card (V : κ → CoordFlag) :
    (oneSet V).card + (nonzeroSet V).card = (activeSet V).card := by
  classical
  have hpart : oneSet V ∪ nonzeroSet V = activeSet V := by
    ext i
    cases h : V i <;> simp [h]
  have hdisj : Disjoint (oneSet V) (nonzeroSet V) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [mem_oneSet_iff] at hi1
    rw [mem_nonzeroSet_iff] at hi2
    rw [hi1] at hi2
    cases hi2
  rw [← hpart, Finset.card_union_of_disjoint hdisj]

/-- Updating a `.containsZero` coordinate `η` to `.zero` decreases `(oneSet V).card` by `1`. -/
theorem oneSet_update_zero_card [DecidableEq κ] {V : κ → CoordFlag} {η : κ}
    (hη : V η = .containsZero) :
    (oneSet (Function.update V η .zero)).card + 1 = (oneSet V).card := by
  have heq : oneSet (Function.update V η .zero) = (oneSet V).erase η := by
    ext i
    by_cases hi : i = η
    · subst hi; simp
    · simp [hi]
  rw [heq, Finset.card_erase_add_one (by simpa using hη)]

/-- Updating a `.containsZero` coordinate `η` to `.nonzero` decreases `(oneSet V).card` by
`1`. -/
theorem oneSet_update_nonzero_card [DecidableEq κ] {V : κ → CoordFlag} {η : κ}
    (hη : V η = .containsZero) :
    (oneSet (Function.update V η .nonzero)).card + 1 = (oneSet V).card := by
  have heq : oneSet (Function.update V η .nonzero) = (oneSet V).erase η := by
    ext i
    by_cases hi : i = η
    · subst hi; simp
    · simp [hi]
  rw [heq, Finset.card_erase_add_one (by simpa using hη)]

end FlagSets

section FlagGeometry

variable {κ : Type*}

/-- The initial flag vector `initialFlag κ` represents the full bounding box `boxSet lb ub`. -/
theorem flagBoxSet_initialFlag (lb ub : κ → ℝ) :
    flagBoxSet lb ub (initialFlag κ) = boxSet lb ub := by
  ext x
  simp [mem_boxSet_iff, mem_flagBoxSet_iff]

/-- When `0` lies in `[lb i, ub i]` for all `i`, every flag box `flagBoxSet lb ub V` is a
subset of `boxSet lb ub`. -/
theorem flagBoxSet_subset_boxSet {lb ub : κ → ℝ} (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i)
    (V : κ → CoordFlag) : flagBoxSet lb ub V ⊆ boxSet lb ub := by
  intro x hx
  rw [mem_flagBoxSet_iff] at hx
  rw [mem_boxSet_iff]
  intro i
  have hxi := hx i
  cases hVi : V i
  · rw [hVi, CoordFlag.toSet_zero, Set.mem_singleton_iff] at hxi
    rw [hxi]
    exact h0 i
  · rw [hVi, CoordFlag.toSet_containsZero, Set.mem_Icc] at hxi
    exact hxi
  · rw [hVi, CoordFlag.toSet_nonzero, Set.mem_sdiff, Set.mem_Icc] at hxi
    exact hxi.1

/-- When `0` lies in `[lb i, ub i]` for all `i`, `flagBoxSet lb ub V` is contained in the
support-restricted box `subBoxSet lb ub (activeSet V)`. -/
theorem flagBoxSet_subset_subBoxSet [Fintype κ] {lb ub : κ → ℝ}
    (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (V : κ → CoordFlag) :
    flagBoxSet lb ub V ⊆ subBoxSet lb ub (activeSet V) := by
  intro x hx
  rw [mem_subBoxSet_iff]
  refine ⟨flagBoxSet_subset_boxSet h0 V hx, fun i hi ↦ ?_⟩
  rw [mem_activeSet_iff] at hi
  push Not at hi
  rw [mem_flagBoxSet_iff] at hx
  have hxi := hx i
  rwa [hi, CoordFlag.toSet_zero, Set.mem_singleton_iff] at hxi

/-- Branching on a `.containsZero` coordinate `η` (with `lb η ≤ 0 ≤ ub η`) partitions
`flagBoxSet lb ub V` into the `.zero` and `.nonzero` child flag boxes. -/
theorem flagBoxSet_branch_eq_union [DecidableEq κ] {lb ub : κ → ℝ} {V : κ → CoordFlag} {η : κ}
    (h0η : lb η ≤ 0 ∧ 0 ≤ ub η) (hVη : V η = .containsZero) :
    flagBoxSet lb ub V =
      flagBoxSet lb ub (Function.update V η .zero) ∪
        flagBoxSet lb ub (Function.update V η .nonzero) := by
  ext x
  simp only [Set.mem_union, mem_flagBoxSet_iff]
  constructor
  · intro hx
    by_cases hxη : x η = 0
    · refine Or.inl fun i ↦ ?_
      by_cases hi : i = η
      · subst hi; simp [hxη]
      · simpa [Function.update_of_ne hi] using hx i
    · refine Or.inr fun i ↦ ?_
      by_cases hi : i = η
      · subst hi
        have hmem := hx i
        rw [hVη, CoordFlag.toSet_containsZero] at hmem
        simpa [Function.update_self] using ⟨hmem, hxη⟩
      · simpa [Function.update_of_ne hi] using hx i
  · rintro (hx | hx) i
    · by_cases hi : i = η
      · subst hi
        have hmem := hx i
        simp only [Function.update_self, CoordFlag.toSet_zero, Set.mem_singleton_iff] at hmem
        rw [hVη, CoordFlag.toSet_containsZero, Set.mem_Icc, hmem]
        exact h0η
      · simpa [Function.update_of_ne hi] using hx i
    · by_cases hi : i = η
      · subst hi
        have hmem := hx i
        simp only [Function.update_self, CoordFlag.toSet_nonzero, Set.mem_sdiff] at hmem
        rw [hVη, CoordFlag.toSet_containsZero]
        exact hmem.1
      · simpa [Function.update_of_ne hi] using hx i

/-- Updating coordinate `η` to `.zero` versus `.nonzero` produces disjoint flag boxes. -/
theorem flagBoxSet_branch_disjoint [DecidableEq κ] (lb ub : κ → ℝ) (V : κ → CoordFlag)
    (η : κ) :
    Disjoint (flagBoxSet lb ub (Function.update V η .zero))
      (flagBoxSet lb ub (Function.update V η .nonzero)) := by
  rw [Set.disjoint_left]
  intro x hx0 hx2
  rw [mem_flagBoxSet_iff] at hx0 hx2
  have h0 := hx0 η
  have h2 := hx2 η
  simp only [Function.update_self, CoordFlag.toSet_zero, Set.mem_singleton_iff] at h0
  simp only [Function.update_self, CoordFlag.toSet_nonzero, Set.mem_sdiff,
    Set.mem_singleton_iff] at h2
  exact h2.2 h0

/-- Under flag deletion condition `(D1)` (`k < (nonzeroSet V).card`), every point of
`flagBoxSet lb ub V` has `k < l0Norm x`. -/
theorem flagBoxSet_infeasible_of_d1 [Fintype κ] {lb ub : κ → ℝ} {k : ℕ} {V : κ → CoordFlag}
    (hD1 : k < (nonzeroSet V).card) :
    ∀ x ∈ flagBoxSet lb ub V, k < l0Norm x := by
  classical
  intro x hx
  rw [l0Norm_def]
  refine hD1.trans_le (Finset.card_le_card fun i hi ↦ ?_)
  rw [mem_nonzeroSet_iff] at hi
  rw [mem_flagBoxSet_iff] at hx
  have hxi := hx i
  rw [hi, CoordFlag.toSet_nonzero, Set.mem_sdiff, Set.mem_singleton_iff] at hxi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi.2⟩

/-- Under flag deletion condition `(D1)` (`k < (nonzeroSet V).card`), no point of
`flagBoxSet lb ub V` is CCQO-feasible. -/
theorem not_mem_ccqoFeasibleSet_of_flag_d1 [Fintype κ] {lb ub : κ → ℝ} {k : ℕ}
    {V : κ → CoordFlag} (hD1 : k < (nonzeroSet V).card) :
    ∀ x ∈ flagBoxSet lb ub V, x ∉ ccqoFeasibleSet lb ub k := by
  intro x hx hfeas
  rw [mem_ccqoFeasibleSet_iff] at hfeas
  exact (not_le_of_gt (flagBoxSet_infeasible_of_d1 hD1 x hx)) hfeas.2

end FlagGeometry

section BoxArgMinSection

variable {κ : Type*} [Fintype κ]

/-- A chosen global minimizer of `ccqoObj Q q c` on `subBoxSet lb ub I`, witnessing the tight
lower bound `subsetBoxMin Q q c lb ub I`. -/
noncomputable def boxArgMin (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (I : Finset κ) : κ → ℝ :=
  Classical.choose (exists_isMinOn_subBoxSet Q q c (nonempty_subBoxSet_of_zero_mem h0 I))

lemma boxArgMin_def (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (I : Finset κ) :
    boxArgMin Q q c lb ub h0 I =
      Classical.choose (exists_isMinOn_subBoxSet Q q c (nonempty_subBoxSet_of_zero_mem h0 I)) := by
  simp [boxArgMin]

/-- The chosen tight box minimizer `boxArgMin Q q c lb ub h0 I` lies in
`subBoxSet lb ub I`. -/
theorem boxArgMin_mem_subBoxSet (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (I : Finset κ) :
    boxArgMin Q q c lb ub h0 I ∈ subBoxSet lb ub I :=
  (Classical.choose_spec
    (exists_isMinOn_subBoxSet Q q c (nonempty_subBoxSet_of_zero_mem h0 I))).1

/-- `boxArgMin Q q c lb ub h0 I` minimizes `ccqoObj Q q c` over `subBoxSet lb ub I`. -/
theorem boxArgMin_isMinOn (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (I : Finset κ) :
    IsMinOn (ccqoObj Q q c) (subBoxSet lb ub I) (boxArgMin Q q c lb ub h0 I) :=
  (Classical.choose_spec
    (exists_isMinOn_subBoxSet Q q c (nonempty_subBoxSet_of_zero_mem h0 I))).2

/-- The objective value at `boxArgMin Q q c lb ub h0 I` equals `subsetBoxMin Q q c lb ub I`. -/
theorem ccqoObj_boxArgMin_eq_subsetBoxMin (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (I : Finset κ) :
    ccqoObj Q q c (boxArgMin Q q c lb ub h0 I) = subsetBoxMin Q q c lb ub I :=
  (subsetBoxMin_eq_of_isMinOn Q q c (boxArgMin_mem_subBoxSet Q q c h0 I)
    (boxArgMin_isMinOn Q q c h0 I)).symm

/-- Whenever `I.card ≤ k`, `boxArgMin Q q c lb ub h0 I` belongs to `ccqoFeasibleSet lb ub k`. -/
theorem boxArgMin_mem_ccqoFeasibleSet (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) {I : Finset κ} {k : ℕ}
    (hIk : I.card ≤ k) :
    boxArgMin Q q c lb ub h0 I ∈ ccqoFeasibleSet lb ub k :=
  subBoxSet_subset_ccqoFeasibleSet lb ub hIk (boxArgMin_mem_subBoxSet Q q c h0 I)

/-- Under flag deletion condition `(D3)` (`(nonzeroSet V).card = k`), collapsing remaining
`.containsZero` flags to `.zero` restricts the active support to `nonzeroSet V` of size `k`,
makes `boxArgMin Q q c lb ub h0 (nonzeroSet V)` CCQO-feasible, and shows
`subsetBoxMin Q q c lb ub (nonzeroSet V)` lower-bounds `ccqoObj Q q c` on all feasible points
in `flagBoxSet lb ub V`. -/
theorem flagBoxSet_d3_fathom (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) {k : ℕ} {V : κ → CoordFlag}
    (hD3 : (nonzeroSet V).card = k) :
    activeSet (collapseToZero V) = nonzeroSet V ∧
      (activeSet (collapseToZero V)).card = k ∧
      boxArgMin Q q c lb ub h0 (nonzeroSet V) ∈ ccqoFeasibleSet lb ub k ∧
      ∀ x ∈ flagBoxSet lb ub V, x ∈ ccqoFeasibleSet lb ub k →
        subsetBoxMin Q q c lb ub (nonzeroSet V) ≤ ccqoObj Q q c x := by
  classical
  refine ⟨activeSet_collapseToZero V, by rw [activeSet_collapseToZero, hD3],
    boxArgMin_mem_ccqoFeasibleSet Q q c h0 hD3.le, fun x hx hfeas ↦ ?_⟩
  rw [mem_ccqoFeasibleSet_iff] at hfeas
  have hsub : nonzeroSet V ⊆ Finset.univ.filter fun i ↦ x i ≠ 0 := by
    intro i hi
    rw [mem_nonzeroSet_iff] at hi
    rw [mem_flagBoxSet_iff] at hx
    have hxi := hx i
    rw [hi, CoordFlag.toSet_nonzero, Set.mem_sdiff, Set.mem_singleton_iff] at hxi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi.2⟩
  have hcard : (Finset.univ.filter fun i ↦ x i ≠ 0).card ≤ (nonzeroSet V).card := by
    rw [hD3]
    simpa [l0Norm_def] using hfeas.2
  have heq : Finset.univ.filter (fun i ↦ x i ≠ 0) = nonzeroSet V :=
    (Finset.eq_of_subset_of_card_le hsub hcard).symm
  have hxsub : x ∈ subBoxSet lb ub (nonzeroSet V) := by
    rw [mem_subBoxSet_iff]
    refine ⟨hfeas.1, fun i hi ↦ ?_⟩
    rw [← heq, Finset.mem_filter] at hi
    push Not at hi
    exact hi (Finset.mem_univ i)
  exact subsetBoxMin_le_of_mem Q q c hxsub

/-- Under flag condition `(D2)`/`(D4)` (`(activeSet V).card ≤ k`), every point of
`flagBoxSet lb ub V` is CCQO-feasible and has objective bounded below by
`subsetBoxMin Q q c lb ub (activeSet V)`. -/
theorem flagBoxSet_d24_fathom (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) {k : ℕ} {V : κ → CoordFlag}
    (hD24 : (activeSet V).card ≤ k) :
    ∀ x ∈ flagBoxSet lb ub V,
      x ∈ ccqoFeasibleSet lb ub k ∧
        subsetBoxMin Q q c lb ub (activeSet V) ≤ ccqoObj Q q c x := by
  intro x hx
  have hxsub : x ∈ subBoxSet lb ub (activeSet V) :=
    flagBoxSet_subset_subBoxSet h0 V hx
  exact ⟨subBoxSet_subset_ccqoFeasibleSet lb ub hD24 hxsub,
    subsetBoxMin_le_of_mem Q q c hxsub⟩

end BoxArgMinSection

end CoordFlagSection

end Papers.arxiv_2504_04043

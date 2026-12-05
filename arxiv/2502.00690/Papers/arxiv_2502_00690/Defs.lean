module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuefan Cao, Xiaoyu Li, Yingyu Liang,
   Zhizhou Sha, Zhenmei Shi, Zhao Song, Jiahao Zhang, "Dissecting Submission Limit in
   Desk-Rejections: A Mathematical Analysis of Fairness in AI Conference Policies",
   arXiv:2502.00690v1, https://arxiv.org/abs/2502.00690v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for the Submission Limit Desk-Rejection Problem

This module formalizes the problem formulation, basic set-theoretic incidence facts, author
classifications, ideal desk-rejection, fairness cost functions, individual and group fairness
metrics, matrix/linear-programming formulations, and the conventional order-based desk-rejection
algorithm from Cao, Li, Liang, Sha, Shi, Song, and Zhang, *Dissecting Submission Limit in
Desk-Rejections: A Mathematical Analysis of Fairness in AI Conference Policies*
(`arXiv:2502.00690`).

## Main definitions

- `SubmissionLimitInstance`: an instance `(A, P, {P_i}, x)` of the submission limit problem
  (Definition 3.1, `def:submit_limit_problem`).
- `SubmissionLimitInstance.paperAuthors`, `SubmissionLimitInstance.coauthors`,
  `SubmissionLimitInstance.remainingPapers`, `SubmissionLimitInstance.IsFeasible`,
  `SubmissionLimitInstance.IsFeasibleReject`: paper author sets, coauthors, retained papers,
  and kept/rejected feasibility predicates.
- `SubmissionLimitInstance.IsIdealDeskRejection`, `SubmissionLimitInstance.HasIdealDeskRejection`:
  ideal desk-rejection solutions (Definitions 4.1 and A.2, `def:good_solution`,
  `def:achievability`).
- `SubmissionLimitInstance.IsNonCompliant`, `SubmissionLimitInstance.IsVulnerable`,
  `SubmissionLimitInstance.IsSafe`: the three author categories (Definition A.1,
  `def:three_kinds_authors`).
- `SubmissionLimitInstance.authorCost`, `SubmissionLimitInstance.individualFairness`,
  `SubmissionLimitInstance.groupFairness`: author cost function and individual/group fairness
  metrics (Definitions 5.1, 5.4, and 5.5, `def:cost`, `def:individual_fair`, `def:group_fair`).
- `SubmissionLimitInstance.authorPaperMatrix`, `SubmissionLimitInstance.degDiagMatrix`,
  `SubmissionLimitInstance.degDiagInvMatrix`, `SubmissionLimitInstance.indMatrixObj`,
  `SubmissionLimitInstance.groupMatrixObj`, `SubmissionLimitInstance.IsMatrixFeasible`:
  matrix and LP-relaxation formulations (Definitions 5.7–5.15).
- `SubmissionLimitInstance.conventionalDeskReject`: the order-based conventional desk-rejection
  algorithm (Algorithm 2, `alg:conventional_desk_reject_algo`).

## Main results

- `SubmissionLimitInstance.mem_paperAuthors_iff`, `SubmissionLimitInstance.card_papers_eq`,
  `SubmissionLimitInstance.card_paperAuthors_eq`, `SubmissionLimitInstance.coauthors_eq`:
  the four incidence facts (Facts 3.2–3.5, `main.tex:393-416`).
- `SubmissionLimitInstance.isFeasible_iff_isFeasibleReject`: equivalence between the kept-set and
  rejected-set feasibility constraints in Definition 3.1.
- `SubmissionLimitInstance.author_category_trichotomy`: the three author categories partition
  the author set.
- `SubmissionLimitInstance.conventionalDeskReject_isFeasible`: Algorithm 2 always outputs a
  feasible paper subset.
-/

public section

namespace Papers.arxiv_2502_00690

/-! ### Section 3.2: Problem Formulation (Definition 3.1 and Facts 3.2–3.5) -/

/-- An instance of the Submission Limit Problem (Definition 3.1, `def:submit_limit_problem`,
`main.tex:379-390`) with `n` authors (`Fin n`), `m` papers (`Fin m`), paper subsets
`papers i ⊆ Fin m` for each author `i`, and positive submission limit `limit`. -/
@[ext]
structure SubmissionLimitInstance (n m : ℕ) where
  /-- The set `P_i ⊆ P` of papers submitted by author `a_i`. -/
  papers : Fin n → Finset (Fin m)
  /-- The maximum number `x ∈ ℕ₊` of papers each author is allowed to keep. -/
  limit : ℕ
  /-- Positivity of the submission limit (`x > 0`). -/
  limit_pos : 0 < limit
  deriving DecidableEq

namespace SubmissionLimitInstance

open scoped Matrix

variable {n m : ℕ}

/-- The set `A_j ⊆ A` of authors of paper `p_j` (Definition 3.1, `main.tex:380`). -/
def paperAuthors (inst : SubmissionLimitInstance n m) (j : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ j ∈ inst.papers i

/-- Fact 3.2 (`main.tex:393-395`): author `a_i` is in `A_j` if and only if paper `p_j` is in
`P_i`. -/
@[simp]
theorem mem_paperAuthors_iff (inst : SubmissionLimitInstance n m) (i : Fin n) (j : Fin m) :
    i ∈ inst.paperAuthors j ↔ j ∈ inst.papers i := by
  simp [paperAuthors]

/-- Fact 3.3 (`main.tex:397-402`): `|P_i| = |{p_j ∈ P : a_i ∈ A_j}|`. -/
theorem card_papers_eq (inst : SubmissionLimitInstance n m) (i : Fin n) :
    (inst.papers i).card = (Finset.univ.filter fun j ↦ i ∈ inst.paperAuthors j).card := by
  congr 1
  ext j
  simp [mem_paperAuthors_iff]

/-- Fact 3.4 (`main.tex:404-409`): `|A_j| = |{a_i ∈ A : p_j ∈ P_i}|`. -/
theorem card_paperAuthors_eq (inst : SubmissionLimitInstance n m) (j : Fin m) :
    (inst.paperAuthors j).card = (Finset.univ.filter fun i ↦ j ∈ inst.papers i).card := by
  rfl

/-- The set `C_i ⊆ A` of coauthors of author `a_i`: authors distinct from `a_i` who share at least
one submitted paper with `a_i` (Definition 3.1, `main.tex:380`). -/
def coauthors (inst : SubmissionLimitInstance n m) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k ↦ k ≠ i ∧ ∃ j ∈ inst.papers i, j ∈ inst.papers k

/-- Membership characterization for `coauthors`. -/
theorem mem_coauthors_iff (inst : SubmissionLimitInstance n m) (i k : Fin n) :
    k ∈ inst.coauthors i ↔ k ≠ i ∧ ∃ j ∈ inst.papers i, j ∈ inst.papers k := by
  simp [coauthors]

/-- Fact 3.5 (`main.tex:411-416`): `C_i = (⋃_{p_j ∈ P_i} A_j) \ {a_i}`. -/
theorem coauthors_eq (inst : SubmissionLimitInstance n m) (i : Fin n) :
    inst.coauthors i = ((inst.papers i).biUnion inst.paperAuthors).erase i := by
  ext k
  simp [coauthors, mem_paperAuthors_iff]

/-- The set `{p_j ∈ S : a_i ∈ A_j}` of papers of author `a_i` remaining in `S`
(Definition 3.1, `main.tex:384`). -/
def remainingPapers (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)) (i : Fin n) :
    Finset (Fin m) :=
  S.filter fun j ↦ i ∈ inst.paperAuthors j

/-- Membership characterization for `remainingPapers`. -/
@[simp]
theorem mem_remainingPapers_iff (inst : SubmissionLimitInstance n m) (S : Finset (Fin m))
    (i : Fin n) (j : Fin m) :
    j ∈ inst.remainingPapers S i ↔ j ∈ S ∧ j ∈ inst.papers i := by
  simp [remainingPapers, mem_paperAuthors_iff]

/-- `remainingPapers inst S i` is the intersection `S ∩ P_i`. -/
theorem remainingPapers_eq_inter (inst : SubmissionLimitInstance n m) (S : Finset (Fin m))
    (i : Fin n) :
    inst.remainingPapers S i = S ∩ inst.papers i := by
  ext j
  simp [mem_remainingPapers_iff]

/-- The remaining papers of author `a_i` form a subset of `P_i`. -/
theorem remainingPapers_subset_papers (inst : SubmissionLimitInstance n m) (S : Finset (Fin m))
    (i : Fin n) :
    inst.remainingPapers S i ⊆ inst.papers i := by
  rw [remainingPapers_eq_inter]
  exact Finset.inter_subset_right

/-- The remaining papers of author `a_i` form a subset of `S`. -/
theorem remainingPapers_subset (inst : SubmissionLimitInstance n m) (S : Finset (Fin m))
    (i : Fin n) :
    inst.remainingPapers S i ⊆ S := by
  rw [remainingPapers_eq_inter]
  exact Finset.inter_subset_left

/-- Every author retains at most `|P_i|` papers. -/
theorem card_remainingPapers_le_papers (inst : SubmissionLimitInstance n m) (S : Finset (Fin m))
    (i : Fin n) :
    (inst.remainingPapers S i).card ≤ (inst.papers i).card :=
  Finset.card_le_card (inst.remainingPapers_subset_papers S i)

/-- Every author retains at most `|S|` papers. -/
theorem card_remainingPapers_le_card (inst : SubmissionLimitInstance n m) (S : Finset (Fin m))
    (i : Fin n) :
    (inst.remainingPapers S i).card ≤ S.card :=
  Finset.card_le_card (inst.remainingPapers_subset S i)

/-- Keeping all papers leaves each author with all their submitted papers. -/
@[simp]
theorem remainingPapers_univ (inst : SubmissionLimitInstance n m) (i : Fin n) :
    inst.remainingPapers Finset.univ i = inst.papers i := by
  rw [remainingPapers_eq_inter, Finset.univ_inter]

/-- Keeping no papers leaves each author with no papers. -/
@[simp]
theorem remainingPapers_empty (inst : SubmissionLimitInstance n m) (i : Fin n) :
    inst.remainingPapers ∅ i = ∅ := by
  rw [remainingPapers_eq_inter, Finset.empty_inter]

/-- Monotonicity of `remainingPapers` in `S`. -/
theorem remainingPapers_mono (inst : SubmissionLimitInstance n m) {S T : Finset (Fin m)}
    (h : S ⊆ T) (i : Fin n) :
    inst.remainingPapers S i ⊆ inst.remainingPapers T i := by
  rw [remainingPapers_eq_inter, remainingPapers_eq_inter]
  exact Finset.inter_subset_inter_right h

/-- Double counting of remaining papers across all authors and papers in `S`. -/
theorem sum_card_remainingPapers (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)) :
    ∑ i : Fin n, (inst.remainingPapers S i).card = ∑ j ∈ S, (inst.paperAuthors j).card := by
  simp_rw [remainingPapers, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [paperAuthors, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Kept-set feasibility predicate (Definition 3.1, `main.tex:382-385`): every author retains at
most `x` papers in `S`. -/
def IsFeasible (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)) : Prop :=
  ∀ i : Fin n, (inst.remainingPapers S i).card ≤ inst.limit

/-- Characterization of `IsFeasible`. -/
theorem isFeasible_iff (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)) :
    inst.IsFeasible S ↔ ∀ i : Fin n, (inst.remainingPapers S i).card ≤ inst.limit := by
  rfl

instance instDecidablePredIsFeasible (inst : SubmissionLimitInstance n m) :
    DecidablePred inst.IsFeasible :=
  fun S ↦ decidable_of_iff _ (inst.isFeasible_iff S).symm

/-- Rejected-set feasibility predicate (Definition 3.1, `main.tex:386-389`): removing `Sbar` leaves
every author with at most `x` papers. -/
def IsFeasibleReject (inst : SubmissionLimitInstance n m) (Sbar : Finset (Fin m)) : Prop :=
  ∀ i : Fin n, (inst.papers i).card - (inst.remainingPapers Sbar i).card ≤ inst.limit

/-- Complement identity: `|P_i| = |S ∩ P_i| + |(P \ S) ∩ P_i|`. -/
theorem card_remainingPapers_add_sdiff (inst : SubmissionLimitInstance n m) (S : Finset (Fin m))
    (i : Fin n) :
    (inst.remainingPapers S i).card + (inst.remainingPapers (Finset.univ \ S) i).card =
      (inst.papers i).card := by
  have hdisj : Disjoint (inst.remainingPapers S i) (inst.remainingPapers (Finset.univ \ S) i) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [mem_remainingPapers_iff] at hj1 hj2
    exact (Finset.mem_sdiff.1 hj2.1).2 hj1.1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext j
  simp only [Finset.mem_union, mem_remainingPapers_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

/-- Equivalence between the kept-set and rejected-set formulations in Definition 3.1
(`main.tex:382-389`). -/
theorem isFeasible_iff_isFeasibleReject (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)) :
    inst.IsFeasible S ↔ inst.IsFeasibleReject (Finset.univ \ S) := by
  refine forall_congr' fun i ↦ ?_
  have h := inst.card_remainingPapers_add_sdiff S i
  omega

/-- The empty subset of papers is always feasible. -/
theorem isFeasible_empty (inst : SubmissionLimitInstance n m) : inst.IsFeasible ∅ := by
  intro i
  simp

/-- Any subset of a feasible set is feasible. -/
theorem isFeasible_subset (inst : SubmissionLimitInstance n m) {S T : Finset (Fin m)}
    (hT : inst.IsFeasible T) (hST : S ⊆ T) : inst.IsFeasible S :=
  fun i ↦ (Finset.card_le_card (inst.remainingPapers_mono hST i)).trans (hT i)

/-! ### Section 4 and Appendix A.1: Ideal Desk-Rejection and Author Categories -/

/-- Ideal desk-rejection (Definition 4.1, `def:good_solution`, `main.tex:428-431`): every author
`a_i` retains exactly `min x |P_i|` papers. -/
def IsIdealDeskRejection (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)) : Prop :=
  ∀ i : Fin n, (inst.remainingPapers S i).card = min inst.limit (inst.papers i).card

/-- Characterization of `IsIdealDeskRejection`. -/
theorem isIdealDeskRejection_iff (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)) :
    inst.IsIdealDeskRejection S ↔
      ∀ i : Fin n, (inst.remainingPapers S i).card = min inst.limit (inst.papers i).card := by
  rfl

instance instDecidablePredIsIdealDeskRejection (inst : SubmissionLimitInstance n m) :
    DecidablePred inst.IsIdealDeskRejection :=
  fun S ↦ decidable_of_iff _ (inst.isIdealDeskRejection_iff S).symm

/-- Every ideal desk-rejection is feasible. -/
theorem IsIdealDeskRejection.isFeasible {inst : SubmissionLimitInstance n m} {S : Finset (Fin m)}
    (hS : inst.IsIdealDeskRejection S) : inst.IsFeasible S :=
  fun i ↦ (hS i).le.trans (min_le_left _ _)

/-- Remark (`main.tex:432-434`): an ideal desk-rejection retains all papers of every compliant
author (`|P_i| ≤ x`) and rejects exactly `|P_i| - x` papers of every non-compliant author
(`|P_i| > x`). -/
theorem isIdealDeskRejection_iff_rejected (inst : SubmissionLimitInstance n m)
    (S : Finset (Fin m)) :
    inst.IsIdealDeskRejection S ↔
      (∀ i : Fin n, (inst.papers i).card ≤ inst.limit → inst.papers i ⊆ S) ∧
      (∀ i : Fin n, inst.limit < (inst.papers i).card →
        (inst.remainingPapers (Finset.univ \ S) i).card = (inst.papers i).card - inst.limit) := by
  constructor
  · intro hS
    refine ⟨fun i hle ↦ ?_, fun i hgt ↦ ?_⟩
    · have hcard : (inst.remainingPapers S i).card = (inst.papers i).card := by
        rw [hS i, min_eq_right hle]
      have heq : inst.remainingPapers S i = inst.papers i :=
        Finset.eq_of_subset_of_card_le (inst.remainingPapers_subset_papers S i) hcard.ge
      rw [← heq]
      exact inst.remainingPapers_subset S i
    · have hcard : (inst.remainingPapers S i).card = inst.limit := by
        rw [hS i, min_eq_left hgt.le]
      have hsum := inst.card_remainingPapers_add_sdiff S i
      omega
  · rintro ⟨hcomp, hnoncomp⟩ i
    by_cases hle : (inst.papers i).card ≤ inst.limit
    · rw [min_eq_right hle]
      have heq : inst.remainingPapers S i = inst.papers i := by
        rw [remainingPapers_eq_inter, Finset.inter_eq_right.2 (hcomp i hle)]
      rw [heq]
    · push Not at hle
      rw [min_eq_left hle.le]
      have hsum := inst.card_remainingPapers_add_sdiff S i
      have hrej := hnoncomp i hle
      omega

/-- Positive achievability of an ideal desk-rejection (Definition A.2, `def:achievability`,
`main.tex:767-774`). -/
def HasIdealDeskRejection (inst : SubmissionLimitInstance n m) : Prop :=
  ∃ S : Finset (Fin m), inst.IsIdealDeskRejection S

/-- Characterization of `HasIdealDeskRejection`. -/
theorem hasIdealDeskRejection_iff (inst : SubmissionLimitInstance n m) :
    inst.HasIdealDeskRejection ↔ ∃ S : Finset (Fin m), inst.IsIdealDeskRejection S := by
  rfl

/-- Non-compliant author (Definition A.1, `def:three_kinds_authors`, `main.tex:757`):
`|P_i| > x`. -/
def IsNonCompliant (inst : SubmissionLimitInstance n m) (i : Fin n) : Prop :=
  inst.limit < (inst.papers i).card

/-- Characterization of `IsNonCompliant`. -/
theorem isNonCompliant_iff (inst : SubmissionLimitInstance n m) (i : Fin n) :
    inst.IsNonCompliant i ↔ inst.limit < (inst.papers i).card := by
  rfl

/-- Vulnerable author (Definition A.1, `def:three_kinds_authors`, `main.tex:759`):
`|P_i| ≤ x` and at least one coauthor is non-compliant. -/
def IsVulnerable (inst : SubmissionLimitInstance n m) (i : Fin n) : Prop :=
  (inst.papers i).card ≤ inst.limit ∧ ∃ k ∈ inst.coauthors i, inst.IsNonCompliant k

/-- Characterization of `IsVulnerable`. -/
theorem isVulnerable_iff (inst : SubmissionLimitInstance n m) (i : Fin n) :
    inst.IsVulnerable i ↔
      (inst.papers i).card ≤ inst.limit ∧ ∃ k ∈ inst.coauthors i, inst.IsNonCompliant k := by
  rfl

/-- Safe author (Definition A.1, `def:three_kinds_authors`, `main.tex:761`):
`|P_i| ≤ x` and all coauthors comply with the submission limit. -/
def IsSafe (inst : SubmissionLimitInstance n m) (i : Fin n) : Prop :=
  (inst.papers i).card ≤ inst.limit ∧ ∀ k ∈ inst.coauthors i, (inst.papers k).card ≤ inst.limit

/-- Characterization of `IsSafe`. -/
theorem isSafe_iff (inst : SubmissionLimitInstance n m) (i : Fin n) :
    inst.IsSafe i ↔
      (inst.papers i).card ≤ inst.limit ∧
        ∀ k ∈ inst.coauthors i, (inst.papers k).card ≤ inst.limit := by
  rfl

/-- Every author belongs to at least one of the three categories (non-compliant, vulnerable, safe),
and the three categories are pairwise disjoint. -/
theorem author_category_trichotomy (inst : SubmissionLimitInstance n m) (i : Fin n) :
    (inst.IsNonCompliant i ∨ inst.IsVulnerable i ∨ inst.IsSafe i) ∧
      ¬(inst.IsNonCompliant i ∧ inst.IsVulnerable i) ∧
      ¬(inst.IsNonCompliant i ∧ inst.IsSafe i) ∧
      ¬(inst.IsVulnerable i ∧ inst.IsSafe i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : inst.limit < (inst.papers i).card
    · exact Or.inl h
    · push Not at h
      by_cases hv : ∃ k ∈ inst.coauthors i, inst.IsNonCompliant k
      · exact Or.inr (Or.inl ⟨h, hv⟩)
      · push Not at hv
        exact Or.inr (Or.inr ⟨h, fun k hk ↦ Nat.le_of_not_lt (hv k hk)⟩)
  · rintro ⟨h1, h2, _⟩; exact Nat.not_lt_of_ge h2 h1
  · rintro ⟨h1, h2, _⟩; exact Nat.not_lt_of_ge h2 h1
  · rintro ⟨⟨_, k, hk, hnc⟩, ⟨_, hsafe⟩⟩; exact Nat.not_lt_of_ge (hsafe k hk) hnc

/-! ### Section 5.1: Cost Function and Fairness Metrics (Definitions 5.1, 5.4, 5.5) -/

/-- Author cost function `c(a_i, S)` (Definition 5.1, `def:cost`, `main.tex:465-470`): the fraction
of author `a_i`'s submitted papers that are rejected under kept set `S`. -/
noncomputable def authorCost (inst : SubmissionLimitInstance n m) (i : Fin n)
    (S : Finset (Fin m)) : ℝ :=
  ((inst.papers i).card - (inst.remainingPapers S i).card : ℝ) / ((inst.papers i).card : ℝ)

/-- Explicit formula for `authorCost`. -/
theorem authorCost_eq (inst : SubmissionLimitInstance n m) (i : Fin n) (S : Finset (Fin m)) :
    inst.authorCost i S =
      ((inst.papers i).card - (inst.remainingPapers S i).card : ℝ) / ((inst.papers i).card : ℝ) :=
  by rfl

/-- `c(a_i, S) ≥ 0`. -/
theorem authorCost_nonneg (inst : SubmissionLimitInstance n m) (i : Fin n) (S : Finset (Fin m)) :
    0 ≤ inst.authorCost i S := by
  unfold authorCost
  have hle : ((inst.remainingPapers S i).card : ℝ) ≤ ((inst.papers i).card : ℝ) :=
    Nat.cast_le.2 (inst.card_remainingPapers_le_papers S i)
  exact div_nonneg (sub_nonneg.2 hle) (Nat.cast_nonneg _)

/-- `c(a_i, S) ≤ 1`. -/
theorem authorCost_le_one (inst : SubmissionLimitInstance n m) (i : Fin n) (S : Finset (Fin m)) :
    inst.authorCost i S ≤ 1 := by
  unfold authorCost
  by_cases h0 : (inst.papers i).card = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < ((inst.papers i).card : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    have hrem : (0 : ℝ) ≤ ((inst.remainingPapers S i).card : ℝ) := Nat.cast_nonneg _
    linarith

/-- When author `a_i` has at least one paper (`|P_i| > 0`),
`c(a_i, S) = 1 - |{p_j ∈ S : a_i ∈ A_j}| / |P_i|`. -/
theorem authorCost_eq_one_sub (inst : SubmissionLimitInstance n m) (i : Fin n) (S : Finset (Fin m))
    (hP : (inst.papers i).Nonempty) :
    inst.authorCost i S = 1 - ((inst.remainingPapers S i).card : ℝ) / ((inst.papers i).card : ℝ) :=
  by
  unfold authorCost
  have hne : ((inst.papers i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hP.card_pos.ne'
  rw [sub_div, div_self hne]

/-- Individual fairness metric `ζ_ind(S) = max_{i ∈ [n]} c(a_i, S)` (Definition 5.4,
`def:individual_fair`, `main.tex:483-489`). For `n = 0`, defaults to `0`. -/
noncomputable def individualFairness (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)) :
    ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h fun i ↦ inst.authorCost i S
  else 0

/-- For every author `a_i`, `c(a_i, S) ≤ ζ_ind(S)`. -/
theorem authorCost_le_individualFairness (inst : SubmissionLimitInstance n m) (S : Finset (Fin m))
    (i : Fin n) :
    inst.authorCost i S ≤ inst.individualFairness S := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [individualFairness, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun k ↦ inst.authorCost k S) (Finset.mem_univ i)

/-- Upper-bound characterization of `ζ_ind(S)` when `n > 0`. -/
theorem individualFairness_le_iff (inst : SubmissionLimitInstance n m) (S : Finset (Fin m))
    (hn : 0 < n) {t : ℝ} :
    inst.individualFairness S ≤ t ↔ ∀ i : Fin n, inst.authorCost i S ≤ t := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  simp only [individualFairness, hne, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ,
    forall_const]

/-- `0 ≤ ζ_ind(S)`. -/
theorem individualFairness_nonneg (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)) :
    0 ≤ inst.individualFairness S := by
  unfold individualFairness
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact (inst.authorCost_nonneg i S).trans (Finset.le_sup' (fun k ↦ inst.authorCost k S) hi)
  · exact le_rfl

/-- `ζ_ind(S) ≤ 1`. -/
theorem individualFairness_le_one (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)) :
    inst.individualFairness S ≤ 1 := by
  unfold individualFairness
  split_ifs with h
  · exact Finset.sup'_le h _ fun i _ ↦ inst.authorCost_le_one i S
  · norm_num

/-- Group fairness metric `ζ_group(S) = (1 / n) ∑_{i ∈ [n]} c(a_i, S)` (Definition 5.5,
`def:group_fair`, `main.tex:492-498`). -/
noncomputable def groupFairness (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)) : ℝ :=
  (∑ i : Fin n, inst.authorCost i S) / (n : ℝ)

/-- Explicit sum-average formula for `groupFairness`. -/
theorem groupFairness_eq (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)) :
    inst.groupFairness S = (∑ i : Fin n, inst.authorCost i S) / (n : ℝ) := by
  rfl

/-- `0 ≤ ζ_group(S)`. -/
theorem groupFairness_nonneg (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)) :
    0 ≤ inst.groupFairness S := by
  unfold groupFairness
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ inst.authorCost_nonneg i S) (Nat.cast_nonneg n)

/-- `ζ_group(S) ≤ 1`. -/
theorem groupFairness_le_one (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)) :
    inst.groupFairness S ≤ 1 := by
  unfold groupFairness
  by_cases hn : n = 0
  · simp [hn]
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    rw [div_le_one hpos]
    calc
      ∑ i : Fin n, inst.authorCost i S ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ inst.authorCost_le_one i S
      _ = (n : ℝ) := by simp

/-! ### Sections 5.2 and 5.3: Matrix, Integer-Program, and LP-Relaxation Formulations -/

/-- The author-paper incidence matrix `W ∈ {0, 1}^{n × m}` (Definition 5.8, `def:author_paper_mat`,
`main.tex:525-527`). -/
def authorPaperMatrix (inst : SubmissionLimitInstance n m) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if j ∈ inst.papers i then 1 else 0

/-- Entry formula for `authorPaperMatrix`. -/
@[simp]
theorem authorPaperMatrix_apply (inst : SubmissionLimitInstance n m) (i : Fin n) (j : Fin m) :
    inst.authorPaperMatrix i j = if j ∈ inst.papers i then 1 else 0 := by
  rfl

/-- The diagonal submission-count matrix `D = Diag(|P_1|, ..., |P_n|)` (Definition 5.9,
`def:ind_fair_min_matrix`, `main.tex:540`). -/
def degDiagMatrix (inst : SubmissionLimitInstance n m) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ ((inst.papers i).card : ℝ)

/-- The inverse diagonal matrix `D⁻¹ = Diag(|P_1|⁻¹, ..., |P_n|⁻¹)` (Definition 5.9,
`def:ind_fair_min_matrix`, `main.tex:536`). -/
noncomputable def degDiagInvMatrix (inst : SubmissionLimitInstance n m) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ ((inst.papers i).card : ℝ)⁻¹

/-- When every author submits at least one paper, `D⁻¹ * D = 1`. -/
theorem degDiagInvMatrix_mul_degDiagMatrix (inst : SubmissionLimitInstance n m)
    (hP : ∀ i : Fin n, (inst.papers i).Nonempty) :
    inst.degDiagInvMatrix * inst.degDiagMatrix = 1 := by
  unfold degDiagInvMatrix degDiagMatrix
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hne : ((inst.papers i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hP i).card_pos.ne'
    simp [hne]
  · simp [hij]

/-- When every author submits at least one paper, `D * D⁻¹ = 1`. -/
theorem degDiagMatrix_mul_degDiagInvMatrix (inst : SubmissionLimitInstance n m)
    (hP : ∀ i : Fin n, (inst.papers i).Nonempty) :
    inst.degDiagMatrix * inst.degDiagInvMatrix = 1 := by
  unfold degDiagMatrix degDiagInvMatrix
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hne : ((inst.papers i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hP i).card_pos.ne'
    simp [hne]
  · simp [hij]

/-- Coordinate formula for `D⁻¹ *ᵥ (W *ᵥ r)`. -/
theorem degDiagInvMatrix_mulVec_apply (inst : SubmissionLimitInstance n m) (r : Fin m → ℝ)
    (i : Fin n) :
    (inst.degDiagInvMatrix *ᵥ (inst.authorPaperMatrix *ᵥ r)) i =
      (inst.authorPaperMatrix *ᵥ r) i / ((inst.papers i).card : ℝ) := by
  simp [degDiagInvMatrix, Matrix.mulVec_diagonal, div_eq_inv_mul]

/-- The 0-1 indicator vector `r ∈ {0, 1}^m` associated with a paper subset `S ⊆ P`. -/
def indicatorVec (S : Finset (Fin m)) : Fin m → ℝ :=
  fun j ↦ if j ∈ S then 1 else 0

/-- Entry formula for `indicatorVec`. -/
@[simp]
theorem indicatorVec_apply (S : Finset (Fin m)) (j : Fin m) :
    indicatorVec S j = if j ∈ S then 1 else 0 := by
  rfl

/-- A vector `r : Fin m → ℝ` is binary (`r ∈ {0, 1}^m`). -/
def IsBinaryVec (r : Fin m → ℝ) : Prop :=
  ∀ j : Fin m, r j = 0 ∨ r j = 1

/-- Characterization of `IsBinaryVec`. -/
theorem isBinaryVec_iff (r : Fin m → ℝ) :
    IsBinaryVec r ↔ ∀ j : Fin m, r j = 0 ∨ r j = 1 := by
  rfl

/-- A vector `r : Fin m → ℝ` lies in the unit hypercube `[0, 1]^m`. -/
def IsUnitBoxVec (r : Fin m → ℝ) : Prop :=
  ∀ j : Fin m, 0 ≤ r j ∧ r j ≤ 1

/-- Characterization of `IsUnitBoxVec`. -/
theorem isUnitBoxVec_iff (r : Fin m → ℝ) :
    IsUnitBoxVec r ↔ ∀ j : Fin m, 0 ≤ r j ∧ r j ≤ 1 := by
  rfl

/-- Every binary vector lies in `[0, 1]^m`. -/
theorem IsBinaryVec.isUnitBoxVec {r : Fin m → ℝ} (hr : IsBinaryVec r) : IsUnitBoxVec r := by
  intro j
  rcases hr j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The indicator vector of any finset is binary. -/
theorem indicatorVec_isBinaryVec (S : Finset (Fin m)) : IsBinaryVec (indicatorVec S) := by
  intro j
  by_cases hj : j ∈ S <;> simp [indicatorVec, hj]

/-- Recover the paper subset `{p_j : r_j = 1}` from a vector `r : Fin m → ℝ`. -/
noncomputable def supportOfVec (r : Fin m → ℝ) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ r j = 1) (Classical.decPred _) Finset.univ

/-- Left inverse: `supportOfVec (indicatorVec S) = S`. -/
@[simp]
theorem supportOfVec_indicatorVec (S : Finset (Fin m)) :
    supportOfVec (indicatorVec S) = S := by
  classical
  ext j
  simp [supportOfVec, indicatorVec]

/-- Right inverse on binary vectors: `indicatorVec (supportOfVec r) = r`. -/
theorem indicatorVec_supportOfVec {r : Fin m → ℝ} (hr : IsBinaryVec r) :
    indicatorVec (supportOfVec r) = r := by
  classical
  funext j
  rcases hr j with h0 | h1
  · simp [indicatorVec, supportOfVec, h0]
  · simp [indicatorVec, supportOfVec, h1]

/-- Matrix feasibility constraint `(W r) / x ≤ 1_n` (Definitions 5.9, 5.13, and 5.15). -/
def IsMatrixFeasible (inst : SubmissionLimitInstance n m) (r : Fin m → ℝ) : Prop :=
  ∀ i : Fin n, (inst.authorPaperMatrix *ᵥ r) i / (inst.limit : ℝ) ≤ 1

/-- Equivalently, `(W r)_i ≤ x` for all `i` (since `x > 0`). -/
theorem isMatrixFeasible_iff (inst : SubmissionLimitInstance n m) (r : Fin m → ℝ) :
    inst.IsMatrixFeasible r ↔ ∀ i : Fin n, (inst.authorPaperMatrix *ᵥ r) i ≤ (inst.limit : ℝ) := by
  have hx : (0 : ℝ) < (inst.limit : ℝ) := Nat.cast_pos.2 inst.limit_pos
  refine forall_congr' fun i ↦ div_le_one hx

/-- Individual-fairness matrix objective `‖1_n - D⁻¹ W r‖_∞` (Definition 5.9,
`def:ind_fair_min_matrix`, `main.tex:536`), using Mathlib's `Pi` `ℓ^∞` norm on `Fin n → ℝ`. -/
noncomputable def indMatrixObj (inst : SubmissionLimitInstance n m) (r : Fin m → ℝ) : ℝ :=
  ‖(fun _ : Fin n ↦ (1 : ℝ)) - inst.degDiagInvMatrix *ᵥ (inst.authorPaperMatrix *ᵥ r)‖

/-- Norm formula for `indMatrixObj`. -/
theorem indMatrixObj_eq (inst : SubmissionLimitInstance n m) (r : Fin m → ℝ) :
    inst.indMatrixObj r =
      ‖(fun _ : Fin n ↦ (1 : ℝ)) - inst.degDiagInvMatrix *ᵥ (inst.authorPaperMatrix *ᵥ r)‖ := by
  rfl

/-- Group-fairness matrix objective `1_nᵀ D⁻¹ W r` (Definitions 5.13 and 5.15,
`def:group_fair_min_mat_new`, `def:group_fair_min_mat_relax_new`, `main.tex:574,590`). -/
noncomputable def groupMatrixObj (inst : SubmissionLimitInstance n m) (r : Fin m → ℝ) : ℝ :=
  dotProduct (fun _ : Fin n ↦ (1 : ℝ)) (inst.degDiagInvMatrix *ᵥ (inst.authorPaperMatrix *ᵥ r))

/-- Coordinate expansion of `groupMatrixObj`. -/
theorem groupMatrixObj_eq_sum (inst : SubmissionLimitInstance n m) (r : Fin m → ℝ) :
    inst.groupMatrixObj r =
      ∑ i : Fin n, (inst.authorPaperMatrix *ᵥ r) i / ((inst.papers i).card : ℝ) := by
  simp [groupMatrixObj, dotProduct, degDiagInvMatrix_mulVec_apply]

/-- Optimality predicate for the Individual Fairness-Aware Submission Limit Problem
(Definition 5.7, `def:ind_fair_min`, `main.tex:515-521`). -/
def IsIndFairOptimal (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)) : Prop :=
  inst.IsFeasible S ∧
    ∀ T : Finset (Fin m), inst.IsFeasible T → inst.individualFairness S ≤ inst.individualFairness T

/-- Characterization of `IsIndFairOptimal`. -/
theorem isIndFairOptimal_iff (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)) :
    inst.IsIndFairOptimal S ↔
      inst.IsFeasible S ∧
        ∀ T : Finset (Fin m), inst.IsFeasible T →
          inst.individualFairness S ≤ inst.individualFairness T := by
  rfl

/-- Optimality predicate for the matrix form of Individual Fairness minimization
(Definition 5.9, `def:ind_fair_min_matrix`, `main.tex:533-541`). -/
def IsIndFairMatrixOptimal (inst : SubmissionLimitInstance n m) (r : Fin m → ℝ) : Prop :=
  IsBinaryVec r ∧ inst.IsMatrixFeasible r ∧
    ∀ r' : Fin m → ℝ, IsBinaryVec r' → inst.IsMatrixFeasible r' →
      inst.indMatrixObj r ≤ inst.indMatrixObj r'

/-- Characterization of `IsIndFairMatrixOptimal`. -/
theorem isIndFairMatrixOptimal_iff (inst : SubmissionLimitInstance n m) (r : Fin m → ℝ) :
    inst.IsIndFairMatrixOptimal r ↔
      IsBinaryVec r ∧ inst.IsMatrixFeasible r ∧
        ∀ r' : Fin m → ℝ, IsBinaryVec r' → inst.IsMatrixFeasible r' →
          inst.indMatrixObj r ≤ inst.indMatrixObj r' := by
  rfl

/-- Optimality predicate for the Group Fairness-Aware Submission Limit Problem
(Definition 5.12, `def:group_fair_min`, `main.tex:562-568`). -/
def IsGroupFairOptimal (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)) : Prop :=
  inst.IsFeasible S ∧
    ∀ T : Finset (Fin m), inst.IsFeasible T → inst.groupFairness S ≤ inst.groupFairness T

/-- Characterization of `IsGroupFairOptimal`. -/
theorem isGroupFairOptimal_iff (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)) :
    inst.IsGroupFairOptimal S ↔
      inst.IsFeasible S ∧
        ∀ T : Finset (Fin m), inst.IsFeasible T → inst.groupFairness S ≤ inst.groupFairness T := by
  rfl

/-- Optimality predicate for the matrix integer-programming form of Group Fairness optimization
(Definition 5.13, `def:group_fair_min_mat_new`, `main.tex:571-579`). -/
def IsGroupFairMatrixOptimal (inst : SubmissionLimitInstance n m) (r : Fin m → ℝ) : Prop :=
  IsBinaryVec r ∧ inst.IsMatrixFeasible r ∧
    ∀ r' : Fin m → ℝ, IsBinaryVec r' → inst.IsMatrixFeasible r' →
      inst.groupMatrixObj r' ≤ inst.groupMatrixObj r

/-- Characterization of `IsGroupFairMatrixOptimal`. -/
theorem isGroupFairMatrixOptimal_iff (inst : SubmissionLimitInstance n m) (r : Fin m → ℝ) :
    inst.IsGroupFairMatrixOptimal r ↔
      IsBinaryVec r ∧ inst.IsMatrixFeasible r ∧
        ∀ r' : Fin m → ℝ, IsBinaryVec r' → inst.IsMatrixFeasible r' →
          inst.groupMatrixObj r' ≤ inst.groupMatrixObj r := by
  rfl

/-- Optimality predicate for the relaxed LP form of Group Fairness optimization
(Definition 5.15, `def:group_fair_min_mat_relax_new`, `main.tex:587-595`). -/
def IsGroupFairRelaxedOptimal (inst : SubmissionLimitInstance n m) (r : Fin m → ℝ) : Prop :=
  IsUnitBoxVec r ∧ inst.IsMatrixFeasible r ∧
    ∀ r' : Fin m → ℝ, IsUnitBoxVec r' → inst.IsMatrixFeasible r' →
      inst.groupMatrixObj r' ≤ inst.groupMatrixObj r

/-- Characterization of `IsGroupFairRelaxedOptimal`. -/
theorem isGroupFairRelaxedOptimal_iff (inst : SubmissionLimitInstance n m) (r : Fin m → ℝ) :
    inst.IsGroupFairRelaxedOptimal r ↔
      IsUnitBoxVec r ∧ inst.IsMatrixFeasible r ∧
        ∀ r' : Fin m → ℝ, IsUnitBoxVec r' → inst.IsMatrixFeasible r' →
          inst.groupMatrixObj r' ≤ inst.groupMatrixObj r := by
  rfl

/-! ### Section 5.3 / Section 6: Conventional Order-Based Desk-Reject Algorithm (Algorithm 2) -/

/-- One greedy step of Algorithm 2 (`alg:conventional_desk_reject_algo`, `main.tex:648-679`):
accept paper `j` into `S` if every coauthor `i ∈ A_j` currently has fewer than `limit` registered
papers in `S`. -/
def conventionalStep (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)) (j : Fin m) :
    Finset (Fin m) :=
  if ∀ i ∈ inst.paperAuthors j, (inst.remainingPapers S i).card < inst.limit then
    insert j S
  else S

/-- Algorithm 2 (`alg:conventional_desk_reject_algo`, `main.tex:648-679`): process papers
`p_0, p_1, ..., p_{m-1}` in submission order, retaining a paper iff none of its authors has yet
reached the submission limit `x`. -/
def conventionalDeskReject (inst : SubmissionLimitInstance n m) : Finset (Fin m) :=
  (List.finRange m).foldl inst.conventionalStep ∅

/-- Fold formula for `conventionalDeskReject`. -/
theorem conventionalDeskReject_eq (inst : SubmissionLimitInstance n m) :
    inst.conventionalDeskReject = (List.finRange m).foldl inst.conventionalStep ∅ := by
  rfl

/-- Step formula for `conventionalStep`. -/
theorem conventionalStep_eq (inst : SubmissionLimitInstance n m) (S : Finset (Fin m)) (j : Fin m) :
    inst.conventionalStep S j =
      if ∀ i ∈ inst.paperAuthors j, (inst.remainingPapers S i).card < inst.limit then
        insert j S
      else S := by
  rfl

/-- Membership in `supportOfVec r` characterizes coordinates equal to `1`. -/
theorem mem_supportOfVec_iff (r : Fin m → ℝ) (j : Fin m) :
    j ∈ supportOfVec r ↔ r j = 1 := by
  classical
  simp [supportOfVec]

private theorem conventionalStep_isFeasible (inst : SubmissionLimitInstance n m)
    {S : Finset (Fin m)} (hS : inst.IsFeasible S) (j : Fin m) :
    inst.IsFeasible (inst.conventionalStep S j) := by
  unfold conventionalStep
  split_ifs with hlt
  · intro i
    by_cases hij : i ∈ inst.paperAuthors j
    · have hsub : inst.remainingPapers (insert j S) i ⊆ insert j (inst.remainingPapers S i) := by
        intro k hk
        simp only [mem_remainingPapers_iff, Finset.mem_insert] at hk ⊢
        rcases hk.1 with rfl | hkS
        · exact Or.inl rfl
        · exact Or.inr ⟨hkS, hk.2⟩
      calc
        (inst.remainingPapers (insert j S) i).card
            ≤ (insert j (inst.remainingPapers S i)).card := Finset.card_le_card hsub
        _ ≤ (inst.remainingPapers S i).card + 1 := Finset.card_insert_le _ _
        _ ≤ inst.limit := hlt i hij
    · have heq : inst.remainingPapers (insert j S) i = inst.remainingPapers S i := by
        ext k
        simp only [mem_remainingPapers_iff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hkS, hki⟩
          · exact absurd ((inst.mem_paperAuthors_iff i k).2 hki) hij
          · exact ⟨hkS, hki⟩
        · rintro ⟨hkS, hki⟩
          exact ⟨Or.inr hkS, hki⟩
      rw [heq]
      exact hS i
  · exact hS

/-- Algorithm 2 (`alg:conventional_desk_reject_algo`) always produces a feasible paper subset. -/
theorem conventionalDeskReject_isFeasible (inst : SubmissionLimitInstance n m) :
    inst.IsFeasible inst.conventionalDeskReject := by
  unfold conventionalDeskReject
  suffices ∀ (l : List (Fin m)) (S : Finset (Fin m)),
      inst.IsFeasible S → inst.IsFeasible (l.foldl inst.conventionalStep S) from
    this (List.finRange m) ∅ inst.isFeasible_empty
  intro l
  induction l with
  | nil => intro S hS; exact hS
  | cons j js ih =>
    intro S hS
    exact ih _ (inst.conventionalStep_isFeasible hS j)

end SubmissionLimitInstance

end Papers.arxiv_2502_00690

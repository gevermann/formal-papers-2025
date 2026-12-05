

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, Lihong Yang, "A Self-Conjugate
   Partition Analog of $(t,t+1)$-Core Partitions with Distinct Parts", arXiv:2503.00896,
   https://arxiv.org/abs/2503.00896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.SelfConjugate

import Papers.arxiv_2503_00896.Amdeberhan

/-!
# Characterization, Staircase Degeneracy, and Main-Diagonal Hook Model of $\mathcal{DS}(t)$

Lean 4 formalization of the foundational structural theory, staircase degeneracy remark,
main-diagonal hook characterization, and exact enumeration sets for the self-conjugate
$(t, t + 1)$-core partition analog $\mathcal{DS}(t)$ introduced by Huan Xiong and Lihong Yang,
*A Self-Conjugate Partition Analog of $(t, t + 1)$-Core Partitions with Distinct Parts*
(`main.tex`).

## Main declarations

- **Hook ambient sets $\mathrm{Q}_t$, $\mathrm{Q}_t^l$, $\mathrm{Q}_t^r$ (`YoungDiagram`)**:
  `YoungDiagram.qSet`, `YoungDiagram.mem_qSet_iff`, `YoungDiagram.mem_qSet_iff_le`,
  `YoungDiagram.qLeft`, `YoungDiagram.qRight`, `YoungDiagram.qSet_eq_qLeft_union_qRight`,
  `YoungDiagram.disjoint_qLeft_qRight`, `YoungDiagram.card_qLeft_even`,
  `YoungDiagram.card_qLeft_odd`, `YoungDiagram.qSet_twelve_eq`, `YoungDiagram.qLeft_twelve_eq`,
  `YoungDiagram.qRight_twelve_eq`.
- **Canonical $\mathcal{DS}(t)$ predicate, Ford--Mai--Sze congruence form, and staircase
  degeneracy**:
  `YoungDiagram.IsDS`, `Nat.Partition.IsDS`, `Nat.Partition.isDS_iff_ofPartition`,
  `Nat.Partition.IsSelfConjugate.isCore_iff_mainDiagHooks_modEq`,
  `Nat.Partition.IsSelfConjugate.isPairCore_iff_mainDiagHooks_modEq`,
  `Nat.Partition.sum_parts_eq_sum_mainDiagHooks`,
  `YoungDiagram.isSelfConjugate_and_isStrictPartition_iff_exists_staircase`,
  `YoungDiagram.isPairCore_succ_staircase_iff`,
  `YoungDiagram.isSelfConjugate_isPairCore_succ_isStrictPartition_iff`,
  `Nat.Partition.isSelfConjugate_isPairCore_succ_distincts_iff`.
- **Main-diagonal upper bound and characterization (`YoungDiagram`, `Nat.Partition`)**:
  `YoungDiagram.IsDS.le_two_mul_sub_one`, `Nat.Partition.IsDS.le_two_mul_sub_one`,
  `YoungDiagram.isDS_iff_mainDiagHooks`, `Nat.Partition.isDS_iff_mainDiagHooks`,
  `YoungDiagram.IsDSHookSet`, `YoungDiagram.isDS_ofMainDiagHooks_iff`.
- **Finite enumeration sets, statistics $f(t), g(t), h(t), m(t)$, initial values, and witnesses**:
  `YoungDiagram.dsHookSets`, `YoungDiagram.dsSet`, `Nat.Partition.dsPartitionSet`,
  `Nat.Partition.dsCount`, `Nat.Partition.dsHookCountSum`, `Nat.Partition.dsSizeSum`,
  `Nat.Partition.dsLargestSize`, initial evaluations at $t = 0, 1, 2$, exact sets and counts for
  $1 \le t \le 7$, and concrete witnesses for $(6, 4, 2, 2, 1, 1)$ and $(5, 3, 2, 1, 1)$.

## Source correspondence

- `main.tex`:
  - `Fig. \ref{fig:YD}` (lines 120–133, 168): `Nat.Partition.exists_isDS_six_four_two_two_one_one`.
  - Staircase remark (line 164): `isSelfConjugate_and_isStrictPartition_iff_exists_staircase`,
    `isPairCore_succ_staircase_iff`, `isSelfConjugate_isPairCore_succ_isStrictPartition_iff`,
    `Nat.Partition.isSelfConjugate_isPairCore_succ_distincts_iff`.
  - Definition of $\mathcal{DS}(t)$ (lines 165–168): `YoungDiagram.IsDS`, `Nat.Partition.IsDS`.
  - `Table \ref{table:set}` (lines 173–204): `dsHookSets_one`..`dsHookSets_seven` (`YoungDiagram`)
    and `dsCount_one`..`dsCount_seven` (`Nat.Partition`).
  - $(5, 3, 2, 1, 1)$ example (lines 268–271): `Nat.Partition.exists_isDS_five_three_two_one_one`.
  - `Theorem \ref{pro}` (lines 369–375): `IsSelfConjugate.isCore_iff_mainDiagHooks`
    (`SelfConjugate`), `IsSelfConjugate.isCore_iff_mainDiagHooks_modEq`,
    `IsSelfConjugate.isPairCore_iff_mainDiagHooks_modEq`.
  - `Lemma \ref{sclar}` (lines 379–381): `sum_mainDiagHooks_eq` (`SelfConjugate`),
    `Nat.Partition.sum_parts_eq_sum_mainDiagHooks`.
  - `Lemma \ref{lem1}` (lines 386–388): `YoungDiagram.IsDS.le_two_mul_sub_one`,
    `Nat.Partition.IsDS.le_two_mul_sub_one`.
  - $\mathrm{Q}_t$ & `Theorem \ref{ds}` (lines 395–406): `qSet`, `qSet_twelve_eq`,
    `isDS_iff_mainDiagHooks` (`YoungDiagram`/`Nat.Partition`), `IsDSHookSet`,
    `isDS_ofMainDiagHooks_iff`.
  - Statistics `\eqref{refdf}` (lines 211–239, 418–426): `dsPartitionSet`, `dsCount`,
    `dsHookCountSum`, `dsSizeSum`, `dsLargestSize`, and initial values at $t = 0, 1, 2$.
  - $\mathrm{Q}_t^l$, $\mathrm{Q}_t^r$, `Fig. \ref{fig:qlr}` (lines 644–691): `qLeft`, `qRight`,
    `qSet_eq_qLeft_union_qRight`, `disjoint_qLeft_qRight`, `card_qLeft_even`, `card_qLeft_odd`,
    `qLeft_twelve_eq`, `qRight_twelve_eq`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2503_00896

namespace YoungDiagram
open _root_.YoungDiagram

/-! ### Ambient Odd-Hook Sets $\mathrm{Q}_t$, $\mathrm{Q}_t^l$, and $\mathrm{Q}_t^r$ -/

/-- The finite set $\mathrm{Q}_t = \{1, 3, \dots, 2t - 1\} \setminus \{t, t + 1\}$ of admissible
odd main diagonal hook lengths for $\mathcal{DS}(t)$. -/
def qSet (t : ℕ) : Finset ℕ :=
  (Finset.range (2 * t)).filter fun h ↦ Odd h ∧ h ≠ t ∧ h ≠ t + 1

/-- Definitional formula for `YoungDiagram.qSet`. -/
theorem qSet_def (t : ℕ) :
    qSet t = (Finset.range (2 * t)).filter fun h ↦ Odd h ∧ h ≠ t ∧ h ≠ t + 1 := rfl

/-- Membership characterization for `YoungDiagram.qSet`. -/
@[simp, grind =]
theorem mem_qSet_iff {t h : ℕ} : h ∈ qSet t ↔ h < 2 * t ∧ Odd h ∧ h ≠ t ∧ h ≠ t + 1 := by
  simp [qSet_def]

/-- Closed-interval membership characterization for `YoungDiagram.qSet` when `1 ≤ t`. -/
theorem mem_qSet_iff_le {t h : ℕ} (ht : 1 ≤ t) :
    h ∈ qSet t ↔ 1 ≤ h ∧ h ≤ 2 * t - 1 ∧ Odd h ∧ h ≠ t ∧ h ≠ t + 1 := by
  rw [mem_qSet_iff]
  exact ⟨fun ⟨hlt, hodd, h1, h2⟩ ↦
      ⟨Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hodd, by omega, hodd, h1, h2⟩,
    fun ⟨_, hle, hodd, h1, h2⟩ ↦ ⟨by omega, hodd, h1, h2⟩⟩

/-- Every element of `YoungDiagram.qSet t` is strictly positive. -/
theorem pos_of_mem_qSet {t h : ℕ} (hh : h ∈ qSet t) : 0 < h := by
  obtain ⟨_, ⟨k, rfl⟩, _⟩ := mem_qSet_iff.mp hh; omega

/-- Every element of `YoungDiagram.qSet t` is odd. -/
theorem odd_of_mem_qSet {t h : ℕ} (hh : h ∈ qSet t) : Odd h := (mem_qSet_iff.mp hh).2.1

/-- Every element of `YoungDiagram.qSet t` is strictly less than `2 * t`. -/
theorem lt_two_mul_of_mem_qSet {t h : ℕ} (hh : h ∈ qSet t) : h < 2 * t := (mem_qSet_iff.mp hh).1

/-- Exact evaluation `YoungDiagram.qSet 0 = ∅`. -/
@[simp] theorem qSet_zero : qSet 0 = ∅ := by ext h; simp

/-- Exact evaluation `YoungDiagram.qSet 1 = ∅`. -/
@[simp] theorem qSet_one : qSet 1 = ∅ := by
  ext h; simp only [mem_qSet_iff, mul_one, Finset.notMem_empty, iff_false, not_and]
  rintro hlt ⟨k, rfl⟩ _; omega

/-- Exact evaluation `YoungDiagram.qSet 2 = {1}`. -/
@[simp] theorem qSet_two : qSet 2 = {1} := by rw [qSet_def]; decide

/-- Exact evaluation `qSet 12 = {1, 3, 5, 7, 9, 11, 15, 17, 19, 21, 23}`. -/
theorem qSet_twelve_eq : qSet 12 = {1, 3, 5, 7, 9, 11, 15, 17, 19, 21, 23} := by
  rw [qSet_def]; decide

/-- The upper half $\mathrm{Q}_t^l = \mathrm{Q}_t \cap [t + 2, 2t - 1]$. -/
def qLeft (t : ℕ) : Finset ℕ := (qSet t).filter fun h ↦ t + 2 ≤ h

/-- Definitional formula for `YoungDiagram.qLeft`. -/
theorem qLeft_def (t : ℕ) : qLeft t = (qSet t).filter fun h ↦ t + 2 ≤ h := rfl

/-- Membership characterization for `YoungDiagram.qLeft` in terms of `qSet`. -/
theorem mem_qLeft_iff_mem_qSet {t h : ℕ} : h ∈ qLeft t ↔ h ∈ qSet t ∧ t + 2 ≤ h := by
  simp [qLeft_def]

/-- Simplified membership characterization for `YoungDiagram.qLeft`. -/
@[simp, grind =]
theorem mem_qLeft_iff {t h : ℕ} : h ∈ qLeft t ↔ t + 2 ≤ h ∧ h < 2 * t ∧ Odd h := by
  rw [mem_qLeft_iff_mem_qSet, mem_qSet_iff]
  exact ⟨fun ⟨⟨hlt, hodd, _⟩, hge⟩ ↦ ⟨hge, hlt, hodd⟩,
    fun ⟨hge, hlt, hodd⟩ ↦ ⟨⟨hlt, hodd, by omega, by omega⟩, hge⟩⟩

/-- The lower half $\mathrm{Q}_t^r = \mathrm{Q}_t \cap [1, t - 1]$. -/
def qRight (t : ℕ) : Finset ℕ := (qSet t).filter fun h ↦ h ≤ t - 1

/-- Definitional formula for `YoungDiagram.qRight`. -/
theorem qRight_def (t : ℕ) : qRight t = (qSet t).filter fun h ↦ h ≤ t - 1 := rfl

/-- Membership characterization for `YoungDiagram.qRight` in terms of `qSet`. -/
theorem mem_qRight_iff_mem_qSet {t h : ℕ} : h ∈ qRight t ↔ h ∈ qSet t ∧ h ≤ t - 1 := by
  simp [qRight_def]

/-- Simplified membership characterization for `YoungDiagram.qRight`. -/
@[simp, grind =]
theorem mem_qRight_iff {t h : ℕ} : h ∈ qRight t ↔ h ≤ t - 1 ∧ Odd h := by
  rw [mem_qRight_iff_mem_qSet, mem_qSet_iff]
  constructor
  · rintro ⟨⟨_, hodd, _⟩, hle⟩; exact ⟨hle, hodd⟩
  · rintro ⟨hle, ⟨k, rfl⟩⟩; exact ⟨⟨by omega, ⟨k, rfl⟩, by omega, by omega⟩, hle⟩

/-- `qLeft t` is a subset of `qSet t`. -/
theorem qLeft_subset_qSet (t : ℕ) : qLeft t ⊆ qSet t := Finset.filter_subset _ _

/-- `qRight t` is a subset of `qSet t`. -/
theorem qRight_subset_qSet (t : ℕ) : qRight t ⊆ qSet t := Finset.filter_subset _ _

/-- Decomposition $\mathrm{Q}_t = \mathrm{Q}_t^l \cup \mathrm{Q}_t^r$ for all `t : ℕ`. -/
theorem qSet_eq_qLeft_union_qRight (t : ℕ) : qSet t = qLeft t ∪ qRight t := by
  ext h; simp only [Finset.mem_union, mem_qSet_iff, mem_qLeft_iff, mem_qRight_iff]
  constructor
  · rintro ⟨hlt, ⟨k, rfl⟩, _⟩
    rcases le_or_gt (t + 2) (2 * k + 1) with hge | hlt'
    · exact Or.inl ⟨hge, hlt, ⟨k, rfl⟩⟩
    · exact Or.inr ⟨by omega, ⟨k, rfl⟩⟩
  · rintro (⟨hge, hlt, hodd⟩ | ⟨hle, ⟨k, rfl⟩⟩)
    · exact ⟨hlt, hodd, by omega, by omega⟩
    · exact ⟨by omega, ⟨k, rfl⟩, by omega, by omega⟩

/-- The upper and lower halves `qLeft t` and `qRight t` are disjoint. -/
theorem disjoint_qLeft_qRight (t : ℕ) : Disjoint (qLeft t) (qRight t) := by
  refine Finset.disjoint_left.mpr fun h h1 h2 ↦ ?_
  rw [mem_qLeft_iff] at h1; rw [mem_qRight_iff] at h2; omega

private theorem qLeft_eq_image_Ico (t : ℕ) :
    qLeft t = (Finset.Ico (t / 2 + 1) t).image (fun j ↦ 2 * j + 1) := by
  ext h; simp only [mem_qLeft_iff, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨_, _, ⟨k, rfl⟩⟩; exact ⟨k, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨j, ⟨_, _⟩, rfl⟩; exact ⟨by omega, by omega, ⟨j, rfl⟩⟩

private theorem card_qLeft_eq (t : ℕ) : (qLeft t).card = t - (t / 2 + 1) := by
  rw [qLeft_eq_image_Ico, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Nat.card_Ico]

/-- When `t` is even, `(qLeft t).card = t / 2 - 1`. -/
theorem card_qLeft_even {t : ℕ} (ht : Even t) : (qLeft t).card = t / 2 - 1 := by
  rw [card_qLeft_eq]; obtain ⟨k, rfl⟩ := ht; omega

/-- When `t` is odd, `(qLeft t).card = (t - 1) / 2`. -/
theorem card_qLeft_odd {t : ℕ} (ht : Odd t) : (qLeft t).card = (t - 1) / 2 := by
  rw [card_qLeft_eq]; obtain ⟨k, rfl⟩ := ht; omega

/-- Exact evaluation `qLeft 12 = {15, 17, 19, 21, 23}`. -/
theorem qLeft_twelve_eq : qLeft 12 = {15, 17, 19, 21, 23} := by
  rw [qLeft_def, qSet_twelve_eq]; decide
/-- Exact evaluation `qRight 12 = {1, 3, 5, 7, 9, 11}`. -/
theorem qRight_twelve_eq : qRight 12 = {1, 3, 5, 7, 9, 11} := by
  rw [qRight_def, qSet_twelve_eq]; decide

/-! ### The Canonical Predicate $\mathcal{DS}(t)$ on Young Diagrams and Partitions -/

/-- A Young diagram `μ` belongs to $\mathcal{DS}(t)$ (`YoungDiagram.IsDS t μ`) if it is
self-conjugate, a $(t, t + 1)$-core, and has distinct first $s(\mu)$ parts. -/
def IsDS (t : ℕ) (μ : YoungDiagram) : Prop :=
  μ.IsSelfConjugate ∧ μ.IsPairCore t (t + 1) ∧ μ.HasDistinctDurfeeParts

/-- Definitional characterization of `YoungDiagram.IsDS`. -/
theorem isDS_def (t : ℕ) (μ : YoungDiagram) :
    IsDS t μ ↔ μ.IsSelfConjugate ∧ μ.IsPairCore t (t + 1) ∧ μ.HasDistinctDurfeeParts := Iff.rfl

/-- Characterization of `YoungDiagram.IsDS`. -/
@[simp, grind =] theorem isDS_iff {t : ℕ} {μ : YoungDiagram} :
    IsDS t μ ↔ μ.IsSelfConjugate ∧ μ.IsPairCore t (t + 1) ∧ μ.HasDistinctDurfeeParts := Iff.rfl

/-- Constructive decidability of `YoungDiagram.IsDS`. -/
instance instDecidableIsDS (t : ℕ) (μ : YoungDiagram) : Decidable (IsDS t μ) :=
  decidable_of_iff (μ.IsSelfConjugate ∧ μ.IsPairCore t (t + 1) ∧ μ.HasDistinctDurfeeParts)
    isDS_iff.symm

/-- The empty Young diagram belongs to $\mathcal{DS}(t)$ for every `t : ℕ`. -/
theorem isDS_bot (t : ℕ) : IsDS t (⊥ : YoungDiagram) := by
  refine ⟨isSelfConjugate_bot, ⟨isCore_bot t, isCore_bot (t + 1)⟩, ?_⟩
  rw [hasDistinctDurfeeParts_iff]
  intro i hi; simp only [durfee_bot, Set.mem_Iio] at hi; omega

end YoungDiagram

namespace Nat.Partition
open _root_.Nat.Partition

/-- An integer partition `p : n.Partition` belongs to $\mathcal{DS}(t)$ (`Nat.Partition.IsDS t p`)
if it is self-conjugate, a $(t, t + 1)$-core, and its first $s(p)$ parts are distinct. -/
def IsDS {n : ℕ} (t : ℕ) (p : n.Partition) : Prop :=
  p.IsSelfConjugate ∧ p.IsPairCore t (t + 1) ∧ (YoungDiagram.ofPartition p).HasDistinctDurfeeParts

/-- Definitional characterization of `Nat.Partition.IsDS`. -/
theorem isDS_def {n : ℕ} (t : ℕ) (p : n.Partition) :
    IsDS t p ↔
      p.IsSelfConjugate ∧ p.IsPairCore t (t + 1) ∧
        (YoungDiagram.ofPartition p).HasDistinctDurfeeParts := Iff.rfl

/-- Characterization of `Nat.Partition.IsDS`. -/
@[simp, grind =] theorem isDS_iff {n t : ℕ} {p : n.Partition} :
    IsDS t p ↔
      p.IsSelfConjugate ∧ p.IsPairCore t (t + 1) ∧
        (YoungDiagram.ofPartition p).HasDistinctDurfeeParts := Iff.rfl

/-- Constructive decidability of `Nat.Partition.IsDS`. -/
instance instDecidableIsDS {n : ℕ} (t : ℕ) (p : n.Partition) : Decidable (IsDS t p) :=
  decidable_of_iff
    (p.IsSelfConjugate ∧ p.IsPairCore t (t + 1) ∧
      (YoungDiagram.ofPartition p).HasDistinctDurfeeParts) isDS_iff.symm

/-- Bridge relating `Nat.Partition.IsDS` to `YoungDiagram.IsDS`. -/
theorem isDS_iff_ofPartition {n t : ℕ} {p : n.Partition} :
    IsDS t p ↔ YoungDiagram.IsDS t (YoungDiagram.ofPartition p) := by
  rw [isDS_iff, YoungDiagram.isDS_iff, isSelfConjugate_iff_ofPartition, isPairCore_iff]

/-- Congruence form of the Ford--Mai--Sze characterization of self-conjugate $t$-core partitions:
`p.IsCore t` holds iff `h > 2 * t → h - 2 * t ∈ MD(p)` and `h₁ + h₂ ≢ 0 [MOD 2 * t]` for all
main diagonal hooks. -/
theorem IsSelfConjugate.isCore_iff_mainDiagHooks_modEq {n : ℕ} {p : n.Partition}
    (hp : p.IsSelfConjugate) (t : ℕ) :
    p.IsCore t ↔
      (∀ h ∈ (YoungDiagram.ofPartition p).mainDiagHooks,
        2 * t < h → h - 2 * t ∈ (YoungDiagram.ofPartition p).mainDiagHooks) ∧
      (∀ h₁ ∈ (YoungDiagram.ofPartition p).mainDiagHooks,
        ∀ h₂ ∈ (YoungDiagram.ofPartition p).mainDiagHooks, ¬ ((h₁ + h₂) ≡ 0 [MOD 2 * t])) := by
  rw [hp.isCore_iff_mainDiagHooks t]; simp_rw [Nat.modEq_zero_iff_dvd]

/-- Congruence form of the Ford--Mai--Sze characterization of self-conjugate $(s, t)$-core
partitions. -/
theorem IsSelfConjugate.isPairCore_iff_mainDiagHooks_modEq {n : ℕ} {p : n.Partition}
    (hp : p.IsSelfConjugate) (s t : ℕ) :
    p.IsPairCore s t ↔
      ((∀ h ∈ (YoungDiagram.ofPartition p).mainDiagHooks,
          2 * s < h → h - 2 * s ∈ (YoungDiagram.ofPartition p).mainDiagHooks) ∧
       (∀ h₁ ∈ (YoungDiagram.ofPartition p).mainDiagHooks,
          ∀ h₂ ∈ (YoungDiagram.ofPartition p).mainDiagHooks, ¬ ((h₁ + h₂) ≡ 0 [MOD 2 * s]))) ∧
      ((∀ h ∈ (YoungDiagram.ofPartition p).mainDiagHooks,
          2 * t < h → h - 2 * t ∈ (YoungDiagram.ofPartition p).mainDiagHooks) ∧
       (∀ h₁ ∈ (YoungDiagram.ofPartition p).mainDiagHooks,
          ∀ h₂ ∈ (YoungDiagram.ofPartition p).mainDiagHooks, ¬ ((h₁ + h₂) ≡ 0 [MOD 2 * t]))) := by
  rw [isPairCore_iff, YoungDiagram.isPairCore_iff, ← isCore_iff, ← isCore_iff,
    IsSelfConjugate.isCore_iff_mainDiagHooks_modEq hp s,
    IsSelfConjugate.isCore_iff_mainDiagHooks_modEq hp t]

/-- The sum of the parts of a partition equals the sum of its main diagonal hook lengths. -/
theorem sum_parts_eq_sum_mainDiagHooks {n : ℕ} (p : n.Partition) :
    p.parts.sum = ∑ h ∈ (YoungDiagram.ofPartition p).mainDiagHooks, h := by
  rw [p.parts_sum, sum_mainDiagHooks_eq]

end Nat.Partition

/-! ### Staircase Degeneracy of Self-Conjugate $(t, t+1)$-Core Partitions with Distinct Parts -/

namespace YoungDiagram
open _root_.YoungDiagram

private theorem rowLen_staircase (n i : ℕ) :
    (staircase n).rowLen i = if i < n then n - i else 0 := by
  rw [staircase_def, rowLen_shiftedStaircase, zero_add]

private theorem mem_staircase_iff {n : ℕ} {c : ℕ × ℕ} :
    c ∈ staircase n ↔ c.1 + c.2 < n := by
  rw [mem_iff_lt_rowLen, rowLen_staircase]; split_ifs <;> omega

private theorem hookLength_staircase {n : ℕ} {c : ℕ × ℕ} (hc : c ∈ staircase n) :
    (staircase n).hookLength c = 2 * (n - 1 - (c.1 + c.2)) + 1 := by
  rcases c with ⟨i, j⟩; rw [mem_staircase_iff] at hc
  have hrow : (staircase n).rowLen i = n - i := by
    rw [rowLen_staircase, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
  have hcol : (staircase n).colLen j = n - j := by
    rw [(isSelfConjugate_staircase n).colLen_eq_rowLen, rowLen_staircase,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
  rw [hookLength_def, armLength_def, legLength_def]; dsimp only; omega

/-- Every staircase diagram `YoungDiagram.staircase n` is a strict partition. -/
theorem isStrictPartition_staircase (n : ℕ) : (staircase n).IsStrictPartition := by
  rw [isStrictPartition_iff_rowLen_succ_lt]; intro i hi
  simp_rw [rowLen_staircase] at hi ⊢; split_ifs at hi ⊢ <;> omega

/-- A Young diagram is both self-conjugate and a strict partition if and only if it is a staircase
`YoungDiagram.staircase n`. -/
theorem isSelfConjugate_and_isStrictPartition_iff_exists_staircase {μ : YoungDiagram} :
    (μ.IsSelfConjugate ∧ μ.IsStrictPartition) ↔ ∃ n : ℕ, μ = staircase n := by
  constructor
  · rintro ⟨hμ, hstr⟩
    refine ⟨μ.colLen 0, rowLen_injective (funext fun i ↦ ?_)⟩
    rw [rowLen_staircase]
    split_ifs with hi
    · have hrow0 : μ.rowLen 0 = μ.colLen 0 := (hμ.colLen_eq_rowLen 0).symm
      have hi_pos : 0 < μ.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hi)
      have hlast_pos : 0 < μ.rowLen (μ.colLen 0 - 1) :=
        mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.sub_lt (by omega) Nat.one_pos))
      have h1 := hstr.add_rowLen_le_of_le (Nat.zero_le i) hi_pos
      have h2 := hstr.add_rowLen_le_of_le (Nat.le_sub_one_of_lt hi) hlast_pos
      omega
    · exact rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp hi)
  · rintro ⟨n, rfl⟩; exact ⟨isSelfConjugate_staircase n, isStrictPartition_staircase n⟩

/-- For `1 ≤ t`, the staircase diagram `YoungDiagram.staircase n` is a $(t, t + 1)$-core if and
only if `2 * n ≤ t`. -/
theorem isPairCore_succ_staircase_iff {n t : ℕ} (ht : 1 ≤ t) :
    (staircase n).IsPairCore t (t + 1) ↔ 2 * n ≤ t := by
  rw [isPairCore_iff, isCore_iff, isCore_iff]
  constructor
  · rintro ⟨ht_core, ht1_core⟩
    by_contra! hlt
    have hk_hit : ∀ k < n, ¬ ∀ c ∈ staircase n, ¬ ((2 * k + 1) ∣ (staircase n).hookLength c) := by
      intro k hk hno
      let c : ℕ × ℕ := (0, n - 1 - k)
      have hc : c ∈ staircase n := mem_staircase_iff.mpr (by dsimp [c]; omega)
      have hlen : (staircase n).hookLength c = 2 * k + 1 := by
        rw [hookLength_staircase hc]; dsimp [c]; omega
      exact hno c hc (by rw [hlen])
    rcases Nat.even_or_odd t with ⟨k, htk⟩ | ⟨k, rfl⟩
    · exact hk_hit k (by omega)
        (fun c hc hdvd ↦ ht1_core c hc ((show t + 1 = 2 * k + 1 by omega) ▸ hdvd))
    · exact hk_hit k (by omega) ht_core
  · intro hle
    have hndvd : ∀ d, 2 * n ≤ d → ∀ c ∈ staircase n, ¬ (d ∣ (staircase n).hookLength c) := by
      intro d hd c hc hdvd
      have hpos := (staircase n).hookLength_pos c
      have hlen := hookLength_staircase hc
      have hle_dvd := Nat.le_of_dvd hpos hdvd
      have hmem := mem_staircase_iff.mp hc
      omega
    exact ⟨hndvd t hle, hndvd (t + 1) (by omega)⟩

/-- For `1 ≤ t`, a Young diagram is a self-conjugate $(t, t + 1)$-core strict partition if and
only if it equals `YoungDiagram.staircase n` for some `n` with `2 * n ≤ t`. -/
theorem isSelfConjugate_isPairCore_succ_isStrictPartition_iff {t : ℕ} (ht : 1 ≤ t)
    {μ : YoungDiagram} :
    (μ.IsSelfConjugate ∧ μ.IsPairCore t (t + 1) ∧ μ.IsStrictPartition) ↔
      ∃ n : ℕ, 2 * n ≤ t ∧ μ = staircase n := by
  constructor
  · rintro ⟨hμ, hcore, hstr⟩
    obtain ⟨n, rfl⟩ := isSelfConjugate_and_isStrictPartition_iff_exists_staircase.mp ⟨hμ, hstr⟩
    exact ⟨n, (isPairCore_succ_staircase_iff ht).mp hcore, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨isSelfConjugate_staircase n, (isPairCore_succ_staircase_iff ht).mpr hn,
      isStrictPartition_staircase n⟩

/-- A Young diagram is a strict partition if and only if every row multiplicity is at most `1`. -/
theorem isStrictPartition_iff_forall_rowMult_le_one {μ : YoungDiagram} :
    μ.IsStrictPartition ↔ ∀ k : ℕ, μ.rowMult k ≤ 1 := by
  rw [isStrictPartition_iff_strictAntiOn]
  constructor
  · intro h k; rw [rowMult_def, Finset.card_le_one]; intro i hi j hj
    rw [Finset.mem_filter, Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim ((h hi.1 hj.1 hlt).ne (hj.2.trans hi.2.symm))
    · rfl
    · exact False.elim ((h hj.1 hi.1 hgt).ne (hi.2.trans hj.2.symm))
  · intro hmult i hi j hj hij
    refine lt_of_le_of_ne (μ.rowLen_anti i j hij.le) fun heq ↦ hij.ne ?_
    have hm := hmult (μ.rowLen i); rw [rowMult_def, Finset.card_le_one] at hm
    exact hm i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, rfl⟩)
      j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, heq⟩)

end YoungDiagram

namespace Nat.Partition
open _root_.Nat.Partition

/-- For `1 ≤ t`, a partition `p : m.Partition` is a self-conjugate $(t, t + 1)$-core with distinct
parts if and only if its Young diagram equals `YoungDiagram.staircase n` for some `n` with
`2 * n ≤ t`. -/
theorem isSelfConjugate_isPairCore_succ_distincts_iff {m t : ℕ} (ht : 1 ≤ t) {p : m.Partition} :
    (p.IsSelfConjugate ∧ p.IsPairCore t (t + 1) ∧ p ∈ Nat.Partition.distincts m) ↔
      ∃ n : ℕ, 2 * n ≤ t ∧ YoungDiagram.ofPartition p = YoungDiagram.staircase n := by
  rw [isSelfConjugate_iff_ofPartition, isPairCore_iff, mem_distincts_iff_isStrictPartition]
  exact YoungDiagram.isSelfConjugate_isPairCore_succ_isStrictPartition_iff ht

end Nat.Partition

/-! ### Main-Diagonal Upper Bound and Characterization of $\mathcal{DS}(t)$ -/

namespace YoungDiagram
open _root_.YoungDiagram

/-- **Main-diagonal upper bound**: for `1 ≤ t` and `IsDS t μ`, every main diagonal hook length
`h ∈ μ.mainDiagHooks` satisfies `h ≤ 2 * t - 1`. -/
theorem IsDS.le_two_mul_sub_one {t : ℕ} (ht : 1 ≤ t) {μ : YoungDiagram} (hμ : IsDS t μ)
    {h : ℕ} (hh : h ∈ μ.mainDiagHooks) : h ≤ 2 * t - 1 := by
  by_contra! hgt
  obtain ⟨k, rfl⟩ := hμ.1.odd_of_mem_mainDiagHooks hh
  have hpair := (hμ.1.isPairCore_iff_mainDiagHooks t (t + 1)).mp hμ.2.1
  rcases eq_or_lt_of_le (show 2 * t + 1 ≤ 2 * k + 1 by omega) with heq | hgt3
  · have h1 : 1 ∈ μ.mainDiagHooks :=
      (show 2 * k + 1 - 2 * t = 1 by omega) ▸ hpair.1.1 (2 * k + 1) hh (by omega)
    exact hpair.2.2 1 h1 (2 * k + 1) hh ⟨1, by omega⟩
  · have hstep1 := hpair.1.1 _ hh (by omega)
    have hstep2 := hpair.2.1 _ hh (by omega)
    have hgap := (hμ.1.hasDistinctDurfeeParts_iff_four_le_sub.mp hμ.2.2) _ hstep1 _ hstep2
      (by omega)
    omega

/-- **Main-diagonal characterization of $\mathcal{DS}(t)$ on Young diagrams**: for `1 ≤ t` and a
self-conjugate Young diagram `μ`, `IsDS t μ` holds if and only if `μ.mainDiagHooks ⊆ qSet t`,
any two hooks `h₂ < h₁` satisfy `4 ≤ h₁ - h₂`, and no two hooks sum to `2 * t` or
`2 * t + 2`. -/
theorem isDS_iff_mainDiagHooks {t : ℕ} (ht : 1 ≤ t) {μ : YoungDiagram} (hμ : μ.IsSelfConjugate) :
    IsDS t μ ↔
      μ.mainDiagHooks ⊆ qSet t ∧
        (∀ h₁ ∈ μ.mainDiagHooks, ∀ h₂ ∈ μ.mainDiagHooks, h₂ < h₁ → 4 ≤ h₁ - h₂) ∧
        (∀ h₁ ∈ μ.mainDiagHooks, ∀ h₂ ∈ μ.mainDiagHooks,
          h₁ + h₂ ≠ 2 * t ∧ h₁ + h₂ ≠ 2 * t + 2) := by
  constructor
  · intro hds
    have hpair := (hμ.isPairCore_iff_mainDiagHooks t (t + 1)).mp hds.2.1
    refine ⟨fun h hh ↦ mem_qSet_iff.mpr ⟨?_, hμ.odd_of_mem_mainDiagHooks hh, ?_, ?_⟩,
      hμ.hasDistinctDurfeeParts_iff_four_le_sub.mp hds.2.2, fun h₁ hh₁ h₂ hh₂ ↦ ?_⟩
    · have := hds.le_two_mul_sub_one ht hh; omega
    · intro heq; exact hpair.1.2 h hh h hh (by rw [heq]; exact ⟨1, by omega⟩)
    · intro heq; exact hpair.2.2 h hh h hh (by rw [heq]; exact ⟨1, by omega⟩)
    · exact ⟨fun heq ↦ hpair.1.2 h₁ hh₁ h₂ hh₂ (by rw [heq]),
        fun heq ↦ hpair.2.2 h₁ hh₁ h₂ hh₂ (by rw [heq]; exact ⟨1, by omega⟩)⟩
  · rintro ⟨hsub, hgap, hsum⟩
    have hndvd : ∀ d : ℕ, t ≤ d →
        (∀ h₁ ∈ μ.mainDiagHooks, ∀ h₂ ∈ μ.mainDiagHooks, h₁ + h₂ ≠ 2 * d) →
        (∀ h ∈ μ.mainDiagHooks, 2 * d < h → h - 2 * d ∈ μ.mainDiagHooks) ∧
          (∀ h₁ ∈ μ.mainDiagHooks, ∀ h₂ ∈ μ.mainDiagHooks, ¬ (2 * d ∣ h₁ + h₂)) := by
      intro d hd hneq
      refine ⟨fun h hh hgt ↦ False.elim (by have := lt_two_mul_of_mem_qSet (hsub hh); omega), ?_⟩
      rintro h₁ hh₁ h₂ hh₂ ⟨k, hk⟩
      have hpos₁ := pos_of_mem_mainDiagHooks hh₁
      have hlt₁ := lt_two_mul_of_mem_qSet (hsub hh₁)
      have hlt₂ := lt_two_mul_of_mem_qSet (hsub hh₂)
      have hk1 : k = 1 := by
        rcases lt_trichotomy k 1 with hk0 | rfl | h2
        · have : k = 0 := by omega
          subst this; omega
        · rfl
        · have hmul : 2 * d * 2 ≤ 2 * d * k := Nat.mul_le_mul_left (2 * d) h2; omega
      rw [hk1, mul_one] at hk; exact hneq h₁ hh₁ h₂ hh₂ hk
    refine ⟨hμ, (hμ.isPairCore_iff_mainDiagHooks t (t + 1)).mpr
      ⟨hndvd t le_rfl fun h₁ hh₁ h₂ hh₂ ↦ (hsum h₁ hh₁ h₂ hh₂).1,
       hndvd (t + 1) (Nat.le_succ t) fun h₁ hh₁ h₂ hh₂ heq ↦
        (hsum h₁ hh₁ h₂ hh₂).2 (by omega)⟩,
      hμ.hasDistinctDurfeeParts_iff_four_le_sub.mpr hgap⟩

/-- Predicate on `S : Finset ℕ` encoding the main-diagonal hook characterization of
$\mathcal{DS}(t)$: `S ⊆ qSet t`, spacing `≥ 4`, and no pairs summing to `2 * t` or `2 * t + 2`. -/
def IsDSHookSet (t : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ qSet t ∧
    (∀ h₁ ∈ S, ∀ h₂ ∈ S, h₂ < h₁ → 4 ≤ h₁ - h₂) ∧
    (∀ h₁ ∈ S, ∀ h₂ ∈ S, h₁ + h₂ ≠ 2 * t ∧ h₁ + h₂ ≠ 2 * t + 2)

/-- Definitional characterization of `YoungDiagram.IsDSHookSet`. -/
theorem isDSHookSet_def (t : ℕ) (S : Finset ℕ) :
    IsDSHookSet t S ↔ S ⊆ qSet t ∧ (∀ h₁ ∈ S, ∀ h₂ ∈ S, h₂ < h₁ → 4 ≤ h₁ - h₂) ∧
      (∀ h₁ ∈ S, ∀ h₂ ∈ S, h₁ + h₂ ≠ 2 * t ∧ h₁ + h₂ ≠ 2 * t + 2) := Iff.rfl

/-- Characterization of `YoungDiagram.IsDSHookSet`. -/
@[grind =] theorem isDSHookSet_iff {t : ℕ} {S : Finset ℕ} :
    IsDSHookSet t S ↔ S ⊆ qSet t ∧ (∀ h₁ ∈ S, ∀ h₂ ∈ S, h₂ < h₁ → 4 ≤ h₁ - h₂) ∧
      (∀ h₁ ∈ S, ∀ h₂ ∈ S, h₁ + h₂ ≠ 2 * t ∧ h₁ + h₂ ≠ 2 * t + 2) := Iff.rfl

/-- Constructive decidability of `YoungDiagram.IsDSHookSet`. -/
instance instDecidableIsDSHookSet (t : ℕ) (S : Finset ℕ) : Decidable (IsDSHookSet t S) :=
  decidable_of_iff (S ⊆ qSet t ∧ (∀ h₁ ∈ S, ∀ h₂ ∈ S, h₂ < h₁ → 4 ≤ h₁ - h₂) ∧
    (∀ h₁ ∈ S, ∀ h₂ ∈ S, h₁ + h₂ ≠ 2 * t ∧ h₁ + h₂ ≠ 2 * t + 2)) isDSHookSet_iff.symm

/-- The empty hook set satisfies `IsDSHookSet t ∅` for every `t : ℕ`. -/
theorem isDSHookSet_empty (t : ℕ) : IsDSHookSet t ∅ := by simp [IsDSHookSet]

/-- Every element of a set satisfying `IsDSHookSet t S` is odd. -/
theorem odd_of_mem_isDSHookSet {t : ℕ} {S : Finset ℕ} (hS : IsDSHookSet t S)
    {h : ℕ} (hh : h ∈ S) : Odd h := odd_of_mem_qSet (hS.1 hh)

/-- For `1 ≤ t` and any finite set `S` of odd integers, `IsDS t (ofMainDiagHooks S)` holds if
and only if `IsDSHookSet t S`. -/
theorem isDS_ofMainDiagHooks_iff {t : ℕ} (ht : 1 ≤ t) {S : Finset ℕ} (hS : ∀ h ∈ S, Odd h) :
    IsDS t (ofMainDiagHooks S) ↔ IsDSHookSet t S := by
  rw [isDS_iff_mainDiagHooks ht (isSelfConjugate_ofMainDiagHooks S),
    mainDiagHooks_ofMainDiagHooks hS, isDSHookSet_iff]

end YoungDiagram

namespace Nat.Partition
open _root_.Nat.Partition

/-- **Main-diagonal upper bound for partitions**: for `1 ≤ t` and `IsDS t p`, every main diagonal
hook length of `p` is at most `2 * t - 1`. -/
theorem IsDS.le_two_mul_sub_one {n t : ℕ} (ht : 1 ≤ t) {p : n.Partition} (hp : IsDS t p)
    {h : ℕ} (hh : h ∈ (YoungDiagram.ofPartition p).mainDiagHooks) : h ≤ 2 * t - 1 :=
  (isDS_iff_ofPartition.mp hp).le_two_mul_sub_one ht hh

/-- **Main-diagonal characterization of $\mathcal{DS}(t)$ on integer partitions**: for `1 ≤ t` and
a self-conjugate partition `p : n.Partition`, `IsDS t p` holds if and only if its main diagonal
hook set satisfies `YoungDiagram.IsDSHookSet t`. -/
theorem isDS_iff_mainDiagHooks {n t : ℕ} (ht : 1 ≤ t) {p : n.Partition} (hp : p.IsSelfConjugate) :
    IsDS t p ↔
      (YoungDiagram.ofPartition p).mainDiagHooks ⊆ YoungDiagram.qSet t ∧
        (∀ h₁ ∈ (YoungDiagram.ofPartition p).mainDiagHooks,
          ∀ h₂ ∈ (YoungDiagram.ofPartition p).mainDiagHooks, h₂ < h₁ → 4 ≤ h₁ - h₂) ∧
        (∀ h₁ ∈ (YoungDiagram.ofPartition p).mainDiagHooks,
          ∀ h₂ ∈ (YoungDiagram.ofPartition p).mainDiagHooks,
            h₁ + h₂ ≠ 2 * t ∧ h₁ + h₂ ≠ 2 * t + 2) := by
  rw [isDS_iff_ofPartition,
    YoungDiagram.isDS_iff_mainDiagHooks ht (isSelfConjugate_iff_ofPartition.mp hp)]

end Nat.Partition

/-! ### Finite Enumeration Sets and Counting / Size Statistics -/

namespace YoungDiagram
open _root_.YoungDiagram

/-- The finite set of all subsets `S ⊆ qSet t` satisfying `IsDSHookSet t S`. -/
def dsHookSets (t : ℕ) : Finset (Finset ℕ) := (qSet t).powerset.filter (IsDSHookSet t)

/-- Definitional formula for `YoungDiagram.dsHookSets`. -/
theorem dsHookSets_def (t : ℕ) : dsHookSets t = (qSet t).powerset.filter (IsDSHookSet t) := rfl

/-- Membership characterization for `YoungDiagram.dsHookSets`. -/
@[simp, grind =]
theorem mem_dsHookSets_iff {t : ℕ} {S : Finset ℕ} : S ∈ dsHookSets t ↔ IsDSHookSet t S := by
  simp only [dsHookSets_def, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h ↦ ⟨h.1, h⟩⟩

/-- The empty set always belongs to `YoungDiagram.dsHookSets t`. -/
theorem empty_mem_dsHookSets (t : ℕ) : ∅ ∈ dsHookSets t :=
  mem_dsHookSets_iff.mpr (isDSHookSet_empty t)
/-- `YoungDiagram.dsHookSets t` is always nonempty. -/
theorem dsHookSets_nonempty (t : ℕ) : (dsHookSets t).Nonempty := ⟨∅, empty_mem_dsHookSets t⟩
/-- Every hook set in `YoungDiagram.dsHookSets t` consists solely of odd integers. -/
theorem odd_of_mem_dsHookSets {t : ℕ} {S : Finset ℕ} (hS : S ∈ dsHookSets t)
    {h : ℕ} (hh : h ∈ S) : Odd h := odd_of_mem_isDSHookSet (mem_dsHookSets_iff.mp hS) hh
/-- Exact evaluation `dsHookSets 0 = {∅}`. -/
@[simp] theorem dsHookSets_zero : dsHookSets 0 = {∅} := by rw [dsHookSets_def, qSet_zero]; decide
/-- Exact evaluation `dsHookSets 1 = {∅}`. -/
@[simp] theorem dsHookSets_one : dsHookSets 1 = {∅} := by rw [dsHookSets_def, qSet_one]; decide
/-- Exact evaluation `dsHookSets 2 = {∅, {1}}`. -/
@[simp] theorem dsHookSets_two : dsHookSets 2 = {∅, {1}} := by rw [dsHookSets_def, qSet_two]; decide
/-- The map `ofMainDiagHooks` is injective on `dsHookSets t`. -/
theorem injOn_ofMainDiagHooks_dsHookSets (t : ℕ) :
    Set.InjOn ofMainDiagHooks (dsHookSets t : Set (Finset ℕ)) := by
  intro S₁ hS₁ S₂ hS₂ heq; have h1 := congrArg mainDiagHooks heq
  rwa [mainDiagHooks_ofMainDiagHooks (fun _ ↦ odd_of_mem_dsHookSets hS₁),
    mainDiagHooks_ofMainDiagHooks (fun _ ↦ odd_of_mem_dsHookSets hS₂)] at h1

/-- The finite set of all Young diagrams belonging to $\mathcal{DS}(t)$. -/
def dsSet (t : ℕ) : Finset YoungDiagram := (dsHookSets t).image ofMainDiagHooks
/-- Definitional formula for `YoungDiagram.dsSet`. -/
theorem dsSet_def (t : ℕ) : dsSet t = (dsHookSets t).image ofMainDiagHooks := rfl
/-- Membership characterization for `YoungDiagram.dsSet` valid for every `t : ℕ` (including
`t = 0`). -/
@[simp, grind =]
theorem mem_dsSet_iff {t : ℕ} {μ : YoungDiagram} : μ ∈ dsSet t ↔ IsDS t μ := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [dsSet_def, dsHookSets_zero, Finset.image_singleton, ofMainDiagHooks_empty,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h ▸ isDS_bot 0, fun h ↦ isCore_one_iff.mp h.2.1.2⟩
  · rw [dsSet_def, Finset.mem_image]
    refine ⟨?_, fun hds ↦ ⟨μ.mainDiagHooks, mem_dsHookSets_iff.mpr
        ((isDS_iff_mainDiagHooks ht hds.1).mp hds), ofMainDiagHooks_mainDiagHooks hds.1⟩⟩
    rintro ⟨S, hS, rfl⟩
    exact (isDS_ofMainDiagHooks_iff ht (fun _ ↦ odd_of_mem_dsHookSets hS)).mpr
      (mem_dsHookSets_iff.mp hS)
/-- The empty diagram `⊥` belongs to `YoungDiagram.dsSet t` for every `t : ℕ`. -/
theorem bot_mem_dsSet (t : ℕ) : ⊥ ∈ dsSet t := mem_dsSet_iff.mpr (isDS_bot t)
/-- `YoungDiagram.dsSet t` is always nonempty. -/
theorem dsSet_nonempty (t : ℕ) : (dsSet t).Nonempty := ⟨⊥, bot_mem_dsSet t⟩
/-- Cardinality of `YoungDiagram.dsSet t` equals `(dsHookSets t).card`. -/
theorem card_dsSet (t : ℕ) : (dsSet t).card = (dsHookSets t).card := by
  rw [dsSet_def, Finset.card_image_of_injOn (injOn_ofMainDiagHooks_dsHookSets t)]

end YoungDiagram

namespace Nat.Partition
open _root_.Nat.Partition

private theorem sigma_shapePartition_ofPartition {n : ℕ} (p : n.Partition) :
    (⟨(YoungDiagram.ofPartition p).card,
      TauCeti.shapePartition (YoungDiagram.ofPartition p)⟩ : Σ k : ℕ, k.Partition) = ⟨n, p⟩ := by
  have key : ∀ {m : ℕ} (hm : m = n) (q : m.Partition), q.parts = p.parts →
      (⟨m, q⟩ : Σ k : ℕ, k.Partition) = ⟨n, p⟩ := by
    rintro m rfl q hp
    exact congrArg (fun r ↦ (⟨m, r⟩ : Σ k : ℕ, k.Partition)) (Nat.Partition.ext hp)
  exact key (YoungDiagram.card_ofPartition p) _ (by simp)

private theorem sigma_shapePartition_injective :
    Function.Injective
      (fun μ : YoungDiagram ↦ (⟨μ.card, TauCeti.shapePartition μ⟩ : Σ k : ℕ, k.Partition)) := by
  intro μ₁ μ₂ heq
  simpa using congrArg (fun z : Σ k : ℕ, k.Partition ↦ YoungDiagram.ofPartition z.2) heq

/-- The finite set of all integer partitions `(n, p)` belonging to $\mathcal{DS}(t)$. -/
def dsPartitionSet (t : ℕ) : Finset (Σ n : ℕ, n.Partition) :=
  (YoungDiagram.dsSet t).image fun μ ↦ ⟨μ.card, TauCeti.shapePartition μ⟩
/-- Definitional formula for `Nat.Partition.dsPartitionSet`. -/
theorem dsPartitionSet_def (t : ℕ) :
    dsPartitionSet t =
      (YoungDiagram.dsSet t).image fun μ ↦ ⟨μ.card, TauCeti.shapePartition μ⟩ := rfl
/-- Membership characterization for `Nat.Partition.dsPartitionSet`. -/
theorem mem_dsPartitionSet_iff {t : ℕ} {x : Σ n : ℕ, n.Partition} :
    x ∈ dsPartitionSet t ↔ IsDS t x.2 := by
  rcases x with ⟨n, p⟩; rw [dsPartitionSet_def, Finset.mem_image]
  constructor
  · rintro ⟨μ, hμ, heq⟩
    have hof := congrArg (fun z : Σ k : ℕ, k.Partition ↦ YoungDiagram.ofPartition z.2) heq
    rw [TauCeti.ofPartition_shapePartition] at hof; rw [YoungDiagram.mem_dsSet_iff] at hμ
    exact isDS_iff_ofPartition.mpr (hof ▸ hμ)
  · intro hp
    exact ⟨YoungDiagram.ofPartition p, YoungDiagram.mem_dsSet_iff.mpr (isDS_iff_ofPartition.mp hp),
      sigma_shapePartition_ofPartition p⟩
/-- `Nat.Partition.dsPartitionSet t` is always nonempty. -/
theorem dsPartitionSet_nonempty (t : ℕ) : (dsPartitionSet t).Nonempty :=
  ⟨⟨0, Nat.Partition.indiscrete 0⟩, mem_dsPartitionSet_iff.mpr (by
    rw [isDS_iff_ofPartition, YoungDiagram.ofPartition_indiscrete_eq_horizontal,
      YoungDiagram.horizontal_zero]
    exact YoungDiagram.isDS_bot t)⟩
/-- Cardinality of `Nat.Partition.dsPartitionSet t` equals `(YoungDiagram.dsSet t).card`. -/
theorem card_dsPartitionSet (t : ℕ) : (dsPartitionSet t).card = (YoungDiagram.dsSet t).card := by
  rw [dsPartitionSet_def, Finset.card_image_of_injective _ sigma_shapePartition_injective]
/-- Main-diagonal hook set of `x ∈ dsPartitionSet t` lies in `YoungDiagram.dsHookSets t`. -/
theorem mainDiagHooks_mem_dsHookSets {t : ℕ} {x : Σ n : ℕ, n.Partition}
    (hx : x ∈ dsPartitionSet t) :
    (YoungDiagram.ofPartition x.2).mainDiagHooks ∈ YoungDiagram.dsHookSets t := by
  have hμ : YoungDiagram.ofPartition x.2 ∈ YoungDiagram.dsSet t :=
    YoungDiagram.mem_dsSet_iff.mpr (isDS_iff_ofPartition.mp (mem_dsPartitionSet_iff.mp hx))
  rw [YoungDiagram.dsSet_def, Finset.mem_image] at hμ; obtain ⟨S, hS, heq⟩ := hμ
  rwa [← heq, YoungDiagram.mainDiagHooks_ofMainDiagHooks
    (fun _ ↦ YoungDiagram.odd_of_mem_dsHookSets hS)]

/-- The number $f(t) = |\mathcal{DS}(t)|$ of partitions in $\mathcal{DS}(t)$. -/
def dsCount (t : ℕ) : ℕ := (dsPartitionSet t).card
/-- Definitional formula for `Nat.Partition.dsCount`. -/
theorem dsCount_def (t : ℕ) : dsCount t = (dsPartitionSet t).card := rfl
/-- Expresses `dsCount t` directly as the cardinality of `YoungDiagram.dsHookSets t`. -/
theorem dsCount_eq_card_dsHookSets (t : ℕ) : dsCount t = (YoungDiagram.dsHookSets t).card := by
  rw [dsCount_def, card_dsPartitionSet, YoungDiagram.card_dsSet]
/-- `dsCount t` is always strictly positive (`0 < f(t)`). -/
theorem dsCount_pos (t : ℕ) : 0 < dsCount t := Finset.card_pos.mpr (dsPartitionSet_nonempty t)

/-- The sum $g(t) = \sum_{\lambda \in \mathcal{DS}(t)} |MD(\lambda)|$ of main-diagonal hook counts
over $\mathcal{DS}(t)$. -/
def dsHookCountSum (t : ℕ) : ℕ :=
  ∑ x ∈ dsPartitionSet t, (YoungDiagram.ofPartition x.2).mainDiagHooks.card
/-- Definitional formula for `Nat.Partition.dsHookCountSum`. -/
theorem dsHookCountSum_def (t : ℕ) :
    dsHookCountSum t = ∑ x ∈ dsPartitionSet t, (YoungDiagram.ofPartition x.2).mainDiagHooks.card :=
  rfl
/-- Expresses `dsHookCountSum t` as a sum over `YoungDiagram.dsSet t`. -/
theorem dsHookCountSum_eq_sum_dsSet (t : ℕ) :
    dsHookCountSum t = ∑ μ ∈ YoungDiagram.dsSet t, μ.mainDiagHooks.card := by
  rw [dsHookCountSum_def, dsPartitionSet_def,
    Finset.sum_image (fun _ _ _ _ h ↦ sigma_shapePartition_injective h)]
  exact Finset.sum_congr rfl fun μ _ ↦ by rw [TauCeti.ofPartition_shapePartition]
/-- Expresses `dsHookCountSum t` as $\sum_{S \in \mathrm{dsHookSets}(t)} |S|$. -/
theorem dsHookCountSum_eq_sum_dsHookSets (t : ℕ) :
    dsHookCountSum t = ∑ S ∈ YoungDiagram.dsHookSets t, S.card := by
  rw [dsHookCountSum_eq_sum_dsSet, YoungDiagram.dsSet_def,
    Finset.sum_image (YoungDiagram.injOn_ofMainDiagHooks_dsHookSets t)]
  exact Finset.sum_congr rfl fun S hS ↦ by
    rw [YoungDiagram.mainDiagHooks_ofMainDiagHooks (fun _ ↦ YoungDiagram.odd_of_mem_dsHookSets hS)]

/-- The sum $h(t) = \sum_{\lambda \in \mathcal{DS}(t)} |\lambda|$ of sizes of all partitions in
$\mathcal{DS}(t)$. -/
def dsSizeSum (t : ℕ) : ℕ := ∑ x ∈ dsPartitionSet t, x.1
/-- Definitional formula for `Nat.Partition.dsSizeSum`. -/
theorem dsSizeSum_def (t : ℕ) : dsSizeSum t = ∑ x ∈ dsPartitionSet t, x.1 := rfl
/-- Expresses `dsSizeSum t` as the double sum
$\sum_{\lambda \in \mathcal{DS}(t)} \sum_{x \in MD(\lambda)} x$. -/
theorem dsSizeSum_eq_sum_mainDiagHooks (t : ℕ) :
    dsSizeSum t =
      ∑ x ∈ dsPartitionSet t, ∑ h ∈ (YoungDiagram.ofPartition x.2).mainDiagHooks, h := by
  rw [dsSizeSum_def]; exact Finset.sum_congr rfl fun x _ ↦ (sum_mainDiagHooks_eq x.2).symm
/-- Expresses `dsSizeSum t` as a sum over `YoungDiagram.dsSet t`. -/
theorem dsSizeSum_eq_sum_dsSet (t : ℕ) :
    dsSizeSum t = ∑ μ ∈ YoungDiagram.dsSet t, μ.card := by
  rw [dsSizeSum_def, dsPartitionSet_def,
    Finset.sum_image (fun _ _ _ _ h ↦ sigma_shapePartition_injective h)]
/-- Expresses `dsSizeSum t` as $\sum_{S \in \mathrm{dsHookSets}(t)} \sum_{h \in S} h$. -/
theorem dsSizeSum_eq_sum_dsHookSets (t : ℕ) :
    dsSizeSum t = ∑ S ∈ YoungDiagram.dsHookSets t, ∑ h ∈ S, h := by
  rw [dsSizeSum_eq_sum_dsSet, YoungDiagram.dsSet_def,
    Finset.sum_image (YoungDiagram.injOn_ofMainDiagHooks_dsHookSets t)]
  exact Finset.sum_congr rfl fun S hS ↦
    YoungDiagram.card_ofMainDiagHooks (fun _ ↦ YoungDiagram.odd_of_mem_dsHookSets hS)

/-- The largest size $m(t) = \max_{\lambda \in \mathcal{DS}(t)} |\lambda|$ of a partition in
$\mathcal{DS}(t)$. -/
def dsLargestSize (t : ℕ) : ℕ :=
  ((dsPartitionSet t).image Sigma.fst).max' ((dsPartitionSet_nonempty t).image Sigma.fst)
/-- Definitional formula for `Nat.Partition.dsLargestSize`. -/
theorem dsLargestSize_def (t : ℕ) :
    dsLargestSize t =
      ((dsPartitionSet t).image Sigma.fst).max' ((dsPartitionSet_nonempty t).image Sigma.fst) :=
  rfl
/-- Every partition in `dsPartitionSet t` has size at most `dsLargestSize t`. -/
theorem le_dsLargestSize {t : ℕ} {x : Σ n : ℕ, n.Partition} (hx : x ∈ dsPartitionSet t) :
    x.1 ≤ dsLargestSize t := Finset.le_max' _ _ (Finset.mem_image_of_mem Sigma.fst hx)
/-- There exists a partition in `dsPartitionSet t` attaining size `dsLargestSize t`. -/
theorem exists_mem_dsPartitionSet_card_eq_dsLargestSize (t : ℕ) :
    ∃ x ∈ dsPartitionSet t, x.1 = dsLargestSize t := by
  have hmem := Finset.max'_mem ((dsPartitionSet t).image Sigma.fst)
    ((dsPartitionSet_nonempty t).image Sigma.fst)
  rw [← dsLargestSize_def, Finset.mem_image] at hmem; exact hmem
/-- Extremal specification of `dsLargestSize t`: it is attained in `dsPartitionSet t` and bounds
every member above. -/
theorem dsLargestSize_spec (t : ℕ) :
    (∃ x ∈ dsPartitionSet t, x.1 = dsLargestSize t) ∧
      ∀ x ∈ dsPartitionSet t, x.1 ≤ dsLargestSize t :=
  ⟨exists_mem_dsPartitionSet_card_eq_dsLargestSize t, fun _ hx ↦ le_dsLargestSize hx⟩
private theorem image_fst_dsPartitionSet_eq (t : ℕ) :
    (dsPartitionSet t).image Sigma.fst = (YoungDiagram.dsHookSets t).image fun S ↦ ∑ h ∈ S, h := by
  ext n; simp only [Finset.mem_image, mem_dsPartitionSet_iff]
  constructor
  · rintro ⟨⟨m, p⟩, hp, rfl⟩
    have hmu := YoungDiagram.mem_dsSet_iff.mpr (isDS_iff_ofPartition.mp hp)
    rw [YoungDiagram.dsSet_def, Finset.mem_image] at hmu
    obtain ⟨S, hS, hof⟩ := hmu
    refine ⟨S, hS, ?_⟩
    rw [← YoungDiagram.card_ofMainDiagHooks (fun _ ↦ YoungDiagram.odd_of_mem_dsHookSets hS), hof,
      YoungDiagram.card_ofPartition]
  · rintro ⟨S, hS, rfl⟩
    have hmu : YoungDiagram.ofMainDiagHooks S ∈ YoungDiagram.dsSet t :=
      (YoungDiagram.dsSet_def t).symm ▸ Finset.mem_image_of_mem _ hS
    refine ⟨⟨(YoungDiagram.ofMainDiagHooks S).card,
      TauCeti.shapePartition (YoungDiagram.ofMainDiagHooks S)⟩, ?_, ?_⟩
    · exact isDS_iff_ofPartition.mpr (by
        rw [TauCeti.ofPartition_shapePartition]; exact YoungDiagram.mem_dsSet_iff.mp hmu)
    · exact YoungDiagram.card_ofMainDiagHooks (fun _ ↦ YoungDiagram.odd_of_mem_dsHookSets hS)
/-- Expresses `dsLargestSize t` as the maximum element sum over `YoungDiagram.dsHookSets t`. -/
theorem dsLargestSize_eq_max'_dsHookSets (t : ℕ) :
    dsLargestSize t =
      ((YoungDiagram.dsHookSets t).image fun S ↦ ∑ h ∈ S, h).max'
        ((YoungDiagram.dsHookSets_nonempty t).image _) := by
  have heq := image_fst_dsPartitionSet_eq t; rw [dsLargestSize_def]
  exact le_antisymm
    (Finset.max'_le _ _ _ fun y hy ↦ Finset.le_max' _ _ (heq ▸ hy))
    (Finset.max'_le _ _ _ fun y hy ↦ Finset.le_max' _ _ (heq.symm ▸ hy))

/-! ### Initial Values at $t = 0, 1, 2$ -/

/-- Exact value `f(0) = 1`. -/
@[simp] theorem dsCount_zero : dsCount 0 = 1 := by simp [dsCount_eq_card_dsHookSets]
/-- Exact value `f(1) = 1`. -/
@[simp] theorem dsCount_one : dsCount 1 = 1 := by simp [dsCount_eq_card_dsHookSets]
/-- Exact value `f(2) = 2`. -/
@[simp] theorem dsCount_two : dsCount 2 = 2 := by simp [dsCount_eq_card_dsHookSets]
/-- Exact value `g(0) = 0`. -/
@[simp] theorem dsHookCountSum_zero : dsHookCountSum 0 = 0 := by
  simp [dsHookCountSum_eq_sum_dsHookSets]
/-- Exact value `g(1) = 0`. -/
@[simp] theorem dsHookCountSum_one : dsHookCountSum 1 = 0 := by
  simp [dsHookCountSum_eq_sum_dsHookSets]
/-- Exact value `g(2) = 1`. -/
@[simp] theorem dsHookCountSum_two : dsHookCountSum 2 = 1 := by
  simp [dsHookCountSum_eq_sum_dsHookSets]
/-- Exact value `h(0) = 0`. -/
@[simp] theorem dsSizeSum_zero : dsSizeSum 0 = 0 := by simp [dsSizeSum_eq_sum_dsHookSets]
/-- Exact value `h(1) = 0`. -/
@[simp] theorem dsSizeSum_one : dsSizeSum 1 = 0 := by simp [dsSizeSum_eq_sum_dsHookSets]
/-- Exact value `h(2) = 1`. -/
@[simp] theorem dsSizeSum_two : dsSizeSum 2 = 1 := by simp [dsSizeSum_eq_sum_dsHookSets]
/-- Exact value `m(0) = 0`. -/
@[simp] theorem dsLargestSize_zero : dsLargestSize 0 = 0 := by
  simp [dsLargestSize_eq_max'_dsHookSets]
/-- Exact value `m(1) = 0`. -/
@[simp] theorem dsLargestSize_one : dsLargestSize 1 = 0 := by
  simp [dsLargestSize_eq_max'_dsHookSets]
/-- Exact value `m(2) = 1`. -/
@[simp] theorem dsLargestSize_two : dsLargestSize 2 = 1 := by
  rw [dsLargestSize_eq_max'_dsHookSets]
  have himg : ((YoungDiagram.dsHookSets 2).image fun S ↦ ∑ h ∈ S, h) = {0, 1} := by
    rw [YoungDiagram.dsHookSets_two]; decide
  refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_) (Finset.le_max' _ _ ?_)
  · rw [himg] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; omega
  · rw [himg]; decide

end Nat.Partition

/-! ### Exact Table Evaluations ($1 \le t \le 7$) and Concrete Partition Witnesses -/

namespace YoungDiagram
open _root_.YoungDiagram

/-- Exact evaluation `qSet 3 = {1, 5}`. -/
theorem qSet_three_eq : qSet 3 = {1, 5} := by rw [qSet_def]; decide
/-- Exact evaluation `qSet 4 = {1, 3, 7}`. -/
theorem qSet_four_eq : qSet 4 = {1, 3, 7} := by rw [qSet_def]; decide
/-- Exact evaluation `qSet 5 = {1, 3, 7, 9}`. -/
theorem qSet_five_eq : qSet 5 = {1, 3, 7, 9} := by rw [qSet_def]; decide
/-- Exact evaluation `qSet 6 = {1, 3, 5, 9, 11}`. -/
theorem qSet_six_eq : qSet 6 = {1, 3, 5, 9, 11} := by rw [qSet_def]; decide
/-- Exact evaluation `qSet 7 = {1, 3, 5, 9, 11, 13}`. -/
theorem qSet_seven_eq : qSet 7 = {1, 3, 5, 9, 11, 13} := by rw [qSet_def]; decide
/-- Exact evaluation of `dsHookSets 3` (size `3`). -/
theorem dsHookSets_three : dsHookSets 3 = {∅, {1}, {5}} := by
  rw [dsHookSets_def, qSet_three_eq]; decide
/-- Exact evaluation of `dsHookSets 4` (size `4`). -/
theorem dsHookSets_four : dsHookSets 4 = {∅, {1}, {3}, {7}} := by
  rw [dsHookSets_def, qSet_four_eq]; decide
/-- Exact evaluation of `dsHookSets 5` (size `6`). -/
theorem dsHookSets_five : dsHookSets 5 = {∅, {1}, {3}, {7}, {9}, {1, 7}} := by
  rw [dsHookSets_def, qSet_five_eq]; decide
/-- Exact evaluation of `dsHookSets 6` (size `9`). -/
theorem dsHookSets_six :
    dsHookSets 6 = {∅, {1}, {3}, {5}, {9}, {11}, {1, 5}, {1, 9}, {5, 11}} := by
  rw [dsHookSets_def, qSet_six_eq]; decide
/-- Exact evaluation of `dsHookSets 7` (size `13`). -/
theorem dsHookSets_seven :
    dsHookSets 7 =
      {∅, {1}, {3}, {5}, {9}, {11}, {13}, {1, 5}, {1, 9}, {1, 11}, {3, 9}, {5, 13}, {9, 13}} := by
  rw [dsHookSets_def, qSet_seven_eq]; decide

end YoungDiagram

namespace Nat.Partition
open _root_.Nat.Partition

/-- Exact count `f(3) = 3`. -/
@[simp] theorem dsCount_three : dsCount 3 = 3 := by
  rw [dsCount_eq_card_dsHookSets, YoungDiagram.dsHookSets_three]; decide
/-- Exact count `f(4) = 4`. -/
@[simp] theorem dsCount_four : dsCount 4 = 4 := by
  rw [dsCount_eq_card_dsHookSets, YoungDiagram.dsHookSets_four]; decide
/-- Exact count `f(5) = 6`. -/
@[simp] theorem dsCount_five : dsCount 5 = 6 := by
  rw [dsCount_eq_card_dsHookSets, YoungDiagram.dsHookSets_five]; decide
/-- Exact count `f(6) = 9`. -/
@[simp] theorem dsCount_six : dsCount 6 = 9 := by
  rw [dsCount_eq_card_dsHookSets, YoungDiagram.dsHookSets_six]; decide
/-- Exact count `f(7) = 13`. -/
@[simp] theorem dsCount_seven : dsCount 7 = 13 := by
  rw [dsCount_eq_card_dsHookSets, YoungDiagram.dsHookSets_seven]; decide

private theorem two_mainDiagHooks_rowLens {h₀ h₁ : ℕ} (hodd₀ : Odd h₀) (hodd₁ : Odd h₁)
    (hlt : h₁ < h₀) :
    (YoungDiagram.ofMainDiagHooks {h₀, h₁}).durfee = 2 ∧
      (YoungDiagram.ofMainDiagHooks {h₀, h₁}).rowLen 0 = (h₀ + 1) / 2 ∧
      (YoungDiagram.ofMainDiagHooks {h₀, h₁}).rowLen 1 = (h₁ + 3) / 2 ∧
      (YoungDiagram.ofMainDiagHooks {h₀, h₁}).colLen 0 = (h₀ + 1) / 2 ∧
      (YoungDiagram.ofMainDiagHooks {h₀, h₁}).colLen 1 = (h₁ + 3) / 2 := by
  have hodd : ∀ h ∈ ({h₀, h₁} : Finset ℕ), Odd h := fun h hh ↦ by
    rcases Finset.mem_insert.mp hh with rfl | hh'
    · exact hodd₀
    · rw [Finset.mem_singleton] at hh'; exact hh' ▸ hodd₁
  let μ := YoungDiagram.ofMainDiagHooks {h₀, h₁}
  have hsc := YoungDiagram.isSelfConjugate_ofMainDiagHooks {h₀, h₁}
  have hmd := YoungDiagram.mainDiagHooks_ofMainDiagHooks hodd
  have hdur : μ.durfee = 2 := by
    rw [YoungDiagram.durfee_ofMainDiagHooks hodd, Finset.card_pair hlt.ne']
  have hm0 : μ.mainDiagHook 0 ∈ ({h₀, h₁} : Finset ℕ) :=
    hmd ▸ YoungDiagram.mem_mainDiagHooks_iff.mpr ⟨0, by rw [hdur]; decide, rfl⟩
  have hm1 : μ.mainDiagHook 1 ∈ ({h₀, h₁} : Finset ℕ) :=
    hmd ▸ YoungDiagram.mem_mainDiagHooks_iff.mpr ⟨1, by rw [hdur]; decide, rfl⟩
  have hanti : μ.mainDiagHook 1 < μ.mainDiagHook 0 :=
    μ.strictAntiOn_mainDiagHook (by rw [hdur]; decide) (by rw [hdur]; decide) zero_lt_one
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  have h0_eq : μ.mainDiagHook 0 = h₀ := by omega
  have h1_eq : μ.mainDiagHook 1 = h₁ := by omega
  have hr0 := hsc.mainDiagHook_add_two_mul_add_one (i := 0) (by rw [hdur]; decide)
  have hr1 := hsc.mainDiagHook_add_two_mul_add_one (i := 1) (by rw [hdur]; decide)
  rw [h0_eq] at hr0; rw [h1_eq] at hr1
  obtain ⟨k₀, hk₀⟩ := hodd₀; obtain ⟨k₁, hk₁⟩ := hodd₁
  have er0 : (YoungDiagram.ofMainDiagHooks {h₀, h₁}).rowLen 0 = (h₀ + 1) / 2 := by omega
  have er1 : (YoungDiagram.ofMainDiagHooks {h₀, h₁}).rowLen 1 = (h₁ + 3) / 2 := by omega
  exact ⟨hdur, er0, er1, by rw [hsc.colLen_eq_rowLen, er0], by rw [hsc.colLen_eq_rowLen, er1]⟩

private theorem rowLen_eq_two_of_durfee_two {μ : YoungDiagram} (hdur : μ.durfee = 2)
    {i : ℕ} (hi2 : 2 ≤ i) (hic : i < μ.colLen 1) : μ.rowLen i = 2 := by
  have hge := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hic)
  have h2 : μ.rowLen 2 ≤ 2 := by
    by_contra! hgt
    have := YoungDiagram.lt_durfee_iff.mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hgt); omega
  exact le_antisymm ((μ.rowLen_anti 2 i hi2).trans h2) hge

private theorem rowLen_eq_one_of_colLen_one_le {μ : YoungDiagram} {i : ℕ}
    (hc1 : μ.colLen 1 ≤ i) (hic0 : i < μ.colLen 0) : μ.rowLen i = 1 := by
  have hge := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hic0)
  have hle : μ.rowLen i ≤ 1 := by
    by_contra! hgt
    have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hgt); omega
  exact le_antisymm hle hge

/-- Concrete witness for `(6, 4, 2, 2, 1, 1) : Nat.Partition 16`: it is self-conjugate of Durfee
size `2`, has `mainDiagHooks = {11, 5}`, is a `(6, 7)`-core and `13`-core, fails to be a `5`-core,
and lies in $\mathcal{DS}(6)$ (`dsPartitionSet 6`). -/
theorem exists_isDS_six_four_two_two_one_one :
    ∃ p : Nat.Partition 16,
      p.parts = {6, 4, 2, 2, 1, 1} ∧ p.IsSelfConjugate ∧ (YoungDiagram.ofPartition p).durfee = 2 ∧
        (YoungDiagram.ofPartition p).mainDiagHooks = {11, 5} ∧ p.IsPairCore 6 7 ∧ p.IsCore 13 ∧
        ¬ p.IsCore 5 ∧ IsDS 6 p ∧ (⟨16, p⟩ : Σ n : ℕ, n.Partition) ∈ dsPartitionSet 6 := by
  have hodd : ∀ h ∈ ({11, 5} : Finset ℕ), Odd h := by decide
  set μ := YoungDiagram.ofMainDiagHooks {11, 5}
  have hsc := YoungDiagram.isSelfConjugate_ofMainDiagHooks {11, 5}
  have hmd := YoungDiagram.mainDiagHooks_ofMainDiagHooks hodd
  have hcard : μ.card = 16 := by rw [YoungDiagram.card_eq_sum_mainDiagHooks, hmd]; decide
  obtain ⟨hdur, hr0, hr1, hc0, hc1⟩ :=
    two_mainDiagHooks_rowLens (h₀ := 11) (h₁ := 5) (by decide) (by decide) (by decide)
  have hrl : μ.rowLens = [6, 4, 2, 2, 1, 1] := by
    rw [YoungDiagram.rowLens, hc0, show (11 + 1) / 2 = 6 by decide,
      show List.range 6 = [0, 1, 2, 3, 4, 5] by decide]
    simp only [List.map_cons, List.map_nil]
    rw [hr0, hr1, rowLen_eq_two_of_durfee_two hdur (by decide) (by rw [hc1]; decide),
      rowLen_eq_two_of_durfee_two hdur (by decide) (by rw [hc1]; decide),
      rowLen_eq_one_of_colLen_one_le (by rw [hc1]) (by rw [hc0]; decide),
      rowLen_eq_one_of_colLen_one_le (by rw [hc1]; decide) (by rw [hc0]; decide)]
  let p : Nat.Partition 16 := μ.toPartition hcard
  have hof : YoungDiagram.ofPartition p = μ := YoungDiagram.ofPartition_toPartition hcard
  have hpsc : p.IsSelfConjugate := isSelfConjugate_iff_ofPartition.mpr (hof ▸ hsc)
  have hds : IsDS 6 p := by
    rw [isDS_iff_ofPartition, hof, YoungDiagram.isDS_ofMainDiagHooks_iff (by decide) hodd,
      ← YoungDiagram.mem_dsHookSets_iff, YoungDiagram.dsHookSets_six]; decide
  exact ⟨p, by rw [YoungDiagram.toPartition_parts, hrl]; rfl, hpsc, by rw [hof, hdur],
    by rw [hof, hmd], by rw [hpsc.isPairCore_iff_mainDiagHooks 6 7, hof, hmd]; decide,
    by rw [hpsc.isCore_iff_mainDiagHooks 13, hof, hmd]; decide,
    by rw [hpsc.isCore_iff_mainDiagHooks 5, hof, hmd]; decide,
    hds, mem_dsPartitionSet_iff.mpr hds⟩

/-- Concrete witness for `(5, 3, 2, 1, 1) : Nat.Partition 12`: it is self-conjugate of Durfee
size `2`, has `mainDiagHooks = {9, 3}` (hook difference `6 ≥ 4`), and lies in $\mathcal{DS}(7)$
(`dsPartitionSet 7`). -/
theorem exists_isDS_five_three_two_one_one :
    ∃ p : Nat.Partition 12,
      p.parts = {5, 3, 2, 1, 1} ∧ p.IsSelfConjugate ∧ (YoungDiagram.ofPartition p).durfee = 2 ∧
        (YoungDiagram.ofPartition p).mainDiagHooks = {9, 3} ∧ IsDS 7 p ∧
        (⟨12, p⟩ : Σ n : ℕ, n.Partition) ∈ dsPartitionSet 7 := by
  have hodd : ∀ h ∈ ({9, 3} : Finset ℕ), Odd h := by decide
  set μ := YoungDiagram.ofMainDiagHooks {9, 3}
  have hsc := YoungDiagram.isSelfConjugate_ofMainDiagHooks {9, 3}
  have hmd := YoungDiagram.mainDiagHooks_ofMainDiagHooks hodd
  have hcard : μ.card = 12 := by rw [YoungDiagram.card_eq_sum_mainDiagHooks, hmd]; decide
  obtain ⟨hdur, hr0, hr1, hc0, hc1⟩ :=
    two_mainDiagHooks_rowLens (h₀ := 9) (h₁ := 3) (by decide) (by decide) (by decide)
  have hrl : μ.rowLens = [5, 3, 2, 1, 1] := by
    rw [YoungDiagram.rowLens, hc0, show (9 + 1) / 2 = 5 by decide,
      show List.range 5 = [0, 1, 2, 3, 4] by decide]
    simp only [List.map_cons, List.map_nil]
    rw [hr0, hr1, rowLen_eq_two_of_durfee_two hdur (by decide) (by rw [hc1]; decide),
      rowLen_eq_one_of_colLen_one_le (by rw [hc1]) (by rw [hc0]; decide),
      rowLen_eq_one_of_colLen_one_le (by rw [hc1]; decide) (by rw [hc0]; decide)]
  let p : Nat.Partition 12 := μ.toPartition hcard
  have hof : YoungDiagram.ofPartition p = μ := YoungDiagram.ofPartition_toPartition hcard
  have hpsc : p.IsSelfConjugate := isSelfConjugate_iff_ofPartition.mpr (hof ▸ hsc)
  have hds : IsDS 7 p := by
    rw [isDS_iff_ofPartition, hof, YoungDiagram.isDS_ofMainDiagHooks_iff (by decide) hodd,
      ← YoungDiagram.mem_dsHookSets_iff, YoungDiagram.dsHookSets_seven]; decide
  exact ⟨p, by rw [YoungDiagram.toPartition_parts, hrl]; rfl, hpsc, by rw [hof, hdur],
    by rw [hof, hmd], hds, mem_dsPartitionSet_iff.mpr hds⟩

end Nat.Partition

end Papers.arxiv_2503_00896

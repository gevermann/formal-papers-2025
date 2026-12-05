module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bertrand Meyer, "The nature of loops in
   programming", arXiv:2504.08126, https://arxiv.org/abs/2504.08126. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Union
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2504_08126.Catalog
public import Papers.arxiv_2504_08126.Defs
public import Papers.arxiv_2504_08126.SearchExamples
public import Papers.arxiv_2504_08126.Theory

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Basic

/-!
# Loop Examples: Quicksort Partition and Lampsort (§5.4–§5.5)

This module formalizes Sections 5.4 and 5.5 of Bertrand Meyer, *"The nature of loops in
programming"* (`arXiv:2504.08126`), including counterexamples to the literal §5.4 and §5.5
discrepancies and complete, verified `NoetherianLoop` proofs of the repaired algorithms:

- §5.4 (Partitioning for Quicksort): counterexamples showing that `[SUBINTERVAL]` points in the
  wrong direction for shrinking `a..b` and that the unguarded literal `else` branch overshoots to
  `(2, 0)` on `n = 1, t = [5], pivot = 5`; repaired `partitionLoop` under `[SUPINTERVAL]` on any
  subinterval `l..r` of `1..n`, proving termination, determinism, exact exit `a = b + 1`, the
  partition postcondition `t[l..a-1] ≤ t[a..r]`, and strict non-empty splitting when `l < r` and
  `pivot` occurs in `t[l..r]`.
- §5.5 (Lampsort / iterative Quicksort): counterexample showing that `[INTERVALMAX]` fails to
  decrease when two intervals share the maximum length (`{1..2, 3..4} → {1..1, 2..2, 3..4}`);
  repaired `lampsortLoop` using the `[INDUCED]` + `[INTGREATER]` order `n - |IS|`, whose body
  directly invokes `partitionLoop` on an interval of length `≥ 2`, proving termination, exit
  condition (all intervals have length `≤ 1`), and full sorting postcondition (`IsArrayPerm` and
  `Monotone`).
-/

public section

namespace Papers.arxiv_2504_08126

universe u

/-! ### Array permutation and slice-permutation helpers -/

/-- `IsArrayPerm t t₀` holds when `t` is a permutation of `t₀`. -/
def IsArrayPerm {α : Type u} {n : ℕ} (t t₀ : Fin n → α) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i, t i = t₀ (σ i)

/-- Reflexivity of `IsArrayPerm`. -/
theorem isArrayPerm_refl {α : Type u} {n : ℕ} (t : Fin n → α) : IsArrayPerm t t :=
  ⟨Equiv.refl _, fun _ ↦ rfl⟩

/-- Transitivity of `IsArrayPerm`. -/
theorem isArrayPerm_trans {α : Type u} {n : ℕ} {t₁ t₂ t₃ : Fin n → α}
    (h₁₂ : IsArrayPerm t₁ t₂) (h₂₃ : IsArrayPerm t₂ t₃) : IsArrayPerm t₁ t₃ := by
  obtain ⟨σ₁, h₁⟩ := h₁₂
  obtain ⟨σ₂, h₂⟩ := h₂₃
  exact ⟨σ₁.trans σ₂, fun i ↦ by rw [h₁ i, h₂ (σ₁ i)]; rfl⟩

/-- `IsSlicePerm t t₀ l r` holds when `t` is obtained from `t₀` by a permutation fixing every
index outside the 1-indexed slice `l..r`. -/
def IsSlicePerm {α : Type u} {n : ℕ} (t t₀ : Fin n → α) (l r : ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),
    (∀ i, t i = t₀ (σ i)) ∧
    (∀ i : Fin n, ¬ (l ≤ i.val + 1 ∧ i.val + 1 ≤ r) → σ i = i)

/-- Every slice permutation is an array permutation. -/
theorem IsSlicePerm.toArrayPerm {α : Type u} {n : ℕ} {t t₀ : Fin n → α} {l r : ℕ}
    (h : IsSlicePerm t t₀ l r) : IsArrayPerm t t₀ := by
  obtain ⟨σ, hσ, _⟩ := h
  exact ⟨σ, hσ⟩

/-- Reflexivity of `IsSlicePerm`. -/
theorem isSlicePerm_refl {α : Type u} {n : ℕ} (t : Fin n → α) (l r : ℕ) :
    IsSlicePerm t t l r :=
  ⟨Equiv.refl _, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Transitivity of `IsSlicePerm`. -/
theorem isSlicePerm_trans {α : Type u} {n : ℕ} {t₁ t₂ t₃ : Fin n → α} {l r : ℕ}
    (h₁₂ : IsSlicePerm t₁ t₂ l r) (h₂₃ : IsSlicePerm t₂ t₃ l r) :
    IsSlicePerm t₁ t₃ l r := by
  obtain ⟨σ₁, h₁, hfix₁⟩ := h₁₂
  obtain ⟨σ₂, h₂, hfix₂⟩ := h₂₃
  refine ⟨σ₁.trans σ₂, fun i ↦ by rw [h₁ i, h₂ (σ₁ i)]; rfl, fun i hi ↦ ?_⟩
  change σ₂ (σ₁ i) = i
  rw [hfix₁ i hi, hfix₂ i hi]

/-- Swapping two indices inside `l..r` is a slice permutation on `l..r`. -/
theorem isSlicePerm_swap {α : Type u} {n : ℕ} (t : Fin n → α) {l r : ℕ} {i j : Fin n}
    (hi : l ≤ i.val + 1 ∧ i.val + 1 ≤ r) (hj : l ≤ j.val + 1 ∧ j.val + 1 ≤ r) :
    IsSlicePerm (t ∘ Equiv.swap i j) t l r := by
  refine ⟨Equiv.swap i j, fun _ ↦ rfl, fun k hk ↦ ?_⟩
  have hki : k ≠ i := fun h ↦ hk (h ▸ hi)
  have hkj : k ≠ j := fun h ↦ hk (h ▸ hj)
  exact Equiv.swap_apply_of_ne_of_ne hki hkj

/-- Outside `l..r`, a slice permutation agrees pointwise with `t₀`. -/
theorem IsSlicePerm.eq_outside {α : Type u} {n : ℕ} {t t₀ : Fin n → α} {l r : ℕ}
    (h : IsSlicePerm t t₀ l r) {i : Fin n} (hi : ¬ (l ≤ i.val + 1 ∧ i.val + 1 ≤ r)) :
    t i = t₀ i := by
  obtain ⟨σ, hσ, hfix⟩ := h
  rw [hσ i, hfix i hi]

/-- Every value of `t` inside `l..r` came from some index of `t₀` inside `l..r`. -/
theorem IsSlicePerm.mem_inside {α : Type u} {n : ℕ} {t t₀ : Fin n → α} {l r : ℕ}
    (h : IsSlicePerm t t₀ l r) {i : Fin n} (hi : l ≤ i.val + 1 ∧ i.val + 1 ≤ r) :
    ∃ j : Fin n, l ≤ j.val + 1 ∧ j.val + 1 ≤ r ∧ t i = t₀ j := by
  obtain ⟨σ, hσ, hfix⟩ := h
  refine ⟨σ i, ?_, ?_, hσ i⟩
  · by_contra hnot
    have hEq : σ (σ i) = σ i := hfix (σ i) (fun h' ↦ hnot h'.1)
    have hsi : σ i = i := σ.injective hEq
    rw [hsi] at hnot
    exact hnot hi.1
  · by_contra hnot
    have hEq : σ (σ i) = σ i := hfix (σ i) (fun h' ↦ hnot h'.2)
    have hsi : σ i = i := σ.injective hEq
    rw [hsi] at hnot
    exact hnot hi.2

/-! ### Section 5.4: Partitioning for Quicksort -/

/-- State of the Quicksort partition loop (§5.4): current array `arr` and active subinterval
`interval = a..b`. -/
@[ext]
structure PartitionState (α : Type u) (n : ℕ) where
  /-- Current permuted array `t`. -/
  arr : Fin n → α
  /-- Active unpartitioned subinterval `a..b`. -/
  interval : IntInterval

/-- Counterexample 1 to the literal §5.4 table: the table names `[SUBINTERVAL]` (expanding),
whereas partitioning starts at `1..n` and shrinks to `2..2` on `n = 2`; `1..2` is already a
minimum of `subIntervalRel 1 2` and `supIntervalRel (1..2) (2..2)` holds while
`subIntervalRel 1 2 (1..2) (2..2)` fails. -/
theorem partition_literal_subinterval_counterexample :
    let I : IntInterval := ⟨1, 2, by omega⟩
    let J : IntInterval := ⟨2, 2, by omega⟩
    supIntervalRel I J ∧ ¬ subIntervalRel 1 2 I J ∧ IsMinimum (subIntervalRel 1 2) I := by
  let I : IntInterval := ⟨1, 2, by omega⟩
  let J : IntInterval := ⟨2, 2, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [supIntervalRel_iff]; dsimp only [I, J]; exact ⟨by omega, by omega, Or.inl (by omega)⟩
  · intro h
    rcases supIntervalRel_iff.mp (subIntervalRel_iff.mp h).2.2 with ⟨h1, _, _⟩
    dsimp only [I, J] at h1
    omega
  · rintro ⟨K, hK⟩
    rcases IntInterval.mem_subintervalsOf_iff.mp (subIntervalRel_iff.mp hK).2.1 with ⟨hK1, hK2⟩
    rcases supIntervalRel_iff.mp (subIntervalRel_iff.mp hK).2.2 with ⟨h1, h2, h3 | h4⟩
    · dsimp only [I] at h1 h3; omega
    · dsimp only [I] at h2 h4; omega

/-- Counterexample 2 to the literal §5.4 body: on `n = 1`, `t = [5]`, `pivot = 5`, at `(a, b) =
(1, 1)`, neither `t[a] < pivot` nor `t[b] > pivot` holds, so the literal `else` update
`(a', b') = (a + 1, b - 1) = (2, 0)` violates interval validity `a' ≤ b' + 1` and skips the exit
condition `a' = b' + 1`. -/
theorem partition_literal_else_overshoot_counterexample :
    let t : Fin 1 → ℕ := fun _ ↦ 5
    let pivot : ℕ := 5
    let a : ℤ := 1
    let b : ℤ := 1
    ¬ t ⟨0, by decide⟩ < pivot ∧ ¬ pivot < t ⟨0, by decide⟩ ∧
    ¬ (a + 1 ≤ (b - 1) + 1) ∧ a + 1 ≠ (b - 1) + 1 := by
  decide

/-- State domain `X` for the repaired Quicksort partition loop on subinterval `l..r` (§5.4). -/
def partitionDomain {α : Type u} [LinearOrder α] {n : ℕ} (t₀ : Fin n → α) (pivot : α)
    (l r : ℕ) : Set (PartitionState α n) :=
  {s | s.interval ∈ IntInterval.SubintervalsOf l r ∧
       IsSlicePerm s.arr t₀ l r ∧
       (∀ i : Fin n, l ≤ i.val + 1 → (i.val : ℤ) + 1 < s.interval.lo → s.arr i ≤ pivot) ∧
       (∀ i : Fin n, s.interval.hi < (i.val : ℤ) + 1 → i.val + 1 ≤ r → pivot ≤ s.arr i)}

/-- Repaired order for §5.4: `[PROJECTION]` of `[SUPINTERVAL]` onto `s.interval`, restricted to
`partitionDomain`. -/
def partitionOrder {α : Type u} [LinearOrder α] {n : ℕ} (t₀ : Fin n → α) (pivot : α)
    (l r : ℕ) (s₁ s₂ : PartitionState α n) : Prop :=
  s₁ ∈ partitionDomain t₀ pivot l r ∧
  s₂ ∈ partitionDomain t₀ pivot l r ∧
  supIntervalRel s₁.interval s₂.interval

/-- Repaired body for §5.4 Partition on subinterval `l..r`: matches Meyer's branches when
`t[a] < pivot`, `t[b] > pivot`, or `a < b`, and guards the `a = b` boundary case
(`if a = l then a := a + 1 else b := b - 1`) so interval validity `a ≤ b + 1` and exit `a = b + 1`
always hold and non-empty splits are guaranteed whenever `l < r` and `pivot ∈ t[l..r]`. -/
def partitionBody {α : Type u} [LinearOrder α] {n : ℕ} (t₀ : Fin n → α) (pivot : α)
    (l r : ℕ) (s₁ s₂ : PartitionState α n) : Prop :=
  s₁ ∈ partitionDomain t₀ pivot l r ∧
  s₁.interval.lo ≤ s₁.interval.hi ∧
  ∃ ia ib : Fin n,
    (ia.val : ℤ) + 1 = s₁.interval.lo ∧
    (ib.val : ℤ) + 1 = s₁.interval.hi ∧
    ((s₁.arr ia < pivot ∧
        s₂.arr = s₁.arr ∧ s₂.interval.lo = s₁.interval.lo + 1 ∧ s₂.interval.hi = s₁.interval.hi) ∨
     (¬ s₁.arr ia < pivot ∧ pivot < s₁.arr ib ∧
        s₂.arr = s₁.arr ∧ s₂.interval.lo = s₁.interval.lo ∧ s₂.interval.hi = s₁.interval.hi - 1) ∨
     (¬ s₁.arr ia < pivot ∧ ¬ pivot < s₁.arr ib ∧ s₁.interval.lo < s₁.interval.hi ∧
        s₂.arr = s₁.arr ∘ Equiv.swap ia ib ∧
        s₂.interval.lo = s₁.interval.lo + 1 ∧ s₂.interval.hi = s₁.interval.hi - 1) ∨
     (¬ s₁.arr ia < pivot ∧ ¬ pivot < s₁.arr ib ∧ s₁.interval.lo = s₁.interval.hi ∧
        s₁.interval.lo = (l : ℤ) ∧
        s₂.arr = s₁.arr ∧ s₂.interval.lo = s₁.interval.lo + 1 ∧ s₂.interval.hi = s₁.interval.hi) ∨
     (¬ s₁.arr ia < pivot ∧ ¬ pivot < s₁.arr ib ∧ s₁.interval.lo = s₁.interval.hi ∧
        s₁.interval.lo ≠ (l : ℤ) ∧
        s₂.arr = s₁.arr ∧ s₂.interval.lo = s₁.interval.lo ∧ s₂.interval.hi = s₁.interval.hi - 1))

private lemma partitionBody_isDeterministic {α : Type u} [LinearOrder α] {n : ℕ}
    (t₀ : Fin n → α) (pivot : α) (l r : ℕ) :
    IsDeterministic (partitionBody t₀ pivot l r) := by
  rw [isDeterministic_iff]
  rintro s s₁ s₂ ⟨_, _, ia₁, ib₁, hia₁, hib₁, hb₁⟩ ⟨_, _, ia₂, ib₂, hia₂, hib₂, hb₂⟩
  have hia : ia₁ = ia₂ := Fin.ext (by omega)
  have hib : ib₁ = ib₂ := Fin.ext (by omega)
  subst hia hib
  rcases hb₁ with ⟨h1a, ha1, hlo1, hhi1⟩ | ⟨h1a, h1b, ha1, hlo1, hhi1⟩ |
    ⟨h1a, h1b, hlt1, ha1, hlo1, hhi1⟩ | ⟨h1a, h1b, heq1, hl1, ha1, hlo1, hhi1⟩ |
    ⟨h1a, h1b, heq1, hl1, ha1, hlo1, hhi1⟩ <;>
  rcases hb₂ with ⟨h2a, ha2, hlo2, hhi2⟩ | ⟨h2a, h2b, ha2, hlo2, hhi2⟩ |
    ⟨h2a, h2b, hlt2, ha2, hlo2, hhi2⟩ | ⟨h2a, h2b, heq2, hl2, ha2, hlo2, hhi2⟩ |
    ⟨h2a, h2b, heq2, hl2, ha2, hlo2, hhi2⟩ <;>
  first
  | exact PartitionState.ext (ha1.trans ha2.symm)
      (IntInterval.ext (hlo1.trans hlo2.symm) (hhi1.trans hhi2.symm))
  | contradiction
  | omega

private lemma partitionBody_le_order {α : Type u} [LinearOrder α] {n : ℕ}
    (t₀ : Fin n → α) (pivot : α) {l r : ℕ} :
    partitionBody t₀ pivot l r ≤ partitionOrder t₀ pivot l r := by
  rintro s₁ s₂ ⟨hs₁, hle, ia, ib, hia, hib, hbr⟩
  rcases hs₁ with ⟨hsub₁, hperm₁, hleft₁, hright₁⟩
  rcases IntInterval.mem_subintervalsOf_iff.mp hsub₁ with ⟨hlo₁, hhi₁⟩
  rcases hbr with ⟨hlt_a, harr, hlo2, hhi2⟩ | ⟨hge_a, hgt_b, harr, hlo2, hhi2⟩ |
    ⟨hge_a, hle_b, hlt_ab, harr, hlo2, hhi2⟩ | ⟨hge_a, hle_b, heq_ab, hl_a, harr, hlo2, hhi2⟩ |
    ⟨hge_a, hle_b, heq_ab, hl_a, harr, hlo2, hhi2⟩
  · refine ⟨⟨hsub₁, hperm₁, hleft₁, hright₁⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [IntInterval.mem_subintervalsOf_iff]; omega
    · rwa [harr]
    · intro i hil hi_lt
      rw [harr]
      by_cases hi : i = ia
      · subst hi; exact le_of_lt hlt_a
      · exact hleft₁ i hil (by have : i.val ≠ ia.val := fun h ↦ hi (Fin.ext h); omega)
    · intro i hi_gt hir
      rw [harr]
      exact hright₁ i (by omega) hir
    · exact supIntervalRel_iff.mpr ⟨by omega, by omega, Or.inl (by omega)⟩
  · refine ⟨⟨hsub₁, hperm₁, hleft₁, hright₁⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [IntInterval.mem_subintervalsOf_iff]; omega
    · rwa [harr]
    · intro i hil hi_lt
      rw [harr]
      exact hleft₁ i hil (by omega)
    · intro i hi_gt hir
      rw [harr]
      by_cases hi : i = ib
      · subst hi; exact le_of_lt hgt_b
      · exact hright₁ i (by have : i.val ≠ ib.val := fun h ↦ hi (Fin.ext h); omega) hir
    · exact supIntervalRel_iff.mpr ⟨by omega, by omega, Or.inr (by omega)⟩
  · have hia_in : l ≤ ia.val + 1 ∧ ia.val + 1 ≤ r := by omega
    have hib_in : l ≤ ib.val + 1 ∧ ib.val + 1 ≤ r := by omega
    refine ⟨⟨hsub₁, hperm₁, hleft₁, hright₁⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [IntInterval.mem_subintervalsOf_iff]; omega
    · rw [harr]
      exact isSlicePerm_trans (isSlicePerm_swap s₁.arr hia_in hib_in) hperm₁
    · intro i hil hi_lt
      rw [harr]
      change s₁.arr (Equiv.swap ia ib i) ≤ pivot
      by_cases hi : i = ia
      · subst hi
        rw [Equiv.swap_apply_left]
        exact le_of_not_gt hle_b
      · have hib_ne : i ≠ ib := fun h ↦ by subst h; omega
        rw [Equiv.swap_apply_of_ne_of_ne hi hib_ne]
        exact hleft₁ i hil (by have : i.val ≠ ia.val := fun h ↦ hi (Fin.ext h); omega)
    · intro i hi_gt hir
      rw [harr]
      change pivot ≤ s₁.arr (Equiv.swap ia ib i)
      by_cases hi : i = ib
      · subst hi
        rw [Equiv.swap_apply_right]
        exact le_of_not_gt hge_a
      · have hia_ne : i ≠ ia := fun h ↦ by subst h; omega
        rw [Equiv.swap_apply_of_ne_of_ne hia_ne hi]
        exact hright₁ i (by have : i.val ≠ ib.val := fun h ↦ hi (Fin.ext h); omega) hir
    · exact supIntervalRel_iff.mpr ⟨by omega, by omega, Or.inl (by omega)⟩
  · have hia_eq_ib : ia = ib := Fin.ext (by omega)
    have hval_le : s₁.arr ia ≤ pivot := by rw [hia_eq_ib]; exact le_of_not_gt hle_b
    refine ⟨⟨hsub₁, hperm₁, hleft₁, hright₁⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [IntInterval.mem_subintervalsOf_iff]; omega
    · rwa [harr]
    · intro i hil hi_lt
      rw [harr]
      by_cases hi : i = ia
      · subst hi; exact hval_le
      · exact hleft₁ i hil (by have : i.val ≠ ia.val := fun h ↦ hi (Fin.ext h); omega)
    · intro i hi_gt hir
      rw [harr]
      exact hright₁ i (by omega) hir
    · exact supIntervalRel_iff.mpr ⟨by omega, by omega, Or.inl (by omega)⟩
  · have hia_eq_ib : ia = ib := Fin.ext (by omega)
    have hval_ge : pivot ≤ s₁.arr ib := by rw [← hia_eq_ib]; exact le_of_not_gt hge_a
    refine ⟨⟨hsub₁, hperm₁, hleft₁, hright₁⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [IntInterval.mem_subintervalsOf_iff]; omega
    · rwa [harr]
    · intro i hil hi_lt
      rw [harr]
      exact hleft₁ i hil (by omega)
    · intro i hi_gt hir
      rw [harr]
      by_cases hi : i = ib
      · subst hi; exact hval_ge
      · exact hright₁ i (by have : i.val ≠ ib.val := fun h ↦ hi (Fin.ext h); omega) hir
    · exact supIntervalRel_iff.mpr ⟨by omega, by omega, Or.inr (by omega)⟩

private lemma partitionBody_seed {α : Type u} [LinearOrder α] {n : ℕ}
    (t₀ : Fin n → α) (pivot : α) {l r : ℕ} (hl : 1 ≤ l) (hrn : r ≤ n) :
    IsSeed (partitionBody t₀ pivot l r) (partitionOrder t₀ pivot l r) := by
  rw [isSeed_iff]
  refine ⟨partitionBody_le_order t₀ pivot, ?_⟩
  ext s₁
  constructor
  · rintro ⟨s₂, h⟩
    exact ⟨s₂, partitionBody_le_order t₀ pivot s₁ s₂ h⟩
  · rintro ⟨s₂, hs₁, _, hsup⟩
    have hle : s₁.interval.lo ≤ s₁.interval.hi := by
      have h1 := supIntervalRel_length_lt hsup
      have h2 := s₁.interval.length_coe
      omega
    rcases IntInterval.mem_subintervalsOf_iff.mp hs₁.1 with ⟨hlo₁, hhi₁⟩
    let ia : Fin n := ⟨(s₁.interval.lo - 1).toNat, by omega⟩
    let ib : Fin n := ⟨(s₁.interval.hi - 1).toNat, by omega⟩
    have hia : (ia.val : ℤ) + 1 = s₁.interval.lo := by dsimp only [ia]; omega
    have hib : (ib.val : ℤ) + 1 = s₁.interval.hi := by dsimp only [ib]; omega
    by_cases h1 : s₁.arr ia < pivot
    · exact ⟨⟨s₁.arr, ⟨s₁.interval.lo + 1, s₁.interval.hi, by omega⟩⟩,
        hs₁, hle, ia, ib, hia, hib, Or.inl ⟨h1, rfl, rfl, rfl⟩⟩
    · by_cases h2 : pivot < s₁.arr ib
      · exact ⟨⟨s₁.arr, ⟨s₁.interval.lo, s₁.interval.hi - 1, by omega⟩⟩,
          hs₁, hle, ia, ib, hia, hib, Or.inr (Or.inl ⟨h1, h2, rfl, rfl, rfl⟩)⟩
      · by_cases h3 : s₁.interval.lo < s₁.interval.hi
        · exact ⟨⟨s₁.arr ∘ Equiv.swap ia ib,
            ⟨s₁.interval.lo + 1, s₁.interval.hi - 1, by omega⟩⟩,
            hs₁, hle, ia, ib, hia, hib, Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, rfl, rfl, rfl⟩))⟩
        · have heq : s₁.interval.lo = s₁.interval.hi := by omega
          by_cases h4 : s₁.interval.lo = (l : ℤ)
          · exact ⟨⟨s₁.arr, ⟨s₁.interval.lo + 1, s₁.interval.hi, by omega⟩⟩,
              hs₁, hle, ia, ib, hia, hib,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, heq, h4, rfl, rfl, rfl⟩)))⟩
          · exact ⟨⟨s₁.arr, ⟨s₁.interval.lo, s₁.interval.hi - 1, by omega⟩⟩,
              hs₁, hle, ia, ib, hia, hib,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, heq, h4, rfl, rfl, rfl⟩)))⟩

/-- Repaired Quicksort Partition as a `NoetherianLoop` using `[SUPINTERVAL]` on any subinterval
`l..r` of `1..n` (§5.4). -/
def partitionLoop {α : Type u} [LinearOrder α] {n : ℕ} (t₀ : Fin n → α) (pivot : α)
    (l r : ℕ) (hl : 1 ≤ l) (hlr : l ≤ r + 1) (hrn : r ≤ n) :
    NoetherianLoop (PartitionState α n) where
  domain := partitionDomain t₀ pivot l r
  domain_nonempty :=
    ⟨⟨t₀, ⟨l, r, by omega⟩⟩,
      IntInterval.mem_subintervalsOf_iff.mpr ⟨le_rfl, le_rfl⟩,
      isSlicePerm_refl t₀ l r,
      fun _ h1 h2 ↦ by dsimp only at h2; omega,
      fun _ h1 h2 ↦ by dsimp only at h1; omega⟩
  order := {p | partitionOrder t₀ pivot l r p.1 p.2}
  order_mem := fun _ _ h ↦ ⟨h.1, h.2.1⟩
  order_strict :=
    { irrefl := fun s h ↦ isNoetherianOrder_supInterval.strict.irrefl s.interval h.2.2
      trans := fun s₁ s₂ s₃ h₁ h₂ ↦
        ⟨h₁.1, h₂.2.1,
          isNoetherianOrder_supInterval.strict.trans s₁.interval s₂.interval s₃.interval
            h₁.2.2 h₂.2.2⟩ }
  order_noetherian :=
    isNoetherian_subrel
      (isNoetherian_induced isNoetherianOrder_supInterval.noetherian PartitionState.interval)
      fun _ _ h ↦ h.2.2
  init := {p | p.2 = ⟨t₀, ⟨l, r, by omega⟩⟩}
  init_cod := by
    rintro s ⟨_, rfl⟩
    exact ⟨IntInterval.mem_subintervalsOf_iff.mpr ⟨le_rfl, le_rfl⟩,
      isSlicePerm_refl t₀ l r,
      fun _ h1 h2 ↦ by dsimp only at h2; omega,
      fun _ h1 h2 ↦ by dsimp only at h1; omega⟩
  body := {p | partitionBody t₀ pivot l r p.1 p.2}
  body_seed := partitionBody_seed t₀ pivot hl hrn

/-- Exit condition of `partitionLoop` (§5.4): `a = b + 1`. -/
theorem partitionLoop_exitCond_iff {α : Type u} [LinearOrder α] {n : ℕ} (t₀ : Fin n → α)
    (pivot : α) {l r : ℕ} (hl : 1 ≤ l) (hlr : l ≤ r + 1) (hrn : r ≤ n)
    {s : PartitionState α n} (hs : s ∈ partitionDomain t₀ pivot l r) :
    s ∈ (partitionLoop t₀ pivot l r hl hlr hrn).exitCond ↔
      s.interval.lo = s.interval.hi + 1 := by
  rw [(partitionLoop t₀ pivot l r hl hlr hrn).mem_exitCond_iff]
  change (s ∈ partitionDomain t₀ pivot l r ∧ ¬ ∃ s', partitionBody t₀ pivot l r s s') ↔
    s.interval.lo = s.interval.hi + 1
  constructor
  · rintro ⟨_, hnot⟩
    have hv := s.interval.valid
    by_contra hne
    have hle : s.interval.lo ≤ s.interval.hi := by omega
    have hdom : s ∈ Relation.dom (partitionOrder t₀ pivot l r) := by
      rcases IntInterval.mem_subintervalsOf_iff.mp hs.1 with ⟨hlo, hhi⟩
      -- Since `s` has a valid step in `partitionBody`, it is in `dom partitionBody`.
      let ia : Fin n := ⟨(s.interval.lo - 1).toNat, by omega⟩
      let ib : Fin n := ⟨(s.interval.hi - 1).toNat, by omega⟩
      have hia : (ia.val : ℤ) + 1 = s.interval.lo := by dsimp only [ia]; omega
      have hib : (ib.val : ℤ) + 1 = s.interval.hi := by dsimp only [ib]; omega
      have hstep : s ∈ Relation.dom (partitionBody t₀ pivot l r) := by
        by_cases h1 : s.arr ia < pivot
        · exact ⟨⟨s.arr, ⟨s.interval.lo + 1, s.interval.hi, by omega⟩⟩,
            hs, hle, ia, ib, hia, hib, Or.inl ⟨h1, rfl, rfl, rfl⟩⟩
        · by_cases h2 : pivot < s.arr ib
          · exact ⟨⟨s.arr, ⟨s.interval.lo, s.interval.hi - 1, by omega⟩⟩,
              hs, hle, ia, ib, hia, hib, Or.inr (Or.inl ⟨h1, h2, rfl, rfl, rfl⟩)⟩
          · by_cases h3 : s.interval.lo < s.interval.hi
            · exact ⟨⟨s.arr ∘ Equiv.swap ia ib,
                ⟨s.interval.lo + 1, s.interval.hi - 1, by omega⟩⟩,
                hs, hle, ia, ib, hia, hib,
                Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, rfl, rfl, rfl⟩))⟩
            · have heq : s.interval.lo = s.interval.hi := by omega
              by_cases h4 : s.interval.lo = (l : ℤ)
              · exact ⟨⟨s.arr, ⟨s.interval.lo + 1, s.interval.hi, by omega⟩⟩,
                  hs, hle, ia, ib, hia, hib,
                  Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, heq, h4, rfl, rfl, rfl⟩)))⟩
              · exact ⟨⟨s.arr, ⟨s.interval.lo, s.interval.hi - 1, by omega⟩⟩,
                  hs, hle, ia, ib, hia, hib,
                  Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, heq, h4, rfl, rfl, rfl⟩)))⟩
      exact (hnot hstep).elim
    rw [← (partitionBody_seed t₀ pivot hl hrn).dom_eq] at hdom
    exact hnot hdom
  · intro heq
    refine ⟨hs, ?_⟩
    rintro ⟨_, _, hle, _⟩
    omega

/-- Total correctness and uniqueness of `partitionLoop` (§5.4): terminates at a unique state `s`
with `a = b + 1`, `IsSlicePerm s.arr t₀ l r`, `t[l..a-1] ≤ pivot ≤ t[a..r]`, and therefore
`t[l..a-1] ≤ t[a..r]`. -/
theorem partitionLoop_total_correct {α : Type u} [LinearOrder α] {n : ℕ} (t₀ : Fin n → α)
    (pivot : α) {l r : ℕ} (hl : 1 ≤ l) (hlr : l ≤ r + 1) (hrn : r ≤ n)
    (s₀ : PartitionState α n) :
    (∃! s, (partitionLoop t₀ pivot l r hl hlr hrn).rel s₀ s) ∧
    ∀ s, (partitionLoop t₀ pivot l r hl hlr hrn).rel s₀ s →
      IsSlicePerm s.arr t₀ l r ∧
      s.interval.lo = s.interval.hi + 1 ∧
      (l : ℤ) ≤ s.interval.lo ∧ s.interval.lo ≤ (r : ℤ) + 1 ∧
      (∀ i : Fin n, l ≤ i.val + 1 → (i.val : ℤ) + 1 < s.interval.lo → s.arr i ≤ pivot) ∧
      (∀ i : Fin n, s.interval.lo ≤ (i.val : ℤ) + 1 → i.val + 1 ≤ r → pivot ≤ s.arr i) ∧
      (∀ i j : Fin n, l ≤ i.val + 1 → (i.val : ℤ) + 1 < s.interval.lo →
        s.interval.lo ≤ (j.val : ℤ) + 1 → j.val + 1 ≤ r → s.arr i ≤ s.arr j) := by
  let L := partitionLoop t₀ pivot l r hl hlr hrn
  have hdet : IsDeterministic L.rel := by
    apply L.rel_isDeterministic
    · rw [isDeterministic_iff]; intro _ _ _ h₁ h₂; exact h₁.trans h₂.symm
    · exact partitionBody_isDeterministic t₀ pivot l r
  have hpost : ∀ s, L.rel s₀ s →
      IsSlicePerm s.arr t₀ l r ∧
      s.interval.lo = s.interval.hi + 1 ∧
      (l : ℤ) ≤ s.interval.lo ∧ s.interval.lo ≤ (r : ℤ) + 1 ∧
      (∀ i : Fin n, l ≤ i.val + 1 → (i.val : ℤ) + 1 < s.interval.lo → s.arr i ≤ pivot) ∧
      (∀ i : Fin n, s.interval.lo ≤ (i.val : ℤ) + 1 → i.val + 1 ≤ r → pivot ≤ s.arr i) ∧
      (∀ i j : Fin n, l ≤ i.val + 1 → (i.val : ℤ) + 1 < s.interval.lo →
        s.interval.lo ≤ (j.val : ℤ) + 1 → j.val + 1 ≤ r → s.arr i ≤ s.arr j) := by
    intro s hs
    obtain ⟨_, _, _, _, hm_dom, _, hexit⟩ := L.correctness hs
    have heq := (partitionLoop_exitCond_iff t₀ pivot hl hlr hrn hm_dom).mp hexit
    rcases hm_dom with ⟨hsub, hperm, hleft, hright⟩
    rcases IntInterval.mem_subintervalsOf_iff.mp hsub with ⟨hlo, hhi⟩
    have hright' : ∀ i : Fin n, s.interval.lo ≤ (i.val : ℤ) + 1 → i.val + 1 ≤ r →
        pivot ≤ s.arr i :=
      fun i h1 h2 ↦ hright i (by omega) h2
    exact ⟨hperm, heq, hlo, by omega, hleft, hright',
      fun i j h1 h2 h3 h4 ↦ le_trans (hleft i h1 h2) (hright' j h3 h4)⟩
  obtain ⟨s, hs⟩ := L.termination ⟨⟨t₀, ⟨l, r, by omega⟩⟩, rfl⟩
  exact ⟨⟨s, hs, fun s' hs' ↦ isDeterministic_iff.mp hdet s₀ s' s hs' hs⟩, hpost⟩

/-- Strict non-empty split theorem for `partitionLoop`: when `l < r` and `pivot` occurs in
`t₀[l..r]`, the exit index `a = s.interval.lo` satisfies `l < a ≤ r`, so both `l..(a-1)` and
`a..r` are non-empty strict subintervals of `l..r`. -/
theorem partitionLoop_strict_split {α : Type u} [LinearOrder α] {n : ℕ} (t₀ : Fin n → α)
    (pivot : α) {l r : ℕ} (hl : 1 ≤ l) (hlr : l < r) (hrn : r ≤ n)
    (hpivot : ∃ k : Fin n, l ≤ k.val + 1 ∧ k.val + 1 ≤ r ∧ t₀ k = pivot)
    {s₀ s : PartitionState α n}
    (hs : (partitionLoop t₀ pivot l r hl (by omega) hrn).rel s₀ s) :
    (l : ℤ) < s.interval.lo ∧ s.interval.lo ≤ (r : ℤ) := by
  let L := partitionLoop t₀ pivot l r hl (by omega) hrn
  obtain ⟨x, rfl, hbm⟩ := L.rel_iff.mp hs
  have hreach := limit_le_reflTransGen L.bodyRel _ _ hbm
  obtain ⟨_, _, _, _, hm_dom, _, hexit⟩ := L.correctness hs
  have heq := (partitionLoop_exitCond_iff t₀ pivot hl (by omega) hrn hm_dom).mp hexit
  -- Invariant 1: while `a = l`, some element in `l..b` is `≤ pivot`.
  have hleft_inv : ∀ u : PartitionState α n,
      Relation.ReflTransGen (partitionBody t₀ pivot l r) ⟨t₀, ⟨l, r, by omega⟩⟩ u →
      u.interval.lo = (l : ℤ) →
      ∃ k : Fin n, l ≤ k.val + 1 ∧ (k.val : ℤ) + 1 ≤ u.interval.hi ∧ u.arr k ≤ pivot := by
    intro u hu
    induction hu with
    | refl =>
      intro _
      obtain ⟨k, hkl, hkr, htk⟩ := hpivot
      exact ⟨k, hkl, by dsimp only; omega, le_of_eq htk⟩
    | tail _ hstep ih =>
      intro hlo_eq
      rcases hstep with ⟨hs₁, _, ia, ib, hia, hib, hbr⟩
      have hlo₁ := (IntInterval.mem_subintervalsOf_iff.mp hs₁.1).1
      rcases hbr with ⟨_, _, hlo2, _⟩ | ⟨_, hgt_b, harr, hlo2, hhi2⟩ |
        ⟨_, _, _, _, hlo2, _⟩ | ⟨_, _, _, _, _, hlo2, _⟩ | ⟨_, _, _, hl_ne, _, hlo2, _⟩
      · omega
      · obtain ⟨k, hkl, hkb, htk⟩ := ih (by omega)
        have hkne : k ≠ ib := fun h ↦ by subst h; exact not_le_of_gt hgt_b htk
        have hkval : k.val ≠ ib.val := fun h ↦ hkne (Fin.ext h)
        exact ⟨k, hkl, by omega, by rw [harr]; exact htk⟩
      · omega
      · omega
      · exact absurd (by omega : _ = (l : ℤ)) hl_ne
  -- Invariant 2: while `b = r`, some element in `a..r` is `≥ pivot`.
  have hright_inv : ∀ u : PartitionState α n,
      Relation.ReflTransGen (partitionBody t₀ pivot l r) ⟨t₀, ⟨l, r, by omega⟩⟩ u →
      u.interval.hi = (r : ℤ) →
      ∃ k : Fin n, u.interval.lo ≤ (k.val : ℤ) + 1 ∧ k.val + 1 ≤ r ∧ pivot ≤ u.arr k := by
    intro u hu
    induction hu with
    | refl =>
      intro _
      obtain ⟨k, hkl, hkr, htk⟩ := hpivot
      exact ⟨k, by dsimp only; omega, hkr, le_of_eq htk.symm⟩
    | tail _ hstep ih =>
      intro hhi_eq
      rcases hstep with ⟨hs₁, _, ia, ib, hia, hib, hbr⟩
      have hhi₁ := (IntInterval.mem_subintervalsOf_iff.mp hs₁.1).2
      rcases hbr with ⟨hlt_a, harr, hlo2, hhi2⟩ | ⟨_, _, _, _, hhi2⟩ |
        ⟨_, _, _, _, _, hhi2⟩ | ⟨_, _, heq_ab, hl_a, _, _, hhi2⟩ | ⟨_, _, _, _, _, _, hhi2⟩
      · obtain ⟨k, hka, hkr, htk⟩ := ih (by omega)
        have hkne : k ≠ ia := fun h ↦ by subst h; exact not_le_of_gt hlt_a htk
        have hkval : k.val ≠ ia.val := fun h ↦ hkne (Fin.ext h)
        exact ⟨k, by omega, hkr, by rw [harr]; exact htk⟩
      · omega
      · omega
      · omega
      · omega
  rcases IntInterval.mem_subintervalsOf_iff.mp hm_dom.1 with ⟨hlo_ge, hhi_le⟩
  constructor
  · by_contra hnot
    have hlo_eq : s.interval.lo = (l : ℤ) := by omega
    obtain ⟨k, hkl, hkb, _⟩ := hleft_inv s hreach hlo_eq
    omega
  · by_contra hnot
    have hhi_eq : s.interval.hi = (r : ℤ) := by omega
    obtain ⟨k, hka, hkr, _⟩ := hright_inv s hreach hhi_eq
    omega

/-! ### Section 5.5: Lampsort (iterative Quicksort) -/

/-- Counterexample refuting the literal §5.5 choice of `[INTERVALMAX]` as the Noetherian order for
Lampsort: partitioning `1..2` in `{1..2, 3..4}` produces `{1..1, 2..2, 3..4}`, which has the exact
same maximum interval length `2`, so `intervalMaxRel` does not hold. -/
theorem lampsort_literal_intervalMax_counterexample :
    let I₁ : IntInterval := ⟨1, 2, by omega⟩
    let I₂ : IntInterval := ⟨3, 4, by omega⟩
    let J₁ : IntInterval := ⟨1, 1, by omega⟩
    let J₂ : IntInterval := ⟨2, 2, by omega⟩
    let S₁ : Finset IntInterval := {I₁, I₂}
    let S₂ : Finset IntInterval := {J₁, J₂, I₂}
    intervalMaxLen S₁ = 2 ∧ intervalMaxLen S₂ = 2 ∧ ¬ intervalMaxRel S₁ S₂ := by
  let I₁ : IntInterval := ⟨1, 2, by omega⟩
  let I₂ : IntInterval := ⟨3, 4, by omega⟩
  let J₁ : IntInterval := ⟨1, 1, by omega⟩
  let J₂ : IntInterval := ⟨2, 2, by omega⟩
  let S₁ : Finset IntInterval := {I₁, I₂}
  let S₂ : Finset IntInterval := {J₁, J₂, I₂}
  have hI₁ : I₁.length = 2 := by
    have h := I₁.length_coe; change (I₁.length : ℤ) = 2 + 1 - 1 at h; omega
  have hI₂ : I₂.length = 2 := by
    have h := I₂.length_coe; change (I₂.length : ℤ) = 4 + 1 - 3 at h; omega
  have hJ₁ : J₁.length = 1 := by
    have h := J₁.length_coe; change (J₁.length : ℤ) = 1 + 1 - 1 at h; omega
  have hJ₂ : J₂.length = 1 := by
    have h := J₂.length_coe; change (J₂.length : ℤ) = 2 + 1 - 2 at h; omega
  have h1 : intervalMaxLen S₁ = 2 := by
    rw [intervalMaxLen_eq]
    simp only [S₁, Finset.sup_insert, Finset.sup_singleton, hI₁, hI₂]
    rfl
  have h2 : intervalMaxLen S₂ = 2 := by
    rw [intervalMaxLen_eq]
    simp only [S₂, Finset.sup_insert, Finset.sup_singleton, hJ₁, hJ₂, hI₂]
    rfl
  refine ⟨h1, h2, ?_⟩
  rw [intervalMaxRel_iff, h1, h2]
  omega

/-- State of Lampsort (§5.5): current permuted array `arr` and set `parts` of disjoint non-empty
intervals covering `1..n`. -/
@[ext]
structure LampsortState (α : Type u) (n : ℕ) where
  /-- Current permuted array `t`. -/
  arr : Fin n → α
  /-- Active partition of `1..n` into non-empty subintervals. -/
  parts : Finset IntInterval

/-- Invariant predicate for a Lampsort partition (§5.5): every `I ∈ parts` is a non-empty
subinterval of `1..n`, distinct intervals are disjoint, their union covers `1..n`, and
`t[I] ≤ t[J]` whenever `I` lies strictly to the left of `J`. -/
def IsOrderedPartition {α : Type u} [LinearOrder α] {n : ℕ} (t : Fin n → α)
    (parts : Finset IntInterval) : Prop :=
  (∀ I ∈ parts, I ∈ IntInterval.SubintervalsOf 1 n ∧ 1 ≤ I.length) ∧
  (∀ I ∈ parts, ∀ J ∈ parts, I ≠ J → Disjoint I.toFinset J.toFinset) ∧
  parts.biUnion IntInterval.toFinset = (fullInterval n).toFinset ∧
  (∀ I ∈ parts, ∀ J ∈ parts, I.hi < J.lo →
    ∀ i j : Fin n, (i.val : ℤ) + 1 ∈ I.toFinset → (j.val : ℤ) + 1 ∈ J.toFinset → t i ≤ t j)

/-- State domain `X` for Lampsort (§5.5). -/
def lampsortDomain {α : Type u} [LinearOrder α] {n : ℕ} (t₀ : Fin n → α) :
    Set (LampsortState α n) :=
  {s | IsArrayPerm s.arr t₀ ∧ IsOrderedPartition s.arr s.parts}

private lemma orderedPartition_sum_length {α : Type u} [LinearOrder α] {n : ℕ}
    {t : Fin n → α} {parts : Finset IntInterval} (h : IsOrderedPartition t parts) :
    ∑ I ∈ parts, I.length = n := by
  have hdisj : Set.PairwiseDisjoint (parts : Set IntInterval) IntInterval.toFinset :=
    fun I hI J hJ hne ↦ h.2.1 I hI J hJ hne
  have hcard : (parts.biUnion IntInterval.toFinset).card =
      ∑ I ∈ parts, I.toFinset.card := Finset.card_biUnion hdisj
  rw [h.2.2.1, IntInterval.card_toFinset, fullInterval_length] at hcard
  have hlen : ∑ I ∈ parts, I.toFinset.card = ∑ I ∈ parts, I.length :=
    Finset.sum_congr rfl fun I _ ↦ IntInterval.card_toFinset I
  omega

private lemma orderedPartition_card_le {α : Type u} [LinearOrder α] {n : ℕ}
    {t : Fin n → α} {parts : Finset IntInterval} (h : IsOrderedPartition t parts) :
    parts.card ≤ n := by
  have hsum := orderedPartition_sum_length h
  have hle : parts.card = ∑ _I ∈ parts, 1 := by simp
  have h1 : ∑ _I ∈ parts, 1 ≤ ∑ I ∈ parts, I.length :=
    Finset.sum_le_sum fun I hI ↦ (h.1 I hI).2
  omega

private lemma orderedPartition_card_eq_iff {α : Type u} [LinearOrder α] {n : ℕ}
    {t : Fin n → α} {parts : Finset IntInterval} (h : IsOrderedPartition t parts) :
    parts.card = n ↔ ∀ I ∈ parts, I.length = 1 := by
  have hsum := orderedPartition_sum_length h
  constructor
  · intro hcard I hI
    have hge := (h.1 I hI).2
    by_contra hne
    have hgt : 2 ≤ I.length := by omega
    have hrest : (parts.erase I).card ≤ ∑ J ∈ parts.erase I, J.length := by
      calc (parts.erase I).card
          = ∑ _J ∈ parts.erase I, 1 := by simp
        _ ≤ ∑ J ∈ parts.erase I, J.length :=
            Finset.sum_le_sum fun J hJ ↦ (h.1 J (Finset.mem_of_mem_erase hJ)).2
    have hadd := Finset.add_sum_erase parts IntInterval.length hI
    have hcer := Finset.card_erase_of_mem hI
    have hpos : 1 ≤ parts.card := Finset.card_pos.mpr ⟨I, hI⟩
    omega
  · intro hall
    have h1 : ∑ I ∈ parts, I.length = ∑ _I ∈ parts, 1 :=
      Finset.sum_congr rfl fun I hI ↦ hall I hI
    have h2 : ∑ _I ∈ parts, (1 : ℕ) = parts.card := by simp
    omega

/-- Repaired Noetherian order for Lampsort (§5.5): `[INDUCED]` from `[INTGREATER]` via
`n - s.parts.card` (equivalently `∑ I ∈ s.parts, (I.length - 1)`), restricted to
`lampsortDomain t₀`. -/
def lampsortOrder {α : Type u} [LinearOrder α] {n : ℕ} (t₀ : Fin n → α)
    (s₁ s₂ : LampsortState α n) : Prop :=
  s₁ ∈ lampsortDomain t₀ ∧ s₂ ∈ lampsortDomain t₀ ∧ n - s₁.parts.card > n - s₂.parts.card

/-- Lampsort body (§5.5): selects an interval `I ∈ s₁.parts` of length `≥ 2`, invokes
`partitionLoop` (§5.4) on `I` to split `I` strictly into two non-empty adjacent subintervals
`I₁ = I.lo..(a-1)` and `I₂ = a..I.hi`, and replaces `I` by `{I₁, I₂}`. -/
def lampsortBody {α : Type u} [LinearOrder α] {n : ℕ} (t₀ : Fin n → α)
    (s₁ s₂ : LampsortState α n) : Prop :=
  s₁ ∈ lampsortDomain t₀ ∧
  ∃ I ∈ s₁.parts, 2 ≤ I.length ∧
    ∃ (l r : ℕ) (hl : 1 ≤ l) (hlr : l ≤ r + 1) (hrn : r ≤ n),
      (l : ℤ) = I.lo ∧ (r : ℤ) = I.hi ∧
      ∃ (pivot : α) (res : PartitionState α n),
        (partitionLoop s₁.arr pivot l r hl hlr hrn).rel ⟨s₁.arr, I⟩ res ∧
        ∃ (_ha_gt : I.lo < res.interval.lo) (_ha_le : res.interval.lo ≤ I.hi),
          s₂.arr = res.arr ∧
          s₂.parts =
            insert ⟨I.lo, res.interval.lo - 1, by omega⟩
              (insert ⟨res.interval.lo, I.hi, by omega⟩ (s₁.parts.erase I))

private lemma disjoint_intervals_lt_or_gt {I J : IntInterval}
    (hI : 1 ≤ I.length) (hJ : 1 ≤ J.length) (hdisj : Disjoint I.toFinset J.toFinset) :
    I.hi < J.lo ∨ J.hi < I.lo := by
  have hIlen := I.length_coe
  have hJlen := J.length_coe
  by_contra hnot
  push Not at hnot
  have hlo : max I.lo J.lo ≤ min I.hi J.hi := by omega
  let z : ℤ := max I.lo J.lo
  have hzI : z ∈ I.toFinset := (IntInterval.mem_toFinset_iff I).mpr ⟨le_max_left _ _, by omega⟩
  have hzJ : z ∈ J.toFinset := (IntInterval.mem_toFinset_iff J).mpr ⟨le_max_right _ _, by omega⟩
  exact Finset.disjoint_left.mp hdisj hzI hzJ

private lemma lampsortBody_step_mem {α : Type u} [LinearOrder α] {n : ℕ}
    {t₀ : Fin n → α} {s₁ s₂ : LampsortState α n} (h : lampsortBody t₀ s₁ s₂) :
    s₂ ∈ lampsortDomain t₀ ∧ s₂.parts.card = s₁.parts.card + 1 := by
  rcases h with ⟨⟨hperm₁, hsub₁, hdisj₁, hcov₁, hord₁⟩, I, hIin, hIlen2, l, r, hl, hlr, hrn,
    hl_eq, hr_eq, pivot, res, hres, ha_gt, ha_le, harr, hparts⟩
  have hpart := (partitionLoop_total_correct s₁.arr pivot hl hlr hrn ⟨s₁.arr, I⟩).2 res hres
  rcases hpart with ⟨hslice, _, _, _, _, _, hsplit_le⟩
  let I₁ : IntInterval := ⟨I.lo, res.interval.lo - 1, by omega⟩
  let I₂ : IntInterval := ⟨res.interval.lo, I.hi, by omega⟩
  have hIsub := (hsub₁ I hIin).1
  rcases IntInterval.mem_subintervalsOf_iff.mp hIsub with ⟨hIlo, hIhi⟩
  have hI₁_len : 1 ≤ I₁.length := by
    have h1 := I₁.length_coe
    change (I₁.length : ℤ) = (res.interval.lo - 1) + 1 - I.lo at h1
    omega
  have hI₂_len : 1 ≤ I₂.length := by
    have h2 := I₂.length_coe
    change (I₂.length : ℤ) = I.hi + 1 - res.interval.lo at h2
    omega
  have hI₁_sub : I₁.toFinset ⊆ I.toFinset := by
    intro z hz
    rw [IntInterval.mem_toFinset_iff] at hz ⊢
    dsimp only [I₁] at hz
    omega
  have hI₂_sub : I₂.toFinset ⊆ I.toFinset := by
    intro z hz
    rw [IntInterval.mem_toFinset_iff] at hz ⊢
    dsimp only [I₂] at hz
    omega
  have hI₁_I₂_disj : Disjoint I₁.toFinset I₂.toFinset := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [IntInterval.mem_toFinset_iff] at hz1 hz2
    dsimp only [I₁, I₂] at hz1 hz2
    omega
  have hI₁_ne_I₂ : I₁ ≠ I₂ := by
    intro heq
    have := congrArg IntInterval.lo heq
    dsimp only [I₁, I₂] at this
    omega
  have hI₁_not_er : I₁ ∉ s₁.parts.erase I := by
    intro hmem
    have hK_in := Finset.mem_of_mem_erase hmem
    have hK_ne := Finset.ne_of_mem_erase hmem
    have hdisj := hdisj₁ I₁ hK_in I hIin hK_ne
    have hz : I.lo ∈ I₁.toFinset :=
      (IntInterval.mem_toFinset_iff I₁).mpr ⟨le_rfl, by dsimp only [I₁]; omega⟩
    exact Finset.disjoint_left.mp hdisj hz (hI₁_sub hz)
  have hI₂_not_er : I₂ ∉ s₁.parts.erase I := by
    intro hmem
    have hK_in := Finset.mem_of_mem_erase hmem
    have hK_ne := Finset.ne_of_mem_erase hmem
    have hdisj := hdisj₁ I₂ hK_in I hIin hK_ne
    have hz : I.hi ∈ I₂.toFinset :=
      (IntInterval.mem_toFinset_iff I₂).mpr ⟨by dsimp only [I₂]; omega, le_rfl⟩
    exact Finset.disjoint_left.mp hdisj hz (hI₂_sub hz)
  have hcard : s₂.parts.card = s₁.parts.card + 1 := by
    rw [hparts, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hI₂_not_er,
      Finset.card_erase_of_mem hIin]
    · have := Finset.card_pos.mpr ⟨I, hIin⟩
      omega
    · intro hmem
      rcases Finset.mem_insert.mp hmem with heq | hmem'
      · exact hI₁_ne_I₂ heq
      · exact hI₁_not_er hmem'
  have hperm₂ : IsArrayPerm s₂.arr t₀ := by
    rw [harr]
    exact isArrayPerm_trans hslice.toArrayPerm hperm₁
  have hsub₂ : ∀ K ∈ s₂.parts, K ∈ IntInterval.SubintervalsOf 1 n ∧ 1 ≤ K.length := by
    intro K hK
    rw [hparts] at hK
    rcases Finset.mem_insert.mp hK with rfl | hK'
    · exact ⟨IntInterval.mem_subintervalsOf_iff.mpr ⟨by dsimp only [I₁]; omega,
        by dsimp only [I₁]; omega⟩, hI₁_len⟩
    · rcases Finset.mem_insert.mp hK' with rfl | hK''
      · exact ⟨IntInterval.mem_subintervalsOf_iff.mpr ⟨by dsimp only [I₂]; omega,
          by dsimp only [I₂]; omega⟩, hI₂_len⟩
      · exact hsub₁ K (Finset.mem_of_mem_erase hK'')
  have hdisj₂ : ∀ A ∈ s₂.parts, ∀ B ∈ s₂.parts, A ≠ B → Disjoint A.toFinset B.toFinset := by
    intro A hA B hB hne
    rw [hparts] at hA hB
    rcases Finset.mem_insert.mp hA with rfl | hA' <;>
    rcases Finset.mem_insert.mp hB with rfl | hB'
    · exact (hne rfl).elim
    · rcases Finset.mem_insert.mp hB' with rfl | hB''
      · exact hI₁_I₂_disj
      · exact (hdisj₁ I hIin B (Finset.mem_of_mem_erase hB'')
          (Finset.ne_of_mem_erase hB'').symm).mono_left hI₁_sub
    · rcases Finset.mem_insert.mp hA' with rfl | hA''
      · exact hI₁_I₂_disj.symm
      · exact (hdisj₁ A (Finset.mem_of_mem_erase hA'') I hIin
          (Finset.ne_of_mem_erase hA'')).mono_right hI₁_sub
    · rcases Finset.mem_insert.mp hA' with rfl | hA'' <;>
      rcases Finset.mem_insert.mp hB' with rfl | hB''
      · exact (hne rfl).elim
      · exact (hdisj₁ I hIin B (Finset.mem_of_mem_erase hB'')
          (Finset.ne_of_mem_erase hB'').symm).mono_left hI₂_sub
      · exact (hdisj₁ A (Finset.mem_of_mem_erase hA'') I hIin
          (Finset.ne_of_mem_erase hA'')).mono_right hI₂_sub
      · exact hdisj₁ A (Finset.mem_of_mem_erase hA'') B (Finset.mem_of_mem_erase hB'') hne
  have hcov₂ : s₂.parts.biUnion IntInterval.toFinset = (fullInterval n).toFinset := by
    rw [← hcov₁]
    ext z
    rw [hparts, Finset.biUnion_insert, Finset.biUnion_insert, Finset.mem_union, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_biUnion]
    constructor
    · rintro (hz1 | hz2 | ⟨K, hK, hzK⟩)
      · exact ⟨I, hIin, hI₁_sub hz1⟩
      · exact ⟨I, hIin, hI₂_sub hz2⟩
      · exact ⟨K, Finset.mem_of_mem_erase hK, hzK⟩
    · rintro ⟨K, hK, hzK⟩
      by_cases hKI : K = I
      · subst hKI
        rw [IntInterval.mem_toFinset_iff] at hzK
        by_cases hlt : z < res.interval.lo
        · exact Or.inl ((IntInterval.mem_toFinset_iff I₁).mpr ⟨hzK.1, by dsimp only [I₁]; omega⟩)
        · exact Or.inr (Or.inl ((IntInterval.mem_toFinset_iff I₂).mpr
            ⟨by dsimp only [I₂]; omega, hzK.2⟩))
      · exact Or.inr (Or.inr ⟨K, Finset.mem_erase.mpr ⟨hKI, hK⟩, hzK⟩)
  -- Helper: any element in `K ∈ erase I` is outside `l..r` and keeps its value under `hslice`.
  have houtside_eq : ∀ K ∈ s₁.parts.erase I, ∀ k : Fin n,
      (k.val : ℤ) + 1 ∈ K.toFinset → res.arr k = s₁.arr k := by
    intro K hK k hk
    apply hslice.eq_outside
    intro hlr_k
    have hkI : (k.val : ℤ) + 1 ∈ I.toFinset :=
      (IntInterval.mem_toFinset_iff I).mpr ⟨by omega, by omega⟩
    exact Finset.disjoint_left.mp
      (hdisj₁ K (Finset.mem_of_mem_erase hK) I hIin (Finset.ne_of_mem_erase hK)) hk hkI
  have hord₂ : ∀ A ∈ s₂.parts, ∀ B ∈ s₂.parts, A.hi < B.lo →
      ∀ i j : Fin n, (i.val : ℤ) + 1 ∈ A.toFinset → (j.val : ℤ) + 1 ∈ B.toFinset →
      s₂.arr i ≤ s₂.arr j := by
    intro A hA B hB hlt i j hi hj
    rw [harr]
    rw [hparts] at hA hB
    rcases Finset.mem_insert.mp hA with rfl | hA' <;>
    rcases Finset.mem_insert.mp hB with rfl | hB'
    · dsimp only [I₁] at hlt; omega
    · rcases Finset.mem_insert.mp hB' with rfl | hB''
      · rw [IntInterval.mem_toFinset_iff] at hi hj
        dsimp only [I₁, I₂] at hi hj
        exact hsplit_le i j (by omega) (by omega) (by omega) (by omega)
      · have hiI := hI₁_sub hi
        rw [IntInterval.mem_toFinset_iff] at hiI
        obtain ⟨i', hi'1, hi'2, hi'eq⟩ := hslice.mem_inside (i := i) ⟨by omega, by omega⟩
        rw [hi'eq, houtside_eq B hB'' j hj]
        have hIB : I.hi < B.lo := by
          rcases disjoint_intervals_lt_or_gt (hsub₁ I hIin).2
            (hsub₁ B (Finset.mem_of_mem_erase hB'')).2
            (hdisj₁ I hIin B (Finset.mem_of_mem_erase hB'')
              (Finset.ne_of_mem_erase hB'').symm) with h1 | h2
          · exact h1
          · have := (hsub₁ B (Finset.mem_of_mem_erase hB'')).2
            have := B.length_coe
            dsimp only [I₁] at hlt
            omega
        exact hord₁ I hIin B (Finset.mem_of_mem_erase hB'') hIB i' j
          ((IntInterval.mem_toFinset_iff I).mpr ⟨by omega, by omega⟩) hj
    · rcases Finset.mem_insert.mp hA' with rfl | hA''
      · dsimp only [I₁, I₂] at hlt; omega
      · have hjI := hI₁_sub hj
        rw [IntInterval.mem_toFinset_iff] at hjI
        obtain ⟨j', hj'1, hj'2, hj'eq⟩ := hslice.mem_inside (i := j) ⟨by omega, by omega⟩
        rw [houtside_eq A hA'' i hi, hj'eq]
        have hAI : A.hi < I.lo := by dsimp only [I₁] at hlt; exact hlt
        exact hord₁ A (Finset.mem_of_mem_erase hA'') I hIin hAI i j' hi
          ((IntInterval.mem_toFinset_iff I).mpr ⟨by omega, by omega⟩)
    · rcases Finset.mem_insert.mp hA' with rfl | hA'' <;>
      rcases Finset.mem_insert.mp hB' with rfl | hB''
      · dsimp only [I₂] at hlt; omega
      · have hiI := hI₂_sub hi
        rw [IntInterval.mem_toFinset_iff] at hiI
        obtain ⟨i', hi'1, hi'2, hi'eq⟩ := hslice.mem_inside (i := i) ⟨by omega, by omega⟩
        rw [hi'eq, houtside_eq B hB'' j hj]
        have hIB : I.hi < B.lo := by dsimp only [I₂] at hlt; exact hlt
        exact hord₁ I hIin B (Finset.mem_of_mem_erase hB'') hIB i' j
          ((IntInterval.mem_toFinset_iff I).mpr ⟨by omega, by omega⟩) hj
      · have hjI := hI₂_sub hj
        rw [IntInterval.mem_toFinset_iff] at hjI
        obtain ⟨j', hj'1, hj'2, hj'eq⟩ := hslice.mem_inside (i := j) ⟨by omega, by omega⟩
        rw [houtside_eq A hA'' i hi, hj'eq]
        have hAI : A.hi < I.lo := by
          rcases disjoint_intervals_lt_or_gt (hsub₁ A (Finset.mem_of_mem_erase hA'')).2
            (hsub₁ I hIin).2
            (hdisj₁ A (Finset.mem_of_mem_erase hA'') I hIin (Finset.ne_of_mem_erase hA'')) with
            h1 | h2
          · exact h1
          · have := (hsub₁ A (Finset.mem_of_mem_erase hA'')).2
            have := A.length_coe
            dsimp only [I₂] at hlt
            omega
        exact hord₁ A (Finset.mem_of_mem_erase hA'') I hIin hAI i j' hi
          ((IntInterval.mem_toFinset_iff I).mpr ⟨by omega, by omega⟩)
      · rw [houtside_eq A hA'' i hi, houtside_eq B hB'' j hj]
        exact hord₁ A (Finset.mem_of_mem_erase hA'') B (Finset.mem_of_mem_erase hB'') hlt i j hi hj
  exact ⟨⟨hperm₂, hsub₂, hdisj₂, hcov₂, hord₂⟩, hcard⟩

private lemma lampsortBody_seed {α : Type u} [LinearOrder α] {n : ℕ} (t₀ : Fin n → α) :
    IsSeed (lampsortBody t₀) (lampsortOrder t₀) := by
  rw [isSeed_iff]
  refine ⟨?_, ?_⟩
  · intro s₁ s₂ h
    obtain ⟨hs₂, hcard⟩ := lampsortBody_step_mem h
    have hle₂ := orderedPartition_card_le hs₂.2
    exact ⟨h.1, hs₂, by omega⟩
  · ext s₁
    constructor
    · rintro ⟨s₂, h⟩
      obtain ⟨hs₂, hcard⟩ := lampsortBody_step_mem h
      have hle₂ := orderedPartition_card_le hs₂.2
      exact ⟨s₂, h.1, hs₂, by omega⟩
    · rintro ⟨s₂, hs₁, hs₂, hgt⟩
      have hle₁ := orderedPartition_card_le hs₁.2
      have hne : s₁.parts.card ≠ n := by omega
      have hnotall : ¬ ∀ I ∈ s₁.parts, I.length = 1 :=
        mt (orderedPartition_card_eq_iff hs₁.2).mpr hne
      push Not at hnotall
      obtain ⟨I, hIin, hIlen_ne1⟩ := hnotall
      have hIlen1 := (hs₁.2.1 I hIin).2
      have hIlen2 : 2 ≤ I.length := by omega
      have hIcoe := I.length_coe
      rcases IntInterval.mem_subintervalsOf_iff.mp (hs₁.2.1 I hIin).1 with ⟨hIlo, hIhi⟩
      let l : ℕ := I.lo.toNat
      let r : ℕ := I.hi.toNat
      have hl : 1 ≤ l := by dsimp only [l]; omega
      have hlr : l < r := by dsimp only [l, r]; omega
      have hrn : r ≤ n := by dsimp only [r]; omega
      have hl_eq : (l : ℤ) = I.lo := by dsimp only [l]; omega
      have hr_eq : (r : ℤ) = I.hi := by dsimp only [r]; omega
      let k₀ : Fin n := ⟨l - 1, by omega⟩
      let pivot : α := s₁.arr k₀
      obtain ⟨⟨res, hres, _⟩, _⟩ :=
        partitionLoop_total_correct s₁.arr pivot hl (by omega) hrn ⟨s₁.arr, I⟩
      have hsplit := partitionLoop_strict_split s₁.arr pivot hl hlr hrn
        ⟨k₀, by dsimp only [k₀]; omega, by dsimp only [k₀]; omega, rfl⟩ hres
      let s₂' : LampsortState α n := {
        arr := res.arr
        parts := insert ⟨I.lo, res.interval.lo - 1, by omega⟩
          (insert ⟨res.interval.lo, I.hi, by omega⟩ (s₁.parts.erase I))
      }
      exact ⟨s₂', hs₁, I, hIin, hIlen2, l, r, hl, by omega, hrn, hl_eq, hr_eq,
        pivot, res, hres, by omega, by omega, rfl, rfl⟩

/-- Initial interval partition for Lampsort (§5.5): `{1..n}` when `n ≥ 1`, and `∅` when `n = 0`.
-/
def lampsortInitParts (n : ℕ) : Finset IntInterval :=
  if n = 0 then ∅ else {fullInterval n}

private lemma lampsortInit_mem {α : Type u} [LinearOrder α] {n : ℕ} (t₀ : Fin n → α) :
    (⟨t₀, lampsortInitParts n⟩ : LampsortState α n) ∈ lampsortDomain t₀ := by
  refine ⟨isArrayPerm_refl t₀, ?_, ?_, ?_, ?_⟩
  · intro I hI
    by_cases hn : n = 0
    · simp only [lampsortInitParts, hn, ↓reduceIte, Finset.notMem_empty] at hI
    · simp only [lampsortInitParts, hn, ↓reduceIte, Finset.mem_singleton] at hI
      subst hI
      exact ⟨fullInterval_mem_subintervalsOf n, by rw [fullInterval_length]; omega⟩
  · intro I hI J hJ hne
    by_cases hn : n = 0
    · simp only [lampsortInitParts, hn, ↓reduceIte, Finset.notMem_empty] at hI
    · simp only [lampsortInitParts, hn, ↓reduceIte, Finset.mem_singleton] at hI hJ
      exact (hne (hI.trans hJ.symm)).elim
  · by_cases hn : n = 0
    · subst hn
      simp only [lampsortInitParts, ↓reduceIte, Finset.biUnion_empty]
      exact ((IntInterval.toFinset_eq_empty_iff (fullInterval 0)).mpr (fullInterval_length 0)).symm
    · simp only [lampsortInitParts, hn, ↓reduceIte, Finset.singleton_biUnion]
  · intro I hI J hJ hlt
    by_cases hn : n = 0
    · simp only [lampsortInitParts, hn, ↓reduceIte, Finset.notMem_empty] at hI
    · simp only [lampsortInitParts, hn, ↓reduceIte, Finset.mem_singleton] at hI hJ
      subst hI hJ
      have hlen := (fullInterval n).length_coe
      have := fullInterval_length n
      omega

/-- Lampsort (iterative Quicksort) as a `NoetherianLoop` using the repaired order
`n - s.parts.card` (`[INDUCED]` + `[INTGREATER]`) and invoking `partitionLoop` (§5.5). -/
def lampsortLoop {α : Type u} [LinearOrder α] {n : ℕ} (t₀ : Fin n → α) :
    NoetherianLoop (LampsortState α n) where
  domain := lampsortDomain t₀
  domain_nonempty := ⟨⟨t₀, lampsortInitParts n⟩, lampsortInit_mem t₀⟩
  order := {p | lampsortOrder t₀ p.1 p.2}
  order_mem := fun _ _ h ↦ ⟨h.1, h.2.1⟩
  order_strict :=
    { irrefl := fun _ h ↦ lt_irrefl _ h.2.2
      trans := fun _ _ _ h₁ h₂ ↦ ⟨h₁.1, h₂.2.1, lt_trans h₂.2.2 h₁.2.2⟩ }
  order_noetherian :=
    isNoetherian_subrel
      (isNoetherian_induced Nat.lt_wfRel.wf (fun s : LampsortState α n ↦ n - s.parts.card))
      fun _ _ h ↦ h.2.2
  init := {p | p.2 = ⟨t₀, lampsortInitParts n⟩}
  init_cod := by rintro s ⟨_, rfl⟩; exact lampsortInit_mem t₀
  body := {p | lampsortBody t₀ p.1 p.2}
  body_seed := lampsortBody_seed t₀

/-- Exit condition of Lampsort (§5.5): all intervals in `s.parts` have length `≤ 1` (equivalently
length `1`). -/
theorem lampsortLoop_exitCond_iff {α : Type u} [LinearOrder α] {n : ℕ} (t₀ : Fin n → α)
    {s : LampsortState α n} (hs : s ∈ lampsortDomain t₀) :
    s ∈ (lampsortLoop t₀).exitCond ↔ ∀ I ∈ s.parts, I.length ≤ 1 := by
  rw [(lampsortLoop t₀).mem_exitCond_iff]
  change (s ∈ lampsortDomain t₀ ∧ ¬ ∃ s', lampsortBody t₀ s s') ↔ ∀ I ∈ s.parts, I.length ≤ 1
  constructor
  · rintro ⟨_, hnot⟩ I hI
    by_contra hgt
    have hIlen2 : 2 ≤ I.length := by omega
    have hIcoe := I.length_coe
    rcases IntInterval.mem_subintervalsOf_iff.mp (hs.2.1 I hI).1 with ⟨hIlo, hIhi⟩
    let l : ℕ := I.lo.toNat
    let r : ℕ := I.hi.toNat
    have hl : 1 ≤ l := by dsimp only [l]; omega
    have hlr : l < r := by dsimp only [l, r]; omega
    have hrn : r ≤ n := by dsimp only [r]; omega
    have hl_eq : (l : ℤ) = I.lo := by dsimp only [l]; omega
    have hr_eq : (r : ℤ) = I.hi := by dsimp only [r]; omega
    let k₀ : Fin n := ⟨l - 1, by omega⟩
    let pivot : α := s.arr k₀
    obtain ⟨⟨res, hres, _⟩, _⟩ :=
      partitionLoop_total_correct s.arr pivot hl (by omega) hrn ⟨s.arr, I⟩
    have hsplit := partitionLoop_strict_split s.arr pivot hl hlr hrn
      ⟨k₀, by dsimp only [k₀]; omega, by dsimp only [k₀]; omega, rfl⟩ hres
    exact hnot ⟨⟨res.arr, insert ⟨I.lo, res.interval.lo - 1, by omega⟩
        (insert ⟨res.interval.lo, I.hi, by omega⟩ (s.parts.erase I))⟩,
      hs, I, hI, hIlen2, l, r, hl, by omega, hrn, hl_eq, hr_eq,
      pivot, res, hres, by omega, by omega, rfl, rfl⟩
  · intro hall
    refine ⟨hs, ?_⟩
    rintro ⟨_, _, I, hI, h2, _⟩
    have := hall I hI
    omega

/-- Total correctness of Lampsort (§5.5): from any starting state, Lampsort terminates and yields
an array `s.arr` that is a permutation of `t₀` and sorted (`Monotone s.arr`). -/
theorem lampsortLoop_total_correct {α : Type u} [LinearOrder α] {n : ℕ} (t₀ : Fin n → α)
    (s₀ : LampsortState α n) :
    (∃ s, (lampsortLoop t₀).rel s₀ s) ∧
    ∀ s, (lampsortLoop t₀).rel s₀ s → IsArrayPerm s.arr t₀ ∧ Monotone s.arr := by
  refine ⟨(lampsortLoop t₀).termination ⟨⟨t₀, lampsortInitParts n⟩, rfl⟩, fun s hs ↦ ?_⟩
  obtain ⟨_, _, _, _, hm_dom, _, hexit⟩ := (lampsortLoop t₀).correctness hs
  have hall := (lampsortLoop_exitCond_iff t₀ hm_dom).mp hexit
  refine ⟨hm_dom.1, fun i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hi_cov : (i.val : ℤ) + 1 ∈ s.parts.biUnion IntInterval.toFinset := by
      rw [hm_dom.2.2.2.1, mem_fullInterval_toFinset_iff]
      omega
    have hj_cov : (j.val : ℤ) + 1 ∈ s.parts.biUnion IntInterval.toFinset := by
      rw [hm_dom.2.2.2.1, mem_fullInterval_toFinset_iff]
      omega
    obtain ⟨I, hIin, hiI⟩ := Finset.mem_biUnion.mp hi_cov
    obtain ⟨J, hJin, hjJ⟩ := Finset.mem_biUnion.mp hj_cov
    have hIlen1 := hall I hIin
    have hJlen1 := hall J hJin
    have hIcoe := I.length_coe
    have hJcoe := J.length_coe
    have hiI' := (IntInterval.mem_toFinset_iff I).mp hiI
    have hjJ' := (IntInterval.mem_toFinset_iff J).mp hjJ
    have hIJ : I.hi < J.lo := by
      have : i.val < j.val := hlt
      omega
    exact hm_dom.2.2.2.2 I hIin J hJin hIJ i j hiI hjJ

/-- Concrete unsorted array `[3, 1, 2]` for the Lampsort non-vacuity witness (§5.5). -/
def unsortedArray312 (i : Fin 3) : ℕ :=
  match i.val with
  | 0 => 3
  | 1 => 1
  | _ => 2

/-- Non-vacuity witness for Lampsort (§5.5): running `lampsortLoop` on `[3, 1, 2]` terminates
with a sorted permutation of `[3, 1, 2]` equal to `[1, 2, 3]`. -/
theorem lampsort_witness_312 :
    ∃ s : LampsortState ℕ 3,
      (lampsortLoop unsortedArray312).rel ⟨unsortedArray312, ∅⟩ s ∧
      s.arr 0 = 1 ∧ s.arr 1 = 2 ∧ s.arr 2 = 3 := by
  obtain ⟨⟨s, hs⟩, hpost⟩ :=
    lampsortLoop_total_correct unsortedArray312 ⟨unsortedArray312, ∅⟩
  obtain ⟨⟨σ, hσ⟩, hmono⟩ := hpost s hs
  have h0 : s.arr 0 ≤ s.arr 1 := hmono (by decide)
  have h1 : s.arr 1 ≤ s.arr 2 := hmono (by decide)
  have hmem : ∀ v : ℕ, (∃ i : Fin 3, s.arr i = v) ↔ (∃ j : Fin 3, unsortedArray312 j = v) := by
    intro v
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨σ i, (hσ i).symm⟩
    · rintro ⟨j, rfl⟩; exact ⟨σ.symm j, by rw [hσ (σ.symm j), Equiv.apply_symm_apply]⟩
  have hval : ∀ i : Fin 3, s.arr i = 1 ∨ s.arr i = 2 ∨ s.arr i = 3 := by
    intro i
    rw [hσ i]
    rcases σ i with ⟨k, hk⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [unsortedArray312]
  have has1 : ∃ i : Fin 3, s.arr i = 1 := (hmem 1).mpr ⟨1, rfl⟩
  have has2 : ∃ i : Fin 3, s.arr i = 2 := (hmem 2).mpr ⟨2, rfl⟩
  have has3 : ∃ i : Fin 3, s.arr i = 3 := (hmem 3).mpr ⟨0, rfl⟩
  have hv0 := hval 0
  have hv1 := hval 1
  have hv2 := hval 2
  have hs0 : s.arr 0 = 1 := by
    obtain ⟨⟨i, hi⟩, hsi⟩ := has1
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact hsi
    · change s.arr 1 = 1 at hsi; omega
    · change s.arr 2 = 1 at hsi; omega
  have hs2 : s.arr 2 = 3 := by
    obtain ⟨⟨i, hi⟩, hsi⟩ := has3
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · change s.arr 0 = 3 at hsi; omega
    · change s.arr 1 = 3 at hsi; omega
    · exact hsi
  have hs1 : s.arr 1 = 2 := by
    obtain ⟨⟨i, hi⟩, hsi⟩ := has2
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · change s.arr 0 = 2 at hsi; omega
    · exact hsi
    · change s.arr 2 = 2 at hsi; omega
  exact ⟨s, hs, hs0, hs1, hs2⟩

end Papers.arxiv_2504_08126

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljuben Mutafchiev, "A note on the
   distribution of the sum of lengths of the initial longest increasing sequences in cycles of
   random permutations", arXiv:2509.26129, https://arxiv.org/abs/2509.26129. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26129.Defs
public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Mathlib.Order.Partition.Finpartition

import TauCeti.GroupTheory.Perm.Partition

/-!
# Cycle Decomposition and Cycle ILIS Statistics

This module formalizes the full cycle decomposition $C_n(\sigma)$ (including fixed points as
singleton sets, built from `Equiv.Perm.cycleOrbit` via `cycleFinsets σ` and `orbitFinpartition σ`)
and the associated cycle ILIS statistics $\mathcal{L}_n(\sigma)$ (`maxCycleIlis`) and
$s_n(\sigma)$ (`sumCycleIlis`).

## Main declarations

- `Papers.arxiv_2509_26129.cycleFinsets`, `Papers.arxiv_2509_26129.orbitFinpartition`,
  `Papers.arxiv_2509_26129.cycleFinsetsEquivQuotient`
- `Papers.arxiv_2509_26129.cycleMin`, `Papers.arxiv_2509_26129.cycleWord`,
  `Papers.arxiv_2509_26129.cycleIlis`
- `Papers.arxiv_2509_26129.maxCycleIlis`, `Papers.arxiv_2509_26129.sumCycleIlis`

## Source correspondence

Section 1 of `IIS_rand_perm.tex` (`arXiv:2509.26129v1`):
- Cycle decomposition $C_n(\sigma)$, cycle ILIS $l(c)$, $\mathcal{L}_n(\sigma)$, and `\label{s}`.

## Formalization Notes

None.
-/

public section

open scoped Nat

namespace Papers.arxiv_2509_26129

section Cycles

/-- The vertex-support finsets of all cycles in $C_n(\sigma)$, including fixed points as singleton
finsets `{x}`, defined as the image of `Equiv.Perm.cycleOrbit σ`. -/
noncomputable def cycleFinsets {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
  Finset.univ.image σ.cycleOrbit

theorem cycleFinsets_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    cycleFinsets σ = Finset.univ.image σ.cycleOrbit := by
  rfl

/-- The cardinality of `cycleFinsets σ` equals `Equiv.Perm.totalCycleCount σ`. -/
theorem card_cycleFinsets_eq_totalCycleCount {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (cycleFinsets σ).card = σ.totalCycleCount :=
  σ.totalCycleCount_def.symm

theorem mem_cycleFinsets_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (B : Finset (Fin n)) :
    B ∈ cycleFinsets σ ↔
      ∃ x : Fin n, ∀ y : Fin n, y ∈ B ↔ σ.SameCycle x y := by
  rw [cycleFinsets_def, Finset.mem_image]
  constructor
  · rintro ⟨x, _, rfl⟩
    exact ⟨x, fun y ↦ σ.mem_cycleOrbit_iff⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, Finset.mem_univ x, ?_⟩
    ext y
    exact σ.mem_cycleOrbit_iff.trans (hx y).symm

/-- Every cycle orbit `σ.cycleOrbit x` belongs to `cycleFinsets σ`. -/
theorem cycleOrbit_mem_cycleFinsets {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    σ.cycleOrbit x ∈ cycleFinsets σ :=
  Finset.mem_image_of_mem _ (Finset.mem_univ x)

/-- Every cycle finset in `cycleFinsets σ` is nonempty. -/
theorem cycleFinsets_nonempty_mem {n : ℕ} (σ : Equiv.Perm (Fin n))
    {B : Finset (Fin n)} (hB : B ∈ cycleFinsets σ) : B.Nonempty := by
  obtain ⟨x, hx⟩ := (mem_cycleFinsets_iff σ B).mp hB
  exact ⟨x, (hx x).mpr (Equiv.Perm.SameCycle.refl σ x)⟩

theorem mem_cycleFinsets_apply_mem_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    {B : Finset (Fin n)} (hB : B ∈ cycleFinsets σ) (y : Fin n) :
    σ y ∈ B ↔ y ∈ B := by
  obtain ⟨x, hx⟩ := (mem_cycleFinsets_iff σ B).mp hB
  rw [hx, hx, Equiv.Perm.sameCycle_apply_right]

/-- Distinct cycle finsets of `σ` are pairwise disjoint. -/
theorem cycleFinsets_pairwiseDisjoint {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (cycleFinsets σ : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro B₁ hB₁ B₂ hB₂ hne
  change Disjoint B₁ B₂
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  obtain ⟨x₁, hx₁⟩ := (mem_cycleFinsets_iff σ B₁).mp hB₁
  obtain ⟨x₂, hx₂⟩ := (mem_cycleFinsets_iff σ B₂).mp hB₂
  apply hne
  ext z
  rw [hx₁ z, hx₂ z]
  have h12 : σ.SameCycle x₁ x₂ := ((hx₁ y).mp hy₁).trans ((hx₂ y).mp hy₂).symm
  exact ⟨fun h ↦ h12.symm.trans h, fun h ↦ h12.trans h⟩

/-- The union of all cycle finsets of `σ` is `Finset.univ`. -/
theorem biUnion_cycleFinsets {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (cycleFinsets σ).biUnion id = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨σ.cycleOrbit x, cycleOrbit_mem_cycleFinsets σ x, σ.self_mem_cycleOrbit x⟩

/-- Canonical `Finpartition` of `Finset.univ : Finset (Fin n)` induced by the full cycle
decomposition $C_n(\sigma)$ (including fixed points). -/
noncomputable def orbitFinpartition {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Finpartition (Finset.univ : Finset (Fin n)) where
  parts := cycleFinsets σ
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    exact cycleFinsets_pairwiseDisjoint σ
  sup_parts := by
    simpa [Finset.sup_eq_biUnion] using biUnion_cycleFinsets σ
  bot_notMem := fun hbot ↦ by
    obtain ⟨x, hx⟩ := cycleFinsets_nonempty_mem σ hbot
    exact Finset.notMem_empty x hx

@[simp]
theorem parts_orbitFinpartition {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (orbitFinpartition σ).parts = cycleFinsets σ := by
  rfl

/-- Canonical bijection between `cycleFinsets σ` and `Quotient (Equiv.Perm.SameCycle.setoid σ)`. -/
noncomputable def cycleFinsetsEquivQuotient {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    {B : Finset (Fin n) // B ∈ cycleFinsets σ} ≃ Quotient (Equiv.Perm.SameCycle.setoid σ) where
  toFun B := Quotient.mk (Equiv.Perm.SameCycle.setoid σ)
    (cycleFinsets_nonempty_mem σ B.2).choose
  invFun c := ⟨Quotient.liftOn c σ.cycleOrbit fun _ _ hxy ↦
    (Equiv.Perm.cycleOrbit_eq_iff_sameCycle).mpr hxy, by
    induction c using Quotient.inductionOn with
    | _ x => exact cycleOrbit_mem_cycleFinsets σ x⟩
  left_inv B := by
    ext z
    have hx := (cycleFinsets_nonempty_mem σ B.2).choose_spec
    obtain ⟨w, hw⟩ := (mem_cycleFinsets_iff σ B.1).mp B.2
    simp only [Quotient.liftOn_mk, Equiv.Perm.mem_cycleOrbit_iff, hw]
    have hwx : σ.SameCycle w (cycleFinsets_nonempty_mem σ B.2).choose := (hw _).mp hx
    exact ⟨fun h ↦ hwx.trans h, fun h ↦ hwx.symm.trans h⟩
  right_inv c := by
    induction c using Quotient.inductionOn with
    | _ x =>
      simp only [Quotient.liftOn_mk, Quotient.eq]
      have hx := (cycleFinsets_nonempty_mem σ (cycleOrbit_mem_cycleFinsets σ x)).choose_spec
      rw [Equiv.Perm.mem_cycleOrbit_iff] at hx
      exact hx.symm

/-- Canonical minimum element of a nonempty cycle finset `B`. -/
def cycleMin {n : ℕ} (B : Finset (Fin n)) (hB : B.Nonempty) : Fin n :=
  B.min' hB

theorem cycleMin_def {n : ℕ} (B : Finset (Fin n)) (hB : B.Nonempty) :
    cycleMin B hB = B.min' hB := by
  rfl

@[simp]
theorem cycleMin_singleton {n : ℕ} (x : Fin n) (hB : ({x} : Finset (Fin n)).Nonempty) :
    cycleMin ({x} : Finset (Fin n)) hB = x := by
  rw [cycleMin_def, Finset.min'_singleton]

theorem le_cycleMin_iff {n : ℕ} (B : Finset (Fin n)) (hB : B.Nonempty) (a : Fin n) :
    a ≤ cycleMin B hB ↔ ∀ x ∈ B, a ≤ x := by
  rw [cycleMin_def, Finset.le_min'_iff]

/-- The minimum element `cycleMin B hB` belongs to `B`. -/
theorem cycleMin_mem {n : ℕ} (B : Finset (Fin n)) (hB : B.Nonempty) :
    cycleMin B hB ∈ B := by
  rw [cycleMin_def]
  exact Finset.min'_mem B hB

/-- `cycleMin B hB` is less than or equal to every element of `B`. -/
theorem cycleMin_le_of_mem {n : ℕ} {B : Finset (Fin n)} (hB : B.Nonempty)
    {x : Fin n} (hx : x ∈ B) : cycleMin B hB ≤ x := by
  rw [cycleMin_def]
  exact Finset.min'_le B x hx

/-- Each cycle `B` written as a linear word starting from its minimum element and iterating `σ`
(returning `[]` when `B = ∅`). -/
def cycleWord {n : ℕ} (σ : Equiv.Perm (Fin n)) (B : Finset (Fin n)) : List (Fin n) :=
  if hB : B.Nonempty then
    List.ofFn fun i : Fin B.card ↦ (σ ^ i.1) (cycleMin B hB)
  else
    []

/-- Explicit formula for `cycleWord σ B` when `B` is nonempty. -/
theorem cycleWord_of_nonempty {n : ℕ} (σ : Equiv.Perm (Fin n)) {B : Finset (Fin n)}
    (hB : B.Nonempty) :
    cycleWord σ B = List.ofFn fun i : Fin B.card ↦ (σ ^ i.1) (cycleMin B hB) := by
  rw [cycleWord, dite_eq_left hB]

@[simp]
theorem cycleWord_empty {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    cycleWord σ (∅ : Finset (Fin n)) = [] := by
  rw [cycleWord, dite_eq_right (by simp)]

@[simp]
theorem length_cycleWord {n : ℕ} (σ : Equiv.Perm (Fin n)) (B : Finset (Fin n)) :
    (cycleWord σ B).length = B.card := by
  by_cases hB : B.Nonempty
  · rw [cycleWord_of_nonempty σ hB, List.length_ofFn]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, cycleWord_empty, Finset.card_empty,
      List.length_nil]

/-- For a nonempty finset `B`, `cycleWord σ B` is nonempty. -/
theorem cycleWord_ne_nil {n : ℕ} (σ : Equiv.Perm (Fin n)) {B : Finset (Fin n)}
    (hB : B.Nonempty) : cycleWord σ B ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, length_cycleWord]
  exact Finset.card_pos.mpr hB

/-- The cardinality of a cycle finset `B ∈ cycleFinsets σ` equals the minimal period of its
minimum element under `σ`. -/
theorem card_cycleFinset_eq_minimalPeriod {n : ℕ} (σ : Equiv.Perm (Fin n))
    {B : Finset (Fin n)} (hB : B ∈ cycleFinsets σ) :
    B.card = Function.minimalPeriod σ (cycleMin B (cycleFinsets_nonempty_mem σ hB)) := by
  have hne := cycleFinsets_nonempty_mem σ hB
  obtain ⟨w, hw⟩ := (mem_cycleFinsets_iff σ B).mp hB
  have hwm : σ.SameCycle w (cycleMin B hne) := (hw _).mp (cycleMin_mem B hne)
  rw [← Equiv.Perm.ncard_setOf_sameCycle]
  have hset : {y : Fin n | σ.SameCycle (cycleMin B hne) y} = (B : Set (Fin n)) := by
    ext y
    rw [Set.mem_ofPred_eq, Finset.mem_coe, hw y]
    exact ⟨fun h ↦ hwm.trans h, fun h ↦ hwm.symm.trans h⟩
  rw [hset, Set.ncard_coe_finset]

/-- The linear word `cycleWord σ B` of a cycle `B ∈ cycleFinsets σ` has no duplicate entries. -/
theorem nodup_cycleWord {n : ℕ} (σ : Equiv.Perm (Fin n))
    {B : Finset (Fin n)} (hB : B ∈ cycleFinsets σ) : (cycleWord σ B).Nodup := by
  have hne := cycleFinsets_nonempty_mem σ hB
  rw [cycleWord_of_nonempty σ hne, List.nodup_ofFn]
  intro i j hij
  have hper := card_cycleFinset_eq_minimalPeriod σ hB
  have hlt_i : i.1 < Function.minimalPeriod σ (cycleMin B hne) := hper ▸ i.2
  have hlt_j : j.1 < Function.minimalPeriod σ (cycleMin B hne) := hper ▸ j.2
  have hij' : (⇑σ)^[i.1] (cycleMin B hne) = (⇑σ)^[j.1] (cycleMin B hne) := by
    simpa only [Equiv.Perm.coe_pow] using hij
  exact Fin.ext (@Function.iterate_injOn_Iio_minimalPeriod _ ⇑σ (cycleMin B hne)
    i.1 hlt_i j.1 hlt_j hij')

theorem mem_cycleWord_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    {B : Finset (Fin n)} (hB : B ∈ cycleFinsets σ) (x : Fin n) :
    x ∈ cycleWord σ B ↔ x ∈ B := by
  have hne := cycleFinsets_nonempty_mem σ hB
  obtain ⟨w, hw⟩ := (mem_cycleFinsets_iff σ B).mp hB
  have hwm : σ.SameCycle w (cycleMin B hne) := (hw _).mp (cycleMin_mem B hne)
  constructor
  · intro hx
    rw [cycleWord_of_nonempty σ hne, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [hw]
    exact hwm.trans ⟨(i.1 : ℤ), by simp⟩
  · intro hx
    have hsame : σ.SameCycle (cycleMin B hne) x := hwm.symm.trans ((hw x).mp hx)
    obtain ⟨k, hk⟩ := hsame
    have hper_pos : 0 < Function.minimalPeriod σ (cycleMin B hne) := by
      rw [← card_cycleFinset_eq_minimalPeriod σ hB]
      exact Finset.card_pos.mpr hne
    have hfin : x ∈ Set.range fun i : Fin B.card ↦ (σ ^ i.1) (cycleMin B hne) := by
      let P : ℕ := Function.minimalPeriod σ (cycleMin B hne)
      let r : ℕ := (k % (P : ℤ)).toNat
      have hr_nonneg : 0 ≤ k % (P : ℤ) := Int.emod_nonneg k (by exact_mod_cast hper_pos.ne')
      have hr_lt : r < B.card := by
        rw [card_cycleFinset_eq_minimalPeriod σ hB]
        have hlt := Int.emod_lt_of_pos k (by exact_mod_cast hper_pos : (0 : ℤ) < P)
        omega
      refine ⟨⟨r, hr_lt⟩, ?_⟩
      have hmod : k = (r : ℤ) + (P : ℤ) * (k / (P : ℤ)) := by
        have := Int.emod_add_mul_ediv k (P : ℤ)
        rw [Int.toNat_of_nonneg hr_nonneg]
        omega
      have hper1 : (σ ^ P) (cycleMin B hne) = cycleMin B hne := by
        rw [Equiv.Perm.coe_pow]
        exact Function.iterate_minimalPeriod
      have hper_z : ∀ m : ℤ, ((σ ^ P) ^ m) (cycleMin B hne) = cycleMin B hne := by
        intro m
        induction m using Int.induction_on with
        | zero => simp
        | succ m ih =>
          rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hper1, ih]
        | pred m ih =>
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
          have hinv : (σ ^ P)⁻¹ (cycleMin B hne) = cycleMin B hne :=
            (Equiv.Perm.inv_eq_iff_eq).mpr hper1.symm
          rw [hinv, ih]
      change (σ ^ r) (cycleMin B hne) = x
      calc (σ ^ r) (cycleMin B hne)
          = (σ ^ r) (((σ ^ P) ^ (k / (P : ℤ))) (cycleMin B hne)) := by rw [hper_z]
        _ = (σ ^ ((r : ℤ) + (P : ℤ) * (k / (P : ℤ)))) (cycleMin B hne) := by
          rw [zpow_add, Equiv.Perm.mul_apply, zpow_mul, zpow_natCast, zpow_natCast]
        _ = (σ ^ k) (cycleMin B hne) := by rw [← hmod]
        _ = x := hk
    rwa [cycleWord_of_nonempty σ hne, List.mem_ofFn]

/-- Length $l(c)$ of the initial longest increasing sequence of a cycle `B` of `σ`. -/
def cycleIlis {n : ℕ} (σ : Equiv.Perm (Fin n)) (B : Finset (Fin n)) : ℕ :=
  ilisList (cycleWord σ B)

theorem cycleIlis_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (B : Finset (Fin n)) :
    cycleIlis σ B = ilisList (cycleWord σ B) := by
  rfl

/-- Every cycle in `cycleFinsets σ` has ILIS length at least `1`. -/
theorem one_le_cycleIlis {n : ℕ} (σ : Equiv.Perm (Fin n))
    {B : Finset (Fin n)} (hB : B ∈ cycleFinsets σ) : 1 ≤ cycleIlis σ B := by
  rw [cycleIlis_def]
  exact ilisList_pos (cycleWord_ne_nil σ (cycleFinsets_nonempty_mem σ hB))

/-- The ILIS length of a cycle finset `B` is at most `B.card`. -/
theorem cycleIlis_le_card {n : ℕ} (σ : Equiv.Perm (Fin n)) (B : Finset (Fin n)) :
    cycleIlis σ B ≤ B.card := by
  rw [cycleIlis_def]
  simpa [length_cycleWord] using ilisList_le_length (cycleWord σ B)

/-- Every cycle of size at least `2` starts with its minimum element followed by a strictly larger
element, so its ILIS length is at least `2`. -/
theorem two_le_cycleIlis_of_two_le_card {n : ℕ} (σ : Equiv.Perm (Fin n))
    {B : Finset (Fin n)} (hB : B ∈ cycleFinsets σ) (hc : 2 ≤ B.card) :
    2 ≤ cycleIlis σ B := by
  have hne := cycleFinsets_nonempty_mem σ hB
  rw [cycleIlis_def, le_ilisList_iff _ (by norm_num) (by simp [hc])]
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [cycleWord_of_nonempty σ hne, List.getElem_ofFn, Nat.zero_add, pow_zero, pow_one,
    Equiv.Perm.coe_one, id_eq]
  have hmem : σ (cycleMin B hne) ∈ B :=
    (mem_cycleFinsets_apply_mem_iff σ hB (cycleMin B hne)).mpr (cycleMin_mem B hne)
  have hle : cycleMin B hne ≤ σ (cycleMin B hne) := cycleMin_le_of_mem hne hmem
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hper1 : Function.minimalPeriod σ (cycleMin B hne) = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr heq.symm
  rw [← card_cycleFinset_eq_minimalPeriod σ hB] at hper1
  omega

/-- Maximum cycle ILIS length $\mathcal{L}_n(\sigma) = \max_{c \in C_n(\sigma)} l(c)$. -/
noncomputable def maxCycleIlis {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (cycleFinsets σ).sup (cycleIlis σ)

theorem maxCycleIlis_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    maxCycleIlis σ = (cycleFinsets σ).sup (cycleIlis σ) := by
  rfl

/-- Sum of cycle ILIS lengths $s_n(\sigma) = \sum_{c \in C_n(\sigma)} l(c)$. -/
noncomputable def sumCycleIlis {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ B ∈ cycleFinsets σ, cycleIlis σ B

theorem sumCycleIlis_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    sumCycleIlis σ = ∑ B ∈ cycleFinsets σ, cycleIlis σ B := by
  rfl

@[simp]
theorem sumCycleIlis_zero (σ : Equiv.Perm (Fin 0)) : sumCycleIlis σ = 0 := by
  have hempty : cycleFinsets σ = ∅ := by
    ext B
    simp [cycleFinsets_def]
  simp [sumCycleIlis_def, hempty]

/-- The cardinalities of all cycle finsets of `σ ∈ S_n` sum to `n`. -/
theorem sum_card_cycleFinsets {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∑ B ∈ cycleFinsets σ, B.card = n := by
  have hdisj : Set.PairwiseDisjoint (cycleFinsets σ : Set (Finset (Fin n))) id :=
    cycleFinsets_pairwiseDisjoint σ
  have hbi : ((cycleFinsets σ).biUnion id).card = ∑ B ∈ cycleFinsets σ, B.card := by
    simpa only [id_eq] using Finset.card_biUnion hdisj
  rw [← hbi, biUnion_cycleFinsets σ, Finset.card_fin]

/-- For every permutation $\sigma \in S_n$, the cycle ILIS sum satisfies $s_n(\sigma) \le n$. -/
theorem sumCycleIlis_le {n : ℕ} (σ : Equiv.Perm (Fin n)) : sumCycleIlis σ ≤ n := by
  calc sumCycleIlis σ
      = ∑ B ∈ cycleFinsets σ, cycleIlis σ B := sumCycleIlis_def σ
    _ ≤ ∑ B ∈ cycleFinsets σ, B.card := Finset.sum_le_sum fun B _ ↦ cycleIlis_le_card σ B
    _ = n := sum_card_cycleFinsets σ

/-- For $n > 0$ and $\sigma \in S_n$, $s_n(\sigma) > 0$. -/
theorem pos_sumCycleIlis {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    0 < sumCycleIlis σ := by
  let B₀ := σ.cycleOrbit ⟨0, hn⟩
  have hB₀ : B₀ ∈ cycleFinsets σ := cycleOrbit_mem_cycleFinsets σ ⟨0, hn⟩
  have h1 := one_le_cycleIlis σ hB₀
  have hle : cycleIlis σ B₀ ≤ sumCycleIlis σ := by
    rw [sumCycleIlis_def]
    exact Finset.single_le_sum (f := cycleIlis σ) (fun _ _ ↦ Nat.zero_le _) hB₀
  omega

/-- For $n > 0$ and $\sigma \in S_n$, $1 \le s_n(\sigma)$. -/
theorem one_le_sumCycleIlis {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    1 ≤ sumCycleIlis σ :=
  pos_sumCycleIlis hn σ

/-- The maximum cycle ILIS length $\mathcal{L}_n(\sigma)$ is bounded above by $s_n(\sigma)$. -/
theorem maxCycleIlis_le_sumCycleIlis {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    maxCycleIlis σ ≤ sumCycleIlis σ := by
  rw [maxCycleIlis_def, sumCycleIlis_def]
  exact Finset.sup_le fun B hB ↦
    Finset.single_le_sum (f := cycleIlis σ) (fun _ _ ↦ Nat.zero_le _) hB

end Cycles

end Papers.arxiv_2509_26129

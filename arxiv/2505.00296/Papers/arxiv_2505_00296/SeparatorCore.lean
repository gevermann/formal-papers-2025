module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhav Dhar, Ashlesha Hota, Palash Dey,
   Sudeshna Kolay, "Minimizing Envy and Maximizing Happiness in Graphical House Allocation",
   arXiv:2505.00296, https://arxiv.org/abs/2505.00296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00296.Defs
public import Papers.arxiv_2505_00296.ExactUtils
public import Papers.arxiv_2505_00296.RadixCounter
public import Papers.arxiv_2505_00296.SeparatorFind
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

import Mathlib.Tactic.Linarith

/-!
# Balanced-Separator Recursion Core Operations (`exact.tex:130-230`)

This module defines the subproblem carrier `SubInst`, direct annotated-envy and happiness
evaluators, separator extraction and branching primitives, and proves:
1. Generalized mixed-radix counter lemmas for `nextVcPair` on `[0, B)^k × Bool^L`.
2. Soundness and exact decomposition (`sepBranch_exists_of_valid`) for **OHAANR** and
   **OHAANR-H** across any balanced separation `(S, A₁, A₂)`.
-/

public section

namespace Papers.arxiv_2505_00296

open Turing.MultiTapeTM

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD, hi]

private theorem length_filter_add_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

/-! ## Mixed-Radix Branch Counter (`[0, B)^k × Bool^L`) -/

/-- The `t`-th pair `(hs, bs)` in `[0, B)^k × Bool^L` (`t < B^k * 2^L`). -/
@[expose] def sepPairOfNat (B k L t : ℕ) : List ℕ × List Bool :=
  (digitsOfNat B k (t / 2 ^ L), bitsOfNat L (t % 2 ^ L))

theorem sepPairOfNat_zero (B k L : ℕ) :
    sepPairOfNat B k L 0 = (List.replicate k 0, List.replicate L false) := by
  simp [sepPairOfNat, digitsOfNat_zero, bitsOfNat_zero]

theorem nextVcPair_sepPairOfNat_of_lt {B k L t : ℕ} (hB : 0 < B) (ht : t + 1 < B ^ k * 2 ^ L) :
    nextVcPair B (sepPairOfNat B k L t) = some (sepPairOfNat B k L (t + 1)) := by
  have h2pos : 0 < 2 ^ L := Nat.two_pow_pos L
  set q := t / 2 ^ L
  set r := t % 2 ^ L
  have hrlt : r < 2 ^ L := Nat.mod_lt t h2pos
  have ht_eq : t = 2 ^ L * q + r := (Nat.div_add_mod t (2 ^ L)).symm
  unfold sepPairOfNat; rw [nextVcPair_eq]
  by_cases hr_last : r + 1 < 2 ^ L
  · have hnb := nextBits_bitsOfNat_of_lt hr_last
    have ht1 : t + 1 = r + 1 + 2 ^ L * q := by linarith
    have hdiv : (t + 1) / 2 ^ L = q := by
      rw [ht1, Nat.add_mul_div_left _ _ h2pos, Nat.div_eq_of_lt hr_last, zero_add]
    have hmod : (t + 1) % 2 ^ L = r + 1 := by
      rw [ht1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_last]
    dsimp only
    rw [hnb, Option.elim_some, hdiv, hmod]
  · have hr_eq : r = 2 ^ L - 1 := by omega
    have hnb : nextBits (bitsOfNat L r) = none := by
      rw [hr_eq]; exact nextBits_bitsOfNat_last L
    have ht1 : t + 1 = 2 ^ L * (q + 1) := by
      have : r + 1 = 2 ^ L := by omega
      nlinarith
    have hq_lt : q + 1 < B ^ k := by nlinarith
    have hnd := nextDigits_digitsOfNat_of_lt hB hq_lt
    have hdiv : (t + 1) / 2 ^ L = q + 1 := by
      rw [ht1, Nat.mul_div_cancel_left _ h2pos]
    have hmod : (t + 1) % 2 ^ L = 0 := by
      rw [ht1, Nat.mul_mod_right]
    dsimp only
    rw [hnb, Option.elim_none, hnd, Option.elim_some, length_bitsOfNat, ← bitsOfNat_zero,
      hdiv, hmod]

theorem nextVcPair_sepPairOfNat_last {B k L : ℕ} (hB : 0 < B) :
    nextVcPair B (sepPairOfNat B k L (B ^ k * 2 ^ L - 1)) = none := by
  have h2pos : 0 < 2 ^ L := Nat.two_pow_pos L
  have hBpos : 0 < B ^ k := Nat.pow_pos hB
  have hsplit : B ^ k * 2 ^ L - 1 = (2 ^ L - 1) + 2 ^ L * (B ^ k - 1) := by
    have h1 : (B ^ k - 1) * 2 ^ L + 2 ^ L = B ^ k * 2 ^ L := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hBpos)]
    have h2 : 1 ≤ B ^ k * 2 ^ L := Nat.mul_pos hBpos h2pos
    have h3 : 2 ^ L * (B ^ k - 1) = (B ^ k - 1) * 2 ^ L := Nat.mul_comm _ _
    omega
  have hdiv : (B ^ k * 2 ^ L - 1) / 2 ^ L = B ^ k - 1 := by
    rw [hsplit, Nat.add_mul_div_left _ _ h2pos, Nat.div_eq_of_lt (by omega), zero_add]
  have hmod : (B ^ k * 2 ^ L - 1) % 2 ^ L = 2 ^ L - 1 := by
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  unfold sepPairOfNat; rw [nextVcPair_eq]
  dsimp only
  rw [hdiv, hmod, nextBits_bitsOfNat_last, Option.elim_none, nextDigits_digitsOfNat_last hB,
    Option.elim_none]

theorem exists_nat_sepPairOfNat_eq {B : ℕ} (hB : 0 < B) (k L : ℕ)
    (f : Fin k → Fin B) (g : Fin L → Bool) :
    ∃ t < B ^ k * 2 ^ L,
      (∀ i : Fin k, (sepPairOfNat B k L t).1.getD i.val 0 = (f i).val) ∧
      (∀ j : Fin L, (sepPairOfNat B k L t).2.getD j.val false = g j) := by
  obtain ⟨q, hq, hq_eq⟩ := exists_nat_digitsOfNat_eq hB k f
  obtain ⟨r, hr, hr_eq⟩ := exists_nat_bitsOfNat_eq L g
  have h2pos : 0 < 2 ^ L := Nat.two_pow_pos L
  refine ⟨q * 2 ^ L + r, ?_, ?_, ?_⟩
  · have h1 : (q + 1) * 2 ^ L ≤ B ^ k * 2 ^ L := Nat.mul_le_mul_right _ hq
    nlinarith
  · intro i
    have hdiv : (q * 2 ^ L + r) / 2 ^ L = q := by
      rw [Nat.mul_comm q (2 ^ L), Nat.mul_add_div h2pos, Nat.div_eq_of_lt hr, Nat.add_zero]
    simp only [sepPairOfNat, hdiv]
    exact hq_eq i
  · intro j
    have hmod : (q * 2 ^ L + r) % 2 ^ L = r := by
      rw [Nat.mul_comm q (2 ^ L), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    simp only [sepPairOfNat, hmod]
    exact hr_eq j

/-! ## Subproblem Representation and Direct Evaluators -/

/-- A recursive **OHAANR** subproblem `((A_sub, H_sub), (F_bits, B_bits))` embedded in the fixed
ambient agent/house indices `Fin n` and `Fin m`. -/
abbrev SubInst := (List ℕ × List ℕ) × (List Bool × List Bool)

/-- Canonical bit-string encoding of `SubInst`. -/
@[expose] def encSubInst : SubInst ↪ List Bool :=
  encPair (encPair (encList encUnary) (encList encUnary)) (encPair encBits encBits)

/-- Validity invariant for a subproblem `sub` inside ambient instance `x`. -/
@[expose] def ValidSubInst (x : GHAInstance) (sub : SubInst) : Prop :=
  sub.1.1.length = sub.1.2.length ∧
  sub.1.1.Nodup ∧ (∀ a ∈ sub.1.1, a < x.numAgents) ∧
  sub.1.2.Nodup ∧ (∀ h ∈ sub.1.2, h < x.numHouses) ∧
  sub.2.1.length = x.numAgents * x.numHouses ∧
  sub.2.2.length = x.numAgents

/-- A length-`n` house list `alloc` is a valid feasible sub-allocation for `sub` if it maps
`A_sub` injectively into `H_sub` while respecting `F_bits` (and all entries are `< m` when
`0 < m`). -/
@[expose] def ValidSubAlloc (x : GHAInstance) (sub : SubInst) (alloc : List ℕ) : Prop :=
  alloc.length = x.numAgents ∧
  (∀ a ∈ sub.1.1, alloc.getD a 0 ∈ sub.1.2) ∧
  (∀ a ∈ sub.1.1, ∀ b ∈ sub.1.1, alloc.getD a 0 = alloc.getD b 0 → a = b) ∧
  (∀ a ∈ sub.1.1, sub.2.1.getD (a * x.numHouses + alloc.getD a 0) false = true)

/-- Boolean test: is agent `a` annotated-envious in `sub` under `alloc`? -/
@[expose] def rawSubEnvious (raw : GHAInstance.RawGHA) (sub : SubInst) (alloc : List ℕ)
    (a : ℕ) : Bool :=
  let n := raw.1.1
  let m := raw.1.2
  let adjB := raw.2.1
  let prefB := raw.2.2
  let A_sub := sub.1.1
  let B_bits := sub.2.2
  !prefB.getD (a * m + alloc.getD a 0) false &&
    (B_bits.getD a false ||
      A_sub.any fun a' =>
        adjB.getD (a * n + a') false && prefB.getD (a * m + alloc.getD a' 0) false)

/-- Direct count of annotated-envious agents in `sub` under `alloc`. -/
@[expose] def rawSubAnnotatedEnvy (raw : GHAInstance.RawGHA) (sub : SubInst)
    (alloc : List ℕ) : ℕ :=
  (sub.1.1.filter fun a => rawSubEnvious raw sub alloc a).length

/-- Direct count of happy agents in `sub` under `alloc`. -/
@[expose] def rawSubHappy (raw : GHAInstance.RawGHA) (sub : SubInst) (alloc : List ℕ) : ℕ :=
  let m := raw.1.2
  let prefB := raw.2.2
  (sub.1.1.filter fun a => prefB.getD (a * m + alloc.getD a 0) false).length

/-- `alloc` is **OHAANR-H**-optimal for `sub`: it is a valid sub-allocation minimizing
`rawSubAnnotatedEnvy` and, subject to that, maximizing `rawSubHappy`. -/
@[expose] def IsSubOptimal (x : GHAInstance) (sub : SubInst) (alloc : List ℕ) : Prop :=
  ValidSubAlloc x sub alloc ∧
    ∀ alloc', ValidSubAlloc x sub alloc' →
      rawSubAnnotatedEnvy x.toRaw sub alloc ≤ rawSubAnnotatedEnvy x.toRaw sub alloc' ∧
      (rawSubAnnotatedEnvy x.toRaw sub alloc = rawSubAnnotatedEnvy x.toRaw sub alloc' →
        rawSubHappy x.toRaw sub alloc' ≤ rawSubHappy x.toRaw sub alloc)

theorem rawSubEnvious_root_iff (x : AnnotatedGHAInstance) {H_sub alloc : List ℕ}
    (hH : ∀ h ∈ H_sub, h < x.base.numHouses)
    (hval : ValidSubAlloc x.base ((List.range x.base.numAgents, H_sub), (x.feasBits, x.angryBits))
      alloc)
    (halloc_val : ValidAllocList x.base alloc)
    (a : Fin x.base.numAgents) :
    rawSubEnvious x.base.toRaw ((List.range x.base.numAgents, H_sub), (x.feasBits, x.angryBits))
      alloc a.val = true ↔
      IsAnnotatedEnvious x.base.graph x.base.prefs x.angrySet (allocOfList halloc_val) a := by
  have _ := hH
  have _ := hval
  unfold rawSubEnvious; rw [isAnnotatedEnvious_iff]
  simp only [GHAInstance.toRaw_eq]
  have hget : ∀ u : Fin x.base.numAgents, alloc.getD u.val 0 = (allocOfList halloc_val u).val := by
    intro u
    have hlt : u.val < alloc.length := halloc_val.1.symm ▸ u.isLt
    simp only [allocOfList_apply, list_getD_eq_getElem alloc 0 hlt]
  rw [hget a, x.base.getD_prefBits a (allocOfList halloc_val a), x.getD_angryBits a]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, List.any_eq_true,
    List.mem_range, GHAInstance.mem_prefs_iff, AnnotatedGHAInstance.mem_angrySet_iff,
    Bool.eq_false_iff]
  constructor
  · rintro ⟨hnotp, hB | ⟨a', ha'lt, hadj, hpa'⟩⟩
    · exact ⟨hnotp, Or.inl hB⟩
    · refine ⟨hnotp, Or.inr ⟨⟨a', ha'lt⟩, ?_, ?_⟩⟩
      · have h1 := x.base.getD_adjBits a ⟨a', ha'lt⟩
        change x.base.adj a ⟨a', ha'lt⟩ = true
        rw [← h1]; exact hadj
      · rw [hget ⟨a', ha'lt⟩, x.base.getD_prefBits a (allocOfList halloc_val ⟨a', ha'lt⟩)] at hpa'
        exact hpa'
  · rintro ⟨hnotp, hB | ⟨a', hadj, hpa'⟩⟩
    · exact ⟨hnotp, Or.inl hB⟩
    · refine ⟨hnotp, Or.inr ⟨a'.val, a'.isLt, ?_, ?_⟩⟩
      · rw [x.base.getD_adjBits a a']; exact hadj
      · rw [hget a', x.base.getD_prefBits a (allocOfList halloc_val a')]; exact hpa'

theorem rawSubAnnotatedEnvy_root_eq (x : AnnotatedGHAInstance) {H_sub alloc : List ℕ}
    (hH : ∀ h ∈ H_sub, h < x.base.numHouses)
    (hval : ValidSubAlloc x.base ((List.range x.base.numAgents, H_sub), (x.feasBits, x.angryBits))
      alloc)
    (halloc_val : ValidAllocList x.base alloc) :
    rawSubAnnotatedEnvy x.base.toRaw
        ((List.range x.base.numAgents, H_sub), (x.feasBits, x.angryBits)) alloc =
      annotatedEnvy x.base.graph x.base.prefs x.angrySet (allocOfList halloc_val) := by
  unfold rawSubAnnotatedEnvy; rw [annotatedEnvy_eq_card]
  have hnod : ((List.range x.base.numAgents).filter fun a =>
      rawSubEnvious x.base.toRaw ((List.range x.base.numAgents, H_sub), (x.feasBits, x.angryBits))
        alloc a).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnod]
  refine Finset.card_bij
    (fun a ha => (⟨a, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).1⟩ :
      Fin x.base.numAgents))
    ?_ (fun _ _ _ _ h => Fin.mk.inj h) ?_
  · intro a ha
    have hf := List.mem_filter.mp (List.mem_toFinset.mp ha)
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _,
      (rawSubEnvious_root_iff x hH hval halloc_val ⟨a, List.mem_range.mp hf.1⟩).mp hf.2⟩
  · intro a ha
    rw [Finset.mem_filter] at ha
    refine ⟨a.val, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr a.isLt, (rawSubEnvious_root_iff x hH hval halloc_val a).mpr ha.2⟩),
      Fin.ext rfl⟩

theorem rawSubHappy_root_eq (x : AnnotatedGHAInstance) {H_sub alloc : List ℕ}
    (halloc_val : ValidAllocList x.base alloc) :
    rawSubHappy x.base.toRaw
        ((List.range x.base.numAgents, H_sub), (x.feasBits, x.angryBits)) alloc =
      happiness x.base.prefs (allocOfList halloc_val) := by
  unfold rawSubHappy; rw [happiness_eq_card]
  simp only [GHAInstance.toRaw_eq]
  have hnod : ((List.range x.base.numAgents).filter fun a =>
      x.base.prefBits.getD (a * x.base.numHouses + alloc.getD a 0) false).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnod]
  refine Finset.card_bij
    (fun a ha => (⟨a, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).1⟩ :
      Fin x.base.numAgents))
    ?_ (fun _ _ _ _ h => Fin.mk.inj h) ?_
  · intro a ha
    have hf := List.mem_filter.mp (List.mem_toFinset.mp ha)
    have halt : a < x.base.numAgents := List.mem_range.mp hf.1
    have hlt : a < alloc.length := halloc_val.1.symm ▸ halt
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [isHappy_iff]
    rw [GHAInstance.mem_prefs_iff]
    have hget : alloc.getD a 0 = (allocOfList halloc_val ⟨a, halt⟩).val := by
      simp only [allocOfList_apply, list_getD_eq_getElem alloc 0 hlt]
    have h2 := hf.2
    rw [hget, x.base.getD_prefBits ⟨a, halt⟩ (allocOfList halloc_val ⟨a, halt⟩)] at h2
    exact h2
  · intro a ha
    rw [Finset.mem_filter] at ha
    have hlt : a.val < alloc.length := halloc_val.1.symm ▸ a.isLt
    have hget : alloc.getD a.val 0 = (allocOfList halloc_val a).val := by
      simp only [allocOfList_apply, list_getD_eq_getElem alloc 0 hlt]
    refine ⟨a.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr a.isLt, ?_⟩),
      Fin.ext rfl⟩
    rw [hget, x.base.getD_prefBits a (allocOfList halloc_val a)]
    exact (GHAInstance.mem_prefs_iff x.base a (allocOfList halloc_val a)).mp ha.2

theorem validAllocList_of_root_subAlloc (x : AnnotatedGHAInstance) {H_sub alloc : List ℕ}
    (hH : ∀ h ∈ H_sub, h < x.base.numHouses)
    (hval : ValidSubAlloc x.base ((List.range x.base.numAgents, H_sub), (x.feasBits, x.angryBits))
      alloc) :
    ValidAllocList x.base alloc := by
  refine ⟨hval.1, fun i hi => ?_, ?_⟩
  · have hi_n : i < x.base.numAgents := hval.1 ▸ hi
    have hmem := hval.2.1 i (List.mem_range.mpr hi_n)
    rw [list_getD_eq_getElem alloc 0 hi] at hmem
    exact hH _ hmem
  · rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi_n : i.val < x.base.numAgents := hval.1 ▸ i.isLt
    have hj_n : j.val < x.base.numAgents := hval.1 ▸ j.isLt
    have heq : alloc.getD i.val 0 = alloc.getD j.val 0 := by
      rw [list_getD_eq_getElem alloc 0 i.isLt, list_getD_eq_getElem alloc 0 j.isLt]; exact hij
    exact Fin.ext (hval.2.2.1 i.val (List.mem_range.mpr hi_n) j.val (List.mem_range.mpr hj_n) heq)

theorem isFeasibleAllocation_of_root_subAlloc (x : AnnotatedGHAInstance) {H_sub alloc : List ℕ}
    (hH : ∀ h ∈ H_sub, h < x.base.numHouses)
    (hval : ValidSubAlloc x.base ((List.range x.base.numAgents, H_sub), (x.feasBits, x.angryBits))
      alloc) :
    IsFeasibleAllocation x.feasSet
      (allocOfList (validAllocList_of_root_subAlloc x hH hval)) := by
  refine ⟨allocOfList_injective _, fun a => ?_⟩
  rw [AnnotatedGHAInstance.mem_feasSet_iff, ← x.getD_feasBits a]
  have hlt : a.val < alloc.length := hval.1.symm ▸ a.isLt
  have hget : alloc.getD a.val 0 =
      (allocOfList (validAllocList_of_root_subAlloc x hH hval) a).val := by
    simp only [allocOfList_apply, list_getD_eq_getElem alloc 0 hlt]
  rw [← hget]
  exact hval.2.2.2 a.val (List.mem_range.mpr a.isLt)

/-! ## Separator Extraction, Branching, Child Construction, and Merging -/

/-- Extract the candidate separator `S ⊆ A_sub` indexed by `ds` (length `k`). -/
@[expose] def sepExtractS (A_sub : List ℕ) (k : ℕ) (ds : List ℕ) : List ℕ :=
  A_sub.filter fun a => (List.range k).any fun i => decide (A_sub.getD (ds.getD i 0) 0 = a)

theorem sepExtractS_sub (A_sub : List ℕ) (k : ℕ) (ds : List ℕ) :
    ∀ a ∈ sepExtractS A_sub k ds, a ∈ A_sub :=
  fun _ ha => (List.mem_filter.mp ha).1

theorem sepExtractS_nodup {A_sub : List ℕ} (hAnod : A_sub.Nodup) (k : ℕ) (ds : List ℕ) :
    (sepExtractS A_sub k ds).Nodup :=
  List.Nodup.filter _ hAnod

theorem sepExtractS_length_le {A_sub : List ℕ} (hAnod : A_sub.Nodup) (k : ℕ) (ds : List ℕ) :
    (sepExtractS A_sub k ds).length ≤ k := by
  have hnod := sepExtractS_nodup hAnod k ds
  rw [← List.toFinset_card_of_nodup hnod]
  have hsub : (sepExtractS A_sub k ds).toFinset ⊆
      (Finset.univ : Finset (Fin k)).image fun i => A_sub.getD (ds.getD i.val 0) 0 := by
    intro a ha
    have hf := List.mem_filter.mp (List.mem_toFinset.mp ha)
    obtain ⟨i, hi, heq⟩ := List.any_eq_true.mp hf.2
    rw [decide_eq_true_eq] at heq
    exact Finset.mem_image.mpr ⟨⟨i, List.mem_range.mp hi⟩, Finset.mem_univ _, heq⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Remaining houses `H_sub \ φ_S(S)` for a branch assignment `hs` of length `S.length`. -/
@[expose] def sepBranchHRem (H_sub : List ℕ) (k : ℕ) (hs : List ℕ) : List ℕ :=
  H_sub.filter fun h =>
    !((List.range k).any fun i => decide (H_sub.getD (hs.getD i 0) 0 = h))

/-- First-child house subset `H₁ ⊆ H_rem` selected by the first `H_rem.length` bits of `bs`. -/
@[expose] def sepBranchH1 (H_rem : List ℕ) (bs : List Bool) : List ℕ :=
  ((List.range H_rem.length).filter fun j => bs.getD j false).map fun j => H_rem.getD j 0

/-- Second-child house subset `H₂ = H_rem \ H₁`. -/
@[expose] def sepBranchH2 (H_rem : List ℕ) (bs : List Bool) : List ℕ :=
  ((List.range H_rem.length).filter fun j => !bs.getD j false).map fun j => H_rem.getD j 0

/-- Check whether branch `(hs, bs)` gives an injective feasible assignment on `S` and a house
split `H₁` of size `A₁.length`. -/
@[expose] def sepBranchValid (raw : GHAInstance.RawGHA) (sub : SubInst) (S A₁ : List ℕ)
    (hs : List ℕ) (bs : List Bool) : Bool :=
  let m := raw.1.2
  let H_sub := sub.1.2
  let F_bits := sub.2.1
  let k := S.length
  let s := H_sub.length
  let hsInj := (List.range k).all fun i =>
    decide (hs.getD i 0 < s) &&
    (List.range k).all fun j => decide (i = j) || !decide (hs.getD i 0 = hs.getD j 0)
  let hsFeas := (List.range k).all fun i =>
    F_bits.getD (S.getD i 0 * m + H_sub.getD (hs.getD i 0) 0) false
  let H_rem := sepBranchHRem H_sub k hs
  let H₁ := sepBranchH1 H_rem bs
  hsInj && hsFeas && decide (H₁.length = A₁.length)

/-- Indicator for whether the `idx`-th vertex of `S` belongs to `R` (not happy, not already
angry, and no neighbor inside `S` receives a house preferred by it). -/
@[expose] def sepInR (raw : GHAInstance.RawGHA) (sub : SubInst) (S : List ℕ) (hs : List ℕ)
    (idx : ℕ) : Bool :=
  let n := raw.1.1
  let m := raw.1.2
  let adjB := raw.2.1
  let prefB := raw.2.2
  let H_sub := sub.1.2
  let B_bits := sub.2.2
  let a := S.getD idx 0
  let ha := H_sub.getD (hs.getD idx 0) 0
  !prefB.getD (a * m + ha) false &&
  !B_bits.getD a false &&
  !((List.range S.length).any fun idx' =>
    adjB.getD (a * n + S.getD idx' 0) false &&
      prefB.getD (a * m + H_sub.getD (hs.getD idx' 0) 0) false)

/-- Construct the two independent child subproblems `(sub₁, sub₂)` for branch `(hs, bs)`
following Algorithm 3 (`exact.tex:199-215`). -/
@[expose] def sepBuildChildren (raw : GHAInstance.RawGHA) (sub : SubInst) (S A₁ A₂ : List ℕ)
    (hs : List ℕ) (bs : List Bool) : SubInst × SubInst :=
  let n := raw.1.1
  let m := raw.1.2
  let adjB := raw.2.1
  let prefB := raw.2.2
  let H_sub := sub.1.2
  let F_bits := sub.2.1
  let B_bits := sub.2.2
  let k := S.length
  let s := sub.1.1.length
  let H_rem := sepBranchHRem H_sub k hs
  let H₁ := sepBranchH1 H_rem bs
  let H₂ := sepBranchH2 H_rem bs
  let F_new := (List.range n).flatMap fun a =>
    (List.range m).map fun h =>
      F_bits.getD (a * m + h) false &&
      !((List.range k).any fun idx =>
        sepInR raw sub S hs idx &&
        bs.getD (s - k + idx) false &&
        adjB.getD (S.getD idx 0 * n + a) false &&
        prefB.getD (S.getD idx 0 * m + h) false)
  let B_new := (List.range n).map fun a =>
    B_bits.getD a false ||
    (List.range k).any fun idx =>
      adjB.getD (a * n + S.getD idx 0) false &&
      prefB.getD (a * m + H_sub.getD (hs.getD idx 0) 0) false
  (((A₁, H₁), (F_new, B_new)), ((A₂, H₂), (F_new, B_new)))

/-- Merge `(φ_S, alloc₁, alloc₂)` into a length-`n` allocation list for the parent subproblem. -/
@[expose] def sepMergeAlloc (n : ℕ) (S A₁ H_sub hs alloc₁ alloc₂ : List ℕ) : List ℕ :=
  (List.range n).map fun a =>
    if (List.range S.length).any fun idx => decide (S.getD idx 0 = a) then
      let idxs := (List.range S.length).filter fun idx => decide (S.getD idx 0 = a)
      H_sub.getD (hs.getD (idxs.getD 0 0) 0) 0
    else if A₁.any fun u => decide (u = a) then
      alloc₁.getD a 0
    else
      alloc₂.getD a 0

theorem sepPairOfNat_eq (B k L t : ℕ) :
    sepPairOfNat B k L t = (digitsOfNat B k (t / 2 ^ L), bitsOfNat L (t % 2 ^ L)) := rfl
theorem encSubInst_eq (sub : SubInst) :
    encSubInst sub =
      encPair (encPair (encList encUnary) (encList encUnary)) (encPair encBits encBits) sub := rfl
theorem rawSubEnvious_eq (raw : GHAInstance.RawGHA) (sub : SubInst) (alloc : List ℕ) (a : ℕ) :
    rawSubEnvious raw sub alloc a =
      (!raw.2.2.getD (a * raw.1.2 + alloc.getD a 0) false &&
        (sub.2.2.getD a false ||
          sub.1.1.any fun a' =>
            raw.2.1.getD (a * raw.1.1 + a') false &&
              raw.2.2.getD (a * raw.1.2 + alloc.getD a' 0) false)) := rfl
theorem rawSubAnnotatedEnvy_eq (raw : GHAInstance.RawGHA) (sub : SubInst) (alloc : List ℕ) :
    rawSubAnnotatedEnvy raw sub alloc =
      (sub.1.1.filter fun a => rawSubEnvious raw sub alloc a).length := rfl
theorem rawSubHappy_eq (raw : GHAInstance.RawGHA) (sub : SubInst) (alloc : List ℕ) :
    rawSubHappy raw sub alloc =
      (sub.1.1.filter fun a => raw.2.2.getD (a * raw.1.2 + alloc.getD a 0) false).length := rfl
theorem sepExtractS_eq (A_sub : List ℕ) (k : ℕ) (ds : List ℕ) :
    sepExtractS A_sub k ds =
      A_sub.filter fun a => (List.range k).any fun i =>
        decide (A_sub.getD (ds.getD i 0) 0 = a) := rfl
theorem sepBranchHRem_eq (H_sub : List ℕ) (k : ℕ) (hs : List ℕ) :
    sepBranchHRem H_sub k hs =
      H_sub.filter fun h =>
        !((List.range k).any fun i => decide (H_sub.getD (hs.getD i 0) 0 = h)) := rfl
theorem sepBranchH1_eq (H_rem : List ℕ) (bs : List Bool) :
    sepBranchH1 H_rem bs =
      ((List.range H_rem.length).filter fun j => bs.getD j false).map fun j =>
        H_rem.getD j 0 := rfl
theorem sepBranchH2_eq (H_rem : List ℕ) (bs : List Bool) :
    sepBranchH2 H_rem bs =
      ((List.range H_rem.length).filter fun j => !bs.getD j false).map fun j =>
        H_rem.getD j 0 := rfl
theorem sepBranchValid_eq (raw : GHAInstance.RawGHA) (sub : SubInst) (S A₁ hs : List ℕ)
    (bs : List Bool) :
    sepBranchValid raw sub S A₁ hs bs =
      (((List.range S.length).all fun i =>
          decide (hs.getD i 0 < sub.1.2.length) &&
          (List.range S.length).all fun j =>
            decide (i = j) || !decide (hs.getD i 0 = hs.getD j 0)) &&
        ((List.range S.length).all fun i =>
          sub.2.1.getD (S.getD i 0 * raw.1.2 + sub.1.2.getD (hs.getD i 0) 0) false) &&
        decide ((sepBranchH1 (sepBranchHRem sub.1.2 S.length hs) bs).length = A₁.length)) := rfl
theorem sepInR_eq (raw : GHAInstance.RawGHA) (sub : SubInst) (S hs : List ℕ) (idx : ℕ) :
    sepInR raw sub S hs idx =
      (!raw.2.2.getD (S.getD idx 0 * raw.1.2 + sub.1.2.getD (hs.getD idx 0) 0) false &&
        !sub.2.2.getD (S.getD idx 0) false &&
        !((List.range S.length).any fun idx' =>
          raw.2.1.getD (S.getD idx 0 * raw.1.1 + S.getD idx' 0) false &&
            raw.2.2.getD (S.getD idx 0 * raw.1.2 + sub.1.2.getD (hs.getD idx' 0) 0) false)) := rfl
theorem sepBuildChildren_eq (raw : GHAInstance.RawGHA) (sub : SubInst) (S A₁ A₂ hs : List ℕ)
    (bs : List Bool) :
    sepBuildChildren raw sub S A₁ A₂ hs bs =
      let F_new := (List.range raw.1.1).flatMap fun a =>
        (List.range raw.1.2).map fun h =>
          sub.2.1.getD (a * raw.1.2 + h) false &&
          !((List.range S.length).any fun idx =>
            sepInR raw sub S hs idx &&
            bs.getD (sub.1.1.length - S.length + idx) false &&
            raw.2.1.getD (S.getD idx 0 * raw.1.1 + a) false &&
            raw.2.2.getD (S.getD idx 0 * raw.1.2 + h) false)
      let B_new := (List.range raw.1.1).map fun a =>
        sub.2.2.getD a false ||
        (List.range S.length).any fun idx =>
          raw.2.1.getD (a * raw.1.1 + S.getD idx 0) false &&
          raw.2.2.getD (a * raw.1.2 + sub.1.2.getD (hs.getD idx 0) 0) false
      (((A₁, sepBranchH1 (sepBranchHRem sub.1.2 S.length hs) bs), (F_new, B_new)),
        ((A₂, sepBranchH2 (sepBranchHRem sub.1.2 S.length hs) bs), (F_new, B_new))) := rfl
theorem sepMergeAlloc_eq (n : ℕ) (S A₁ H_sub hs alloc₁ alloc₂ : List ℕ) :
    sepMergeAlloc n S A₁ H_sub hs alloc₁ alloc₂ =
      (List.range n).map fun a =>
        if (List.range S.length).any fun idx => decide (S.getD idx 0 = a) then
          H_sub.getD (hs.getD (((List.range S.length).filter fun idx =>
            decide (S.getD idx 0 = a)).getD 0 0) 0) 0
        else if A₁.any fun u => decide (u = a) then alloc₁.getD a 0
        else alloc₂.getD a 0 := rfl

/-! ## Mathematical Soundness and Decomposition of `sepBuildChildren` / `sepMergeAlloc` -/

private theorem mem_sepBranchHRem_iff {H_sub hs : List ℕ} {k : ℕ} (hHnod : H_sub.Nodup)
    (hhs_lt : ∀ i < k, hs.getD i 0 < H_sub.length) (h : ℕ) :
    h ∈ sepBranchHRem H_sub k hs ↔
      h ∈ H_sub ∧ ∀ i < k, H_sub.getD (hs.getD i 0) 0 ≠ h := by
  have _ := hHnod
  have _ := hhs_lt
  simp [sepBranchHRem]

private theorem sepBranchHRem_length {H_sub hs : List ℕ} {k : ℕ} (hHnod : H_sub.Nodup)
    (hhs_lt : ∀ i < k, hs.getD i 0 < H_sub.length)
    (hhs_inj : ∀ i < k, ∀ j < k, hs.getD i 0 = hs.getD j 0 → i = j) :
    (sepBranchHRem H_sub k hs).length = H_sub.length - k := by
  have hnod_rem : (sepBranchHRem H_sub k hs).Nodup := List.Nodup.filter _ hHnod
  rw [← List.toFinset_card_of_nodup hnod_rem, ← List.toFinset_card_of_nodup hHnod]
  let img : Finset ℕ := (Finset.univ : Finset (Fin k)).image fun i => H_sub.getD (hs.getD i.val 0) 0
  have himg_sub : img ⊆ H_sub.toFinset := by
    intro h hh
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
    rw [List.mem_toFinset, list_getD_eq_getElem H_sub 0 (hhs_lt i.val i.isLt)]
    exact List.getElem_mem _
  have himg_card : img.card = k := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      dsimp only at hij
      have hi := hhs_lt i.val i.isLt
      have hj := hhs_lt j.val j.isLt
      rw [list_getD_eq_getElem H_sub 0 hi, list_getD_eq_getElem H_sub 0 hj] at hij
      have hfin : (⟨hs.getD i.val 0, hi⟩ : Fin H_sub.length) = ⟨hs.getD j.val 0, hj⟩ :=
        List.nodup_iff_injective_getElem.mp hHnod hij
      exact Fin.ext (hhs_inj i.val i.isLt j.val j.isLt (congrArg Fin.val hfin))
  have hsdiff : (sepBranchHRem H_sub k hs).toFinset = H_sub.toFinset \ img := by
    ext h
    simp only [List.mem_toFinset, Finset.mem_sdiff, mem_sepBranchHRem_iff hHnod hhs_lt,
      img, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    constructor
    · rintro ⟨hh, hall⟩; exact ⟨hh, fun i => hall i.val i.isLt⟩
    · rintro ⟨hh, hall⟩; exact ⟨hh, fun i hi => hall ⟨i, hi⟩⟩
  rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr himg_sub, himg_card]

private theorem sepBranchH1_H2_partition {H_rem : List ℕ} (hRnod : H_rem.Nodup) (bs : List Bool) :
    (sepBranchH1 H_rem bs).Nodup ∧ (sepBranchH2 H_rem bs).Nodup ∧
    (∀ h ∈ sepBranchH1 H_rem bs, h ∈ H_rem) ∧
    (∀ h ∈ sepBranchH2 H_rem bs, h ∈ H_rem) ∧
    (∀ h, h ∈ sepBranchH1 H_rem bs → h ∉ sepBranchH2 H_rem bs) ∧
    (∀ h ∈ H_rem, h ∈ sepBranchH1 H_rem bs ∨ h ∈ sepBranchH2 H_rem bs) ∧
    (sepBranchH1 H_rem bs).length + (sepBranchH2 H_rem bs).length = H_rem.length := by
  have hnod_map : ∀ p : ℕ → Bool,
      (((List.range H_rem.length).filter p).map fun j => H_rem.getD j 0).Nodup := by
    intro p
    refine (List.nodup_map_iff_inj_on (List.Nodup.filter p List.nodup_range)).mpr ?_
    intro i hi j hj hij
    have hi' : i < H_rem.length := List.mem_range.mp (List.mem_filter.mp hi).1
    have hj' : j < H_rem.length := List.mem_range.mp (List.mem_filter.mp hj).1
    rw [list_getD_eq_getElem H_rem 0 hi', list_getD_eq_getElem H_rem 0 hj'] at hij
    have hfin : (⟨i, hi'⟩ : Fin H_rem.length) = ⟨j, hj'⟩ :=
      List.nodup_iff_injective_getElem.mp hRnod hij
    exact congrArg Fin.val hfin
  have hmem_iff : ∀ (p : ℕ → Bool) (h : ℕ),
      h ∈ (((List.range H_rem.length).filter p).map fun j => H_rem.getD j 0) ↔
      ∃ j : Fin H_rem.length, p j.val = true ∧ H_rem[j.val] = h := by
    intro p h
    simp only [List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨j, ⟨hjlt, hpj⟩, rfl⟩
      exact ⟨⟨j, hjlt⟩, hpj, (list_getD_eq_getElem H_rem 0 hjlt).symm⟩
    · rintro ⟨j, hpj, rfl⟩
      exact ⟨j.val, ⟨j.isLt, hpj⟩, list_getD_eq_getElem H_rem 0 j.isLt⟩
  refine ⟨hnod_map _, hnod_map _, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨j, _, rfl⟩ := (hmem_iff _ h).mp hh
    exact List.getElem_mem j.isLt
  · intro h hh
    obtain ⟨j, _, rfl⟩ := (hmem_iff _ h).mp hh
    exact List.getElem_mem j.isLt
  · intro h h1 h2
    obtain ⟨i, hi, rfl⟩ := (hmem_iff _ h).mp h1
    obtain ⟨j, hj, hij⟩ := (hmem_iff _ _).mp h2
    have hfin : j = i := List.nodup_iff_injective_getElem.mp hRnod hij
    subst hfin
    rw [Bool.not_eq_true'] at hj
    rw [hi] at hj
    exact Bool.noConfusion hj
  · intro h hh
    obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem hh
    cases hbj : bs.getD j false with
    | true => exact Or.inl ((hmem_iff _ _).mpr ⟨⟨j, hjlt⟩, hbj, rfl⟩)
    | false => exact Or.inr ((hmem_iff _ _).mpr ⟨⟨j, hjlt⟩, by rw [hbj]; rfl, rfl⟩)
  · simp only [sepBranchH1, sepBranchH2, List.length_map]
    have hsum := length_filter_add_not (List.range H_rem.length) (fun j => bs.getD j false)
    simpa [List.length_range] using hsum

/-- Validity of children built by `sepBuildChildren` when `sepBranchValid` holds and
`(S, A₁, A₂)` partitions `sub.1.1`. -/
theorem sepBuildChildren_valid {x : GHAInstance} {sub : SubInst} {S A₁ A₂ hs : List ℕ}
    {bs : List Bool} (hsub : ValidSubInst x sub) (hSnod : S.Nodup)
    (hSsub : ∀ a ∈ S, a ∈ sub.1.1)
    (hA1nod : A₁.Nodup) (hA2nod : A₂.Nodup)
    (hA1sub : ∀ a ∈ A₁, a ∈ sub.1.1 ∧ a ∉ S)
    (hA2sub : ∀ a ∈ A₂, a ∈ sub.1.1 ∧ a ∉ S)
    (hA12len : S.length + A₁.length + A₂.length = sub.1.1.length)
    (hbr : sepBranchValid x.toRaw sub S A₁ hs bs = true) :
    let ch := sepBuildChildren x.toRaw sub S A₁ A₂ hs bs
    ValidSubInst x ch.1 ∧ ValidSubInst x ch.2 := by
  have hbr' := hbr
  unfold sepBranchValid at hbr'
  simp only [GHAInstance.toRaw_eq] at hbr'
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hbr'
  obtain ⟨⟨hhs_inj_all, _⟩, hH1len⟩ := hbr'
  have hhs_lt : ∀ i < S.length, hs.getD i 0 < sub.1.2.length :=
    fun i hi => (hhs_inj_all i hi).1
  have hhs_inj : ∀ i < S.length, ∀ j < S.length, hs.getD i 0 = hs.getD j 0 → i = j := by
    intro i hi j hj heq
    rcases (hhs_inj_all i hi).2 j hj with rfl | hne
    · rfl
    · exact absurd heq hne
  have hHrem_nod : (sepBranchHRem sub.1.2 S.length hs).Nodup := List.Nodup.filter _ hsub.2.2.2.1
  have hHrem_len := sepBranchHRem_length hsub.2.2.2.1 hhs_lt hhs_inj
  obtain ⟨hH1nod, hH2nod, hH1sub, hH2sub, _, _, hH12sum⟩ := sepBranchH1_H2_partition hHrem_nod bs
  have hFlen : ((List.range x.numAgents).flatMap fun a => (List.range x.numHouses).map fun h =>
      sub.2.1.getD (a * x.numHouses + h) false &&
      !((List.range S.length).any fun idx =>
        sepInR x.toRaw sub S hs idx && bs.getD (sub.1.1.length - S.length + idx) false &&
        x.adjBits.getD (S.getD idx 0 * x.numAgents + a) false &&
        x.prefBits.getD (S.getD idx 0 * x.numHouses + h) false)).length =
      x.numAgents * x.numHouses := by
    simp [List.length_flatMap]
  have hBlen : ((List.range x.numAgents).map fun a =>
      sub.2.2.getD a false || (List.range S.length).any fun idx =>
        x.adjBits.getD (a * x.numAgents + S.getD idx 0) false &&
        x.prefBits.getD (a * x.numHouses + sub.1.2.getD (hs.getD idx 0) 0) false).length =
      x.numAgents := by simp
  have hHrem_sub : ∀ h ∈ sepBranchHRem sub.1.2 S.length hs, h ∈ sub.1.2 :=
    fun _ hh => (List.mem_filter.mp hh).1
  have _ := hSnod; have _ := hSsub
  have hH2len : A₂.length = (sepBranchH2 (sepBranchHRem sub.1.2 S.length hs) bs).length := by
    have hsub_len := hsub.1
    omega
  dsimp only [sepBuildChildren]
  refine ⟨⟨hH1len.symm, hA1nod, fun a ha => hsub.2.2.1 a (hA1sub a ha).1,
    hH1nod, fun h hh => hsub.2.2.2.2.1 h (hHrem_sub h (hH1sub h hh)), hFlen, hBlen⟩,
    ⟨hH2len, hA2nod, fun a ha => hsub.2.2.1 a (hA2sub a ha).1,
    hH2nod, fun h hh => hsub.2.2.2.2.1 h (hHrem_sub h (hH2sub h hh)), hFlen, hBlen⟩⟩

/-- Lookup equation for `F_new` built by `sepBuildChildren`. -/
theorem getD_F_new {x : GHAInstance} {sub : SubInst} {S A₁ A₂ hs : List ℕ} {bs : List Bool}
    {a h : ℕ} (ha : a < x.numAgents) (hh : h < x.numHouses) :
    (sepBuildChildren x.toRaw sub S A₁ A₂ hs bs).1.2.1.getD (a * x.numHouses + h) false =
      (sub.2.1.getD (a * x.numHouses + h) false &&
        !((List.range S.length).any fun idx =>
          sepInR x.toRaw sub S hs idx &&
          bs.getD (sub.1.1.length - S.length + idx) false &&
          x.adjBits.getD (S.getD idx 0 * x.numAgents + a) false &&
          x.prefBits.getD (S.getD idx 0 * x.numHouses + h) false)) := by
  let rowFn : ℕ → List Bool := fun a' =>
    (List.range x.numHouses).map fun h' =>
      sub.2.1.getD (a' * x.numHouses + h') false &&
      !((List.range S.length).any fun idx =>
        sepInR x.toRaw sub S hs idx &&
        bs.getD (sub.1.1.length - S.length + idx) false &&
        x.adjBits.getD (S.getD idx 0 * x.numAgents + a') false &&
        x.prefBits.getD (S.getD idx 0 * x.numHouses + h') false)
  have hrow : ∀ a' ∈ List.range x.numAgents, (rowFn a').length = x.numHouses := fun _ _ => by
    simp [rowFn]
  have hlt : a * x.numHouses + h < ((List.range x.numAgents).flatMap rowFn).length := by
    rw [List.length_flatMap]
    simp only [rowFn, List.length_map, List.length_range, List.map_const', List.sum_replicate,
      smul_eq_mul]
    have h1 : (a + 1) * x.numHouses ≤ x.numAgents * x.numHouses :=
      Nat.mul_le_mul_right _ ha
    nlinarith
  change ((List.range x.numAgents).flatMap rowFn).getD (a * x.numHouses + h) false = _
  rw [list_getD_eq_getElem _ false hlt]
  rw [getElem_flatMap_const_len hrow (i := a) (j := h) (by simpa) hh]
  simp [rowFn]

/-- Lookup equation for `B_new` built by `sepBuildChildren`. -/
theorem getD_B_new {x : GHAInstance} {sub : SubInst} {S A₁ A₂ hs : List ℕ} {bs : List Bool}
    {a : ℕ} (ha : a < x.numAgents) :
    (sepBuildChildren x.toRaw sub S A₁ A₂ hs bs).1.2.2.getD a false =
      (sub.2.2.getD a false ||
        (List.range S.length).any fun idx =>
          x.adjBits.getD (a * x.numAgents + S.getD idx 0) false &&
          x.prefBits.getD (a * x.numHouses + sub.1.2.getD (hs.getD idx 0) 0) false) := by
  unfold sepBuildChildren
  simp only [GHAInstance.toRaw_eq]
  have hlt : a < ((List.range x.numAgents).map fun a' =>
      sub.2.2.getD a' false || (List.range S.length).any fun idx =>
        x.adjBits.getD (a' * x.numAgents + S.getD idx 0) false &&
        x.prefBits.getD (a' * x.numHouses + sub.1.2.getD (hs.getD idx 0) 0) false).length := by
    simpa
  rw [list_getD_eq_getElem _ false hlt]
  simp [List.getElem_map, List.getElem_range]

/-- Pointwise evaluation of `sepMergeAlloc`. -/
theorem getD_sepMergeAlloc_inS {n : ℕ} {S A₁ H_sub hs alloc₁ alloc₂ : List ℕ}
    (hSnod : S.Nodup) {idx : ℕ} (hidx : idx < S.length) (ha_lt : S[idx] < n) :
    (sepMergeAlloc n S A₁ H_sub hs alloc₁ alloc₂).getD S[idx] 0 =
      H_sub.getD (hs.getD idx 0) 0 := by
  have hlt : S[idx] < (sepMergeAlloc n S A₁ H_sub hs alloc₁ alloc₂).length := by
    simpa [sepMergeAlloc]
  rw [list_getD_eq_getElem _ 0 hlt]
  unfold sepMergeAlloc
  simp only [List.getElem_map, List.getElem_range]
  have hany : ((List.range S.length).any fun i => decide (S.getD i 0 = S[idx])) = true :=
    List.any_eq_true.mpr ⟨idx, List.mem_range.mpr hidx,
      decide_eq_true (list_getD_eq_getElem S 0 hidx)⟩
  rw [hany]; simp only [↓reduceIte]
  have hfilt : ((List.range S.length).filter fun i => decide (S.getD i 0 = S[idx])) = [idx] := by
    have hnod : ((List.range S.length).filter fun i => decide (S.getD i 0 = S[idx])).Nodup :=
      List.Nodup.filter _ List.nodup_range
    have hmem : ∀ i, i ∈ ((List.range S.length).filter fun i => decide (S.getD i 0 = S[idx])) ↔
        i = idx := by
      intro i
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨hi, heq⟩
        rw [list_getD_eq_getElem S 0 hi] at heq
        have hfin : (⟨i, hi⟩ : Fin S.length) = ⟨idx, hidx⟩ :=
          List.nodup_iff_injective_getElem.mp hSnod heq
        exact congrArg Fin.val hfin
      · rintro rfl; exact ⟨hidx, list_getD_eq_getElem S 0 hidx⟩
    cases hl : (List.range S.length).filter fun i => decide (S.getD i 0 = S[idx]) with
    | nil => exact absurd ((hmem idx).mpr rfl) (by rw [hl]; simp)
    | cons x xs =>
      have hx : x = idx := (hmem x).mp (by rw [hl]; simp)
      subst hx
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy : y = x := (hmem y).mp (by rw [hl]; simp)
        subst hy
        rw [hl, List.nodup_cons] at hnod
        exact absurd (by simp) hnod.1
  rw [hfilt]; rfl

theorem getD_sepMergeAlloc_inA1 {n : ℕ} {S A₁ H_sub hs alloc₁ alloc₂ : List ℕ}
    {a : ℕ} (ha_lt : a < n) (ha_notS : a ∉ S) (ha_A1 : a ∈ A₁) :
    (sepMergeAlloc n S A₁ H_sub hs alloc₁ alloc₂).getD a 0 = alloc₁.getD a 0 := by
  have hlt : a < (sepMergeAlloc n S A₁ H_sub hs alloc₁ alloc₂).length := by
    simpa [sepMergeAlloc]
  rw [list_getD_eq_getElem _ 0 hlt]
  unfold sepMergeAlloc
  simp only [List.getElem_map, List.getElem_range]
  have hnotS : ((List.range S.length).any fun i => decide (S.getD i 0 = a)) = false := by
    rw [Bool.eq_false_iff]; intro h
    obtain ⟨i, hi, heq⟩ := List.any_eq_true.mp h
    rw [decide_eq_true_eq, list_getD_eq_getElem S 0 (List.mem_range.mp hi)] at heq
    exact ha_notS (heq ▸ List.getElem_mem (List.mem_range.mp hi))
  have hinA1 : (A₁.any fun u => decide (u = a)) = true :=
    List.any_eq_true.mpr ⟨a, ha_A1, decide_eq_true rfl⟩
  rw [hnotS, hinA1]; simp

theorem getD_sepMergeAlloc_inA2 {n : ℕ} {S A₁ H_sub hs alloc₁ alloc₂ : List ℕ}
    {a : ℕ} (ha_lt : a < n) (ha_notS : a ∉ S) (ha_notA1 : a ∉ A₁) :
    (sepMergeAlloc n S A₁ H_sub hs alloc₁ alloc₂).getD a 0 = alloc₂.getD a 0 := by
  have hlt : a < (sepMergeAlloc n S A₁ H_sub hs alloc₁ alloc₂).length := by
    simpa [sepMergeAlloc]
  rw [list_getD_eq_getElem _ 0 hlt]
  unfold sepMergeAlloc
  simp only [List.getElem_map, List.getElem_range]
  have hnotS : ((List.range S.length).any fun i => decide (S.getD i 0 = a)) = false := by
    rw [Bool.eq_false_iff]; intro h
    obtain ⟨i, hi, heq⟩ := List.any_eq_true.mp h
    rw [decide_eq_true_eq, list_getD_eq_getElem S 0 (List.mem_range.mp hi)] at heq
    exact ha_notS (heq ▸ List.getElem_mem (List.mem_range.mp hi))
  have hnotA1 : (A₁.any fun u => decide (u = a)) = false := by
    rw [Bool.eq_false_iff]; intro h
    obtain ⟨u, hu, heq⟩ := List.any_eq_true.mp h
    rw [decide_eq_true_eq] at heq; subst heq; exact ha_notA1 hu
  rw [hnotS, hnotA1]; simp

/-- Soundness of `sepMergeAlloc`: merging valid sub-allocations for `sub₁` and `sub₂` produces a
valid sub-allocation for `sub`. -/
theorem sepMergeAlloc_valid {x : GHAInstance} {sub : SubInst} {S A₁ A₂ hs alloc₁ alloc₂ : List ℕ}
    {bs : List Bool} (hsub : ValidSubInst x sub) (hSnod : S.Nodup)
    (hSsub : ∀ a ∈ S, a ∈ sub.1.1)
    (hA1sub : ∀ a ∈ A₁, a ∈ sub.1.1 ∧ a ∉ S)
    (hA2sub : ∀ a ∈ A₂, a ∈ sub.1.1 ∧ a ∉ S)
    (hdisj12 : ∀ a, a ∈ A₁ → a ∉ A₂)
    (hpart : ∀ a ∈ sub.1.1, a ∈ S ∨ a ∈ A₁ ∨ a ∈ A₂)
    (hbr : sepBranchValid x.toRaw sub S A₁ hs bs = true)
    (hv1 : ValidSubAlloc x (sepBuildChildren x.toRaw sub S A₁ A₂ hs bs).1 alloc₁)
    (hv2 : ValidSubAlloc x (sepBuildChildren x.toRaw sub S A₁ A₂ hs bs).2 alloc₂) :
    ValidSubAlloc x sub (sepMergeAlloc x.numAgents S A₁ sub.1.2 hs alloc₁ alloc₂) := by
  have hbr' := hbr
  unfold sepBranchValid at hbr'
  simp only [GHAInstance.toRaw_eq] at hbr'
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hbr'
  obtain ⟨⟨hhs_inj_all, hhs_feas⟩, _⟩ := hbr'
  have hhs_lt : ∀ i < S.length, hs.getD i 0 < sub.1.2.length :=
    fun i hi => (hhs_inj_all i hi).1
  have hhs_inj : ∀ i < S.length, ∀ j < S.length, hs.getD i 0 = hs.getD j 0 → i = j := by
    intro i hi j hj heq
    rcases (hhs_inj_all i hi).2 j hj with rfl | hne
    · rfl
    · exact absurd heq hne
  have hHrem_nod : (sepBranchHRem sub.1.2 S.length hs).Nodup := List.Nodup.filter _ hsub.2.2.2.1
  obtain ⟨_, _, hH1sub, hH2sub, hH12disj, _, _⟩ := sepBranchH1_H2_partition hHrem_nod bs
  set alloc := sepMergeAlloc x.numAgents S A₁ sub.1.2 hs alloc₁ alloc₂
  have hlen : alloc.length = x.numAgents := by simp [alloc, sepMergeAlloc]
  have hmem_H : ∀ a ∈ sub.1.1, alloc.getD a 0 ∈ sub.1.2 := by
    intro a ha
    have halt : a < x.numAgents := hsub.2.2.1 a ha
    rcases hpart a ha with haS | ha1 | ha2
    · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem haS
      rw [getD_sepMergeAlloc_inS hSnod hidx halt,
        list_getD_eq_getElem sub.1.2 0 (hhs_lt idx hidx)]
      exact List.getElem_mem _
    · rw [getD_sepMergeAlloc_inA1 halt (hA1sub a ha1).2 ha1]
      exact (List.mem_filter.mp (hH1sub _ (hv1.2.1 a ha1))).1
    · rw [getD_sepMergeAlloc_inA2 halt (hA2sub a ha2).2 (fun h => hdisj12 a h ha2)]
      exact (List.mem_filter.mp (hH2sub _ (hv2.2.1 a ha2))).1
  have hinj : ∀ a ∈ sub.1.1, ∀ b ∈ sub.1.1, alloc.getD a 0 = alloc.getD b 0 → a = b := by
    intro a ha b hb heq
    have halt : a < x.numAgents := hsub.2.2.1 a ha
    have hblt : b < x.numAgents := hsub.2.2.1 b hb
    rcases hpart a ha with haS | ha1 | ha2 <;> rcases hpart b hb with hbS | hb1 | hb2
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem haS
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbS
      rw [getD_sepMergeAlloc_inS hSnod hi halt, getD_sepMergeAlloc_inS hSnod hj hblt,
        list_getD_eq_getElem sub.1.2 0 (hhs_lt i hi),
        list_getD_eq_getElem sub.1.2 0 (hhs_lt j hj)] at heq
      have hfin : (⟨hs.getD i 0, hhs_lt i hi⟩ : Fin sub.1.2.length) =
          ⟨hs.getD j 0, hhs_lt j hj⟩ :=
        List.nodup_iff_injective_getElem.mp hsub.2.2.2.1 heq
      have hij := hhs_inj i hi j hj (congrArg Fin.val hfin)
      subst hij; rfl
    · exfalso
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem haS
      rw [getD_sepMergeAlloc_inS hSnod hi halt,
        getD_sepMergeAlloc_inA1 hblt (hA1sub b hb1).2 hb1] at heq
      have hrem := (mem_sepBranchHRem_iff hsub.2.2.2.1 hhs_lt _).mp (hH1sub _ (hv1.2.1 b hb1))
      exact hrem.2 i hi heq
    · exfalso
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem haS
      rw [getD_sepMergeAlloc_inS hSnod hi halt,
        getD_sepMergeAlloc_inA2 hblt (hA2sub b hb2).2 (fun h => hdisj12 b h hb2)] at heq
      have hrem := (mem_sepBranchHRem_iff hsub.2.2.2.1 hhs_lt _).mp (hH2sub _ (hv2.2.1 b hb2))
      exact hrem.2 i hi heq
    · exfalso
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbS
      rw [getD_sepMergeAlloc_inA1 halt (hA1sub a ha1).2 ha1,
        getD_sepMergeAlloc_inS hSnod hj hblt] at heq
      have hrem := (mem_sepBranchHRem_iff hsub.2.2.2.1 hhs_lt _).mp (hH1sub _ (hv1.2.1 a ha1))
      exact hrem.2 j hj heq.symm
    · rw [getD_sepMergeAlloc_inA1 halt (hA1sub a ha1).2 ha1,
        getD_sepMergeAlloc_inA1 hblt (hA1sub b hb1).2 hb1] at heq
      exact hv1.2.2.1 a ha1 b hb1 heq
    · exfalso
      rw [getD_sepMergeAlloc_inA1 halt (hA1sub a ha1).2 ha1,
        getD_sepMergeAlloc_inA2 hblt (hA2sub b hb2).2 (fun h => hdisj12 b h hb2)] at heq
      exact hH12disj _ (hv1.2.1 a ha1) (heq ▸ hv2.2.1 b hb2)
    · exfalso
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbS
      rw [getD_sepMergeAlloc_inA2 halt (hA2sub a ha2).2 (fun h => hdisj12 a h ha2),
        getD_sepMergeAlloc_inS hSnod hj hblt] at heq
      have hrem := (mem_sepBranchHRem_iff hsub.2.2.2.1 hhs_lt _).mp (hH2sub _ (hv2.2.1 a ha2))
      exact hrem.2 j hj heq.symm
    · exfalso
      rw [getD_sepMergeAlloc_inA2 halt (hA2sub a ha2).2 (fun h => hdisj12 a h ha2),
        getD_sepMergeAlloc_inA1 hblt (hA1sub b hb1).2 hb1] at heq
      exact hH12disj _ (heq ▸ hv1.2.1 b hb1) (hv2.2.1 a ha2)
    · rw [getD_sepMergeAlloc_inA2 halt (hA2sub a ha2).2 (fun h => hdisj12 a h ha2),
        getD_sepMergeAlloc_inA2 hblt (hA2sub b hb2).2 (fun h => hdisj12 b h hb2)] at heq
      exact hv2.2.2.1 a ha2 b hb2 heq
  have hfeas : ∀ a ∈ sub.1.1, sub.2.1.getD (a * x.numHouses + alloc.getD a 0) false = true := by
    intro a ha
    have halt : a < x.numAgents := hsub.2.2.1 a ha
    have hhlt : alloc.getD a 0 < x.numHouses := hsub.2.2.2.2.1 _ (hmem_H a ha)
    rcases hpart a ha with haS | ha1 | ha2
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem haS
      rw [getD_sepMergeAlloc_inS hSnod hi halt]
      have hf := hhs_feas i hi
      rwa [list_getD_eq_getElem S 0 hi] at hf
    · rw [getD_sepMergeAlloc_inA1 halt (hA1sub a ha1).2 ha1] at hhlt ⊢
      have hf := hv1.2.2.2 a ha1
      rw [getD_F_new halt hhlt] at hf
      exact (Bool.and_eq_true_iff.mp hf).1
    · rw [getD_sepMergeAlloc_inA2 halt (hA2sub a ha2).2 (fun h => hdisj12 a h ha2)] at hhlt ⊢
      have hf := hv2.2.2.2 a ha2
      change (sepBuildChildren x.toRaw sub S A₁ A₂ hs bs).1.2.1.getD
        (a * x.numHouses + alloc₂.getD a 0) false = true at hf
      rw [getD_F_new halt hhlt] at hf
      exact (Bool.and_eq_true_iff.mp hf).1
  have _ := hSsub
  exact ⟨hlen, hmem_H, hinj, hfeas⟩

/-- Helper: partition of a filter length across a 3-way partition `A_sub = S ⊔ A₁ ⊔ A₂`. -/
private theorem filter_length_three_partition {A_sub S A₁ A₂ : List ℕ} (hAnod : A_sub.Nodup)
    (hSnod : S.Nodup) (hA1nod : A₁.Nodup) (hA2nod : A₂.Nodup)
    (hSsub : ∀ a ∈ S, a ∈ A_sub)
    (hA1sub : ∀ a ∈ A₁, a ∈ A_sub ∧ a ∉ S)
    (hA2sub : ∀ a ∈ A₂, a ∈ A_sub ∧ a ∉ S)
    (hdisj12 : ∀ a, a ∈ A₁ → a ∉ A₂)
    (hpart : ∀ a ∈ A_sub, a ∈ S ∨ a ∈ A₁ ∨ a ∈ A₂) (p : ℕ → Bool) :
    (A_sub.filter p).length =
      (S.filter p).length + (A₁.filter p).length + (A₂.filter p).length := by
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter p hAnod),
    ← List.toFinset_card_of_nodup (List.Nodup.filter p hSnod),
    ← List.toFinset_card_of_nodup (List.Nodup.filter p hA1nod),
    ← List.toFinset_card_of_nodup (List.Nodup.filter p hA2nod)]
  have hdisjS1 : Disjoint (S.filter p).toFinset (A₁.filter p).toFinset := by
    rw [Finset.disjoint_left]
    intro a haS ha1
    exact (hA1sub a (List.mem_filter.mp (List.mem_toFinset.mp ha1)).1).2
      (List.mem_filter.mp (List.mem_toFinset.mp haS)).1
  have hdisjS12 : Disjoint ((S.filter p).toFinset ∪ (A₁.filter p).toFinset)
      (A₂.filter p).toFinset := by
    rw [Finset.disjoint_left]
    intro a haS1 ha2
    have ha2' := (List.mem_filter.mp (List.mem_toFinset.mp ha2)).1
    rcases Finset.mem_union.mp haS1 with haS | ha1
    · exact (hA2sub a ha2').2 (List.mem_filter.mp (List.mem_toFinset.mp haS)).1
    · exact hdisj12 a (List.mem_filter.mp (List.mem_toFinset.mp ha1)).1 ha2'
  rw [← Finset.card_union_of_disjoint hdisjS1, ← Finset.card_union_of_disjoint hdisjS12]
  congr 1; ext a
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter]
  constructor
  · rintro ⟨ha, hpa⟩
    rcases hpart a ha with h | h | h
    · exact Or.inl (Or.inl ⟨h, hpa⟩)
    · exact Or.inl (Or.inr ⟨h, hpa⟩)
    · exact Or.inr ⟨h, hpa⟩
  · rintro ((⟨h, hpa⟩ | ⟨h, hpa⟩) | ⟨h, hpa⟩)
    · exact ⟨hSsub a h, hpa⟩
    · exact ⟨(hA1sub a h).1, hpa⟩
    · exact ⟨(hA2sub a h).1, hpa⟩

/-- **Decomposition Theorem for Algorithm 3 (`exact.tex:151-160, 226-230`)**:
For any valid sub-allocation `alloc*` of `sub` and any balanced separation `(S, A₁, A₂)` of
`sub.1.1` (with `0 < sub.1.1.length`), there exists a branch index `t < s ^ S.length * 2 ^ s`
such that:
1. The branch `(hs, bs) := sepPairOfNat s S.length s t` passes `sepBranchValid`.
2. `alloc*` itself is valid for both child subproblems `sub₁` and `sub₂`.
3. Merging ANY optimal child allocations `alloc₁` (for `sub₁`) and `alloc₂` (for `sub₂`) gives a
   valid allocation `alloc'` for `sub` with `envy(alloc') ≤ envy(alloc*)`, and whenever
   `envy(alloc') = envy(alloc*)`, `happy(alloc*) ≤ happy(alloc')`. -/
theorem sepBranch_exists_of_valid {x : GHAInstance} {sub : SubInst} {S A₁ A₂ allocStar : List ℕ}
    (hsub : ValidSubInst x sub) (hs_pos : 0 < sub.1.1.length)
    (hSnod : S.Nodup) (hA1nod : A₁.Nodup) (hA2nod : A₂.Nodup)
    (hSsub : ∀ a ∈ S, a ∈ sub.1.1)
    (hA1sub : ∀ a ∈ A₁, a ∈ sub.1.1 ∧ a ∉ S)
    (hA2sub : ∀ a ∈ A₂, a ∈ sub.1.1 ∧ a ∉ S)
    (hdisj12 : ∀ a, a ∈ A₁ → a ∉ A₂)
    (hpart : ∀ a ∈ sub.1.1, a ∈ S ∨ a ∈ A₁ ∨ a ∈ A₂)
    (hnoedge : ∀ u ∈ A₁, ∀ v ∈ A₂, ∀ (hu : u < x.numAgents) (hv : v < x.numAgents),
      ¬ x.graph.Adj ⟨u, hu⟩ ⟨v, hv⟩)
    (hstar : ValidSubAlloc x sub allocStar) :
    let s := sub.1.1.length
    let k := S.length
    ∃ t < s ^ k * 2 ^ s,
      let p := sepPairOfNat s k s t
      let ch := sepBuildChildren x.toRaw sub S A₁ A₂ p.1 p.2
      sepBranchValid x.toRaw sub S A₁ p.1 p.2 = true ∧
      ValidSubAlloc x ch.1 allocStar ∧
      ValidSubAlloc x ch.2 allocStar ∧
      ∀ alloc₁ alloc₂, IsSubOptimal x ch.1 alloc₁ → IsSubOptimal x ch.2 alloc₂ →
        let alloc' := sepMergeAlloc x.numAgents S A₁ sub.1.2 p.1 alloc₁ alloc₂
        rawSubAnnotatedEnvy x.toRaw sub alloc' ≤ rawSubAnnotatedEnvy x.toRaw sub allocStar ∧
        (rawSubAnnotatedEnvy x.toRaw sub alloc' = rawSubAnnotatedEnvy x.toRaw sub allocStar →
          rawSubHappy x.toRaw sub allocStar ≤ rawSubHappy x.toRaw sub alloc') := by
  set s := sub.1.1.length
  set k := S.length
  have hHlen : sub.1.2.length = s := hsub.1.symm
  -- Build exact house-index function `f : Fin k → Fin s` for `allocStar` on `S`.
  have hf_ex : ∀ i : Fin k, ∃ j : Fin s, sub.1.2.getD j.val 0 = allocStar.getD S[i.val] 0 := by
    intro i
    have hmem : allocStar.getD S[i.val] 0 ∈ sub.1.2 :=
      hstar.2.1 _ (hSsub _ (List.getElem_mem i.isLt))
    obtain ⟨j, hjlt, hjget⟩ := List.getElem_of_mem hmem
    exact ⟨⟨j, hHlen ▸ hjlt⟩, by rw [list_getD_eq_getElem sub.1.2 0 hjlt]; exact hjget⟩
  choose f hf_eq using hf_ex
  -- Compute exact `H_rem` determined by `f`.
  let hs_f : List ℕ := (List.finRange k).map fun i => (f i).val
  have hhs_f_get : ∀ i : Fin k, hs_f.getD i.val 0 = (f i).val := fun i => by
    have hlt : i.val < hs_f.length := by simp [hs_f]
    rw [list_getD_eq_getElem hs_f 0 hlt]; simp [hs_f]
  have hhs_f_lt : ∀ i < k, hs_f.getD i 0 < sub.1.2.length := fun i hi => by
    rw [hhs_f_get ⟨i, hi⟩, hHlen]; exact (f ⟨i, hi⟩).isLt
  have hhs_f_inj : ∀ i < k, ∀ j < k, hs_f.getD i 0 = hs_f.getD j 0 → i = j := by
    intro i hi j hj heq
    rw [hhs_f_get ⟨i, hi⟩, hhs_f_get ⟨j, hj⟩] at heq
    have h1 : allocStar.getD S[i] 0 = allocStar.getD S[j] 0 := by
      rw [← hf_eq ⟨i, hi⟩, ← hf_eq ⟨j, hj⟩, heq]
    have hS_eq := hstar.2.2.1 S[i] (hSsub _ (List.getElem_mem hi))
      S[j] (hSsub _ (List.getElem_mem hj)) h1
    have hfin : (⟨i, hi⟩ : Fin S.length) = ⟨j, hj⟩ :=
      List.nodup_iff_injective_getElem.mp hSnod hS_eq
    exact congrArg Fin.val hfin
  have hk_le_s : k ≤ s := by
    change S.length ≤ sub.1.1.length
    rw [← List.toFinset_card_of_nodup hSnod, ← List.toFinset_card_of_nodup hsub.2.1]
    exact Finset.card_le_card fun a ha =>
      List.mem_toFinset.mpr (hSsub a (List.mem_toFinset.mp ha))
  set H_rem_f := sepBranchHRem sub.1.2 k hs_f
  have hHrem_f_len : H_rem_f.length = s - k := by
    rw [sepBranchHRem_length hsub.2.2.2.1 hhs_f_lt hhs_f_inj, hHlen]
  -- Define exact bitvector `g : Fin s → Bool`:
  -- indices `j < s - k` select `H_rem_f[j] ∈ allocStar(A₁)`,
  -- indices `s - k + idx` select `¬ rawSubEnvious ... allocStar S[idx]`.
  let g : Fin s → Bool := fun j =>
    if j.val < s - k then
      A₁.any fun a => decide (allocStar.getD a 0 = H_rem_f.getD j.val 0)
    else
      !rawSubEnvious x.toRaw sub allocStar (S.getD (j.val - (s - k)) 0)
  obtain ⟨t, ht_lt, hhs_t, hbs_t⟩ := exists_nat_sepPairOfNat_eq hs_pos k s f g
  refine ⟨t, ht_lt, ?_⟩
  set p := sepPairOfNat s k s t
  set hs := p.1
  set bs := p.2
  have hhs_eq : ∀ (i : ℕ) (hi : i < k), hs.getD i 0 = (f ⟨i, hi⟩).val := fun i hi => hhs_t ⟨i, hi⟩
  have hhs_val : ∀ (i : ℕ) (hi : i < k),
      sub.1.2.getD (hs.getD i 0) 0 = allocStar.getD (S[i]'hi) 0 := fun i hi => by
    rw [hhs_eq i hi]; exact hf_eq ⟨i, hi⟩
  have hHrem_eq : sepBranchHRem sub.1.2 k hs = H_rem_f := by
    unfold H_rem_f sepBranchHRem
    congr 1; funext h; congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hilt, heq⟩
      exact ⟨i, hilt, by rw [hhs_eq i hilt, ← hhs_f_get ⟨i, hilt⟩] at heq; exact heq⟩
    · rintro ⟨i, hilt, heq⟩
      exact ⟨i, hilt, by rw [hhs_eq i hilt, ← hhs_f_get ⟨i, hilt⟩]; exact heq⟩
  have hHrem_nod : H_rem_f.Nodup := List.Nodup.filter _ hsub.2.2.2.1
  -- Characterize `H₁` and `H₂` under `(hs, bs)` as `allocStar(A₁)` and `allocStar(A₂)`.
  have hH1_mem : ∀ h, h ∈ sepBranchH1 H_rem_f bs ↔ ∃ a ∈ A₁, allocStar.getD a 0 = h := by
    intro h
    simp only [sepBranchH1, List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨j, ⟨hjlt, hbj⟩, rfl⟩
      have hjs : j < s := by omega
      rw [hbs_t ⟨j, hjs⟩] at hbj
      simp only [g, show j < s - k by omega, ↓reduceIte, List.any_eq_true, decide_eq_true_eq] at hbj
      exact hbj
    · rintro ⟨a, ha1, rfl⟩
      have ha_sub := (hA1sub a ha1).1
      have hmem_rem : allocStar.getD a 0 ∈ H_rem_f := by
        refine (mem_sepBranchHRem_iff hsub.2.2.2.1 hhs_f_lt _).mpr ⟨hstar.2.1 a ha_sub, ?_⟩
        intro i hi heq
        rw [hhs_f_get ⟨i, hi⟩, hf_eq ⟨i, hi⟩] at heq
        have ha_eq := hstar.2.2.1 S[i] (hSsub _ (List.getElem_mem hi)) a ha_sub heq
        exact (hA1sub a ha1).2 (ha_eq ▸ List.getElem_mem hi)
      obtain ⟨j, hjlt, hjget⟩ := List.getElem_of_mem hmem_rem
      have hjs : j < s := by omega
      refine ⟨j, ⟨hjlt, ?_⟩, by rw [list_getD_eq_getElem H_rem_f 0 hjlt]; exact hjget⟩
      rw [hbs_t ⟨j, hjs⟩]
      simp only [g, show j < s - k by omega, ↓reduceIte, List.any_eq_true, decide_eq_true_eq]
      exact ⟨a, ha1, by rw [list_getD_eq_getElem H_rem_f 0 hjlt, hjget]⟩
  have hH2_mem : ∀ h, h ∈ sepBranchH2 H_rem_f bs ↔ ∃ a ∈ A₂, allocStar.getD a 0 = h := by
    intro h
    simp only [sepBranchH2, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true']
    constructor
    · rintro ⟨j, ⟨hjlt, hbj⟩, rfl⟩
      have hjs : j < s := by omega
      rw [hbs_t ⟨j, hjs⟩] at hbj
      simp only [g, show j < s - k by omega, ↓reduceIte] at hbj
      have hnotA1 : ∀ a ∈ A₁, allocStar.getD a 0 ≠ H_rem_f.getD j 0 := by
        intro a ha1 heq
        have ht : (A₁.any fun a => decide (allocStar.getD a 0 = H_rem_f.getD j 0)) = true :=
          List.any_eq_true.mpr ⟨a, ha1, decide_eq_true heq⟩
        rw [ht] at hbj; exact Bool.noConfusion hbj
      have hmem_rem : H_rem_f.getD j 0 ∈ H_rem_f := by
        rw [list_getD_eq_getElem H_rem_f 0 hjlt]; exact List.getElem_mem hjlt
      have hmem_H : H_rem_f.getD j 0 ∈ sub.1.2 := (List.mem_filter.mp hmem_rem).1
      -- `allocStar` maps `sub.1.1` bijectively to `sub.1.2` since both have length `s` and `Nodup`.
      have hsurj : ∀ h' ∈ sub.1.2, ∃ a ∈ sub.1.1, allocStar.getD a 0 = h' := by
        have himg_eq : sub.1.1.toFinset.image (fun a => allocStar.getD a 0) = sub.1.2.toFinset := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro y hy
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
            exact List.mem_toFinset.mpr (hstar.2.1 a (List.mem_toFinset.mp ha))
          · rw [Finset.card_image_of_injOn]
            · rw [List.toFinset_card_of_nodup hsub.2.1, List.toFinset_card_of_nodup hsub.2.2.2.1,
                hsub.1]
            · intro a ha b hb heq
              exact hstar.2.2.1 a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) heq
        intro h' hh'
        have hmem_im : h' ∈ sub.1.1.toFinset.image (fun a => allocStar.getD a 0) :=
          himg_eq ▸ List.mem_toFinset.mpr hh'
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hmem_im
        exact ⟨a, List.mem_toFinset.mp ha, rfl⟩
      obtain ⟨a, ha_sub, ha_eq⟩ := hsurj _ hmem_H
      rcases hpart a ha_sub with haS | ha1 | ha2
      · exfalso
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem haS
        have hrem_f := (mem_sepBranchHRem_iff hsub.2.2.2.1 hhs_f_lt _).mp hmem_rem
        exact hrem_f.2 i hi (by rw [hhs_f_get ⟨i, hi⟩, hf_eq ⟨i, hi⟩, ha_eq])
      · exact absurd ha_eq (hnotA1 a ha1)
      · exact ⟨a, ha2, ha_eq⟩
    · rintro ⟨a, ha2, rfl⟩
      have ha_sub := (hA2sub a ha2).1
      have hmem_rem : allocStar.getD a 0 ∈ H_rem_f := by
        refine (mem_sepBranchHRem_iff hsub.2.2.2.1 hhs_f_lt _).mpr ⟨hstar.2.1 a ha_sub, ?_⟩
        intro i hi heq
        rw [hhs_f_get ⟨i, hi⟩, hf_eq ⟨i, hi⟩] at heq
        have ha_eq := hstar.2.2.1 S[i] (hSsub _ (List.getElem_mem hi)) a ha_sub heq
        exact (hA2sub a ha2).2 (ha_eq ▸ List.getElem_mem hi)
      obtain ⟨j, hjlt, hjget⟩ := List.getElem_of_mem hmem_rem
      have hjs : j < s := by omega
      refine ⟨j, ⟨hjlt, ?_⟩, by rw [list_getD_eq_getElem H_rem_f 0 hjlt]; exact hjget⟩
      rw [hbs_t ⟨j, hjs⟩]
      simp only [g, show j < s - k by omega, ↓reduceIte]
      rw [Bool.eq_false_iff]; intro h
      obtain ⟨b, hb1, hbeq⟩ := List.any_eq_true.mp h
      rw [decide_eq_true_eq, list_getD_eq_getElem H_rem_f 0 hjlt, hjget] at hbeq
      have hba := hstar.2.2.1 b (hA1sub b hb1).1 a ha_sub hbeq
      exact hdisj12 b hb1 (hba ▸ ha2)
  have hH1_len : (sepBranchH1 H_rem_f bs).length = A₁.length := by
    have hnod1 := (sepBranchH1_H2_partition hHrem_nod bs).1
    rw [← List.toFinset_card_of_nodup hnod1, ← List.toFinset_card_of_nodup hA1nod]
    have heq_im : (sepBranchH1 H_rem_f bs).toFinset =
        A₁.toFinset.image fun a => allocStar.getD a 0 := by
      ext h
      simp only [List.mem_toFinset, Finset.mem_image, hH1_mem]
    rw [heq_im, Finset.card_image_of_injOn]
    intro a ha b hb heq
    exact hstar.2.2.1 a (hA1sub a (List.mem_toFinset.mp ha)).1
      b (hA1sub b (List.mem_toFinset.mp hb)).1 heq
  -- 1. Branch passes `sepBranchValid`.
  have hbr_valid : sepBranchValid x.toRaw sub S A₁ hs bs = true := by
    unfold sepBranchValid
    simp only [GHAInstance.toRaw_eq]
    rw [hHrem_eq]
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨⟨fun i hi => ⟨by rw [hhs_eq i hi, hHlen]; exact (f ⟨i, hi⟩).isLt, fun j hj => ?_⟩,
      fun i hi => ?_⟩, hH1_len⟩
    · by_cases hij : i = j
      · exact Or.inl hij
      · right; intro heq
        rw [hhs_eq i hi, hhs_eq j hj] at heq
        have h1 : hs_f.getD i 0 = hs_f.getD j 0 := by
          rw [hhs_f_get ⟨i, hi⟩, hhs_f_get ⟨j, hj⟩]; exact heq
        exact hij (hhs_f_inj i hi j hj h1)
    · rw [list_getD_eq_getElem S 0 hi, hhs_val i hi]
      exact hstar.2.2.2 S[i] (hSsub _ (List.getElem_mem hi))
  -- 2. `allocStar` respects `F_new` on `A₁` and `A₂`.
  have hstar_Fnew : ∀ a ∈ sub.1.1, a ∉ S →
      (sepBuildChildren x.toRaw sub S A₁ A₂ hs bs).1.2.1.getD
        (a * x.numHouses + allocStar.getD a 0) false = true := by
    intro a ha_sub ha_notS
    have halt : a < x.numAgents := hsub.2.2.1 a ha_sub
    have hhlt : allocStar.getD a 0 < x.numHouses := hsub.2.2.2.2.1 _ (hstar.2.1 a ha_sub)
    rw [getD_F_new halt hhlt, Bool.and_eq_true]
    refine ⟨hstar.2.2.2 a ha_sub, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]; intro hany
    obtain ⟨idx, hidx_mem, hcond⟩ := List.any_eq_true.mp hany
    have hidx : idx < k := List.mem_range.mp hidx_mem
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨⟨⟨hinR, hbs_idx⟩, hadj⟩, hpref⟩ := hcond
    have hidx_s : s - k + idx < s := by omega
    rw [hbs_t ⟨s - k + idx, hidx_s⟩] at hbs_idx
    simp only [g, show ¬ (s - k + idx < s - k) by omega, ↓reduceIte,
      show s - k + idx - (s - k) = idx by omega, Bool.not_eq_true'] at hbs_idx
    -- `hbs_idx` says `S[idx]` is NOT envious under `allocStar`, contradicting `hinR`, `hadj`,
    -- `hpref`!
    have hSidx_lt : S[idx] < x.numAgents := hsub.2.2.1 _ (hSsub _ (List.getElem_mem hidx))
    unfold sepInR at hinR
    simp only [GHAInstance.toRaw_eq] at hinR
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hinR
    rw [list_getD_eq_getElem S 0 hidx, hhs_val idx hidx] at hinR
    have hnotp : x.prefBits.getD (S[idx] * x.numHouses + allocStar.getD S[idx] 0) false = false :=
      hinR.1.1
    rw [list_getD_eq_getElem S 0 hidx] at hadj hpref hbs_idx
    have henv_true : rawSubEnvious x.toRaw sub allocStar S[idx] = true := by
      unfold rawSubEnvious
      simp only [GHAInstance.toRaw_eq]
      rw [hnotp]
      simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨a, ha_sub, Bool.and_eq_true_iff.mpr ⟨hadj, hpref⟩⟩
    rw [henv_true] at hbs_idx
    exact Bool.noConfusion hbs_idx
  have hstar_v1 : ValidSubAlloc x (sepBuildChildren x.toRaw sub S A₁ A₂ hs bs).1 allocStar := by
    refine ⟨hstar.1, fun a ha1 => ?_, fun a ha1 b hb1 heq =>
      hstar.2.2.1 a (hA1sub a ha1).1 b (hA1sub b hb1).1 heq,
      fun a ha1 => hstar_Fnew a (hA1sub a ha1).1 (hA1sub a ha1).2⟩
    change allocStar.getD a 0 ∈ sepBranchH1 (sepBranchHRem sub.1.2 k hs) bs
    rw [hHrem_eq, hH1_mem]; exact ⟨a, ha1, rfl⟩
  have hstar_v2 : ValidSubAlloc x (sepBuildChildren x.toRaw sub S A₁ A₂ hs bs).2 allocStar := by
    refine ⟨hstar.1, fun a ha2 => ?_, fun a ha2 b hb2 heq =>
      hstar.2.2.1 a (hA2sub a ha2).1 b (hA2sub b hb2).1 heq,
      fun a ha2 => hstar_Fnew a (hA2sub a ha2).1 (hA2sub a ha2).2⟩
    change allocStar.getD a 0 ∈ sepBranchH2 (sepBranchHRem sub.1.2 k hs) bs
    rw [hHrem_eq, hH2_mem]; exact ⟨a, ha2, rfl⟩
  refine ⟨hbr_valid, hstar_v1, hstar_v2, fun alloc₁ alloc₂ hopt1 hopt2 => ?_⟩
  set ch := sepBuildChildren x.toRaw sub S A₁ A₂ hs bs
  set alloc' := sepMergeAlloc x.numAgents S A₁ sub.1.2 hs alloc₁ alloc₂
  -- Helper: agreement of `rawSubEnvious` on `A₁` and `A₂` between parent `sub` and children
  -- `ch.1`/`ch.2`.
  have henv_A1_agree : ∀ (al : List ℕ) (al1 : List ℕ),
      (∀ (i : ℕ) (hi : i < k), al.getD (S[i]'hi) 0 = sub.1.2.getD (hs.getD i 0) 0) →
      (∀ u ∈ A₁, al.getD u 0 = al1.getD u 0) →
      ∀ a ∈ A₁, rawSubEnvious x.toRaw sub al a = rawSubEnvious x.toRaw ch.1 al1 a := by
    intro al al1 hS_ag h1_ag a ha1
    have halt : a < x.numAgents := hsub.2.2.1 a (hA1sub a ha1).1
    unfold rawSubEnvious
    simp only [GHAInstance.toRaw_eq]
    rw [h1_ag a ha1]
    change (!x.prefBits.getD (a * x.numHouses + al1.getD a 0) false &&
        (sub.2.2.getD a false || sub.1.1.any fun a' =>
          x.adjBits.getD (a * x.numAgents + a') false &&
          x.prefBits.getD (a * x.numHouses + al.getD a' 0) false)) =
      (!x.prefBits.getD (a * x.numHouses + al1.getD a 0) false &&
        (ch.1.2.2.getD a false || A₁.any fun a' =>
          x.adjBits.getD (a * x.numAgents + a') false &&
          x.prefBits.getD (a * x.numHouses + al1.getD a' 0) false))
    congr 1
    rw [getD_B_new halt]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.mem_range]
    constructor
    · rintro (hB | ⟨a', ha'sub, hadj, hp⟩)
      · exact Or.inl (Or.inl hB)
      · rcases hpart a' ha'sub with ha'S | ha'1 | ha'2
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha'S
          refine Or.inl (Or.inr ⟨i, hi, ?_, ?_⟩)
          · rwa [list_getD_eq_getElem S 0 hi]
          · rwa [hS_ag i hi] at hp
        · exact Or.inr ⟨a', ha'1, hadj, h1_ag a' ha'1 ▸ hp⟩
        · exfalso
          have ha'lt : a' < x.numAgents := hsub.2.2.1 a' ha'sub
          rw [x.getD_adjBits ⟨a, halt⟩ ⟨a', ha'lt⟩] at hadj
          exact hnoedge a ha1 a' ha'2 halt ha'lt hadj
    · rintro ((hB | ⟨i, hi, hadj, hp⟩) | ⟨a', ha'1, hadj, hp⟩)
      · exact Or.inl hB
      · rw [list_getD_eq_getElem S 0 hi] at hadj
        exact Or.inr ⟨S[i], hSsub _ (List.getElem_mem hi), hadj, by rwa [hS_ag i hi]⟩
      · exact Or.inr ⟨a', (hA1sub a' ha'1).1, hadj, by rwa [h1_ag a' ha'1]⟩
  have henv_A2_agree : ∀ (al : List ℕ) (al2 : List ℕ),
      (∀ (i : ℕ) (hi : i < k), al.getD (S[i]'hi) 0 = sub.1.2.getD (hs.getD i 0) 0) →
      (∀ u ∈ A₂, al.getD u 0 = al2.getD u 0) →
      ∀ a ∈ A₂, rawSubEnvious x.toRaw sub al a = rawSubEnvious x.toRaw ch.2 al2 a := by
    intro al al2 hS_ag h2_ag a ha2
    have halt : a < x.numAgents := hsub.2.2.1 a (hA2sub a ha2).1
    unfold rawSubEnvious
    simp only [GHAInstance.toRaw_eq]
    rw [h2_ag a ha2]
    change (!x.prefBits.getD (a * x.numHouses + al2.getD a 0) false &&
        (sub.2.2.getD a false || sub.1.1.any fun a' =>
          x.adjBits.getD (a * x.numAgents + a') false &&
          x.prefBits.getD (a * x.numHouses + al.getD a' 0) false)) =
      (!x.prefBits.getD (a * x.numHouses + al2.getD a 0) false &&
        (ch.1.2.2.getD a false || A₂.any fun a' =>
          x.adjBits.getD (a * x.numAgents + a') false &&
          x.prefBits.getD (a * x.numHouses + al2.getD a' 0) false))
    congr 1
    rw [getD_B_new halt]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.mem_range]
    constructor
    · rintro (hB | ⟨a', ha'sub, hadj, hp⟩)
      · exact Or.inl (Or.inl hB)
      · rcases hpart a' ha'sub with ha'S | ha'1 | ha'2
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha'S
          refine Or.inl (Or.inr ⟨i, hi, ?_, ?_⟩)
          · rwa [list_getD_eq_getElem S 0 hi]
          · rwa [hS_ag i hi] at hp
        · exfalso
          have ha'lt : a' < x.numAgents := hsub.2.2.1 a' ha'sub
          rw [x.getD_adjBits ⟨a, halt⟩ ⟨a', ha'lt⟩] at hadj
          have hadj' : x.graph.Adj ⟨a, halt⟩ ⟨a', ha'lt⟩ := hadj
          exact hnoedge a' ha'1 a ha2 ha'lt halt hadj'.symm
        · exact Or.inr ⟨a', ha'2, hadj, h2_ag a' ha'2 ▸ hp⟩
    · rintro ((hB | ⟨i, hi, hadj, hp⟩) | ⟨a', ha'2, hadj, hp⟩)
      · exact Or.inl hB
      · rw [list_getD_eq_getElem S 0 hi] at hadj
        exact Or.inr ⟨S[i], hSsub _ (List.getElem_mem hi), hadj, by rwa [hS_ag i hi]⟩
      · exact Or.inr ⟨a', (hA2sub a' ha'2).1, hadj, by rwa [h2_ag a' ha'2]⟩
  -- On `S`, every agent non-envious under `allocStar` is also non-envious under `alloc'`.
  have hS_imp : ∀ a ∈ S, rawSubEnvious x.toRaw sub alloc' a = true →
      rawSubEnvious x.toRaw sub allocStar a = true := by
    intro a haS henv'
    by_contra hnot
    have hbf : rawSubEnvious x.toRaw sub allocStar a = false := Bool.eq_false_iff.mpr hnot
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem haS
    have halt : S[idx] < x.numAgents := hsub.2.2.1 _ (hSsub _ (List.getElem_mem hidx))
    have halloc'_S : alloc'.getD S[idx] 0 = allocStar.getD S[idx] 0 := by
      rw [getD_sepMergeAlloc_inS hSnod hidx halt, hhs_val idx hidx]
    unfold rawSubEnvious at henv' hbf
    simp only [GHAInstance.toRaw_eq] at henv' hbf
    rw [halloc'_S] at henv'
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, List.any_eq_true] at henv'
    obtain ⟨hnotp, hB | ⟨a', ha'sub, hadj, hpa'⟩⟩ := henv'
    · rw [hnotp, hB] at hbf; simp at hbf
    · rcases hpart a' ha'sub with ha'S | ha'1 | ha'2
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha'S
        have ha'lt : S[j] < x.numAgents := hsub.2.2.1 _ (hSsub _ (List.getElem_mem hj))
        rw [getD_sepMergeAlloc_inS hSnod hj ha'lt, hhs_val j hj] at hpa'
        have ht : (!x.prefBits.getD (S[idx] * x.numHouses + allocStar.getD S[idx] 0) false &&
            (sub.2.2.getD S[idx] false || sub.1.1.any fun a' =>
              x.adjBits.getD (S[idx] * x.numAgents + a') false &&
              x.prefBits.getD (S[idx] * x.numHouses + allocStar.getD a' 0) false)) = true := by
          rw [hnotp]; simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
          exact Or.inr ⟨S[j], ha'sub, Bool.and_eq_true_iff.mpr ⟨hadj, hpa'⟩⟩
        rw [ht] at hbf; exact Bool.noConfusion hbf
      · -- `a' ∈ A₁`: `alloc₁` respects `F_new`, which forbids `h ∈ P_{S[idx]}` since `S[idx] ∈ K*`!
        have ha'lt : a' < x.numAgents := hsub.2.2.1 a' ha'sub
        rw [getD_sepMergeAlloc_inA1 ha'lt (hA1sub a' ha'1).2 ha'1] at hpa'
        have hhlt : alloc₁.getD a' 0 < x.numHouses := by
          have hmem1 := hopt1.1.2.1 a' ha'1
          change alloc₁.getD a' 0 ∈ sepBranchH1 (sepBranchHRem sub.1.2 k hs) bs at hmem1
          rw [hHrem_eq] at hmem1
          exact hsub.2.2.2.2.1 _
            (List.mem_filter.mp ((sepBranchH1_H2_partition hHrem_nod bs).2.2.1 _ hmem1)).1
        have hf1 := hopt1.1.2.2.2 a' ha'1
        rw [getD_F_new ha'lt hhlt, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at hf1
        refine hf1.2 (List.any_eq_true.mpr ⟨idx, List.mem_range.mpr hidx, ?_⟩)
        simp only [Bool.and_eq_true]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · unfold sepInR; simp only [GHAInstance.toRaw_eq]
          rw [list_getD_eq_getElem S 0 hidx, hhs_val idx hidx, hnotp]
          simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
          constructor
          · rw [Bool.eq_false_iff]; intro hB
            rw [hnotp, hB] at hbf; simp at hbf
          · rw [Bool.eq_false_iff]; intro hanyS
            obtain ⟨j, hj_mem, hpair⟩ := List.any_eq_true.mp hanyS
            have hj : j < k := List.mem_range.mp hj_mem
            rw [list_getD_eq_getElem S 0 hj, hhs_val j hj] at hpair
            have ht : (!x.prefBits.getD (S[idx] * x.numHouses + allocStar.getD S[idx] 0) false &&
                (sub.2.2.getD S[idx] false || sub.1.1.any fun u =>
                  x.adjBits.getD (S[idx] * x.numAgents + u) false &&
                  x.prefBits.getD (S[idx] * x.numHouses + allocStar.getD u 0) false)) = true := by
              rw [hnotp]; simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true,
                List.any_eq_true]
              exact Or.inr ⟨S[j], hSsub _ (List.getElem_mem hj), hpair⟩
            rw [ht] at hbf; exact Bool.noConfusion hbf
        · have hidx_s : s - k + idx < s := by omega
          rw [hbs_t ⟨s - k + idx, hidx_s⟩]
          simp only [g, show ¬ (s - k + idx < s - k) by omega, ↓reduceIte,
            show s - k + idx - (s - k) = idx by omega, list_getD_eq_getElem S 0 hidx,
            rawSubEnvious]
          simp only [GHAInstance.toRaw_eq]; rw [hbf]; rfl
        · rwa [list_getD_eq_getElem S 0 hidx]
        · rwa [list_getD_eq_getElem S 0 hidx]
      · -- `a' ∈ A₂`: identical to `a' ∈ A₁`.
        have ha'lt : a' < x.numAgents := hsub.2.2.1 a' ha'sub
        rw [getD_sepMergeAlloc_inA2 ha'lt (hA2sub a' ha'2).2 (fun h => hdisj12 a' h ha'2)] at hpa'
        have hhlt : alloc₂.getD a' 0 < x.numHouses := by
          have hmem2 := hopt2.1.2.1 a' ha'2
          change alloc₂.getD a' 0 ∈ sepBranchH2 (sepBranchHRem sub.1.2 k hs) bs at hmem2
          rw [hHrem_eq] at hmem2
          exact hsub.2.2.2.2.1 _
            (List.mem_filter.mp ((sepBranchH1_H2_partition hHrem_nod bs).2.2.2.1 _ hmem2)).1
        have hf2 := hopt2.1.2.2.2 a' ha'2
        change (sepBuildChildren x.toRaw sub S A₁ A₂ hs bs).1.2.1.getD
          (a' * x.numHouses + alloc₂.getD a' 0) false = true at hf2
        rw [getD_F_new ha'lt hhlt, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at hf2
        refine hf2.2 (List.any_eq_true.mpr ⟨idx, List.mem_range.mpr hidx, ?_⟩)
        simp only [Bool.and_eq_true]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · unfold sepInR; simp only [GHAInstance.toRaw_eq]
          rw [list_getD_eq_getElem S 0 hidx, hhs_val idx hidx, hnotp]
          simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
          constructor
          · rw [Bool.eq_false_iff]; intro hB
            rw [hnotp, hB] at hbf; simp at hbf
          · rw [Bool.eq_false_iff]; intro hanyS
            obtain ⟨j, hj_mem, hpair⟩ := List.any_eq_true.mp hanyS
            have hj : j < k := List.mem_range.mp hj_mem
            rw [list_getD_eq_getElem S 0 hj, hhs_val j hj] at hpair
            have ht : (!x.prefBits.getD (S[idx] * x.numHouses + allocStar.getD S[idx] 0) false &&
                (sub.2.2.getD S[idx] false || sub.1.1.any fun u =>
                  x.adjBits.getD (S[idx] * x.numAgents + u) false &&
                  x.prefBits.getD (S[idx] * x.numHouses + allocStar.getD u 0) false)) = true := by
              rw [hnotp]; simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true,
                List.any_eq_true]
              exact Or.inr ⟨S[j], hSsub _ (List.getElem_mem hj), hpair⟩
            rw [ht] at hbf; exact Bool.noConfusion hbf
        · have hidx_s : s - k + idx < s := by omega
          rw [hbs_t ⟨s - k + idx, hidx_s⟩]
          simp only [g, show ¬ (s - k + idx < s - k) by omega, ↓reduceIte,
            show s - k + idx - (s - k) = idx by omega, list_getD_eq_getElem S 0 hidx,
            rawSubEnvious]
          simp only [GHAInstance.toRaw_eq]; rw [hbf]; rfl
        · rwa [list_getD_eq_getElem S 0 hidx]
        · rwa [list_getD_eq_getElem S 0 hidx]
  -- Combine the 3 parts for envy and happiness!
  have hS_envy_le : (S.filter fun a => rawSubEnvious x.toRaw sub alloc' a).length ≤
      (S.filter fun a => rawSubEnvious x.toRaw sub allocStar a).length := by
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ hSnod),
      ← List.toFinset_card_of_nodup (List.Nodup.filter _ hSnod)]
    refine Finset.card_le_card fun a ha => ?_
    have hf := List.mem_filter.mp (List.mem_toFinset.mp ha)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hf.1, hS_imp a hf.1 hf.2⟩)
  have hA1_envy_eq' : (A₁.filter fun a => rawSubEnvious x.toRaw sub alloc' a).length =
      rawSubAnnotatedEnvy x.toRaw ch.1 alloc₁ := by
    unfold rawSubAnnotatedEnvy
    congr 1
    refine List.filter_congr fun a ha => henv_A1_agree alloc' alloc₁
      (fun i hi => getD_sepMergeAlloc_inS hSnod hi (hsub.2.2.1 _ (hSsub _ (List.getElem_mem hi))))
      (fun u hu => getD_sepMergeAlloc_inA1 (hsub.2.2.1 u (hA1sub u hu).1) (hA1sub u hu).2 hu) a ha
  have hA1_envy_eqS : (A₁.filter fun a => rawSubEnvious x.toRaw sub allocStar a).length =
      rawSubAnnotatedEnvy x.toRaw ch.1 allocStar := by
    unfold rawSubAnnotatedEnvy
    congr 1
    refine List.filter_congr fun a ha => henv_A1_agree allocStar allocStar
      (fun i hi => (hhs_val i hi).symm) (fun _ _ => rfl) a ha
  have hA2_envy_eq' : (A₂.filter fun a => rawSubEnvious x.toRaw sub alloc' a).length =
      rawSubAnnotatedEnvy x.toRaw ch.2 alloc₂ := by
    unfold rawSubAnnotatedEnvy
    congr 1
    refine List.filter_congr fun a ha => henv_A2_agree alloc' alloc₂
      (fun i hi => getD_sepMergeAlloc_inS hSnod hi (hsub.2.2.1 _ (hSsub _ (List.getElem_mem hi))))
      (fun u hu => getD_sepMergeAlloc_inA2 (hsub.2.2.1 u (hA2sub u hu).1) (hA2sub u hu).2
        (fun h => hdisj12 u h hu)) a ha
  have hA2_envy_eqS : (A₂.filter fun a => rawSubEnvious x.toRaw sub allocStar a).length =
      rawSubAnnotatedEnvy x.toRaw ch.2 allocStar := by
    unfold rawSubAnnotatedEnvy
    congr 1
    refine List.filter_congr fun a ha => henv_A2_agree allocStar allocStar
      (fun i hi => (hhs_val i hi).symm) (fun _ _ => rfl) a ha
  have hopt1_star := hopt1.2 allocStar hstar_v1
  have hopt2_star := hopt2.2 allocStar hstar_v2
  have htot' : rawSubAnnotatedEnvy x.toRaw sub alloc' =
      (S.filter fun a => rawSubEnvious x.toRaw sub alloc' a).length +
      rawSubAnnotatedEnvy x.toRaw ch.1 alloc₁ + rawSubAnnotatedEnvy x.toRaw ch.2 alloc₂ := by
    conv_lhs => unfold rawSubAnnotatedEnvy
    rw [filter_length_three_partition hsub.2.1 hSnod hA1nod hA2nod hSsub hA1sub hA2sub hdisj12
      hpart, hA1_envy_eq', hA2_envy_eq']
  have htotS : rawSubAnnotatedEnvy x.toRaw sub allocStar =
      (S.filter fun a => rawSubEnvious x.toRaw sub allocStar a).length +
      rawSubAnnotatedEnvy x.toRaw ch.1 allocStar + rawSubAnnotatedEnvy x.toRaw ch.2 allocStar := by
    conv_lhs => unfold rawSubAnnotatedEnvy
    rw [filter_length_three_partition hsub.2.1 hSnod hA1nod hA2nod hSsub hA1sub hA2sub hdisj12
      hpart, hA1_envy_eqS, hA2_envy_eqS]
  refine ⟨by omega, fun heq_envy => ?_⟩
  have heq1 : rawSubAnnotatedEnvy x.toRaw ch.1 alloc₁ =
      rawSubAnnotatedEnvy x.toRaw ch.1 allocStar := by omega
  have heq2 : rawSubAnnotatedEnvy x.toRaw ch.2 alloc₂ =
      rawSubAnnotatedEnvy x.toRaw ch.2 allocStar := by omega
  have hh1 := hopt1_star.2 heq1
  have hh2 := hopt2_star.2 heq2
  have hhap' : rawSubHappy x.toRaw sub alloc' =
      (S.filter fun a => x.prefBits.getD (a * x.numHouses + allocStar.getD a 0) false).length +
      rawSubHappy x.toRaw ch.1 alloc₁ + rawSubHappy x.toRaw ch.2 alloc₂ := by
    unfold rawSubHappy
    simp only [GHAInstance.toRaw_eq]
    rw [filter_length_three_partition hsub.2.1 hSnod hA1nod hA2nod hSsub hA1sub hA2sub hdisj12
      hpart]
    congr 1
    · congr 1
      · congr 1; refine List.filter_congr fun a ha => ?_
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        rw [getD_sepMergeAlloc_inS hSnod hi (hsub.2.2.1 _ (hSsub _ (List.getElem_mem hi))),
          hhs_val i hi]
      · congr 1; refine List.filter_congr fun a ha => ?_
        rw [getD_sepMergeAlloc_inA1 (hsub.2.2.1 a (hA1sub a ha).1) (hA1sub a ha).2 ha]
    · congr 1; refine List.filter_congr fun a ha => ?_
      rw [getD_sepMergeAlloc_inA2 (hsub.2.2.1 a (hA2sub a ha).1) (hA2sub a ha).2
        (fun h => hdisj12 a h ha)]
  have hhapS : rawSubHappy x.toRaw sub allocStar =
      (S.filter fun a => x.prefBits.getD (a * x.numHouses + allocStar.getD a 0) false).length +
      rawSubHappy x.toRaw ch.1 allocStar + rawSubHappy x.toRaw ch.2 allocStar := by
    unfold rawSubHappy
    simp only [GHAInstance.toRaw_eq]
    rw [filter_length_three_partition hsub.2.1 hSnod hA1nod hA2nod hSsub hA1sub hA2sub hdisj12
      hpart]
    rfl
  omega

end Papers.arxiv_2505_00296

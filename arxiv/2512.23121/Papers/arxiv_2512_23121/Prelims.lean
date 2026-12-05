module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kacper Kluk, Jesper Nederlof, "Lower bounds
   on pure dynamic programming for connectivity problems on graphs of bounded path-width",
   arXiv:2512.23121, https://arxiv.org/abs/2512.23121. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth

import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Preliminaries for `arxiv-2512.23121`

This module formalizes Section 2 (Preliminaries) of Kluk and Nederlof (`arXiv:2512.23121`):

* Permutation cycle-type sets `singleCyclePerms` ($\bar{\mathcal{S}}_k$),
  `matchingPerms` ($\mathcal{S}_{2k}^2$), and `twoCyclePerms` ($\mathcal{S}_{2k}^k$), together
  with all four parts of Proposition 2.1 (`prop:sym_k`) for every $k \ge 1$.
* Digraph pathwidth via the underlying loopless `SimpleGraph` and `SimpleGraph.pathwidth` from
  `PaperLib.Combinatorics.StructuralDecomposition.Pathwidth`.

## Main definitions

* `Papers.arxiv_2512_23121.singleCyclePerms`: permutations of `Fin k` with a single cycle.
* `Papers.arxiv_2512_23121.matchingPerms`: fixed-point-free involutions of `Fin (2 * k)`.
* `Papers.arxiv_2512_23121.twoCyclePerms`: permutations of `Fin (2 * k)` with two `k`-cycles.
* `Papers.arxiv_2512_23121.digraphUnderlying`: underlying loopless undirected `SimpleGraph`.
* `Papers.arxiv_2512_23121.digraphPathwidth`: pathwidth of a finite `Digraph`.

## Main results

* `Papers.arxiv_2512_23121.card_singleCyclePerms`,
  `Papers.arxiv_2512_23121.card_matchingPerms`,
  `Papers.arxiv_2512_23121.card_twoCyclePerms`: part 1 of `prop:sym_k`.
* `Papers.arxiv_2512_23121.conjugacy_image_eq_cycleClass`: part 2 of `prop:sym_k`.
* `Papers.arxiv_2512_23121.card_conj_fiber`: part 3 of `prop:sym_k`.
* `Papers.arxiv_2512_23121.card_matchingPerms_mul_twoCycle`: part 4 of `prop:sym_k`.
-/

public section

namespace Papers.arxiv_2512_23121

open Equiv Equiv.Perm Finset Nat

/-! ### Permutation cycle-type sets and Proposition 2.1 (`prop:sym_k`) -/

/-- Permutations of `Fin k` having a single cycle (including `1 : Perm (Fin 1)` when `k = 1`).
Corresponds to $\bar{\mathcal{S}}_k$ in Section 2 of `arXiv:2512.23121`. -/
def singleCyclePerms (k : ℕ) : Finset (Perm (Fin k)) :=
  Finset.univ.filter fun σ => σ.partition.parts = {k}

/-- Permutations of `Fin (2 * k)` consisting of `k` disjoint `2`-cycles (fixed-point-free
involutions). Corresponds to $\mathcal{S}_{2k}^2$ in Section 2 of `arXiv:2512.23121`. -/
def matchingPerms (k : ℕ) : Finset (Perm (Fin (2 * k))) :=
  Finset.univ.filter fun σ => σ.partition.parts = Multiset.replicate k 2

/-- Permutations of `Fin (2 * k)` consisting of `2` disjoint `k`-cycles (including
`1 : Perm (Fin 2)` when `k = 1`). Corresponds to $\mathcal{S}_{2k}^k$. -/
def twoCyclePerms (k : ℕ) : Finset (Perm (Fin (2 * k))) :=
  Finset.univ.filter fun σ => σ.partition.parts = {k, k}

/-- The maximal set of permutations of `Fin k` having the same cycle type (partition) as `ρ`.
Corresponds to $\mathcal{Z}_k$ in `prop:sym_k`. -/
def cycleClass {k : ℕ} (ρ : Perm (Fin k)) : Finset (Perm (Fin k)) :=
  Finset.univ.filter fun σ => σ.partition = ρ.partition

lemma mem_singleCyclePerms {k : ℕ} {σ : Perm (Fin k)} :
    σ ∈ singleCyclePerms k ↔ σ.partition.parts = {k} := by
  simp [singleCyclePerms]

lemma mem_matchingPerms {k : ℕ} {σ : Perm (Fin (2 * k))} :
    σ ∈ matchingPerms k ↔ σ.partition.parts = Multiset.replicate k 2 := by
  simp [matchingPerms]

lemma mem_twoCyclePerms {k : ℕ} {σ : Perm (Fin (2 * k))} :
    σ ∈ twoCyclePerms k ↔ σ.partition.parts = {k, k} := by
  simp [twoCyclePerms]

lemma mem_cycleClass {k : ℕ} {ρ σ : Perm (Fin k)} :
    σ ∈ cycleClass ρ ↔ σ.partition = ρ.partition := by
  simp [cycleClass]

lemma mem_cycleClass_iff_isConj {k : ℕ} {ρ σ : Perm (Fin k)} :
    σ ∈ cycleClass ρ ↔ IsConj ρ σ := by
  rw [mem_cycleClass, Equiv.Perm.partition_eq_of_isConj, eq_comm]

lemma mem_singleCyclePerms_iff_cycleType {k : ℕ} (hk : 2 ≤ k) {σ : Perm (Fin k)} :
    σ ∈ singleCyclePerms k ↔ σ.cycleType = {k} := by
  rw [mem_singleCyclePerms]
  constructor
  · intro h
    have hf := Equiv.Perm.filter_parts_partition_eq_cycleType (σ := σ)
    rw [h] at hf
    have hfilt : Multiset.filter (fun n => 2 ≤ n) ({k} : Multiset ℕ) = {k} := by
      rw [Multiset.filter_eq_self]
      intro a ha
      rw [Multiset.mem_singleton.mp ha]
      exact hk
    rw [hfilt] at hf
    exact hf.symm
  · intro h
    rw [Equiv.Perm.parts_partition, h]
    have hsupp : #σ.support = k := by
      have := Equiv.Perm.sum_cycleType σ
      rw [h, Multiset.sum_singleton] at this
      exact this.symm
    simp [Fintype.card_fin, hsupp]

lemma mem_matchingPerms_iff_cycleType {k : ℕ} {σ : Perm (Fin (2 * k))} :
    σ ∈ matchingPerms k ↔ σ.cycleType = Multiset.replicate k 2 := by
  rw [mem_matchingPerms]
  constructor
  · intro h
    have hf := Equiv.Perm.filter_parts_partition_eq_cycleType (σ := σ)
    rw [h] at hf
    have hfilt : Multiset.filter (fun n => 2 ≤ n) (Multiset.replicate k 2) =
        Multiset.replicate k 2 := by
      rw [Multiset.filter_eq_self]
      intro a ha
      rw [Multiset.eq_of_mem_replicate ha]
    rw [hfilt] at hf
    exact hf.symm
  · intro h
    rw [Equiv.Perm.parts_partition, h]
    have hsupp : #σ.support = 2 * k := by
      have := Equiv.Perm.sum_cycleType σ
      rw [h, Multiset.sum_replicate, smul_eq_mul] at this
      omega
    simp [Fintype.card_fin, hsupp]

lemma mem_twoCyclePerms_iff_cycleType {k : ℕ} (hk : 2 ≤ k) {σ : Perm (Fin (2 * k))} :
    σ ∈ twoCyclePerms k ↔ σ.cycleType = {k, k} := by
  rw [mem_twoCyclePerms]
  constructor
  · intro h
    have hf := Equiv.Perm.filter_parts_partition_eq_cycleType (σ := σ)
    rw [h] at hf
    have hfilt : Multiset.filter (fun n => 2 ≤ n) ({k, k} : Multiset ℕ) = {k, k} := by
      rw [Multiset.filter_eq_self]
      intro a ha
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> exact hk
    rw [hfilt] at hf
    exact hf.symm
  · intro h
    rw [Equiv.Perm.parts_partition, h]
    have hsupp : #σ.support = 2 * k := by
      have := Equiv.Perm.sum_cycleType σ
      rw [h] at this
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at this
      omega
    simp [Fintype.card_fin, hsupp]

lemma singleCyclePerms_one : singleCyclePerms 1 = {1} := by
  ext σ
  rw [mem_singleCyclePerms, Finset.mem_singleton]
  have h1 : σ = 1 := Subsingleton.elim σ 1
  subst h1
  simp [Equiv.Perm.parts_partition]

lemma twoCyclePerms_one : twoCyclePerms 1 = {1} := by
  ext σ
  rw [mem_twoCyclePerms, Finset.mem_singleton]
  constructor
  · intro h
    have hf := Equiv.Perm.filter_parts_partition_eq_cycleType (σ := σ)
    rw [h] at hf
    have h0 : σ.cycleType = 0 := by
      rw [← hf]
      decide
    exact Equiv.Perm.cycleType_eq_zero.mp h0
  · rintro rfl
    simp [Equiv.Perm.parts_partition]

private lemma partition_conj_inv {k : ℕ} (ρ π : Perm (Fin k)) :
    (π⁻¹ * ρ * π).partition = ρ.partition :=
  (Equiv.Perm.partition_eq_of_isConj.mp
    (isConj_iff.mpr ⟨π⁻¹, by simp [mul_assoc]⟩)).symm

lemma conj_mem_singleCyclePerms {k : ℕ} {ρ π : Perm (Fin k)} (h : ρ ∈ singleCyclePerms k) :
    π⁻¹ * ρ * π ∈ singleCyclePerms k := by
  rw [mem_singleCyclePerms] at h ⊢
  rw [partition_conj_inv, h]

lemma conj_mem_matchingPerms {k : ℕ} {ρ π : Perm (Fin (2 * k))} (h : ρ ∈ matchingPerms k) :
    π⁻¹ * ρ * π ∈ matchingPerms k := by
  rw [mem_matchingPerms] at h ⊢
  rw [partition_conj_inv, h]

lemma conj_mem_twoCyclePerms {k : ℕ} {ρ π : Perm (Fin (2 * k))} (h : ρ ∈ twoCyclePerms k) :
    π⁻¹ * ρ * π ∈ twoCyclePerms k := by
  rw [mem_twoCyclePerms] at h ⊢
  rw [partition_conj_inv, h]

lemma singleCyclePerms_conj {k : ℕ} (π : Perm (Fin k)) {ρ : Perm (Fin k)}
    (h : ρ ∈ singleCyclePerms k) : π * ρ * π⁻¹ ∈ singleCyclePerms k := by
  simpa [inv_inv] using conj_mem_singleCyclePerms (π := π⁻¹) h

lemma matchingPerms_conj {k : ℕ} (π : Perm (Fin (2 * k))) {ρ : Perm (Fin (2 * k))}
    (h : ρ ∈ matchingPerms k) : π * ρ * π⁻¹ ∈ matchingPerms k := by
  simpa [inv_inv] using conj_mem_matchingPerms (π := π⁻¹) h

lemma twoCyclePerms_conj {k : ℕ} (π : Perm (Fin (2 * k))) {ρ : Perm (Fin (2 * k))}
    (h : ρ ∈ twoCyclePerms k) : π * ρ * π⁻¹ ∈ twoCyclePerms k := by
  simpa [inv_inv] using conj_mem_twoCyclePerms (π := π⁻¹) h

lemma mem_twoCyclePerms_one_iff {σ : Perm (Fin (2 * 1))} :
    σ ∈ twoCyclePerms 1 ↔ σ = 1 := by
  rw [twoCyclePerms_one, Finset.mem_singleton]

lemma mem_matchingPerms_iff_sq_and_no_fixed {k : ℕ} {σ : Perm (Fin (2 * k))} :
    σ ∈ matchingPerms k ↔ σ * σ = 1 ∧ ∀ x, σ x ≠ x := by
  rw [mem_matchingPerms_iff_cycleType]
  constructor
  · intro hct
    have hord : orderOf σ ∣ 2 := by
      rw [← Equiv.Perm.lcm_cycleType, hct]
      exact Multiset.lcm_dvd.mpr fun a ha => by rw [Multiset.eq_of_mem_replicate ha]
    have hsq : σ * σ = 1 := by
      rw [← sq]
      exact orderOf_dvd_iff_pow_eq_one.mp hord
    have hsupp : #σ.support = 2 * k := by
      have := Equiv.Perm.sum_cycleType σ
      rw [hct, Multiset.sum_replicate, smul_eq_mul] at this
      omega
    have huniv : σ.support = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hsupp)
    refine ⟨hsq, fun x => ?_⟩
    have hx : x ∈ σ.support := by rw [huniv]; exact Finset.mem_univ x
    exact Equiv.Perm.mem_support.mp hx
  · rintro ⟨hsq, hnofix⟩
    have h2 : ∀ a ∈ σ.cycleType, a = 2 := by
      intro a ha
      have hge : 2 ≤ a := Equiv.Perm.two_le_of_mem_cycleType ha
      have hdvd : a ∣ orderOf σ := by
        rw [← Equiv.Perm.lcm_cycleType]
        exact Multiset.dvd_lcm ha
      have hord : orderOf σ ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by simpa [sq] using hsq)
      have ha2 : a ∣ 2 := hdvd.trans hord
      have hle : a ≤ 2 := Nat.le_of_dvd (by norm_num) ha2
      omega
    have hrep : σ.cycleType = Multiset.replicate (Multiset.card σ.cycleType) 2 :=
      Multiset.eq_replicate.mpr ⟨rfl, h2⟩
    have hsupp : #σ.support = 2 * k := by
      have huniv : σ.support = Finset.univ := by
        ext x
        simp [Equiv.Perm.mem_support, hnofix x]
      simp [huniv]
    have hsum := Equiv.Perm.sum_cycleType σ
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, hsupp] at hsum
    have hcard : Multiset.card σ.cycleType = k := by omega
    rwa [hcard] at hrep

lemma mem_singleCyclePerms_iff_sameCycle {k : ℕ} (hk : 1 ≤ k) {σ : Perm (Fin k)} :
    σ ∈ singleCyclePerms k ↔ ∀ x y : Fin k, σ.SameCycle x y := by
  by_cases hk2 : 2 ≤ k
  · rw [mem_singleCyclePerms_iff_cycleType hk2]
    constructor
    · intro hct x y
      have hcyc : σ.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp (by simp [hct])
      have hsupp : σ.support = Finset.univ := by
        apply Finset.eq_univ_of_card
        have := Equiv.Perm.sum_cycleType σ
        rw [hct, Multiset.sum_singleton] at this
        simpa using this.symm
      exact hcyc.sameCycle (by rw [← Equiv.Perm.mem_support, hsupp]; exact Finset.mem_univ x)
        (by rw [← Equiv.Perm.mem_support, hsupp]; exact Finset.mem_univ y)
    · intro hsc
      have hne1 : σ ≠ 1 := by
        intro h1
        subst h1
        have h01 := hsc ⟨0, by omega⟩ ⟨1, by omega⟩
        obtain ⟨n, hn⟩ := h01
        simp only [one_zpow, one_apply, Fin.mk.injEq] at hn
        omega
      have hsupp : σ.support = Finset.univ := by
        ext x
        simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
        intro hx
        obtain ⟨y, hy⟩ : ∃ y : Fin k, y ≠ x := by
          by_cases hx0 : x.val = 0
          · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
          · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
        obtain ⟨n, hn⟩ := hsc x y
        have hfix : (σ ^ n) x = x := by
          clear hn
          induction n with
          | zero => simp
          | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hx, ih]
          | pred n ih =>
            have hinv : σ⁻¹ x = x := (Equiv.Perm.inv_eq_iff_eq).mpr hx.symm
            rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih]
        exact hy (hfix.symm.trans hn).symm
      have hcyc : σ.IsCycle := by
        refine ⟨⟨0, by omega⟩, ?_, fun y hy => hsc ⟨0, by omega⟩ y⟩
        rw [← Equiv.Perm.mem_support, hsupp]
        exact Finset.mem_univ _
      rw [hcyc.cycleType, hsupp, Finset.card_univ, Fintype.card_fin]
  · have hk1 : k = 1 := by omega
    subst hk1
    rw [singleCyclePerms_one, Finset.mem_singleton]
    constructor
    · rintro rfl x y
      have hxy : x = y := Subsingleton.elim x y
      subst hxy
      exact Equiv.Perm.SameCycle.refl _ _
    · intro _
      exact Subsingleton.elim σ 1

lemma inv_mem_singleCyclePerms {k : ℕ} {σ : Perm (Fin k)} (h : σ ∈ singleCyclePerms k) :
    σ⁻¹ ∈ singleCyclePerms k := by
  by_cases hk : 2 ≤ k
  · rw [mem_singleCyclePerms_iff_cycleType hk] at h ⊢
    rwa [Equiv.Perm.cycleType_inv]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : k ≤ 1) with rfl | rfl
    · have : σ = 1 := Subsingleton.elim σ 1
      subst this; simpa using h
    · rw [singleCyclePerms_one, Finset.mem_singleton] at h ⊢
      subst h; simp

/-- Part 1a of Proposition 2.1 (`prop:sym_k`): $|\bar{\mathcal{S}}_k| = (k - 1)!$ for $k \ge 1$. -/
theorem card_singleCyclePerms {k : ℕ} (hk : 1 ≤ k) : #(singleCyclePerms k) = (k - 1)! := by
  by_cases hk2 : 2 ≤ k
  · have heq : singleCyclePerms k =
        Finset.univ.filter fun σ : Perm (Fin k) => σ.cycleType = {k} := by
      ext σ
      simp [mem_singleCyclePerms_iff_cycleType hk2]
    rw [heq, Equiv.Perm.card_of_cycleType_singleton hk2 (by simp)]
    simp
  · have hk1 : k = 1 := by omega
    subst hk1
    simp [singleCyclePerms_one]

/-- Part 1b of Proposition 2.1 (`prop:sym_k`): $|\mathcal{S}_{2k}^2| = (2k - 1)!!$ for $k \ge 1$. -/
theorem card_matchingPerms {k : ℕ} (hk : 1 ≤ k) : #(matchingPerms k) = (2 * k - 1)‼ := by
  have heq : matchingPerms k =
      Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ.cycleType = Multiset.replicate k 2 := by
    ext σ
    simp [mem_matchingPerms_iff_cycleType]
  rw [heq]
  have hmul := Equiv.Perm.card_of_cycleType_mul_eq (α := Fin (2 * k)) (Multiset.replicate k 2)
  have hcond : (Multiset.replicate k 2).sum ≤ Fintype.card (Fin (2 * k)) ∧
      ∀ a ∈ Multiset.replicate k 2, 2 ≤ a := by
    refine ⟨?_, fun a ha => by rw [Multiset.eq_of_mem_replicate ha]⟩
    simp [Multiset.sum_replicate, mul_comm, Fintype.card_fin]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hmul
  have hsub : Fintype.card (Fin (2 * k)) - (Multiset.replicate k 2).sum = 0 := by
    simp [Multiset.sum_replicate, mul_comm, Fintype.card_fin]
  have htofin : (Multiset.replicate k 2).toFinset = {2} := by
    ext a
    simp [Nat.ne_of_gt hk]
  have hprod : ∏ n ∈ (Multiset.replicate k 2).toFinset,
      ((Multiset.replicate k 2).count n)! = k ! := by
    rw [htofin, Finset.prod_singleton, Multiset.count_replicate_self]
  rw [hsub, Nat.factorial_zero, one_mul, Multiset.prod_replicate, hprod, Fintype.card_fin] at hmul
  have h2k : 2 ^ k * k ! = (2 * k)‼ := (Nat.doubleFactorial_two_mul k).symm
  rw [h2k] at hmul
  have hfact : (2 * k)! = (2 * k)‼ * (2 * k - 1)‼ := by
    have h1 : 2 * k = (2 * k - 1) + 1 := by omega
    conv_lhs => rw [h1]
    rw [Nat.factorial_eq_mul_doubleFactorial, ← h1]
  rw [hfact, mul_comm (2 * k)‼] at hmul
  exact Nat.eq_of_mul_eq_mul_right (Nat.doubleFactorial_pos (2 * k)) hmul

/-- Part 1c of Proposition 2.1 (`prop:sym_k`): $|\mathcal{S}_{2k}^k| = (2k - 1)! / k$ for
$k \ge 1$. -/
theorem card_twoCyclePerms {k : ℕ} (hk : 1 ≤ k) : #(twoCyclePerms k) = (2 * k - 1)! / k := by
  by_cases hk2 : 2 ≤ k
  · have heq : twoCyclePerms k =
        Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ.cycleType = {k, k} := by
      ext σ
      simp [mem_twoCyclePerms_iff_cycleType hk2]
    rw [heq]
    have hmul := Equiv.Perm.card_of_cycleType_mul_eq (α := Fin (2 * k)) ({k, k} : Multiset ℕ)
    have hcond : ({k, k} : Multiset ℕ).sum ≤ Fintype.card (Fin (2 * k)) ∧
        ∀ a ∈ ({k, k} : Multiset ℕ), 2 ≤ a := by
      refine ⟨?_, fun a ha => ?_⟩
      · simp [Fintype.card_fin]; omega
      · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> exact hk2
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hmul
    have hsub : Fintype.card (Fin (2 * k)) - ({k, k} : Multiset ℕ).sum = 0 := by
      simp [Fintype.card_fin]; omega
    have hrep : ({k, k} : Multiset ℕ) = Multiset.replicate 2 k := rfl
    have htofin : ({k, k} : Multiset ℕ).toFinset = {k} := by
      ext a
      simp
    have hcount : ({k, k} : Multiset ℕ).count k = 2 := by
      rw [hrep, Multiset.count_replicate_self]
    have hprod_fin : ∏ n ∈ ({k, k} : Multiset ℕ).toFinset,
        (({k, k} : Multiset ℕ).count n)! = 2 := by
      rw [htofin, Finset.prod_singleton, hcount]
      rfl
    have hprod_m : ({k, k} : Multiset ℕ).prod = k * k := by simp
    rw [hsub, Nat.factorial_zero, one_mul, hprod_m, hprod_fin, Fintype.card_fin] at hmul
    have hfact : (2 * k)! = 2 * k * (2 * k - 1)! := by
      have h1 : 2 * k = (2 * k - 1) + 1 := by omega
      conv_lhs => rw [h1]
      rw [Nat.factorial_succ, ← h1]
    have hdvd : k ∣ (2 * k - 1)! := by
      have hle : k ≤ 2 * k - 1 := by omega
      exact Nat.dvd_factorial hk hle
    have hmul2 : #{g : Perm (Fin (2 * k)) | g.cycleType = {k, k}} * (2 * k * k) =
        (2 * k - 1)! / k * (2 * k * k) := by
      calc
        #{g : Perm (Fin (2 * k)) | g.cycleType = {k, k}} * (2 * k * k)
            = #{g : Perm (Fin (2 * k)) | g.cycleType = {k, k}} * (k * k * 2) := by ring
        _ = (2 * k)! := hmul
        _ = 2 * k * (2 * k - 1)! := hfact
        _ = 2 * k * (k * ((2 * k - 1)! / k)) := by rw [Nat.mul_div_cancel' hdvd]
        _ = (2 * k - 1)! / k * (2 * k * k) := by ring
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul2
  · have hk1 : k = 1 := by omega
    subst hk1
    simp [twoCyclePerms_one]

/-- Part 2 of Proposition 2.1 (`prop:sym_k`): conjugating `ρ` by all `π ∈ Perm (Fin k)` sweeps out
exactly `cycleClass ρ`. -/
theorem conjugacy_image_eq_cycleClass {k : ℕ} (ρ : Perm (Fin k)) :
    Finset.univ.image (fun π : Perm (Fin k) => π⁻¹ * ρ * π) = cycleClass ρ := by
  ext σ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_cycleClass_iff_isConj, isConj_iff]
  constructor
  · rintro ⟨π, rfl⟩
    exact ⟨π⁻¹, by simp [mul_assoc]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c⁻¹, by simp [mul_assoc]⟩

/-- Part 3 of Proposition 2.1 (`prop:sym_k`): for any `ρ₁, ρ₂` of the same cycle type, the number
of conjugating permutations `π` with `π⁻¹ * ρ₁ * π = ρ₂` equals `k! / |cycleClass ρ₁|`. -/
theorem card_conj_fiber {k : ℕ} {ρ₁ ρ₂ : Perm (Fin k)} (h : ρ₂ ∈ cycleClass ρ₁) :
    #(Finset.univ.filter fun π : Perm (Fin k) => π⁻¹ * ρ₁ * π = ρ₂) =
      k ! / #(cycleClass ρ₁) := by
  have hbij : ∀ σ ∈ cycleClass ρ₁,
      #(Finset.univ.filter fun π : Perm (Fin k) => π⁻¹ * ρ₁ * π = σ) =
        #(Finset.univ.filter fun π : Perm (Fin k) => π⁻¹ * ρ₁ * π = ρ₂) := by
    intro σ hσ
    have hconj : IsConj ρ₂ σ := by
      rw [Equiv.Perm.partition_eq_of_isConj]
      exact (mem_cycleClass.mp h).trans (mem_cycleClass.mp hσ).symm
    rw [isConj_iff] at hconj
    obtain ⟨c, rfl⟩ := hconj
    refine Finset.card_bij (fun π _ => π * c) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have heq : (π * c)⁻¹ * ρ₁ * (π * c) = c⁻¹ * (π⁻¹ * ρ₁ * π) * c := by group
      rw [heq, hπ]
      group
    · intro π₁ _ π₂ _ heq
      exact mul_right_cancel heq
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨τ * c⁻¹, ?_, by group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : (τ * c⁻¹)⁻¹ * ρ₁ * (τ * c⁻¹) = c * (τ⁻¹ * ρ₁ * τ) * c⁻¹ := by group
      rw [heq, hτ]
  have hsum : ∑ σ ∈ cycleClass ρ₁,
      #(Finset.univ.filter fun π : Perm (Fin k) => π⁻¹ * ρ₁ * π = σ) = k ! := by
    rw [← Finset.card_biUnion]
    · have hunion : (cycleClass ρ₁).biUnion
          (fun σ => Finset.univ.filter fun π : Perm (Fin k) => π⁻¹ * ρ₁ * π = σ) = Finset.univ := by
        ext π
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨π⁻¹ * ρ₁ * π, ?_, rfl⟩
        rw [← conjugacy_image_eq_cycleClass ρ₁]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ π)
      rw [hunion, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    · intro σ₁ _ σ₂ _ hne
      change _root_.Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  have hconst : ∑ σ ∈ cycleClass ρ₁,
      #(Finset.univ.filter fun π : Perm (Fin k) => π⁻¹ * ρ₁ * π = σ) =
      #(cycleClass ρ₁) * #(Finset.univ.filter fun π : Perm (Fin k) => π⁻¹ * ρ₁ * π = ρ₂) := by
    rw [Finset.sum_congr rfl hbij, Finset.sum_const, smul_eq_mul]
  have hpos : 0 < #(cycleClass ρ₁) := Finset.card_pos.mpr ⟨ρ₁, by simp [mem_cycleClass]⟩
  rw [hconst] at hsum
  exact Nat.eq_div_of_mul_eq_right hpos.ne' hsum

/-- Exact product form of Part 3 of `prop:sym_k` (avoids division). -/
theorem card_cycleClass_mul_conj_fiber {k : ℕ} {ρ₁ ρ₂ : Perm (Fin k)} (h : ρ₂ ∈ cycleClass ρ₁) :
    #(cycleClass ρ₁) * #(Finset.univ.filter fun π : Perm (Fin k) => π⁻¹ * ρ₁ * π = ρ₂) = k ! := by
  have hdiv := card_conj_fiber h
  have hbij : ∀ σ ∈ cycleClass ρ₁,
      #(Finset.univ.filter fun π : Perm (Fin k) => π⁻¹ * ρ₁ * π = σ) =
        #(Finset.univ.filter fun π : Perm (Fin k) => π⁻¹ * ρ₁ * π = ρ₂) := by
    intro σ hσ
    have h1 := card_conj_fiber hσ
    rw [h1, hdiv]
  have hsum : ∑ σ ∈ cycleClass ρ₁,
      #(Finset.univ.filter fun π : Perm (Fin k) => π⁻¹ * ρ₁ * π = σ) = k ! := by
    rw [← Finset.card_biUnion]
    · have hunion : (cycleClass ρ₁).biUnion
          (fun σ => Finset.univ.filter fun π : Perm (Fin k) => π⁻¹ * ρ₁ * π = σ) =
            Finset.univ := by
        ext π
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨π⁻¹ * ρ₁ * π, ?_, rfl⟩
        rw [← conjugacy_image_eq_cycleClass ρ₁]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ π)
      rw [hunion, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    · intro σ₁ _ σ₂ _ hne
      change _root_.Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [Finset.sum_congr rfl hbij, Finset.sum_const, smul_eq_mul] at hsum
  exact hsum

/-- A canonical base fixed-point-free involution swapping `2i` and `2i + 1`. -/
private def baseMatching (k : ℕ) : Perm (Fin (2 * k)) where
  toFun x := ⟨if x.val % 2 = 0 then x.val + 1 else x.val - 1, by
    have := x.isLt; split_ifs <;> omega⟩
  invFun x := ⟨if x.val % 2 = 0 then x.val + 1 else x.val - 1, by
    have := x.isLt; split_ifs <;> omega⟩
  left_inv x := by ext; dsimp; split_ifs <;> omega
  right_inv x := by ext; dsimp; split_ifs <;> omega

private lemma baseMatching_mem (k : ℕ) : baseMatching k ∈ matchingPerms k := by
  rw [mem_matchingPerms_iff_sq_and_no_fixed]
  refine ⟨?_, fun x => ?_⟩
  · ext x
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, baseMatching, Equiv.coe_fn_mk]
    split_ifs <;> omega
  · intro h
    have hv := congrArg Fin.val h
    simp only [baseMatching, Equiv.coe_fn_mk] at hv
    split_ifs at hv <;> omega

private def pairIndex {k : ℕ} (x : Fin (2 * k)) : Fin k := ⟨x.val / 2, by have := x.isLt; omega⟩

private def pairBit {k : ℕ} (x : Fin (2 * k)) : Bool := decide (x.val % 2 = 1)

private def mkPair {k : ℕ} (i : Fin k) (b : Bool) : Fin (2 * k) :=
  ⟨2 * i.val + if b then 1 else 0, by
    have := i.isLt
    cases b
    · dsimp; omega
    · dsimp; omega⟩

private lemma mkPair_pairIndex_pairBit {k : ℕ} (x : Fin (2 * k)) :
    mkPair (pairIndex x) (pairBit x) = x := by
  ext
  simp only [mkPair, pairIndex, pairBit]
  by_cases h : x.val % 2 = 1 <;> simp [h] <;> omega

private lemma pairIndex_mkPair {k : ℕ} (i : Fin k) (b : Bool) : pairIndex (mkPair i b) = i := by
  ext; simp only [pairIndex, mkPair]; cases b <;> dsimp <;> omega

private lemma pairBit_mkPair {k : ℕ} (i : Fin k) (b : Bool) : pairBit (mkPair i b) = b := by
  simp only [pairBit, mkPair]; cases b <;> simp

private lemma baseMatching_mkPair {k : ℕ} (i : Fin k) (b : Bool) :
    baseMatching k (mkPair i b) = mkPair i (!b) := by
  ext; simp only [baseMatching, mkPair, Equiv.coe_fn_mk]; cases b <;> simp

/-- Construct a fixed-point-free involution swapping `mkPair i (!b i)` with
`mkPair (σ i) (b (σ i))` for each `i : Fin k`. -/
private def matchingFromCycle {k : ℕ} (σ : Perm (Fin k)) (b : Fin k → Bool) :
    Perm (Fin (2 * k)) where
  toFun x :=
    let i := pairIndex x
    if pairBit x = b i then mkPair (σ⁻¹ i) (!(b (σ⁻¹ i))) else mkPair (σ i) (b (σ i))
  invFun x :=
    let i := pairIndex x
    if pairBit x = b i then mkPair (σ⁻¹ i) (!(b (σ⁻¹ i))) else mkPair (σ i) (b (σ i))
  left_inv x := by
    dsimp only
    by_cases h : pairBit x = b (pairIndex x)
    · simp only [h, ↓reduceIte, pairIndex_mkPair, pairBit_mkPair]
      have hne : ((!(b (σ⁻¹ (pairIndex x)))) = b (σ⁻¹ (pairIndex x))) = False := by
        cases b (σ⁻¹ (pairIndex x)) <;> decide
      have hσ : σ (σ⁻¹ (pairIndex x)) = pairIndex x := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      simp only [hne, ↓reduceIte, hσ]
      rw [← h, mkPair_pairIndex_pairBit]
    · simp only [h, ↓reduceIte, pairIndex_mkPair, pairBit_mkPair]
      have hσ : σ⁻¹ (σ (pairIndex x)) = pairIndex x := by
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      simp only [hσ]
      have hnot : (!(b (pairIndex x))) = pairBit x := by
        cases h1 : pairBit x <;> cases h2 : b (pairIndex x) <;> simp_all
      rw [hnot, mkPair_pairIndex_pairBit]
  right_inv x := by
    dsimp only
    by_cases h : pairBit x = b (pairIndex x)
    · simp only [h, ↓reduceIte, pairIndex_mkPair, pairBit_mkPair]
      have hne : ((!(b (σ⁻¹ (pairIndex x)))) = b (σ⁻¹ (pairIndex x))) = False := by
        cases b (σ⁻¹ (pairIndex x)) <;> decide
      have hσ : σ (σ⁻¹ (pairIndex x)) = pairIndex x := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      simp only [hne, ↓reduceIte, hσ]
      rw [← h, mkPair_pairIndex_pairBit]
    · simp only [h, ↓reduceIte, pairIndex_mkPair, pairBit_mkPair]
      have hσ : σ⁻¹ (σ (pairIndex x)) = pairIndex x := by
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      simp only [hσ]
      have hnot : (!(b (pairIndex x))) = pairBit x := by
        cases h1 : pairBit x <;> cases h2 : b (pairIndex x) <;> simp_all
      rw [hnot, mkPair_pairIndex_pairBit]

private lemma matchingFromCycle_apply_true {k : ℕ} (σ : Perm (Fin k)) (b : Fin k → Bool)
    (i : Fin k) :
    matchingFromCycle σ b (mkPair i (b i)) = mkPair (σ⁻¹ i) (!(b (σ⁻¹ i))) := by
  simp [matchingFromCycle, pairIndex_mkPair, pairBit_mkPair]

private lemma matchingFromCycle_apply_false {k : ℕ} (σ : Perm (Fin k)) (b : Fin k → Bool)
    (i : Fin k) :
    matchingFromCycle σ b (mkPair i (!(b i))) = mkPair (σ i) (b (σ i)) := by
  simp [matchingFromCycle, pairIndex_mkPair, pairBit_mkPair]

private lemma matchingFromCycle_mul_baseMatching {k : ℕ} (σ : Perm (Fin k)) (b : Fin k → Bool)
    (i : Fin k) :
    (matchingFromCycle σ b * baseMatching k) (mkPair i (b i)) = mkPair (σ i) (b (σ i)) ∧
    (matchingFromCycle σ b * baseMatching k) (mkPair i (!(b i))) =
      mkPair (σ⁻¹ i) (!(b (σ⁻¹ i))) := by
  constructor
  · rw [Equiv.Perm.mul_apply, baseMatching_mkPair, matchingFromCycle_apply_false]
  · rw [Equiv.Perm.mul_apply, baseMatching_mkPair, Bool.not_not, matchingFromCycle_apply_true]

private lemma matchingFromCycle_mem {k : ℕ} (hk : 1 ≤ k) {σ : Perm (Fin k)}
    (hσ : σ ∈ singleCyclePerms k) (b : Fin k → Bool) :
    matchingFromCycle σ b ∈ matchingPerms k ∧
      matchingFromCycle σ b * baseMatching k ∈ twoCyclePerms k := by
  constructor
  · rw [mem_matchingPerms_iff_sq_and_no_fixed]
    refine ⟨?_, fun x => ?_⟩
    · apply Equiv.ext
      intro x
      exact (matchingFromCycle σ b).left_inv x
    · intro hx
      have hx' := mkPair_pairIndex_pairBit x
      set i := pairIndex x
      set bit := pairBit x
      rw [← hx'] at hx
      by_cases hb : bit = b i
      · rw [hb, matchingFromCycle_apply_true] at hx
        have hbit := congrArg pairBit hx
        rw [pairBit_mkPair, pairBit_mkPair] at hbit
        have hidx := congrArg pairIndex hx
        rw [pairIndex_mkPair, pairIndex_mkPair] at hidx
        rw [hidx] at hbit
        cases b i <;> simp at hbit
      · have hnot : bit = !b i := by cases h1 : bit <;> cases h2 : b i <;> simp_all
        rw [hnot, matchingFromCycle_apply_false] at hx
        have hbit := congrArg pairBit hx
        rw [pairBit_mkPair, pairBit_mkPair] at hbit
        have hidx := congrArg pairIndex hx
        rw [pairIndex_mkPair, pairIndex_mkPair] at hidx
        rw [hidx] at hbit
        cases b i <;> simp at hbit
  · -- Conjugate `matchingFromCycle σ b * baseMatching k` to `Equiv.Perm.sumCongr σ σ⁻¹`
    let e : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
      { toFun := fun s => match s with
          | Sum.inl i => mkPair i (b i)
          | Sum.inr i => mkPair i (!(b i))
        invFun := fun x =>
          let i := pairIndex x
          if pairBit x = b i then Sum.inl i else Sum.inr i
        left_inv := fun s => by
          cases s with
          | inl i => simp [pairIndex_mkPair, pairBit_mkPair]
          | inr i => simp [pairIndex_mkPair, pairBit_mkPair]
        right_inv := fun x => by
          dsimp only
          by_cases h : pairBit x = b (pairIndex x)
          · simp only [h, ↓reduceIte]
            rw [← h, mkPair_pairIndex_pairBit]
          · simp only [h, ↓reduceIte]
            have hnot : (!(b (pairIndex x))) = pairBit x := by
              cases h1 : pairBit x <;> cases h2 : b (pairIndex x) <;> simp_all
            rw [hnot, mkPair_pairIndex_pairBit] }
    have hconj : matchingFromCycle σ b * baseMatching k =
        e.permCongr (Equiv.Perm.sumCongr σ σ⁻¹) := by
      apply Equiv.ext
      intro x
      obtain ⟨s, rfl⟩ := e.surjective x
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      cases s with
      | inl i => exact (matchingFromCycle_mul_baseMatching σ b i).1
      | inr i => exact (matchingFromCycle_mul_baseMatching σ b i).2
    by_cases hk2 : 2 ≤ k
    · rw [mem_twoCyclePerms_iff_cycleType hk2, hconj, Equiv.Perm.cycleType_permCongr,
        Equiv.Perm.cycleType_sumCongr, Equiv.Perm.cycleType_inv,
        (mem_singleCyclePerms_iff_cycleType hk2).mp hσ]
      rfl
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [twoCyclePerms_one, Finset.mem_singleton]
      have hσ1 : σ = 1 := Subsingleton.elim σ 1
      subst hσ1
      rw [hconj]
      ext x
      obtain ⟨s, rfl⟩ := e.surjective x
      cases s <;> simp [Equiv.permCongr_apply]

/-- Part 4 of Proposition 2.1 (`prop:sym_k`): for every $\rho_1 \in \mathcal{S}_{2k}^2$,
$|\{\rho_2 \in \mathcal{S}_{2k}^2 \mid \rho_2 \rho_1 \in \mathcal{S}_{2k}^k\}| = (2k - 2)!!$. -/
theorem card_matchingPerms_mul_twoCycle {k : ℕ} (hk : 1 ≤ k) {ρ₁ : Perm (Fin (2 * k))}
    (hρ₁ : ρ₁ ∈ matchingPerms k) :
    #( (matchingPerms k).filter fun ρ₂ => ρ₂ * ρ₁ ∈ twoCyclePerms k ) = (2 * k - 2)‼ := by
  -- Reduce to ρ₁ = baseMatching k by conjugation
  have hconj : IsConj (baseMatching k) ρ₁ := by
    rw [Equiv.Perm.partition_eq_of_isConj, Nat.Partition.ext_iff]
    rw [mem_matchingPerms.mp (baseMatching_mem k), mem_matchingPerms.mp hρ₁]
  rw [isConj_iff] at hconj
  obtain ⟨π, rfl⟩ := hconj
  have hred :
      #((matchingPerms k).filter fun ρ₂ => ρ₂ * (π * baseMatching k * π⁻¹) ∈ twoCyclePerms k) =
      #((matchingPerms k).filter fun ρ₂ => ρ₂ * baseMatching k ∈ twoCyclePerms k) := by
    refine Finset.card_bij (fun ρ₂ _ => π⁻¹ * ρ₂ * π) ?_ ?_ ?_
    · intro ρ₂ hρ₂
      simp only [Finset.mem_filter] at hρ₂ ⊢
      refine ⟨conj_mem_matchingPerms hρ₂.1, ?_⟩
      have heq : (π⁻¹ * ρ₂ * π) * baseMatching k =
          π⁻¹ * (ρ₂ * (π * baseMatching k * π⁻¹)) * π := by group
      rw [heq]
      exact conj_mem_twoCyclePerms hρ₂.2
    · intro a _ b _ hab
      have : π * (π⁻¹ * a * π) * π⁻¹ = π * (π⁻¹ * b * π) * π⁻¹ := by rw [hab]
      simpa [mul_assoc] using this
    · intro τ hτ
      simp only [Finset.mem_filter] at hτ
      refine ⟨π * τ * π⁻¹, ?_, by group⟩
      simp only [Finset.mem_filter]
      have h1 : π * τ * π⁻¹ ∈ matchingPerms k := by
        simpa [inv_inv] using conj_mem_matchingPerms (π := π⁻¹) hτ.1
      have h2 : (π * τ * π⁻¹) * (π * baseMatching k * π⁻¹) =
          (π⁻¹)⁻¹ * (τ * baseMatching k) * π⁻¹ := by group
      exact ⟨h1, h2 ▸ conj_mem_twoCyclePerms (π := π⁻¹) hτ.2⟩
  rw [hred]
  -- Biject with `singleCyclePerms k × {b : Fin k → Bool // b ⟨0, hk⟩ = false}`
  let S : Finset (Perm (Fin k) × (Fin (k - 1) → Bool)) :=
    singleCyclePerms k ×ˢ Finset.univ
  have hS_card : #S = (2 * k - 2)‼ := by
    rw [Finset.card_product, card_singleCyclePerms hk, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    have h2 : 2 * k - 2 = 2 * (k - 1) := by omega
    rw [h2, Nat.doubleFactorial_two_mul, mul_comm]
  rw [← hS_card]
  let mkB : (Fin (k - 1) → Bool) → (Fin k → Bool) := fun f i =>
    if h : i.val = 0 then false else f ⟨i.val - 1, by omega⟩
  have hmkB_zero : ∀ f, mkB f ⟨0, hk⟩ = false := fun f => by simp [mkB]
  symm
  refine Finset.card_bij (fun p _ => matchingFromCycle p.1 (mkB p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [S, Finset.mem_product, Finset.mem_univ, and_true] at hp
    simp only [Finset.mem_filter]
    exact matchingFromCycle_mem hk hp (mkB p.2)
  · intro ⟨σ₁, f₁⟩ h1 ⟨σ₂, f₂⟩ h2 heq
    simp only [S, Finset.mem_product, Finset.mem_univ, and_true] at h1 h2
    -- Compare the orbit of `mkPair 0 false` under `ρ₂ * baseMatching k`
    let g := matchingFromCycle σ₁ (mkB f₁) * baseMatching k
    have hg : g = matchingFromCycle σ₂ (mkB f₂) * baseMatching k := by simp [g, heq]
    have hpow1 : ∀ n : ℕ, (g ^ n) (mkPair ⟨0, hk⟩ false) =
        mkPair ((σ₁ ^ n) ⟨0, hk⟩) (mkB f₁ ((σ₁ ^ n) ⟨0, hk⟩)) := by
      intro n
      induction n with
      | zero => simp [hmkB_zero]
      | succ n ih =>
        rw [_root_.pow_succ', Equiv.Perm.mul_apply, ih, _root_.pow_succ', Equiv.Perm.mul_apply]
        exact (matchingFromCycle_mul_baseMatching σ₁ (mkB f₁) _).1
    have hpow2 : ∀ n : ℕ, (g ^ n) (mkPair ⟨0, hk⟩ false) =
        mkPair ((σ₂ ^ n) ⟨0, hk⟩) (mkB f₂ ((σ₂ ^ n) ⟨0, hk⟩)) := by
      intro n
      induction n with
      | zero => simp [hmkB_zero]
      | succ n ih =>
        rw [_root_.pow_succ', Equiv.Perm.mul_apply, ih, _root_.pow_succ', Equiv.Perm.mul_apply]
        change g _ = _
        rw [hg]
        exact (matchingFromCycle_mul_baseMatching σ₂ (mkB f₂) _).1
    have hsc1 := (mem_singleCyclePerms_iff_sameCycle hk).mp h1
    have hreach : ∀ i : Fin k, ∃ n : ℕ, (σ₁ ^ n) ⟨0, hk⟩ = i := by
      intro i
      obtain ⟨m, hm⟩ := hsc1 ⟨0, hk⟩ i
      exact ⟨(m % (orderOf σ₁ : ℤ)).toNat, by
        have hpos : (0 : ℤ) < orderOf σ₁ := Int.natCast_pos.mpr (orderOf_pos σ₁)
        have hnn : 0 ≤ m % (orderOf σ₁ : ℤ) := Int.emod_nonneg m hpos.ne'
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_mod_orderOf, hm]⟩
    have hbf : mkB f₁ = mkB f₂ := by
      funext i
      obtain ⟨n, hn⟩ := hreach i
      have h12 := (hpow1 n).symm.trans (hpow2 n)
      have hidx := congrArg pairIndex h12
      rw [pairIndex_mkPair, pairIndex_mkPair, hn] at hidx
      have hbit := congrArg pairBit h12
      rw [pairBit_mkPair, pairBit_mkPair, hn, ← hidx] at hbit
      exact hbit
    have hσeq : σ₁ = σ₂ := by
      ext i
      obtain ⟨n, hn⟩ := hreach i
      have h12 := (hpow1 (n + 1)).symm.trans (hpow2 (n + 1))
      have hidx := congrArg pairIndex h12
      rw [pairIndex_mkPair, pairIndex_mkPair] at hidx
      have h0 : (σ₂ ^ n) ⟨0, hk⟩ = i := by
        have h12' := (hpow1 n).symm.trans (hpow2 n)
        have hidx' := congrArg pairIndex h12'
        rw [pairIndex_mkPair, pairIndex_mkPair, hn] at hidx'
        exact hidx'.symm
      rw [_root_.pow_succ', Equiv.Perm.mul_apply, _root_.pow_succ', Equiv.Perm.mul_apply,
        hn, h0] at hidx
      exact congrArg Fin.val hidx
    have hf : f₁ = f₂ := by
      funext j
      have hval := congrFun hbf ⟨j.val + 1, by omega⟩
      simp only [mkB, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel] at hval
      exact hval
    exact Prod.ext hσeq hf
  · -- Surjectivity: given ρ₂ ∈ matchingPerms k with g = ρ₂ * baseMatching k ∈ twoCyclePerms k,
    -- recover `(σ, f)` from the cycle of `g` containing `mkPair 0 false`!
    intro ρ₂ hρ₂
    simp only [Finset.mem_filter] at hρ₂
    obtain ⟨hρ₂m, h2c⟩ := hρ₂
    set g : Perm (Fin (2 * k)) := ρ₂ * baseMatching k
    have hsq1 : baseMatching k * baseMatching k = 1 :=
      (mem_matchingPerms_iff_sq_and_no_fixed.mp (baseMatching_mem k)).1
    have hsq2 : ρ₂ * ρ₂ = 1 := (mem_matchingPerms_iff_sq_and_no_fixed.mp hρ₂m).1
    have hinv1 : (baseMatching k)⁻¹ = baseMatching k := inv_eq_of_mul_eq_one_right hsq1
    have hinv2 : ρ₂⁻¹ = ρ₂ := inv_eq_of_mul_eq_one_right hsq2
    have hconj_inv : baseMatching k * g * baseMatching k = g⁻¹ := by
      calc
        baseMatching k * (ρ₂ * baseMatching k) * baseMatching k
            = baseMatching k * ρ₂ * (baseMatching k * baseMatching k) := by group
        _ = baseMatching k * ρ₂ := by rw [hsq1, mul_one]
        _ = (baseMatching k)⁻¹ * ρ₂⁻¹ := by rw [hinv1, hinv2]
        _ = (ρ₂ * baseMatching k)⁻¹ := by group
    -- Let `x₀ = mkPair ⟨0, hk⟩ false`. Its orbit under `g` has size `k`, and `baseMatching k`
    -- maps its orbit disjointly to the other cycle of `g`!
    let x₀ : Fin (2 * k) := mkPair ⟨0, hk⟩ false
    let O : Finset (Fin (2 * k)) := Finset.univ.filter fun y => g.SameCycle x₀ y
    -- Show `baseMatching k` sends `O` to `Oᶜ` (i.e. `x` and `baseMatching k x` are in DIFFERENT
    -- cycles of `g`, because `baseMatching k` conjugates `g` to `g⁻¹` and has no fixed points!)
    have hdiff_cycle : ∀ x : Fin (2 * k), ¬ g.SameCycle x (baseMatching k x) := by
      intro x ⟨m, hm⟩
      -- If `g ^ m x = baseMatching k x`, let `y = baseMatching k x`.
      -- Check parity of `m`! Actually `baseMatching k` conjugates `g^m` to `g^(-m)`.
      -- Let `n = m / 2` (using `Int.ediv`).
      have hconj_zpow : ∀ z : ℤ, baseMatching k * g ^ z * baseMatching k = g ^ (-z) := by
        intro z
        have : baseMatching k * g ^ z * (baseMatching k)⁻¹ =
            (baseMatching k * g * (baseMatching k)⁻¹) ^ z :=
          (conj_zpow (i := z) (a := baseMatching k) (b := g)).symm
        rw [hinv1, hconj_inv, inv_zpow, ← zpow_neg] at this
        exact this
      have hstep : ∀ z : ℤ, baseMatching k ((g ^ z) x) = (g ^ (m - z)) x := by
        intro z
        have h1 := congrArg (fun p : Perm (Fin (2 * k)) => p (baseMatching k x)) (hconj_zpow z)
        simp only [Equiv.Perm.mul_apply] at h1
        have hbb : baseMatching k (baseMatching k x) = x := by
          have := congrArg (fun p : Perm (Fin (2 * k)) => p x) hsq1
          simpa [Equiv.Perm.mul_apply] using this
        rw [hbb] at h1
        rw [h1, ← hm, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_eq_sub]
      rcases Int.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hfix := hstep q
        have hmq : m - q = q := by omega
        rw [hmq] at hfix
        exact (mem_matchingPerms_iff_sq_and_no_fixed.mp (baseMatching_mem k)).2 _ hfix
      · have hfix := hstep q
        have hmq : m - q = 1 + q := by omega
        rw [hmq, zpow_one_add, Equiv.Perm.mul_apply] at hfix
        exact (mem_matchingPerms_iff_sq_and_no_fixed.mp hρ₂m).2 _ hfix.symm
    have horbit_card : ∀ x : Fin (2 * k),
        #(Finset.univ.filter fun y => g.SameCycle x y) = k := by
      intro x
      by_cases hk2 : 2 ≤ k
      · have hct : g.cycleType = {k, k} := (mem_twoCyclePerms_iff_cycleType hk2).mp h2c
        have hsupp : g.support = Finset.univ := by
          apply Finset.eq_univ_of_card
          have := Equiv.Perm.sum_cycleType g
          rw [hct] at this
          simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at this
          simpa [Fintype.card_fin] using (show #g.support = 2 * k by omega)
        have hne : g x ≠ x := Equiv.Perm.mem_support.mp (by rw [hsupp]; exact Finset.mem_univ x)
        have hcf : g.cycleOf x ∈ g.cycleFactorsFinset :=
          Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (by rw [hsupp]; exact Finset.mem_univ x)
        have hmem : #(g.cycleOf x).support ∈ g.cycleType := by
          rw [Equiv.Perm.cycleType_def]
          exact Multiset.mem_map.mpr ⟨g.cycleOf x, Finset.mem_val.mpr hcf, rfl⟩
        rw [hct] at hmem
        have hlen : #(g.cycleOf x).support = k := by
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
          rcases hmem with h | h <;> exact h
        have hfilt_eq : (Finset.univ.filter fun y => g.SameCycle x y) = (g.cycleOf x).support := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.Perm.mem_support_cycleOf_iff' hne]
        rw [hfilt_eq, hlen]
      · have hk1 : k = 1 := by omega
        subst hk1
        have hg1 : g = 1 := Finset.mem_singleton.mp (twoCyclePerms_one ▸ h2c)
        have hfilt : (Finset.univ.filter fun y : Fin (2 * 1) => g.SameCycle x y) = {x} := by
          ext y
          simp [hg1, Equiv.Perm.SameCycle, eq_comm]
        rw [hfilt, Finset.card_singleton]
    -- `O` and `baseMatching k '' O` partition `Fin (2 * k)`, so each pair hits `O` once.
    have hO_card : #O = k := horbit_card x₀
    have hO_disj : Disjoint O (O.image (baseMatching k)) := by
      rw [Finset.disjoint_left]
      intro y hyO hyImg
      rw [Finset.mem_image] at hyImg
      obtain ⟨z, hzO, rfl⟩ := hyImg
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hyO hzO
      exact hdiff_cycle z (hzO.symm.trans hyO)
    have hO_union : O ∪ O.image (baseMatching k) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hO_disj,
        Finset.card_image_of_injective _ (baseMatching k).injective, hO_card, Fintype.card_fin]
      omega
    have hO_pair : ∀ i : Fin k, (mkPair i false ∈ O) ↔ (mkPair i true ∉ O) := by
      intro i
      constructor
      · intro hF hT
        have : mkPair i true ∈ O.image (baseMatching k) := by
          rw [Finset.mem_image]
          exact ⟨mkPair i false, hF, by simpa using baseMatching_mkPair i false⟩
        exact Finset.disjoint_left.mp hO_disj hT this
      · intro hT
        have hmem : mkPair i true ∈ O ∪ O.image (baseMatching k) := by
          rw [hO_union]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact (hT h1).elim
        · rw [Finset.mem_image] at h2
          obtain ⟨z, hzO, hz⟩ := h2
          have hz' : z = mkPair i false := by
            apply (baseMatching k).injective
            rw [hz, baseMatching_mkPair]
            rfl
          rwa [← hz']
    -- Define `b : Fin k → Bool` so that `mkPair i (b i) ∈ O` for every `i : Fin k`!
    let b : Fin k → Bool := fun i => decide (mkPair i true ∈ O)
    have hb_mem : ∀ i : Fin k, mkPair i (b i) ∈ O := by
      intro i
      by_cases h : mkPair i true ∈ O
      · simp [b, h]
      · simp only [b, h, decide_false]
        exact (hO_pair i).mpr h
    have hb_not_mem : ∀ i : Fin k, mkPair i (!(b i)) ∉ O := by
      intro i
      by_cases h : mkPair i true ∈ O
      · simp only [b, h, decide_true, Bool.not_true]
        intro hF; exact (hO_pair i).mp hF h
      · simp [b, h]
    have hb_zero : b ⟨0, hk⟩ = false := by
      have hx0O : x₀ ∈ O := by simp [O, Equiv.Perm.SameCycle.refl]
      have hnt : mkPair ⟨0, hk⟩ true ∉ O := (hO_pair ⟨0, hk⟩).mp hx0O
      simp [b, hnt]
    -- `g` preserves `O`, so `g (mkPair i (b i)) ∈ O`, hence has form `mkPair (σ i) (b (σ i))`!
    let σfun : Fin k → Fin k := fun i => pairIndex (g (mkPair i (b i)))
    let σinv : Fin k → Fin k := fun i => pairIndex (g⁻¹ (mkPair i (b i)))
    have hg_mem : ∀ i : Fin k, g (mkPair i (b i)) = mkPair (σfun i) (b (σfun i)) := by
      intro i
      have h1 : g (mkPair i (b i)) ∈ O := by
        simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
        have hiO := hb_mem i
        simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hiO
        exact hiO.trans ⟨1, by simp⟩
      have h2 := mkPair_pairIndex_pairBit (g (mkPair i (b i)))
      set j := σfun i
      by_cases hbit : pairBit (g (mkPair i (b i))) = b j
      · rw [← hbit]; exact h2.symm
      · exfalso
        have hnot : pairBit (g (mkPair i (b i))) = !b j := by
          cases h3 : pairBit (g (mkPair i (b i))) <;> cases h4 : b j <;> simp_all
        rw [hnot] at h2
        exact hb_not_mem j (h2.symm ▸ h1)
    have hginv_mem : ∀ i : Fin k, g⁻¹ (mkPair i (b i)) = mkPair (σinv i) (b (σinv i)) := by
      intro i
      have h1 : g⁻¹ (mkPair i (b i)) ∈ O := by
        simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
        have hiO := hb_mem i
        simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hiO
        exact hiO.trans ⟨-1, by simp⟩
      have h2 := mkPair_pairIndex_pairBit (g⁻¹ (mkPair i (b i)))
      set j := σinv i
      by_cases hbit : pairBit (g⁻¹ (mkPair i (b i))) = b j
      · rw [← hbit]; exact h2.symm
      · exfalso
        have hnot : pairBit (g⁻¹ (mkPair i (b i))) = !b j := by
          cases h3 : pairBit (g⁻¹ (mkPair i (b i))) <;> cases h4 : b j <;> simp_all
        rw [hnot] at h2
        exact hb_not_mem j (h2.symm ▸ h1)
    let σ : Perm (Fin k) :=
      { toFun := σfun
        invFun := σinv
        left_inv := fun i => by
          have h1 := congrArg (fun p => g⁻¹ p) (hg_mem i)
          have hgi : g⁻¹ (g (mkPair i (b i))) = mkPair i (b i) := by
            rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
          rw [hgi, hginv_mem] at h1
          have hidx := congrArg pairIndex h1
          rw [pairIndex_mkPair, pairIndex_mkPair] at hidx
          exact hidx.symm
        right_inv := fun i => by
          have h1 := congrArg (fun p => g p) (hginv_mem i)
          have hgi : g (g⁻¹ (mkPair i (b i))) = mkPair i (b i) := by
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          rw [hgi, hg_mem] at h1
          have hidx := congrArg pairIndex h1
          rw [pairIndex_mkPair, pairIndex_mkPair] at hidx
          exact hidx.symm }
    have hσ_mem : σ ∈ singleCyclePerms k := by
      rw [mem_singleCyclePerms_iff_sameCycle hk]
      intro i j
      have hiO := hb_mem i
      have hjO := hb_mem j
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hiO hjO
      obtain ⟨m, hm⟩ := hiO.symm.trans hjO
      refine ⟨m, ?_⟩
      have hzpow : ∀ z : ℤ, (g ^ z) (mkPair i (b i)) = mkPair ((σ ^ z) i) (b ((σ ^ z) i)) := by
        intro z
        induction z with
        | zero => simp
        | succ z ih =>
          rw [add_comm (z : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, ih, zpow_one_add,
            Equiv.Perm.mul_apply]
          exact hg_mem _
        | pred z ih =>
          rw [show -(z : ℤ) - 1 = -1 + -(z : ℤ) by omega, zpow_add, zpow_neg_one,
            Equiv.Perm.mul_apply, ih, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
          exact hginv_mem _
      rw [hzpow m] at hm
      have hidx := congrArg pairIndex hm
      rwa [pairIndex_mkPair, pairIndex_mkPair] at hidx
    let f : Fin (k - 1) → Bool := fun j => b ⟨j.val + 1, by omega⟩
    have hf_eq : mkB f = b := by
      funext i
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, hk⟩ := Fin.ext hi0
        subst hi
        rw [hmkB_zero, hb_zero]
      · simp only [mkB, hi0, ↓reduceDIte, f]
        congr 1
        ext; dsimp; omega
    refine ⟨(σ, f), ?_, ?_⟩
    · simp [S, hσ_mem]
    · rw [hf_eq]
      apply Equiv.ext
      intro x
      have hx := mkPair_pairIndex_pairBit x
      set i := pairIndex x
      rw [← hx]
      by_cases hbit : pairBit x = b i
      · rw [hbit, matchingFromCycle_apply_true]
        have h1 : g⁻¹ (mkPair i (b i)) = baseMatching k (ρ₂ (mkPair i (b i))) := by
          change (ρ₂ * baseMatching k)⁻¹ (mkPair i (b i)) = _
          rw [mul_inv_rev, hinv1, hinv2, Equiv.Perm.mul_apply]
        have h2 := congrArg (baseMatching k) (h1.symm.trans (hginv_mem i))
        have hbb : baseMatching k (baseMatching k (ρ₂ (mkPair i (b i)))) =
            ρ₂ (mkPair i (b i)) := by
          have := congrArg (fun p : Perm (Fin (2 * k)) => p (ρ₂ (mkPair i (b i)))) hsq1
          simpa [Equiv.Perm.mul_apply] using this
        rw [hbb, baseMatching_mkPair] at h2
        exact h2.symm
      · have hnot : pairBit x = !b i := by cases h3 : pairBit x <;> cases h4 : b i <;> simp_all
        rw [hnot, matchingFromCycle_apply_false]
        have h1 : ρ₂ (mkPair i (!b i)) = g (mkPair i (b i)) := by
          change _ = (ρ₂ * baseMatching k) (mkPair i (b i))
          rw [Equiv.Perm.mul_apply, baseMatching_mkPair]
        exact (h1.trans (hg_mem i)).symm

/-! ### Digraph pathwidth (wrapping `PaperLib.Combinatorics.StructuralDecomposition.Pathwidth`) -/

/-- The underlying loopless undirected `SimpleGraph` of a `Digraph V`: two distinct vertices are
adjacent iff there is a directed edge in either direction between them. -/
def digraphUnderlying {V : Type*} (G : Digraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨ G.Adj v u)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

lemma digraphUnderlying_adj {V : Type*} {G : Digraph V} {u v : V} :
    (digraphUnderlying G).Adj u v ↔ u ≠ v ∧ (G.Adj u v ∨ G.Adj v u) := Iff.rfl

/-- A digraph `G` has pathwidth at most `k` iff its underlying undirected graph has pathwidth at
most `k` (via `SimpleGraph.HasPathwidthLe`). -/
def DigraphHasPathwidthLe {V : Type*} (G : Digraph V) (k : ℕ) : Prop :=
  (digraphUnderlying G).HasPathwidthLe k

/-- The pathwidth of a finite digraph `G`, defined as the pathwidth of its underlying undirected
graph via `SimpleGraph.pathwidth`. -/
noncomputable def digraphPathwidth {V : Type*} [Finite V] (G : Digraph V) : ℕ :=
  (digraphUnderlying G).pathwidth

theorem digraphPathwidth_le_iff {V : Type*} [Finite V] {G : Digraph V} {k : ℕ} :
    digraphPathwidth G ≤ k ↔ DigraphHasPathwidthLe G k :=
  SimpleGraph.pathwidth_le_iff

lemma digraphHasPathwidthLe_iff {V : Type*} {G : Digraph V} {k : ℕ} :
    DigraphHasPathwidthLe G k ↔ (digraphUnderlying G).HasPathwidthLe k := Iff.rfl

lemma matchingPerms_sq_eq_one {k : ℕ} {σ : Perm (Fin (2 * k))} (h : σ ∈ matchingPerms k) :
    σ * σ = 1 := (mem_matchingPerms_iff_sq_and_no_fixed.mp h).1

lemma matchingPerms_ne_self {k : ℕ} {σ : Perm (Fin (2 * k))} (h : σ ∈ matchingPerms k)
    (x : Fin (2 * k)) : σ x ≠ x := (mem_matchingPerms_iff_sq_and_no_fixed.mp h).2 x

lemma cycleClass_eq_matchingPerms {k : ℕ} {σ : Perm (Fin (2 * k))} (h : σ ∈ matchingPerms k) :
    cycleClass σ = matchingPerms k := by
  ext τ
  rw [mem_cycleClass, mem_matchingPerms, Nat.Partition.ext_iff]
  rw [mem_matchingPerms] at h
  rw [h]

end Papers.arxiv_2512_23121

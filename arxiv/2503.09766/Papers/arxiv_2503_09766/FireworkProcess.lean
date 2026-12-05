/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. De Carvalho, Fábio P. Machado,
   "Frog model on Z with random survival parameter", arXiv:2503.09766,
   https://arxiv.org/abs/2503.09766, DOI: https://doi.org/10.1016/j.spa.2025.104856. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.09766/README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto

/-!
# Firework and Bi-Directional Firework Processes on `ℤ`

This module formalizes the deterministic dynamics and couplings in Subsection 2.1
(`\label{sec:firework}`, lines 234–316 of
`beta-ressubmissao_SPA-02Out.tex`), introducing the bi-directional
firework process $\mathrm{BFW}(I)$, the uni-directional firework process $\mathrm{FW}(I)$, the
mirrored bi-directional firework process $\mathrm{BFW}^*(I)$, and deterministic couplings between
them.

## Main declarations

- **Bi-directional firework process $\mathrm{BFW}(I)$ (Equation 2.1)**:
  - `bfwStep`, `bfwNewAware`, `bfwAware`, `BfwPercolates`, `bfwBall`.
  - `bfwNewAware_nonempty_imp_bfwPercolates`, `bfwPercolates_iff_forall_newAware_nonempty`,
    `bfwPath_imp_bfwPercolates`, `bfwPercolates_iff_exists_path`.
- **Uni-directional firework process $\mathrm{FW}(I)$**:
  - `fwStep`, `fwNewAware`, `fwAware`, `FwPercolates`.
  - `fwNewAware_nonempty_imp_fwPercolates`, `fwPercolates_iff_forall_newAware_nonempty`,
    `not_fwPercolates_iff`, `setOf_not_fwPercolates`.
- **Mirrored process $\mathrm{BFW}^*(I)$ and deterministic couplings (Equations 2.2–2.3)**:
  - `mirrorRadius`, `bfwStarNewAware`, `bfwStarAware`, `BfwStarPercolates`,
    `bfwStarPercolates_iff_fwPercolates`.
  - `fwPercolates_imp_bfwPercolates`, `coupledMirrorRadius`,
    `bfwPercolates_imp_bfwStarPercolates`.

## Source correspondence

- Equation (2.1) (`\label{eq:def_rumor}`, lines 238–245):
  `bfwNewAware`, `bfwAware`, `BfwPercolates`, `bfwPercolates_iff_forall_newAware_nonempty`.
- Uni-directional firework process (lines 246–250):
  `fwNewAware`, `fwAware`, `FwPercolates`, `not_fwPercolates_iff`.
- Mirrored process and deterministic couplings (`\label{lem:fire_bifire}`, lines 265–312,
  Equations 2.2–2.3):
  `mirrorRadius`, `bfwStarNewAware`, `bfwStarAware`, `BfwStarPercolates`,
  `bfwStarPercolates_iff_fwPercolates`, `fwPercolates_imp_bfwPercolates`, `coupledMirrorRadius`,
  `bfwPercolates_imp_bfwStarPercolates`, `bfwBall`, `bfwPercolates_iff_exists_path`.
-/

public section

namespace Papers.arxiv_2503_09766

open Set

/-! ### Bi-directional firework process `BFW(I)` (Equation 2.1) -/

/-- Recursive pair `(𝒜̃_n, 𝒜_n)` of newly aware and aware vertices at step `n` for `BFW(I)`. -/
def bfwStep (I : ℤ → ℕ∞) : ℕ → Set ℤ × Set ℤ
  | 0 => ({0}, {0})
  | n + 1 =>
      let prev := bfwStep I n
      let nextNew := ⋃ u ∈ prev.1, {z : ℤ | z ∉ prev.2 ∧ (Int.natAbs (z - u) : ℕ∞) ≤ I u}
      (nextNew, prev.2 ∪ nextNew)

/-- Definitional value of `bfwStep` at step `0`. -/
theorem bfwStep_zero (I : ℤ → ℕ∞) : bfwStep I 0 = ({0}, {0}) := by
  rw [bfwStep]

/-- Definitional recurrence of `bfwStep` at step `n + 1`. -/
theorem bfwStep_succ (I : ℤ → ℕ∞) (n : ℕ) :
    bfwStep I (n + 1) =
      let prev := bfwStep I n
      let nextNew := ⋃ u ∈ prev.1, {z : ℤ | z ∉ prev.2 ∧ (Int.natAbs (z - u) : ℕ∞) ≤ I u}
      (nextNew, prev.2 ∪ nextNew) := by
  rw [bfwStep]

/-- Newly aware vertices `𝒜̃_n` at step `n` in the bi-directional firework process `BFW(I)`. -/
def bfwNewAware (I : ℤ → ℕ∞) (n : ℕ) : Set ℤ := (bfwStep I n).1

/-- Definitional unfolding of `bfwNewAware`. -/
theorem bfwNewAware_def (I : ℤ → ℕ∞) (n : ℕ) : bfwNewAware I n = (bfwStep I n).1 := by
  rw [bfwNewAware]

/-- Aware vertices `𝒜_n` by step `n` in the bi-directional firework process `BFW(I)`. -/
def bfwAware (I : ℤ → ℕ∞) (n : ℕ) : Set ℤ := (bfwStep I n).2

/-- Definitional unfolding of `bfwAware`. -/
theorem bfwAware_def (I : ℤ → ℕ∞) (n : ℕ) : bfwAware I n = (bfwStep I n).2 := by
  rw [bfwAware]

/-- Percolation event `|⋃_{n ≥ 0} 𝒜_n| = ∞` for the bi-directional firework process `BFW(I)`. -/
def BfwPercolates (I : ℤ → ℕ∞) : Prop := (⋃ n : ℕ, bfwAware I n).Infinite

/-- Definitional characterization of `BfwPercolates`. -/
theorem bfwPercolates_iff (I : ℤ → ℕ∞) :
    BfwPercolates I ↔ (⋃ n : ℕ, bfwAware I n).Infinite := Iff.rfl

/-- Predecessor ball `ℬ_z = {x ∈ ℤ : |z - x| ≤ I_x}` of vertices capable of reaching `z`. -/
def bfwBall (I : ℤ → ℕ∞) (z : ℤ) : Set ℤ := {x : ℤ | (Int.natAbs (z - x) : ℕ∞) ≤ I x}

/-- Definitional unfolding of `bfwBall`. -/
theorem bfwBall_def (I : ℤ → ℕ∞) (z : ℤ) :
    bfwBall I z = {x : ℤ | (Int.natAbs (z - x) : ℕ∞) ≤ I x} := by
  rw [bfwBall]

@[simp] theorem mem_bfwBall_iff {I : ℤ → ℕ∞} {z x : ℤ} :
    x ∈ bfwBall I z ↔ (Int.natAbs (z - x) : ℕ∞) ≤ I x := Iff.rfl

@[simp] theorem bfwNewAware_zero (I : ℤ → ℕ∞) : bfwNewAware I 0 = {0} := by
  rw [bfwNewAware_def, bfwStep_zero]

@[simp] theorem bfwAware_zero (I : ℤ → ℕ∞) : bfwAware I 0 = {0} := by
  rw [bfwAware_def, bfwStep_zero]

@[simp] theorem bfwNewAware_succ (I : ℤ → ℕ∞) (n : ℕ) :
    bfwNewAware I (n + 1) =
      ⋃ u ∈ bfwNewAware I n, {z : ℤ | z ∉ bfwAware I n ∧ (Int.natAbs (z - u) : ℕ∞) ≤ I u} := by
  rw [bfwNewAware_def, bfwStep_succ]; dsimp only; rw [← bfwNewAware_def, ← bfwAware_def]

theorem bfwAware_succ (I : ℤ → ℕ∞) (n : ℕ) :
    bfwAware I (n + 1) = bfwAware I n ∪ bfwNewAware I (n + 1) := by
  rw [bfwAware_def, bfwStep_succ]; dsimp only
  rw [← bfwAware_def, ← bfwNewAware_def, bfwNewAware_succ]

private theorem aware_seq_props {newA aw : ℕ → Set ℤ} (h0 : newA 0 = aw 0)
    (hsucc : ∀ n, aw (n + 1) = aw n ∪ newA (n + 1)) (hdisj : ∀ n, Disjoint (newA (n + 1)) (aw n))
    (hstep_empty : ∀ n, newA n = ∅ → newA (n + 1) = ∅) :
    (∀ n, newA n ⊆ aw n) ∧ Monotone aw ∧ Pairwise (Function.onFun Disjoint newA) ∧
    (∀ n, aw n = ⋃ k ≤ n, newA k) ∧ ((⋃ n, aw n) = ⋃ n, newA n) ∧
    ((∀ n, (newA n).Nonempty) → (⋃ n, aw n).Infinite) ∧
    ((∀ n, (aw n).Finite) → (⋃ n, aw n).Infinite → ∀ n, (newA n).Nonempty) := by
  have hsub : ∀ n, newA n ⊆ aw n := fun n ↦ by
    cases n with
    | zero => exact h0.subset
    | succ n => rw [hsucc]; exact Set.subset_union_right
  have hmono : Monotone aw := fun a b hab ↦ by
    induction hab with
    | refl => exact Subset.rfl
    | step _ ih => rw [hsucc]; exact ih.trans Set.subset_union_left
  have hpair : Pairwise (Function.onFun Disjoint newA) := fun m n hmn ↦ by
    change Disjoint (newA m) (newA n); rcases lt_trichotomy m n with hlt | rfl | hgt
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt; rw [show m + k + 1 = (m + k) + 1 by omega]
      exact (hdisj (m + k)).symm.mono_left ((hsub m).trans (hmono (by omega)))
    · exact absurd rfl hmn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt; rw [show n + k + 1 = (n + k) + 1 by omega]
      exact (hdisj (n + k)).mono_right ((hsub n).trans (hmono (by omega)))
  have hbi : ∀ n, aw n = ⋃ k ≤ n, newA k := fun n ↦ by
    induction n with
    | zero => ext z; simp [h0]
    | succ n ih =>
        rw [hsucc, ih]; ext z; simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
        refine ⟨?_, ?_⟩
        · rintro (⟨k, hk, hzk⟩ | hzn); exacts [⟨k, by omega, hzk⟩, ⟨n + 1, le_rfl, hzn⟩]
        · rintro ⟨k, hk, hzk⟩; rcases Nat.of_le_succ hk with hk' | rfl
          exacts [Or.inl ⟨k, hk', hzk⟩, Or.inr hzk]
  have hunion : (⋃ n, aw n) = ⋃ n, newA n :=
    Subset.antisymm (Set.iUnion_subset fun n ↦ by
      rw [hbi]; exact Set.iUnion₂_subset fun k _ ↦ Set.subset_iUnion _ k) (Set.iUnion_mono hsub)
  refine ⟨hsub, hmono, hpair, hbi, hunion, fun hne ↦ ?_, fun hfin hperc n ↦ ?_⟩
  · have hfinj : Function.Injective fun n ↦ (hne n).choose := fun m n hmn ↦ by
      dsimp only at hmn; by_contra hne_mn
      exact Set.disjoint_left.mp (hpair hne_mn) (hne m).choose_spec (hmn ▸ (hne n).choose_spec)
    exact (Set.infinite_range_of_injective hfinj).mono (by
      rintro _ ⟨n, rfl⟩; exact Set.mem_iUnion.mpr ⟨n, hsub n (hne n).choose_spec⟩)
  · by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hvanish : ∀ k : ℕ, newA (n + k) = ∅ := fun k ↦ by
      induction k with
      | zero => simpa using hemp
      | succ k ih => rw [show n + (k + 1) = (n + k) + 1 by omega]; exact hstep_empty _ ih
    refine hperc ((hfin n).subset ?_); rw [hunion, hbi]
    refine Set.iUnion_subset fun m ↦ ?_; by_cases hmn : m ≤ n
    · exact Set.subset_iUnion₂_of_subset m hmn Subset.rfl
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (lt_of_not_ge hmn)
      rw [show n + k + 1 = n + (k + 1) by omega, hvanish]; exact Set.empty_subset _

theorem bfwNewAware_disjoint_bfwAware (I : ℤ → ℕ∞) (n : ℕ) :
    Disjoint (bfwNewAware I (n + 1)) (bfwAware I n) := by
  rw [Set.disjoint_left]; intro z hz hmem
  rw [bfwNewAware_succ, Set.mem_iUnion₂] at hz; exact hz.choose_spec.choose_spec.1 hmem

private theorem bfw_seq_props (I : ℤ → ℕ∞) :
    (∀ n, bfwNewAware I n ⊆ bfwAware I n) ∧ Monotone (bfwAware I) ∧
    Pairwise (Function.onFun Disjoint (bfwNewAware I)) ∧
    (∀ n, bfwAware I n = ⋃ k ≤ n, bfwNewAware I k) ∧
    ((⋃ n, bfwAware I n) = ⋃ n, bfwNewAware I n) ∧
    ((∀ n, (bfwNewAware I n).Nonempty) → (⋃ n, bfwAware I n).Infinite) ∧
    ((∀ n, (bfwAware I n).Finite) → (⋃ n, bfwAware I n).Infinite →
      ∀ n, (bfwNewAware I n).Nonempty) :=
  aware_seq_props (newA := bfwNewAware I) (aw := bfwAware I)
    (by rw [bfwNewAware_zero, bfwAware_zero]) (bfwAware_succ I)
    (bfwNewAware_disjoint_bfwAware I) fun n hn ↦ by rw [bfwNewAware_succ, hn]; simp

theorem bfwNewAware_subset_bfwAware (I : ℤ → ℕ∞) (n : ℕ) : bfwNewAware I n ⊆ bfwAware I n :=
  (bfw_seq_props I).1 n

theorem bfwAware_mono (I : ℤ → ℕ∞) : Monotone (bfwAware I) := (bfw_seq_props I).2.1

theorem bfwNewAware_pairwise_disjoint (I : ℤ → ℕ∞) :
    Pairwise (Function.onFun Disjoint (bfwNewAware I)) := (bfw_seq_props I).2.2.1

theorem bfwAware_eq_biUnion_newAware (I : ℤ → ℕ∞) (n : ℕ) :
    bfwAware I n = ⋃ k ≤ n, bfwNewAware I k := (bfw_seq_props I).2.2.2.1 n

theorem iUnion_bfwAware_eq_iUnion_newAware (I : ℤ → ℕ∞) :
    (⋃ n : ℕ, bfwAware I n) = ⋃ n : ℕ, bfwNewAware I n := (bfw_seq_props I).2.2.2.2.1

/-- `bfwAware` is monotone in the radius function `I`. -/
theorem bfwAware_mono_radius {I I' : ℤ → ℕ∞} (hII' : ∀ x : ℤ, I x ≤ I' x) (n : ℕ) :
    bfwAware I n ⊆ bfwAware I' n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [bfwAware_succ]; refine Set.union_subset (ih.trans (bfwAware_mono I' (Nat.le_succ n))) ?_
      rw [bfwNewAware_succ]; refine Set.iUnion₂_subset fun u hu z ⟨_, hzu⟩ ↦ ?_
      have hu' := ih (bfwNewAware_subset_bfwAware I n hu)
      rw [bfwAware_eq_biUnion_newAware, Set.mem_iUnion₂] at hu'; obtain ⟨k, hkn, huk⟩ := hu'
      by_cases hzk : z ∈ bfwAware I' k
      · exact bfwAware_mono I' (by omega) hzk
      · refine bfwAware_mono I' (by omega) (bfwNewAware_subset_bfwAware I' (k + 1) ?_)
        rw [bfwNewAware_succ, Set.mem_iUnion₂]; exact ⟨u, huk, hzk, hzu.trans (hII' u)⟩

/-- If `bfwNewAware I n` is nonempty for all `n`, then `BFW(I)` percolates. -/
theorem bfwNewAware_nonempty_imp_bfwPercolates {I : ℤ → ℕ∞}
    (hne : ∀ n : ℕ, (bfwNewAware I n).Nonempty) : BfwPercolates I :=
  (bfwPercolates_iff I).mpr ((bfw_seq_props I).2.2.2.2.2.1 hne)

/-- When all radii are finite (`I x ≠ ⊤`), `bfwNewAware I n` and `bfwAware I n` are finite. -/
theorem finite_bfwNewAware {I : ℤ → ℕ∞} (hfin : ∀ x : ℤ, I x ≠ ⊤) (n : ℕ) :
    (bfwNewAware I n).Finite ∧ (bfwAware I n).Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hnew : (bfwNewAware I (n + 1)).Finite := by
        rw [bfwNewAware_succ]; refine ih.1.biUnion fun u _ ↦ ?_
        refine (Set.finite_Icc (u - ((I u).toNat : ℤ)) (u + ((I u).toNat : ℤ))).subset
          fun z hz ↦ ?_
        have h1 : (Int.natAbs (z - u) : ℕ∞) ≤ ((I u).toNat : ℕ∞) := by
          have h0 := hz.2; rwa [ENat.natCast_toNat (hfin u)]
        have hle := ENat.natCast_le_natCast.mp h1; simp only [Set.mem_Icc]; omega
      exact ⟨hnew, ih.2.union hnew⟩

/-- When all radii are finite, `BfwPercolates I` is equivalent to
`∀ n, (bfwNewAware I n).Nonempty`. -/
theorem bfwPercolates_iff_forall_newAware_nonempty {I : ℤ → ℕ∞} (hfin : ∀ x : ℤ, I x ≠ ⊤) :
    BfwPercolates I ↔ ∀ n : ℕ, (bfwNewAware I n).Nonempty := by
  rw [bfwPercolates_iff]
  exact ⟨(bfw_seq_props I).2.2.2.2.2.2 fun n ↦ (finite_bfwNewAware hfin n).2,
    (bfw_seq_props I).2.2.2.2.2.1⟩

/-- An infinite injective propagation path `0 = z_0, z_1, z_2, ...` with `z_n ∈ ℬ_{z_{n+1}}`
implies `BfwPercolates I`. -/
theorem bfwPath_imp_bfwPercolates {I : ℤ → ℕ∞}
    (hpath : ∃ z : ℕ → ℤ, Function.Injective z ∧ z 0 = 0 ∧
      ∀ n : ℕ, z n ∈ bfwBall I (z (n + 1))) : BfwPercolates I := by
  obtain ⟨z, hinj, hz0, hstep⟩ := hpath
  have hmem : ∀ n : ℕ, z n ∈ bfwAware I n := fun n ↦ by
    induction n with
    | zero => simp [hz0]
    | succ n ih =>
        rw [bfwAware_eq_biUnion_newAware, Set.mem_iUnion₂] at ih; obtain ⟨k, hkn, hzk⟩ := ih
        by_cases hnext : z (n + 1) ∈ bfwAware I k
        · exact bfwAware_mono I (by omega) hnext
        · refine bfwAware_mono I (by omega) (bfwNewAware_subset_bfwAware I (k + 1) ?_)
          rw [bfwNewAware_succ, Set.mem_iUnion₂]; exact ⟨z n, hzk, hnext, hstep n⟩
  exact (bfwPercolates_iff I).mpr ((Set.infinite_range_of_injective hinj).mono
    (by rintro _ ⟨n, rfl⟩; exact Set.mem_iUnion.mpr ⟨n, hmem n⟩))

/-- When all radii are finite, `BfwPercolates I` is equivalent to the existence of an infinite
injective propagation sequence `0 = z_0, z_1, ...` with `z_n ∈ ℬ_{z_{n+1}}`. -/
theorem bfwPercolates_iff_exists_path {I : ℤ → ℕ∞} (hfin : ∀ x : ℤ, I x ≠ ⊤) :
    BfwPercolates I ↔ ∃ z : ℕ → ℤ, Function.Injective z ∧ z 0 = 0 ∧
      ∀ n : ℕ, z n ∈ bfwBall I (z (n + 1)) := by
  refine ⟨fun hperc ↦ ?_, bfwPath_imp_bfwPercolates⟩
  let snoc (n : ℕ) (p : Fin (n + 1) → ℤ) (y : ℤ) (i : Fin (n + 2)) : ℤ :=
    if h : i.val < n + 1 then p ⟨i.val, h⟩ else y
  have hsnoc_lt : ∀ {n p y} (i : Fin (n + 2)) (hi : i.val < n + 1),
      snoc n p y i = p ⟨i.val, hi⟩ :=
    fun _ hi ↦ by dsimp only [snoc]; split_ifs; rfl
  have hsnoc_last : ∀ n p y, snoc n p y (Fin.last (n + 1)) = y :=
    fun _ _ _ ↦ dite_eq_right_iff.mpr fun h ↦ absurd h (by simp [Fin.val_last])
  have hsnoc_steps : ∀ {n p y}, (∀ j : Fin n, p j.castSucc ∈ bfwBall I (p j.succ)) →
      p (Fin.last n) ∈ bfwBall I y →
      ∀ j : Fin (n + 1), (snoc n p y) j.castSucc ∈ bfwBall I ((snoc n p y) j.succ) := by
    intro n p y hsteps hy j; simp only [mem_bfwBall_iff]; by_cases hj : j.val < n
    · rw [hsnoc_lt j.castSucc j.2, hsnoc_lt j.succ (Nat.succ_lt_succ hj)]
      exact hsteps ⟨j.val, hj⟩
    · have hsucc_last : j.succ = Fin.last (n + 1) := by
        ext; simp [Fin.val_succ, Fin.val_last]; omega
      have heq : (⟨(j.castSucc : Fin (n + 2)).val, j.2⟩ : Fin (n + 1)) =
          Fin.last n := by ext; simp [Fin.val_last]; omega
      rw [hsnoc_lt j.castSucc j.2, hsucc_last, hsnoc_last, heq]; exact hy
  have hstep_fin : ∀ n : ℕ, ∀ y ∈ bfwNewAware I n,
      ∃ p : Fin (n + 1) → ℤ, Function.Injective p ∧ p 0 = 0 ∧ p (Fin.last n) = y ∧
        ∀ j : Fin n, p j.castSucc ∈ bfwBall I (p j.succ) := by
    intro n; induction n with
    | zero => intro y hy; rw [bfwNewAware_zero, Set.mem_singleton_iff] at hy; subst hy
              exact ⟨fun _ ↦ 0, fun a b _ ↦ by ext; omega, rfl, rfl, fun j ↦ Fin.elim0 j⟩
    | succ n ih =>
        intro y hy; rw [bfwNewAware_succ, Set.mem_iUnion₂] at hy
        obtain ⟨u, hu, hy_not, hy_ball⟩ := hy
        obtain ⟨p, hinj, hp0, hplast, hsteps⟩ := ih u hu
        have hy_not_mem : ∀ j : Fin (n + 1), p j ≠ y := by
          intro j hpy; apply hy_not
          have hp_aware : ∀ m : ℕ, (hm : m ≤ n) → p ⟨m, Nat.lt_succ_of_le hm⟩ ∈ bfwAware I m := by
            intro m; induction m with
            | zero => intro _; change p 0 ∈ bfwAware I 0; simp [hp0]
            | succ m ihm =>
                intro hm; have hprev := ihm (by omega)
                rw [bfwAware_eq_biUnion_newAware, Set.mem_iUnion₂] at hprev
                obtain ⟨k, hkm, hpk⟩ := hprev; let jm : Fin n := ⟨m, by omega⟩
                by_cases hmem_k : p jm.succ ∈ bfwAware I k
                · exact bfwAware_mono I (by omega) hmem_k
                · refine bfwAware_mono I (by omega) (bfwNewAware_subset_bfwAware I (k + 1) ?_)
                  rw [bfwNewAware_succ, Set.mem_iUnion₂]
                  exact ⟨p jm.castSucc, hpk, hmem_k, hsteps jm⟩
          have hj_mem := bfwAware_mono I (Nat.le_of_lt_succ j.2)
            (hp_aware j.1 (Nat.le_of_lt_succ j.2))
          rwa [hpy] at hj_mem
        refine ⟨snoc n p y, ?_, hp0, hsnoc_last n p y, hsnoc_steps hsteps (hplast.symm ▸ hy_ball)⟩
        intro a b hab; dsimp [snoc] at hab; split_ifs at hab with ha hb hb
        · have := hinj hab; ext; simpa using Fin.mk.inj this
        · exact absurd hab (hy_not_mem _)
        · exact absurd hab.symm (hy_not_mem _)
        · ext; omega
  have hne := (bfwPercolates_iff_forall_newAware_nonempty hfin).mp hperc
  let Good (k : ℕ) (p : Fin (k + 1) → ℤ) : Prop :=
    Function.Injective p ∧ p 0 = 0 ∧ (∀ j : Fin k, p j.castSucc ∈ bfwBall I (p j.succ)) ∧
    ∀ (N : ℕ) (hN : N ≥ k), ∃ q : Fin (N + 1) → ℤ,
      Function.Injective q ∧ q 0 = 0 ∧ (∀ j : Fin N, q j.castSucc ∈ bfwBall I (q j.succ)) ∧
      ∀ j : Fin (k + 1),
        q ⟨j.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ j.2) hN)⟩ = p j
  have hgood0 : Good 0 (fun _ ↦ 0) := by
    refine ⟨fun a b _ ↦ by ext; omega, rfl, fun j ↦ Fin.elim0 j, fun N _ ↦ ?_⟩
    obtain ⟨y, hy⟩ := hne N; obtain ⟨q, hinj, hq0, _, hsteps⟩ := hstep_fin N y hy
    exact ⟨q, hinj, hq0, hsteps, fun j ↦ by rw [Fin.eq_zero j]; exact hq0⟩
  have hstep_good : ∀ k (p : Fin (k + 1) → ℤ), Good k p →
      ∃ y : ℤ, Good (k + 1) (snoc k p y) := by
    intro k p ⟨_, hp0, hsteps, hext⟩; let u := p (Fin.last k)
    have hball_fin : {y : ℤ | u ∈ bfwBall I y}.Finite := by
      refine (Set.finite_Icc (u - ((I u).toNat : ℤ)) (u + ((I u).toNat : ℤ))).subset
        fun y hy ↦ ?_
      have h1 : (Int.natAbs (y - u) : ℕ∞) ≤ ((I u).toNat : ℕ∞) := by
        have h0 := hy; rwa [ENat.natCast_toNat (hfin u)]
      have hle := ENat.natCast_le_natCast.mp h1; simp only [Set.mem_Icc]; omega
    have hex_y : ∃ y ∈ hball_fin.toFinset,
        ∀ (N : ℕ) (hN : N ≥ k + 1), ∃ q : Fin (N + 1) → ℤ,
          Function.Injective q ∧ q 0 = 0 ∧ (∀ j : Fin N, q j.castSucc ∈ bfwBall I (q j.succ)) ∧
          ∀ j : Fin (k + 2),
            q ⟨j.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ j.2) hN)⟩ =
              snoc k p y j := by
      by_contra! hall; choose N hN using hall
      let M := max (k + 1) (hball_fin.toFinset.attach.sup fun y ↦ N y.1 y.2)
      obtain ⟨q, qinj, q0, qsteps, qpref⟩ := hext M (Nat.le_of_succ_le (le_max_left _ _))
      let y := q ⟨k + 1, by omega⟩
      have hy_fin : y ∈ hball_fin.toFinset := hball_fin.mem_toFinset.mpr <| by
        have h := qsteps ⟨k, by omega⟩; have hk_eq : q ⟨k, by omega⟩ = u := qpref (Fin.last k)
        simpa [u, y, hk_eq] using h
      have hleM : N y hy_fin ≤ M := (Finset.le_sup (f := fun w : hball_fin.toFinset ↦ N w.1 w.2)
        (Finset.mem_attach _ ⟨y, hy_fin⟩)).trans (le_max_right _ _)
      obtain ⟨_, hNq⟩ := hN y hy_fin
      obtain ⟨j, hjne⟩ := hNq
        (fun j ↦ q ⟨j.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ j.2) hleM)⟩)
        (fun a b hab ↦ by have := qinj hab; ext; simpa using Fin.mk.inj this)
        q0 (fun j ↦ qsteps ⟨j.val, Nat.lt_of_lt_of_le j.2 hleM⟩)
      apply hjne; by_cases hj : j.val < k + 1
      · rw [hsnoc_lt j hj]; exact qpref ⟨j.val, hj⟩
      · have hj_last : j = Fin.last (k + 1) := by ext; simp [Fin.val_last]; omega
        rw [hj_last, hsnoc_last]; rfl
    obtain ⟨y, hy_fin, hy_ext⟩ := hex_y; obtain ⟨q1, q1inj, _, _, q1pref⟩ := hy_ext (k + 1) le_rfl
    refine ⟨y, ?_, hp0, hsnoc_steps hsteps (hball_fin.mem_toFinset.mp hy_fin), hy_ext⟩
    intro a b hab; have := q1inj ((q1pref a).trans (hab.trans (q1pref b).symm))
    ext; simpa using Fin.mk.inj this
  let seq : (k : ℕ) → {p : Fin (k + 1) → ℤ // Good k p} :=
    Nat.rec ⟨fun _ ↦ 0, hgood0⟩ fun k prev ↦
      let h := hstep_good k prev.1 prev.2; ⟨snoc k prev.1 h.choose, h.choose_spec⟩
  have hprefix : ∀ (d k : ℕ), (seq (k + d)).1 ⟨k, by omega⟩ = (seq k).1 (Fin.last k) := by
    intro d; induction d with
    | zero => intro k; rfl
    | succ d ih =>
        intro k
        exact (hsnoc_lt _ (Nat.lt_succ_of_le (Nat.le_add_right k d))).trans (ih k)
  refine ⟨fun k ↦ (seq k).1 (Fin.last k), ?_, rfl, ?_⟩
  · intro a b hab; rcases lt_trichotomy a b with hlt | rfl | hgt
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have hval := Fin.mk.inj ((seq (a + d + 1)).2.1 ((hprefix (d + 1) a).trans hab))
      change a = a + d + 1 at hval; omega
    · rfl
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      have hval := Fin.mk.inj ((seq (b + d + 1)).2.1 ((hprefix (d + 1) b).trans hab.symm))
      change b = b + d + 1 at hval; omega
  · intro j
    have hleft : snoc j (seq j).1 (hstep_good j (seq j).1 (seq j).2).choose
        (Fin.last j).castSucc = (seq j).1 (Fin.last j) := hsnoc_lt _ (by simp)
    change (seq j).1 (Fin.last j) ∈ bfwBall I ((seq (j + 1)).1 (Fin.last (j + 1)))
    rw [← hleft]; exact (hstep_good j (seq j).1 (seq j).2).choose_spec.2.2.1 (Fin.last j)

/-! ### Uni-directional firework process `FW(I)` (lines 246–250) -/

/-- Recursive pair `(𝒜̃_n, 𝒜_n)` of newly aware and aware vertices at step `n` for `FW(I)`. -/
def fwStep (I : ℤ → ℕ∞) : ℕ → Set ℤ × Set ℤ
  | 0 => ({0}, {0})
  | n + 1 =>
      let prev := fwStep I n
      let nextNew :=
        ⋃ u ∈ prev.1, {z : ℤ | z ∉ prev.2 ∧ u < z ∧ (((z - u).toNat : ℕ) : ℕ∞) ≤ I u}
      (nextNew, prev.2 ∪ nextNew)

/-- Definitional value of `fwStep` at step `0`. -/
theorem fwStep_zero (I : ℤ → ℕ∞) : fwStep I 0 = ({0}, {0}) := by
  rw [fwStep]

/-- Definitional recurrence of `fwStep` at step `n + 1`. -/
theorem fwStep_succ (I : ℤ → ℕ∞) (n : ℕ) :
    fwStep I (n + 1) =
      let prev := fwStep I n
      let nextNew :=
        ⋃ u ∈ prev.1, {z : ℤ | z ∉ prev.2 ∧ u < z ∧ (((z - u).toNat : ℕ) : ℕ∞) ≤ I u}
      (nextNew, prev.2 ∪ nextNew) := by
  rw [fwStep]

/-- Newly aware vertices `𝒜̃_n` at step `n` in the uni-directional firework process `FW(I)`. -/
def fwNewAware (I : ℤ → ℕ∞) (n : ℕ) : Set ℤ := (fwStep I n).1

/-- Definitional unfolding of `fwNewAware`. -/
theorem fwNewAware_def (I : ℤ → ℕ∞) (n : ℕ) : fwNewAware I n = (fwStep I n).1 := by
  rw [fwNewAware]

/-- Aware vertices `𝒜_n` by step `n` in the uni-directional firework process `FW(I)`. -/
def fwAware (I : ℤ → ℕ∞) (n : ℕ) : Set ℤ := (fwStep I n).2

/-- Definitional unfolding of `fwAware`. -/
theorem fwAware_def (I : ℤ → ℕ∞) (n : ℕ) : fwAware I n = (fwStep I n).2 := by
  rw [fwAware]

/-- Percolation event `|⋃_{n ≥ 0} 𝒜_n| = ∞` for the uni-directional firework process `FW(I)`. -/
def FwPercolates (I : ℤ → ℕ∞) : Prop := (⋃ n : ℕ, fwAware I n).Infinite

/-- Definitional characterization of `FwPercolates`. -/
theorem fwPercolates_iff (I : ℤ → ℕ∞) :
    FwPercolates I ↔ (⋃ n : ℕ, fwAware I n).Infinite := Iff.rfl

@[simp] theorem fwNewAware_zero (I : ℤ → ℕ∞) : fwNewAware I 0 = {0} := by
  rw [fwNewAware_def, fwStep_zero]

@[simp] theorem fwAware_zero (I : ℤ → ℕ∞) : fwAware I 0 = {0} := by
  rw [fwAware_def, fwStep_zero]

@[simp] theorem fwNewAware_succ (I : ℤ → ℕ∞) (n : ℕ) :
    fwNewAware I (n + 1) =
      ⋃ u ∈ fwNewAware I n,
        {z : ℤ | z ∉ fwAware I n ∧ u < z ∧ (((z - u).toNat : ℕ) : ℕ∞) ≤ I u} := by
  rw [fwNewAware_def, fwStep_succ]; dsimp only; rw [← fwNewAware_def, ← fwAware_def]

theorem fwAware_succ (I : ℤ → ℕ∞) (n : ℕ) :
    fwAware I (n + 1) = fwAware I n ∪ fwNewAware I (n + 1) := by
  rw [fwAware_def, fwStep_succ]; dsimp only
  rw [← fwAware_def, ← fwNewAware_def, fwNewAware_succ]

theorem fwNewAware_disjoint_fwAware (I : ℤ → ℕ∞) (n : ℕ) :
    Disjoint (fwNewAware I (n + 1)) (fwAware I n) := by
  rw [Set.disjoint_left]; intro z hz hmem
  rw [fwNewAware_succ, Set.mem_iUnion₂] at hz; exact hz.choose_spec.choose_spec.1 hmem

private theorem fw_seq_props (I : ℤ → ℕ∞) :
    (∀ n, fwNewAware I n ⊆ fwAware I n) ∧ Monotone (fwAware I) ∧
    Pairwise (Function.onFun Disjoint (fwNewAware I)) ∧
    (∀ n, fwAware I n = ⋃ k ≤ n, fwNewAware I k) ∧
    ((⋃ n, fwAware I n) = ⋃ n, fwNewAware I n) ∧
    ((∀ n, (fwNewAware I n).Nonempty) → (⋃ n, fwAware I n).Infinite) ∧
    ((∀ n, (fwAware I n).Finite) → (⋃ n, fwAware I n).Infinite →
      ∀ n, (fwNewAware I n).Nonempty) :=
  aware_seq_props (newA := fwNewAware I) (aw := fwAware I)
    (by rw [fwNewAware_zero, fwAware_zero]) (fwAware_succ I)
    (fwNewAware_disjoint_fwAware I) fun n hn ↦ by rw [fwNewAware_succ, hn]; simp

theorem fwNewAware_subset_fwAware (I : ℤ → ℕ∞) (n : ℕ) : fwNewAware I n ⊆ fwAware I n :=
  (fw_seq_props I).1 n

theorem fwAware_mono (I : ℤ → ℕ∞) : Monotone (fwAware I) := (fw_seq_props I).2.1

theorem fwNewAware_pairwise_disjoint (I : ℤ → ℕ∞) :
    Pairwise (Function.onFun Disjoint (fwNewAware I)) := (fw_seq_props I).2.2.1

theorem fwAware_eq_biUnion_newAware (I : ℤ → ℕ∞) (n : ℕ) :
    fwAware I n = ⋃ k ≤ n, fwNewAware I k := (fw_seq_props I).2.2.2.1 n

theorem iUnion_fwAware_eq_iUnion_newAware (I : ℤ → ℕ∞) :
    (⋃ n : ℕ, fwAware I n) = ⋃ n : ℕ, fwNewAware I n := (fw_seq_props I).2.2.2.2.1

/-- Every vertex ever reached in `FW(I)` is non-negative (`0 ≤ z`). -/
theorem nonneg_of_mem_fwAware {I : ℤ → ℕ∞} {n : ℕ} {z : ℤ} (hz : z ∈ fwAware I n) : 0 ≤ z := by
  induction n generalizing z with
  | zero => rw [fwAware_zero, Set.mem_singleton_iff] at hz; omega
  | succ n ih =>
      rw [fwAware_succ] at hz; rcases hz with hz | hz
      · exact ih hz
      · rw [fwNewAware_succ, Set.mem_iUnion₂] at hz; obtain ⟨u, hu, _, huz, _⟩ := hz
        have := ih (fwNewAware_subset_fwAware I n hu); omega

/-- Downward interval property of `fwAware I n`: if `z ∈ fwAware I n` and `0 ≤ w ≤ z`, then
`w ∈ fwAware I n`. -/
theorem mem_fwAware_of_le {I : ℤ → ℕ∞} {n : ℕ} {z w : ℤ} (hz : z ∈ fwAware I n)
    (hw0 : 0 ≤ w) (hwz : w ≤ z) : w ∈ fwAware I n := by
  induction n generalizing z with
  | zero => rw [fwAware_zero, Set.mem_singleton_iff] at hz; simp [show w = 0 by omega]
  | succ n ih =>
      rw [fwAware_succ] at hz ⊢; rcases hz with hz | hz
      · exact Or.inl (ih hz hwz)
      · rw [fwNewAware_succ, Set.mem_iUnion₂] at hz; obtain ⟨u, hu, _, huz, hle⟩ := hz
        have hu_aware : u ∈ fwAware I n := fwNewAware_subset_fwAware I n hu
        by_cases hwu : w ≤ u
        · exact Or.inl (ih hu_aware hwu)
        · by_cases hwm : w ∈ fwAware I n
          · exact Or.inl hwm
          · refine Or.inr ?_
            rw [fwNewAware_succ, Set.mem_iUnion₂]
            exact ⟨u, hu, hwm, by omega, (ENat.natCast_le_natCast.mpr (by omega)).trans hle⟩

/-- If `fwNewAware I n` is nonempty for all `n`, then `FW(I)` percolates. -/
theorem fwNewAware_nonempty_imp_fwPercolates {I : ℤ → ℕ∞}
    (hne : ∀ n : ℕ, (fwNewAware I n).Nonempty) : FwPercolates I :=
  (fwPercolates_iff I).mpr ((fw_seq_props I).2.2.2.2.2.1 hne)

/-- When all non-negative vertices have finite radii, `FwPercolates I` is equivalent to
`∀ n, (fwNewAware I n).Nonempty`. -/
theorem fwPercolates_iff_forall_newAware_nonempty {I : ℤ → ℕ∞}
    (hfin : ∀ u : ℕ, I (u : ℤ) ≠ ⊤) : FwPercolates I ↔ ∀ n : ℕ, (fwNewAware I n).Nonempty := by
  rw [fwPercolates_iff]
  refine ⟨(fw_seq_props I).2.2.2.2.2.2 fun n ↦ ?_, (fw_seq_props I).2.2.2.2.2.1⟩
  induction n with
  | zero => simp
  | succ n ih =>
      have hnew : (fwNewAware I (n + 1)).Finite := by
        rw [fwNewAware_succ]
        refine (ih.subset (fwNewAware_subset_fwAware I n)).biUnion fun u hu ↦ ?_
        have hu0 := nonneg_of_mem_fwAware (fwNewAware_subset_fwAware I n hu)
        have hfin_u : I u ≠ ⊤ := (Int.toNat_of_nonneg hu0) ▸ hfin u.toNat
        refine (Set.finite_Icc u (u + ((I u).toNat : ℤ))).subset fun z hz ↦ ?_
        have h1 : (((z - u).toNat : ℕ) : ℕ∞) ≤ ((I u).toNat : ℕ∞) := by
          have h0 := hz.2.2; rwa [ENat.natCast_toNat hfin_u]
        have hle := ENat.natCast_le_natCast.mp h1; have huz := hz.2.1
        simp only [Set.mem_Icc]; omega
      exact ih.union hnew

/-- Barrier characterization of non-percolation for `FW(I)`: `¬ FwPercolates I` iff there exists
`m : ℕ` such that `I u ≤ m - u` for every `0 ≤ u ≤ m`. -/
theorem not_fwPercolates_iff (I : ℤ → ℕ∞) :
    ¬ FwPercolates I ↔ ∃ m : ℕ, ∀ u ∈ Finset.Iic m, I (u : ℤ) ≤ ((m - u : ℕ) : ℕ∞) := by
  rw [fwPercolates_iff]
  constructor
  · intro hnot
    have hfin : (⋃ n : ℕ, fwAware I n).Finite := Set.not_infinite.mp hnot
    obtain ⟨xmax, hxmax_mem, hxmax_max⟩ := hfin.toFinset.exists_max_image (fun x : ℤ ↦ x)
      (hfin.toFinset_nonempty.mpr ⟨0, Set.mem_iUnion.mpr ⟨0, by simp⟩⟩)
    obtain ⟨n0, hxmax_n0⟩ := Set.mem_iUnion.mp (hfin.mem_toFinset.mp hxmax_mem)
    have hxmax_nonneg := nonneg_of_mem_fwAware hxmax_n0
    let m : ℕ := xmax.toNat
    have hm_eq : (m : ℤ) = xmax := Int.toNat_of_nonneg hxmax_nonneg
    refine ⟨m, fun u hu ↦ ?_⟩; rw [Finset.mem_Iic] at hu; by_contra! hgt
    have hu_vis : (u : ℤ) ∈ ⋃ n : ℕ, fwAware I n :=
      Set.mem_iUnion.mpr ⟨n0, mem_fwAware_of_le hxmax_n0 (Int.natCast_nonneg u) (by omega)⟩
    rw [iUnion_fwAware_eq_iUnion_newAware, Set.mem_iUnion] at hu_vis; obtain ⟨k, huk⟩ := hu_vis
    have hnext_not_vis : ((m + 1 : ℕ) : ℤ) ∉ ⋃ n : ℕ, fwAware I n := fun hmem ↦ by
      have hle := hxmax_max _ (hfin.mem_toFinset.mpr hmem); omega
    have hnext_new : ((m + 1 : ℕ) : ℤ) ∈ fwNewAware I (k + 1) := by
      rw [fwNewAware_succ, Set.mem_iUnion₂]
      refine ⟨(u : ℤ), huk, fun hk ↦ hnext_not_vis (Set.mem_iUnion.mpr ⟨k, hk⟩), by omega, ?_⟩
      rw [show (((m + 1 : ℕ) : ℤ) - (u : ℤ)).toNat = m - u + 1 by omega]
      rcases eq_top_or_lt_top (I (u : ℤ)) with htop | hlt
      · exact htop ▸ le_top
      · rw [← ENat.natCast_toNat hlt.ne] at hgt ⊢
        exact ENat.natCast_le_natCast.mpr (by have := ENat.natCast_lt_natCast.mp hgt; omega)
    exact hnext_not_vis (Set.mem_iUnion.mpr ⟨k + 1, fwNewAware_subset_fwAware I (k + 1) hnext_new⟩)
  · rintro ⟨m, hm⟩ hperc
    refine hperc ((Set.finite_Icc (0 : ℤ) (m : ℤ)).subset (Set.iUnion_subset fun n ↦ ?_))
    induction n with
    | zero => simp
    | succ n ih =>
        rw [fwAware_succ]; refine Set.union_subset ih ?_
        rw [fwNewAware_succ]; refine Set.iUnion₂_subset fun u hu z ⟨_, huz, hle⟩ ↦ ?_
        obtain ⟨hu0, hum⟩ := ih (fwNewAware_subset_fwAware I n hu)
        have hbar := hm u.toNat (Finset.mem_Iic.mpr (by omega))
        rw [Int.toNat_of_nonneg hu0] at hbar
        have h2 := ENat.natCast_le_natCast.mp (hle.trans hbar); simp only [Set.mem_Icc]; omega

/-- Event-level barrier identity for `¬ FwPercolates`. -/
theorem setOf_not_fwPercolates {Ω : Type*} (I : Ω → ℤ → ℕ∞) :
    {ω : Ω | ¬ FwPercolates (I ω)} =
      ⋃ m : ℕ, ⋂ u ∈ Finset.Iic m, {ω : Ω | I ω (u : ℤ) ≤ ((m - u : ℕ) : ℕ∞)} := by
  ext ω; simp [not_fwPercolates_iff]

/-! ### Mirrored process `BFW*(I)` and deterministic couplings (Equations 2.2–2.3) -/

/-- Mirrored radius assignment `I_{-x} = I_x` for `x ∈ ℕ_0`. -/
def mirrorRadius (I : ℤ → ℕ∞) (x : ℤ) : ℕ∞ := I (Int.natAbs x)

@[simp] theorem mirrorRadius_apply (I : ℤ → ℕ∞) (x : ℤ) :
    mirrorRadius I x = I (Int.natAbs x) := by
  rw [mirrorRadius]

/-- Newly aware vertices `𝒜̃^{BFW*}_n` at step `n` in `BFW*(I)`. -/
def bfwStarNewAware (I : ℤ → ℕ∞) (n : ℕ) : Set ℤ := bfwNewAware (mirrorRadius I) n

/-- Definitional unfolding of `bfwStarNewAware`. -/
theorem bfwStarNewAware_def (I : ℤ → ℕ∞) (n : ℕ) :
    bfwStarNewAware I n = bfwNewAware (mirrorRadius I) n := by
  rw [bfwStarNewAware]

/-- Aware vertices `𝒜^{BFW*}_n` by step `n` in `BFW*(I)`. -/
def bfwStarAware (I : ℤ → ℕ∞) (n : ℕ) : Set ℤ := bfwAware (mirrorRadius I) n

/-- Definitional unfolding of `bfwStarAware`. -/
theorem bfwStarAware_def (I : ℤ → ℕ∞) (n : ℕ) :
    bfwStarAware I n = bfwAware (mirrorRadius I) n := by
  rw [bfwStarAware]

@[simp] theorem bfwStarNewAware_zero (I : ℤ → ℕ∞) : bfwStarNewAware I 0 = {0} := by
  rw [bfwStarNewAware_def, bfwNewAware_zero]

@[simp] theorem bfwStarAware_zero (I : ℤ → ℕ∞) : bfwStarAware I 0 = {0} := by
  rw [bfwStarAware_def, bfwAware_zero]

@[simp] theorem bfwStarNewAware_succ (I : ℤ → ℕ∞) (n : ℕ) :
    bfwStarNewAware I (n + 1) =
      ⋃ u ∈ bfwStarNewAware I n,
        {z : ℤ | z ∉ bfwStarAware I n ∧ (Int.natAbs (z - u) : ℕ∞) ≤ I (Int.natAbs u)} := by
  rw [bfwStarNewAware_def, bfwNewAware_succ]
  simp only [← bfwStarNewAware_def, ← bfwStarAware_def, mirrorRadius_apply]

theorem bfwStarAware_succ (I : ℤ → ℕ∞) (n : ℕ) :
    bfwStarAware I (n + 1) = bfwStarAware I n ∪ bfwStarNewAware I (n + 1) := by
  rw [bfwStarAware_def, bfwAware_succ, ← bfwStarAware_def, ← bfwStarNewAware_def]

/-- Percolation event for the mirrored bi-directional firework process `BFW*(I)`. -/
def BfwStarPercolates (I : ℤ → ℕ∞) : Prop := BfwPercolates (mirrorRadius I)

/-- Definitional characterization of `BfwStarPercolates`. -/
theorem bfwStarPercolates_iff (I : ℤ → ℕ∞) :
    BfwStarPercolates I ↔ BfwPercolates (mirrorRadius I) := Iff.rfl

private theorem bfwStar_symm_level (I : ℤ → ℕ∞) (n : ℕ) :
    bfwStarNewAware I n = fwNewAware I n ∪ Neg.neg '' fwNewAware I n ∧
      bfwStarAware I n = fwAware I n ∪ Neg.neg '' fwAware I n := by
  induction n with
  | zero => constructor <;> ext z <;> simp
  | succ n ih =>
      obtain ⟨ih_new, ih_aw⟩ := ih
      have hpos_step : ∀ {u w : ℤ}, u ∈ fwNewAware I n →
          w ∉ fwAware I n ∪ Neg.neg '' fwAware I n → 0 < w →
          (Int.natAbs (w - u) : ℕ∞) ≤ I u → w ∈ fwNewAware I (n + 1) := by
        intro u w hu hw_not hw0 hdist
        have huw : u < w := by
          by_contra! hwu
          exact hw_not
            (Or.inl (mem_fwAware_of_le (fwNewAware_subset_fwAware I n hu) (by omega) hwu))
        rw [fwNewAware_succ, Set.mem_iUnion₂]
        exact ⟨u, hu, fun hwf ↦ hw_not (Or.inl hwf), huw,
          (show (w - u).toNat = Int.natAbs (w - u) by omega) ▸ hdist⟩
      have hneg_step : ∀ {u w : ℤ}, u ∈ fwNewAware I n → 0 ≤ u →
          w ∉ fwAware I n ∪ Neg.neg '' fwAware I n → w < 0 →
          (Int.natAbs (w - u) : ℕ∞) ≤ I u → -w ∈ fwNewAware I (n + 1) := by
        intro u w hu hu0 hw_not hw0 hdist
        have huw : u < -w := by
          by_contra! hwu
          exact hw_not (Or.inr ⟨-w, mem_fwAware_of_le (fwNewAware_subset_fwAware I n hu)
            (by omega) hwu, neg_neg w⟩)
        rw [fwNewAware_succ, Set.mem_iUnion₂]
        refine ⟨u, hu, fun hmz ↦ hw_not (Or.inr ⟨-w, hmz, neg_neg w⟩), huw, ?_⟩
        have habs : (Int.natAbs (w - u) : ℤ) = -(w - u) := Int.ofNat_natAbs_of_nonpos (by omega)
        exact (ENat.natCast_le_natCast.mpr (by omega)).trans hdist
      have hnew : bfwStarNewAware I (n + 1) =
          fwNewAware I (n + 1) ∪ Neg.neg '' fwNewAware I (n + 1) := by
        rw [bfwStarNewAware_succ, ih_new, ih_aw]; ext z
        simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq,
          Set.mem_union, Set.mem_image]
        constructor
        · rintro ⟨u, hu_new | ⟨v, hv_new, rfl⟩, hz_not, hdist⟩
          · have hu0 := nonneg_of_mem_fwAware (fwNewAware_subset_fwAware I n hu_new)
            rw [Int.natAbs_of_nonneg hu0] at hdist
            rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
            · exact Or.inr ⟨-z, hneg_step hu_new hu0 hz_not hz_neg hdist, neg_neg z⟩
            · exact False.elim (hz_not (Or.inl (fwAware_mono I (Nat.zero_le n) (by simp))))
            · exact Or.inl (hpos_step hu_new hz_not hz_pos hdist)
          · have hv0 := nonneg_of_mem_fwAware (fwNewAware_subset_fwAware I n hv_new)
            rw [show (Int.natAbs (-v) : ℤ) = v by
              rw [Int.natAbs_neg]; exact Int.natAbs_of_nonneg hv0] at hdist
            have hz_not' : -z ∉ fwAware I n ∪ Neg.neg '' fwAware I n := by
              rintro (hmz | ⟨w, hwf, hwmz⟩)
              · exact hz_not (Or.inr ⟨-z, hmz, neg_neg z⟩)
              · exact hz_not (Or.inl ((by omega : w = z) ▸ hwf))
            have hdist' : (Int.natAbs (-z - v) : ℕ∞) ≤ I v :=
              (show Int.natAbs (-z - v) = Int.natAbs (z - -v) by omega) ▸ hdist
            rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
            · exact Or.inr ⟨-z, hpos_step hv_new hz_not' (by omega) hdist', neg_neg z⟩
            · exact False.elim (hz_not (Or.inl (fwAware_mono I (Nat.zero_le n) (by simp))))
            · have hmem := hneg_step hv_new hv0 hz_not' (by omega) hdist'
              rw [neg_neg] at hmem; exact Or.inl hmem
        · rintro (hz | ⟨w, hw, rfl⟩)
          · rw [fwNewAware_succ, Set.mem_iUnion₂] at hz; obtain ⟨u, hu, hz_not, huz, hdist⟩ := hz
            have hu0 := nonneg_of_mem_fwAware (fwNewAware_subset_fwAware I n hu)
            refine ⟨u, Or.inl hu, ?_, ?_⟩
            · rintro (hzf | ⟨y, hyf, hyz⟩)
              exacts [hz_not hzf, by have := nonneg_of_mem_fwAware hyf; omega]
            · rwa [Int.natAbs_of_nonneg hu0, show Int.natAbs (z - u) = (z - u).toNat by omega]
          · rw [fwNewAware_succ, Set.mem_iUnion₂] at hw; obtain ⟨u, hu, hw_not, huw, hdist⟩ := hw
            have hu0 := nonneg_of_mem_fwAware (fwNewAware_subset_fwAware I n hu)
            refine ⟨-u, Or.inr ⟨u, hu, rfl⟩, ?_, ?_⟩
            · rintro (hwf | ⟨y, hyf, hyw⟩)
              · have := nonneg_of_mem_fwAware hwf; omega
              · exact hw_not ((by omega : y = w) ▸ hyf)
            · rw [show (Int.natAbs (-u) : ℤ) = u by
                  rw [Int.natAbs_neg]; exact Int.natAbs_of_nonneg hu0,
                show Int.natAbs (-w - -u) = (w - u).toNat by omega]; exact hdist
      refine ⟨hnew, ?_⟩; rw [bfwStarAware_succ, ih_aw, hnew, fwAware_succ, Set.image_union]
      ext z; simp only [Set.mem_union]; tauto

/-- Deterministic equivalence between `BFW*(I)` and `FW(I)` (line 289). -/
theorem bfwStarPercolates_iff_fwPercolates (I : ℤ → ℕ∞) :
    BfwStarPercolates I ↔ FwPercolates I := by
  have hunion : (⋃ n : ℕ, bfwStarAware I n) =
      (⋃ n : ℕ, fwAware I n) ∪ Neg.neg '' (⋃ n : ℕ, fwAware I n) := by
    ext z; simp only [Set.mem_iUnion, Set.mem_union, Set.mem_image, (bfwStar_symm_level I _).2]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, hn | ⟨w, hw, rfl⟩⟩; exacts [Or.inl ⟨n, hn⟩, Or.inr ⟨w, ⟨n, hw⟩, rfl⟩]
    · rintro (⟨n, hn⟩ | ⟨w, ⟨n, hw⟩, rfl⟩); exacts [⟨n, Or.inl hn⟩, ⟨n, Or.inr ⟨w, hw, rfl⟩⟩]
  rw [bfwStarPercolates_iff, bfwPercolates_iff, fwPercolates_iff]
  simp_rw [← bfwStarAware_def]
  rw [hunion, Set.infinite_union, Set.infinite_image_iff neg_injective.injOn]; tauto

/-- Deterministic coupling: percolation in `FW(I)` implies percolation in `BFW(I)` (line 267). -/
theorem fwPercolates_imp_bfwPercolates (I : ℤ → ℕ∞) :
    FwPercolates I → BfwPercolates I := by
  have hsub : ∀ n : ℕ, fwAware I n ⊆ bfwAware I n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [fwAware_succ]; refine Set.union_subset (ih.trans (bfwAware_mono I (Nat.le_succ n))) ?_
        rw [fwNewAware_succ]; refine Set.iUnion₂_subset fun u hu z ⟨_, huz, hle⟩ ↦ ?_
        have hu' := ih (fwNewAware_subset_fwAware I n hu)
        rw [bfwAware_eq_biUnion_newAware, Set.mem_iUnion₂] at hu'; obtain ⟨k, hkn, huk⟩ := hu'
        by_cases hzk : z ∈ bfwAware I k
        · exact bfwAware_mono I (by omega) hzk
        · refine bfwAware_mono I (by omega) (bfwNewAware_subset_bfwAware I (k + 1) ?_)
          rw [bfwNewAware_succ, Set.mem_iUnion₂]
          exact ⟨u, huk, hzk, (show Int.natAbs (z - u) = (z - u).toNat by omega) ▸ hle⟩
  exact fun hperc ↦
    (bfwPercolates_iff I).mpr (((fwPercolates_iff I).mp hperc).mono (Set.iUnion_mono hsub))

/-- Symmetrized coupled radius `I^*_x = max(I_{-x}, I_x)` (Equation 2.2). -/
def coupledMirrorRadius (I : ℤ → ℕ∞) (z : ℤ) : ℕ∞ :=
  max (I (Int.natAbs z)) (I (-(Int.natAbs z)))

@[simp] theorem coupledMirrorRadius_apply (I : ℤ → ℕ∞) (z : ℤ) :
    coupledMirrorRadius I z = max (I (Int.natAbs z)) (I (-(Int.natAbs z))) := by
  rw [coupledMirrorRadius]

/-- Deterministic coupling: percolation in `BFW(I)` implies percolation in `BFW*(I^*)`
(Equation 2.3). -/
theorem bfwPercolates_imp_bfwStarPercolates (I : ℤ → ℕ∞) :
    BfwPercolates I → BfwStarPercolates (coupledMirrorRadius I) := by
  intro hperc
  rw [bfwStarPercolates_iff, bfwPercolates_iff]
  refine ((bfwPercolates_iff I).mp hperc).mono (Set.iUnion_mono fun n ↦ ?_)
  refine bfwAware_mono_radius (fun x ↦ ?_) n
  simp only [mirrorRadius_apply, coupledMirrorRadius_apply, Int.natAbs_natCast]
  rcases Int.natAbs_eq x with hx | hx
  · exact hx ▸ le_max_left (I (Int.natAbs x)) (I (-(Int.natAbs x)))
  · exact hx ▸ le_max_right (I (Int.natAbs x)) (I (-(Int.natAbs x)))

end Papers.arxiv_2503_09766

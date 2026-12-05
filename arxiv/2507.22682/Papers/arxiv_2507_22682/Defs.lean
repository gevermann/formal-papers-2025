module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Adaricheva, A. Mata, S. Silberger, A.
   Zamojska-Dzienio, "Conjecture on Maximal Sublattices of Finite Semidistributive Lattices and
   Beyond", arXiv:2507.22682 (v3), https://arxiv.org/abs/2507.22682, DOI:
   https://doi.org/10.46298/dmtcs.16374. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.Semidistributive
public import PaperLib.Combinatorics.ConvexGeometry.JoinDimension
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Atoms
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.Minimal
public import Mathlib.Order.Sublattice

import Mathlib.Data.Finset.Max

/-!
# Preliminaries and Core Definitions for Maximal Sublattices

Foundational definitions, inductive sublattice-generation sequences, bounding elements, strict
canonical joinands/meetands, indecomposability, and open hypotheses/questions from
`arXiv:2507.22682v3` (Section 2, Definition 2.1, Definition 4.1, Hypotheses 1–4, Questions 1–2),
using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_22682

/-! ### 1. Complements, Maximal Sublattices, Intervals, and Convexity -/

section SublatticesAndIntervals

/-- The complement of a sublattice `S` in a lattice `L`. -/
def complSet {L : Type*} [Lattice L] (S : Sublattice L) : Set L := (S : Set L)ᶜ
theorem complSet_def {L : Type*} [Lattice L] (S : Sublattice L) :
    complSet S = (S : Set L)ᶜ := by rfl
@[simp] theorem mem_complSet_iff {L : Type*} [Lattice L] (S : Sublattice L) (x : L) :
    x ∈ complSet S ↔ x ∉ S := by rfl

/-- The dual sublattice of `S : Sublattice L` inside `Lᵒᵈ`. -/
def dualSublattice {L : Type*} [Lattice L] (S : Sublattice L) : Sublattice Lᵒᵈ :=
  Sublattice.ofIsSublattice (OrderDual.ofDual ⁻¹' (S : Set L))
    (isSublattice_preimage_ofDual.mpr S.isSublattice)
theorem dualSublattice_def {L : Type*} [Lattice L] (S : Sublattice L) :
    (dualSublattice S : Set Lᵒᵈ) = OrderDual.ofDual ⁻¹' (S : Set L) := by rfl
@[simp] theorem mem_dualSublattice_iff {L : Type*} [Lattice L] (S : Sublattice L) (x : Lᵒᵈ) :
    x ∈ dualSublattice S ↔ OrderDual.ofDual x ∈ S := by rfl
@[simp] theorem complSet_dualSublattice {L : Type*} [Lattice L] (S : Sublattice L) :
    complSet (dualSublattice S) = OrderDual.ofDual ⁻¹' complSet S := by rfl

/-- A sublattice `M` is maximal if it is a coatom in `Sublattice L`. -/
def IsMaximalSublattice {L : Type*} [Lattice L] (M : Sublattice L) : Prop := IsCoatom M
theorem isMaximalSublattice_def {L : Type*} [Lattice L] (M : Sublattice L) :
    IsMaximalSublattice M = IsCoatom M := by rfl
@[simp] theorem isMaximalSublattice_iff_isCoatom {L : Type*} [Lattice L] (M : Sublattice L) :
    IsMaximalSublattice M ↔ IsCoatom M := by rfl
theorem IsMaximalSublattice.ne_top {L : Type*} [Lattice L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) : M ≠ ⊤ := hM.1
theorem IsMaximalSublattice.eq_top_of_lt {L : Type*} [Lattice L] {M S : Sublattice L}
    (hM : IsMaximalSublattice M) (hMS : M < S) : S = ⊤ := hM.2 S hMS

theorem isMaximalSublattice_iff_forall_eq {L : Type*} [Lattice L] (M : Sublattice L) :
    IsMaximalSublattice M ↔ M ≠ ⊤ ∧ ∀ S : Sublattice L, S ≠ ⊤ → M ≤ S → M = S :=
  ⟨fun h ↦ ⟨h.1, fun S hS hMS ↦ hMS.eq_or_lt.resolve_right fun hlt ↦ hS (h.2 S hlt)⟩,
   fun ⟨hne, h⟩ ↦ ⟨hne, fun S hMS ↦ by by_contra htop; exact hMS.ne (h S htop hMS.le)⟩⟩

theorem isMaximalSublattice_iff_latticeClosure_eq_univ {L : Type*} [Lattice L]
    (M : Sublattice L) :
    IsMaximalSublattice M ↔
      M ≠ ⊤ ∧ ∀ a ∉ M, latticeClosure (insert a (M : Set L)) = Set.univ := by
  refine ⟨fun h ↦ ⟨h.1, fun a ha ↦ ?_⟩, fun ⟨hne, h⟩ ↦ ⟨hne, fun S hMS ↦ ?_⟩⟩
  · let S := Sublattice.ofIsSublattice (latticeClosure (insert a (M : Set L)))
      isSublattice_latticeClosure
    have hlt : M < S := lt_of_le_of_ne
      (fun _ hx ↦ subset_latticeClosure (Set.mem_insert_of_mem a hx))
      fun heq ↦ ha <| by rw [heq]; exact subset_latticeClosure (Set.mem_insert a _)
    exact congrArg (fun T : Sublattice L ↦ (T : Set L)) (h.2 S hlt)
  · obtain ⟨a, haS, haM⟩ := Set.not_subset.mp fun hsub ↦ hMS.not_ge hsub
    have huniv : Set.univ ⊆ (S : Set L) :=
      (h a haM) ▸ latticeClosure_min (Set.insert_subset_iff.mpr ⟨haS, hMS.le⟩) S.isSublattice
    exact Sublattice.coe_eq_univ.mp (Set.eq_univ_iff_forall.mpr fun x ↦ huniv (Set.mem_univ x))

theorem isMaximalSublattice_dualSublattice_iff {L : Type*} [Lattice L] (M : Sublattice L) :
    IsMaximalSublattice (dualSublattice M) ↔ IsMaximalSublattice M := by
  let inv (T : Sublattice Lᵒᵈ) : Sublattice L := Sublattice.ofIsSublattice
    (OrderDual.toDual ⁻¹' (T : Set Lᵒᵈ)) (isSublattice_preimage_toDual.mpr T.isSublattice)
  have htop (S : Sublattice L) : dualSublattice S = ⊤ ↔ S = ⊤ :=
    ⟨fun h ↦ Sublattice.ext fun x ↦ by simpa using congrArg (OrderDual.toDual x ∈ ·) h,
     fun h ↦ Sublattice.ext fun x ↦ by simpa using congrArg (OrderDual.ofDual x ∈ ·) h⟩
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨fun hM ↦ hne ((htop M).mpr hM), fun S hMS ↦ (htop S).mp (h _ hMS)⟩,
    fun ⟨hne, h⟩ ↦ ⟨fun hM ↦ hne ((htop M).mp hM), fun T hMT ↦ ?_⟩⟩
  have h1 : dualSublattice (inv T) = T := Sublattice.ext fun _ ↦ Iff.rfl
  rw [← h1] at hMT ⊢; exact (htop (inv T)).mpr (h (inv T) hMT)
theorem IsMaximalSublattice.dual {L : Type*} [Lattice L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) : IsMaximalSublattice (dualSublattice M) :=
  (isMaximalSublattice_dualSublattice_iff M).mpr hM
theorem IsMaximalSublattice.complSet_nonempty {L : Type*} [Lattice L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) : (complSet M).Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty, complSet_def, Set.compl_empty_iff,
    Sublattice.coe_eq_univ] at h; exact hM.1 h

/-- A `(0,1)`-sublattice of a bounded lattice contains both `⊥` and `⊤`. -/
def IsZeroOneSublattice {L : Type*} [Lattice L] [BoundedOrder L] (S : Sublattice L) : Prop :=
  (⊥ : L) ∈ S ∧ (⊤ : L) ∈ S
theorem isZeroOneSublattice_def {L : Type*} [Lattice L] [BoundedOrder L] (S : Sublattice L) :
    IsZeroOneSublattice S = ((⊥ : L) ∈ S ∧ (⊤ : L) ∈ S) := by rfl
@[simp] theorem isZeroOneSublattice_iff {L : Type*} [Lattice L] [BoundedOrder L]
    (S : Sublattice L) : IsZeroOneSublattice S ↔ (⊥ : L) ∈ S ∧ (⊤ : L) ∈ S := by rfl

/-- A subset `C` of a partial order is a closed interval `[a, b]` with `a ≤ b`. -/
def IsInterval {L : Type*} [PartialOrder L] (C : Set L) : Prop :=
  ∃ a b : L, a ≤ b ∧ C = Set.Icc a b
theorem isInterval_def {L : Type*} [PartialOrder L] (C : Set L) :
    IsInterval C = (∃ a b : L, a ≤ b ∧ C = Set.Icc a b) := by rfl
@[simp] theorem isInterval_iff {L : Type*} [PartialOrder L] (C : Set L) :
    IsInterval C ↔ ∃ a b : L, a ≤ b ∧ C = Set.Icc a b := by rfl
theorem IsInterval.ordConnected {L : Type*} [PartialOrder L] {C : Set L} (hC : IsInterval C) :
    C.OrdConnected := by obtain ⟨_, _, _, rfl⟩ := hC; exact Set.ordConnected_Icc
theorem isInterval_iff_toDual {L : Type*} [PartialOrder L] (C : Set L) :
    IsInterval (OrderDual.ofDual ⁻¹' C) ↔ IsInterval C := by
  refine ⟨fun ⟨a, b, hab, hC⟩ ↦ ⟨OrderDual.ofDual b, OrderDual.ofDual a, hab, ?_⟩,
    fun ⟨a, b, hab, hC⟩ ↦ ⟨OrderDual.toDual b, OrderDual.toDual a, hab, ?_⟩⟩
  · ext x; exact (Set.ext_iff.mp hC (OrderDual.toDual x)).trans ⟨And.symm, And.symm⟩
  · ext x; exact (Set.ext_iff.mp hC (OrderDual.ofDual x)).trans ⟨And.symm, And.symm⟩
theorem IsInterval.toDual {L : Type*} [PartialOrder L] {C : Set L} (hC : IsInterval C) :
    IsInterval (OrderDual.ofDual ⁻¹' C) := (isInterval_iff_toDual C).mpr hC

/-- `C` is a union of closed intervals `[a, b]` with a common minimum `a`. -/
def IsUnionIntervalsWithCommonMin {L : Type*} [PartialOrder L] (C : Set L) : Prop :=
  ∃ (a : L) (B : Set L), B.Nonempty ∧ (∀ b ∈ B, a ≤ b) ∧ C = ⋃ b ∈ B, Set.Icc a b
theorem isUnionIntervalsWithCommonMin_def {L : Type*} [PartialOrder L] (C : Set L) :
    IsUnionIntervalsWithCommonMin C = (∃ (a : L) (B : Set L),
      B.Nonempty ∧ (∀ b ∈ B, a ≤ b) ∧ C = ⋃ b ∈ B, Set.Icc a b) := by rfl
@[simp] theorem isUnionIntervalsWithCommonMin_iff {L : Type*} [PartialOrder L] (C : Set L) :
    IsUnionIntervalsWithCommonMin C ↔ ∃ (a : L) (B : Set L),
      B.Nonempty ∧ (∀ b ∈ B, a ≤ b) ∧ C = ⋃ b ∈ B, Set.Icc a b := by rfl

/-- `C` is a union of closed intervals `[a, b]` with a common maximum `b`. -/
def IsUnionIntervalsWithCommonMax {L : Type*} [PartialOrder L] (C : Set L) : Prop :=
  ∃ (b : L) (A : Set L), A.Nonempty ∧ (∀ a ∈ A, a ≤ b) ∧ C = ⋃ a ∈ A, Set.Icc a b
theorem isUnionIntervalsWithCommonMax_def {L : Type*} [PartialOrder L] (C : Set L) :
    IsUnionIntervalsWithCommonMax C = (∃ (b : L) (A : Set L),
      A.Nonempty ∧ (∀ a ∈ A, a ≤ b) ∧ C = ⋃ a ∈ A, Set.Icc a b) := by rfl
@[simp] theorem isUnionIntervalsWithCommonMax_iff {L : Type*} [PartialOrder L] (C : Set L) :
    IsUnionIntervalsWithCommonMax C ↔ ∃ (b : L) (A : Set L),
      A.Nonempty ∧ (∀ a ∈ A, a ≤ b) ∧ C = ⋃ a ∈ A, Set.Icc a b := by rfl

theorem IsInterval.isUnionIntervalsWithCommonMin {L : Type*} [PartialOrder L] {C : Set L}
    (hC : IsInterval C) : IsUnionIntervalsWithCommonMin C := by
  obtain ⟨a, b, hab, rfl⟩ := hC
  exact ⟨a, {b}, Set.singleton_nonempty b, fun _ hb ↦ hb ▸ hab, by simp⟩
theorem IsInterval.isUnionIntervalsWithCommonMax {L : Type*} [PartialOrder L] {C : Set L}
    (hC : IsInterval C) : IsUnionIntervalsWithCommonMax C := by
  obtain ⟨a, b, hab, rfl⟩ := hC
  exact ⟨b, {a}, Set.singleton_nonempty a, fun _ ha ↦ ha ▸ hab, by simp⟩
private theorem iUnion_Icc_dual_left {L : Type*} [PartialOrder L] (a : L) (B : Set L) :
    OrderDual.ofDual ⁻¹' (⋃ b ∈ B, Set.Icc a b) =
      ⋃ b ∈ OrderDual.toDual '' B, Set.Icc b (OrderDual.toDual a) := by
  ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨b, hb, h1, h2⟩ ↦ ⟨_, ⟨b, hb, rfl⟩, h2, h1⟩,
    fun ⟨_, ⟨b, hb, rfl⟩, h1, h2⟩ ↦ ⟨b, hb, h2, h1⟩⟩
private theorem iUnion_Icc_dual_right {L : Type*} [PartialOrder L] (b : Lᵒᵈ) (A : Set Lᵒᵈ) :
    OrderDual.toDual ⁻¹' (⋃ a ∈ A, Set.Icc a b) =
      ⋃ a ∈ OrderDual.ofDual '' A, Set.Icc (OrderDual.ofDual b) a := by
  ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨a, ha, h1, h2⟩ ↦ ⟨_, ⟨a, ha, rfl⟩, h2, h1⟩,
    fun ⟨_, ⟨a, ha, rfl⟩, h1, h2⟩ ↦ ⟨a, ha, h2, h1⟩⟩
theorem isUnionIntervalsWithCommonMax_toDual_iff {L : Type*} [PartialOrder L] (C : Set L) :
    IsUnionIntervalsWithCommonMax (OrderDual.ofDual ⁻¹' C) ↔
      IsUnionIntervalsWithCommonMin C := by
  refine ⟨fun ⟨b, A, hA, hle, hC⟩ ↦ ⟨OrderDual.ofDual b, OrderDual.ofDual '' A, hA.image _,
      by rintro _ ⟨a, ha, rfl⟩; exact hle a ha, ?_⟩,
    fun ⟨a, B, hB, hle, hC⟩ ↦ ⟨OrderDual.toDual a, OrderDual.toDual '' B, hB.image _,
      by rintro _ ⟨b, hb, rfl⟩; exact hle b hb, by rw [hC, iUnion_Icc_dual_left]⟩⟩
  have hpre : OrderDual.toDual ⁻¹' (OrderDual.ofDual ⁻¹' C) = C := by ext; simp
  rw [← hpre, hC, iUnion_Icc_dual_right]
theorem isUnionIntervalsWithCommonMin_toDual_iff {L : Type*} [PartialOrder L] (C : Set L) :
    IsUnionIntervalsWithCommonMin (OrderDual.ofDual ⁻¹' C) ↔
      IsUnionIntervalsWithCommonMax C := by
  refine ⟨fun ⟨a, B, hB, hle, hC⟩ ↦ ⟨OrderDual.ofDual a, OrderDual.ofDual '' B, hB.image _,
      by rintro _ ⟨b, hb, rfl⟩; exact hle b hb, ?_⟩,
    fun ⟨b, A, hA, hle, hC⟩ ↦ ⟨OrderDual.toDual b, OrderDual.toDual '' A, hA.image _,
      by rintro _ ⟨a, ha, rfl⟩; exact hle a ha, ?_⟩⟩
  · have hpre : OrderDual.toDual ⁻¹' (OrderDual.ofDual ⁻¹' C) = C := by ext; simp
    rw [← hpre, hC]; ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Set.mem_Icc]
    exact ⟨fun ⟨b, hb, h1, h2⟩ ↦ ⟨_, ⟨b, hb, rfl⟩, h2, h1⟩,
      fun ⟨_, ⟨b, hb, rfl⟩, h1, h2⟩ ↦ ⟨b, hb, h2, h1⟩⟩
  · rw [hC]; ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Set.mem_Icc]
    exact ⟨fun ⟨a, ha, h1, h2⟩ ↦ ⟨_, ⟨a, ha, rfl⟩, h2, h1⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, h1, h2⟩ ↦ ⟨a, ha, h2, h1⟩⟩

theorem isInterval_iff_ordConnected_of_isGreatest_isLeast {L : Type*} [PartialOrder L]
    {C : Set L} (ha : ∃ a, IsLeast C a) (hb : ∃ b, IsGreatest C b) :
    IsInterval C ↔ C.OrdConnected := by
  refine ⟨IsInterval.ordConnected, fun hconv ↦ ?_⟩
  obtain ⟨a, haC, ha_le⟩ := ha; obtain ⟨b, hbC, hle_b⟩ := hb
  exact ⟨a, b, ha_le hbC, Set.Subset.antisymm (fun _ hx ↦ ⟨ha_le hx, hle_b hx⟩)
    (hconv.out haC hbC)⟩

theorem convex_sublattice_eq_Icc {L : Type*} [Lattice L] [Finite L] (S : Sublattice L)
    (hne : (S : Set L).Nonempty) (hconv : (S : Set L).OrdConnected) :
    ∃ a b : L, a ≤ b ∧ (S : Set L) = Set.Icc a b := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let T : Finset L := Finset.univ.filter (· ∈ S); obtain ⟨x₀, hx₀⟩ := hne
  have hT : T.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
  exact (isInterval_iff_ordConnected_of_isGreatest_isLeast
    ⟨T.inf' hT id, S.infClosed.finsetInf'_mem hT fun _ hx ↦ (Finset.mem_filter.mp hx).2,
      fun x hx ↦ Finset.inf'_le id (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)⟩
    ⟨T.sup' hT id, S.supClosed.finsetSup'_mem hT fun _ hx ↦ (Finset.mem_filter.mp hx).2,
      fun x hx ↦ Finset.le_sup' id (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)⟩).mpr hconv
theorem convex_sublattice_isInterval {L : Type*} [Lattice L] [Finite L] (S : Sublattice L)
    (hne : (S : Set L).Nonempty) (hconv : (S : Set L).OrdConnected) :
    IsInterval (S : Set L) := convex_sublattice_eq_Icc S hne hconv

end SublatticesAndIntervals

/-! ### 2. Inductive Sublattice Generation Sequences -/

section SublatticeSequences

variable {L : Type*} [Lattice L]

/-- Inductive sublattice generation by alternating union of sup- and inf-closures. -/
def sublatticeSeq (S : Set L) : ℕ → Set L
  | 0 => S
  | n + 1 => supClosure (sublatticeSeq S n) ∪ infClosure (sublatticeSeq S n)
@[simp] theorem sublatticeSeq_zero (S : Set L) : sublatticeSeq S 0 = S := by rfl
@[simp] theorem sublatticeSeq_succ (S : Set L) (n : ℕ) : sublatticeSeq S (n + 1) =
    supClosure (sublatticeSeq S n) ∪ infClosure (sublatticeSeq S n) := by rfl
theorem sublatticeSeq_mono (S : Set L) : Monotone (sublatticeSeq S) :=
  monotone_nat_of_le_succ fun _ ↦ subset_supClosure.trans Set.subset_union_left

/-- Inductive sublattice generation by `S_{n+1} = supClosure (infClosure S_n)`. -/
def altSublatticeSeq (S : Set L) : ℕ → Set L
  | 0 => S
  | n + 1 => supClosure (infClosure (altSublatticeSeq S n))
@[simp] theorem altSublatticeSeq_zero (S : Set L) : altSublatticeSeq S 0 = S := by rfl
@[simp] theorem altSublatticeSeq_succ (S : Set L) (n : ℕ) :
    altSublatticeSeq S (n + 1) = supClosure (infClosure (altSublatticeSeq S n)) := by rfl
theorem altSublatticeSeq_mono (S : Set L) : Monotone (altSublatticeSeq S) :=
  monotone_nat_of_le_succ fun _ ↦ subset_infClosure.trans subset_supClosure
theorem supClosed_altSublatticeSeq_succ (S : Set L) (n : ℕ) :
    SupClosed (altSublatticeSeq S (n + 1)) := supClosed_supClosure
theorem supClosed_altSublatticeSeq_of_one_le (S : Set L) {n : ℕ} (hn : 1 ≤ n) :
    SupClosed (altSublatticeSeq S n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact supClosed_altSublatticeSeq_succ S k

private theorem mem_iUnion_of_mono {L : Type*} {f : ℕ → Set L} (hf : Monotone f) {x y : L}
    (hx : x ∈ ⋃ n, f n) (hy : y ∈ ⋃ n, f n) : ∃ n : ℕ, x ∈ f n ∧ y ∈ f n := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx; obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
  exact ⟨max m k, hf (le_max_left m k) hm, hf (le_max_right m k) hk⟩

theorem iUnion_sublatticeSeq_eq_latticeClosure (S : Set L) :
    (⋃ n, sublatticeSeq S n) = latticeClosure S := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun n ↦ ?_)
    (latticeClosure_min (Set.subset_iUnion (sublatticeSeq S) 0) ⟨?_, ?_⟩)
  · induction n with
    | zero => exact subset_latticeClosure
    | succ _ ih =>
      exact Set.union_subset (supClosure_min ih isSublattice_latticeClosure.supClosed)
        (infClosure_min ih isSublattice_latticeClosure.infClosed)
  · rintro _ hx _ hy; obtain ⟨n, h1, h2⟩ := mem_iUnion_of_mono (sublatticeSeq_mono S) hx hy
    exact Set.mem_iUnion.mpr ⟨n + 1, Set.mem_union_left _ (sup_mem_supClosure h1 h2)⟩
  · rintro _ hx _ hy; obtain ⟨n, h1, h2⟩ := mem_iUnion_of_mono (sublatticeSeq_mono S) hx hy
    exact Set.mem_iUnion.mpr ⟨n + 1, Set.mem_union_right _ (inf_mem_infClosure h1 h2)⟩

theorem iUnion_altSublatticeSeq_eq_latticeClosure (S : Set L) :
    (⋃ n, altSublatticeSeq S n) = latticeClosure S := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun n ↦ ?_)
    (latticeClosure_min (Set.subset_iUnion (altSublatticeSeq S) 0) ⟨?_, ?_⟩)
  · induction n with
    | zero => exact subset_latticeClosure
    | succ _ ih =>
      exact supClosure_min (infClosure_min ih isSublattice_latticeClosure.infClosed)
        isSublattice_latticeClosure.supClosed
  · rintro _ hx _ hy; obtain ⟨n, h1, h2⟩ := mem_iUnion_of_mono (altSublatticeSeq_mono S) hx hy
    exact Set.mem_iUnion.mpr ⟨n + 1,
      sup_mem_supClosure (subset_infClosure h1) (subset_infClosure h2)⟩
  · rintro _ hx _ hy; obtain ⟨n, h1, h2⟩ := mem_iUnion_of_mono (altSublatticeSeq_mono S) hx hy
    exact Set.mem_iUnion.mpr ⟨n + 1, subset_supClosure (inf_mem_infClosure h1 h2)⟩
private theorem exists_eq_latticeClosure_of_monotone_iUnion {S : Set L} {f : ℕ → Set L}
    [Finite L] (hf_mono : Monotone f) (hf_union : (⋃ n, f n) = latticeClosure S) :
    ∃ n : ℕ, f n = latticeClosure S := by
  classical
  let T : Finset L := (Set.toFinite (latticeClosure S)).toFinset
  have hmem : ∀ a ∈ T, ∃ n : ℕ, a ∈ f n := fun a ha ↦
    Set.mem_iUnion.mp <| hf_union.symm ▸ (Set.Finite.mem_toFinset _).mp ha
  choose idx hidx using hmem
  refine ⟨T.sup (fun a ↦ if ha : a ∈ T then idx a ha else 0),
    Set.Subset.antisymm (hf_union ▸ Set.subset_iUnion f _) fun a ha ↦ ?_⟩
  have haT : a ∈ T := (Set.Finite.mem_toFinset _).mpr ha
  exact hf_mono (Finset.le_sup_dite_pos (· ∈ T) haT haT) (hidx a haT)
theorem exists_eq_latticeClosure_sublatticeSeq [Finite L] (S : Set L) :
    ∃ n : ℕ, sublatticeSeq S n = latticeClosure S :=
  exists_eq_latticeClosure_of_monotone_iUnion (sublatticeSeq_mono S)
    (iUnion_sublatticeSeq_eq_latticeClosure S)
theorem exists_eq_latticeClosure_altSublatticeSeq [Finite L] (S : Set L) :
    ∃ n : ℕ, altSublatticeSeq S n = latticeClosure S :=
  exists_eq_latticeClosure_of_monotone_iUnion (altSublatticeSeq_mono S)
    (iUnion_altSublatticeSeq_eq_latticeClosure S)
end SublatticeSequences

/-! ### 3. Upper and Lower Sublattice Approximations (`mOver` and `mUnder`) -/
section BoundsMOverMUnder
variable {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]

/-- Meet of all elements of `S` strictly above `c`. -/
noncomputable def mOver (S : Sublattice L) (c : L) : L :=
  let _ : Fintype L := Fintype.ofFinite L; let _ := Classical.decPred fun m : L ↦ m ∈ S ∧ c < m
  (Finset.univ.filter fun m : L ↦ m ∈ S ∧ c < m).inf id
theorem mOver_def (S : Sublattice L) (c : L) : mOver S c =
    let _ : Fintype L := Fintype.ofFinite L; let _ := Classical.decPred fun m : L ↦ m ∈ S ∧ c < m
    (Finset.univ.filter fun m : L ↦ m ∈ S ∧ c < m).inf id := by rfl

/-- Join of all elements of `S` strictly below `c`. -/
noncomputable def mUnder (S : Sublattice L) (c : L) : L :=
  let _ : Fintype L := Fintype.ofFinite L; let _ := Classical.decPred fun m : L ↦ m ∈ S ∧ m < c
  (Finset.univ.filter fun m : L ↦ m ∈ S ∧ m < c).sup id
theorem mUnder_def (S : Sublattice L) (c : L) : mUnder S c =
    let _ : Fintype L := Fintype.ofFinite L; let _ := Classical.decPred fun m : L ↦ m ∈ S ∧ m < c
    (Finset.univ.filter fun m : L ↦ m ∈ S ∧ m < c).sup id := by rfl

theorem mOver_le {S : Sublattice L} {c m : L} (hm : m ∈ S) (hcm : c < m) : mOver S c ≤ m := by
  let _ : Fintype L := Fintype.ofFinite L; let _ := Classical.decPred fun m : L ↦ m ∈ S ∧ c < m
  rw [mOver_def]
  exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm, hcm⟩)
theorem le_mOver_iff {S : Sublattice L} {c x : L} :
    x ≤ mOver S c ↔ ∀ m ∈ S, c < m → x ≤ m := by
  let _ : Fintype L := Fintype.ofFinite L; let _ := Classical.decPred fun m : L ↦ m ∈ S ∧ c < m
  rw [mOver_def, Finset.le_inf_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_imp, id_eq]
theorem mOver_mem_of_top_mem {S : Sublattice L} {c : L} (htop : (⊤ : L) ∈ S) : mOver S c ∈ S := by
  let _ : Fintype L := Fintype.ofFinite L; let _ := Classical.decPred fun m : L ↦ m ∈ S ∧ c < m
  rw [mOver_def]
  exact Finset.inf_mem (S : Set L) htop (fun _ hx _ hy ↦ S.inf_mem hx hy) _ id
    fun _ hm ↦ (Finset.mem_filter.mp hm).2.1
theorem lt_mOver_of_top_mem {S : Sublattice L} {c : L} (htop : (⊤ : L) ∈ S) (hc : c ∉ S) :
    c < mOver S c :=
  lt_of_le_of_ne (le_mOver_iff.mpr fun _ _ hcm ↦ hcm.le) fun heq ↦
    hc (heq ▸ mOver_mem_of_top_mem htop)
theorem le_mUnder {S : Sublattice L} {c m : L} (hm : m ∈ S) (hmc : m < c) : m ≤ mUnder S c := by
  let _ : Fintype L := Fintype.ofFinite L; let _ := Classical.decPred fun m : L ↦ m ∈ S ∧ m < c
  rw [mUnder_def]
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm, hmc⟩)
theorem mUnder_le_iff {S : Sublattice L} {c x : L} :
    mUnder S c ≤ x ↔ ∀ m ∈ S, m < c → m ≤ x := by
  let _ : Fintype L := Fintype.ofFinite L; let _ := Classical.decPred fun m : L ↦ m ∈ S ∧ m < c
  rw [mUnder_def, Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_imp, id_eq]
theorem mUnder_mem_of_bot_mem {S : Sublattice L} {c : L} (hbot : (⊥ : L) ∈ S) :
    mUnder S c ∈ S := by
  let _ : Fintype L := Fintype.ofFinite L; let _ := Classical.decPred fun m : L ↦ m ∈ S ∧ m < c
  rw [mUnder_def]
  exact Finset.sup_mem (S : Set L) hbot (fun _ hx _ hy ↦ S.sup_mem hx hy) _ id
    fun _ hm ↦ (Finset.mem_filter.mp hm).2.1
theorem mUnder_lt_of_bot_mem {S : Sublattice L} {c : L} (hbot : (⊥ : L) ∈ S) (hc : c ∉ S) :
    mUnder S c < c :=
  lt_of_le_of_ne (mUnder_le_iff.mpr fun _ _ hmc ↦ hmc.le) fun heq ↦
    hc (heq ▸ mUnder_mem_of_bot_mem hbot)
theorem mOver_dualSublattice (S : Sublattice L) (c : L) :
    mOver (dualSublattice S) (OrderDual.toDual c) = OrderDual.toDual (mUnder S c) :=
  le_antisymm (OrderDual.le_toDual.mpr <| mUnder_le_iff.mpr fun _ hm hmc ↦
    OrderDual.le_toDual.mp <| mOver_le ((mem_dualSublattice_iff S _).mpr hm) hmc)
    (le_mOver_iff.mpr fun m hm hcm ↦ OrderDual.toDual_le.mpr <|
      le_mUnder ((mem_dualSublattice_iff S m).mp hm) hcm)
theorem mUnder_dualSublattice (S : Sublattice L) (c : L) :
    mUnder (dualSublattice S) (OrderDual.toDual c) = OrderDual.toDual (mOver S c) :=
  le_antisymm (mUnder_le_iff.mpr fun m hm hmc ↦ OrderDual.le_toDual.mpr <|
    mOver_le ((mem_dualSublattice_iff S m).mp hm) hmc) (OrderDual.toDual_le.mpr <|
      le_mOver_iff.mpr fun _ hm hcm ↦ OrderDual.toDual_le.mp <|
        le_mUnder ((mem_dualSublattice_iff S _).mpr hm) hcm)
end BoundsMOverMUnder

/-! ### 4. Strict Canonical Joinands, Meetands, and Indecomposability -/
section CanonicalAndIndecomposable

/-- `j` is a strict canonical joinand of `x` with respect to `complSet S`. -/
def IsStrictCanonicalJoinand {L : Type*} [Lattice L] (S : Sublattice L) (j x : L) : Prop :=
  SupIrred j ∧ (∃ J : Finset L, Lattice.IsCanonicalJoin x J ∧ j ∈ J) ∧ Set.Icc j x ⊆ complSet S
theorem isStrictCanonicalJoinand_def {L : Type*} [Lattice L] (S : Sublattice L) (j x : L) :
    IsStrictCanonicalJoinand S j x = (SupIrred j ∧
      (∃ J : Finset L, Lattice.IsCanonicalJoin x J ∧ j ∈ J) ∧ Set.Icc j x ⊆ complSet S) := by rfl
@[simp] theorem isStrictCanonicalJoinand_iff {L : Type*} [Lattice L] (S : Sublattice L)
    (j x : L) : IsStrictCanonicalJoinand S j x ↔ (SupIrred j ∧
      (∃ J : Finset L, Lattice.IsCanonicalJoin x J ∧ j ∈ J) ∧ Set.Icc j x ⊆ complSet S) := by rfl
theorem IsStrictCanonicalJoinand.le {L : Type*} [Lattice L] {S : Sublattice L} {j x : L}
    (h : IsStrictCanonicalJoinand S j x) : j ≤ x := by
  obtain ⟨J, ⟨_, hsup, -, -⟩, hj⟩ := h.2.1; exact hsup ▸ Finset.le_sup' id hj
theorem IsStrictCanonicalJoinand.mem_complSet {L : Type*} [Lattice L] {S : Sublattice L} {j x : L}
    (h : IsStrictCanonicalJoinand S j x) : x ∈ complSet S := h.2.2 (Set.right_mem_Icc.mpr h.le)

/-- `k` is a strict canonical meetand of `x` with respect to `complSet S`. -/
def IsStrictCanonicalMeetand {L : Type*} [Lattice L] (S : Sublattice L) (k x : L) : Prop :=
  InfIrred k ∧ (∃ M : Finset L, Lattice.IsCanonicalMeet x M ∧ k ∈ M) ∧ Set.Icc x k ⊆ complSet S
theorem isStrictCanonicalMeetand_def {L : Type*} [Lattice L] (S : Sublattice L) (k x : L) :
    IsStrictCanonicalMeetand S k x = (InfIrred k ∧
      (∃ M : Finset L, Lattice.IsCanonicalMeet x M ∧ k ∈ M) ∧ Set.Icc x k ⊆ complSet S) := by rfl
@[simp] theorem isStrictCanonicalMeetand_iff {L : Type*} [Lattice L] (S : Sublattice L)
    (k x : L) : IsStrictCanonicalMeetand S k x ↔ (InfIrred k ∧
      (∃ M : Finset L, Lattice.IsCanonicalMeet x M ∧ k ∈ M) ∧ Set.Icc x k ⊆ complSet S) := by rfl
theorem IsStrictCanonicalMeetand.le {L : Type*} [Lattice L] {S : Sublattice L} {k x : L}
    (h : IsStrictCanonicalMeetand S k x) : x ≤ k := by
  obtain ⟨M, ⟨_, hinf, -, -⟩, hk⟩ := h.2.1; exact hinf ▸ Finset.inf'_le id hk
theorem IsStrictCanonicalMeetand.mem_complSet {L : Type*} [Lattice L] {S : Sublattice L} {k x : L}
    (h : IsStrictCanonicalMeetand S k x) : x ∈ complSet S := h.2.2 (Set.left_mem_Icc.mpr h.le)

private theorem toDual_inf'_eq_sup' {L α : Type*} [Lattice L] {A : Finset α} (hA : A.Nonempty)
    (f : α → L) :
    OrderDual.toDual (A.inf' hA f) = A.sup' hA (fun x ↦ OrderDual.toDual (f x)) := by
  induction hA using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s _ hs ih => rw [Finset.inf'_cons hs, Finset.sup'_cons hs]; exact congrArg (_ ⊔ ·) ih
theorem isCanonicalMeet_iff_isCanonicalJoin_toDual {L : Type*} [Lattice L] (x : L)
    (M : Finset L) : Lattice.IsCanonicalMeet x M ↔
      Lattice.IsCanonicalJoin (OrderDual.toDual x) (M.map OrderDual.toDual.toEmbedding) := by
  refine ⟨fun ⟨hMne, hMinf, hManti, hMref⟩ ↦ ⟨hMne.map, ?_, fun a ha b hb hne hle ↦ ?_,
      fun B hB hBsup a ha ↦ ?_⟩, fun ⟨hMne, hMsup, hManti, hMref⟩ ↦ ?_⟩
  · rw [Finset.sup'_map]; exact (toDual_inf'_eq_sup' hMne id).symm.trans (congrArg _ hMinf)
  · obtain ⟨_, hma, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨_, hmb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    exact hManti hmb hma (fun h ↦ hne (congrArg OrderDual.toDual h.symm)) hle
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp ha
    have hBinf : (B.map OrderDual.ofDual.toEmbedding).inf' hB.map id = x := by
      apply OrderDual.toDual.injective; rw [toDual_inf'_eq_sup', Finset.sup'_map]
      simpa using hBsup
    obtain ⟨b, hb, hbm⟩ := hMref _ hB.map hBinf m hm
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb; exact ⟨b', hb', hbm⟩
  · obtain ⟨_, ha⟩ := hMne; obtain ⟨m₀, hm₀, -⟩ := Finset.mem_map.mp ha
    have hMne' : M.Nonempty := ⟨m₀, hm₀⟩
    refine ⟨hMne', ?_, fun a ha b hb hne hle ↦ ?_, fun B hB hBinf a ha ↦ ?_⟩
    · apply OrderDual.toDual.injective; rw [toDual_inf'_eq_sup']
      exact (Finset.sup'_map id hMne'.map).symm.trans hMsup
    · exact hManti (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hb))
        (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ ha))
        (fun h ↦ hne (OrderDual.toDual.injective h.symm)) hle
    · have hBsup : (B.map OrderDual.toDual.toEmbedding).sup' hB.map id = OrderDual.toDual x := by
        rw [Finset.sup'_map]; exact (toDual_inf'_eq_sup' hB id).symm.trans (congrArg _ hBinf)
      obtain ⟨b, hb, hab⟩ := hMref _ hB.map hBsup _ (Finset.mem_map_of_mem _ ha)
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb; exact ⟨b', hb', hab⟩
theorem isStrictCanonicalMeetand_iff_toDual {L : Type*} [Lattice L] (S : Sublattice L)
    (k x : L) : IsStrictCanonicalMeetand S k x ↔
      IsStrictCanonicalJoinand (dualSublattice S) (OrderDual.toDual k) (OrderDual.toDual x) := by
  simp only [isStrictCanonicalMeetand_iff, isStrictCanonicalJoinand_iff, Set.subset_def,
    Set.mem_Icc, mem_complSet_iff, complSet_dualSublattice, Set.mem_preimage]
  refine and_congr
    ⟨fun h ↦ ⟨h.1, fun a b hab ↦ h.2 (congrArg OrderDual.ofDual hab)⟩,
     fun h ↦ ⟨h.1, fun a b hab ↦ h.2 (congrArg OrderDual.toDual hab)⟩⟩ (and_congr ?_ ?_)
  · refine ⟨fun ⟨M, hM, hk⟩ ↦ ⟨M.map OrderDual.toDual.toEmbedding,
      (isCanonicalMeet_iff_isCanonicalJoin_toDual x M).mp hM, Finset.mem_map_of_mem _ hk⟩,
      fun ⟨J, hJ, hk⟩ ↦ ⟨J.map OrderDual.ofDual.toEmbedding, ?_, Finset.mem_map_of_mem _ hk⟩⟩
    have hJeq : (J.map OrderDual.ofDual.toEmbedding).map OrderDual.toDual.toEmbedding = J := by
      ext; simp
    rwa [isCanonicalMeet_iff_isCanonicalJoin_toDual, hJeq]
  · exact ⟨fun h y hy ↦ h (OrderDual.ofDual y) hy.symm,
      fun h y hy ↦ h (OrderDual.toDual y) hy.symm⟩

/-- A bounded lattice `L` is indecomposable if only `⊥` and `⊤` compare with every element. -/
def IsIndecomposable (L : Type*) [Lattice L] [BoundedOrder L] : Prop :=
  ∀ x : L, (∀ y : L, x ≤ y ∨ y ≤ x) → x = ⊥ ∨ x = ⊤
theorem isIndecomposable_def (L : Type*) [Lattice L] [BoundedOrder L] :
    IsIndecomposable L = (∀ x : L, (∀ y : L, x ≤ y ∨ y ≤ x) → x = ⊥ ∨ x = ⊤) := by rfl
@[simp] theorem isIndecomposable_iff (L : Type*) [Lattice L] [BoundedOrder L] :
    IsIndecomposable L ↔ ∀ x : L, (∀ y : L, x ≤ y ∨ y ≤ x) → x = ⊥ ∨ x = ⊤ := by rfl
end CanonicalAndIndecomposable

/-! ### 5. Conjectural Hypotheses and Open Questions -/
section HypothesesAndQuestions

universe u

/-- Hypothesis 1: Complements of maximal sublattices of finite SD lattices are intervals. -/
def Hypothesis1 : Prop := ∀ {L : Type u} [Lattice L] [Finite L] [Lattice.IsSemidistributive L]
  (M : Sublattice L), IsMaximalSublattice M → IsInterval (complSet M)
theorem hypothesis1_def : Hypothesis1.{u} ↔ ∀ {L : Type u} [Lattice L] [Finite L]
    [Lattice.IsSemidistributive L] (M : Sublattice L),
      IsMaximalSublattice M → IsInterval (complSet M) := by rfl
alias hypothesis1_iff := hypothesis1_def
/-- Hypothesis 2 (`SD_∨`): Complements of maximal sublattices are unions of intervals with min. -/
def Hypothesis2SDJoin : Prop := ∀ {L : Type u} [Lattice L] [Finite L]
  [Lattice.IsJoinSemidistributive L] (M : Sublattice L),
    IsMaximalSublattice M → IsUnionIntervalsWithCommonMin (complSet M)
theorem hypothesis2SDJoin_def : Hypothesis2SDJoin.{u} ↔ ∀ {L : Type u} [Lattice L] [Finite L]
    [Lattice.IsJoinSemidistributive L] (M : Sublattice L),
      IsMaximalSublattice M → IsUnionIntervalsWithCommonMin (complSet M) := by rfl
alias hypothesis2SDJoin_iff := hypothesis2SDJoin_def
/-- Hypothesis 2 (convex geometries): `complSet M` is a union of intervals with common min. -/
def Hypothesis2CG : Prop := ∀ {X : Type u} [Finite X] (c : ClosureOperator (Set X)),
  c.IsConvexGeometry → ∀ (M : Sublattice c.Closeds),
    IsMaximalSublattice M → IsUnionIntervalsWithCommonMin (complSet M)
theorem hypothesis2CG_def : Hypothesis2CG.{u} ↔ ∀ {X : Type u} [Finite X]
    (c : ClosureOperator (Set X)), c.IsConvexGeometry → ∀ (M : Sublattice c.Closeds),
      IsMaximalSublattice M → IsUnionIntervalsWithCommonMin (complSet M) := by rfl
alias hypothesis2CG_iff := hypothesis2CG_def
/-- Hypothesis 3: Complements of maximal sublattices of finite lattices are order-convex. -/
def Hypothesis3 : Prop := ∀ {L : Type u} [Lattice L] [Finite L] (M : Sublattice L),
  IsMaximalSublattice M → (complSet M).OrdConnected
theorem hypothesis3_def : Hypothesis3.{u} ↔ ∀ {L : Type u} [Lattice L] [Finite L]
    (M : Sublattice L), IsMaximalSublattice M → (complSet M).OrdConnected := by rfl
alias hypothesis3_iff := hypothesis3_def
/-- Hypothesis 4: For every `(0,1)`-maximal sublattice `M` of a finite convex geometry, every
`x ∈ complSet M` covers `m ∈ M` with `[⊥, m] ⊆ M`. -/
def Hypothesis4 : Prop := ∀ {X : Type u} [Finite X] (c : ClosureOperator (Set X)),
  c.IsConvexGeometry → ∀ (M : Sublattice c.Closeds), IsMaximalSublattice M →
    IsZeroOneSublattice M → ∀ x ∈ complSet M,
      ∃ m ∈ M, m ⋖ x ∧ Set.Icc (⊥ : c.Closeds) m ⊆ (M : Set c.Closeds)
theorem hypothesis4_def : Hypothesis4.{u} ↔ ∀ {X : Type u} [Finite X]
    (c : ClosureOperator (Set X)), c.IsConvexGeometry → ∀ (M : Sublattice c.Closeds),
      IsMaximalSublattice M → IsZeroOneSublattice M → ∀ x ∈ complSet M,
        ∃ m ∈ M, m ⋖ x ∧ Set.Icc (⊥ : c.Closeds) m ⊆ (M : Set c.Closeds) := by rfl
alias hypothesis4_iff := hypothesis4_def
/-- Question 2: For maximal sublattices of finite CGs, `SupIrred` is least and `InfIrred` max. -/
def Question2 : Prop := ∀ {X : Type u} [Finite X] (c : ClosureOperator (Set X)),
  c.IsConvexGeometry → ∀ (M : Sublattice c.Closeds), IsMaximalSublattice M →
    (∀ j ∈ complSet M, SupIrred j → IsLeast (complSet M) j) ∧
    (∀ m ∈ complSet M, InfIrred m → Maximal (· ∈ complSet M) m)
theorem question2_def : Question2.{u} ↔ ∀ {X : Type u} [Finite X]
    (c : ClosureOperator (Set X)), c.IsConvexGeometry → ∀ (M : Sublattice c.Closeds),
      IsMaximalSublattice M → (∀ j ∈ complSet M, SupIrred j → IsLeast (complSet M) j) ∧
        (∀ m ∈ complSet M, InfIrred m → Maximal (· ∈ complSet M) m) := by rfl
alias question2_iff := question2_def
/-- Schmid's suborder question: whether `P` embeds as `complSet M` of a finite lattice. -/
def SchmidSuborderQuestion (P : Type u) [PartialOrder P] : Prop :=
  ∃ (L : Type u) (_ : Lattice L) (_ : Finite L) (M : Sublattice L),
    IsMaximalSublattice M ∧ Nonempty (P ≃o complSet M)
theorem schmidSuborderQuestion_def (P : Type u) [PartialOrder P] :
    SchmidSuborderQuestion P ↔ ∃ (L : Type u) (_ : Lattice L) (_ : Finite L)
      (M : Sublattice L), IsMaximalSublattice M ∧ Nonempty (P ≃o complSet M) := by rfl
alias schmidSuborderQuestion_iff := schmidSuborderQuestion_def

end HypothesesAndQuestions

end Papers.arxiv_2507_22682

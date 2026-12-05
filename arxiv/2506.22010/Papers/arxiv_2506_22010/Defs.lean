module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Fedor V. Fomin, Petr A.
   Golovach, Laure Morelle, "Fault-Tolerant Matroid Bases", arXiv:2506.22010,
   https://arxiv.org/abs/2506.22010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import PaperLib.Combinatorics.Matroid.Rank

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Combinatorics.Matroid.Loop
import Mathlib.Combinatorics.Matroid.Minor.Delete
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Fault-Tolerant Matroid Bases: Core Definitions

Core definitions and basic structural API for fault-tolerant matroid bases, weighted
fault-tolerant bases, rank-threshold fault-tolerant sets, and `h`-uniform sets, following
Matthias Bentert, Fedor V. Fomin, Petr A. Golovach, and Laure Morelle,
*Fault-Tolerant Matroid Bases* (`arXiv:2506.22010`, Sections 1--3).

## Main definitions

- `IsFaultTolerantSpanning`: a subset `B ⊆ M.E` satisfying `M.eRk (B \ F) = M.eRank` for every
  `F ⊆ B` of cardinality at most `k`.
- `IsFaultTolerantBasis`: a minimum-cardinality `k`-fault-tolerant spanning set of `M`.
- `HasFaultTolerantBasis`: existence of a `k`-fault-tolerant basis of `M`.
- `IsWeightedFaultTolerantBasis`: a minimum-weight `k`-fault-tolerant spanning `Finset` of `M`
  under a nonnegative weight function `w : α → ℕ`.
- `IsRankAtLeastFaultTolerant`: a subset `X ⊆ M.E` satisfying `r ≤ M.eRk (X \ F)` for every
  `F ⊆ X` of cardinality at most `k`.
- `IsMinWeightRankAtLeastFaultTolerant`: a minimum-weight `Finset` satisfying
  `IsRankAtLeastFaultTolerant M r k`.
- `IsUniformSet`: an `h`-uniform subset `X ⊆ M.E` (`1 ≤ h`, `M.eRk X = h`, and `M.eRk Y = h` for
  every `Y ⊆ X` of cardinality `h`).
-/

public section

open Set
open scoped Matroid

namespace Papers.arxiv_2506_22010

section CoreDefs

variable {α : Type*}

/-- A subset `B ⊆ M.E` is `k`-fault-tolerant spanning in `M` if removing any subset `F ⊆ B` of
cardinality at most `k` preserves the full rank of `M`: `M.eRk (B \ F) = M.eRank`. -/
def IsFaultTolerantSpanning (M : Matroid α) (k : ℕ) (B : Set α) : Prop :=
  B ⊆ M.E ∧ ∀ F ⊆ B, F.encard ≤ k → M.eRk (B \ F) = M.eRank

/-- Characterization of `IsFaultTolerantSpanning`. -/
theorem isFaultTolerantSpanning_iff {M : Matroid α} {k : ℕ} {B : Set α} :
    IsFaultTolerantSpanning M k B ↔
      B ⊆ M.E ∧ ∀ F ⊆ B, F.encard ≤ k → M.eRk (B \ F) = M.eRank :=
  Iff.rfl

/-- A subset `B ⊆ M.E` is a `k`-fault-tolerant basis of `M` if it is a minimum-cardinality
`k`-fault-tolerant spanning set of `M`. -/
def IsFaultTolerantBasis (M : Matroid α) (k : ℕ) (B : Set α) : Prop :=
  IsFaultTolerantSpanning M k B ∧ ∀ B', IsFaultTolerantSpanning M k B' → B.encard ≤ B'.encard

/-- Characterization of `IsFaultTolerantBasis`. -/
theorem isFaultTolerantBasis_iff {M : Matroid α} {k : ℕ} {B : Set α} :
    IsFaultTolerantBasis M k B ↔
      IsFaultTolerantSpanning M k B ∧ ∀ B', IsFaultTolerantSpanning M k B' → B.encard ≤ B'.encard :=
  Iff.rfl

/-- A matroid `M` has a `k`-fault-tolerant basis. -/
def HasFaultTolerantBasis (M : Matroid α) (k : ℕ) : Prop :=
  ∃ B, IsFaultTolerantBasis M k B

/-- Characterization of `HasFaultTolerantBasis`. -/
theorem hasFaultTolerantBasis_iff {M : Matroid α} {k : ℕ} :
    HasFaultTolerantBasis M k ↔ ∃ B, IsFaultTolerantBasis M k B :=
  Iff.rfl

/-- A finite subset `B` is a weighted `k`-fault-tolerant basis of `M` for `w : α → ℕ` if `B` is
`k`-fault-tolerant spanning and minimizes `∑ e ∈ B, w e` among all finite `k`-fault-tolerant
spanning sets of `M`. -/
def IsWeightedFaultTolerantBasis (M : Matroid α) (w : α → ℕ) (k : ℕ) (B : Finset α) : Prop :=
  IsFaultTolerantSpanning M k (B : Set α) ∧
    ∀ B' : Finset α, IsFaultTolerantSpanning M k (B' : Set α) → ∑ e ∈ B, w e ≤ ∑ e ∈ B', w e

/-- Characterization of `IsWeightedFaultTolerantBasis`. -/
theorem isWeightedFaultTolerantBasis_iff {M : Matroid α} {w : α → ℕ} {k : ℕ} {B : Finset α} :
    IsWeightedFaultTolerantBasis M w k B ↔
      IsFaultTolerantSpanning M k (B : Set α) ∧
        ∀ B' : Finset α, IsFaultTolerantSpanning M k (B' : Set α) →
          ∑ e ∈ B, w e ≤ ∑ e ∈ B', w e :=
  Iff.rfl

/-- A subset `X ⊆ M.E` is `(r, k)`-rank-fault-tolerant in `M` if removing any `F ⊆ X` of size at
most `k` leaves a set of rank at least `r`. -/
def IsRankAtLeastFaultTolerant (M : Matroid α) (r k : ℕ) (X : Set α) : Prop :=
  X ⊆ M.E ∧ ∀ F ⊆ X, F.encard ≤ k → (r : ℕ∞) ≤ M.eRk (X \ F)

/-- Characterization of `IsRankAtLeastFaultTolerant`. -/
theorem isRankAtLeastFaultTolerant_iff {M : Matroid α} {r k : ℕ} {X : Set α} :
    IsRankAtLeastFaultTolerant M r k X ↔
      X ⊆ M.E ∧ ∀ F ⊆ X, F.encard ≤ k → (r : ℕ∞) ≤ M.eRk (X \ F) :=
  Iff.rfl

/-- A finite subset `X` is a minimum-weight `(r, k)`-rank-fault-tolerant set of `M` for `w : α → ℕ`
if it satisfies `IsRankAtLeastFaultTolerant M r k X` and minimizes `∑ e ∈ X, w e`. -/
def IsMinWeightRankAtLeastFaultTolerant (M : Matroid α) (w : α → ℕ) (r k : ℕ)
    (X : Finset α) : Prop :=
  IsRankAtLeastFaultTolerant M r k (X : Set α) ∧
    ∀ X' : Finset α, IsRankAtLeastFaultTolerant M r k (X' : Set α) →
      ∑ e ∈ X, w e ≤ ∑ e ∈ X', w e

/-- Characterization of `IsMinWeightRankAtLeastFaultTolerant`. -/
theorem isMinWeightRankAtLeastFaultTolerant_iff {M : Matroid α} {w : α → ℕ} {r k : ℕ}
    {X : Finset α} :
    IsMinWeightRankAtLeastFaultTolerant M w r k X ↔
      IsRankAtLeastFaultTolerant M r k (X : Set α) ∧
        ∀ X' : Finset α, IsRankAtLeastFaultTolerant M r k (X' : Set α) →
          ∑ e ∈ X, w e ≤ ∑ e ∈ X', w e :=
  Iff.rfl

/-- For a positive integer `h`, a subset `X ⊆ M.E` is `h`-uniform in `M` if `M.eRk X = h` and
every `h`-element subset `Y ⊆ X` satisfies `M.eRk Y = h`. -/
def IsUniformSet (M : Matroid α) (h : ℕ) (X : Set α) : Prop :=
  0 < h ∧ X ⊆ M.E ∧ M.eRk X = h ∧ ∀ Y ⊆ X, Y.encard = h → M.eRk Y = h

/-- Characterization of `IsUniformSet`. -/
theorem isUniformSet_iff {M : Matroid α} {h : ℕ} {X : Set α} :
    IsUniformSet M h X ↔
      0 < h ∧ X ⊆ M.E ∧ M.eRk X = h ∧ ∀ Y ⊆ X, Y.encard = h → M.eRk Y = h :=
  Iff.rfl

end CoreDefs

section BasicAPI

variable {α : Type*} {M : Matroid α} {k r h : ℕ} {B B' X Y F : Set α}

/-- Any `k`-fault-tolerant spanning set is contained in the ground set `M.E`. -/
theorem IsFaultTolerantSpanning.subset_ground (hB : IsFaultTolerantSpanning M k B) :
    B ⊆ M.E :=
  hB.1

/-- Deleting at most `k` elements from a `k`-fault-tolerant spanning set preserves `eRank`. -/
theorem IsFaultTolerantSpanning.eRk_diff (hB : IsFaultTolerantSpanning M k B)
    (hFB : F ⊆ B) (hFk : F.encard ≤ k) : M.eRk (B \ F) = M.eRank :=
  hB.2 F hFB hFk

/-- Deleting any set `F` of size at most `k` (not necessarily contained in `B`) from a
`k`-fault-tolerant spanning set `B` preserves `eRank`. -/
theorem IsFaultTolerantSpanning.eRk_diff_any (hB : IsFaultTolerantSpanning M k B)
    (hFk : F.encard ≤ k) : M.eRk (B \ F) = M.eRank := by
  have hEq : B \ F = B \ (F ∩ B) := by ext x; simp
  rw [hEq]
  exact hB.2 (F ∩ B) inter_subset_right ((encard_le_encard inter_subset_left).trans hFk)

/-- Any `k`-fault-tolerant spanning set has full rank `M.eRk B = M.eRank`. -/
theorem IsFaultTolerantSpanning.eRk_eq (hB : IsFaultTolerantSpanning M k B) :
    M.eRk B = M.eRank := by
  simpa using hB.2 ∅ (empty_subset B) (by simp)

/-- In a rank-finite matroid, `k`-fault-tolerant spanning is equivalent to `M.rk (B \ F) = M.rank`
for every `F ⊆ B` of size at most `k`. -/
theorem isFaultTolerantSpanning_iff_rk [M.RankFinite] :
    IsFaultTolerantSpanning M k B ↔
      B ⊆ M.E ∧ ∀ F ⊆ B, F.encard ≤ k → M.rk (B \ F) = M.rank := by
  refine and_congr_right fun _ ↦ forall₂_congr fun F _ ↦ imp_congr_right fun _ ↦ ?_
  rw [← M.cast_rk_eq (M.isRkFinite_set (B \ F)), ← M.cast_rank_eq, Nat.cast_inj]

/-- In a rank-finite matroid, `k`-fault-tolerant spanning is equivalent to `M.closure (B \ F) = M.E`
for every `F ⊆ B` of size at most `k` (equivalently `M.Spanning (B \ F)`). -/
theorem isFaultTolerantSpanning_iff_closure [M.RankFinite] :
    IsFaultTolerantSpanning M k B ↔
      B ⊆ M.E ∧ ∀ F ⊆ B, F.encard ≤ k → M.closure (B \ F) = M.E := by
  refine and_congr_right fun hBE ↦ forall₂_congr fun F _ ↦ imp_congr_right fun _ ↦ ?_
  have hsub : B \ F ⊆ M.E := sdiff_subset.trans hBE
  constructor
  · intro hrk
    have hsp : M.Spanning (B \ F) := by
      rw [← M.corank_eq_zero_iff_spanning hsub, M.corank_def]
      have hnat : M.rk (B \ F) = M.rank := by
        rw [← Nat.cast_inj (R := ℕ∞), M.cast_rk_eq (M.isRkFinite_set _), M.cast_rank_eq]
        exact hrk
      omega
    exact hsp.closure_eq
  · intro hcl
    rw [← M.eRk_closure_eq, hcl, M.eRk_ground]

/-- A superset inside `M.E` of a `k`-fault-tolerant spanning set is `k`-fault-tolerant spanning. -/
theorem IsFaultTolerantSpanning.mono (hB : IsFaultTolerantSpanning M k B)
    (hBB' : B ⊆ B') (hB'E : B' ⊆ M.E) : IsFaultTolerantSpanning M k B' := by
  refine ⟨hB'E, fun F _ hFk ↦ le_antisymm (M.eRk_le_eRank _) ?_⟩
  rw [← hB.eRk_diff_any hFk]
  exact M.eRk_mono (sdiff_subset_sdiff_left hBB')

/-- Removing loops from a `k`-fault-tolerant spanning set preserves `k`-fault-tolerant spanning. -/
theorem IsFaultTolerantSpanning.diff_loops (hB : IsFaultTolerantSpanning M k B) :
    IsFaultTolerantSpanning M k (B \ M.loops) := by
  refine ⟨sdiff_subset.trans hB.1, fun F hF hFk ↦ ?_⟩
  have hEq : (B \ M.loops) \ F = (B \ F) \ M.loops := by ext x; simp; tauto
  rw [hEq, M.eRk_eq_eRk_sdiff_eRk_le_zero (B \ F) (by simp)]
  exact hB.2 F (hF.trans sdiff_subset) hFk

/-- Any `k`-fault-tolerant basis is `k`-fault-tolerant spanning. -/
theorem IsFaultTolerantBasis.spanning (hB : IsFaultTolerantBasis M k B) :
    IsFaultTolerantSpanning M k B :=
  hB.1

/-- Any `k`-fault-tolerant basis is contained in `M.E`. -/
theorem IsFaultTolerantBasis.subset_ground (hB : IsFaultTolerantBasis M k B) : B ⊆ M.E :=
  hB.1.1

/-- Any two `k`-fault-tolerant bases have the same cardinality. -/
theorem IsFaultTolerantBasis.encard_eq (hB : IsFaultTolerantBasis M k B)
    (hB' : IsFaultTolerantBasis M k B') : B.encard = B'.encard :=
  le_antisymm (hB.2 B' hB'.1) (hB'.2 B hB.1)

/-- In a finite matroid, a `k`-fault-tolerant basis contains no loops. -/
theorem IsFaultTolerantBasis.disjoint_loops [M.Finite] (hB : IsFaultTolerantBasis M k B) :
    Disjoint B M.loops := by
  rw [Set.disjoint_left]
  intro e heB heloop
  have hsp : IsFaultTolerantSpanning M k (B \ M.loops) := hB.1.diff_loops
  have hle : B.encard ≤ (B \ M.loops).encard := hB.2 _ hsp
  have hfin : (B \ M.loops).Finite := (M.ground_finite.subset hB.subset_ground).subset sdiff_subset
  have hss : B \ M.loops ⊂ B :=
    ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun hEq ↦ by
      have : e ∈ B \ M.loops := hEq.symm ▸ heB
      exact this.2 heloop⟩
  exact (hfin.encard_lt_encard hss).not_ge hle

/-- In a finite matroid, `k`-fault-tolerant bases of `M` coincide with `k`-fault-tolerant bases of
`M.removeLoops`. -/
theorem isFaultTolerantBasis_removeLoops_iff [M.Finite] :
    IsFaultTolerantBasis M.removeLoops k B ↔ IsFaultTolerantBasis M k B := by
  have hnl : {e | M.IsNonloop e} = M.E \ M.loops := by
    ext e
    simp only [mem_ofPred_eq, mem_sdiff]
    exact ⟨fun h ↦ ⟨h.mem_ground, h.not_isLoop⟩,
      fun ⟨heE, hnloop⟩ ↦ (M.isLoop_or_isNonloop e heE).resolve_left hnloop⟩
  have hsp_iff : ∀ S, IsFaultTolerantSpanning M.removeLoops k S ↔
      IsFaultTolerantSpanning M k S ∧ Disjoint S M.loops := by
    intro S
    have hE : M.removeLoops.E = M.E \ M.loops := M.removeLoops_ground_eq.trans hnl
    have hSub : S ⊆ M.E \ M.loops ↔ S ⊆ M.E ∧ Disjoint S M.loops := subset_sdiff
    have heRk : ∀ T, M.removeLoops.eRk T = M.eRk T := fun T ↦ by
      rw [Matroid.removeLoops, Matroid.restrict_eRk_eq', hnl]
      have hEq : T ∩ (M.E \ M.loops) = (T ∩ M.E) \ M.loops := by ext x; simp; tauto
      rw [hEq, M.eRk_eq_eRk_sdiff_eRk_le_zero _ (by simp), M.eRk_inter_ground]
    have heRank : M.removeLoops.eRank = M.eRank := by
      rw [Matroid.eRank_def, heRk, hE,
        M.eRk_eq_eRk_sdiff_eRk_le_zero _ (by simp), M.eRk_ground]
    simp only [IsFaultTolerantSpanning, hE, hSub, heRk, heRank]
    tauto
  constructor
  · rintro ⟨hB, hmin⟩
    have hB' := (hsp_iff B).mp hB
    refine ⟨hB'.1, fun B' hB'sp ↦ ?_⟩
    have hdiff : IsFaultTolerantSpanning M.removeLoops k (B' \ M.loops) :=
      (hsp_iff _).mpr ⟨hB'sp.diff_loops, disjoint_sdiff_left⟩
    exact (hmin _ hdiff).trans (encard_le_encard sdiff_subset)
  · rintro ⟨hB, hmin⟩
    have hdisj : Disjoint B M.loops := IsFaultTolerantBasis.disjoint_loops ⟨hB, hmin⟩
    exact ⟨(hsp_iff B).mpr ⟨hB, hdisj⟩, fun B' hB' ↦ hmin B' ((hsp_iff B').mp hB').1⟩

/-- A `0`-fault-tolerant basis of a finite-rank matroid is precisely a matroid basis. -/
theorem isFaultTolerantBasis_zero_iff_isBase [M.RankFinite] :
    IsFaultTolerantBasis M 0 B ↔ M.IsBase B := by
  have hsp : ∀ S, IsFaultTolerantSpanning M 0 S ↔ S ⊆ M.E ∧ M.eRk S = M.eRank := by
    intro S
    refine and_congr_right fun _ ↦ ⟨fun h ↦ by simpa using h ∅ (empty_subset S) (by simp),
      fun h F _ hF0 ↦ ?_⟩
    have hFe : F = ∅ := encard_eq_zero.mp (le_antisymm (by simpa using hF0) zero_le)
    simpa [hFe] using h
  constructor
  · rintro ⟨hB, hmin⟩
    obtain ⟨hBE, hBrk⟩ := (hsp B).mp hB
    obtain ⟨B₀, hB₀⟩ := M.exists_isBase
    have hB₀rk : M.eRk B₀ = M.eRank :=
      (Matroid.IsBase.indep hB₀).eRk_eq_encard.trans (Matroid.IsBase.encard_eq_eRank hB₀)
    have hB₀sp : IsFaultTolerantSpanning M 0 B₀ :=
      (hsp B₀).mpr ⟨Matroid.IsBase.subset_ground hB₀, hB₀rk⟩
    have hcard : B.encard ≤ M.eRank :=
      (hmin B₀ hB₀sp).trans_eq (Matroid.IsBase.encard_eq_eRank hB₀)
    have hBfin : B.Finite :=
      finite_of_encard_le_coe (hcard.trans_eq M.cast_rank_eq.symm)
    have hBind : M.Indep B := by
      rw [M.indep_iff_eRk_eq_encard]
      exact le_antisymm (M.eRk_le_encard B) (hBrk.symm ▸ hcard)
    exact hBind.isBase_of_eRk_ge hBfin hBrk.ge
  · intro hB
    have hBrk : M.eRk B = M.eRank :=
      (Matroid.IsBase.indep hB).eRk_eq_encard.trans (Matroid.IsBase.encard_eq_eRank hB)
    refine ⟨(hsp B).mpr ⟨Matroid.IsBase.subset_ground hB, hBrk⟩, fun B' hB' ↦ ?_⟩
    obtain ⟨_, hB'rk⟩ := (hsp B').mp hB'
    rw [Matroid.IsBase.encard_eq_eRank hB, ← hB'rk]
    exact M.eRk_le_encard B'

/-- In a rank-`0` matroid, `∅` is the unique `k`-fault-tolerant basis. -/
theorem isFaultTolerantBasis_empty_of_eRank_zero (h0 : M.eRank = 0) :
    IsFaultTolerantBasis M k ∅ := by
  refine ⟨⟨empty_subset _, fun F hF _ ↦ ?_⟩, fun _ _ ↦ by simp⟩
  rw [subset_empty_iff.mp hF, sdiff_empty, M.eRk_empty, h0]

/-- In a finite matroid, a `k`-fault-tolerant basis exists if and only if some `k`-fault-tolerant
spanning set exists. -/
theorem hasFaultTolerantBasis_iff_exists_spanning [M.Finite] :
    HasFaultTolerantBasis M k ↔ ∃ B, IsFaultTolerantSpanning M k B := by
  classical
  constructor
  · rintro ⟨B, hB⟩; exact ⟨B, hB.1⟩
  · rintro ⟨B₀, hB₀⟩
    let S : Set ℕ := {n | ∃ B, IsFaultTolerantSpanning M k B ∧ B.ncard = n}
    have hSne : S.Nonempty := ⟨B₀.ncard, B₀, hB₀, rfl⟩
    obtain ⟨B, hBsp, hBcard⟩ := Nat.find_spec hSne
    refine ⟨B, hBsp, fun B' hB'sp ↦ ?_⟩
    have hfinB : B.Finite := M.ground_finite.subset hBsp.1
    have hfinB' : B'.Finite := M.ground_finite.subset hB'sp.1
    rw [← hfinB.cast_ncard_eq, ← hfinB'.cast_ncard_eq, Nat.cast_le, hBcard]
    exact Nat.find_min' hSne ⟨B', hB'sp, rfl⟩

/-- In a finite matroid, `M` has a `k`-fault-tolerant basis if and only if the whole ground set
`M.E` is `k`-fault-tolerant spanning. -/
theorem hasFaultTolerantBasis_iff_ground [M.Finite] :
    HasFaultTolerantBasis M k ↔ IsFaultTolerantSpanning M k M.E := by
  rw [hasFaultTolerantBasis_iff_exists_spanning]
  exact ⟨fun ⟨B, hB⟩ ↦ hB.mono hB.1 Subset.rfl, fun h ↦ ⟨M.E, h⟩⟩

/-- In a finite matroid, `M` has a `k`-fault-tolerant basis if and only if deleting any `F ⊆ M.E`
of size at most `k` preserves `M.rank`. -/
theorem hasFaultTolerantBasis_iff_forall_delete_rank [M.Finite] :
    HasFaultTolerantBasis M k ↔ ∀ F ⊆ M.E, F.encard ≤ k → (M ＼ F).rank = M.rank := by
  rw [hasFaultTolerantBasis_iff_ground, isFaultTolerantSpanning_iff_rk]
  simp only [Subset.rfl, true_and]
  refine forall₂_congr fun F _ ↦ imp_congr_right fun _ ↦ ?_
  rw [← (M ＼ F).rk_ground, Matroid.delete_ground, Matroid.delete_rk_eq]
  have hEq : (M.E \ F) \ F = M.E \ F := by ext x; simp
  rw [hEq]

/-- Every subset of size `h` of an `h`-uniform set `X` is independent. -/
theorem IsUniformSet.indep_of_encard_eq (hX : IsUniformSet M h X) (hYX : Y ⊆ X)
    (hYcard : Y.encard = h) : M.Indep Y := by
  have hYfin : Y.Finite := finite_of_encard_eq_coe hYcard
  rw [M.indep_iff_eRk_eq_encard_of_finite hYfin, hYcard]
  exact hX.2.2.2 Y hYX hYcard

/-- Every subset of size at most `h` of an `h`-uniform set `X` (when `h ≤ X.encard`) is
independent. -/
theorem IsUniformSet.indep_of_encard_le (hX : IsUniformSet M h X) (hcard : (h : ℕ∞) ≤ X.encard)
    (hYX : Y ⊆ X) (hYle : Y.encard ≤ h) : M.Indep Y := by
  obtain ⟨Z, hYZ, hZX, hZcard⟩ := exists_superset_subset_encard_eq hYX hYle hcard
  exact (hX.indep_of_encard_eq hZX hZcard).subset hYZ

/-- Any subset `Y ⊆ X` of an `h`-uniform set `X` with `h ≤ Y.encard` is also `h`-uniform and has
the same closure as `X`. -/
theorem IsUniformSet.subset_isUniformSet (hX : IsUniformSet M h X) (hYX : Y ⊆ X)
    (hYge : (h : ℕ∞) ≤ Y.encard) : IsUniformSet M h Y := by
  obtain ⟨Z, hZY, hZcard⟩ := exists_subset_encard_eq hYge
  have hYrk : M.eRk Y = h := by
    refine le_antisymm ((M.eRk_mono hYX).trans_eq hX.2.2.1) ?_
    rw [← hX.2.2.2 Z (hZY.trans hYX) hZcard]
    exact M.eRk_mono hZY
  exact ⟨hX.1, hYX.trans hX.2.1, hYrk, fun W hWY hWcard ↦ hX.2.2.2 W (hWY.trans hYX) hWcard⟩

/-- Any subset `Y ⊆ X` of an `h`-uniform set `X` with `h ≤ Y.encard` satisfies
`M.closure Y = M.closure X`. -/
theorem IsUniformSet.closure_eq_of_subset (hX : IsUniformSet M h X) (hYX : Y ⊆ X)
    (hYge : (h : ℕ∞) ≤ Y.encard) : M.closure Y = M.closure X := by
  have hYu := hX.subset_isUniformSet hYX hYge
  have hYfin : M.IsRkFinite Y := by
    rw [← M.eRk_lt_top_iff, hYu.2.2.1]
    exact ENat.natCast_lt_top h
  exact hYfin.closure_eq_closure_of_subset_of_eRk_ge_eRk hYX (by rw [hYu.2.2.1, hX.2.2.1])

/-- In a rank-finite matroid, `IsUniformSet M h X` is equivalent to `0 < h`, `X ⊆ M.E`,
`M.rk X = h`, and `∀ Y ⊆ X, Y.ncard = h → Y.Finite → M.rk Y = h`. -/
theorem isUniformSet_iff_rk [M.Finite] :
    IsUniformSet M h X ↔
      0 < h ∧ X ⊆ M.E ∧ M.rk X = h ∧ ∀ Y ⊆ X, Y.ncard = h → M.rk Y = h := by
  refine and_congr_right fun _ ↦ and_congr_right fun hXE ↦ ?_
  have hXfin : X.Finite := M.ground_finite.subset hXE
  have hrkX : M.eRk X = h ↔ M.rk X = h := by
    rw [← M.cast_rk_eq (M.isRkFinite_set X), Nat.cast_inj]
  refine and_congr hrkX (forall₂_congr fun Y hYX ↦ ?_)
  have hYfin : Y.Finite := hXfin.subset hYX
  rw [← hYfin.cast_ncard_eq, Nat.cast_inj, ← M.cast_rk_eq (M.isRkFinite_set Y), Nat.cast_inj]

/-- A set `X ⊆ M.E` is `(M.rank, k)`-rank-fault-tolerant if and only if it is `k`-fault-tolerant
spanning (for rank-finite matroids). -/
theorem isRankAtLeastFaultTolerant_rank_iff [M.RankFinite] :
    IsRankAtLeastFaultTolerant M M.rank k X ↔ IsFaultTolerantSpanning M k X := by
  refine and_congr_right fun _ ↦ forall₂_congr fun F _ ↦ imp_congr_right fun _ ↦ ?_
  rw [M.cast_rank_eq]
  exact ⟨fun h ↦ le_antisymm (M.eRk_le_eRank _) h, fun h ↦ h.ge⟩

/-- In a rank-finite matroid, weighted `k`-fault-tolerant bases coincide with minimum-weight
`(M.rank, k)`-rank-fault-tolerant sets. -/
theorem isWeightedFaultTolerantBasis_iff_minWeightRank [M.RankFinite] {w : α → ℕ} {B : Finset α} :
    IsWeightedFaultTolerantBasis M w k B ↔
      IsMinWeightRankAtLeastFaultTolerant M w M.rank k B := by
  simp only [IsWeightedFaultTolerantBasis, IsMinWeightRankAtLeastFaultTolerant,
    isRankAtLeastFaultTolerant_rank_iff]

end BasicAPI

end Papers.arxiv_2506_22010

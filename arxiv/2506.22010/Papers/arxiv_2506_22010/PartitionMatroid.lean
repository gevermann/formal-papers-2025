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

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.Matroid.Greedy
public import PaperLib.Combinatorics.Matroid.BasisExchange
public import Papers.arxiv_2506_22010.ImportantSet
public import Papers.arxiv_2506_22010.Truncation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partition Matroids: Structural Characterization and Quadratic Algorithm

Formalization of Lemma 3 (`lem:partition`) and Proposition 2 (`thm:poly-part`) of
Matthias Bentert, Fedor V. Fomin, Petr A. Golovach, and Laure Morelle,
*Fault-Tolerant Matroid Bases* (`arXiv:2506.22010`).

## Main definitions

- `greedyForCapStep`, `greedyForCap`: linear-time greedy selection in the truncated partition
  matroid with uniform part capacity `s` and size limit `target`, tracked in `TimeM ℕ`.
- `partitionMinWeightAlg`: quadratic-time algorithm (`TimeM ℕ`) solving Proposition 2
  (`thm:poly-part`) on weighted unit-capacity partition matroids.
- `fiberPartition`: partition of a ground set into fibers of a block assignment `part : α → ι`.

## Main results

- `partitionMatroid_one_rk_eq`: rank of a subset in a unit-capacity partition matroid equals the
  number of blocks it intersects.
- `partitionMatroid_rankAtLeast_of_cap` (`lem:partition`, part (i)): sufficiency of
  `|X| = s(r - 1) + k + 1` with `|X ∩ P_i| ≤ s`.
- `partitionMatroid_minimal_rankAtLeast_exists_cap` (`lem:partition`, part (ii)): necessity for
  every inclusion-minimal `(r, k)`-rank-fault-tolerant set.
- `partitionMinWeightAlg_spec` and `partitionMinWeightAlg_time_le` (`thm:poly-part`):
  exact optimality and `O(n^2)` time bound on unit-capacity partition matroids.
-/

public section

open Set Function Cslib Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Matroid
open scoped Matroid

namespace Papers.arxiv_2506_22010

section PartitionStructure

variable {α ι : Type*}

/-- Helper: cardinality of a finite disjoint union indexed by a `Fintype`. -/
private theorem ncard_eq_sum_inter_partition [Fintype ι] {E : Set α} (hEfin : E.Finite)
    {P : ι → Set α} (hP : Pairwise (Disjoint on P)) (hcov : E ⊆ ⋃ i, P i) {X : Set α}
    (hXE : X ⊆ E) : X.ncard = ∑ i : ι, (X ∩ P i).ncard := by
  classical
  have hXfin : X.Finite := hEfin.subset hXE
  have hXeq : hXfin.toFinset =
      Finset.univ.biUnion (fun i : ι ↦ (hXfin.subset (inter_subset_left (t := P i))).toFinset) := by
    ext x
    simp only [hXfin.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Set.Finite.mem_toFinset, mem_inter_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (hXE hx))
    exact ⟨i, hx, hi⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι) : Set ι)
      (fun i : ι ↦ (hXfin.subset (inter_subset_left (t := P i))).toFinset) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    rw [Set.Finite.mem_toFinset] at hxi hxj
    exact (hP hij).le_bot ⟨hxi.2, hxj.2⟩
  conv_lhs => rw [← hXfin.coe_toFinset, Set.ncard_coe_finset, hXeq, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

/-- Helper: `ℕ∞`-cardinality of a finite indexed union is bounded by the sum of cardinalities. -/
private theorem encard_biUnion_le_sum_finset {S : Finset ι} (f : ι → Set α) :
    (⋃ i ∈ S, f i).encard ≤ ∑ i ∈ S, (f i).encard := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hEq : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x; simp
    rw [hEq]
    exact (Set.encard_union_le _ _).trans (add_le_add_right ih _)

/-- Rank formula for a unit-capacity partition matroid: for `Y ⊆ E`, `M.rk Y` equals the number
of blocks `P i` meeting `Y`. -/
theorem partitionMatroid_one_rk_eq [Finite ι] {E : Set α} {P : ι → Set α}
    (hP : Pairwise (Disjoint on P)) (hcov : E ⊆ ⋃ i, P i) {Y : Set α} (hYE : Y ⊆ E) :
    (Matroid.partitionMatroid E P (fun _ ↦ 1) hP).rk Y =
      {i : ι | (Y ∩ P i).Nonempty}.ncard := by
  classical
  cases nonempty_fintype ι
  let M := Matroid.partitionMatroid E P (fun _ ↦ 1) hP
  let S : Finset ι := Finset.univ.filter fun i : ι ↦ (Y ∩ P i).Nonempty
  have hS_ncard : {i : ι | (Y ∩ P i).Nonempty}.ncard = S.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [S]
  rw [hS_ncard]
  have hYrkfin : M.IsRkFinite Y := M.isRkFinite_set Y
  rw [← Nat.cast_inj (R := ℕ∞), M.cast_rk_eq hYrkfin]
  refine le_antisymm ?_ ?_
  · rw [Matroid.eRk_le_iff]
    intro I hIY hI
    rw [Matroid.partitionMatroid_indep_iff_of_subset hcov] at hI
    have hI_eq : I = ⋃ i ∈ S, I ∩ P i := by
      ext x
      simp only [mem_iUnion₂, exists_prop, mem_inter_iff, S, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx, _⟩ ↦ hx⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (hYE (hIY hx)))
      exact ⟨i, ⟨x, hIY hx, hi⟩, hx, hi⟩
    rw [hI_eq]
    calc (⋃ i ∈ S, I ∩ P i).encard
        ≤ ∑ i ∈ S, (I ∩ P i).encard := encard_biUnion_le_sum_finset (fun i ↦ I ∩ P i)
      _ ≤ ∑ _i ∈ S, (1 : ℕ∞) := Finset.sum_le_sum fun i _ ↦ by simpa using hI.2 i
      _ = (S.card : ℕ∞) := by simp
  · let f : S → α := fun i ↦ (Finset.mem_filter.mp i.2).2.some
    have hf_mem : ∀ i : S, f i ∈ Y ∩ P i.1 := fun i ↦ (Finset.mem_filter.mp i.2).2.some_mem
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hne' : i.1 ≠ j.1 := fun h ↦ hne (Subtype.ext h)
      exact (hP hne').le_bot ⟨(hf_mem i).2, hij ▸ (hf_mem j).2⟩
    let I : Set α := Set.range f
    have hIY : I ⊆ Y := by rintro _ ⟨i, rfl⟩; exact (hf_mem i).1
    have hIind : M.Indep I := by
      rw [Matroid.partitionMatroid_indep_iff_of_subset hcov]
      refine ⟨hIY.trans hYE, fun i ↦ ?_⟩
      rw [Nat.cast_one, Set.encard_le_one_iff]
      rintro a b ⟨⟨ia, rfl⟩, haP⟩ ⟨⟨ib, rfl⟩, hbP⟩
      have hia : ia.1 = i := by
        by_contra hne; exact (hP hne).le_bot ⟨(hf_mem ia).2, haP⟩
      have hib : ib.1 = i := by
        by_contra hne; exact (hP hne).le_bot ⟨(hf_mem ib).2, hbP⟩
      exact congrArg f (Subtype.ext (hia.trans hib.symm))
    have hIcard : I.encard = S.card := by
      rw [show I = Set.range f from rfl, hf_inj.encard_range, ENat.card_eq_coe_fintype_card,
        Fintype.card_coe]
    rw [← hIcard, ← hIind.eRk_eq_encard]
    exact M.eRk_mono hIY

/-- **Lemma 3 (`lem:partition`, part (i))**: On a unit-capacity partition matroid `M` over a
finite partition `(P_i)`, if `X ⊆ E` has size `s * (r - 1) + k + 1` (`r ≥ 1`) and
`|X ∩ P_i| ≤ s` for every `i`, then `M.eRk (X \ F) ≥ r` for every `F ⊆ X` of size at most `k`. -/
theorem partitionMatroid_rankAtLeast_of_cap [Finite ι] {E : Set α} (hEfin : E.Finite)
    {P : ι → Set α} (hP : Pairwise (Disjoint on P)) (hcov : E ⊆ ⋃ i, P i)
    {X : Set α} (hXE : X ⊆ E) {r k s : ℕ} (hr : 1 ≤ r)
    (hXcard : X.ncard = s * (r - 1) + k + 1) (hcap : ∀ i, (X ∩ P i).ncard ≤ s) :
    IsRankAtLeastFaultTolerant (Matroid.partitionMatroid E P (fun _ ↦ 1) hP) r k X := by
  classical
  cases nonempty_fintype ι
  let M := Matroid.partitionMatroid E P (fun _ ↦ 1) hP
  rw [isRankAtLeastFaultTolerant_iff]
  refine ⟨hXE, fun F hFX hFk ↦ ?_⟩
  have hXfin : X.Finite := hEfin.subset hXE
  have hFfin : F.Finite := hXfin.subset hFX
  have hFncard : F.ncard ≤ k := by
    rw [← Nat.cast_le (α := ℕ∞), hFfin.cast_ncard_eq]
    exact hFk
  have hdiff_sub : X \ F ⊆ E := sdiff_subset.trans hXE
  have hdiff_card : s * (r - 1) + 1 ≤ (X \ F).ncard := by
    have hadd : (X \ F).ncard + F.ncard = X.ncard := by
      have h1 : (X \ F).encard + F.encard = X.encard := Set.encard_sdiff_add_encard_of_subset hFX
      rw [← (hXfin.subset sdiff_subset).cast_ncard_eq, ← hFfin.cast_ncard_eq,
        ← hXfin.cast_ncard_eq, ← Nat.cast_add] at h1
      exact Nat.cast_injective h1
    omega
  let S : Finset ι := Finset.univ.filter fun i : ι ↦ ((X \ F) ∩ P i).Nonempty
  have hsum : (X \ F).ncard ≤ S.card * s := by
    rw [ncard_eq_sum_inter_partition hEfin hP hcov hdiff_sub]
    calc ∑ i : ι, ((X \ F) ∩ P i).ncard
        = ∑ i ∈ S, ((X \ F) ∩ P i).ncard := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
          have hemp : ¬ ((X \ F) ∩ P i).Nonempty := by
            simpa [S] using hiS
          rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.ncard_empty]
      _ ≤ ∑ _i ∈ S, s := Finset.sum_le_sum fun i _ ↦
          (Set.ncard_le_ncard (inter_subset_inter_left (P i) sdiff_subset)
            (hXfin.subset inter_subset_left)).trans (hcap i)
      _ = S.card * s := by simp
  have hr_le_S : r ≤ S.card := by
    by_contra hlt
    push Not at hlt
    have hle : S.card ≤ r - 1 := by omega
    have hmul : S.card * s ≤ (r - 1) * s := Nat.mul_le_mul_right s hle
    have : s * (r - 1) = (r - 1) * s := Nat.mul_comm s (r - 1)
    omega
  rw [← M.cast_rk_eq (M.isRkFinite_set _), Nat.cast_le,
    partitionMatroid_one_rk_eq hP hcov hdiff_sub]
  have hS_nc : {i : ι | ((X \ F) ∩ P i).Nonempty}.ncard = S.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext i; simp [S]
  rw [hS_nc]
  exact hr_le_S

/-- **Lemma 3 (`lem:partition`, part (ii))**: On a unit-capacity partition matroid `M` over a
finite partition `(P_i)`, if `X` is inclusion-minimal with `IsRankAtLeastFaultTolerant M r k X`
(`r ≥ 1`), then there exists `s ≥ 1` (achieved as `|X ∩ P_i|` for some `i`) such that
`|X| = s * (r - 1) + k + 1` and `|X ∩ P_i| ≤ s` for every `i`. -/
theorem partitionMatroid_minimal_rankAtLeast_exists_cap [Finite ι] {E : Set α} (hEfin : E.Finite)
    {P : ι → Set α} (hP : Pairwise (Disjoint on P)) (hcov : E ⊆ ⋃ i, P i)
    {X : Set α} {r k : ℕ} (hr : 1 ≤ r)
    (hX : IsRankAtLeastFaultTolerant (Matroid.partitionMatroid E P (fun _ ↦ 1) hP) r k X)
    (hmin : ∀ X', X' ⊂ X →
      ¬ IsRankAtLeastFaultTolerant (Matroid.partitionMatroid E P (fun _ ↦ 1) hP) r k X') :
    ∃ s : ℕ, 1 ≤ s ∧ X.ncard = s * (r - 1) + k + 1 ∧
      (∀ i, (X ∩ P i).ncard ≤ s) ∧ (∃ i, (X ∩ P i).ncard = s) := by
  classical
  cases nonempty_fintype ι
  let M := Matroid.partitionMatroid E P (fun _ ↦ 1) hP
  have hXE : X ⊆ E := (isRankAtLeastFaultTolerant_iff.mp hX).1
  have hXfin : X.Finite := hEfin.subset hXE
  have hXrk : ∀ F ⊆ X, F.encard ≤ k → (r : ℕ∞) ≤ M.eRk (X \ F) :=
    (isRankAtLeastFaultTolerant_iff.mp hX).2
  by_cases hr1 : r = 1
  · subst hr1
    -- For `r = 1`, `|X| ≥ k + 1`, and any `(k + 1)`-subset of `X` already satisfies the property.
    have hXge : k + 1 ≤ X.ncard := by
      by_contra hlt
      push Not at hlt
      have hFk : X.encard ≤ k := by rw [← hXfin.cast_ncard_eq]; exact Nat.cast_le.mpr (by omega)
      have h0 := hXrk X Subset.rfl hFk
      simp at h0
    have hXne : X.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨x₀, hx₀⟩ := hXne
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov (hXE hx₀))
    let s := Finset.univ.sup (fun i : ι ↦ (X ∩ P i).ncard)
    have hs_ge1 : 1 ≤ s := by
      have hpos : 1 ≤ (X ∩ P i₀).ncard :=
        Nat.succ_le_of_lt (Set.ncard_pos (hXfin.subset inter_subset_left) |>.mpr ⟨x₀, hx₀, hi₀⟩)
      exact hpos.trans (Finset.le_sup (f := fun i : ι ↦ (X ∩ P i).ncard) (Finset.mem_univ i₀))
    have hcap : ∀ i, (X ∩ P i).ncard ≤ s := fun i ↦
      Finset.le_sup (f := fun j : ι ↦ (X ∩ P j).ncard) (Finset.mem_univ i)
    obtain ⟨i_max, _, hi_max⟩ :=
      Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩ (fun i : ι ↦ (X ∩ P i).ncard)
    -- Any `(k + 1)`-subset `X' ⊆ X` satisfies part (i), forcing `X' = X` and `|X| = k + 1`.
    have hXcard_eq : X.ncard = k + 1 := by
      have hfc : k + 1 ≤ hXfin.toFinset.card := by
        rwa [← Set.ncard_coe_finset, hXfin.coe_toFinset]
      obtain ⟨F', hF'sub, hF'card⟩ := Finset.exists_subset_card_eq hfc
      have hsubX : (F' : Set α) ⊆ X := by
        rw [← hXfin.coe_toFinset]; exact Finset.coe_subset.mpr hF'sub
      have hF'nc : (F' : Set α).ncard = s * (1 - 1) + k + 1 := by
        simp [Set.ncard_coe_finset, hF'card]
      have hF'ft : IsRankAtLeastFaultTolerant M 1 k (F' : Set α) :=
        partitionMatroid_rankAtLeast_of_cap hEfin hP hcov (hsubX.trans hXE) le_rfl hF'nc
          (fun i ↦ (Set.ncard_le_ncard (inter_subset_inter_left (P i) hsubX)
            (hXfin.subset inter_subset_left)).trans (hcap i))
      have hEq : (F' : Set α) = X := by
        by_contra hne
        exact hmin (F' : Set α) (ssubset_iff_subset_ne.mpr ⟨hsubX, hne⟩) hF'ft
      rw [← hEq, Set.ncard_coe_finset, hF'card]
    exact ⟨s, hs_ge1, by simpa using hXcard_eq, hcap, ⟨i_max, hi_max.symm⟩⟩
  · -- Case `r ≥ 2`: sort blocks by nonincreasing size `c i = |X ∩ P i|`.
    have hr2 : 2 ≤ r := by omega
    let c : ι → ℕ := fun i ↦ (X ∩ P i).ncard
    let sorted : List ι := Finset.univ.toList.mergeSort (fun a b ↦ decide (c b ≤ c a))
    have hperm : sorted.Perm Finset.univ.toList := List.mergeSort_perm _ _
    have hnd : sorted.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
    have hlen : sorted.length = Fintype.card ι := by
      rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
    have hmem_sorted : ∀ i : ι, i ∈ sorted := fun i ↦
      hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ i))
    have hpw : sorted.Pairwise (fun a b ↦ c b ≤ c a) := by
      simpa using List.pairwise_mergeSort (le := fun a b ↦ decide (c b ≤ c a))
        (fun a b d h₁ h₂ ↦ decide_eq_true (le_trans (of_decide_eq_true h₂) (of_decide_eq_true h₁)))
        (fun a b ↦ by rcases le_total (c b) (c a) with h | h <;> simp [h])
        Finset.univ.toList
    -- Since `M.rk X ≥ r`, at least `r` blocks meet `X`.
    have hXrk0 : r ≤ (Finset.univ.filter fun i : ι ↦ (X ∩ P i).Nonempty).card := by
      have h0 := hXrk ∅ (empty_subset X) (by simp)
      rw [sdiff_empty, ← M.cast_rk_eq (M.isRkFinite_set X), Nat.cast_le,
        partitionMatroid_one_rk_eq hP hcov hXE] at h0
      have hnc : {i : ι | (X ∩ P i).Nonempty}.ncard =
          (Finset.univ.filter fun i : ι ↦ (X ∩ P i).Nonempty).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext i; simp
      rwa [hnc] at h0
    have hcard_ge_r : r ≤ sorted.length := by
      rw [hlen]
      exact hXrk0.trans (Finset.card_le_univ _)
    -- Split `sorted` into `topL = sorted.take (r - 1)` and `botL = sorted.drop (r - 1)`.
    let topL : List ι := sorted.take (r - 1)
    let botL : List ι := sorted.drop (r - 1)
    have htop_len : topL.length = r - 1 := List.length_take_of_le (by omega)
    have hsplit : topL ++ botL = sorted := List.take_append_drop (r - 1) sorted
    have hnd_split := List.nodup_append.mp (hsplit ▸ hnd)
    have htop_nd : topL.Nodup := hnd_split.1
    have htop_bot_disj : ∀ a ∈ topL, ∀ b ∈ botL, a ≠ b := hnd_split.2.2
    -- Index `r - 2` is the last element of `topL`; set `s := c sorted[r - 2]`.
    have hidx : r - 2 < sorted.length := by omega
    let i_piv : ι := sorted[r - 2]
    let s : ℕ := c i_piv
    have hi_piv_top : i_piv ∈ topL := by
      rw [List.mem_iff_getElem]
      exact ⟨r - 2, by omega, by simp [topL, i_piv]⟩
    have htop_ge_s : ∀ i ∈ topL, s ≤ c i := by
      intro i hi
      rw [List.mem_iff_getElem] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      have hj_le : j ≤ r - 2 := by omega
      have hget : topL[j] = sorted[j]'(by omega) := List.getElem_take
      rw [hget]
      rcases eq_or_lt_of_le hj_le with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hpw j (r - 2) (by omega) hidx hlt
    have hbot_le_s : ∀ i ∈ botL, c i ≤ s := by
      intro i hi
      rw [List.mem_iff_getElem] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      have hbot_len : botL.length = sorted.length - (r - 1) := List.length_drop
      have hj_lt : r - 1 + j < sorted.length := by omega
      have hget : botL[j] = sorted[r - 1 + j]'hj_lt := List.getElem_drop
      rw [hget]
      exact List.pairwise_iff_getElem.mp hpw (r - 2) (r - 1 + j) hidx hj_lt (by omega)
    -- Show `s ≥ 1`: otherwise every `i ∈ botL` has `c i = 0`, so at most `r - 1` blocks meet `X`.
    have hs_ge1 : 1 ≤ s := by
      by_contra hs0
      push Not at hs0
      have hs_eq : s = 0 := by omega
      have hsub_top : (Finset.univ.filter fun i : ι ↦ (X ∩ P i).Nonempty) ⊆ topL.toFinset := by
        intro i hi
        have hpos : 0 < c i :=
          (Set.ncard_pos (hXfin.subset inter_subset_left)).mpr (Finset.mem_filter.mp hi).2
        have hmem_app : i ∈ topL ++ botL := hsplit.symm ▸ hmem_sorted i
        rcases List.mem_append.mp hmem_app with htop | hbot
        · exact List.mem_toFinset.mpr htop
        · have := hbot_le_s i hbot
          omega
      have hcard_le : (Finset.univ.filter fun i : ι ↦ (X ∩ P i).Nonempty).card ≤ r - 1 := by
        calc (Finset.univ.filter fun i : ι ↦ (X ∩ P i).Nonempty).card
            ≤ topL.toFinset.card := Finset.card_le_card hsub_top
          _ ≤ topL.length := List.toFinset_card_le topL
          _ = r - 1 := htop_len
      omega
    -- Define `Y = ⋃ i ∈ topL, X ∩ P i` and `Z = ⋃ i ∈ botL, X ∩ P i`.
    let Y : Set α := ⋃ i ∈ topL, X ∩ P i
    let Z : Set α := ⋃ i ∈ botL, X ∩ P i
    have hYX : Y ⊆ X := by
      intro x hx; obtain ⟨_, _, hxX, _⟩ := mem_iUnion₂.mp hx; exact hxX
    have hZX : Z ⊆ X := by
      intro x hx; obtain ⟨_, _, hxX, _⟩ := mem_iUnion₂.mp hx; exact hxX
    have hX_eq_YZ : X = Y ∪ Z := by
      refine le_antisymm ?_ (union_subset hYX hZX)
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (hXE hx))
      rcases List.mem_append.mp (hsplit.symm ▸ hmem_sorted i) with htop | hbot
      · exact Or.inl (mem_iUnion₂.mpr ⟨i, htop, hx, hi⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨i, hbot, hx, hi⟩)
    have hYZ_disj : Disjoint Y Z := by
      rw [Set.disjoint_left]
      intro x hxY hxZ
      obtain ⟨i, hi, _, hxPi⟩ := mem_iUnion₂.mp hxY
      obtain ⟨j, hj, _, hxPj⟩ := mem_iUnion₂.mp hxZ
      exact (hP (htop_bot_disj i hi j hj)).le_bot ⟨hxPi, hxPj⟩
    have hXdiffZ : X \ Z = Y := by
      ext x
      simp only [hX_eq_YZ, mem_sdiff, mem_union]
      exact ⟨fun ⟨h, hnz⟩ ↦ h.resolve_right hnz,
        fun hxY ↦ ⟨Or.inl hxY, fun hxZ ↦ hYZ_disj.le_bot ⟨hxY, hxZ⟩⟩⟩
    -- Show `Z.ncard ≥ k + 1`: otherwise deleting `Z` leaves `Y`, which touches `≤ r - 1` blocks.
    have hZfin : Z.Finite := hXfin.subset hZX
    have hZge : k + 1 ≤ Z.ncard := by
      by_contra hlt
      push Not at hlt
      have hZk : Z.encard ≤ k := by
        rw [← hZfin.cast_ncard_eq]; exact Nat.cast_le.mpr (by omega)
      have hYr : r ≤ M.rk Y := by
        have h0 := hXrk Z hZX hZk
        rw [hXdiffZ, ← M.cast_rk_eq (M.isRkFinite_set Y), Nat.cast_le] at h0
        exact h0
      rw [partitionMatroid_one_rk_eq hP hcov (hYX.trans hXE)] at hYr
      have hncY : {i : ι | (Y ∩ P i).Nonempty}.ncard =
          (Finset.univ.filter fun i : ι ↦ (Y ∩ P i).Nonempty).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext i; simp
      rw [hncY] at hYr
      have hsub_top : (Finset.univ.filter fun i : ι ↦ (Y ∩ P i).Nonempty) ⊆ topL.toFinset := by
        intro i hi
        obtain ⟨x, hxY, hxPi⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨j, hj, _, hxPj⟩ := mem_iUnion₂.mp hxY
        have hij : j = i := by
          by_contra hne; exact (hP hne).le_bot ⟨hxPj, hxPi⟩
        exact List.mem_toFinset.mpr (hij ▸ hj)
      have hle : (Finset.univ.filter fun i : ι ↦ (Y ∩ P i).Nonempty).card ≤ r - 1 :=
        (Finset.card_le_card hsub_top).trans ((List.toFinset_card_le topL).trans htop_len.le)
      omega
    -- Choose `Z' ⊆ Z` of size `k + 1` and for each `i ∈ topL` choose `Y'_i ⊆ X ∩ P i` of size `s`.
    have hZfc : k + 1 ≤ hZfin.toFinset.card := by
      rwa [← Set.ncard_coe_finset, hZfin.coe_toFinset]
    obtain ⟨Z'f, hZ'fsub, hZ'fcard⟩ := Finset.exists_subset_card_eq hZfc
    let Z' : Set α := (Z'f : Set α)
    have hZ'subZ : Z' ⊆ Z := by
      rw [← hZfin.coe_toFinset]; exact Finset.coe_subset.mpr hZ'fsub
    have hY'_exists : ∀ i ∈ topL, ∃ F : Finset α, (F : Set α) ⊆ X ∩ P i ∧ F.card = s := by
      intro i hi
      have hfin_i : (X ∩ P i).Finite := hXfin.subset inter_subset_left
      have hge : s ≤ hfin_i.toFinset.card := by
        rw [← Set.ncard_coe_finset, hfin_i.coe_toFinset]
        exact htop_ge_s i hi
      obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hge
      exact ⟨F, (Finset.coe_subset.mpr hFsub).trans (by rw [hfin_i.coe_toFinset]), hFcard⟩
    choose Y'f hY'f_sub hY'f_card using hY'_exists
    let Y' : Set α := ⋃ i : {i // i ∈ topL}, (Y'f i.1 i.2 : Set α)
    let X' : Set α := Y' ∪ Z'
    have hY'subY : Y' ⊆ Y := by
      rintro x hx
      obtain ⟨⟨i, hi⟩, hxi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨i, hi, hY'f_sub i hi hxi⟩
    have hX'subX : X' ⊆ X := union_subset (hY'subY.trans hYX) (hZ'subZ.trans hZX)
    have hX'cap : ∀ i, (X' ∩ P i).ncard ≤ s := by
      intro i
      rcases List.mem_append.mp (hsplit.symm ▸ hmem_sorted i) with htop | hbot
      · have hinter : X' ∩ P i = (Y'f i htop : Set α) := by
          ext x
          simp only [X', Y', mem_inter_iff, mem_union, mem_iUnion]
          constructor
          · rintro ⟨(⟨⟨j, hj⟩, hxj⟩ | hxZ'), hxPi⟩
            · have hji : j = i := by
                by_contra hne; exact (hP hne).le_bot ⟨(hY'f_sub j hj hxj).2, hxPi⟩
              subst hji; exact hxj
            · obtain ⟨j, hj, _, hxPj⟩ := mem_iUnion₂.mp (hZ'subZ hxZ')
              exact absurd hxPi fun h ↦ (hP (htop_bot_disj i htop j hj)).le_bot ⟨h, hxPj⟩
          · intro hxi
            exact ⟨Or.inl ⟨⟨i, htop⟩, hxi⟩, (hY'f_sub i htop hxi).2⟩
        rw [hinter, Set.ncard_coe_finset, hY'f_card i htop]
      · exact (Set.ncard_le_ncard (inter_subset_inter_left (P i) hX'subX)
          (hXfin.subset inter_subset_left)).trans (hbot_le_s i hbot)
    have hY'fin : Y'.Finite := (hXfin.subset (hY'subY.trans hYX))
    have hY'Z'_disj : Disjoint Y' Z' := hYZ_disj.mono hY'subY hZ'subZ
    have hY'card : Y'.ncard = s * (r - 1) := by
      -- Express `Y'` as disjoint Finset biUnion over `topL.toFinset`.
      have hY'eq : hY'fin.toFinset =
          topL.toFinset.attach.biUnion (fun i ↦ Y'f i.1 (List.mem_toFinset.mp i.2)) := by
        ext x
        simp only [hY'fin.mem_toFinset, Y', mem_iUnion, Finset.mem_biUnion, Finset.mem_attach,
          true_and, Finset.mem_coe]
        exact ⟨fun ⟨⟨i, hi⟩, hxi⟩ ↦ ⟨⟨i, List.mem_toFinset.mpr hi⟩, hxi⟩,
          fun ⟨⟨i, hi⟩, hxi⟩ ↦ ⟨⟨i, List.mem_toFinset.mp hi⟩, hxi⟩⟩
      have hdisj_top : Set.PairwiseDisjoint (topL.toFinset.attach : Set {i // i ∈ topL.toFinset})
          (fun i ↦ Y'f i.1 (List.mem_toFinset.mp i.2)) := by
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro x hxa hxb
        have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
        exact (hP hne).le_bot
          ⟨(hY'f_sub a.1 (List.mem_toFinset.mp a.2) hxa).2,
           (hY'f_sub b.1 (List.mem_toFinset.mp b.2) hxb).2⟩
      rw [← hY'fin.coe_toFinset, Set.ncard_coe_finset, hY'eq, Finset.card_biUnion hdisj_top]
      calc ∑ i ∈ topL.toFinset.attach, (Y'f i.1 (List.mem_toFinset.mp i.2)).card
          = ∑ _i ∈ topL.toFinset.attach, s := Finset.sum_congr rfl fun i _ ↦ hY'f_card _ _
        _ = topL.toFinset.card * s := by simp
        _ = s * (r - 1) := by rw [List.toFinset_card_of_nodup htop_nd, htop_len, Nat.mul_comm]
    have hX'card : X'.ncard = s * (r - 1) + k + 1 := by
      have h1 : (Y' ∪ Z').ncard = Y'.ncard + Z'.ncard :=
        Set.ncard_union_eq hY'Z'_disj hY'fin (Finset.finite_toSet Z'f)
      rw [show X' = Y' ∪ Z' from rfl, h1, hY'card, Set.ncard_coe_finset, hZ'fcard]
      omega
    have hX'ft : IsRankAtLeastFaultTolerant M r k X' :=
      partitionMatroid_rankAtLeast_of_cap hEfin hP hcov (hX'subX.trans hXE) hr hX'card hX'cap
    have hEq : X' = X := by
      by_contra hne
      exact hmin X' (ssubset_iff_subset_ne.mpr ⟨hX'subX, hne⟩) hX'ft
    refine ⟨s, hs_ge1, hEq ▸ hX'card, fun i ↦ hEq ▸ hX'cap i, ⟨i_piv, rfl⟩⟩

end PartitionStructure

section PartitionAlgorithm

universe u
variable {α ι : Type u}

/-- One step of the linear-time greedy scan for uniform block capacity `s` and total size limit
`target`, maintaining `(selected, blockCount, totalWeight)` in `O(1)` time per element. -/
def greedyForCapStep [DecidableEq α] [DecidableEq ι] (part : α → ι) (w : α → ℕ)
    (s target : ℕ) (st : Finset α × (ι → ℕ) × ℕ) (e : α) :
    TimeM ℕ (Finset α × (ι → ℕ) × ℕ) := do
  ✓ (if e ∉ st.1 ∧ st.1.card < target ∧ st.2.1 (part e) < s then
       pure (insert e st.1,
         fun i ↦ if i = part e then st.2.1 i + 1 else st.2.1 i,
         st.2.2 + w e)
     else
       pure st)

/-- Linear-time greedy selection over a weight-sorted list `sorted` for uniform block capacity `s`
and target cardinality `target`. Returns `some (B, weight B)` if cardinality `target` is reached,
and `none` otherwise. -/
def greedyForCap [DecidableEq α] [DecidableEq ι] (part : α → ι) (w : α → ℕ)
    (s target : ℕ) (sorted : List α) : TimeM ℕ (Option (Finset α × ℕ)) := do
  let res ← sorted.foldlM (greedyForCapStep part w s target) (∅, fun _ ↦ 0, 0)
  pure (if res.1.card = target then some (res.1, res.2.2) else none)

/-- Choose the lighter of two optional weighted solutions in `O(1)` time. -/
def pickLighter (a b : Option (Finset α × ℕ)) : Option (Finset α × ℕ) :=
  match a, b with
  | none, x => x
  | x, none => x
  | some (B₁, w₁), some (B₂, w₂) => if w₁ ≤ w₂ then some (B₁, w₁) else some (B₂, w₂)

/-- **Proposition 2 (`thm:poly-part`) Algorithm**: Given a weighted unit-capacity partition matroid
represented by ground list `es`, block assignment `part : α → ι`, weights `w : α → ℕ`, target rank
`r`, and fault tolerance `k`, compute a minimum-weight `(r, k)`-rank-fault-tolerant subset (or
`none` if none exists).

**Cost model (`TimeM ℕ`)**: `es.length * es.length` ticks are charged for `List.mergeSort`
(`O(n log n) ≤ n^2`), and each element inspection in `greedyForCapStep` and each candidate update
in the outer loop `s = 1, ..., n` is charged `1` tick. -/
def partitionMinWeightAlg [DecidableEq α] [DecidableEq ι] (part : α → ι) (w : α → ℕ)
    (r k : ℕ) (es : List α) : TimeM ℕ (Option (Finset α)) := do
  if r = 0 then
    pure (some ∅)
  else
    TimeM.tick (es.length * es.length)
    let sorted := es.mergeSort (fun a b ↦ decide (w a ≤ w b))
    let best ← ((List.range es.length).map (· + 1)).foldlM (fun acc s ↦ do
      let cand ← greedyForCap part w s (s * (r - 1) + k + 1) sorted
      ✓ (pure (pickLighter acc cand))) none
    pure (best.map Prod.fst)

/-- Exact time cost of `greedyForCap`: `sorted.length` ticks. -/
private theorem greedyForCap_time [DecidableEq α] [DecidableEq ι] (part : α → ι) (w : α → ℕ)
    (s target : ℕ) (sorted : List α) :
    (greedyForCap part w s target sorted).time = sorted.length := by
  have hfold : ∀ (xs : List α) (init : Finset α × (ι → ℕ) × ℕ),
      (xs.foldlM (greedyForCapStep part w s target) init).time = xs.length := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons e xs ih =>
      intro init
      simp only [List.foldlM_cons, TimeM.time_bind, greedyForCapStep, TimeM.time_tick,
        List.length_cons, ih]
      split_ifs <;> simp [Nat.add_comm]
  simp [greedyForCap, hfold]

/-- **Proposition 2 (`thm:poly-part`, Quadratic Time Bound)**: `partitionMinWeightAlg` runs in time
at most `2 * es.length ^ 2 + es.length` (i.e. `O(n^2)`). -/
theorem partitionMinWeightAlg_time_le [DecidableEq α] [DecidableEq ι] (part : α → ι) (w : α → ℕ)
    (r k : ℕ) (es : List α) :
    (partitionMinWeightAlg part w r k es).time ≤ 2 * es.length ^ 2 + es.length := by
  unfold partitionMinWeightAlg
  split_ifs with hr0
  · simp
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, Nat.add_zero]
    let sorted := es.mergeSort (fun a b ↦ decide (w a ≤ w b))
    have hslen : sorted.length = es.length := List.length_mergeSort _
    have hfold : ∀ (ss : List ℕ) (acc : Option (Finset α × ℕ)),
        (ss.foldlM (fun acc s ↦ do
          let cand ← greedyForCap part w s (s * (r - 1) + k + 1) sorted
          ✓ (pure (pickLighter acc cand))) acc).time = ss.length * (es.length + 1) := by
      intro ss
      induction ss with
      | nil => intro acc; simp
      | cons s ss ih =>
        intro acc
        simp only [List.foldlM_cons, TimeM.time_bind, greedyForCap_time, hslen, TimeM.time_tick,
          TimeM.time_pure, Nat.add_zero, List.length_cons, Nat.succ_mul, ih]
        omega
    rw [hfold, List.length_map, List.length_range]
    ring_nf
    omega

/-- Block partition induced by a labeling `part : α → ι` on ground set `E`. -/
def fiberPartition (E : Set α) (part : α → ι) (i : ι) : Set α :=
  {e ∈ E | part e = i}

/-- Membership characterization for `fiberPartition`. -/
theorem mem_fiberPartition_iff {E : Set α} {part : α → ι} {i : ι} {e : α} :
    e ∈ fiberPartition E part i ↔ e ∈ E ∧ part e = i := by
  rfl

/-- The fibers of `part` on `E` are pairwise disjoint. -/
theorem fiberPartition_pairwise_disjoint (E : Set α) (part : α → ι) :
    Pairwise (Disjoint on fiberPartition E part) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro e hi hj
  exact hij (hi.2.symm.trans hj.2)

/-- The fibers of `part` cover `E`. -/
theorem fiberPartition_cover (E : Set α) (part : α → ι) :
    E ⊆ ⋃ i, fiberPartition E part i := fun e he ↦
  mem_iUnion.mpr ⟨part e, he, rfl⟩

/-- Bridge lemma: `greedyForCap` computes the exact same set as `greedySelect` on the truncated
`s`-capacity partition matroid `T = truncateMatroid (partitionMatroid E ...) target`,
together with its exact total weight. -/
private theorem greedyForCap_ret_eq_greedySelect [DecidableEq α] [DecidableEq ι]
    (E : Finset α) (part : α → ι) (w : α → ℕ) (s target : ℕ) (xs : List α)
    (hxsE : ∀ e ∈ xs, e ∈ E) :
    let indepT : Finset α → Bool := fun S ↦
      decide ((∀ e ∈ S, e ∈ E) ∧ S.card ≤ target ∧
        ∀ i ∈ S.image part, (S.filter fun x ↦ part x = i).card ≤ s)
    let res := (xs.foldlM (greedyForCapStep part w s target) (∅, fun _ ↦ 0, 0)).ret
    res.1 = greedySelect indepT xs ∧
      res.2.2 = ∑ e ∈ res.1, w e ∧
      (∀ i, res.2.1 i = (res.1.filter fun x ↦ part x = i).card) ∧
      (∀ e ∈ res.1, e ∈ E) ∧
      res.1.card ≤ target ∧
      (∀ i, (res.1.filter fun x ↦ part x = i).card ≤ s) := by
  intro indepT
  have hinv : ∀ (L : List α) (acc : Finset α) (cnt : ι → ℕ) (accW : ℕ),
      (∀ e ∈ L, e ∈ E) →
      (∀ e ∈ acc, e ∈ E) →
      acc.card ≤ target →
      (∀ i, cnt i = (acc.filter fun x ↦ part x = i).card) →
      (∀ i, cnt i ≤ s) →
      accW = ∑ e ∈ acc, w e →
      let res := (L.foldlM (greedyForCapStep part w s target) (acc, cnt, accW)).ret
      res.1 = L.foldl (greedyStep indepT) acc ∧
        res.2.2 = ∑ e ∈ res.1, w e ∧
        (∀ i, res.2.1 i = (res.1.filter fun x ↦ part x = i).card) ∧
        (∀ e ∈ res.1, e ∈ E) ∧
        res.1.card ≤ target ∧
        (∀ i, (res.1.filter fun x ↦ part x = i).card ≤ s) := by
    intro L
    induction L with
    | nil =>
      intro acc cnt accW _ haccE hcard hcnt hle hW
      exact ⟨rfl, hW, hcnt, haccE, hcard, fun i ↦ hcnt i ▸ hle i⟩
    | cons e rest ih =>
      intro acc cnt accW hLE haccE hcard hcnt hle hW
      have heE : e ∈ E := hLE e (by simp)
      have hrestE : ∀ x ∈ rest, x ∈ E := fun x hx ↦ hLE x (by simp [hx])
      simp only [List.foldlM_cons, TimeM.ret_bind, List.foldl_cons]
      dsimp only [greedyForCapStep]
      simp only [TimeM.ret_bind]
      by_cases heAcc : e ∈ acc
      · have hcond_false : ¬ (e ∉ acc ∧ acc.card < target ∧ cnt (part e) < s) := fun h ↦ h.1 heAcc
        have hins_eq : insert e acc = acc := Finset.insert_eq_of_mem heAcc
        have hind_step : greedyStep indepT acc e = acc := by
          simp only [greedyStep, hins_eq]
          split_ifs <;> rfl
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcond_false), TimeM.ret_pure, hind_step]
        exact ih acc cnt accW hrestE haccE hcard hcnt hle hW
      · have hfilt_ins : ∀ i, ((insert e acc).filter fun x ↦ part x = i).card =
            if i = part e then cnt i + 1 else cnt i := by
          intro i
          by_cases hpi : i = part e
          · subst hpi
            rw [Finset.filter_insert, ite_eq_left_of_eq_true _ _ (eq_true rfl),
              Finset.card_insert_of_notMem (fun h ↦ heAcc (Finset.mem_filter.mp h).1), hcnt _,
              ite_eq_left_of_eq_true _ _ (eq_true rfl)]
          · have hpi' : part e ≠ i := Ne.symm hpi
            rw [Finset.filter_insert, ite_eq_right_of_eq_false _ _ (eq_false hpi'),
              ite_eq_right_of_eq_false _ _ (eq_false hpi), hcnt i]
        have hstep_iff : indepT (insert e acc) = true ↔
            acc.card < target ∧ cnt (part e) < s := by
          simp only [indepT, decide_eq_true_eq]
          constructor
          · rintro ⟨_, hct, hcs⟩
            rw [Finset.card_insert_of_notMem heAcc] at hct
            have hpe_mem : part e ∈ (insert e acc).image part :=
              Finset.mem_image.mpr ⟨e, Finset.mem_insert_self e acc, rfl⟩
            have hpe := hcs (part e) hpe_mem
            rw [hfilt_ins (part e), ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hpe
            omega
          · rintro ⟨hct, hcs⟩
            refine ⟨fun x hx ↦ ?_, ?_, fun i _ ↦ ?_⟩
            · rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact heE
              · exact haccE x hx'
            · rw [Finset.card_insert_of_notMem heAcc]; omega
            · rw [hfilt_ins i]
              split_ifs with hpi
              · subst hpi; omega
              · exact hle i
        by_cases hcond : acc.card < target ∧ cnt (part e) < s
        · have hfull : e ∉ acc ∧ acc.card < target ∧ cnt (part e) < s := ⟨heAcc, hcond⟩
          have hind_t : indepT (insert e acc) = true := hstep_iff.mpr hcond
          have hgstep : greedyStep indepT acc e = insert e acc := by
            simp [greedyStep, hind_t]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hfull), TimeM.ret_pure, hgstep]
          refine ih (insert e acc) (fun i ↦ if i = part e then cnt i + 1 else cnt i) (accW + w e)
            hrestE
            (fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ heE) (haccE x))
            (by rw [Finset.card_insert_of_notMem heAcc]; omega)
            (fun i ↦ (hfilt_ins i).symm)
            (fun i ↦ by
              split_ifs with hpi
              · subst hpi; omega
              · exact hle i)
            (by rw [Finset.sum_insert heAcc, hW, Nat.add_comm])
        · have hfull : ¬ (e ∉ acc ∧ acc.card < target ∧ cnt (part e) < s) := fun h ↦ hcond h.2
          have hind_f : indepT (insert e acc) = false :=
            Bool.eq_false_iff.mpr fun ht ↦ hcond (hstep_iff.mp ht)
          have hgstep : greedyStep indepT acc e = acc := by
            simp [greedyStep, hind_f]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hfull), TimeM.ret_pure, hgstep]
          exact ih acc cnt accW hrestE haccE hcard hcnt hle hW
  exact hinv xs ∅ (fun _ ↦ 0) 0 hxsE (by simp) (Nat.zero_le _) (by simp) (fun _ ↦ Nat.zero_le _)
    (by simp)

/-- Helper: `pickLighter` over a list of candidates selects a minimum-weight `some` element. -/
private theorem foldlM_pickLighter_spec {β : Type*} (w : α → ℕ)
    (f : β → TimeM ℕ (Option (Finset α × ℕ)))
    (ss : List β) (acc : Option (Finset α × ℕ))
    (hacc : ∀ p, acc = some p → p.2 = ∑ e ∈ p.1, w e)
    (hf : ∀ s ∈ ss, ∀ p, (f s).ret = some p → p.2 = ∑ e ∈ p.1, w e) :
    let res := (ss.foldlM (fun a s ↦ do let c ← f s; ✓ (pure (pickLighter a c))) acc).ret
    (∀ p, res = some p →
      p.2 = ∑ e ∈ p.1, w e ∧
        (acc = some p ∨ ∃ s ∈ ss, (f s).ret = some p) ∧
        (∀ q, acc = some q → p.2 ≤ q.2) ∧
        (∀ s ∈ ss, ∀ q, (f s).ret = some q → p.2 ≤ q.2)) ∧
    (res = none → acc = none ∧ ∀ s ∈ ss, (f s).ret = none) := by
  induction ss generalizing acc with
  | nil =>
    refine ⟨fun p hp ↦ ?_, fun hnone ↦ ⟨hnone, fun _ h ↦ by simp at h⟩⟩
    simp only [List.foldlM_nil, TimeM.ret_pure] at hp
    refine ⟨hacc p hp, Or.inl hp, fun q hq ↦ by rw [hp] at hq; cases hq; exact le_rfl,
      fun _ h ↦ by simp at h⟩
  | cons s rest ih =>
    simp only [List.foldlM_cons, TimeM.ret_bind, TimeM.ret_pure]
    let acc' := pickLighter acc (f s).ret
    have hacc'_w : ∀ p, acc' = some p → p.2 = ∑ e ∈ p.1, w e := by
      intro p hp
      dsimp only [acc', pickLighter] at hp
      cases ha : acc with
      | none =>
        rw [ha] at hp; exact hf s (by simp) p hp
      | some a =>
        rw [ha] at hp
        cases hc : (f s).ret with
        | none => rw [hc] at hp; cases hp; exact hacc p ha
        | some c =>
          obtain ⟨B₁, w₁⟩ := a
          obtain ⟨B₂, w₂⟩ := c
          rw [hc] at hp
          dsimp only at hp
          split_ifs at hp <;> cases hp
          · exact hacc (B₁, w₁) ha
          · exact hf s (by simp) (B₂, w₂) hc
    have hacc'_mem : ∀ p, acc' = some p → acc = some p ∨ (f s).ret = some p := by
      intro p hp
      dsimp only [acc', pickLighter] at hp
      cases ha : acc with
      | none => rw [ha] at hp; exact Or.inr hp
      | some a =>
        rw [ha] at hp
        cases hc : (f s).ret with
        | none => rw [hc] at hp; cases hp; exact Or.inl rfl
        | some c =>
          obtain ⟨B₁, w₁⟩ := a
          obtain ⟨B₂, w₂⟩ := c
          rw [hc] at hp
          dsimp only at hp
          split_ifs at hp <;> cases hp
          · exact Or.inl rfl
          · exact Or.inr rfl
    have hacc'_le_a : ∀ p q, acc' = some p → acc = some q → p.2 ≤ q.2 := by
      intro p q hp hq
      dsimp only [acc', pickLighter] at hp
      rw [hq] at hp
      cases hc : (f s).ret with
      | none => rw [hc] at hp; cases hp; exact le_rfl
      | some c =>
        obtain ⟨B₁, w₁⟩ := q
        obtain ⟨B₂, w₂⟩ := c
        rw [hc] at hp
        dsimp only at hp
        split_ifs at hp with hle <;> cases hp
        · exact le_rfl
        · omega
    have hacc'_le_c : ∀ p q, acc' = some p → (f s).ret = some q → p.2 ≤ q.2 := by
      intro p q hp hq
      dsimp only [acc', pickLighter] at hp
      rw [hq] at hp
      cases ha : acc with
      | none => rw [ha] at hp; cases hp; exact le_rfl
      | some a =>
        obtain ⟨B₁, w₁⟩ := a
        obtain ⟨B₂, w₂⟩ := q
        rw [ha] at hp
        dsimp only at hp
        split_ifs at hp with hle <;> cases hp
        · exact hle
        · exact le_rfl
    have hacc'_none : acc' = none → acc = none ∧ (f s).ret = none := by
      intro hn
      dsimp only [acc', pickLighter] at hn
      cases ha : acc with
      | none =>
        rw [ha] at hn
        exact ⟨rfl, hn⟩
      | some a =>
        rw [ha] at hn
        cases hc : (f s).ret with
        | none => rw [hc] at hn; simp at hn
        | some c =>
          obtain ⟨B₁, w₁⟩ := a
          obtain ⟨B₂, w₂⟩ := c
          rw [hc] at hn
          dsimp only at hn
          split_ifs at hn
    obtain ⟨hsome, hnone⟩ := ih acc' hacc'_w (fun t ht ↦ hf t (by simp [ht]))
    refine ⟨fun p hp ↦ ?_, fun hn ↦ ?_⟩
    · obtain ⟨hpw, hpmem, hple_acc', hple_rest⟩ := hsome p hp
      refine ⟨hpw, ?_, ?_, ?_⟩
      · rcases hpmem with hp' | ⟨t, ht, hpt⟩
        · rcases hacc'_mem p hp' with ha | hc
          · exact Or.inl ha
          · exact Or.inr ⟨s, by simp, hc⟩
        · exact Or.inr ⟨t, by simp [ht], hpt⟩
      · intro q hq
        cases ha' : acc' with
        | none => exact absurd (hacc'_none ha').1 (by simp [hq])
        | some a' => exact (hple_acc' a' ha').trans (hacc'_le_a a' q ha' hq)
      · intro t ht q hq
        rcases List.mem_cons.mp ht with rfl | ht'
        · cases ha' : acc' with
          | none => exact absurd (hacc'_none ha').2 (by simp [hq])
          | some a' => exact (hple_acc' a' ha').trans (hacc'_le_c a' q ha' hq)
        · exact hple_rest t ht' q hq
    · obtain ⟨hn', hrest⟩ := hnone hn
      obtain ⟨ha, hc⟩ := hacc'_none hn'
      refine ⟨ha, fun t ht ↦ ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hc
      · exact hrest t ht'

/-- **Proposition 2 (`thm:poly-part`, Correctness & Optimality)**: Let `M` be the unit-capacity
partition matroid on ground list `es` (`es.Nodup`, `E = es.toFinset`) induced by `part : α → ι`
with `[Finite ι]`, weights `w : α → ℕ`, target rank `r`, and fault tolerance `k`. Then:
- if `(partitionMinWeightAlg part w r k es).ret = some B`, then `B` is a minimum-weight
  `(r, k)`-rank-fault-tolerant set of `M`;
- if `(partitionMinWeightAlg part w r k es).ret = none`, then no `(r, k)`-rank-fault-tolerant
  set of `M` exists. -/
theorem partitionMinWeightAlg_spec [DecidableEq α] [DecidableEq ι] [Finite ι]
    (part : α → ι) (w : α → ℕ) (r k : ℕ) (es : List α) :
    let E : Set α := (es.toFinset : Set α)
    let M := Matroid.partitionMatroid E (fiberPartition E part) (fun _ ↦ 1)
      (fiberPartition_pairwise_disjoint E part)
    match (partitionMinWeightAlg part w r k es).ret with
    | some B => IsMinWeightRankAtLeastFaultTolerant M w r k B
    | none => ∀ X : Set α, ¬ IsRankAtLeastFaultTolerant M r k X := by
  let E : Set α := (es.toFinset : Set α)
  let P := fiberPartition E part
  let hP := fiberPartition_pairwise_disjoint E part
  let hcov := fiberPartition_cover E part
  let M := Matroid.partitionMatroid E P (fun _ ↦ 1) hP
  have hEfin : E.Finite := Finset.finite_toSet es.toFinset
  unfold partitionMinWeightAlg
  split_ifs with hr0
  · subst hr0
    simp only [TimeM.ret_pure]
    rw [isMinWeightRankAtLeastFaultTolerant_iff, isRankAtLeastFaultTolerant_iff]
    exact ⟨⟨by simp, fun _ _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    let sorted := es.mergeSort (fun a b ↦ decide (w a ≤ w b))
    have hsorted_E : ∀ e ∈ sorted, e ∈ es.toFinset := fun e he ↦
      List.mem_toFinset.mpr ((List.mergeSort_perm _ _).mem_iff.mp he)
    have hE_eq_es : {x | x ∈ es} = E := by
      ext x; simp [E]
    -- Characterize `greedyForCap` for any `s ≥ 1` via `greedyMinBasis` on the truncated matroid.
    have hcand_spec : ∀ s : ℕ, 1 ≤ s →
        let target := s * (r - 1) + k + 1
        let N_s := Matroid.partitionMatroid E P (fun _ ↦ s) hP
        let T := truncateMatroid N_s target
        let res := (greedyForCap part w s target sorted).ret
        (∀ p, res = some p →
          p.2 = ∑ e ∈ p.1, w e ∧
          IsRankAtLeastFaultTolerant M r k (p.1 : Set α) ∧
          ∀ X : Finset α, (X : Set α) ⊆ E → X.card = target →
            (∀ i, ((X : Set α) ∩ P i).ncard ≤ s) → ∑ e ∈ p.1, w e ≤ ∑ e ∈ X, w e) ∧
        (res = none →
          ∀ X : Finset α, (X : Set α) ⊆ E → X.card = target →
            ¬ ∀ i, ((X : Set α) ∩ P i).ncard ≤ s) := by
      intro s _hs target N_s T
      let indepT : Finset α → Bool := fun S ↦
        decide ((∀ e ∈ S, e ∈ es.toFinset) ∧ S.card ≤ target ∧
          ∀ i ∈ S.image part, (S.filter fun x ↦ part x = i).card ≤ s)
      have hTE : T.E = E := by simp [T, N_s]
      have hindepT_iff : ∀ S : Finset α, indepT S = true ↔ T.Indep (S : Set α) := by
        intro S
        simp only [indepT, decide_eq_true_eq, T, N_s, truncateMatroid_indep_iff,
          Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
        rw [Matroid.partitionMatroid_indep_iff_of_subset hcov]
        constructor
        · rintro ⟨hSE, hScard, hSblk⟩
          refine ⟨⟨fun e he ↦ hSE e he, fun i ↦ ?_⟩, hScard⟩
          have hinter : ((S : Set α) ∩ P i) =
              ((S.filter fun x ↦ part x = i : Finset α) : Set α) := by
            ext x
            simp only [mem_inter_iff, Finset.mem_coe, P, fiberPartition, mem_ofPred_eq,
              Finset.mem_filter]
            exact ⟨fun ⟨hxS, _, hpx⟩ ↦ ⟨hxS, hpx⟩, fun ⟨hxS, hpx⟩ ↦ ⟨hxS, hSE x hxS, hpx⟩⟩
          rw [hinter, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
          by_cases hne : (S.filter fun x ↦ part x = i).Nonempty
          · obtain ⟨x, hx⟩ := hne
            have hi_mem : i ∈ S.image part :=
              Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
            exact hSblk i hi_mem
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
            exact Nat.zero_le s
        · rintro ⟨⟨hSE, hSblk⟩, hScard⟩
          refine ⟨fun e he ↦ hSE he, hScard, fun i _ ↦ ?_⟩
          have hinter : ((S : Set α) ∩ P i) =
              ((S.filter fun x ↦ part x = i : Finset α) : Set α) := by
            ext x
            simp only [mem_inter_iff, Finset.mem_coe, P, fiberPartition, mem_ofPred_eq,
              Finset.mem_filter]
            exact ⟨fun ⟨hxS, _, hpx⟩ ↦ ⟨hxS, hpx⟩, fun ⟨hxS, hpx⟩ ↦ ⟨hxS, hSE hxS, hpx⟩⟩
          have hle := hSblk i
          rw [hinter, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at hle
          exact hle
      have hbridge :=
        greedyForCap_ret_eq_greedySelect es.toFinset part w s target sorted hsorted_E
      obtain ⟨hB_eq, hB_w, _, hB_E, _, hB_cap⟩ := hbridge
      let raw := (sorted.foldlM (greedyForCapStep part w s target) (∅, fun _ ↦ 0, 0)).ret
      have hB_min : raw.1 = greedyMinBasis indepT w es := hB_eq
      have hB_basis : T.IsBasis' (raw.1 : Set α) E := by
        rw [hB_min, ← hE_eq_es]
        exact greedyMinBasis_isBasis' hindepT_iff w es
      have hB_base : T.IsBase (raw.1 : Set α) := by
        rw [← hTE] at hB_basis
        rwa [Matroid.isBasis'_iff_isBasis Subset.rfl, Matroid.isBasis_ground_iff] at hB_basis
      have hX_isBasis' : ∀ X : Finset α, (X : Set α) ⊆ E → X.card = target →
          (∀ i, ((X : Set α) ∩ P i).ncard ≤ s) → T.IsBasis' (X : Set α) {x | x ∈ es} := by
        intro X hXE hXcard hXcap
        have hXind : T.Indep (X : Set α) := by
          rw [← hindepT_iff]
          simp only [indepT, decide_eq_true_eq]
          refine ⟨fun e he ↦ hXE he, hXcard.le, fun i _ ↦ ?_⟩
          have hinter : ((X : Set α) ∩ P i) =
              ((X.filter fun x ↦ part x = i : Finset α) : Set α) := by
            ext x
            simp only [mem_inter_iff, Finset.mem_coe, P, fiberPartition, mem_ofPred_eq,
              Finset.mem_filter]
            exact ⟨fun ⟨hxX, _, hpx⟩ ↦ ⟨hxX, hpx⟩, fun ⟨hxX, hpx⟩ ↦ ⟨hxX, hXE hxX, hpx⟩⟩
          have hle := hXcap i
          rwa [hinter, Set.ncard_coe_finset] at hle
        have hT_rk : T.eRank = target := by
          refine le_antisymm ?_ ?_
          · rw [truncateMatroid_eRank_eq]; exact min_le_right _ _
          · calc (target : ℕ∞) = (X : Set α).encard := by
                  rw [Set.encard_coe_eq_coe_finsetCard, hXcard]
              _ = T.eRk (X : Set α) := hXind.eRk_eq_encard.symm
              _ ≤ T.eRank := T.eRk_le_eRank _
        have hXbase : T.IsBase (X : Set α) := by
          obtain ⟨B, hB, hXB⟩ := hXind.exists_isBase_superset
          have hBcard : B.encard = (target : ℕ∞) := by rw [hB.encard_eq_eRank, hT_rk]
          have hBX : (X : Set α) = B := by
            by_contra hne
            have hss : (X : Set α) ⊂ B := ssubset_iff_subset_ne.mpr ⟨hXB, hne⟩
            obtain ⟨b, hbB, hbX⟩ := Set.exists_of_ssubset hss
            have hins : insert b (X : Set α) ⊆ B := insert_subset hbB hXB
            have hle := Set.encard_le_encard hins
            rw [Set.encard_insert_of_notMem hbX, Set.encard_coe_eq_coe_finsetCard,
              hBcard, hXcard, ← Nat.cast_succ, Nat.cast_le] at hle
            omega
          exact hBX ▸ hB
        rw [hE_eq_es, ← hTE]
        exact (Matroid.isBasis_ground_iff.mpr hXbase).isBasis'
      dsimp only [greedyForCap]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      split_ifs with hcard_eq
      · refine ⟨fun p hp ↦ ?_, fun hn ↦ by simp at hn⟩
        cases hp
        refine ⟨hB_w, ?_, fun X hXE hXcard hXcap ↦ ?_⟩
        · refine partitionMatroid_rankAtLeast_of_cap hEfin hP hcov (fun e he ↦ hB_E e he)
            hr1 (by rw [Set.ncard_coe_finset, hcard_eq]) (fun i ↦ ?_)
          have hinter : ((raw.1 : Set α) ∩ P i) =
              ((raw.1.filter fun x ↦ part x = i : Finset α) : Set α) := by
            ext x
            simp only [mem_inter_iff, Finset.mem_coe, P, fiberPartition, mem_ofPred_eq,
              Finset.mem_filter]
            exact ⟨fun ⟨hx, _, hpx⟩ ↦ ⟨hx, hpx⟩, fun ⟨hx, hpx⟩ ↦ ⟨hx, hB_E x hx, hpx⟩⟩
          rw [hinter, Set.ncard_coe_finset]
          exact hB_cap i
        · rw [hB_min]
          exact greedyMinBasis_le_sum hindepT_iff w es (hX_isBasis' X hXE hXcard hXcap)
      · refine ⟨fun _ h ↦ by simp at h, fun _ X hXE hXcard hXcap ↦ ?_⟩
        have hXb : T.IsBasis' (X : Set α) {x | x ∈ es} := hX_isBasis' X hXE hXcard hXcap
        rw [hE_eq_es, ← hTE, Matroid.isBasis'_iff_isBasis Subset.rfl,
          Matroid.isBasis_ground_iff] at hXb
        have heq := hB_base.encard_eq_encard_of_isBase hXb
        rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] at heq
        exact hcard_eq (heq.trans hXcard)
    let ss := (List.range es.length).map (· + 1)
    have hss_pos : ∀ s ∈ ss, 1 ≤ s := fun s hs ↦ by
      simp only [ss, List.mem_map, List.mem_range] at hs
      obtain ⟨j, _, rfl⟩ := hs
      omega
    have hfold := foldlM_pickLighter_spec w
      (fun s ↦ greedyForCap part w s (s * (r - 1) + k + 1) sorted) ss none
      (fun _ h ↦ by simp at h)
      (fun s hs p hp ↦ (hcand_spec s (hss_pos s hs)).1 p hp |>.1)
    obtain ⟨hsome, hnone⟩ := hfold
    -- Shared helper: any `(r, k)`-rank-fault-tolerant `X` contains a minimal finite witness `X₀`
    -- whose `s` lies in `ss`.
    have hexists_s : ∀ X : Set α, IsRankAtLeastFaultTolerant M r k X →
        ∃ (X₀ : Finset α) (s : ℕ), s ∈ ss ∧ (X₀ : Set α) ⊆ X ∧ (X₀ : Set α) ⊆ E ∧
          X₀.card = s * (r - 1) + k + 1 ∧ ∀ i, ((X₀ : Set α) ∩ P i).ncard ≤ s := by
      classical
      intro X hX
      have hXfin : X.Finite := hEfin.subset (isRankAtLeastFaultTolerant_iff.mp hX).1
      -- Pick a minimum-cardinality `(r, k)`-rank-fault-tolerant subset `X₀ ⊆ X`.
      let Sset : Set ℕ := {m | ∃ Y : Finset α, (Y : Set α) ⊆ X ∧
        IsRankAtLeastFaultTolerant M r k (Y : Set α) ∧ Y.card = m}
      have hS_ne : Sset.Nonempty := ⟨hXfin.toFinset.card, hXfin.toFinset,
        by rw [hXfin.coe_toFinset], by rwa [hXfin.coe_toFinset], rfl⟩
      let m₀ := Nat.find hS_ne
      obtain ⟨X₀, hX₀X, hX₀ft, hX₀card⟩ := Nat.find_spec hS_ne
      have hX₀min : ∀ Y, Y ⊂ (X₀ : Set α) → ¬ IsRankAtLeastFaultTolerant M r k Y := by
        intro Y hYss hYft
        have hYfin : Y.Finite := (Finset.finite_toSet X₀).subset hYss.subset
        have hYlt : hYfin.toFinset.card < m₀ := by
          dsimp only [m₀]
          rw [← hX₀card, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset, hYfin.coe_toFinset]
          exact Set.ncard_lt_ncard hYss (Finset.finite_toSet X₀)
        exact Nat.find_min hS_ne hYlt ⟨hYfin.toFinset,
          (by rw [hYfin.coe_toFinset]; exact hYss.subset.trans hX₀X),
          (by rwa [hYfin.coe_toFinset]), rfl⟩
      obtain ⟨s, hs1, hsCard, hsCap, ⟨i₀, hi₀⟩⟩ :=
        partitionMatroid_minimal_rankAtLeast_exists_cap hEfin hP hcov hr1 hX₀ft hX₀min
      have hs_le : s ≤ es.length := by
        have h1 : (X₀ : Set α).ncard ≤ es.toFinset.card := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard (isRankAtLeastFaultTolerant_iff.mp hX₀ft).1 hEfin
        have h2 : s ≤ (X₀ : Set α).ncard := by
          rw [← hi₀]
          exact Set.ncard_le_ncard inter_subset_left (Finset.finite_toSet X₀)
        exact (h2.trans h1).trans (List.toFinset_card_le es)
      have hs_mem : s ∈ ss := by
        simp only [ss, List.mem_map, List.mem_range]
        exact ⟨s - 1, by omega, by omega⟩
      exact ⟨X₀, s, hs_mem, hX₀X, (isRankAtLeastFaultTolerant_iff.mp hX₀ft).1,
        by rwa [← Set.ncard_coe_finset], hsCap⟩
    cases hres : (ss.foldlM (fun a s ↦ do
        let c ← greedyForCap part w s (s * (r - 1) + k + 1) sorted
        ✓ (pure (pickLighter a c))) none).ret with
    | none =>
      simp only [Option.map_none]
      intro X hX
      obtain ⟨X₀, s, hs_mem, _, hX₀E, hX₀card, hX₀cap⟩ := hexists_s X hX
      have hs_none := (hnone hres).2 s hs_mem
      exact (hcand_spec s (hss_pos s hs_mem)).2 hs_none X₀ hX₀E hX₀card hX₀cap
    | some p =>
      simp only [Option.map_some]
      obtain ⟨hpw, hpmem, _, hple⟩ := hsome p hres
      obtain ⟨s₀, hs₀, hsp⟩ : ∃ s ∈ ss,
          (greedyForCap part w s (s * (r - 1) + k + 1) sorted).ret = some p := by
        rcases hpmem with h | h
        · simp at h
        · exact h
      have hp_ft : IsRankAtLeastFaultTolerant M r k (p.1 : Set α) :=
        ((hcand_spec s₀ (hss_pos s₀ hs₀)).1 p hsp).2.1
      rw [isMinWeightRankAtLeastFaultTolerant_iff]
      refine ⟨hp_ft, fun X hX ↦ ?_⟩
      obtain ⟨X₀, s, hs_mem, hX₀X, hX₀E, hX₀card, hX₀cap⟩ := hexists_s (X : Set α) hX
      have hX₀sub : X₀ ⊆ X := Finset.coe_subset.mp hX₀X
      cases hcs : (greedyForCap part w s (s * (r - 1) + k + 1) sorted).ret with
      | none =>
        exact absurd hX₀cap ((hcand_spec s (hss_pos s hs_mem)).2 hcs X₀ hX₀E hX₀card)
      | some q =>
        have hq_spec := (hcand_spec s (hss_pos s hs_mem)).1 q hcs
        have hp_le_q : p.2 ≤ q.2 := hple s hs_mem q hcs
        calc ∑ e ∈ p.1, w e = p.2 := hpw.symm
          _ ≤ q.2 := hp_le_q
          _ = ∑ e ∈ q.1, w e := hq_spec.1
          _ ≤ ∑ e ∈ X₀, w e := hq_spec.2.2 X₀ hX₀E hX₀card hX₀cap
          _ ≤ ∑ e ∈ X, w e := Finset.sum_le_sum_of_subset hX₀sub

/-- Congruence lemma: if two block labelings `part₁ : α → ι₁` and `part₂ : α → ι₂` induce the
same equivalence relation on `es`, then `partitionMinWeightAlg` returns the exact same result. -/
theorem partitionMinWeightAlg_ret_congr [DecidableEq α] {ι₁ ι₂ : Type u}
    [DecidableEq ι₁] [DecidableEq ι₂] {part₁ : α → ι₁} {part₂ : α → ι₂}
    (w : α → ℕ) (r k : ℕ) (es : List α)
    (hpart : ∀ x ∈ es, ∀ y ∈ es, part₁ x = part₁ y ↔ part₂ x = part₂ y) :
    (partitionMinWeightAlg part₁ w r k es).ret = (partitionMinWeightAlg part₂ w r k es).ret := by
  let sorted := es.mergeSort (fun a b ↦ decide (w a ≤ w b))
  have hsorted_E : ∀ e ∈ sorted, e ∈ es.toFinset := fun e he ↦
    List.mem_toFinset.mpr ((List.mergeSort_perm _ _).mem_iff.mp he)
  have hgreedy_eq : ∀ s target,
      (greedyForCap part₁ w s target sorted).ret = (greedyForCap part₂ w s target sorted).ret := by
    intro s target
    have h1 := greedyForCap_ret_eq_greedySelect es.toFinset part₁ w s target sorted hsorted_E
    have h2 := greedyForCap_ret_eq_greedySelect es.toFinset part₂ w s target sorted hsorted_E
    have hind_eq :
        (fun S : Finset α ↦
          decide ((∀ e ∈ S, e ∈ es.toFinset) ∧ S.card ≤ target ∧
            ∀ i ∈ S.image part₁, (S.filter fun x ↦ part₁ x = i).card ≤ s)) =
        (fun S : Finset α ↦
          decide ((∀ e ∈ S, e ∈ es.toFinset) ∧ S.card ≤ target ∧
            ∀ i ∈ S.image part₂, (S.filter fun x ↦ part₂ x = i).card ≤ s)) := by
      funext S
      apply decide_eq_decide.mpr
      refine and_congr_right fun hSE ↦ and_congr_right fun _ ↦ ?_
      have hfilt : ∀ x ∈ S, (S.filter fun y ↦ part₁ y = part₁ x) =
          (S.filter fun y ↦ part₂ y = part₂ x) := by
        intro x hx
        ext y
        simp only [Finset.mem_filter]
        refine and_congr_right fun hy ↦ ?_
        exact hpart y (List.mem_toFinset.mp (hSE y hy)) x (List.mem_toFinset.mp (hSE x hx))
      constructor
      · intro h i hi
        obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hi
        rw [← hfilt x hxS]
        exact h (part₁ x) (Finset.mem_image.mpr ⟨x, hxS, rfl⟩)
      · intro h i hi
        obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hi
        rw [hfilt x hxS]
        exact h (part₂ x) (Finset.mem_image.mpr ⟨x, hxS, rfl⟩)
    have hset_eq :
        (sorted.foldlM (greedyForCapStep part₁ w s target) (∅, fun _ ↦ 0, 0)).ret.1 =
        (sorted.foldlM (greedyForCapStep part₂ w s target) (∅, fun _ ↦ 0, 0)).ret.1 := by
      rw [h1.1, h2.1, hind_eq]
    have hw_eq :
        (sorted.foldlM (greedyForCapStep part₁ w s target) (∅, fun _ ↦ 0, 0)).ret.2.2 =
        (sorted.foldlM (greedyForCapStep part₂ w s target) (∅, fun _ ↦ 0, 0)).ret.2.2 := by
      rw [h1.2.1, h2.2.1, hset_eq]
    simp only [greedyForCap, TimeM.ret_bind, TimeM.ret_pure, hset_eq, hw_eq]
  unfold partitionMinWeightAlg
  split_ifs with hr0
  · rfl
  · simp only [TimeM.ret_bind, TimeM.ret_pure]
    congr 1
    have hfold_eq : ∀ (ss : List ℕ) (acc : Option (Finset α × ℕ)),
        (ss.foldlM (fun acc s ↦ do
          let cand ← greedyForCap part₁ w s (s * (r - 1) + k + 1) sorted
          ✓ (pure (pickLighter acc cand))) acc).ret =
        (ss.foldlM (fun acc s ↦ do
          let cand ← greedyForCap part₂ w s (s * (r - 1) + k + 1) sorted
          ✓ (pure (pickLighter acc cand))) acc).ret := by
      intro ss
      induction ss with
      | nil => intro _; rfl
      | cons s rest ih =>
        intro acc
        simp only [List.foldlM_cons, TimeM.ret_bind, TimeM.ret_pure,
          hgreedy_eq s (s * (r - 1) + k + 1)]
        exact ih _
    exact hfold_eq _ none

end PartitionAlgorithm

end Papers.arxiv_2506_22010

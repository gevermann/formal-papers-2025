module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Siyue Liu, Roshan Raj,
   László A. Végh, "Matroids are Equitable", arXiv:2507.12100, https://arxiv.org/abs/2507.12100.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Matroid.Minor.Restrict
public import Papers.arxiv_2507_12100.FairDivisionEF1

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith

/-!
# Matroid-Constrained Maximin Share (MMS) Allocations (`arXiv:2507.12100`, Sections 1.1 and 5)

This module formalizes the maximin share (MMS) fairness results for matroid-constrained discrete
fair division in *Matroids are Equitable* (`arXiv:2507.12100`) under standard Lean axioms:

1. **Binary MMS Value Characterization (`\label{cor:mms-val}`, `prelim-journal.tex:110-112`)**:
   `maximinShare_feasibleAllocations_eq_floor_of_binary` and
   `maximinShare_feasibleAllocations_profile_eq_floor_of_binary`, showing
   `μ_v^n(E) = ⌊v(E) / n⌋` whenever `M.E` partitions into `n = |ι|` disjoint bases and `v` is
   binary additive on `M.E`.
2. **MMS Monotonicity Under Matched-Bundle Reduction (`\label{lem:reduction}`,
   `main-journal.tex:325-339`)**:
   `restrict_isBase_iff_of_feasibleAllocation`, `feasibleAllocations_restrict_compl_nonempty`, and
   `maximinShare_restrict_ge_of_binary`, showing that removing `k < n` feasible bundles each worth
   at most `μ_{v_i}^n(E)` leaves an `(n - k)`-base-partitionable matroid restriction whose `(n - k)`
   maximin share is at least `μ_{v_i}^n(E)`.
3. **Existence of Feasible MMS Allocations for Bi-Valued Additive Valuations (`\label{thm:MMS}`,
   `prelim-journal.tex:114-116`, `main-journal.tex:341-350`)**:
   `exists_feasible_isMMS_of_isBinary` and `exists_feasible_isMMS_of_isBiValued`, establishing exact
   feasible MMS allocations for heterogeneous bi-valued additive valuations without requiring
   nonnegativity (simultaneously capturing the Remark at `main-journal.tex:348-350` for negative
   or mixed marginal values).
-/

public section

open Finset Function GameTheory Matroid Set
open scoped BigOperators Matroid

namespace Papers.arxiv_2507_12100

/-! ### 1. Binary MMS Characterization (`cor:mms-val`) -/

section BinaryMMSValue

variable {ι α : Type*} {M : Matroid α}

/-- **Corollary (`cor:mms-val`, `prelim-journal.tex:110-112`)**: if `M.E` can be partitioned into
`|ι|` disjoint bases of a finite-rank matroid `M` (`[Fintype ι] [Nonempty ι]`), then for any binary
additive valuation `v` on `M.E`, the matroid-constrained maximin share equals
`⌊v M.E / |ι|⌋`. -/
theorem maximinShare_feasibleAllocations_eq_floor_of_binary [Fintype ι] [Nonempty ι] [M.RankFinite]
    (hpart : (feasibleAllocations (ι := ι) M).Nonempty)
    {v : Set α → ℝ} (hbin : IsBinaryValuationOn M.E v) :
    maximinShare (feasibleAllocations (ι := ι) M) v =
      (⌊v M.E / (Fintype.card ι : ℝ)⌋ : ℝ) := by
  classical
  obtain ⟨A₀, hA₀⟩ := hpart
  have hA₀f : IsFeasibleAllocation M A₀ := mem_feasibleAllocations_iff.mp hA₀
  have hEfin : M.E.Finite := hA₀f.ground_finite
  have hn_pos : 0 < Fintype.card ι := Fintype.card_pos
  have hnR : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hn_pos
  let ones : Set α := {g ∈ M.E | v {g} = 1}
  have hones_sub : ones ⊆ M.E := fun _ hg ↦ hg.1
  have hvE : v M.E = (ones.ncard : ℝ) := by
    have h := binary_val_eq_ncard_inter hbin Subset.rfl hEfin
    change v M.E = ((M.E ∩ ones).ncard : ℝ) at h
    rwa [Set.inter_eq_self_of_subset_right hones_sub] at h
  refine le_antisymm ?_ ?_
  · refine (maximinShare_le_iff feasibleAllocations_finite ⟨A₀, hA₀⟩).mpr fun A hA ↦ ?_
    have hAf : IsFeasibleAllocation M A := mem_feasibleAllocations_iff.mp hA
    obtain ⟨j₀, hj₀⟩ := exists_eq_bundleMin A v
    have hvj₀ : v (A j₀) = ((A j₀ ∩ ones).ncard : ℝ) :=
      binary_val_eq_ncard_inter hbin (hAf.subset_ground j₀) (hAf.finite j₀)
    let m : ℤ := ((A j₀ ∩ ones).ncard : ℤ)
    have hbm_eq : bundleMin A v = (m : ℝ) := by rw [← hj₀, hvj₀]; simp [m]
    have hsum : v M.E = ∑ j : ι, v (A j) :=
      hbin.isAdditiveOn.sum_of_isAllocationOn hAf.isAllocationOn hEfin
    have hle_sum : (Fintype.card ι : ℝ) * bundleMin A v ≤ v M.E := by
      have h1 : ∑ _ : ι, bundleMin A v ≤ ∑ j : ι, v (A j) :=
        Finset.sum_le_sum fun j _ ↦ bundleMin_le A v j
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hsum] at h1
      exact h1
    have hm_mul : (m : ℝ) * (Fintype.card ι : ℝ) ≤ v M.E := by
      calc (m : ℝ) * (Fintype.card ι : ℝ)
          = (Fintype.card ι : ℝ) * bundleMin A v := by rw [hbm_eq, mul_comm]
        _ ≤ v M.E := hle_sum
    have hm_le_div : (m : ℝ) ≤ v M.E / (Fintype.card ι : ℝ) :=
      (le_div_iff₀ hnR).mpr hm_mul
    have hm_le_fl : m ≤ ⌊v M.E / (Fintype.card ι : ℝ)⌋ := Int.le_floor.mpr hm_le_div
    rw [hbm_eq]
    exact Int.cast_le.mpr hm_le_fl
  · obtain ⟨B, hB_part, -, hbounds⟩ :=
      exists_equitable_isBasePartition ⟨A₀, hA₀f.isBasePartition⟩ hones_sub
    have hBf : IsFeasibleAllocation M B := hB_part.isFeasibleAllocation
    have hBmem : B ∈ feasibleAllocations (ι := ι) M := mem_feasibleAllocations_iff.mpr hBf
    refine le_maximinShare_of_mem feasibleAllocations_finite hBmem fun j ↦ ?_
    have hvBj : v (B j) = ((B j ∩ ones).ncard : ℝ) :=
      binary_val_eq_ncard_inter hbin (hBf.subset_ground j) (hBf.finite j)
    have hfl_le : ⌊(ones.ncard : ℝ) / (Fintype.card ι : ℝ)⌋ ≤ ((B j ∩ ones).ncard : ℤ) :=
      (hbounds j).2.2.1
    rw [hvE, hvBj]
    exact_mod_cast hfl_le

/-- Profile-indexed form of Corollary `cor:mms-val` (`prelim-journal.tex:110-112`). -/
theorem maximinShare_feasibleAllocations_profile_eq_floor_of_binary
    [Fintype ι] [Nonempty ι] [M.RankFinite]
    (hpart : (feasibleAllocations (ι := ι) M).Nonempty)
    {v : ι → Set α → ℝ} (hbin : ∀ i, IsBinaryValuationOn M.E (v i)) (i : ι) :
    maximinShare (feasibleAllocations (ι := ι) M) (v i) =
      (⌊v i M.E / (Fintype.card ι : ℝ)⌋ : ℝ) :=
  maximinShare_feasibleAllocations_eq_floor_of_binary hpart (hbin i)

end BinaryMMSValue

/-! ### 2. Restriction Reduction Lemma (`lem:reduction`) -/

section ReductionLemma

variable {ι ι₁ ι₂ α : Type*} {M : Matroid α}

/-- Reindexing agents along an equivalence `e : ι₁ ≃ ι₂` preserves `feasibleAllocations`. -/
theorem mem_feasibleAllocations_comp_equiv_iff (e : ι₁ ≃ ι₂) {A : ι₂ → Set α} :
    A ∘ e ∈ feasibleAllocations (ι := ι₁) M ↔ A ∈ feasibleAllocations (ι := ι₂) M := by
  simp only [mem_feasibleAllocations_iff, isFeasibleAllocation_iff_isBasePartition,
    isBasePartition_iff]
  refine ⟨fun ⟨hb, hd, hu⟩ ↦ ⟨fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_, ?_⟩,
    fun ⟨hb, hd, hu⟩ ↦ ⟨fun i ↦ hb (e i), fun i₁ i₂ hne ↦ hd (e.injective.ne hne), ?_⟩⟩
  · simpa using hb (e.symm j)
  · have h := hd (e.symm.injective.ne hne)
    simpa [Function.onFun] using h
  · rw [← hu]; ext g; simp only [Set.mem_iUnion, Function.comp_apply]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩, fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩⟩
  · rw [← hu]; ext g; simp only [Set.mem_iUnion, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩

/-- Reindexing agents along `e : ι₁ ≃ ι₂` preserves `maximinShare` over `feasibleAllocations M`. -/
theorem maximinShare_feasibleAllocations_reindex [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂] [M.RankFinite]
    (e : ι₁ ≃ ι₂) (hpart : (feasibleAllocations (ι := ι₂) M).Nonempty) (v : Set α → ℝ) :
    maximinShare (feasibleAllocations (ι := ι₁) M) v =
      maximinShare (feasibleAllocations (ι := ι₂) M) v := by
  obtain ⟨A₀, hA₀⟩ := hpart
  have hpart₁ : (feasibleAllocations (ι := ι₁) M).Nonempty :=
    ⟨A₀ ∘ e, (mem_feasibleAllocations_comp_equiv_iff e).mpr hA₀⟩
  have hbm_comp : ∀ B : ι₂ → Set α, bundleMin (B ∘ e) v = bundleMin B v := fun B ↦
    le_antisymm (le_bundleMin_iff.mpr fun j ↦ by simpa using bundleMin_le (B ∘ e) v (e.symm j))
      (le_bundleMin_iff.mpr fun i ↦ bundleMin_le B v (e i))
  refine le_antisymm ?_ ?_
  · refine (maximinShare_le_iff feasibleAllocations_finite hpart₁).mpr fun B₁ hB₁ ↦ ?_
    let B₂ : ι₂ → Set α := B₁ ∘ e.symm
    have hB₂ : B₂ ∈ feasibleAllocations (ι := ι₂) M := by
      have h : B₂ ∘ e = B₁ := by ext i; simp [B₂]
      exact (mem_feasibleAllocations_comp_equiv_iff e).mp (h ▸ hB₁)
    have hbe : B₂ ∘ e = B₁ := by ext i; simp [B₂]
    rw [← hbe, hbm_comp]
    exact bundleMin_le_maximinShare feasibleAllocations_finite hB₂
  · refine (maximinShare_le_iff feasibleAllocations_finite ⟨A₀, hA₀⟩).mpr fun B₂ hB₂ ↦ ?_
    have hB₁ : B₂ ∘ e ∈ feasibleAllocations (ι := ι₁) M :=
      (mem_feasibleAllocations_comp_equiv_iff e).mpr hB₂
    rw [← hbm_comp B₂]
    exact bundleMin_le_maximinShare feasibleAllocations_finite hB₁

private lemma card_subtype_notMem [Fintype ι] [DecidableEq ι] (K : Finset ι) :
    Fintype.card {j : ι // j ∉ K} = Fintype.card ι - K.card := by
  rw [Fintype.card_subtype]
  have hsum := Finset.card_filter_add_card_filter_not (p := (· ∈ K)) (s := (Finset.univ : Finset ι))
  have hfilt : (Finset.univ.filter fun j : ι ↦ j ∈ K) = K := by ext j; simp
  rw [hfilt, Finset.card_univ] at hsum
  omega

/-- Whenever `K.card < Fintype.card ι`, the complement subtype `{j : ι // j ∉ K}` is nonempty. -/
theorem nonempty_subtype_notMem [Fintype ι] {K : Finset ι} (hk : K.card < Fintype.card ι) :
    Nonempty {j : ι // j ∉ K} := by
  classical
  have hc := card_subtype_notMem K
  exact Fintype.card_pos_iff.mp (by omega)

private lemma ground_sdiff_biUnion_eq {S : ι → Set α} (hS : S ∈ feasibleAllocations (ι := ι) M)
    (K : Finset ι) :
    M.E \ (⋃ j ∈ K, S j) = ⋃ j : {j : ι // j ∉ K}, S j.1 := by
  have hSf : IsFeasibleAllocation M S := mem_feasibleAllocations_iff.mp hS
  ext g
  simp only [Set.mem_sdiff, Set.mem_iUnion, Subtype.exists]
  constructor
  · rintro ⟨hgE, hnotK⟩
    push Not at hnotK
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hSf.iUnion_eq ▸ hgE)
    exact ⟨j, fun hjK ↦ hnotK j hjK hj, hj⟩
  · rintro ⟨j, hjnotK, hj⟩
    refine ⟨hSf.subset_ground j hj, ?_⟩
    rintro ⟨j', hj'K, hj'⟩
    have hne : j' ≠ j := fun heq ↦ hjnotK (heq ▸ hj'K)
    exact Set.disjoint_left.mp (hSf.disjoint hne) hj' hj

/-- When `S` is a feasible allocation of `M` and `K : Finset ι` has `K.card < Fintype.card ι`,
the bases of the restriction `M ↾ (M.E \ ⋃ j ∈ K, S j)` are precisely the bases of `M` contained
in `M.E \ ⋃ j ∈ K, S j`. -/
theorem restrict_isBase_iff_of_feasibleAllocation [Fintype ι] [M.RankFinite]
    {S : ι → Set α} (hS : S ∈ feasibleAllocations (ι := ι) M)
    {K : Finset ι} (hk : K.card < Fintype.card ι) {B : Set α} :
    (M ↾ (M.E \ ⋃ j ∈ K, S j)).IsBase B ↔ M.IsBase B ∧ B ⊆ M.E \ ⋃ j ∈ K, S j := by
  have hSf : IsFeasibleAllocation M S := mem_feasibleAllocations_iff.mp hS
  set E' : Set α := M.E \ ⋃ j ∈ K, S j
  have hbase_to_rest : ∀ X : Set α, M.IsBase X → X ⊆ E' → (M ↾ E').IsBase X := fun X hX hXE' ↦ by
    rw [isBase_iff_maximal_indep, maximal_subset_iff]
    refine ⟨restrict_indep_iff.mpr ⟨hX.indep, hXE'⟩, fun J hJ hXJ ↦ ?_⟩
    exact hX.eq_of_subset_indep (restrict_indep_iff.mp hJ).1 hXJ
  refine ⟨fun hB ↦ ?_, fun ⟨hB, hBE'⟩ ↦ hbase_to_rest B hB hBE'⟩
  have hBind : M.Indep B ∧ B ⊆ E' := restrict_indep_iff.mp hB.indep
  obtain ⟨⟨j₀, hj₀⟩⟩ := nonempty_subtype_notMem hk
  have hSj₀_sub : S j₀ ⊆ E' := by
    dsimp only [E']
    rw [ground_sdiff_biUnion_eq hS K]
    exact Set.subset_iUnion (fun j : {j : ι // j ∉ K} ↦ S j.1) ⟨j₀, hj₀⟩
  have hSj₀_rest : (M ↾ E').IsBase (S j₀) := hbase_to_rest (S j₀) (hSf.isBase j₀) hSj₀_sub
  have hncard_eq : B.ncard = M.rank := by
    rw [hB.ncard_eq_rank, ← hSj₀_rest.ncard_eq_rank, (hSf.isBase j₀).ncard_eq_rank]
  obtain ⟨B', hB', hBB'⟩ := hBind.1.exists_isBase_superset
  have hEq : B = B' :=
    Set.eq_of_subset_of_ncard_le hBB' (by rw [hB'.ncard_eq_rank, hncard_eq]) hB'.finite
  exact ⟨hEq ▸ hB', hBind.2⟩

/-- Removing `K` bundles (`K.card < Fintype.card ι`) from a feasible allocation `S` yields a
feasible allocation of `M ↾ (M.E \ ⋃ j ∈ K, S j)` on `{j : ι // j ∉ K}`. -/
theorem feasibleAllocations_restrict_compl_nonempty [Fintype ι] [M.RankFinite]
    {S : ι → Set α} (hS : S ∈ feasibleAllocations (ι := ι) M)
    {K : Finset ι} (hk : K.card < Fintype.card ι) :
    (feasibleAllocations (ι := {j : ι // j ∉ K}) (M ↾ (M.E \ ⋃ j ∈ K, S j))).Nonempty := by
  have hSf : IsFeasibleAllocation M S := mem_feasibleAllocations_iff.mp hS
  refine ⟨fun j ↦ S j.1, mem_feasibleAllocations_iff.mpr
    (isFeasibleAllocation_iff_isBasePartition.mpr (isBasePartition_iff.mpr
      ⟨fun j ↦ ?_, fun j₁ j₂ hne ↦ hSf.disjoint (Subtype.coe_ne_coe.mpr hne), ?_⟩))⟩
  · rw [restrict_isBase_iff_of_feasibleAllocation hS hk]
    refine ⟨hSf.isBase j.1, ?_⟩
    rw [ground_sdiff_biUnion_eq hS K]
    exact Set.subset_iUnion (fun x : {j : ι // j ∉ K} ↦ S x.1) j
  · rw [restrict_ground_eq, ground_sdiff_biUnion_eq hS K]

/-- **Lemma (`lem:reduction`, `main-journal.tex:325-339`)**: in a matroid-constrained fair division
instance on `M` with binary additive valuation `v`, if `S` is a feasible allocation and `K` is a
subset of `k < |ι|` bundle indices with `v (S j) ≤ maximinShare (feasibleAllocations M) v` for all
`j ∈ K`, then the maximin share of `v` among `{j : ι // j ∉ K}`-indexed feasible allocations of
`M ↾ (M.E \ ⋃ j ∈ K, S j)` is at least `maximinShare (feasibleAllocations M) v`. -/
theorem maximinShare_restrict_ge_of_binary [Fintype ι] [DecidableEq ι] [Nonempty ι] [M.RankFinite]
    {S : ι → Set α} (hS : S ∈ feasibleAllocations (ι := ι) M)
    {v : Set α → ℝ} (hbin : IsBinaryValuationOn M.E v)
    {K : Finset ι} [Nonempty {j : ι // j ∉ K}]
    (hK_le : ∀ j ∈ K, v (S j) ≤ maximinShare (feasibleAllocations (ι := ι) M) v) :
    maximinShare (feasibleAllocations (ι := ι) M) v ≤
      maximinShare (feasibleAllocations (ι := {j : ι // j ∉ K})
        (M ↾ (M.E \ ⋃ j ∈ K, S j))) v := by
  have hnk_card : Fintype.card {j : ι // j ∉ K} = Fintype.card ι - K.card := card_subtype_notMem K
  have hnk_pos : 0 < Fintype.card {j : ι // j ∉ K} := Fintype.card_pos
  have hk : K.card < Fintype.card ι := by omega
  have hSf : IsFeasibleAllocation M S := mem_feasibleAllocations_iff.mp hS
  set E' : Set α := M.E \ ⋃ j ∈ K, S j
  have hEfin : M.E.Finite := hSf.ground_finite
  have hbin' : IsBinaryValuationOn (M ↾ E').E v := isBinaryValuationOn_iff.mpr
    ⟨hbin.isAdditiveOn.mono Set.sdiff_subset,
      fun g hg ↦ (isBinaryValuationOn_iff.mp hbin).2 g hg.1⟩
  have hpart' := feasibleAllocations_restrict_compl_nonempty hS hk
  have hmms_orig := maximinShare_feasibleAllocations_eq_floor_of_binary ⟨S, hS⟩ hbin
  have hmms_rest := maximinShare_feasibleAllocations_eq_floor_of_binary hpart' hbin'
  rw [restrict_ground_eq] at hmms_rest
  let q : ℤ := ⌊v M.E / (Fintype.card ι : ℝ)⌋
  have hμ_eq : maximinShare (feasibleAllocations (ι := ι) M) v = (q : ℝ) := hmms_orig
  have hnR : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnkR : (0 : ℝ) < (Fintype.card {j : ι // j ∉ K} : ℝ) := Nat.cast_pos.mpr hnk_pos
  have hq_mul : (q : ℝ) * (Fintype.card ι : ℝ) ≤ v M.E := by
    have hfl : (q : ℝ) ≤ v M.E / (Fintype.card ι : ℝ) := Int.floor_le _
    exact (le_div_iff₀ hnR).mp hfl
  -- Decompose `v M.E = v E' + ∑ j ∈ K, v (S j)`.
  let UK : Set α := ⋃ j : K, S j.1
  have hUK_eq : (⋃ j ∈ K, S j) = UK := by ext g; simp [UK]
  have hUK_sub : UK ⊆ M.E := Set.iUnion_subset fun j ↦ hSf.subset_ground j.1
  have hUK_fin : UK.Finite := hEfin.subset hUK_sub
  have hE'_fin : E'.Finite := hEfin.subset Set.sdiff_subset
  have hv_union : v M.E = v E' + v UK := by
    have hdisj : Disjoint E' UK := by
      dsimp [E']; rw [hUK_eq]; exact Set.disjoint_sdiff_left
    have hun : E' ∪ UK = M.E := by
      dsimp [E']; rw [hUK_eq]; exact Set.sdiff_union_of_subset hUK_sub
    rw [← hun]
    exact hbin.isAdditiveOn.union Set.sdiff_subset hUK_sub hE'_fin hUK_fin hdisj
  have hv_UK : v UK = ∑ j ∈ K, v (S j) := by
    rw [hbin.isAdditiveOn.sum_partition (fun j : K ↦ hSf.subset_ground j.1)
      (fun j : K ↦ hSf.finite j.1) (fun j₁ j₂ hne ↦ hSf.disjoint (Subtype.coe_ne_coe.mpr hne))]
    exact Finset.sum_coe_sort K (fun j ↦ v (S j))
  have hsum_K_le : ∑ j ∈ K, v (S j) ≤ (K.card : ℝ) * (q : ℝ) := by
    have h1 : ∑ j ∈ K, v (S j) ≤ ∑ _ ∈ K, (q : ℝ) :=
      Finset.sum_le_sum fun j hj ↦ hμ_eq ▸ hK_le j hj
    rwa [Finset.sum_const, nsmul_eq_mul] at h1
  have hvE'_ge : (q : ℝ) * (Fintype.card {j : ι // j ∉ K} : ℝ) ≤ v E' := by
    have hcast : (Fintype.card {j : ι // j ∉ K} : ℝ) = (Fintype.card ι : ℝ) - (K.card : ℝ) := by
      rw [hnk_card, Nat.cast_sub hk.le]
    rw [hcast]
    linarith [hq_mul, hv_union, hv_UK, hsum_K_le]
  have hq_le_fl : q ≤ ⌊v E' / (Fintype.card {j : ι // j ∉ K} : ℝ)⌋ :=
    Int.le_floor.mpr ((le_div_iff₀ hnkR).mpr hvE'_ge)
  rw [hμ_eq, hmms_rest]
  exact Int.cast_le.mpr hq_le_fl

end ReductionLemma

/-! ### 3. Feasible MMS Existence for Binary and Bi-Valued Valuations (`thm:MMS`) -/

section MMSExistence

variable {ι α : Type*} {M : Matroid α}

private lemma exists_feasible_isMMS_of_isBinary_aux :
    ∀ n : ℕ, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] {M : Matroid α} [M.RankFinite],
      Fintype.card ι = n →
      (feasibleAllocations (ι := ι) M).Nonempty →
      ∀ {v : ι → Set α → ℝ}, (∀ i, IsBinaryValuationOn M.E (v i)) →
        ∃ A ∈ feasibleAllocations (ι := ι) M, IsMMS (feasibleAllocations (ι := ι) M) v A := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ι _ _ M _ hn hpart v hbin
    classical
    let 𝒜 := feasibleAllocations (ι := ι) M
    obtain ⟨a⟩ := ‹Nonempty ι›
    obtain ⟨S, hS, hSa⟩ := exists_mem_maximinShare_eq (𝒜 := 𝒜) feasibleAllocations_finite hpart
      (v := v a)
    have hSf : IsFeasibleAllocation M S := mem_feasibleAllocations_iff.mp hS
    have ha_sat : ∀ j : ι, maximinShare 𝒜 (v a) ≤ v a (S j) := fun j ↦
      hSa ▸ bundleMin_le S (v a) j
    let Γ : ι → Finset ι := fun j ↦
      Finset.univ.filter (fun i : ι ↦ maximinShare 𝒜 (v i) ≤ v i (S j))
    have ha_Γ : ∀ j : ι, a ∈ Γ j := fun j ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_sat j⟩
    by_cases hHall : ∀ T : Finset ι, T.card ≤ (T.biUnion Γ).card
    · -- Case 1: Hall's condition holds on `G`; assign via a perfect matching.
      obtain ⟨f, hf_inj, hf_mem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_existsInjective' Γ).mp hHall
      let e : ι ≃ ι := Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
      have he_apply : ∀ j : ι, e j = f j := fun _ ↦ rfl
      let A : ι → Set α := S ∘ e.symm
      have hA : A ∈ 𝒜 := (mem_feasibleAllocations_comp_equiv_iff e.symm).mpr hS
      refine ⟨A, hA, isMMS_iff.mpr fun i ↦ ?_⟩
      have hmem : e (e.symm i) ∈ Γ (e.symm i) := he_apply (e.symm i) ▸ hf_mem (e.symm i)
      rw [e.apply_symm_apply] at hmem
      exact (Finset.mem_filter.mp hmem).2
    · -- Case 2: pick a minimum-cardinality Hall-violating subset `T`.
      push Not at hHall
      obtain ⟨T₀, hT₀⟩ := hHall
      let V : Finset (Finset ι) :=
        Finset.univ.filter (fun T : Finset ι ↦ (T.biUnion Γ).card < T.card)
      have hVne : V.Nonempty := ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ T₀, hT₀⟩⟩
      obtain ⟨T, hTV, hTmin⟩ := Finset.exists_min_image V Finset.card hVne
      have hT_lt : (T.biUnion Γ).card < T.card := (Finset.mem_filter.mp hTV).2
      have hT_min_hall : ∀ U : Finset ι, U.card < T.card → U.card ≤ (U.biUnion Γ).card := by
        intro U hU_lt
        by_contra hU_viol; push Not at hU_viol
        have hUV : U ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU_viol⟩
        exact absurd (hTmin U hUV) (by omega)
      have hT_ne : T.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl; simp at hT_lt
      obtain ⟨j₀, hj₀⟩ := hT_ne
      have ha_in_T : a ∈ T.biUnion Γ := Finset.mem_biUnion.mpr ⟨j₀, hj₀, ha_Γ j₀⟩
      have hΓT_pos : 1 ≤ (T.biUnion Γ).card := Finset.card_pos.mpr ⟨a, ha_in_T⟩
      have hT_ge2 : 2 ≤ T.card := by omega
      let K : Finset ι := T.erase j₀
      have hK_card : K.card = T.card - 1 := Finset.card_erase_of_mem hj₀
      have hK_pos : 1 ≤ K.card := by omega
      have hK_lt_n : K.card < Fintype.card ι := by
        have hle : T.card ≤ Fintype.card ι := Finset.card_le_univ T
        omega
      -- By minimality of `T`, Hall's condition holds on `K`.
      let tK : K → Finset ι := fun j ↦ Γ j.1
      have hHall_K : ∀ U : Finset K, U.card ≤ (U.biUnion tK).card := fun U ↦ by
        let U' : Finset ι := U.image Subtype.val
        have hU'_card : U'.card = U.card := Finset.card_image_of_injective U Subtype.val_injective
        have hU'_sub : U' ⊆ K := fun x hx ↦ by
          obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx; exact y.2
        have hU'_lt : U'.card < T.card := by
          have := Finset.card_le_card hU'_sub; omega
        have hbi_eq : U'.biUnion Γ = U.biUnion tK := by ext i; simp [U', tK]
        rw [← hU'_card, ← hbi_eq]
        exact hT_min_hall U' hU'_lt
      obtain ⟨m, hm_inj, hm_mem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_existsInjective' tK).mp hHall_K
      let Mag : Finset ι := Finset.univ.image m
      have hMag_card : Mag.card = K.card := by
        rw [Finset.card_image_of_injective _ hm_inj, Finset.card_univ, Fintype.card_coe]
      have hMag_sub_K : Mag ⊆ K.biUnion Γ := fun i hi ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_biUnion.mpr ⟨j.1, j.2, hm_mem j⟩
      have hK_sub_T : K.biUnion Γ ⊆ T.biUnion Γ := fun i hi ↦ by
        obtain ⟨j, hjK, hij⟩ := Finset.mem_biUnion.mp hi
        exact Finset.mem_biUnion.mpr ⟨j, Finset.erase_subset j₀ T hjK, hij⟩
      have hMag_eq_T : Mag = T.biUnion Γ :=
        Finset.eq_of_subset_of_card_le (hMag_sub_K.trans hK_sub_T) (by omega)
      -- Every remaining agent `i ∉ Mag` values every bundle `S j` (`j ∈ K`) below `μ_i^n(E)`.
      have hrem_le : ∀ i : ι, i ∉ Mag → ∀ j ∈ K, v i (S j) ≤ maximinShare 𝒜 (v i) := by
        intro i hi_not j hjK
        by_contra hgt; push Not at hgt
        have hi_Γ : i ∈ Γ j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt.le⟩
        have hi_T : i ∈ T.biUnion Γ :=
          hK_sub_T (Finset.mem_biUnion.mpr ⟨j, hjK, hi_Γ⟩)
        exact hi_not (hMag_eq_T ▸ hi_T)
      -- Set up the restricted instance on `E' = M.E \ ⋃ j ∈ K, S j` and remaining agents `ι'`.
      let E' : Set α := M.E \ ⋃ j ∈ K, S j
      let M' : Matroid α := M ↾ E'
      let ι' := {i : ι // i ∉ Mag}
      let κ' := {j : ι // j ∉ K}
      have hcard_ι' : Fintype.card ι' = Fintype.card ι - Mag.card := card_subtype_notMem Mag
      have hcard_κ' : Fintype.card κ' = Fintype.card ι - K.card := card_subtype_notMem K
      have hcard_eq : Fintype.card ι' = Fintype.card κ' := by omega
      have hι'_pos : 0 < Fintype.card ι' := by omega
      have : Nonempty ι' := Fintype.card_pos_iff.mp hι'_pos
      have : Nonempty κ' := nonempty_subtype_notMem hK_lt_n
      let e_rem : ι' ≃ κ' := Fintype.equivOfCardEq hcard_eq
      have hpart_κ' : (feasibleAllocations (ι := κ') M').Nonempty :=
        feasibleAllocations_restrict_compl_nonempty hS hK_lt_n
      have hpart_ι' : (feasibleAllocations (ι := ι') M').Nonempty := by
        obtain ⟨B₀, hB₀⟩ := hpart_κ'
        exact ⟨B₀ ∘ e_rem, (mem_feasibleAllocations_comp_equiv_iff e_rem).mpr hB₀⟩
      have hbin_M' : ∀ i : ι', IsBinaryValuationOn M'.E (v i.1) := fun i ↦
        isBinaryValuationOn_iff.mpr ⟨(hbin i.1).isAdditiveOn.mono Set.sdiff_subset,
          fun g hg ↦ (isBinaryValuationOn_iff.mp (hbin i.1)).2 g hg.1⟩
      have hlt_n : Fintype.card ι' < n := by omega
      obtain ⟨A_rem, hA_rem, hmms_rem⟩ := ih (Fintype.card ι') hlt_n rfl hpart_ι' hbin_M'
      have hA_remf : IsFeasibleAllocation M' A_rem := mem_feasibleAllocations_iff.mp hA_rem
      -- Equivalence `e_mat : K ≃ Mag` induced by the Hall matching `m`.
      let m_sub : K → Mag := fun j ↦ ⟨m j, Finset.mem_image_of_mem m (Finset.mem_univ j)⟩
      have hm_sub_inj : Injective m_sub := fun j₁ j₂ h ↦ hm_inj (Subtype.mk.inj h)
      have hcard_K_Mag : Fintype.card K = Fintype.card Mag := by
        rw [Fintype.card_coe, Fintype.card_coe, hMag_card]
      let e_mat : K ≃ Mag := Equiv.ofBijective m_sub
        ((Fintype.bijective_iff_injective_and_card m_sub).mpr ⟨hm_sub_inj, hcard_K_Mag⟩)
      have he_mat_val : ∀ j : K, (e_mat j).1 = m j := fun _ ↦ rfl
      -- Splice matched bundles `S (e_mat.symm ⟨i, hi⟩).1` with inductive allocation `A_rem`.
      let A : ι → Set α := fun i ↦
        if hi : i ∈ Mag then S (e_mat.symm ⟨i, hi⟩).1 else A_rem ⟨i, hi⟩
      have hA_feas : A ∈ 𝒜 := by
        refine mem_feasibleAllocations_iff.mpr
          (isFeasibleAllocation_iff_isBasePartition.mpr (isBasePartition_iff.mpr
            ⟨fun i ↦ ?_, fun i₁ i₂ hne ↦ ?_, ?_⟩))
        · dsimp only [A]
          split_ifs with hi
          · exact hSf.isBase _
          · exact ((restrict_isBase_iff_of_feasibleAllocation hS hK_lt_n).mp
              (hA_remf.isBase ⟨i, hi⟩)).1
        · dsimp only [Function.onFun, A]
          by_cases h1 : i₁ ∈ Mag <;> by_cases h2 : i₂ ∈ Mag
          · simp only [h1, h2, ↓reduceDIte]
            have hne_sub : (⟨i₁, h1⟩ : Mag) ≠ ⟨i₂, h2⟩ := fun h ↦ hne (Subtype.mk.inj h)
            exact hSf.disjoint (Subtype.coe_ne_coe.mpr (e_mat.symm.injective.ne hne_sub))
          · simp only [h1, h2, ↓reduceDIte]
            have hsub1 : S (e_mat.symm ⟨i₁, h1⟩).1 ⊆ ⋃ j ∈ K, S j :=
              Set.subset_biUnion_of_mem (e_mat.symm ⟨i₁, h1⟩).2
            have hsub2 : A_rem ⟨i₂, h2⟩ ⊆ E' :=
              ((restrict_isBase_iff_of_feasibleAllocation hS hK_lt_n).mp
                (hA_remf.isBase ⟨i₂, h2⟩)).2
            exact Set.disjoint_sdiff_right.mono hsub1 hsub2
          · simp only [h1, h2, ↓reduceDIte]
            have hsub1 : A_rem ⟨i₁, h1⟩ ⊆ E' :=
              ((restrict_isBase_iff_of_feasibleAllocation hS hK_lt_n).mp
                (hA_remf.isBase ⟨i₁, h1⟩)).2
            have hsub2 : S (e_mat.symm ⟨i₂, h2⟩).1 ⊆ ⋃ j ∈ K, S j :=
              Set.subset_biUnion_of_mem (e_mat.symm ⟨i₂, h2⟩).2
            exact Set.disjoint_sdiff_left.mono hsub1 hsub2
          · simp only [h1, h2, ↓reduceDIte]
            exact hA_remf.disjoint (fun h ↦ hne (Subtype.mk.inj h))
        · have hrem_un : (⋃ x : ι', A_rem x) = E' := hA_remf.iUnion_eq
          ext g; simp only [Set.mem_iUnion, A]
          constructor
          · rintro ⟨i, hg⟩
            by_cases hi : i ∈ Mag
            · simp only [hi, ↓reduceDIte] at hg
              exact hSf.subset_ground _ hg
            · simp only [hi, ↓reduceDIte] at hg
              have hgE' : g ∈ E' := hrem_un ▸ Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hg⟩
              exact hgE'.1
          · intro hgE
            by_cases hgK : g ∈ ⋃ j ∈ K, S j
            · obtain ⟨j, hjK, hgj⟩ := Set.mem_iUnion₂.mp hgK
              refine ⟨(e_mat ⟨j, hjK⟩).1, ?_⟩
              simp only [(e_mat ⟨j, hjK⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
              exact hgj
            · have hgE' : g ∈ E' := ⟨hgE, hgK⟩
              obtain ⟨⟨i, hi⟩, hgi⟩ := Set.mem_iUnion.mp (hrem_un.symm ▸ hgE')
              refine ⟨i, ?_⟩
              simpa [hi] using hgi
      refine ⟨A, hA_feas, isMMS_iff.mpr fun i ↦ ?_⟩
      dsimp only [A]
      split_ifs with hi
      · let j : K := e_mat.symm ⟨i, hi⟩
        have hmj : m j = i := by
          rw [← he_mat_val j, e_mat.apply_symm_apply]
        have hi_Γ : i ∈ Γ j.1 := hmj ▸ hm_mem j
        exact (Finset.mem_filter.mp hi_Γ).2
      · have hred := maximinShare_restrict_ge_of_binary hS (hbin i) (hrem_le i hi)
        have hreind := maximinShare_feasibleAllocations_reindex e_rem hpart_κ' (v i)
        have hmms_i := (isMMS_iff.mp hmms_rem) ⟨i, hi⟩
        exact (hred.trans hreind.symm.le).trans hmms_i

/-- Existence of a feasible MMS allocation for heterogeneous binary additive valuations on a
finite-rank matroid `M` whose ground set partitions into `|ι|` disjoint bases. -/
theorem exists_feasible_isMMS_of_isBinary [Fintype ι] [Nonempty ι] [M.RankFinite]
    (hpart : (feasibleAllocations (ι := ι) M).Nonempty)
    {v : ι → Set α → ℝ} (hbin : ∀ i, IsBinaryValuationOn M.E (v i)) :
    ∃ A ∈ feasibleAllocations (ι := ι) M, IsMMS (feasibleAllocations (ι := ι) M) v A :=
  exists_feasible_isMMS_of_isBinary_aux (Fintype.card ι) rfl hpart hbin

/-- **Theorem (`thm:MMS`, `prelim-journal.tex:114-116`, `main-journal.tex:341-350`)**: given a
matroid-constrained fair division instance on a finite-rank matroid `M` over `[Fintype ι]
[Nonempty ι]`, if `M.E` can be partitioned into `|ι|` disjoint bases and all agents have
(not necessarily identical and not necessarily nonnegative) bi-valued additive valuations on `M.E`,
then there exists a feasible MMS allocation. -/
theorem exists_feasible_isMMS_of_isBiValued [Fintype ι] [Nonempty ι] [M.RankFinite]
    (hpart : (feasibleAllocations (ι := ι) M).Nonempty)
    {v : ι → Set α → ℝ} (hbi : ∀ i, IsBiValuedValuationOn M.E (v i)) :
    ∃ A ∈ feasibleAllocations (ι := ι) M, IsMMS (feasibleAllocations (ι := ι) M) v A := by
  classical
  obtain ⟨A₀, hA₀⟩ := hpart
  have hA₀f : IsFeasibleAllocation M A₀ := mem_feasibleAllocations_iff.mp hA₀
  have hEfin : M.E.Finite := hA₀f.ground_finite
  have hadd : ∀ i, IsAdditiveOn M.E (v i) := fun i ↦ (hbi i).isAdditiveOn
  choose a b hab using fun i ↦ (isBiValuedValuationOn_iff.mp (hbi i)).2
  let c : ι → ℝ := fun i ↦ min (a i) (b i)
  let s : ι → ℝ := fun i ↦ max (a i) (b i) - min (a i) (b i)
  have hs_nn : ∀ i, 0 ≤ s i := fun i ↦ sub_nonneg.mpr min_le_max
  let vShift : ι → Set α → ℝ := fun i ↦ shiftedVal M.E (v i) (c i)
  have hvShift_add : ∀ i, IsAdditiveOn M.E (vShift i) := fun i ↦
    isAdditiveOn_shiftedVal (hadd i) (c i)
  have hvShift_vals : ∀ i, ∀ g ∈ M.E, vShift i {g} = 0 ∨ vShift i {g} = s i := fun i g hg ↦ by
    dsimp [vShift]; rw [shiftedVal_singleton hg]
    rcases hab i g hg with h1 | h2 <;> rcases le_total (a i) (b i) with hle | hle
    · exact Or.inl (by simp [c, min_eq_left hle, h1])
    · exact Or.inr (by simp [c, s, min_eq_right hle, max_eq_left hle, h1])
    · exact Or.inr (by simp [c, s, min_eq_left hle, max_eq_right hle, h2])
    · exact Or.inl (by simp [c, min_eq_right hle, h2])
  let vBin : ι → Set α → ℝ := fun i S ↦
    if s i = 0 then 0 else (s i)⁻¹ * vShift i S
  have hbin : ∀ i, IsBinaryValuationOn M.E (vBin i) := fun i ↦ by
    refine isBinaryValuationOn_iff.mpr ⟨?_, fun g hg ↦ ?_⟩
    · by_cases hs0 : s i = 0
      · have heq : vBin i = fun _ ↦ 0 := funext fun S ↦ by simp [vBin, hs0]
        rw [heq]
        have h := (hvShift_add i).smul 0
        simpa using h
      · have heq : vBin i = fun S ↦ (s i)⁻¹ * vShift i S := funext fun S ↦ by simp [vBin, hs0]
        rw [heq]
        exact (hvShift_add i).smul (s i)⁻¹
    · by_cases hs0 : s i = 0
      · exact Or.inl (by simp [vBin, hs0])
      · rcases hvShift_vals i g hg with h0 | hs_eq
        · exact Or.inl (by simp [vBin, hs0, h0])
        · exact Or.inr (by simp [vBin, hs0, hs_eq])
  have hscale : ∀ i S, vShift i S = s i * vBin i S := fun i S ↦ by
    by_cases hs0 : s i = 0
    · have hSM_sub : S ∩ M.E ⊆ M.E := Set.inter_subset_right
      have hSM_fin : (S ∩ M.E).Finite := hEfin.subset hSM_sub
      have hinter_eq : vShift i S = vShift i (S ∩ M.E) := by
        dsimp [vShift]; simp
      rw [hs0, zero_mul, hinter_eq, isAdditiveOn_iff.mp (hvShift_add i) hSM_sub hSM_fin]
      refine Finset.sum_eq_zero fun g hg ↦ ?_
      rcases hvShift_vals i g (hSM_sub (hSM_fin.mem_toFinset.mp hg)) with h0 | hs_eq
      · exact h0
      · rw [hs_eq, hs0]
    · simp only [vBin, hs0, ↓reduceIte, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
  obtain ⟨A, hA, hmms_bin⟩ := exists_feasible_isMMS_of_isBinary ⟨A₀, hA₀⟩ hbin
  have hmms_shift : IsMMS (feasibleAllocations (ι := ι) M) vShift A :=
    isMMS_of_nonneg_scale feasibleAllocations_finite ⟨A₀, hA₀⟩ hs_nn hscale hmms_bin
  exact ⟨A, hA, isMMS_of_shifted_feasibleAllocation hA hadd hvShift_add
    (fun _ _ hg ↦ shiftedVal_singleton hg) hmms_shift⟩

end MMSExistence

end Papers.arxiv_2507_12100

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

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Matroid.BasisConjectures
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.Graph.Simple
public import Papers.arxiv_2507_12100.ExchangeableSets

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Equitability and Near-`2`-Equitability of Matroids (`arXiv:2507.12100`, Sections 1, 3, and 4)

This module formalizes the main equitability and two-set near-equitability results of
*Matroids are Equitable* (`arXiv:2507.12100`) under standard Lean axioms:

1. **Main Equitability Theorem**:
   `exists_equitable_isBasePartition`, `exists_equitable_isBasePartition_fin`, the affirmative
   resolution of the Fekete–Szabó equitability conjecture (`isEquitable_of_exists_disjoint_isBase`),
   and the polynomial-time independence-oracle algorithm `equitablePartitionAlg`
   (`equitablePartitionAlg_spec`, `equitablePartitionAlg_queries_le`,
   `equitablePartitionAlg_steps_le`).
2. **Equitability for Two Sets**:
   potentials `potentialPhi`, `potentialPsi`, `potentialXi`, lexicographic monotonicity claim
   `lexMin_two_equitable_claim`, general `k`-base theorem `exists_two_equitable_isBasePartition`
   (including `(eq3)`, `(eq2)`, `(eq1)`, and the integer pair-configuration classification), and
   two-base corollary `exists_two_equitable_two_bases`.
3. **Multi-Set & Almost-Fair Consequences**:
   unconditional `ℓ = 1` and `ℓ = 2` cases (`hasBoundedMultiEquitability_one`,
   `hasBoundedMultiEquitability_two`) of `Matroid.BoundedEquitabilityConjecture`, and the `3`-part
   self-dual case (`exists_dual_almostFairRep_three_parts`) of the Aharoni–Berger–Kotlar–Ziv
   conjecture.
4. **Tightness Witness on `M(K₄)`**:
   `k4CycleMatroid`, `k4_tight_example`, and `k4CycleMatroid_isEquitable_and_not_two_equitable`.
-/

public section

open Finset Function Matroid QueryComplexity Set
open scoped BigOperators Graph Matroid

namespace Papers.arxiv_2507_12100

/-! ### 1. Base-Partition Rebalancing and Cardinality Helpers -/

section BasePartitionAPI

variable {ι α : Type*} {M : Matroid α} {B : ι → Set α}

/-- Every part of a base partition of a finite-rank matroid is finite. -/
theorem IsBasePartition.part_finite [M.RankFinite] (hB : IsBasePartition M B) (i : ι) :
    (B i).Finite := (hB.isBase i).finite

/-- If `M` has finite rank and admits a finite-index base partition, its ground set is finite. -/
theorem IsBasePartition.ground_finite [Finite ι] [M.RankFinite] (hB : IsBasePartition M B) :
    M.E.Finite := hB.iUnion_eq ▸ Set.finite_iUnion hB.part_finite

/-- On a finite-rank matroid and finite index type `ι`, the set of base partitions is finite. -/
theorem isBasePartition_finite [Finite ι] [M.RankFinite] :
    {B : ι → Set α | IsBasePartition M B}.Finite := by
  by_cases hne : {B : ι → Set α | IsBasePartition M B}.Nonempty
  · obtain ⟨B₀, hB₀⟩ := hne
    have hEfin : M.E.Finite := hB₀.ground_finite
    let _ := Fintype.ofFinite ι
    exact (Set.Finite.pi' fun _ ↦ hEfin.finite_subsets).subset
      fun B hB i ↦ (hB.isBase i).subset_ground
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

/-- Updating two distinct parts `i ≠ j` of a base partition by an exchangeable set `X` produces a
new base partition. -/
theorem IsBasePartition.update_pair [DecidableEq ι] (hB : IsBasePartition M B) {i j : ι}
    (hij : i ≠ j) {X : Set α} (hX : IsExchangeableSet M (B i) (B j) X) :
    IsBasePartition M (fun m ↦ if m = i then symmDiff (B i) X
      else if m = j then symmDiff (B j) X else B m) := by
  have hdij : Disjoint (B i) (B j) := hB.disjoint_of_ne hij
  refine isBasePartition_iff.mpr ⟨fun m ↦ ?_, fun m₁ m₂ hm ↦ ?_, ?_⟩
  · by_cases hmi : m = i
    · subst hmi; simp [hX.symmDiff_left]
    · by_cases hmj : m = j
      · subst hmj; simp [hmi, hX.symmDiff_right]
      · simp [hmi, hmj, hB.isBase m]
  · dsimp only [Function.onFun]
    have hsub : ∀ m, m ≠ i → m ≠ j → Disjoint (B m) (B i ∪ B j) := fun m hmi hmj ↦
      (hB.disjoint_of_ne hmi).union_right (hB.disjoint_of_ne hmj)
    have hleft_sub : symmDiff (B i) X ⊆ B i ∪ B j :=
      (hX.union_symmDiff hdij) ▸ Set.subset_union_left
    have hright_sub : symmDiff (B j) X ⊆ B i ∪ B j :=
      (hX.union_symmDiff hdij) ▸ Set.subset_union_right
    by_cases hm₁i : m₁ = i <;> by_cases hm₂i : m₂ = i
    · exact absurd (hm₁i.trans hm₂i.symm) hm
    · subst hm₁i; simp only [↓reduceIte, hm₂i]
      split_ifs with hm₂j
      · exact hX.disjoint_symmDiff hdij
      · exact (hsub m₂ hm₂i hm₂j).symm.mono_left hleft_sub
    · subst hm₂i; simp only [hm₁i, ↓reduceIte]
      split_ifs with hm₁j
      · exact (hX.disjoint_symmDiff hdij).symm
      · exact (hsub m₁ hm₁i hm₁j).mono_right hleft_sub
    · simp only [hm₁i, hm₂i, ↓reduceIte]
      by_cases hm₁j : m₁ = j <;> by_cases hm₂j : m₂ = j
      · exact absurd (hm₁j.trans hm₂j.symm) hm
      · subst hm₁j; simp only [↓reduceIte, hm₂j]
        exact (hsub m₂ hm₂i hm₂j).symm.mono_left hright_sub
      · subst hm₂j; simp only [hm₁j, ↓reduceIte]
        exact (hsub m₁ hm₁i hm₁j).mono_right hright_sub
      · simp only [hm₁j, hm₂j, ↓reduceIte]; exact hB.disjoint_of_ne hm
  · rw [← hB.iUnion_eq]
    ext e; simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨m, hm⟩
      by_cases hmi : m = i
      · subst hmi; simp only [↓reduceIte] at hm
        have hm' : e ∈ B m ∪ B j := (hX.union_symmDiff hdij) ▸ Set.mem_union_left _ hm
        rcases hm' with h1 | h2 <;> [exact ⟨m, h1⟩; exact ⟨j, h2⟩]
      · by_cases hmj : m = j
        · subst hmj; simp only [hmi, ↓reduceIte] at hm
          have hm' : e ∈ B i ∪ B m := (hX.union_symmDiff hdij) ▸ Set.mem_union_right _ hm
          rcases hm' with h1 | h2 <;> [exact ⟨i, h1⟩; exact ⟨m, h2⟩]
        · simp only [hmi, hmj, ↓reduceIte] at hm; exact ⟨m, hm⟩
    · rintro ⟨m, hm⟩
      by_cases hmi : m = i
      · subst hmi
        have hm' : e ∈ symmDiff (B m) X ∪ symmDiff (B j) X :=
          (hX.union_symmDiff hdij).symm ▸ Set.mem_union_left _ hm
        rcases hm' with h1 | h2
        · exact ⟨m, by simp [h1]⟩
        · exact ⟨j, by simp [hij.symm, h2]⟩
      · by_cases hmj : m = j
        · subst hmj
          have hm' : e ∈ symmDiff (B i) X ∪ symmDiff (B m) X :=
            (hX.union_symmDiff hdij).symm ▸ Set.mem_union_right _ hm
          rcases hm' with h1 | h2
          · exact ⟨i, by simp [h1]⟩
          · exact ⟨m, by simp [hmi, h2]⟩
        · exact ⟨m, by simp [hmi, hmj, hm]⟩

/-- For any base partition `B` of a finite-rank matroid on `[Fintype ι]` and any set `S`, the
intersections `B i ∩ S` sum in cardinality to `(S ∩ M.E).ncard`. -/
theorem IsBasePartition.sum_ncard_inter [Fintype ι] [M.RankFinite] (hB : IsBasePartition M B)
    (S : Set α) :
    ∑ i : ι, (B i ∩ S).ncard = (S ∩ M.E).ncard := by
  classical
  have hfin : ∀ i, (B i ∩ S).Finite := fun i ↦ (hB.part_finite i).inter_of_left S
  have hdisjF : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      fun i ↦ (hfin i).toFinset := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun e hei hej ↦
      Set.disjoint_left.mp (hB.disjoint_of_ne hij)
        ((hfin i).mem_toFinset.mp hei).1 ((hfin j).mem_toFinset.mp hej).1
  have hsum : ∑ i : ι, (B i ∩ S).ncard =
      (Finset.univ.biUnion fun i ↦ (hfin i).toFinset).card := by
    rw [Finset.card_biUnion hdisjF]
    exact Finset.sum_congr rfl fun i _ ↦ Set.ncard_eq_toFinset_card _ (hfin i)
  rw [hsum, ← Set.ncard_coe_finset]
  congr 1
  ext e
  simp only [Finset.coe_biUnion, Finset.mem_coe, Finset.mem_univ, Set.iUnion_true,
    Set.Finite.mem_toFinset, Set.mem_iUnion, Set.mem_inter_iff]
  constructor
  · rintro ⟨i, heB, heS⟩; exact ⟨heS, hB.iUnion_eq ▸ Set.mem_iUnion.mpr ⟨i, heB⟩⟩
  · rintro ⟨heS, heE⟩
    obtain ⟨i, heB⟩ := Set.mem_iUnion.mp (hB.iUnion_eq.symm ▸ heE)
    exact ⟨i, heB, heS⟩

private lemma sum_two_update [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (g : ι → ℕ) (ai aj : ℕ) :
    (∑ m : ι, if m = i then ai else if m = j then aj else g m) + (g i + g j) =
      (∑ m : ι, g m) + (ai + aj) := by
  let h : ι → ℕ := fun m ↦ if m = i then ai else if m = j then aj else g m
  have hj_mem : j ∈ (Finset.univ : Finset ι).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have h1 := Finset.add_sum_erase (Finset.univ : Finset ι) h (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase ((Finset.univ : Finset ι).erase i) h hj_mem
  have h3 := Finset.add_sum_erase (Finset.univ : Finset ι) g (Finset.mem_univ i)
  have h4 := Finset.add_sum_erase ((Finset.univ : Finset ι).erase i) g hj_mem
  have hrem : ∑ m ∈ ((Finset.univ : Finset ι).erase i).erase j, h m =
      ∑ m ∈ ((Finset.univ : Finset ι).erase i).erase j, g m :=
    Finset.sum_congr rfl fun m hm ↦ by
      have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
      have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      simp [h, hmi, hmj]
  have hi : h i = ai := by simp [h]
  have hj : h j = aj := by simp [h, hij.symm]
  change ∑ m ∈ Finset.univ, h m + (g i + g j) = ∑ m ∈ Finset.univ, g m + (ai + aj)
  omega

private lemma sum_comp_pair_update {β : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (B : ι → β) (bi bj : β) (F : β → ℕ) :
    (∑ m : ι, F (if m = i then bi else if m = j then bj else B m)) + (F (B i) + F (B j)) =
      (∑ m : ι, F (B m)) + (F bi + F bj) := by
  have heq : (∑ m : ι, F (if m = i then bi else if m = j then bj else B m)) =
      ∑ m : ι, if m = i then F bi else if m = j then F bj else F (B m) :=
    Finset.sum_congr rfl fun m _ ↦ by
      by_cases h1 : m = i
      · subst h1; simp
      · by_cases h2 : m = j
        · subst h2; simp [h1]
        · simp [h1, h2]
  rw [heq]
  exact sum_two_update hij (fun m ↦ F (B m)) (F bi) (F bj)

private lemma balanced_bounds_of_diff_le_one [Fintype ι] [Nonempty ι]
    {f : ι → ℕ} {s : ℕ} (hsum : ∑ i, f i = s) (hbal : ∀ i j, f i ≤ f j + 1) (i : ι) :
    s / Fintype.card ι ≤ f i ∧
      f i ≤ (s + Fintype.card ι - 1) / Fintype.card ι ∧
      ⌊(s : ℝ) / (Fintype.card ι : ℝ)⌋ ≤ (f i : ℤ) ∧
      (f i : ℤ) ≤ ⌈(s : ℝ) / (Fintype.card ι : ℝ)⌉ := by
  classical
  set k := Fintype.card ι
  have hk : 0 < k := Fintype.card_pos
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset ι) f (Finset.mem_univ i)
  have hcard_er : ((Finset.univ : Finset ι).erase i).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  have hup_er : ∑ j ∈ (Finset.univ : Finset ι).erase i, f j ≤ (k - 1) * (f i + 1) := by
    refine (Finset.sum_le_sum fun j _ ↦ hbal j i).trans ?_
    rw [Finset.sum_const, hcard_er, smul_eq_mul]
  have hs_lt : s < k * (f i + 1) := by
    have hmul : k * (f i + 1) = f i + 1 + (k - 1) * (f i + 1) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [hm]; simp [Nat.add_mul]; ring
    omega
  have hdiv_lo : s / k ≤ f i := Nat.lt_succ_iff.mp
    ((Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.succ_eq_add_one, mul_comm]; omega))
  have hfloor_lo : ⌊(s : ℝ) / (k : ℝ)⌋ ≤ (f i : ℤ) := by
    have hlt_real : (s : ℝ) / (k : ℝ) < ((f i : ℤ) + 1 : ℝ) := by
      rw [div_lt_iff₀ hk_real]
      exact_mod_cast (show s < (f i + 1) * k by linarith)
    have hfl : ⌊(s : ℝ) / (k : ℝ)⌋ < (f i : ℤ) + 1 := Int.floor_lt.mpr (by simpa using hlt_real)
    omega
  by_cases hfi0 : f i = 0
  · refine ⟨hdiv_lo, hfi0 ▸ Nat.zero_le _, hfloor_lo, ?_⟩
    rw [hfi0, Nat.cast_zero]
    exact Int.ceil_nonneg (div_nonneg (Nat.cast_nonneg s) hk_real.le)
  · have hfi_pos : 1 ≤ f i := Nat.pos_of_ne_zero hfi0
    have hlo_er : (k - 1) * (f i - 1) ≤ ∑ j ∈ (Finset.univ : Finset ι).erase i, f j := by
      have h1 : ∑ _ ∈ (Finset.univ : Finset ι).erase i, (f i - 1) ≤
          ∑ j ∈ (Finset.univ : Finset ι).erase i, f j :=
        Finset.sum_le_sum fun j _ ↦ by have := hbal i j; omega
      rwa [Finset.sum_const, hcard_er, smul_eq_mul] at h1
    have hs_gt : k * (f i - 1) < s := by
      have hmul : f i + (k - 1) * (f i - 1) = k * (f i - 1) + (f i - (f i - 1)) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        rw [hm]; simp [Nat.add_mul]; omega
      omega
    have hdiv_hi : f i ≤ (s + k - 1) / k := by
      refine (Nat.le_div_iff_mul_le hk).mpr ?_
      have hmul : f i * k = k * (f i - 1) + k := by
        obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hfi0
        rw [ha, Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
      omega
    have hceil_hi : (f i : ℤ) ≤ ⌈(s : ℝ) / (k : ℝ)⌉ := by
      have hgt_real : (((f i : ℤ) - 1 : ℤ) : ℝ) < (s : ℝ) / (k : ℝ) := by
        rw [lt_div_iff₀ hk_real]
        have hnat : (f i - 1) * k < s := by linarith
        have hcast : (((f i : ℤ) - 1 : ℤ) : ℝ) * (k : ℝ) = (((f i - 1) * k : ℕ) : ℝ) := by
          push_cast [hfi_pos]; ring
        rw [hcast]
        exact_mod_cast hnat
      have hcl : (f i : ℤ) - 1 < ⌈(s : ℝ) / (k : ℝ)⌉ := Int.lt_ceil.mpr hgt_real
      omega
    exact ⟨hdiv_lo, hdiv_hi, hfloor_lo, hceil_hi⟩

end BasePartitionAPI

/-! ### 2. Main Equitability Theorem and Polynomial-Time Oracle Algorithm -/

section MainEquitability

variable {ι α : Type*} {M : Matroid α}

/-- Sum-of-squares potential `Ξ(B) = ∑ⱼ |S₁ ∩ Bⱼ|²` on base partitions (`main-journal.tex:184`). -/
noncomputable def potentialXi [Fintype ι] (S₁ : Set α) (B : ι → Set α) : ℕ :=
  ∑ j : ι, (B j ∩ S₁).ncard ^ 2

/-- **Theorem (`thm:main-equitable`)**: if the ground set of a finite-rank matroid `M` can be
partitioned into `|ι|` disjoint bases (`[Fintype ι] [Nonempty ι]`), then for every set `S ⊆ M.E`
there exists a base partition `B : ι → Set α` of `M` such that every `|B i ∩ S|` lies between
`⌊|S| / |ι|⌋` and `⌈|S| / |ι|⌉` (and any two `|B i ∩ S|, |B j ∩ S|` differ by at most `1`). -/
theorem exists_equitable_isBasePartition [Fintype ι] [Nonempty ι] [M.RankFinite]
    (hpart : ∃ B₀ : ι → Set α, IsBasePartition M B₀) {S : Set α} (hSE : S ⊆ M.E) :
    ∃ B : ι → Set α, IsBasePartition M B ∧
      (∀ i j, (B i ∩ S).ncard ≤ (B j ∩ S).ncard + 1) ∧
      (∀ i, S.ncard / Fintype.card ι ≤ (B i ∩ S).ncard ∧
        (B i ∩ S).ncard ≤ (S.ncard + Fintype.card ι - 1) / Fintype.card ι ∧
        ⌊(S.ncard : ℝ) / (Fintype.card ι : ℝ)⌋ ≤ ((B i ∩ S).ncard : ℤ) ∧
        ((B i ∩ S).ncard : ℤ) ≤ ⌈(S.ncard : ℝ) / (Fintype.card ι : ℝ)⌉) := by
  classical
  let 𝒜 := {B : ι → Set α | IsBasePartition M B}
  have hfin : 𝒜.Finite := isBasePartition_finite
  obtain ⟨B, hBmem, hBmin⟩ := Finset.exists_min_image hfin.toFinset (potentialXi S)
    (hfin.toFinset_nonempty.mpr hpart)
  have hB : IsBasePartition M B := hfin.mem_toFinset.mp hBmem
  have hbal : ∀ j i, (B j ∩ S).ncard ≤ (B i ∩ S).ncard + 1 := by
    intro j i
    by_contra hgt
    have hij : i ≠ j := fun heq ↦ by subst heq; omega
    have hlt : (B i ∩ S).ncard < (B j ∩ S).ncard := by omega
    obtain ⟨t, ht, X, hX⟩ :=
      exists_isTExchangeableSet (hB.isBase i) (hB.isBase j) (hB.disjoint_of_ne hij) hlt
    let B' : ι → Set α := fun m ↦
      if m = i then symmDiff (B i) X else if m = j then symmDiff (B j) X else B m
    have hB' : IsBasePartition M B' := hB.update_pair hij hX.isExchangeableSet
    have hmin' : potentialXi S B ≤ potentialXi S B' :=
      hBmin B' (hfin.mem_toFinset.mpr hB')
    have hc_i := hX.ncard_symmDiff_left_inter (hB.isBase i) (hB.isBase j)
      (hB.disjoint_of_ne hij) ht
    have hc_j := hX.ncard_symmDiff_right_inter (hB.isBase i) (hB.isBase j)
      (hB.disjoint_of_ne hij) ht
    have hupd := sum_comp_pair_update hij B (symmDiff (B i) X) (symmDiff (B j) X)
      (fun Z ↦ (Z ∩ S).ncard ^ 2)
    change potentialXi S B' + ((B i ∩ S).ncard ^ 2 + (B j ∩ S).ncard ^ 2) =
      potentialXi S B + ((symmDiff (B i) X ∩ S).ncard ^ 2 + (symmDiff (B j) X ∩ S).ncard ^ 2)
      at hupd
    set a := (B i ∩ S).ncard
    set b := (B j ∩ S).ncard
    have hsq : (a + 1) ^ 2 + (b - 1) ^ 2 + 2 ≤ a ^ 2 + b ^ 2 := by
      have hb1 : 1 ≤ b := by omega
      zify [hb1] at hgt ⊢
      nlinarith
    have hci' : (symmDiff (B i) X ∩ S).ncard = a + 1 := hc_i
    have hcj' : (symmDiff (B j) X ∩ S).ncard = b - 1 := by omega
    rw [hci', hcj'] at hupd
    omega
  have hsum : ∑ i : ι, (B i ∩ S).ncard = S.ncard := by
    rw [hB.sum_ncard_inter S, Set.inter_eq_left.mpr hSE]
  exact ⟨B, hB, hbal, fun i ↦ balanced_bounds_of_diff_le_one hsum hbal i⟩

/-- Specialization of `exists_equitable_isBasePartition` to `Fin k` for `1 ≤ k`. -/
theorem exists_equitable_isBasePartition_fin [M.RankFinite] {k : ℕ} (hk : 1 ≤ k)
    (hpart : ∃ B₀ : Fin k → Set α, IsBasePartition M B₀) {S : Set α} (hSE : S ⊆ M.E) :
    ∃ B : Fin k → Set α, IsBasePartition M B ∧
      (∀ i j, (B i ∩ S).ncard ≤ (B j ∩ S).ncard + 1) ∧
      (∀ i : Fin k, S.ncard / k ≤ (B i ∩ S).ncard ∧
        (B i ∩ S).ncard ≤ (S.ncard + k - 1) / k ∧
        ⌊(S.ncard : ℝ) / (k : ℝ)⌋ ≤ ((B i ∩ S).ncard : ℤ) ∧
        ((B i ∩ S).ncard : ℤ) ≤ ⌈(S.ncard : ℝ) / (k : ℝ)⌉) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  simpa [Fintype.card_fin] using exists_equitable_isBasePartition hpart hSE

private lemma exists_fin2_isBasePartition
    (hpart : ∃ B₁ B₂, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E) :
    ∃ B₀ : Fin 2 → Set α, IsBasePartition M B₀ := by
  obtain ⟨B₁₀, B₂₀, hB₁₀, hB₂₀, hd₀, hu₀⟩ := hpart
  refine ⟨![B₁₀, B₂₀], isBasePartition_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> assumption, fun i j hij ↦ ?_, ?_⟩⟩
  · fin_cases i <;> fin_cases j <;>
      [exact absurd rfl hij; exact hd₀; exact hd₀.symm; exact absurd rfl hij]
  · rw [← hu₀]; ext e; simp [Fin.exists_fin_two]

/-- **Affirmative resolution of the Fekete–Szabó Equitability Conjecture**: every finite matroid
`M` whose ground set is the disjoint union of two bases is equitable (`M.IsEquitable`). -/
theorem isEquitable_of_exists_disjoint_isBase [M.Finite]
    (hpart : ∃ B₁ B₂, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E) :
    M.IsEquitable := by
  rw [Matroid.isEquitable_iff]
  intro S
  obtain ⟨B, hB, _, hbnds⟩ :=
    exists_equitable_isBasePartition_fin (by decide : 1 ≤ 2) (exists_fin2_isBasePartition hpart)
      (Set.inter_subset_right : S ∩ M.E ⊆ M.E)
  have hdisj : Disjoint (B 0) (B 1) := hB.disjoint_of_ne (by decide)
  have hun : B 0 ∪ B 1 = M.E := by
    rw [← hB.iUnion_eq]; ext e; simp [Fin.exists_fin_two]
  have h0 : B 0 ∩ (S ∩ M.E) = B 0 ∩ S := by
    rw [← Set.inter_assoc, Set.inter_comm (B 0) S, Set.inter_assoc,
      Set.inter_eq_left.mpr (hB.isBase 0).subset_ground, Set.inter_comm]
  have h1 : B 1 ∩ (S ∩ M.E) = B 1 ∩ S := by
    rw [← Set.inter_assoc, Set.inter_comm (B 1) S, Set.inter_assoc,
      Set.inter_eq_left.mpr (hB.isBase 1).subset_ground, Set.inter_comm]
  obtain ⟨h0_lo, h0_hi, -, -⟩ := hbnds 0
  obtain ⟨h1_lo, h1_hi, -, -⟩ := hbnds 1
  rw [h0] at h0_lo h0_hi
  rw [h1] at h1_lo h1_hi
  exact ⟨B 0, B 1, hB.isBase 0, hB.isBase 1, hdisj, hun, h0_lo, by omega, h1_lo, by omega⟩

end MainEquitability

/-! ### 2b. Polynomial-Time Independence-Oracle Algorithm (`thm:main-equitable`) -/

section EquitableAlgorithm

variable {α : Type*} [DecidableEq α]

/-- One rebalancing step of `equitablePartitionAlg`: checks whether an imbalanced pair `(i, j)`
with `|B i ∩ S'| + 2 ≤ |B j ∩ S'|` exists (`S' = S ∩ E`) and, if so, invokes
`findExchangeableSetAlg` to decrease `∑ₘ |Bₘ ∩ S'|²` by at least `2`. -/
private noncomputable def equitableStepAlg (E S : Finset α) {k : ℕ} (B : Fin k → Finset α) :
    OracleAlg (Finset α) (fun _ ↦ Bool) (Fin k → Finset α) :=
  let S' := S ∩ E
  let pairs := (Finset.univ : Finset (Fin k × Fin k)).toList
  OracleAlg.addCost (k * k + E.card + 1) <|
    match pairs.find? (fun p ↦ decide ((B p.1 ∩ S').card + 2 ≤ (B p.2 ∩ S').card)) with
    | none => OracleAlg.pure B
    | some p =>
      (findExchangeableSetAlg E (B p.1) (B p.2) S').map fun res ↦
        match res with
        | none => B
        | some (_, X) =>
          fun m ↦ if m = p.1 then symmDiff (B p.1) X
            else if m = p.2 then symmDiff (B p.2) X else B m

/-- Polynomial-time step-counted independence-oracle algorithm for `thm:main-equitable`: performs
`E.card ^ 2` guarded rebalancing iterations of `equitableStepAlg`. -/
noncomputable def equitablePartitionAlg (E : Finset α) (k : ℕ) (B₀ : Fin k → Finset α)
    (S : Finset α) : OracleAlg (Finset α) (fun _ ↦ Bool) (Fin k → Finset α) :=
  OracleAlg.foldFin (E.card ^ 2) (fun B _ ↦ equitableStepAlg E S B) B₀

private lemma equitableStepAlg_queries_le (E S : Finset α) {k : ℕ} (B : Fin k → Finset α)
    (O : Finset α → Bool) :
    (equitableStepAlg E S B).queries O ≤ 2 * E.card ^ 2 := by
  dsimp only [equitableStepAlg]
  rw [OracleAlg.queries_addCost]
  cases (Finset.univ : Finset (Fin k × Fin k)).toList.find? _ with
  | none => simp
  | some p =>
    rw [OracleAlg.queries_map]
    exact findExchangeableSetAlg_queries_le E (B p.1) (B p.2) (S ∩ E) O

private lemma equitableStepAlg_steps_le (E S : Finset α) {k : ℕ} (B : Fin k → Finset α)
    (O : Finset α → Bool) :
    (equitableStepAlg E S B).steps O ≤
      k * k + E.card ^ 4 + 3 * E.card ^ 2 + 2 * E.card + 1 := by
  dsimp only [equitableStepAlg]
  rw [OracleAlg.steps_addCost]
  cases (Finset.univ : Finset (Fin k × Fin k)).toList.find? _ with
  | none => dsimp only [OracleAlg.steps_pure]; omega
  | some p =>
    rw [OracleAlg.steps_map]
    have h := findExchangeableSetAlg_steps_le E (B p.1) (B p.2) (S ∩ E) O
    omega

/-- `equitablePartitionAlg` issues at most `2 * E.card ^ 4` independence-oracle queries. -/
theorem equitablePartitionAlg_queries_le (E : Finset α) (k : ℕ) (B₀ : Fin k → Finset α)
    (S : Finset α) (O : Finset α → Bool) :
    (equitablePartitionAlg E k B₀ S).queries O ≤ 2 * E.card ^ 4 := by
  refine (OracleAlg.queries_foldFin_le fun B _ ↦ equitableStepAlg_queries_le E S B O).trans ?_
  exact le_of_eq (by ring)

/-- `equitablePartitionAlg` executes in polynomial total steps in `E.card` and `k`. -/
theorem equitablePartitionAlg_steps_le (E : Finset α) (k : ℕ) (B₀ : Fin k → Finset α)
    (S : Finset α) (O : Finset α → Bool) :
    (equitablePartitionAlg E k B₀ S).steps O ≤
      E.card ^ 2 * (k * k + E.card ^ 4 + 3 * E.card ^ 2 + 2 * E.card + 1) :=
  OracleAlg.steps_foldFin_le fun B _ ↦ equitableStepAlg_steps_le E S B O

/-- **Theorem (`thm:main-equitable`, algorithmic correctness)**: given a base partition `B₀` of a
matroid `M` with `M.E = E` (`1 ≤ k`), `S ⊆ E`, and an independence oracle `O` for `M`,
`equitablePartitionAlg` outputs a base partition `B` of `M` satisfying
`⌊|S| / k⌋ ≤ |B i ∩ S| ≤ ⌈|S| / k⌉` for all `i : Fin k`. -/
theorem equitablePartitionAlg_spec {M : Matroid α} {E : Finset α} {k : ℕ} (hk : 1 ≤ k)
    {B₀ : Fin k → Finset α} (hB₀ : IsBasePartition M (fun i ↦ (B₀ i : Set α)))
    (hE : M.E = (E : Set α)) {S : Finset α} (hSE : S ⊆ E)
    {O : Finset α → Bool} (hO : ∀ T : Finset α, O T = true ↔ M.Indep (T : Set α)) :
    let B := (equitablePartitionAlg E k B₀ S).run O
    IsBasePartition M (fun i ↦ (B i : Set α)) ∧
      ∀ i : Fin k, S.card / k ≤ (B i ∩ S).card ∧ (B i ∩ S).card ≤ (S.card + k - 1) / k := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : M.RankFinite := (hB₀.isBase ⟨0, hk⟩).rankFinite_of_finite (B₀ _).finite_toSet
  have hS_inter : S ∩ E = S := Finset.inter_eq_left.mpr hSE
  let pot : (Fin k → Finset α) → ℕ := fun B ↦ ∑ m : Fin k, (B m ∩ S).card ^ 2
  let stepPure : (Fin k → Finset α) → Fin k → Finset α :=
    fun B ↦ (equitableStepAlg E S B).run O
  have hstep : ∀ B : Fin k → Finset α, IsBasePartition M (fun m ↦ (B m : Set α)) →
      IsBasePartition M (fun m ↦ (stepPure B m : Set α)) ∧
        ((∀ i j : Fin k, (B j ∩ S).card ≤ (B i ∩ S).card + 1) ∧ stepPure B = B ∨
          pot (stepPure B) + 2 ≤ pot B) := by
    intro B hB
    have hBE : ∀ m : Fin k, B m ⊆ E := fun m ↦
      Finset.coe_subset.mp (hE ▸ (hB.isBase m).subset_ground)
    dsimp only [stepPure, equitableStepAlg]
    rw [OracleAlg.run_addCost, hS_inter]
    cases hfind : (Finset.univ : Finset (Fin k × Fin k)).toList.find?
        (fun p ↦ decide ((B p.1 ∩ S).card + 2 ≤ (B p.2 ∩ S).card)) with
    | none =>
      rw [OracleAlg.run_pure]
      refine ⟨hB, Or.inl ⟨fun i j ↦ ?_, rfl⟩⟩
      have hnone := List.find?_eq_none.mp hfind (i, j) (Finset.mem_toList.mpr (Finset.mem_univ _))
      simp only [decide_eq_true_eq, not_le] at hnone
      omega
    | some p =>
      rw [OracleAlg.run_map]
      have hp : (B p.1 ∩ S).card + 2 ≤ (B p.2 ∩ S).card := by
        simpa using List.find?_some hfind
      have hij : p.1 ≠ p.2 := fun heq ↦ by rw [heq] at hp; omega
      obtain ⟨t, X, hrun, ht, hX⟩ := findExchangeableSetAlg_spec (hB.isBase p.1) (hB.isBase p.2)
        (hB.disjoint_of_ne hij) (Finset.union_subset (hBE p.1) (hBE p.2))
        (by omega : (B p.1 ∩ S).card < (B p.2 ∩ S).card) hO
      rw [hrun]
      dsimp only
      let B' : Fin k → Finset α := fun m ↦
        if m = p.1 then symmDiff (B p.1) X else if m = p.2 then symmDiff (B p.2) X else B m
      have hcoe : (fun m ↦ (B' m : Set α)) = fun m ↦
          if m = p.1 then symmDiff (B p.1 : Set α) (X : Set α)
          else if m = p.2 then symmDiff (B p.2 : Set α) (X : Set α) else (B m : Set α) := by
        ext m e; by_cases h1 : m = p.1
        · subst h1; simp [B', Finset.coe_symmDiff]
        · by_cases h2 : m = p.2
          · subst h2; simp [B', h1, Finset.coe_symmDiff]
          · simp [B', h1, h2]
      have hB' : IsBasePartition M (fun m ↦ (B' m : Set α)) := by
        rw [hcoe]; exact hB.update_pair hij hX.isExchangeableSet
      have ht_set : t ∈ (B p.1 : Set α) \ (S : Set α) := by
        simpa [Finset.coe_sdiff] using Finset.mem_coe.mpr ht
      have hc1 := hX.ncard_symmDiff_left_inter (hB.isBase p.1) (hB.isBase p.2)
        (hB.disjoint_of_ne hij) ht_set
      have hc2 := hX.ncard_symmDiff_right_inter (hB.isBase p.1) (hB.isBase p.2)
        (hB.disjoint_of_ne hij) ht_set
      rw [← Finset.coe_symmDiff, ← Finset.coe_inter, Set.ncard_coe_finset,
        ← Finset.coe_inter, Set.ncard_coe_finset] at hc1 hc2
      have hpot_eq : pot B' = ∑ m : Fin k,
          if m = p.1 then (symmDiff (B p.1) X ∩ S).card ^ 2
          else if m = p.2 then (symmDiff (B p.2) X ∩ S).card ^ 2 else (B m ∩ S).card ^ 2 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases h1 : m = p.1
        · subst h1; simp [B']
        · by_cases h2 : m = p.2
          · subst h2; simp [B', h1]
          · simp [B', h1, h2]
      have hupd := sum_two_update hij (fun m ↦ (B m ∩ S).card ^ 2)
        ((symmDiff (B p.1) X ∩ S).card ^ 2) ((symmDiff (B p.2) X ∩ S).card ^ 2)
      rw [← hpot_eq] at hupd
      change pot B' + ((B p.1 ∩ S).card ^ 2 + (B p.2 ∩ S).card ^ 2) =
        pot B + ((symmDiff (B p.1) X ∩ S).card ^ 2 + (symmDiff (B p.2) X ∩ S).card ^ 2) at hupd
      set a := (B p.1 ∩ S).card
      set b := (B p.2 ∩ S).card
      have hsq : (a + 1) ^ 2 + (b - 1) ^ 2 + 2 ≤ a ^ 2 + b ^ 2 := by
        have hb1 : 1 ≤ b := by omega
        zify [hb1] at hp ⊢; nlinarith
      have hc1' : (symmDiff (B p.1) X ∩ S).card = a + 1 := hc1
      have hc2' : (symmDiff (B p.2) X ∩ S).card = b - 1 := by omega
      rw [hc1', hc2'] at hupd
      exact ⟨hB', Or.inr (by change pot B' + 2 ≤ pot B; omega)⟩
  have hfold : ∀ r : ℕ,
      let Br := Fin.foldl r (fun B _ ↦ stepPure B) B₀
      IsBasePartition M (fun m ↦ (Br m : Set α)) ∧
        ((∀ i j : Fin k, (Br j ∩ S).card ≤ (Br i ∩ S).card + 1) ∨ pot Br + 2 * r ≤ pot B₀) := by
    intro r; induction r with
    | zero => rw [Fin.foldl_zero]; exact ⟨hB₀, Or.inr le_rfl⟩
    | succ r ih =>
      rw [Fin.foldl_succ_last]
      set Br := Fin.foldl r (fun B _ ↦ stepPure B) B₀
      obtain ⟨hBr, hcase⟩ := ih
      obtain ⟨hBnext, hstep_case⟩ := hstep Br hBr
      refine ⟨hBnext, ?_⟩
      rcases hcase with hbal | hdec
      · rcases hstep_case with ⟨_, heq⟩ | hdec2
        · rw [heq]; exact Or.inl hbal
        · rcases (hstep (stepPure Br) hBnext).2 with ⟨hbal2, _⟩ | _
          · exact Or.inl hbal2
          · exfalso
            -- `Br` was already balanced, so `find?` could not have matched!
            dsimp only [stepPure, equitableStepAlg] at hdec2
            rw [OracleAlg.run_addCost, hS_inter] at hdec2
            cases hfind : (Finset.univ : Finset (Fin k × Fin k)).toList.find?
                (fun p ↦ decide ((Br p.1 ∩ S).card + 2 ≤ (Br p.2 ∩ S).card)) with
            | none => rw [hfind, OracleAlg.run_pure] at hdec2; omega
            | some p =>
              have hp : (Br p.1 ∩ S).card + 2 ≤ (Br p.2 ∩ S).card := by
                simpa using List.find?_some hfind
              have := hbal p.1 p.2; omega
      · rcases hstep_case with ⟨hbal, heq⟩ | hdec2
        · rw [heq]; exact Or.inl hbal
        · exact Or.inr (by omega)
  have hrun_eq : (equitablePartitionAlg E k B₀ S).run O =
      Fin.foldl (E.card ^ 2) (fun B _ ↦ stepPure B) B₀ := by
    simp [equitablePartitionAlg, stepPure]
  dsimp only
  rw [hrun_eq]
  obtain ⟨hBf, hcase_f⟩ := hfold (E.card ^ 2)
  set Bf := Fin.foldl (E.card ^ 2) (fun B _ ↦ stepPure B) B₀
  have hsum_B₀ : ∑ m : Fin k, (B₀ m ∩ S).card = S.card := by
    have hs := hB₀.sum_ncard_inter (S : Set α)
    have hSE_set : (S : Set α) ∩ M.E = (S : Set α) := by
      rw [hE, Set.inter_eq_left]; exact Finset.coe_subset.mpr hSE
    rw [hSE_set, Set.ncard_coe_finset] at hs
    rw [← hs]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [← Set.ncard_coe_finset, Finset.coe_inter]
  have hpot_le : pot B₀ ≤ E.card ^ 2 := by
    have hle : ∑ m : Fin k, (B₀ m ∩ S).card ^ 2 ≤ ∑ m : Fin k, (B₀ m ∩ S).card * S.card :=
      Finset.sum_le_sum fun m _ ↦ by
        rw [sq]
        exact Nat.mul_le_mul_left _ ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ m)).trans_eq hsum_B₀)
    rw [← Finset.sum_mul, hsum_B₀, ← sq] at hle
    exact hle.trans (Nat.pow_le_pow_left (Finset.card_le_card hSE) 2)
  have hbal_Bf : ∀ i j : Fin k, (Bf i ∩ S).card ≤ (Bf j ∩ S).card + 1 := by
    rcases hcase_f with hbal | hdec
    · exact fun i j ↦ hbal j i
    · by_cases hE0 : E.card = 0
      · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by have := Finset.card_le_card hSE; omega)
        intro i j; simp [hS0]
      · have hpos : 0 < E.card ^ 2 := Nat.pow_pos (Nat.pos_of_ne_zero hE0)
        omega
  have hsum_Bf : ∑ m : Fin k, (Bf m ∩ S).card = S.card := by
    have hs := hBf.sum_ncard_inter (S : Set α)
    have hSE_set : (S : Set α) ∩ M.E = (S : Set α) := by
      rw [hE, Set.inter_eq_left]; exact Finset.coe_subset.mpr hSE
    rw [hSE_set, Set.ncard_coe_finset] at hs
    rw [← hs]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [← Set.ncard_coe_finset, Finset.coe_inter]
  refine ⟨hBf, fun i ↦ ?_⟩
  have hb := balanced_bounds_of_diff_le_one hsum_Bf hbal_Bf i
  rw [Fintype.card_fin] at hb
  exact ⟨hb.1, hb.2.1⟩

end EquitableAlgorithm

/-! ### 3. Equitability for Two Sets (`thm:two-equitable`, `claim1`, `cor:two-equitable`) -/

section TwoEquitable

variable {ι α : Type*} {M : Matroid α}

/-- Combined two-set sum-of-squares potential `Φ(B) = ∑ⱼ (|S₁ ∩ Bⱼ|² + |S₂ ∩ Bⱼ|²)`
(`main-journal.tex:184`). -/
noncomputable def potentialPhi [Fintype ι] (S₁ S₂ : Set α) (B : ι → Set α) : ℕ :=
  ∑ j : ι, ((B j ∩ S₁).ncard ^ 2 + (B j ∩ S₂).ncard ^ 2)

/-- Union sum-of-squares potential `Ψ(B) = ∑ⱼ |(S₁ ∪ S₂) ∩ Bⱼ|²` (`main-journal.tex:184`). -/
noncomputable def potentialPsi [Fintype ι] (S₁ S₂ : Set α) (B : ι → Set α) : ℕ :=
  ∑ j : ι, (B j ∩ (S₁ ∪ S₂)).ncard ^ 2

/-- Predicate asserting that `B` is a base partition of `M` minimizing the lexicographic triple
`(potentialPhi S₁ S₂ B, potentialPsi S₁ S₂ B, potentialXi S₁ B)`. -/
def IsLexMinTwoSet [Fintype ι] (M : Matroid α) (S₁ S₂ : Set α) (B : ι → Set α) : Prop :=
  IsBasePartition M B ∧
    ∀ B' : ι → Set α, IsBasePartition M B' →
      potentialPhi S₁ S₂ B ≤ potentialPhi S₁ S₂ B' ∧
      (potentialPhi S₁ S₂ B' = potentialPhi S₁ S₂ B →
        potentialPsi S₁ S₂ B ≤ potentialPsi S₁ S₂ B' ∧
        (potentialPsi S₁ S₂ B' = potentialPsi S₁ S₂ B →
          potentialXi S₁ B ≤ potentialXi S₁ B'))

private lemma exists_isLexMinTwoSet [Fintype ι] [M.RankFinite]
    (hpart : ∃ B₀ : ι → Set α, IsBasePartition M B₀) (S₁ S₂ : Set α) :
    ∃ B : ι → Set α, IsLexMinTwoSet M S₁ S₂ B := by
  classical
  let F₀ := (@isBasePartition_finite ι α M _ _).toFinset
  have hne₀ : F₀.Nonempty := Set.Finite.toFinset_nonempty _ |>.mpr hpart
  obtain ⟨B₁, hB₁, hmin₁⟩ := Finset.exists_min_image F₀ (potentialPhi S₁ S₂) hne₀
  let F₁ := F₀.filter fun B ↦ potentialPhi S₁ S₂ B = potentialPhi S₁ S₂ B₁
  have hne₁ : F₁.Nonempty := ⟨B₁, Finset.mem_filter.mpr ⟨hB₁, rfl⟩⟩
  obtain ⟨B₂, hB₂, hmin₂⟩ := Finset.exists_min_image F₁ (potentialPsi S₁ S₂) hne₁
  let F₂ := F₁.filter fun B ↦ potentialPsi S₁ S₂ B = potentialPsi S₁ S₂ B₂
  have hne₂ : F₂.Nonempty := ⟨B₂, Finset.mem_filter.mpr ⟨hB₂, rfl⟩⟩
  obtain ⟨B, hB, hmin₃⟩ := Finset.exists_min_image F₂ (potentialXi S₁) hne₂
  have hBF₁ : B ∈ F₁ := (Finset.mem_filter.mp hB).1
  have hBpsi : potentialPsi S₁ S₂ B = potentialPsi S₁ S₂ B₂ := (Finset.mem_filter.mp hB).2
  have hBF₀ : B ∈ F₀ := (Finset.mem_filter.mp hBF₁).1
  have hBphi : potentialPhi S₁ S₂ B = potentialPhi S₁ S₂ B₁ := (Finset.mem_filter.mp hBF₁).2
  refine ⟨B, (Set.Finite.mem_toFinset _).mp hBF₀, fun B' hB' ↦ ?_⟩
  have hB'₀ : B' ∈ F₀ := (Set.Finite.mem_toFinset _).mpr hB'
  refine ⟨hBphi ▸ hmin₁ B' hB'₀, fun hphi_eq ↦ ?_⟩
  have hB'₁ : B' ∈ F₁ := Finset.mem_filter.mpr ⟨hB'₀, hphi_eq.trans hBphi⟩
  refine ⟨hBpsi ▸ hmin₂ B' hB'₁, fun hpsi_eq ↦ ?_⟩
  exact hmin₃ B' (Finset.mem_filter.mpr ⟨hB'₁, hpsi_eq.trans hBpsi⟩)

private lemma ncard_inter_union_disjoint {A S₁ S₂ : Set α} (hfin : A.Finite)
    (hdisj : Disjoint S₁ S₂) :
    (A ∩ (S₁ ∪ S₂)).ncard = (A ∩ S₁).ncard + (A ∩ S₂).ncard := by
  rw [Set.inter_union_distrib_left,
    Set.ncard_union_eq (hdisj.mono inter_subset_right inter_subset_right)
      (hfin.inter_of_left S₁) (hfin.inter_of_left S₂)]

private lemma sq_rebalance_le {a b : ℕ} (hab : a < b) :
    (b - 1) ^ 2 + (a + 1) ^ 2 ≤ b ^ 2 + a ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
  have hka : a ≤ k := by omega
  have h1 : k ^ 2 + (a + 1) ^ 2 + 2 * (k - a) = (k + 1) ^ 2 + a ^ 2 := by
    zify [hka]; ring
  omega

private lemma sq_rebalance_strict {a b : ℕ} (hab : a + 1 < b) :
    (a + 1) ^ 2 + (b - 1) ^ 2 + 2 ≤ a ^ 2 + b ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
  have hka : a + 1 ≤ k := by omega
  have h1 : (a + 1) ^ 2 + k ^ 2 + 2 + 2 * (k - (a + 1)) = a ^ 2 + (k + 1) ^ 2 := by
    zify [hka]; ring
  omega

private lemma sq_rebalance_two_strict {a b c d : ℕ} (hab : a < b) (hcd : d ≤ c) (hc1 : 1 ≤ c)
    (hsum : 3 ≤ (b - a) + (c - d)) :
    (a + 1) ^ 2 + (c - 1) ^ 2 + ((b - 1) ^ 2 + (d + 1) ^ 2) + 2 ≤
      a ^ 2 + c ^ 2 + (b ^ 2 + d ^ 2) := by
  have hb1 : 1 ≤ b := by omega
  have hid : (((a : ℤ) + 1) ^ 2 + ((c : ℤ) - 1) ^ 2 + (((b : ℤ) - 1) ^ 2 + ((d : ℤ) + 1) ^ 2)) +
      2 * (((b : ℤ) - a) + ((c : ℤ) - d) - 2) =
      (a : ℤ) ^ 2 + (c : ℤ) ^ 2 + ((b : ℤ) ^ 2 + (d : ℤ) ^ 2) := by ring
  have hge : (6 : ℤ) ≤ 2 * (((b : ℤ) - a) + ((c : ℤ) - d)) := by omega
  have hle_int : ((a : ℤ) + 1) ^ 2 + ((c : ℤ) - 1) ^ 2 +
      (((b : ℤ) - 1) ^ 2 + ((d : ℤ) + 1) ^ 2) + 2 ≤
      (a : ℤ) ^ 2 + (c : ℤ) ^ 2 + ((b : ℤ) ^ 2 + (d : ℤ) ^ 2) := by linarith
  zify [hb1, hc1]
  exact hle_int

private lemma abs_add_le_max_of_opp {x₁ x₂ : ℤ}
    (h : (0 ≤ x₁ ∧ x₂ ≤ 0) ∨ (x₁ ≤ 0 ∧ 0 ≤ x₂) ∨ x₁ = 0) :
    |x₁ + x₂| ≤ max |x₁| |x₂| := by
  rcases le_total |x₁| |x₂| with hm | hm
  · rw [max_eq_right hm]
    rcases abs_cases x₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases x₂ with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rw [abs_le] <;> omega
  · rw [max_eq_left hm]
    rcases abs_cases x₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases x₂ with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rw [abs_le] <;> omega

/-- **Claim (`claim1`, `main-journal.tex:190-193`)**: in any base partition `B` minimizing
`(Φ, Ψ, Ξ)` lexicographically for disjoint sets `S₁, S₂`, if `|S₁ ∩ B j| > |S₁ ∩ B j'|`, then
`|S₂ ∩ B j| ≤ |S₂ ∩ B j'|`. -/
theorem lexMin_two_equitable_claim [Fintype ι] [M.RankFinite] {S₁ S₂ : Set α}
    (hSS : Disjoint S₁ S₂) {B : ι → Set α} (hlex : IsLexMinTwoSet M S₁ S₂ B) {j j' : ι}
    (hgt : (B j' ∩ S₁).ncard < (B j ∩ S₁).ncard) :
    (B j ∩ S₂).ncard ≤ (B j' ∩ S₂).ncard := by
  classical
  obtain ⟨hB, hmin⟩ := hlex
  by_contra hgt₂
  have hlt₂ : (B j' ∩ S₂).ncard < (B j ∩ S₂).ncard := by omega
  have hjj' : j ≠ j' := fun heq ↦ by subst heq; omega
  set a := (B j' ∩ S₁).ncard
  set b := (B j ∩ S₁).ncard
  set c := (B j' ∩ S₂).ncard
  set d := (B j ∩ S₂).ncard
  let S₃ : Set α := (B j ∪ B j') \ (S₁ ∪ S₂)
  have hcard_S₃ : ∀ {k : ι}, B k ⊆ B j ∪ B j' →
      (B k ∩ S₃).ncard + (B k ∩ S₁).ncard + (B k ∩ S₂).ncard = M.rank := fun {k} hsub ↦ by
    have heq : B k ∩ S₃ = B k \ (B k ∩ (S₁ ∪ S₂)) := by
      ext e; simp only [S₃, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union]
      exact ⟨fun ⟨hek, _, hn⟩ ↦ ⟨hek, fun ⟨_, h12⟩ ↦ hn h12⟩,
        fun ⟨hek, hn⟩ ↦ ⟨hek, hsub hek, fun h12 ↦ hn ⟨hek, h12⟩⟩⟩
    have hs := Set.ncard_sdiff_add_ncard_of_subset
      (Set.inter_subset_left : B k ∩ (S₁ ∪ S₂) ⊆ B k) (hB.part_finite k)
    rw [← heq, (hB.isBase k).ncard_eq_rank,
      ncard_inter_union_disjoint (hB.part_finite k) hSS] at hs
    omega
  have hS₃j := hcard_S₃ (k := j) Set.subset_union_left
  have hS₃j' := hcard_S₃ (k := j') Set.subset_union_right
  have hS₃_lt : (B j ∩ S₃).ncard < (B j' ∩ S₃).ncard := by omega
  obtain ⟨t, ht, X, hX⟩ :=
    exists_isTExchangeableSet (hB.isBase j) (hB.isBase j') (hB.disjoint_of_ne hjj') hS₃_lt
  let B' : ι → Set α := fun m ↦
    if m = j then symmDiff (B j) X else if m = j' then symmDiff (B j') X else B m
  have hB' : IsBasePartition M B' := hB.update_pair hjj' hX.isExchangeableSet
  have ht_union : t ∈ S₁ ∪ S₂ := by
    by_contra hn
    exact ht.2 ⟨Or.inl ht.1, hn⟩
  have hdisj_S₃_1 : Disjoint S₃ S₁ :=
    Set.disjoint_left.mpr fun _ h h1 ↦ h.2 (Or.inl h1)
  have hdisj_S₃_2 : Disjoint S₃ S₂ :=
    Set.disjoint_left.mpr fun _ h h2 ↦ h.2 (Or.inr h2)
  have hdisj_S₃_12 : Disjoint S₃ (S₁ ∪ S₂) :=
    Set.disjoint_left.mpr fun _ h h12 ↦ h.2 h12
  have hc_12 := hX.ncard_symmDiff_disjoint_of_mem (hB.isBase j) (hB.isBase j')
    (hB.disjoint_of_ne hjj') ht hdisj_S₃_12 ht_union
  have hphi_upd := sum_comp_pair_update hjj' B (symmDiff (B j) X) (symmDiff (B j') X)
    (fun Z ↦ (Z ∩ S₁).ncard ^ 2 + (Z ∩ S₂).ncard ^ 2)
  change potentialPhi S₁ S₂ B' + ((b ^ 2 + d ^ 2) + (a ^ 2 + c ^ 2)) =
    potentialPhi S₁ S₂ B + (((symmDiff (B j) X ∩ S₁).ncard ^ 2 +
      (symmDiff (B j) X ∩ S₂).ncard ^ 2) +
      ((symmDiff (B j') X ∩ S₁).ncard ^ 2 + (symmDiff (B j') X ∩ S₂).ncard ^ 2)) at hphi_upd
  have hpsi_upd := sum_comp_pair_update hjj' B (symmDiff (B j) X) (symmDiff (B j') X)
    (fun Z ↦ (Z ∩ (S₁ ∪ S₂)).ncard ^ 2)
  have hu_j : (B j ∩ (S₁ ∪ S₂)).ncard = b + d := ncard_inter_union_disjoint (hB.part_finite j) hSS
  have hu_j' : (B j' ∩ (S₁ ∪ S₂)).ncard = a + c :=
    ncard_inter_union_disjoint (hB.part_finite j') hSS
  have hpsi_lt : potentialPsi S₁ S₂ B' < potentialPsi S₁ S₂ B := by
    change potentialPsi S₁ S₂ B' + ((B j ∩ (S₁ ∪ S₂)).ncard ^ 2 + (B j' ∩ (S₁ ∪ S₂)).ncard ^ 2) =
      potentialPsi S₁ S₂ B + ((symmDiff (B j) X ∩ (S₁ ∪ S₂)).ncard ^ 2 +
        (symmDiff (B j') X ∩ (S₁ ∪ S₂)).ncard ^ 2) at hpsi_upd
    have hj_new : (symmDiff (B j) X ∩ (S₁ ∪ S₂)).ncard = b + d - 1 := by
      have := hc_12.1; rw [hu_j] at this; omega
    have hj'_new : (symmDiff (B j') X ∩ (S₁ ∪ S₂)).ncard = a + c + 1 := by
      rw [hc_12.2, hu_j']
    rw [hu_j, hu_j', hj_new, hj'_new] at hpsi_upd
    have hsq := sq_rebalance_strict (by omega : (a + c) + 1 < b + d)
    omega
  have hphi_le : potentialPhi S₁ S₂ B' ≤ potentialPhi S₁ S₂ B := by
    rcases ht_union with ht₁ | ht₂
    · have ht₂' : t ∉ S₂ := Set.disjoint_left.mp hSS ht₁
      have hc1 := hX.ncard_symmDiff_disjoint_of_mem (hB.isBase j) (hB.isBase j')
        (hB.disjoint_of_ne hjj') ht hdisj_S₃_1 ht₁
      have hc2 := hX.ncard_symmDiff_disjoint_of_notMem hdisj_S₃_2 ht₂'
      have h1a : (symmDiff (B j) X ∩ S₁).ncard = b - 1 := by omega
      have h1b : (symmDiff (B j') X ∩ S₁).ncard = a + 1 := hc1.2
      have h2a : (symmDiff (B j) X ∩ S₂).ncard = d := hc2.1
      have h2b : (symmDiff (B j') X ∩ S₂).ncard = c := hc2.2
      rw [h1a, h1b, h2a, h2b] at hphi_upd
      have hsq := sq_rebalance_le hgt
      omega
    · have ht₁' : t ∉ S₁ := Set.disjoint_right.mp hSS ht₂
      have hc1 := hX.ncard_symmDiff_disjoint_of_notMem hdisj_S₃_1 ht₁'
      have hc2 := hX.ncard_symmDiff_disjoint_of_mem (hB.isBase j) (hB.isBase j')
        (hB.disjoint_of_ne hjj') ht hdisj_S₃_2 ht₂
      have h1a : (symmDiff (B j) X ∩ S₁).ncard = b := hc1.1
      have h1b : (symmDiff (B j') X ∩ S₁).ncard = a := hc1.2
      have h2d : (symmDiff (B j) X ∩ S₂).ncard = d - 1 := by omega
      have h2c : (symmDiff (B j') X ∩ S₂).ncard = c + 1 := hc2.2
      rw [h1a, h1b, h2d, h2c] at hphi_upd
      have hsq := sq_rebalance_le hlt₂
      omega
  obtain ⟨hmin_phi, hmin_psi⟩ := hmin B' hB'
  have hphi_eq' : potentialPhi S₁ S₂ B' = potentialPhi S₁ S₂ B := le_antisymm hphi_le hmin_phi
  have := (hmin_psi hphi_eq').1
  omega

private lemma pair_configs_of_two_equitable_bounds [Finite ι] {x y : ι → ℤ}
    (heq3 : ∀ j j', |x j - x j'| ≤ 1)
    (heq2 : ∀ j j', |x j - x j'| + |y j - y j'| ≤ 2)
    (heq1 : ∀ j j', |(x j + y j) - (x j' + y j')| ≤ max |x j - x j'| |y j - y j'|) :
    ∃ h ℓ : ℤ,
      (∀ i, (x i, y i) ∈ ({(h, ℓ), (h, ℓ + 1), (h, ℓ + 2)} : Set (ℤ × ℤ))) ∨
      (∀ i, (x i, y i) ∈ ({(h, ℓ), (h, ℓ + 1), (h + 1, ℓ - 1), (h + 1, ℓ)} : Set (ℤ × ℤ))) := by
  classical
  let _ := Fintype.ofFinite ι
  by_cases hne : Nonempty ι
  · obtain ⟨imin, -, himin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
    set h : ℤ := x imin
    have hx_mem : ∀ i, x i = h ∨ x i = h + 1 := fun i ↦ by
      have hlo : h ≤ x i := himin i (Finset.mem_univ i)
      have hhi := heq3 i imin
      rw [abs_le] at hhi; omega
    let I₁ := Finset.univ.filter fun i ↦ x i = h + 1
    by_cases hI₁ : I₁.Nonempty
    · let I₀ := Finset.univ.filter fun i ↦ x i = h
      have hI₀ : I₀.Nonempty := ⟨imin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      obtain ⟨j₀, hj₀, hj₀_min⟩ := Finset.exists_min_image I₀ y hI₀
      set ℓ : ℤ := y j₀
      obtain ⟨j₁, hj₁⟩ := hI₁
      have hcross : ∀ i₀ ∈ I₀, ∀ i₁ ∈ I₁, y i₀ - 1 ≤ y i₁ ∧ y i₁ ≤ y i₀ := by
        intro i₀ hi₀ i₁ hi₁
        have hx0 : x i₀ = h := (Finset.mem_filter.mp hi₀).2
        have hx1 : x i₁ = h + 1 := (Finset.mem_filter.mp hi₁).2
        have h2 := heq2 i₁ i₀
        have h1 := heq1 i₁ i₀
        rw [hx0, hx1, show h + 1 - h = (1 : ℤ) by ring, abs_one] at h2 h1
        have hy_abs : |y i₁ - y i₀| ≤ 1 := by omega
        have hmax : max (1 : ℤ) |y i₁ - y i₀| = 1 := max_eq_left hy_abs
        rw [hmax] at h1
        rw [abs_le] at hy_abs h1
        omega
      refine ⟨h, ℓ, Or.inr fun i ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      rcases hx_mem i with hxi | hxi
      · have hi₀ : i ∈ I₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
        have hy_lo : ℓ ≤ y i := hj₀_min i hi₀
        have hy_j₁ := (hcross j₀ hj₀ j₁ hj₁).2
        have hy_hi := (hcross i hi₀ j₁ hj₁).1
        have : y i = ℓ ∨ y i = ℓ + 1 := by omega
        rcases this with hyi | hyi <;> [exact Or.inl ⟨hxi, hyi⟩; exact Or.inr (Or.inl ⟨hxi, hyi⟩)]
      · have hi₁ : i ∈ I₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
        have hy_bd := hcross j₀ hj₀ i hi₁
        have : y i = ℓ - 1 ∨ y i = ℓ := by omega
        rcases this with hyi | hyi <;>
          [exact Or.inr (Or.inr (Or.inl ⟨hxi, hyi⟩)); exact Or.inr (Or.inr (Or.inr ⟨hxi, hyi⟩))]
    · have hx_all : ∀ i, x i = h := fun i ↦ (hx_mem i).resolve_right fun h1 ↦
        hI₁ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩⟩
      obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
      set ℓ : ℤ := y j₀
      refine ⟨h, ℓ, Or.inl fun i ↦ ?_⟩
      have hlo : ℓ ≤ y i := hj₀ i (Finset.mem_univ i)
      have h2 := heq2 i j₀
      rw [hx_all i, hx_all j₀, sub_self, abs_zero, zero_add, abs_le] at h2
      have : y i = ℓ ∨ y i = ℓ + 1 ∨ y i = ℓ + 2 := by omega
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, hx_all i, true_and]
      exact this
  · rw [not_nonempty_iff] at hne
    exact ⟨0, 0, Or.inl fun i ↦ hne.elim i⟩

/-- **Theorem (`thm:two-equitable`, `main-journal.tex:169-180`)**: if `M.E` can be partitioned into
`|ι|` disjoint bases of a finite-rank matroid `M`, then for any disjoint sets `S₁, S₂`, there
exists a base partition `B : ι → Set α` of `M` satisfying `(eq3)`, `(eq2)`, `(eq1)`, and the
four-point / three-point integer pair-configuration classification. -/
theorem exists_two_equitable_isBasePartition [Finite ι] [M.RankFinite]
    (hpart : ∃ B₀ : ι → Set α, IsBasePartition M B₀) {S₁ S₂ : Set α} (hSS : Disjoint S₁ S₂) :
    ∃ B : ι → Set α, IsBasePartition M B ∧
      (∀ j j', |((S₁ ∩ B j).ncard : ℤ) - ((S₁ ∩ B j').ncard : ℤ)| ≤ 1) ∧
      (∀ j j', |((S₁ ∩ B j).ncard : ℤ) - ((S₁ ∩ B j').ncard : ℤ)| +
        |((S₂ ∩ B j).ncard : ℤ) - ((S₂ ∩ B j').ncard : ℤ)| ≤ 2) ∧
      (∀ j j', |(((S₁ ∪ S₂) ∩ B j).ncard : ℤ) - (((S₁ ∪ S₂) ∩ B j').ncard : ℤ)| ≤
        max |((S₁ ∩ B j).ncard : ℤ) - ((S₁ ∩ B j').ncard : ℤ)|
          |((S₂ ∩ B j).ncard : ℤ) - ((S₂ ∩ B j').ncard : ℤ)|) ∧
      ∃ h ℓ : ℤ,
        (∀ i, (((B i ∩ S₁).ncard : ℤ), ((B i ∩ S₂).ncard : ℤ)) ∈
          ({(h, ℓ), (h, ℓ + 1), (h, ℓ + 2)} : Set (ℤ × ℤ))) ∨
        (∀ i, (((B i ∩ S₁).ncard : ℤ), ((B i ∩ S₂).ncard : ℤ)) ∈
          ({(h, ℓ), (h, ℓ + 1), (h + 1, ℓ - 1), (h + 1, ℓ)} : Set (ℤ × ℤ))) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨B, hlex⟩ := exists_isLexMinTwoSet hpart S₁ S₂
  have hB : IsBasePartition M B := hlex.1
  have hcomm1 : ∀ j, (S₁ ∩ B j).ncard = (B j ∩ S₁).ncard := fun j ↦ by rw [Set.inter_comm]
  have hcomm2 : ∀ j, (S₂ ∩ B j).ncard = (B j ∩ S₂).ncard := fun j ↦ by rw [Set.inter_comm]
  have hcomm12 : ∀ j, ((S₁ ∪ S₂) ∩ B j).ncard = (B j ∩ S₁).ncard + (B j ∩ S₂).ncard := fun j ↦ by
    rw [Set.inter_comm, ncard_inter_union_disjoint (hB.part_finite j) hSS]
  -- (eq1): follows directly from Claim `lexMin_two_equitable_claim`.
  have heq1 : ∀ j j', |(((S₁ ∪ S₂) ∩ B j).ncard : ℤ) - (((S₁ ∪ S₂) ∩ B j').ncard : ℤ)| ≤
      max |((S₁ ∩ B j).ncard : ℤ) - ((S₁ ∩ B j').ncard : ℤ)|
        |((S₂ ∩ B j).ncard : ℤ) - ((S₂ ∩ B j').ncard : ℤ)| := by
    intro j j'
    rw [hcomm12 j, hcomm12 j', hcomm1 j, hcomm1 j', hcomm2 j, hcomm2 j']
    push_cast
    set x₁ : ℤ := ((B j ∩ S₁).ncard : ℤ) - ((B j' ∩ S₁).ncard : ℤ)
    set x₂ : ℤ := ((B j ∩ S₂).ncard : ℤ) - ((B j' ∩ S₂).ncard : ℤ)
    have hopp : (0 ≤ x₁ ∧ x₂ ≤ 0) ∨ (x₁ ≤ 0 ∧ 0 ≤ x₂) ∨ x₁ = 0 := by
      rcases lt_trichotomy (B j' ∩ S₁).ncard (B j ∩ S₁).ncard with hlt | heq | hgt
      · have := lexMin_two_equitable_claim hSS hlex hlt; exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr (by omega))
      · have := lexMin_two_equitable_claim hSS hlex hgt; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    have heq_lhs : (((B j ∩ S₁).ncard : ℤ) + ((B j ∩ S₂).ncard : ℤ)) -
        (((B j' ∩ S₁).ncard : ℤ) + ((B j' ∩ S₂).ncard : ℤ)) = x₁ + x₂ := by ring
    rw [heq_lhs]
    exact abs_add_le_max_of_opp hopp
  -- Helper for exchanging from `B j'` into `B j` on `S₁` or `S₂`.
  have heq3_half : ∀ j j', (B j ∩ S₁).ncard ≤ (B j' ∩ S₁).ncard + 1 := by
    intro j j'
    by_contra hgt
    have hjj' : j' ≠ j := fun heq ↦ by subst heq; omega
    set a := (B j' ∩ S₁).ncard
    set b := (B j ∩ S₁).ncard
    set c := (B j' ∩ S₂).ncard
    set d := (B j ∩ S₂).ncard
    have hcd : d ≤ c := lexMin_two_equitable_claim hSS hlex (by omega : a < b)
    obtain ⟨t, ht, X, hX⟩ := exists_isTExchangeableSet (hB.isBase j') (hB.isBase j)
      (hB.disjoint_of_ne hjj') (by omega : a < b)
    let B' : ι → Set α := fun m ↦
      if m = j' then symmDiff (B j') X else if m = j then symmDiff (B j) X else B m
    have hB' : IsBasePartition M B' := hB.update_pair hjj' hX.isExchangeableSet
    have hc1_left := hX.ncard_symmDiff_left_inter (hB.isBase j') (hB.isBase j)
      (hB.disjoint_of_ne hjj') ht
    have hc1_right := hX.ncard_symmDiff_right_inter (hB.isBase j') (hB.isBase j)
      (hB.disjoint_of_ne hjj') ht
    have hphi_upd := sum_comp_pair_update hjj' B (symmDiff (B j') X) (symmDiff (B j) X)
      (fun Z ↦ (Z ∩ S₁).ncard ^ 2 + (Z ∩ S₂).ncard ^ 2)
    change potentialPhi S₁ S₂ B' + ((a ^ 2 + c ^ 2) + (b ^ 2 + d ^ 2)) =
      potentialPhi S₁ S₂ B + (((symmDiff (B j') X ∩ S₁).ncard ^ 2 +
        (symmDiff (B j') X ∩ S₂).ncard ^ 2) +
        ((symmDiff (B j) X ∩ S₁).ncard ^ 2 + (symmDiff (B j) X ∩ S₂).ncard ^ 2)) at hphi_upd
    have ha_new : (symmDiff (B j') X ∩ S₁).ncard = a + 1 := hc1_left
    have hb_new : (symmDiff (B j) X ∩ S₁).ncard = b - 1 := by omega
    obtain ⟨hmin_phi, hmin_rest⟩ := hlex.2 B' hB'
    by_cases ht2 : t ∈ S₂
    · have hc2 := hX.ncard_symmDiff_disjoint_of_mem (hB.isBase j') (hB.isBase j)
        (hB.disjoint_of_ne hjj') ht hSS ht2
      have hc1_pos : 1 ≤ c := by have := hc2.1; omega
      have hc_new : (symmDiff (B j') X ∩ S₂).ncard = c - 1 := by have := hc2.1; omega
      have hd_new : (symmDiff (B j) X ∩ S₂).ncard = d + 1 := hc2.2
      rw [ha_new, hb_new, hc_new, hd_new] at hphi_upd
      by_cases hstrict : 2 < (b - a) + (c - d)
      · have hsq := sq_rebalance_two_strict (by omega : a < b) hcd hc1_pos (by omega)
        omega
      · have hba2 : b = a + 2 := by omega
        have hcd0 : c = d := by omega
        have hphi_eq' : potentialPhi S₁ S₂ B' = potentialPhi S₁ S₂ B := by
          rw [hba2, hcd0, show a + 2 - 1 = a + 1 by omega] at hphi_upd
          have hsq : (a + 1) ^ 2 + (d - 1) ^ 2 + ((a + 1) ^ 2 + (d + 1) ^ 2) =
              a ^ 2 + d ^ 2 + ((a + 2) ^ 2 + d ^ 2) := by
            have hd1 : 1 ≤ d := by omega
            zify [hd1]; ring
          omega
        have hpsi_eq' : potentialPsi S₁ S₂ B' = potentialPsi S₁ S₂ B := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases h1 : m = j'
          · subst h1; simp only [B', ↓reduceIte]
            rw [ncard_inter_union_disjoint hX.isExchangeableSet.symmDiff_left.finite hSS,
              ncard_inter_union_disjoint (hB.part_finite m) hSS, ha_new, hc_new]
            change ((a + 1) + (c - 1)) ^ 2 = (a + c) ^ 2
            congr 1; omega
          · by_cases h2 : m = j
            · subst h2; simp only [B', h1, ↓reduceIte]
              rw [ncard_inter_union_disjoint hX.isExchangeableSet.symmDiff_right.finite hSS,
                ncard_inter_union_disjoint (hB.part_finite m) hSS, hb_new, hd_new]
              change ((b - 1) + (d + 1)) ^ 2 = (b + d) ^ 2
              congr 1; omega
            · simp [B', h1, h2]
        have hxi_upd := sum_comp_pair_update hjj' B (symmDiff (B j') X) (symmDiff (B j) X)
          (fun Z ↦ (Z ∩ S₁).ncard ^ 2)
        change potentialXi S₁ B' + (a ^ 2 + b ^ 2) =
          potentialXi S₁ B + ((symmDiff (B j') X ∩ S₁).ncard ^ 2 +
            (symmDiff (B j) X ∩ S₁).ncard ^ 2) at hxi_upd
        rw [ha_new, hb_new, hba2, show a + 2 - 1 = a + 1 by omega] at hxi_upd
        have hmin_xi := (hmin_rest hphi_eq').2 hpsi_eq'
        have hsq : (a + 1) ^ 2 + (a + 1) ^ 2 + 2 = a ^ 2 + (a + 2) ^ 2 := by ring
        omega
    · have hc2 := hX.ncard_symmDiff_disjoint_of_notMem hSS ht2
      have hc_new : (symmDiff (B j') X ∩ S₂).ncard = c := hc2.1
      have hd_new : (symmDiff (B j) X ∩ S₂).ncard = d := hc2.2
      rw [ha_new, hb_new, hc_new, hd_new] at hphi_upd
      have hsq := sq_rebalance_strict (by omega : a + 1 < b)
      omega
  have heq3 : ∀ j j', |((S₁ ∩ B j).ncard : ℤ) - ((S₁ ∩ B j').ncard : ℤ)| ≤ 1 := fun j j' ↦ by
    rw [hcomm1 j, hcomm1 j', abs_le]
    have h1 := heq3_half j j'; have h2 := heq3_half j' j; omega
  have heq2_half : ∀ j j',
      ((B j ∩ S₂).ncard : ℤ) - ((B j' ∩ S₂).ncard : ℤ) +
        |((B j ∩ S₁).ncard : ℤ) - ((B j' ∩ S₁).ncard : ℤ)| ≤ 2 := by
    intro j j'
    by_contra hgt
    set a := (B j' ∩ S₂).ncard
    set b := (B j ∩ S₂).ncard
    set c := (B j' ∩ S₁).ncard
    set d := (B j ∩ S₁).ncard
    have habs_le : |(d : ℤ) - (c : ℤ)| ≤ 1 := by
      have := heq3 j j'; rwa [hcomm1 j, hcomm1 j'] at this
    rw [abs_le] at habs_le
    have hgt' : ¬ ((b : ℤ) - (a : ℤ) + |(d : ℤ) - (c : ℤ)| ≤ 2) := hgt
    have habs_cases := abs_cases ((d : ℤ) - (c : ℤ))
    have hba2 : a + 2 ≤ b := by rcases habs_cases with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hjj' : j' ≠ j := fun heq ↦ by subst heq; dsimp [a, b] at hba2; omega
    have hcd : d ≤ c := by
      by_contra hdc
      have := lexMin_two_equitable_claim hSS hlex (by omega : c < d)
      omega
    have hsum3 : 3 ≤ (b - a) + (c - d) := by rcases habs_cases with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    obtain ⟨t, ht, X, hX⟩ := exists_isTExchangeableSet (hB.isBase j') (hB.isBase j)
      (hB.disjoint_of_ne hjj') (by omega : a < b)
    let B' : ι → Set α := fun m ↦
      if m = j' then symmDiff (B j') X else if m = j then symmDiff (B j) X else B m
    have hB' : IsBasePartition M B' := hB.update_pair hjj' hX.isExchangeableSet
    have hc2_left := hX.ncard_symmDiff_left_inter (hB.isBase j') (hB.isBase j)
      (hB.disjoint_of_ne hjj') ht
    have hc2_right := hX.ncard_symmDiff_right_inter (hB.isBase j') (hB.isBase j)
      (hB.disjoint_of_ne hjj') ht
    have hphi_upd := sum_comp_pair_update hjj' B (symmDiff (B j') X) (symmDiff (B j) X)
      (fun Z ↦ (Z ∩ S₁).ncard ^ 2 + (Z ∩ S₂).ncard ^ 2)
    change potentialPhi S₁ S₂ B' + ((c ^ 2 + a ^ 2) + (d ^ 2 + b ^ 2)) =
      potentialPhi S₁ S₂ B + (((symmDiff (B j') X ∩ S₁).ncard ^ 2 +
        (symmDiff (B j') X ∩ S₂).ncard ^ 2) +
        ((symmDiff (B j) X ∩ S₁).ncard ^ 2 + (symmDiff (B j) X ∩ S₂).ncard ^ 2)) at hphi_upd
    have ha_new : (symmDiff (B j') X ∩ S₂).ncard = a + 1 := hc2_left
    have hb_new : (symmDiff (B j) X ∩ S₂).ncard = b - 1 := by omega
    have hmin_phi := (hlex.2 B' hB').1
    by_cases ht1 : t ∈ S₁
    · have hc1 := hX.ncard_symmDiff_disjoint_of_mem (hB.isBase j') (hB.isBase j)
        (hB.disjoint_of_ne hjj') ht hSS.symm ht1
      have hc1_pos : 1 ≤ c := by have := hc1.1; omega
      have hc_new : (symmDiff (B j') X ∩ S₁).ncard = c - 1 := by have := hc1.1; omega
      have hd_new : (symmDiff (B j) X ∩ S₁).ncard = d + 1 := hc1.2
      rw [hc_new, hd_new, ha_new, hb_new] at hphi_upd
      have hsq := sq_rebalance_two_strict (by omega : a < b) hcd hc1_pos hsum3
      omega
    · have hc1 := hX.ncard_symmDiff_disjoint_of_notMem hSS.symm ht1
      have hc_new : (symmDiff (B j') X ∩ S₁).ncard = c := hc1.1
      have hd_new : (symmDiff (B j) X ∩ S₁).ncard = d := hc1.2
      rw [hc_new, hd_new, ha_new, hb_new] at hphi_upd
      have hsq := sq_rebalance_strict (by omega : a + 1 < b)
      omega
  have heq2 : ∀ j j', |((S₁ ∩ B j).ncard : ℤ) - ((S₁ ∩ B j').ncard : ℤ)| +
      |((S₂ ∩ B j).ncard : ℤ) - ((S₂ ∩ B j').ncard : ℤ)| ≤ 2 := fun j j' ↦ by
    rw [hcomm1 j, hcomm1 j', hcomm2 j, hcomm2 j']
    have h1 := heq2_half j j'
    have h2 := heq2_half j' j
    rw [abs_sub_comm ((B j' ∩ S₁).ncard : ℤ)] at h2
    rcases abs_cases (((B j ∩ S₂).ncard : ℤ) - ((B j' ∩ S₂).ncard : ℤ)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      omega
  have hcfg := pair_configs_of_two_equitable_bounds
    (x := fun j ↦ ((B j ∩ S₁).ncard : ℤ)) (y := fun j ↦ ((B j ∩ S₂).ncard : ℤ))
    (fun j j' ↦ by simpa [hcomm1] using heq3 j j')
    (fun j j' ↦ by simpa [hcomm1, hcomm2] using heq2 j j')
    (fun j j' ↦ by simpa [hcomm12, hcomm1, hcomm2] using heq1 j j')
  exact ⟨B, hB, heq3, heq2, heq1, hcfg⟩

/-- Specialization of `exists_two_equitable_isBasePartition` to `Fin k`. -/
theorem exists_two_equitable_isBasePartition_fin [M.RankFinite] {k : ℕ}
    (hpart : ∃ B₀ : Fin k → Set α, IsBasePartition M B₀) {S₁ S₂ : Set α} (hSS : Disjoint S₁ S₂) :
    ∃ B : Fin k → Set α, IsBasePartition M B ∧
      (∀ j j', |((S₁ ∩ B j).ncard : ℤ) - ((S₁ ∩ B j').ncard : ℤ)| ≤ 1) ∧
      (∀ j j', |((S₁ ∩ B j).ncard : ℤ) - ((S₁ ∩ B j').ncard : ℤ)| +
        |((S₂ ∩ B j).ncard : ℤ) - ((S₂ ∩ B j').ncard : ℤ)| ≤ 2) ∧
      (∀ j j', |(((S₁ ∪ S₂) ∩ B j).ncard : ℤ) - (((S₁ ∪ S₂) ∩ B j').ncard : ℤ)| ≤
        max |((S₁ ∩ B j).ncard : ℤ) - ((S₁ ∩ B j').ncard : ℤ)|
          |((S₂ ∩ B j).ncard : ℤ) - ((S₂ ∩ B j').ncard : ℤ)|) ∧
      ∃ h ℓ : ℤ,
        (∀ i, (((B i ∩ S₁).ncard : ℤ), ((B i ∩ S₂).ncard : ℤ)) ∈
          ({(h, ℓ), (h, ℓ + 1), (h, ℓ + 2)} : Set (ℤ × ℤ))) ∨
        (∀ i, (((B i ∩ S₁).ncard : ℤ), ((B i ∩ S₂).ncard : ℤ)) ∈
          ({(h, ℓ), (h, ℓ + 1), (h + 1, ℓ - 1), (h + 1, ℓ)} : Set (ℤ × ℤ))) :=
  exists_two_equitable_isBasePartition hpart hSS

/-- **Corollary (`cor:two-equitable`, `prelim-journal.tex:23-30`)**: if `M.E` can be partitioned
into two disjoint bases of a finite-rank matroid `M`, then for any disjoint `S₁, S₂ ⊆ M.E`, there
exist disjoint bases `B₁, B₂` with `B₁ ∪ B₂ = M.E` satisfying all three parity cases (i) odd-odd,
(ii) even-odd, and (iii) even-even. -/
theorem exists_two_equitable_two_bases [M.RankFinite]
    (hpart : ∃ B₁₀ B₂₀, M.IsBase B₁₀ ∧ M.IsBase B₂₀ ∧ Disjoint B₁₀ B₂₀ ∧ B₁₀ ∪ B₂₀ = M.E)
    {S₁ S₂ : Set α} (hS₁E : S₁ ⊆ M.E) (hS₂E : S₂ ⊆ M.E) (hSS : Disjoint S₁ S₂) :
    ∃ B₁ B₂, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E ∧
      (Odd S₁.ncard → Odd S₂.ncard →
        (B₁ ∩ S₁).ncard = S₁.ncard / 2 ∧ (B₁ ∩ S₂).ncard = (S₂.ncard + 1) / 2) ∧
      (Even S₁.ncard → Odd S₂.ncard →
        (B₁ ∩ S₁).ncard = S₁.ncard / 2 ∧ (B₁ ∩ S₂).ncard = S₂.ncard / 2) ∧
      (Even S₁.ncard → Even S₂.ncard →
        (B₁ ∩ S₁).ncard = S₁.ncard / 2 ∧
          ((S₂.ncard / 2 : ℕ) : ℤ) - 1 ≤ ((B₁ ∩ S₂).ncard : ℤ) ∧
          ((B₁ ∩ S₂).ncard : ℤ) ≤ ((S₂.ncard / 2 : ℕ) : ℤ) + 1) := by
  obtain ⟨B, hB, heq3, heq2, heq1, _⟩ :=
    exists_two_equitable_isBasePartition_fin (exists_fin2_isBasePartition hpart) hSS
  have hdisj : Disjoint (B 0) (B 1) := hB.disjoint_of_ne (by decide)
  have hun : B 0 ∪ B 1 = M.E := by rw [← hB.iUnion_eq]; ext e; simp [Fin.exists_fin_two]
  have hs1 : (B 0 ∩ S₁).ncard + (B 1 ∩ S₁).ncard = S₁.ncard := by
    simpa [Fin.sum_univ_two, Set.inter_eq_left.mpr hS₁E] using hB.sum_ncard_inter S₁
  have hs2 : (B 0 ∩ S₂).ncard + (B 1 ∩ S₂).ncard = S₂.ncard := by
    simpa [Fin.sum_univ_two, Set.inter_eq_left.mpr hS₂E] using hB.sum_ncard_inter S₂
  have h3 := heq3 0 1; have h2 := heq2 0 1; have h1 := heq1 0 1
  rw [Set.inter_comm S₁ (B 0), Set.inter_comm S₁ (B 1)] at h3 h2 h1
  rw [Set.inter_comm S₂ (B 0), Set.inter_comm S₂ (B 1)] at h2 h1
  rw [Set.inter_comm (S₁ ∪ S₂) (B 0), Set.inter_comm (S₁ ∪ S₂) (B 1),
    ncard_inter_union_disjoint (hB.part_finite 0) hSS,
    ncard_inter_union_disjoint (hB.part_finite 1) hSS] at h1
  push_cast at h1
  have hlin : -1 ≤ ((B 0 ∩ S₁).ncard : ℤ) - ((B 1 ∩ S₁).ncard : ℤ) ∧
      ((B 0 ∩ S₁).ncard : ℤ) - ((B 1 ∩ S₁).ncard : ℤ) ≤ 1 ∧
      -2 ≤ ((B 0 ∩ S₂).ncard : ℤ) - ((B 1 ∩ S₂).ncard : ℤ) ∧
      ((B 0 ∩ S₂).ncard : ℤ) - ((B 1 ∩ S₂).ncard : ℤ) ≤ 2 ∧
      (((B 0 ∩ S₁).ncard < (B 1 ∩ S₁).ncard → (B 1 ∩ S₂).ncard ≤ (B 0 ∩ S₂).ncard) ∧
        ((B 1 ∩ S₁).ncard < (B 0 ∩ S₁).ncard → (B 0 ∩ S₂).ncard ≤ (B 1 ∩ S₂).ncard)) := by
    have h1_or := le_max_iff.mp h1
    rcases abs_cases (((B 0 ∩ S₁).ncard : ℤ) - ((B 1 ∩ S₁).ncard : ℤ)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (((B 0 ∩ S₂).ncard : ℤ) - ((B 1 ∩ S₂).ncard : ℤ)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases ((((B 0 ∩ S₁).ncard : ℤ) + ((B 0 ∩ S₂).ncard : ℤ)) -
        (((B 1 ∩ S₁).ncard : ℤ) + ((B 1 ∩ S₂).ncard : ℤ))) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases h1_or with h1a | h1b <;> omega
  by_cases hswap : (Odd S₁.ncard ∧ Odd S₂.ncard ∧ (B 1 ∩ S₁).ncard < (B 0 ∩ S₁).ncard) ∨
      (Even S₁.ncard ∧ Odd S₂.ncard ∧ (B 1 ∩ S₂).ncard < (B 0 ∩ S₂).ncard)
  · refine ⟨B 1, B 0, hB.isBase 1, hB.isBase 0, hdisj.symm, Set.union_comm _ _ ▸ hun,
      fun ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ ?_, fun ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ ?_, fun ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ ?_⟩
    · have hlt : (B 1 ∩ S₁).ncard < (B 0 ∩ S₁).ncard :=
        hswap.elim (fun h ↦ h.2.2) fun ⟨⟨k, hk⟩, _, _⟩ ↦ by omega
      rw [hm₁] at hs1 ⊢; rw [hm₂] at hs2 ⊢; omega
    · have hlt : (B 1 ∩ S₂).ncard < (B 0 ∩ S₂).ncard :=
        hswap.elim (fun ⟨⟨k, hk⟩, _, _⟩ ↦ by omega) fun h ↦ h.2.2
      rw [hm₁] at hs1 ⊢; rw [hm₂] at hs2 ⊢; omega
    · exfalso; rcases hswap with ⟨⟨k, hk⟩, _, _⟩ | ⟨_, ⟨k, hk⟩, _⟩ <;> omega
  · refine ⟨B 0, B 1, hB.isBase 0, hB.isBase 1, hdisj, hun,
      fun hodd1 hodd2 ↦ ?_, fun hev1 hodd2 ↦ ?_, fun ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ ?_⟩
    · have hle : (B 0 ∩ S₁).ncard ≤ (B 1 ∩ S₁).ncard := by
        by_contra hgt; exact hswap (Or.inl ⟨hodd1, hodd2, by omega⟩)
      obtain ⟨m₁, hm₁⟩ := hodd1; obtain ⟨m₂, hm₂⟩ := hodd2
      rw [hm₁] at hs1 ⊢; rw [hm₂] at hs2 ⊢; omega
    · have hle : (B 0 ∩ S₂).ncard ≤ (B 1 ∩ S₂).ncard := by
        by_contra hgt; exact hswap (Or.inr ⟨hev1, hodd2, by omega⟩)
      obtain ⟨m₁, hm₁⟩ := hev1; obtain ⟨m₂, hm₂⟩ := hodd2
      rw [hm₁] at hs1 ⊢; rw [hm₂] at hs2 ⊢; omega
    · rw [hm₁] at hs1 ⊢; rw [hm₂] at hs2 ⊢; omega

end TwoEquitable

/-! ### 4. Multi-Set Equitability (`ℓ = 1, 2`) and Self-Dual `3`-Part Almost-Fairness -/

section Consequences

variable {α : Type*}

/-- Unconditional `ℓ = 1` case (`prelim-journal.tex:53-55`) of `HasBoundedMultiEquitability` with
bound `b = 1` for any finite matroid `M` and `0 < k`. -/
theorem hasBoundedMultiEquitability_one (M : Matroid α) [M.Finite] {k : ℕ} (hk : 0 < k) :
    M.HasBoundedMultiEquitability k 1 1 := by
  rw [Matroid.hasBoundedMultiEquitability_iff]
  rintro ⟨B₀, hB₀, hd₀, hu₀⟩ S hSE _
  obtain ⟨B, hB, _, hbnds⟩ :=
    exists_equitable_isBasePartition_fin hk ⟨B₀, isBasePartition_iff.mpr ⟨hB₀, hd₀, hu₀⟩⟩ (hSE 0)
  refine ⟨B, hB.isBase, hB.pairwise_disjoint, hB.iUnion_eq, fun i j ↦ ?_⟩
  rw [Fin.eq_zero j]
  obtain ⟨_, _, hfl, hcl⟩ := hbnds i
  have h1 : (⌊((S 0).ncard : ℝ) / (k : ℝ)⌋ : ℝ) ≤ (((B i ∩ S 0).ncard : ℤ) : ℝ) := by
    exact_mod_cast hfl
  have h2 : (((B i ∩ S 0).ncard : ℤ) : ℝ) ≤ (⌈((S 0).ncard : ℝ) / (k : ℝ)⌉ : ℝ) := by
    exact_mod_cast hcl
  have hfl_gt := Int.sub_one_lt_floor (((S 0).ncard : ℝ) / (k : ℝ))
  have hcl_lt := Int.ceil_lt_add_one (((S 0).ncard : ℝ) / (k : ℝ))
  rw [Int.cast_natCast] at h1 h2
  rw [abs_le]
  constructor <;> push_cast <;> linarith

/-- Unconditional `ℓ = 2` case (`prelim-journal.tex:53-55`) of `HasBoundedMultiEquitability` with
bound `b = 2` for any finite matroid `M` and `0 < k`. -/
theorem hasBoundedMultiEquitability_two (M : Matroid α) [M.Finite] {k : ℕ} (hk : 0 < k) :
    M.HasBoundedMultiEquitability k 2 2 := by
  rw [Matroid.hasBoundedMultiEquitability_iff]
  rintro ⟨B₀, hB₀, hd₀, hu₀⟩ S hSE hSdisj
  have hSS : Disjoint (S 0) (S 1) := hSdisj (by decide : (0 : Fin 2) ≠ 1)
  obtain ⟨B, hB, _, heq2, _, _⟩ :=
    exists_two_equitable_isBasePartition_fin ⟨B₀, isBasePartition_iff.mpr ⟨hB₀, hd₀, hu₀⟩⟩ hSS
  refine ⟨B, hB.isBase, hB.pairwise_disjoint, hB.iUnion_eq, fun i j ↦ ?_⟩
  have hsum : ∑ m : Fin k, ((B m ∩ S j).ncard : ℝ) = ((S j).ncard : ℝ) := by
    have hs := hB.sum_ncard_inter (S j)
    rw [Set.inter_eq_left.mpr (hSE j)] at hs
    exact_mod_cast hs
  have hdiff : ∀ m : Fin k, |((B i ∩ S j).ncard : ℝ) - ((B m ∩ S j).ncard : ℝ)| ≤ 2 := fun m ↦ by
    have h2 := heq2 i m
    fin_cases j
    · have h1 : |((S 0 ∩ B i).ncard : ℤ) - ((S 0 ∩ B m).ncard : ℤ)| ≤ 2 :=
        le_trans (le_add_of_nonneg_right (abs_nonneg _)) h2
      rw [Set.inter_comm (S 0) (B i), Set.inter_comm (S 0) (B m)] at h1
      exact_mod_cast h1
    · have h1 : |((S 1 ∩ B i).ncard : ℤ) - ((S 1 ∩ B m).ncard : ℤ)| ≤ 2 :=
        le_trans (le_add_of_nonneg_left (abs_nonneg _)) h2
      rw [Set.inter_comm (S 1) (B i), Set.inter_comm (S 1) (B m)] at h1
      exact_mod_cast h1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlo : ∑ m : Fin k, (((B i ∩ S j).ncard : ℝ) - 2) ≤ ∑ m : Fin k, ((B m ∩ S j).ncard : ℝ) :=
    Finset.sum_le_sum fun m _ ↦ by linarith [(abs_le.mp (hdiff m)).2]
  have hhi : ∑ m : Fin k, ((B m ∩ S j).ncard : ℝ) ≤ ∑ m : Fin k, (((B i ∩ S j).ncard : ℝ) + 2) :=
    Finset.sum_le_sum fun m _ ↦ by linarith [(abs_le.mp (hdiff m)).1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum] at hlo hhi
  have hd1 : ((B i ∩ S j).ncard : ℝ) - 2 ≤ ((S j).ncard : ℝ) / (k : ℝ) :=
    (le_div_iff₀ hk_pos).mpr (by linarith)
  have hd2 : ((S j).ncard : ℝ) / (k : ℝ) ≤ ((B i ∩ S j).ncard : ℝ) + 2 :=
    (div_le_iff₀ hk_pos).mpr (by linarith)
  rw [abs_le]
  constructor <;> push_cast <;> linarith

/-- **Verified self-dual `3`-part case of Conjecture `conj:almost-fair`
(`prelim-journal.tex:183`)**: if `M` is a finite matroid whose ground set is the disjoint union of
two bases, then every `3`-part partition `P : Fin 3 → Set α` of `M.E` admits a common basis `X` of
`M` and its dual `M✶` (in particular, a common independent set) that almost `1/2`-fairly represents
`P`. -/
theorem exists_dual_almostFairRep_three_parts {M : Matroid α} [M.Finite]
    (hpart : ∃ B₁₀ B₂₀, M.IsBase B₁₀ ∧ M.IsBase B₂₀ ∧ Disjoint B₁₀ B₂₀ ∧ B₁₀ ∪ B₂₀ = M.E)
    {P : Fin 3 → Set α} (hPdisj : Pairwise (Disjoint on P)) (hPun : ⋃ i, P i = M.E) :
    ∃ X, M.IsBase X ∧ M✶.IsBase X ∧ M.Indep X ∧ M✶.Indep X ∧ Matroid.IsAlmostFairRep P 2 X := by
  have hPE : ∀ i : Fin 3, P i ⊆ M.E := fun i ↦ hPun ▸ Set.subset_iUnion P i
  obtain ⟨B, hB, heq3, heq2, _, _⟩ :=
    exists_two_equitable_isBasePartition_fin (exists_fin2_isBasePartition hpart)
      (hPdisj (by decide : (0 : Fin 3) ≠ 1))
  have hdual : ∀ j : Fin 2, M✶.IsBase (B j) := fun j ↦ by
    rw [dual_isBase_iff']
    refine ⟨?_, (hB.isBase j).subset_ground⟩
    have hcomp : M.E \ B j = B (1 - j) := by
      rw [← hB.iUnion_eq]; ext e; simp only [Set.mem_sdiff, Set.mem_iUnion, Fin.exists_fin_two]
      fin_cases j
      · exact ⟨fun ⟨he, hn⟩ ↦ he.resolve_left hn,
          fun he1 ↦ ⟨Or.inr he1, Set.disjoint_right.mp (hB.disjoint_of_ne (by decide)) he1⟩⟩
      · exact ⟨fun ⟨he, hn⟩ ↦ he.resolve_right hn,
          fun he0 ↦ ⟨Or.inl he0, Set.disjoint_left.mp (hB.disjoint_of_ne (by decide)) he0⟩⟩
    rw [hcomp]; exact hB.isBase (1 - j)
  have hsum : ∀ i : Fin 3, (P i ∩ B 0).ncard + (P i ∩ B 1).ncard = (P i).ncard := fun i ↦ by
    simpa [Fin.sum_univ_two, Set.inter_eq_left.mpr (hPE i),
      Set.inter_comm (B 0) (P i), Set.inter_comm (B 1) (P i)] using hB.sum_ncard_inter (P i)
  have h0_fair : ∀ j : Fin 2, (((P 0).ncard / 2 : ℕ) : ℤ) - 1 ≤ ((P 0 ∩ B j).ncard : ℤ) := by
    intro j; have h3 := abs_le.mp (heq3 0 1); have hs := hsum 0
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
  have h1_fair : ∀ j : Fin 2, (((P 1).ncard / 2 : ℕ) : ℤ) - 1 ≤ ((P 1 ∩ B j).ncard : ℤ) := by
    intro j
    have h2 : |((P 1 ∩ B 0).ncard : ℤ) - ((P 1 ∩ B 1).ncard : ℤ)| ≤ 2 :=
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) (heq2 0 1)
    rw [abs_le] at h2
    have hs := hsum 1
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
  have h2_choice : (P 2).ncard / 2 ≤ (P 2 ∩ B 0).ncard ∨
      (P 2).ncard / 2 ≤ (P 2 ∩ B 1).ncard := by have hs := hsum 2; omega
  rcases h2_choice with h2_0 | h2_1
  · refine ⟨B 0, hB.isBase 0, hdual 0, (hB.isBase 0).indep, (hdual 0).indep,
      Matroid.isAlmostFairRep_iff.mpr fun i ↦ ?_⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact h0_fair 0
    · exact h1_fair 0
    · omega
  · refine ⟨B 1, hB.isBase 1, hdual 1, (hB.isBase 1).indep, (hdual 1).indep,
      Matroid.isAlmostFairRep_iff.mpr fun i ↦ ?_⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact h0_fair 1
    · exact h1_fair 1
    · omega

end Consequences

/-! ### 5. Tightness Example on `M(K₄)` (`exm:tight`, `main-journal.tex:242-251`) -/

section K4Example

private noncomputable def k4Graph : Graph (Fin 4) (Sym2 (Fin 4)) :=
  Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))

/-- The graphic cycle matroid `M(K₄)` on `Sym2 (Fin 4)` used in Example `exm:tight`. -/
noncomputable def k4CycleMatroid : Matroid (Sym2 (Fin 4)) :=
  k4Graph.cycleMatroid

private lemma k4Graph_isLink {u v : Fin 4} (huv : u ≠ v) :
    k4Graph.IsLink s(u, v) u v := by
  simp [k4Graph, huv]

private lemma k4Graph_connected : k4Graph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, by simp [k4Graph]⟩, fun x y _ _ ↦ ?_⟩
  obtain rfl | hne := eq_or_ne x y
  · exact Graph.Reachable.refl (by simp [k4Graph])
  · exact (k4Graph_isLink hne).reachable

private lemma k4_isBase_path {a b c d : Fin 4} (hnd : [a, b, c, d].Nodup) :
    k4CycleMatroid.IsBase {s(a, b), s(b, c), s(c, d)} := by
  have h1 := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
  obtain ⟨⟨hab, _, _⟩, ⟨hbc, _⟩, hcd, -⟩ := h1
  let B : Set (Sym2 (Fin 4)) := {s(a, b), s(b, c), s(c, d)}
  have hBE : B ⊆ E(k4Graph) := by
    rintro e (rfl | rfl | rfl) <;> exact (k4Graph_isLink (by assumption)).edge_mem
  rw [k4CycleMatroid, k4Graph_connected.cycleMatroid_isBase_iff, Graph.isSpanningTree_def]
  refine ⟨hBE, k4Graph.restrict_isSpanningSubgraph B,
    Graph.isTree_iff_connected_and_ncard_vertexSet_eq.mpr ⟨?_, ?_⟩⟩
  · rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨0, by simp [k4Graph]⟩, fun x y _ _ ↦ ?_⟩
    have hlab : (k4Graph.restrict B).IsLink s(a, b) a b := ⟨mem_insert _ _, k4Graph_isLink hab⟩
    have hlbc : (k4Graph.restrict B).IsLink s(b, c) b c :=
      ⟨mem_insert_of_mem _ (mem_insert _ _), k4Graph_isLink hbc⟩
    have hlcd : (k4Graph.restrict B).IsLink s(c, d) c d :=
      ⟨mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)), k4Graph_isLink hcd⟩
    have hmem : ∀ z : Fin 4, (k4Graph.restrict B).Reachable z a := fun z ↦ by
      have huniv : ([a, b, c, d].toFinset : Finset (Fin 4)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd]; rfl)
      have hz : z ∈ [a, b, c, d] := List.mem_toFinset.mp (huniv ▸ Finset.mem_univ z)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact Graph.Reachable.refl (by simp [k4Graph])
      · exact hlab.symm.reachable
      · exact hlbc.symm.reachable.trans hlab.symm.reachable
      · exact hlcd.symm.reachable.trans (hlbc.symm.reachable.trans hlab.symm.reachable)
    exact (hmem x).trans (hmem y).symm
  · have hne1 : s(a, b) ≠ s(b, c) := by rw [ne_eq, Sym2.eq_iff]; tauto
    have hne2 : s(a, b) ≠ s(c, d) := by rw [ne_eq, Sym2.eq_iff]; tauto
    have hne3 : s(b, c) ≠ s(c, d) := by rw [ne_eq, Sym2.eq_iff]; tauto
    have hEB : E(k4Graph.restrict B) = B := by rw [Graph.edgeSet_restrict, inter_eq_right.mpr hBE]
    rw [show V(k4Graph.restrict B).ncard = 4 by simp [k4Graph], hEB,
      ncard_insert_of_notMem (by simp [hne1, hne2]),
      ncard_insert_of_notMem (by simp [hne3]), ncard_singleton]

private lemma k4_not_indep_triangle {a b c : Fin 4} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    {C : Set (Sym2 (Fin 4))} (hsub : {s(a, b), s(b, c), s(c, a)} ⊆ C) :
    ¬ k4CycleMatroid.Indep C := by
  intro hI; rw [k4CycleMatroid, Graph.cycleMatroid_indep_iff] at hI
  have h₁ : (k4Graph.restrict C).IsLink s(a, b) a b := ⟨hsub (mem_insert _ _), k4Graph_isLink hab⟩
  have h₂ : (k4Graph.restrict C).IsLink s(b, c) b c :=
    ⟨hsub (mem_insert_of_mem _ (mem_insert _ _)), k4Graph_isLink hbc⟩
  have h₃ : (k4Graph.restrict C).IsLink s(c, a) c a :=
    ⟨hsub (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))), k4Graph_isLink hca⟩
  let q : (k4Graph.restrict C).Walk b a :=
    Graph.Walk.cons s(b, c) h₂ (Graph.Walk.cons s(c, a) h₃ Graph.Walk.nil)
  have he_not : s(a, b) ∉ q.edges := by
    simp only [q, Graph.Walk.edges_cons, Graph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, not_or, Sym2.eq_iff]
    exact ⟨by tauto, by tauto⟩
  exact Graph.isForest_def.mp hI.2 (Graph.Walk.cons s(a, b) h₁ q)
    ((Graph.Walk.cons_isCycle_iff s(a, b) h₁ q).mpr
      ⟨by simp [q, Graph.Walk.isPath_def, hbc, hca, hab.symm], he_not⟩)

private lemma mem_pair_choice {x y : Sym2 (Fin 4)} (hxy : x ≠ y) {B₁ B₂ : Set (Sym2 (Fin 4))}
    (hx : x ∈ B₁ ∪ B₂) (hy : y ∈ B₁ ∪ B₂) (hcard : (B₁ ∩ {x, y}).ncard = 1) :
    (x ∈ B₁ ∧ y ∈ B₂) ∨ (y ∈ B₁ ∧ x ∈ B₂) := by
  by_cases hx1 : x ∈ B₁ <;> by_cases hy1 : y ∈ B₁
  · exfalso
    have heq : B₁ ∩ {x, y} = {x, y} := Set.inter_eq_right.mpr
      (Set.insert_subset hx1 (Set.singleton_subset_iff.mpr hy1))
    rw [heq, Set.ncard_pair hxy] at hcard; omega
  · exact Or.inl ⟨hx1, hy.resolve_left hy1⟩
  · exact Or.inr ⟨hy1, hx.resolve_left hx1⟩
  · exfalso
    have h0 : B₁ ∩ {x, y} = ∅ := by
      ext e; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro he1 (rfl | rfl) <;> [exact hx1 he1; exact hy1 he1]
    rw [h0, Set.ncard_empty] at hcard; omega

/-- **Example (`exm:tight`, `main-journal.tex:242-251`)**: in the graphic cycle matroid `M(K₄)`
on `Fin 4` (`1 ↦ 0, 2 ↦ 1, 3 ↦ 2, 4 ↦ 3`), `B₁ = {s(0, 2), s(0, 1), s(1, 3)}` and
`B₂ = {s(0, 3), s(1, 2), s(2, 3)}` partition the ground set into two disjoint bases, whereas for
the disjoint sets `S₁ = {s(0, 1), s(2, 3)}` and `S₂ = {s(0, 2), s(1, 3)}`, no partition of
`k4CycleMatroid.E` into two disjoint bases `(B₁', B₂')` satisfies `|B₁' ∩ S₁| = 1` and
`|B₁' ∩ S₂| = 1`. -/
theorem k4_tight_example :
    let B₁ : Set (Sym2 (Fin 4)) := {s(0, 2), s(0, 1), s(1, 3)}
    let B₂ : Set (Sym2 (Fin 4)) := {s(0, 3), s(1, 2), s(2, 3)}
    let S₁ : Set (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
    let S₂ : Set (Sym2 (Fin 4)) := {s(0, 2), s(1, 3)}
    k4CycleMatroid.IsBase B₁ ∧ k4CycleMatroid.IsBase B₂ ∧
      Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = k4CycleMatroid.E ∧ Disjoint S₁ S₂ ∧
      ¬ ∃ B₁' B₂', k4CycleMatroid.IsBase B₁' ∧ k4CycleMatroid.IsBase B₂' ∧
        Disjoint B₁' B₂' ∧ B₁' ∪ B₂' = k4CycleMatroid.E ∧
        (B₁' ∩ S₁).ncard = 1 ∧ (B₁' ∩ S₂).ncard = 1 := by
  intro B₁ B₂ S₁ S₂
  have hB₁ : k4CycleMatroid.IsBase B₁ := by
    have heq : ({s((2 : Fin 4), 0), s(0, 1), s(1, 3)} : Set (Sym2 (Fin 4))) = B₁ := by
      ext e; simp [B₁, Sym2.eq_swap]
    exact heq ▸ k4_isBase_path (by decide)
  have hB₂ : k4CycleMatroid.IsBase B₂ := by
    have heq : ({s((0 : Fin 4), 3), s(3, 2), s(2, 1)} : Set (Sym2 (Fin 4))) = B₂ := by
      ext e; simp [B₂, Sym2.eq_swap]; tauto
    exact heq ▸ k4_isBase_path (by decide)
  have hdisj : Disjoint B₁ B₂ := by
    rw [Set.disjoint_left]
    rintro e (rfl | rfl | rfl) (h | h | h) <;> revert h <;> decide
  have hun : B₁ ∪ B₂ = k4CycleMatroid.E := by
    refine Subset.antisymm (union_subset hB₁.subset_ground hB₂.subset_ground) fun e he ↦ ?_
    rw [k4CycleMatroid, Graph.cycleMatroid_ground] at he
    rcases Sym2.mk_surjective e with ⟨⟨u, v⟩, rfl⟩
    have huv : u ≠ v := by
      intro h; subst h
      simp [k4Graph] at he
    fin_cases u <;> fin_cases v <;>
      first | exact absurd rfl huv | simp [B₁, B₂, Sym2.eq_swap]
  have hSS : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro e (rfl | rfl) (h | h) <;> revert h <;> decide
  refine ⟨hB₁, hB₂, hdisj, hun, hSS, ?_⟩
  rintro ⟨B₁', B₂', hB₁', hB₂', hdisj', hun', hc1, hc2⟩
  have hmemE : ∀ {u v : Fin 4}, u ≠ v → s(u, v) ∈ B₁' ∪ B₂' := fun huv ↦ by
    rw [hun', k4CycleMatroid, Graph.cycleMatroid_ground]
    exact (k4Graph_isLink huv).edge_mem
  have h1 := mem_pair_choice (by decide : s((0 : Fin 4), 1) ≠ s(2, 3))
    (hmemE (by decide)) (hmemE (by decide)) hc1
  have h2 := mem_pair_choice (by decide : s((0 : Fin 4), 2) ≠ s(1, 3))
    (hmemE (by decide)) (hmemE (by decide)) hc2
  have h12 : s((1 : Fin 4), 2) ∈ B₁' ∨ s((1 : Fin 4), 2) ∈ B₂' := hmemE (by decide)
  have h03 : s((0 : Fin 4), 3) ∈ B₁' ∨ s((0 : Fin 4), 3) ∈ B₂' := hmemE (by decide)
  have htri : ∀ {a b c : Fin 4} {C : Set (Sym2 (Fin 4))}, a ≠ b → b ≠ c → c ≠ a →
      s(a, b) ∈ C → s(b, c) ∈ C → s(c, a) ∈ C → k4CycleMatroid.IsBase C → False :=
    fun hab hbc hca h_ab h_bc h_ca hbase ↦
      k4_not_indep_triangle hab hbc hca
        (Set.insert_subset h_ab (Set.insert_subset h_bc (Set.singleton_subset_iff.mpr h_ca)))
        hbase.indep
  rcases h1 with ⟨h01_1, h23_2⟩ | ⟨h23_1, h01_2⟩ <;>
    rcases h2 with ⟨h02_1, h13_2⟩ | ⟨h13_1, h02_2⟩
  · exact h12.elim
      (fun h ↦ htri (by decide) (by decide) (by decide) h01_1 h (Sym2.eq_swap ▸ h02_1) hB₁')
      (fun h ↦ htri (by decide) (by decide) (by decide) h h23_2 (Sym2.eq_swap ▸ h13_2) hB₂')
  · exact h03.elim
      (fun h ↦ htri (by decide) (by decide) (by decide) h01_1 h13_1 (Sym2.eq_swap ▸ h) hB₁')
      (fun h ↦ htri (by decide) (by decide) (by decide) h02_2 h23_2 (Sym2.eq_swap ▸ h) hB₂')
  · exact h03.elim
      (fun h ↦ htri (by decide) (by decide) (by decide) h02_1 h23_1 (Sym2.eq_swap ▸ h) hB₁')
      (fun h ↦ htri (by decide) (by decide) (by decide) h01_2 h13_2 (Sym2.eq_swap ▸ h) hB₂')
  · exact h12.elim
      (fun h ↦ htri (by decide) (by decide) (by decide) h h23_1 (Sym2.eq_swap ▸ h13_1) hB₁')
      (fun h ↦ htri (by decide) (by decide) (by decide) h01_2 h (Sym2.eq_swap ▸ h02_2) hB₂')

/-- `M(K₄)` is `1`-equitable (`IsEquitable`), yet fails `2`-equitability (`¬ IsLEquitable 2`). -/
theorem k4CycleMatroid_isEquitable_and_not_two_equitable :
    k4CycleMatroid.IsEquitable ∧ ¬ k4CycleMatroid.IsLEquitable 2 := by
  obtain ⟨hB₁, hB₂, hdisj, hun, hSS, hno⟩ := k4_tight_example
  have : Finite E(k4Graph) := Set.toFinite _
  have : k4CycleMatroid.Finite := inferInstanceAs k4Graph.cycleMatroid.Finite
  refine ⟨isEquitable_of_exists_disjoint_isBase ⟨_, _, hB₁, hB₂, hdisj, hun⟩, fun h2 ↦ ?_⟩
  let S : Fin 2 → Set (Sym2 (Fin 4)) := ![{s(0, 1), s(2, 3)}, {s(0, 2), s(1, 3)}]
  have hSdisj : Pairwise (Disjoint on S) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      [exact absurd rfl hij; exact hSS; exact hSS.symm; exact absurd rfl hij]
  obtain ⟨B₁', B₂', hB₁', hB₂', hd', hu', heq⟩ := (Matroid.isLEquitable_iff.mp h2).2 S hSdisj
  have hS0E : S 0 ∩ k4CycleMatroid.E = S 0 := Set.inter_eq_left.mpr (by
    rw [← hun]; rintro e (rfl | rfl) <;> simp)
  have hS1E : S 1 ∩ k4CycleMatroid.E = S 1 := Set.inter_eq_left.mpr (by
    rw [← hun]; rintro e (rfl | rfl) <;> simp)
  have hcS0 : (S 0).ncard = 2 := Set.ncard_pair (by decide)
  have hcS1 : (S 1).ncard = 2 := Set.ncard_pair (by decide)
  have h0 := heq 0; have h1 := heq 1
  rw [hS0E, hcS0] at h0; rw [hS1E, hcS1] at h1
  dsimp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  exact hno ⟨B₁', B₂', hB₁', hB₂', hd', hu', by omega, by omega⟩

end K4Example

end Papers.arxiv_2507_12100

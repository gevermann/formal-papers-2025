module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Ankang Sun, Zunyu Wang, Yu Zhou,
   "Bin Packing and Covering: Pushing the Frontier on the Maximin Share Fairness",
   arXiv:2510.04425, https://arxiv.org/abs/2510.04425. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Maximin Share Fairness in Bin Packing and Covering

This module formalizes Section 2 (`sec:firstpage`) of Bo Li, Ankang Sun, Zunyu Wang, and Yu Zhou,
*Bin Packing and Covering: Pushing the Frontier on the Maximin Share Fairness* (`arXiv:2510.04425`),
reusing `Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation` and `AdditiveValuation`.

## Main definitions

* `FairAllocationInstance`: an instance `(N, M, s)` with `n` agents, `m` indivisible items, and
  agent-specific item sizes `0 < s i j ≤ 1`.
* `CanCover`, `coverVal`, `coverMMS`: bin covering feasibility, valuation `v_i(S)`, and maximin
  share `κ_i` for goods.
* `CanPack`, `packCost`, `packMMS`: bin packing feasibility, cost `c_i(S)`, and maximin share `κ_i`
  for chores.
* `IsCoveringCMMS`, `IsCoveringOMMS`, `IsPackingCMMS`, `IsPackingOMMS`: cardinal and ordinal
  approximate MMS fairness (Definitions 1–4, `def:goods:ordinal`, `def:chores:ordinal`).
* `IsIDO`: identical ordering instances (`s i` antitone for every agent `i`).

## Main results

* `exists_coveringCMMS_of_ido`, `exists_coveringOMMS_of_ido`, `exists_packingCMMS_of_ido`,
  `exists_packingOMMS_of_ido`: Lemma 1 (IDO reduction for bin covering and bin packing).
* `paired_antitone_sum_le_one`: Observation 1 (`obs::cardinal-goods-H`), mirror pairing bound for
  pairable antitone item sequences.
* `exists_prefix_singleton_suffix_paired`: index-exchange refinement isolating singletons as a
  prefix and pairs as a suffix.
-/

public section

namespace Papers.arxiv_2510_04425

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Private Fin-Counting Helpers -/

private theorem card_fin_filter_le {m k : ℕ} (hk : k < m) :
    (Finset.univ.filter fun t : Fin m => t.val ≤ k).card = k + 1 := by
  have hbij : (Finset.univ.filter fun t : Fin m => t.val ≤ k).card =
      (Finset.range (k + 1)).card := by
    refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
    · intro t ht
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 ht).2)
    · intro a _ b _ h
      exact Fin.ext h
    · intro x hx
      have hxk : x ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hx)
      exact ⟨⟨x, lt_of_le_of_lt hxk hk⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxk⟩, rfl⟩
  rw [hbij, Finset.card_range]

private theorem card_fin_filter_ge {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun t : Fin m => k ≤ t.val).card = m - k := by
  have hbij : (Finset.univ.filter fun t : Fin m => k ≤ t.val).card =
      (Finset.range (m - k)).card := by
    refine Finset.card_bij (fun t _ => t.val - k) ?_ ?_ ?_
    · intro t ht
      have hkt := (Finset.mem_filter.1 ht).2
      exact Finset.mem_range.2 (by omega)
    · intro a ha b hb h
      have ha' := (Finset.mem_filter.1 ha).2
      have hb' := (Finset.mem_filter.1 hb).2
      exact Fin.ext (by omega)
    · intro x hx
      have hx' := Finset.mem_range.1 hx
      refine ⟨⟨k + x, by omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
  rw [hbij, Finset.card_range]

private theorem card_fin_filter_gt {m k : ℕ} (hk : k < m) :
    (Finset.univ.filter fun t : Fin m => k < t.val).card = m - (k + 1) := by
  have hEq : (Finset.univ.filter fun t : Fin m => k < t.val) =
      (Finset.univ.filter fun t : Fin m => k + 1 ≤ t.val) := by
    ext t
    simp [Nat.succ_le_iff]
  rw [hEq, card_fin_filter_ge (Nat.succ_le_of_lt hk)]

/-! ### Section 2: Fair Allocation Instances -/

/-- A fair allocation instance `(N, M, s)` with `n` agents (`Fin n`), `m` indivisible items
(`Fin m`), normalized bin capacity `1`, and subjective item sizes `0 < size i j ≤ 1`. -/
@[ext]
structure FairAllocationInstance (n m : ℕ) where
  /-- Subjective size `s_{i, j}` of item `j` for agent `i`. -/
  size : Fin n → Fin m → ℝ
  /-- Every item has strictly positive size for every agent. -/
  size_pos : ∀ (i : Fin n) (j : Fin m), 0 < size i j
  /-- Every item has size at most the normalized bin capacity `1`. -/
  size_le_one : ∀ (i : Fin n) (j : Fin m), size i j ≤ 1

namespace FairAllocationInstance

variable {n m : ℕ} (I : FairAllocationInstance n m)

/-- Every item has nonnegative size for every agent. -/
theorem size_nonneg (i : Fin n) (j : Fin m) : 0 ≤ I.size i j :=
  (I.size_pos i j).le

/-- Canonical `Cslib` nonnegative additive valuation induced by the item sizes. -/
@[expose] def toAdditiveValuation : AdditiveValuation n m ℝ where
  weight := I.size
  weight_nonneg := I.size_nonneg

/-- Total size `s_i(S) = ∑ e ∈ S, s_i(e)` of a bundle `S` to agent `i`. -/
@[expose] def bundleSize (i : Fin n) (S : Finset (Fin m)) : ℝ :=
  I.toAdditiveValuation.bundleVal i S

@[simp] theorem bundleSize_empty (i : Fin n) : I.bundleSize i ∅ = 0 :=
  I.toAdditiveValuation.bundleVal_empty i

@[simp] theorem bundleSize_singleton (i : Fin n) (e : Fin m) :
    I.bundleSize i {e} = I.size i e :=
  I.toAdditiveValuation.bundleVal_singleton i e

theorem bundleSize_eq_sum (i : Fin n) (S : Finset (Fin m)) :
    I.bundleSize i S = ∑ e ∈ S, I.size i e := rfl

theorem bundleSize_nonneg (i : Fin n) (S : Finset (Fin m)) : 0 ≤ I.bundleSize i S :=
  I.toAdditiveValuation.bundleVal_nonneg i S

theorem bundleSize_mono (i : Fin n) {S T : Finset (Fin m)} (hST : S ⊆ T) :
    I.bundleSize i S ≤ I.bundleSize i T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun e _ _ => I.size_nonneg i e

theorem bundleSize_union_of_disjoint (i : Fin n) {S T : Finset (Fin m)} (hST : Disjoint S T) :
    I.bundleSize i (S ∪ T) = I.bundleSize i S + I.bundleSize i T :=
  Finset.sum_union hST

theorem bundleSize_biUnion_of_pairwiseDisjoint {ι : Type*} (i : Fin n) (s : Finset ι)
    (f : ι → Finset (Fin m)) (hf : (s : Set ι).PairwiseDisjoint f) :
    I.bundleSize i (s.biUnion f) = ∑ x ∈ s, I.bundleSize i (f x) :=
  Finset.sum_biUnion hf

theorem bundleSize_le_card (i : Fin n) (S : Finset (Fin m)) :
    I.bundleSize i S ≤ (S.card : ℝ) := by
  calc I.bundleSize i S
      = ∑ e ∈ S, I.size i e := rfl
    _ ≤ ∑ _e ∈ S, (1 : ℝ) := Finset.sum_le_sum fun e _ => I.size_le_one i e
    _ = (S.card : ℝ) := by simp

theorem sum_bundleSize_complete (i : Fin n) {A : BundleAllocation n m} (hA : A.IsComplete) :
    ∑ j : Fin n, I.bundleSize i (A.bundle j) = I.bundleSize i Finset.univ := by
  rw [← I.bundleSize_biUnion_of_pairwiseDisjoint i Finset.univ A.bundle
    (fun a _ b _ hab => A.pairwiseDisjoint hab)]
  congr 1
  exact BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.1 hA

end FairAllocationInstance

/-! ### Bin Covering and Bin Packing Primitives -/

section CoverPack

variable {m : ℕ}

/-- A set of items `S` can cover `k` bins of threshold `α` under size function `s` if there exist
`k` pairwise disjoint subsets `B 0, …, B (k - 1)` of `S`, each of total size at least `α`.
For `k ≥ 1` and nonnegative `s`, this is equivalent to a `k`-partition of `S`. -/
@[expose] def CanCover (α : ℝ) (s : Fin m → ℝ) (S : Finset (Fin m)) (k : ℕ) : Prop :=
  ∃ B : Fin k → Finset (Fin m),
    (∀ j, B j ⊆ S) ∧ Pairwise (fun a b => Disjoint (B a) (B b)) ∧
    ∀ j, α ≤ ∑ e ∈ B j, s e

/-- A set of items `S` can be packed into `k` bins of capacity `α` under size function `s` if `S`
admits a `k`-partition into pairwise disjoint bins each of total size at most `α`. -/
@[expose] def CanPack (α : ℝ) (s : Fin m → ℝ) (S : Finset (Fin m)) (k : ℕ) : Prop :=
  ∃ B : Fin k → Finset (Fin m),
    (∀ e ∈ S, ∃ j, e ∈ B j) ∧ (∀ j, B j ⊆ S) ∧
    Pairwise (fun a b => Disjoint (B a) (B b)) ∧
    ∀ j, ∑ e ∈ B j, s e ≤ α

theorem canCover_zero (α : ℝ) (s : Fin m → ℝ) (S : Finset (Fin m)) : CanCover α s S 0 :=
  ⟨Fin.elim0, fun j => j.elim0, fun a => a.elim0, fun j => j.elim0⟩

/-- For `k ≥ 1` and nonnegative sizes `s`, `CanCover α s S k` is equivalent to partitioning all of
`S` into `k` pairwise disjoint bundles each of size at least `α`. -/
theorem canCover_iff_partition {α : ℝ} {s : Fin m → ℝ} (hs : ∀ e, 0 ≤ s e)
    {S : Finset (Fin m)} {k : ℕ} (hk : 0 < k) :
    CanCover α s S k ↔
      ∃ B : Fin k → Finset (Fin m),
        Finset.univ.biUnion B = S ∧ Pairwise (fun a b => Disjoint (B a) (B b)) ∧
        ∀ j, α ≤ ∑ e ∈ B j, s e := by
  constructor
  · rintro ⟨B, hsub, hdisj, hval⟩
    let rem : Finset (Fin m) := S \ Finset.univ.biUnion B
    let j0 : Fin k := ⟨0, hk⟩
    let B' : Fin k → Finset (Fin m) := fun j => if j = j0 then B j ∪ rem else B j
    refine ⟨B', ?_, ?_, ?_⟩
    · ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B', rem]
      constructor
      · rintro ⟨j, hj⟩
        split_ifs at hj with hjj
        · rcases Finset.mem_union.1 hj with h1 | h2
          · exact hsub j h1
          · exact (Finset.mem_sdiff.1 h2).1
        · exact hsub j hj
      · intro he
        by_cases hmem : e ∈ Finset.univ.biUnion B
        · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 hmem
          refine ⟨j, ?_⟩
          split_ifs
          · exact Finset.mem_union_left _ hj
          · exact hj
        · exact ⟨j0, by simp [Finset.mem_sdiff, he, hmem]⟩
    · intro a b hab
      simp only [B']
      have hrem_disj : ∀ j, Disjoint (B j) rem := fun j =>
        Finset.disjoint_left.2 fun e he hrem =>
          (Finset.mem_sdiff.1 hrem).2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, he⟩)
      split_ifs with ha hb
      · exact absurd (ha.trans hb.symm) hab
      · exact Finset.disjoint_union_left.2 ⟨hdisj hab, (hrem_disj b).symm⟩
      · exact Finset.disjoint_union_right.2 ⟨hdisj hab, hrem_disj a⟩
      · exact hdisj hab
    · intro j
      simp only [B']
      split_ifs
      · exact (hval j).trans
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun e _ _ => hs e)
      · exact hval j
  · rintro ⟨B, hunion, hdisj, hval⟩
    refine ⟨B, fun j e he => hunion ▸ Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, he⟩,
      hdisj, hval⟩

theorem CanCover.mono_set {α : ℝ} {s : Fin m → ℝ} {S T : Finset (Fin m)} {k : ℕ}
    (h : CanCover α s S k) (hST : S ⊆ T) : CanCover α s T k := by
  rcases h with ⟨B, hsub, hdisj, hval⟩
  exact ⟨B, fun j => (hsub j).trans hST, hdisj, hval⟩

theorem CanCover.mono_alpha {α β : ℝ} {s : Fin m → ℝ} {S : Finset (Fin m)} {k : ℕ}
    (h : CanCover α s S k) (hβα : β ≤ α) : CanCover β s S k := by
  rcases h with ⟨B, hsub, hdisj, hval⟩
  exact ⟨B, hsub, hdisj, fun j => hβα.trans (hval j)⟩

theorem CanCover.mono_k {α : ℝ} {s : Fin m → ℝ} {S : Finset (Fin m)} {k₁ k₂ : ℕ}
    (h : CanCover α s S k₂) (hk : k₁ ≤ k₂) : CanCover α s S k₁ := by
  rcases h with ⟨B, hsub, hdisj, hval⟩
  refine ⟨fun j => B (Fin.castLE hk j), fun j => hsub _, ?_, fun j => hval _⟩
  intro a b hab
  exact hdisj (fun hEq => hab (Fin.castLE_injective hk hEq))

theorem CanCover.mono_size {α : ℝ} {s₁ s₂ : Fin m → ℝ} {S : Finset (Fin m)} {k : ℕ}
    (h : CanCover α s₁ S k) (hs : ∀ e ∈ S, s₁ e ≤ s₂ e) : CanCover α s₂ S k := by
  rcases h with ⟨B, hsub, hdisj, hval⟩
  exact ⟨B, hsub, hdisj, fun j => (hval j).trans
    (Finset.sum_le_sum fun e he => hs e (hsub j he))⟩

theorem CanCover.of_injOn {α : ℝ} {s₁ s₂ : Fin m → ℝ} {S₁ S₂ : Finset (Fin m)} {k : ℕ}
    (h : CanCover α s₁ S₁ k) (φ : Fin m → Fin m)
    (hmaps : ∀ e ∈ S₁, φ e ∈ S₂) (hinj : Set.InjOn φ S₁)
    (hdom : ∀ e ∈ S₁, s₁ e ≤ s₂ (φ e)) : CanCover α s₂ S₂ k := by
  rcases h with ⟨B, hsub, hdisj, hval⟩
  refine ⟨fun j => (B j).image φ, ?_, ?_, ?_⟩
  · intro j x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
    exact hmaps e (hsub j he)
  · intro a b hab
    refine Finset.disjoint_left.2 fun x hxa hxb => ?_
    obtain ⟨ea, hea, rfl⟩ := Finset.mem_image.1 hxa
    obtain ⟨eb, heb, hEq⟩ := Finset.mem_image.1 hxb
    have heab : eb = ea := hinj (hsub b heb) (hsub a hea) hEq
    exact Finset.disjoint_left.1 (hdisj hab) hea (heab ▸ heb)
  · intro j
    have hinj_j : Set.InjOn φ (B j) := hinj.mono (by exact_mod_cast hsub j)
    rw [Finset.sum_image hinj_j]
    exact (hval j).trans (Finset.sum_le_sum fun e he => hdom e (hsub j he))

theorem CanCover.card_le_of_pos {α : ℝ} (hα : 0 < α) {s : Fin m → ℝ} {S : Finset (Fin m)} {k : ℕ}
    (h : CanCover α s S k) : k ≤ S.card := by
  rcases h with ⟨B, hsub, hdisj, hval⟩
  have hne : ∀ j : Fin k, (B j).Nonempty := by
    intro j
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hj := hval j
    rw [hemp, Finset.sum_empty] at hj
    linarith
  have hcard_le : k ≤ (Finset.univ.biUnion B).card := by
    rw [Finset.card_biUnion (fun a _ b _ hab => hdisj hab)]
    calc k = ∑ _j : Fin k, 1 := by simp
      _ ≤ ∑ j : Fin k, (B j).card := Finset.sum_le_sum fun j _ => Finset.card_pos.2 (hne j)
  exact hcard_le.trans (Finset.card_le_card (Finset.biUnion_subset.2 fun j _ => hsub j))

theorem CanCover.mul_le_sum {α : ℝ} {s : Fin m → ℝ} (hs : ∀ e, 0 ≤ s e)
    {S : Finset (Fin m)} {k : ℕ} (h : CanCover α s S k) :
    (k : ℝ) * α ≤ ∑ e ∈ S, s e := by
  rcases h with ⟨B, hsub, hdisj, hval⟩
  calc (k : ℝ) * α
      = ∑ _j : Fin k, α := by simp
    _ ≤ ∑ j : Fin k, ∑ e ∈ B j, s e := Finset.sum_le_sum fun j _ => hval j
    _ = ∑ e ∈ Finset.univ.biUnion B, s e :=
        (Finset.sum_biUnion (fun a _ b _ hab => hdisj hab)).symm
    _ ≤ ∑ e ∈ S, s e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.2 fun j _ => hsub j)
          fun e _ _ => hs e

theorem canCover_union_add {α : ℝ} {s : Fin m → ℝ} {S₁ S₂ : Finset (Fin m)} {k₁ k₂ : ℕ}
    (hdisjS : Disjoint S₁ S₂) (h₁ : CanCover α s S₁ k₁) (h₂ : CanCover α s S₂ k₂) :
    CanCover α s (S₁ ∪ S₂) (k₁ + k₂) := by
  rcases h₁ with ⟨B₁, hsub₁, hdisj₁, hval₁⟩
  rcases h₂ with ⟨B₂, hsub₂, hdisj₂, hval₂⟩
  let B : Fin (k₁ + k₂) → Finset (Fin m) := Fin.addCases B₁ B₂
  refine ⟨B, ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · simpa [B] using (hsub₁ a).trans Finset.subset_union_left
    · simpa [B] using (hsub₂ b).trans Finset.subset_union_right
  · intro a b
    refine Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) a
      <;> refine Fin.addCases (fun b₁ => ?_) (fun b₂ => ?_) b <;> intro hab
    · simp only [B, Fin.addCases_left]
      exact hdisj₁ fun hEq => hab (congrArg (Fin.castAdd k₂) hEq)
    · simp only [B, Fin.addCases_left, Fin.addCases_right]
      exact hdisjS.mono (hsub₁ a₁) (hsub₂ b₂)
    · simp only [B, Fin.addCases_left, Fin.addCases_right]
      exact hdisjS.symm.mono (hsub₂ a₂) (hsub₁ b₁)
    · simp only [B, Fin.addCases_right]
      exact hdisj₂ fun hEq => hab (congrArg (Fin.natAdd k₁) hEq)
  · intro j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · simpa [B] using hval₁ a
    · simpa [B] using hval₂ b

theorem canPack_empty {α : ℝ} (hα : 0 ≤ α) (s : Fin m → ℝ) (k : ℕ) : CanPack α s ∅ k :=
  ⟨fun _ => ∅, fun _ h => (Finset.notMem_empty _ h).elim, fun _ => Finset.Subset.rfl,
    fun _ _ _ => Finset.disjoint_empty_left _, fun _ => by simpa using hα⟩

theorem canPack_of_card {α : ℝ} {s : Fin m → ℝ} {S : Finset (Fin m)}
    (hs : ∀ e ∈ S, s e ≤ α) : CanPack α s S S.card := by
  let eEquiv := S.equivFin
  refine ⟨fun j => {(eEquiv.symm j).1}, ?_, ?_, ?_, ?_⟩
  · intro e he
    refine ⟨eEquiv ⟨e, he⟩, ?_⟩
    simp
  · intro j x hx
    rw [Finset.mem_singleton.1 hx]
    exact (eEquiv.symm j).2
  · intro a b hab
    refine Finset.disjoint_singleton.2 fun hEq => hab ?_
    exact eEquiv.symm.injective (Subtype.ext hEq)
  · intro j
    rw [Finset.sum_singleton]
    exact hs _ (eEquiv.symm j).2

theorem CanPack.mono_k {α : ℝ} (hα : 0 ≤ α) {s : Fin m → ℝ} {S : Finset (Fin m)} {k₁ k₂ : ℕ}
    (h : CanPack α s S k₁) (hk : k₁ ≤ k₂) : CanPack α s S k₂ := by
  rcases h with ⟨B, hcov, hsub, hdisj, hval⟩
  let B' : Fin k₂ → Finset (Fin m) := fun j => if hj : j.val < k₁ then B ⟨j.val, hj⟩ else ∅
  refine ⟨B', ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨j, hj⟩ := hcov e he
    exact ⟨Fin.castLE hk j, by simp [B', j.isLt, hj]⟩
  · intro j
    simp only [B']
    split_ifs
    · exact hsub _
    · exact Finset.empty_subset _
  · intro a b hab
    simp only [B']
    split_ifs with ha hb
    · refine hdisj fun hEq => hab ?_
      have hv : a.val = b.val := congrArg (Fin.val (n := k₁)) hEq
      exact Fin.ext hv
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  · intro j
    simp only [B']
    split_ifs
    · exact hval _
    · simpa using hα

theorem CanPack.mono_set {α : ℝ} {s : Fin m → ℝ} (hs : ∀ e, 0 ≤ s e)
    {S T : Finset (Fin m)} {k : ℕ} (h : CanPack α s T k) (hST : S ⊆ T) : CanPack α s S k := by
  rcases h with ⟨B, hcov, _, hdisj, hval⟩
  refine ⟨fun j => B j ∩ S, ?_, fun j => Finset.inter_subset_right, ?_, ?_⟩
  · intro e he
    obtain ⟨j, hj⟩ := hcov e (hST he)
    exact ⟨j, Finset.mem_inter.2 ⟨hj, he⟩⟩
  · intro a b hab
    exact (hdisj hab).mono Finset.inter_subset_left Finset.inter_subset_left
  · intro j
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
      fun e _ _ => hs e).trans (hval j)

theorem CanPack.mono_alpha {α β : ℝ} {s : Fin m → ℝ} {S : Finset (Fin m)} {k : ℕ}
    (h : CanPack α s S k) (hαβ : α ≤ β) : CanPack β s S k := by
  rcases h with ⟨B, hcov, hsub, hdisj, hval⟩
  exact ⟨B, hcov, hsub, hdisj, fun j => (hval j).trans hαβ⟩

theorem CanPack.mono_size {α : ℝ} {s₁ s₂ : Fin m → ℝ} {S : Finset (Fin m)} {k : ℕ}
    (h : CanPack α s₂ S k) (hs : ∀ e ∈ S, s₁ e ≤ s₂ e) : CanPack α s₁ S k := by
  rcases h with ⟨B, hcov, hsub, hdisj, hval⟩
  exact ⟨B, hcov, hsub, hdisj, fun j =>
    (Finset.sum_le_sum fun e he => hs e (hsub j he)).trans (hval j)⟩

theorem CanPack.of_bijOn {α : ℝ} {s₁ s₂ : Fin m → ℝ} {S₁ S₂ : Finset (Fin m)} {k : ℕ}
    (h : CanPack α s₁ S₁ k) (φ : Fin m → Fin m)
    (hbij : Set.BijOn φ S₁ S₂)
    (hdom : ∀ e ∈ S₁, s₂ (φ e) ≤ s₁ e) : CanPack α s₂ S₂ k := by
  rcases h with ⟨B, hcov, hsub, hdisj, hval⟩
  refine ⟨fun j => (B j).image φ, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨e, he, rfl⟩ := hbij.surjOn hy
    obtain ⟨j, hj⟩ := hcov e he
    exact ⟨j, Finset.mem_image_of_mem φ hj⟩
  · intro j y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
    exact hbij.mapsTo (hsub j he)
  · intro a b hab
    refine Finset.disjoint_left.2 fun y hya hyb => ?_
    obtain ⟨ea, hea, rfl⟩ := Finset.mem_image.1 hya
    obtain ⟨eb, heb, hEq⟩ := Finset.mem_image.1 hyb
    have heab : eb = ea := hbij.injOn (hsub b heb) (hsub a hea) hEq
    exact Finset.disjoint_left.1 (hdisj hab) hea (heab ▸ heb)
  · intro j
    have hinj_j : Set.InjOn φ (B j) := hbij.injOn.mono (by exact_mod_cast hsub j)
    rw [Finset.sum_image hinj_j]
    exact (Finset.sum_le_sum fun e he => hdom e (hsub j he)).trans (hval j)

theorem CanPack.sum_le_mul {α : ℝ} {s : Fin m → ℝ} {S : Finset (Fin m)} {k : ℕ}
    (h : CanPack α s S k) : ∑ e ∈ S, s e ≤ (k : ℝ) * α := by
  rcases h with ⟨B, hcov, hsub, hdisj, hval⟩
  have hunion : Finset.univ.biUnion B = S := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ => hsub j hj, hcov e⟩
  calc ∑ e ∈ S, s e
      = ∑ e ∈ Finset.univ.biUnion B, s e := by rw [hunion]
    _ = ∑ j : Fin k, ∑ e ∈ B j, s e := Finset.sum_biUnion (fun a _ b _ hab => hdisj hab)
    _ ≤ ∑ _j : Fin k, α := Finset.sum_le_sum fun j _ => hval j
    _ = (k : ℝ) * α := by simp

theorem canPack_union_add {α : ℝ} {s : Fin m → ℝ} {S₁ S₂ : Finset (Fin m)} {k₁ k₂ : ℕ}
    (hdisjS : Disjoint S₁ S₂) (h₁ : CanPack α s S₁ k₁) (h₂ : CanPack α s S₂ k₂) :
    CanPack α s (S₁ ∪ S₂) (k₁ + k₂) := by
  rcases h₁ with ⟨B₁, hcov₁, hsub₁, hdisj₁, hval₁⟩
  rcases h₂ with ⟨B₂, hcov₂, hsub₂, hdisj₂, hval₂⟩
  let B : Fin (k₁ + k₂) → Finset (Fin m) := Fin.addCases B₁ B₂
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.1 he with h1 | h2
    · obtain ⟨j, hj⟩ := hcov₁ e h1
      exact ⟨Fin.castAdd k₂ j, by simpa [B] using hj⟩
    · obtain ⟨j, hj⟩ := hcov₂ e h2
      exact ⟨Fin.natAdd k₁ j, by simpa [B] using hj⟩
  · intro j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · simpa [B] using (hsub₁ a).trans Finset.subset_union_left
    · simpa [B] using (hsub₂ b).trans Finset.subset_union_right
  · intro a b
    refine Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) a
      <;> refine Fin.addCases (fun b₁ => ?_) (fun b₂ => ?_) b <;> intro hab
    · simp only [B, Fin.addCases_left]
      exact hdisj₁ fun hEq => hab (congrArg (Fin.castAdd k₂) hEq)
    · simp only [B, Fin.addCases_left, Fin.addCases_right]
      exact hdisjS.mono (hsub₁ a₁) (hsub₂ b₂)
    · simp only [B, Fin.addCases_left, Fin.addCases_right]
      exact hdisjS.symm.mono (hsub₂ a₂) (hsub₁ b₁)
    · simp only [B, Fin.addCases_right]
      exact hdisj₂ fun hEq => hab (congrArg (Fin.natAdd k₁) hEq)
  · intro j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · simpa [B] using hval₁ a
    · simpa [B] using hval₂ b

end CoverPack

/-! ### Bin Covering Valuation, Bin Packing Cost, and Maximin Share -/

namespace FairAllocationInstance

variable {n m : ℕ} (I : FairAllocationInstance n m)

/-- Bin covering valuation `v_i(S)`: maximum number `τ` of unit-capacity bins that can be covered
by pairwise disjoint subsets of `S` under agent `i`'s sizes. -/
noncomputable def coverVal (i : Fin n) (S : Finset (Fin m)) : ℕ := by
  classical
  exact ((Finset.range (S.card + 1)).filter fun τ => CanCover 1 (I.size i) S τ).max'
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos _), canCover_zero 1 (I.size i) S⟩⟩

theorem canCover_coverVal (i : Fin n) (S : Finset (Fin m)) :
    CanCover 1 (I.size i) S (I.coverVal i S) := by
  classical
  unfold coverVal
  exact (Finset.mem_filter.1 (Finset.max'_mem _ _)).2

theorem le_coverVal_iff (i : Fin n) (S : Finset (Fin m)) (k : ℕ) :
    k ≤ I.coverVal i S ↔ CanCover 1 (I.size i) S k := by
  classical
  constructor
  · intro hk
    exact (I.canCover_coverVal i S).mono_k hk
  · intro hk
    have hcard : k ≤ S.card := hk.card_le_of_pos zero_lt_one
    unfold coverVal
    exact Finset.le_max' _ k
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hcard), hk⟩)

theorem coverVal_mono (i : Fin n) {S T : Finset (Fin m)} (hST : S ⊆ T) :
    I.coverVal i S ≤ I.coverVal i T :=
  (I.le_coverVal_iff i T _).2 ((I.canCover_coverVal i S).mono_set hST)

theorem coverVal_le_bundleSize (i : Fin n) (S : Finset (Fin m)) :
    (I.coverVal i S : ℝ) ≤ I.bundleSize i S := by
  rw [bundleSize_eq_sum]
  simpa using (I.canCover_coverVal i S).mul_le_sum (I.size_nonneg i)

theorem coverVal_le_card (i : Fin n) (S : Finset (Fin m)) : I.coverVal i S ≤ S.card :=
  (I.canCover_coverVal i S).card_le_of_pos zero_lt_one

/-- Bin packing cost `c_i(S)`: minimum number `τ` of unit-capacity bins needed to pack all items
in `S` under agent `i`'s sizes. -/
noncomputable def packCost (i : Fin n) (S : Finset (Fin m)) : ℕ := by
  classical
  exact ((Finset.range (S.card + 1)).filter fun τ => CanPack 1 (I.size i) S τ).min'
    ⟨S.card, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self _),
      canPack_of_card fun e _ => I.size_le_one i e⟩⟩

theorem canPack_packCost (i : Fin n) (S : Finset (Fin m)) :
    CanPack 1 (I.size i) S (I.packCost i S) := by
  classical
  unfold packCost
  exact (Finset.mem_filter.1 (Finset.min'_mem _ _)).2

theorem packCost_le_iff (i : Fin n) (S : Finset (Fin m)) (k : ℕ) :
    I.packCost i S ≤ k ↔ CanPack 1 (I.size i) S k := by
  classical
  constructor
  · intro hk
    exact (I.canPack_packCost i S).mono_k zero_le_one hk
  · intro hk
    by_cases hkc : k ≤ S.card
    · unfold packCost
      exact Finset.min'_le _ k
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hkc), hk⟩)
    · have hle : I.packCost i S ≤ S.card := by
        unfold packCost
        exact Finset.min'_le _ S.card (Finset.mem_filter.2
          ⟨Finset.mem_range.2 (Nat.lt_succ_self _), canPack_of_card fun e _ => I.size_le_one i e⟩)
      omega

theorem packCost_mono (i : Fin n) {S T : Finset (Fin m)} (hST : S ⊆ T) :
    I.packCost i S ≤ I.packCost i T :=
  (I.packCost_le_iff i S _).2 ((I.canPack_packCost i T).mono_set (I.size_nonneg i) hST)

theorem bundleSize_le_packCost (i : Fin n) (S : Finset (Fin m)) :
    I.bundleSize i S ≤ (I.packCost i S : ℝ) := by
  rw [bundleSize_eq_sum]
  simpa using (I.canPack_packCost i S).sum_le_mul

theorem packCost_le_card (i : Fin n) (S : Finset (Fin m)) : I.packCost i S ≤ S.card :=
  (I.packCost_le_iff i S S.card).2 (canPack_of_card fun e _ => I.size_le_one i e)

theorem packCost_empty (i : Fin n) : I.packCost i ∅ = 0 :=
  Nat.eq_zero_of_le_zero ((I.packCost_le_iff i ∅ 0).2 (canPack_empty zero_le_one (I.size i) 0))

theorem packCost_union_le (i : Fin n) {S T : Finset (Fin m)} (hdisj : Disjoint S T) :
    I.packCost i (S ∪ T) ≤ I.packCost i S + I.packCost i T :=
  (I.packCost_le_iff i (S ∪ T) _).2
    (canPack_union_add hdisj (I.canPack_packCost i S) (I.canPack_packCost i T))

/-- `completeAllocations n m` is nonempty whenever `0 < n`. -/
theorem completeAllocations_nonempty (hn : 0 < n) :
    (BundleAllocation.completeAllocations n m).Nonempty :=
  ⟨BundleAllocation.ofAssignment (fun _ => ⟨0, hn⟩),
    BundleAllocation.mem_completeAllocations_iff.2 (BundleAllocation.isComplete_ofAssignment _)⟩

/-- Bin covering maximin share `κ_i = max_{X ∈ Π(M, n)} min_{j ∈ [n]} v_i(X_j)`. -/
noncomputable def coverMMS (hn : 0 < n) (i : Fin n) : ℕ :=
  ((BundleAllocation.completeAllocations n m).image fun X =>
    (Finset.univ.image fun j : Fin n => I.coverVal i (X.bundle j)).min'
      ((Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩).image _)).max'
    ((completeAllocations_nonempty (m := m) hn).image _)

theorem exists_coverMMS_partition (hn : 0 < n) (i : Fin n) :
    ∃ X : BundleAllocation n m,
      X.IsComplete ∧ ∀ j : Fin n, I.coverMMS hn i ≤ I.coverVal i (X.bundle j) := by
  let f : BundleAllocation n m → ℕ := fun X =>
    (Finset.univ.image fun j : Fin n => I.coverVal i (X.bundle j)).min'
      ((Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩).image _)
  have hmem := Finset.max'_mem
    ((BundleAllocation.completeAllocations n m).image f)
    ((completeAllocations_nonempty (m := m) hn).image f)
  obtain ⟨X, hXmem, hXeq⟩ := Finset.mem_image.1 hmem
  refine ⟨X, BundleAllocation.mem_completeAllocations_iff.1 hXmem, fun j => ?_⟩
  change ((BundleAllocation.completeAllocations n m).image f).max' _ ≤ _
  rw [← hXeq]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

theorem le_coverMMS_of_partition (hn : 0 < n) (i : Fin n) {X : BundleAllocation n m}
    (hX : X.IsComplete) {k : ℕ} (hk : ∀ j : Fin n, k ≤ I.coverVal i (X.bundle j)) :
    k ≤ I.coverMMS hn i := by
  let f : BundleAllocation n m → ℕ := fun Y =>
    (Finset.univ.image fun j : Fin n => I.coverVal i (Y.bundle j)).min'
      ((Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩).image _)
  have hmin : k ≤ f X := by
    refine Finset.le_min' _ _ _ fun y hy => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
    exact hk j
  change k ≤ ((BundleAllocation.completeAllocations n m).image f).max' _
  exact hmin.trans (Finset.le_max' _ (f X) (Finset.mem_image_of_mem f
    (BundleAllocation.mem_completeAllocations_iff.2 hX)))

theorem coverMMS_mul_le_totalSize (hn : 0 < n) (i : Fin n) :
    (n : ℝ) * (I.coverMMS hn i : ℝ) ≤ I.bundleSize i Finset.univ := by
  obtain ⟨X, hX, hXval⟩ := I.exists_coverMMS_partition hn i
  rw [← I.sum_bundleSize_complete i hX]
  calc (n : ℝ) * (I.coverMMS hn i : ℝ)
      = ∑ _j : Fin n, (I.coverMMS hn i : ℝ) := by simp
    _ ≤ ∑ j : Fin n, (I.coverVal i (X.bundle j) : ℝ) :=
        Finset.sum_le_sum fun j _ => Nat.cast_le.2 (hXval j)
    _ ≤ ∑ j : Fin n, I.bundleSize i (X.bundle j) :=
        Finset.sum_le_sum fun j _ => I.coverVal_le_bundleSize i (X.bundle j)

/-- Bin packing maximin share `κ_i = min_{X ∈ Π(M, n)} max_{j ∈ [n]} c_i(X_j)`. -/
noncomputable def packMMS (hn : 0 < n) (i : Fin n) : ℕ :=
  ((BundleAllocation.completeAllocations n m).image fun X =>
    (Finset.univ.image fun j : Fin n => I.packCost i (X.bundle j)).max'
      ((Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩).image _)).min'
    ((completeAllocations_nonempty (m := m) hn).image _)

theorem exists_packMMS_partition (hn : 0 < n) (i : Fin n) :
    ∃ X : BundleAllocation n m,
      X.IsComplete ∧ ∀ j : Fin n, I.packCost i (X.bundle j) ≤ I.packMMS hn i := by
  let f : BundleAllocation n m → ℕ := fun X =>
    (Finset.univ.image fun j : Fin n => I.packCost i (X.bundle j)).max'
      ((Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩).image _)
  have hmem := Finset.min'_mem
    ((BundleAllocation.completeAllocations n m).image f)
    ((completeAllocations_nonempty (m := m) hn).image f)
  obtain ⟨X, hXmem, hXeq⟩ := Finset.mem_image.1 hmem
  refine ⟨X, BundleAllocation.mem_completeAllocations_iff.1 hXmem, fun j => ?_⟩
  change _ ≤ ((BundleAllocation.completeAllocations n m).image f).min' _
  rw [← hXeq]
  exact Finset.le_max' _ (I.packCost i (X.bundle j))
    (Finset.mem_image_of_mem (fun j' : Fin n => I.packCost i (X.bundle j')) (Finset.mem_univ j))

theorem packMMS_le_of_partition (hn : 0 < n) (i : Fin n) {X : BundleAllocation n m}
    (hX : X.IsComplete) {k : ℕ} (hk : ∀ j : Fin n, I.packCost i (X.bundle j) ≤ k) :
    I.packMMS hn i ≤ k := by
  let f : BundleAllocation n m → ℕ := fun Y =>
    (Finset.univ.image fun j : Fin n => I.packCost i (Y.bundle j)).max'
      ((Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩).image _)
  have hmax : f X ≤ k := by
    refine Finset.max'_le _ _ _ fun y hy => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
    exact hk j
  change ((BundleAllocation.completeAllocations n m).image f).min' _ ≤ k
  exact (Finset.min'_le _ (f X) (Finset.mem_image_of_mem f
    (BundleAllocation.mem_completeAllocations_iff.2 hX))).trans hmax

theorem totalSize_le_packMMS_mul (hn : 0 < n) (i : Fin n) :
    I.bundleSize i Finset.univ ≤ (n : ℝ) * (I.packMMS hn i : ℝ) := by
  obtain ⟨X, hX, hXval⟩ := I.exists_packMMS_partition hn i
  rw [← I.sum_bundleSize_complete i hX]
  calc ∑ j : Fin n, I.bundleSize i (X.bundle j)
      ≤ ∑ j : Fin n, (I.packCost i (X.bundle j) : ℝ) :=
        Finset.sum_le_sum fun j _ => I.bundleSize_le_packCost i (X.bundle j)
    _ ≤ ∑ _j : Fin n, (I.packMMS hn i : ℝ) :=
        Finset.sum_le_sum fun j _ => Nat.cast_le.2 (hXval j)
    _ = (n : ℝ) * (I.packMMS hn i : ℝ) := by simp

theorem packCost_univ_le_packMMS_mul (hn : 0 < n) (i : Fin n) :
    I.packCost i Finset.univ ≤ n * I.packMMS hn i := by
  obtain ⟨X, hX, hXval⟩ := I.exists_packMMS_partition hn i
  have hunion : Finset.univ.biUnion X.bundle = (Finset.univ : Finset (Fin m)) :=
    BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.1 hX
  rw [← hunion]
  have hsub : ∀ s : Finset (Fin n),
      I.packCost i (s.biUnion X.bundle) ≤ ∑ j ∈ s, I.packCost i (X.bundle j) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp [I.packCost_empty]
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hdisj : Disjoint (X.bundle a) (s.biUnion X.bundle) := by
        refine Finset.disjoint_left.2 fun e hea heb => ?_
        obtain ⟨b, hb, heb'⟩ := Finset.mem_biUnion.1 heb
        exact Finset.disjoint_left.1
          (X.pairwiseDisjoint (show a ≠ b from fun hEq => ha (hEq ▸ hb))) hea heb'
      exact (I.packCost_union_le i hdisj).trans (Nat.add_le_add_left ih _)
  calc I.packCost i (Finset.univ.biUnion X.bundle)
      ≤ ∑ j : Fin n, I.packCost i (X.bundle j) := hsub Finset.univ
    _ ≤ ∑ _j : Fin n, I.packMMS hn i := Finset.sum_le_sum fun j _ => hXval j
    _ = n * I.packMMS hn i := by simp

/-! ### Definitions 1–4: Cardinal and Ordinal Approximate MMS Fairness -/

/-- **Definition 1** (`main.tex:250-256`): an allocation `A` is `α`-cardinal-approximate MMS fair
(`α`-CMMS) for the bin covering model if `A` is complete and each agent `i` can cover `κ_i` bins
of size at least `α` using `A.bundle i`. -/
@[expose] def IsCoveringCMMS (hn : 0 < n) (α : ℝ) (A : BundleAllocation n m) : Prop :=
  A.IsComplete ∧ ∀ i : Fin n, CanCover α (I.size i) (A.bundle i) (I.coverMMS hn i)

/-- **Definition 2** (`def:goods:ordinal`, `main.tex:258-262`): an allocation `A` is
`(α, c)`-ordinal-approximate MMS fair (`α`-OMMS with additive loss `c`) for the bin covering model
if `A` is complete and `v_i(A_i) ≥ α * κ_i - c` for every agent `i`. -/
@[expose] def IsCoveringOMMS (hn : 0 < n) (α c : ℝ) (A : BundleAllocation n m) : Prop :=
  A.IsComplete ∧ ∀ i : Fin n, α * (I.coverMMS hn i : ℝ) - c ≤ (I.coverVal i (A.bundle i) : ℝ)

/-- **Definition 3** (`main.tex:281-287`): an allocation `A` is `α`-cardinal-approximate MMS fair
(`α`-CMMS) for the bin packing model if `A` is complete and each agent `i` can pack `A.bundle i`
into `κ_i` bins of capacity `α`. -/
@[expose] def IsPackingCMMS (hn : 0 < n) (α : ℝ) (A : BundleAllocation n m) : Prop :=
  A.IsComplete ∧ ∀ i : Fin n, CanPack α (I.size i) (A.bundle i) (I.packMMS hn i)

/-- **Definition 4** (`def:chores:ordinal`, `main.tex:289-293`): an allocation `A` is
`(α, c)`-ordinal-approximate MMS fair (`α`-OMMS with additive loss `c`) for the bin packing model
if `A` is complete and `c_i(A_i) ≤ α * κ_i + c` for every agent `i`. -/
@[expose] def IsPackingOMMS (hn : 0 < n) (α c : ℝ) (A : BundleAllocation n m) : Prop :=
  A.IsComplete ∧ ∀ i : Fin n, (I.packCost i (A.bundle i) : ℝ) ≤ α * (I.packMMS hn i : ℝ) + c

/-- An instance is *identical ordering* (IDO) if `s_i(0) ≥ s_i(1) ≥ ⋯ ≥ s_i(m - 1)` for every
agent `i`. -/
@[expose] def IsIDO : Prop :=
  ∀ i : Fin n, Antitone (I.size i)

end FairAllocationInstance

/-! ### Lemma 1: Reduction to Identical Ordering (IDO) Instances -/

section IDOReduction

variable {n m : ℕ}

/-- Permutation sorting agent `i`'s items in non-increasing order of size (`s_i ∘ π` antitone). -/
noncomputable def idoPerm (I : FairAllocationInstance n m) (i : Fin n) : Equiv.Perm (Fin m) :=
  Tuple.sort (fun e : Fin m => OrderDual.toDual (I.size i e))

theorem idoPerm_antitone (I : FairAllocationInstance n m) (i : Fin n) :
    Antitone (fun r : Fin m => I.size i (idoPerm I i r)) := by
  intro a b hab
  exact Tuple.monotone_sort (fun e : Fin m => OrderDual.toDual (I.size i e)) hab

/-- The IDO instance obtained by sorting each agent's item sizes in non-increasing order. -/
noncomputable def idoInstance (I : FairAllocationInstance n m) : FairAllocationInstance n m where
  size i r := I.size i (idoPerm I i r)
  size_pos i r := I.size_pos i (idoPerm I i r)
  size_le_one i r := I.size_le_one i (idoPerm I i r)

theorem idoInstance_size (I : FairAllocationInstance n m) (i : Fin n) (r : Fin m) :
    (idoInstance I).size i r = I.size i (idoPerm I i r) := by rfl

theorem isIDO_idoInstance (I : FairAllocationInstance n m) : (idoInstance I).IsIDO :=
  idoPerm_antitone I

private def permAllocation (π : Equiv.Perm (Fin m)) (X : BundleAllocation n m) :
    BundleAllocation n m where
  bundle j := (X.bundle j).map π.toEmbedding
  pairwiseDisjoint a b hab := by
    refine Finset.disjoint_left.2 fun x hxa hxb => ?_
    obtain ⟨ea, hea, rfl⟩ := Finset.mem_map.1 hxa
    obtain ⟨eb, heb, hEq⟩ := Finset.mem_map.1 hxb
    have heab : eb = ea := π.injective hEq
    exact Finset.disjoint_left.1 (X.pairwiseDisjoint hab) hea (heab ▸ heb)

private theorem isComplete_permAllocation (π : Equiv.Perm (Fin m)) {X : BundleAllocation n m}
    (hX : X.IsComplete) : (permAllocation π X).IsComplete := fun g => by
  obtain ⟨j, hj⟩ := hX (π.symm g)
  exact ⟨j, Finset.mem_map.2 ⟨π.symm g, hj, by simp⟩⟩

theorem coverVal_idoInstance_map (I : FairAllocationInstance n m) (i : Fin n)
    (S : Finset (Fin m)) :
    (idoInstance I).coverVal i S = I.coverVal i (S.map (idoPerm I i).toEmbedding) := by
  apply le_antisymm
  · rw [I.le_coverVal_iff]
    have hcov := (idoInstance I).canCover_coverVal i S
    refine hcov.of_injOn (idoPerm I i) ?_ ?_ ?_
    · intro e he
      exact Finset.mem_map.2 ⟨e, he, rfl⟩
    · intro a _ b _ hEq
      exact (idoPerm I i).injective hEq
    · intro e _
      exact le_rfl
  · rw [(idoInstance I).le_coverVal_iff]
    have hcov := I.canCover_coverVal i (S.map (idoPerm I i).toEmbedding)
    refine hcov.of_injOn (idoPerm I i).symm ?_ ?_ ?_
    · intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hx
      simpa using he
    · intro a _ b _ hEq
      exact (idoPerm I i).symm.injective hEq
    · intro x _
      change I.size i x ≤ I.size i ((idoPerm I i) ((idoPerm I i).symm x))
      simp

theorem packCost_idoInstance_map (I : FairAllocationInstance n m) (i : Fin n)
    (S : Finset (Fin m)) :
    (idoInstance I).packCost i S = I.packCost i (S.map (idoPerm I i).toEmbedding) := by
  apply le_antisymm
  · rw [(idoInstance I).packCost_le_iff]
    have hpk := I.canPack_packCost i (S.map (idoPerm I i).toEmbedding)
    refine hpk.of_bijOn (idoPerm I i).symm ?_ ?_
    · refine ⟨?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hx
        simpa using he
      · intro a _ b _ hEq
        exact (idoPerm I i).symm.injective hEq
      · intro e he
        exact ⟨idoPerm I i e, Finset.mem_map.2 ⟨e, he, rfl⟩, by simp⟩
    · intro x _
      change I.size i ((idoPerm I i) ((idoPerm I i).symm x)) ≤ I.size i x
      simp
  · rw [I.packCost_le_iff]
    have hpk := (idoInstance I).canPack_packCost i S
    refine hpk.of_bijOn (idoPerm I i) ?_ ?_
    · refine ⟨?_, ?_, ?_⟩
      · intro e he
        exact Finset.mem_map.2 ⟨e, he, rfl⟩
      · intro a _ b _ hEq
        exact (idoPerm I i).injective hEq
      · intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hx
        exact ⟨e, he, rfl⟩
    · intro e _
      exact le_rfl

theorem coverMMS_idoInstance (I : FairAllocationInstance n m) (hn : 0 < n) (i : Fin n) :
    (idoInstance I).coverMMS hn i = I.coverMMS hn i := by
  apply le_antisymm
  · obtain ⟨X, hX, hXval⟩ := (idoInstance I).exists_coverMMS_partition hn i
    refine I.le_coverMMS_of_partition hn i (isComplete_permAllocation (idoPerm I i) hX) fun j => ?_
    dsimp only [permAllocation]
    rw [← coverVal_idoInstance_map]
    exact hXval j
  · obtain ⟨X, hX, hXval⟩ := I.exists_coverMMS_partition hn i
    refine (idoInstance I).le_coverMMS_of_partition hn i
      (isComplete_permAllocation (idoPerm I i).symm hX) fun j => ?_
    rw [coverVal_idoInstance_map]
    have hEq : ((permAllocation (idoPerm I i).symm X).bundle j).map (idoPerm I i).toEmbedding =
        X.bundle j := by
      ext e
      simp [permAllocation]
    rw [hEq]
    exact hXval j

theorem packMMS_idoInstance (I : FairAllocationInstance n m) (hn : 0 < n) (i : Fin n) :
    (idoInstance I).packMMS hn i = I.packMMS hn i := by
  apply le_antisymm
  · obtain ⟨X, hX, hXval⟩ := I.exists_packMMS_partition hn i
    refine (idoInstance I).packMMS_le_of_partition hn i
      (isComplete_permAllocation (idoPerm I i).symm hX) fun j => ?_
    rw [packCost_idoInstance_map]
    have hEq : ((permAllocation (idoPerm I i).symm X).bundle j).map (idoPerm I i).toEmbedding =
        X.bundle j := by
      ext e
      simp [permAllocation]
    rw [hEq]
    exact hXval j
  · obtain ⟨X, hX, hXval⟩ := (idoInstance I).exists_packMMS_partition hn i
    refine I.packMMS_le_of_partition hn i (isComplete_permAllocation (idoPerm I i) hX) fun j => ?_
    dsimp only [permAllocation]
    rw [← packCost_idoInstance_map]
    exact hXval j

/-- Sequential greedy-max picking from `r = 0, …, m - 1`: given `owner : Fin m → Fin n`
in the IDO instance, constructs an item permutation `φ : Fin m → Fin m` such that for every rank
`r`, `I.size (owner r) (φ r) ≥ (idoInstance I).size (owner r) r`. -/
private theorem exists_dominating_bijection_goods (I : FairAllocationInstance n m)
    (owner : Fin m → Fin n) :
    ∃ φ : Fin m → Fin m, Function.Bijective φ ∧
      ∀ r : Fin m, (idoInstance I).size (owner r) r ≤ I.size (owner r) (φ r) := by
  classical
  have hbuild : ∀ (k : ℕ) (hk : k ≤ m), ∃ (φ : Fin k → Fin m),
      Function.Injective φ ∧
      ∀ r : Fin k, (idoInstance I).size (owner (Fin.castLE hk r)) (Fin.castLE hk r) ≤
        I.size (owner (Fin.castLE hk r)) (φ r) := by
    intro k hk
    induction k with
    | zero => exact ⟨Fin.elim0, fun a => a.elim0, fun r => r.elim0⟩
    | succ k ih =>
      obtain ⟨φ, hinj, hdom⟩ := ih (Nat.le_of_succ_le hk)
      let used : Finset (Fin m) := Finset.univ.image φ
      let rlast : Fin m := ⟨k, hk⟩
      let i := owner rlast
      let topSet : Finset (Fin m) :=
        (Finset.univ.filter fun t : Fin m => t.val ≤ k).image (idoPerm I i)
      have hcard_top : topSet.card = k + 1 := by
        rw [Finset.card_image_of_injective _ (idoPerm I i).injective, card_fin_filter_le hk]
      have hcard_used : used.card = k := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have hne_inter : (topSet \ used).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have hle := Finset.card_le_card hemp
        omega
      obtain ⟨e, he⟩ := hne_inter
      obtain ⟨he_top, he_not_used⟩ := Finset.mem_sdiff.1 he
      obtain ⟨t, ht_filt, rfl⟩ := Finset.mem_image.1 he_top
      have ht_le : t ≤ rlast := (Finset.mem_filter.1 ht_filt).2
      have hge : (idoInstance I).size i rlast ≤ I.size i (idoPerm I i t) :=
        idoPerm_antitone I i ht_le
      refine ⟨Fin.snoc φ (idoPerm I i t), ?_, ?_⟩
      · intro a b
        refine Fin.lastCases ?_ (fun a' => ?_) a
          <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hEq
        · rfl
        · rw [Fin.snoc_last, Fin.snoc_castSucc] at hEq
          exact (he_not_used (Finset.mem_image.2 ⟨b', Finset.mem_univ _, hEq.symm⟩)).elim
        · rw [Fin.snoc_last, Fin.snoc_castSucc] at hEq
          exact (he_not_used (Finset.mem_image.2 ⟨a', Finset.mem_univ _, hEq⟩)).elim
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hEq
          exact congrArg Fin.castSucc (hinj hEq)
      · intro r
        refine Fin.lastCases ?_ (fun r' => ?_) r
        · have hlast : Fin.castLE hk (Fin.last k) = rlast := rfl
          simpa [Fin.snoc_last, hlast, i] using hge
        · simpa [Fin.snoc_castSucc] using hdom r'
  obtain ⟨φ, hinj, hdom⟩ := hbuild m le_rfl
  exact ⟨φ, Finite.injective_iff_bijective.1 hinj, fun r => by simpa using hdom r⟩

/-- Reverse greedy-min picking from `r = m - 1, …, 0`: given an assignment `owner : Fin m → Fin n`
in the IDO instance, constructs an item permutation `φ : Fin m → Fin m` such that for every rank
`r`, `I.size (owner r) (φ r) ≤ (idoInstance I).size (owner r) r`. -/
private theorem exists_dominated_bijection_chores (I : FairAllocationInstance n m)
    (owner : Fin m → Fin n) :
    ∃ φ : Fin m → Fin m, Function.Bijective φ ∧
      ∀ r : Fin m, I.size (owner r) (φ r) ≤ (idoInstance I).size (owner r) r := by
  classical
  have hbuild : ∀ (k : ℕ) (hk : k ≤ m), ∃ (φ : Fin k → Fin m),
      Function.Injective φ ∧
      ∀ s : Fin k,
        let r : Fin m := ⟨m - 1 - s.val, by omega⟩
        I.size (owner r) (φ s) ≤ (idoInstance I).size (owner r) r := by
    intro k hk
    induction k with
    | zero => exact ⟨Fin.elim0, fun a => a.elim0, fun s => s.elim0⟩
    | succ k ih =>
      obtain ⟨φ, hinj, hdom⟩ := ih (Nat.le_of_succ_le hk)
      let used : Finset (Fin m) := Finset.univ.image φ
      let rlast : Fin m := ⟨m - 1 - k, by omega⟩
      let i := owner rlast
      let botSet : Finset (Fin m) :=
        (Finset.univ.filter fun t : Fin m => rlast.val ≤ t.val).image (idoPerm I i)
      have hcard_bot : botSet.card = k + 1 := by
        rw [Finset.card_image_of_injective _ (idoPerm I i).injective,
          card_fin_filter_ge (le_of_lt rlast.isLt)]
        dsimp [rlast]; omega
      have hcard_used : used.card = k := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have hne_inter : (botSet \ used).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have hle := Finset.card_le_card hemp
        omega
      obtain ⟨e, he⟩ := hne_inter
      obtain ⟨he_bot, he_not_used⟩ := Finset.mem_sdiff.1 he
      obtain ⟨t, ht_filt, rfl⟩ := Finset.mem_image.1 he_bot
      have ht_ge : rlast ≤ t := (Finset.mem_filter.1 ht_filt).2
      have hle : I.size i (idoPerm I i t) ≤ (idoInstance I).size i rlast :=
        idoPerm_antitone I i ht_ge
      refine ⟨Fin.snoc φ (idoPerm I i t), ?_, ?_⟩
      · intro a b
        refine Fin.lastCases ?_ (fun a' => ?_) a
          <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hEq
        · rfl
        · rw [Fin.snoc_last, Fin.snoc_castSucc] at hEq
          exact (he_not_used (Finset.mem_image.2 ⟨b', Finset.mem_univ _, hEq.symm⟩)).elim
        · rw [Fin.snoc_last, Fin.snoc_castSucc] at hEq
          exact (he_not_used (Finset.mem_image.2 ⟨a', Finset.mem_univ _, hEq⟩)).elim
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hEq
          exact congrArg Fin.castSucc (hinj hEq)
      · intro s
        refine Fin.lastCases ?_ (fun s' => ?_) s
        · simpa [Fin.snoc_last, rlast, i] using hle
        · simpa [Fin.snoc_castSucc] using hdom s'
  obtain ⟨φ, hinj, hdom⟩ := hbuild m le_rfl
  let rev : Fin m → Fin m := fun r => ⟨m - 1 - r.val, by omega⟩
  have hrev_inv : ∀ r : Fin m, rev (rev r) = r := fun r => Fin.ext (by dsimp [rev]; omega)
  have hrev_bij : Function.Bijective rev :=
    ⟨fun a b h => by simpa [hrev_inv] using congrArg rev h, fun r => ⟨rev r, hrev_inv r⟩⟩
  refine ⟨fun r => φ (rev r), (Finite.injective_iff_bijective.1 hinj).comp hrev_bij, fun r => ?_⟩
  have h := hdom (rev r)
  have hEq : (⟨m - 1 - (rev r).val, by omega⟩ : Fin m) = r := hrev_inv r
  simpa [hEq] using h

private theorem owner_of_complete {A' : BundleAllocation n m} (hA' : A'.IsComplete) :
    ∃ owner : Fin m → Fin n, ∀ i r, r ∈ A'.bundle i ↔ owner r = i := by
  classical
  let owner : Fin m → Fin n := fun r => (hA' r).choose
  refine ⟨owner, fun i r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact A'.eq_of_mem_bundle (hA' r).choose_spec h
  · rw [← h]; exact (hA' r).choose_spec

/-- **Lemma 1 (Bin covering CMMS)** (`main.tex:306-309`): if the IDO instance admits an `α`-CMMS
bin covering allocation, then so does the original instance `I`. -/
theorem exists_coveringCMMS_of_ido (I : FairAllocationInstance n m) (hn : 0 < n) {α : ℝ}
    (h : ∃ A' : BundleAllocation n m, (idoInstance I).IsCoveringCMMS hn α A') :
    ∃ A : BundleAllocation n m, I.IsCoveringCMMS hn α A := by
  obtain ⟨A', hA'comp, hA'fair⟩ := h
  obtain ⟨owner, howner⟩ := owner_of_complete hA'comp
  obtain ⟨φ, hbij, hdom⟩ := exists_dominating_bijection_goods I owner
  let eφ : Equiv.Perm (Fin m) := Equiv.ofBijective φ hbij
  let A : BundleAllocation n m := permAllocation eφ A'
  refine ⟨A, isComplete_permAllocation eφ hA'comp, fun i => ?_⟩
  rw [← coverMMS_idoInstance I hn i]
  refine (hA'fair i).of_injOn φ ?_ hbij.injective.injOn ?_
  · intro r hr
    exact Finset.mem_map.2 ⟨r, hr, rfl⟩
  · intro r hr
    have hi : owner r = i := (howner i r).1 hr
    simpa [hi] using hdom r

/-- **Lemma 1 (Bin covering OMMS)** (`main.tex:306-309`): if the IDO instance admits an
`(α, c)`-OMMS bin covering allocation, then so does the original instance `I`. -/
theorem exists_coveringOMMS_of_ido (I : FairAllocationInstance n m) (hn : 0 < n) {α c : ℝ}
    (h : ∃ A' : BundleAllocation n m, (idoInstance I).IsCoveringOMMS hn α c A') :
    ∃ A : BundleAllocation n m, I.IsCoveringOMMS hn α c A := by
  obtain ⟨A', hA'comp, hA'fair⟩ := h
  obtain ⟨owner, howner⟩ := owner_of_complete hA'comp
  obtain ⟨φ, hbij, hdom⟩ := exists_dominating_bijection_goods I owner
  let eφ : Equiv.Perm (Fin m) := Equiv.ofBijective φ hbij
  let A : BundleAllocation n m := permAllocation eφ A'
  refine ⟨A, isComplete_permAllocation eφ hA'comp, fun i => ?_⟩
  rw [← coverMMS_idoInstance I hn i]
  have hval_le : (idoInstance I).coverVal i (A'.bundle i) ≤ I.coverVal i (A.bundle i) := by
    rw [I.le_coverVal_iff]
    refine ((idoInstance I).canCover_coverVal i (A'.bundle i)).of_injOn φ ?_
      hbij.injective.injOn ?_
    · intro r hr
      exact Finset.mem_map.2 ⟨r, hr, rfl⟩
    · intro r hr
      have hi : owner r = i := (howner i r).1 hr
      simpa [hi] using hdom r
  exact (hA'fair i).trans (Nat.cast_le.2 hval_le)

/-- **Lemma 1 (Bin packing CMMS)** (`main.tex:306-309`): if the IDO instance admits an `α`-CMMS
bin packing allocation, then so does the original instance `I`. -/
theorem exists_packingCMMS_of_ido (I : FairAllocationInstance n m) (hn : 0 < n) {α : ℝ}
    (h : ∃ A' : BundleAllocation n m, (idoInstance I).IsPackingCMMS hn α A') :
    ∃ A : BundleAllocation n m, I.IsPackingCMMS hn α A := by
  obtain ⟨A', hA'comp, hA'fair⟩ := h
  obtain ⟨owner, howner⟩ := owner_of_complete hA'comp
  obtain ⟨φ, hbij, hdom⟩ := exists_dominated_bijection_chores I owner
  let eφ : Equiv.Perm (Fin m) := Equiv.ofBijective φ hbij
  let A : BundleAllocation n m := permAllocation eφ A'
  refine ⟨A, isComplete_permAllocation eφ hA'comp, fun i => ?_⟩
  rw [← packMMS_idoInstance I hn i]
  refine (hA'fair i).of_bijOn φ ?_ ?_
  · refine ⟨fun r hr => Finset.mem_map.2 ⟨r, hr, rfl⟩, hbij.injective.injOn, ?_⟩
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hy
    exact ⟨r, hr, rfl⟩
  · intro r hr
    have hi : owner r = i := (howner i r).1 hr
    simpa [hi] using hdom r

/-- **Lemma 1 (Bin packing OMMS)** (`main.tex:306-309`): if the IDO instance admits an
`(α, c)`-OMMS bin packing allocation, then so does the original instance `I`. -/
theorem exists_packingOMMS_of_ido (I : FairAllocationInstance n m) (hn : 0 < n) {α c : ℝ}
    (h : ∃ A' : BundleAllocation n m, (idoInstance I).IsPackingOMMS hn α c A') :
    ∃ A : BundleAllocation n m, I.IsPackingOMMS hn α c A := by
  obtain ⟨A', hA'comp, hA'fair⟩ := h
  obtain ⟨owner, howner⟩ := owner_of_complete hA'comp
  obtain ⟨φ, hbij, hdom⟩ := exists_dominated_bijection_chores I owner
  let eφ : Equiv.Perm (Fin m) := Equiv.ofBijective φ hbij
  let A : BundleAllocation n m := permAllocation eφ A'
  refine ⟨A, isComplete_permAllocation eφ hA'comp, fun i => ?_⟩
  rw [← packMMS_idoInstance I hn i]
  have hcost_le : I.packCost i (A.bundle i) ≤ (idoInstance I).packCost i (A'.bundle i) := by
    rw [I.packCost_le_iff]
    refine ((idoInstance I).canPack_packCost i (A'.bundle i)).of_bijOn φ ?_ ?_
    · refine ⟨fun r hr => Finset.mem_map.2 ⟨r, hr, rfl⟩, hbij.injective.injOn, ?_⟩
      intro y hy
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hy
      exact ⟨r, hr, rfl⟩
    · intro r hr
      have hi : owner r = i := (howner i r).1 hr
      simpa [hi] using hdom r
  exact (Nat.cast_le.2 hcost_le).trans (hA'fair i)

end IDOReduction

/-! ### Shared Observation 1 & Pair-Exchange Refinement Lemma -/

section MirrorPairing

/-- **Observation 1** (`obs::cardinal-goods-H`, `main.tex:400-402`): if `2p` items sorted in
non-increasing order (`w` antitone on `Fin (2 * p)`) can be partitioned into `p` pairs each of sum
at most `1` (witnessed by a permutation `σ`), then for every `r, r' : Fin (2 * p)` with
`r.val + r'.val + 1 ≥ 2 * p`, we have `w r + w r' ≤ 1`. -/
theorem paired_antitone_sum_le_one {p : ℕ} {w : Fin (2 * p) → ℝ} (hw : Antitone w)
    {σ : Equiv.Perm (Fin (2 * p))} (hpair : ∀ x, w x + w (σ x) ≤ 1)
    {r r' : Fin (2 * p)} (hsum : 2 * p ≤ r.val + r'.val + 1) :
    w r + w r' ≤ 1 := by
  let A : Finset (Fin (2 * p)) := Finset.univ.filter fun x => x.val ≤ r.val
  let C : Finset (Fin (2 * p)) := Finset.univ.filter fun x => r'.val < x.val
  have hcardA : A.card = r.val + 1 := card_fin_filter_le r.isLt
  have hcardC : C.card = 2 * p - (r'.val + 1) := card_fin_filter_gt r'.isLt
  have hlt : C.card < (A.image σ).card := by
    rw [Finset.card_image_of_injective _ σ.injective, hcardA, hcardC]
    omega
  have hne : (A.image σ \ C).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have := Finset.card_le_card hemp
    omega
  obtain ⟨y, hy⟩ := hne
  obtain ⟨hy_img, hy_notC⟩ := Finset.mem_sdiff.1 hy
  obtain ⟨a, haA, rfl⟩ := Finset.mem_image.1 hy_img
  have ha_le : a ≤ r := (Finset.mem_filter.1 haA).2
  have hσa_le : σ a ≤ r' := by
    change (σ a).val ≤ r'.val
    by_contra hgt
    exact hy_notC (Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_of_not_ge hgt⟩)
  linarith [hw ha_le, hw hσa_le, hpair a]

/-- **Index-exchange refinement** (Section 3 refined partition & Section 5 `H'_i`/`H*_i`
decomposition): if `q` items with antitone sizes `w : Fin q → ℝ` (all `> 1/3`) can be packed into
`b` unit bins, then there exist `f, p` with `f + 2 * p = q` and `f + p ≤ b` such that the last
`2 * p` items admit a pairing permutation with every pair summing to at most `1`. -/
theorem exists_prefix_singleton_suffix_paired {q b : ℕ} {w : Fin q → ℝ} (hw : Antitone w)
    (hw_gt : ∀ x : Fin q, (1 / 3 : ℝ) < w x)
    (hpack : ∃ B : Fin b → Finset (Fin q),
      (∀ x : Fin q, ∃ j, x ∈ B j) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      ∀ j, ∑ x ∈ B j, w x ≤ 1) :
    ∃ (f p : ℕ) (hfp : f + 2 * p = q), f + p ≤ b ∧
      ∃ σ : Equiv.Perm (Fin (2 * p)),
        ∀ x : Fin (2 * p),
          w ⟨f + x.val, by omega⟩ + w ⟨f + (σ x).val, by omega⟩ ≤ 1 := by
  classical
  rcases hpack with ⟨B, hcov, hdisj, hval⟩
  have hcard_le_two : ∀ j : Fin b, (B j).card ≤ 2 := by
    intro j
    by_contra hgt
    have hge : 3 ≤ (B j).card := by omega
    have hsum : (1 : ℝ) < ∑ x ∈ B j, w x := by
      have hne : (B j).Nonempty := Finset.card_pos.1 (by omega)
      calc (1 : ℝ) = 3 * (1 / 3 : ℝ) := by norm_num
        _ ≤ ((B j).card : ℝ) * (1 / 3 : ℝ) := by
            have : (3 : ℝ) ≤ ((B j).card : ℝ) := Nat.cast_le.2 hge
            linarith
        _ = ∑ _x ∈ B j, (1 / 3 : ℝ) := by simp
        _ < ∑ x ∈ B j, w x := Finset.sum_lt_sum_of_nonempty hne fun x _ => hw_gt x
    linarith [hval j]
  let J1 : Finset (Fin b) := Finset.univ.filter fun j => (B j).card = 1
  let J2 : Finset (Fin b) := Finset.univ.filter fun j => (B j).card = 2
  have hdisj12 : Disjoint J1 J2 := by
    refine Finset.disjoint_left.2 fun j hj1 hj2 => ?_
    have h1 := (Finset.mem_filter.1 hj1).2
    have h2 := (Finset.mem_filter.1 hj2).2
    omega
  have hf_add : J1.card + 2 * J2.card = q := by
    have hunion : Finset.univ.biUnion B = (Finset.univ : Finset (Fin q)) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact hcov x
    have hq_eq : q = ∑ j : Fin b, (B j).card := by
      calc q = (Finset.univ : Finset (Fin q)).card := (Finset.card_fin q).symm
        _ = (Finset.univ.biUnion B).card := by rw [hunion]
        _ = ∑ j : Fin b, (B j).card := Finset.card_biUnion (fun i _ j _ hij => hdisj hij)
    rw [hq_eq]
    have hsplit : ∑ j : Fin b, (B j).card =
        ∑ j ∈ J1, (B j).card + ∑ j ∈ J2, (B j).card := by
      rw [← Finset.sum_union hdisj12]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
      have hle := hcard_le_two j
      have hne1 : (B j).card ≠ 1 := fun h =>
        hj (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      have hne2 : (B j).card ≠ 2 := fun h =>
        hj (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      omega
    rw [hsplit]
    have h1 : ∑ j ∈ J1, (B j).card = J1.card := by
      calc ∑ j ∈ J1, (B j).card
          = ∑ _j ∈ J1, 1 := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.1 hj).2
        _ = J1.card := by simp
    have h2 : ∑ j ∈ J2, (B j).card = 2 * J2.card := by
      calc ∑ j ∈ J2, (B j).card
          = ∑ _j ∈ J2, 2 := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.1 hj).2
        _ = 2 * J2.card := by simp [mul_comm]
    rw [h1, h2]
  have hfp_le : J1.card + J2.card ≤ b := by
    calc J1.card + J2.card = (J1 ∪ J2).card := (Finset.card_union_of_disjoint hdisj12).symm
      _ ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = b := Finset.card_fin b
  let f := J1.card
  let p := J2.card
  refine ⟨f, p, hf_add, hfp_le, ?_⟩
  let H : Finset (Fin q) := J2.biUnion B
  have hH_card : H.card = 2 * p := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hdisj hij)]
    calc ∑ j ∈ J2, (B j).card
        = ∑ _j ∈ J2, 2 := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.1 hj).2
      _ = 2 * p := by simp [p, mul_comm]
  let iso : Fin (2 * p) ≃o H :=
    (Finset.orderIsoOfFin H hH_card).trans (OrderIso.refl _)
  have hiso_le : ∀ x : Fin (2 * p), (iso x).1.val ≤ f + x.val := by
    intro x
    let tail : Finset (Fin q) :=
      (Finset.univ.filter fun y : Fin (2 * p) => x.val ≤ y.val).map
        ⟨fun y => (iso y).1, fun a b h => iso.injective (Subtype.ext h)⟩
    have htail_sub : tail ⊆ Finset.univ.filter fun z : Fin q => (iso x).1.val ≤ z.val := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hz
      have hxy : x ≤ y := (Finset.mem_filter.1 hy).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, iso.monotone hxy⟩
    have hcard_tail : tail.card = 2 * p - x.val := by
      rw [Finset.card_map, card_fin_filter_ge (le_of_lt x.isLt)]
    have hcard_ge : (Finset.univ.filter fun z : Fin q => (iso x).1.val ≤ z.val).card =
        q - (iso x).1.val :=
      card_fin_filter_ge (le_of_lt (iso x).1.isLt)
    have hle := Finset.card_le_card htail_sub
    rw [hcard_tail, hcard_ge] at hle
    omega
  have hpartner : ∀ u : H, ∃! v : H, ∃ j ∈ J2, B j = {u.1, v.1} ∧ u.1 ≠ v.1 := by
    intro u
    obtain ⟨j, hj2, huj⟩ := Finset.mem_biUnion.1 u.2
    have hcard2 : (B j).card = 2 := (Finset.mem_filter.1 hj2).2
    obtain ⟨a, b, hab, hBj⟩ := Finset.card_eq_two.1 hcard2
    have hor : u.1 = a ∨ u.1 = b := by
      rw [hBj] at huj
      simpa using huj
    rcases hor with hua | hub
    · have hbH : b ∈ H := Finset.mem_biUnion.2 ⟨j, hj2, by rw [hBj]; simp⟩
      refine ⟨⟨b, hbH⟩, ⟨j, hj2, by rw [hBj, hua], hua ▸ hab⟩, ?_⟩
      rintro v ⟨j', hj'2, hBj', huv⟩
      have hjj : j' = j := by
        by_contra hne
        exact Finset.disjoint_left.1 (hdisj hne) (by rw [hBj']; simp) huj
      rw [hjj] at hBj'
      have hv_mem : v.1 ∈ B j := by rw [hBj']; simp
      rw [hBj] at hv_mem
      rcases Finset.mem_insert.1 hv_mem with hva | hvb
      · exact (huv (hua.trans hva.symm)).elim
      · exact Subtype.ext (Finset.mem_singleton.1 hvb)
    · have haH : a ∈ H := Finset.mem_biUnion.2 ⟨j, hj2, by rw [hBj]; simp⟩
      refine ⟨⟨a, haH⟩, ⟨j, hj2, by rw [hBj, hub, Finset.pair_comm], hub ▸ hab.symm⟩, ?_⟩
      rintro v ⟨j', hj'2, hBj', huv⟩
      have hjj : j' = j := by
        by_contra hne
        exact Finset.disjoint_left.1 (hdisj hne) (by rw [hBj']; simp) huj
      rw [hjj] at hBj'
      have hv_mem : v.1 ∈ B j := by rw [hBj']; simp
      rw [hBj] at hv_mem
      rcases Finset.mem_insert.1 hv_mem with hva | hvb
      · exact Subtype.ext hva
      · exact (huv (hub.trans (Finset.mem_singleton.1 hvb).symm)).elim
  let mate : H → H := fun u => (hpartner u).choose
  have hmate_spec : ∀ u : H, ∃ j ∈ J2, B j = {u.1, (mate u).1} ∧ u.1 ≠ (mate u).1 :=
    fun u => (hpartner u).choose_spec.1
  have hmate_inv : Function.Involutive mate := by
    intro u
    obtain ⟨j, hj2, hBj, huv⟩ := hmate_spec u
    have hu_uniq := (hpartner (mate u)).choose_spec.2 u
      ⟨j, hj2, by rw [hBj, Finset.pair_comm], huv.symm⟩
    exact hu_uniq.symm
  let τ : Equiv.Perm H := hmate_inv.toPerm mate
  let σ : Equiv.Perm (Fin (2 * p)) := iso.toEquiv.trans (τ.trans iso.toEquiv.symm)
  refine ⟨σ, fun x => ?_⟩
  obtain ⟨j, _, hBj, hne⟩ := hmate_spec (iso x)
  have hsum_j : w (iso x).1 + w (mate (iso x)).1 ≤ 1 := by
    have h := hval j
    rw [hBj, Finset.sum_pair hne] at h
    exact h
  have hσ_eq : (iso (σ x)).1 = (mate (iso x)).1 := by
    simp [σ, τ]
  have h1 : w ⟨f + x.val, by omega⟩ ≤ w (iso x).1 := hw (hiso_le x)
  have h2 : w ⟨f + (σ x).val, by omega⟩ ≤ w (iso (σ x)).1 := hw (hiso_le (σ x))
  rw [hσ_eq] at h2
  linarith

end MirrorPairing

end Papers.arxiv_2510_04425

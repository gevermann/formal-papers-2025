module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Carrion, Melissa M. Fuentes,
   Zaphenath Joseph, Alexander Nappo, "EKR-Type Theorems for Pendant Graph Constructions",
   arXiv:2510.22103v1, https://arxiv.org/abs/2510.22103v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SetFamily.Shadow
public import Mathlib.Logic.Relation
public import Papers.arxiv_2510_22103.Defs

import PaperLib.Combinatorics.SetFamily.TwoShiftIntersection
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Uniform $s$-Shadows, Katona's Shadow Bound, and Graph Vertex Compression

This module formalizes the combinatorial shadow and compression tools shared across the pendant
complete graph proofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Uniform `s`-shadow and Katona's shadow bound**: defines the `s`-shadow `sShadow s 𝒜`
   ($\partial_s \mathcal{A}$), identifies it on `a`-uniform families with the iterated shadow
   `∂^[a - s] 𝒜`, and deduces Katona's shadow bound (`katona_sShadow_bound`, Section 2 Theorem
   1) from `Finset.card_le_card_shadow_iterate_of_isTIntersecting`.
2. **Graph vertex compression (`graphShift`)**: defines elementary vertex shifting along an edge
   `(u, w)` where `u` dominates the external neighborhood of `w`, relates it to coordinate shifting
   `Finset.coordShift`, proves preservation of cardinality, `r`-independence, and pairwise
   intersection, and proves finite-step stabilization (`exists_reflTransGen_graphShift_stable`).

## Main declarations

- `Papers.arxiv_2510_22103.sShadow`, `Papers.arxiv_2510_22103.sShadow_eq_shadow_iterate`,
  `Papers.arxiv_2510_22103.katona_sShadow_bound`.
- `Papers.arxiv_2510_22103.memberShift`, `Papers.arxiv_2510_22103.graphShift`,
  `Papers.arxiv_2510_22103.isIntersectingIndep_graphShift`,
  `Papers.arxiv_2510_22103.insert_erase_mem_of_graphShift_eq`,
  `Papers.arxiv_2510_22103.exists_reflTransGen_graphShift_stable`.

## Source correspondence

From `arXiv:2510.22103v1`, Section 2 and Section 3.

## Formalization notes

None.
-/

public section

open scoped Finset FinsetFamily

namespace Papers.arxiv_2510_22103

/-! ### 1. Uniform `s`-shadow and Katona's shadow bound -/

section UniformShadow

/-- The `s`-shadow $\partial_s \mathcal{A} = \{S : |S| = s \text{ and } \exists A \in \mathcal{A},
S \subseteq A\}$ of a finite set family `𝒜`. -/
def sShadow {α : Type*} [DecidableEq α] (s : ℕ) (𝒜 : Finset (Finset α)) : Finset (Finset α) :=
  𝒜.biUnion (fun A ↦ A.powersetCard s)

/-- Definitional unfolding of `sShadow`. -/
theorem sShadow_def {α : Type*} [DecidableEq α] (s : ℕ) (𝒜 : Finset (Finset α)) :
    sShadow s 𝒜 = 𝒜.biUnion (fun A ↦ A.powersetCard s) := by rfl

@[simp, grind =]
theorem mem_sShadow {α : Type*} [DecidableEq α] {s : ℕ} {𝒜 : Finset (Finset α)} {S : Finset α} :
    S ∈ sShadow s 𝒜 ↔ #S = s ∧ ∃ A ∈ 𝒜, S ⊆ A := by
  rw [sShadow_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨A, hA, hS⟩
    rw [Finset.mem_powersetCard] at hS
    exact ⟨hS.2, A, hA, hS.1⟩
  · rintro ⟨hcard, A, hA, hSA⟩
    exact ⟨A, hA, Finset.mem_powersetCard.mpr ⟨hSA, hcard⟩⟩

/-- Every member of `sShadow s 𝒜` has cardinality `s`. -/
theorem sized_sShadow {α : Type*} [DecidableEq α] (s : ℕ) (𝒜 : Finset (Finset α)) :
    (sShadow s 𝒜 : Set (Finset α)).Sized s :=
  fun _S hS ↦ (mem_sShadow.mp hS).1

/-- For an `a`-uniform family `𝒜` and `s ≤ a`, `sShadow s 𝒜` coincides with `∂^[a - s] 𝒜`. -/
theorem sShadow_eq_shadow_iterate {α : Type*} [DecidableEq α] {a s : ℕ} {𝒜 : Finset (Finset α)}
    (hsz : (𝒜 : Set (Finset α)).Sized a) (hsa : s ≤ a) :
    sShadow s 𝒜 = ∂^[a - s] 𝒜 := by
  ext S
  rw [mem_sShadow, Finset.mem_shadow_iterate_iff_exists_mem_card_add]
  constructor
  · rintro ⟨rfl, A, hA, hSA⟩
    exact ⟨A, hA, hSA, by have h := hsz hA; omega⟩
  · rintro ⟨A, hA, hSA, hcard⟩
    have h := hsz hA
    exact ⟨by omega, A, hA, hSA⟩

/-- **Katona's uniform shadow bound** (Katona, 1964): for `b ≤ a` and any `a`-uniform finite set
family `𝒜` whose members pairwise intersect in at least `b` elements,
`#𝒜 ≤ #(sShadow (a - b) 𝒜)`. -/
theorem katona_sShadow_bound {α : Type*} [DecidableEq α] {a b : ℕ} (hba : b ≤ a)
    {𝒜 : Finset (Finset α)} (hsz : (𝒜 : Set (Finset α)).Sized a)
    (hint : ∀ ⦃A⦄, A ∈ 𝒜 → ∀ ⦃A'⦄, A' ∈ 𝒜 → b ≤ #(A ∩ A')) :
    #𝒜 ≤ #(sShadow (a - b) 𝒜) := by
  rw [sShadow_eq_shadow_iterate hsz (Nat.sub_le a b), Nat.sub_sub_self hba]
  exact Finset.card_le_card_shadow_iterate_of_isTIntersecting hba hsz
    (Set.isTIntersecting_iff.mpr hint)

end UniformShadow

/-! ### 2. Reusable graph vertex compression (`graphShift`) -/

section GraphShift

/-- Elementary member-level vertex shift replacing `u ∈ A` by `w` when `insert w (A.erase u) ∉ 𝒜`,
and leaving `A` unchanged otherwise. -/
def memberShift {V : Type*} [DecidableEq V] (u w : V) (𝒜 : Finset (Finset V))
    (A : Finset V) : Finset V :=
  if u ∈ A ∧ insert w (A.erase u) ∉ 𝒜 then insert w (A.erase u) else A

/-- Definitional unfolding of `memberShift`. -/
theorem memberShift_def {V : Type*} [DecidableEq V] (u w : V) (𝒜 : Finset (Finset V))
    (A : Finset V) :
    memberShift u w 𝒜 A =
      if u ∈ A ∧ insert w (A.erase u) ∉ 𝒜 then insert w (A.erase u) else A := by rfl

/-- `memberShift u w 𝒜` fixes every set not containing `u`. -/
theorem memberShift_of_notMem {V : Type*} [DecidableEq V] {u w : V} {𝒜 : Finset (Finset V)}
    {A : Finset V} (hu : u ∉ A) : memberShift u w 𝒜 A = A := by
  rw [memberShift_def, ite_eq_right (fun h ↦ hu h.1)]

/-- Elementary family-level vertex compression $S_{u \to w}(\mathcal{A})$ along `(u, w)`. -/
def graphShift {V : Type*} [DecidableEq V] (u w : V) (𝒜 : Finset (Finset V)) :
    Finset (Finset V) :=
  𝒜.image (memberShift u w 𝒜)

/-- Definitional unfolding of `graphShift`. -/
theorem graphShift_def {V : Type*} [DecidableEq V] (u w : V) (𝒜 : Finset (Finset V)) :
    graphShift u w 𝒜 = 𝒜.image (memberShift u w 𝒜) := by rfl

@[simp, grind =]
theorem mem_graphShift {V : Type*} [DecidableEq V] {u w : V} {𝒜 : Finset (Finset V)}
    {B : Finset V} :
    B ∈ graphShift u w 𝒜 ↔ ∃ A ∈ 𝒜, memberShift u w 𝒜 A = B :=
  Finset.mem_image

private lemma notMem_right_of_subset_indepFinsets {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u w : V} {r : ℕ} {𝒜 : Finset (Finset V)} (h𝒜 : 𝒜 ⊆ indepFinsets G r) (hadj : G.Adj u w)
    {A : Finset V} (hA : A ∈ 𝒜) (hu : u ∈ A) : w ∉ A :=
  fun hw ↦ (SimpleGraph.mem_indepSetsOfCard_iff.mp (h𝒜 hA)).isIndepSet hu hw hadj.ne hadj

private lemma insert_erase_inv_of_notMem {V : Type*} [DecidableEq V] {u w : V} {A : Finset V}
    (hu : u ∈ A) (hw : w ∉ A) :
    insert u ((insert w (A.erase u)).erase w) = A := by
  rw [Finset.erase_insert (mt Finset.mem_of_mem_erase hw), Finset.insert_erase hu]

/-- When `𝒜 ⊆ indepFinsets G r` and `G.Adj u w`, `memberShift u w 𝒜` is injective on `𝒜`. -/
theorem injOn_memberShift {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u w : V}
    {r : ℕ} {𝒜 : Finset (Finset V)} (h𝒜 : 𝒜 ⊆ indepFinsets G r) (hadj : G.Adj u w) :
    Set.InjOn (memberShift u w 𝒜) (𝒜 : Set (Finset V)) := by
  intro A hA B hB heq
  rw [Finset.mem_coe] at hA hB
  rw [memberShift_def, memberShift_def] at heq
  split_ifs at heq with cA cB cB
  · have hwA := notMem_right_of_subset_indepFinsets h𝒜 hadj hA cA.1
    have hwB := notMem_right_of_subset_indepFinsets h𝒜 hadj hB cB.1
    have hinv := congrArg (fun S : Finset V ↦ insert u (S.erase w)) heq
    rwa [insert_erase_inv_of_notMem cA.1 hwA, insert_erase_inv_of_notMem cB.1 hwB] at hinv
  · exact (cA.2 (heq ▸ hB)).elim
  · exact (cB.2 (heq.symm ▸ hA)).elim
  · exact heq

private lemma graphShift_eq_coordShift_of_forall_notMem {V : Type*} [DecidableEq V] {u w : V}
    {𝒜 : Finset (Finset V)} (hdisj : ∀ ⦃A⦄, A ∈ 𝒜 → u ∈ A → w ∉ A) :
    graphShift u w 𝒜 = Finset.coordShift w u 𝒜 := by
  ext B
  rw [mem_graphShift, Finset.mem_coordShift]
  constructor
  · rintro ⟨A, hA, rfl⟩
    rw [memberShift_def]
    split_ifs with hcond
    · have hwA : w ∉ A := hdisj hA hcond.1
      have huw : u ≠ w := fun h ↦ hwA (h ▸ hcond.1)
      refine Or.inr ⟨hcond.2, Finset.mem_insert_self w _, ?_, ?_⟩
      · rw [Finset.mem_insert, not_or]
        exact ⟨huw, Finset.notMem_erase u A⟩
      · rw [insert_erase_inv_of_notMem hcond.1 hwA]
        exact hA
    · refine Or.inl ⟨hA, fun _ huA ↦ ?_⟩
      by_contra hnot
      exact hcond ⟨huA, hnot⟩
  · rintro (⟨hB, hfix⟩ | ⟨hBnot, hwB, huB, hins⟩)
    · refine ⟨B, hB, ?_⟩
      rw [memberShift_def, ite_eq_right]
      exact fun ⟨hu, hnot⟩ ↦ hnot (hfix (hdisj hB hu) hu)
    · refine ⟨insert u (B.erase w), hins, ?_⟩
      have hu_not_er : u ∉ B.erase w := mt Finset.mem_of_mem_erase huB
      have heqB : insert w ((insert u (B.erase w)).erase u) = B := by
        rw [Finset.erase_insert hu_not_er, Finset.insert_erase hwB]
      rw [memberShift_def, ite_eq_left ⟨Finset.mem_insert_self u _, heqB.symm ▸ hBnot⟩, heqB]

/-- On `r`-independent families when `G.Adj u w`, `graphShift u w 𝒜` coincides with the elementary
coordinate shift `Finset.coordShift w u 𝒜`. -/
theorem graphShift_eq_coordShift {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {u w : V} {r : ℕ} {𝒜 : Finset (Finset V)} (h𝒜 : 𝒜 ⊆ indepFinsets G r) (hadj : G.Adj u w) :
    graphShift u w 𝒜 = Finset.coordShift w u 𝒜 :=
  graphShift_eq_coordShift_of_forall_notMem fun _A hA hu ↦
    notMem_right_of_subset_indepFinsets h𝒜 hadj hA hu

/-- Explicit fixed-vs-shifted membership characterization of `graphShift u w 𝒜` when
`𝒜 ⊆ indepFinsets G r` and `G.Adj u w`. -/
theorem mem_graphShift_of_subset_indepFinsets {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u w : V} {r : ℕ} {𝒜 : Finset (Finset V)} (h𝒜 : 𝒜 ⊆ indepFinsets G r)
    (hadj : G.Adj u w) {B : Finset V} :
    B ∈ graphShift u w 𝒜 ↔
      (B ∈ 𝒜 ∧ (u ∈ B → insert w (B.erase u) ∈ 𝒜)) ∨
        (B ∉ 𝒜 ∧ w ∈ B ∧ u ∉ B ∧ insert u (B.erase w) ∈ 𝒜) := by
  rw [graphShift_eq_coordShift h𝒜 hadj, Finset.mem_coordShift]
  refine or_congr (and_congr_right fun hB ↦ ⟨fun h hu ↦
    h (notMem_right_of_subset_indepFinsets h𝒜 hadj hB hu) hu, fun h _ hu ↦ h hu⟩) Iff.rfl

/-- Vertex compression along an edge `(u, w)` preserves family cardinality on `r`-independent
subfamilies. -/
theorem card_graphShift {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u w : V}
    {r : ℕ} {𝒜 : Finset (Finset V)} (h𝒜 : 𝒜 ⊆ indepFinsets G r) (hadj : G.Adj u w) :
    #(graphShift u w 𝒜) = #𝒜 := by
  rw [graphShift_eq_coordShift h𝒜 hadj, Finset.card_coordShift]

/-- When `G.Adj u w` and `u` dominates all neighbors of `w` outside `{u, w}`, `graphShift u w 𝒜`
maps `r`-independent subfamilies into `indepFinsets G r`. -/
theorem graphShift_subset_indepFinsets {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u w : V} {r : ℕ} {𝒜 : Finset (Finset V)}
    (h𝒜 : 𝒜 ⊆ indepFinsets G r) (hadj : G.Adj u w)
    (hdom : ∀ x, x ≠ u → x ≠ w → G.Adj w x → G.Adj u x) :
    graphShift u w 𝒜 ⊆ indepFinsets G r := by
  intro B hB
  obtain ⟨A, hA, rfl⟩ := mem_graphShift.mp hB
  rw [memberShift_def]
  split_ifs with hcond
  · have hA_ind := SimpleGraph.mem_indepSetsOfCard_iff.mp (h𝒜 hA)
    have hwA : w ∉ A := notMem_right_of_subset_indepFinsets h𝒜 hadj hA hcond.1
    have hw_er : w ∉ A.erase u := mt Finset.mem_of_mem_erase hwA
    rw [SimpleGraph.mem_indepSetsOfCard_iff, SimpleGraph.isNIndepSet_iff]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy hadj_xy
      rw [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hx_er <;> rcases hy with rfl | hy_er
      · exact hxy rfl
      · exact hA_ind.isIndepSet hcond.1 (Finset.mem_of_mem_erase hy_er)
          (Finset.ne_of_mem_erase hy_er).symm
          (hdom y (Finset.ne_of_mem_erase hy_er) hxy.symm hadj_xy)
      · exact hA_ind.isIndepSet hcond.1 (Finset.mem_of_mem_erase hx_er)
          (Finset.ne_of_mem_erase hx_er).symm
          (hdom x (Finset.ne_of_mem_erase hx_er) hxy hadj_xy.symm)
      · exact hA_ind.isIndepSet (Finset.mem_of_mem_erase hx_er) (Finset.mem_of_mem_erase hy_er)
          hxy hadj_xy
    · rw [Finset.card_insert_of_notMem hw_er, Finset.card_erase_add_one hcond.1, hA_ind.card_eq]
  · exact h𝒜 hA

/-- Vertex compression along `(u, w)` preserves `IsIntersectingIndep G r` whenever `G.Adj u w` and
`u` dominates the neighborhood of `w` outside `{u, w}`. -/
theorem isIntersectingIndep_graphShift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u w : V} {r : ℕ} {𝒜 : Finset (Finset V)}
    (h𝒜 : IsIntersectingIndep G r 𝒜) (hadj : G.Adj u w)
    (hdom : ∀ x, x ≠ u → x ≠ w → G.Adj w x → G.Adj u x) :
    IsIntersectingIndep G r (graphShift u w 𝒜) := by
  rw [isIntersectingIndep_def, SimpleGraph.isIntersectingIndepFamily_iff] at h𝒜 ⊢
  refine ⟨graphShift_subset_indepFinsets h𝒜.1 hadj hdom, ?_⟩
  rw [graphShift_eq_coordShift h𝒜.1 hadj]
  exact h𝒜.2.coordShift hadj.symm.ne

/-- Vertex compression along an edge `(u, w)` is idempotent on `r`-independent subfamilies. -/
theorem graphShift_idem {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u w : V}
    {r : ℕ} {𝒜 : Finset (Finset V)} (h𝒜 : 𝒜 ⊆ indepFinsets G r) (hadj : G.Adj u w) :
    graphShift u w (graphShift u w 𝒜) = graphShift u w 𝒜 := by
  have hdisj' : ∀ ⦃B⦄, B ∈ graphShift u w 𝒜 → u ∈ B → w ∉ B := by
    intro B hB huB
    obtain ⟨A, hA, rfl⟩ := mem_graphShift.mp hB
    rw [memberShift_def] at huB ⊢
    split_ifs with hcond
    · rw [ite_eq_left hcond, Finset.mem_insert] at huB
      exact (huB.elim hadj.ne (Finset.notMem_erase u A)).elim
    · rw [ite_eq_right hcond] at huB
      exact notMem_right_of_subset_indepFinsets h𝒜 hadj hA huB
  rw [graphShift_eq_coordShift_of_forall_notMem hdisj', graphShift_eq_coordShift h𝒜 hadj,
    Finset.coordShift_idem]

/-- In a `graphShift u w`-stable family `𝒜`, replacing `u ∈ A` by `w` in any member `A ∈ 𝒜` keeps
the set inside `𝒜`. -/
theorem insert_erase_mem_of_graphShift_eq {V : Type*} [DecidableEq V] {u w : V}
    {𝒜 : Finset (Finset V)} (hstab : graphShift u w 𝒜 = 𝒜) {A : Finset V} (hA : A ∈ 𝒜)
    (hu : u ∈ A) : insert w (A.erase u) ∈ 𝒜 := by
  by_contra hnot
  have hmem : memberShift u w 𝒜 A ∈ graphShift u w 𝒜 := Finset.mem_image_of_mem _ hA
  rw [memberShift_def, ite_eq_left ⟨hu, hnot⟩, hstab] at hmem
  exact hnot hmem

/-- `graphShift u w 𝒜 = 𝒜` holds if and only if `insert w (A.erase u) ∈ 𝒜` for every `A ∈ 𝒜` with
`u ∈ A`. -/
theorem graphShift_eq_self_iff {V : Type*} [DecidableEq V] {u w : V} {𝒜 : Finset (Finset V)} :
    graphShift u w 𝒜 = 𝒜 ↔ ∀ ⦃A⦄, A ∈ 𝒜 → u ∈ A → insert w (A.erase u) ∈ 𝒜 := by
  refine ⟨fun h A hA hu ↦ insert_erase_mem_of_graphShift_eq h hA hu, fun h ↦ ?_⟩
  ext B
  rw [mem_graphShift]
  constructor
  · rintro ⟨A, hA, rfl⟩
    rw [memberShift_def, ite_eq_right (fun ⟨hu, hnot⟩ ↦ hnot (h hA hu))]
    exact hA
  · intro hB
    refine ⟨B, hB, ?_⟩
    rw [memberShift_def, ite_eq_right (fun ⟨hu, hnot⟩ ↦ hnot (h hB hu))]

private lemma sum_card_inter_graphShift_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u w : V} {r : ℕ} {U : Finset V} {𝒜 : Finset (Finset V)}
    (h𝒜 : 𝒜 ⊆ indepFinsets G r) (hadj : G.Adj u w) (huU : u ∈ U) (hwU : w ∉ U)
    (hne : graphShift u w 𝒜 ≠ 𝒜) :
    ∑ B ∈ graphShift u w 𝒜, #(B ∩ U) < ∑ A ∈ 𝒜, #(A ∩ U) := by
  rw [graphShift_def, Finset.sum_image (injOn_memberShift h𝒜 hadj)]
  have hex : ∃ A ∈ 𝒜, u ∈ A ∧ insert w (A.erase u) ∉ 𝒜 := by
    by_contra! hall
    exact hne (graphShift_eq_self_iff.mpr fun A hA hu ↦ hall A hA hu)
  obtain ⟨A₀, hA₀, hc₀⟩ := hex
  refine Finset.sum_lt_sum (fun A hA ↦ ?_) ⟨A₀, hA₀, ?_⟩
  · rw [memberShift_def]
    split_ifs with hc
    · refine Finset.card_le_card fun x hx ↦ ?_
      obtain ⟨hx_ins, hxU⟩ := Finset.mem_inter.mp hx
      have hxw : x ≠ w := fun h ↦ hwU (h ▸ hxU)
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_of_mem_erase ((Finset.mem_insert.mp hx_ins).resolve_left hxw), hxU⟩
    · exact le_rfl
  · rw [memberShift_def, ite_eq_left hc₀]
    have hinter_eq : insert w (A₀.erase u) ∩ U = (A₀ ∩ U).erase u := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hxu, hxA₀⟩, hxU⟩
        · exact (hwU hxU).elim
        · exact ⟨hxu, hxA₀, hxU⟩
      · rintro ⟨hxu, hxA₀, hxU⟩
        exact ⟨Or.inr ⟨hxu, hxA₀⟩, hxU⟩
    rw [hinter_eq]
    exact Finset.card_erase_lt_of_mem (Finset.mem_inter.mpr ⟨hc₀.1, huU⟩)

/-- **Multi-step graph vertex compression termination**: given a weight set `U : Finset V` and an
indexed family `pairs : ι → V × V` of edges `(u_i, w_i)` with `u_i ∈ U`, `w_i ∉ U`, and each `u_i`
dominating the neighborhood of `w_i` outside `{u_i, w_i}`, every intersecting `r`-independent
family `𝒜` can be transformed by finitely many `graphShift` steps into a family `ℬ` of the same
cardinality that remains intersecting `r`-independent and is fixed by every shift in `pairs`. -/
theorem exists_reflTransGen_graphShift_stable {V ι : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} (U : Finset V) (pairs : ι → V × V)
    (hadj : ∀ i, G.Adj (pairs i).1 (pairs i).2)
    (hdom : ∀ i x, x ≠ (pairs i).1 → x ≠ (pairs i).2 →
      G.Adj (pairs i).2 x → G.Adj (pairs i).1 x)
    (huU : ∀ i, (pairs i).1 ∈ U) (hwU : ∀ i, (pairs i).2 ∉ U)
    {𝒜 : Finset (Finset V)} (h𝒜 : IsIntersectingIndep G r 𝒜) :
    ∃ ℬ : Finset (Finset V),
      Relation.ReflTransGen (fun X Y ↦ ∃ i, Y = graphShift (pairs i).1 (pairs i).2 X) 𝒜 ℬ ∧
      #ℬ = #𝒜 ∧
      IsIntersectingIndep G r ℬ ∧
      ∀ i, graphShift (pairs i).1 (pairs i).2 ℬ = ℬ := by
  classical
  let m : ℕ := ∑ A ∈ 𝒜, #(A ∩ U)
  have hm : ∑ A ∈ 𝒜, #(A ∩ U) = m := rfl
  clear_value m
  induction m using Nat.strong_induction_on generalizing 𝒜 with
  | ind m ih =>
    by_cases hstab : ∀ i, graphShift (pairs i).1 (pairs i).2 𝒜 = 𝒜
    · exact ⟨𝒜, Relation.ReflTransGen.refl, rfl, h𝒜, hstab⟩
    · push Not at hstab
      obtain ⟨i, hne⟩ := hstab
      let 𝒜' := graphShift (pairs i).1 (pairs i).2 𝒜
      have h𝒜sub : 𝒜 ⊆ indepFinsets G r := (isIntersectingIndep_iff_not_disjoint.mp h𝒜).1
      have hlt : ∑ B ∈ 𝒜', #(B ∩ U) < m :=
        hm ▸ sum_card_inter_graphShift_lt h𝒜sub (hadj i) (huU i) (hwU i) hne
      have h𝒜' : IsIntersectingIndep G r 𝒜' :=
        isIntersectingIndep_graphShift h𝒜 (hadj i) (hdom i)
      have hcard' : #𝒜' = #𝒜 := card_graphShift h𝒜sub (hadj i)
      obtain ⟨ℬ, hrel, hcardℬ, hℬ, hstabℬ⟩ := ih _ hlt h𝒜' rfl
      exact ⟨ℬ, Relation.ReflTransGen.head ⟨i, rfl⟩ hrel, hcardℬ.trans hcard', hℬ, hstabℬ⟩

end GraphShift

end Papers.arxiv_2510_22103

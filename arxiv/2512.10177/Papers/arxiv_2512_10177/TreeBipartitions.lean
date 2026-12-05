module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, "Bell coloring graphs: realizability and reconstruction", arXiv:2512.10177 (v1),
   https://arxiv.org/abs/2512.10177. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2512_10177.Defs
import Mathlib.Tactic.FinCases

/-!
# Unique Tree Bipartitions and Vertex Count of `B_3(T)`

This module establishes the foundational structural facts from Section 5 (`sec:tree-reconstruction`)
of `arXiv:2512.10177v1` for a tree `T`:

1. Explicit `StablePartition` constructors `stablePartitionOfTwoSets` and
   `stablePartitionOfThreeSets`.
2. Canonical bipartition `treeBipartition` (`Z = {X, Y, ∅}`) in `StablePartition T 3` and
   uniqueness of the empty-part partition (`eq_treeBipartition_of_empty_mem`).
3. Canonical ordered bipartition parts `treeSmallerPart` (`X`) and `treeLargerPart` (`Y`) with
   `|X| ≤ |Y|`, `|X| + |Y| = n`, bipartition cardinality uniqueness `isBipartiteWith_card_eq`,
   and isomorphism invariance `card_treeSmallerPart_iso_eq`.
4. Exact vertex count `|V(B_3(T))| = 2 ^ (n - 2)` for every finite tree of order `n ≥ 2`
   (`1` for `n = 1`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_10177

open SimpleGraph

/-! ### Multiset Helpers and Explicit Partition Constructors -/

private theorem pairwise_disjoint_cons_tb {α : Type*} [GeneralizedBooleanAlgebra α]
    {a : α} {m : Multiset α} :
    (a ::ₘ m).Pairwise Disjoint ↔ m.Pairwise Disjoint ∧ ∀ b ∈ m, Disjoint a b := by
  constructor
  · rintro ⟨l, hl, hp⟩
    have ha : a ∈ l := Multiset.mem_coe.mp (hl ▸ Multiset.mem_cons_self a m)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    rw [List.pairwise_append] at hp; obtain ⟨hp₁, hp₂, hp₁₂⟩ := hp
    rw [List.pairwise_cons] at hp₂
    have hm : m = ↑(l₁ ++ l₂) := by
      classical
      refine (Multiset.cons_inj_right a).mp ?_
      calc
        a ::ₘ m = ↑(l₁ ++ a :: l₂) := hl
        _ = ↑l₁ + a ::ₘ ↑l₂ := by rw [← Multiset.coe_add, ← Multiset.cons_coe]
        _ = a ::ₘ (↑l₁ + ↑l₂) := Multiset.add_cons a _ _
        _ = a ::ₘ ↑(l₁ ++ l₂) := by rw [Multiset.coe_add]
    subst hm
    refine ⟨⟨l₁ ++ l₂, rfl, List.pairwise_append.mpr ⟨hp₁, hp₂.2,
      fun x hx y hy ↦ hp₁₂ x hx y (List.mem_cons_of_mem a hy)⟩⟩, fun b hb ↦ ?_⟩
    rcases List.mem_append.mp (Multiset.mem_coe.mp hb) with hb | hb
    · exact (hp₁₂ b hb a List.mem_cons_self).symm
    · exact hp₂.1 b hb
  · rintro ⟨⟨l, rfl, hp⟩, hdisj⟩
    exact ⟨a :: l, rfl, List.pairwise_cons.mpr ⟨fun b hb ↦ hdisj b (Multiset.mem_coe.mpr hb), hp⟩⟩

private theorem multiset_card_two_exists_tb {α : Type*} {m : Multiset α} (hm : m.card = 2) :
    ∃ a b : α, m = a ::ₘ b ::ₘ 0 := by
  have hne0 : m ≠ 0 := fun h ↦ by simp [h] at hm
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne0
  obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem ha
  have hr1 : r.card = 1 := by rw [hr, Multiset.card_cons] at hm; omega
  have hrne0 : r ≠ 0 := fun h ↦ by simp [h] at hr1
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hrne0
  obtain ⟨r', hr'⟩ := Multiset.exists_cons_of_mem hb
  have hr0 : r' = 0 := Multiset.card_eq_zero.mp (by rw [hr', Multiset.card_cons] at hr1; omega)
  exact ⟨a, b, by rw [hr, hr', hr0]⟩

private theorem multiset_card_three_exists_tb {α : Type*} {m : Multiset α} (hm : m.card = 3) :
    ∃ a b c : α, m = a ::ₘ b ::ₘ c ::ₘ 0 := by
  have hne0 : m ≠ 0 := fun h ↦ by simp [h] at hm
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne0
  obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem ha
  have hr2 : r.card = 2 := by rw [hr, Multiset.card_cons] at hm; omega
  obtain ⟨b, c, hbc⟩ := multiset_card_two_exists_tb hr2
  exact ⟨a, b, c, by rw [hr, hbc]⟩

/-- Construct a `StablePartition G 2` from two disjoint independent sets covering `V`. -/
def stablePartitionOfTwoSets {V : Type*} {G : SimpleGraph V} (s₁ s₂ : Set V)
    (h12 : Disjoint s₁ s₂) (hcov : ∀ v : V, v ∈ s₁ ∨ v ∈ s₂)
    (hi₁ : G.IsIndepSet s₁) (hi₂ : G.IsIndepSet s₂) : StablePartition G 2 where
  parts := s₁ ::ₘ s₂ ::ₘ 0
  card_parts := rfl
  pairwise_disjoint :=
    pairwise_disjoint_cons_tb.mpr ⟨pairwise_disjoint_cons_tb.mpr ⟨Multiset.pairwise_zero _,
      fun _ h ↦ (Multiset.notMem_zero _ h).elim⟩, fun b hb ↦ by
        rcases Multiset.mem_cons.mp hb with rfl | hb
        · exact h12
        · exact (Multiset.notMem_zero _ hb).elim⟩
  exists_mem v := (hcov v).elim (fun h ↦ ⟨s₁, Multiset.mem_cons_self _ _, h⟩)
    (fun h ↦ ⟨s₂, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), h⟩)
  isIndepSet_of_mem {s} hs := by
    rcases Multiset.mem_cons.mp hs with rfl | hs
    · exact hi₁
    · rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact hi₂
      · exact (Multiset.notMem_zero _ hs).elim

/-- Underlying multiset of parts of `stablePartitionOfTwoSets`. -/
@[simp]
theorem parts_stablePartitionOfTwoSets {V : Type*} {G : SimpleGraph V} (s₁ s₂ : Set V)
    (h12 : Disjoint s₁ s₂) (hcov : ∀ v : V, v ∈ s₁ ∨ v ∈ s₂)
    (hi₁ : G.IsIndepSet s₁) (hi₂ : G.IsIndepSet s₂) :
    (stablePartitionOfTwoSets s₁ s₂ h12 hcov hi₁ hi₂).parts = s₁ ::ₘ s₂ ::ₘ 0 := by rfl

/-- Construct a `StablePartition G 3` from three pairwise disjoint independent sets covering `V`. -/
def stablePartitionOfThreeSets {V : Type*} {G : SimpleGraph V} (s₁ s₂ s₃ : Set V)
    (h12 : Disjoint s₁ s₂) (h13 : Disjoint s₁ s₃) (h23 : Disjoint s₂ s₃)
    (hcov : ∀ v : V, v ∈ s₁ ∨ v ∈ s₂ ∨ v ∈ s₃)
    (hi₁ : G.IsIndepSet s₁) (hi₂ : G.IsIndepSet s₂) (hi₃ : G.IsIndepSet s₃) :
    StablePartition G 3 where
  parts := s₁ ::ₘ s₂ ::ₘ s₃ ::ₘ 0
  card_parts := rfl
  pairwise_disjoint :=
    pairwise_disjoint_cons_tb.mpr ⟨pairwise_disjoint_cons_tb.mpr
      ⟨pairwise_disjoint_cons_tb.mpr ⟨Multiset.pairwise_zero _,
        fun _ h ↦ (Multiset.notMem_zero _ h).elim⟩,
        fun b hb ↦ (Multiset.mem_cons.mp hb).elim (fun h ↦ h ▸ h23)
          fun h ↦ (Multiset.notMem_zero _ h).elim⟩,
      fun b hb ↦ (Multiset.mem_cons.mp hb).elim (fun h ↦ h ▸ h12)
        fun hb' ↦ (Multiset.mem_cons.mp hb').elim (fun h ↦ h ▸ h13)
          fun h ↦ (Multiset.notMem_zero _ h).elim⟩
  exists_mem v := by
    rcases hcov v with h | h | h
    · exact ⟨s₁, Multiset.mem_cons_self _ _, h⟩
    · exact ⟨s₂, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), h⟩
    · exact ⟨s₃, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
        (Multiset.mem_cons_self _ _)), h⟩
  isIndepSet_of_mem {s} hs := by
    rcases Multiset.mem_cons.mp hs with rfl | hs
    · exact hi₁
    · rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact hi₂
      · rcases Multiset.mem_cons.mp hs with rfl | hs
        · exact hi₃
        · exact (Multiset.notMem_zero _ hs).elim

/-- Underlying multiset of parts of `stablePartitionOfThreeSets`. -/
@[simp]
theorem parts_stablePartitionOfThreeSets {V : Type*} {G : SimpleGraph V} (s₁ s₂ s₃ : Set V)
    (h12 : Disjoint s₁ s₂) (h13 : Disjoint s₁ s₃) (h23 : Disjoint s₂ s₃)
    (hcov : ∀ v : V, v ∈ s₁ ∨ v ∈ s₂ ∨ v ∈ s₃)
    (hi₁ : G.IsIndepSet s₁) (hi₂ : G.IsIndepSet s₂) (hi₃ : G.IsIndepSet s₃) :
    (stablePartitionOfThreeSets s₁ s₂ s₃ h12 h13 h23 hcov hi₁ hi₂ hi₃).parts =
      s₁ ::ₘ s₂ ::ₘ s₃ ::ₘ 0 := by rfl

/-! ### Tree Bipartition `treeBipartition` and Uniqueness -/

/-- The canonical bipartition of a tree `T` viewed as a stable `3`-partition `{X, Y, ∅}`. -/
private theorem empty_isIndepSet {V : Type*} (G : SimpleGraph V) : G.IsIndepSet (∅ : Set V) :=
  fun _ hx _ _ _ ↦ hx.elim

private theorem coloringTwo_isIndepSet {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (j : Fin 2) : T.IsIndepSet {v : V | hT.coloringTwo v = j} :=
  fun _ hu _ hv _ hadj ↦ hT.coloringTwo.valid hadj (hu.trans hv.symm)

/-- The canonical bipartition of a tree `T` viewed as a stable `3`-partition `{X, Y, ∅}`. -/
noncomputable def treeBipartition {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) :
    StablePartition T 3 :=
  stablePartitionOfThreeSets {v | hT.coloringTwo v = 0} {v | hT.coloringTwo v = 1} ∅
    (Set.disjoint_left.mpr fun _ h0 h1 ↦ Fin.zero_ne_one (h0.symm.trans h1))
    disjoint_bot_right disjoint_bot_right
    (fun v ↦ by
      have hv : (hT.coloringTwo v).val = 0 ∨ (hT.coloringTwo v).val = 1 := by
        have := (hT.coloringTwo v).isLt; omega
      exact hv.elim (fun h ↦ Or.inl (Fin.ext h))
        (fun h ↦ Or.inr (Or.inl (Fin.ext (by simpa using h)))))
    (coloringTwo_isIndepSet hT 0) (coloringTwo_isIndepSet hT 1) (empty_isIndepSet T)

/-- The canonical bipartition `treeBipartition hT` contains the empty set as a part. -/
@[simp]
theorem empty_mem_treeBipartition {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) :
    (∅ : Set V) ∈ (treeBipartition hT).parts := by
  rw [treeBipartition, parts_stablePartitionOfThreeSets]
  exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))

private theorem split_of_empty_mem_tree {V : Type*} {T : SimpleGraph V}
    (P : StablePartition T 3) (hP : (∅ : Set V) ∈ P.parts) (r : V) :
    ∃ S : Set V, P.parts = P.partOf r ::ₘ S ::ₘ (∅ : Set V) ::ₘ 0 ∧
      Disjoint (P.partOf r) S ∧ ∀ v : V, v ∈ P.partOf r ∨ v ∈ S := by
  classical
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hP
  have hRc : R.card = 2 := by
    have hc := congr_arg Multiset.card hR
    rw [P.card_parts, Multiset.card_cons] at hc; omega
  have hr_ne : P.partOf r ≠ ∅ := (P.partOf_nonempty r).ne_empty
  have hr_mem : P.partOf r ∈ R :=
    (Multiset.mem_cons.mp (hR ▸ P.partOf_mem r)).resolve_left hr_ne
  obtain ⟨S, hS⟩ := Multiset.exists_cons_of_mem hr_mem
  have hSc : S.card = 1 := by
    have hc := congr_arg Multiset.card hS
    rw [hRc, Multiset.card_cons] at hc; omega
  have hSne0 : S ≠ 0 := fun h ↦ by simp [h] at hSc
  obtain ⟨t, ht⟩ := Multiset.exists_mem_of_ne_zero hSne0
  obtain ⟨R', hR'⟩ := Multiset.exists_cons_of_mem ht
  have hR'0 : R' = 0 := Multiset.card_eq_zero.mp (by
    have hc := congr_arg Multiset.card hR'; rw [hSc, Multiset.card_cons] at hc; omega)
  have hPparts : P.parts = P.partOf r ::ₘ t ::ₘ (∅ : Set V) ::ₘ 0 := by
    rw [hR, hS, hR', hR'0, Multiset.cons_swap (∅ : Set V) (P.partOf r)]
    congr 1; exact Multiset.cons_swap _ _ 0
  have hp := (pairwise_disjoint_cons_tb.mp (hPparts ▸ P.pairwise_disjoint)).2
  refine ⟨t, hPparts, hp t (Multiset.mem_cons_self _ _), fun v ↦ ?_⟩
  obtain ⟨s, hs, hvs⟩ := P.exists_mem v
  rw [hPparts, Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_cons] at hs
  rcases hs with rfl | rfl | rfl | hs
  · exact Or.inl hvs
  · exact Or.inr hvs
  · exact False.elim hvs
  · exact (Multiset.notMem_zero _ hs).elim

/-- Any stable `3`-partition of a tree `T` containing an empty part equals `treeBipartition hT`. -/
theorem eq_treeBipartition_of_empty_mem {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {P : StablePartition T 3} (hP : (∅ : Set V) ∈ P.parts) : P = treeBipartition hT := by
  obtain ⟨r⟩ := hT.connected.nonempty
  obtain ⟨SP, hPparts, hPd, hPcov⟩ := split_of_empty_mem_tree P hP r
  obtain ⟨SQ, hQparts, hQd, hQcov⟩ :=
    split_of_empty_mem_tree (treeBipartition hT) (empty_mem_treeBipartition hT) r
  have hstep : ∀ {u x : V}, T.Adj u x →
      ∀ {A B : Set V}, Disjoint A B → (∀ z, z ∈ A ∨ z ∈ B) →
      T.IsIndepSet A → T.IsIndepSet B → (u ∈ A ↔ x ∈ B) ∧ (u ∈ B ↔ x ∈ A) := by
    intro u x hadj A B hAB hcov hA hB
    rcases hcov u with hu | hu <;> rcases hcov x with hx | hx
    · exact False.elim (hA hu hx hadj.ne hadj)
    · exact ⟨iff_of_true hu hx,
        iff_of_false (Set.disjoint_left.mp hAB hu) (Set.disjoint_right.mp hAB hx)⟩
    · exact ⟨iff_of_false (Set.disjoint_right.mp hAB hu) (Set.disjoint_left.mp hAB hx),
        iff_of_true hu hx⟩
    · exact False.elim (hB hu hx hadj.ne hadj)
  have hwalk : ∀ {u v : V}, T.Walk u v →
      ((v ∈ P.partOf r ↔ v ∈ (treeBipartition hT).partOf r) ∧ (v ∈ SP ↔ v ∈ SQ)) →
      ((u ∈ P.partOf r ↔ u ∈ (treeBipartition hT).partOf r) ∧ (u ∈ SP ↔ u ∈ SQ)) := by
    intro u v w
    induction w with
    | nil => exact id
    | @cons u x _ hadj _ ih =>
      intro hv
      have ih' := ih hv
      have hPux := hstep hadj hPd hPcov (P.isIndepSet_partOf r) (P.isIndepSet_of_mem
        (hPparts ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
      have hQux := hstep hadj hQd hQcov ((treeBipartition hT).isIndepSet_partOf r)
        ((treeBipartition hT).isIndepSet_of_mem
          (hQparts ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
      exact ⟨hPux.1.trans (ih'.2.trans hQux.1.symm), hPux.2.trans (ih'.1.trans hQux.2.symm)⟩
  have hr : (r ∈ P.partOf r ↔ r ∈ (treeBipartition hT).partOf r) ∧ (r ∈ SP ↔ r ∈ SQ) :=
    ⟨iff_of_true (P.mem_partOf_self r) ((treeBipartition hT).mem_partOf_self r),
      iff_of_false (Set.disjoint_left.mp hPd (P.mem_partOf_self r))
        (Set.disjoint_left.mp hQd ((treeBipartition hT).mem_partOf_self r))⟩
  have hPeq : P.partOf r = (treeBipartition hT).partOf r :=
    Set.ext fun v ↦ (hwalk (hT.connected v r).some hr).1
  have hSeq : SP = SQ := Set.ext fun v ↦ (hwalk (hT.connected v r).some hr).2
  exact StablePartition.ext (by rw [hPparts, hQparts, hPeq, hSeq])

/-- A stable `3`-partition of a tree `T` contains `∅` iff it equals `treeBipartition hT`. -/
theorem empty_mem_iff_eq_treeBipartition {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (P : StablePartition T 3) : (∅ : Set V) ∈ P.parts ↔ P = treeBipartition hT :=
  ⟨eq_treeBipartition_of_empty_mem hT, fun h ↦ h ▸ empty_mem_treeBipartition hT⟩

/-! ### Canonical Ordered Bipartition Parts `treeSmallerPart` and `treeLargerPart` -/

section TreeParts

variable {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)

/-- The smaller bipartition set `X` of a finite tree `T` (`|X| ≤ |Y|`). -/
noncomputable def treeSmallerPart : Finset V :=
  let s₀ := Finset.univ.filter (hT.coloringTwo · = 0)
  let s₁ := Finset.univ.filter (hT.coloringTwo · = 1)
  if s₀.card ≤ s₁.card then s₀ else s₁

/-- The larger bipartition set `Y` of a finite tree `T` (`|X| ≤ |Y|`). -/
noncomputable def treeLargerPart : Finset V :=
  let s₀ := Finset.univ.filter (hT.coloringTwo · = 0)
  let s₁ := Finset.univ.filter (hT.coloringTwo · = 1)
  if s₀.card ≤ s₁.card then s₁ else s₀

/-- Cardinality inequality `|X| ≤ |Y|` between the two canonical bipartition parts. -/
theorem treeSmallerPart_card_le : (treeSmallerPart hT).card ≤ (treeLargerPart hT).card := by
  rw [treeSmallerPart, treeLargerPart]
  split_ifs with h
  · exact h
  · omega

/-- Disjointness of `treeSmallerPart hT` and `treeLargerPart hT`. -/
theorem disjoint_treeSmallerPart_treeLargerPart :
    Disjoint (treeSmallerPart hT) (treeLargerPart hT) := by
  rw [treeSmallerPart, treeLargerPart]
  have hd : Disjoint (Finset.univ.filter (hT.coloringTwo · = 0))
      (Finset.univ.filter (hT.coloringTwo · = 1)) :=
    Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ Fin.zero_ne_one (h0.symm.trans h1)
  split_ifs <;> [exact hd; exact hd.symm]

/-- `treeSmallerPart hT ∪ treeLargerPart hT = Finset.univ`. -/
theorem treeSmallerPart_union_treeLargerPart [DecidableEq V] :
    treeSmallerPart hT ∪ treeLargerPart hT = Finset.univ := by
  rw [treeSmallerPart, treeLargerPart]
  have hu : Finset.univ.filter (hT.coloringTwo · = 0) ∪
      Finset.univ.filter (hT.coloringTwo · = 1) = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [iff_true]
    have hv : (hT.coloringTwo v).val = 0 ∨ (hT.coloringTwo v).val = 1 := by
      have := (hT.coloringTwo v).isLt; omega
    exact hv.elim (fun h ↦ Or.inl (Fin.ext h))
      (fun h ↦ Or.inr (Fin.ext (by simpa using h)))
  split_ifs
  · exact hu
  · rw [Finset.union_comm]; exact hu

/-- `|X| + |Y| = n` for a finite tree of order `n`. -/
theorem card_treeSmallerPart_add_treeLargerPart :
    (treeSmallerPart hT).card + (treeLargerPart hT).card = Fintype.card V := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_treeSmallerPart_treeLargerPart hT),
    treeSmallerPart_union_treeLargerPart hT, Finset.card_univ]

/-- `T` is bipartite with parts `(treeSmallerPart hT : Set V)` and `(treeLargerPart hT : Set V)`. -/
theorem isBipartiteWith_treeParts :
    T.IsBipartiteWith (treeSmallerPart hT : Set V) (treeLargerPart hT : Set V) where
  disjoint := Finset.disjoint_coe.mpr (disjoint_treeSmallerPart_treeLargerPart hT)
  mem_of_adj {v w} hadj := by
    classical
    have hcov : ∀ z : V, z ∈ (treeSmallerPart hT : Set V) ∨ z ∈ (treeLargerPart hT : Set V) :=
      fun z ↦ Finset.mem_union.mp
        ((treeSmallerPart_union_treeLargerPart hT).symm ▸ Finset.mem_univ z)
    have hind : ∀ z₁ z₂ : V, T.Adj z₁ z₂ →
        ¬ (z₁ ∈ treeSmallerPart hT ∧ z₂ ∈ treeSmallerPart hT) ∧
        ¬ (z₁ ∈ treeLargerPart hT ∧ z₂ ∈ treeLargerPart hT) := fun z₁ z₂ h ↦ by
      rw [treeSmallerPart, treeLargerPart]
      split_ifs <;>
        exact ⟨fun ⟨h1, h2⟩ ↦ hT.coloringTwo.valid h ((Finset.mem_filter.mp h1).2.trans
            (Finset.mem_filter.mp h2).2.symm),
          fun ⟨h1, h2⟩ ↦ hT.coloringTwo.valid h ((Finset.mem_filter.mp h1).2.trans
            (Finset.mem_filter.mp h2).2.symm)⟩
    rcases hcov v with hv | hv <;> rcases hcov w with hw | hw
    · exact False.elim ((hind v w hadj).1 ⟨hv, hw⟩)
    · exact Or.inl ⟨hv, hw⟩
    · exact Or.inr ⟨hv, hw⟩
    · exact False.elim ((hind v w hadj).2 ⟨hv, hw⟩)

/-- Decomposition of `(treeBipartition hT).parts` as `{X, Y, ∅}`. -/
theorem treeBipartition_parts_eq :
    (treeBipartition hT).parts =
      (treeSmallerPart hT : Set V) ::ₘ (treeLargerPart hT : Set V) ::ₘ (∅ : Set V) ::ₘ 0 := by
  have hcoe : ∀ j : Fin 2, (Finset.univ.filter (hT.coloringTwo · = j) : Set V) =
      {v : V | hT.coloringTwo v = j} := fun j ↦ by ext v; simp
  rw [treeBipartition, parts_stablePartitionOfThreeSets, treeSmallerPart, treeLargerPart]
  split_ifs
  · rw [hcoe 0, hcoe 1]
  · rw [hcoe 0, hcoe 1, Multiset.cons_swap]

/-- Membership characterization of `partOf v` in `treeBipartition hT`. -/
theorem treeBipartition_partOf_eq [DecidableEq V] (v : V) :
    (treeBipartition hT).partOf v =
      if v ∈ treeSmallerPart hT then (treeSmallerPart hT : Set V)
      else (treeLargerPart hT : Set V) := by
  split_ifs with hv
  · exact StablePartition.partOf_eq_of_mem _
      ((treeBipartition_parts_eq hT).symm ▸ Multiset.mem_cons_self _ _) hv
  · have hvY : v ∈ treeLargerPart hT :=
      (Finset.mem_union.mp ((treeSmallerPart_union_treeLargerPart hT).symm ▸
        Finset.mem_univ v)).resolve_left hv
    exact StablePartition.partOf_eq_of_mem _
      ((treeBipartition_parts_eq hT).symm ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      hvY

/-- For a nontrivial tree (`2 ≤ Fintype.card V`), the smaller bipartition part `X` is nonempty. -/
theorem treeSmallerPart_nonempty (hn : 2 ≤ Fintype.card V) :
    (treeSmallerPart hT).Nonempty := by
  classical
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨w, _⟩ := hT.connected.exists_isPath u v
  have hmem := (isBipartiteWith_treeParts hT).mem_of_adj
    (w.adj_snd (SimpleGraph.Walk.not_nil_of_ne huv))
  rw [hemp, Finset.coe_empty] at hmem
  rcases hmem with ⟨hu, _⟩ | ⟨_, hw'⟩
  · exact hu
  · exact hw'

/-- For any finite tree, the larger bipartition part `Y` is nonempty. -/
theorem treeLargerPart_nonempty : (treeLargerPart hT).Nonempty := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  have hsum := card_treeSmallerPart_add_treeLargerPart hT
  have hle := treeSmallerPart_card_le hT
  exact Finset.card_pos.mp (by omega)

/-- Any bipartition `A, B` covering `V` has the same unordered pair of cardinalities
`{|X|, |Y|}`. -/
theorem isBipartiteWith_card_eq [DecidableEq V] {A B : Finset V}
    (hAB : T.IsBipartiteWith (A : Set V) (B : Set V)) (hcov : A ∪ B = Finset.univ) :
    (A.card = (treeSmallerPart hT).card ∧ B.card = (treeLargerPart hT).card) ∨
      (A.card = (treeLargerPart hT).card ∧ B.card = (treeSmallerPart hT).card) := by
  have hiA : T.IsIndepSet (A : Set V) := by
    intro u hu v hv _ hadj
    rcases hAB.mem_of_adj hadj with ⟨_, h⟩ | ⟨h, _⟩
    · exact Set.disjoint_left.mp hAB.disjoint hv h
    · exact Set.disjoint_left.mp hAB.disjoint hu h
  have hiB : T.IsIndepSet (B : Set V) := by
    intro u hu v hv _ hadj
    rcases hAB.mem_of_adj hadj with ⟨h, _⟩ | ⟨_, h⟩
    · exact Set.disjoint_left.mp hAB.disjoint h hu
    · exact Set.disjoint_left.mp hAB.disjoint h hv
  let P := stablePartitionOfThreeSets (A : Set V) (B : Set V) ∅
    hAB.disjoint disjoint_bot_right disjoint_bot_right
    (fun v ↦ (Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ v)).imp id Or.inl)
    hiA hiB (empty_isIndepSet T)
  have hP0 : (∅ : Set V) ∈ P.parts := by
    dsimp only [P]; rw [parts_stablePartitionOfThreeSets]
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hPeq : P = treeBipartition hT := eq_treeBipartition_of_empty_mem hT hP0
  have hparts : (A : Set V) ::ₘ (B : Set V) ::ₘ (∅ : Set V) ::ₘ 0 =
      (treeSmallerPart hT : Set V) ::ₘ (treeLargerPart hT : Set V) ::ₘ (∅ : Set V) ::ₘ 0 := by
    rw [← treeBipartition_parts_eq hT, ← congr_arg StablePartition.parts hPeq]
    exact (parts_stablePartitionOfThreeSets _ _ _ _ _ _ _ _ _ _).symm
  have hdrop : ((A : Set V) ::ₘ (B : Set V) ::ₘ 0) =
      ((treeSmallerPart hT : Set V) ::ₘ (treeLargerPart hT : Set V) ::ₘ 0) := by
    have hs : ((A : Set V) ::ₘ (B : Set V) ::ₘ 0) + {(∅ : Set V)} =
        ((treeSmallerPart hT : Set V) ::ₘ (treeLargerPart hT : Set V) ::ₘ 0) + {(∅ : Set V)} := by
      simpa [Multiset.cons_swap] using hparts
    exact Multiset.add_left_inj.mp hs
  have hmemA : (A : Set V) ∈
      ((treeSmallerPart hT : Set V) ::ₘ (treeLargerPart hT : Set V) ::ₘ 0) :=
    hdrop ▸ Multiset.mem_cons_self _ _
  rcases Multiset.mem_cons.mp hmemA with hA1 | hA2
  · have hB : (B : Set V) = (treeLargerPart hT : Set V) := Multiset.singleton_inj.mp (by
      exact (Multiset.cons_inj_right (A : Set V)).mp (by rw [← hA1] at hdrop; exact hdrop))
    exact Or.inl ⟨congr_arg Finset.card (Finset.coe_injective hA1),
      congr_arg Finset.card (Finset.coe_injective hB)⟩
  · have hA2' : (A : Set V) = (treeLargerPart hT : Set V) := Multiset.mem_singleton.mp hA2
    have hB : (B : Set V) = (treeSmallerPart hT : Set V) := by
      have hc : (A : Set V) ::ₘ (B : Set V) ::ₘ 0 =
          (A : Set V) ::ₘ (treeSmallerPart hT : Set V) ::ₘ 0 := by
        rw [hdrop, hA2', Multiset.cons_swap]
      exact Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp hc)
    exact Or.inr ⟨congr_arg Finset.card (Finset.coe_injective hA2'),
      congr_arg Finset.card (Finset.coe_injective hB)⟩

/-- Isomorphic finite trees have equal `treeSmallerPart` cardinalities. -/
theorem card_treeSmallerPart_iso_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (e : T₁ ≃g T₂) :
    (treeSmallerPart hT₁).card = (treeSmallerPart hT₂).card := by
  classical
  let A : Finset V₂ := (treeSmallerPart hT₁).map e.toEquiv.toEmbedding
  let B : Finset V₂ := (treeLargerPart hT₁).map e.toEquiv.toEmbedding
  have hAB : T₂.IsBipartiteWith (A : Set V₂) (B : Set V₂) :=
    { disjoint := by
        dsimp only [A, B]; rw [Finset.coe_map, Finset.coe_map]
        exact Set.disjoint_image_of_injective e.injective
          (Finset.disjoint_coe.mpr (disjoint_treeSmallerPart_treeLargerPart hT₁))
      mem_of_adj := fun {x y} hxy ↦ by
        have hadj : T₁.Adj (e.symm x) (e.symm y) := by simpa using e.symm.map_adj_iff.mpr hxy
        rcases (isBipartiteWith_treeParts hT₁).mem_of_adj hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨_, hx, e.apply_symm_apply x⟩),
            Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨_, hy, e.apply_symm_apply y⟩)⟩
        · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨_, hx, e.apply_symm_apply x⟩),
            Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨_, hy, e.apply_symm_apply y⟩)⟩ }
  have hcov : A ∪ B = Finset.univ := by
    ext x; simp only [A, B, Finset.mem_union, Finset.mem_map, Equiv.toEmbedding_apply,
      Finset.mem_univ, iff_true]
    obtain h | h := Finset.mem_union.mp
      ((treeSmallerPart_union_treeLargerPart hT₁).symm ▸ Finset.mem_univ (e.symm x))
    · exact Or.inl ⟨e.symm x, h, e.apply_symm_apply x⟩
    · exact Or.inr ⟨e.symm x, h, e.apply_symm_apply x⟩
  rcases isBipartiteWith_card_eq hT₂ hAB hcov with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · simpa [A, Finset.card_map] using hA
  · have hle₁ := treeSmallerPart_card_le hT₁
    have hle₂ := treeSmallerPart_card_le hT₂
    simp only [A, B, Finset.card_map] at hA hB
    omega

end TreeParts

/-! ### Vertex Count `|V(B_3(T))| = 2 ^ (n - 2)` -/

/-- Any graph having a stable `3`-partition with three nonempty parts (`∅ ∉ P.parts`) has at
least `3` vertices. -/
theorem three_le_card_of_empty_notMem {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : StablePartition G 3} (hP : (∅ : Set V) ∉ P.parts) : 3 ≤ Fintype.card V := by
  obtain ⟨s₁, s₂, s₃, hparts⟩ := multiset_card_three_exists_tb P.card_parts
  have hs1 : s₁.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
    hP (h ▸ hparts ▸ Multiset.mem_cons_self _ _)
  have hs2 : s₂.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
    hP (h ▸ hparts ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hs3 : s₃.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
    hP (h ▸ hparts ▸ Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  obtain ⟨x₁, hx₁⟩ := hs1; obtain ⟨x₂, hx₂⟩ := hs2; obtain ⟨x₃, hx₃⟩ := hs3
  have hp1 := (pairwise_disjoint_cons_tb.mp (hparts ▸ P.pairwise_disjoint)).2
  have hp2 := (pairwise_disjoint_cons_tb.mp (pairwise_disjoint_cons_tb.mp
    (hparts ▸ P.pairwise_disjoint)).1).2
  have h12 : x₁ ≠ x₂ := fun h ↦
    Set.disjoint_left.mp (hp1 s₂ (Multiset.mem_cons_self _ _)) hx₁ (h ▸ hx₂)
  have h13 : x₁ ≠ x₃ := fun h ↦
    Set.disjoint_left.mp (hp1 s₃ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
      hx₁ (h ▸ hx₃)
  have h23 : x₂ ≠ x₃ := fun h ↦
    Set.disjoint_left.mp (hp2 s₃ (Multiset.mem_cons_self _ _)) hx₂ (h ▸ hx₃)
  let f : Fin 3 → V := fun i ↦ match i with | 0 => x₁ | 1 => x₂ | 2 => x₃
  have hinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f]
  simpa using Fintype.card_le_of_injective f hinj

private theorem natCard_tree_induce_compl_step {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    ∃ (v : V) (T' : SimpleGraph ({u : V // u ≠ v})),
      T'.IsTree ∧ Fintype.card ({u : V // u ≠ v}) = Fintype.card V - 1 ∧
      Nat.card (StablePartition T 3) = 2 * Nat.card (StablePartition T' 3) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨w, hvw, hw_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  let s : Set V := {u : V | u ≠ v}
  let T' : SimpleGraph s := T.induce s
  have hT' : T'.IsTree :=
    ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce s⟩
  have hcard' : Fintype.card s = Fintype.card V - 1 := by
    rw [Fintype.card_subtype]; simp [s, Finset.filter_ne']
  let res : StablePartition T 3 → StablePartition T' 3 := fun P ↦
    { parts := P.parts.map (Subtype.val ⁻¹' ·)
      card_parts := by rw [Multiset.card_map, P.card_parts]
      pairwise_disjoint := by
        obtain ⟨l, hl, hp⟩ := P.pairwise_disjoint
        exact ⟨l.map (Subtype.val ⁻¹' ·), by simp [hl],
          hp.map _ fun _ _ hab ↦ hab.preimage Subtype.val⟩
      exists_mem := fun ⟨u, hu⟩ ↦
        let ⟨p, hp, hup⟩ := P.exists_mem u
        ⟨Subtype.val ⁻¹' p, Multiset.mem_map.mpr ⟨p, hp, rfl⟩, hup⟩
      isIndepSet_of_mem := fun {t} ht ↦ by
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ht
        rintro ⟨a, _⟩ ha ⟨b, _⟩ hb hne hadj
        exact P.isIndepSet_of_mem hp ha hb (fun h ↦ hne (Subtype.ext h)) hadj }
  have hfiber : ∀ Q : StablePartition T' 3,
      Nat.card {P : StablePartition T 3 // res P = Q} = 2 := fun Q ↦ by
    let w' : s := ⟨w, (T.ne_of_adj hvw).symm⟩
    obtain ⟨RQ, hQparts, hRQ⟩ := Q.exists_cons_partOf w'
    have hRQc : RQ.card = 2 := by
      have hc := congr_arg Multiset.card hQparts
      rw [Q.card_parts, Multiset.card_cons] at hc; omega
    obtain ⟨t₁, t₂, ht₁₂⟩ := multiset_card_two_exists_tb hRQc
    have ht_ne : t₁ ≠ t₂ := by
      intro heq; subst heq
      have hdisj := (pairwise_disjoint_cons_tb.mp
        (pairwise_disjoint_cons_tb.mp (ht₁₂ ▸ (hQparts ▸ Q.pairwise_disjoint))).1).2
        t₁ (Multiset.mem_cons_self _ _)
      have ht_empty : t₁ = ∅ := disjoint_self.mp hdisj
      have hnt : Nontrivial s := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨a, b, hab⟩ := exists_pair_ne s
      have heq_univ : Q.partOf w' = Set.univ := Set.eq_univ_iff_forall.mpr fun u ↦ by
        obtain ⟨p, hp, hup⟩ := Q.exists_mem u
        rw [hQparts, ht₁₂, Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_cons] at hp
        rcases hp with rfl | rfl | rfl | hp
        · exact hup
        · exact False.elim (Set.notMem_empty u (ht_empty ▸ hup))
        · exact False.elim (Set.notMem_empty u (ht_empty ▸ hup))
        · exact (Multiset.notMem_zero _ hp).elim
      obtain ⟨p, _⟩ := hT'.connected.exists_isPath a b
      exact Q.not_adj_of_mem_same_part (Q.partOf_mem w') (heq_univ ▸ Set.mem_univ _)
        (heq_univ ▸ Set.mem_univ _) (p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hab))
    have hdisj_of : ∀ t ∈ RQ, v ∉ (Subtype.val '' t : Set V) ∧
        (∀ x ∈ Subtype.val '' t, ¬ T.Adj v x) := fun t ht ↦ by
      refine ⟨fun ⟨u, _, huv⟩ ↦ u.2 huv, fun x ⟨u, hu, hux⟩ hadj ↦ ?_⟩
      subst hux
      have huw : u.1 = w := hw_uniq u.1 hadj
      exact (hRQ t ht).1 (by rwa [show w' = u from Subtype.ext huw.symm])
    have lift_indep : ∀ t : Set s, t ∈ Q.parts → T.IsIndepSet (Subtype.val '' t) := by
      intro t ht; rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hadj
      exact Q.isIndepSet_of_mem ht ha hb (fun h ↦ hne (congr_arg Subtype.val h)) hadj
    let mkLift : ∀ (t_sel t_oth : Set s),
        RQ = t_sel ::ₘ t_oth ::ₘ 0 → StablePartition T 3 := fun t_sel t_oth hR ↦
      have hsel_mem : t_sel ∈ RQ := hR ▸ Multiset.mem_cons_self _ _
      have hoth_mem : t_oth ∈ RQ := hR ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
      have hQ' : Q.parts = Q.partOf w' ::ₘ t_sel ::ₘ t_oth ::ₘ 0 := by rw [hQparts, hR]
      have hpQ := pairwise_disjoint_cons_tb.mp (hQ' ▸ Q.pairwise_disjoint)
      have hpR := pairwise_disjoint_cons_tb.mp hpQ.1
      stablePartitionOfThreeSets (Subtype.val '' Q.partOf w')
        (insert v (Subtype.val '' t_sel)) (Subtype.val '' t_oth)
        (Set.disjoint_insert_right.mpr ⟨fun ⟨u, _, hu⟩ ↦ u.2 hu,
          Set.disjoint_image_of_injective Subtype.val_injective
            (hpQ.2 t_sel (Multiset.mem_cons_self _ _))⟩)
        (Set.disjoint_image_of_injective Subtype.val_injective
          (hpQ.2 t_oth (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))
        (Set.disjoint_insert_left.mpr ⟨(hdisj_of t_oth hoth_mem).1,
          Set.disjoint_image_of_injective Subtype.val_injective
            (hpR.2 t_oth (Multiset.mem_cons_self _ _))⟩)
        (fun x ↦ by
          by_cases hxv : x = v
          · subst hxv; exact Or.inr (Or.inl (Set.mem_insert x _))
          · obtain ⟨p, hp, hxp⟩ := Q.exists_mem ⟨x, hxv⟩
            rw [hQ', Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_cons] at hp
            rcases hp with rfl | rfl | rfl | hp
            · exact Or.inl ⟨⟨x, hxv⟩, hxp, rfl⟩
            · exact Or.inr (Or.inl (Set.mem_insert_of_mem v ⟨⟨x, hxv⟩, hxp, rfl⟩))
            · exact Or.inr (Or.inr ⟨⟨x, hxv⟩, hxp, rfl⟩)
            · exact (Multiset.notMem_zero _ hp).elim)
        (lift_indep _ (Q.partOf_mem w'))
        (fun a ha b hb hne hadj ↦ by
          rcases Set.mem_insert_iff.mp ha with rfl | ⟨a', ha', rfl⟩ <;>
            rcases Set.mem_insert_iff.mp hb with rfl | ⟨b', hb', rfl⟩
          · exact hne rfl
          · exact (hdisj_of t_sel hsel_mem).2 _ ⟨b', hb', rfl⟩ hadj
          · exact (hdisj_of t_sel hsel_mem).2 _ ⟨a', ha', rfl⟩ hadj.symm
          · exact lift_indep _ (hQparts ▸ Multiset.mem_cons_of_mem hsel_mem)
              ⟨a', ha', rfl⟩ ⟨b', hb', rfl⟩ hne hadj)
        (lift_indep _ (hQparts ▸ Multiset.mem_cons_of_mem hoth_mem))
    have hmk_parts : ∀ t_sel t_oth hR, (mkLift t_sel t_oth hR).parts =
        Subtype.val '' Q.partOf w' ::ₘ insert v (Subtype.val '' t_sel) ::ₘ
          Subtype.val '' t_oth ::ₘ 0 := fun _ _ _ ↦
      parts_stablePartitionOfThreeSets _ _ _ _ _ _ _ _ _ _
    have hpre_ins : ∀ t : Set s, Subtype.val ⁻¹' insert v (Subtype.val '' t) = t := fun t ↦ by
      ext ⟨x, hx⟩
      refine ⟨?_, fun h ↦ Or.inr ⟨⟨x, hx⟩, h, rfl⟩⟩
      rintro (h | ⟨⟨y, _⟩, hy, rfl⟩)
      · exact (hx h).elim
      · exact hy
    have hres_mk : ∀ t_sel t_oth hR, res (mkLift t_sel t_oth hR) = Q :=
      fun t_sel t_oth hR ↦ by
        refine StablePartition.ext ?_
        have hpre : ∀ p : Set s, Subtype.val ⁻¹' (Subtype.val '' p) = p :=
          fun p ↦ Set.preimage_image_eq p Subtype.val_injective
        dsimp only [res]
        rw [hmk_parts t_sel t_oth hR]
        simp only [Multiset.map_cons, Multiset.map_zero, hpre, hpre_ins, hQparts, hR]
    let P₁ : {P : StablePartition T 3 // res P = Q} :=
      ⟨mkLift t₁ t₂ ht₁₂, hres_mk t₁ t₂ ht₁₂⟩
    let P₂ : {P : StablePartition T 3 // res P = Q} :=
      ⟨mkLift t₂ t₁ (by rw [ht₁₂, Multiset.cons_swap]),
        hres_mk t₂ t₁ (by rw [ht₁₂, Multiset.cons_swap])⟩
    have hP12 : P₁ ≠ P₂ := fun h ↦ by
      have hp := congr_arg (fun x : {P : StablePartition T 3 // res P = Q} ↦
        (Subtype.val ⁻¹' x.1.partOf v : Set s)) h
      have hp1 : P₁.1.partOf v = insert v (Subtype.val '' t₁) :=
        StablePartition.partOf_eq_of_mem _
          (hmk_parts t₁ t₂ ht₁₂ ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
          (Set.mem_insert v _)
      have hp2 : P₂.1.partOf v = insert v (Subtype.val '' t₂) :=
        StablePartition.partOf_eq_of_mem _ (hmk_parts t₂ t₁ (by rw [ht₁₂, Multiset.cons_swap]) ▸
          Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (Set.mem_insert v _)
      rw [hp1, hp2, hpre_ins, hpre_ins] at hp
      exact ht_ne hp
    have hmem_fib : ∀ P : {P : StablePartition T 3 // res P = Q}, P = P₁ ∨ P = P₂ := by
      rintro ⟨P, hPQ⟩
      let t_v : Set s := Subtype.val ⁻¹' P.partOf v
      have htv_mem : t_v ∈ Q.parts := by
        rw [← hPQ]; exact Multiset.mem_map.mpr ⟨P.partOf v, P.partOf_mem v, rfl⟩
      have htv_nw : w' ∉ t_v := fun hw' ↦
        P.not_adj_of_mem_same_part (P.partOf_mem v) (P.mem_partOf_self v) hw' hvw
      have htv_R : t_v ∈ RQ :=
        (Multiset.mem_cons.mp (hQparts ▸ htv_mem)).resolve_left fun h ↦
          htv_nw (h ▸ Q.mem_partOf_self w')
      have heq_mk : ∀ t_sel t_oth hR, t_v = t_sel → P = mkLift t_sel t_oth hR := by
        intro t_sel t_oth hR htv
        refine StablePartition.eq_of_forall_partOf_eq fun x ↦ ?_
        have hx_lift : ∀ (x : s),
            (mkLift t_sel t_oth hR).partOf x.1 =
              if x ∈ t_sel then insert v (Subtype.val '' t_sel)
              else Subtype.val '' Q.partOf x := fun x ↦ by
          by_cases hx : x ∈ t_sel
          · simp only [hx, ↓reduceIte]
            exact StablePartition.partOf_eq_of_mem _
              (hmk_parts t_sel t_oth hR ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
              (Set.mem_insert_of_mem v ⟨x, hx, rfl⟩)
          · simp only [hx, ↓reduceIte]
            have hxQ : Q.partOf x = Q.partOf w' ∨ Q.partOf x = t_oth := by
              have hxm := Q.partOf_mem x
              rw [hQparts, hR, Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_cons] at hxm
              rcases hxm with h1 | h2 | h3 | h4
              · exact Or.inl h1
              · exact False.elim (hx (h2 ▸ Q.mem_partOf_self x))
              · exact Or.inr h3
              · exact (Multiset.notMem_zero _ h4).elim
            rcases hxQ with hxQ | hxQ
            · rw [hxQ]
              exact StablePartition.partOf_eq_of_mem _
                (hmk_parts t_sel t_oth hR ▸ Multiset.mem_cons_self _ _)
                ⟨x, hxQ ▸ Q.mem_partOf_self x, rfl⟩
            · rw [hxQ]
              exact StablePartition.partOf_eq_of_mem _
                (hmk_parts t_sel t_oth hR ▸
                  Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
                ⟨x, hxQ ▸ Q.mem_partOf_self x, rfl⟩
        by_cases hxv : x = v
        · rw [hxv, (mkLift t_sel t_oth hR).partOf_eq_of_mem
            (hmk_parts t_sel t_oth hR ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
            (Set.mem_insert v _)]
          ext y
          by_cases hyv : y = v
          · simp [hyv, P.mem_partOf_self]
          · simp only [Set.mem_insert_iff, hyv, false_or, Set.mem_image, Subtype.exists]
            rw [← htv]
            exact ⟨fun hy ↦ ⟨y, hyv, hy, rfl⟩, fun ⟨_, _, hy, rfl⟩ ↦ hy⟩
        · have hxQ : Q.partOf ⟨x, hxv⟩ = Subtype.val ⁻¹' P.partOf x := by
            have hmem : Subtype.val ⁻¹' P.partOf x ∈ Q.parts := by
              rw [← hPQ]; exact Multiset.mem_map.mpr ⟨P.partOf x, P.partOf_mem x, rfl⟩
            exact Q.partOf_eq_of_mem hmem (P.mem_partOf_self x)
          rw [hx_lift ⟨x, hxv⟩]
          split_ifs with hx
          · have hxP : x ∈ P.partOf v := by rw [← htv] at hx; exact hx
            rw [P.mem_partOf_iff.mp hxP]
            ext y
            by_cases hyv : y = v
            · simp [hyv, P.mem_partOf_self]
            · simp only [Set.mem_insert_iff, hyv, false_or, Set.mem_image, Subtype.exists]
              rw [← htv]
              exact ⟨fun hy ↦ ⟨y, hyv, hy, rfl⟩, fun ⟨_, _, hy, rfl⟩ ↦ hy⟩
          · rw [hxQ]
            ext y
            by_cases hyv : y = v
            · rw [hyv]
              refine iff_of_false (fun hvp ↦ ?_) (fun ⟨⟨z, hz⟩, _, hzv⟩ ↦ hz hzv)
              have hmem_tv : (⟨x, hxv⟩ : s) ∈ t_v := by
                change x ∈ P.partOf v
                rw [P.mem_partOf_iff.mp hvp]
                exact P.mem_partOf_self x
              exact hx (htv ▸ hmem_tv)
            · simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
                exists_eq_right]
              exact ⟨fun hy ↦ ⟨hyv, hy⟩, fun ⟨_, hy⟩ ↦ hy⟩
      rw [ht₁₂, Multiset.mem_cons, Multiset.mem_cons] at htv_R
      rcases htv_R with h1 | h2 | h3
      · exact Or.inl (Subtype.ext (heq_mk t₁ t₂ ht₁₂ h1))
      · exact Or.inr (Subtype.ext (heq_mk t₂ t₁ (by rw [ht₁₂, Multiset.cons_swap]) h2))
      · exact (Multiset.notMem_zero _ h3).elim
    let e : {P : StablePartition T 3 // res P = Q} ≃ Bool :=
      { toFun := fun P ↦ decide (P = P₁)
        invFun := fun b ↦ if b then P₁ else P₂
        left_inv := fun P ↦ by rcases hmem_fib P with rfl | rfl <;> simp [hP12.symm]
        right_inv := fun b ↦ by cases b <;> simp [hP12.symm] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  refine ⟨v, T', hT', hcard', ?_⟩
  have hsig :
      StablePartition T 3 ≃ Σ Q : StablePartition T' 3, {P : StablePartition T 3 // res P = Q} :=
    { toFun := fun P ↦ ⟨res P, ⟨P, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _, rfl⟩ ↦ rfl }
  classical
  let instF1 : Fintype (StablePartition T' 3) := Fintype.ofFinite _
  let instF2 : Fintype (StablePartition T 3) := Fintype.ofFinite _
  have hfiber' : ∀ Q : StablePartition T' 3,
      Fintype.card {P : StablePartition T 3 // res P = Q} = 2 := fun Q ↦ by
    rw [← Nat.card_eq_fintype_card]; exact hfiber Q
  rw [Nat.card_congr hsig, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [hfiber', Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card (α := StablePartition T' 3), mul_comm]

/-- For a one-vertex tree, `StablePartition T 3` has cardinality `1`. -/
theorem natCard_stablePartition_tree_of_card_eq_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : Fintype.card V = 1) :
    Nat.card (StablePartition T 3) = 1 := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hsub : Subsingleton (StablePartition T 3) := ⟨fun P Q ↦ by
    obtain ⟨v₀⟩ := hT.connected.nonempty
    have huniv : ∀ S : StablePartition T 3, S.partOf v₀ = Set.univ := fun S ↦
      Set.eq_univ_iff_forall.mpr fun u ↦ Subsingleton.elim u v₀ ▸ S.mem_partOf_self v₀
    have hempty : ∀ S : StablePartition T 3, (∅ : Set V) ∈ S.parts := fun S ↦ by
      obtain ⟨R, hR, hRdisj⟩ := S.exists_cons_partOf v₀
      have hRc : R.card = 2 := by
        have hc := congr_arg Multiset.card hR; rw [S.card_parts, Multiset.card_cons] at hc; omega
      have hRne : R ≠ 0 := fun h ↦ by
        rw [h, Multiset.card_zero] at hRc; exact Nat.succ_ne_zero 1 hRc.symm
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hRne
      have ha0 : a = ∅ := by
        rw [← Set.bot_eq_empty, ← disjoint_self]
        exact Disjoint.mono_left (by rw [huniv S]; exact Set.subset_univ a) (hRdisj a ha).2
      exact hR ▸ Multiset.mem_cons_of_mem (ha0 ▸ ha)
    exact (eq_treeBipartition_of_empty_mem hT (hempty P)).trans
      (eq_treeBipartition_of_empty_mem hT (hempty Q)).symm⟩
  exact Nat.card_eq_one_iff_exists.mpr ⟨treeBipartition hT, fun P ↦ Subsingleton.elim P _⟩

private theorem natCard_stablePartition_tree_aux :
    ∀ n : ℕ, 2 ≤ n → ∀ {V : Type*} [Fintype V] {T : SimpleGraph V},
      T.IsTree → Fintype.card V = n → Nat.card (StablePartition T 3) = 2 ^ (n - 2) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hm V _ T hT hcard
    by_cases hm1 : m = 1
    · subst hm1
      have hempty : ∀ S : StablePartition T 3, (∅ : Set V) ∈ S.parts := fun S ↦ by
        by_contra hne
        have h3 := three_le_card_of_empty_notMem hne
        omega
      have hsub : Subsingleton (StablePartition T 3) := ⟨fun P Q ↦
        (eq_treeBipartition_of_empty_mem hT (hempty P)).trans
          (eq_treeBipartition_of_empty_mem hT (hempty Q)).symm⟩
      rw [Nat.card_eq_one_iff_exists.mpr ⟨treeBipartition hT, fun P ↦ Subsingleton.elim P _⟩]
      rfl
    · classical
      obtain ⟨v, T', hT', hcard', hrec⟩ := natCard_tree_induce_compl_step hT (by omega)
      have hm2 : 2 ≤ m := by omega
      have ih' := ih hm2 hT' (by omega)
      rw [hrec, ih', show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ']

/-- For any finite tree `T` of order `n ≥ 2`, `B_3(T)` has `2 ^ (n - 2)` vertices. -/
theorem natCard_stablePartition_tree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    Nat.card (StablePartition T 3) = 2 ^ (Fintype.card V - 2) :=
  natCard_stablePartition_tree_aux (Fintype.card V) hn hT rfl

/-- `Fintype.card` version of `natCard_stablePartition_tree`. -/
theorem card_stablePartition_tree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) [Fintype (StablePartition T 3)] :
    Fintype.card (StablePartition T 3) = 2 ^ (Fintype.card V - 2) := by
  rw [← Nat.card_eq_fintype_card]; exact natCard_stablePartition_tree hT hn

end Papers.arxiv_2512_10177

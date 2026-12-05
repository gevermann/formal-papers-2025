module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Bhanja, Asaf Petruschka,
   "Near-Optimal Vertex Fault-Tolerant Labels for Steiner Connectivity", arXiv:2506.23215,
   https://arxiv.org/abs/2506.23215. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23215.Defs

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subset Separation Labels (`lem:explicit-labels` and Remark)

This module unconditionally formalizes Lemma `lem:explicit-labels` (`main.tex:427-453`) and the
accompanying Remark (`main.tex:534-538`) of Bhanja and Petruschka (`arXiv:2506.23215`).

Given an `n`-vertex graph `G`, terminal set `U`, fault bound `f`, and vertex subset `K ⊆ V`, we
construct a self-delimiting binary subset label `subsetLabel G U f K : List Bool` of length
`O(f log n)` bits such that, given only `subsetLabel G U f K` and the vertex identifiers of any
fault set `F` with `|F| ≤ f`, `subsetQuery` decides whether `K` separates `U \ F` in `G`.

## Main definitions

- `SubsetLabelScheme`: interface for subset separation labels (`lem:explicit-labels`).
- `subsetLabel`, `subsetQuery`: the `O(f log n)`-bit construction of Lemma `lem:explicit-labels`.
- `simpleSubsetLabel`, `simpleSubsetQuery`: the `O(f^2 log n)`-bit construction of the Remark.

## Main results

- `lemma_explicit_labels`: exact bit-length bound `O(f log n)` and correctness of `subsetLabel`
  and `subsetQuery` (`lem:explicit-labels`, `main.tex:427-453`).
- `remark_simple_subset_labels`: exact bit-length bound `O(f^2 log n)` and correctness of the
  simpler truncation scheme (`main.tex:534-538`).
-/

public section

namespace Papers.arxiv_2506_23215

open SimpleGraph

section SubsetLabels

variable {n : ℕ}

/-- A subset separation label for a fixed subset `K ⊆ V` under up to `f` additional faults
(`lem:explicit-labels`, `main.tex:427-431`). -/
structure SubsetLabelScheme (G : SimpleGraph (Fin n)) (U K : Finset (Fin n)) (f : ℕ) where
  /-- Binary subset label `ℓ̂(K)`. -/
  label : List Bool
  /-- Query function inspecting only `ℓ̂(K)` and the identifiers of `F`. -/
  query : List Bool → Finset (Fin n) → Bool
  /-- Bit-length upper bound. -/
  maxLen : ℕ
  /-- `label` has length at most `maxLen` bits. -/
  length_le : label.length ≤ maxLen
  /-- Exact correctness for every `F` with `|F| ≤ f`. -/
  correct : ∀ (F : Finset (Fin n)), F.card ≤ f →
    (query label F = true ↔ Separates G K (U \ F))

/-- The nonempty intersections `U_i = C_i ∩ U` of terminals with connected components of `G - K`,
sorted in non-decreasing order of cardinality (`main.tex:433`). -/
private noncomputable def terminalCompList (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U K : Finset (Fin n)) : List (Finset (Fin n)) := by
  classical
  let H := deleteVertsGraph G K
  let raw : List (Finset (Fin n)) :=
    (Finset.univ : Finset H.ConnectedComponent).toList.filterMap fun c ↦
      let A := (U \ K).filter fun u ↦ H.connectedComponentMk u = c
      if A.Nonempty then some A else none
  exact raw.mergeSort (fun A B ↦ decide (A.card ≤ B.card))

private theorem terminalCompList_props (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U K : Finset (Fin n)) :
    let Cs := terminalCompList G U K
    (∀ A ∈ Cs, A.Nonempty ∧ A ⊆ U \ K) ∧
    Cs.Pairwise Disjoint ∧
    (∀ u ∈ U \ K, ∃ A ∈ Cs, u ∈ A) ∧
    (∀ A ∈ Cs, ∀ u ∈ A, ∀ v ∈ A, ReachableAvoid G K u v) ∧
    (∀ A ∈ Cs, ∀ B ∈ Cs, A ≠ B → ∀ u ∈ A, ∀ v ∈ B, ¬ ReachableAvoid G K u v) ∧
    Cs.Pairwise (fun A B ↦ A.card ≤ B.card) := by
  classical
  let H := deleteVertsGraph G K
  let mkComp : H.ConnectedComponent → Option (Finset (Fin n)) := fun c ↦
    let A := (U \ K).filter fun u ↦ H.connectedComponentMk u = c
    if A.Nonempty then some A else none
  let raw : List (Finset (Fin n)) :=
    (Finset.univ : Finset H.ConnectedComponent).toList.filterMap mkComp
  let Cs := raw.mergeSort (fun A B ↦ decide (A.card ≤ B.card))
  have hCs_eq : terminalCompList G U K = Cs := by
    unfold terminalCompList
    rfl
  rw [hCs_eq]
  have hperm : Cs.Perm raw := List.mergeSort_perm raw _
  have hmem_raw : ∀ A, A ∈ raw ↔ ∃ c : H.ConnectedComponent,
      A = (U \ K).filter (fun u ↦ H.connectedComponentMk u = c) ∧ A.Nonempty := by
    intro A
    simp only [raw, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and, mkComp]
    constructor
    · rintro ⟨c, hc⟩
      split_ifs at hc with hne
      · simp only [Option.some.injEq] at hc
        exact ⟨c, hc.symm, hc ▸ hne⟩
    · rintro ⟨c, rfl, hne⟩
      exact ⟨c, by simp [hne]⟩
  have hraw_disj : raw.Pairwise Disjoint := by
    have hnodup : (Finset.univ : Finset H.ConnectedComponent).toList.Nodup :=
      Finset.nodup_toList _
    have hpw : ∀ (l : List H.ConnectedComponent), l.Nodup →
        (l.filterMap mkComp).Pairwise Disjoint := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons c l ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        simp only [List.filterMap_cons]
        cases hmc : mkComp c with
        | none => exact ih hnd.2
        | some A =>
          rw [List.pairwise_cons]
          refine ⟨fun B hB ↦ ?_, ih hnd.2⟩
          rw [List.mem_filterMap] at hB
          obtain ⟨c', hc'l, hmc'⟩ := hB
          have hcc' : c ≠ c' := fun h ↦ hnd.1 (h ▸ hc'l)
          simp only [mkComp] at hmc hmc'
          split_ifs at hmc with hneA
          split_ifs at hmc' with hneB
          simp only [Option.some.injEq] at hmc hmc'
          subst hmc hmc'
          rw [Finset.disjoint_left]
          intro u huA huB
          have h1 := (Finset.mem_filter.mp huA).2
          have h2 := (Finset.mem_filter.mp huB).2
          exact hcc' (h1.symm.trans h2)
    exact hpw _ hnodup
  have hCs_disj : Cs.Pairwise Disjoint :=
    (hperm.pairwise_iff (fun {_ _} h ↦ Disjoint.symm h)).mpr hraw_disj
  have hsorted : Cs.Pairwise (fun A B ↦ A.card ≤ B.card) := by
    have hpw := List.pairwise_mergeSort
      (le := fun A B : Finset (Fin n) ↦ decide (A.card ≤ B.card))
      (fun a b c h1 h2 ↦ by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
      (fun a b ↦ by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        omega)
      raw
    exact hpw.imp fun {_ _} h ↦ of_decide_eq_true h
  refine ⟨?_, hCs_disj, ?_, ?_, ?_, hsorted⟩
  · intro A hA
    obtain ⟨c, rfl, hne⟩ := (hmem_raw A).mp (hperm.subset hA)
    exact ⟨hne, Finset.filter_subset _ _⟩
  · intro u hu
    let c := H.connectedComponentMk u
    let A := (U \ K).filter fun v ↦ H.connectedComponentMk v = c
    have huA : u ∈ A := Finset.mem_filter.mpr ⟨hu, rfl⟩
    refine ⟨A, hperm.symm.subset ((hmem_raw A).mpr ⟨c, rfl, ⟨u, huA⟩⟩), huA⟩
  · intro A hA u hu v hv
    obtain ⟨c, rfl, _⟩ := (hmem_raw A).mp (hperm.subset hA)
    have hu_mem := Finset.mem_filter.mp hu
    have hv_mem := Finset.mem_filter.mp hv
    have huK : u ∉ K := (Finset.mem_sdiff.mp hu_mem.1).2
    rw [reachableAvoid_iff_deleteVertsGraph huK]
    exact ConnectedComponent.exact (hu_mem.2.trans hv_mem.2.symm)
  · intro A hA B hB hAB u hu v hv hr
    obtain ⟨cA, rfl, _⟩ := (hmem_raw A).mp (hperm.subset hA)
    obtain ⟨cB, rfl, _⟩ := (hmem_raw B).mp (hperm.subset hB)
    have hu_mem := Finset.mem_filter.mp hu
    have hv_mem := Finset.mem_filter.mp hv
    have huK : u ∉ K := (Finset.mem_sdiff.mp hu_mem.1).2
    rw [reachableAvoid_iff_deleteVertsGraph huK] at hr
    have hcc : cA = cB := hu_mem.2.symm.trans ((ConnectedComponent.sound hr).trans hv_mem.2)
    exact hAB (by subst hcc; rfl)

/-- Key characterization from `main.tex:434`: `K` separates `U \ F` iff at least two terminal
component sets `A ∈ terminalCompList G U K` remain nonempty after removing `F`. -/
private theorem separates_sdiff_iff_two_surviving (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U K F : Finset (Fin n)) :
    Separates G K (U \ F) ↔
      2 ≤ ((terminalCompList G U K).filter fun A ↦ decide (∃ u ∈ A, u ∉ F)).length := by
  classical
  obtain ⟨hmem, hdisj, hcov, hsame, hdiff, _⟩ := terminalCompList_props G U K
  set Cs := terminalCompList G U K
  set filt := Cs.filter fun A ↦ decide (∃ u ∈ A, u ∉ F)
  have hnodup : Cs.Nodup := by
    refine hdisj.imp_of_mem fun {A B} hA _ hAB heq ↦ ?_
    subst heq
    obtain ⟨x, hx⟩ := (hmem A hA).1
    exact Finset.disjoint_left.mp hAB hx hx
  have hfilt_nodup : filt.Nodup := hnodup.filter _
  rw [separates_iff]
  constructor
  · rintro ⟨w₁, hw₁, hw₁K, w₂, hw₂, hw₂K, hnr⟩
    rw [Finset.mem_sdiff] at hw₁ hw₂
    obtain ⟨A₁, hA₁, hw₁A⟩ := hcov w₁ (Finset.mem_sdiff.mpr ⟨hw₁.1, hw₁K⟩)
    obtain ⟨A₂, hA₂, hw₂A⟩ := hcov w₂ (Finset.mem_sdiff.mpr ⟨hw₂.1, hw₂K⟩)
    have hne : A₁ ≠ A₂ := by
      intro heq
      subst heq
      exact hnr (hsame A₁ hA₁ w₁ hw₁A w₂ hw₂A)
    have hm₁ : A₁ ∈ filt := List.mem_filter.mpr ⟨hA₁, decide_eq_true ⟨w₁, hw₁A, hw₁.2⟩⟩
    have hm₂ : A₂ ∈ filt := List.mem_filter.mpr ⟨hA₂, decide_eq_true ⟨w₂, hw₂A, hw₂.2⟩⟩
    have hsub : ({A₁, A₂} : Finset (Finset (Fin n))) ⊆ filt.toFinset := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rw [List.mem_toFinset]
      rcases hX with rfl | rfl
      · exact hm₁
      · exact hm₂
    have hcard : 2 ≤ filt.toFinset.card := by
      calc 2 = ({A₁, A₂} : Finset (Finset (Fin n))).card := (Finset.card_pair hne).symm
        _ ≤ filt.toFinset.card := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hfilt_nodup] at hcard
  · intro hlen
    cases hfilt : filt with
    | nil => simp [hfilt] at hlen
    | cons A₁ rest =>
      cases rest with
      | nil => simp [hfilt] at hlen
      | cons A₂ tail =>
        have hnd := hfilt_nodup
        rw [hfilt, List.nodup_cons] at hnd
        have hne : A₁ ≠ A₂ := fun h ↦ hnd.1 (by simp [h])
        have hm₁ : A₁ ∈ filt := by rw [hfilt]; simp
        have hm₂ : A₂ ∈ filt := by rw [hfilt]; simp
        rw [List.mem_filter] at hm₁ hm₂
        obtain ⟨u₁, hu₁A, hu₁F⟩ := of_decide_eq_true hm₁.2
        obtain ⟨u₂, hu₂A, hu₂F⟩ := of_decide_eq_true hm₂.2
        have hu₁UK := (hmem A₁ hm₁.1).2 hu₁A
        have hu₂UK := (hmem A₂ hm₂.1).2 hu₂A
        rw [Finset.mem_sdiff] at hu₁UK hu₂UK
        exact ⟨u₁, Finset.mem_sdiff.mpr ⟨hu₁UK.1, hu₁F⟩, hu₁UK.2,
          u₂, Finset.mem_sdiff.mpr ⟨hu₂UK.1, hu₂F⟩, hu₂UK.2,
          hdiff A₁ hm₁.1 A₂ hm₂.1 hne u₁ hu₁A u₂ hu₂A⟩

/-- Sum of cardinalities of a list of pairwise disjoint finite sets equals the cardinality of their
union, hence if the sum exceeds `|F|` then at least one set contains an element outside `F`. -/
private theorem exists_mem_not_mem_of_sum_card_gt {α : Type*}
    (ls : List (Finset α)) (hdisj : ls.Pairwise Disjoint) (F : Finset α)
    (hgt : F.card < (ls.map Finset.card).sum) :
    ∃ A ∈ ls, ∃ u ∈ A, u ∉ F := by
  classical
  let foldU : List (Finset α) → Finset α := fun ms ↦ ms.foldr (fun A B : Finset α ↦ A ∪ B) ∅
  have hunion_card : ∀ ms : List (Finset α), ms.Pairwise Disjoint →
      (foldU ms).card = (ms.map Finset.card).sum := by
    intro ms
    induction ms with
    | nil => intro _; simp [foldU]
    | cons A ms ih =>
      intro hpw
      rw [List.pairwise_cons] at hpw
      have hd : Disjoint A (foldU ms) := by
        rw [Finset.disjoint_left]
        intro x hxA hxU
        have hmem_f : ∀ ks : List (Finset α), (∀ B ∈ ks, Disjoint A B) → x ∈ foldU ks → False := by
          intro ks
          induction ks with
          | nil => intro _ hx; simp [foldU] at hx
          | cons B ks ihk =>
            intro hks hx
            simp only [foldU, List.foldr_cons, Finset.mem_union] at hx
            rcases hx with hxB | hxrest
            · exact Finset.disjoint_left.mp (hks B (by simp)) hxA hxB
            · exact ihk (fun C hC ↦ hks C (by simp [hC])) hxrest
        exact hmem_f ms hpw.1 hxU
      change (A ∪ foldU ms).card = A.card + (ms.map Finset.card).sum
      rw [Finset.card_union_of_disjoint hd, ih hpw.2]
  have hlt : F.card < (foldU ls).card := by rw [hunion_card ls hdisj]; exact hgt
  obtain ⟨u, huU, huF⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hmem_fold : ∀ ms : List (Finset α), u ∈ foldU ms → ∃ A ∈ ms, u ∈ A := by
    intro ms
    induction ms with
    | nil => intro h; simp [foldU] at h
    | cons A ms ihm =>
      intro h
      simp only [foldU, List.foldr_cons, Finset.mem_union] at h
      rcases h with hA | hrest
      · exact ⟨A, by simp, hA⟩
      · obtain ⟨B, hB, huB⟩ := ihm hrest
        exact ⟨B, by simp [hB], huB⟩
  obtain ⟨A, hA, huA⟩ := hmem_fold ls huU
  exact ⟨A, hA, u, huA, huF⟩

/-- Cardinality sum bound in Case 3 (`|U_p| ≤ f` and no split index `q`, `main.tex:447-451`):
the total cardinality is at most `3 * f`. -/
private theorem sum_card_le_three_mul {ls : List ℕ} {f : ℕ}
    (hmax : ∀ x ∈ ls, x ≤ f)
    (hnosplit : ∀ q ≤ ls.length, ¬ (f < (ls.take q).sum ∧ f < (ls.drop q).sum)) :
    ls.sum ≤ 3 * f := by
  by_cases hle : ls.sum ≤ f
  · omega
  have hgt : f < ls.sum := by omega
  have hex : ∃ q ∈ Finset.range ls.length, f < (ls.drop q).sum := by
    have hpos : 0 < ls.length := by
      cases ls with
      | nil => simp at hgt
      | cons _ _ => simp
    exact ⟨0, Finset.mem_range.mpr hpos, by simpa using hgt⟩
  let S := (Finset.range ls.length).filter fun q ↦ f < (ls.drop q).sum
  have hSne : S.Nonempty := by
    obtain ⟨q, hq1, hq2⟩ := hex
    exact ⟨q, Finset.mem_filter.mpr ⟨hq1, hq2⟩⟩
  let q := S.max' hSne
  have hqS : q ∈ S := Finset.max'_mem S hSne
  have hq_lt : q < ls.length := Finset.mem_range.mp (Finset.mem_filter.mp hqS).1
  have hq_drop : f < (ls.drop q).sum := (Finset.mem_filter.mp hqS).2
  have hq_take : (ls.take q).sum ≤ f := by
    by_contra h
    exact hnosplit q (le_of_lt hq_lt) ⟨by omega, hq_drop⟩
  have hq_next : (ls.drop (q + 1)).sum ≤ f := by
    by_cases hlt : q + 1 < ls.length
    · by_contra h
      have hmem : q + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by omega⟩
      have hle' := Finset.le_max' S (q + 1) hmem
      omega
    · have heq : ls.drop (q + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp [heq]
  have hq_elem : ls[q] ≤ f := hmax ls[q] (List.getElem_mem hq_lt)
  have hsplit : ls.sum = (ls.take q).sum + ls[q] + (ls.drop (q + 1)).sum := by
    have hdrop : ls.drop q = ls[q] :: ls.drop (q + 1) := List.drop_eq_getElem_cons hq_lt
    have h1 : ls = ls.take q ++ ls[q] :: ls.drop (q + 1) := by
      rw [← hdrop, List.take_append_drop]
    conv_lhs => rw [h1]
    simp only [List.sum_append, List.sum_cons]
    omega
  omega

/-- Encodes a `Finset (Fin n)` as a list of its underlying natural numbers (`< n`). -/
private noncomputable def finsetToNatList (A : Finset (Fin n)) : List ℕ :=
  A.toList.map Fin.val

/-- Helper: in a list sorted by cardinality, every element has cardinality at most the last. -/
private theorem card_le_getLast_of_sorted {α : Type*} (l : List (Finset α)) (hl : l ≠ [])
    (hpw : l.Pairwise (fun X Y ↦ X.card ≤ Y.card)) :
    ∀ X ∈ l, X.card ≤ (l.getLast hl).card := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons x xs ih =>
    intro X hX
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at hX
      subst hX
      simp
    | cons y ys =>
      rw [List.pairwise_cons] at hpw
      simp only [List.getLast_cons (List.cons_ne_nil y ys)]
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact hpw.1 _ (List.getLast_mem (List.cons_ne_nil y ys))
      · exact ih (List.cons_ne_nil y ys) hpw.2 X hX'

/-- The `O(f log n)`-bit subset separation label `ℓ̂(K)` of Lemma `lem:explicit-labels`
(`main.tex:427-453`). Tag `00` = always YES; tag `01` = `|U_p| > f` with `U_1, ..., U_{p-1}`;
tag `10` = all `U_1, ..., U_p`. -/
noncomputable def subsetLabel (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U K : Finset (Fin n)) (f : ℕ) : List Bool := by
  classical
  let Cs := terminalCompList G U K
  let lens := Cs.map Finset.card
  let w := bitWidth n
  exact if ∃ q ≤ Cs.length, f < (lens.take q).sum ∧ f < (lens.drop q).sum then
    [false, false]
  else if ∃ A ∈ Cs, f < A.card then
    [false, true] ++ encodeNatListListFixed w (Cs.dropLast.map finsetToNatList)
  else
    [true, false] ++ encodeNatListListFixed w (Cs.map finsetToNatList)

/-- Query decoder for `subsetLabel` inspecting only the label bitstring and vertex identifiers
of `F` (`main.tex:430-452`). -/
def subsetQuery (n : ℕ) (lb : List Bool) (F : Finset (Fin n)) : Bool :=
  let Fnat : Finset ℕ := F.image Fin.val
  let w := bitWidth n
  match lb with
  | false :: false :: _ => true
  | false :: true :: rest =>
    match decodeNatListListFixed w rest with
    | some (xss, _) => xss.any fun xs ↦ xs.any fun u ↦ decide (u ∉ Fnat)
    | none => false
  | true :: false :: rest =>
    match decodeNatListListFixed w rest with
    | some (xss, _) =>
      decide (2 ≤ (xss.filter fun xs ↦ xs.any fun u ↦ decide (u ∉ Fnat)).length)
    | none => false
  | _ => false

/-- Exact bit-length bound for `subsetLabel`: `O(f log n)` bits (`lem:explicit-labels`,
`main.tex:428`). Specifically at most `5 + 2 * Nat.log 2 (3 * f) + 3 * f * (Nat.log 2 n + 6)`. -/
theorem length_subsetLabel_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U K : Finset (Fin n)) (f : ℕ) :
    (subsetLabel G U K f).length ≤
      5 + 2 * Nat.log 2 (3 * f) + 3 * f * (Nat.log 2 n + 6) := by
  classical
  obtain ⟨hmem, _, _, _, _, hsorted⟩ := terminalCompList_props G U K
  set Cs := terminalCompList G U K
  set lens := Cs.map Finset.card
  unfold subsetLabel
  dsimp only
  split_ifs with hsplit hbig
  · simp only [List.length_cons, List.length_nil]
    omega
  · -- Case 2: `|U_p| > f`, and no split index `q`, so `sum(Cs.dropLast) ≤ f`.
    change ∃ A ∈ Cs, f < A.card at hbig
    change ¬∃ q ≤ Cs.length, f < (lens.take q).sum ∧ f < (lens.drop q).sum at hsplit
    have hCs_ne : Cs ≠ [] := by
      rintro heq
      obtain ⟨A, hA, _⟩ := hbig
      simp [heq] at hA
    have hlast_gt : f < (Cs.getLast hCs_ne).card := by
      obtain ⟨A, hA, hAgt⟩ := hbig
      have := card_le_getLast_of_sorted Cs hCs_ne hsorted A hA
      omega
    have hdropLast_sum : (Cs.dropLast.map Finset.card).sum ≤ f := by
      let q := Cs.length - 1
      have hq_le : q ≤ Cs.length := by omega
      have htake_eq : lens.take q = Cs.dropLast.map Finset.card := by
        change (Cs.map Finset.card).take q = Cs.dropLast.map Finset.card
        rw [← List.map_take, List.dropLast_eq_take]
      have hdrop_eq : lens.drop q = [(Cs.getLast hCs_ne).card] := by
        have h1 : Cs.drop q = [Cs.getLast hCs_ne] := by
          have hcat := List.dropLast_append_getLast hCs_ne
          have hlen_dl : Cs.dropLast.length = q := List.length_dropLast
          conv_lhs => rw [← hcat]
          rw [← hlen_dl, List.drop_left]
        change (Cs.map Finset.card).drop q = _
        rw [← List.map_drop, h1]
        rfl
      by_contra hgt
      apply hsplit
      refine ⟨q, hq_le, ?_, ?_⟩
      · rw [htake_eq]; omega
      · rw [hdrop_eq]; simpa using hlast_gt
    have hdl_len : Cs.dropLast.length ≤ (Cs.dropLast.map Finset.card).sum := by
      have haux : ∀ ls : List (Finset (Fin n)),
          (∀ A ∈ ls, 1 ≤ A.card) → ls.length ≤ (ls.map Finset.card).sum := by
        intro ls
        induction ls with
        | nil => intro _; simp
        | cons A l ih =>
          intro hpos
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have h1 := hpos A (by simp)
          have h2 := ih (fun B hB ↦ hpos B (by simp [hB]))
          omega
      exact haux Cs.dropLast (fun A hA ↦ Finset.card_pos.mpr (hmem A (List.dropLast_subset _ hA)).1)
    let xss := Cs.dropLast.map finsetToNatList
    have hxss_sum : (xss.map List.length).sum = (Cs.dropLast.map Finset.card).sum := by
      simp [xss, finsetToNatList, List.map_map, Function.comp_def]
    have hxss_len : xss.length = Cs.dropLast.length := by simp [xss]
    have hbound := length_encodeNatListListFixed_le (bitWidth n) xss
    have hlog : Nat.log 2 xss.length ≤ Nat.log 2 (3 * f) :=
      Nat.log_mono_right (by omega)
    change ([false, true] ++ encodeNatListListFixed (bitWidth n) xss).length ≤ _
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hbw : bitWidth n = Nat.log 2 n + 1 := bitWidth_eq n
    have hmul : (xss.map List.length).sum * (bitWidth n + 2) ≤ f * (Nat.log 2 n + 3) := by
      rw [hxss_sum, hbw]
      exact Nat.mul_le_mul_right _ hdropLast_sum
    have h3f : f * (Nat.log 2 n + 3) + 3 * f ≤ 3 * f * (Nat.log 2 n + 6) := by
      nlinarith
    omega
  · -- Case 3: every `A ∈ Cs` has `A.card ≤ f`, and no split index `q`, so `sum(Cs) ≤ 3 * f`.
    change ¬∃ A ∈ Cs, f < A.card at hbig
    change ¬∃ q ≤ Cs.length, f < (lens.take q).sum ∧ f < (lens.drop q).sum at hsplit
    push Not at hbig
    have hnosplit : ∀ q ≤ lens.length, ¬ (f < (lens.take q).sum ∧ f < (lens.drop q).sum) := by
      intro q hq
      rw [List.length_map] at hq
      exact fun h ↦ hsplit ⟨q, hq, h⟩
    have hmax : ∀ x ∈ lens, x ≤ f := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨A, hA, rfl⟩ := hx
      exact hbig A hA
    have hsum3 : lens.sum ≤ 3 * f := sum_card_le_three_mul hmax hnosplit
    have hCs_len : Cs.length ≤ lens.sum := by
      have haux : ∀ ls : List (Finset (Fin n)),
          (∀ A ∈ ls, 1 ≤ A.card) → ls.length ≤ (ls.map Finset.card).sum := by
        intro ls
        induction ls with
        | nil => intro _; simp
        | cons A l ih =>
          intro hpos
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have h1 := hpos A (by simp)
          have h2 := ih (fun B hB ↦ hpos B (by simp [hB]))
          omega
      exact haux Cs (fun A hA ↦ Finset.card_pos.mpr (hmem A hA).1)
    let xss := Cs.map finsetToNatList
    have hxss_sum : (xss.map List.length).sum = lens.sum := by
      simp [xss, lens, finsetToNatList, List.map_map, Function.comp_def]
    have hxss_len : xss.length = Cs.length := by simp [xss]
    have hbound := length_encodeNatListListFixed_le (bitWidth n) xss
    have hlog : Nat.log 2 xss.length ≤ Nat.log 2 (3 * f) :=
      Nat.log_mono_right (by omega)
    change ([true, false] ++ encodeNatListListFixed (bitWidth n) xss).length ≤ _
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hbw : bitWidth n = Nat.log 2 n + 1 := bitWidth_eq n
    have hmul : (xss.map List.length).sum * (bitWidth n + 2) ≤ (3 * f) * (Nat.log 2 n + 3) := by
      rw [hxss_sum, hbw]
      exact Nat.mul_le_mul_right _ hsum3
    have h3f : (3 * f) * (Nat.log 2 n + 3) + 3 * (3 * f) = 3 * f * (Nat.log 2 n + 6) := by
      ring
    omega

/-- Exact correctness of `subsetLabel` and `subsetQuery` (`lem:explicit-labels`,
`main.tex:427-453`). -/
theorem subsetQuery_subsetLabel_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U K : Finset (Fin n)) (f : ℕ) (F : Finset (Fin n)) (hF : F.card ≤ f) :
    subsetQuery n (subsetLabel G U K f) F = true ↔ Separates G K (U \ F) := by
  classical
  obtain ⟨_, hdisj, _, _, _, hsorted⟩ := terminalCompList_props G U K
  rw [separates_sdiff_iff_two_surviving G U K F]
  set Cs := terminalCompList G U K
  set lens := Cs.map Finset.card
  have hfin_lt : ∀ (ls : List (Finset (Fin n))),
      ∀ xs ∈ ls.map finsetToNatList, ∀ x ∈ xs, x < 2 ^ bitWidth n := by
    intro ls xs hxs x hx
    rw [List.mem_map] at hxs
    obtain ⟨A, _, rfl⟩ := hxs
    simp only [finsetToNatList, List.mem_map] at hx
    obtain ⟨u, _, rfl⟩ := hx
    exact lt_trans u.isLt (lt_two_pow_bitWidth n)
  have hsurv_iff : ∀ A : Finset (Fin n),
      ((finsetToNatList A).any fun u ↦ decide (u ∉ F.image Fin.val)) =
        decide (∃ u ∈ A, u ∉ F) := by
    intro A
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, decide_eq_true_eq, finsetToNatList, List.mem_map,
      Finset.mem_toList, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨u, huA, rfl⟩, huF⟩
      exact ⟨u, huA, fun h ↦ huF ⟨u, h, rfl⟩⟩
    · rintro ⟨u, huA, huF⟩
      refine ⟨u.val, ⟨u, huA, rfl⟩, ?_⟩
      rintro ⟨v, hvF, hvu⟩
      exact huF (Fin.ext hvu ▸ hvF)
  unfold subsetLabel
  dsimp only
  split_ifs with hsplit hbig
  · -- Case 1: `∃ q`, both prefix and suffix have total cardinality `> f`.
    change ∃ q ≤ Cs.length, f < (lens.take q).sum ∧ f < (lens.drop q).sum at hsplit
    simp only [subsetQuery, true_iff]
    obtain ⟨q, _, htake, hdrop⟩ := hsplit
    have hdisj_take : (Cs.take q).Pairwise Disjoint := hdisj.sublist (List.take_sublist q Cs)
    have hdisj_drop : (Cs.drop q).Pairwise Disjoint := hdisj.sublist (List.drop_sublist q Cs)
    change f < ((Cs.map Finset.card).take q).sum at htake
    change f < ((Cs.map Finset.card).drop q).sum at hdrop
    rw [← List.map_take] at htake
    rw [← List.map_drop] at hdrop
    obtain ⟨A₁, hA₁, u₁, hu₁A, hu₁F⟩ :=
      exists_mem_not_mem_of_sum_card_gt (Cs.take q) hdisj_take F (by omega)
    obtain ⟨A₂, hA₂, u₂, hu₂A, hu₂F⟩ :=
      exists_mem_not_mem_of_sum_card_gt (Cs.drop q) hdisj_drop F (by omega)
    have htake_filt : 1 ≤ ((Cs.take q).filter fun A ↦ decide (∃ u ∈ A, u ∉ F)).length :=
      List.length_pos_iff.mpr (List.ne_nil_of_mem
        (List.mem_filter.mpr ⟨hA₁, decide_eq_true ⟨u₁, hu₁A, hu₁F⟩⟩))
    have hdrop_filt : 1 ≤ ((Cs.drop q).filter fun A ↦ decide (∃ u ∈ A, u ∉ F)).length :=
      List.length_pos_iff.mpr (List.ne_nil_of_mem
        (List.mem_filter.mpr ⟨hA₂, decide_eq_true ⟨u₂, hu₂A, hu₂F⟩⟩))
    have hsplit_filt : (Cs.filter fun A ↦ decide (∃ u ∈ A, u ∉ F)).length =
        ((Cs.take q).filter fun A ↦ decide (∃ u ∈ A, u ∉ F)).length +
          ((Cs.drop q).filter fun A ↦ decide (∃ u ∈ A, u ∉ F)).length := by
      conv_lhs => rw [← List.take_append_drop q Cs, List.filter_append, List.length_append]
    omega
  · -- Case 2: `|U_p| > f`, stored `Cs.dropLast`.
    change ∃ A ∈ Cs, f < A.card at hbig
    simp only [subsetQuery, List.cons_append, List.nil_append]
    have hdec := decodeNatListListFixed_encodeNatListListFixed_append (bitWidth n)
      (Cs.dropLast.map finsetToNatList) (hfin_lt Cs.dropLast) []
    rw [List.append_nil] at hdec
    rw [hdec]
    have hCs_ne : Cs ≠ [] := by
      rintro heq
      obtain ⟨A, hA, _⟩ := hbig
      simp [heq] at hA
    have hlast_gt : f < (Cs.getLast hCs_ne).card := by
      obtain ⟨A, hA, hAgt⟩ := hbig
      have := card_le_getLast_of_sorted Cs hCs_ne hsorted A hA
      omega
    have hlast_surv : ∃ u ∈ Cs.getLast hCs_ne, u ∉ F :=
      Finset.exists_mem_notMem_of_card_lt_card (by omega)
    have hfilt_split : (Cs.filter fun A ↦ decide (∃ u ∈ A, u ∉ F)).length =
        (Cs.dropLast.filter fun A ↦ decide (∃ u ∈ A, u ∉ F)).length + 1 := by
      conv_lhs => rw [← List.dropLast_append_getLast hCs_ne, List.filter_append, List.length_append]
      simp [hlast_surv]
    rw [hfilt_split, List.any_eq_true]
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, hany⟩
      rw [hsurv_iff, decide_eq_true_eq] at hany
      have hpos : 1 ≤ (Cs.dropLast.filter fun A ↦ decide (∃ u ∈ A, u ∉ F)).length :=
        List.length_pos_iff.mpr (List.ne_nil_of_mem
          (List.mem_filter.mpr ⟨hA, decide_eq_true hany⟩))
      omega
    · intro hlen
      have hpos : 0 < (Cs.dropLast.filter fun A ↦ decide (∃ u ∈ A, u ∉ F)).length := by omega
      obtain ⟨A, hA⟩ := List.exists_mem_of_length_pos hpos
      rw [List.mem_filter, decide_eq_true_eq] at hA
      exact ⟨finsetToNatList A, ⟨A, hA.1, rfl⟩, by rw [hsurv_iff, decide_eq_true_eq]; exact hA.2⟩
  · -- Case 3: all `U_1, ..., U_p` stored.
    simp only [subsetQuery, List.cons_append, List.nil_append]
    have hdec := decodeNatListListFixed_encodeNatListListFixed_append (bitWidth n)
      (Cs.map finsetToNatList) (hfin_lt Cs) []
    rw [List.append_nil] at hdec
    rw [hdec, decide_eq_true_eq]
    have hfilt_len : ((Cs.map finsetToNatList).filter fun xs ↦
        xs.any fun u ↦ decide (u ∉ F.image Fin.val)).length =
        (Cs.filter fun A ↦ decide (∃ u ∈ A, u ∉ F)).length := by
      rw [List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro A _
      exact hsurv_iff A
    rw [hfilt_len]

/-- Lemma `lem:explicit-labels` (`main.tex:427-453`): unconditional construction of an
`O(f log n)`-bit subset separation label scheme for any `G, U, K, f`. -/
noncomputable def lemma_explicit_labels (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U K : Finset (Fin n)) (f : ℕ) : SubsetLabelScheme G U K f where
  label := subsetLabel G U K f
  query := subsetQuery n
  maxLen := 5 + 2 * Nat.log 2 (3 * f) + 3 * f * (Nat.log 2 n + 6)
  length_le := length_subsetLabel_le G U K f
  correct := subsetQuery_subsetLabel_iff G U K f

/-- Simpler `O(f^2 log n)`-bit subset label from the Remark (`main.tex:534-538`): stores up to
`f + 2` terminal components (so at least 2 always survive `≤ f` faults when `p ≥ f + 2`) and up to
`f + 1` terminals from each chosen component. -/
noncomputable def simpleSubsetLabel (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U K : Finset (Fin n)) (f : ℕ) : List Bool :=
  let Cs := (terminalCompList G U K).take (f + 2)
  encodeNatListListFixed (bitWidth n) (Cs.map fun A ↦ (finsetToNatList A).take (f + 1))

/-- Query decoder for `simpleSubsetLabel` (`main.tex:534-538`). -/
def simpleSubsetQuery (n : ℕ) (lb : List Bool) (F : Finset (Fin n)) : Bool :=
  let Fnat : Finset ℕ := F.image Fin.val
  match decodeNatListListFixed (bitWidth n) lb with
  | some (xss, _) =>
    decide (2 ≤ (xss.filter fun xs ↦ xs.any fun u ↦ decide (u ∉ Fnat)).length)
  | none => false

/-- Remark (`main.tex:534-538`): the simpler truncation scheme has `O(f^2 log n)` bits and
correctly decides `Separates G K (U \ F)` for all `|F| ≤ f`. -/
noncomputable def remark_simple_subset_labels (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U K : Finset (Fin n)) (f : ℕ) : SubsetLabelScheme G U K f where
  label := simpleSubsetLabel G U K f
  query := simpleSubsetQuery n
  maxLen := 3 + 2 * Nat.log 2 (f + 2) + (f + 2) * (f + 1) * (Nat.log 2 n + 3) + 3 * (f + 2)
  length_le := by
    classical
    let Cs := (terminalCompList G U K).take (f + 2)
    let xss := Cs.map fun A ↦ (finsetToNatList A).take (f + 1)
    have hbound := length_encodeNatListListFixed_le (bitWidth n) xss
    have hlen : xss.length ≤ f + 2 := by
      simp [xss, Cs]
    have hsum : (xss.map List.length).sum ≤ (f + 2) * (f + 1) := by
      have haux : ∀ ls : List (List ℕ), (∀ xs ∈ ls, xs.length ≤ f + 1) →
          (ls.map List.length).sum ≤ ls.length * (f + 1) := by
        intro ls
        induction ls with
        | nil => intro _; simp
        | cons xs rest ih =>
          intro h1
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have ha := h1 xs (by simp)
          have hb := ih (fun y hy ↦ h1 y (by simp [hy]))
          nlinarith
      have h1 : ∀ xs ∈ xss, xs.length ≤ f + 1 := by
        intro xs hxs
        rw [List.mem_map] at hxs
        obtain ⟨A, _, rfl⟩ := hxs
        exact List.length_take_le _ _
      exact (haux xss h1).trans (Nat.mul_le_mul_right _ hlen)
    have hlog : Nat.log 2 xss.length ≤ Nat.log 2 (f + 2) := Nat.log_mono_right hlen
    have hbw : bitWidth n = Nat.log 2 n + 1 := bitWidth_eq n
    have hmul : (xss.map List.length).sum * (bitWidth n + 2) ≤
        (f + 2) * (f + 1) * (Nat.log 2 n + 3) := by
      rw [hbw]
      exact Nat.mul_le_mul_right _ hsum
    change (encodeNatListListFixed (bitWidth n) xss).length ≤ _
    omega
  correct F hF := by
    classical
    obtain ⟨hmem, hdisj, _, _, _, _⟩ := terminalCompList_props G U K
    rw [separates_sdiff_iff_two_surviving G U K F]
    set Cs := terminalCompList G U K
    let Cs' := Cs.take (f + 2)
    let xss := Cs'.map fun A ↦ (finsetToNatList A).take (f + 1)
    have hlt : ∀ xs ∈ xss, ∀ x ∈ xs, x < 2 ^ bitWidth n := by
      intro xs hxs x hx
      rw [List.mem_map] at hxs
      obtain ⟨A, _, rfl⟩ := hxs
      have hx' := List.mem_of_mem_take hx
      simp only [finsetToNatList, List.mem_map] at hx'
      obtain ⟨u, _, rfl⟩ := hx'
      exact lt_trans u.isLt (lt_two_pow_bitWidth n)
    unfold simpleSubsetQuery simpleSubsetLabel
    have hdec := decodeNatListListFixed_encodeNatListListFixed_append (bitWidth n) xss hlt []
    rw [List.append_nil] at hdec
    change (match decodeNatListListFixed (bitWidth n) (encodeNatListListFixed (bitWidth n) xss) with
      | some (xss, _) => decide _ | none => false) = true ↔ _
    rw [hdec, decide_eq_true_eq]
    have htrunc_iff : ∀ A : Finset (Fin n),
        (((finsetToNatList A).take (f + 1)).any fun u ↦ decide (u ∉ F.image Fin.val)) =
          decide (∃ u ∈ A, u ∉ F) := by
      intro A
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, decide_eq_true_eq, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, hxF⟩
        have hx' := List.mem_of_mem_take hx
        simp only [finsetToNatList, List.mem_map, Finset.mem_toList] at hx'
        obtain ⟨u, huA, rfl⟩ := hx'
        exact ⟨u, huA, fun h ↦ hxF ⟨u, h, rfl⟩⟩
      · rintro ⟨u, huA, huF⟩
        by_cases hle : A.card ≤ f + 1
        · have htake : (finsetToNatList A).take (f + 1) = finsetToNatList A :=
            List.take_of_length_le (by simp [finsetToNatList, hle])
          rw [htake]
          refine ⟨u.val, List.mem_map.mpr ⟨u, Finset.mem_toList.mpr huA, rfl⟩, ?_⟩
          rintro ⟨v, hvF, hvu⟩
          exact huF (Fin.ext hvu ▸ hvF)
        · have hnd : ((finsetToNatList A).take (f + 1)).Nodup :=
            ((Finset.nodup_toList A).map Fin.val_injective).sublist (List.take_sublist _ _)
          have hlen : ((finsetToNatList A).take (f + 1)).length = f + 1 := by
            rw [List.length_take]
            simp only [finsetToNatList, List.length_map, Finset.length_toList]
            omega
          have hcard_lt : (F.image Fin.val).card <
              ((finsetToNatList A).take (f + 1)).toFinset.card := by
            rw [List.toFinset_card_of_nodup hnd, hlen,
              Finset.card_image_of_injective F Fin.val_injective]
            omega
          obtain ⟨x, hx1, hx2⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
          rw [List.mem_toFinset] at hx1
          rw [Finset.mem_image] at hx2
          exact ⟨x, hx1, hx2⟩
    have hfilt_eq : (xss.filter fun xs ↦ xs.any fun u ↦ decide (u ∉ F.image Fin.val)).length =
        (Cs'.filter fun A ↦ decide (∃ u ∈ A, u ∉ F)).length := by
      rw [List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro A _
      exact htrunc_iff A
    rw [hfilt_eq]
    constructor
    · intro h2
      have hsub : (Cs'.filter fun A ↦ decide (∃ u ∈ A, u ∉ F)).Sublist
          (Cs.filter fun A ↦ decide (∃ u ∈ A, u ∉ F)) :=
        (List.take_sublist (f + 2) Cs).filter _
      exact h2.trans hsub.length_le
    · intro h2
      by_cases hlen : Cs.length ≤ f + 2
      · have hCs' : Cs' = Cs := List.take_of_length_le hlen
        simpa [hCs'] using h2
      · have hlen' : Cs'.length = f + 2 := by
          simp [Cs']; omega
        have hdisj' : Cs'.Pairwise Disjoint := hdisj.sublist (List.take_sublist (f + 2) Cs)
        have hdead_le : (Cs'.filter fun A ↦ !decide (∃ u ∈ A, u ∉ F)).length ≤ F.card := by
          have hstep : ∀ (ms : List (Finset (Fin n))) (S : Finset (Fin n)),
              ms.Pairwise Disjoint → (∀ A ∈ ms, A.Nonempty ∧ A ⊆ S) → ms.length ≤ S.card := by
            intro ms
            induction ms with
            | nil => intro _ _ _; simp
            | cons A ms ih =>
              intro S hpw hall
              rw [List.pairwise_cons] at hpw
              obtain ⟨hAne, hAS⟩ := hall A (by simp)
              obtain ⟨x, hxA⟩ := hAne
              have hms_sub : ∀ B ∈ ms, B.Nonempty ∧ B ⊆ S.erase x := by
                intro B hB
                obtain ⟨hBne, hBS⟩ := hall B (by simp [hB])
                refine ⟨hBne, fun y hyB ↦ Finset.mem_erase.mpr ⟨?_, hBS hyB⟩⟩
                intro hyx
                subst hyx
                exact Finset.disjoint_left.mp (hpw.1 B hB) hxA hyB
              have hih := ih (S.erase x) hpw.2 hms_sub
              have hcard_er : (S.erase x).card + 1 = S.card :=
                Finset.card_erase_add_one (hAS hxA)
              simp only [List.length_cons]
              omega
          apply hstep _ F (hdisj'.sublist List.filter_sublist)
          intro A hA
          rw [List.mem_filter] at hA
          refine ⟨(hmem A (List.mem_of_mem_take hA.1)).1, fun u huA ↦ ?_⟩
          by_contra huF
          have htr : decide (∃ v ∈ A, v ∉ F) = true := decide_eq_true ⟨u, huA, huF⟩
          simp [htr] at hA
        have hpart : (Cs'.filter fun A ↦ decide (∃ u ∈ A, u ∉ F)).length +
            (Cs'.filter fun A ↦ !decide (∃ u ∈ A, u ∉ F)).length = Cs'.length := by
          have haux : ∀ ls : List (Finset (Fin n)),
              (ls.filter fun A ↦ decide (∃ u ∈ A, u ∉ F)).length +
                (ls.filter fun A ↦ !decide (∃ u ∈ A, u ∉ F)).length = ls.length := by
            intro ls
            induction ls with
            | nil => simp
            | cons A l ih =>
              simp only [List.filter_cons, List.length_cons]
              cases decide (∃ u ∈ A, u ∉ F) <;> simp <;> omega
          exact haux Cs'
        omega

end SubsetLabels

end Papers.arxiv_2506_23215

end

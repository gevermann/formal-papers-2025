module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Matthias Pfretzschner, Peter
   Stumpf, "Segment Intersection Representations, Level Planarity and Constrained Ordering
   Problems", arXiv:2502.16621, https://arxiv.org/abs/2502.16621. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16621.PQReduce

import Mathlib.Tactic.Linarith

/-!
# PQ-Tree Constraint Characterization and Exact Intersection (`pqIntersect`)

This module establishes:

* `PQTree.constraints`: the canonical list of `≤ 2 * |L(T)|` consecutive leaf subsets of a PQ-tree
  (internal node leaf sets plus adjacent Q-node child-pair unions).
* `PQTree.represents_iff_constraints`: a canonical non-null PQ-tree `T` represents `l` if and only
  if `l` permutes `T.leavesList` and every `C ∈ T.constraints` appears consecutively in `l`.
* `pqIntersect`, `pqIntersect_represents_iff`, `pqIntersect_isCanonical`,
  `pqIntersect_leavesList_perm`: exact PQ-tree intersection by folding `pqReduce` over
  `T₂.constraints`.
-/

public section

namespace Papers.arxiv_2502_16621

/-! ### Canonical Consecutive-Subset Constraints of a PQ-Tree -/

/-- Consecutive unions of adjacent children's leaf lists (for a Q-node). -/
def adjacentPairs {α : Type*} : List (PQTree α) → List (List α)
  | [] => []
  | [_] => []
  | c₁ :: c₂ :: rest => (c₁.leavesList ++ c₂.leavesList) :: adjacentPairs (c₂ :: rest)

/-- Length of `adjacentPairs cs` is `cs.length - 1`. -/
theorem length_adjacentPairs {α : Type*} (cs : List (PQTree α)) :
    (adjacentPairs cs).length = cs.length - 1 := by
  match cs with
  | [] => rfl
  | [_] => rfl
  | c₁ :: c₂ :: rest =>
    rw [adjacentPairs, List.length_cons, length_adjacentPairs (c₂ :: rest)]
    simp only [List.length_cons]
    omega

/-- Membership characterization of `adjacentPairs`. -/
theorem mem_adjacentPairs_iff {α : Type*} {cs : List (PQTree α)} {C : List α} :
    C ∈ adjacentPairs cs ↔
      ∃ (i : ℕ) (hi : i + 1 < cs.length),
        C = (cs[i]'(by omega)).leavesList ++ (cs[i + 1]'hi).leavesList := by
  match cs with
  | [] => simp [adjacentPairs]
  | [_] => simp [adjacentPairs]
  | c₁ :: c₂ :: rest =>
    rw [adjacentPairs, List.mem_cons, mem_adjacentPairs_iff]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨i + 1, by simpa using Nat.add_lt_add_right hi 1, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl rfl
      | succ i' =>
        exact Or.inr ⟨i', by simp only [List.length_cons] at hi ⊢; omega, rfl⟩

/-- Canonical list of consecutive leaf-subset constraints of a PQ-tree `T`: the leaf set of every
internal node together with the leaf-set union of every adjacent pair of children of every
Q-node. -/
def PQTree.constraints {α : Type*} : PQTree α → List (List α)
  | .null => []
  | .empty => []
  | .leaf _ => []
  | .pNode cs => (PQTree.pNode cs).leavesList :: cs.flatMap PQTree.constraints
  | .qNode cs =>
    (PQTree.qNode cs).leavesList :: adjacentPairs cs ++ cs.flatMap PQTree.constraints
termination_by T => sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Equation lemma for `PQTree.constraints` on `.pNode`. -/
theorem PQTree.constraints_pNode {α : Type*} (cs : List (PQTree α)) :
    (PQTree.pNode cs).constraints =
      (PQTree.pNode cs).leavesList :: cs.flatMap PQTree.constraints := by
  rw [PQTree.constraints]

/-- Equation lemma for `PQTree.constraints` on `.qNode`. -/
theorem PQTree.constraints_qNode {α : Type*} (cs : List (PQTree α)) :
    (PQTree.qNode cs).constraints =
      (PQTree.qNode cs).leavesList :: adjacentPairs cs ++ cs.flatMap PQTree.constraints := by
  rw [PQTree.constraints]

/-- Every element of every constraint of `T` belongs to `T.leavesList`. -/
theorem PQTree.constraints_subset_leavesList {α : Type*} (T : PQTree α) :
    ∀ C ∈ T.constraints, ∀ x ∈ C, x ∈ T.leavesList := by
  match T with
  | .null => simp [PQTree.constraints]
  | .empty => simp [PQTree.constraints]
  | .leaf _ => simp [PQTree.constraints]
  | .pNode cs =>
    intro C hC x hx
    rw [PQTree.constraints_pNode, List.mem_cons] at hC
    rcases hC with rfl | hC
    · exact hx
    · rw [List.mem_flatMap] at hC
      obtain ⟨c, hc, hCc⟩ := hC
      rw [PQTree.leavesList_pNode, List.mem_flatMap]
      exact ⟨c, hc, PQTree.constraints_subset_leavesList c C hCc x hx⟩
  | .qNode cs =>
    intro C hC x hx
    rw [PQTree.constraints_qNode, List.cons_append, List.mem_cons, List.mem_append] at hC
    rcases hC with rfl | hAdj | hRec
    · exact hx
    · obtain ⟨i, hi, rfl⟩ := mem_adjacentPairs_iff.mp hAdj
      rw [PQTree.leavesList_qNode, List.mem_flatMap]
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact ⟨cs[i]'(by omega), List.getElem_mem _, hx⟩
      · exact ⟨cs[i + 1]'hi, List.getElem_mem _, hx⟩
    · rw [List.mem_flatMap] at hRec
      obtain ⟨c, hc, hCc⟩ := hRec
      rw [PQTree.leavesList_qNode, List.mem_flatMap]
      exact ⟨c, hc, PQTree.constraints_subset_leavesList c C hCc x hx⟩
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Helper: every adjacent pair of children in a `Nodup` flatMap has `Nodup` union. -/
private theorem nodup_adjacentPairs {α : Type*} {cs : List (PQTree α)}
    (hnd : (cs.flatMap PQTree.leavesList).Nodup) :
    ∀ C ∈ adjacentPairs cs, C.Nodup := by
  match cs with
  | [] => simp [adjacentPairs]
  | [_] => simp [adjacentPairs]
  | c₁ :: c₂ :: rest =>
    intro C hC
    rw [adjacentPairs, List.mem_cons] at hC
    rw [List.flatMap_cons, List.flatMap_cons, ← List.append_assoc] at hnd
    rcases hC with rfl | hC
    · exact (List.nodup_append.mp hnd).1
    · rw [List.append_assoc] at hnd
      have hnd2 : ((c₂ :: rest).flatMap PQTree.leavesList).Nodup := by
        rw [List.flatMap_cons]
        exact (List.nodup_append.mp hnd).2.1
      exact nodup_adjacentPairs hnd2 C hC

/-- Helper: every child of a `Nodup` flatMap has `Nodup` leaf list. -/
private theorem nodup_of_mem_flatMap {α : Type*} {cs : List (PQTree α)}
    (hnd : (cs.flatMap PQTree.leavesList).Nodup) {c : PQTree α} (hc : c ∈ cs) :
    c.leavesList.Nodup := by
  obtain ⟨cs₁, cs₂, rfl⟩ := List.append_of_mem hc
  simp only [List.flatMap_append, List.flatMap_cons] at hnd
  exact (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1

/-- If `T.leavesList.Nodup`, then every constraint `C ∈ T.constraints` is duplicate-free. -/
theorem PQTree.constraints_nodup {α : Type*} (T : PQTree α) (hnd : T.leavesList.Nodup) :
    ∀ C ∈ T.constraints, C.Nodup := by
  match T with
  | .null => simp [PQTree.constraints]
  | .empty => simp [PQTree.constraints]
  | .leaf _ => simp [PQTree.constraints]
  | .pNode cs =>
    intro C hC
    rw [PQTree.constraints_pNode, List.mem_cons] at hC
    rcases hC with rfl | hC
    · exact hnd
    · rw [List.mem_flatMap] at hC
      obtain ⟨c, hc, hCc⟩ := hC
      rw [PQTree.leavesList_pNode] at hnd
      exact PQTree.constraints_nodup c (nodup_of_mem_flatMap hnd hc) C hCc
  | .qNode cs =>
    intro C hC
    rw [PQTree.constraints_qNode, List.cons_append, List.mem_cons, List.mem_append] at hC
    rcases hC with rfl | hAdj | hRec
    · exact hnd
    · rw [PQTree.leavesList_qNode] at hnd
      exact nodup_adjacentPairs hnd C hAdj
    · rw [List.mem_flatMap] at hRec
      obtain ⟨c, hc, hCc⟩ := hRec
      rw [PQTree.leavesList_qNode] at hnd
      exact PQTree.constraints_nodup c (nodup_of_mem_flatMap hnd hc) C hCc
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- If `T.leavesList.Nodup`, then every constraint `C ∈ T.constraints` has length at most
`T.leavesList.length`. -/
theorem PQTree.constraints_elem_length_le {α : Type*} {T : PQTree α}
    (hnd : T.leavesList.Nodup) {C : List α} (hC : C ∈ T.constraints) :
    C.length ≤ T.leavesList.length := by
  classical
  have hCnd := PQTree.constraints_nodup T hnd C hC
  have hsub := PQTree.constraints_subset_leavesList T C hC
  have hle : C.toFinset.card ≤ T.leavesList.toFinset.card :=
    Finset.card_le_card fun x hx ↦ List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  rwa [List.toFinset_card_of_nodup hCnd, List.toFinset_card_of_nodup hnd] at hle

/-- Canonical subtrees satisfy `T.constraints.length + 2 ≤ 2 * T.leavesList.length`. -/
theorem PQTree.constraints_length_le_of_isCanonicalSubtree {α : Type*} (T : PQTree α)
    (hcan : T.IsCanonicalSubtree) :
    T.constraints.length + 2 ≤ 2 * T.leavesList.length := by
  match T with
  | .null => exact absurd hcan PQTree.not_isCanonicalSubtree_null
  | .empty => exact absurd hcan PQTree.not_isCanonicalSubtree_empty
  | .leaf x => simp [PQTree.constraints]
  | .pNode cs =>
    rw [PQTree.isCanonicalSubtree_pNode] at hcan
    rw [PQTree.constraints_pNode, PQTree.leavesList_pNode, List.length_cons, List.length_flatMap,
      List.length_flatMap]
    have hsum : ∀ as : List (PQTree α),
        (∀ c ∈ as, c.constraints.length + 2 ≤ 2 * c.leavesList.length) →
        (as.map (fun c ↦ c.constraints.length)).sum + 2 * as.length ≤
          2 * (as.map (fun c ↦ c.leavesList.length)).sum := by
      intro as has
      induction as with
      | nil => simp
      | cons a as' ih =>
        have h1 := has a List.mem_cons_self
        have h2 := ih fun x hx ↦ has x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    have hle := hsum cs fun c hc ↦
      PQTree.constraints_length_le_of_isCanonicalSubtree c (hcan.2 c hc)
    omega
  | .qNode cs =>
    rw [PQTree.isCanonicalSubtree_qNode] at hcan
    rw [PQTree.constraints_qNode, PQTree.leavesList_qNode, List.cons_append, List.length_cons,
      List.length_append, length_adjacentPairs, List.length_flatMap, List.length_flatMap]
    have hsum : ∀ as : List (PQTree α),
        (∀ c ∈ as, c.constraints.length + 2 ≤ 2 * c.leavesList.length) →
        (as.map (fun c ↦ c.constraints.length)).sum + 2 * as.length ≤
          2 * (as.map (fun c ↦ c.leavesList.length)).sum := by
      intro as has
      induction as with
      | nil => simp
      | cons a as' ih =>
        have h1 := has a List.mem_cons_self
        have h2 := ih fun x hx ↦ has x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    have hle := hsum cs fun c hc ↦
      PQTree.constraints_length_le_of_isCanonicalSubtree c (hcan.2 c hc)
    omega
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Any canonical PQ-tree has at most `2 * T.leavesList.length` constraints. -/
theorem PQTree.constraints_length_le {α : Type*} {T : PQTree α} (hcan : T.IsCanonical) :
    T.constraints.length ≤ 2 * T.leavesList.length := by
  rw [PQTree.isCanonical_iff] at hcan
  rcases hcan.2 with rfl | rfl | hsub
  · simp [PQTree.constraints]
  · simp [PQTree.constraints]
  · have := PQTree.constraints_length_le_of_isCanonicalSubtree T hsub; omega

/-! ### Canonical Constraint Characterization Theorem -/

/-- Helper: if `C` is contained in `b` where `(a ++ b ++ c)` is duplicate-free, then `a` and `c`
are `NoneIn (· ∈ C)`. -/
private theorem noneIn_outside_of_nodup_flat {α : Type*} [DecidableEq α]
    {a b c C : List α} (hnd : (a ++ b ++ c).Nodup) (hsub : ∀ x ∈ C, x ∈ b) :
    NoneIn (fun x ↦ decide (x ∈ C)) a ∧ NoneIn (fun x ↦ decide (x ∈ C)) c := by
  rw [List.nodup_append] at hnd
  obtain ⟨hab, _, hdisj_c⟩ := hnd
  obtain ⟨_, _, hdisj_a⟩ := List.nodup_append.mp hab
  refine ⟨noneIn_iff.mpr fun x hx ↦ ?_, noneIn_iff.mpr fun x hx ↦ ?_⟩
  · simp only [decide_eq_false_iff_not]
    intro hxC
    exact hdisj_a x hx x (hsub x hxC) rfl
  · simp only [decide_eq_false_iff_not]
    intro hxC
    exact hdisj_c x (List.mem_append_right a (hsub x hxC)) x hx rfl

/-- Helper: split a list around two adjacent elements at indices `i` and `i + 1`. -/
private theorem list_split_adj {β : Type*} (cs : List β) (i : ℕ) (hi : i + 1 < cs.length) :
    ∃ cs₁ cs₂, cs = cs₁ ++ [cs[i]'(by omega), cs[i + 1]'hi] ++ cs₂ := by
  refine ⟨cs.take i, cs.drop (i + 2), ?_⟩
  have h1 : cs = cs.take i ++ cs.drop i := (List.take_append_drop i cs).symm
  have h2 : cs.drop i = (cs[i]'(by omega)) :: cs.drop (i + 1) :=
    List.drop_eq_getElem_cons (by omega)
  have h3 : cs.drop (i + 1) = (cs[i + 1]'hi) :: cs.drop (i + 2) :=
    List.drop_eq_getElem_cons hi
  calc
    cs = cs.take i ++ cs.drop i := h1
    _ = cs.take i ++ (cs[i]'(by omega)) :: cs.drop (i + 1) := by rw [h2]
    _ = cs.take i ++ (cs[i]'(by omega)) :: (cs[i + 1]'hi) :: cs.drop (i + 2) := by rw [h3]
    _ = cs.take i ++ [cs[i]'(by omega), cs[i + 1]'hi] ++ cs.drop (i + 2) := by
          simp [List.append_assoc]

/-- Forward direction: every represented list of a `Nodup` PQ-tree satisfies every constraint in
`T.constraints`. -/
private theorem consecIn_constraints_of_represents {α : Type*} [DecidableEq α]
    (T : PQTree α) {l : List α} (hnd : T.leavesList.Nodup) (hrep : T.Represents l) :
    ∀ C ∈ T.constraints, ConsecIn (fun x ↦ decide (x ∈ C)) l := by
  match T with
  | .null => exact absurd hrep (PQTree.not_represents_null l)
  | .empty => cases hrep; simp [PQTree.constraints]
  | .leaf x => cases hrep; simp [PQTree.constraints]
  | .pNode cs =>
    cases hrep with
    | @pNode _ cs' ls hperm hfr =>
      intro C hC
      have hnd_l : ls.flatten.Nodup :=
        ((PQTree.Represents.pNode hperm hfr).perm_leavesList.nodup_iff).mpr hnd
      rw [PQTree.constraints_pNode, List.mem_cons] at hC
      rcases hC with rfl | hC
      · refine (allIn_iff.mpr fun x hx ↦ ?_).endsWithS.consecIn
        exact decide_eq_true ((PQTree.Represents.pNode hperm hfr).perm_leavesList.subset hx)
      · rw [List.mem_flatMap] at hC
        obtain ⟨c, hc, hCc⟩ := hC
        have hc' : c ∈ cs' := hperm.symm.subset hc
        obtain ⟨cs₁, cs₂, hcs'⟩ := List.append_of_mem hc'
        rw [hcs'] at hfr
        obtain ⟨ls₁, lsR, hls, hr1, hrR⟩ := forall₂_append_left_inv hfr
        cases hrR with
        | @cons _ lc _ ls₂ hlc hr2 =>
          have hnd_c : c.leavesList.Nodup := by
            rw [PQTree.leavesList_pNode] at hnd
            exact nodup_of_mem_flatMap hnd hc
          have hlt : sizeOf c < sizeOf (PQTree.pNode cs) := by
            have := List.sizeOf_lt_of_mem hc; simp only [PQTree.pNode.sizeOf_spec]; omega
          have hcon_c : ConsecIn (fun x ↦ decide (x ∈ C)) lc :=
            consecIn_constraints_of_represents c hnd_c hlc C hCc
          have hnd_split : (ls₁.flatten ++ lc ++ ls₂.flatten).Nodup := by
            simpa [hls, List.flatten_append, List.flatten_cons, List.append_assoc] using hnd_l
          have hsub : ∀ x ∈ C, x ∈ lc := fun x hx ↦
            hlc.perm_leavesList.symm.subset (PQTree.constraints_subset_leavesList c C hCc x hx)
          obtain ⟨h1, h2⟩ := noneIn_outside_of_nodup_flat hnd_split hsub
          have hsand := consecIn_sandwich h1 hcon_c h2
          simpa [hls, List.flatten_append, List.flatten_cons, List.append_assoc] using hsand
  | .qNode cs =>
    cases hrep with
    | @qNode _ cs' ls hdir hfr =>
      intro C hC
      have hnd_l : ls.flatten.Nodup :=
        ((PQTree.Represents.qNode hdir hfr).perm_leavesList.nodup_iff).mpr hnd
      rw [PQTree.constraints_qNode, List.cons_append, List.mem_cons, List.mem_append] at hC
      rcases hC with rfl | hAdj | hRec
      · refine (allIn_iff.mpr fun x hx ↦ ?_).endsWithS.consecIn
        exact decide_eq_true ((PQTree.Represents.qNode hdir hfr).perm_leavesList.subset hx)
      · obtain ⟨i, hi, rfl⟩ := mem_adjacentPairs_iff.mp hAdj
        obtain ⟨cs₁, cs₂, hcs_eq⟩ := list_split_adj cs i hi
        set c₁ := cs[i]'(by omega)
        set c₂ := cs[i + 1]'hi
        have hpair_con : ∀ {ds₁ ds₂ : List (PQTree α)} {a b : PQTree α},
            cs' = ds₁ ++ [a, b] ++ ds₂ →
            (a = c₁ ∧ b = c₂ ∨ a = c₂ ∧ b = c₁) →
            ConsecIn (fun x ↦ decide (x ∈ c₁.leavesList ++ c₂.leavesList)) ls.flatten := by
          intro ds₁ ds₂ a b hds hab
          rw [hds] at hfr
          obtain ⟨ls12, ls₂, hls1, hr12, hr₂⟩ := forall₂_append_left_inv hfr
          obtain ⟨ls₁, lsAB, hls2, hr₁, hrAB⟩ := forall₂_append_left_inv hr12
          cases hrAB with
          | @cons _ la _ lsB ha hrB =>
            cases hrB with
            | @cons _ lb _ _ hb hnil =>
              cases hnil
              have hls_eq : ls.flatten = ls₁.flatten ++ (la ++ lb) ++ ls₂.flatten := by
                rw [hls1, hls2]; simp [List.flatten_append, List.append_assoc]
              have hnd_s : (ls₁.flatten ++ (la ++ lb) ++ ls₂.flatten).Nodup := hls_eq ▸ hnd_l
              have hperm_ab : (la ++ lb).Perm (c₁.leavesList ++ c₂.leavesList) := by
                rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ha.perm_leavesList.append hb.perm_leavesList
                · exact (ha.perm_leavesList.append hb.perm_leavesList).trans List.perm_append_comm
              obtain ⟨h1, h2⟩ := noneIn_outside_of_nodup_flat hnd_s fun x hx ↦
                hperm_ab.symm.subset hx
              have hall : AllIn (fun x ↦ decide (x ∈ c₁.leavesList ++ c₂.leavesList)) (la ++ lb) :=
                allIn_iff.mpr fun x hx ↦ decide_eq_true (hperm_ab.subset hx)
              rw [hls_eq]
              exact consecIn_sandwich h1 hall.endsWithS.consecIn h2
        rcases hdir with rfl | rfl
        · exact hpair_con hcs_eq (Or.inl ⟨rfl, rfl⟩)
        · exact hpair_con (ds₁ := cs₂.reverse) (ds₂ := cs₁.reverse)
            (by rw [hcs_eq]; simp [List.reverse_append, List.append_assoc]) (Or.inr ⟨rfl, rfl⟩)
      · rw [List.mem_flatMap] at hRec
        obtain ⟨c, hc, hCc⟩ := hRec
        have hc' : c ∈ cs' := by
          rcases hdir with rfl | rfl
          · exact hc
          · exact List.mem_reverse.mpr hc
        obtain ⟨cs₁, cs₂, hcs'⟩ := List.append_of_mem hc'
        rw [hcs'] at hfr
        obtain ⟨ls₁, lsR, hls, hr1, hrR⟩ := forall₂_append_left_inv hfr
        cases hrR with
        | @cons _ lc _ ls₂ hlc hr2 =>
          have hnd_c : c.leavesList.Nodup := by
            rw [PQTree.leavesList_qNode] at hnd
            exact nodup_of_mem_flatMap hnd hc
          have hlt : sizeOf c < sizeOf (PQTree.qNode cs) := by
            have := List.sizeOf_lt_of_mem hc; simp only [PQTree.qNode.sizeOf_spec]; omega
          have hcon_c : ConsecIn (fun x ↦ decide (x ∈ C)) lc :=
            consecIn_constraints_of_represents c hnd_c hlc C hCc
          have hnd_split : (ls₁.flatten ++ lc ++ ls₂.flatten).Nodup := by
            simpa [hls, List.flatten_append, List.flatten_cons, List.append_assoc] using hnd_l
          have hsub : ∀ x ∈ C, x ∈ lc := fun x hx ↦
            hlc.perm_leavesList.symm.subset (PQTree.constraints_subset_leavesList c C hCc x hx)
          obtain ⟨h1, h2⟩ := noneIn_outside_of_nodup_flat hnd_split hsub
          have hsand := consecIn_sandwich h1 hcon_c h2
          simpa [hls, List.flatten_append, List.flatten_cons, List.append_assoc] using hsand
termination_by sizeOf T
decreasing_by
  all_goals exact hlt

/-- Helper: if `ConsecIn p (x :: rest)` and `p x = true`, then `x :: rest = b ++ d` with
`AllIn p b` and `NoneIn p d`. -/
private theorem consecIn_cons_true_split {α : Type*} (p : α → Bool) {x : α} {rest : List α}
    (hpx : p x = true) (hcon : ConsecIn p (x :: rest)) :
    ∃ b d, x :: rest = b ++ d ∧ AllIn p b ∧ NoneIn p d := by
  induction rest generalizing x with
  | nil =>
    exact ⟨[x], [], rfl, allIn_iff.mpr (by simp [hpx]),
      noneIn_iff.mpr fun _ h ↦ absurd h List.not_mem_nil⟩
  | cons y rest' ih =>
    cases hpy : p y
    · refine ⟨[x], y :: rest', rfl, allIn_iff.mpr (by simp [hpx]), noneIn_iff.mpr fun z hz ↦ ?_⟩
      cases hpz : p z
      · rfl
      · rw [List.mem_cons] at hz
        rcases hz with rfl | hz'
        · rw [hpz] at hpy; exact absurd hpy (by decide)
        · obtain ⟨d₁, d₂, rfl⟩ := List.append_of_mem hz'
          have hbad := (consecIn_iff_no_false_between_trues p (x :: y :: (d₁ ++ z :: d₂))).mp hcon
            [] x [] y d₁ z d₂ (by simp) hpx hpy hpz
          exact False.elim hbad
    · have hsub : ConsecIn p (y :: rest') :=
        consecIn_sublist_middle (l₁ := [x]) (l₂ := y :: rest') (l₃ := []) (by simpa using hcon)
      obtain ⟨b, d, heq, hb, hd⟩ := ih hpy hsub
      refine ⟨x :: b, d, by simp [heq], allIn_iff.mpr fun z hz ↦ ?_, hd⟩
      rw [List.mem_cons] at hz
      exact hz.elim (fun h ↦ h ▸ hpx) (allIn_iff.mp hb z)

/-- **Block Partition Lemma**: if `l` is duplicate-free, permutes `cs.flatMap f` with every `f c`
nonempty, and every `f c` is consecutive in `l`, then `l` splits into contiguous blocks permuting
the `f c` in some permutation `cs'` of `cs`. -/
private theorem block_partition_of_consecIn {α β : Type*} [DecidableEq α]
    {l : List α} {cs : List β} {f : β → List α}
    (hnd : l.Nodup) (hperm : l.Perm (cs.flatMap f))
    (hne : ∀ c ∈ cs, f c ≠ [])
    (hcon : ∀ c ∈ cs, ConsecIn (fun x ↦ decide (x ∈ f c)) l) :
    ∃ (cs' : List β) (ls : List (List α)),
      cs'.Perm cs ∧ l = ls.flatten ∧ List.Forall₂ (fun c b ↦ b.Perm (f c)) cs' ls := by
  induction hlen : cs.length using Nat.strong_induction_on generalizing cs l with
  | _ n ih =>
    cases cs with
    | nil =>
      simp only [List.flatMap_nil] at hperm
      exact ⟨[], [], .nil, List.perm_nil.mp hperm, .nil⟩
    | cons chd ctl =>
      have hl_ne : l ≠ [] := by
        intro hnil; subst hnil
        have hflat := List.perm_nil.mp hperm.symm
        rw [List.flatMap_cons, List.append_eq_nil_iff] at hflat
        exact hne chd List.mem_cons_self hflat.1
      cases l with
      | nil => exact absurd rfl hl_ne
      | cons x rest =>
        have hx_mem : x ∈ (chd :: ctl).flatMap f := hperm.subset List.mem_cons_self
        rw [List.mem_flatMap] at hx_mem
        obtain ⟨c₀, hc₀, hx₀⟩ := hx_mem
        obtain ⟨cs₁, cs₂, hcs_eq⟩ := List.append_of_mem hc₀
        set csRest := cs₁ ++ cs₂
        have hperm_cs : (c₀ :: csRest).Perm (chd :: ctl) := by
          rw [hcs_eq]
          exact List.perm_middle.symm
        have hperm_flat : (x :: rest).Perm (f c₀ ++ csRest.flatMap f) := by
          have hf := (hperm_cs.map f).flatten
          simp only [← List.flatMap_def, List.flatMap_cons] at hf
          exact hperm.trans hf.symm
        have hnd_flat : (f c₀ ++ csRest.flatMap f).Nodup := hperm_flat.nodup_iff.mp hnd
        obtain ⟨hnd_c₀, hnd_rest_flat, _⟩ := List.nodup_append.mp hnd_flat
        obtain ⟨b, d, heq_l, hb, hd⟩ :=
          consecIn_cons_true_split (fun y ↦ decide (y ∈ f c₀)) (decide_eq_true hx₀) (hcon c₀ hc₀)
        have hnd_bd : (b ++ d).Nodup := heq_l ▸ hnd
        obtain ⟨hnd_b, hnd_d, _⟩ := List.nodup_append.mp hnd_bd
        have hb_perm : b.Perm (f c₀) := by
          refine (List.perm_ext_iff_of_nodup hnd_b hnd_c₀).mpr fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
          · exact of_decide_eq_true (allIn_iff.mp hb y hy)
          · have hy_bd : y ∈ b ++ d := by
              rw [← heq_l]; exact hperm_flat.symm.subset (List.mem_append_left _ hy)
            rw [List.mem_append] at hy_bd
            rcases hy_bd with hyb | hyd
            · exact hyb
            · have hny := noneIn_iff.mp hd y hyd
              rw [decide_eq_true hy] at hny
              exact absurd hny (by decide)
        have hd_perm : d.Perm (csRest.flatMap f) := by
          have hbd : (b ++ d).Perm (b ++ csRest.flatMap f) :=
            (heq_l ▸ hperm_flat).trans (hb_perm.symm.append_right _)
          exact (List.perm_append_left_iff b).mp hbd
        have hlen_rest : csRest.length < n := by
          have := hperm_cs.length_eq
          simp only [List.length_cons] at this hlen
          omega
        have hne_rest : ∀ c ∈ csRest, f c ≠ [] := fun c hc ↦
          hne c (hperm_cs.subset (List.mem_cons_of_mem _ hc))
        have hcon_rest : ∀ c ∈ csRest, ConsecIn (fun y ↦ decide (y ∈ f c)) d := by
          intro c hc
          have hc_orig : c ∈ chd :: ctl := hperm_cs.subset (List.mem_cons_of_mem _ hc)
          have hcl := hcon c hc_orig
          rw [heq_l] at hcl
          exact consecIn_sublist_middle (l₁ := b) (l₂ := d) (l₃ := []) (by simpa using hcl)
        obtain ⟨cs', ls', hcs'_p, hd_eq, hfr'⟩ :=
          ih csRest.length hlen_rest hnd_d hd_perm hne_rest hcon_rest rfl
        exact ⟨c₀ :: cs', b :: ls', (hcs'_p.cons c₀).trans hperm_cs,
          by rw [heq_l, hd_eq, List.flatten_cons], .cons hb_perm hfr'⟩

/-- **Path Automorphism Lemma**: if `cs'` permutes a duplicate-free list `cs` and preserves
adjacency of every consecutive pair `cs[i], cs[i+1]`, then `cs' = cs` or `cs' = cs.reverse`. -/
private theorem perm_eq_or_eq_reverse_of_adj {β : Type*} [DecidableEq β]
    {cs cs' : List β} (hnd : cs.Nodup) (hperm : cs'.Perm cs)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < cs.length),
      cs'.idxOf (cs[i]'(by omega)) + 1 = cs'.idxOf (cs[i + 1]'hi) ∨
      cs'.idxOf (cs[i + 1]'hi) + 1 = cs'.idxOf (cs[i]'(by omega))) :
    cs' = cs ∨ cs' = cs.reverse := by
  have hlen : cs'.length = cs.length := hperm.length_eq
  by_cases hsmall : cs.length ≤ 1
  · left
    cases cs with
    | nil => exact List.perm_nil.mp hperm
    | cons a as =>
      cases as with
      | nil => exact List.perm_singleton.mp hperm
      | cons _ _ => simp at hsmall
  · push Not at hsmall
    have hpi_lt : ∀ (i : ℕ) (hi : i < cs.length), cs'.idxOf (cs[i]'hi) < cs.length := fun i hi ↦ by
      rw [← hlen]
      exact List.idxOf_lt_length_of_mem (hperm.symm.subset (List.getElem_mem hi))
    have hpi_get : ∀ (i : ℕ) (hi : i < cs.length),
        cs'[cs'.idxOf (cs[i]'hi)]'(by rw [hlen]; exact hpi_lt i hi) = cs[i]'hi := fun i hi ↦
      List.getElem_idxOf (by rw [hlen]; exact hpi_lt i hi)
    have hpi_inj : ∀ {i j : ℕ} (hi : i < cs.length) (hj : j < cs.length),
        cs'.idxOf (cs[i]'hi) = cs'.idxOf (cs[j]'hj) → i = j := by
      intro i j hi hj heq
      have hget : cs[i]'hi = cs[j]'hj := by
        rw [← hpi_get i hi, ← hpi_get j hj]
        simp only [heq]
      exact (List.Nodup.getElem_inj_iff hnd).mp hget
    rcases hadj 0 hsmall with hinc | hdec
    · left
      simp only [Nat.zero_add] at hinc
      have hstep : ∀ (i : ℕ) (hi : i < cs.length),
          cs'.idxOf (cs[i]'hi) = cs'.idxOf (cs[0]'(by omega)) + i := by
        intro i
        induction i using Nat.strong_induction_on with
        | _ n ihn =>
          intro hn
          match n with
          | 0 => omega
          | 1 => omega
          | k + 2 =>
            have hk1 := ihn (k + 1) (by omega) (by omega)
            have hk0 := ihn k (by omega) (by omega)
            have hstep' := hadj (k + 1) hn
            have hidx : cs[k + 1 + 1]'hn = cs[k + 2]'hn := rfl
            rw [hidx] at hstep'
            rcases hstep' with h1 | h2
            · omega
            · have heq : cs'.idxOf (cs[k + 2]'hn) = cs'.idxOf (cs[k]'(by omega)) := by omega
              have := hpi_inj hn (by omega) heq
              omega
      have hlast := hstep (cs.length - 1) (by omega)
      have hlt_last := hpi_lt (cs.length - 1) (by omega)
      have h0 : cs'.idxOf (cs[0]'(by omega)) = 0 := by omega
      refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
      have hpi_i : cs'.idxOf (cs[i]'hi2) = i := by rw [hstep i hi2, h0]; omega
      have hget := hpi_get i hi2
      simpa [hpi_i] using hget
    · right
      simp only [Nat.zero_add] at hdec
      have hstep : ∀ (i : ℕ) (hi : i < cs.length),
          cs'.idxOf (cs[i]'hi) + i = cs'.idxOf (cs[0]'(by omega)) := by
        intro i
        induction i using Nat.strong_induction_on with
        | _ n ihn =>
          intro hn
          match n with
          | 0 => omega
          | 1 => omega
          | k + 2 =>
            have hk1 := ihn (k + 1) (by omega) (by omega)
            have hk0 := ihn k (by omega) (by omega)
            have hstep' := hadj (k + 1) hn
            have hidx : cs[k + 1 + 1]'hn = cs[k + 2]'hn := rfl
            rw [hidx] at hstep'
            rcases hstep' with h1 | h2
            · have heq : cs'.idxOf (cs[k + 2]'hn) = cs'.idxOf (cs[k]'(by omega)) := by omega
              have := hpi_inj hn (by omega) heq
              omega
            · omega
      have hlast := hstep (cs.length - 1) (by omega)
      have hlt0 := hpi_lt 0 (by omega)
      have h0 : cs'.idxOf (cs[0]'(by omega)) = cs.length - 1 := by omega
      refine List.ext_getElem (by rw [List.length_reverse, hlen]) fun j hj1 hj2 ↦ ?_
      have hrev_get : cs.reverse[j]'hj2 =
          cs[cs.length - 1 - j]'(by rw [List.length_reverse] at hj2; omega) :=
        List.getElem_reverse hj2
      rw [hrev_get]
      set i := cs.length - 1 - j
      have hi : i < cs.length := by rw [List.length_reverse] at hj2; omega
      have hpi_i : cs'.idxOf (cs[i]'hi) = j := by
        have := hstep i hi
        rw [h0] at this
        omega
      have hget := hpi_get i hi
      simpa [hpi_i] using hget

/-- Helper: index into `List.Forall₂`. -/
private theorem forall₂_getElem {α β : Type*} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) (i : ℕ) (ha : i < as.length) (hb : i < bs.length) :
    R (as[i]'ha) (bs[i]'hb) := by
  induction h generalizing i with
  | nil => cases ha
  | cons h1 _ ih =>
    cases i with
    | zero => exact h1
    | succ i' => exact ih i' (by simpa using ha) (by simpa using hb)

/-- Helper: split a list at three strictly ordered indices `a < k < b`. -/
private theorem list_split_three {β : Type*} (ls : List β) {a k b : ℕ}
    (hak : a < k) (hkb : k < b) (hb : b < ls.length) :
    ∃ u₁ u₂ u₃ u₄ : List β,
      ls = u₁ ++ [ls[a]'(by omega)] ++ u₂ ++ [ls[k]'(by omega)] ++ u₃ ++ [ls[b]'hb] ++ u₄ := by
  have ha : a < ls.length := by omega
  have hk : k < ls.length := by omega
  set u₁ := ls.take a
  set u₂ := (ls.drop (a + 1)).take (k - a - 1)
  set u₃ := (ls.drop (k + 1)).take (b - k - 1)
  set u₄ := ls.drop (b + 1)
  refine ⟨u₁, u₂, u₃, u₄, ?_⟩
  have h1 : ls = u₁ ++ ls[a]'ha :: ls.drop (a + 1) := by
    calc ls = u₁ ++ ls.drop a := (List.take_append_drop a ls).symm
      _ = u₁ ++ ls[a]'ha :: ls.drop (a + 1) := by rw [List.drop_eq_getElem_cons ha]
  have h2 : ls.drop (a + 1) = u₂ ++ ls[k]'hk :: ls.drop (k + 1) := by
    calc ls.drop (a + 1)
        = u₂ ++ (ls.drop (a + 1)).drop (k - a - 1) := (List.take_append_drop _ _).symm
      _ = u₂ ++ ls.drop k := by rw [List.drop_drop]; congr 2; omega
      _ = u₂ ++ ls[k]'hk :: ls.drop (k + 1) := by rw [List.drop_eq_getElem_cons hk]
  have h3 : ls.drop (k + 1) = u₃ ++ ls[b]'hb :: u₄ := by
    calc ls.drop (k + 1)
        = u₃ ++ (ls.drop (k + 1)).drop (b - k - 1) := (List.take_append_drop _ _).symm
      _ = u₃ ++ ls.drop b := by rw [List.drop_drop]; congr 2; omega
      _ = u₃ ++ ls[b]'hb :: u₄ := by rw [List.drop_eq_getElem_cons hb]
  rw [h3] at h2; rw [h2] at h1
  simpa [List.append_assoc] using h1

/-- Helper: in a `Forall₂ (fun c b ↦ b.Perm c.leavesList)` on nonempty pairwise-disjoint blocks,
if `c₁.leavesList ++ c₂.leavesList` is consecutive in `ls.flatten`, then `c₁` and `c₂` are
adjacent in `cs'`. -/
private theorem adjacent_of_consecIn_union {α : Type*} [DecidableEq α] [DecidableEq (PQTree α)]
    {cs' : List (PQTree α)} {ls : List (List α)}
    (hnd : ls.flatten.Nodup)
    (hne : ∀ c ∈ cs', c.leavesList ≠ [])
    (hfr : List.Forall₂ (fun c b ↦ b.Perm c.leavesList) cs' ls)
    {c₁ c₂ : PQTree α} (hc₁ : c₁ ∈ cs') (hc₂ : c₂ ∈ cs') (hneq : c₁ ≠ c₂)
    (hcon : ConsecIn (fun x ↦ decide (x ∈ c₁.leavesList ++ c₂.leavesList)) ls.flatten) :
    cs'.idxOf c₁ + 1 = cs'.idxOf c₂ ∨ cs'.idxOf c₂ + 1 = cs'.idxOf c₁ := by
  have hlen : cs'.length = ls.length := hfr.length_eq
  set i₁ := cs'.idxOf c₁
  set i₂ := cs'.idxOf c₂
  have hi₁ : i₁ < cs'.length := List.idxOf_lt_length_of_mem hc₁
  have hi₂ : i₂ < cs'.length := List.idxOf_lt_length_of_mem hc₂
  have hget₁ : cs'[i₁]'hi₁ = c₁ := List.getElem_idxOf hi₁
  have hget₂ : cs'[i₂]'hi₂ = c₂ := List.getElem_idxOf hi₂
  have hi_ne : i₁ ≠ i₂ := by
    intro h; apply hneq; rw [← hget₁, ← hget₂]; simp only [h]
  have hno_between : ∀ (a b k : ℕ) (ha : a < cs'.length) (hb : b < cs'.length),
      (a = i₁ ∧ b = i₂ ∨ a = i₂ ∧ b = i₁) → a < k → k < b → False := by
    intro a b k ha hb hab hak hkb
    have hk : k < cs'.length := by omega
    have ha' : a < ls.length := by omega
    have hk' : k < ls.length := by omega
    have hb' : b < ls.length := by omega
    obtain ⟨u₁, u₂, u₃, u₄, hls_eq⟩ := list_split_three ls hak hkb hb'
    have hp_a : (ls[a]'ha').Perm (cs'[a]'ha).leavesList := forall₂_getElem hfr a ha ha'
    have hp_k : (ls[k]'hk').Perm (cs'[k]'hk).leavesList := forall₂_getElem hfr k hk hk'
    have hp_b : (ls[b]'hb').Perm (cs'[b]'hb).leavesList := forall₂_getElem hfr b hb hb'
    have hne_a : ls[a]'ha' ≠ [] := fun h ↦
      hne (cs'[a]'ha) (List.getElem_mem ha) (List.perm_nil.mp (h ▸ hp_a).symm)
    have hne_k : ls[k]'hk' ≠ [] := fun h ↦
      hne (cs'[k]'hk) (List.getElem_mem hk) (List.perm_nil.mp (h ▸ hp_k).symm)
    have hne_b : ls[b]'hb' ≠ [] := fun h ↦
      hne (cs'[b]'hb) (List.getElem_mem hb) (List.perm_nil.mp (h ▸ hp_b).symm)
    obtain ⟨xa, hxa⟩ := List.exists_mem_of_ne_nil (ls[a]'ha') hne_a
    obtain ⟨xk, hxk⟩ := List.exists_mem_of_ne_nil (ls[k]'hk') hne_k
    obtain ⟨xb, hxb⟩ := List.exists_mem_of_ne_nil (ls[b]'hb') hne_b
    have hpxa : decide (xa ∈ c₁.leavesList ++ c₂.leavesList) = true := by
      rw [decide_eq_true_eq, List.mem_append]
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (hget₁ ▸ hp_a.subset hxa)
      · exact Or.inr (hget₂ ▸ hp_a.subset hxa)
    have hpxb : decide (xb ∈ c₁.leavesList ++ c₂.leavesList) = true := by
      rw [decide_eq_true_eq, List.mem_append]
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (hget₂ ▸ hp_b.subset hxb)
      · exact Or.inl (hget₁ ▸ hp_b.subset hxb)
    have hpxk : decide (xk ∈ c₁.leavesList ++ c₂.leavesList) = false := by
      rw [decide_eq_false_iff_not, List.mem_append]
      intro hmem
      have hnd_flat : (u₁.flatten ++ ls[a]'ha' ++ u₂.flatten ++ ls[k]'hk' ++
          u₃.flatten ++ ls[b]'hb' ++ u₄.flatten).Nodup := by
        have hfl := congrArg List.flatten hls_eq
        simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.append_assoc] at hfl
        have hfl' : ls.flatten = u₁.flatten ++ ls[a]'ha' ++ u₂.flatten ++ ls[k]'hk' ++
            u₃.flatten ++ ls[b]'hb' ++ u₄.flatten := by
          simpa [List.append_assoc] using hfl
        rwa [← hfl']
      have hxk_in_a_or_b : xk ∈ ls[a]'ha' ∨ xk ∈ ls[b]'hb' := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hmem with h1 | h2
        · exact Or.inl (hp_a.symm.subset (hget₁.symm ▸ h1))
        · exact Or.inr (hp_b.symm.subset (hget₂.symm ▸ h2))
        · exact Or.inr (hp_b.symm.subset (hget₁.symm ▸ h1))
        · exact Or.inl (hp_a.symm.subset (hget₂.symm ▸ h2))
      rcases hxk_in_a_or_b with hka | hkb'
      · have h1 := (List.nodup_append.mp hnd_flat).1
        have h2 := (List.nodup_append.mp h1).1
        have h3 := (List.nodup_append.mp h2).1
        have h4 := (List.nodup_append.mp h3).2.2
        exact h4 xk (List.mem_append_left _ (List.mem_append_right _ hka)) xk hxk rfl
      · have h1 := (List.nodup_append.mp hnd_flat).1
        have h2 := (List.nodup_append.mp h1).2.2
        exact h2 xk (List.mem_append_left _ (List.mem_append_right _ hxk)) xk hkb' rfl
    obtain ⟨sa₁, sa₂, hsa⟩ := List.append_of_mem hxa
    obtain ⟨sk₁, sk₂, hsk⟩ := List.append_of_mem hxk
    obtain ⟨sb₁, sb₂, hsb⟩ := List.append_of_mem hxb
    have hflat_eq : ls.flatten =
        (u₁.flatten ++ sa₁) ++ xa :: (sa₂ ++ u₂.flatten ++ sk₁) ++
          xk :: (sk₂ ++ u₃.flatten ++ sb₁) ++ xb :: (sb₂ ++ u₄.flatten) := by
      have hfl := congrArg List.flatten hls_eq
      simp only [List.flatten_append, List.flatten_cons, List.nil_append,
        hsa, hsk, hsb, List.cons_append, List.append_assoc] at hfl ⊢
      exact hfl
    exact (consecIn_iff_no_false_between_trues _ _).mp hcon _ _ _ _ _ _ _ hflat_eq hpxa hpxk hpxb
  by_cases hlt : i₁ < i₂
  · left
    by_contra hne1
    exact hno_between i₁ i₂ (i₁ + 1) hi₁ hi₂ (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega)
  · right
    by_contra hne2
    exact hno_between i₂ i₁ (i₂ + 1) hi₂ hi₁ (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega)

/-- Helper: if `(cs.flatMap PQTree.leavesList).Nodup` and every child has nonempty leaf list,
then `cs.Nodup`. -/
private theorem nodup_of_flatMap_leavesList_nodup {α : Type*} {cs : List (PQTree α)}
    (hnd : (cs.flatMap PQTree.leavesList).Nodup)
    (hne : ∀ c ∈ cs, c.leavesList ≠ []) : cs.Nodup := by
  induction cs with
  | nil => exact List.nodup_nil
  | cons c rest ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rw [List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ih hnd.2.1 fun x hx ↦ hne x (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hne c List.mem_cons_self)
    exact hnd.2.2 x hx x (List.mem_flatMap.mpr ⟨c, hmem, hx⟩) rfl

/-- Backward direction on canonical subtrees: if `l` permutes `T.leavesList` and satisfies every
constraint in `T.constraints`, then `T.Represents l`. -/
private theorem represents_of_consecIn_constraints {α : Type*} [DecidableEq α]
    (T : PQTree α) (hcan : T.IsCanonicalSubtree) (hnd : T.leavesList.Nodup)
    {l : List α} (hperm : l.Perm T.leavesList)
    (hcon : ∀ C ∈ T.constraints, ConsecIn (fun x ↦ decide (x ∈ C)) l) :
    T.Represents l := by
  classical
  have hnd_l : l.Nodup := hperm.nodup_iff.mpr hnd
  have hchild_con : ∀ (c : PQTree α), (∀ C ∈ c.constraints, C ∈ T.constraints) →
      c.IsCanonicalSubtree → ConsecIn (fun x ↦ decide (x ∈ c.leavesList)) l := by
    intro c hsub hc_can
    cases c with
    | null => exact absurd hc_can PQTree.not_isCanonicalSubtree_null
    | empty => exact absurd hc_can PQTree.not_isCanonicalSubtree_empty
    | leaf x =>
      refine consecIn_of_filter_length_le_one ?_
      have hlen : (l.filter fun y ↦ decide (y ∈ [x])).length ≤ 1 := by
        have hnd_f : (l.filter fun y ↦ decide (y ∈ [x])).Nodup := hnd_l.filter _
        cases hf : l.filter (fun y ↦ decide (y ∈ [x])) with
        | nil => simp
        | cons a as =>
          cases as with
          | nil => simp
          | cons b bs =>
            have ha : a ∈ l.filter (fun y ↦ decide (y ∈ [x])) := by rw [hf]; simp
            have hb : b ∈ l.filter (fun y ↦ decide (y ∈ [x])) := by rw [hf]; simp
            rw [List.mem_filter, decide_eq_true_eq, List.mem_singleton] at ha hb
            rw [hf, List.nodup_cons] at hnd_f
            exact absurd (ha.2.trans hb.2.symm ▸ List.mem_cons_self) hnd_f.1
      simpa using hlen
    | pNode ds =>
      exact hcon _ (hsub _ (by rw [PQTree.constraints_pNode]; exact List.mem_cons_self))
    | qNode ds =>
      exact hcon _ (hsub _ (by rw [PQTree.constraints_qNode]; exact List.mem_cons_self))
  match T with
  | .null => exact absurd hcan PQTree.not_isCanonicalSubtree_null
  | .empty => exact absurd hcan PQTree.not_isCanonicalSubtree_empty
  | .leaf x =>
    rw [PQTree.leavesList_leaf] at hperm
    rw [List.perm_singleton.mp hperm]
    exact .leaf x
  | .pNode cs =>
    rw [PQTree.isCanonicalSubtree_pNode] at hcan
    rw [PQTree.leavesList_pNode] at hperm hnd
    have hne : ∀ c ∈ cs, c.leavesList ≠ [] := fun c hc ↦
      List.ne_nil_of_length_pos
        (PQTree.length_leavesList_pos_of_isNonNullSubtree c (hcan.2 c hc).isNonNullSubtree)
    have hcon_c : ∀ c ∈ cs, ConsecIn (fun x ↦ decide (x ∈ c.leavesList)) l := fun c hc ↦
      hchild_con c (fun C hC ↦ by
        rw [PQTree.constraints_pNode]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hC⟩)) (hcan.2 c hc)
    obtain ⟨cs', ls, hcs'_p, rfl, hfr⟩ := block_partition_of_consecIn hnd_l hperm hne hcon_c
    have hrec : ∀ {as : List (PQTree α)} {bs : List (List α)},
        (∀ c ∈ as, c ∈ cs) →
        (∀ b ∈ bs, ∀ C ∈ (PQTree.pNode cs).constraints, ConsecIn (fun x ↦ decide (x ∈ C)) b) →
        List.Forall₂ (fun c b ↦ b.Perm c.leavesList) as bs →
        List.Forall₂ PQTree.Represents as bs := by
      intro as bs has hbs hr
      induction hr with
      | nil => exact .nil
      | @cons c b as' bs' hcb _ ih =>
        have hc : c ∈ cs := has c List.mem_cons_self
        have hlt : sizeOf c < sizeOf (PQTree.pNode cs) := by
          have := List.sizeOf_lt_of_mem hc; simp only [PQTree.pNode.sizeOf_spec]; omega
        have hrep_c : c.Represents b :=
          represents_of_consecIn_constraints c (hcan.2 c hc) (nodup_of_mem_flatMap hnd hc) hcb
            fun C hC ↦ hbs b List.mem_cons_self C
              (by rw [PQTree.constraints_pNode]
                  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hC⟩))
        exact .cons hrep_c
          (ih (fun x hx ↦ has x (List.mem_cons_of_mem _ hx))
            (fun y hy ↦ hbs y (List.mem_cons_of_mem _ hy)))
    refine .pNode hcs'_p (hrec (fun c hc ↦ hcs'_p.subset hc) (fun b hb C hC ↦ ?_) hfr)
    obtain ⟨ls₁, ls₂, hls_eq⟩ := List.append_of_mem hb
    have hcb := hcon C hC
    rw [hls_eq, List.flatten_append, List.flatten_cons, ← List.append_assoc] at hcb
    exact consecIn_sublist_middle hcb
  | .qNode cs =>
    rw [PQTree.isCanonicalSubtree_qNode] at hcan
    rw [PQTree.leavesList_qNode] at hperm hnd
    have hne : ∀ c ∈ cs, c.leavesList ≠ [] := fun c hc ↦
      List.ne_nil_of_length_pos
        (PQTree.length_leavesList_pos_of_isNonNullSubtree c (hcan.2 c hc).isNonNullSubtree)
    have hcon_c : ∀ c ∈ cs, ConsecIn (fun x ↦ decide (x ∈ c.leavesList)) l := fun c hc ↦
      hchild_con c (fun C hC ↦ by
        rw [PQTree.constraints_qNode, List.cons_append]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hC⟩)))
        (hcan.2 c hc)
    obtain ⟨cs', ls, hcs'_p, rfl, hfr⟩ := block_partition_of_consecIn hnd_l hperm hne hcon_c
    have hcs_nd : cs.Nodup := nodup_of_flatMap_leavesList_nodup hnd hne
    have hadj : ∀ (i : ℕ) (hi : i + 1 < cs.length),
        cs'.idxOf (cs[i]'(by omega)) + 1 = cs'.idxOf (cs[i + 1]'hi) ∨
        cs'.idxOf (cs[i + 1]'hi) + 1 = cs'.idxOf (cs[i]'(by omega)) := by
      intro i hi
      have hci : cs[i]'(by omega) ∈ cs' := hcs'_p.symm.subset (List.getElem_mem _)
      have hci1 : cs[i + 1]'hi ∈ cs' := hcs'_p.symm.subset (List.getElem_mem _)
      have hneq : cs[i]'(by omega) ≠ cs[i + 1]'hi := by
        intro heq
        have := (List.Nodup.getElem_inj_iff hcs_nd).mp heq
        omega
      have hcon_u : ConsecIn (fun x ↦
          decide (x ∈ (cs[i]'(by omega)).leavesList ++ (cs[i + 1]'hi).leavesList)) ls.flatten := by
        refine hcon _ ?_
        rw [PQTree.constraints_qNode, List.cons_append]
        exact List.mem_cons_of_mem _ (List.mem_append_left _
          (mem_adjacentPairs_iff.mpr ⟨i, hi, rfl⟩))
      exact adjacent_of_consecIn_union hnd_l (fun c hc ↦ hne c (hcs'_p.subset hc)) hfr
        hci hci1 hneq hcon_u
    have hdir : cs' = cs ∨ cs' = cs.reverse := perm_eq_or_eq_reverse_of_adj hcs_nd hcs'_p hadj
    have hrec : ∀ {as : List (PQTree α)} {bs : List (List α)},
        (∀ c ∈ as, c ∈ cs) →
        (∀ b ∈ bs, ∀ C ∈ (PQTree.qNode cs).constraints, ConsecIn (fun x ↦ decide (x ∈ C)) b) →
        List.Forall₂ (fun c b ↦ b.Perm c.leavesList) as bs →
        List.Forall₂ PQTree.Represents as bs := by
      intro as bs has hbs hr
      induction hr with
      | nil => exact .nil
      | @cons c b as' bs' hcb _ ih =>
        have hc : c ∈ cs := has c List.mem_cons_self
        have hlt : sizeOf c < sizeOf (PQTree.qNode cs) := by
          have := List.sizeOf_lt_of_mem hc; simp only [PQTree.qNode.sizeOf_spec]; omega
        have hrep_c : c.Represents b :=
          represents_of_consecIn_constraints c (hcan.2 c hc) (nodup_of_mem_flatMap hnd hc) hcb
            fun C hC ↦ hbs b List.mem_cons_self C
              (by rw [PQTree.constraints_qNode, List.cons_append]
                  exact List.mem_cons_of_mem _
                    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hC⟩)))
        exact .cons hrep_c
          (ih (fun x hx ↦ has x (List.mem_cons_of_mem _ hx))
            (fun y hy ↦ hbs y (List.mem_cons_of_mem _ hy)))
    refine .qNode hdir (hrec (fun c hc ↦ hcs'_p.subset hc) (fun b hb C hC ↦ ?_) hfr)
    obtain ⟨ls₁, ls₂, hls_eq⟩ := List.append_of_mem hb
    have hcb := hcon C hC
    rw [hls_eq, List.flatten_append, List.flatten_cons, ← List.append_assoc] at hcb
    exact consecIn_sublist_middle hcb
termination_by sizeOf T
decreasing_by
  all_goals exact hlt

/-- **Canonical Constraint Characterization Theorem**: for every canonical non-null PQ-tree `T`,
`T.Represents l` holds if and only if `l.Perm T.leavesList` and every `C ∈ T.constraints` appears
consecutively in `l`. -/
theorem PQTree.represents_iff_constraints {α : Type*} [DecidableEq α] {T : PQTree α}
    (hcan : T.IsCanonical) (hne : T ≠ .null) (l : List α) :
    T.Represents l ↔
      l.Perm T.leavesList ∧ ∀ C ∈ T.constraints, ConsecIn (fun x ↦ decide (x ∈ C)) l := by
  rw [PQTree.isCanonical_iff] at hcan
  rcases hcan with ⟨hnd, rfl | rfl | hsub⟩
  · exact absurd rfl hne
  · constructor
    · intro h; cases h; rw [PQTree.leavesList_empty]; exact ⟨.nil, by simp [PQTree.constraints]⟩
    · rintro ⟨hp, _⟩; rw [PQTree.leavesList_empty] at hp; rw [List.perm_nil.mp hp]; exact .empty
  · constructor
    · intro h
      exact ⟨h.perm_leavesList, consecIn_constraints_of_represents T hnd h⟩
    · rintro ⟨hp, hc⟩
      exact represents_of_consecIn_constraints T hsub hnd hp hc

/-! ### Exact PQ-Tree Intersection (`pqIntersect`) -/

/-- Intersect two canonical PQ-trees `T₁` and `T₂` over the same leaf set by folding `pqReduce`
over all canonical constraints of `T₂`. -/
def pqIntersect {α : Type*} [DecidableEq α] (T₁ T₂ : PQTree α) : PQTree α :=
  if T₁.isNull || T₂.isNull then .null
  else T₂.constraints.foldl (fun acc C ↦ pqReduce (fun x ↦ decide (x ∈ C)) acc) T₁

/-- Unfolding equation for `pqIntersect`. -/
theorem pqIntersect_eq {α : Type*} [DecidableEq α] (T₁ T₂ : PQTree α) :
    pqIntersect T₁ T₂ =
      if T₁.isNull || T₂.isNull then .null
      else T₂.constraints.foldl (fun acc C ↦ pqReduce (fun x ↦ decide (x ∈ C)) acc) T₁ := by
  unfold pqIntersect; rfl

/-- Helper: `T.isNull = true ↔ T = .null`. -/
theorem isNull_eq_true_iff {α : Type*} (T : PQTree α) :
    T.isNull = true ↔ T = .null :=
  PQTree.isNull_eq_true_iff T

/-- Helper: folding `pqReduce` over `.null` always stays `.null`. -/
private theorem foldl_pqReduce_null {α : Type*} (ps : List (α → Bool)) :
    ps.foldl (fun acc p ↦ pqReduce p acc) (.null : PQTree α) = .null := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.foldl_cons]
    have h0 : pqReduce q (.null : PQTree α) = .null := by rw [pqReduce_eq]
    rw [h0]; exact ih

/-- Helper: folding `pqReduce` over a list of predicates preserves canonicality, leaf permutation
when non-null, and exact representation semantics. -/
private theorem foldl_pqReduce_spec {α : Type*} (ps : List (α → Bool)) {T : PQTree α}
    (hcan : T.IsCanonical) :
    (ps.foldl (fun acc p ↦ pqReduce p acc) T).IsCanonical ∧
    (ps.foldl (fun acc p ↦ pqReduce p acc) T ≠ .null →
      (ps.foldl (fun acc p ↦ pqReduce p acc) T).leavesList.Perm T.leavesList) ∧
    ∀ l, (ps.foldl (fun acc p ↦ pqReduce p acc) T).Represents l ↔
      T.Represents l ∧ ∀ p ∈ ps, ConsecIn p l := by
  induction ps generalizing T with
  | nil =>
    refine ⟨hcan, fun _ ↦ List.Perm.refl _, fun l ↦ ?_⟩
    exact ⟨fun h ↦ ⟨h, fun _ hm ↦ absurd hm List.not_mem_nil⟩, fun h ↦ h.1⟩
  | cons p ps' ih =>
    simp only [List.foldl_cons]
    have hsp := pqReduce_spec p hcan
    obtain ⟨hcan', hperm', hrep'⟩ := ih hsp.1
    refine ⟨hcan', fun hne ↦ ?_, fun l ↦ ?_⟩
    · have hne1 : pqReduce p T ≠ .null := by
        intro h0
        apply hne
        rw [h0]
        exact foldl_pqReduce_null ps'
      exact (hperm' hne).trans (hsp.2.1 hne1)
    · rw [hrep' l, hsp.2.2 l]
      constructor
      · rintro ⟨⟨hT, hp⟩, hrest⟩
        refine ⟨hT, fun q hq ↦ ?_⟩
        rw [List.mem_cons] at hq
        exact hq.elim (fun h ↦ h ▸ hp) (hrest q)
      · rintro ⟨hT, hall⟩
        exact ⟨⟨hT, hall p List.mem_cons_self⟩, fun q hq ↦ hall q (List.mem_cons_of_mem _ hq)⟩

/-- Helper: relate `foldl (fun acc C ↦ pqReduce (fun x ↦ decide (x ∈ C)) acc)` to
`foldl_pqReduce`. -/
private theorem foldl_pqReduce_mem_eq {α : Type*} [DecidableEq α] (Cs : List (List α))
    (T : PQTree α) :
    Cs.foldl (fun acc C ↦ pqReduce (fun x ↦ decide (x ∈ C)) acc) T =
      (Cs.map fun C x ↦ decide (x ∈ C)).foldl (fun acc p ↦ pqReduce p acc) T := by
  induction Cs generalizing T with
  | nil => rfl
  | cons C Cs' ih => simp only [List.foldl_cons, List.map_cons, ih]

/-- **PQ-Tree Intersection Specification**: for any two canonical PQ-trees `T₁, T₂` over the same
leaf set (`T₁ ≠ .null → T₂ ≠ .null → T₁.leavesList.Perm T₂.leavesList`), `pqIntersect T₁ T₂` is
canonical, preserves `leavesList` up to permutation when non-null, and represents precisely the
common orderings of `T₁` and `T₂`. -/
theorem pqIntersect_spec {α : Type*} [DecidableEq α] {T₁ T₂ : PQTree α}
    (h1 : T₁.IsCanonical) (h2 : T₂.IsCanonical)
    (hperm : T₁ ≠ .null → T₂ ≠ .null → T₁.leavesList.Perm T₂.leavesList) :
    (pqIntersect T₁ T₂).IsCanonical ∧
    (pqIntersect T₁ T₂ ≠ .null → (pqIntersect T₁ T₂).leavesList.Perm T₁.leavesList) ∧
    ∀ l, (pqIntersect T₁ T₂).Represents l ↔ T₁.Represents l ∧ T₂.Represents l := by
  unfold pqIntersect
  by_cases hnull : (T₁.isNull || T₂.isNull) = true
  · simp only [hnull, ↓reduceIte]
    rw [Bool.or_eq_true, isNull_eq_true_iff, isNull_eq_true_iff] at hnull
    refine ⟨(PQTree.isCanonical_iff _).mpr ⟨by simp, Or.inl rfl⟩, fun h ↦ absurd rfl h,
      fun l ↦ ⟨fun h ↦ absurd h (PQTree.not_represents_null l), fun ⟨hr1, hr2⟩ ↦ ?_⟩⟩
    rcases hnull with rfl | rfl
    · exact absurd hr1 (PQTree.not_represents_null l)
    · exact absurd hr2 (PQTree.not_represents_null l)
  · have hnf : (T₁.isNull || T₂.isNull) = false := Bool.eq_false_iff.mpr hnull
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    have h1n : T₁ ≠ .null := fun h ↦ hnull (by simp [(PQTree.isNull_eq_true_iff T₁).mpr h])
    have h2n : T₂ ≠ .null := fun h ↦ hnull (by simp [(PQTree.isNull_eq_true_iff T₂).mpr h])
    rw [foldl_pqReduce_mem_eq]
    obtain ⟨hcan', hperm', hrep'⟩ := foldl_pqReduce_spec
      (T₂.constraints.map fun C x ↦ decide (x ∈ C)) h1
    refine ⟨hcan', hperm', fun l ↦ ?_⟩
    rw [hrep' l, PQTree.represents_iff_constraints h2 h2n l]
    have hp12 := hperm h1n h2n
    constructor
    · rintro ⟨hT1, hall⟩
      refine ⟨hT1, hT1.perm_leavesList.trans hp12, fun C hC ↦ ?_⟩
      exact hall _ (List.mem_map.mpr ⟨C, hC, rfl⟩)
    · rintro ⟨hT1, _, hall⟩
      refine ⟨hT1, fun p hp ↦ ?_⟩
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hp
      exact hall C hC

/-- Exact representation characterization of `pqIntersect`. -/
theorem pqIntersect_represents_iff {α : Type*} [DecidableEq α] {T₁ T₂ : PQTree α}
    (h1 : T₁.IsCanonical) (h2 : T₂.IsCanonical)
    (hperm : T₁ ≠ .null → T₂ ≠ .null → T₁.leavesList.Perm T₂.leavesList) (l : List α) :
    (pqIntersect T₁ T₂).Represents l ↔ T₁.Represents l ∧ T₂.Represents l :=
  (pqIntersect_spec h1 h2 hperm).2.2 l

/-- `pqIntersect` preserves canonicality. -/
theorem pqIntersect_isCanonical {α : Type*} [DecidableEq α] {T₁ T₂ : PQTree α}
    (h1 : T₁.IsCanonical) (h2 : T₂.IsCanonical)
    (hperm : T₁ ≠ .null → T₂ ≠ .null → T₁.leavesList.Perm T₂.leavesList) :
    (pqIntersect T₁ T₂).IsCanonical :=
  (pqIntersect_spec h1 h2 hperm).1

/-- Whenever `pqIntersect T₁ T₂ ≠ .null`, its leaves list permutes `T₁.leavesList`. -/
theorem pqIntersect_leavesList_perm {α : Type*} [DecidableEq α] {T₁ T₂ : PQTree α}
    (h1 : T₁.IsCanonical) (h2 : T₂.IsCanonical)
    (hperm : T₁ ≠ .null → T₂ ≠ .null → T₁.leavesList.Perm T₂.leavesList)
    (hne : pqIntersect T₁ T₂ ≠ .null) :
    (pqIntersect T₁ T₂).leavesList.Perm T₁.leavesList :=
  (pqIntersect_spec h1 h2 hperm).2.1 hne

/-- Node count of a canonical PQ-tree is at most `2 * T.leavesList.length + 1`. -/
theorem PQTree.nodeCount_le_of_isCanonical {α : Type*} {T : PQTree α} (hcan : T.IsCanonical) :
    T.nodeCount ≤ 2 * T.leavesList.length + 1 := by
  rw [PQTree.isCanonical_iff] at hcan
  rcases hcan.2 with rfl | rfl | hsub
  · simp
  · simp
  · have := PQTree.IsCanonicalSubtree.nodeCount_le hsub; omega

end Papers.arxiv_2502_16621

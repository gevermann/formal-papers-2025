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

public import Papers.arxiv_2502_16621.PQProj

import Mathlib.Tactic.Linarith

/-!
# Single-Pass Booth–Lueker Consecutivity Reduction (`pqReduce`)

This module formalizes single-pass functional Booth–Lueker consecutivity reduction (`pqReduce`) on
canonical PQ-trees and proves its exact soundness, completeness, canonicality preservation, leaf
preservation, and linear `TimeM ℕ` complexity (`O(|T|)`).
-/

public section

namespace Papers.arxiv_2502_16621

/-! ### Block Flattening Decompositions for `EndsWithS` and `ConsecIn` -/

/-- A list is mixed with respect to `p` if it contains both a `false` and a `true` element. -/
@[expose] def MixedIn {α : Type*} (p : α → Bool) (l : List α) : Prop :=
  (∃ x ∈ l, p x = false) ∧ (∃ x ∈ l, p x = true)

/-- Every nonempty list is exclusively `NoneIn`, `AllIn`, or `MixedIn`. -/
theorem noneIn_or_allIn_or_mixedIn {α : Type*} (p : α → Bool) {l : List α} :
    NoneIn p l ∨ AllIn p l ∨ MixedIn p l := by
  by_cases h0 : (l.filter p).length = 0
  · exact Or.inl ((filter_length_eq_zero_iff p l).mp h0)
  · by_cases ha : (l.filter p).length = l.length
    · exact Or.inr (Or.inl ((filter_length_eq_length_iff p l).mp ha))
    · have hle := List.length_filter_le p l
      exact Or.inr (Or.inr ⟨exists_false_of_filter_lt (by omega),
        exists_true_of_filter_pos (by omega)⟩)

/-- Flattening decomposition for `EndsWithS`: if `EndsWithS p ls.flatten` and every block in `ls`
is nonempty, then `ls` splits as `es ++ ms ++ fs` with `es` all-empty, `ms` at most one mixed
`EndsWithS` block, and `fs` all-full. -/
theorem endsWithS_flatten_decomp {α : Type*} (p : α → Bool) {ls : List (List α)}
    (hne : ∀ b ∈ ls, b ≠ []) (hend : EndsWithS p ls.flatten) :
    ∃ es ms fs : List (List α),
      ls = es ++ ms ++ fs ∧
      (∀ b ∈ es, NoneIn p b) ∧
      (ms = [] ∨ ∃ m, ms = [m] ∧ MixedIn p m ∧ EndsWithS p m) ∧
      (∀ b ∈ fs, AllIn p b) := by
  induction ls with
  | nil =>
    exact ⟨[], [], [], rfl, fun _ h ↦ absurd h List.not_mem_nil, Or.inl rfl,
      fun _ h ↦ absurd h List.not_mem_nil⟩
  | cons b rest ih =>
    simp only [List.flatten_cons] at hend
    have hinv := endsWithS_append_inv hend
    rcases noneIn_or_allIn_or_mixedIn p (l := b) with hnone | hall | hmix
    · obtain ⟨es, ms, fs, hrest, hE, hM, hF⟩ :=
        ih (fun x hx ↦ hne x (List.mem_cons_of_mem _ hx)) hinv.2.1
      refine ⟨b :: es, ms, fs, by simp [hrest], ?_, hM, hF⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hnone
      · exact hE x hx
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil b (hne b List.mem_cons_self)
      have hrest_all : AllIn p rest.flatten := hinv.2.2.1 ⟨x, hx, allIn_iff.mp hall x hx⟩
      refine ⟨[], [], b :: rest, rfl, fun _ h ↦ absurd h List.not_mem_nil, Or.inl rfl, ?_⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hall
      · rw [allIn_iff]; exact fun z hz ↦ allIn_iff.mp hrest_all z (List.mem_flatten.mpr ⟨y, hy, hz⟩)
    · have hrest_all : AllIn p rest.flatten := hinv.2.2.1 hmix.2
      refine ⟨[], [b], rest, rfl, fun _ h ↦ absurd h List.not_mem_nil,
        Or.inr ⟨b, rfl, hmix, hinv.1⟩, ?_⟩
      intro y hy
      rw [allIn_iff]
      exact fun z hz ↦ allIn_iff.mp hrest_all z (List.mem_flatten.mpr ⟨y, hy, hz⟩)

/-- Flattening decomposition for `ConsecIn`: if `ConsecIn p ls.flatten` and every block in `ls`
is nonempty, then either at most one block contains a `true` (and satisfies `ConsecIn`), or `ls`
splits as `es₁ ++ m₁ ++ fs ++ m₂ ++ es₂` with `es₁, es₂` empty, `fs` full, `m₁` at most one mixed
`EndsWithS` block, and `m₂` at most one mixed `EndsWithS ·.reverse` block. -/
theorem consecIn_flatten_decomp {α : Type*} (p : α → Bool) {ls : List (List α)}
    (hne : ∀ b ∈ ls, b ≠ []) (hcon : ConsecIn p ls.flatten) :
    (∃ es₁ m es₂, ls = es₁ ++ [m] ++ es₂ ∧
      (∀ b ∈ es₁, NoneIn p b) ∧ (∀ b ∈ es₂, NoneIn p b) ∧ ConsecIn p m) ∨
    (∃ es₁ m₁ fs m₂ es₂ : List (List α),
      ls = es₁ ++ m₁ ++ fs ++ m₂ ++ es₂ ∧
      (∀ b ∈ es₁, NoneIn p b) ∧ (∀ b ∈ es₂, NoneIn p b) ∧
      (∀ b ∈ fs, AllIn p b) ∧
      (m₁ = [] ∨ ∃ b, m₁ = [b] ∧ MixedIn p b ∧ EndsWithS p b) ∧
      (m₂ = [] ∨ ∃ b, m₂ = [b] ∧ MixedIn p b ∧ EndsWithS p b.reverse)) := by
  induction ls with
  | nil =>
    exact Or.inr ⟨[], [], [], [], [], rfl, fun _ h ↦ absurd h List.not_mem_nil,
      fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil,
      Or.inl rfl, Or.inl rfl⟩
  | cons b rest ih =>
    simp only [List.flatten_cons] at hcon
    rcases noneIn_or_allIn_or_mixedIn p (l := b) with hnone | hall | hmix
    · have hcon_rest : ConsecIn p rest.flatten := by
        simpa using consecIn_sublist_middle (l₁ := b) (l₂ := rest.flatten) (l₃ := [])
          (by simpa using hcon)
      rcases ih (fun x hx ↦ hne x (List.mem_cons_of_mem _ hx)) hcon_rest with
        ⟨es₁, m, es₂, hrest, hE1, hE2, hcm⟩ |
        ⟨es₁, m₁, fs, m₂, es₂, hrest, hE1, hE2, hF, hm₁, hm₂⟩
      · refine Or.inl ⟨b :: es₁, m, es₂, by simp [hrest], ?_, hE2, hcm⟩
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hnone
        · exact hE1 x hx
      · refine Or.inr ⟨b :: es₁, m₁, fs, m₂, es₂, by simp [hrest], ?_, hE2, hF, hm₁, hm₂⟩
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hnone
        · exact hE1 x hx
    · -- `b` is full (and nonempty, so has a `true`).
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil b (hne b List.mem_cons_self)
      have hb_true : ∃ x ∈ b, p x = true := ⟨x, hx, allIn_iff.mp hall x hx⟩
      by_cases hr0 : NoneIn p rest.flatten
      · refine Or.inl ⟨[], b, rest, rfl, fun _ h ↦ absurd h List.not_mem_nil, ?_,
          hall.endsWithS.consecIn⟩
        intro y hy
        rw [noneIn_iff]
        exact fun z hz ↦ noneIn_iff.mp hr0 z (List.mem_flatten.mpr ⟨y, hy, hz⟩)
      · have hr_true : ∃ z ∈ rest.flatten, p z = true := by
          by_contra hno; push Not at hno
          refine hr0 (noneIn_iff.mpr fun z hz ↦ ?_)
          cases hpz : p z
          · rfl
          · exact absurd hpz (hno z hz)
        have hboth := consecIn_append_both_true hcon hb_true hr_true
        have hrev_ne : ∀ r ∈ rest.reverse.map List.reverse, r ≠ [] := by
          intro r hr
          rw [List.mem_map] at hr
          obtain ⟨u, hu, rfl⟩ := hr
          have hu' : u ≠ [] := hne u (List.mem_cons_of_mem _ (List.mem_reverse.mp hu))
          intro hnil; exact hu' (List.reverse_eq_nil_iff.mp hnil)
        have hrev_end : EndsWithS p (rest.reverse.map List.reverse).flatten := by
          rw [flatten_map_reverse_eq_reverse_flatten]; exact hboth.2
        obtain ⟨esR, msR, fsR, hrev_eq, hER, hMR, hFR⟩ :=
          endsWithS_flatten_decomp p hrev_ne hrev_end
        have hrest_eq : rest = (fsR.reverse.map List.reverse) ++
            (msR.reverse.map List.reverse) ++ (esR.reverse.map List.reverse) := by
          have h1 := congrArg (fun u ↦ (u.map List.reverse).reverse) hrev_eq
          have hmap_rev : ∀ xs : List (List α),
              ((xs.reverse.map List.reverse).map List.reverse).reverse = xs := by
            intro xs
            rw [List.map_map,
              show List.reverse ∘ List.reverse = id from funext List.reverse_reverse,
              List.map_id, List.reverse_reverse]
          rw [hmap_rev] at h1
          simpa only [List.map_append, List.reverse_append, List.append_assoc,
            List.map_reverse] using h1
        refine Or.inr ⟨[], [], b :: (fsR.reverse.map List.reverse),
          msR.reverse.map List.reverse, esR.reverse.map List.reverse,
          by simp [hrest_eq, List.append_assoc],
          fun _ h ↦ absurd h List.not_mem_nil, ?_, ?_, Or.inl rfl, ?_⟩
        · intro u hu
          rw [List.mem_map] at hu
          obtain ⟨v, hv, rfl⟩ := hu
          exact noneIn_reverse.mpr (hER v (List.mem_reverse.mp hv))
        · intro u hu
          simp only [List.mem_cons] at hu
          rcases hu with rfl | hu
          · exact hall
          · rw [List.mem_map] at hu
            obtain ⟨v, hv, rfl⟩ := hu
            exact allIn_reverse.mpr (hFR v (List.mem_reverse.mp hv))
        · rcases hMR with rfl | ⟨m, rfl, hmixm, hendm⟩
          · exact Or.inl rfl
          · refine Or.inr ⟨m.reverse, by simp, ?_, by simpa using hendm⟩
            exact ⟨by obtain ⟨a, ha, hpa⟩ := hmixm.1; exact ⟨a, List.mem_reverse.mpr ha, hpa⟩,
              by obtain ⟨a, ha, hpa⟩ := hmixm.2; exact ⟨a, List.mem_reverse.mpr ha, hpa⟩⟩
    · -- `b` is mixed (so has a `true`).
      by_cases hr0 : NoneIn p rest.flatten
      · have hcb : ConsecIn p b := by
          simpa using consecIn_sublist_middle (l₁ := []) (l₂ := b) (l₃ := rest.flatten)
            (by simpa using hcon)
        refine Or.inl ⟨[], b, rest, rfl, fun _ h ↦ absurd h List.not_mem_nil, ?_, hcb⟩
        intro y hy
        rw [noneIn_iff]
        exact fun z hz ↦ noneIn_iff.mp hr0 z (List.mem_flatten.mpr ⟨y, hy, hz⟩)
      · have hr_true : ∃ z ∈ rest.flatten, p z = true := by
          by_contra hno; push Not at hno
          refine hr0 (noneIn_iff.mpr fun z hz ↦ ?_)
          cases hpz : p z
          · rfl
          · exact absurd hpz (hno z hz)
        have hboth := consecIn_append_both_true hcon hmix.2 hr_true
        have hrev_ne : ∀ r ∈ rest.reverse.map List.reverse, r ≠ [] := by
          intro r hr
          rw [List.mem_map] at hr
          obtain ⟨u, hu, rfl⟩ := hr
          have hu' : u ≠ [] := hne u (List.mem_cons_of_mem _ (List.mem_reverse.mp hu))
          intro hnil; exact hu' (List.reverse_eq_nil_iff.mp hnil)
        have hrev_end : EndsWithS p (rest.reverse.map List.reverse).flatten := by
          rw [flatten_map_reverse_eq_reverse_flatten]; exact hboth.2
        obtain ⟨esR, msR, fsR, hrev_eq, hER, hMR, hFR⟩ :=
          endsWithS_flatten_decomp p hrev_ne hrev_end
        have hrest_eq : rest = (fsR.reverse.map List.reverse) ++
            (msR.reverse.map List.reverse) ++ (esR.reverse.map List.reverse) := by
          have h1 := congrArg (fun u ↦ (u.map List.reverse).reverse) hrev_eq
          have hmap_rev : ∀ xs : List (List α),
              ((xs.reverse.map List.reverse).map List.reverse).reverse = xs := by
            intro xs
            rw [List.map_map,
              show List.reverse ∘ List.reverse = id from funext List.reverse_reverse,
              List.map_id, List.reverse_reverse]
          rw [hmap_rev] at h1
          simpa only [List.map_append, List.reverse_append, List.append_assoc,
            List.map_reverse] using h1
        refine Or.inr ⟨[], [b], fsR.reverse.map List.reverse,
          msR.reverse.map List.reverse, esR.reverse.map List.reverse,
          by simp [hrest_eq, List.append_assoc],
          fun _ h ↦ absurd h List.not_mem_nil, ?_, ?_, Or.inr ⟨b, rfl, hmix, hboth.1⟩, ?_⟩
        · intro u hu
          rw [List.mem_map] at hu
          obtain ⟨v, hv, rfl⟩ := hu
          exact noneIn_reverse.mpr (hER v (List.mem_reverse.mp hv))
        · intro u hu
          rw [List.mem_map] at hu
          obtain ⟨v, hv, rfl⟩ := hu
          exact allIn_reverse.mpr (hFR v (List.mem_reverse.mp hv))
        · rcases hMR with rfl | ⟨m, rfl, hmixm, hendm⟩
          · exact Or.inl rfl
          · refine Or.inr ⟨m.reverse, by simp, ?_, by simpa using hendm⟩
            exact ⟨by obtain ⟨a, ha, hpa⟩ := hmixm.1; exact ⟨a, List.mem_reverse.mpr ha, hpa⟩,
              by obtain ⟨a, ha, hpa⟩ := hmixm.2; exact ⟨a, List.mem_reverse.mpr ha, hpa⟩⟩

/-! ### Single-Pass Booth–Lueker Algorithm (`pqReduce`) -/

/-- Outcome of the single-pass Booth–Lueker reduction on a subtree. -/
inductive ReduceRes (α : Type*) : Type _ where
  /-- All leaves in this subtree fail `p`. -/
  | empty (t : PQTree α) : ReduceRes α
  /-- All leaves in this subtree satisfy `p`. -/
  | full (t : PQTree α) : ReduceRes α
  /-- Strictly partial subtree not containing all `p`-leaves of the whole tree: `cs` is an
  oriented list of canonical subtrees (`cs.length ≥ 2`) whose forward flattening represents
  exactly `EndsWithS p l`. -/
  | partial_ (cs : List (PQTree α)) : ReduceRes α
  /-- Subtree containing all `p`-leaves of the whole tree, already reduced. -/
  | done (t : PQTree α) : ReduceRes α
  /-- No valid ordering exists. -/
  | fail : ReduceRes α

/-- Partition a list of `ReduceRes` (with no `.done`/`.fail`) into empty trees, full trees,
and partial child lists. -/
def splitReduceRes {α : Type*} :
    List (ReduceRes α) → Option (List (PQTree α) × List (PQTree α) × List (List (PQTree α)))
  | [] => some ([], [], [])
  | r :: rs =>
    match splitReduceRes rs with
    | none => none
    | some (es, fs, ps) =>
      match r with
      | .empty t => some (t :: es, fs, ps)
      | .full t => some (es, t :: fs, ps)
      | .partial_ pcs => some (es, fs, pcs :: ps)
      | .done _ => none
      | .fail => none

/-- Match a Q-node child-result list against `empty* ++ [partial]? ++ full*`. -/
def matchPartialQ {α : Type*} (rs : List (ReduceRes α)) : Option (List (PQTree α)) :=
  goEmpty rs
where
  goFull : List (ReduceRes α) → Option (List (PQTree α))
    | [] => some []
    | .full t :: rest => (goFull rest).map (t :: ·)
    | _ => none
  goEmpty : List (ReduceRes α) → Option (List (PQTree α))
    | [] => some []
    | .empty t :: rest => (goEmpty rest).map (t :: ·)
    | .partial_ pcs :: rest => (goFull rest).map (pcs ++ ·)
    | .full t :: rest => (goFull rest).map (t :: ·)
    | _ => none

/-- Match a Q-node child-result list against
`empty* ++ [partial₁]? ++ full* ++ [partial₂]? ++ empty*`. -/
def matchFullQ {α : Type*} (rs : List (ReduceRes α)) : Option (List (PQTree α)) :=
  goLeadEmpty rs
where
  goTrailEmpty : List (ReduceRes α) → Option (List (PQTree α))
    | [] => some []
    | .empty t :: rest => (goTrailEmpty rest).map (t :: ·)
    | _ => none
  goMidFull : List (ReduceRes α) → Option (List (PQTree α))
    | [] => some []
    | .full t :: rest => (goMidFull rest).map (t :: ·)
    | .partial_ pcs :: rest => (goTrailEmpty rest).map (pcs.reverse ++ ·)
    | .empty t :: rest => (goTrailEmpty rest).map (t :: ·)
    | _ => none
  goLeadEmpty : List (ReduceRes α) → Option (List (PQTree α))
    | [] => some []
    | .empty t :: rest => (goLeadEmpty rest).map (t :: ·)
    | .partial_ pcs :: rest => (goMidFull rest).map (pcs ++ ·)
    | .full t :: rest => (goMidFull rest).map (t :: ·)
    | _ => none

/-- Count leaves of `T` satisfying `p` and total leaves of `T`. -/
def PQTree.countLeaves {α : Type*} (p : α → Bool) : PQTree α → ℕ × ℕ
  | .null => (0, 0)
  | .empty => (0, 0)
  | .leaf x => (if p x then 1 else 0, 1)
  | .pNode cs =>
    cs.foldl (fun acc c ↦ let r := PQTree.countLeaves p c; (acc.1 + r.1, acc.2 + r.2)) (0, 0)
  | .qNode cs =>
    cs.foldl (fun acc c ↦ let r := PQTree.countLeaves p c; (acc.1 + r.1, acc.2 + r.2)) (0, 0)
termination_by t => sizeOf t
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- `countLeaves p T` equals `((T.leavesList.filter p).length, T.leavesList.length)`. -/
theorem PQTree.countLeaves_eq {α : Type*} (p : α → Bool) (T : PQTree α) :
    T.countLeaves p = ((T.leavesList.filter p).length, T.leavesList.length) := by
  match T with
  | .null => rw [countLeaves]; simp
  | .empty => rw [countLeaves]; simp
  | .leaf x =>
    rw [countLeaves]
    cases hp : p x <;> simp [hp]
  | .pNode cs =>
    rw [countLeaves]
    have hfold : ∀ (ds : List (PQTree α)) (init : ℕ × ℕ),
        (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.pNode cs)) →
        ds.foldl (fun acc c ↦ let r := c.countLeaves p; (acc.1 + r.1, acc.2 + r.2)) init =
          (init.1 + ((ds.flatMap PQTree.leavesList).filter p).length,
           init.2 + (ds.flatMap PQTree.leavesList).length) := by
      intro ds init hsz
      induction ds generalizing init with
      | nil => simp
      | cons c rest ih =>
        have hc : sizeOf c < sizeOf (PQTree.pNode cs) := hsz c List.mem_cons_self
        rw [List.foldl_cons, ih _ (fun x hx ↦ hsz x (List.mem_cons_of_mem _ hx)),
          PQTree.countLeaves_eq p c]
        simp only [List.flatMap_cons, List.filter_append, List.length_append]
        ext <;> dsimp <;> omega
    simpa [leavesList_pNode] using hfold cs (0, 0) fun c hc ↦ by
      have := List.sizeOf_lt_of_mem hc; simp only [PQTree.pNode.sizeOf_spec]; omega
  | .qNode cs =>
    rw [countLeaves]
    have hfold : ∀ (ds : List (PQTree α)) (init : ℕ × ℕ),
        (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.qNode cs)) →
        ds.foldl (fun acc c ↦ let r := c.countLeaves p; (acc.1 + r.1, acc.2 + r.2)) init =
          (init.1 + ((ds.flatMap PQTree.leavesList).filter p).length,
           init.2 + (ds.flatMap PQTree.leavesList).length) := by
      intro ds init hsz
      induction ds generalizing init with
      | nil => simp
      | cons c rest ih =>
        have hc : sizeOf c < sizeOf (PQTree.qNode cs) := hsz c List.mem_cons_self
        rw [List.foldl_cons, ih _ (fun x hx ↦ hsz x (List.mem_cons_of_mem _ hx)),
          PQTree.countLeaves_eq p c]
        simp only [List.flatMap_cons, List.filter_append, List.length_append]
        ext <;> dsimp <;> omega
    simpa [leavesList_qNode] using hfold cs (0, 0) fun c hc ↦ by
      have := List.sizeOf_lt_of_mem hc; simp only [PQTree.qNode.sizeOf_spec]; omega
termination_by sizeOf T
decreasing_by
  all_goals
    simp only [PQTree.pNode.sizeOf_spec, PQTree.qNode.sizeOf_spec] at hc ⊢
    exact hc

/-- Check if a `ReduceRes` is `.done _`. -/
@[expose] def ReduceRes.isDone {α : Type*} : ReduceRes α → Bool
  | .done _ => true
  | _ => false

/-- Characterization of `ReduceRes.isDone`. -/
theorem ReduceRes.isDone_eq_true_iff {α : Type*} (r : ReduceRes α) :
    r.isDone = true ↔ ∃ t, r = .done t := by
  cases r <;> simp [ReduceRes.isDone]

/-- Extract the resulting subtree from `.done`/`.empty`/`.full` (else `.null`). -/
@[expose] def ReduceRes.extractTree {α : Type*} : ReduceRes α → PQTree α
  | .done t => t
  | .empty t => t
  | .full t => t
  | _ => .null

/-- Check if a `PQTree` is `.null`. -/
@[expose] def PQTree.isNull {α : Type*} : PQTree α → Bool
  | .null => true
  | _ => false

/-- Characterization of `PQTree.isNull`. -/
theorem PQTree.isNull_eq_true_iff {α : Type*} (T : PQTree α) :
    T.isNull = true ↔ T = .null := by
  cases T <;> simp [PQTree.isNull]

/-- P-node step of single-pass Booth–Lueker reduction. -/
@[expose] def pqReduceAuxPNode {α : Type*} (cs : List (PQTree α))
    (cntS cntAll totalS : ℕ) (rs : List (ReduceRes α)) : ReduceRes α :=
  if cntS == 0 then .empty (.pNode cs)
  else if cntS == cntAll then .full (.pNode cs)
  else if cntS < totalS then
    match splitReduceRes rs with
    | none => .fail
    | some (es, fs, ps) =>
      match ps with
      | [] => .partial_ (optMkP es ++ optMkP fs)
      | [pcs] => .partial_ (optMkP es ++ pcs ++ optMkP fs)
      | _ => .fail
  else
    if rs.any ReduceRes.isDone then
      let newCs := rs.map ReduceRes.extractTree
      if newCs.any PQTree.isNull then .fail
      else .done (mkP newCs)
    else
      match splitReduceRes rs with
      | none => .fail
      | some (es, fs, ps) =>
        match ps with
        | [] => .done (mkP (mkP fs :: es))
        | [pcs] => .done (mkP (mkQ (pcs ++ optMkP fs) :: es))
        | [p₁, p₂] => .done (mkP (mkQ (p₁ ++ optMkP fs ++ p₂.reverse) :: es))
        | _ => .fail

/-- Q-node step of single-pass Booth–Lueker reduction. -/
@[expose] def pqReduceAuxQNode {α : Type*} (cs : List (PQTree α))
    (cntS cntAll totalS : ℕ) (rs : List (ReduceRes α)) : ReduceRes α :=
  if cntS == 0 then .empty (.qNode cs)
  else if cntS == cntAll then .full (.qNode cs)
  else if cntS < totalS then
    match matchPartialQ rs with
    | some out => .partial_ out
    | none =>
      match matchPartialQ rs.reverse with
      | some out => .partial_ out
      | none => .fail
  else
    if rs.any ReduceRes.isDone then
      let newCs := rs.map ReduceRes.extractTree
      if newCs.any PQTree.isNull then .fail
      else .done (mkQ newCs)
    else
      match matchFullQ rs with
      | some out => .done (mkQ out)
      | none => .fail

/-- Expansion equation for `pqReduceAuxPNode`. -/
theorem pqReduceAuxPNode_eq {α : Type*} (cs : List (PQTree α))
    (cntS cntAll totalS : ℕ) (rs : List (ReduceRes α)) :
    pqReduceAuxPNode cs cntS cntAll totalS rs =
      if cntS == 0 then .empty (.pNode cs)
      else if cntS == cntAll then .full (.pNode cs)
      else if cntS < totalS then
        match splitReduceRes rs with
        | none => .fail
        | some (es, fs, ps) =>
          match ps with
          | [] => .partial_ (optMkP es ++ optMkP fs)
          | [pcs] => .partial_ (optMkP es ++ pcs ++ optMkP fs)
          | _ => .fail
      else
        if rs.any ReduceRes.isDone then
          let newCs := rs.map ReduceRes.extractTree
          if newCs.any PQTree.isNull then .fail
          else .done (mkP newCs)
        else
          match splitReduceRes rs with
          | none => .fail
          | some (es, fs, ps) =>
            match ps with
            | [] => .done (mkP (mkP fs :: es))
            | [pcs] => .done (mkP (mkQ (pcs ++ optMkP fs) :: es))
            | [p₁, p₂] => .done (mkP (mkQ (p₁ ++ optMkP fs ++ p₂.reverse) :: es))
            | _ => .fail := rfl

/-- Expansion equation for `pqReduceAuxQNode`. -/
theorem pqReduceAuxQNode_eq {α : Type*} (cs : List (PQTree α))
    (cntS cntAll totalS : ℕ) (rs : List (ReduceRes α)) :
    pqReduceAuxQNode cs cntS cntAll totalS rs =
      if cntS == 0 then .empty (.qNode cs)
      else if cntS == cntAll then .full (.qNode cs)
      else if cntS < totalS then
        match matchPartialQ rs with
        | some out => .partial_ out
        | none =>
          match matchPartialQ rs.reverse with
          | some out => .partial_ out
          | none => .fail
      else
        if rs.any ReduceRes.isDone then
          let newCs := rs.map ReduceRes.extractTree
          if newCs.any PQTree.isNull then .fail
          else .done (mkQ newCs)
        else
          match matchFullQ rs with
          | some out => .done (mkQ out)
          | none => .fail := rfl

/-- Single-pass Booth–Lueker recursion returning `(cntS, cntAll, res)`. -/
def pqReduceAux {α : Type*} (p : α → Bool) (totalS : ℕ) :
    PQTree α → ℕ × ℕ × ReduceRes α
  | .null => (0, 0, .fail)
  | .empty => (0, 0, .empty .empty)
  | .leaf x =>
    if p x then (1, 1, .full (.leaf x)) else (0, 1, .empty (.leaf x))
  | .pNode cs =>
    let childOut := cs.map (pqReduceAux p totalS)
    let cntS := (childOut.map Prod.fst).sum
    let cntAll := (childOut.map fun r ↦ r.2.1).sum
    let rs := childOut.map fun r ↦ r.2.2
    (cntS, cntAll, pqReduceAuxPNode cs cntS cntAll totalS rs)
  | .qNode cs =>
    let childOut := cs.map (pqReduceAux p totalS)
    let cntS := (childOut.map Prod.fst).sum
    let cntAll := (childOut.map fun r ↦ r.2.1).sum
    let rs := childOut.map fun r ↦ r.2.2
    (cntS, cntAll, pqReduceAuxQNode cs cntS cntAll totalS rs)
termination_by t => sizeOf t
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Single-pass Booth–Lueker consecutivity reduction of a canonical PQ-tree `T` by predicate
`p : α → Bool`. -/
def pqReduce {α : Type*} (p : α → Bool) (T : PQTree α) : PQTree α :=
  match T with
  | .null => .null
  | .empty => .empty
  | _ =>
    let totalS := (T.countLeaves p).1
    if totalS ≤ 1 then T
    else
      match (pqReduceAux p totalS T).2.2 with
      | .empty t => t
      | .full t => t
      | .done t => t
      | .partial_ cs => mkQ cs
      | .fail => .null

/-! ### Exact Correctness Specifications for Helper Functions -/

/-- Exact counts returned by `pqReduceAux`. -/
theorem pqReduceAux_counts {α : Type*} (p : α → Bool) (totalS : ℕ) (T : PQTree α) :
    (pqReduceAux p totalS T).1 = (T.leavesList.filter p).length ∧
    (pqReduceAux p totalS T).2.1 = T.leavesList.length := by
  match T with
  | .null => rw [pqReduceAux]; simp
  | .empty => rw [pqReduceAux]; simp
  | .leaf x =>
    rw [pqReduceAux]
    cases hp : p x <;> simp [hp]
  | .pNode cs =>
    rw [pqReduceAux]
    have h1 : ((cs.map (pqReduceAux p totalS)).map Prod.fst).sum =
        ((cs.flatMap PQTree.leavesList).filter p).length := by
      rw [List.map_map, List.filter_flatMap, List.length_flatMap]
      have hcongr : cs.map (Prod.fst ∘ pqReduceAux p totalS) =
          cs.map (fun c ↦ (c.leavesList.filter p).length) :=
        List.map_congr_left fun c hc ↦ (pqReduceAux_counts p totalS c).1
      rw [hcongr]
    have h2 : ((cs.map (pqReduceAux p totalS)).map fun r ↦ r.2.1).sum =
        (cs.flatMap PQTree.leavesList).length := by
      rw [List.map_map, List.length_flatMap]
      have hcongr : cs.map ((fun r ↦ r.2.1) ∘ pqReduceAux p totalS) =
          cs.map (fun c ↦ c.leavesList.length) :=
        List.map_congr_left fun c hc ↦ (pqReduceAux_counts p totalS c).2
      rw [hcongr]
    exact ⟨by simpa [PQTree.leavesList_pNode] using h1,
      by simpa [PQTree.leavesList_pNode] using h2⟩
  | .qNode cs =>
    rw [pqReduceAux]
    have h1 : ((cs.map (pqReduceAux p totalS)).map Prod.fst).sum =
        ((cs.flatMap PQTree.leavesList).filter p).length := by
      rw [List.map_map, List.filter_flatMap, List.length_flatMap]
      have hcongr : cs.map (Prod.fst ∘ pqReduceAux p totalS) =
          cs.map (fun c ↦ (c.leavesList.filter p).length) :=
        List.map_congr_left fun c hc ↦ (pqReduceAux_counts p totalS c).1
      rw [hcongr]
    have h2 : ((cs.map (pqReduceAux p totalS)).map fun r ↦ r.2.1).sum =
        (cs.flatMap PQTree.leavesList).length := by
      rw [List.map_map, List.length_flatMap]
      have hcongr : cs.map ((fun r ↦ r.2.1) ∘ pqReduceAux p totalS) =
          cs.map (fun c ↦ c.leavesList.length) :=
        List.map_congr_left fun c hc ↦ (pqReduceAux_counts p totalS c).2
      rw [hcongr]
    exact ⟨by simpa [PQTree.leavesList_qNode] using h1,
      by simpa [PQTree.leavesList_qNode] using h2⟩
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Predicate capturing the exact Booth–Lueker specification of `pqReduceAux p totalS T`. -/
@[expose] def ReduceSpec {α : Type*} (p : α → Bool) (totalS : ℕ) (T : PQTree α)
    (res : ReduceRes α) : Prop :=
  let cntS := (T.leavesList.filter p).length
  let cntAll := T.leavesList.length
  match res with
  | .empty t =>
    cntS = 0 ∧ t = T ∧ t.IsCanonicalSubtree ∧ NoneIn p T.leavesList
  | .full t =>
    cntS = cntAll ∧ 0 < cntS ∧ t = T ∧ t.IsCanonicalSubtree ∧ AllIn p T.leavesList
  | .partial_ cs =>
    0 < cntS ∧ cntS < cntAll ∧ cntS < totalS ∧
    2 ≤ cs.length ∧ (∀ c ∈ cs, c.IsCanonicalSubtree) ∧
    (cs.flatMap PQTree.leavesList).Perm T.leavesList ∧
    ∀ l, (∃ ls, List.Forall₂ PQTree.Represents cs ls ∧ l = ls.flatten) ↔
      T.Represents l ∧ EndsWithS p l
  | .done t =>
    cntS = totalS ∧ 0 < cntS ∧ cntS < cntAll ∧
    t.IsCanonicalSubtree ∧ t.leavesList.Perm T.leavesList ∧
    ∀ l, t.Represents l ↔ T.Represents l ∧ ConsecIn p l
  | .fail =>
    (cntS < totalS ∧ ∀ l, T.Represents l → ¬ EndsWithS p l) ∨
    (cntS = totalS ∧ ∀ l, T.Represents l → ¬ ConsecIn p l)

/-- Characterization of `ReduceSpec` on `.empty t`. -/
theorem reduceSpec_empty_iff {α : Type*} (p : α → Bool) (totalS : ℕ) (T t : PQTree α) :
    ReduceSpec p totalS T (.empty t) ↔
      (T.leavesList.filter p).length = 0 ∧ t = T ∧ t.IsCanonicalSubtree ∧
        NoneIn p T.leavesList := Iff.rfl

/-- Characterization of `ReduceSpec` on `.full t`. -/
theorem reduceSpec_full_iff {α : Type*} (p : α → Bool) (totalS : ℕ) (T t : PQTree α) :
    ReduceSpec p totalS T (.full t) ↔
      (T.leavesList.filter p).length = T.leavesList.length ∧
        0 < (T.leavesList.filter p).length ∧ t = T ∧ t.IsCanonicalSubtree ∧
        AllIn p T.leavesList := Iff.rfl

/-- Helper: `splitReduceRes rs = none` iff some element is `.done _` or `.fail`. -/
theorem splitReduceRes_eq_none_iff {α : Type*} (rs : List (ReduceRes α)) :
    splitReduceRes rs = none ↔ ∃ r ∈ rs, (∃ t, r = .done t) ∨ r = .fail := by
  induction rs with
  | nil => simp [splitReduceRes]
  | cons r rest ih =>
    simp only [splitReduceRes]
    cases h : splitReduceRes rest with
    | none =>
      simp only [true_iff]
      obtain ⟨r', hr', hbad⟩ := ih.mp h
      exact ⟨r', List.mem_cons_of_mem _ hr', hbad⟩
    | some v =>
      rcases v with ⟨es, fs, ps⟩
      cases r with
      | empty t =>
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro r' hr'
        simp only [List.mem_cons] at hr'
        rcases hr' with rfl | hr'
        · simp
        · intro hbad
          have := ih.mpr ⟨r', hr', hbad⟩
          rw [h] at this; exact Option.some_ne_none _ this
      | full t =>
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro r' hr'
        simp only [List.mem_cons] at hr'
        rcases hr' with rfl | hr'
        · simp
        · intro hbad
          have := ih.mpr ⟨r', hr', hbad⟩
          rw [h] at this; exact Option.some_ne_none _ this
      | partial_ pcs =>
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro r' hr'
        simp only [List.mem_cons] at hr'
        rcases hr' with rfl | hr'
        · simp
        · intro hbad
          have := ih.mpr ⟨r', hr', hbad⟩
          rw [h] at this; exact Option.some_ne_none _ this
      | done t =>
        simp only [true_iff]
        exact ⟨.done t, List.mem_cons_self, Or.inl ⟨t, rfl⟩⟩
      | fail =>
        simp only [true_iff]
        exact ⟨.fail, List.mem_cons_self, Or.inr rfl⟩

/-- Specification of `splitReduceRes`: partitions `cs` into empty, full, and partial sublists. -/
theorem splitReduceRes_spec {α : Type*} (p : α → Bool) (totalS : ℕ)
    {cs : List (PQTree α)} {rs : List (ReduceRes α)}
    (hspec : List.Forall₂ (ReduceSpec p totalS) cs rs)
    {es fs : List (PQTree α)} {ps : List (List (PQTree α))}
    (hsplit : splitReduceRes rs = some (es, fs, ps)) :
    ∃ (csP : List (PQTree α)),
      (es ++ fs ++ csP).Perm cs ∧
      (∀ c ∈ es, (c.leavesList.filter p).length = 0 ∧ c.IsCanonicalSubtree ∧
        NoneIn p c.leavesList) ∧
      (∀ c ∈ fs, (c.leavesList.filter p).length = c.leavesList.length ∧
        0 < (c.leavesList.filter p).length ∧ c.IsCanonicalSubtree ∧ AllIn p c.leavesList) ∧
      List.Forall₂ (fun c pcs ↦
        0 < (c.leavesList.filter p).length ∧
        (c.leavesList.filter p).length < c.leavesList.length ∧
        (c.leavesList.filter p).length < totalS ∧
        2 ≤ pcs.length ∧ (∀ t ∈ pcs, t.IsCanonicalSubtree) ∧
        (pcs.flatMap PQTree.leavesList).Perm c.leavesList ∧
        ∀ l, (∃ ls, List.Forall₂ PQTree.Represents pcs ls ∧ l = ls.flatten) ↔
          c.Represents l ∧ EndsWithS p l) csP ps := by
  induction hspec generalizing es fs ps with
  | nil =>
    simp only [splitReduceRes, Option.some.injEq, Prod.mk.injEq] at hsplit
    rcases hsplit with ⟨rfl, rfl, rfl⟩
    exact ⟨[], .nil, by simp, by simp, .nil⟩
  | @cons c r cs' rs' hcr hrest ih =>
    simp only [splitReduceRes] at hsplit
    cases hsub : splitReduceRes rs' with
    | none => rw [hsub] at hsplit; exact absurd hsplit (by simp)
    | some v =>
      rcases v with ⟨es', fs', ps'⟩
      rw [hsub] at hsplit
      obtain ⟨csP, hperm, hE, hF, hP⟩ := ih hsub
      cases r with
      | empty t =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hsplit
        rcases hsplit with ⟨rfl, rfl, rfl⟩
        rcases hcr with ⟨h0, rfl, hcan, hnone⟩
        refine ⟨csP, ?_, ?_, hF, hP⟩
        · simpa [List.append_assoc] using hperm.cons t
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨h0, hcan, hnone⟩
          · exact hE x hx
      | full t =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hsplit
        rcases hsplit with ⟨rfl, rfl, rfl⟩
        rcases hcr with ⟨ha, hpos, rfl, hcan, hall⟩
        refine ⟨csP, ?_, hE, ?_, hP⟩
        · have h1 : (es' ++ (t :: fs') ++ csP).Perm (t :: (es' ++ fs' ++ csP)) := by
            simp only [List.append_assoc]; exact List.perm_middle
          exact h1.trans (hperm.cons t)
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨ha, hpos, hcan, hall⟩
          · exact hF x hx
      | partial_ pcs =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hsplit
        rcases hsplit with ⟨rfl, rfl, rfl⟩
        rcases hcr with ⟨hpos, hlt, hltt, hlen, hcan, hpm, hrep⟩
        refine ⟨c :: csP, ?_, hE, hF, .cons ⟨hpos, hlt, hltt, hlen, hcan, hpm, hrep⟩ hP⟩
        have h1 : (es' ++ fs' ++ (c :: csP)).Perm (c :: (es' ++ fs' ++ csP)) := List.perm_middle
        exact h1.trans (hperm.cons c)
      | done _ => simp at hsplit
      | fail => simp at hsplit

/-- Specification of `matchPartialQ.goFull`. -/
private theorem matchPartialQ_goFull_iff {α : Type*} (rs : List (ReduceRes α))
    (out : List (PQTree α)) :
    matchPartialQ.goFull rs = some out ↔
      List.Forall₂ (fun r t ↦ r = .full t) rs out := by
  induction rs generalizing out with
  | nil =>
    simp only [matchPartialQ.goFull, Option.some.injEq]
    exact ⟨fun h ↦ h ▸ .nil, fun h ↦ by cases h; rfl⟩
  | cons r rest ih =>
    cases r with
    | full t =>
      simp only [matchPartialQ.goFull, Option.map_eq_some_iff]
      constructor
      · rintro ⟨out', h', rfl⟩; exact .cons rfl ((ih out').mp h')
      · intro h; cases h with | cons h1 h2 => cases h1; exact ⟨_, (ih _).mpr h2, rfl⟩
    | empty _ =>
      simp only [matchPartialQ.goFull, reduceCtorEq, false_iff]
      intro h; cases h with | cons h1 _ => cases h1
    | partial_ _ =>
      simp only [matchPartialQ.goFull, reduceCtorEq, false_iff]
      intro h; cases h with | cons h1 _ => cases h1
    | done _ =>
      simp only [matchPartialQ.goFull, reduceCtorEq, false_iff]
      intro h; cases h with | cons h1 _ => cases h1
    | fail =>
      simp only [matchPartialQ.goFull, reduceCtorEq, false_iff]
      intro h; cases h with | cons h1 _ => cases h1

/-- Forward specification of `matchPartialQ`. -/
theorem matchPartialQ_eq_some {α : Type*} {rs : List (ReduceRes α)}
    {out : List (PQTree α)} (h : matchPartialQ rs = some out) :
    ∃ es ms fs : List (ReduceRes α), ∃ esT fsT : List (PQTree α),
      rs = es ++ ms ++ fs ∧
      List.Forall₂ (fun r t ↦ r = .empty t) es esT ∧
      List.Forall₂ (fun r t ↦ r = .full t) fs fsT ∧
      ((ms = [] ∧ out = esT ++ fsT) ∨
       (∃ pcs, ms = [.partial_ pcs] ∧ out = esT ++ pcs ++ fsT)) := by
  unfold matchPartialQ at h
  induction rs generalizing out with
  | nil =>
    simp only [matchPartialQ.goEmpty, Option.some.injEq] at h
    subst h
    exact ⟨[], [], [], [], [], rfl, .nil, .nil, Or.inl ⟨rfl, rfl⟩⟩
  | cons r rest ih =>
    cases r with
    | empty t =>
      simp only [matchPartialQ.goEmpty, Option.map_eq_some_iff] at h
      obtain ⟨out', h', rfl⟩ := h
      obtain ⟨es, ms, fs, esT, fsT, hrest, hE, hF, hM⟩ := ih h'
      refine ⟨.empty t :: es, ms, fs, t :: esT, fsT, by simp [hrest], .cons rfl hE, hF, ?_⟩
      rcases hM with ⟨rfl, rfl⟩ | ⟨pcs, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨pcs, rfl, rfl⟩
    | full t =>
      simp only [matchPartialQ.goEmpty, Option.map_eq_some_iff] at h
      obtain ⟨fsT, hF, rfl⟩ := h
      exact ⟨[], [], .full t :: rest, [], t :: fsT, rfl, .nil,
        .cons rfl ((matchPartialQ_goFull_iff rest fsT).mp hF), Or.inl ⟨rfl, rfl⟩⟩
    | partial_ pcs =>
      simp only [matchPartialQ.goEmpty, Option.map_eq_some_iff] at h
      obtain ⟨fsT, hF, rfl⟩ := h
      exact ⟨[], [.partial_ pcs], rest, [], fsT, rfl, .nil,
        (matchPartialQ_goFull_iff rest fsT).mp hF, Or.inr ⟨pcs, rfl, rfl⟩⟩
    | done _ => simp [matchPartialQ.goEmpty] at h
    | fail => simp [matchPartialQ.goEmpty] at h

/-- Completeness of `matchPartialQ`: any `empty* ++ [partial]? ++ full*` decomposition makes
`matchPartialQ` succeed. -/
theorem matchPartialQ_ne_none_of_decomp {α : Type*}
    {es ms fs : List (ReduceRes α)} {esT fsT : List (PQTree α)}
    (hE : List.Forall₂ (fun r t ↦ r = .empty t) es esT)
    (hF : List.Forall₂ (fun r t ↦ r = .full t) fs fsT)
    (hM : ms = [] ∨ ∃ pcs, ms = [.partial_ pcs]) :
    ∃ out, matchPartialQ (es ++ ms ++ fs) = some out := by
  unfold matchPartialQ
  induction hE with
  | nil =>
    simp only [List.nil_append]
    rcases hM with rfl | ⟨pcs, rfl⟩
    · simp only [List.nil_append]
      cases hF with
      | nil => exact ⟨[], rfl⟩
      | @cons f t fs' fsT' hf hF' =>
        subst hf
        have hgo := (matchPartialQ_goFull_iff fs' fsT').mpr hF'
        exact ⟨t :: fsT', by simp [matchPartialQ.goEmpty, hgo]⟩
    · have hgo := (matchPartialQ_goFull_iff fs fsT).mpr hF
      exact ⟨pcs ++ fsT, by simp [matchPartialQ.goEmpty, hgo]⟩
  | @cons e t es' ts' he _ ih =>
    subst he
    obtain ⟨out, hout⟩ := ih
    have hcons : (.empty t :: es') ++ ms ++ fs = .empty t :: (es' ++ ms ++ fs) := by
      simp [List.cons_append]
    rw [hcons, matchPartialQ.goEmpty, hout]
    exact ⟨t :: out, rfl⟩

/-- Specification of `matchFullQ.goTrailEmpty`. -/
private theorem matchFullQ_goTrailEmpty_iff {α : Type*} (rs : List (ReduceRes α))
    (out : List (PQTree α)) :
    matchFullQ.goTrailEmpty rs = some out ↔
      List.Forall₂ (fun r t ↦ r = .empty t) rs out := by
  induction rs generalizing out with
  | nil =>
    simp only [matchFullQ.goTrailEmpty, Option.some.injEq]
    exact ⟨fun h ↦ h ▸ .nil, fun h ↦ by cases h; rfl⟩
  | cons r rest ih =>
    cases r with
    | empty t =>
      simp only [matchFullQ.goTrailEmpty, Option.map_eq_some_iff]
      constructor
      · rintro ⟨out', h', rfl⟩; exact .cons rfl ((ih out').mp h')
      · intro h; cases h with | cons h1 h2 => cases h1; exact ⟨_, (ih _).mpr h2, rfl⟩
    | full _ =>
      simp only [matchFullQ.goTrailEmpty, reduceCtorEq, false_iff]
      intro h; cases h with | cons h1 _ => cases h1
    | partial_ _ =>
      simp only [matchFullQ.goTrailEmpty, reduceCtorEq, false_iff]
      intro h; cases h with | cons h1 _ => cases h1
    | done _ =>
      simp only [matchFullQ.goTrailEmpty, reduceCtorEq, false_iff]
      intro h; cases h with | cons h1 _ => cases h1
    | fail =>
      simp only [matchFullQ.goTrailEmpty, reduceCtorEq, false_iff]
      intro h; cases h with | cons h1 _ => cases h1

/-- Forward specification of `matchFullQ.goMidFull`. -/
private theorem matchFullQ_goMidFull_eq_some {α : Type*} {rs : List (ReduceRes α)}
    {out : List (PQTree α)} (h : matchFullQ.goMidFull rs = some out) :
    ∃ fs m₂ es₂ : List (ReduceRes α), ∃ fsT es₂T : List (PQTree α),
      rs = fs ++ m₂ ++ es₂ ∧
      List.Forall₂ (fun r t ↦ r = .full t) fs fsT ∧
      List.Forall₂ (fun r t ↦ r = .empty t) es₂ es₂T ∧
      ((m₂ = [] ∧ out = fsT ++ es₂T) ∨
       (∃ p₂, m₂ = [.partial_ p₂] ∧ out = fsT ++ p₂.reverse ++ es₂T)) := by
  induction rs generalizing out with
  | nil =>
    simp only [matchFullQ.goMidFull, Option.some.injEq] at h
    subst h
    exact ⟨[], [], [], [], [], rfl, .nil, .nil, Or.inl ⟨rfl, rfl⟩⟩
  | cons r rest ih =>
    cases r with
    | full t =>
      simp only [matchFullQ.goMidFull, Option.map_eq_some_iff] at h
      obtain ⟨out', h', rfl⟩ := h
      obtain ⟨fs, m₂, es₂, fsT, es₂T, hrest, hF, hE, hM⟩ := ih h'
      refine ⟨.full t :: fs, m₂, es₂, t :: fsT, es₂T, by simp [hrest], .cons rfl hF, hE, ?_⟩
      rcases hM with ⟨rfl, rfl⟩ | ⟨p₂, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨p₂, rfl, rfl⟩
    | empty t =>
      simp only [matchFullQ.goMidFull, Option.map_eq_some_iff] at h
      obtain ⟨es₂T, hE, rfl⟩ := h
      exact ⟨[], [], .empty t :: rest, [], t :: es₂T, rfl, .nil,
        .cons rfl ((matchFullQ_goTrailEmpty_iff rest es₂T).mp hE), Or.inl ⟨rfl, rfl⟩⟩
    | partial_ p₂ =>
      simp only [matchFullQ.goMidFull, Option.map_eq_some_iff] at h
      obtain ⟨es₂T, hE, rfl⟩ := h
      exact ⟨[], [.partial_ p₂], rest, [], es₂T, rfl, .nil,
        (matchFullQ_goTrailEmpty_iff rest es₂T).mp hE, Or.inr ⟨p₂, rfl, rfl⟩⟩
    | done _ => simp [matchFullQ.goMidFull] at h
    | fail => simp [matchFullQ.goMidFull] at h

/-- Completeness of `matchFullQ.goMidFull`. -/
private theorem matchFullQ_goMidFull_ne_none {α : Type*}
    {fs m₂ es₂ : List (ReduceRes α)} {fsT es₂T : List (PQTree α)}
    (hF : List.Forall₂ (fun r t ↦ r = .full t) fs fsT)
    (hE : List.Forall₂ (fun r t ↦ r = .empty t) es₂ es₂T)
    (hM : m₂ = [] ∨ ∃ p₂, m₂ = [.partial_ p₂]) :
    ∃ out, matchFullQ.goMidFull (fs ++ m₂ ++ es₂) = some out := by
  induction hF with
  | nil =>
    simp only [List.nil_append]
    rcases hM with rfl | ⟨p₂, rfl⟩
    · simp only [List.nil_append]
      cases hE with
      | nil => exact ⟨[], rfl⟩
      | @cons e t es' ts' he hE' =>
        subst he
        have htr := (matchFullQ_goTrailEmpty_iff es' ts').mpr hE'
        exact ⟨t :: ts', by simp [matchFullQ.goMidFull, htr]⟩
    · have htr := (matchFullQ_goTrailEmpty_iff es₂ es₂T).mpr hE
      exact ⟨p₂.reverse ++ es₂T, by simp [matchFullQ.goMidFull, htr]⟩
  | @cons f t fs' fsT' hf _ ih =>
    subst hf
    obtain ⟨out, hout⟩ := ih
    have hcons : (.full t :: fs') ++ m₂ ++ es₂ = .full t :: (fs' ++ m₂ ++ es₂) := by
      simp [List.cons_append]
    rw [hcons, matchFullQ.goMidFull, hout]
    exact ⟨t :: out, rfl⟩

/-- Forward specification of `matchFullQ`. -/
theorem matchFullQ_eq_some {α : Type*} {rs : List (ReduceRes α)}
    {out : List (PQTree α)} (h : matchFullQ rs = some out) :
    ∃ es₁ m₁ fs m₂ es₂ : List (ReduceRes α), ∃ es₁T fsT es₂T : List (PQTree α),
      rs = es₁ ++ m₁ ++ fs ++ m₂ ++ es₂ ∧
      List.Forall₂ (fun r t ↦ r = .empty t) es₁ es₁T ∧
      List.Forall₂ (fun r t ↦ r = .full t) fs fsT ∧
      List.Forall₂ (fun r t ↦ r = .empty t) es₂ es₂T ∧
      ∃ p₁T p₂T : List (PQTree α),
        ((m₁ = [] ∧ p₁T = []) ∨ (m₁ = [.partial_ p₁T])) ∧
        ((m₂ = [] ∧ p₂T = []) ∨ (∃ p₂, m₂ = [.partial_ p₂] ∧ p₂T = p₂.reverse)) ∧
        out = es₁T ++ p₁T ++ fsT ++ p₂T ++ es₂T := by
  unfold matchFullQ at h
  induction rs generalizing out with
  | nil =>
    simp only [matchFullQ.goLeadEmpty, Option.some.injEq] at h
    subst h
    exact ⟨[], [], [], [], [], [], [], [], rfl, .nil, .nil, .nil, [], [],
      Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, rfl⟩
  | cons r rest ih =>
    cases r with
    | empty t =>
      simp only [matchFullQ.goLeadEmpty, Option.map_eq_some_iff] at h
      obtain ⟨out', h', rfl⟩ := h
      obtain ⟨es₁, m₁, fs, m₂, es₂, es₁T, fsT, es₂T, hrest, hE1, hF, hE2,
        p₁T, p₂T, hm₁, hm₂, rfl⟩ := ih h'
      exact ⟨.empty t :: es₁, m₁, fs, m₂, es₂, t :: es₁T, fsT, es₂T,
        by simp [hrest], .cons rfl hE1, hF, hE2, p₁T, p₂T, hm₁, hm₂, by simp⟩
    | partial_ p₁ =>
      simp only [matchFullQ.goLeadEmpty, Option.map_eq_some_iff] at h
      obtain ⟨out', h', rfl⟩ := h
      obtain ⟨fs, m₂, es₂, fsT, es₂T, hrest, hF, hE2, hM2⟩ := matchFullQ_goMidFull_eq_some h'
      rcases hM2 with ⟨rfl, rfl⟩ | ⟨p₂, rfl, rfl⟩
      · exact ⟨[], [.partial_ p₁], fs, [], es₂, [], fsT, es₂T,
          by simp [hrest], .nil, hF, hE2, p₁, [], Or.inr rfl, Or.inl ⟨rfl, rfl⟩,
          by simp⟩
      · exact ⟨[], [.partial_ p₁], fs, [.partial_ p₂], es₂, [], fsT, es₂T,
          by simp [hrest], .nil, hF, hE2, p₁, p₂.reverse, Or.inr rfl,
          Or.inr ⟨p₂, rfl, rfl⟩, by simp [List.append_assoc]⟩
    | full t =>
      simp only [matchFullQ.goLeadEmpty, Option.map_eq_some_iff] at h
      obtain ⟨out', h', rfl⟩ := h
      obtain ⟨fs, m₂, es₂, fsT, es₂T, hrest, hF, hE2, hM2⟩ := matchFullQ_goMidFull_eq_some h'
      rcases hM2 with ⟨rfl, rfl⟩ | ⟨p₂, rfl, rfl⟩
      · exact ⟨[], [], .full t :: fs, [], es₂, [], t :: fsT, es₂T,
          by simp [hrest], .nil, .cons rfl hF, hE2, [], [], Or.inl ⟨rfl, rfl⟩,
          Or.inl ⟨rfl, rfl⟩, by simp⟩
      · exact ⟨[], [], .full t :: fs, [.partial_ p₂], es₂, [], t :: fsT, es₂T,
          by simp [hrest], .nil, .cons rfl hF, hE2, [], p₂.reverse, Or.inl ⟨rfl, rfl⟩,
          Or.inr ⟨p₂, rfl, rfl⟩, by simp [List.append_assoc]⟩
    | done _ => simp [matchFullQ.goLeadEmpty] at h
    | fail => simp [matchFullQ.goLeadEmpty] at h

/-- Completeness of `matchFullQ`. -/
theorem matchFullQ_ne_none_of_decomp {α : Type*}
    {es₁ m₁ fs m₂ es₂ : List (ReduceRes α)} {es₁T fsT es₂T : List (PQTree α)}
    (hE1 : List.Forall₂ (fun r t ↦ r = .empty t) es₁ es₁T)
    (hF : List.Forall₂ (fun r t ↦ r = .full t) fs fsT)
    (hE2 : List.Forall₂ (fun r t ↦ r = .empty t) es₂ es₂T)
    (hm₁ : m₁ = [] ∨ ∃ p₁, m₁ = [.partial_ p₁])
    (hm₂ : m₂ = [] ∨ ∃ p₂, m₂ = [.partial_ p₂]) :
    ∃ out, matchFullQ (es₁ ++ m₁ ++ fs ++ m₂ ++ es₂) = some out := by
  unfold matchFullQ
  induction hE1 with
  | nil =>
    simp only [List.nil_append]
    rcases hm₁ with rfl | ⟨p₁, rfl⟩
    · simp only [List.nil_append]
      cases hF with
      | nil =>
        simp only [List.nil_append]
        rcases hm₂ with rfl | ⟨p₂, rfl⟩
        · simp only [List.nil_append]
          induction hE2 with
          | nil => exact ⟨[], rfl⟩
          | @cons e t es' ts' he _ ih =>
            subst he
            obtain ⟨out, hout⟩ := ih
            exact ⟨t :: out, by simp [matchFullQ.goLeadEmpty, hout]⟩
        · obtain ⟨out, hout⟩ := matchFullQ_goMidFull_ne_none .nil hE2 (Or.inl rfl)
          simp only [List.nil_append] at hout
          exact ⟨p₂ ++ out, by simp [matchFullQ.goLeadEmpty, hout]⟩
      | @cons f t fs' fsT' hf hF' =>
        subst hf
        obtain ⟨out, hout⟩ := matchFullQ_goMidFull_ne_none hF' hE2 hm₂
        have hcons : (.full t :: fs') ++ m₂ ++ es₂ = .full t :: (fs' ++ m₂ ++ es₂) := by
          simp [List.cons_append]
        rw [hcons, matchFullQ.goLeadEmpty, hout]
        exact ⟨t :: out, rfl⟩
    · obtain ⟨out, hout⟩ := matchFullQ_goMidFull_ne_none hF hE2 hm₂
      have hcons : [.partial_ p₁] ++ fs ++ m₂ ++ es₂ = .partial_ p₁ :: (fs ++ m₂ ++ es₂) := by
        simp [List.cons_append]
      rw [hcons, matchFullQ.goLeadEmpty, hout]
      exact ⟨p₁ ++ out, rfl⟩
  | @cons e t es' ts' he _ ih =>
    subst he
    obtain ⟨out, hout⟩ := ih
    have hcons : (.empty t :: es') ++ m₁ ++ fs ++ m₂ ++ es₂ =
        .empty t :: (es' ++ m₁ ++ fs ++ m₂ ++ es₂) := by simp [List.cons_append]
    rw [hcons, matchFullQ.goLeadEmpty, hout]
    exact ⟨t :: out, rfl⟩

/-! ### Helper Lemmas for `pqReduceAux_spec` -/

/-- Helper: `Forall₂` on a list of `.empty` / `.full` trees implies `NoneIn` / `AllIn` on their
flattened representations. -/
theorem noneIn_flatten_of_forall₂_rep {α : Type*} {p : α → Bool}
    {cs : List (PQTree α)} {ls : List (List α)}
    (hnone : ∀ c ∈ cs, NoneIn p c.leavesList) (hrep : List.Forall₂ PQTree.Represents cs ls) :
    NoneIn p ls.flatten := by
  induction hrep with
  | nil => rw [noneIn_iff]; exact fun _ h ↦ absurd h List.not_mem_nil
  | @cons c l cs' ls' hcl _ ih =>
    rw [List.flatten_cons, noneIn_append]
    exact ⟨(hnone c List.mem_cons_self).perm hcl.perm_leavesList,
      ih fun x hx ↦ hnone x (List.mem_cons_of_mem _ hx)⟩

/-- Helper: `AllIn` on flattened representations of full children. -/
theorem allIn_flatten_of_forall₂_rep {α : Type*} {p : α → Bool}
    {cs : List (PQTree α)} {ls : List (List α)}
    (hall : ∀ c ∈ cs, AllIn p c.leavesList) (hrep : List.Forall₂ PQTree.Represents cs ls) :
    AllIn p ls.flatten := by
  induction hrep with
  | nil => rw [allIn_iff]; exact fun _ h ↦ absurd h List.not_mem_nil
  | @cons c l cs' ls' hcl _ ih =>
    rw [List.flatten_cons, allIn_append]
    exact ⟨(hall c List.mem_cons_self).perm hcl.perm_leavesList,
      ih fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)⟩

/-- Helper: splitting a `Forall₂ R (a ++ b) l` into `l₁ ++ l₂` with `Forall₂ R a l₁` and
`Forall₂ R b l₂`. -/
theorem forall₂_append_left_inv {α β : Type*} {R : α → β → Prop}
    {a b : List α} {l : List β} (h : List.Forall₂ R (a ++ b) l) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ List.Forall₂ R a l₁ ∧ List.Forall₂ R b l₂ := by
  induction a generalizing l with
  | nil => exact ⟨[], l, rfl, .nil, h⟩
  | cons x a' ih =>
    cases h with
    | cons hxy hrest =>
      obtain ⟨l₁, l₂, rfl, h1, h2⟩ := ih hrest
      exact ⟨_ :: l₁, l₂, rfl, .cons hxy h1, h2⟩

/-- Helper: splitting a `Forall₂ R a (l₁ ++ l₂)` into `a₁ ++ a₂`. -/
theorem forall₂_append_right_inv {α β : Type*} {R : α → β → Prop}
    {a : List α} {l₁ l₂ : List β} (h : List.Forall₂ R a (l₁ ++ l₂)) :
    ∃ a₁ a₂, a = a₁ ++ a₂ ∧ List.Forall₂ R a₁ l₁ ∧ List.Forall₂ R a₂ l₂ := by
  induction l₁ generalizing a with
  | nil => exact ⟨[], a, rfl, .nil, h⟩
  | cons y l₁' ih =>
    cases h with
    | cons hxy hrest =>
      obtain ⟨a₁, a₂, rfl, h1, h2⟩ := ih hrest
      exact ⟨_ :: a₁, a₂, rfl, .cons hxy h1, h2⟩

/-- Helper: if `Forall₂ R a b` and `a.Perm a'`, there is `b'` with `b'.Perm b` and
`Forall₂ R a' b'`. -/
theorem exists_forall₂_of_perm_left {α β : Type*} {R : α → β → Prop}
    {a a' : List α} {b : List β} (hp : a'.Perm a) (h : List.Forall₂ R a b) :
    ∃ b', b'.Perm b ∧ List.Forall₂ R a' b' := by
  induction hp generalizing b with
  | nil => cases h; exact ⟨[], .nil, .nil⟩
  | cons x _ ih =>
    cases h with
    | cons hxy hrest =>
      obtain ⟨b', hbp, hr'⟩ := ih hrest
      exact ⟨_ :: b', hbp.cons _, .cons hxy hr'⟩
  | swap x y l =>
    cases h with
    | cons h1 hrest =>
      cases hrest with
      | cons h2 hrest2 =>
        exact ⟨_ :: _ :: _, List.Perm.swap _ _ _, .cons h2 (.cons h1 hrest2)⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨b₁, hp₁, hr₁⟩ := ih2 h
    obtain ⟨b₂, hp₂, hr₂⟩ := ih1 hr₁
    exact ⟨b₂, hp₂.trans hp₁, hr₂⟩

/-- Helper: if `Forall₂ (ReduceSpec p totalS) cs rs` and `rs` has a `.done` element at one child,
then all other children have `cntS = 0` (so they are `.empty`), and replacing that child by its
`.done` tree gives an exact reduction for `ConsecIn`. -/
theorem done_branch_spec {α : Type*} {p : α → Bool} {totalS : ℕ}
    {cs : List (PQTree α)} {rs : List (ReduceRes α)}
    (hcan : ∀ c ∈ cs, c.IsCanonicalSubtree)
    (hspec : List.Forall₂ (ReduceSpec p totalS) cs rs)
    (hsum : ((cs.flatMap PQTree.leavesList).filter p).length = totalS)
    (hdone_mem : ∃ r ∈ rs, ∃ t, r = .done t) :
    let newCs := rs.map ReduceRes.extractTree
    (∀ t ∈ newCs, t ≠ .null) ∧
    newCs.length = cs.length ∧
    (∀ t ∈ newCs, t.IsCanonicalSubtree) ∧
    (newCs.flatMap PQTree.leavesList).Perm (cs.flatMap PQTree.leavesList) ∧
    ∃ cs₁ c₀ t₀ cs₂,
      cs = cs₁ ++ [c₀] ++ cs₂ ∧
      newCs = cs₁ ++ [t₀] ++ cs₂ ∧
      (∀ c ∈ cs₁, NoneIn p c.leavesList) ∧
      (∀ c ∈ cs₂, NoneIn p c.leavesList) ∧
      (∀ l, t₀.Represents l ↔ c₀.Represents l ∧ ConsecIn p l) := by
  intro newCs
  obtain ⟨r₀, hr₀_mem, t₀, rfl⟩ := hdone_mem
  obtain ⟨rs₁, rs₂, hrs_eq⟩ := List.append_of_mem hr₀_mem
  rw [hrs_eq] at hspec
  obtain ⟨cs₁, cs_r, hcs_eq, hsp1, hsp_r⟩ := forall₂_append_right_inv hspec
  cases hsp_r with
  | @cons c₀ _ cs₂ _ hsp0 hsp2 =>
    rcases hsp0 with ⟨hcnt0, hpos0, _, hcan0, hperm0, hrep0⟩
    have hsum_split :
        ((cs₁.flatMap PQTree.leavesList).filter p).length +
        (c₀.leavesList.filter p).length +
        ((cs₂.flatMap PQTree.leavesList).filter p).length = totalS := by
      rw [hcs_eq] at hsum
      simpa [List.flatMap_append, List.flatMap_cons, List.filter_append, List.length_append,
        Nat.add_assoc] using hsum
    have hzero1 : ((cs₁.flatMap PQTree.leavesList).filter p).length = 0 := by omega
    have hzero2 : ((cs₂.flatMap PQTree.leavesList).filter p).length = 0 := by omega
    have hnone1 : ∀ c ∈ cs₁, NoneIn p c.leavesList := by
      intro c hc
      have h0 : NoneIn p (cs₁.flatMap PQTree.leavesList) :=
        (filter_length_eq_zero_iff p _).mp hzero1
      rw [noneIn_iff]
      exact fun x hx ↦ noneIn_iff.mp h0 x (List.mem_flatMap.mpr ⟨c, hc, hx⟩)
    have hnone2 : ∀ c ∈ cs₂, NoneIn p c.leavesList := by
      intro c hc
      have h0 : NoneIn p (cs₂.flatMap PQTree.leavesList) :=
        (filter_length_eq_zero_iff p _).mp hzero2
      rw [noneIn_iff]
      exact fun x hx ↦ noneIn_iff.mp h0 x (List.mem_flatMap.mpr ⟨c, hc, hx⟩)
    have hE_of_none : ∀ {as : List (PQTree α)} {bs : List (ReduceRes α)},
        (∀ c ∈ as, c.IsCanonicalSubtree) →
        List.Forall₂ (ReduceSpec p totalS) as bs →
        (∀ c ∈ as, NoneIn p c.leavesList) →
        bs = as.map ReduceRes.empty := by
      intro as bs hca hsp hn
      induction hsp with
      | nil => rfl
      | @cons c r as' bs' hcr _ ih =>
        have hnc : NoneIn p c.leavesList := hn c List.mem_cons_self
        have hc0 : (c.leavesList.filter p).length = 0 :=
          (filter_length_eq_zero_iff p _).mpr hnc
        have hcc : c.IsCanonicalSubtree := hca c List.mem_cons_self
        cases r with
        | empty t =>
          rcases hcr with ⟨_, rfl, _, _⟩
          simp only [List.map_cons, List.cons.injEq, true_and]
          exact ih (fun x hx ↦ hca x (List.mem_cons_of_mem _ hx))
            (fun x hx ↦ hn x (List.mem_cons_of_mem _ hx))
        | full _ => rcases hcr with ⟨_, hpos, _⟩; omega
        | partial_ _ => rcases hcr with ⟨hpos, _⟩; omega
        | done _ => rcases hcr with ⟨_, hpos, _⟩; omega
        | fail =>
          rcases hcr with ⟨_, hno⟩ | ⟨heq, _⟩
          · exact False.elim (hno c.leavesList
              (PQTree.represents_leavesList (Or.inr hcc.isNonNullSubtree)) hnc.endsWithS)
          · omega
    have hrs1 : rs₁ = cs₁.map ReduceRes.empty :=
      hE_of_none (fun x hx ↦ hcan x (by rw [hcs_eq]; simp [hx])) hsp1 hnone1
    have hrs2 : rs₂ = cs₂.map ReduceRes.empty :=
      hE_of_none (fun x hx ↦ hcan x (by rw [hcs_eq]; simp [hx])) hsp2 hnone2
    have hnewCs : newCs = cs₁ ++ [t₀] ++ cs₂ := by
      simp only [newCs, hrs_eq, hrs1, hrs2, List.map_append, List.map_cons, List.map_map,
        List.append_assoc, List.cons_append, List.nil_append]
      refine congrArg₂ (fun a b ↦ a ++ t₀ :: b)
        (List.map_id'' (fun _ ↦ rfl) cs₁) (List.map_id'' (fun _ ↦ rfl) cs₂)
    have hcan_new : ∀ t ∈ newCs, t.IsCanonicalSubtree := by
      intro t ht
      rw [hnewCs] at ht
      simp only [List.mem_append, List.mem_singleton] at ht
      rcases ht with (ht | rfl) | ht
      · exact hcan t (by rw [hcs_eq]; simp [ht])
      · exact hcan0
      · exact hcan t (by rw [hcs_eq]; simp [ht])
    refine ⟨?_, ?_, hcan_new, ?_, cs₁, c₀, t₀, cs₂, by simpa using hcs_eq,
      hnewCs, hnone1, hnone2, hrep0⟩
    · intro t ht hnull
      subst hnull
      exact PQTree.not_isCanonicalSubtree_null (hcan_new _ ht)
    · rw [hnewCs, hcs_eq]; simp
    · rw [hnewCs, hcs_eq]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_assoc]
      exact (List.Perm.refl _).append (hperm0.append (List.Perm.refl _))

/-- Helper: `ts.any PQTree.isNull = false` when no element of `ts` is `.null`. -/
theorem any_isNull_eq_false {α : Type*} {ts : List (PQTree α)}
    (h : ∀ t ∈ ts, t ≠ .null) :
    ts.any PQTree.isNull = false := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    have hne : t ≠ .null := h t List.mem_cons_self
    rw [List.any_cons]
    cases t with
    | null => exact absurd rfl hne
    | empty => exact ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    | leaf _ => exact ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    | pNode _ => exact ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    | qNode _ => exact ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)

/-- Helper: if `Forall₂ Represents cs' ls` where `cs'.Perm (es ++ fs ++ csP)`, and
`ls = lsE ++ lsM ++ lsF` with `lsE` all `NoneIn`, `lsF` all `AllIn`, `lsM` all `MixedIn`, then the
underlying sublists of `cs'` match `es`, `csP`, `fs` up to permutation. -/
theorem perm_partition_by_class {α : Type*} {p : α → Bool}
    {es fs csP csE' csM' csF' : List (PQTree α)} {lsE lsM lsF : List (List α)}
    (hperm : (csE' ++ csM' ++ csF').Perm (es ++ fs ++ csP))
    (hE : ∀ c ∈ es, NoneIn p c.leavesList ∧ c.IsCanonicalSubtree)
    (hF : ∀ c ∈ fs, AllIn p c.leavesList ∧ c.IsCanonicalSubtree)
    (hP : ∀ c ∈ csP, MixedIn p c.leavesList)
    (hrE : List.Forall₂ PQTree.Represents csE' lsE)
    (hrM : List.Forall₂ PQTree.Represents csM' lsM)
    (hrF : List.Forall₂ PQTree.Represents csF' lsF)
    (hlE : ∀ b ∈ lsE, NoneIn p b)
    (hlM : ∀ b ∈ lsM, MixedIn p b)
    (hlF : ∀ b ∈ lsF, AllIn p b) :
    csE'.Perm es ∧ csM'.Perm csP ∧ csF'.Perm fs := by
  -- Use a decidable leaf-class tag `0 = empty, 1 = full, 2 = mixed`.
  let tag : PQTree α → ℕ := fun c ↦
    if (c.leavesList.filter p).length == 0 then 0
    else if (c.leavesList.filter p).length == c.leavesList.length then 1
    else 2
  have htag_none : ∀ {c : PQTree α}, NoneIn p c.leavesList → tag c = 0 := by
    intro c hn
    have h0 : (c.leavesList.filter p).length = 0 := (filter_length_eq_zero_iff p _).mpr hn
    dsimp only [tag]; simp [h0]
  have htag_all : ∀ {c : PQTree α}, AllIn p c.leavesList → c.IsCanonicalSubtree → tag c = 1 := by
    intro c ha hc
    have hlen : 0 < c.leavesList.length :=
      PQTree.length_leavesList_pos_of_isNonNullSubtree c hc.isNonNullSubtree
    have h1 : (c.leavesList.filter p).length = c.leavesList.length :=
      (filter_length_eq_length_iff p _).mpr ha
    have hne : c.leavesList.length ≠ 0 := by omega
    dsimp only [tag]; simp [h1, hne]
  have htag_mix : ∀ {c : PQTree α}, MixedIn p c.leavesList → tag c = 2 := by
    intro c hm
    have hne0 : (c.leavesList.filter p).length ≠ 0 := by
      intro h0
      have hn := (filter_length_eq_zero_iff p _).mp h0
      obtain ⟨x, hx, hpx⟩ := hm.2
      have := noneIn_iff.mp hn x hx; rw [hpx] at this; exact Bool.false_ne_true this.symm
    have hnea : (c.leavesList.filter p).length ≠ c.leavesList.length := by
      intro ha
      have hall := (filter_length_eq_length_iff p _).mp ha
      obtain ⟨x, hx, hpx⟩ := hm.1
      have := allIn_iff.mp hall x hx; rw [hpx] at this; exact Bool.false_ne_true this
    dsimp only [tag]; simp [hne0, hnea]
  have hmem_of_forall₂ : ∀ {as : List (PQTree α)} {bs : List (List α)},
      List.Forall₂ PQTree.Represents as bs → ∀ c ∈ as, ∃ b ∈ bs, c.Represents b := by
    intro as bs hr
    induction hr with
    | nil => intro c hc; cases hc
    | cons h1 _ ih =>
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨_, List.mem_cons_self, h1⟩
      · obtain ⟨b, hb, hcb⟩ := ih c hc; exact ⟨b, List.mem_cons_of_mem _ hb, hcb⟩
  have hcE' : ∀ c ∈ csE', tag c = 0 := by
    intro c hc
    obtain ⟨b, hb, hcb⟩ := hmem_of_forall₂ hrE c hc
    exact htag_none ((hlE b hb).perm hcb.perm_leavesList.symm)
  have hcM' : ∀ c ∈ csM', tag c = 2 := by
    intro c hc
    obtain ⟨b, hb, hcb⟩ := hmem_of_forall₂ hrM c hc
    have hm := hlM b hb
    have hp := hcb.perm_leavesList
    exact htag_mix ⟨by obtain ⟨x, hx, hpx⟩ := hm.1; exact ⟨x, hp.subset hx, hpx⟩,
      by obtain ⟨x, hx, hpx⟩ := hm.2; exact ⟨x, hp.subset hx, hpx⟩⟩
  have hcF' : ∀ c ∈ csF', tag c = 1 := by
    intro c hc
    have hmem : c ∈ es ++ fs ++ csP := hperm.subset (by simp [hc])
    obtain ⟨b, hb, hcb⟩ := hmem_of_forall₂ hrF c hc
    have hall : AllIn p c.leavesList := (hlF b hb).perm hcb.perm_leavesList.symm
    have hcan_c : c.IsCanonicalSubtree := by
      simp only [List.mem_append] at hmem
      rcases hmem with (h1 | h2) | h3
      · exact (hE c h1).2
      · exact (hF c h2).2
      · obtain ⟨x, hx, hpx⟩ := (hP c h3).1
        have := allIn_iff.mp hall x hx
        rw [hpx] at this
        exact False.elim (Bool.false_ne_true this)
    exact htag_all hall hcan_c
  -- Filter the permutation by `tag c == k` for `k = 0, 2, 1`.
  have hflt_eq : ∀ (k : ℕ) (xs : List (PQTree α)),
      (∀ c ∈ xs, tag c = k) → xs.filter (fun c ↦ tag c == k) = xs := by
    intro k xs hxs
    rw [List.filter_eq_self]
    intro c hc; simp [hxs c hc]
  have hflt_nil : ∀ (k : ℕ) (xs : List (PQTree α)),
      (∀ c ∈ xs, tag c ≠ k) → xs.filter (fun c ↦ tag c == k) = [] := by
    intro k xs hxs
    rw [List.filter_eq_nil_iff]
    intro c hc; simp [hxs c hc]
  have h0 := hperm.filter (fun c ↦ tag c == 0)
  have h1 := hperm.filter (fun c ↦ tag c == 1)
  have h2 := hperm.filter (fun c ↦ tag c == 2)
  simp only [List.filter_append] at h0 h1 h2
  rw [hflt_eq 0 csE' hcE', hflt_nil 0 csM' (fun c hc ↦ by rw [hcM' c hc]; decide),
    hflt_nil 0 csF' (fun c hc ↦ by rw [hcF' c hc]; decide),
    hflt_eq 0 es (fun c hc ↦ htag_none (hE c hc).1),
    hflt_nil 0 fs (fun c hc ↦ by rw [htag_all (hF c hc).1 (hF c hc).2]; decide),
    hflt_nil 0 csP (fun c hc ↦ by rw [htag_mix (hP c hc)]; decide)] at h0
  rw [hflt_nil 2 csE' (fun c hc ↦ by rw [hcE' c hc]; decide),
    hflt_eq 2 csM' hcM',
    hflt_nil 2 csF' (fun c hc ↦ by rw [hcF' c hc]; decide),
    hflt_nil 2 es (fun c hc ↦ by rw [htag_none (hE c hc).1]; decide),
    hflt_nil 2 fs (fun c hc ↦ by rw [htag_all (hF c hc).1 (hF c hc).2]; decide),
    hflt_eq 2 csP (fun c hc ↦ htag_mix (hP c hc))] at h2
  rw [hflt_nil 1 csE' (fun c hc ↦ by rw [hcE' c hc]; decide),
    hflt_nil 1 csM' (fun c hc ↦ by rw [hcM' c hc]; decide),
    hflt_eq 1 csF' hcF',
    hflt_nil 1 es (fun c hc ↦ by rw [htag_none (hE c hc).1]; decide),
    hflt_eq 1 fs (fun c hc ↦ htag_all (hF c hc).1 (hF c hc).2),
    hflt_nil 1 csP (fun c hc ↦ by rw [htag_mix (hP c hc)]; decide)] at h1
  simp only [List.append_nil, List.nil_append] at h0 h1 h2
  exact ⟨h0, h2, h1⟩

/-- Helper: if `Forall₂ Represents pcs ls` and `pcs` comes from a `.partial_` child `c`, then
`pcs.reverse` represents `EndsWithS p l.reverse ∧ c.Represents l`. -/
theorem forall₂_reverse_partial_iff {α : Type*} {p : α → Bool} {c : PQTree α}
    {pcs : List (PQTree α)}
    (hrep : ∀ l, (∃ ls, List.Forall₂ PQTree.Represents pcs ls ∧ l = ls.flatten) ↔
      c.Represents l ∧ EndsWithS p l)
    (l : List α) :
    (∃ ls, List.Forall₂ PQTree.Represents pcs.reverse ls ∧ l = ls.flatten) ↔
      c.Represents l ∧ EndsWithS p l.reverse := by
  have hrev_iff : ∀ (as : List (PQTree α)) (k : List α),
      (∃ ls, List.Forall₂ PQTree.Represents as.reverse ls ∧ k = ls.flatten) ↔
        ∃ ls, List.Forall₂ PQTree.Represents as ls ∧ k.reverse = ls.flatten := by
    intro as k
    have hfor_rev : ∀ {xs : List (PQTree α)} {ys : List (List α)},
        List.Forall₂ PQTree.Represents xs ys →
        List.Forall₂ PQTree.Represents xs.reverse (ys.reverse.map List.reverse) := by
      intro xs ys hr
      induction hr with
      | nil => exact .nil
      | cons h1 _ ih =>
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
        exact forall₂_append_of ih (.cons h1.reverse .nil)
    constructor
    · rintro ⟨ls, hr, rfl⟩
      refine ⟨ls.reverse.map List.reverse, ?_, by rw [flatten_map_reverse_eq_reverse_flatten]⟩
      simpa using hfor_rev hr
    · rintro ⟨ls, hr, hk⟩
      refine ⟨ls.reverse.map List.reverse, hfor_rev hr, ?_⟩
      rw [flatten_map_reverse_eq_reverse_flatten, ← hk, List.reverse_reverse]
  rw [hrev_iff pcs l, hrep l.reverse, PQTree.represents_reverse_iff]

/-- Helper: `MixedIn p l` from `0 < (l.filter p).length < l.length`. -/
theorem mixedIn_of_counts {α : Type*} {p : α → Bool} {l : List α}
    (hpos : 0 < (l.filter p).length) (hlt : (l.filter p).length < l.length) : MixedIn p l :=
  ⟨exists_false_of_filter_lt hlt, exists_true_of_filter_pos hpos⟩

/-- Unfolding equation for `pqReduceAux` on `.leaf`. -/
theorem pqReduceAux_leaf {α : Type*} (p : α → Bool) (totalS : ℕ) (x : α) :
    pqReduceAux p totalS (.leaf x) =
      if p x then (1, 1, .full (.leaf x)) else (0, 1, .empty (.leaf x)) := by
  rw [pqReduceAux]

/-- Unfolding equation for `pqReduceAux` on `.pNode`. -/
theorem pqReduceAux_pNode {α : Type*} (p : α → Bool) (totalS : ℕ) (cs : List (PQTree α)) :
    (pqReduceAux p totalS (.pNode cs)).2.2 =
      let childOut := cs.map (pqReduceAux p totalS)
      pqReduceAuxPNode cs (childOut.map Prod.fst).sum
        (childOut.map fun r ↦ r.2.1).sum totalS (childOut.map fun r ↦ r.2.2) := by
  rw [pqReduceAux]

/-- Unfolding equation for `pqReduceAux` on `.qNode`. -/
theorem pqReduceAux_qNode {α : Type*} (p : α → Bool) (totalS : ℕ) (cs : List (PQTree α)) :
    (pqReduceAux p totalS (.qNode cs)).2.2 =
      let childOut := cs.map (pqReduceAux p totalS)
      pqReduceAuxQNode cs (childOut.map Prod.fst).sum
        (childOut.map fun r ↦ r.2.1).sum totalS (childOut.map fun r ↦ r.2.2) := by
  rw [pqReduceAux]

/-- Unfolding equation for `pqReduce`. -/
theorem pqReduce_eq {α : Type*} (p : α → Bool) (T : PQTree α) :
    pqReduce p T =
      match T with
      | .null => .null
      | .empty => .empty
      | _ =>
        let totalS := (T.countLeaves p).1
        if totalS ≤ 1 then T
        else
          match (pqReduceAux p totalS T).2.2 with
          | .empty t => t
          | .full t => t
          | .done t => t
          | .partial_ cs => mkQ cs
          | .fail => .null := by
  rfl

end Papers.arxiv_2502_16621

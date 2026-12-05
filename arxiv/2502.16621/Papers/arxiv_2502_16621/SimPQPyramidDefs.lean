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

public import Papers.arxiv_2502_16621.PQChains

import Mathlib.Tactic.Linarith

/-!
# Alternating-Path `SimPQ` Pyramid Definitions and Cell Helpers

This module defines the alternating-path Simultaneous PQ-Ordering structure matching the output of
`seqPQToSimPQ` (`PQToSimPQ.lean`) and the core data structures and cell-level `TimeM ℕ` primitives
for the Bläsius–Rutter normalization pyramid:

* `SimPQInstance.IsAlternatingPath` and `seqPQToSimPQVal_isAlternatingPath`.
* `PQTree.map` preservation of canonicality and `Represents` under injective maps, plus
  `projMapFinM` (linear-time projection and reindexing onto `Fin k`).
* Generic `TimeM ℕ` iteration combinators `scanRangeM`, `scanRangeOptM`, and `foldOptMTime`.
* `PyramidNode`, `Pyramid`, `Pyramid.cell`, `scanHittingChildM`, `findHittingChildM`,
  `collectSharedM`, `buildPNodeChildM`, `buildNodesForMidM`, and `buildCellM`.
-/

public section

namespace Papers.arxiv_2502_16621

/-! ### Alternating-Path Simultaneous PQ-Ordering Instances -/

/-- A `SimPQInstance` is an alternating path if it is either empty (`0` nodes, `0` arcs) or has
`2 * k - 1` nodes (`k ≥ 1` sinks `0, ..., k - 1` and `k - 1` sources `k, ..., 2k - 2`) with
`2 * (k - 1)` arcs where arc `2 * j` runs from `k + j` to `j` and arc `2 * j + 1` runs from
`k + j` to `j + 1`. -/
def SimPQInstance.IsAlternatingPath (S : SimPQInstance) : Prop :=
  (S.numNodes = 0 ∧ S.arcs = []) ∨
  ∃ k : ℕ, 0 < k ∧ S.numNodes = 2 * k - 1 ∧ S.arcs.length = 2 * (k - 1) ∧
    ∀ (j : ℕ), j + 1 < k →
      ∀ (h1 : 2 * j < S.arcs.length) (h2 : 2 * j + 1 < S.arcs.length),
        (S.arcs[2 * j]'h1).src.1 = k + j ∧
        (S.arcs[2 * j]'h1).tgt.1 = j ∧
        (S.arcs[2 * j + 1]'h2).src.1 = k + j ∧
        (S.arcs[2 * j + 1]'h2).tgt.1 = j + 1

/-- Characterization of `SimPQInstance.IsAlternatingPath`. -/
theorem SimPQInstance.isAlternatingPath_iff (S : SimPQInstance) :
    S.IsAlternatingPath ↔
      (S.numNodes = 0 ∧ S.arcs = []) ∨
      ∃ k : ℕ, 0 < k ∧ S.numNodes = 2 * k - 1 ∧ S.arcs.length = 2 * (k - 1) ∧
        ∀ (j : ℕ), j + 1 < k →
          ∀ (h1 : 2 * j < S.arcs.length) (h2 : 2 * j + 1 < S.arcs.length),
            (S.arcs[2 * j]'h1).src.1 = k + j ∧
            (S.arcs[2 * j]'h1).tgt.1 = j ∧
            (S.arcs[2 * j + 1]'h2).src.1 = k + j ∧
            (S.arcs[2 * j + 1]'h2).tgt.1 = j + 1 := Iff.rfl

/-- Helper: length of a 2-element `flatMap` over a list. -/
private theorem flatMap_pair_length {α β : Type*} (l : List α) (f g : α → β) :
    (l.flatMap fun x ↦ [f x, g x]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

/-- Helper: element at `2 * j` of a 2-element `flatMap`. -/
private theorem flatMap_pair_getElem_even {α β : Type*} (l : List α) (f g : α → β)
    (j : ℕ) (hj : j < l.length) :
    (l.flatMap fun x ↦ [f x, g x])[2 * j]'(by rw [flatMap_pair_length]; omega) = f (l[j]'hj) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a rest ih =>
    cases j with
    | zero => simp
    | succ j' =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at hj ⊢
      have h' := ih j' (Nat.lt_of_succ_lt_succ hj)
      simpa [show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega] using h'

/-- Helper: element at `2 * j + 1` of a 2-element `flatMap`. -/
private theorem flatMap_pair_getElem_odd {α β : Type*} (l : List α) (f g : α → β)
    (j : ℕ) (hj : j < l.length) :
    (l.flatMap fun x ↦ [f x, g x])[2 * j + 1]'(by rw [flatMap_pair_length]; omega) =
      g (l[j]'hj) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a rest ih =>
    cases j with
    | zero => simp
    | succ j' =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at hj ⊢
      have h' := ih j' (Nat.lt_of_succ_lt_succ hj)
      simpa [show 2 * (j' + 1) + 1 = (2 * j' + 1 + 1) + 1 by omega] using h'

/-- The `SimPQInstance` produced by `seqPQToSimPQVal I` is always an alternating path. -/
theorem seqPQToSimPQVal_isAlternatingPath (I : SeqPQFin) :
    (seqPQToSimPQVal I).IsAlternatingPath := by
  rw [SimPQInstance.isAlternatingPath_iff]
  change (simPQNumNodes I = 0 ∧ simPQArcs I = []) ∨
    ∃ k : ℕ, 0 < k ∧ simPQNumNodes I = 2 * k - 1 ∧
      (simPQArcs I).length = 2 * (k - 1) ∧
      ∀ (j : ℕ), j + 1 < k →
        ∀ (h1 : 2 * j < (simPQArcs I).length) (h2 : 2 * j + 1 < (simPQArcs I).length),
          ((simPQArcs I)[2 * j]'h1).src.1 = k + j ∧
          ((simPQArcs I)[2 * j]'h1).tgt.1 = j ∧
          ((simPQArcs I)[2 * j + 1]'h2).src.1 = k + j ∧
          ((simPQArcs I)[2 * j + 1]'h2).tgt.1 = j + 1
  by_cases h0 : I.numTrees = 0
  · left
    exact ⟨by rw [simPQNumNodes_eq]; simp [h0], by rw [simPQArcs_eq]; simp [h0]⟩
  · right
    refine ⟨I.numTrees, by omega, by rw [simPQNumNodes_eq]; simp [h0], ?_, ?_⟩
    · rw [simPQArcs_eq]
      simp only [h0, ↓reduceDIte, flatMap_pair_length, List.length_finRange]
    · intro j hj h1 h2
      have hj' : j < (List.finRange (I.numTrees - 1)).length := by
        rw [List.length_finRange]; omega
      have hfin : (List.finRange (I.numTrees - 1))[j]'hj' = ⟨j, by omega⟩ := by simp
      have hL := flatMap_pair_getElem_even (List.finRange (I.numTrees - 1))
        (simPQArcLeft I h0) (simPQArcRight I h0) j hj'
      have hR := flatMap_pair_getElem_odd (List.finRange (I.numTrees - 1))
        (simPQArcLeft I h0) (simPQArcRight I h0) j hj'
      have harcs_eq : simPQArcs I = (List.finRange (I.numTrees - 1)).flatMap
          fun j ↦ [simPQArcLeft I h0 j, simPQArcRight I h0 j] := by
        rw [simPQArcs_eq]; simp only [h0, ↓reduceDIte]
      have hgetL : ((simPQArcs I)[2 * j]'h1) = simPQArcLeft I h0 ⟨j, by omega⟩ := by
        simpa only [harcs_eq, hfin] using hL
      have hgetR : ((simPQArcs I)[2 * j + 1]'h2) = simPQArcRight I h0 ⟨j, by omega⟩ := by
        simpa only [harcs_eq, hfin] using hR
      obtain ⟨hLs, hLt⟩ := simPQArcLeft_src_tgt I h0 ⟨j, by omega⟩
      obtain ⟨hRs, hRt⟩ := simPQArcRight_src_tgt I h0 ⟨j, by omega⟩
      exact ⟨(congrArg (fun a ↦ a.src.val) hgetL).trans hLs,
        (congrArg (fun a ↦ a.tgt.val) hgetL).trans hLt,
        (congrArg (fun a ↦ a.src.val) hgetR).trans hRs,
        (congrArg (fun a ↦ a.tgt.val) hgetR).trans hRt⟩

/-! ### `PQTree.map`, `PQTree.canonicalize`, and `projMapFinM` -/

/-- `PQTree.map` preserves `IsCanonicalSubtree`. -/
theorem PQTree.map_isCanonicalSubtree {α β : Type*} (f : α → β) {T : PQTree α}
    (h : T.IsCanonicalSubtree) : (T.map f).IsCanonicalSubtree := by
  match T with
  | .null => exact absurd h not_isCanonicalSubtree_null
  | .empty => exact absurd h not_isCanonicalSubtree_empty
  | .leaf x => rw [map_leaf]; exact isCanonicalSubtree_leaf (f x)
  | .pNode cs =>
    rw [isCanonicalSubtree_pNode] at h
    rw [map_pNode, isCanonicalSubtree_pNode, List.length_map]
    refine ⟨h.1, fun c hc ↦ ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact map_isCanonicalSubtree f (h.2 d hd)
  | .qNode cs =>
    rw [isCanonicalSubtree_qNode] at h
    rw [map_qNode, isCanonicalSubtree_qNode, List.length_map]
    refine ⟨h.1, fun c hc ↦ ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact map_isCanonicalSubtree f (h.2 d hd)
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hd
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- `PQTree.map` preserves non-nullness. -/
theorem PQTree.map_ne_null {α β : Type*} (f : α → β) {T : PQTree α} (hne : T ≠ .null) :
    T.map f ≠ .null := by
  cases T with
  | null => exact absurd rfl hne
  | empty => rw [PQTree.map_empty]; simp
  | leaf _ => rw [PQTree.map_leaf]; simp
  | pNode _ => rw [PQTree.map_pNode]; simp
  | qNode _ => rw [PQTree.map_qNode]; simp

/-- `PQTree.map` preserves `IsCanonical` when `f` is injective on `T.leavesList`. -/
theorem PQTree.map_isCanonical {α β : Type*} {f : α → β} {T : PQTree α} (hcan : T.IsCanonical)
    (hinj : ∀ x ∈ T.leavesList, ∀ y ∈ T.leavesList, f x = f y → x = y) :
    (T.map f).IsCanonical := by
  rw [PQTree.isCanonical_iff] at hcan ⊢
  refine ⟨?_, ?_⟩
  · rw [PQTree.leavesList_map]
    exact List.Nodup.map_on (fun x hx y hy hxy ↦ hinj x hx y hy hxy) hcan.1
  · rcases hcan.2 with rfl | rfl | hs
    · exact Or.inl (PQTree.map_null f)
    · exact Or.inr (Or.inl (PQTree.map_empty f))
    · exact Or.inr (Or.inr (map_isCanonicalSubtree f hs))

/-- Characterization of `(T.map f).Represents` when `f` has a left inverse `g` on `T.leavesList`
(which exists whenever `f` is injective on `T.leavesList`). -/
theorem PQTree.map_represents_iff_of_leftInv {α β : Type*} {f : α → β} {g : β → α} {T : PQTree α}
    (hinv : ∀ x ∈ T.leavesList, g (f x) = x) (l : List β) :
    (T.map f).Represents l ↔ ∃ l₀, T.Represents l₀ ∧ l = l₀.map f := by
  constructor
  · intro h
    have h1 := PQTree.Represents.map g h
    rw [PQTree.map_map] at h1
    have hid : T.map (g ∘ f) = T := PQTree.map_id_of_eq _ T fun x hx ↦ hinv x hx
    rw [hid] at h1
    refine ⟨l.map g, h1, ?_⟩
    rw [List.map_map]
    have hmem : ∀ y ∈ l, f (g y) = y := fun y hy ↦ by
      have hm := h.perm_leavesList.subset hy
      rw [PQTree.leavesList_map, List.mem_map] at hm
      obtain ⟨x, hx, rfl⟩ := hm
      rw [hinv x hx]
    symm
    exact (List.map_congr_left (g := id) fun y hy ↦ hmem y hy).trans (List.map_id l)
  · rintro ⟨l₀, hl₀, rfl⟩
    exact PQTree.Represents.map f hl₀

/-- Characterization of `(T.map f).Represents` for globally injective `f` on a well-formed tree. -/
theorem PQTree.map_represents_iff_of_inj {α β : Type*} {f : α → β} (hinj : Function.Injective f)
    {T : PQTree α} (hwf : T.WellFormed) (l : List β) :
    (T.map f).Represents l ↔ ∃ l₀, T.Represents l₀ ∧ l = l₀.map f := by
  classical
  rw [PQTree.wellFormed_iff] at hwf
  rcases hwf.2 with rfl | rfl | hsub
  · constructor
    · intro h; rw [PQTree.map_null] at h; exact absurd h (PQTree.not_represents_null l)
    · rintro ⟨l₀, hl₀, _⟩; exact absurd hl₀ (PQTree.not_represents_null l₀)
  · constructor
    · intro h; rw [PQTree.map_empty] at h; cases h; exact ⟨[], .empty, rfl⟩
    · rintro ⟨l₀, hl₀, rfl⟩; cases hl₀; rw [PQTree.map_empty, List.map_nil]; exact .empty
  · obtain ⟨a₀, _⟩ := List.exists_mem_of_length_pos
      (PQTree.length_leavesList_pos_of_isNonNullSubtree T hsub)
    let g : β → α := fun b ↦ if h : ∃ a, f a = b then h.choose else a₀
    refine PQTree.map_represents_iff_of_leftInv (g := g) (fun x _ ↦ ?_) l
    have hex : ∃ a, f a = f x := ⟨x, rfl⟩
    dsimp only [g]
    simp only [hex, ↓reduceDIte]
    exact hinj hex.choose_spec

/-- `canonicalize` preserves non-nullness on well-formed trees. -/
theorem PQTree.canonicalize_ne_null {α : Type*} {T : PQTree α} (hwf : T.WellFormed)
    (hne : T ≠ .null) : T.canonicalize ≠ .null := by
  intro h0
  have hrep : T.Represents T.leavesList := by
    rw [PQTree.wellFormed_iff] at hwf
    rcases hwf.2 with rfl | hnn
    · exact absurd rfl hne
    · exact PQTree.represents_leavesList hnn
  have h2 := (PQTree.canonicalize_represents_iff hwf T.leavesList).mpr hrep
  rw [h0] at h2
  exact PQTree.not_represents_null _ h2

/-- `proj` preserves non-nullness on well-formed trees. -/
theorem PQTree.proj_ne_null {α : Type*} (p : α → Bool) {T : PQTree α} (hwf : T.WellFormed)
    (hne : T ≠ .null) : T.proj p ≠ .null := by
  intro h0
  rw [PQTree.wellFormed_iff] at hwf
  rcases hwf.2 with rfl | hnn
  · exact absurd rfl hne
  · have hrep := (PQTree.proj_represents_iff p hnn (T.leavesList.filter p)).mpr
      ⟨T.leavesList, PQTree.represents_leavesList hnn, rfl⟩
    rw [h0] at hrep
    exact PQTree.not_represents_null _ hrep

/-! ### Generic `TimeM ℕ` Iteration Combinators -/

/-- Iterate `step` over indices `i, i + 1, ..., i + n - 1`, charging `1` tick per step plus
the step's own time cost. -/
def scanRangeM {α : Type} (step : ℕ → α → Cslib.Algorithms.Lean.TimeM ℕ α) :
    ℕ → ℕ → α → Cslib.Algorithms.Lean.TimeM ℕ α
  | _, 0, acc => pure acc
  | i, n + 1, acc => do
    let _ ← stepTick
    let acc₁ ← step i acc
    scanRangeM step (i + 1) n acc₁

/-- Early-exit range iteration over `i, i + 1, ..., i + n - 1` returning `Option α`. -/
def scanRangeOptM {α : Type} (step : ℕ → α → Cslib.Algorithms.Lean.TimeM ℕ (Option α)) :
    ℕ → ℕ → α → Cslib.Algorithms.Lean.TimeM ℕ (Option α)
  | _, 0, acc => pure (some acc)
  | i, n + 1, acc => do
    let _ ← stepTick
    let res ← step i acc
    match res with
    | Option.none => pure Option.none
    | some acc₁ => scanRangeOptM step (i + 1) n acc₁

/-- Early-exit list fold in `Cslib.Algorithms.Lean.TimeM ℕ`, charging `1` tick per element. -/
def foldOptMTime {α β : Type} (f : α → β → Cslib.Algorithms.Lean.TimeM ℕ (Option β)) :
    List α → β → Cslib.Algorithms.Lean.TimeM ℕ (Option β)
  | [], acc => pure (some acc)
  | a :: rest, acc => do
    let _ ← stepTick
    let res ← f a acc
    match res with
    | Option.none => pure Option.none
    | some acc₁ => foldOptMTime f rest acc₁

/-- Unfolding equation for `scanRangeOptM` at `n = 0`. -/
theorem scanRangeOptM_zero {α : Type} (step : ℕ → α → Cslib.Algorithms.Lean.TimeM ℕ (Option α))
    (i : ℕ) (acc : α) : scanRangeOptM step i 0 acc = pure (some acc) := by rfl

/-- Unfolding equation for `scanRangeOptM` at `n + 1`. -/
theorem scanRangeOptM_succ {α : Type} (step : ℕ → α → Cslib.Algorithms.Lean.TimeM ℕ (Option α))
    (i n : ℕ) (acc : α) :
    scanRangeOptM step i (n + 1) acc =
      (do
        let _ ← stepTick
        let res ← step i acc
        match res with
        | Option.none => pure Option.none
        | some acc₁ => scanRangeOptM step (i + 1) n acc₁) := by rfl

/-- Unfolding equation for `foldOptMTime` on `[]`. -/
theorem foldOptMTime_nil {α β : Type} (f : α → β → Cslib.Algorithms.Lean.TimeM ℕ (Option β))
    (acc : β) : foldOptMTime f [] acc = pure (some acc) := by rfl

/-- Unfolding equation for `foldOptMTime` on `a :: rest`. -/
theorem foldOptMTime_cons {α β : Type} (f : α → β → Cslib.Algorithms.Lean.TimeM ℕ (Option β))
    (a : α) (rest : List α) (acc : β) :
    foldOptMTime f (a :: rest) acc =
      (do
        let _ ← stepTick
        let res ← f a acc
        match res with
        | Option.none => pure Option.none
        | some acc₁ => foldOptMTime f rest acc₁) := by rfl

/-- If every step of `scanRangeOptM` succeeds preserving `P`, then `scanRangeOptM` returns `some`
satisfying `P (i + n)`. -/
theorem scanRangeOptM_some_of_step_some {α : Type}
    (step : ℕ → α → Cslib.Algorithms.Lean.TimeM ℕ (Option α)) (P : ℕ → α → Prop)
    (i n : ℕ) (acc : α) (hP : P i acc)
    (hstep : ∀ k a, i ≤ k → k < i + n → P k a →
      ∃ a', (step k a).ret = some a' ∧ P (k + 1) a') :
    ∃ out, (scanRangeOptM step i n acc).ret = some out ∧ P (i + n) out := by
  induction n generalizing i acc with
  | zero => exact ⟨acc, rfl, by simpa using hP⟩
  | succ n' ih =>
    rw [scanRangeOptM_succ]
    simp only [Cslib.Algorithms.Lean.TimeM.ret_bind]
    obtain ⟨acc₁, hret, hP1⟩ := hstep i acc (le_refl i) (by omega) hP
    rw [hret]
    obtain ⟨out, hout, hP2⟩ := ih (i + 1) acc₁ hP1
      fun k a hk1 hk2 hPa ↦ hstep k a (by omega) (by omega) hPa
    have hidx : i + 1 + n' = i + (n' + 1) := by omega
    exact ⟨out, hout, hidx ▸ hP2⟩

/-- If `scanRangeOptM` returns `Option.none` under invariant `P`, then some step `k ∈ [i, i + n)`
returned `Option.none` from a state satisfying `P k`. -/
theorem scanRangeOptM_ret_none_exists {α : Type}
    (step : ℕ → α → Cslib.Algorithms.Lean.TimeM ℕ (Option α)) (P : ℕ → α → Prop)
    (i n : ℕ) (acc : α) (hP : P i acc)
    (hstep : ∀ k a, i ≤ k → k < i + n → P k a → ∀ a', (step k a).ret = some a' → P (k + 1) a')
    (hnone : (scanRangeOptM step i n acc).ret = Option.none) :
    ∃ k a, i ≤ k ∧ k < i + n ∧ P k a ∧ (step k a).ret = Option.none := by
  induction n generalizing i acc with
  | zero =>
    rw [scanRangeOptM_zero] at hnone
    cases hnone
  | succ n' ih =>
    rw [scanRangeOptM_succ] at hnone
    simp only [Cslib.Algorithms.Lean.TimeM.ret_bind]
      at hnone
    cases hres : (step i acc).ret with
    | none => exact ⟨i, acc, le_refl i, by omega, hP, hres⟩
    | some acc₁ =>
      rw [hres] at hnone
      obtain ⟨k, a, hk1, hk2, hPk, hn⟩ := ih (i + 1) acc₁
        (hstep i acc (le_refl i) (by omega) hP acc₁ hres)
        (fun k a hk1 hk2 hPa ↦ hstep k a (by omega) (by omega) hPa) hnone
      exact ⟨k, a, by omega, by omega, hPk, hn⟩

/-- Time bound for `scanRangeM` under a per-step cost function `bound`. -/
theorem scanRangeM_time_le {α : Type} (step : ℕ → α → Cslib.Algorithms.Lean.TimeM ℕ α)
    (P : ℕ → α → Prop) (bound : ℕ → ℕ) (i n : ℕ) (acc : α) (hP : P i acc)
    (hstep : ∀ k a, i ≤ k → k < i + n → P k a →
      P (k + 1) (step k a).ret ∧ (step k a).time ≤ bound k) :
    P (i + n) (scanRangeM step i n acc).ret ∧
    (scanRangeM step i n acc).time ≤ n + ((List.range n).map fun t ↦ bound (i + t)).sum := by
  induction n generalizing i acc with
  | zero =>
    simpa [scanRangeM] using hP
  | succ n' ih =>
    rw [scanRangeM]
    simp only [Cslib.Algorithms.Lean.TimeM.time_bind, stepTick_time]
    obtain ⟨hP1, ht1⟩ := hstep i acc (le_refl i) (by omega) hP
    obtain ⟨hP2, ht2⟩ := ih (i + 1) (step i acc).ret hP1
      (fun k a hk1 hk2 hPa ↦ hstep k a (by omega) (by omega) hPa)
    have hidx : i + 1 + n' = i + (n' + 1) := by omega
    rw [hidx] at hP2
    refine ⟨hP2, ?_⟩
    have hrange : ((List.range (n' + 1)).map fun t ↦ bound (i + t)).sum =
        bound i + ((List.range n').map fun t ↦ bound (i + 1 + t)).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, Nat.add_zero]
      congr 1; congr 1
      exact List.map_congr_left fun t _ ↦ by
        dsimp only [Function.comp_apply]; congr 1; omega
    rw [hrange]; omega

/-- Time bound and invariant preservation for `scanRangeOptM`. -/
theorem scanRangeOptM_spec {α : Type} (step : ℕ → α → Cslib.Algorithms.Lean.TimeM ℕ (Option α))
    (P : ℕ → α → Prop) (bound : ℕ → ℕ) (i n : ℕ) (acc : α) (hP : P i acc)
    (hstep : ∀ k a, i ≤ k → k < i + n → P k a →
      (∀ a', (step k a).ret = some a' → P (k + 1) a') ∧ (step k a).time ≤ bound k) :
    (∀ out, (scanRangeOptM step i n acc).ret = some out → P (i + n) out) ∧
    (scanRangeOptM step i n acc).time ≤
      n + ((List.range n).map fun t ↦ bound (i + t)).sum := by
  induction n generalizing i acc with
  | zero =>
    refine ⟨fun out hout ↦ ?_, by simp [scanRangeOptM]⟩
    simp only [scanRangeOptM, Option.some.injEq, Cslib.Algorithms.Lean.TimeM.ret_pure] at hout
    subst hout; simpa using hP
  | succ n' ih =>
    rw [scanRangeOptM]
    simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
      stepTick_time]
    obtain ⟨hP1, ht1⟩ := hstep i acc (le_refl i) (by omega) hP
    have hrange : ((List.range (n' + 1)).map fun t ↦ bound (i + t)).sum =
        bound i + ((List.range n').map fun t ↦ bound (i + 1 + t)).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, Nat.add_zero]
      congr 1; congr 1
      exact List.map_congr_left fun t _ ↦ by
        dsimp only [Function.comp_apply]; congr 1; omega
    cases hres : (step i acc).ret with
    | none =>
      refine ⟨fun out hout ↦ ?_, ?_⟩
      · simp at hout
      · simp only [add_zero, Cslib.Algorithms.Lean.TimeM.time_pure]
        rw [hrange]; omega
    | some acc₁ =>
      obtain ⟨hP2, ht2⟩ := ih (i + 1) acc₁ (hP1 acc₁ hres)
        (fun k a hk1 hk2 hPa ↦ hstep k a (by omega) (by omega) hPa)
      have hidx : i + 1 + n' = i + (n' + 1) := by omega
      dsimp only
      refine ⟨fun out hout ↦ hidx ▸ hP2 out hout, ?_⟩
      rw [hrange]; omega

/-- Time bound and invariant preservation for `foldOptMTime`. -/
theorem foldOptMTime_spec {α β : Type} (f : α → β → Cslib.Algorithms.Lean.TimeM ℕ (Option β))
    (P : List α → β → Prop) (bound : α → ℕ) (xs : List α) (acc : β) (hP : P [] acc)
    (hstep : ∀ pre a suf b, pre ++ a :: suf = xs → P pre b →
      (∀ b', (f a b).ret = some b' → P (pre ++ [a]) b') ∧ (f a b).time ≤ bound a) :
    (∀ out, (foldOptMTime f xs acc).ret = some out → P xs out) ∧
    (foldOptMTime f xs acc).time ≤ xs.length + (xs.map bound).sum := by
  have hgen : ∀ (pre suf : List α) (b : β), pre ++ suf = xs → P pre b →
      (∀ out, (foldOptMTime f suf b).ret = some out → P xs out) ∧
      (foldOptMTime f suf b).time ≤ suf.length + (suf.map bound).sum := by
    intro pre suf
    induction suf generalizing pre with
    | nil =>
      intro b heq hPb
      rw [List.append_nil] at heq
      subst heq
      refine ⟨fun out hout ↦ ?_, by simp [foldOptMTime]⟩
      simp only [foldOptMTime, Option.some.injEq, Cslib.Algorithms.Lean.TimeM.ret_pure] at hout
      subst hout; exact hPb
    | cons a rest ih =>
      intro b heq hPb
      rw [foldOptMTime]
      simp only [List.length_cons, List.map_cons, List.sum_cons,
        Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
        stepTick_time]
      obtain ⟨hP1, ht1⟩ := hstep pre a rest b heq hPb
      cases hres : (f a b).ret with
      | none =>
        refine ⟨fun out hout ↦ ?_, by simp; omega⟩
        simp at hout
      | some b₁ =>
        obtain ⟨hP2, ht2⟩ :=
          ih (pre ++ [a]) b₁ (by simpa [List.append_assoc] using heq) (hP1 b₁ hres)
        dsimp only
        exact ⟨hP2, by omega⟩
  exact hgen [] xs acc rfl hP

/-! ### Linear-Time Projection and Reindexing (`buildInvArrayM`, `projMapFinM`) -/

/-- Build an inverse lookup table `inv : Array (Option ℕ)` of size `n` mapping `fArr[idx]` to
`some idx` for every `0 ≤ idx < fArr.size`, in `n + fArr.size + 1` ticks. -/
def buildInvArrayM (n : ℕ) (fArr : Array ℕ) :
    Cslib.Algorithms.Lean.TimeM ℕ (Array (Option ℕ)) := do
  let _ ← stepTicks (n + 1)
  scanRangeM (fun idx arr ↦ pure (arr.set! (fArr.getD idx 0) (some idx))) 0 fArr.size
    (Array.replicate n Option.none)

/-- Specification and exact time bound of `buildInvArrayM`. -/
theorem buildInvArrayM_spec (n : ℕ) (fArr : Array ℕ)
    (hlt : ∀ idx (h : idx < fArr.size), fArr[idx]'h < n)
    (hinj : ∀ i j (hi : i < fArr.size) (hj : j < fArr.size), fArr[i]'hi = fArr[j]'hj → i = j) :
    (buildInvArrayM n fArr).ret.size = n ∧
    (∀ y, y < n →
      (∀ idx (h : idx < fArr.size), fArr[idx]'h = y →
        optAt (buildInvArrayM n fArr).ret y = some idx) ∧
      ((∀ idx (h : idx < fArr.size), fArr[idx]'h ≠ y) →
        optAt (buildInvArrayM n fArr).ret y = Option.none)) ∧
    (buildInvArrayM n fArr).time ≤ n + fArr.size + 1 := by
  let P : ℕ → Array (Option ℕ) → Prop := fun m arr ↦
    arr.size = n ∧
    ∀ y, y < n →
      (∀ idx (h : idx < m), ∀ hsz : idx < fArr.size, fArr[idx]'hsz = y → optAt arr y = some idx) ∧
      ((∀ idx (h : idx < m), ∀ hsz : idx < fArr.size, fArr[idx]'hsz ≠ y) →
        optAt arr y = Option.none)
  have hP0 : P 0 (Array.replicate n Option.none) :=
    ⟨Array.size_replicate, fun y hy ↦ ⟨fun _ h ↦ by omega, fun _ ↦ by simp [optAt_eq, hy]⟩⟩
  have hscan := scanRangeM_time_le
    (fun idx arr ↦ pure (arr.set! (fArr.getD idx 0) (some idx))) P (fun _ ↦ 0) 0 fArr.size
    (Array.replicate n Option.none) hP0 fun k arr _ hk hPk ↦ by
      simp only [Nat.zero_add] at hk
      refine ⟨⟨by simp only [Array.size_set!, hPk.1, Cslib.Algorithms.Lean.TimeM.ret_pure],
        fun y hy ↦ ?_⟩, by simp⟩
      have hfk_eq : fArr.getD k 0 = fArr[k]'hk := by simp [Array.getD, hk]
      have hfk_lt : fArr[k]'hk < arr.size := by rw [hPk.1]; exact hlt k hk
      have hset : optAt (arr.set! (fArr.getD k 0) (some k)) y =
          if y = fArr[k]'hk then some k else optAt arr y := by
        rw [hfk_eq, optAt_eq, optAt_eq, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
        by_cases hyk : y = fArr[k]'hk
        · subst hyk; simp [hfk_lt]
        · simp [hyk, Ne.symm hyk]
      simp only [hset, Cslib.Algorithms.Lean.TimeM.ret_pure]
      refine ⟨fun idx hidx hsz hfy ↦ ?_, fun hnone ↦ ?_⟩
      · by_cases hik : idx = k
        · subst hik; simp [hfy.symm]
        · have hne : y ≠ fArr[k]'hk := fun heq ↦ hik (hinj idx k hsz hk (hfy.trans heq))
          simp only [hne, ↓reduceIte]
          exact (hPk.2 y hy).1 idx (by omega) hsz hfy
      · have hne : y ≠ fArr[k]'hk := Ne.symm (hnone k (by omega) hk)
        simp only [hne, ↓reduceIte]
        exact (hPk.2 y hy).2 fun idx hidx hsz ↦ hnone idx (by omega) hsz
  rw [buildInvArrayM]
  simp only [Nat.zero_add, Cslib.Algorithms.Lean.TimeM.ret_bind,
    Cslib.Algorithms.Lean.TimeM.time_bind, stepTicks_time] at hscan ⊢
  have hzero : ((List.range fArr.size).map fun _ ↦ (0 : ℕ)).sum = 0 := by simp
  refine ⟨hscan.1.1, fun y hy ↦ ⟨fun idx hidx hfy ↦ (hscan.1.2 y hy).1 idx hidx hidx hfy,
    fun hnone ↦ (hscan.1.2 y hy).2 fun idx hidx _ ↦ hnone idx hidx⟩, ?_⟩
  have ht := hscan.2
  rw [hzero] at ht
  omega

/-- Project a canonical `PQTree ℕ` onto the image of `fArr` (of size `k`) and reindex the retained
leaves to `Fin k`, in `O(n + k + T.nodeCount)` time. -/
def projMapFinM (n k : ℕ) (fArr : Array ℕ) (T : PQTree ℕ) :
    Cslib.Algorithms.Lean.TimeM ℕ (PQTree (Fin k)) :=
  if hk : k = 0 then do
    let _ ← stepTick
    pure .empty
  else do
    let inv ← buildInvArrayM n fArr
    let Tp ← T.projM (fun y ↦ (optAt inv y).isSome)
    Tp.mapM fun y ↦
      let idx := (optAt inv y).getD 0
      if h : idx < k then ⟨idx, h⟩ else ⟨0, Nat.pos_of_ne_zero hk⟩

/-- Helper: `PQTree.proj` depends only on predicate values on `T.leavesList`. -/
theorem PQTree.proj_congr {α : Type*} {p q : α → Bool} {T : PQTree α}
    (h : ∀ x ∈ T.leavesList, p x = q x) : T.proj p = T.proj q := by
  match T with
  | .null => rw [proj_null, proj_null]
  | .empty => rw [proj_empty, proj_empty]
  | .leaf x =>
    rw [proj_leaf, proj_leaf, h x (by simp)]
  | .pNode cs =>
    rw [proj_pNode, proj_pNode]
    rw [leavesList_pNode] at h
    have hm : cs.map (PQTree.proj p) = cs.map (PQTree.proj q) :=
      List.map_congr_left fun c hc ↦
        proj_congr fun x hx ↦ h x (List.mem_flatMap.mpr ⟨c, hc, hx⟩)
    rw [hm]
  | .qNode cs =>
    rw [proj_qNode, proj_qNode]
    rw [leavesList_qNode] at h
    have hm : cs.map (PQTree.proj p) = cs.map (PQTree.proj q) :=
      List.map_congr_left fun c hc ↦
        proj_congr fun x hx ↦ h x (List.mem_flatMap.mpr ⟨c, hc, hx⟩)
    rw [hm]
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Exact specification and linear time bound for `projMapFinM`. -/
theorem projMapFinM_spec (n k : ℕ) (fArr : Array ℕ) {T : PQTree ℕ}
    (hTcan : T.IsCanonical) (hTne : T ≠ .null) (hTperm : T.leavesList.Perm (List.range n))
    (hsz : fArr.size = k) (hlt : ∀ idx (h : idx < k), fArr[idx]'(hsz.symm ▸ h) < n)
    (hinj : ∀ i j (hi : i < k) (hj : j < k),
      fArr[i]'(hsz.symm ▸ hi) = fArr[j]'(hsz.symm ▸ hj) → i = j) :
    let P := (projMapFinM n k fArr T).ret
    P.IsCanonical ∧ P ≠ .null ∧ P.leavesList.Perm (List.finRange k) ∧
    (∀ l : List (Fin k), P.Represents l ↔
      (T.proj (fun y ↦ decide (y ∈ fArr.toList))).Represents
        (l.map fun x ↦ fArr[x.1]'(hsz.symm ▸ x.2))) ∧
    (projMapFinM n k fArr T).time ≤ n + 5 * k + 3 + 4 * T.nodeCount := by
  have hlt' : ∀ idx (h : idx < fArr.size), fArr[idx]'h < n := fun idx h ↦ hlt idx (hsz ▸ h)
  have hinj' : ∀ i j (hi : i < fArr.size) (hj : j < fArr.size),
      fArr[i]'hi = fArr[j]'hj → i = j := fun i j hi hj ↦ hinj i j (hsz ▸ hi) (hsz ▸ hj)
  unfold projMapFinM
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceDIte, add_zero, Cslib.Algorithms.Lean.TimeM.ret_bind,
      Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.ret_pure,
      Cslib.Algorithms.Lean.TimeM.time_pure, stepTick_time]
    have hfnil : fArr.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz)
    have hTnn : T = .empty ∨ T.IsNonNullSubtree := by
      rcases ((PQTree.wellFormed_iff T).mp hTcan.wellFormed).2 with rfl | hnn
      · exact absurd rfl hTne
      · exact hnn
    refine ⟨(PQTree.isCanonical_iff _).mpr ⟨by simp, Or.inr (Or.inl rfl)⟩, by simp, by simp,
      fun l ↦ ?_, by omega⟩
    have hl : l = [] := by cases l with | nil => rfl | cons x _ => exact Fin.elim0 x
    subst hl
    rw [List.map_nil, PQTree.proj_represents_iff _ hTnn]
    constructor
    · intro _
      exact ⟨T.leavesList, PQTree.represents_leavesList hTnn, by simp [hfnil]⟩
    · intro _; exact .empty
  · simp only [hk, ↓reduceDIte, Cslib.Algorithms.Lean.TimeM.ret_bind,
    Cslib.Algorithms.Lean.TimeM.time_bind]
    set inv := (buildInvArrayM n fArr).ret
    obtain ⟨hinv_sz, hinv_get, hinv_t⟩ := buildInvArrayM_spec n fArr hlt' hinj'
    set pInv : ℕ → Bool := fun y ↦ (optAt inv y).isSome
    set pMem : ℕ → Bool := fun y ↦ decide (y ∈ fArr.toList)
    set enc : ℕ → Fin k := fun y ↦
      let idx := (optAt inv y).getD 0
      if h : idx < k then ⟨idx, h⟩ else ⟨0, Nat.pos_of_ne_zero hk⟩
    set dec : Fin k → ℕ := fun x ↦ fArr[x.1]'(hsz.symm ▸ x.2)
    have hp_eq : ∀ y, y < n → pInv y = pMem y := fun y hy ↦ by
      dsimp only [pInv, pMem]
      by_cases hex : ∃ idx, ∃ h : idx < fArr.size, fArr[idx]'h = y
      · obtain ⟨idx, hidx, hfy⟩ := hex
        rw [(hinv_get y hy).1 idx hidx hfy]
        have hmem : y ∈ fArr.toList := by
          rw [← hfy]; exact Array.getElem_mem_toList hidx
        simp [hmem]
      · have hnone : ∀ idx (h : idx < fArr.size), fArr[idx]'h ≠ y :=
          fun idx h hfy ↦ hex ⟨idx, h, hfy⟩
        rw [(hinv_get y hy).2 hnone]
        have hnmem : y ∉ fArr.toList := fun hm ↦ by
          obtain ⟨idx, hidx, hfy⟩ := List.mem_iff_getElem.mp hm
          exact hnone idx (by simpa using hidx) (by simpa using hfy)
        simp [hnmem]
    have hproj_eq : T.proj pInv = T.proj pMem :=
      PQTree.proj_congr fun y hy ↦ hp_eq y (List.mem_range.mp (hTperm.subset hy))
    have hTp_ret : (T.projM pInv).ret = T.proj pMem := by
      rw [PQTree.projM_ret, hproj_eq]
    have hTp_can : (T.proj pMem).IsCanonical := PQTree.proj_isCanonical pMem hTcan.wellFormed
    have hTp_ne : T.proj pMem ≠ .null := PQTree.proj_ne_null pMem hTcan.wellFormed hTne
    have hTp_leaves_perm : (T.proj pMem).leavesList.Perm fArr.toList := by
      rw [PQTree.leavesList_proj]
      have hnd1 : (T.leavesList.filter pMem).Nodup :=
        ((PQTree.isCanonical_iff T).mp hTcan).1.filter _
      have hnd2 : fArr.toList.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        simp only [Fin.mk.injEq]
        exact hinj' i j (by simpa using hi) (by simpa using hj) (by simpa using heq)
      refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun y ↦ ?_
      simp only [List.mem_filter, pMem, decide_eq_true_eq, and_iff_right_iff_imp]
      intro hy
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hy
      exact hTperm.symm.subset (List.mem_range.mpr (hlt' idx (by simpa using hidx)))
    have henc_dec : ∀ x : Fin k, enc (dec x) = x := fun x ↦ by
      dsimp only [enc, dec]
      have hxlt : fArr[x.1]'(hsz.symm ▸ x.2) < n := hlt x.1 x.2
      rw [(hinv_get _ hxlt).1 x.1 (hsz.symm ▸ x.2) rfl]
      simp [x.2]
    have hdec_enc : ∀ y ∈ (T.proj pMem).leavesList, dec (enc y) = y := fun y hy ↦ by
      have hym : y ∈ fArr.toList := hTp_leaves_perm.subset hy
      obtain ⟨idx, hidx, hfy⟩ := List.mem_iff_getElem.mp hym
      have hidx_k : idx < k := by rw [← hsz]; simpa using hidx
      have hy_eq : dec ⟨idx, hidx_k⟩ = y := by simpa [dec] using hfy
      rw [← hy_eq, henc_dec]
    have henc_inj : ∀ y₁ ∈ (T.proj pMem).leavesList, ∀ y₂ ∈ (T.proj pMem).leavesList,
        enc y₁ = enc y₂ → y₁ = y₂ := fun y₁ h1 y₂ h2 heq ↦ by
      rw [← hdec_enc y₁ h1, ← hdec_enc y₂ h2, heq]
    have hmap_spec := PQTree.mapM_spec enc (T.projM pInv).ret
    have hret_eq : ((T.projM pInv).ret.mapM enc).ret = (T.proj pMem).map enc := by
      rw [hmap_spec.1, hTp_ret]
    have hP_can : ((T.proj pMem).map enc).IsCanonical :=
      PQTree.map_isCanonical hTp_can henc_inj
    have hP_ne : (T.proj pMem).map enc ≠ .null := PQTree.map_ne_null enc hTp_ne
    have hP_perm : ((T.proj pMem).map enc).leavesList.Perm (List.finRange k) := by
      rw [PQTree.leavesList_map]
      have h1 : (T.proj pMem).leavesList.map enc |>.Perm (fArr.toList.map enc) :=
        hTp_leaves_perm.map enc
      have h2 : fArr.toList.map enc = List.finRange k := by
        refine List.ext_getElem (by simp [hsz]) fun i hi1 hi2 ↦ ?_
        simp only [List.getElem_map, List.getElem_finRange]
        have hik : i < k := by simpa using hi2
        have heq : fArr.toList[i]'(by simpa [hsz] using hik) = dec ⟨i, hik⟩ := by simp [dec]
        rw [heq, henc_dec]
        exact Fin.ext rfl
      exact h2 ▸ h1
    have hP_rep : ∀ l : List (Fin k),
        ((T.proj pMem).map enc).Represents l ↔ (T.proj pMem).Represents (l.map dec) := fun l ↦ by
      rw [PQTree.map_represents_iff_of_leftInv hdec_enc]
      constructor
      · rintro ⟨l₀, hl₀, rfl⟩
        have hEq : (l₀.map enc).map dec = l₀ := by
          rw [List.map_map]
          exact (List.map_congr_left (g := id) fun y hy ↦
            hdec_enc y (hl₀.perm_leavesList.subset hy)).trans (List.map_id l₀)
        rwa [hEq]
      · intro h
        refine ⟨l.map dec, h, ?_⟩
        rw [List.map_map]
        symm
        exact (List.map_congr_left (g := id) fun x _ ↦ henc_dec x).trans (List.map_id l)
    have hTp_nc : (T.proj pMem).nodeCount ≤ 2 * k + 1 := by
      have h1 := hTp_can.nodeCount_le
      have h2 : (T.proj pMem).leavesList.length = k := by
        rw [hTp_leaves_perm.length_eq]; simpa using hsz
      omega
    have hproj_t := PQTree.projM_time_le pInv T
    have hmap_t := hmap_spec.2
    rw [hTp_ret] at hmap_t ⊢
    rw [(PQTree.mapM_spec enc (T.proj pMem)).1]
    exact ⟨hP_can, hP_ne, hP_perm, hP_rep, by omega⟩

/-- If `inter : PQTree (Fin k)` is canonical non-null with `inter.leavesList.Perm (List.finRange k)`
and refines `(projMapFinM n k fArr T).ret`, then `NormalizedArc (fun i ↦ fArr.getD i 0)
(inter.map Fin.val) T` holds. -/
theorem normalizedArc_of_refines_projMapFin {n k : ℕ} {fArr : Array ℕ} {T : PQTree ℕ}
    {inter : PQTree (Fin k)}
    (hTcan : T.IsCanonical) (hTne : T ≠ .null) (hTperm : T.leavesList.Perm (List.range n))
    (hsz : fArr.size = k) (hlt : ∀ idx (h : idx < k), fArr[idx]'(hsz.symm ▸ h) < n)
    (hinj : ∀ i j (hi : i < k) (hj : j < k),
      fArr[i]'(hsz.symm ▸ hi) = fArr[j]'(hsz.symm ▸ hj) → i = j)
    (hIcan : inter.IsCanonical) (hIne : inter ≠ .null)
    (hIperm : inter.leavesList.Perm (List.finRange k))
    (href : ∀ l, inter.Represents l → (projMapFinM n k fArr T).ret.Represents l) :
    NormalizedArc (fun idx ↦ fArr.getD idx 0) (inter.map Fin.val) T := by
  have hsp := projMapFinM_spec n k fArr hTcan hTne hTperm hsz hlt hinj
  have hUperm : (inter.map Fin.val).leavesList.Perm (List.range k) := by
    rw [PQTree.leavesList_map]
    have h1 := hIperm.map Fin.val
    have h2 : (List.finRange k).map Fin.val = List.range k :=
      List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp
    rwa [h2] at h1
  rw [normalizedArc_iff]
  refine ⟨PQTree.map_isCanonical hIcan (fun x _ y _ h ↦ Fin.ext h), hTcan,
    PQTree.map_ne_null Fin.val hIne, hTne, ?_, ?_, ?_⟩
  · intro x hx y hy heq
    have hx' : x < k := List.mem_range.mp (hUperm.subset hx)
    have hy' : y < k := List.mem_range.mp (hUperm.subset hy)
    have hfx : fArr.getD x 0 = fArr[x]'(hsz.symm ▸ hx') := by simp [Array.getD, hsz, hx']
    have hfy : fArr.getD y 0 = fArr[y]'(hsz.symm ▸ hy') := by simp [Array.getD, hsz, hy']
    exact hinj x y hx' hy' (hfx.symm.trans (heq.trans hfy))
  · intro x hx
    have hx' : x < k := List.mem_range.mp (hUperm.subset hx)
    have hfx : fArr.getD x 0 = fArr[x]'(hsz.symm ▸ hx') := by simp [Array.getD, hsz, hx']
    rw [hfx]
    exact hTperm.symm.subset (List.mem_range.mpr (hlt x hx'))
  · intro l hl
    obtain ⟨l₀, hl₀, rfl⟩ :=
      (PQTree.map_represents_iff_of_inj Fin.val_injective hIcan.wellFormed l).mp hl
    have hp := (hsp.2.2.2.1 l₀).mp (href l₀ hl₀)
    have hmap_eq : (l₀.map Fin.val).map (fun idx ↦ fArr.getD idx 0) =
        l₀.map (fun x ↦ fArr[x.1]'(hsz.symm ▸ x.2)) := by
      rw [List.map_map]
      refine List.map_congr_left fun x _ ↦ ?_
      simp [Array.getD, hsz, x.2]
    have hpred_eq : (fun b ↦ decide (b ∈ (inter.map Fin.val).leavesList.map
        (fun idx ↦ fArr.getD idx 0))) = fun y ↦ decide (y ∈ fArr.toList) := by
      funext y
      apply decide_eq_decide.mpr
      constructor
      · intro hm
        obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hm
        have hik : idx < k := List.mem_range.mp (hUperm.subset hidx)
        have : fArr.getD idx 0 = fArr[idx]'(hsz.symm ▸ hik) := by simp [Array.getD, hsz, hik]
        rw [this]; exact Array.getElem_mem_toList (hsz.symm ▸ hik)
      · intro hm
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hm
        have hik : idx < k := by rw [← hsz]; simpa using hidx
        refine List.mem_map.mpr ⟨idx, hUperm.symm.subset (List.mem_range.mpr hik), ?_⟩
        simp [Array.getD, hsz, hik]
    rw [hmap_eq, hpred_eq]
    exact hp

/-! ### Pyramid Data Structures -/

/-- A node in the Bläsius–Rutter normalization pyramid for an alternating-path `SimPQInstance`.
Every node stores a canonical non-null `PQTree ℕ` whose leaves permute `List.range numLeaves`,
together with its parent links (for `d ≥ 1`) and origin P-node metadata (for `d ≥ 2`). -/
structure PyramidNode where
  /-- Number of leaves (`leavesList` permutes `List.range numLeaves`). -/
  numLeaves : ℕ
  /-- Canonical non-null PQ-tree over `0 .. numLeaves - 1`. -/
  tree : PQTree ℕ
  /-- Index of left parent in `cell (l, r - 1)` (for `l < r`). -/
  leftParentIdx : ℕ
  /-- Index of right parent in `cell (l + 1, r)` (for `l < r`). -/
  rightParentIdx : ℕ
  /-- Injective leaf map into left parent (`size = numLeaves` for `l < r`). -/
  leftMap : Array ℕ
  /-- Injective leaf map into right parent (`size = numLeaves` for `l < r`). -/
  rightMap : Array ℕ
  /-- Index of origin middle node in `cell (l + 1, r - 1)` (for `l + 2 ≤ r`). -/
  originMidIdx : ℕ
  /-- Degree-`≥ 3` P-node of origin middle node that spawned this node (for `l + 2 ≤ r`). -/
  originPNode : PQTree ℕ
  /-- Child index in `originPNode.children` for each leaf `x < numLeaves` (for `l + 2 ≤ r`). -/
  midChildIdx : Array ℕ

/-- The full normalization pyramid over `numSinks` sink trees, stored as a flattened `k × k` array
of cells (`cell l r` at index `l * numSinks + r`). -/
structure Pyramid where
  /-- Number of sink nodes `k`. -/
  numSinks : ℕ
  /-- Flattened `k × k` cell array. -/
  cells : Array (List PyramidNode)

/-- Read cell `(l, r)` from a `Pyramid`. -/
def Pyramid.cell (pyr : Pyramid) (l r : ℕ) : List PyramidNode :=
  (pyr.cells[l * pyr.numSinks + r]?).getD []

/-- Unfolding equation for `Pyramid.cell`. -/
theorem Pyramid.cell_eq (pyr : Pyramid) (l r : ℕ) :
    pyr.cell l r = (pyr.cells[l * pyr.numSinks + r]?).getD [] := by rfl

/-- Helper: reading cell `(l', r')` after updating `(l, r)` in a `k × k` array. -/
theorem cells_set_getD {k l r l' r' : ℕ} (cells : Array (List PyramidNode))
    (hsz : cells.size = k * k) (hl : l < k) (hr : r < k) (_hl' : l' < k) (hr' : r' < k)
    (nodes : List PyramidNode) :
    ((cells.set! (l * k + r) nodes)[l' * k + r']?).getD [] =
      if l' = l ∧ r' = r then nodes else (cells[l' * k + r']?).getD [] := by
  have hlt1 : l * k + r < cells.size := by
    rw [hsz]
    calc l * k + r < l * k + k := Nat.add_lt_add_left hr _
      _ = (l + 1) * k := by ring
      _ ≤ k * k := Nat.mul_le_mul_right k hl
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases heq : l' = l ∧ r' = r
  · obtain ⟨rfl, rfl⟩ := heq
    simp [hlt1]
  · have hne : l * k + r ≠ l' * k + r' := by
      intro h
      have hdiv : (k * l + r) / k = (k * l' + r') / k := by
        rw [Nat.mul_comm k l, Nat.mul_comm k l']; exact congrArg (· / k) h
      have hmod : (k * l + r) % k = (k * l' + r') % k := by
        rw [Nat.mul_comm k l, Nat.mul_comm k l']; exact congrArg (· % k) h
      have hkpos : 0 < k := by omega
      rw [Nat.mul_add_div hkpos, Nat.div_eq_of_lt hr, Nat.add_zero,
        Nat.mul_add_div hkpos, Nat.div_eq_of_lt hr', Nat.add_zero] at hdiv
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_mod, Nat.mod_eq_of_lt hr'] at hmod
      exact heq ⟨hdiv.symm, hmod.symm⟩
    simp [heq, hne]

/-! ### Pyramid Construction Algorithm (`buildPyramidM`) -/

/-- Scan all leaves `y = 0 .. U.numLeaves - 1` of a candidate child `U` (using `uMap`, either
`U.rightMap` or `U.leftMap`) against `childIdx` of a degree-`deg` P-node `μ`, recording one
representative leaf per hit child and returning `(hitCount, reps)`. -/
def scanHittingChildM (deg : ℕ) (childIdx : Array (Option ℕ)) (numLeaves : ℕ) (uMap : Array ℕ) :
    Cslib.Algorithms.Lean.TimeM ℕ (ℕ × Array (Option ℕ)) := do
  let _ ← stepTicks (deg + 1)
  scanRangeM
    (fun y (st : ℕ × Array (Option ℕ)) ↦
      match optAt childIdx (uMap.getD y 0) with
      | Option.none => pure st
      | some ci =>
        match optAt st.2 ci with
        | Option.none => pure (st.1 + 1, st.2.set! ci (some y))
        | some _ => pure st)
    0 numLeaves (0, Array.replicate deg Option.none)

/-- Search a candidate list `cands` for the first node whose parent index (`rightParentIdx` if
`isLeft = true`, else `leftParentIdx`) equals `midIdx` and which hits `≥ 2` children of `μ`. -/
def findHittingChildM (isLeft : Bool) (midIdx deg : ℕ) (childIdx : Array (Option ℕ)) :
    ℕ → List PyramidNode →
      Cslib.Algorithms.Lean.TimeM ℕ (Option (ℕ × PyramidNode × Array (Option ℕ)))
  | _, [] => pure Option.none
  | idx, U :: rest => do
    let _ ← stepTick
    let pIdx := if isLeft then U.rightParentIdx else U.leftParentIdx
    if pIdx = midIdx then do
      let uMap := if isLeft then U.rightMap else U.leftMap
      let res ← scanHittingChildM deg childIdx U.numLeaves uMap
      if 2 ≤ res.1 then
        pure (some (idx, U, res.2))
      else
        findHittingChildM isLeft midIdx deg childIdx (idx + 1) rest
    else
      findHittingChildM isLeft midIdx deg childIdx (idx + 1) rest

/-- Collect all child indices `i ∈ [0, deg)` hit by both `repsL` and `repsR` as triples
`(i, yL, yR)` (returned in increasing order of `i`). -/
def collectSharedM (deg : ℕ) (repsL repsR : Array (Option ℕ)) :
    Cslib.Algorithms.Lean.TimeM ℕ (List (ℕ × ℕ × ℕ)) := do
  let rev ← scanRangeM
    (fun i acc ↦
      match optAt repsL i, optAt repsR i with
      | some yL, some yR => pure ((i, yL, yR) :: acc)
      | _, _ => pure acc)
    0 deg []
  let _ ← stepTicks (rev.length + 1)
  pure rev.reverse

/-- Build the optional level-`d ≥ 2` pyramid node corresponding to a single degree-`≥ 3` P-node `μ`
of middle node `mid = cell[l + 1, r - 1][midIdx]`.
Returns `Option.none` on an empty intersection (infeasible instance), `some Option.none` when
fewer than `2` children of `μ` are shared by hitting left/right children, and `some (some node)`
otherwise. -/
def buildPNodeChildM (midIdx : ℕ) (mid : PyramidNode) (μ : PQTree ℕ)
    (candsL candsR : List PyramidNode) :
    Cslib.Algorithms.Lean.TimeM ℕ (Option (Option PyramidNode)) := do
  let deg := μ.children.length
  let childIdx ← childIndexArrayM mid.numLeaves μ
  let resL ← findHittingChildM true midIdx deg childIdx 0 candsL
  match resL with
  | Option.none => pure (some Option.none)
  | some (lIdx, UL, repsL) => do
    let resR ← findHittingChildM false midIdx deg childIdx 0 candsR
    match resR with
    | Option.none => pure (some Option.none)
    | some (rIdx, UR, repsR) => do
      let shared ← collectSharedM deg repsL repsR
      let kμ := shared.length
      if kμ < 2 then
        pure (some Option.none)
      else do
        let _ ← stepTicks (3 * kμ + 1)
        let leftMap : Array ℕ := (shared.map fun t ↦ t.2.1).toArray
        let rightMap : Array ℕ := (shared.map fun t ↦ t.2.2).toArray
        let midChildIdx : Array ℕ := (shared.map fun t ↦ t.1).toArray
        let projL ← projMapFinM UL.numLeaves kμ leftMap UL.tree
        let projR ← projMapFinM UR.numLeaves kμ rightMap UR.tree
        let inter ← pqIntersectFinM projL projR
        if inter.isNull then
          pure Option.none
        else do
          let treeNat ← inter.mapM Fin.val
          pure (some (some {
            numLeaves := kμ
            tree := treeNat
            leftParentIdx := lIdx
            rightParentIdx := rIdx
            leftMap := leftMap
            rightMap := rightMap
            originMidIdx := midIdx
            originPNode := μ
            midChildIdx := midChildIdx
          }))

/-- Process all degree-`≥ 3` P-nodes of a single middle node `(midIdx, mid)`. -/
def buildNodesForMidM (midIdx : ℕ) (mid : PyramidNode)
    (candsL candsR : List PyramidNode) (acc : List PyramidNode) :
    Cslib.Algorithms.Lean.TimeM ℕ (Option (List PyramidNode)) := do
  let p3s ← mid.tree.pNodes3M
  foldOptMTime
    (fun μ cur ↦ do
      let r ← buildPNodeChildM midIdx mid μ candsL candsR
      match r with
      | Option.none => pure Option.none
      | some Option.none => pure (some cur)
      | some (some node) => pure (some (node :: cur)))
    p3s acc

/-- Build all nodes of cell `(l, r)` (`r ≥ l + 2`) from `mids = cell[l + 1, r - 1]`,
`candsL = cell[l, r - 1]`, and `candsR = cell[l + 1, r]`. -/
def buildCellM (candsL candsR : List PyramidNode) :
    ℕ → List PyramidNode → List PyramidNode →
      Cslib.Algorithms.Lean.TimeM ℕ (Option (List PyramidNode))
  | _, [], acc => pure (some acc)
  | midIdx, mid :: rest, acc => do
    let _ ← stepTick
    let res ← buildNodesForMidM midIdx mid candsL candsR acc
    match res with
    | Option.none => pure Option.none
    | some acc₁ => buildCellM candsL candsR (midIdx + 1) rest acc₁

/-! ### Exact Specifications and Linear Time Bounds of Helper Scans -/

/-- Exact specification and time bound of `scanHittingChildM`. -/
theorem scanHittingChildM_spec (deg : ℕ) (childIdx : Array (Option ℕ))
    (hchild_lt : ∀ a ci, optAt childIdx a = some ci → ci < deg)
    (numLeaves : ℕ) (uMap : Array ℕ) :
    let res := (scanHittingChildM deg childIdx numLeaves uMap).ret
    res.2.size = deg ∧
    (∀ ci, ci < deg →
      (∀ y, optAt res.2 ci = some y → y < numLeaves ∧ optAt childIdx (uMap.getD y 0) = some ci) ∧
      ((∃ y, y < numLeaves ∧ optAt childIdx (uMap.getD y 0) = some ci) ↔
        (optAt res.2 ci).isSome = true)) ∧
    res.1 = ((List.range deg).filter fun ci ↦ (optAt res.2 ci).isSome).length ∧
    (scanHittingChildM deg childIdx numLeaves uMap).time ≤ deg + 1 + numLeaves := by
  let P : ℕ → ℕ × Array (Option ℕ) → Prop := fun m st ↦
    st.2.size = deg ∧
    (∀ ci, ci < deg →
      (∀ y, optAt st.2 ci = some y → y < m ∧ optAt childIdx (uMap.getD y 0) = some ci) ∧
      ((∃ y, y < m ∧ optAt childIdx (uMap.getD y 0) = some ci) ↔ (optAt st.2 ci).isSome = true)) ∧
    st.1 = ((List.range deg).filter fun ci ↦ (optAt st.2 ci).isSome).length
  have hP0 : P 0 (0, Array.replicate deg Option.none) := by
    refine ⟨Array.size_replicate, fun ci hci ↦ ⟨fun y hy ↦ ?_, ?_⟩, ?_⟩
    · simp [optAt_eq, hci] at hy
    · simp only [Nat.not_lt_zero, false_and, exists_false, optAt_eq, Array.getElem?_replicate, hci,
        ↓reduceIte, Option.getD_some, Option.isSome_none, Bool.false_eq_true]
    · have hnil : (List.range deg).filter
          (fun ci ↦ (optAt (Array.replicate deg Option.none) ci).isSome) = [] := by
        rw [List.filter_eq_nil_iff]
        intro ci hci
        simp [optAt_eq, List.mem_range.mp hci]
      rw [hnil]; rfl
  have hstep_cnt : ∀ (arr : Array (Option ℕ)) (hsz : arr.size = deg) (ci : ℕ) (hci : ci < deg)
      (hnone : optAt arr ci = Option.none) (y : ℕ),
      ((List.range deg).filter fun c ↦ (optAt (arr.set! ci (some y)) c).isSome).length =
      ((List.range deg).filter fun c ↦ (optAt arr c).isSome).length + 1 := by
    intro arr hsz ci hci hnone y
    have hget : ∀ c, optAt (arr.set! ci (some y)) c = if c = ci then some y else optAt arr c := by
      intro c
      rw [optAt_eq, optAt_eq, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      by_cases hcc : c = ci
      · subst hcc; simp [hsz, hci]
      · simp [hcc, Ne.symm hcc]
    have hgen : ∀ l : List ℕ, l.Nodup → ci ∈ l →
        (l.filter fun c ↦ (optAt (arr.set! ci (some y)) c).isSome).length =
        (l.filter fun c ↦ (optAt arr c).isSome).length + 1 := by
      intro l hnd hmem
      induction l with
      | nil => simp at hmem
      | cons a rest ih =>
        rw [List.nodup_cons] at hnd
        rw [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · have hrest : rest.filter (fun c ↦ (optAt (arr.set! ci (some y)) c).isSome) =
              rest.filter (fun c ↦ (optAt arr c).isSome) :=
            List.filter_congr fun c hc ↦ by
              have hne : c ≠ ci := fun h ↦ hnd.1 (h ▸ hc)
              rw [hget c]; simp [hne]
          rw [List.filter_cons, List.filter_cons, hget ci, hrest, hnone]
          simp
        · simp only [List.filter_cons, hget a]
          have hne : a ≠ ci := fun h ↦ hnd.1 (h ▸ hmem)
          simp only [hne, ↓reduceIte]
          have hrec := ih hnd.2 hmem
          cases hopt : (optAt arr a).isSome
          · simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [↓reduceIte, List.length_cons]; omega
    exact hgen (List.range deg) List.nodup_range (List.mem_range.mpr hci)
  have hscan := scanRangeM_time_le
    (fun y (st : ℕ × Array (Option ℕ)) ↦
      match optAt childIdx (uMap.getD y 0) with
      | Option.none => pure st
      | some ci =>
        match optAt st.2 ci with
        | Option.none => pure (st.1 + 1, st.2.set! ci (some y))
        | some _ => pure st)
    P (fun _ ↦ 0) 0 numLeaves (0, Array.replicate deg Option.none) hP0 fun k st _ hk hPk ↦ by
      simp only [Nat.zero_add] at hk
      cases hc : optAt childIdx (uMap.getD k 0) with
      | none =>
        dsimp only
        refine ⟨⟨hPk.1, fun ci hci ↦ ⟨fun y hy ↦ ?_, ?_⟩, hPk.2.2⟩, Nat.le_refl 0⟩
        · obtain ⟨hylt, hyc⟩ := (hPk.2.1 ci hci).1 y hy
          exact ⟨by omega, hyc⟩
        · simp only [Cslib.Algorithms.Lean.TimeM.ret_pure]
          rw [← (hPk.2.1 ci hci).2]
          constructor
          · rintro ⟨y, hylt, hyc⟩
            by_cases hyk : y = k
            · subst hyk; rw [hc] at hyc; cases hyc
            · exact ⟨y, by omega, hyc⟩
          · rintro ⟨y, hylt, hyc⟩; exact ⟨y, by omega, hyc⟩
      | some ci0 =>
        have hci0 : ci0 < deg := hchild_lt _ ci0 hc
        dsimp only
        cases hs : optAt st.2 ci0 with
        | none =>
          dsimp only
          have hget : ∀ c, optAt (st.2.set! ci0 (some k)) c =
              if c = ci0 then some k else optAt st.2 c := fun c ↦ by
            rw [optAt_eq, optAt_eq, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
            by_cases hcc : c = ci0
            · subst hcc; simp [hPk.1, hci0]
            · simp [hcc, Ne.symm hcc]
          refine ⟨⟨by simp only [Array.size_set!, hPk.1, Cslib.Algorithms.Lean.TimeM.ret_pure],
            fun ci hci ↦ ⟨fun y hy ↦ ?_, ?_⟩, ?_⟩,
            by simp⟩
          · simp only [Cslib.Algorithms.Lean.TimeM.ret_pure] at hy
            rw [hget ci] at hy
            by_cases hcc : ci = ci0
            · subst hcc
              simp only [↓reduceIte, Option.some.injEq] at hy
              subst hy; exact ⟨by omega, hc⟩
            · simp only [hcc, ↓reduceIte] at hy
              obtain ⟨hylt, hyc⟩ := (hPk.2.1 ci hci).1 y hy
              exact ⟨by omega, hyc⟩
          · simp only [Cslib.Algorithms.Lean.TimeM.ret_pure]
            rw [hget ci]
            by_cases hcc : ci = ci0
            · subst hcc
              simp only [↓reduceIte, Option.isSome_some, iff_true]
              exact ⟨k, by omega, hc⟩
            · simp only [hcc, ↓reduceIte]
              rw [← (hPk.2.1 ci hci).2]
              constructor
              · rintro ⟨y, hylt, hyc⟩
                by_cases hyk : y = k
                · subst hyk; rw [hc] at hyc; exact absurd (Option.some.inj hyc).symm hcc
                · exact ⟨y, by omega, hyc⟩
              · rintro ⟨y, hylt, hyc⟩; exact ⟨y, by omega, hyc⟩
          · simp only [Cslib.Algorithms.Lean.TimeM.ret_pure]
            rw [hstep_cnt st.2 hPk.1 ci0 hci0 hs k, hPk.2.2]
        | some y0 =>
          dsimp only
          refine ⟨⟨hPk.1, fun ci hci ↦ ⟨fun y hy ↦ ?_, ?_⟩, hPk.2.2⟩,
            by simp⟩
          · obtain ⟨hylt, hyc⟩ := (hPk.2.1 ci hci).1 y hy
            exact ⟨by omega, hyc⟩
          · simp only [Cslib.Algorithms.Lean.TimeM.ret_pure]
            rw [← (hPk.2.1 ci hci).2]
            constructor
            · rintro ⟨y, hylt, hyc⟩
              by_cases hyk : y = k
              · subst hyk
                rw [hc] at hyc
                have hcc : ci = ci0 := (Option.some.inj hyc).symm
                subst hcc
                exact (hPk.2.1 ci hci).2.mpr (by rw [hs]; rfl)
              · exact ⟨y, by omega, hyc⟩
            · rintro ⟨y, hylt, hyc⟩; exact ⟨y, by omega, hyc⟩
  rw [scanHittingChildM]
  simp only [Nat.zero_add, Cslib.Algorithms.Lean.TimeM.ret_bind,
    Cslib.Algorithms.Lean.TimeM.time_bind, stepTicks_time] at hscan ⊢
  have hzero : ((List.range numLeaves).map fun _ ↦ (0 : ℕ)).sum = 0 := by simp
  refine ⟨hscan.1.1, hscan.1.2.1, hscan.1.2.2, ?_⟩
  have ht := hscan.2
  rw [hzero] at ht
  omega

/-- Exact specification and time bound of `findHittingChildM`. -/
theorem findHittingChildM_spec (isLeft : Bool) (midIdx deg : ℕ) (childIdx : Array (Option ℕ))
    (hchild_lt : ∀ a ci, optAt childIdx a = some ci → ci < deg)
    (startIdx : ℕ) (cands : List PyramidNode) :
    (∀ idx U reps, (findHittingChildM isLeft midIdx deg childIdx startIdx cands).ret =
        some (idx, U, reps) →
      ∃ (k : ℕ) (hk : k < cands.length), idx = startIdx + k ∧ cands[k]'hk = U ∧
        (if isLeft then U.rightParentIdx else U.leftParentIdx) = midIdx ∧
        reps.size = deg ∧
        (∀ ci, ci < deg →
          (∀ y, optAt reps ci = some y →
            y < U.numLeaves ∧
            optAt childIdx ((if isLeft then U.rightMap else U.leftMap).getD y 0) = some ci) ∧
          ((∃ y, y < U.numLeaves ∧
              optAt childIdx ((if isLeft then U.rightMap else U.leftMap).getD y 0) = some ci) ↔
            (optAt reps ci).isSome = true)) ∧
        2 ≤ ((List.range deg).filter fun ci ↦ (optAt reps ci).isSome).length) ∧
    ((findHittingChildM isLeft midIdx deg childIdx startIdx cands).ret = Option.none →
      ∀ U ∈ cands, (if isLeft then U.rightParentIdx else U.leftParentIdx) = midIdx →
        ((List.range deg).filter fun ci ↦
          decide (∃ y, y < U.numLeaves ∧
            optAt childIdx ((if isLeft then U.rightMap else U.leftMap).getD y 0) = some ci)).length
          < 2) ∧
    (findHittingChildM isLeft midIdx deg childIdx startIdx cands).time ≤
      cands.length * (deg + 2) + (cands.map PyramidNode.numLeaves).sum := by
  induction cands generalizing startIdx with
  | nil =>
    refine ⟨fun _ _ _ h ↦ by simp [findHittingChildM] at h,
      fun _ _ h ↦ by simp at h, by simp [findHittingChildM]⟩
  | cons U rest ih =>
    rw [findHittingChildM]
    simp only [List.length_cons, List.map_cons, List.sum_cons, Cslib.Algorithms.Lean.TimeM.ret_bind,
      Cslib.Algorithms.Lean.TimeM.time_bind, stepTick_time]
    set pIdx := if isLeft then U.rightParentIdx else U.leftParentIdx
    set uMap := if isLeft then U.rightMap else U.leftMap
    by_cases hp : pIdx = midIdx
    · simp only [hp, ↓reduceIte, Cslib.Algorithms.Lean.TimeM.ret_bind,
        Cslib.Algorithms.Lean.TimeM.time_bind]
      have hsc := scanHittingChildM_spec deg childIdx hchild_lt U.numLeaves uMap
      obtain ⟨hsz, hrep, hcnt, ht⟩ := hsc
      by_cases h2 : 2 ≤ (scanHittingChildM deg childIdx U.numLeaves uMap).ret.1
      · simp only [h2, ↓reduceIte, add_zero, Cslib.Algorithms.Lean.TimeM.ret_pure,
          Cslib.Algorithms.Lean.TimeM.time_pure]
        refine ⟨fun idx U' reps hEq ↦ ?_, (fun h ↦ by cases h), ?_⟩
        · cases hEq
          exact ⟨0, by simp, by omega, rfl, hp, hsz, hrep, hcnt ▸ h2⟩
        · have hmul : deg + 2 ≤ (rest.length + 1) * (deg + 2) :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega
      · simp only [h2, ↓reduceIte]
        obtain ⟨ih_some, ih_none, ih_t⟩ := ih (startIdx + 1)
        refine ⟨fun idx U' reps hEq ↦ ?_, fun hnone V hV hVp ↦ ?_, ?_⟩
        · obtain ⟨k, hk, hidx, hget, hp', hsz', hrep', h2'⟩ := ih_some idx U' reps hEq
          exact ⟨k + 1, by simp; omega, by omega, by simpa using hget, hp', hsz', hrep', h2'⟩
        · rw [List.mem_cons] at hV
          rcases hV with rfl | hV
          · have hflt : (List.range deg).filter (fun ci ↦ decide (∃ y, y < V.numLeaves ∧
                optAt childIdx (uMap.getD y 0) = some ci)) =
              (List.range deg).filter fun ci ↦
                (optAt (scanHittingChildM deg childIdx V.numLeaves uMap).ret.2 ci).isSome := by
              refine List.filter_congr fun ci hci ↦ ?_
              have hiff := (hrep ci (List.mem_range.mp hci)).2
              cases hopt : (optAt (scanHittingChildM deg childIdx V.numLeaves uMap).ret.2 ci).isSome
              · simp only [decide_eq_false_iff_not]
                intro h; have := hiff.mp h; rw [hopt] at this; cases this
              · simp only [decide_eq_true_eq]
                exact hiff.mpr hopt
            rw [hflt]
            omega
          · exact ih_none hnone V hV hVp
        · nlinarith
    · simp only [hp, ↓reduceIte]
      obtain ⟨ih_some, ih_none, ih_t⟩ := ih (startIdx + 1)
      refine ⟨fun idx U' reps hEq ↦ ?_, fun hnone V hV hVp ↦ ?_, ?_⟩
      · obtain ⟨k, hk, hidx, hget, hp', hsz', hrep', h2'⟩ := ih_some idx U' reps hEq
        exact ⟨k + 1, by simp; omega, by omega, by simpa using hget, hp', hsz', hrep', h2'⟩
      · rw [List.mem_cons] at hV
        rcases hV with rfl | hV
        · exact absurd hVp hp
        · exact ih_none hnone V hV hVp
      · nlinarith

/-- Exact specification and time bound of `collectSharedM`. -/
theorem collectSharedM_spec (deg : ℕ) (repsL repsR : Array (Option ℕ)) :
    let sh := (collectSharedM deg repsL repsR).ret
    sh.length ≤ deg ∧
    (∀ t ∈ sh, t.1 < deg ∧ optAt repsL t.1 = some t.2.1 ∧ optAt repsR t.1 = some t.2.2) ∧
    (∀ i, i < deg → ∀ yL yR, optAt repsL i = some yL → optAt repsR i = some yR →
      (i, yL, yR) ∈ sh) ∧
    (∀ a b (ha : a < sh.length) (hb : b < sh.length), a < b → (sh[a]'ha).1 < (sh[b]'hb).1) ∧
    (collectSharedM deg repsL repsR).time ≤ 2 * deg + 1 := by
  let P : ℕ → List (ℕ × ℕ × ℕ) → Prop := fun m rev ↦
    rev.length ≤ m ∧
    (∀ t ∈ rev, t.1 < m ∧ optAt repsL t.1 = some t.2.1 ∧ optAt repsR t.1 = some t.2.2) ∧
    (∀ i, i < m → ∀ yL yR, optAt repsL i = some yL → optAt repsR i = some yR →
      (i, yL, yR) ∈ rev) ∧
    (∀ a b (ha : a < rev.length) (hb : b < rev.length), a < b → (rev[b]'hb).1 < (rev[a]'ha).1)
  have hP0 : P 0 [] := ⟨Nat.zero_le _, (fun _ h ↦ by cases h), (fun _ h ↦ by omega),
    (fun _ _ ha ↦ by simp at ha)⟩
  have hscan := scanRangeM_time_le
    (fun i acc ↦
      match optAt repsL i, optAt repsR i with
      | some yL, some yR => pure ((i, yL, yR) :: acc)
      | _, _ => pure acc)
    P (fun _ ↦ 0) 0 deg [] hP0 fun k acc _ hk hPk ↦ by
      simp only [Nat.zero_add] at hk
      cases hL : optAt repsL k with
      | none =>
        dsimp only
        refine ⟨⟨by simp only [Cslib.Algorithms.Lean.TimeM.ret_pure]; omega,
          fun t ht ↦ ?_, fun i hi yL yR hiL hiR ↦ ?_, hPk.2.2.2⟩, Nat.le_refl 0⟩
        · obtain ⟨h1, h2, h3⟩ := hPk.2.1 t ht; exact ⟨by omega, h2, h3⟩
        · by_cases hik : i = k
          · subst hik; rw [hL] at hiL; cases hiL
          · exact hPk.2.2.1 i (by omega) yL yR hiL hiR
      | some yL0 =>
        cases hR : optAt repsR k with
        | none =>
          dsimp only
          refine ⟨⟨by simp only [Cslib.Algorithms.Lean.TimeM.ret_pure]; omega,
            fun t ht ↦ ?_, fun i hi yL yR hiL hiR ↦ ?_, hPk.2.2.2⟩, Nat.le_refl 0⟩
          · obtain ⟨h1, h2, h3⟩ := hPk.2.1 t ht; exact ⟨by omega, h2, h3⟩
          · by_cases hik : i = k
            · subst hik; rw [hR] at hiR; cases hiR
            · exact hPk.2.2.1 i (by omega) yL yR hiL hiR
        | some yR0 =>
          dsimp only
          refine ⟨⟨by simp only [List.length_cons, Cslib.Algorithms.Lean.TimeM.ret_pure]; omega,
            fun t ht ↦ ?_, fun i hi yL yR hiL hiR ↦ ?_, fun a b ha hb hab ↦ ?_⟩,
            by simp⟩
          · simp only [List.mem_cons, Cslib.Algorithms.Lean.TimeM.ret_pure] at ht
            rcases ht with rfl | ht
            · exact ⟨by omega, hL, hR⟩
            · obtain ⟨h1, h2, h3⟩ := hPk.2.1 t ht; exact ⟨by omega, h2, h3⟩
          · simp only [List.mem_cons, Cslib.Algorithms.Lean.TimeM.ret_pure]
            by_cases hik : i = k
            · subst hik
              rw [hL] at hiL; rw [hR] at hiR
              cases hiL; cases hiR; exact Or.inl rfl
            · exact Or.inr (hPk.2.2.1 i (by omega) yL yR hiL hiR)
          · simp only [Cslib.Algorithms.Lean.TimeM.ret_pure] at ha hb ⊢
            cases a with
            | zero =>
              cases b with
              | zero => omega
              | succ b' =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                exact (hPk.2.1 _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hb))).1
            | succ a' =>
              cases b with
              | zero => omega
              | succ b' =>
                simp only [List.getElem_cons_succ]
                exact hPk.2.2.2 a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
                  (by omega)
  rw [collectSharedM]
  simp only [Nat.zero_add, add_zero, Cslib.Algorithms.Lean.TimeM.ret_bind,
    Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.ret_pure,
    Cslib.Algorithms.Lean.TimeM.time_pure, stepTicks_time] at hscan ⊢
  have hzero : ((List.range deg).map fun _ ↦ (0 : ℕ)).sum = 0 := by simp
  have hrev_inc : ∀ (l : List (ℕ × ℕ × ℕ)),
      (∀ a b (ha : a < l.length) (hb : b < l.length), a < b → (l[b]'hb).1 < (l[a]'ha).1) →
      ∀ a b (ha : a < l.reverse.length) (hb : b < l.reverse.length),
        a < b → (l.reverse[a]'ha).1 < (l.reverse[b]'hb).1 := fun l hdec a b ha hb hab ↦ by
    rw [List.getElem_reverse, List.getElem_reverse]
    have ha' : a < l.length := by simpa using ha
    have hb' : b < l.length := by simpa using hb
    exact hdec (l.length - 1 - b) (l.length - 1 - a) (by omega) (by omega) (by omega)
  refine ⟨by rw [List.length_reverse]; exact hscan.1.1,
    fun t ht ↦ hscan.1.2.1 t (List.mem_reverse.mp ht),
    fun i hi yL yR hL hR ↦ List.mem_reverse.mpr (hscan.1.2.2.1 i hi yL yR hL hR),
    hrev_inc _ hscan.1.2.2.2, ?_⟩
  have ht := hscan.2
  rw [hzero] at ht
  have hlen := hscan.1.1
  omega

/-- Unfolding equation for `buildPNodeChildM`. -/
theorem buildPNodeChildM_eq (midIdx : ℕ) (mid : PyramidNode) (μ : PQTree ℕ)
    (candsL candsR : List PyramidNode) :
    buildPNodeChildM midIdx mid μ candsL candsR =
      (do
        let deg := μ.children.length
        let childIdx ← childIndexArrayM mid.numLeaves μ
        let resL ← findHittingChildM true midIdx deg childIdx 0 candsL
        match resL with
        | Option.none => pure (some Option.none)
        | some (lIdx, UL, repsL) => do
          let resR ← findHittingChildM false midIdx deg childIdx 0 candsR
          match resR with
          | Option.none => pure (some Option.none)
          | some (rIdx, UR, repsR) => do
            let shared ← collectSharedM deg repsL repsR
            let kμ := shared.length
            if kμ < 2 then
              pure (some Option.none)
            else do
              let _ ← stepTicks (3 * kμ + 1)
              let leftMap : Array ℕ := (shared.map fun t ↦ t.2.1).toArray
              let rightMap : Array ℕ := (shared.map fun t ↦ t.2.2).toArray
              let midChildIdx : Array ℕ := (shared.map fun t ↦ t.1).toArray
              let projL ← projMapFinM UL.numLeaves kμ leftMap UL.tree
              let projR ← projMapFinM UR.numLeaves kμ rightMap UR.tree
              let inter ← pqIntersectFinM projL projR
              if inter.isNull then
                pure Option.none
              else do
                let treeNat ← inter.mapM Fin.val
                pure (some (some {
                  numLeaves := kμ
                  tree := treeNat
                  leftParentIdx := lIdx
                  rightParentIdx := rIdx
                  leftMap := leftMap
                  rightMap := rightMap
                  originMidIdx := midIdx
                  originPNode := μ
                  midChildIdx := midChildIdx
                }))) := by rfl

/-- Unfolding equation for `buildNodesForMidM`. -/
theorem buildNodesForMidM_eq (midIdx : ℕ) (mid : PyramidNode)
    (candsL candsR acc : List PyramidNode) :
    buildNodesForMidM midIdx mid candsL candsR acc =
      (do
        let p3s ← mid.tree.pNodes3M
        foldOptMTime
          (fun μ cur ↦ do
            let r ← buildPNodeChildM midIdx mid μ candsL candsR
            match r with
            | Option.none => pure Option.none
            | some Option.none => pure (some cur)
            | some (some node) => pure (some (node :: cur)))
          p3s acc) := by rfl

/-- Unfolding equation for `buildCellM` on `[]`. -/
theorem buildCellM_nil (candsL candsR : List PyramidNode) (midIdx : ℕ) (acc : List PyramidNode) :
    buildCellM candsL candsR midIdx [] acc = pure (some acc) := by rfl

/-- Unfolding equation for `buildCellM` on `mid :: rest`. -/
theorem buildCellM_cons (candsL candsR : List PyramidNode) (midIdx : ℕ) (mid : PyramidNode)
    (rest acc : List PyramidNode) :
    buildCellM candsL candsR midIdx (mid :: rest) acc =
      (do
        let _ ← stepTick
        let res ← buildNodesForMidM midIdx mid candsL candsR acc
        match res with
        | Option.none => pure Option.none
        | some acc₁ => buildCellM candsL candsR (midIdx + 1) rest acc₁) := by rfl

end Papers.arxiv_2502_16621

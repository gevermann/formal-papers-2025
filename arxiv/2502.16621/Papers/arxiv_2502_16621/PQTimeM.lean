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

public import Papers.arxiv_2502_16621.PQIntersect

import Mathlib.Tactic.Linarith

/-!
# `TimeM ℕ`-Tracked PQ-Tree Operations

This module provides explicit `Cslib.Algorithms.Lean.TimeM ℕ`-tracked implementations of all core
PQ-tree primitives used by the quadratic simultaneous PQ-ordering solver:

* `PQTree.projM`, `PQTree.canonicalizeM` (`O(|T|)` time).
* `PQTree.countLeavesM`, `pqReduceAuxM`, `pqReduceM` (`O(|T|)` time).
* `buildMaskM` (`O(m + |C|)` `Array Bool` lookup table for `Fin m`).
* `pqIntersectFinM` (`O((m + 1)^2)` time PQ-tree intersection on `Fin m`).
-/

public section

namespace Papers.arxiv_2502_16621

/-- Helper: mapping `fun c ↦ f c.1` over `cs.attach` equals `cs.map f`. -/
private theorem map_attach_val_comp {α β : Type*} (cs : List α) (f : α → β) :
    cs.attach.map (fun c : {x // x ∈ cs} ↦ f c.1) = cs.map f := by
  have h1 : (fun c : {x // x ∈ cs} ↦ f c.1) = f ∘ Subtype.val := rfl
  rw [h1, ← List.map_map]
  simp

/-- Helper: sum over `cs.attach` bounded by a linear combination of `nodeCount` sum. -/
private theorem sum_attach_le {α : Type} (cs : List (PQTree α)) (f : PQTree α → ℕ) (A B : ℕ)
    (h : ∀ c ∈ cs, f c + A ≤ B * c.nodeCount) :
    (cs.attach.map fun c : {c // c ∈ cs} ↦ f c.1).sum + A * cs.length ≤
      B * (cs.map PQTree.nodeCount).sum := by
  rw [map_attach_val_comp]
  induction cs with
  | nil => simp
  | cons a as ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- `TimeM ℕ`-tracked projection `PQTree.projM` charging `1` tick per node visited. -/
def PQTree.projM {α : Type} (p : α → Bool) : PQTree α → Cslib.Algorithms.Lean.TimeM ℕ (PQTree α)
  | .null => do let _ ← stepTick; pure .null
  | .empty => do let _ ← stepTick; pure .empty
  | .leaf x => do let _ ← stepTick; pure (if p x then .leaf x else .empty)
  | .pNode cs => do
    let _ ← stepTick
    let mapped ← mapMTime (fun c : {c // c ∈ cs} ↦ PQTree.projM p c.1) cs.attach
    let kept := mapped.filter fun t ↦ !t.isEmptyOrNull
    let _ ← stepTicks kept.length
    pure (mkP kept)
  | .qNode cs => do
    let _ ← stepTick
    let mapped ← mapMTime (fun c : {c // c ∈ cs} ↦ PQTree.projM p c.1) cs.attach
    let kept := mapped.filter fun t ↦ !t.isEmptyOrNull
    let _ ← stepTicks kept.length
    pure (mkQ kept)
termination_by T => sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem c.2
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- `PQTree.projM` returns the exact tree `T.proj p`. -/
theorem PQTree.projM_ret {α : Type} (p : α → Bool) (T : PQTree α) :
    (T.projM p).ret = T.proj p := by
  match T with
  | .null => rw [PQTree.projM, PQTree.proj_null]; rfl
  | .empty => rw [PQTree.projM, PQTree.proj_empty]; rfl
  | .leaf x => rw [PQTree.projM, PQTree.proj_leaf]; rfl
  | .pNode cs =>
    rw [PQTree.projM, PQTree.proj_pNode]
    simp only [mapMTime_ret, Cslib.Algorithms.Lean.TimeM.ret_bind,
      Cslib.Algorithms.Lean.TimeM.ret_pure]
    have hmap : cs.attach.map (fun c : {c // c ∈ cs} ↦ (c.1.projM p).ret) =
        cs.map (PQTree.proj p) := by
      rw [List.map_congr_left (g := fun c : {c // c ∈ cs} ↦ c.1.proj p)
        fun c _ ↦ PQTree.projM_ret p c.1, map_attach_val_comp]
    rw [hmap]
  | .qNode cs =>
    rw [PQTree.projM, PQTree.proj_qNode]
    simp only [mapMTime_ret, Cslib.Algorithms.Lean.TimeM.ret_bind,
      Cslib.Algorithms.Lean.TimeM.ret_pure]
    have hmap : cs.attach.map (fun c : {c // c ∈ cs} ↦ (c.1.projM p).ret) =
        cs.map (PQTree.proj p) := by
      rw [List.map_congr_left (g := fun c : {c // c ∈ cs} ↦ c.1.proj p)
        fun c _ ↦ PQTree.projM_ret p c.1, map_attach_val_comp]
    rw [hmap]
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem c.2
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- `PQTree.projM` runs in linear time `≤ 4 * T.nodeCount`. -/
theorem PQTree.projM_time_le {α : Type} (p : α → Bool) (T : PQTree α) :
    (T.projM p).time + 2 ≤ 4 * T.nodeCount := by
  match T with
  | .null => simp [PQTree.projM]
  | .empty => simp [PQTree.projM]
  | .leaf x => simp [PQTree.projM]
  | .pNode cs =>
    rw [PQTree.projM, PQTree.nodeCount_pNode]
    simp only [mapMTime_time, mapMTime_ret, List.length_attach,
      Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_pure, stepTick_time,
      stepTicks_time]
    have hflt : ((cs.attach.map fun c : {c // c ∈ cs} ↦ (c.1.projM p).ret).filter
        fun t ↦ !t.isEmptyOrNull).length ≤ cs.length := by
      calc _ ≤ (cs.attach.map fun c : {c // c ∈ cs} ↦ (c.1.projM p).ret).length :=
            List.length_filter_le _ _
        _ = cs.length := by rw [List.length_map, List.length_attach]
    have hrec := sum_attach_le cs (fun c ↦ (c.projM p).time) 2 4
      fun c hc ↦ PQTree.projM_time_le p c
    omega
  | .qNode cs =>
    rw [PQTree.projM, PQTree.nodeCount_qNode]
    simp only [mapMTime_time, mapMTime_ret, List.length_attach,
      Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_pure, stepTick_time,
      stepTicks_time]
    have hflt : ((cs.attach.map fun c : {c // c ∈ cs} ↦ (c.1.projM p).ret).filter
        fun t ↦ !t.isEmptyOrNull).length ≤ cs.length := by
      calc _ ≤ (cs.attach.map fun c : {c // c ∈ cs} ↦ (c.1.projM p).ret).length :=
            List.length_filter_le _ _
        _ = cs.length := by rw [List.length_map, List.length_attach]
    have hrec := sum_attach_le cs (fun c ↦ (c.projM p).time) 2 4
      fun c hc ↦ PQTree.projM_time_le p c
    omega
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- `TimeM ℕ`-tracked canonicalization `PQTree.canonicalizeM`. -/
def PQTree.canonicalizeM {α : Type} (T : PQTree α) :
    Cslib.Algorithms.Lean.TimeM ℕ (PQTree α) :=
  T.projM (fun _ ↦ true)

/-- `PQTree.canonicalizeM` returns `T.canonicalize`. -/
theorem PQTree.canonicalizeM_ret {α : Type} (T : PQTree α) :
    T.canonicalizeM.ret = T.canonicalize := by
  rw [PQTree.canonicalizeM, PQTree.projM_ret, PQTree.canonicalize_eq_proj_true]

/-- `PQTree.canonicalizeM` runs in linear time `≤ 4 * T.nodeCount`. -/
theorem PQTree.canonicalizeM_time_le {α : Type} (T : PQTree α) :
    T.canonicalizeM.time ≤ 4 * T.nodeCount := by
  have := PQTree.projM_time_le (fun _ ↦ true) T
  exact Nat.le_of_add_right_le this

/-- `TimeM ℕ`-tracked leaf counting `PQTree.countLeavesM`. -/
def PQTree.countLeavesM {α : Type} (p : α → Bool) :
    PQTree α → Cslib.Algorithms.Lean.TimeM ℕ (ℕ × ℕ)
  | .null => do let _ ← stepTick; pure (0, 0)
  | .empty => do let _ ← stepTick; pure (0, 0)
  | .leaf x => do let _ ← stepTick; pure (if p x then 1 else 0, 1)
  | .pNode cs => do
    let _ ← stepTick
    let rs ← mapMTime (fun c : {c // c ∈ cs} ↦ PQTree.countLeavesM p c.1) cs.attach
    pure ((rs.map Prod.fst).sum, (rs.map Prod.snd).sum)
  | .qNode cs => do
    let _ ← stepTick
    let rs ← mapMTime (fun c : {c // c ∈ cs} ↦ PQTree.countLeavesM p c.1) cs.attach
    pure ((rs.map Prod.fst).sum, (rs.map Prod.snd).sum)
termination_by T => sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem c.2
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- `PQTree.countLeavesM` returns `T.countLeaves p`. -/
theorem PQTree.countLeavesM_ret {α : Type} (p : α → Bool) (T : PQTree α) :
    (T.countLeavesM p).ret = T.countLeaves p := by
  rw [PQTree.countLeaves_eq]
  match T with
  | .null => rw [PQTree.countLeavesM, PQTree.leavesList_null]; rfl
  | .empty => rw [PQTree.countLeavesM, PQTree.leavesList_empty]; rfl
  | .leaf x =>
    rw [PQTree.countLeavesM, PQTree.leavesList_leaf]
    cases hpx : p x <;> simp [hpx]
  | .pNode cs =>
    rw [PQTree.countLeavesM, PQTree.leavesList_pNode]
    simp only [mapMTime_ret, List.map_map, List.filter_flatMap, List.length_flatMap,
      Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.ret_pure]
    have h1 : cs.attach.map (Prod.fst ∘ fun c : {c // c ∈ cs} ↦ (c.1.countLeavesM p).ret) =
        cs.map (fun c ↦ (c.leavesList.filter p).length) := by
      rw [List.map_congr_left (g := fun c : {c // c ∈ cs} ↦ (c.1.leavesList.filter p).length)
        fun c _ ↦ by
          simp only [Function.comp_apply, PQTree.countLeavesM_ret p c.1, PQTree.countLeaves_eq]]
      exact map_attach_val_comp cs (fun c ↦ (c.leavesList.filter p).length)
    have h2 : cs.attach.map (Prod.snd ∘ fun c : {c // c ∈ cs} ↦ (c.1.countLeavesM p).ret) =
        cs.map (fun c ↦ c.leavesList.length) := by
      rw [List.map_congr_left (g := fun c : {c // c ∈ cs} ↦ c.1.leavesList.length)
        fun c _ ↦ by
          simp only [Function.comp_apply, PQTree.countLeavesM_ret p c.1, PQTree.countLeaves_eq]]
      exact map_attach_val_comp cs (fun c ↦ c.leavesList.length)
    rw [h1, h2]
  | .qNode cs =>
    rw [PQTree.countLeavesM, PQTree.leavesList_qNode]
    simp only [mapMTime_ret, List.map_map, List.filter_flatMap, List.length_flatMap,
      Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.ret_pure]
    have h1 : cs.attach.map (Prod.fst ∘ fun c : {c // c ∈ cs} ↦ (c.1.countLeavesM p).ret) =
        cs.map (fun c ↦ (c.leavesList.filter p).length) := by
      rw [List.map_congr_left (g := fun c : {c // c ∈ cs} ↦ (c.1.leavesList.filter p).length)
        fun c _ ↦ by
          simp only [Function.comp_apply, PQTree.countLeavesM_ret p c.1, PQTree.countLeaves_eq]]
      exact map_attach_val_comp cs (fun c ↦ (c.leavesList.filter p).length)
    have h2 : cs.attach.map (Prod.snd ∘ fun c : {c // c ∈ cs} ↦ (c.1.countLeavesM p).ret) =
        cs.map (fun c ↦ c.leavesList.length) := by
      rw [List.map_congr_left (g := fun c : {c // c ∈ cs} ↦ c.1.leavesList.length)
        fun c _ ↦ by
          simp only [Function.comp_apply, PQTree.countLeavesM_ret p c.1, PQTree.countLeaves_eq]]
      exact map_attach_val_comp cs (fun c ↦ c.leavesList.length)
    rw [h1, h2]
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem c.2
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- `PQTree.countLeavesM` runs in time `≤ 2 * T.nodeCount`. -/
theorem PQTree.countLeavesM_time_le {α : Type} (p : α → Bool) (T : PQTree α) :
    (T.countLeavesM p).time + 1 ≤ 2 * T.nodeCount := by
  match T with
  | .null => simp [PQTree.countLeavesM]
  | .empty => simp [PQTree.countLeavesM]
  | .leaf x => simp [PQTree.countLeavesM]
  | .pNode cs =>
    rw [PQTree.countLeavesM, PQTree.nodeCount_pNode]
    simp only [mapMTime_time, List.length_attach, Cslib.Algorithms.Lean.TimeM.time_bind,
      Cslib.Algorithms.Lean.TimeM.time_pure, stepTick_time]
    have hrec := sum_attach_le cs (fun c ↦ (c.countLeavesM p).time) 1 2
      fun c hc ↦ PQTree.countLeavesM_time_le p c
    omega
  | .qNode cs =>
    rw [PQTree.countLeavesM, PQTree.nodeCount_qNode]
    simp only [mapMTime_time, List.length_attach, Cslib.Algorithms.Lean.TimeM.time_bind,
      Cslib.Algorithms.Lean.TimeM.time_pure, stepTick_time]
    have hrec := sum_attach_le cs (fun c ↦ (c.countLeavesM p).time) 1 2
      fun c hc ↦ PQTree.countLeavesM_time_le p c
    omega
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- `TimeM ℕ`-tracked single-pass Booth–Lueker recursion `pqReduceAuxM`, charging linear time
in each node's degree (`O(deg + 1)` ticks for the local P/Q-node dispatch). -/
def pqReduceAuxM {α : Type} (p : α → Bool) (totalS : ℕ) :
    PQTree α → Cslib.Algorithms.Lean.TimeM ℕ (ℕ × ℕ × ReduceRes α)
  | .null => do let _ ← stepTick; pure (0, 0, .fail)
  | .empty => do let _ ← stepTick; pure (0, 0, .empty .empty)
  | .leaf x => do
    let _ ← stepTick
    pure (if p x then (1, 1, .full (.leaf x)) else (0, 1, .empty (.leaf x)))
  | .pNode cs => do
    let _ ← stepTick
    let childOut ← mapMTime (fun c : {c // c ∈ cs} ↦ pqReduceAuxM p totalS c.1) cs.attach
    let cntS := (childOut.map Prod.fst).sum
    let cntAll := (childOut.map fun r ↦ r.2.1).sum
    let rs := childOut.map fun r ↦ r.2.2
    let _ ← stepTicks (4 * cs.length + 1)
    pure (cntS, cntAll, pqReduceAuxPNode cs cntS cntAll totalS rs)
  | .qNode cs => do
    let _ ← stepTick
    let childOut ← mapMTime (fun c : {c // c ∈ cs} ↦ pqReduceAuxM p totalS c.1) cs.attach
    let cntS := (childOut.map Prod.fst).sum
    let cntAll := (childOut.map fun r ↦ r.2.1).sum
    let rs := childOut.map fun r ↦ r.2.2
    let _ ← stepTicks (4 * cs.length + 1)
    pure (cntS, cntAll, pqReduceAuxQNode cs cntS cntAll totalS rs)
termination_by T => sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem c.2
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- `pqReduceAuxM` matches `pqReduceAux` on every canonical subtree `T`. -/
theorem pqReduceAuxM_ret {α : Type} (p : α → Bool) (totalS : ℕ) {T : PQTree α}
    (hsub : T.IsCanonicalSubtree) :
    (pqReduceAuxM p totalS T).ret = pqReduceAux p totalS T := by
  match T with
  | .null => exact absurd hsub PQTree.not_isCanonicalSubtree_null
  | .empty => exact absurd hsub PQTree.not_isCanonicalSubtree_empty
  | .leaf x =>
    rw [pqReduceAuxM, pqReduceAux_leaf]
    rfl
  | .pNode cs =>
    rw [PQTree.isCanonicalSubtree_pNode] at hsub
    have hmap : cs.attach.map (fun c : {c // c ∈ cs} ↦ (pqReduceAuxM p totalS c.1).ret) =
        cs.map (pqReduceAux p totalS) := by
      rw [List.map_congr_left (g := fun c : {c // c ∈ cs} ↦ pqReduceAux p totalS c.1)
        fun c _ ↦ pqReduceAuxM_ret p totalS (hsub.2 c.1 c.2), map_attach_val_comp]
    have hcnts := pqReduceAux_counts p totalS (.pNode cs)
    have h22 := pqReduceAux_pNode p totalS cs
    have hsum1 : ((cs.map (pqReduceAux p totalS)).map Prod.fst).sum =
        ((PQTree.pNode cs).leavesList.filter p).length := by
      rw [PQTree.leavesList_pNode, List.map_map, List.filter_flatMap, List.length_flatMap]
      exact congrArg List.sum (List.map_congr_left fun c _ ↦ (pqReduceAux_counts p totalS c).1)
    have hsum2 : ((cs.map (pqReduceAux p totalS)).map fun r ↦ r.2.1).sum =
        (PQTree.pNode cs).leavesList.length := by
      rw [PQTree.leavesList_pNode, List.map_map, List.length_flatMap]
      exact congrArg List.sum (List.map_congr_left fun c _ ↦ (pqReduceAux_counts p totalS c).2)
    rw [pqReduceAuxM]
    simp only [mapMTime_ret, hmap, Cslib.Algorithms.Lean.TimeM.ret_bind,
      Cslib.Algorithms.Lean.TimeM.ret_pure]
    refine Prod.ext (by rw [hcnts.1, hsum1]) (Prod.ext (by rw [hcnts.2, hsum2]) h22.symm)
  | .qNode cs =>
    rw [PQTree.isCanonicalSubtree_qNode] at hsub
    have hmap : cs.attach.map (fun c : {c // c ∈ cs} ↦ (pqReduceAuxM p totalS c.1).ret) =
        cs.map (pqReduceAux p totalS) := by
      rw [List.map_congr_left (g := fun c : {c // c ∈ cs} ↦ pqReduceAux p totalS c.1)
        fun c _ ↦ pqReduceAuxM_ret p totalS (hsub.2 c.1 c.2), map_attach_val_comp]
    have hcnts := pqReduceAux_counts p totalS (.qNode cs)
    have h22 := pqReduceAux_qNode p totalS cs
    have hsum1 : ((cs.map (pqReduceAux p totalS)).map Prod.fst).sum =
        ((PQTree.qNode cs).leavesList.filter p).length := by
      rw [PQTree.leavesList_qNode, List.map_map, List.filter_flatMap, List.length_flatMap]
      exact congrArg List.sum (List.map_congr_left fun c _ ↦ (pqReduceAux_counts p totalS c).1)
    have hsum2 : ((cs.map (pqReduceAux p totalS)).map fun r ↦ r.2.1).sum =
        (PQTree.qNode cs).leavesList.length := by
      rw [PQTree.leavesList_qNode, List.map_map, List.length_flatMap]
      exact congrArg List.sum (List.map_congr_left fun c _ ↦ (pqReduceAux_counts p totalS c).2)
    rw [pqReduceAuxM]
    simp only [mapMTime_ret, hmap, Cslib.Algorithms.Lean.TimeM.ret_bind,
      Cslib.Algorithms.Lean.TimeM.ret_pure]
    refine Prod.ext (by rw [hcnts.1, hsum1]) (Prod.ext (by rw [hcnts.2, hsum2]) h22.symm)
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem c.2
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- `pqReduceAuxM` runs in linear time `time + 5 ≤ 10 * T.nodeCount`. -/
theorem pqReduceAuxM_time_le {α : Type} (p : α → Bool) (totalS : ℕ) (T : PQTree α) :
    (pqReduceAuxM p totalS T).time + 5 ≤ 10 * T.nodeCount := by
  match T with
  | .null => simp [pqReduceAuxM]
  | .empty => simp [pqReduceAuxM]
  | .leaf x => simp [pqReduceAuxM]
  | .pNode cs =>
    rw [pqReduceAuxM, PQTree.nodeCount_pNode]
    simp only [mapMTime_time, List.length_attach, Cslib.Algorithms.Lean.TimeM.time_bind,
      Cslib.Algorithms.Lean.TimeM.time_pure, stepTick_time, stepTicks_time]
    have hrec := sum_attach_le cs (fun c ↦ (pqReduceAuxM p totalS c).time) 5 10
      fun c hc ↦ pqReduceAuxM_time_le p totalS c
    omega
  | .qNode cs =>
    rw [pqReduceAuxM, PQTree.nodeCount_qNode]
    simp only [mapMTime_time, List.length_attach, Cslib.Algorithms.Lean.TimeM.time_bind,
      Cslib.Algorithms.Lean.TimeM.time_pure, stepTick_time, stepTicks_time]
    have hrec := sum_attach_le cs (fun c ↦ (pqReduceAuxM p totalS c).time) 5 10
      fun c hc ↦ pqReduceAuxM_time_le p totalS c
    omega
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Exposed check for `.null` or `.empty`. -/
@[expose] def pqIsEmptyOrNull {α : Type*} : PQTree α → Bool
  | .null => true
  | .empty => true
  | _ => false

/-- `TimeM ℕ`-tracked Booth–Lueker consecutivity reduction `pqReduceM`. -/
def pqReduceM {α : Type} (p : α → Bool) (T : PQTree α) :
    Cslib.Algorithms.Lean.TimeM ℕ (PQTree α) :=
  if pqIsEmptyOrNull T then do
    let _ ← stepTick
    pure T
  else do
    let cnt ← T.countLeavesM p
    let totalS := cnt.1
    if totalS ≤ 1 then
      pure T
    else
      let res ← pqReduceAuxM p totalS T
      pure (match res.2.2 with
        | .empty t => t
        | .full t => t
        | .done t => t
        | .partial_ cs => mkQ cs
        | .fail => .null)

/-- `pqReduceM` returns `pqReduce p T` on every canonical PQ-tree `T`. -/
theorem pqReduceM_ret {α : Type} (p : α → Bool) {T : PQTree α} (hcan : T.IsCanonical) :
    (pqReduceM p T).ret = pqReduce p T := by
  rw [PQTree.isCanonical_iff] at hcan
  rcases hcan.2 with rfl | rfl | hsub
  · rw [pqReduceM, pqReduce_eq]; rfl
  · rw [pqReduceM, pqReduce_eq]; rfl
  · have hstep : ∀ (U : PQTree α), U.IsCanonicalSubtree →
        (do
          let cnt ← U.countLeavesM p
          let totalS := cnt.1
          if totalS ≤ 1 then pure U
          else do
            let res ← pqReduceAuxM p totalS U
            pure (match res.2.2 with
              | .empty t => t | .full t => t | .done t => t
              | .partial_ cs => mkQ cs | .fail => .null)).ret =
        (let totalS := (U.countLeaves p).1
         if totalS ≤ 1 then U
         else match (pqReduceAux p totalS U).2.2 with
           | .empty t => t | .full t => t | .done t => t
           | .partial_ cs => mkQ cs | .fail => .null) := by
      intro U hU
      simp only [PQTree.countLeavesM_ret, Cslib.Algorithms.Lean.TimeM.ret_bind]
      split_ifs
      · rfl
      · simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.ret_pure,
          pqReduceAuxM_ret p _ hU]
    cases T with
    | null => exact absurd hsub PQTree.not_isCanonicalSubtree_null
    | empty => exact absurd hsub PQTree.not_isCanonicalSubtree_empty
    | leaf x =>
      rw [pqReduceM, pqReduce_eq]
      simp only [pqIsEmptyOrNull, Bool.false_eq_true, ↓reduceIte]
      exact hstep (.leaf x) hsub
    | pNode cs =>
      rw [pqReduceM, pqReduce_eq]
      simp only [pqIsEmptyOrNull, Bool.false_eq_true, ↓reduceIte]
      exact hstep (.pNode cs) hsub
    | qNode cs =>
      rw [pqReduceM, pqReduce_eq]
      simp only [pqIsEmptyOrNull, Bool.false_eq_true, ↓reduceIte]
      exact hstep (.qNode cs) hsub

/-- `pqReduceM` runs in linear time `≤ 12 * T.nodeCount`. -/
theorem pqReduceM_time_le {α : Type} (p : α → Bool) (T : PQTree α) :
    (pqReduceM p T).time ≤ 12 * T.nodeCount := by
  unfold pqReduceM
  split_ifs with he
  · simp only [add_zero, Cslib.Algorithms.Lean.TimeM.time_bind,
    Cslib.Algorithms.Lean.TimeM.time_pure, stepTick_time]
    cases T <;> simp <;> omega
  · simp only [Cslib.Algorithms.Lean.TimeM.time_bind]
    have h1 := PQTree.countLeavesM_time_le p T
    split_ifs with hle
    · simp only [Cslib.Algorithms.Lean.TimeM.time_pure, add_zero]; omega
    · have h2 := pqReduceAuxM_time_le p (T.countLeavesM p).ret.1 T
      simp only [Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_pure,
        add_zero]
      omega

/-- Build an `O(1)`-lookup boolean membership mask `Array Bool` of length `m` for `C : List (Fin m)`
in `m + C.length` ticks. -/
def buildMaskM (m : ℕ) (C : List (Fin m)) : Cslib.Algorithms.Lean.TimeM ℕ (Array Bool) := do
  let _ ← stepTicks m
  let rec go (arr : Array Bool) : List (Fin m) → Cslib.Algorithms.Lean.TimeM ℕ (Array Bool)
    | [] => pure arr
    | x :: xs => do
      let _ ← stepTick
      go (arr.set! x.1 true) xs
  go (Array.replicate m false) C

/-- Helper specification for `buildMaskM.go`. -/
private theorem buildMaskM_go_spec (m : ℕ) (arr : Array Bool) (hsz : arr.size = m)
    (C : List (Fin m)) :
    (buildMaskM.go m arr C).ret.size = m ∧
    (∀ x : Fin m, ((buildMaskM.go m arr C).ret[x.1]?).getD false =
      ((arr[x.1]?).getD false || decide (x ∈ C))) ∧
    (buildMaskM.go m arr C).time = C.length := by
  induction C generalizing arr with
  | nil =>
    refine ⟨hsz, fun x ↦ by simp [buildMaskM.go], by rfl⟩
  | cons a rest ih =>
    have hsz' : (arr.set! a.1 true).size = m := by
      rw [Array.size_set!, hsz]
    obtain ⟨h1, h2, h3⟩ := ih (arr.set! a.1 true) hsz'
    refine ⟨h1, fun x ↦ ?_, ?_⟩
    · simp only [buildMaskM.go, Cslib.Algorithms.Lean.TimeM.ret_bind]
      rw [h2 x]
      have hset : ((arr.set! a.1 true)[x.1]?).getD false =
          (if x = a then true else (arr[x.1]?).getD false) := by
        have ha : a.1 < arr.size := by omega
        have hx : x.1 < arr.size := by omega
        rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · have hne : a.1 ≠ x.1 := fun h ↦ hxa (Fin.ext h.symm)
          simp [hxa, hne]
      rw [hset]
      by_cases hxa : x = a
      · subst hxa; simp
      · simp [hxa]
    · simp only [buildMaskM.go, List.length_cons, Cslib.Algorithms.Lean.TimeM.time_bind,
        stepTick_time]
      omega

/-- Exact membership semantics of `buildMaskM`. -/
theorem buildMaskM_getD (m : ℕ) (C : List (Fin m)) (x : Fin m) :
    ((buildMaskM m C).ret[x.1]?).getD false = decide (x ∈ C) := by
  unfold buildMaskM
  simp only [Cslib.Algorithms.Lean.TimeM.ret_bind]
  have h := (buildMaskM_go_spec m (Array.replicate m false) (Array.size_replicate) C).2.1 x
  rw [h]
  simp [x.isLt]

/-- Exact time cost of `buildMaskM`. -/
theorem buildMaskM_time (m : ℕ) (C : List (Fin m)) :
    (buildMaskM m C).time = m + C.length := by
  unfold buildMaskM
  simp only [Cslib.Algorithms.Lean.TimeM.time_bind, stepTicks_time]
  exact congrArg (m + ·)
    (buildMaskM_go_spec m (Array.replicate m false) (Array.size_replicate) C).2.2

/-- Fold `pqReduceM` over a list of `Fin m` subsets using `O(1)` array lookup masks. -/
def foldReduceFinM (m : ℕ) (Cs : List (List (Fin m))) (T : PQTree (Fin m)) :
    Cslib.Algorithms.Lean.TimeM ℕ (PQTree (Fin m)) :=
  match Cs with
  | [] => pure T
  | C :: rest => do
    let _ ← stepTick
    let mask ← buildMaskM m C
    let T' ← pqReduceM (fun x : Fin m ↦ (mask[x.1]?).getD false) T
    foldReduceFinM m rest T'

/-- `foldReduceFinM` returns the exact folded `pqReduce` tree on every canonical starting tree. -/
theorem foldReduceFinM_ret (m : ℕ) (Cs : List (List (Fin m))) {T : PQTree (Fin m)}
    (hcan : T.IsCanonical) :
    (foldReduceFinM m Cs T).ret =
      Cs.foldl (fun acc C ↦ pqReduce (fun x ↦ decide (x ∈ C)) acc) T := by
  induction Cs generalizing T with
  | nil => rfl
  | cons C rest ih =>
    rw [foldReduceFinM, List.foldl_cons]
    have hpred : (fun x : Fin m ↦ ((buildMaskM m C).ret[x.1]?).getD false) =
        fun x ↦ decide (x ∈ C) := funext fun x ↦ buildMaskM_getD m C x
    simp only [Cslib.Algorithms.Lean.TimeM.ret_bind]
    have hret1 : (pqReduceM (fun x : Fin m ↦ ((buildMaskM m C).ret[x.1]?).getD false) T).ret =
        pqReduce (fun x ↦ decide (x ∈ C)) T := by
      rw [pqReduceM_ret _ hcan, hpred]
    rw [ih (hret1 ▸ pqReduce_isCanonical _ hcan), hret1]

/-- `TimeM ℕ`-tracked constraint extraction `pqConstraintsM`, charging the sum of lengths of all
extracted constraints plus the node count. -/
def pqConstraintsM {α : Type} (T : PQTree α) :
    Cslib.Algorithms.Lean.TimeM ℕ (List (List α)) := do
  let Cs := T.constraints
  let _ ← stepTicks (T.nodeCount + (Cs.map List.length).sum)
  pure Cs

/-- `TimeM ℕ`-tracked PQ-tree intersection on `Fin m` (`O((m + 1)^2)` time). -/
def pqIntersectFinM {m : ℕ} (T₁ T₂ : PQTree (Fin m)) :
    Cslib.Algorithms.Lean.TimeM ℕ (PQTree (Fin m)) :=
  if T₁.isNull || T₂.isNull then do
    let _ ← stepTick
    pure .null
  else do
    let Cs ← pqConstraintsM T₂
    foldReduceFinM m Cs T₁

/-- `pqIntersectFinM` returns `pqIntersect T₁ T₂` whenever `T₁` is canonical. -/
theorem pqIntersectFinM_ret {m : ℕ} {T₁ T₂ : PQTree (Fin m)} (h1 : T₁.IsCanonical) :
    (pqIntersectFinM T₁ T₂).ret = pqIntersect T₁ T₂ := by
  rw [pqIntersectFinM, pqIntersect_eq]
  split_ifs with hnull
  · rfl
  · simp only [pqConstraintsM, Cslib.Algorithms.Lean.TimeM.ret_bind,
    Cslib.Algorithms.Lean.TimeM.ret_pure]
    exact foldReduceFinM_ret m T₂.constraints h1

/-- Helper: time bound of `foldReduceFinM` on a canonical starting tree with `≤ m` leaves. -/
private theorem foldReduceFinM_time_le (m : ℕ) (Cs : List (List (Fin m)))
    (hClen : ∀ C ∈ Cs, C.length ≤ m) {T : PQTree (Fin m)}
    (hcan : T.IsCanonical) (hTlen : T.leavesList.length ≤ m) :
    (foldReduceFinM m Cs T).time ≤ Cs.length * (26 * m + 13) := by
  induction Cs generalizing T with
  | nil => simp [foldReduceFinM]
  | cons C rest ih =>
    rw [foldReduceFinM]
    simp only [buildMaskM_time, List.length_cons, Cslib.Algorithms.Lean.TimeM.time_bind,
      stepTick_time]
    set p := fun x : Fin m ↦ ((buildMaskM m C).ret[x.1]?).getD false
    have hT'_ret : (pqReduceM p T).ret = pqReduce p T := pqReduceM_ret p hcan
    have hT'_can : (pqReduceM p T).ret.IsCanonical := hT'_ret ▸ pqReduce_isCanonical p hcan
    have hT'_len : (pqReduceM p T).ret.leavesList.length ≤ m := by
      rw [hT'_ret]
      by_cases hnull : pqReduce p T = .null
      · rw [hnull, PQTree.leavesList_null]; simp
      · rw [(pqReduce_leavesList_perm p hcan hnull).length_eq]; exact hTlen
    have hred_t : (pqReduceM p T).time ≤ 12 * (2 * m + 1) := by
      have h1 := pqReduceM_time_le p T
      have h2 := PQTree.nodeCount_le_of_isCanonical hcan
      omega
    have hC_le : C.length ≤ m := hClen C List.mem_cons_self
    have hrest_t := ih (fun D hD ↦ hClen D (List.mem_cons_of_mem _ hD)) hT'_can hT'_len
    calc
      1 + ((m + C.length) + ((pqReduceM p T).time + (foldReduceFinM m rest _).time))
        ≤ 1 + (m + m) + 12 * (2 * m + 1) + rest.length * (26 * m + 13) := by omega
      _ = (rest.length + 1) * (26 * m + 13) := by ring

/-- **Quadratic Time Bound for `pqIntersectFinM`**: intersecting two canonical PQ-trees on `Fin m`
takes `O((m + 1)^2)` time (`≤ 56 * (m + 1)^2`). -/
theorem pqIntersectFinM_time_le {m : ℕ} {T₁ T₂ : PQTree (Fin m)}
    (h1 : T₁.IsCanonical) (h2 : T₂.IsCanonical)
    (h1len : T₁.leavesList.length ≤ m) (h2len : T₂.leavesList.length ≤ m) :
    (pqIntersectFinM T₁ T₂).time ≤ 56 * (m + 1) ^ 2 := by
  have h2c := PQTree.isCanonical_iff T₂ |>.mp h2
  unfold pqIntersectFinM
  split_ifs with hnull
  · simp only [add_zero, Cslib.Algorithms.Lean.TimeM.time_bind,
    Cslib.Algorithms.Lean.TimeM.time_pure, stepTick_time]
    nlinarith
  · simp only [pqConstraintsM, add_zero, Cslib.Algorithms.Lean.TimeM.ret_bind,
    Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.ret_pure,
    Cslib.Algorithms.Lean.TimeM.time_pure, stepTicks_time]
    have hClen : ∀ C ∈ T₂.constraints, C.length ≤ m := fun C hC ↦
      (PQTree.constraints_elem_length_le h2c.1 hC).trans h2len
    have hCcnt : T₂.constraints.length ≤ 2 * m :=
      (PQTree.constraints_length_le h2).trans (by omega)
    have hsum_C : (T₂.constraints.map List.length).sum ≤ T₂.constraints.length * m := by
      have hgen : ∀ (Cs : List (List (Fin m))), (∀ C ∈ Cs, C.length ≤ m) →
          (Cs.map List.length).sum ≤ Cs.length * m := by
        intro Cs hCs
        induction Cs with
        | nil => simp
        | cons C rest ih =>
          have h1 := hCs C List.mem_cons_self
          have h2 := ih fun D hD ↦ hCs D (List.mem_cons_of_mem _ hD)
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
      exact hgen _ hClen
    have hnc2 : T₂.nodeCount ≤ 2 * m + 1 :=
      (PQTree.nodeCount_le_of_isCanonical h2).trans (by omega)
    have hfold := foldReduceFinM_time_le m T₂.constraints hClen h1 h1len
    have hmul1 : T₂.constraints.length * m ≤ 2 * m * m := Nat.mul_le_mul_right m hCcnt
    have hmul2 : T₂.constraints.length * (26 * m + 13) ≤ (2 * m) * (26 * m + 13) :=
      Nat.mul_le_mul_right _ hCcnt
    nlinarith

end Papers.arxiv_2502_16621

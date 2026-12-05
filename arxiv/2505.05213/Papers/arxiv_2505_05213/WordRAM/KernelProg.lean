module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Pål Grønås Drange, Erlend
   Haugen, "Overlapping Biclustering", arXiv:2505.05213, https://arxiv.org/abs/2505.05213.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05213.WordRAM.ReduceBridge
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Word-RAM Linear-Time Kernelization Program and Mathematical Map (`arXiv:2505.05213`, Theorem 1)

This module defines the Word-RAM linear-time kernelization routines (`kernelProg`) and the
corresponding mathematical kernel map `kernelMap : BipartiteInstance → BipartiteInstance`:

* `assignIdStep`, `emitNbrStep`, `emitVtxStep`, `writeTrivialNoProg`, `kernelCore`, `kernelProg`:
  the CSR compaction and output emission routines following `reduceProg`.
* `kernelProg_realizes`, `validHistory_kernelProg`: `Basis.exact` realization and `ValidHistory`
  certificates within `kernelWorkspace n twoM`.
* `keptLeftList`, `keptRightList`, `kernelReducedGraph`, `kernelMap`: Fin-indexed reduced graph
  and full kernelization map with exact equivalence (`kernelMap_equiv`) and size bounds
  (`kernelMap_bounds`).
-/

public section

namespace Papers.arxiv_2505_05213

open SimpleGraph
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ### CSR Compaction and Kernel Emission Subroutines -/

/-- Step assigning compact output vertex IDs `newId[baseV + idx] := cur` for vertices with
`keepVtx[baseV + idx] = 1`. -/
@[expose] def assignIdStep : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (((n, tm), baseV), (idx, cur)) => do
    let kv ← Memory.read (keepVtxBase n tm + (baseV + idx))
    if kv = 1 ∧ baseV + idx < n ∧ cur < n then
      Memory.write (newIdBase n tm + (baseV + idx)) cur
      pure (idx + 1, cur + 1)
    else
      pure (idx + 1, cur)

/-- Step scanning one CSR neighbor of a kept vertex and appending `newId[u]` to the output edge
array whenever `keepVtx[u] = 1`. -/
@[expose] def emitNbrStep : ((((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | ((((n, tm), n'), baseE), (j, edgeCur)) => do
    let u ← Memory.read (edgeBase n + baseE + j)
    if u < n ∧ n' ≤ n ∧ edgeCur < tm then
      let kv ← Memory.read (keepVtxBase n tm + u)
      if kv = 1 then
        let nu ← Memory.read (newIdBase n tm + u)
        Memory.write (outBase n tm + 6 + n' + edgeCur) nu
        pure (j + 1, edgeCur + 1)
      else
        pure (j + 1, edgeCur)
    else
      pure (j + 1, edgeCur)

/-- Step emitting the output CSR offset and filtered adjacency list for vertex `v`. -/
@[expose] def emitVtxStep : (((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (((n, tm), n'), (v, (vOut, edgeCur))) => do
    let kv ← Memory.read (keepVtxBase n tm + v)
    if kv = 1 ∧ v < n ∧ vOut < n' ∧ n' ≤ n ∧ edgeCur ≤ tm then
      Memory.write (outBase n tm + 5 + vOut) edgeCur
      let off0 ← Memory.read (offBase + v)
      let off1 ← Memory.read (offBase + (v + 1))
      if off0 ≤ off1 ∧ off1 ≤ tm then
        let (_, edgeCur') ←
          iterate emitNbrStep (((n, tm), n'), off0) (off1 - off0) (0, edgeCur)
        pure (v + 1, (vOut + 1, edgeCur'))
      else
        pure (v + 1, (vOut + 1, edgeCur))
    else
      pure (v + 1, (vOut, edgeCur))

/-- Emit the 15-word length-prefixed CSR encoding of `trivialNoInstance` (`P₄, 0`) at `base` and
return `base`. -/
@[expose] def writeTrivialNoProg (base : ℕ) : Memory.Prog ℕ := do
  Memory.write base 15
  Memory.write (base + 1) 2
  Memory.write (base + 2) 2
  Memory.write (base + 3) 0
  Memory.write (base + 4) 6
  Memory.write (base + 5) 0
  Memory.write (base + 6) 2
  Memory.write (base + 7) 3
  Memory.write (base + 8) 4
  Memory.write (base + 9) 6
  Memory.write (base + 10) 2
  Memory.write (base + 11) 3
  Memory.write (base + 12) 3
  Memory.write (base + 13) 0
  Memory.write (base + 14) 0
  Memory.write (base + 15) 1
  pure base

/-- Post-header body of `kernelProg` parameterized by `(((n₁, n₂), (k, tm)), kCap)`. -/
@[expose] def kernelCore : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) → Memory.Prog ℕ
  | (((n₁, n₂), (k, tm)), kCap) => do
    let n := n₁ + n₂
    let _ ← Memory.alloc (kernelScratch n tm)
    let (_, remCls) ← reduceProg ((n, tm), kCap)
    if 6 * kCap < remCls then
      writeTrivialNoProg (outBase n tm)
    else
      let (_, n₁') ← iterate assignIdStep ((n, tm), 0) n₁ (0, 0)
      let (_, n') ← iterate assignIdStep ((n, tm), n₁) n₂ (0, n₁')
      if n₁' ≤ n' ∧ n' ≤ n then
        let n₂' := n' - n₁'
        let (_, (_, tm')) ← iterate emitVtxStep ((n, tm), n') n (0, (0, 0))
        if tm' ≤ tm then
          Memory.write (outBase n tm + 5 + n') tm'
          Memory.write (outBase n tm) (5 + n' + tm')
          Memory.write (outBase n tm + 1) n₁'
          Memory.write (outBase n tm + 2) n₂'
          Memory.write (outBase n tm + 3) k
          Memory.write (outBase n tm + 4) tm'
          pure (outBase n tm)
        else
          pure (outBase n tm)
      else
        pure (outBase n tm)

/-- Top-level linear-time Word-RAM kernelization program (`arXiv:2505.05213`, Theorem 1), reading
`(n₁, n₂, k, twoM)` from addresses `1..4` and returning the output array base `outBase n twoM`. -/
@[expose] def kernelProg (_ : Unit) : Memory.Prog ℕ := do
  let n₁ ← Memory.read 1
  let n₂ ← Memory.read 2
  let k ← Memory.read 3
  let tm ← Memory.read 4
  if k < n₁ + n₂ then
    kernelCore (((n₁, n₂), (k, tm)), k)
  else
    kernelCore (((n₁, n₂), (k, tm)), n₁ + n₂)

/-! ### Realization and `ValidHistory` Certificates -/

private theorem assignIdStep_realizes :
    Realizes .exact assignIdStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let (((n, tm), baseV), (idx, cur)) := d
        Fits w (kernelWorkspace n tm) ∧ baseV + idx ≤ n ∧ idx < n ∧ cur ≤ n)
      (fun _ _ => 0) := by
  unfold assignIdStep
  realize
  all_goals
    simp only [keepVtxBase_offset, newIdBase_offset, kernelWorkspace_offset] at *
    first | omega | (apply h.1.of_le; omega)

private theorem clientResult_assignIdStep_bounds
    (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    let (((n, _), _), (idx, cur)) := d
    let r := (Memory.spec 0).clientResult s (assignIdStep d)
    r.1 = idx + 1 ∧ (cur ≤ n → r.2 ≤ n) := by
  rcases d with ⟨⟨⟨n, tm⟩, baseV⟩, ⟨idx, cur⟩⟩
  unfold assignIdStep; dsimp only
  rw [clientResult_bind_read]
  split_ifs with h2
  · rw [clientResult_bind_write, clientResult_pure]
    exact ⟨rfl, fun _ => by omega⟩
  · rw [clientResult_pure]
    exact ⟨rfl, fun h => h⟩

private theorem emitNbrStep_realizes :
    Realizes .exact emitNbrStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((((n, tm), n'), baseE), (j, edgeCur)) := d
        Fits w (kernelWorkspace n tm) ∧ baseE + j < tm ∧ n' ≤ n ∧ edgeCur ≤ tm)
      (fun _ _ => 0) := by
  unfold emitNbrStep
  realize
  all_goals
    simp only [keepVtxBase_offset, newIdBase_offset, outBase_offset,
      kernelWorkspace_offset] at *
    simp only [initFrontier_offset] at *
    first | omega | (apply h.1.of_le; omega)

private theorem clientResult_emitNbrStep_bounds
    (d : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    let ((((_, tm), _), _), (j, edgeCur)) := d
    let r := (Memory.spec 0).clientResult s (emitNbrStep d)
    r.1 = j + 1 ∧ (edgeCur ≤ tm → r.2 ≤ tm) := by
  rcases d with ⟨⟨⟨⟨n, tm⟩, n'⟩, baseE⟩, ⟨j, edgeCur⟩⟩
  unfold emitNbrStep; dsimp only
  rw [clientResult_bind_read]
  split_ifs with h1
  · rw [clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure]
      exact ⟨rfl, fun _ => by omega⟩
    · rw [clientResult_pure]
      exact ⟨rfl, fun h => h⟩
  · rw [clientResult_pure]
    exact ⟨rfl, fun h => h⟩

private theorem clientResult_emitNbrLoop_bounds
    (n tm n' baseE : ℕ) :
    ∀ m (p : ℕ × ℕ) (s : Memory.State), p.2 ≤ tm →
      ((Memory.spec 0).clientResult s
        (iterate emitNbrStep (((n, tm), n'), baseE) m p)).2 ≤ tm
  | 0, _, _, hp => hp
  | m + 1, p, s, hp => by
    dsimp only [iterate]
    rw [clientResult_bind]
    have h1 := (clientResult_emitNbrStep_bounds ((((n, tm), n'), baseE), p) s).2 hp
    exact clientResult_emitNbrLoop_bounds n tm n' baseE m _ _ h1

private theorem emitVtxStep_realizes :
    Realizes .exact emitVtxStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ =>
        let (((n, tm), n'), (v, (_, edgeCur))) := d
        Fits w (kernelWorkspace n tm) ∧ v < n ∧ n' ≤ n ∧ edgeCur ≤ tm)
      (fun _ _ => 0) := by
  unfold emitVtxStep
  realize [emitNbrStep_realizes]
  all_goals
    try
      simp only [keepVtxBase_offset, outBase_offset, kernelWorkspace_offset] at *
      simp only [offBase_offset, initFrontier_offset] at *
      first | omega | (apply h.1.of_le; omega)
  rcases d with ⟨⟨⟨n, tm⟩, n'⟩, ⟨v, ⟨vOut, ec0⟩⟩⟩
  dsimp only at *
  refine iterationSafe_of_stepInv _ _ _ _
    (fun rem (p : ℕ × ℕ) _ =>
      p.1 + rem = Function.update s.mem (outBase n tm + 5 + vOut) ec0 (offBase + (v + 1)) -
        Function.update s.mem (outBase n tm + 5 + vOut) ec0 (offBase + v) ∧
      p.2 ≤ tm) ?_ ?_
  · intro rem ⟨j, ec⟩ t ⟨hsum, hec⟩
    dsimp only at *
    refine ⟨⟨h.1, by omega, h.2.2.1, hec⟩, ?_, ?_⟩
    · rw [(clientResult_emitNbrStep_bounds _ t).1]; dsimp only; omega
    · exact (clientResult_emitNbrStep_bounds _ t).2 hec
  · exact ⟨Nat.zero_add _, h.2.2.2⟩

private theorem clientResult_emitVtxStep_bounds
    (d : ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))) (s : Memory.State) :
    let (((_, tm), _), (v, (_, edgeCur))) := d
    let r := (Memory.spec 0).clientResult s (emitVtxStep d)
    r.1 = v + 1 ∧ (edgeCur ≤ tm → r.2.2 ≤ tm) := by
  rcases d with ⟨⟨⟨n, tm⟩, n'⟩, ⟨v, ⟨vOut, edgeCur⟩⟩⟩
  unfold emitVtxStep; dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_write, clientResult_bind_read, clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind, clientResult_pure]
      exact ⟨rfl, fun h => clientResult_emitNbrLoop_bounds n tm n' _ _ (0, edgeCur) _ h⟩
    · rw [clientResult_pure]
      exact ⟨rfl, fun h => h⟩
  · rw [clientResult_pure]
    exact ⟨rfl, fun h => h⟩

private theorem writeTrivialNoProg_realizes :
    Realizes .exact writeTrivialNoProg
      (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w base _ => Fits w (base + 16))
      (fun _ _ => 0) := by
  unfold writeTrivialNoProg
  realize <;> exact h.of_le (by omega)

private theorem kernelCore_realizes :
    Realizes .exact kernelCore
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let (((n₁, n₂), (_, tm)), kCap) := d
        s.frontier = initFrontier (n₁ + n₂) tm ∧
        Fits w (kernelWorkspace (n₁ + n₂) tm) ∧
        kCap ≤ n₁ + n₂)
      (fun _ _ => 0) := by
  unfold kernelCore
  realize [reduceProg_realizes, writeTrivialNoProg_realizes, assignIdStep_realizes,
    emitVtxStep_realizes]
  all_goals
    try
      rcases d with ⟨⟨⟨n₁, n₂⟩, ⟨k, tm⟩⟩, kCap⟩
      simp only [outBase_offset, kernelWorkspace_offset] at *
      simp only [initFrontier_offset, kernelScratch_offset] at *
      first | omega | (apply h.2.1.of_le; omega)
  · rcases d with ⟨⟨⟨n₁, n₂⟩, ⟨k, tm⟩⟩, kCap⟩
    dsimp only at *
    refine iterationSafe_of_stepInv _ _ _ _
      (fun rem (p : ℕ × ℕ) _ => p.1 + rem = n₁ ∧ p.2 ≤ n₁ + n₂) ?_ ?_
    · intro rem ⟨idx, cur⟩ t ⟨hsum, hcur⟩
      dsimp only at *
      refine ⟨⟨h.2.1.of_le (by
        simp only [kernelWorkspace_offset]; omega), h.2.1, by omega, by omega, hcur⟩,
        ?_, ?_⟩
      · rw [(clientResult_assignIdStep_bounds _ t).1]; dsimp only; omega
      · exact (clientResult_assignIdStep_bounds _ t).2 hcur
    · exact ⟨Nat.zero_add _, Nat.zero_le _⟩
  · rcases d with ⟨⟨⟨n₁, n₂⟩, ⟨k, tm⟩⟩, kCap⟩
    dsimp only at *
    have hloop : ∀ m (p : ℕ × ℕ) t, p.2 ≤ n₁ + n₂ →
        ((Memory.spec 0).clientResult t
          (iterate assignIdStep ((n₁ + n₂, tm), 0) m p)).2 ≤ n₁ + n₂ := by
      intro m
      induction m with
      | zero => intro p t hp; exact hp
      | succ m ih =>
        intro p t hp
        dsimp only [iterate]; rw [clientResult_bind]
        exact ih _ _ ((clientResult_assignIdStep_bounds _ t).2 hp)
    refine iterationSafe_of_stepInv _ _ _ _
      (fun rem (p : ℕ × ℕ) _ => p.1 + rem = n₂ ∧ p.2 ≤ n₁ + n₂) ?_ ?_
    · intro rem ⟨idx, cur⟩ t ⟨hsum, hcur⟩
      dsimp only at *
      refine ⟨⟨h.2.1.of_le (by
        simp only [kernelWorkspace_offset]; omega), h.2.1, by omega, by omega, hcur⟩,
        ?_, ?_⟩
      · rw [(clientResult_assignIdStep_bounds _ t).1]; dsimp only; omega
      · exact (clientResult_assignIdStep_bounds _ t).2 hcur
    · exact ⟨Nat.zero_add _, hloop _ _ _ (Nat.zero_le _)⟩
  · rcases d with ⟨⟨⟨n₁, n₂⟩, ⟨k, tm⟩⟩, kCap⟩
    dsimp only at *
    refine iterationSafe_of_stepInv _ _ _ _
      (fun rem (p : ℕ × (ℕ × ℕ)) _ => p.1 + rem = n₁ + n₂ ∧ p.2.2 ≤ tm) ?_ ?_
    · intro rem ⟨v, ⟨vOut, ec⟩⟩ t ⟨hsum, hec⟩
      dsimp only at *
      refine ⟨⟨h.2.1.of_le (by
        simp only [kernelWorkspace_offset]; omega), h.2.1, by omega, by omega, hec⟩,
        ?_, ?_⟩
      · rw [(clientResult_emitVtxStep_bounds _ t).1]; dsimp only; omega
      · exact (clientResult_emitVtxStep_bounds _ t).2 hec
    · exact ⟨Nat.zero_add _, Nat.zero_le _⟩

/-- Exact-basis realization certificate for `kernelProg`. -/
theorem kernelProg_realizes :
    Realizes .exact kernelProg
      (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s =>
        s.frontier = initFrontier (s.mem 1 + s.mem 2) (s.mem 4) ∧
        Fits w (kernelWorkspace (s.mem 1 + s.mem 2) (s.mem 4)))
      (fun _ _ => 0) := by
  unfold kernelProg
  realize [kernelCore_realizes]
  all_goals
    first
    | exact h.1
    | exact h.2
    | omega
    | (apply h.2.of_le; simp only [kernelWorkspace_offset]; omega)

private theorem validHistory_assignIdStep {w n tm baseV idx cur : ℕ} {s : Memory.State}
    (hs : MemReady w (kernelWorkspace n tm) s) (hbi : baseV + idx < n) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (assignIdStep (((n, tm), baseV), (idx, cur)))) := by
  unfold assignIdStep; dsimp only
  have ha1 : keepVtxBase n tm + (baseV + idx) < s.frontier := by
    have := hs.2; simp only [keepVtxBase_offset, kernelWorkspace_offset] at *; omega
  refine validHistory_read_bind ha1 ?_
  by_cases h2 : s.mem (keepVtxBase n tm + (baseV + idx)) = 1 ∧ baseV + idx < n ∧ cur < n
  · rw [ite_eq_left h2]
    have ha2 : newIdBase n tm + (baseV + idx) < s.frontier := by
      have := hs.2; simp only [newIdBase_offset, kernelWorkspace_offset] at *; omega
    have hfv : Fits w cur := hs.1.frontier_fits.of_le (by
      have := hs.2; simp only [kernelWorkspace_offset] at *; omega)
    exact validHistory_write_bind ha2 hfv (validHistory_pure _ _ _)
  · rw [ite_eq_right h2]; exact validHistory_pure _ _ _

private theorem validHistory_emitNbrStep {w n tm n' baseE j edgeCur : ℕ} {s : Memory.State}
    (hs : MemReady w (kernelWorkspace n tm) s) (hbj : baseE + j < tm) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (emitNbrStep ((((n, tm), n'), baseE), (j, edgeCur)))) := by
  unfold emitNbrStep; dsimp only
  have ha1 : edgeBase n + baseE + j < s.frontier := by
    have := hs.2; simp only [kernelWorkspace_offset] at *
    simp only [edgeBase_offset, initFrontier_offset] at *; omega
  refine validHistory_read_bind ha1 ?_
  by_cases h1 : s.mem (edgeBase n + baseE + j) < n ∧ n' ≤ n ∧ edgeCur < tm
  · rw [ite_eq_left h1]
    have ha2 : keepVtxBase n tm + s.mem (edgeBase n + baseE + j) < s.frontier := by
      have := hs.2; simp only [keepVtxBase_offset, kernelWorkspace_offset] at *; omega
    refine validHistory_read_bind ha2 ?_
    by_cases h3 : s.mem (keepVtxBase n tm + s.mem (edgeBase n + baseE + j)) = 1
    · rw [ite_eq_left h3]
      have ha3 : newIdBase n tm + s.mem (edgeBase n + baseE + j) < s.frontier := by
        have := hs.2; simp only [newIdBase_offset, kernelWorkspace_offset] at *; omega
      refine validHistory_read_bind ha3 ?_
      have ha4 : outBase n tm + 6 + n' + edgeCur < s.frontier := by
        have := hs.2; simp only [outBase_offset, kernelWorkspace_offset] at *; omega
      exact validHistory_write_bind ha4 (hs.1.mem_fits _) (validHistory_pure _ _ _)
    · rw [ite_eq_right h3]; exact validHistory_pure _ _ _
  · rw [ite_eq_right h1]; exact validHistory_pure _ _ _

private theorem validHistory_emitVtxStep {w n tm n' v vOut edgeCur : ℕ} {s : Memory.State}
    (hs : MemReady w (kernelWorkspace n tm) s) (hv : v < n) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (emitVtxStep (((n, tm), n'), (v, (vOut, edgeCur))))) := by
  unfold emitVtxStep; dsimp only
  have ha1 : keepVtxBase n tm + v < s.frontier := by
    have := hs.2; simp only [keepVtxBase_offset, kernelWorkspace_offset] at *; omega
  refine validHistory_read_bind ha1 ?_
  by_cases h2 : s.mem (keepVtxBase n tm + v) = 1 ∧ v < n ∧ vOut < n' ∧ n' ≤ n ∧ edgeCur ≤ tm
  · rw [ite_eq_left h2]
    have ha2 : outBase n tm + 5 + vOut < s.frontier := by
      have := hs.2; simp only [outBase_offset, kernelWorkspace_offset] at *; omega
    have hf_ec : Fits w edgeCur := hs.1.frontier_fits.of_le (by
      have := hs.2; simp only [kernelWorkspace_offset] at *; omega)
    refine validHistory_write_bind_ready hs ha2 hf_ec fun hst' => ?_
    have ha3 : offBase + v < s.frontier := by
      have := hst'.2; simp only [kernelWorkspace_offset] at *
      simp only [offBase_offset, initFrontier_offset] at *; omega
    have ha4 : offBase + (v + 1) < s.frontier := by
      have := hst'.2; simp only [kernelWorkspace_offset] at *
      simp only [offBase_offset, initFrontier_offset] at *; omega
    refine validHistory_read_bind ha3 (validHistory_read_bind ha4 ?_)
    split_ifs with h3
    · refine validHistory_bind_step
        (validHistory_iterate_fst (Inv := MemReady w (kernelWorkspace n tm))
          (body := emitNbrStep) (d := _) _ 0 edgeCur
          (fun j hj ec t ht =>
            ⟨validHistory_emitNbrStep ht (by omega),
              (clientResult_emitNbrStep_bounds _ t).1⟩) hst')
        (validHistory_pure _ _ _)
    · exact validHistory_pure _ _ _
  · rw [ite_eq_right h2]; exact validHistory_pure _ _ _

private theorem validHistory_writeTrivialNoProg {w fr base : ℕ} {s : Memory.State}
    (hs : MemReady w fr s) (hb : base + 16 ≤ fr) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (writeTrivialNoProg base)) := by
  have hfit : ∀ v ≤ 15, Fits w v := fun v hv =>
    hs.1.frontier_fits.of_le (by have := hs.2; omega)
  unfold writeTrivialNoProg
  refine validHistory_write_bind_ready hs (by omega) (hfit 15 (by omega)) fun hs =>
    validHistory_write_bind_ready hs (by omega) (hfit 2 (by omega)) fun hs =>
    validHistory_write_bind_ready hs (by omega) (hfit 2 (by omega)) fun hs =>
    validHistory_write_bind_ready hs (by omega) (hfit 0 (by omega)) fun hs =>
    validHistory_write_bind_ready hs (by omega) (hfit 6 (by omega)) fun hs =>
    validHistory_write_bind_ready hs (by omega) (hfit 0 (by omega)) fun hs =>
    validHistory_write_bind_ready hs (by omega) (hfit 2 (by omega)) fun hs =>
    validHistory_write_bind_ready hs (by omega) (hfit 3 (by omega)) fun hs =>
    validHistory_write_bind_ready hs (by omega) (hfit 4 (by omega)) fun hs =>
    validHistory_write_bind_ready hs (by omega) (hfit 6 (by omega)) fun hs =>
    validHistory_write_bind_ready hs (by omega) (hfit 2 (by omega)) fun hs =>
    validHistory_write_bind_ready hs (by omega) (hfit 3 (by omega)) fun hs =>
    validHistory_write_bind_ready hs (by omega) (hfit 3 (by omega)) fun hs =>
    validHistory_write_bind_ready hs (by omega) (hfit 0 (by omega)) fun hs =>
    validHistory_write_bind_ready hs (by omega) (hfit 0 (by omega)) fun hs =>
    validHistory_write_bind_ready hs (by omega) (hfit 1 (by omega)) fun _ =>
    validHistory_pure _ _ _

private theorem validHistory_kernelCore {w n₁ n₂ k tm kCap : ℕ} {s : Memory.State}
    (hs : Memory.WellFormed w s) (hfr : s.frontier = initFrontier (n₁ + n₂) tm)
    (hfit : Fits w (kernelWorkspace (n₁ + n₂) tm)) (hk : Fits w k) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (kernelCore (((n₁, n₂), (k, tm)), kCap))) := by
  unfold kernelCore; dsimp only
  have halloc_fr : s.frontier + kernelScratch (n₁ + n₂) tm = kernelWorkspace (n₁ + n₂) tm := by
    rw [hfr, initFrontier_add_kernelScratch]
  have hv_al : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (Memory.alloc (kernelScratch (n₁ + n₂) tm))) :=
    validHistory_alloc (by rw [halloc_fr]; exact hfit)
  refine validHistory_bind_step hv_al ?_
  have hwf_al : MemReady w (kernelWorkspace (n₁ + n₂) tm)
      ((Memory.spec 0).clientState s (Memory.alloc (kernelScratch (n₁ + n₂) tm))) :=
    ⟨wellFormed_clientState hs hv_al, halloc_fr.ge⟩
  have hcis_le : cisTop (n₁ + n₂) tm ≤ kernelWorkspace (n₁ + n₂) tm := by
    simp only [cisTop_offset, kernelWorkspace_offset]; omega
  have hred := validHistory_reduceProg (w := w) (n := n₁ + n₂) (twoM := tm) (kCap := kCap)
    ⟨hwf_al.1, le_trans hcis_le hwf_al.2⟩
  refine validHistory_bind_step hred ?_
  have hs_red : MemReady w (kernelWorkspace (n₁ + n₂) tm)
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (Memory.alloc (kernelScratch (n₁ + n₂) tm)))
        (reduceProg ((n₁ + n₂, tm), kCap))) :=
    MonotoneMemInv.pres hwf_al hred
  split_ifs
  · exact validHistory_writeTrivialNoProg hs_red (by
      simp only [outBase_offset, kernelWorkspace_offset]; omega)
  · have h1 := validHistory_iterate_fst (Inv := MemReady w (kernelWorkspace (n₁ + n₂) tm))
      (body := assignIdStep) (d := ((n₁ + n₂, tm), 0)) n₁ 0 0
      (fun idx hidx cur t ht =>
        ⟨validHistory_assignIdStep ht (by omega), (clientResult_assignIdStep_bounds _ t).1⟩)
      hs_red
    refine validHistory_bind_step h1 ?_
    have hs1 := MonotoneMemInv.pres hs_red h1
    set r1 := ((Memory.spec 0).clientResult _ (iterate assignIdStep ((n₁ + n₂, tm), 0) n₁ (0, 0))).2
    have h2 := validHistory_iterate_fst (Inv := MemReady w (kernelWorkspace (n₁ + n₂) tm))
      (body := assignIdStep) (d := ((n₁ + n₂, tm), n₁)) n₂ 0 r1
      (fun idx hidx cur t ht =>
        ⟨validHistory_assignIdStep ht (by omega), (clientResult_assignIdStep_bounds _ t).1⟩)
      hs1
    refine validHistory_bind_step h2 ?_
    have hs2 := MonotoneMemInv.pres hs1 h2
    set n' := ((Memory.spec 0).clientResult _
      (iterate assignIdStep ((n₁ + n₂, tm), n₁) n₂ (0, r1))).2
    split_ifs with hbounds
    · have h3 := validHistory_iterate_fst (Inv := MemReady w (kernelWorkspace (n₁ + n₂) tm))
        (body := emitVtxStep) (d := ((n₁ + n₂, tm), n')) (n₁ + n₂) 0 (0, 0)
        (fun v hv p t ht =>
          ⟨validHistory_emitVtxStep ht (by omega), (clientResult_emitVtxStep_bounds _ t).1⟩)
        hs2
      refine validHistory_bind_step h3 ?_
      have hs3 := MonotoneMemInv.pres hs2 h3
      split_ifs with htm'
      · have hfitW : ∀ v ≤ kernelWorkspace (n₁ + n₂) tm, Fits w v := fun v hv => hfit.of_le hv
        refine validHistory_write_bind_ready hs3
          (by
            have := hs3.2; simp only [outBase_offset, kernelWorkspace_offset] at *
            omega)
          (hfitW _ (by simp only [kernelWorkspace_offset]; omega)) fun hs =>
          validHistory_write_bind_ready hs
            (by
              have := hs.2; simp only [outBase_offset, kernelWorkspace_offset] at *
              omega)
            (hfitW _ (by simp only [kernelWorkspace_offset]; omega)) fun hs =>
          validHistory_write_bind_ready hs
            (by
              have := hs.2; simp only [outBase_offset, kernelWorkspace_offset] at *
              omega)
            (hfitW _ (by simp only [kernelWorkspace_offset]; omega)) fun hs =>
          validHistory_write_bind_ready hs
            (by
              have := hs.2; simp only [outBase_offset, kernelWorkspace_offset] at *
              omega)
            (hfitW _ (by simp only [kernelWorkspace_offset]; omega)) fun hs =>
          validHistory_write_bind_ready hs
            (by
              have := hs.2; simp only [outBase_offset, kernelWorkspace_offset] at *
              omega)
            hk fun hs =>
          validHistory_write_bind_ready hs
            (by
              have := hs.2; simp only [outBase_offset, kernelWorkspace_offset] at *
              omega)
            (hfitW _ (by simp only [kernelWorkspace_offset]; omega)) fun _ =>
          validHistory_pure _ _ _
      · exact validHistory_pure _ _ _
    · exact validHistory_pure _ _ _

/-- `ValidHistory` certificate for `kernelProg` on `Memory.State.init (encodeInput G k)`. -/
theorem validHistory_kernelProg {n₁ n₂ k w : ℕ}
    {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)} [DecidableRel G.Adj]
    (hfit : Fits w (kernelWorkspace (n₁ + n₂) (twoM G))) (hk : Fits w k) :
    let s₀ := Memory.State.init (encodeInput G k)
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (kernelProg ())) := by
  intro s₀
  have hin : InputFits w (encodeInput G k) :=
    inputFits_encodeInput G (hfit.of_le (by simp only [kernelWorkspace_offset]; omega)) hk
  have hfr : s₀.frontier = initFrontier (n₁ + n₂) (twoM G) := by
    simp only [s₀, Memory.State.init, length_encodeInput, initFrontier_offset]; omega
  have hlen_fit : Fits w ((encodeInput G k).length + 1) := by
    rw [length_encodeInput]
    exact hfit.of_le (by simp only [kernelWorkspace_offset]; omega)
  have hwf : Memory.WellFormed w s₀ := Memory.wellFormed_init hin hlen_fit
  have hcsr := csrLoaded_init G k
  unfold kernelProg
  refine validHistory_read_bind (by rw [hfr]; simp only [initFrontier_offset]; omega) ?_
  refine validHistory_read_bind (by rw [hfr]; simp only [initFrontier_offset]; omega) ?_
  refine validHistory_read_bind (by rw [hfr]; simp only [initFrontier_offset]; omega) ?_
  refine validHistory_read_bind (by rw [hfr]; simp only [initFrontier_offset]; omega) ?_
  rw [hcsr.1, hcsr.2.1, hcsr.2.2.1, hcsr.2.2.2.1]
  split_ifs <;> exact validHistory_kernelCore hwf hfr hfit hk

/-! ### Mathematical Kernelization Map `kernelMap` -/

/-- Sorted list of left vertices with `keepVtx = 1` in state `s`. -/
@[expose] def keptLeftList {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (s : Memory.State) : List (Fin n₁) :=
  (List.finRange n₁).filter fun u => s.mem (keepVtxBase (n₁ + n₂) (twoM G) + u.1) == 1

/-- Sorted list of right vertices with `keepVtx = 1` in state `s`. -/
@[expose] def keptRightList {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (s : Memory.State) : List (Fin n₂) :=
  (List.finRange n₂).filter fun v => s.mem (keepVtxBase (n₁ + n₂) (twoM G) + (n₁ + v.1)) == 1

/-- `keptLeftList` has no duplicate entries. -/
theorem nodup_keptLeftList {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (s : Memory.State) : (keptLeftList G s).Nodup :=
  (List.nodup_finRange n₁).filter _

/-- `keptRightList` has no duplicate entries. -/
theorem nodup_keptRightList {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (s : Memory.State) : (keptRightList G s).Nodup :=
  (List.nodup_finRange n₂).filter _

/-- Membership characterization for `keptLeftList`. -/
theorem mem_keptLeftList_iff {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (s : Memory.State) (u : Fin n₁) :
    u ∈ keptLeftList G s ↔ u ∈ keptLeft G s := by
  rw [mem_keptLeft_iff]
  simp [keptLeftList, List.mem_filter, List.mem_finRange]

/-- Membership characterization for `keptRightList`. -/
theorem mem_keptRightList_iff {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (s : Memory.State) (v : Fin n₂) :
    v ∈ keptRightList G s ↔ v ∈ keptRight G s := by
  rw [mem_keptRight_iff]
  simp [keptRightList, List.mem_filter, List.mem_finRange]

/-- `keptLeftList` is strictly increasing in `.1`. -/
theorem keptLeftList_strictMono {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (s : Memory.State) {i j : ℕ} (hi : i < (keptLeftList G s).length)
    (hj : j < (keptLeftList G s).length) (hij : i < j) :
    ((keptLeftList G s)[i]).1 < ((keptLeftList G s)[j]).1 := by
  have hpw : (keptLeftList G s).Pairwise (fun a b : Fin n₁ => a.1 < b.1) :=
    (List.pairwise_lt_finRange n₁).filter _
  exact List.pairwise_iff_getElem.mp hpw i j hi hj hij

/-- `keptRightList` is strictly increasing in `.1`. -/
theorem keptRightList_strictMono {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (s : Memory.State) {i j : ℕ} (hi : i < (keptRightList G s).length)
    (hj : j < (keptRightList G s).length) (hij : i < j) :
    ((keptRightList G s)[i]).1 < ((keptRightList G s)[j]).1 := by
  have hpw : (keptRightList G s).Pairwise (fun a b : Fin n₂ => a.1 < b.1) :=
    (List.pairwise_lt_finRange n₂).filter _
  exact List.pairwise_iff_getElem.mp hpw i j hi hj hij

/-- Order-preserving equivalence `Fin (keptLeftList G s).length ≃ keptLeft G s`. -/
noncomputable def keptLeftEquiv {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (s : Memory.State) :
    Fin (keptLeftList G s).length ≃ keptLeft G s :=
  Equiv.ofBijective
    (fun i => ⟨(keptLeftList G s)[i.1], (mem_keptLeftList_iff G s _).mp (List.getElem_mem i.2)⟩)
    ⟨fun a b hab => Fin.ext ((List.Nodup.getElem_inj_iff (nodup_keptLeftList G s)).mp
        (congrArg Subtype.val hab)),
      fun ⟨u, hu⟩ => by
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((mem_keptLeftList_iff G s u).mpr hu)
        exact ⟨⟨i, hi⟩, Subtype.ext hget⟩⟩

/-- Order-preserving equivalence `Fin (keptRightList G s).length ≃ keptRight G s`. -/
noncomputable def keptRightEquiv {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (s : Memory.State) :
    Fin (keptRightList G s).length ≃ keptRight G s :=
  Equiv.ofBijective
    (fun j => ⟨(keptRightList G s)[j.1], (mem_keptRightList_iff G s _).mp (List.getElem_mem j.2)⟩)
    ⟨fun a b hab => Fin.ext ((List.Nodup.getElem_inj_iff (nodup_keptRightList G s)).mp
        (congrArg Subtype.val hab)),
      fun ⟨v, hv⟩ => by
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ((mem_keptRightList_iff G s v).mpr hv)
        exact ⟨⟨j, hj⟩, Subtype.ext hget⟩⟩

/-- Fin-reindexed reduced bipartite graph on the vertices with `keepVtx = 1`. -/
@[expose] def kernelReducedGraph {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (s : Memory.State) :
    SimpleGraph (Fin (keptLeftList G s).length ⊕ Fin (keptRightList G s).length) where
  Adj x y :=
    G.Adj
      (x.map (fun i => (keptLeftList G s)[i.1]) (fun j => (keptRightList G s)[j.1]))
      (y.map (fun i => (keptLeftList G s)[i.1]) (fun j => (keptRightList G s)[j.1]))
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

/-- Decidable adjacency instance on `kernelReducedGraph`. -/
@[instance_reducible] def decAdjKernelReducedGraph {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (s : Memory.State) :
    DecidableRel (kernelReducedGraph G s).Adj := fun x y => by
  unfold kernelReducedGraph; dsimp only; infer_instance

/-- `kernelReducedGraph` respects the bipartition `Fin n₁' ⊎ Fin n₂'`. -/
theorem kernelReducedGraph_isBipartitePartition {n₁ n₂ : ℕ}
    {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)} [DecidableRel G.Adj]
    (hbip : IsBipartitePartition G) (s : Memory.State) :
    IsBipartitePartition (kernelReducedGraph G s) := by
  rw [isBipartitePartition_iff_isLeft_ne]
  intro x y h
  have h1 := (isBipartitePartition_iff_isLeft_ne (G := G)).mp hbip _ _ h
  cases x <;> cases y <;> simp at h1 ⊢

/-- State obtained after allocation and `reduceProg` in `kernelProg` on `I`. -/
@[expose] def kernelReduceState (I : BipartiteInstance) : Memory.State :=
  let _ := I.decAdj
  let n := I.n₁ + I.n₂
  let tm := twoM I.G
  let kCap := min I.k n
  let s₀ := Memory.State.init I.encode
  let sAl := (Memory.spec 0).clientState s₀ (Memory.alloc (kernelScratch n tm))
  (Memory.spec 0).clientState sAl (reduceProg ((n, tm), kCap))

/-- `(numCls, remCls)` result of `reduceProg` in `kernelProg` on `I`. -/
@[expose] def kernelReduceResult (I : BipartiteInstance) : ℕ × ℕ :=
  let _ := I.decAdj
  let n := I.n₁ + I.n₂
  let tm := twoM I.G
  let kCap := min I.k n
  let s₀ := Memory.State.init I.encode
  let sAl := (Memory.spec 0).clientState s₀ (Memory.alloc (kernelScratch n tm))
  (Memory.spec 0).clientResult sAl (reduceProg ((n, tm), kCap))

/-- **Mathematical kernelization map (`arXiv:2505.05213`, Theorem 1)**: maps every finite bipartite
instance `(G, k)` to an equivalent reduced instance (or the canonical `trivialNoInstance` `(P₄, 0)`
when more than `6k` CISs survive Reduction rules 1 and 2). -/
@[expose] def kernelMap (I : BipartiteInstance) : BipartiteInstance :=
  let _ := I.decAdj
  let kCap := min I.k (I.n₁ + I.n₂)
  let res := kernelReduceResult I
  let sRed := kernelReduceState I
  if 6 * kCap < res.2 then
    trivialNoInstance
  else
    { n₁ := (keptLeftList I.G sRed).length
      n₂ := (keptRightList I.G sRed).length
      k := I.k
      G := kernelReducedGraph I.G sRed
      decAdj := decAdjKernelReducedGraph I.G sRed
      hbip := kernelReducedGraph_isBipartitePartition I.hbip sRed }

/-- `trivialNoG` has exactly 4 critical independent sets. -/
theorem card_cis_trivialNoG : Nat.card (CIS trivialNoG) = 4 := by
  classical
  have hnb : ∀ x y : Fin 2 ⊕ Fin 2,
      trivialNoG.neighborSet x = trivialNoG.neighborSet y → x = y := by
    intro x y h
    have hmem : ∀ z, trivialNoG.Adj x z ↔ trivialNoG.Adj y z := fun z => by
      simpa [SimpleGraph.mem_neighborSet] using Set.ext_iff.mp h z
    have hdec : ∀ a b : Fin 2 ⊕ Fin 2,
        (∀ z : Fin 2 ⊕ Fin 2, trivialNoG.Adj a z ↔ trivialNoG.Adj b z) → a = b := by decide
    exact hdec x y hmem
  have hbij : Function.Bijective (toCIS trivialNoG) :=
    ⟨fun x y h => hnb x y ((toCIS_eq_iff trivialNoG x y).mp h), Quotient.mk_surjective⟩
  rw [Nat.card_eq_fintype_card, ← Fintype.card_of_bijective hbij]
  decide

private theorem cis_card_eq_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Nat.card (CIS G) = Nat.card (CIS H) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  have hnb : ∀ x y : V, G.neighborSet x = G.neighborSet y ↔
      H.neighborSet (e x) = H.neighborSet (e y) := fun x y => by
    constructor <;> intro h <;> ext z <;> simp only [SimpleGraph.mem_neighborSet]
    · have hz := Set.ext_iff.mp h (e.symm z)
      simp only [SimpleGraph.mem_neighborSet] at hz
      rw [← e.apply_symm_apply z, e.map_rel_iff, e.map_rel_iff]
      exact hz
    · have hz := Set.ext_iff.mp h (e z)
      simp only [SimpleGraph.mem_neighborSet] at hz
      rwa [e.map_rel_iff, e.map_rel_iff] at hz
  let f : CIS G → CIS H := Quotient.lift (fun x => toCIS H (e x))
    (fun x y hxy => (toCIS_eq_iff H _ _).mpr ((hnb x y).mp hxy))
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := Quotient.exists_rep a
      obtain ⟨y, rfl⟩ := Quotient.exists_rep b
      exact (toCIS_eq_iff G x y).mpr ((hnb x y).mpr ((toCIS_eq_iff H _ _).mp hab))
    · intro c
      obtain ⟨w, rfl⟩ := Quotient.exists_rep c
      exact ⟨toCIS G (e.symm w), by
        change toCIS H (e (e.symm w)) = toCIS H w
        rw [e.apply_symm_apply]⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_of_bijective hbij

/-- Graph isomorphism between `kernelReducedGraph G s` and `reducedGraph G s`. -/
noncomputable def kernelReducedIso {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (s : Memory.State) :
    kernelReducedGraph G s ≃g reducedGraph G s where
  toEquiv := Equiv.sumCongr (keptLeftEquiv G s) (keptRightEquiv G s)
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> rfl

/-- Parameter monotonicity: `(kernelMap I).k ≤ I.k`. -/
theorem kernelMap_k_le (I : BipartiteInstance) : (kernelMap I).k ≤ I.k := by
  unfold kernelMap; dsimp only
  split_ifs
  · exact Nat.zero_le _
  · exact le_rfl

/-- Exact equivalence and kernel size bounds for `kernelMap` (`arXiv:2505.05213`, Theorem 1). -/
theorem kernelMap_equiv_and_bounds (I : BipartiteInstance) :
    (∀ mode, IsYesInstance mode (kernelMap I).G (kernelMap I).k ↔
      IsYesInstance mode I.G I.k) ∧
    (1 ≤ I.k →
      Nat.card (CIS (kernelMap I).G) ≤ 6 * I.k ∧
      (kernelMap I).numVerts ≤ 6 * I.k * (I.k + 1)) ∧
    Nat.card (CIS (kernelMap I).G) ≤ max (6 * I.k) 4 ∧
    (kernelMap I).numVerts ≤ max (6 * I.k * (I.k + 1)) 4 ∧
    (∀ mode, IsYesInstance mode I.G I.k →
      Nat.card (CIS (kernelMap I).G) ≤ 6 * I.k ∧
      (kernelMap I).numVerts ≤ 6 * I.k * (I.k + 1)) := by
  classical
  let _ := I.decAdj
  set n := I.n₁ + I.n₂
  set tm := twoM I.G
  set kCap := min I.k n
  set s₀ := Memory.State.init I.encode
  set sAl := (Memory.spec 0).clientState s₀ (Memory.alloc (kernelScratch n tm))
  have hsAl_csr : CSRLoaded I.G I.k sAl := by
    refine csrLoaded_of_agree (csrLoaded_init I.G I.k) fun a ha => ?_
    have hfr : s₀.frontier = initFrontier n tm := by
      dsimp only [s₀, n, tm]; rw [← I.numVerts_eq]; exact I.init_frontier_eq
    exact Memory.mem_step_of_lt_frontier s₀ (.alloc (kernelScratch n tm)) (hfr.symm ▸ ha) (by simp)
  have hspec := reduceProg_spec_and_cost (G := I.G) (k := I.k) (kCap := kCap) hsAl_csr
  obtain ⟨_, hzero, hpos, _⟩ := hspec
  set res := kernelReduceResult I
  set sRed := kernelReduceState I
  by_cases hn0 : n = 0
  · have hres0 : res = (0, 0) := (hzero hn0).1
    have hnot6 : ¬(6 * kCap < res.2) := by rw [hres0]; dsimp only; omega
    have hkm : kernelMap I =
        { n₁ := (keptLeftList I.G sRed).length
          n₂ := (keptRightList I.G sRed).length
          k := I.k
          G := kernelReducedGraph I.G sRed
          decAdj := decAdjKernelReducedGraph I.G sRed
          hbip := kernelReducedGraph_isBipartitePartition I.hbip sRed } := by
      unfold kernelMap; dsimp only [res, sRed, kCap, n]; rw [ite_eq_right hnot6]
    have hlenL : (keptLeftList I.G sRed).length = 0 := by
      have : (keptLeftList I.G sRed).length ≤ I.n₁ := by
        simpa [keptLeftList] using List.length_filter_le _ (List.finRange I.n₁)
      omega
    have hlenR : (keptRightList I.G sRed).length = 0 := by
      have : (keptRightList I.G sRed).length ≤ I.n₂ := by
        simpa [keptRightList] using List.length_filter_le _ (List.finRange I.n₂)
      omega
    have hnv : (kernelMap I).numVerts = 0 := by
      rw [hkm, BipartiteInstance.numVerts_eq]; dsimp only; omega
    have hcis0 : Nat.card (CIS (kernelMap I).G) = 0 := by
      have hemp : IsEmpty (Fin (kernelMap I).n₁ ⊕ Fin (kernelMap I).n₂) := by
        rw [hkm]; dsimp only; rw [hlenL, hlenR]; infer_instance
      have hempC : IsEmpty (CIS (kernelMap I).G) :=
        ⟨fun c => Quotient.inductionOn c fun x => hemp.false x⟩
      exact Nat.card_eq_zero.mpr (Or.inl hempC)
    have heq : ∀ mode, IsYesInstance mode (kernelMap I).G (kernelMap I).k ↔
        IsYesInstance mode I.G I.k := fun mode => by
      have hL : I.n₁ = 0 := by omega
      have hR : I.n₂ = 0 := by omega
      have h1 : IsYesInstance mode (kernelMap I).G (kernelMap I).k := by
        refine ⟨[], Nat.zero_le _, trivial, ?_⟩
        intro c
        obtain ⟨x, _⟩ := Quot.exists_rep c
        have : IsEmpty (Fin (kernelMap I).n₁ ⊕ Fin (kernelMap I).n₂) := by
          rw [hkm]; dsimp only; rw [hlenL, hlenR]; infer_instance
        exact (this.false x.1.1).elim
      have h2 : IsYesInstance mode I.G I.k := by
        refine ⟨[], Nat.zero_le _, trivial, ?_⟩
        intro c
        obtain ⟨x, _⟩ := Quot.exists_rep c
        have : IsEmpty (Fin I.n₁ ⊕ Fin I.n₂) := by rw [hL, hR]; infer_instance
        exact (this.false x.1.1).elim
      exact iff_of_true h1 h2
    exact ⟨heq, fun _ => ⟨by omega, by omega⟩, by omega, by omega,
      fun _ _ => ⟨by omega, by omega⟩⟩
  · have hred : ReduceInv I.G I.k kCap res.1 res.2 sRed := hpos (Nat.pos_of_ne_zero hn0)
    obtain ⟨hequiv_r, hcis_r, _, _, hverts_r, h6k_r⟩ :=
      reduceInv_equiv_and_bounds I.hbip hred
    have hrem_le_n : res.2 ≤ n := by
      rw [hred.remCls_eq]
      exact (Finset.card_filter_le _ _).trans (by simpa using hred.part.numCls_le)
    by_cases hgt : 6 * kCap < res.2
    · have hkCap_eq : kCap = I.k := by
        dsimp only [kCap]; omega
      have h6k_lt : 6 * I.k < res.2 := hkCap_eq ▸ hgt
      have hno : ∀ mode, ¬IsYesInstance mode I.G I.k := fun mode hyes => by
        have := h6k_r mode hyes; omega
      have hkm : kernelMap I = trivialNoInstance := by
        unfold kernelMap; dsimp only [res, sRed, kCap, n]; rw [ite_eq_left hgt]
      rw [hkm]
      have hnv : trivialNoInstance.numVerts = 4 := rfl
      have hcis_tr : Nat.card (CIS trivialNoInstance.G) = 4 := card_cis_trivialNoG
      refine ⟨fun mode => iff_of_false (trivialNoG_not_yes mode) (hno mode), fun hk1 => ?_,
        ?_, ?_, fun mode hyes => absurd hyes (hno mode)⟩
      · rw [hcis_tr, hnv]
        exact ⟨by omega, by nlinarith⟩
      · rw [hcis_tr]; omega
      · rw [hnv]; omega
    · have hkm : kernelMap I =
          { n₁ := (keptLeftList I.G sRed).length
            n₂ := (keptRightList I.G sRed).length
            k := I.k
            G := kernelReducedGraph I.G sRed
            decAdj := decAdjKernelReducedGraph I.G sRed
            hbip := kernelReducedGraph_isBipartitePartition I.hbip sRed } := by
        unfold kernelMap; dsimp only [res, sRed, kCap, n]; rw [ite_eq_right hgt]
      have hiso := kernelReducedIso I.G sRed
      have hcis_eq : Nat.card (CIS (kernelMap I).G) = res.2 := by
        rw [hkm]; dsimp only
        exact (cis_card_eq_of_iso hiso).trans hcis_r
      have hnv_eq : (kernelMap I).numVerts = Nat.card (keptLeft I.G sRed ⊕ keptRight I.G sRed) := by
        rw [hkm, BipartiteInstance.numVerts_eq]
        rw [Nat.card_eq_fintype_card, Fintype.card_sum,
          ← Fintype.card_congr (keptLeftEquiv I.G sRed),
          ← Fintype.card_congr (keptRightEquiv I.G sRed), Fintype.card_fin, Fintype.card_fin]
      have hrem_le_6k : res.2 ≤ 6 * I.k := by
        have : kCap ≤ I.k := Nat.min_le_left _ _
        omega
      have hnv_le : (kernelMap I).numVerts ≤ 6 * I.k * (I.k + 1) := by
        rw [hnv_eq]
        exact hverts_r.trans (Nat.mul_le_mul_right (I.k + 1) hrem_le_6k)
      have heq : ∀ mode, IsYesInstance mode (kernelMap I).G (kernelMap I).k ↔
          IsYesInstance mode I.G I.k := fun mode => by
        rw [hkm]; dsimp only
        have h1 := isYesInstance_of_sumEquiv (mode := mode)
          (kernelReducedGraph_isBipartitePartition I.hbip sRed)
          (induceBipartite_isBipartitePartition I.hbip _ _)
          (keptLeftEquiv I.G sRed) (keptRightEquiv I.G sRed) (fun _ _ => Iff.rfl) I.k
        exact h1.trans (hequiv_r mode)
      refine ⟨heq, fun _ => ⟨by omega, hnv_le⟩, by omega, by omega,
        fun _ _ => ⟨by omega, hnv_le⟩⟩

/-! ### Semantic Evaluation API for Kernelization Routines -/

/-- Exact evaluation and memory cost of `writeTrivialNoProg base`. -/
theorem writeTrivialNoProg_eval (base : ℕ) (s : Memory.State) :
    memoryCost (writeTrivialNoProg base) s = 16 ∧
    (Memory.spec 0).clientResult s (writeTrivialNoProg base) = base ∧
    ((Memory.spec 0).clientState s (writeTrivialNoProg base)).mem base = 15 ∧
    ∀ (i : ℕ) (hi : i < 15),
      ((Memory.spec 0).clientState s (writeTrivialNoProg base)).mem (base + 1 + i) =
        ([2, 2, 0, 6, 0, 2, 3, 4, 6, 2, 3, 3, 0, 0, 1] : List ℕ)[i] := by
  refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
  · unfold writeTrivialNoProg
    simp only [memoryCost_bind', memoryCost_write, memoryCost_pure]
  · unfold writeTrivialNoProg
    simp only [clientResult_bind_write, clientResult_pure]
  · unfold writeTrivialNoProg
    simp only [client_simps]
    repeat rw [clientState_write]
    dsimp only
    simp only [Function.update_of_ne (by omega : base ≠ base + 15),
      Function.update_of_ne (by omega : base ≠ base + 14),
      Function.update_of_ne (by omega : base ≠ base + 13),
      Function.update_of_ne (by omega : base ≠ base + 12),
      Function.update_of_ne (by omega : base ≠ base + 11),
      Function.update_of_ne (by omega : base ≠ base + 10),
      Function.update_of_ne (by omega : base ≠ base + 9),
      Function.update_of_ne (by omega : base ≠ base + 8),
      Function.update_of_ne (by omega : base ≠ base + 7),
      Function.update_of_ne (by omega : base ≠ base + 6),
      Function.update_of_ne (by omega : base ≠ base + 5),
      Function.update_of_ne (by omega : base ≠ base + 4),
      Function.update_of_ne (by omega : base ≠ base + 3),
      Function.update_of_ne (by omega : base ≠ base + 2),
      Function.update_of_ne (by omega : base ≠ base + 1),
      Function.update_self]
  · unfold writeTrivialNoProg
    simp only [client_simps]
    repeat rw [clientState_write]
    dsimp only
    interval_cases i <;> simp [Nat.add_assoc, Function.update_of_ne]

/-- Every `assignIdStep` executes at most `2` memory operations. -/
theorem memoryCost_assignIdStep_le (n tm baseV : ℕ) (p : ℕ × ℕ) (s : Memory.State) :
    memoryCost (assignIdStep (((n, tm), baseV), p)) s ≤ 2 := by
  rcases p with ⟨idx, cur⟩
  unfold assignIdStep; dsimp only
  rw [memoryCost_bind', memoryCost_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
  · rw [memoryCost_pure]; omega

/-- Evaluation of `assignIdStep` when the vertex is kept and in bounds. -/
theorem assignIdStep_eval_keep {n tm baseV idx cur : ℕ} {s : Memory.State}
    (hkv : s.mem (keepVtxBase n tm + (baseV + idx)) = 1)
    (hbi : baseV + idx < n) (hcur : cur < n) :
    (Memory.spec 0).clientResult s (assignIdStep (((n, tm), baseV), (idx, cur))) =
      (idx + 1, cur + 1) ∧
    (Memory.spec 0).clientState s (assignIdStep (((n, tm), baseV), (idx, cur))) =
      ⟨Function.update s.mem (newIdBase n tm + (baseV + idx)) cur, s.frontier⟩ := by
  unfold assignIdStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left ⟨hkv, hbi, hcur⟩,
    clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Evaluation of `assignIdStep` when the vertex is dropped (`keepVtx ≠ 1`). -/
theorem assignIdStep_eval_skip {n tm baseV idx cur : ℕ} {s : Memory.State}
    (hkv : s.mem (keepVtxBase n tm + (baseV + idx)) ≠ 1) :
    (Memory.spec 0).clientResult s (assignIdStep (((n, tm), baseV), (idx, cur))) =
      (idx + 1, cur) ∧
    (Memory.spec 0).clientState s (assignIdStep (((n, tm), baseV), (idx, cur))) = s := by
  unfold assignIdStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_right (fun h => hkv h.1),
    clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Every `emitNbrStep` executes at most `4` memory operations. -/
theorem memoryCost_emitNbrStep_le (n tm n' baseE : ℕ) (p : ℕ × ℕ) (s : Memory.State) :
    memoryCost (emitNbrStep ((((n, tm), n'), baseE), p)) s ≤ 4 := by
  rcases p with ⟨j, ec⟩
  unfold emitNbrStep; dsimp only
  rw [memoryCost_bind', memoryCost_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_read]
    split_ifs
    · rw [memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_write, memoryCost_pure]
    · rw [memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega

/-- Evaluation of `emitNbrStep` when the neighbor is kept and in bounds. -/
theorem emitNbrStep_eval_keep {n tm n' baseE j ec u : ℕ} {s : Memory.State}
    (hu : s.mem (edgeBase n + baseE + j) = u)
    (hu_lt : u < n) (hn' : n' ≤ n) (hec : ec < tm)
    (hkv : s.mem (keepVtxBase n tm + u) = 1) :
    (Memory.spec 0).clientResult s (emitNbrStep ((((n, tm), n'), baseE), (j, ec))) =
      (j + 1, ec + 1) ∧
    (Memory.spec 0).clientState s (emitNbrStep ((((n, tm), n'), baseE), (j, ec))) =
      ⟨Function.update s.mem (outBase n tm + 6 + n' + ec) (s.mem (newIdBase n tm + u)),
        s.frontier⟩ := by
  unfold emitNbrStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, hu, ite_eq_left ⟨hu_lt, hn', hec⟩,
    clientResult_bind_read, clientState_bind_read, ite_eq_left hkv,
    clientResult_bind_read, clientState_bind_read,
    clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Evaluation of `emitNbrStep` when the neighbor is dropped (`keepVtx ≠ 1`). -/
theorem emitNbrStep_eval_skip {n tm n' baseE j ec u : ℕ} {s : Memory.State}
    (hu : s.mem (edgeBase n + baseE + j) = u)
    (hkv : s.mem (keepVtxBase n tm + u) ≠ 1) :
    (Memory.spec 0).clientResult s (emitNbrStep ((((n, tm), n'), baseE), (j, ec))) =
      (j + 1, ec) ∧
    (Memory.spec 0).clientState s (emitNbrStep ((((n, tm), n'), baseE), (j, ec))) = s := by
  unfold emitNbrStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, hu]
  by_cases h1 : u < n ∧ n' ≤ n ∧ ec < tm
  · rw [ite_eq_left h1, clientResult_bind_read, clientState_bind_read, ite_eq_right hkv,
      clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h1, clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩

/-- Evaluation and memory cost of `emitVtxStep` when vertex `v` is kept and offsets are valid. -/
theorem emitVtxStep_eval_keep {n tm n' v vOut ec off0 off1 : ℕ} {s : Memory.State}
    (hkv : s.mem (keepVtxBase n tm + v) = 1)
    (hv : v < n) (hvOut : vOut < n') (hn' : n' ≤ n) (hec : ec ≤ tm)
    (s1 : Memory.State)
    (hs1 : s1 = (Memory.spec 0).clientState s (Memory.write (outBase n tm + 5 + vOut) ec))
    (hoff0 : s1.mem (offBase + v) = off0) (hoff1 : s1.mem (offBase + (v + 1)) = off1)
    (hoff_le : off0 ≤ off1 ∧ off1 ≤ tm) :
    (Memory.spec 0).clientResult s (emitVtxStep (((n, tm), n'), (v, (vOut, ec)))) =
      (v + 1, (vOut + 1,
        ((Memory.spec 0).clientResult s1
          (iterate emitNbrStep (((n, tm), n'), off0) (off1 - off0) (0, ec))).2)) ∧
    (Memory.spec 0).clientState s (emitVtxStep (((n, tm), n'), (v, (vOut, ec)))) =
      (Memory.spec 0).clientState s1
        (iterate emitNbrStep (((n, tm), n'), off0) (off1 - off0) (0, ec)) ∧
    memoryCost (emitVtxStep (((n, tm), n'), (v, (vOut, ec)))) s =
      4 + memoryCost (iterate emitNbrStep (((n, tm), n'), off0) (off1 - off0) (0, ec)) s1 := by
  subst hs1
  have hw := clientState_write 0 s (outBase n tm + 5 + vOut) ec
  rw [hw] at hoff0 hoff1
  unfold emitVtxStep; dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [clientResult_bind_read, ite_eq_left ⟨hkv, hv, hvOut, hn', hec⟩,
      clientResult_bind_write, clientResult_bind_read, hoff0,
      clientResult_bind_read, hoff1, ite_eq_left hoff_le, clientResult_bind, clientResult_pure,
      ← hw]
  · rw [clientState_bind_read, ite_eq_left ⟨hkv, hv, hvOut, hn', hec⟩,
      clientState_bind_write, clientState_bind_read, hoff0,
      clientState_bind_read, hoff1, ite_eq_left hoff_le, clientState_bind, clientState_pure,
      ← hw]
  · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      ite_eq_left ⟨hkv, hv, hvOut, hn', hec⟩,
      memoryCost_bind', memoryCost_write,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hw, hoff0,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hoff1,
      ite_eq_left hoff_le, memoryCost_bind', memoryCost_pure, ← hw]
    omega

/-- Evaluation and memory cost of `emitVtxStep` when vertex `v` is dropped (`keepVtx ≠ 1`). -/
theorem emitVtxStep_eval_skip {n tm n' v vOut ec : ℕ} {s : Memory.State}
    (hkv : s.mem (keepVtxBase n tm + v) ≠ 1) :
    (Memory.spec 0).clientResult s (emitVtxStep (((n, tm), n'), (v, (vOut, ec)))) =
      (v + 1, (vOut, ec)) ∧
    (Memory.spec 0).clientState s (emitVtxStep (((n, tm), n'), (v, (vOut, ec)))) = s ∧
    memoryCost (emitVtxStep (((n, tm), n'), (v, (vOut, ec)))) s = 1 := by
  unfold emitVtxStep; dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [clientResult_bind_read, ite_eq_right (fun h => hkv h.1), clientResult_pure]
  · rw [clientState_bind_read, ite_eq_right (fun h => hkv h.1), clientState_pure]
  · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      ite_eq_right (fun h => hkv h.1), memoryCost_pure]

/-- Evaluation and memory cost of `kernelProg ()` from a state holding `(n₁, n₂, k, tm)` at
addresses `1..4`. -/
theorem kernelProg_eval {n₁ n₂ k tm : ℕ} {s : Memory.State}
    (h1 : s.mem 1 = n₁) (h2 : s.mem 2 = n₂) (h3 : s.mem 3 = k) (h4 : s.mem 4 = tm) :
    (Memory.spec 0).clientResult s (kernelProg ()) =
      (Memory.spec 0).clientResult s (kernelCore (((n₁, n₂), (k, tm)), min k (n₁ + n₂))) ∧
    (Memory.spec 0).clientState s (kernelProg ()) =
      (Memory.spec 0).clientState s (kernelCore (((n₁, n₂), (k, tm)), min k (n₁ + n₂))) ∧
    memoryCost (kernelProg ()) s =
      4 + memoryCost (kernelCore (((n₁, n₂), (k, tm)), min k (n₁ + n₂))) s := by
  refine ⟨?_, ?_, ?_⟩
  · unfold kernelProg
    rw [clientResult_bind_read, h1, clientResult_bind_read, h2,
      clientResult_bind_read, h3, clientResult_bind_read, h4]
    by_cases hk : k < n₁ + n₂
    · rw [ite_eq_left hk, show min k (n₁ + n₂) = k by omega]
    · rw [ite_eq_right hk, show min k (n₁ + n₂) = n₁ + n₂ by omega]
  · unfold kernelProg
    rw [clientState_bind_read, h1, clientState_bind_read, h2,
      clientState_bind_read, h3, clientState_bind_read, h4]
    by_cases hk : k < n₁ + n₂
    · rw [ite_eq_left hk, show min k (n₁ + n₂) = k by omega]
    · rw [ite_eq_right hk, show min k (n₁ + n₂) = n₁ + n₂ by omega]
  · unfold kernelProg
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, h1,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, h2,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, h3,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, h4]
    by_cases hk : k < n₁ + n₂
    · rw [ite_eq_left hk, show min k (n₁ + n₂) = k by omega]; omega
    · rw [ite_eq_right hk, show min k (n₁ + n₂) = n₁ + n₂ by omega]; omega

/-- Evaluation and memory cost of `kernelCore` in the trivial-no branch (`6 * kCap < remCls`). -/
theorem kernelCore_gt_eval {n₁ n₂ k tm kCap : ℕ} {s : Memory.State}
    (hgt : 6 * kCap <
      ((Memory.spec 0).clientResult
        ((Memory.spec 0).clientState s (Memory.alloc (kernelScratch (n₁ + n₂) tm)))
        (reduceProg ((n₁ + n₂, tm), kCap))).2) :
    let sAl := (Memory.spec 0).clientState s (Memory.alloc (kernelScratch (n₁ + n₂) tm))
    let sRed := (Memory.spec 0).clientState sAl (reduceProg ((n₁ + n₂, tm), kCap))
    (Memory.spec 0).clientResult s (kernelCore (((n₁, n₂), (k, tm)), kCap)) =
      (Memory.spec 0).clientResult sRed (writeTrivialNoProg (outBase (n₁ + n₂) tm)) ∧
    (Memory.spec 0).clientState s (kernelCore (((n₁, n₂), (k, tm)), kCap)) =
      (Memory.spec 0).clientState sRed (writeTrivialNoProg (outBase (n₁ + n₂) tm)) ∧
    memoryCost (kernelCore (((n₁, n₂), (k, tm)), kCap)) s =
      1 + kernelScratch (n₁ + n₂) tm +
        memoryCost (reduceProg ((n₁ + n₂, tm), kCap)) sAl +
        memoryCost (writeTrivialNoProg (outBase (n₁ + n₂) tm)) sRed := by
  intro sAl sRed
  unfold kernelCore; dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [clientResult_bind, clientResult_bind, ite_eq_left hgt]
  · rw [clientState_bind, clientState_bind, ite_eq_left hgt]
  · rw [memoryCost_bind', memoryCost_alloc, memoryCost_bind', ite_eq_left hgt]
    dsimp only [sAl, sRed]; omega

/-- Evaluation and memory cost of `kernelCore` in the compaction branch (`¬(6 * kCap < remCls)`). -/
theorem kernelCore_le_eval {n₁ n₂ k tm kCap n₁' n₂' tm' : ℕ} {s : Memory.State}
    (sAl sRed s1 s2 s3 : Memory.State)
    (hsAl : sAl = (Memory.spec 0).clientState s (Memory.alloc (kernelScratch (n₁ + n₂) tm)))
    (hsRed : sRed = (Memory.spec 0).clientState sAl (reduceProg ((n₁ + n₂, tm), kCap)))
    (hgt : ¬(6 * kCap < ((Memory.spec 0).clientResult sAl (reduceProg ((n₁ + n₂, tm), kCap))).2))
    (hr1 : (Memory.spec 0).clientResult sRed
      (iterate assignIdStep ((n₁ + n₂, tm), 0) n₁ (0, 0)) = (n₁, n₁'))
    (hs1 : s1 = (Memory.spec 0).clientState sRed
      (iterate assignIdStep ((n₁ + n₂, tm), 0) n₁ (0, 0)))
    (hr2 : (Memory.spec 0).clientResult s1
      (iterate assignIdStep ((n₁ + n₂, tm), n₁) n₂ (0, n₁')) = (n₂, n₁' + n₂'))
    (hs2 : s2 = (Memory.spec 0).clientState s1
      (iterate assignIdStep ((n₁ + n₂, tm), n₁) n₂ (0, n₁')))
    (hn'_le : n₁' + n₂' ≤ n₁ + n₂)
    (hr3 : (Memory.spec 0).clientResult s2
      (iterate emitVtxStep ((n₁ + n₂, tm), n₁' + n₂') (n₁ + n₂) (0, (0, 0))) =
      (n₁ + n₂, (n₁' + n₂', tm')))
    (hs3 : s3 = (Memory.spec 0).clientState s2
      (iterate emitVtxStep ((n₁ + n₂, tm), n₁' + n₂') (n₁ + n₂) (0, (0, 0))))
    (htm' : tm' ≤ tm) :
    (Memory.spec 0).clientResult s (kernelCore (((n₁, n₂), (k, tm)), kCap)) =
      outBase (n₁ + n₂) tm ∧
    (Memory.spec 0).clientState s (kernelCore (((n₁, n₂), (k, tm)), kCap)) =
      (Memory.spec 0).clientState s3 (do
        Memory.write (outBase (n₁ + n₂) tm + 5 + (n₁' + n₂')) tm'
        Memory.write (outBase (n₁ + n₂) tm) (5 + (n₁' + n₂') + tm')
        Memory.write (outBase (n₁ + n₂) tm + 1) n₁'
        Memory.write (outBase (n₁ + n₂) tm + 2) n₂'
        Memory.write (outBase (n₁ + n₂) tm + 3) k
        Memory.write (outBase (n₁ + n₂) tm + 4) tm'
        pure (outBase (n₁ + n₂) tm)) ∧
    memoryCost (kernelCore (((n₁, n₂), (k, tm)), kCap)) s =
      1 + kernelScratch (n₁ + n₂) tm +
        memoryCost (reduceProg ((n₁ + n₂, tm), kCap)) sAl +
        memoryCost (iterate assignIdStep ((n₁ + n₂, tm), 0) n₁ (0, 0)) sRed +
        memoryCost (iterate assignIdStep ((n₁ + n₂, tm), n₁) n₂ (0, n₁')) s1 +
        memoryCost (iterate emitVtxStep ((n₁ + n₂, tm), n₁' + n₂') (n₁ + n₂) (0, (0, 0))) s2 +
        6 := by
  subst hsAl hsRed hs1 hs2 hs3
  have hsub : n₁' + n₂' - n₁' = n₂' := by omega
  unfold kernelCore; dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [clientResult_bind, clientResult_bind, ite_eq_right hgt,
      clientResult_bind, hr1, clientResult_bind, hr2,
      ite_eq_left ⟨Nat.le_add_right n₁' n₂', hn'_le⟩,
      clientResult_bind, hr3, ite_eq_left htm']
    simp only [clientResult_bind_write, clientResult_pure]
  · rw [clientState_bind, clientState_bind, ite_eq_right hgt,
      clientState_bind, hr1, clientState_bind, hr2,
      ite_eq_left ⟨Nat.le_add_right n₁' n₂', hn'_le⟩,
      clientState_bind, hr3, ite_eq_left htm', hsub]
  · rw [memoryCost_bind', memoryCost_alloc, memoryCost_bind', ite_eq_right hgt,
      memoryCost_bind', hr1, memoryCost_bind', hr2,
      ite_eq_left ⟨Nat.le_add_right n₁' n₂', hn'_le⟩,
      memoryCost_bind', hr3, ite_eq_left htm']
    simp only [memoryCost_bind', memoryCost_write, memoryCost_pure]
    omega

/-- Equation for `kernelMap` in the trivial-no branch. -/
theorem kernelMap_of_gt (I : BipartiteInstance)
    (hgt : 6 * min I.k (I.n₁ + I.n₂) < (kernelReduceResult I).2) :
    kernelMap I = trivialNoInstance := by
  unfold kernelMap; dsimp only; rw [ite_eq_left hgt]

/-- Equation for `kernelMap` in the reduced-graph branch. -/
theorem kernelMap_of_le (I : BipartiteInstance)
    (hle : ¬(6 * min I.k (I.n₁ + I.n₂) < (kernelReduceResult I).2)) :
    let _ := I.decAdj
    kernelMap I =
      { n₁ := (keptLeftList I.G (kernelReduceState I)).length
        n₂ := (keptRightList I.G (kernelReduceState I)).length
        k := I.k
        G := kernelReducedGraph I.G (kernelReduceState I)
        decAdj := decAdjKernelReducedGraph I.G (kernelReduceState I)
        hbip := kernelReducedGraph_isBipartitePartition I.hbip (kernelReduceState I) } := by
  unfold kernelMap; dsimp only; rw [ite_eq_right hle]

/-- Filter characterization of `keptLeftList`. -/
theorem keptLeftList_eq_filter {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (s : Memory.State) :
    keptLeftList G s =
      (List.finRange n₁).filter fun u => s.mem (keepVtxBase (n₁ + n₂) (twoM G) + u.1) == 1 := rfl

/-- Filter characterization of `keptRightList`. -/
theorem keptRightList_eq_filter {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (s : Memory.State) :
    keptRightList G s =
      (List.finRange n₂).filter fun v =>
        s.mem (keepVtxBase (n₁ + n₂) (twoM G) + (n₁ + v.1)) == 1 := rfl

/-- Length bound on `keptLeftList`. -/
theorem length_keptLeftList_le {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (s : Memory.State) : (keptLeftList G s).length ≤ n₁ := by
  simpa [keptLeftList] using List.length_filter_le _ (List.finRange n₁)

/-- Length bound on `keptRightList`. -/
theorem length_keptRightList_le {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (s : Memory.State) : (keptRightList G s).length ≤ n₂ := by
  simpa [keptRightList] using List.length_filter_le _ (List.finRange n₂)

/-- Adjacency characterization for `kernelReducedGraph`. -/
theorem kernelReducedGraph_adj_iff {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (s : Memory.State)
    (x y : Fin (keptLeftList G s).length ⊕ Fin (keptRightList G s).length) :
    (kernelReducedGraph G s).Adj x y ↔
      G.Adj
        (x.map (fun i => (keptLeftList G s)[i.1]) (fun j => (keptRightList G s)[j.1]))
        (y.map (fun i => (keptLeftList G s)[i.1]) (fun j => (keptRightList G s)[j.1])) := Iff.rfl

end Papers.arxiv_2505_05213

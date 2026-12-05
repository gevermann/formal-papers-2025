module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, George B. Mertzios, Paul G.
   Spirakis, "Maintaining Bipartite Colourings on Temporal Graphs on a Budget",
   arXiv:2511.20338, https://arxiv.org/abs/2511.20338. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20338.FPTWordRAMLayout
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Word-RAM Bipartite CSR BFS (`bipartiteBFSProg`)

Implements and certifies `bipartiteBFSProg`, the shared `O(n + |E|)` compressed-sparse-row (CSR)
breadth-first search subroutine used by Section 5 (`main.tex:437–575`) of *Maintaining Bipartite
Colourings on Temporal Graphs on a Budget* (`arXiv:2511.20338`). On any bipartite graph
`G : SimpleGraph (Fin n)` stored in CSR form (`CSRAt`), `bipartiteBFSProg` writes component
identifiers `0, …, c - 1` realizing `G.ConnectedComponent ≃ Fin c` into `compBase[0 .. n - 1]`,
writes a proper `0`/`1` base `2`-colouring into `colBase[0 .. n - 1]`, returns `c`, and uses at
most `9 * n + 10 * G.edgeFinset.card` memory queries.

## Main definitions

* `Papers.arxiv_2511_20338.bipartiteBFSProg`
* `Papers.arxiv_2511_20338.BFSResult`

## Main results

* `Papers.arxiv_2511_20338.bipartiteBFSProg_realizes`
* `Papers.arxiv_2511_20338.bipartiteBFSProg_result_le`
* `Papers.arxiv_2511_20338.preservesAt_bipartiteBFSProg`
* `Papers.arxiv_2511_20338.validHistory_bipartiteBFSProg`
* `Papers.arxiv_2511_20338.BFSResult.card_components_eq`
* `Papers.arxiv_2511_20338.bipartiteBFSProg_spec_and_cost`
-/

public section

namespace Papers.arxiv_2511_20338

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.OddCycleTransversal
  (fillRange fillRange_realizes fillRange_spec preservesAt_fillRange memoryCost_fillRange_le)

attribute [local client_simps] StateTransitionSpec.clientState runClient_read runClient_write
  runClient_ite StateTransitionSpec.clientState_map memoryCost_bind' memoryCost_pure memoryCost_ite

/-! ### CSR Bipartite BFS Subroutines and Realization -/

/-- Single CSR neighbor-relaxation step of `bipartiteBFSProg`. -/
@[expose] def bfsEdgeStep :
    ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((n, arcBase, compBase), (colBase, queueBase, cid, nextCol)), (j, qTail)) => do
    let v ← Memory.read (arcBase + j)
    if v < n then
      let cv ← Memory.read (compBase + v)
      if cv = n ∧ qTail < n then
        Memory.write (compBase + v) cid
        Memory.write (colBase + v) nextCol
        Memory.write (queueBase + qTail) v
        pure (j + 1, qTail + 1)
      else
        pure (j + 1, qTail)
    else
      pure (j + 1, qTail)

private theorem bfsEdgeStep_realizes :
    Realizes .exact bfsEdgeStep
      (WordEncoding.encode (α := ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let (((n, arcBase, compBase), (colBase, queueBase, _, _)), (j, qTail)) := d
        Fits w (arcBase + j + 1) ∧ Fits w (compBase + n) ∧ Fits w (colBase + n) ∧
          Fits w (queueBase + n) ∧ qTail ≤ n)
      (fun _ _ => 0) := by
  unfold bfsEdgeStep
  realize
  all_goals
    obtain ⟨harc, hcomp, hcol, hq, hqt⟩ := h
    first
    | exact harc.of_le (by omega)
    | exact hcomp.of_le (by omega)
    | exact hcol.of_le (by omega)
    | exact hq.of_le (by omega)

private theorem bfsEdgeStep_basic
    (ctx : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) (j qTail : ℕ) (s : Memory.State) :
    let res := (Memory.spec 0).clientResult s (bfsEdgeStep (ctx, (j, qTail)))
    res.1 = j + 1 ∧
    (qTail ≤ ctx.1.1 → res.2 ≤ ctx.1.1) ∧
    memoryCost (bfsEdgeStep (ctx, (j, qTail))) s ≤ 5 ∧
    ((Memory.spec 0).clientState s (bfsEdgeStep (ctx, (j, qTail)))).frontier = s.frontier := by
  rcases ctx with ⟨⟨n, arcBase, compBase⟩, ⟨colBase, queueBase, cid, nextCol⟩⟩
  unfold bfsEdgeStep
  simp only [client_simps]
  by_cases hv : s.mem (arcBase + j) < n
  · simp only [hv, ↓reduceIte, client_simps]
    by_cases hcv : s.mem (compBase + s.mem (arcBase + j)) = n ∧ qTail < n
    · simp only [hcv, and_self, ↓reduceIte, client_simps]
      exact ⟨trivial, fun _ => by omega, by omega, trivial⟩
    · simp only [hcv, ↓reduceIte, client_simps]
      exact ⟨trivial, fun h => h, by omega, trivial⟩
  · simp only [hv, ↓reduceIte, client_simps]
    exact ⟨trivial, fun h => h, by omega, trivial⟩

/-- Single queue-pop step of `bipartiteBFSProg`. -/
@[expose] def bfsPopStep :
    (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((((n, M), (offBase, arcBase)), ((compBase, colBase), (queueBase, cid))), (qHead, qTail)) => do
    let u ← Memory.read (queueBase + qHead)
    if u < n then
      let uCol ← Memory.read (colBase + u)
      let jStart ← Memory.read (offBase + u)
      let jEnd ← Memory.read (offBase + (u + 1))
      if jStart ≤ jEnd ∧ jEnd ≤ M then
        let nextCol := if uCol = 0 then 1 else 0
        let res ← iterate bfsEdgeStep
          ((n, arcBase, compBase), (colBase, queueBase, cid, nextCol))
          (jEnd - jStart) (jStart, qTail)
        pure (qHead + 1, res.2)
      else
        pure (qHead + 1, qTail)
    else
      pure (qHead + 1, qTail)

private theorem bfsPopStep_realizes :
    Realizes .exact bfsPopStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((((n, M), (offBase, arcBase)), ((compBase, colBase), (queueBase, _))),
          (qHead, qTail)) := d
        Fits w (offBase + n + 1) ∧ Fits w (arcBase + M) ∧ Fits w (compBase + n) ∧
          Fits w (colBase + n) ∧ Fits w (queueBase + n) ∧ qHead < n ∧ qTail ≤ n)
      (fun _ _ => 0) := by
  unfold bfsPopStep
  realize [bfsEdgeStep_realizes]
  all_goals
    obtain ⟨hoff, harc, hcomp, hcol, hq, hqh, hqt⟩ := h
    try omega
    try exact hoff.of_le (by omega)
    try exact hcol.of_le (by omega)
    try exact hq.of_le (by omega)
  rcases d with ⟨⟨⟨⟨n, M⟩, ⟨offBase, arcBase⟩⟩, ⟨⟨compBase, colBase⟩, ⟨queueBase, cid⟩⟩⟩,
    ⟨qHead, qTail⟩⟩
  dsimp only at *
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (st : ℕ × ℕ) _ =>
      st.1 + rem = s.mem (offBase + (s.mem (queueBase + qHead) + 1)) ∧ st.2 ≤ n) ?_ ?_
  · intro rem st t ⟨hsum, hst2⟩
    have hb := bfsEdgeStep_basic
      ((n, arcBase, compBase),
        (colBase, queueBase, cid,
          if s.mem (colBase + s.mem (queueBase + qHead)) = 0 then 1 else 0))
      st.1 st.2 t
    dsimp only at hb ⊢
    refine ⟨⟨by split_ifs; exact hoff.of_le (by omega),
      harc.of_le (by omega), hcomp, hcol, hq, hst2⟩, ?_, hb.2.1 hst2⟩
    rw [hb.1]; omega
  · exact ⟨by omega, hqt⟩

private theorem bfsPopStep_basic
    (ctx : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) (qHead qTail : ℕ) (s : Memory.State) :
    let res := (Memory.spec 0).clientResult s (bfsPopStep (ctx, (qHead, qTail)))
    res.1 = qHead + 1 ∧
    (qTail ≤ ctx.1.1.1 → res.2 ≤ ctx.1.1.1) ∧
    1 ≤ memoryCost (bfsPopStep (ctx, (qHead, qTail))) s ∧
    ((Memory.spec 0).clientState s (bfsPopStep (ctx, (qHead, qTail)))).frontier = s.frontier := by
  rcases ctx with ⟨⟨⟨n, M⟩, ⟨offBase, arcBase⟩⟩, ⟨⟨compBase, colBase⟩, ⟨queueBase, cid⟩⟩⟩
  unfold bfsPopStep
  simp only [client_simps]
  by_cases hu : s.mem (queueBase + qHead) < n
  · simp only [hu, ↓reduceIte, client_simps]
    by_cases hj :
        s.mem (offBase + s.mem (queueBase + qHead)) ≤
          s.mem (offBase + (s.mem (queueBase + qHead) + 1)) ∧
        s.mem (offBase + (s.mem (queueBase + qHead) + 1)) ≤ M
    · simp only [hj, and_self, ↓reduceIte, client_simps]
      have hinv : qTail ≤ n →
          ((Memory.spec 0).clientResult s
            (iterate bfsEdgeStep
              ((n, arcBase, compBase),
                (colBase, queueBase, cid,
                  if s.mem (colBase + s.mem (queueBase + qHead)) = 0 then 1 else 0))
              (s.mem (offBase + (s.mem (queueBase + qHead) + 1)) -
                s.mem (offBase + s.mem (queueBase + qHead)))
              (s.mem (offBase + s.mem (queueBase + qHead)), qTail))).2 ≤ n := fun hq =>
        iterate_invariant_of bfsEdgeStep _ (fun _ st _ => st.2 ≤ n)
          (fun _ st t hst => (bfsEdgeStep_basic _ st.1 st.2 t).2.1 hst) hq
      have hfr :
          ((Memory.spec 0).clientState s
            (iterate bfsEdgeStep
              ((n, arcBase, compBase),
                (colBase, queueBase, cid,
                  if s.mem (colBase + s.mem (queueBase + qHead)) = 0 then 1 else 0))
              (s.mem (offBase + (s.mem (queueBase + qHead) + 1)) -
                s.mem (offBase + s.mem (queueBase + qHead)))
              (s.mem (offBase + s.mem (queueBase + qHead)), qTail))).frontier = s.frontier :=
        iterate_invariant_of bfsEdgeStep _ (fun _ _ t => t.frontier = s.frontier)
          (fun _ st t ht => (bfsEdgeStep_basic _ st.1 st.2 t).2.2.2.trans ht) rfl
      exact ⟨trivial, hinv, by omega, hfr⟩
    · simp only [hj, ↓reduceIte, client_simps]
      exact ⟨trivial, fun h => h, by omega, trivial⟩
  · simp only [hu, ↓reduceIte, client_simps]
    exact ⟨trivial, fun h => h, by omega, trivial⟩

/-- Outer vertex-scan step of `bipartiteBFSProg`: launches a BFS whenever `u` is unvisited. -/
@[expose] def bfsOuterStep :
    (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) →
      Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ))
  | ((((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)),
      ((u, cid), (qHead, qTail))) => do
    let cu ← Memory.read (compBase + u)
    if cu = n ∧ qTail < n then
      Memory.write (compBase + u) cid
      Memory.write (colBase + u) 0
      Memory.write (queueBase + qTail) u
      let res ← boundedWhile (fun _ st => st.1 < st.2) bfsPopStep
        (((n, M), (offBase, arcBase)), ((compBase, colBase), (queueBase, cid)))
        n (qHead, qTail + 1)
      pure ((u + 1, cid + 1), res)
    else
      pure ((u + 1, cid), (qHead, qTail))

private theorem bfsOuterStep_realizes :
    Realizes .exact bfsOuterStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w d _ =>
        let ((((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)),
          ((u, cid), (qHead, qTail))) := d
        Fits w (offBase + n + 1) ∧ Fits w (arcBase + M) ∧ Fits w (compBase + n) ∧
          Fits w (colBase + n) ∧ Fits w (queueBase + n) ∧
          u < n ∧ cid ≤ u ∧ qHead ≤ qTail ∧ qTail ≤ n)
      (fun _ _ => 0) := by
  unfold bfsOuterStep
  realize [bfsPopStep_realizes]
  all_goals
    obtain ⟨hoff, harc, hcomp, hcol, hq, hu, hcid, hle, hqt⟩ := h
    try exact hoff.of_le (by omega)
    try exact hcomp.of_le (by omega)
    try exact hcol.of_le (by omega)
    try exact hq.of_le (by omega)
  intro _
  rcases d with ⟨⟨⟨⟨n, M⟩, ⟨offBase, arcBase⟩⟩, ⟨⟨compBase, colBase⟩, queueBase⟩⟩,
    ⟨⟨u, cid⟩, ⟨qHead, qTail⟩⟩⟩
  dsimp only at *
  refine whileSafe_of_rank _ _ _ w _ (fun (st : ℕ × ℕ) _ => st.2 ≤ n)
    (fun (st : ℕ × ℕ) => n - st.1)
    (fun st _ hst h0 => by omega) ?_ ?_ ?_
  · intro st t hst hg
    have hb := bfsPopStep_basic
      (((n, M), (offBase, arcBase)), ((compBase, colBase), (queueBase, cid)))
      st.1 st.2 t
    dsimp only at hst hg hb ⊢
    refine ⟨⟨hoff, harc, hcomp, hcol, hq, by omega, hst⟩, hb.2.1 hst, ?_⟩
    rw [hb.1]; omega
  · omega
  · omega

private theorem bfsOuterStep_basic
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) (st : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    let n := d.1.1.1
    let res := (Memory.spec 0).clientResult s (bfsOuterStep (d, st))
    res.1.1 = st.1.1 + 1 ∧
    res.1.2 ≤ st.1.2 + 1 ∧
    (st.2.1 ≤ st.2.2 → st.2.2 ≤ n → res.2.1 ≤ res.2.2 ∧ res.2.2 ≤ n) ∧
    ((Memory.spec 0).clientState s (bfsOuterStep (d, st))).frontier = s.frontier := by
  rcases d with ⟨⟨⟨n, M⟩, ⟨offBase, arcBase⟩⟩, ⟨⟨compBase, colBase⟩, queueBase⟩⟩
  rcases st with ⟨⟨u, cid⟩, ⟨qHead, qTail⟩⟩
  unfold bfsOuterStep
  simp only [client_simps]
  by_cases hcu : s.mem (compBase + u) = n ∧ qTail < n
  · simp only [hcu, and_self, ↓reduceIte, client_simps]
    let pctx := (((n, M), (offBase, arcBase)), ((compBase, colBase), (queueBase, cid)))
    let s3 : Memory.State :=
      ⟨Function.update (Function.update (Function.update s.mem (compBase + u) cid)
        (colBase + u) 0) (queueBase + qTail) u, s.frontier⟩
    have hwb : qHead ≤ qTail → qTail ≤ n →
        let r := (Memory.spec 0).clientResult s3
          (boundedWhile (fun _ p => p.1 < p.2) bfsPopStep pctx n (qHead, qTail + 1))
        r.1 ≤ r.2 ∧ r.2 ≤ n := by
      intro hle _
      have hqt2 := boundedWhile_invariant_of (fun _ p => p.1 < p.2) bfsPopStep pctx
        (fun p _ => p.2 ≤ n) (fun p t hp _ => (bfsPopStep_basic pctx p.1 p.2 t).2.1 hp)
        n (qHead, qTail + 1) s3 (by omega)
      have hle2 := boundedWhile_invariant_of (fun _ p => p.1 < p.2) bfsPopStep pctx
        (fun p _ => p.1 ≤ p.2)
        (fun p t _ hg => by
          have hb := bfsPopStep_basic pctx p.1 p.2 t
          have hmono : p.2 ≤ ((Memory.spec 0).clientResult t (bfsPopStep (pctx, p))).2 := by
            unfold bfsPopStep
            simp only [pctx, client_simps]
            by_cases hu : t.mem (queueBase + p.1) < n
            · simp only [hu, ↓reduceIte, client_simps]
              by_cases hj :
                  t.mem (offBase + t.mem (queueBase + p.1)) ≤
                    t.mem (offBase + (t.mem (queueBase + p.1) + 1)) ∧
                  t.mem (offBase + (t.mem (queueBase + p.1) + 1)) ≤ M
              · simp only [hj, and_self, ↓reduceIte, client_simps]
                exact iterate_invariant_of bfsEdgeStep _ (fun _ (x : ℕ × ℕ) _ => p.2 ≤ x.2)
                  (fun _ x t' hx => by
                    unfold bfsEdgeStep
                    simp only [client_simps]
                    by_cases hv : t'.mem (arcBase + x.1) < n
                    · simp only [hv, ↓reduceIte, client_simps]
                      by_cases hcv' :
                          t'.mem (compBase + t'.mem (arcBase + x.1)) = n ∧ x.2 < n
                      · simp only [hcv', and_self, ↓reduceIte, client_simps]; omega
                      · simp only [hcv', ↓reduceIte, client_simps]; exact hx
                    · simp only [hv, ↓reduceIte, client_simps]; exact hx) le_rfl
              · simp only [hj, ↓reduceIte, client_simps]; exact le_rfl
            · simp only [hu, ↓reduceIte, client_simps]; exact le_rfl
          rw [hb.1]; omega)
        n (qHead, qTail + 1) s3 (by omega)
      exact ⟨hle2, hqt2⟩
    have hfr := boundedWhile_invariant_of (fun _ p => p.1 < p.2) bfsPopStep pctx
      (fun _ t => t.frontier = s.frontier)
      (fun p t ht _ => (bfsPopStep_basic pctx p.1 p.2 t).2.2.2.trans ht)
      n (qHead, qTail + 1) s3 rfl
    exact ⟨trivial, le_rfl, hwb, hfr⟩
  · simp only [hcu, ↓reduceIte, client_simps]
    exact ⟨trivial, by omega, fun h1 h2 => ⟨h1, h2⟩, trivial⟩

/-- Linear-time bipartite CSR BFS: writes component IDs into `compBase[0 .. n - 1]`, a base proper
`2`-colouring into `colBase[0 .. n - 1]`, and returns the number of connected components. -/
@[expose] def bipartiteBFSProg (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) : Memory.Prog ℕ := do
  let (((n, _), (_, _)), ((compBase, _), _)) := d
  fillRange ((compBase, n), n)
  let res ← iterate bfsOuterStep d n ((0, 0), (0, 0))
  pure res.1.2

theorem bipartiteBFSProg_realizes :
    Realizes .exact bipartiteBFSProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        let (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)) := d
        Fits w (offBase + n + 1) ∧ Fits w (arcBase + M) ∧ Fits w (compBase + n) ∧
          Fits w (colBase + n) ∧ Fits w (queueBase + n))
      (fun _ _ => 0) := by
  unfold bipartiteBFSProg
  realize [fillRange_realizes, bfsOuterStep_realizes]
  all_goals
    obtain ⟨hoff, harc, hcomp, hcol, hq⟩ := h
    try exact hcomp
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (st : (ℕ × ℕ) × (ℕ × ℕ)) _ => st.1.1 + rem = d.1.1.1 ∧ st.1.2 ≤ st.1.1 ∧
      st.2.1 ≤ st.2.2 ∧ st.2.2 ≤ d.1.1.1) ?_ ?_
  · intro rem st t ⟨hsum, hcid, hle, hqt⟩
    have hb := bfsOuterStep_basic d st t
    dsimp only at hb ⊢
    refine ⟨⟨hoff, harc, hcomp, hcol, hq, by omega, hcid, hle, hqt⟩, ?_, ?_, hb.2.2.1 hle hqt⟩
    · rw [hb.1]; omega
    · have := hb.2.1; rw [hb.1]; omega
  · exact ⟨Nat.zero_add _, le_rfl, le_rfl, Nat.zero_le _⟩

theorem bipartiteBFSProg_result_le (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientResult s (bipartiteBFSProg d) ≤ d.1.1.1 ∧
    ((Memory.spec 0).clientState s (bipartiteBFSProg d)).frontier = s.frontier := by
  rcases d with ⟨⟨⟨n, M⟩, ⟨offBase, arcBase⟩⟩, ⟨⟨compBase, colBase⟩, queueBase⟩⟩
  unfold bipartiteBFSProg
  simp only [client_simps]
  have h1 := iterate_invariant_of bfsOuterStep
    (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase))
    (fun rem st t => st.1.1 + rem = n ∧ st.1.2 ≤ st.1.1 ∧ t.frontier = s.frontier)
    (fun rem st t ⟨hsum, hcid, hfr⟩ => by
      have hb := bfsOuterStep_basic
        (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)) st t
      exact ⟨by rw [hb.1]; omega, by have := hb.2.1; rw [hb.1]; omega, hb.2.2.2.trans hfr⟩)
    (n := n) (a := ((0, 0), (0, 0)))
    (s := (Memory.spec 0).clientState s (fillRange ((compBase, n), n)))
    ⟨Nat.zero_add n, le_rfl, frontier_fillRange _ s⟩
  dsimp only [StateTransitionSpec.clientState] at h1
  exact ⟨by omega, h1.2.2⟩

theorem preservesAt_bipartiteBFSProg {a : ℕ}
    {d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)}
    (hcomp : a < d.2.1.1 ∨ d.2.1.1 + d.1.1.1 ≤ a)
    (hcol : a < d.2.1.2 ∨ d.2.1.2 + d.1.1.1 ≤ a)
    (hq : a < d.2.2 ∨ d.2.2 + d.1.1.1 ≤ a) :
    PreservesAt a (bipartiteBFSProg d) := by
  rcases d with ⟨⟨⟨n, M⟩, ⟨offBase, arcBase⟩⟩, ⟨⟨compBase, colBase⟩, queueBase⟩⟩
  dsimp only at hcomp hcol hq
  have hedge : ∀ (ab cid nc : ℕ) (st : ℕ × ℕ),
      PreservesAt a (bfsEdgeStep (((n, ab, compBase), (colBase, queueBase, cid, nc)), st)) := by
    intro ab cid nc ⟨j, qt⟩ t
    unfold bfsEdgeStep
    simp only [client_simps]
    by_cases hv : t.mem (ab + j) < n
    · simp only [hv, ↓reduceIte, client_simps]
      by_cases hcv : t.mem (compBase + t.mem (ab + j)) = n ∧ qt < n
      · simp only [hcv, and_self, ↓reduceIte, client_simps]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      · simp only [hcv, ↓reduceIte, client_simps]
    · simp only [hv, ↓reduceIte, client_simps]
  have hpop : ∀ cid st, PreservesAt a
      (bfsPopStep ((((n, M), (offBase, arcBase)),
        ((compBase, colBase), (queueBase, cid))), st)) := by
    intro cid ⟨qh, qt⟩ t
    unfold bfsPopStep
    simp only [client_simps]
    by_cases hu : t.mem (queueBase + qh) < n
    · simp only [hu, ↓reduceIte, client_simps]
      by_cases hj :
          t.mem (offBase + t.mem (queueBase + qh)) ≤
            t.mem (offBase + (t.mem (queueBase + qh) + 1)) ∧
          t.mem (offBase + (t.mem (queueBase + qh) + 1)) ≤ M
      · simp only [hj, and_self, ↓reduceIte, client_simps]
        exact preservesAt_iterate (fun x => hedge arcBase cid _ x) _ _ t
      · simp only [hj, ↓reduceIte, client_simps]
    · simp only [hu, ↓reduceIte, client_simps]
  intro s
  unfold bipartiteBFSProg
  simp only [client_simps]
  set s1 := (Memory.spec 0).clientState s (fillRange ((compBase, n), n))
  have hs1 : s1.mem a = s.mem a := preservesAt_fillRange hcomp s
  have hloop : ((Memory.spec 0).clientState s1
      (iterate bfsOuterStep (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase))
        n ((0, 0), (0, 0)))).mem a = s1.mem a :=
    (iterate_invariant_of bfsOuterStep
      (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase))
      (fun rem st t => st.1.1 + rem = n ∧ t.mem a = s1.mem a)
      (fun rem st t ⟨hsum, hmem⟩ => by
        have hb := bfsOuterStep_basic
          (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)) st t
        refine ⟨by rw [hb.1]; omega, ?_⟩
        rcases st with ⟨⟨u, cid⟩, ⟨qh, qt⟩⟩
        dsimp only at hsum
        unfold bfsOuterStep
        simp only [client_simps]
        by_cases hcu : t.mem (compBase + u) = n ∧ qt < n
        · simp only [hcu, and_self, ↓reduceIte, client_simps]
          have hwb := preservesAt_boundedWhile (a := a) (fun _ p => p.1 < p.2) bfsPopStep
            (((n, M), (offBase, arcBase)), ((compBase, colBase), (queueBase, cid)))
            (fun p => hpop cid p) n (qh, qt + 1)
            ⟨Function.update (Function.update (Function.update t.mem (compBase + u) cid)
              (colBase + u) 0) (queueBase + qt) u, t.frontier⟩
          dsimp only [StateTransitionSpec.clientState] at hwb
          rw [hwb]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          exact hmem
        · simp only [hcu, ↓reduceIte, client_simps]; exact hmem)
      ⟨Nat.zero_add n, rfl⟩).2
  dsimp only [s1, StateTransitionSpec.clientState] at hloop hs1
  exact hloop.trans hs1

theorem validHistory_bipartiteBFSProg {w : ℕ}
    {d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)} {s : Memory.State}
    (hoff : d.1.2.1 + d.1.1.1 + 1 ≤ s.frontier)
    (harc : d.1.2.2 + d.1.1.2 ≤ s.frontier)
    (hcomp : d.2.1.1 + d.1.1.1 ≤ s.frontier)
    (hcol : d.2.1.2 + d.1.1.1 ≤ s.frontier)
    (hq : d.2.2 + d.1.1.1 ≤ s.frontier)
    (hn : Fits w d.1.1.1) (h1 : Fits w 1) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (bipartiteBFSProg d)) := by
  rcases d with ⟨⟨⟨n, M⟩, ⟨offBase, arcBase⟩⟩, ⟨⟨compBase, colBase⟩, queueBase⟩⟩
  dsimp only at hoff harc hcomp hcol hq hn h1
  unfold bipartiteBFSProg
  refine validHistory_bind_step (validHistory_fillRange_general hcomp hn) ?_
  have hfr1 : ((Memory.spec 0).clientState s (fillRange ((compBase, n), n))).frontier =
      s.frontier :=
    frontier_fillRange _ s
  refine validHistory_bind_step ?_ (validHistory_pure w _ _)
  have hedge : ∀ cid nextCol (rem j qt : ℕ) (t : Memory.State),
      cid ≤ n → nextCol ≤ 1 → j + rem ≤ M → qt ≤ n → t.frontier = s.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (iterate bfsEdgeStep
            ((n, arcBase, compBase), (colBase, queueBase, cid, nextCol)) rem (j, qt))) := by
    intro cid nextCol rem
    induction rem with
    | zero => intro _ _ t _ _ _ _ _; exact validHistory_pure w t _
    | succ rem ih =>
      intro j qt t hcid hnc hjm hqt ht
      have hstep : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (bfsEdgeStep (((n, arcBase, compBase), (colBase, queueBase, cid, nextCol)),
              (j, qt)))) := by
        unfold bfsEdgeStep
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_ite (fun hv => ?_) (fun _ => validHistory_pure w _ _)
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_ite (fun hcv => ?_) (fun _ => validHistory_pure w _ _)
        exact validHistory_write_bind (by omega) (hn.of_le hcid)
          (validHistory_write_bind (by dsimp only; omega) (h1.of_le hnc)
            (validHistory_write_bind (by dsimp only; omega) (hn.of_le (by omega))
              (validHistory_pure w _ _)))
      refine validHistory_bind_step hstep ?_
      have hb := bfsEdgeStep_basic
        ((n, arcBase, compBase), (colBase, queueBase, cid, nextCol)) j qt t
      dsimp only at hb
      exact ih ((Memory.spec 0).clientResult t
          (bfsEdgeStep (((n, arcBase, compBase), (colBase, queueBase, cid, nextCol)), (j, qt)))).1
        ((Memory.spec 0).clientResult t
          (bfsEdgeStep (((n, arcBase, compBase), (colBase, queueBase, cid, nextCol)), (j, qt)))).2
        _ hcid hnc (by rw [hb.1]; omega) (hb.2.1 hqt) (hb.2.2.2.trans ht)
  have hpop : ∀ cid (m qh qt : ℕ) (t : Memory.State),
      cid ≤ n → qt ≤ n → t.frontier = s.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (boundedWhile (fun _ p => p.1 < p.2) bfsPopStep
            (((n, M), (offBase, arcBase)), ((compBase, colBase), (queueBase, cid)))
            m (qh, qt))) := by
    intro cid m
    induction m with
    | zero => intro _ _ t _ _ _; exact validHistory_pure w t _
    | succ m ih =>
      intro qh qt t hcid hqt ht
      unfold boundedWhile
      refine validHistory_ite (fun hg => ?_) (fun _ => validHistory_pure w _ _)
      have hstep : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (bfsPopStep ((((n, M), (offBase, arcBase)), ((compBase, colBase), (queueBase, cid))),
              (qh, qt)))) := by
        unfold bfsPopStep
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_ite (fun hu => ?_) (fun _ => validHistory_pure w _ _)
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_ite (fun hj => ?_) (fun _ => validHistory_pure w _ _)
        refine validHistory_bind_step
          (hedge cid _ _ _ qt t hcid (by split_ifs <;> omega) (by omega) hqt ht)
          (validHistory_pure w _ _)
      refine validHistory_bind_step hstep ?_
      have hb := bfsPopStep_basic
        (((n, M), (offBase, arcBase)), ((compBase, colBase), (queueBase, cid))) qh qt t
      exact ih _ _ _ hcid (hb.2.1 hqt) (hb.2.2.2.trans ht)
  have houter : ∀ rem (st : (ℕ × ℕ) × (ℕ × ℕ)) (t : Memory.State),
      st.1.1 + rem = n → st.1.2 ≤ st.1.1 → st.2.1 ≤ st.2.2 → st.2.2 ≤ n →
      t.frontier = s.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (iterate bfsOuterStep
            (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)) rem st)) := by
    intro rem
    induction rem with
    | zero => intro _ t _ _ _ _ _; exact validHistory_pure w t _
    | succ rem ih =>
      rintro ⟨⟨u, cid⟩, ⟨qh, qt⟩⟩ t hsum hcid hle hqt ht
      dsimp only at hsum hcid hle hqt
      dsimp only [iterate]
      have hstep : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (bfsOuterStep ((((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)),
              ((u, cid), (qh, qt))))) := by
        unfold bfsOuterStep
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_ite (fun hcu => ?_) (fun _ => validHistory_pure w _ _)
        refine validHistory_write_bind (by omega) (hn.of_le (by omega))
          (validHistory_write_bind (by dsimp only; omega) (fits_zero w)
            (validHistory_write_bind (by dsimp only; omega) (hn.of_le (by omega)) ?_))
        refine validHistory_bind_step
          (hpop cid n qh (qt + 1) _ (by omega) (by omega) ht)
          (validHistory_pure w _ _)
      refine validHistory_bind_step hstep ?_
      have hb := bfsOuterStep_basic
        (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)) ((u, cid), (qh, qt)) t
      dsimp only at hb
      exact ih _ _ (by rw [hb.1]; omega) (by have := hb.2.1; rw [hb.1]; omega)
        (hb.2.2.1 hle hqt).1 (hb.2.2.1 hle hqt).2 (hb.2.2.2.trans ht)
  exact houter n ((0, 0), (0, 0)) _ (Nat.zero_add n) le_rfl le_rfl (Nat.zero_le n) hfr1

/-! ### Semantic Specification & Linear-Time Cost of `bipartiteBFSProg` -/

/-- Postcondition of `bipartiteBFSProg` on a bipartite graph `G : SimpleGraph (Fin n)`:
`compBase[0 .. n - 1]` stores component IDs in `Fin numComp` realizing `G.ConnectedComponent ≃
Fin numComp`, and `colBase[0 .. n - 1]` stores a `0`/`1` proper `2`-colouring of `G`. -/
@[expose] def BFSResult {n : ℕ} (G : SimpleGraph (Fin n)) (numComp compBase colBase : ℕ)
    (s : Memory.State) : Prop :=
  numComp ≤ n ∧
  (∀ v : Fin n, s.mem (compBase + v.1) < numComp) ∧
  (∀ c < numComp, ∃ r : Fin n, s.mem (compBase + r.1) = c) ∧
  (∀ u v : Fin n, G.Reachable u v ↔ s.mem (compBase + u.1) = s.mem (compBase + v.1)) ∧
  (∀ v : Fin n, s.mem (colBase + v.1) ≤ 1) ∧
  (∀ u v : Fin n, G.Adj u v → s.mem (colBase + u.1) ≠ s.mem (colBase + v.1))

theorem BFSResult.card_components_eq {n : ℕ} {G : SimpleGraph (Fin n)}
    [Fintype G.ConnectedComponent] {numComp compBase colBase : ℕ} {s : Memory.State}
    (h : BFSResult G numComp compBase colBase s) :
    Fintype.card G.ConnectedComponent = numComp := by
  obtain ⟨_, hlt, hsurj, hreach, _, _⟩ := h
  let f : G.ConnectedComponent → Fin numComp := fun K =>
    K.lift (fun v => ⟨s.mem (compBase + v.1), hlt v⟩) fun u v w _ =>
      Fin.ext ((hreach u v).mp ⟨w⟩)
  have hbij : Function.Bijective f := by
    constructor
    · intro K₁ K₂ heq
      revert heq
      refine K₁.ind fun u => K₂.ind fun v heq => ?_
      exact SimpleGraph.ConnectedComponent.sound
        ((hreach u v).mpr (congrArg (Fin.val (n := numComp)) heq))
    · intro c
      obtain ⟨r, hr⟩ := hsurj c.1 c.isLt
      exact ⟨G.connectedComponentMk r, Fin.ext hr⟩
  rw [Fintype.card_of_bijective hbij, Fintype.card_fin]

private structure BFSStateInv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (offBase arcBase baseOff compBase colBase queueBase : ℕ)
    (φ₀ : G.Coloring Bool) (numCid qHead qTail : ℕ) (t : Memory.State) : Prop where
  csr : CSRAt G offBase arcBase baseOff t
  hq_le : qHead ≤ qTail
  hqt_le : qTail ≤ n
  hcid_le : numCid ≤ qTail
  hq_lt : ∀ i < qTail, t.mem (queueBase + i) < n
  hq_inj : ∀ i < qTail, ∀ j < qTail, t.mem (queueBase + i) = t.mem (queueBase + j) → i = j
  hvis_iff : ∀ v : Fin n, t.mem (compBase + v.1) < n ↔ ∃ i < qTail, t.mem (queueBase + i) = v.1
  hcomp_le : ∀ v : Fin n, t.mem (compBase + v.1) ≤ n
  hcomp_lt : ∀ v : Fin n, t.mem (compBase + v.1) < n → t.mem (compBase + v.1) < numCid
  hpop_closed : ∀ i < qHead, ∀ (v w : Fin n), t.mem (queueBase + i) = v.1 → G.Adj v w →
    t.mem (compBase + w.1) < n ∧ t.mem (compBase + w.1) = t.mem (compBase + v.1)
  htail_cid : ∀ i, qHead ≤ i → i < qTail → t.mem (compBase + t.mem (queueBase + i)) + 1 = numCid
  hroots : ∀ c < numCid, ∃ r : Fin n, t.mem (compBase + r.1) = c ∧
    ∀ v : Fin n, t.mem (compBase + v.1) = c → G.Reachable r v
  hcol : ∃ flip : ℕ → Bool, ∀ v : Fin n, t.mem (compBase + v.1) < n →
    t.mem (colBase + v.1) ≤ 1 ∧
      (t.mem (colBase + v.1) == 1) = xor (φ₀ v) (flip (t.mem (compBase + v.1)))

private def bfsPotential {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (queueBase qHead : ℕ) (t : Memory.State) : ℕ :=
  4 * (n - qHead) +
    5 * ∑ v : Fin n, if (∃ i < qHead, t.mem (queueBase + i) = v.1) then 0 else G.degree v

private theorem bfsStateInv_qTail_lt_of_unvisited {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {offBase arcBase baseOff compBase colBase queueBase : ℕ}
    {φ₀ : G.Coloring Bool} {numCid qHead qTail : ℕ} {t : Memory.State}
    (inv : BFSStateInv G offBase arcBase baseOff compBase colBase queueBase φ₀ numCid qHead qTail t)
    {v : Fin n} (hunv : t.mem (compBase + v.1) = n) : qTail < n := by
  by_contra hge
  have hEq : qTail = n := by have := inv.hqt_le; omega
  let f : Fin qTail → Fin n := fun i => ⟨t.mem (queueBase + i.1), inv.hq_lt i.1 i.isLt⟩
  have hinj : Function.Injective f := fun i j h =>
    Fin.ext (inv.hq_inj i.1 i.isLt j.1 j.isLt (congrArg Fin.val h))
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hEq]⟩
  obtain ⟨i, hi⟩ := hbij.2 v
  have hvis := (inv.hvis_iff v).mpr ⟨i.1, i.isLt, congrArg Fin.val hi⟩
  omega

private theorem bfsEdgeStep_preserves_inv {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {offBase arcBase baseOff compBase colBase queueBase : ℕ}
    {φ₀ : G.Coloring Bool} {cid qHead qTail : ℕ} {u : Fin n} {j : ℕ} {t : Memory.State}
    (hoff_disj : offBase + (n + 1) ≤ compBase)
    (harc_disj : arcBase + baseOff + 2 * G.edgeFinset.card ≤ compBase)
    (hcc : compBase + n ≤ colBase) (hcq : colBase + n ≤ queueBase)
    (inv : BFSStateInv G offBase arcBase baseOff compBase colBase queueBase
      φ₀ (cid + 1) qHead qTail t)
    (hqh_lt : qHead < qTail)
    (hu_eq : t.mem (queueBase + qHead) = u.1)
    (hu_cid : t.mem (compBase + u.1) = cid)
    (hj : j < (adjList G u).length)
    (hprev : ∀ r (hr : r < j), ∀ w : Fin n, (adjList G u)[r]'(by omega) = w.1 →
      t.mem (compBase + w.1) < n ∧ t.mem (compBase + w.1) = cid) :
    let uCol := t.mem (colBase + u.1)
    let nextCol := if uCol = 0 then 1 else 0
    let st' := (Memory.spec 0).clientResult t
      (bfsEdgeStep (((n, arcBase, compBase), (colBase, queueBase, cid, nextCol)),
        (baseOff + csrOffset G u.1 + j, qTail)))
    let t' := (Memory.spec 0).clientState t
      (bfsEdgeStep (((n, arcBase, compBase), (colBase, queueBase, cid, nextCol)),
        (baseOff + csrOffset G u.1 + j, qTail)))
    st'.1 = baseOff + csrOffset G u.1 + (j + 1) ∧
    qTail ≤ st'.2 ∧
    BFSStateInv G offBase arcBase baseOff compBase colBase queueBase φ₀ (cid + 1) qHead st'.2 t' ∧
    (∀ i < qHead + 1, t'.mem (queueBase + i) = t.mem (queueBase + i)) ∧
    t'.mem (colBase + u.1) = t.mem (colBase + u.1) ∧
    t'.mem (compBase + u.1) = cid ∧
    (∀ r (hr : r < j + 1), ∀ w : Fin n, (adjList G u)[r]'(by omega) = w.1 →
      t'.mem (compBase + w.1) < n ∧ t'.mem (compBase + w.1) = cid) := by
  intro uCol nextCol
  have harc_val : t.mem (arcBase + (baseOff + csrOffset G u.1 + j)) = (adjList G u)[j]'hj := by
    have haddr : arcBase + (baseOff + csrOffset G u.1 + j) =
        arcBase + baseOff + csrOffset G u.1 + j := by omega
    rw [haddr]
    exact inv.csr.2 u j hj
  have hmem_adj : (adjList G u)[j]'hj ∈ adjList G u := List.getElem_mem hj
  obtain ⟨hv_lt, hadj_uv⟩ := (mem_adjList_iff G u _).mp hmem_adj
  let v : Fin n := ⟨(adjList G u)[j]'hj, hv_lt⟩
  have hvu_ne : v ≠ u := fun h => by simp [v, h] at hadj_uv
  have hu_vis : t.mem (compBase + u.1) < n := by have := inv.hcid_le; have := inv.hqt_le; omega
  dsimp only
  unfold bfsEdgeStep
  simp only [client_simps, harc_val, hv_lt, ↓reduceIte]
  by_cases hcv : t.mem (compBase + v.1) = n
  · have hqt_lt : qTail < n := bfsStateInv_qTail_lt_of_unvisited inv hcv
    have hcv' : t.mem (compBase + (adjList G u)[j]'hj) = n := hcv
    simp only [hcv', hqt_lt, and_self, ↓reduceIte, client_simps]
    set m1 := Function.update t.mem (compBase + v.1) cid
    set m2 := Function.update m1 (colBase + v.1) nextCol
    set m3 := Function.update m2 (queueBase + qTail) v.1
    set t3 : Memory.State := ⟨m3, t.frontier⟩
    have hm3_below : ∀ a < compBase, t3.mem a = t.mem a := fun a ha => by
      dsimp only [t3, m3, m2, m1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    have hm3_comp : ∀ x : Fin n,
        t3.mem (compBase + x.1) = if x = v then cid else t.mem (compBase + x.1) := by
      intro x
      dsimp only [t3, m3, m2, m1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      by_cases hx : x = v
      · subst hx; simp
      · have hne : compBase + x.1 ≠ compBase + v.1 := fun h => hx (Fin.ext (by omega))
        simp only [Function.update_of_ne hne, hx, ↓reduceIte]
    have hm3_col : ∀ x : Fin n,
        t3.mem (colBase + x.1) = if x = v then nextCol else t.mem (colBase + x.1) := by
      intro x
      dsimp only [t3, m3, m2, m1]
      rw [Function.update_of_ne (by omega)]
      by_cases hx : x = v
      · subst hx; simp
      · have hne : colBase + x.1 ≠ colBase + v.1 := fun h => hx (Fin.ext (by omega))
        rw [Function.update_of_ne hne, Function.update_of_ne (by omega)]
        simp only [hx, ↓reduceIte]
    have hm3_q : ∀ i < qTail + 1,
        t3.mem (queueBase + i) = if i = qTail then v.1 else t.mem (queueBase + i) := by
      intro i hi
      dsimp only [t3, m3, m2, m1]
      by_cases hq : i = qTail
      · subst hq; simp
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        simp only [hq, ↓reduceIte]
    have hcid_lt_n : cid < n := by have := inv.hcid_le; omega
    have hcid_le_qt : cid + 1 ≤ qTail + 1 := by have := inv.hcid_le; omega
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, by omega, by omega, hcid_le_qt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · constructor
        · intro i hi
          rw [hm3_below _ (by omega)]
          exact inv.csr.1 i hi
        · intro x r hr
          have htot : csrOffset G x.1 + r < 2 * G.edgeFinset.card := by
            have h1 := csrOffset_succ G x
            have h2 := csrOffset_mono G (show x.1 + 1 ≤ n by omega)
            have h3 := csrOffset_top G
            omega
          rw [hm3_below _ (by omega)]
          exact inv.csr.2 x r hr
      · intro i hi
        rw [hm3_q i hi]
        split_ifs
        · exact hv_lt
        · exact inv.hq_lt i (by omega)
      · intro i hi j' hj' heq
        rw [hm3_q i hi, hm3_q j' hj'] at heq
        split_ifs at heq with hi' hj''
        · omega
        · exfalso
          have := (inv.hvis_iff v).mpr ⟨j', by omega, heq.symm⟩
          omega
        · exfalso
          have := (inv.hvis_iff v).mpr ⟨i, by omega, heq⟩
          omega
        · exact inv.hq_inj i (by omega) j' (by omega) heq
      · intro x
        rw [hm3_comp x]
        split_ifs with hx
        · subst hx
          exact ⟨fun _ => ⟨qTail, by omega, by rw [hm3_q qTail (by omega)]; simp⟩,
            fun _ => hcid_lt_n⟩
        · constructor
          · intro hlt
            obtain ⟨i, hi, heq⟩ := (inv.hvis_iff x).mp hlt
            exact ⟨i, by omega, by rw [hm3_q i (by omega)]; simp [show i ≠ qTail by omega, heq]⟩
          · rintro ⟨i, hi, heq⟩
            rw [hm3_q i hi] at heq
            split_ifs at heq with hq
            · exfalso; exact hx (Fin.ext heq.symm)
            · exact (inv.hvis_iff x).mpr ⟨i, by omega, heq⟩
      · intro x
        rw [hm3_comp x]
        split_ifs
        · omega
        · exact inv.hcomp_le x
      · intro x hlt
        rw [hm3_comp x] at hlt ⊢
        split_ifs at hlt ⊢
        · omega
        · exact inv.hcomp_lt x hlt
      · intro i hi x w hqi hadj
        have hne_iq : i ≠ qTail := by omega
        rw [hm3_q i (by omega)] at hqi
        simp only [hne_iq, ↓reduceIte] at hqi
        obtain ⟨hw_vis, hw_eq⟩ := inv.hpop_closed i hi x w hqi hadj
        have hxv : x ≠ v := fun h => by
          have := (inv.hvis_iff v).mpr ⟨i, by omega, h ▸ hqi⟩
          omega
        have hwv : w ≠ v := fun h => by subst h; omega
        rw [hm3_comp w, hm3_comp x]
        simp only [hwv, hxv, ↓reduceIte]
        exact ⟨hw_vis, hw_eq⟩
      · intro i hi1 hi2
        rw [hm3_q i hi2]
        split_ifs with hq
        · simp only [hm3_comp v, ↓reduceIte]
        · have hxlt := inv.hq_lt i (by omega)
          let x : Fin n := ⟨t.mem (queueBase + i), hxlt⟩
          have hxv : x ≠ v := fun h => by
            have := (inv.hvis_iff v).mpr ⟨i, by omega, congrArg Fin.val h⟩
            omega
          have hxeq : t3.mem (compBase + x.1) = t.mem (compBase + x.1) := by
            rw [hm3_comp x]; simp only [hxv, ↓reduceIte]
          change t3.mem (compBase + x.1) + 1 = cid + 1
          rw [hxeq]
          exact inv.htail_cid i hi1 (by omega)
      · intro c hc
        obtain ⟨r, hr_c, hr_reach⟩ := inv.hroots c hc
        have hrv : r ≠ v := fun h => by subst h; omega
        refine ⟨r, by rw [hm3_comp r]; simp only [hrv, ↓reduceIte]; exact hr_c, fun x hx => ?_⟩
        rw [hm3_comp x] at hx
        split_ifs at hx with hxv
        · subst hxv hx
          have hru : G.Reachable r u := hr_reach u hu_cid
          exact hru.trans (SimpleGraph.Adj.reachable hadj_uv)
        · exact hr_reach x hx
      · obtain ⟨flip, hflip⟩ := inv.hcol
        refine ⟨flip, fun x hx => ?_⟩
        rw [hm3_comp x] at hx ⊢
        rw [hm3_col x]
        split_ifs at hx ⊢ with hxv
        · subst hxv
          obtain ⟨hu_le, hu_xor⟩ := hflip u hu_vis
          rw [hu_cid] at hu_xor
          have hφ : φ₀ u ≠ φ₀ v := φ₀.valid hadj_uv
          refine ⟨by dsimp only [nextCol]; split_ifs <;> omega, ?_⟩
          have hnc : (nextCol == 1) = !(uCol == 1) := by
            dsimp only [nextCol, uCol]
            have : t.mem (colBase + u.1) = 0 ∨ t.mem (colBase + u.1) = 1 := by omega
            rcases this with h0 | h0 <;> simp [h0]
          rw [hnc, hu_xor]
          cases ha : φ₀ u <;> cases hb : φ₀ v <;> cases flip cid <;> simp_all
        · exact hflip x hx
    · intro i hi
      have hne_iq : i ≠ qTail := by omega
      change t3.mem (queueBase + i) = t.mem (queueBase + i)
      rw [hm3_q i (by omega)]; simp only [hne_iq, ↓reduceIte]
    · change t3.mem (colBase + u.1) = t.mem (colBase + u.1)
      rw [hm3_col u]; simp only [hvu_ne.symm, ↓reduceIte]
    · change t3.mem (compBase + u.1) = cid
      rw [hm3_comp u]; simp only [hvu_ne.symm, ↓reduceIte]; exact hu_cid
    · intro r hr w hw
      change t3.mem (compBase + w.1) < n ∧ t3.mem (compBase + w.1) = cid
      by_cases hlt : r < j
      · obtain ⟨hw_vis, hw_eq⟩ := hprev r hlt w hw
        have hwv : w ≠ v := fun h => by subst h; omega
        rw [hm3_comp w]; simp only [hwv, ↓reduceIte]
        exact ⟨hw_vis, hw_eq⟩
      · have hrj : r = j := by omega
        subst hrj
        have hwv : w = v := Fin.ext hw.symm
        subst hwv
        rw [hm3_comp v]; simp only [↓reduceIte]
        exact ⟨hcid_lt_n, trivial⟩
  · have hcv' : t.mem (compBase + (adjList G u)[j]'hj) ≠ n := hcv
    simp only [hcv', false_and, ↓reduceIte, client_simps]
    have hv_vis : t.mem (compBase + v.1) < n := by have := inv.hcomp_le v; omega
    have hv_cid : t.mem (compBase + v.1) = cid := by
      obtain ⟨k, hk, hqk⟩ := (inv.hvis_iff v).mp hv_vis
      by_cases hkh : k < qHead
      · have hcl := inv.hpop_closed k hkh v u hqk hadj_uv.symm
        omega
      · have htc := inv.htail_cid k (by omega) hk
        rw [hqk] at htc
        omega
    refine ⟨by omega, le_rfl, inv, fun _ _ => trivial, trivial, hu_cid, fun r hr w hw => ?_⟩
    by_cases hlt : r < j
    · exact hprev r hlt w hw
    · have hrj : r = j := by omega
      subst hrj
      have hwv : w = v := Fin.ext hw.symm
      subst hwv
      exact ⟨hv_vis, hv_cid⟩

private theorem bfsPopStep_preserves_inv_and_cost {n M : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {offBase arcBase baseOff compBase colBase queueBase : ℕ}
    {φ₀ : G.Coloring Bool} {cid qHead qTail : ℕ} {t : Memory.State}
    (hM : baseOff + 2 * G.edgeFinset.card ≤ M)
    (hoff_disj : offBase + (n + 1) ≤ compBase)
    (harc_disj : arcBase + baseOff + 2 * G.edgeFinset.card ≤ compBase)
    (hcc : compBase + n ≤ colBase) (hcq : colBase + n ≤ queueBase)
    (inv : BFSStateInv G offBase arcBase baseOff compBase colBase queueBase
      φ₀ (cid + 1) qHead qTail t)
    (hg : qHead < qTail) :
    let ctx := (((n, M), (offBase, arcBase)), ((compBase, colBase), (queueBase, cid)))
    let st' := (Memory.spec 0).clientResult t (bfsPopStep (ctx, (qHead, qTail)))
    let t' := (Memory.spec 0).clientState t (bfsPopStep (ctx, (qHead, qTail)))
    st'.1 = qHead + 1 ∧
    BFSStateInv G offBase arcBase baseOff compBase colBase queueBase φ₀ (cid + 1) st'.1 st'.2 t' ∧
    memoryCost (bfsPopStep (ctx, (qHead, qTail))) t + bfsPotential G queueBase st'.1 t' ≤
      bfsPotential G queueBase qHead t := by
  intro ctx
  have hu_lt : t.mem (queueBase + qHead) < n := inv.hq_lt qHead (by omega)
  let u : Fin n := ⟨t.mem (queueBase + qHead), hu_lt⟩
  have hu_cid : t.mem (compBase + u.1) = cid := by
    have h := inv.htail_cid qHead le_rfl hg
    change t.mem (compBase + u.1) + 1 = cid + 1 at h
    omega
  have hjS : t.mem (offBase + u.1) = baseOff + csrOffset G u.1 := inv.csr.1 u.1 (by omega)
  have hjE : t.mem (offBase + (u.1 + 1)) = baseOff + csrOffset G (u.1 + 1) :=
    inv.csr.1 (u.1 + 1) (by omega)
  have hsucc := csrOffset_succ G u
  have htop : csrOffset G (u.1 + 1) ≤ 2 * G.edgeFinset.card := by
    rw [← csrOffset_top G]; exact csrOffset_mono G (by omega)
  have hj_le : baseOff + csrOffset G u.1 ≤ baseOff + csrOffset G (u.1 + 1) ∧
      baseOff + csrOffset G (u.1 + 1) ≤ M := by omega
  have hdiff :
      baseOff + csrOffset G (u.1 + 1) - (baseOff + csrOffset G u.1) = (adjList G u).length := by
    omega
  dsimp only
  unfold bfsPopStep
  simp only [ctx, client_simps]
  have hu_eq : t.mem (queueBase + qHead) = u.1 := rfl
  rw [hu_eq]
  simp only [u.isLt, ↓reduceIte, client_simps, hjS, hjE, hj_le, and_self, hdiff]
  let ectx := ((n, arcBase, compBase),
    (colBase, queueBase, cid, if t.mem (colBase + u.1) = 0 then 1 else 0))
  let InvE : ℕ → ℕ × ℕ → Memory.State → Prop := fun rem st s' =>
    ∃ (j : ℕ) (hjle : j ≤ (adjList G u).length),
      j + rem = (adjList G u).length ∧
      st.1 = baseOff + csrOffset G u.1 + j ∧
      BFSStateInv G offBase arcBase baseOff compBase colBase queueBase φ₀ (cid + 1) qHead st.2 s' ∧
      qHead < st.2 ∧
      (∀ i < qHead + 1, s'.mem (queueBase + i) = t.mem (queueBase + i)) ∧
      s'.mem (colBase + u.1) = t.mem (colBase + u.1) ∧
      s'.mem (compBase + u.1) = cid ∧
      (∀ r (hr : r < j), ∀ w : Fin n, (adjList G u)[r]'(by omega) = w.1 →
        s'.mem (compBase + w.1) < n ∧ s'.mem (compBase + w.1) = cid)
  have hloop : InvE 0
      ((Memory.spec 0).clientResult t
        (iterate bfsEdgeStep ectx (adjList G u).length (baseOff + csrOffset G u.1, qTail)))
      ((Memory.spec 0).clientState t
        (iterate bfsEdgeStep ectx (adjList G u).length (baseOff + csrOffset G u.1, qTail))) := by
    refine iterate_invariant_of bfsEdgeStep ectx InvE ?_
      ⟨0, Nat.zero_le _, Nat.zero_add _, by omega, inv, hg, fun _ _ => rfl, rfl, hu_cid,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    intro rem st s' ⟨j, hjle, hsum, hst1, inv', hqh', hqeq, hcoleq, hcompeq, hprev⟩
    have hjlt : j < (adjList G u).length := by omega
    have hu_eq' : s'.mem (queueBase + qHead) = u.1 := (hqeq qHead (by omega)).trans rfl
    have hestep := bfsEdgeStep_preserves_inv hoff_disj harc_disj hcc hcq inv' hqh' hu_eq' hcompeq
      hjlt hprev
    dsimp only at hestep
    have hectxeq : ((n, arcBase, compBase),
        (colBase, queueBase, cid, if s'.mem (colBase + u.1) = 0 then 1 else 0)) = ectx := by
      dsimp only [ectx]; rw [hcoleq]
    have hst_eq : (st.1, st.2) = (baseOff + csrOffset G u.1 + j, st.2) := Prod.ext hst1 rfl
    rw [hectxeq] at hestep
    have hst_pair : bfsEdgeStep (ectx, st) =
        bfsEdgeStep (ectx, (baseOff + csrOffset G u.1 + j, st.2)) := by
      rw [← hst_eq]
    rw [hst_pair]
    obtain ⟨h1, hmono, h2, h3, h4, h5, h6⟩ := hestep
    exact ⟨j + 1, by omega, by omega, h1, h2, by omega,
      fun i hi => (h3 i hi).trans (hqeq i hi), h4.trans hcoleq, h5, h6⟩
  obtain ⟨j, _, hsum, _, invF, hqhF, hqeqF, _, hcompF, hallF⟩ := hloop
  have hjF : j = (adjList G u).length := by omega
  subst hjF
  have hcost_e : memoryCost
      (iterate bfsEdgeStep ectx (adjList G u).length (baseOff + csrOffset G u.1, qTail)) t ≤
      5 * (adjList G u).length :=
    memoryCost_iterate_le_of bfsEdgeStep 5 ectx
      (fun st s' => (bfsEdgeStep_basic _ st.1 st.2 s').2.2.1) _ _ _
  rw [length_adjList] at hcost_e
  dsimp only [ectx] at hqhF
  refine ⟨trivial, ?_, ?_⟩
  · refine ⟨invF.csr, by omega, invF.hqt_le, invF.hcid_le, invF.hq_lt, invF.hq_inj,
      invF.hvis_iff, invF.hcomp_le, invF.hcomp_lt, ?_,
      fun i hi1 hi2 => invF.htail_cid i (by omega) hi2, invF.hroots, invF.hcol⟩
    intro i hi v w hqi hadj
    by_cases hilt : i < qHead
    · exact invF.hpop_closed i hilt v w hqi hadj
    · have hieq : i = qHead := by omega
      rw [hieq] at hqi
      have hvu : v = u := Fin.ext (hqi.symm.trans (hqeqF qHead (by omega)))
      subst hvu
      have hwmem : w.1 ∈ adjList G u := (mem_adjList_iff G u w.1).mpr ⟨w.isLt, hadj⟩
      obtain ⟨r, hr, hrw⟩ := List.mem_iff_getElem.mp hwmem
      obtain ⟨hvis_w, hcid_w⟩ := hallF r hr w hrw
      exact ⟨hvis_w, hcid_w.trans hcompF.symm⟩
  · set t' := (Memory.spec 0).clientState t
      (iterate bfsEdgeStep ectx (adjList G u).length (baseOff + csrOffset G u.1, qTail))
    have hpot : bfsPotential G queueBase qHead t =
        bfsPotential G queueBase (qHead + 1) t' + 4 + 5 * G.degree u := by
      unfold bfsPotential
      have hqh_lt_n : qHead < n := by have := inv.hqt_le; omega
      have hsum_eq :
          (∑ v : Fin n, if (∃ i < qHead, t.mem (queueBase + i) = v.1) then 0 else G.degree v) =
          (∑ v : Fin n, if (∃ i < qHead + 1, t'.mem (queueBase + i) = v.1) then 0 else G.degree v) +
            G.degree u := by
        have hpoint : ∀ v : Fin n,
            (if (∃ i < qHead, t.mem (queueBase + i) = v.1) then 0 else G.degree v) =
            (if (∃ i < qHead + 1, t'.mem (queueBase + i) = v.1) then 0 else G.degree v) +
            (if v = u then G.degree u else 0) := by
          intro v
          by_cases hvu : v = u
          · subst hvu
            have hnot : ¬∃ i < qHead, t.mem (queueBase + i) = u.1 := by
              rintro ⟨i, hi, heq⟩
              have := inv.hq_inj i (by omega) qHead (by omega) heq
              omega
            have hyes : ∃ i < qHead + 1, t'.mem (queueBase + i) = u.1 :=
              ⟨qHead, by omega, hqeqF qHead (by omega)⟩
            simp only [hnot, hyes, ↓reduceIte, zero_add]
          · have hiff : (∃ i < qHead, t.mem (queueBase + i) = v.1) ↔
                (∃ i < qHead + 1, t'.mem (queueBase + i) = v.1) := by
              constructor
              · rintro ⟨i, hi, heq⟩
                exact ⟨i, by omega, (hqeqF i (by omega)).trans heq⟩
              · rintro ⟨i, hi, heq⟩
                rw [hqeqF i hi] at heq
                by_cases hlt : i < qHead
                · exact ⟨i, hlt, heq⟩
                · have hieq : i = qHead := by omega
                  rw [hieq] at heq
                  exact absurd (Fin.ext heq.symm) hvu
            by_cases hp : ∃ i < qHead, t.mem (queueBase + i) = v.1
            · have hp' := hiff.mp hp
              simp only [hvu, hp, hp', ↓reduceIte, add_zero]
            · have hp' : ¬∃ i < qHead + 1, t'.mem (queueBase + i) = v.1 := mt hiff.mpr hp
              simp only [hvu, hp, hp', ↓reduceIte, add_zero]
        simp_rw [hpoint, Finset.sum_add_distrib]
        simp
      rw [hsum_eq]
      omega
    dsimp only [t', ectx, StateTransitionSpec.clientState] at hpot hcost_e ⊢
    rw [length_adjList] at hpot ⊢
    omega

/-- Full functional correctness and linear `9 * n + 10 * |E|` memory-query cost of
`bipartiteBFSProg` on any bipartite graph `G : SimpleGraph (Fin n)`. -/
theorem bipartiteBFSProg_spec_and_cost {n M : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) {offBase arcBase baseOff compBase colBase queueBase : ℕ}
    {s : Memory.State} (hcsr : CSRAt G offBase arcBase baseOff s)
    (hM : baseOff + 2 * G.edgeFinset.card ≤ M)
    (hoff_disj : offBase + (n + 1) ≤ compBase)
    (harc_disj : arcBase + baseOff + 2 * G.edgeFinset.card ≤ compBase)
    (hcc : compBase + n ≤ colBase) (hcq : colBase + n ≤ queueBase) :
    let d := (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase))
    let numComp := (Memory.spec 0).clientResult s (bipartiteBFSProg d)
    let s' := (Memory.spec 0).clientState s (bipartiteBFSProg d)
    BFSResult G numComp compBase colBase s' ∧
    memoryCost (bipartiteBFSProg d) s ≤ 9 * n + 10 * G.edgeFinset.card := by
  obtain ⟨φ₀⟩ := isBipartite_iff_nonempty_coloring_bool.mp hBip
  let d := (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase))
  dsimp only
  unfold bipartiteBFSProg
  simp only [client_simps]
  set s1 := (Memory.spec 0).clientState s (fillRange ((compBase, n), n))
  have hcost_fill : memoryCost (fillRange ((compBase, n), n)) s ≤ n :=
    memoryCost_fillRange_le ((compBase, n), n) s
  have hcsr1 : CSRAt G offBase arcBase baseOff s1 := by
    constructor
    · intro i hi
      dsimp only [s1]
      rw [preservesAt_fillRange (a := offBase + i) (by left; omega) s]
      exact hcsr.1 i hi
    · intro u j hj
      have htot : csrOffset G u.1 + j < 2 * G.edgeFinset.card := by
        have h1 := csrOffset_succ G u
        have h2 := csrOffset_mono G (show u.1 + 1 ≤ n by omega)
        have h3 := csrOffset_top G
        omega
      dsimp only [s1]
      rw [preservesAt_fillRange (a := arcBase + baseOff + csrOffset G u.1 + j) (by left; omega) s]
      exact hcsr.2 u j hj
  have hfill : ∀ v : Fin n, s1.mem (compBase + v.1) = n := fun v =>
    (fillRange_spec compBase n n s).1 v.1 v.isLt
  have hinit : BFSStateInv G offBase arcBase baseOff compBase colBase queueBase φ₀ 0 0 0 s1 :=
    ⟨hcsr1, le_rfl, Nat.zero_le n, le_rfl,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun v => by rw [hfill v]; exact ⟨fun h => absurd h (Nat.lt_irrefl _),
        fun ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩,
      fun v => by rw [hfill v],
      fun v h => by rw [hfill v] at h; exact absurd h (Nat.lt_irrefl _),
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _),
      ⟨fun _ => false, fun v h => by rw [hfill v] at h; exact absurd h (Nat.lt_irrefl _)⟩⟩
  let OuterInv : ℕ → (ℕ × ℕ) × (ℕ × ℕ) → Memory.State → Prop := fun rem st t =>
    st.1.1 + rem = n ∧ st.2.1 = st.2.2 ∧
    BFSStateInv G offBase arcBase baseOff compBase colBase queueBase φ₀ st.1.2 st.2.1 st.2.2 t ∧
    (∀ v : Fin n, v.1 < st.1.1 → t.mem (compBase + v.1) < n)
  have hstep : ∀ rem st t, OuterInv (rem + 1) st t →
      OuterInv rem ((Memory.spec 0).clientResult t (bfsOuterStep (d, st)))
        ((Memory.spec 0).clientState t (bfsOuterStep (d, st))) ∧
      memoryCost (bfsOuterStep (d, st)) t +
        bfsPotential G queueBase ((Memory.spec 0).clientResult t (bfsOuterStep (d, st))).2.1
          ((Memory.spec 0).clientState t (bfsOuterStep (d, st))) ≤
        4 + bfsPotential G queueBase st.2.1 t := by
    rintro rem ⟨⟨u, cid⟩, ⟨qHead, qTail⟩⟩ t ⟨hsum, hqeq, inv, hprev⟩
    dsimp only at hsum hqeq inv hprev ⊢
    have hu_lt : u < n := by omega
    let uf : Fin n := ⟨u, hu_lt⟩
    have huf_val : uf.1 = u := rfl
    unfold bfsOuterStep
    simp only [d, client_simps]
    by_cases hcu : t.mem (compBase + u) = n
    · have hcu_uf : t.mem (compBase + uf.1) = n := hcu
      have hqt_lt : qTail < n := bfsStateInv_qTail_lt_of_unvisited inv (v := uf) hcu_uf
      simp only [hcu, hqt_lt, and_self, ↓reduceIte, client_simps]
      set m1 := Function.update t.mem (compBase + u) cid
      set m2 := Function.update m1 (colBase + u) 0
      set m3 := Function.update m2 (queueBase + qTail) u
      set t3 : Memory.State := ⟨m3, t.frontier⟩
      have hm3_below : ∀ a < compBase, t3.mem a = t.mem a := fun a ha => by
        dsimp only [t3, m3, m2, m1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      have hm3_comp : ∀ x : Fin n,
          t3.mem (compBase + x.1) = if x = uf then cid else t.mem (compBase + x.1) := by
        intro x
        dsimp only [t3, m3, m2, m1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        by_cases hx : x = uf
        · subst hx; simp [uf]
        · have hne : compBase + x.1 ≠ compBase + u := fun h => hx (Fin.ext (by omega))
          simp only [Function.update_of_ne hne, hx, ↓reduceIte]
      have hm3_col : ∀ x : Fin n,
          t3.mem (colBase + x.1) = if x = uf then 0 else t.mem (colBase + x.1) := by
        intro x
        dsimp only [t3, m3, m2, m1]
        rw [Function.update_of_ne (by omega)]
        by_cases hx : x = uf
        · subst hx; simp [uf]
        · have hne : colBase + x.1 ≠ colBase + u := fun h => hx (Fin.ext (by omega))
          rw [Function.update_of_ne hne, Function.update_of_ne (by omega)]
          simp only [hx, ↓reduceIte]
      have hm3_q : ∀ i < qTail + 1,
          t3.mem (queueBase + i) = if i = qTail then u else t.mem (queueBase + i) := by
        intro i hi
        dsimp only [t3, m3, m2, m1]
        by_cases hq : i = qTail
        · subst hq; simp
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          simp only [hq, ↓reduceIte]
      have hcid_lt_n : cid < n := by have := inv.hcid_le; omega
      have hcid_le_qt : cid + 1 ≤ qTail + 1 := by have := inv.hcid_le; omega
      have hinv3 : BFSStateInv G offBase arcBase baseOff compBase colBase queueBase φ₀
          (cid + 1) qHead (qTail + 1) t3 := by
        refine ⟨?_, by omega, by omega, hcid_le_qt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · constructor
          · intro i hi; rw [hm3_below _ (by omega)]; exact inv.csr.1 i hi
          · intro x r hr
            have htot : csrOffset G x.1 + r < 2 * G.edgeFinset.card := by
              have h1 := csrOffset_succ G x
              have h2 := csrOffset_mono G (show x.1 + 1 ≤ n by omega)
              have h3 := csrOffset_top G
              omega
            rw [hm3_below _ (by omega)]; exact inv.csr.2 x r hr
        · intro i hi
          rw [hm3_q i hi]
          split_ifs
          · exact hu_lt
          · exact inv.hq_lt i (by omega)
        · intro i hi j' hj' heq
          rw [hm3_q i hi, hm3_q j' hj'] at heq
          split_ifs at heq with hi' hj''
          · omega
          · exfalso; have := (inv.hvis_iff uf).mpr ⟨j', by omega, heq.symm⟩; omega
          · exfalso; have := (inv.hvis_iff uf).mpr ⟨i, by omega, heq⟩; omega
          · exact inv.hq_inj i (by omega) j' (by omega) heq
        · intro x
          rw [hm3_comp x]
          split_ifs with hx
          · subst hx
            exact ⟨fun _ => ⟨qTail, by omega, by rw [hm3_q qTail (by omega)]; simp [uf]⟩,
              fun _ => hcid_lt_n⟩
          · constructor
            · intro hlt
              obtain ⟨i, hi, heq⟩ := (inv.hvis_iff x).mp hlt
              exact ⟨i, by omega, by rw [hm3_q i (by omega)]; simp [show i ≠ qTail by omega, heq]⟩
            · rintro ⟨i, hi, heq⟩
              rw [hm3_q i hi] at heq
              split_ifs at heq with hq
              · exfalso; exact hx (Fin.ext heq.symm)
              · exact (inv.hvis_iff x).mpr ⟨i, by omega, heq⟩
        · intro x
          rw [hm3_comp x]
          split_ifs
          · omega
          · exact inv.hcomp_le x
        · intro x hlt
          rw [hm3_comp x] at hlt ⊢
          split_ifs at hlt ⊢
          · omega
          · exact Nat.lt_succ_of_lt (inv.hcomp_lt x hlt)
        · intro i hi x w hqi hadj
          have hne_iq : i ≠ qTail := by omega
          rw [hm3_q i (by omega)] at hqi; simp only [hne_iq, ↓reduceIte] at hqi
          obtain ⟨hw_vis, hw_eq⟩ := inv.hpop_closed i hi x w hqi hadj
          have hxu : x ≠ uf := fun h => by
            have := (inv.hvis_iff uf).mpr ⟨i, by omega, h ▸ hqi⟩; omega
          have hwu : w ≠ uf := fun h => by subst h; omega
          rw [hm3_comp w, hm3_comp x]; simp only [hwu, hxu, ↓reduceIte]
          exact ⟨hw_vis, hw_eq⟩
        · intro i hi1 hi2
          have hiq : i = qTail := by omega
          rw [hiq, hm3_q qTail (by omega)]; simp only [↓reduceIte]
          have huf : t3.mem (compBase + u) = cid := by
            change t3.mem (compBase + uf.1) = cid
            rw [hm3_comp uf]; simp only [↓reduceIte]
          rw [huf]
        · intro c hc
          by_cases hcc' : c < cid
          · obtain ⟨r, hr_c, hr_reach⟩ := inv.hroots c hcc'
            have hru : r ≠ uf := fun h => by subst h; omega
            refine ⟨r, by rw [hm3_comp r]; simp only [hru, ↓reduceIte]; exact hr_c, fun x hx => ?_⟩
            rw [hm3_comp x] at hx
            split_ifs at hx with hxu
            · omega
            · exact hr_reach x hx
          · have hce : c = cid := by omega
            subst hce
            refine ⟨uf, by rw [hm3_comp uf]; simp only [↓reduceIte], fun x hx => ?_⟩
            rw [hm3_comp x] at hx
            split_ifs at hx with hxu
            · subst hxu; exact SimpleGraph.Reachable.refl _
            · exfalso
              have := inv.hcomp_lt x (by omega)
              omega
        · obtain ⟨flip, hflip⟩ := inv.hcol
          refine ⟨Function.update flip cid (φ₀ uf), fun x hx => ?_⟩
          rw [hm3_comp x] at hx ⊢
          rw [hm3_col x]
          split_ifs at hx ⊢ with hxu
          · subst hxu; simp
          · obtain ⟨h1, h2⟩ := hflip x hx
            have hne : t.mem (compBase + x.1) ≠ cid := Nat.ne_of_lt (inv.hcomp_lt x hx)
            rw [Function.update_of_ne hne]
            exact ⟨h1, h2⟩
      have hpot3 : bfsPotential G queueBase qHead t3 = bfsPotential G queueBase qHead t := by
        unfold bfsPotential
        congr 2
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : (∃ i < qHead, t3.mem (queueBase + i) = x.1) ↔
            (∃ i < qHead, t.mem (queueBase + i) = x.1) := by
          constructor <;> rintro ⟨i, hi, heq⟩
          · have hne_iq : i ≠ qTail := by omega
            rw [hm3_q i (by omega)] at heq; simp only [hne_iq, ↓reduceIte] at heq
            exact ⟨i, hi, heq⟩
          · have hne_iq : i ≠ qTail := by omega
            exact ⟨i, hi, by rw [hm3_q i (by omega)]; simp only [hne_iq, ↓reduceIte]; exact heq⟩
        by_cases hp : ∃ i < qHead, t.mem (queueBase + i) = x.1
        · have hp' := hiff.mpr hp; simp only [hp, hp', ↓reduceIte]
        · have hp' : ¬∃ i < qHead, t3.mem (queueBase + i) = x.1 := mt hiff.mp hp
          simp only [hp, hp', ↓reduceIte]
      let pctx := (((n, M), (offBase, arcBase)), ((compBase, colBase), (queueBase, cid)))
      have hw_inv : BFSStateInv G offBase arcBase baseOff compBase colBase queueBase φ₀
          (cid + 1)
          ((Memory.spec 0).clientResult t3
            (boundedWhile (fun _ p => p.1 < p.2) bfsPopStep pctx n (qHead, qTail + 1))).1
          ((Memory.spec 0).clientResult t3
            (boundedWhile (fun _ p => p.1 < p.2) bfsPopStep pctx n (qHead, qTail + 1))).2
          ((Memory.spec 0).clientState t3
            (boundedWhile (fun _ p => p.1 < p.2) bfsPopStep pctx n (qHead, qTail + 1))) :=
        boundedWhile_invariant_of (fun _ p => p.1 < p.2) bfsPopStep pctx
          (fun p s' => BFSStateInv G offBase arcBase baseOff compBase colBase queueBase φ₀
            (cid + 1) p.1 p.2 s')
          (fun p s' hs' hg =>
            (bfsPopStep_preserves_inv_and_cost hM hoff_disj harc_disj hcc hcq hs' hg).2.1)
          n (qHead, qTail + 1) t3 hinv3
      have hw_stop : ¬(((Memory.spec 0).clientResult t3
          (boundedWhile (fun _ p => p.1 < p.2) bfsPopStep pctx n (qHead, qTail + 1))).1 <
          ((Memory.spec 0).clientResult t3
            (boundedWhile (fun _ p => p.1 < p.2) bfsPopStep pctx n (qHead, qTail + 1))).2) :=
        boundedWhile_stops_of_rank (fun _ p => p.1 < p.2) bfsPopStep pctx
          (fun p s' => BFSStateInv G offBase arcBase baseOff compBase colBase queueBase φ₀
            (cid + 1) p.1 p.2 s')
          (fun p => n - p.1)
          (fun p _ hs' h0 => by have := hs'.hqt_le; omega)
          (fun p s' hs' hg => by
            have hstep' := bfsPopStep_preserves_inv_and_cost hM hoff_disj harc_disj hcc hcq hs' hg
            exact ⟨hstep'.2.1, by rw [hstep'.1]; have := hs'.hqt_le; omega⟩)
          hinv3 (by omega)
      have hw_cost := memoryCost_boundedWhile_le_potential (fun _ p => p.1 < p.2) bfsPopStep pctx
        (fun p s' => BFSStateInv G offBase arcBase baseOff compBase colBase queueBase φ₀
          (cid + 1) p.1 p.2 s')
        (fun p s' => bfsPotential G queueBase p.1 s')
        (fun p s' hs' hg => by
          have hstep' := bfsPopStep_preserves_inv_and_cost hM hoff_disj harc_disj hcc hcq hs' hg
          exact ⟨hstep'.2.1, hstep'.2.2⟩)
        n (qHead, qTail + 1) t3 hinv3
      have hvis_mono : ∀ x : Fin n, t3.mem (compBase + x.1) < n →
          ((Memory.spec 0).clientState t3
            (boundedWhile (fun _ p => p.1 < p.2) bfsPopStep pctx n (qHead, qTail + 1))).mem
              (compBase + x.1) < n := by
        intro x hx
        exact boundedWhile_invariant_of (fun _ p => p.1 < p.2) bfsPopStep pctx
          (fun _ s' => s'.mem (compBase + x.1) < n)
          (fun p s' hxs _ => by
            unfold bfsPopStep
            simp only [pctx, client_simps]
            by_cases hu' : s'.mem (queueBase + p.1) < n
            · simp only [hu', ↓reduceIte, client_simps]
              by_cases hj' :
                  s'.mem (offBase + s'.mem (queueBase + p.1)) ≤
                    s'.mem (offBase + (s'.mem (queueBase + p.1) + 1)) ∧
                  s'.mem (offBase + (s'.mem (queueBase + p.1) + 1)) ≤ M
              · simp only [hj', and_self, ↓reduceIte, client_simps]
                exact iterate_invariant_of bfsEdgeStep _
                  (fun _ _ s'' => s''.mem (compBase + x.1) < n)
                  (fun _ st s'' h'' => by
                    unfold bfsEdgeStep
                    simp only [client_simps]
                    by_cases hv' : s''.mem (arcBase + st.1) < n
                    · simp only [hv', ↓reduceIte, client_simps]
                      by_cases hcv' :
                          s''.mem (compBase + s''.mem (arcBase + st.1)) = n ∧ st.2 < n
                      · simp only [hcv', and_self, ↓reduceIte, client_simps]
                        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                        by_cases hxe : compBase + x.1 = compBase + s''.mem (arcBase + st.1)
                        · rw [hxe, Function.update_self]; exact hcid_lt_n
                        · rw [Function.update_of_ne hxe]; exact h''
                      · simp only [hcv', ↓reduceIte, client_simps]; exact h''
                    · simp only [hv', ↓reduceIte, client_simps]; exact h'') hxs
              · simp only [hj', ↓reduceIte, client_simps]; exact hxs
            · simp only [hu', ↓reduceIte, client_simps]; exact hxs)
          n (qHead, qTail + 1) t3 hx
      dsimp only [OuterInv]
      dsimp only [pctx, StateTransitionSpec.clientState] at hw_inv hw_stop hw_cost hvis_mono
      refine ⟨⟨by omega, by have := hw_inv.hq_le; omega, hw_inv, fun x hx => ?_⟩, by omega⟩
      apply hvis_mono x
      rw [hm3_comp x]
      split_ifs with hxu
      · exact hcid_lt_n
      · exact hprev x (by have : x.1 ≠ u := fun h => hxu (Fin.ext h); omega)
    · simp only [hcu, false_and, ↓reduceIte, client_simps]
      dsimp only [OuterInv]
      refine ⟨⟨by omega, hqeq, inv, fun x hx => ?_⟩, by omega⟩
      by_cases hlt : x.1 < u
      · exact hprev x hlt
      · have hxu : x.1 = u := by omega
        have hle := inv.hcomp_le x
        rw [hxu] at hle ⊢
        omega
  have hfinal := iterate_invariant_of bfsOuterStep d OuterInv
    (fun rem st t hi => (hstep rem st t hi).1) (n := n) (a := ((0, 0), (0, 0))) (s := s1)
    ⟨Nat.zero_add n, rfl, hinit, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hcost_outer := memoryCost_iterate_le_potential bfsOuterStep d OuterInv
    (fun st t => bfsPotential G queueBase st.2.1 t) 4 hstep n ((0, 0), (0, 0)) s1
    ⟨Nat.zero_add n, rfl, hinit, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨_, hqeqF, invF, hallVis⟩ := hfinal
  have hpot0 : bfsPotential G queueBase 0 s1 = 4 * n + 10 * G.edgeFinset.card := by
    unfold bfsPotential
    have hsum : ∑ v : Fin n, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    simp only [Nat.sub_zero, Nat.not_lt_zero, false_and, exists_false, ↓reduceIte, hsum]
    omega
  refine ⟨?_, by dsimp only [s1, d, StateTransitionSpec.clientState] at hcost_outer hpot0; omega⟩
  have hvis_all : ∀ v : Fin n,
      ((Memory.spec 0).clientState s1 (iterate bfsOuterStep d n ((0, 0), (0, 0)))).mem
        (compBase + v.1) < n := fun v => hallVis v (by omega)
  have hadj_comp : ∀ u v : Fin n, G.Adj u v →
      ((Memory.spec 0).clientState s1 (iterate bfsOuterStep d n ((0, 0), (0, 0)))).mem
        (compBase + u.1) =
      ((Memory.spec 0).clientState s1 (iterate bfsOuterStep d n ((0, 0), (0, 0)))).mem
        (compBase + v.1) := by
    intro u v huv
    obtain ⟨i, hi, hqi⟩ := (invF.hvis_iff u).mp (hvis_all u)
    exact (invF.hpop_closed i (hqeqF ▸ hi) u v hqi huv).2.symm
  have hreach_iff : ∀ u v : Fin n, G.Reachable u v ↔
      ((Memory.spec 0).clientState s1 (iterate bfsOuterStep d n ((0, 0), (0, 0)))).mem
        (compBase + u.1) =
      ((Memory.spec 0).clientState s1 (iterate bfsOuterStep d n ((0, 0), (0, 0)))).mem
        (compBase + v.1) := by
    intro u v
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => rfl
      | @cons a b _ hab _ ih => exact (hadj_comp a b hab).trans ih
    · intro heq
      have hlt := invF.hcomp_lt u (hvis_all u)
      obtain ⟨r, _, hreach⟩ := invF.hroots _ hlt
      exact (hreach u rfl).symm.trans (hreach v heq.symm)
  obtain ⟨flip, hflip⟩ := invF.hcol
  refine ⟨invF.hcid_le.trans invF.hqt_le, fun v => invF.hcomp_lt v (hvis_all v),
    fun c hc => let ⟨r, hr, _⟩ := invF.hroots c hc; ⟨r, hr⟩, hreach_iff,
    fun v => (hflip v (hvis_all v)).1, fun u v huv heq => ?_⟩
  have h1 := (hflip u (hvis_all u)).2
  have h2 := (hflip v (hvis_all v)).2
  dsimp only [s1, d, StateTransitionSpec.clientState] at h1 h2 hadj_comp
  rw [hadj_comp u v huv, heq] at h1
  have hφ := φ₀.valid huv
  set c := ((Memory.spec 0).runClient
    ((Memory.spec 0).runClient s (fillRange ((compBase, n), n))).2.1
    (iterate bfsOuterStep (((n, M), offBase, arcBase), (compBase, colBase), queueBase) n
      ((0, 0), 0, 0))).2.1.mem (compBase + v.1)
  cases ha : φ₀ u <;> cases hb : φ₀ v <;> cases hc : flip c <;> simp_all

/-- `BFSResult` depends only on the memory array of the state. -/
theorem BFSResult.of_mem_eq {n : ℕ} {G : SimpleGraph (Fin n)} {numComp compBase colBase : ℕ}
    {s₁ s₂ : Memory.State} (h : BFSResult G numComp compBase colBase s₁)
    (hmem : s₂.mem = s₁.mem) : BFSResult G numComp compBase colBase s₂ := by
  simpa only [BFSResult, hmem] using h

/-- Whenever `0 < n`, `bipartiteBFSProg` executes at least one memory query. -/
theorem memoryCost_bipartiteBFSProg_pos {n M offBase arcBase compBase colBase queueBase : ℕ}
    (hn : 0 < n) (s : Memory.State) :
    1 ≤ memoryCost (bipartiteBFSProg
      (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase))) s := by
  cases n with
  | zero => omega
  | succ m =>
    unfold bipartiteBFSProg fillRange
    dsimp only [iterate]
    simp only [client_simps]
    omega

end Papers.arxiv_2511_20338

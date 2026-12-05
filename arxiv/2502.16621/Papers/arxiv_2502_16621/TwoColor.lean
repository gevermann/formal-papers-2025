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

public import Papers.arxiv_2502_16621.PQTimeM

import Mathlib.Tactic.Linarith

/-!
# Linear-Time Signed 2-Coloring Solver (`O(V + E)`)

This module implements and verifies a linear-time `Cslib.Algorithms.Lean.TimeM ℕ`-tracked solver
for signed 2-coloring systems `col u = xor (col v) diff` over `Fin n`, used to resolve the
orientation constraints of all binary nodes (Q-nodes and degree-2 P-nodes) in the Bläsius–Rutter
pyramid DAG:

* `SignedEdge`, `SignedGraphSatisfiable`: signed equality/inequality constraint graphs on `Fin n`.
* `solveTwoColoringM`: linear-time BFS/DFS solver in `TimeM ℕ Bool`.
* `solveTwoColoringM_ret_iff`: exact soundness and completeness
  `(solveTwoColoringM n es).ret = true ↔ SignedGraphSatisfiable n es`.
* `solveTwoColoringM_time_le`: linear time bound
  `(solveTwoColoringM n es).time ≤ 7 * (n + es.length + 1)`.
-/

public section

namespace Papers.arxiv_2502_16621

open scoped BigOperators

/-- A signed constraint edge between vertices `u, v : Fin n`, requiring `col u = xor (col v) diff`.
-/
structure SignedEdge (n : ℕ) where
  /-- First endpoint. -/
  u : Fin n
  /-- Second endpoint. -/
  v : Fin n
  /-- Parity difference (`false` means equal colors, `true` means opposite colors). -/
  diff : Bool
deriving DecidableEq

/-- A signed constraint graph on `Fin n` is satisfiable if there exists a 2-coloring
`f : Fin n → Bool` satisfying every edge `f e.u = xor (f e.v) e.diff`. -/
def SignedGraphSatisfiable (n : ℕ) (es : List (SignedEdge n)) : Prop :=
  ∃ f : Fin n → Bool, ∀ e ∈ es, f e.u = xor (f e.v) e.diff

/-- Characterization of `SignedGraphSatisfiable`. -/
theorem signedGraphSatisfiable_iff (n : ℕ) (es : List (SignedEdge n)) :
    SignedGraphSatisfiable n es ↔
      ∃ f : Fin n → Bool, ∀ e ∈ es, f e.u = xor (f e.v) e.diff := Iff.rfl

/-- Undirected signed adjacency relation induced by `es`. -/
private def AdjRel {n : ℕ} (es : List (SignedEdge n)) (u v : Fin n) (d : Bool) : Prop :=
  ∃ e ∈ es, (e.u = u ∧ e.v = v ∧ e.diff = d) ∨ (e.v = u ∧ e.u = v ∧ e.diff = d)

/-- `AdjRel` is symmetric. -/
private theorem adjRel_symm {n : ℕ} {es : List (SignedEdge n)} {u v : Fin n} {d : Bool}
    (h : AdjRel es u v d) : AdjRel es v u d := by
  obtain ⟨e, he, ⟨hu, hv, hd⟩ | ⟨hv, hu, hd⟩⟩ := h
  · exact ⟨e, he, Or.inr ⟨hv, hu, hd⟩⟩
  · exact ⟨e, he, Or.inl ⟨hu, hv, hd⟩⟩

/-- Signed reachability with cumulative XOR parity `b` from `r` to `u`. -/
private inductive SignedReach {n : ℕ} (es : List (SignedEdge n)) (r : Fin n) :
    Fin n → Bool → Prop
  | refl : SignedReach es r r false
  | step {u v : Fin n} {b d : Bool} :
      SignedReach es r u b → AdjRel es u v d → SignedReach es r v (xor b d)

/-- Helper: XOR algebra for `SignedReach`. -/
private theorem xor_step_eq {a b c d e : Bool} (h1 : a = xor b c) (h2 : a = xor e d) :
    e = xor b (xor c d) := by
  revert h1 h2; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- Helper: XOR symmetry. -/
private theorem xor_eq_iff_eq_xor {a b d : Bool} : a = xor b d ↔ b = xor a d := by
  cases a <;> cases b <;> cases d <;> decide

/-- Any valid 2-coloring respects signed reachability parities. -/
private theorem signedReach_eval {n : ℕ} {es : List (SignedEdge n)} {f : Fin n → Bool}
    (hf : ∀ e ∈ es, f e.u = xor (f e.v) e.diff) {r u : Fin n} {b : Bool}
    (hr : SignedReach es r u b) : f u = xor (f r) b := by
  induction hr with
  | refl => simp
  | @step u v b d _ hadj ih =>
    obtain ⟨e, he, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := hadj
    · exact xor_step_eq ih (hf e he)
    · exact xor_step_eq ih (xor_eq_iff_eq_xor.mp (hf e he))

/-! ### Adjacency List Construction (`buildAdjM`) -/

/-- Build undirected adjacency lists `Array (List (Fin n × Bool))` in `O(n + |es|)` time. -/
def buildAdjM (n : ℕ) (es : List (SignedEdge n)) :
    Cslib.Algorithms.Lean.TimeM ℕ (Array (List (Fin n × Bool))) := do
  let _ ← stepTicks n
  let rec go (adj : Array (List (Fin n × Bool))) :
      List (SignedEdge n) → Cslib.Algorithms.Lean.TimeM ℕ (Array (List (Fin n × Bool)))
    | [] => pure adj
    | e :: rest => do
      let _ ← stepTick
      let adj₁ := adj.set! e.u.1 ((e.v, e.diff) :: (adj[e.u.1]?).getD [])
      let adj₂ := adj₁.set! e.v.1 ((e.u, e.diff) :: (adj₁[e.v.1]?).getD [])
      go adj₂ rest
  go (Array.replicate n []) es

/-- Helper: read adjacency list of `u : Fin n`. -/
@[expose] def adjAt {n : ℕ} (adj : Array (List (Fin n × Bool))) (u : Fin n) :
    List (Fin n × Bool) :=
  (adj[u.1]?).getD []

/-- Helper: pushing an entry to `adj[w]` increments total degree sum by `1` and updates `adjAt`. -/
private theorem adj_push_spec {n : ℕ} (adj : Array (List (Fin n × Bool))) (hsz : adj.size = n)
    (w : Fin n) (entry : Fin n × Bool) :
    let adj' := adj.set! w.1 (entry :: adjAt adj w)
    adj'.size = n ∧
    (∀ u : Fin n, adjAt adj' u = if u = w then entry :: adjAt adj w else adjAt adj u) ∧
    (∑ u : Fin n, (adjAt adj' u).length) = (∑ u : Fin n, (adjAt adj u).length) + 1 := by
  dsimp only
  have hw : w.1 < adj.size := by omega
  refine ⟨by rw [Array.size_set!, hsz], fun u ↦ ?_, ?_⟩
  · unfold adjAt
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases huw : u = w
    · subst huw; simp [hw]
    · have hne : w.1 ≠ u.1 := fun h ↦ huw (Fin.ext h.symm)
      simp [huw, hne]
  · have hsum : (∑ u : Fin n, (adjAt (adj.set! w.1 (entry :: adjAt adj w)) u).length) =
        ∑ u : Fin n, (if u = w then (adjAt adj w).length + 1 else (adjAt adj u).length) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      unfold adjAt
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      by_cases huw : u = w
      · subst huw; simp [hw]
      · have hne : w.1 ≠ u.1 := fun h ↦ huw (Fin.ext h.symm)
        simp [huw, hne]
    rw [hsum]
    have hsplit : (∑ u : Fin n, if u = w then (adjAt adj w).length + 1 else (adjAt adj u).length) =
        (∑ u : Fin n, (adjAt adj u).length) + ∑ u : Fin n, if u = w then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs with h
      · subst h; rfl
      · simp
    rw [hsplit]
    simp

/-- Helper specification for `buildAdjM.go`. -/
private theorem buildAdjM_go_spec (n : ℕ) (adj : Array (List (Fin n × Bool))) (hsz : adj.size = n)
    (es : List (SignedEdge n)) :
    (buildAdjM.go n adj es).ret.size = n ∧
    (∀ u v : Fin n, ∀ d : Bool,
      (v, d) ∈ adjAt (buildAdjM.go n adj es).ret u ↔ (v, d) ∈ adjAt adj u ∨ AdjRel es u v d) ∧
    (∑ u : Fin n, (adjAt (buildAdjM.go n adj es).ret u).length) =
      (∑ u : Fin n, (adjAt adj u).length) + 2 * es.length ∧
    (buildAdjM.go n adj es).time = es.length := by
  induction es generalizing adj with
  | nil =>
    refine ⟨hsz, fun u v d ↦ ⟨Or.inl, fun h ↦ h.elim id (fun ⟨_, hmem, _⟩ ↦ by cases hmem)⟩,
      by simp [buildAdjM.go], rfl⟩
  | cons e rest ih =>
    set adj₁ := adj.set! e.u.1 ((e.v, e.diff) :: adjAt adj e.u)
    set adj₂ := adj₁.set! e.v.1 ((e.u, e.diff) :: adjAt adj₁ e.v)
    obtain ⟨hsz1, hget1, hsum1⟩ := adj_push_spec adj hsz e.u (e.v, e.diff)
    obtain ⟨hsz2, hget2, hsum2⟩ := adj_push_spec adj₁ hsz1 e.v (e.u, e.diff)
    change (∑ u : Fin n, (adjAt adj₁ u).length) = (∑ u : Fin n, (adjAt adj u).length) + 1 at hsum1
    change (∑ u : Fin n, (adjAt adj₂ u).length) = (∑ u : Fin n, (adjAt adj₁ u).length) + 1 at hsum2
    obtain ⟨h1, h2, h3, h4⟩ := ih adj₂ hsz2
    have hgo : buildAdjM.go n adj (e :: rest) =
        (do let _ ← stepTick; buildAdjM.go n adj₂ rest) := rfl
    rw [hgo]
    simp only [List.length_cons, Cslib.Algorithms.Lean.TimeM.ret_bind,
      Cslib.Algorithms.Lean.TimeM.time_bind, stepTick_time]
    refine ⟨h1, fun u v d ↦ ?_, by omega, by omega⟩
    rw [h2 u v d]
    have hget2' : adjAt adj₂ u =
        if u = e.v then (e.u, e.diff) :: adjAt adj₁ e.v else adjAt adj₁ u :=
      hget2 u
    have hget1' : ∀ w : Fin n, adjAt adj₁ w =
        if w = e.u then (e.v, e.diff) :: adjAt adj e.u else adjAt adj w := hget1
    rw [hget2']
    constructor
    · intro h
      rcases h with hmem | ⟨e', he', hrel⟩
      · by_cases huv : u = e.v
        · simp only [huv, ↓reduceIte, List.mem_cons] at hmem
          rcases hmem with heq | hmem1
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact Or.inr ⟨e, List.mem_cons_self, Or.inr ⟨huv.symm, rfl, rfl⟩⟩
          · rw [hget1' e.v] at hmem1
            by_cases hvu : e.v = e.u
            · simp only [hvu, ↓reduceIte, List.mem_cons] at hmem1
              rcases hmem1 with heq | hmem0
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                exact Or.inr ⟨e, List.mem_cons_self, Or.inl ⟨(huv.trans hvu).symm, hvu, rfl⟩⟩
              · exact Or.inl (by rwa [huv, hvu])
            · simp only [hvu, ↓reduceIte] at hmem1
              exact Or.inl (by rwa [huv])
        · simp only [huv, ↓reduceIte, hget1' u] at hmem
          by_cases huu : u = e.u
          · simp only [huu, ↓reduceIte, List.mem_cons] at hmem
            rcases hmem with heq | hmem0
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              exact Or.inr ⟨e, List.mem_cons_self, Or.inl ⟨huu.symm, rfl, rfl⟩⟩
            · exact Or.inl (by rwa [huu])
          · simp only [huu, ↓reduceIte] at hmem
            exact Or.inl hmem
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hrel⟩
    · intro h
      rcases h with hmem0 | ⟨e', he', hrel⟩
      · left
        by_cases huv : u = e.v
        · simp only [huv, ↓reduceIte]
          apply List.mem_cons_of_mem
          rw [hget1' e.v]
          by_cases hvu : e.v = e.u
          · simp only [hvu, ↓reduceIte]
            apply List.mem_cons_of_mem
            rwa [← hvu, ← huv]
          · simp only [hvu, ↓reduceIte]
            rwa [← huv]
        · simp only [huv, ↓reduceIte, hget1' u]
          by_cases huu : u = e.u
          · simp only [huu, ↓reduceIte]
            apply List.mem_cons_of_mem
            rwa [← huu]
          · simp only [huu, ↓reduceIte]
            exact hmem0
      · rw [List.mem_cons] at he'
        rcases he' with rfl | he'
        · left
          rcases hrel with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · by_cases hvu : e'.u = e'.v
            · simp only [hvu, ↓reduceIte]
              apply List.mem_cons_of_mem
              rw [hget1' e'.v]
              simp only [hvu.symm, ↓reduceIte]
              exact List.mem_cons_self
            · simp only [hvu, ↓reduceIte, hget1' e'.u]
              exact List.mem_cons_self
          · simp only [↓reduceIte]
            exact List.mem_cons_self
        · exact Or.inr ⟨e', he', hrel⟩

/-- Specification of `buildAdjM`. -/
private theorem buildAdjM_spec (n : ℕ) (es : List (SignedEdge n)) :
    (buildAdjM n es).ret.size = n ∧
    (∀ u v : Fin n, ∀ d : Bool, (v, d) ∈ adjAt (buildAdjM n es).ret u ↔ AdjRel es u v d) ∧
    (∑ u : Fin n, (adjAt (buildAdjM n es).ret u).length) = 2 * es.length ∧
    (buildAdjM n es).time = n + es.length := by
  unfold buildAdjM
  simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
    stepTicks_time]
  obtain ⟨h1, h2, h3, h4⟩ := buildAdjM_go_spec n (Array.replicate n []) Array.size_replicate es
  have hnil : ∀ u : Fin n, adjAt (Array.replicate n []) u = [] := fun u ↦ by
    unfold adjAt; simp [u.isLt]
  refine ⟨h1, fun u v d ↦ ?_, ?_, by omega⟩
  · rw [h2 u v d, hnil u]; simp
  · rw [h3]
    have h0 : (∑ u : Fin n, (adjAt (Array.replicate n []) u).length) = 0 := by
      simp [hnil]
    omega

/-! ### Potential-Bounded Component Exploration (`scanAdjM`, `exploreCompM`, `solveTwoColoringM`) -/

/-- Read color of `u : Fin n` from `col : Array (Option Bool)`. -/
@[expose] def colAt {n : ℕ} (col : Array (Option Bool)) (u : Fin n) : Option Bool :=
  (col[u.1]?).join

/-- Per-vertex queue potential `deg(u) + 2`. -/
@[expose] def vCost {n : ℕ} (adj : Array (List (Fin n × Bool))) (u : Fin n) : ℕ :=
  (adjAt adj u).length + 2

/-- Uncolored vertex potential `∑_{col[v] = none} (deg(v) + 4)`. -/
@[expose] def uncoloredPot {n : ℕ} (adj : Array (List (Fin n × Bool)))
    (col : Array (Option Bool)) : ℕ :=
  ∑ v : Fin n, if (colAt col v).isNone then vCost adj v + 2 else 0

/-- Combined termination and time-bound potential for BFS/DFS state `(col, q)`. -/
@[expose] def tcPot {n : ℕ} (adj : Array (List (Fin n × Bool)))
    (col : Array (Option Bool)) (q : List (Fin n)) : ℕ :=
  uncoloredPot adj col + (q.map (vCost adj)).sum

/-- Helper: setting `col[w] := some c` when `col[w] = none` drops `uncoloredPot` by `vCost w + 2`.
-/
private theorem col_set_some_spec {n : ℕ} (adj : Array (List (Fin n × Bool)))
    (col : Array (Option Bool)) (hsz : col.size = n) (w : Fin n) (hw : colAt col w = none)
    (c : Bool) :
    let col' := col.set! w.1 (some c)
    col'.size = n ∧
    (∀ u : Fin n, colAt col' u = if u = w then some c else colAt col u) ∧
    uncoloredPot adj col' + (vCost adj w + 2) = uncoloredPot adj col := by
  dsimp only
  have hwlt : w.1 < col.size := by omega
  have hget : ∀ u : Fin n, colAt (col.set! w.1 (some c)) u =
      if u = w then some c else colAt col u := by
    intro u
    unfold colAt
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases huw : u = w
    · subst huw; simp [hwlt]
    · have hne : w.1 ≠ u.1 := fun h ↦ huw (Fin.ext h.symm)
      simp [huw, hne]
  refine ⟨by rw [Array.size_set!, hsz], hget, ?_⟩
  unfold uncoloredPot
  have h1 : (∑ v : Fin n,
        if (colAt (col.set! w.1 (some c)) v).isNone then vCost adj v + 2 else 0) +
      (vCost adj w + 2) =
      (∑ v : Fin n,
        if (colAt (col.set! w.1 (some c)) v).isNone then vCost adj v + 2 else 0) +
      ∑ v : Fin n, if v = w then vCost adj v + 2 else 0 := by
    simp
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [hget v]
  by_cases hvw : v = w
  · subst hvw; simp [hw]
  · simp [hvw]

/-- Scan the neighbor list of a vertex `u` with color `cu`, coloring unvisited neighbors and
enqueuing them, or returning `none` upon finding a parity conflict. -/
def scanAdjM {n : ℕ} (adj : Array (List (Fin n × Bool))) (cu : Bool)
    (col : Array (Option Bool)) (q : List (Fin n)) :
    List (Fin n × Bool) →
      Cslib.Algorithms.Lean.TimeM ℕ (Option (Array (Option Bool) × List (Fin n)))
  | [] => pure (some (col, q))
  | (v, d) :: rest => do
    let _ ← stepTick
    let want := xor cu d
    match colAt col v with
    | none =>
      let col' := col.set! v.1 (some want)
      scanAdjM adj cu col' (v :: q) rest
    | some cv =>
      if cv == want then
        scanAdjM adj cu col q rest
      else
        pure none

/-- Potential monotonicity and time bound for `scanAdjM`. -/
private theorem scanAdjM_pot_time {n : ℕ} (adj : Array (List (Fin n × Bool))) (cu : Bool)
    (col : Array (Option Bool)) (hsz : col.size = n) (q : List (Fin n))
    (nbrs : List (Fin n × Bool)) :
    (scanAdjM adj cu col q nbrs).time ≤ nbrs.length ∧
    ∀ col' q', (scanAdjM adj cu col q nbrs).ret = some (col', q') →
      col'.size = n ∧ tcPot adj col' q' ≤ tcPot adj col q := by
  induction nbrs generalizing col q with
  | nil =>
    refine ⟨by simp [scanAdjM], ?_⟩
    intro col' q' h
    simp only [scanAdjM, Option.some.injEq, Prod.mk.injEq,
      Cslib.Algorithms.Lean.TimeM.ret_pure] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hsz, le_refl _⟩
  | cons p rest ih =>
    rcases p with ⟨v, d⟩
    rw [scanAdjM]
    simp only [List.length_cons, Cslib.Algorithms.Lean.TimeM.time_bind, stepTick_time]
    cases hcv : colAt col v with
    | none =>
      dsimp only
      obtain ⟨hsz1, _, hpot1⟩ := col_set_some_spec adj col hsz v hcv (xor cu d)
      obtain ⟨ht, hp⟩ := ih (col.set! v.1 (some (xor cu d))) hsz1 (v :: q)
      refine ⟨by omega, fun col' q' hret ↦ ?_⟩
      obtain ⟨hsz', hpot'⟩ := hp col' q' hret
      refine ⟨hsz', ?_⟩
      unfold tcPot at hpot' ⊢
      simp only [List.map_cons, List.sum_cons] at hpot'
      omega
    | some cv =>
      dsimp only
      split_ifs with heq
      · obtain ⟨ht, hp⟩ := ih col hsz q
        exact ⟨by omega, hp⟩
      · refine ⟨by simp, (fun _ _ h ↦ by cases h)⟩

/-- Explore one connected component via worklist `q`, terminating by strict decrease of
`tcPot adj col q`! -/
def exploreCompM {n : ℕ} (adj : Array (List (Fin n × Bool)))
    (col : Array (Option Bool)) (hsz : col.size = n) (q : List (Fin n)) :
    Cslib.Algorithms.Lean.TimeM ℕ (Option (Array (Option Bool))) :=
  match q with
  | [] => pure (some col)
  | u :: rest =>
    let cu := (colAt col u).getD false
    let m := scanAdjM adj cu col rest (adjAt adj u)
    match hres : m.ret with
    | none => ⟨none, 1 + m.time⟩
    | some (col', q') =>
      have hspec := (scanAdjM_pot_time adj cu col hsz rest (adjAt adj u)).2 col' q' hres
      have hdec : tcPot adj col' q' < tcPot adj col (u :: rest) := by
        have hpot := hspec.2
        unfold tcPot vCost at hpot ⊢
        simp only [List.map_cons, List.sum_cons]
        omega
      let r := exploreCompM adj col' hspec.1 q'
      ⟨r.ret, 1 + m.time + r.time⟩
termination_by tcPot adj col q

/-- Outer loop over vertices `i..n-1` starting a fresh component whenever `colAt col i = none`. -/
def solveTwoColorLoopM {n : ℕ} (adj : Array (List (Fin n × Bool))) :
    (i : ℕ) → (col : Array (Option Bool)) → col.size = n →
      Cslib.Algorithms.Lean.TimeM ℕ (Option (Array (Option Bool)))
  | i, col, hsz =>
    if hi : i < n then
      let u : Fin n := ⟨i, hi⟩
      match colAt col u with
      | some _ =>
        let r := solveTwoColorLoopM adj (i + 1) col hsz
        ⟨r.ret, 1 + r.time⟩
      | none =>
        let col₁ := col.set! u.1 (some false)
        have hsz₁ : col₁.size = n := by rw [Array.size_set!, hsz]
        let m := exploreCompM adj col₁ hsz₁ [u]
        match m.ret with
        | none => ⟨none, 1 + m.time⟩
        | some col₂ =>
          if hsz₂ : col₂.size = n then
            let r := solveTwoColorLoopM adj (i + 1) col₂ hsz₂
            ⟨r.ret, 1 + m.time + r.time⟩
          else ⟨none, 1 + m.time⟩
    else pure (some col)
termination_by i _ _ => n - i

/-- Linear-time signed 2-coloring solver in `TimeM ℕ Bool`. -/
def solveTwoColoringM (n : ℕ) (es : List (SignedEdge n)) :
    Cslib.Algorithms.Lean.TimeM ℕ Bool := do
  let adj ← buildAdjM n es
  let _ ← stepTicks n
  let res ← solveTwoColorLoopM adj 0 (Array.replicate n none) Array.size_replicate
  pure res.isSome

/-! ### Exact Time Bound of `solveTwoColoringM` -/

/-- Combined time + potential invariant for `exploreCompM`. -/
private theorem exploreCompM_time_pot {n : ℕ} (adj : Array (List (Fin n × Bool)))
    (col : Array (Option Bool)) (hsz : col.size = n) (q : List (Fin n)) :
    (exploreCompM adj col hsz q).time ≤ tcPot adj col q ∧
    ∀ col', (exploreCompM adj col hsz q).ret = some col' →
      col'.size = n ∧
      (exploreCompM adj col hsz q).time + uncoloredPot adj col' ≤ tcPot adj col q := by
  match q with
  | [] =>
    rw [exploreCompM]
    simp only [Option.some.injEq, tcPot, List.map_nil, List.sum_nil, add_zero,
      Cslib.Algorithms.Lean.TimeM.ret_pure, Cslib.Algorithms.Lean.TimeM.time_pure]
    exact ⟨Nat.zero_le _, fun col' h ↦ by subst h; exact ⟨hsz, by omega⟩⟩
  | u :: rest =>
    rw [exploreCompM]
    dsimp only
    obtain ⟨hscan_t, hscan_p⟩ :=
      scanAdjM_pot_time adj ((colAt col u).getD false) col hsz rest (adjAt adj u)
    split
    · rename_i hres
      dsimp only
      refine ⟨?_, (fun _ h ↦ by cases h)⟩
      unfold tcPot vCost
      simp only [List.map_cons, List.sum_cons]
      omega
    · rename_i col₁ q₁ hres
      dsimp only
      obtain ⟨hsz₁, hpot₁⟩ := hscan_p col₁ q₁ hres
      have hdec : tcPot adj col₁ q₁ < tcPot adj col (u :: rest) := by
        unfold tcPot vCost at hpot₁ ⊢
        simp only [List.map_cons, List.sum_cons]
        omega
      obtain ⟨hrec_t, hrec_p⟩ := exploreCompM_time_pot adj col₁ hsz₁ q₁
      have hgap :
          1 + (scanAdjM adj ((colAt col u).getD false) col rest (adjAt adj u)).time +
            tcPot adj col₁ q₁ ≤ tcPot adj col (u :: rest) := by
        unfold tcPot vCost at hpot₁ ⊢
        simp only [List.map_cons, List.sum_cons]
        omega
      refine ⟨by omega, fun col' hret' ↦ ?_⟩
      obtain ⟨hsz', htot'⟩ := hrec_p col' hret'
      exact ⟨hsz', by omega⟩
termination_by tcPot adj col q

/-- Time bound for `solveTwoColorLoopM`. -/
private theorem solveTwoColorLoopM_time {n : ℕ} (adj : Array (List (Fin n × Bool)))
    (i : ℕ) (col : Array (Option Bool)) (hsz : col.size = n) :
    (solveTwoColorLoopM adj i col hsz).time ≤ (n - i) + uncoloredPot adj col := by
  rw [solveTwoColorLoopM]
  split_ifs with hi
  · dsimp only
    set u : Fin n := ⟨i, hi⟩
    cases hcu : colAt col u with
    | some _ =>
      dsimp only
      have hih := solveTwoColorLoopM_time adj (i + 1) col hsz
      omega
    | none =>
      dsimp only
      obtain ⟨hsz₁, _, hpot₁⟩ := col_set_some_spec adj col hsz u hcu false
      have hsz₁' : (col.set! i (some false)).size = n := hsz₁
      obtain ⟨hexp_t, hexp_p⟩ := exploreCompM_time_pot adj (col.set! i (some false)) hsz₁' [u]
      have htc_le : tcPot adj (col.set! i (some false)) [u] + 2 = uncoloredPot adj col := by
        unfold tcPot
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact hpot₁
      cases hres : (exploreCompM adj (col.set! i (some false)) hsz₁' [u]).ret with
      | none =>
        dsimp only
        omega
      | some col₂ =>
        obtain ⟨hsz₂, htot₂⟩ := hexp_p col₂ hres
        simp only [hsz₂, ↓reduceDIte]
        have hih := solveTwoColorLoopM_time adj (i + 1) col₂ hsz₂
        omega
  · simp
termination_by n - i

/-- **Linear Time Bound for `solveTwoColoringM`**: runs in `≤ 7 * (n + es.length + 1)` ticks. -/
theorem solveTwoColoringM_time_le (n : ℕ) (es : List (SignedEdge n)) :
    (solveTwoColoringM n es).time ≤ 7 * (n + es.length + 1) := by
  unfold solveTwoColoringM
  simp only [add_zero, Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_pure,
    stepTicks_time]
  obtain ⟨_, _, hsum, hadj_t⟩ := buildAdjM_spec n es
  have hloop := solveTwoColorLoopM_time (buildAdjM n es).ret 0
    (Array.replicate n none) Array.size_replicate
  have hpot0 : uncoloredPot (buildAdjM n es).ret (Array.replicate n none) ≤
      2 * es.length + 4 * n := by
    unfold uncoloredPot vCost
    calc
      (∑ v : Fin n, if (colAt (Array.replicate n none) v).isNone then
          (adjAt (buildAdjM n es).ret v).length + 2 + 2 else 0)
        ≤ ∑ v : Fin n, ((adjAt (buildAdjM n es).ret v).length + 4) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          split_ifs <;> omega
      _ = (∑ v : Fin n, (adjAt (buildAdjM n es).ret v).length) + ∑ _v : Fin n, 4 :=
          Finset.sum_add_distrib
      _ = 2 * es.length + 4 * n := by rw [hsum]; simp [Nat.mul_comm]
  omega

/-! ### Exact Soundness and Completeness of `solveTwoColoringM` -/

/-- Invariant during BFS/DFS of a component rooted at `r`, with previously finished components
stored in `col₀`. -/
private structure CompInv {n : ℕ} (es : List (SignedEdge n))
    (col₀ col : Array (Option Bool)) (r : Fin n) (q : List (Fin n)) : Prop where
  ext : ∀ (u : Fin n) (c : Bool), colAt col₀ u = some c → colAt col u = some c
  closed0 : ∀ (u v : Fin n) (d : Bool),
    (colAt col₀ u).isSome → AdjRel es u v d → (colAt col₀ v).isSome
  q_colored : ∀ u ∈ q, (colAt col u).isSome
  done_consist : ∀ (u : Fin n) (c : Bool), colAt col u = some c → u ∉ q →
    ∀ (v : Fin n) (d : Bool), AdjRel es u v d → colAt col v = some (xor c d)
  reach : ∀ (u : Fin n) (c : Bool),
    colAt col₀ u = none → colAt col u = some c → SignedReach es r u c

/-- Invariant preservation for `scanAdjM`. -/
private theorem scanAdjM_spec {n : ℕ} {es : List (SignedEdge n)}
    {adj : Array (List (Fin n × Bool))}
    {col₀ col : Array (Option Bool)} (hsz : col.size = n)
    {r u : Fin n} {cu : Bool} (hcu : colAt col u = some cu)
    (hru : colAt col₀ u = none) (hreach_u : SignedReach es r u cu)
    {rest : List (Fin n)} {nbrs : List (Fin n × Bool)}
    (hnbrs : ∀ p ∈ nbrs, AdjRel es u p.1 p.2)
    (hext : ∀ (w : Fin n) (c : Bool), colAt col₀ w = some c → colAt col w = some c)
    (hclosed0 : ∀ (a b : Fin n) (d : Bool),
      (colAt col₀ a).isSome → AdjRel es a b d → (colAt col₀ b).isSome)
    (hq : ∀ w ∈ rest, (colAt col w).isSome)
    (hdone : ∀ (w : Fin n) (c : Bool), colAt col w = some c → w ∉ rest →
      ∀ (v : Fin n) (d : Bool), AdjRel es w v d → (w = u → (v, d) ∈ nbrs → False) →
        colAt col v = some (xor c d))
    (hreach : ∀ (w : Fin n) (c : Bool),
      colAt col₀ w = none → colAt col w = some c → SignedReach es r w c) :
    (∀ col' q', (scanAdjM adj cu col rest nbrs).ret = some (col', q') →
      CompInv es col₀ col' r q') ∧
    ((scanAdjM adj cu col rest nbrs).ret = none → ¬ SignedGraphSatisfiable n es) := by
  induction nbrs generalizing col rest with
  | nil =>
    refine ⟨fun col' q' hret ↦ ?_,
      (fun hret ↦ by simp [scanAdjM] at hret)⟩
    simp only [scanAdjM, Option.some.injEq, Prod.mk.injEq,
      Cslib.Algorithms.Lean.TimeM.ret_pure] at hret
    rcases hret with ⟨rfl, rfl⟩
    exact ⟨hext, hclosed0, hq, fun w c hcw hwq v d hrel ↦
      hdone w c hcw hwq v d hrel (fun _ hm ↦ absurd hm List.not_mem_nil), hreach⟩
  | cons p nbrs' ih =>
    rcases p with ⟨v, d⟩
    have huv : AdjRel es u v d := hnbrs (v, d) List.mem_cons_self
    have hnbrs' : ∀ p ∈ nbrs', AdjRel es u p.1 p.2 := fun p hp ↦
      hnbrs p (List.mem_cons_of_mem _ hp)
    rw [scanAdjM]
    simp only [Cslib.Algorithms.Lean.TimeM.ret_bind]
    cases hcv : colAt col v with
    | none =>
      dsimp only
      set col₁ := col.set! v.1 (some (xor cu d))
      obtain ⟨hsz₁, hget₁, _⟩ := col_set_some_spec adj col hsz v hcv (xor cu d)
      change ∀ u : Fin n, colAt col₁ u = if u = v then some (xor cu d) else colAt col u at hget₁
      have hv_ne_u : v ≠ u := by intro h; subst h; rw [hcu] at hcv; cases hcv
      have hcu₁ : colAt col₁ u = some cu := by rw [hget₁ u]; simp [hv_ne_u.symm, hcu]
      refine ih hsz₁ hcu₁ hnbrs'
        (fun w c hc0 ↦ by
          have hw := hext w c hc0
          have hne : w ≠ v := by intro h; subst h; rw [hw] at hcv; cases hcv
          rw [hget₁ w]; simp [hne, hw])
        (fun w hw ↦ by
          rw [List.mem_cons] at hw
          rcases hw with rfl | hw
          · rw [hget₁ w]; simp
          · rw [hget₁ w]
            by_cases hwv : w = v
            · simp [hwv]
            · simp only [hwv, ↓reduceIte]; exact hq w hw)
        (fun w c hcw hwq y dy hrel hnot ↦ by
          have hw_ne_v : w ≠ v := fun h ↦ hwq (h ▸ List.mem_cons_self)
          have hw_nrest : w ∉ rest := fun h ↦ hwq (List.mem_cons_of_mem _ h)
          rw [hget₁ w] at hcw
          simp only [hw_ne_v, ↓reduceIte] at hcw
          by_cases hyv : y = v
          · subst hyv
            by_cases hwu : w = u
            · subst hwu
              have hceq : c = cu := Option.some.inj (hcw.symm.trans hcu)
              subst hceq
              by_cases hdy : dy = d
              · subst hdy; rw [hget₁ y]; simp
              · have hcoly := hdone w c hcw hw_nrest y dy hrel fun _ hm ↦ by
                  rw [List.mem_cons] at hm
                  rcases hm with heq | hm'
                  · exact hdy (Prod.mk.inj heq).2
                  · exact hnot rfl hm'
                rw [hcoly] at hcv; cases hcv
            · have hcoly := hdone w c hcw hw_nrest y dy hrel fun h _ ↦ absurd h hwu
              rw [hcoly] at hcv; cases hcv
          · rw [hget₁ y]; simp only [hyv, ↓reduceIte]
            exact hdone w c hcw hw_nrest y dy hrel fun hwu hm ↦ by
              rw [List.mem_cons] at hm
              rcases hm with heq | hm'
              · exact hyv (Prod.mk.inj heq).1
              · exact hnot hwu hm')
        (fun w c hw0 hcw ↦ by
          rw [hget₁ w] at hcw
          by_cases hwv : w = v
          · subst hwv
            simp only [↓reduceIte, Option.some.injEq] at hcw
            subst hcw
            exact SignedReach.step hreach_u huv
          · simp only [hwv, ↓reduceIte] at hcw
            exact hreach w c hw0 hcw)
    | some cv =>
      dsimp only
      split_ifs with heq
      · have hcv_eq : cv = xor cu d := beq_iff_eq.mp heq
        subst hcv_eq
        refine ih hsz hcu hnbrs' hext hq
          (fun w c hcw hwq y dy hrel hnot ↦ by
            by_cases hhit : w = u ∧ y = v ∧ dy = d
            · rcases hhit with ⟨rfl, rfl, rfl⟩
              have hceq : c = cu := Option.some.inj (hcw.symm.trans hcu)
              subst hceq
              exact hcv
            · exact hdone w c hcw hwq y dy hrel fun hwu hm ↦ by
                rw [List.mem_cons] at hm
                rcases hm with hp | hm'
                · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
                  exact hhit ⟨hwu, rfl, rfl⟩
                · exact hnot hwu hm')
          hreach
      · refine ⟨(fun _ _ h ↦ by cases h), fun _ ⟨f, hf⟩ ↦ ?_⟩
        have hv0 : colAt col₀ v = none := by
          cases hv0' : colAt col₀ v with
          | none => rfl
          | some _ =>
            have hu0 := hclosed0 v u d (by simp [hv0']) (adjRel_symm huv)
            rw [hru] at hu0; simp at hu0
        have hreach_v : SignedReach es r v cv := hreach v cv hv0 hcv
        have hfv := signedReach_eval hf hreach_v
        have hfv2 := signedReach_eval hf (SignedReach.step hreach_u huv)
        rw [hfv] at hfv2
        have hceq : cv = xor cu d := by
          revert hfv2; cases f r <;> cases cv <;> cases cu <;> cases d <;> decide
        exact heq (beq_iff_eq.mpr hceq)

/-- Monotonicity of `scanAdjM`: every vertex already colored in `col` keeps its exact color in
`col'`. -/
private theorem scanAdjM_mono {n : ℕ} (adj : Array (List (Fin n × Bool))) (cu : Bool)
    (col : Array (Option Bool)) (hsz : col.size = n) (q : List (Fin n))
    (nbrs : List (Fin n × Bool)) :
    ∀ col' q', (scanAdjM adj cu col q nbrs).ret = some (col', q') →
      ∀ (u : Fin n) (c : Bool), colAt col u = some c → colAt col' u = some c := by
  induction nbrs generalizing col q with
  | nil =>
    intro col' q' h u c hcu
    simp only [scanAdjM, Option.some.injEq, Prod.mk.injEq,
      Cslib.Algorithms.Lean.TimeM.ret_pure] at h
    rcases h with ⟨rfl, rfl⟩
    exact hcu
  | cons p rest ih =>
    rcases p with ⟨v, d⟩
    intro col' q' hret u c hcu
    rw [scanAdjM] at hret
    simp only [Cslib.Algorithms.Lean.TimeM.ret_bind] at hret
    cases hcv : colAt col v with
    | none =>
      rw [hcv] at hret
      obtain ⟨hsz₁, hget₁, _⟩ := col_set_some_spec adj col hsz v hcv (xor cu d)
      have huv : u ≠ v := by intro h; subst h; rw [hcu] at hcv; cases hcv
      exact ih (col.set! v.1 (some (xor cu d))) hsz₁ (v :: q) col' q' hret u c
        (by rw [hget₁ u]; simp [huv, hcu])
    | some cv =>
      rw [hcv] at hret
      dsimp only at hret
      split_ifs at hret with heq
      · exact ih col hsz q col' q' hret u c hcu
      · simp at hret

/-- Soundness, monotonicity, and completeness of `exploreCompM`. -/
private theorem exploreCompM_spec {n : ℕ} {es : List (SignedEdge n)}
    {adj : Array (List (Fin n × Bool))}
    (hadj : ∀ u v d, (v, d) ∈ adjAt adj u ↔ AdjRel es u v d)
    {col₀ col : Array (Option Bool)} (hsz : col.size = n) {r : Fin n} {q : List (Fin n)}
    (hq0 : ∀ u ∈ q, colAt col₀ u = none)
    (hinv : CompInv es col₀ col r q) :
    (∀ col', (exploreCompM adj col hsz q).ret = some col' →
      CompInv es col₀ col' r [] ∧
        ∀ (u : Fin n) (c : Bool), colAt col u = some c → colAt col' u = some c) ∧
    ((exploreCompM adj col hsz q).ret = none → ¬ SignedGraphSatisfiable n es) := by
  match q with
  | [] =>
    rw [exploreCompM]
    simp only [Option.some.injEq, Cslib.Algorithms.Lean.TimeM.ret_pure]
    exact ⟨fun col' h ↦ by subst h; exact ⟨hinv, fun _ _ h ↦ h⟩, (fun h ↦ by cases h)⟩
  | u :: rest =>
    have hu_some : (colAt col u).isSome := hinv.q_colored u List.mem_cons_self
    cases hcu_opt : colAt col u with
    | none => rw [hcu_opt] at hu_some; simp at hu_some
    | some cu =>
      have hcu_get : (colAt col u).getD false = cu := by rw [hcu_opt]; rfl
      have hu0 : colAt col₀ u = none := hq0 u List.mem_cons_self
      have hreach_u : SignedReach es r u cu := hinv.reach u cu hu0 hcu_opt
      have hscan := scanAdjM_spec (adj := adj) (col₀ := col₀) hsz hcu_opt hu0 hreach_u
        (fun p hp ↦ (hadj u p.1 p.2).mp hp)
        hinv.ext hinv.closed0
        (fun w hw ↦ hinv.q_colored w (List.mem_cons_of_mem _ hw))
        (fun w c hcw hwrest v d hrel hnot ↦ by
          by_cases hwu : w = u
          · exact False.elim (hnot hwu ((hadj u v d).mpr (hwu ▸ hrel)))
          · exact hinv.done_consist w c hcw (fun hm ↦ by
              rw [List.mem_cons] at hm
              exact hm.elim hwu hwrest) v d hrel)
        hinv.reach
      obtain ⟨_, hpot_scan⟩ := scanAdjM_pot_time adj cu col hsz rest (adjAt adj u)
      rw [exploreCompM]
      dsimp only
      split
      · rename_i hres
        rw [hcu_get] at hres
        dsimp only
        exact ⟨(fun _ h ↦ by cases h), fun _ ↦ hscan.2 hres⟩
      · rename_i col₁ q₁ hres
        rw [hcu_get] at hres
        dsimp only
        obtain ⟨hsz₁, hpot₁⟩ := hpot_scan col₁ q₁ hres
        have hdec : tcPot adj col₁ q₁ < tcPot adj col (u :: rest) := by
          unfold tcPot vCost at hpot₁ ⊢
          simp only [List.map_cons, List.sum_cons]
          omega
        have hinv₁ : CompInv es col₀ col₁ r q₁ := hscan.1 col₁ q₁ hres
        have hmono₁ : ∀ (w : Fin n) (c : Bool), colAt col w = some c → colAt col₁ w = some c :=
          scanAdjM_mono adj cu col hsz rest (adjAt adj u) col₁ q₁ hres
        have hq₁0 : ∀ w ∈ q₁, colAt col₀ w = none := by
          have hgen : ∀ (colA : Array (Option Bool)) (qA : List (Fin n))
              (nbrs : List (Fin n × Bool)) (colB : Array (Option Bool)) (qB : List (Fin n)),
              colA.size = n →
              (∀ (w : Fin n) (c : Bool), colAt col₀ w = some c → colAt colA w = some c) →
              (∀ w ∈ qA, colAt col₀ w = none) →
              (scanAdjM adj cu colA qA nbrs).ret = some (colB, qB) →
              ∀ w ∈ qB, colAt col₀ w = none := by
            intro colA qA nbrs
            induction nbrs generalizing colA qA with
            | nil =>
              intro colB qB _ _ hqA hret w hw
              simp only [scanAdjM, Option.some.injEq, Prod.mk.injEq,
                Cslib.Algorithms.Lean.TimeM.ret_pure] at hret
              rcases hret with ⟨rfl, rfl⟩
              exact hqA w hw
            | cons p' rest' ih' =>
              rcases p' with ⟨v', d'⟩
              intro colB qB hszA hextA hqA hret w hw
              rw [scanAdjM] at hret
              simp only [Cslib.Algorithms.Lean.TimeM.ret_bind] at hret
              cases hv' : colAt colA v' with
              | none =>
                rw [hv'] at hret
                obtain ⟨hszA', hgetA', _⟩ := col_set_some_spec adj colA hszA v' hv' (xor cu d')
                refine ih' (colA.set! v'.1 (some (xor cu d'))) (v' :: qA) colB qB hszA'
                  (fun x cx hx0 ↦ by
                    have hxA := hextA x cx hx0
                    have hne : x ≠ v' := by intro h; subst h; rw [hxA] at hv'; cases hv'
                    rw [hgetA' x]; simp [hne, hxA])
                  (fun x hx ↦ by
                    rw [List.mem_cons] at hx
                    rcases hx with rfl | hx
                    · cases hx0 : colAt col₀ x with
                      | none => rfl
                      | some cx => have := hextA x cx hx0; rw [this] at hv'; cases hv'
                    · exact hqA x hx) hret w hw
              | some cv' =>
                rw [hv'] at hret
                dsimp only at hret
                split_ifs at hret with hbeq
                · exact ih' colA qA colB qB hszA hextA hqA hret w hw
                · simp at hret
          exact hgen col rest (adjAt adj u) col₁ q₁ hsz hinv.ext
            (fun w hw ↦ hq0 w (List.mem_cons_of_mem _ hw)) hres
        obtain ⟨hrec_s, hrec_n⟩ := exploreCompM_spec hadj hsz₁ hq₁0 hinv₁
        refine ⟨fun col' hret' ↦ ?_, hrec_n⟩
        obtain ⟨hi', hm'⟩ := hrec_s col' hret'
        exact ⟨hi', fun w c hcw ↦ hm' w c (hmono₁ w c hcw)⟩
termination_by tcPot adj col q

/-- Outer-loop invariant for `solveTwoColorLoopM`: all vertices `< i` are colored, colored
vertices are closed under edges, and all colored edges are consistent. -/
private theorem solveTwoColorLoopM_spec {n : ℕ} {es : List (SignedEdge n)}
    {adj : Array (List (Fin n × Bool))}
    (hadj : ∀ u v d, (v, d) ∈ adjAt adj u ↔ AdjRel es u v d)
    (i : ℕ) (col : Array (Option Bool)) (hsz : col.size = n)
    (hcov : ∀ u : Fin n, u.1 < i → (colAt col u).isSome)
    (hcons : ∀ (u : Fin n) (c : Bool), colAt col u = some c →
      ∀ (v : Fin n) (d : Bool), AdjRel es u v d → colAt col v = some (xor c d)) :
    (solveTwoColorLoopM adj i col hsz).ret.isSome = true ↔ SignedGraphSatisfiable n es := by
  rw [solveTwoColorLoopM]
  split_ifs with hi
  · dsimp only
    set u : Fin n := ⟨i, hi⟩
    cases hcu : colAt col u with
    | some cu =>
      dsimp only
      refine solveTwoColorLoopM_spec hadj (i + 1) col hsz (fun w hw ↦ ?_) hcons
      by_cases hwi : w.1 < i
      · exact hcov w hwi
      · have hwu : w = u := Fin.ext (by dsimp [u]; omega)
        rw [hwu, hcu]; rfl
    | none =>
      dsimp only
      set col₁ := col.set! u.1 (some false)
      obtain ⟨hsz₁, hget₁, _⟩ := col_set_some_spec adj col hsz u hcu false
      change ∀ w : Fin n, colAt col₁ w = if w = u then some false else colAt col w at hget₁
      have hclosed0 : ∀ (a b : Fin n) (d : Bool),
          (colAt col a).isSome → AdjRel es a b d → (colAt col b).isSome := by
        intro a b d ha hrel
        cases hca : colAt col a with
        | none => rw [hca] at ha; simp at ha
        | some ca => rw [hcons a ca hca b d hrel]; rfl
      have hinv₁ : CompInv es col col₁ u [u] := by
        refine ⟨fun w c hcw ↦ ?_, hclosed0, fun w hw ↦ ?_, fun w c hcw hwq v d hrel ↦ ?_,
          fun w c hw0 hcw ↦ ?_⟩
        · have hne : w ≠ u := by intro h; subst h; rw [hcw] at hcu; cases hcu
          rw [hget₁ w]; simp [hne, hcw]
        · rw [List.mem_singleton] at hw; subst hw; rw [hget₁ u]; simp
        · have hne : w ≠ u := fun h ↦ hwq (h ▸ List.mem_singleton.mpr rfl)
          rw [hget₁ w] at hcw
          simp only [hne, ↓reduceIte] at hcw
          have hcv := hcons w c hcw v d hrel
          have hvne : v ≠ u := by intro h; subst h; rw [hcv] at hcu; cases hcu
          rw [hget₁ v]; simp [hvne, hcv]
        · rw [hget₁ w] at hcw
          by_cases hwu : w = u
          · subst hwu
            simp only [↓reduceIte, Option.some.injEq] at hcw
            subst hcw
            exact SignedReach.refl
          · simp only [hwu, ↓reduceIte, hw0] at hcw; cases hcw
      have hq0 : ∀ w ∈ [u], colAt col w = none := fun w hw ↦ by
        rw [List.mem_singleton] at hw; subst hw; exact hcu
      obtain ⟨hexp_s, hexp_n⟩ := exploreCompM_spec hadj hsz₁ hq0 hinv₁
      obtain ⟨_, hexp_sz⟩ := exploreCompM_time_pot adj col₁ hsz₁ [u]
      cases hres : (exploreCompM adj col₁ hsz₁ [u]).ret with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        exact hexp_n hres
      | some col₂ =>
        have hsz₂ : col₂.size = n := (hexp_sz col₂ hres).1
        obtain ⟨hinv₂, hmono₂⟩ := hexp_s col₂ hres
        simp only [hsz₂, ↓reduceDIte]
        refine solveTwoColorLoopM_spec hadj (i + 1) col₂ hsz₂ (fun w hw ↦ ?_)
          (fun w c hcw v d hrel ↦ hinv₂.done_consist w c hcw List.not_mem_nil v d hrel)
        by_cases hwi : w.1 < i
        · have hsome := hcov w hwi
          cases hcw : colAt col w with
          | none => rw [hcw] at hsome; simp at hsome
          | some cw => rw [hinv₂.ext w cw hcw]; rfl
        · have hwu : w = u := Fin.ext (by dsimp [u]; omega)
          rw [hwu, hmono₂ u false (by rw [hget₁ u]; simp)]; rfl
  · simp only [Option.isSome_some, true_iff, Cslib.Algorithms.Lean.TimeM.ret_pure]
    refine ⟨fun u ↦ (colAt col u).getD false, fun e he ↦ ?_⟩
    dsimp only
    have hu_some := hcov e.u (by omega)
    cases hcu : colAt col e.u with
    | none => rw [hcu] at hu_some; simp at hu_some
    | some cu =>
      have hcv := hcons e.u cu hcu e.v e.diff ⟨e, he, Or.inl ⟨rfl, rfl, rfl⟩⟩
      rw [hcv]
      cases cu <;> cases e.diff <;> rfl
termination_by n - i

/-- **Exact Correctness of `solveTwoColoringM`**: returns `true` if and only if the signed
2-coloring graph `(n, es)` is satisfiable. -/
theorem solveTwoColoringM_ret_iff (n : ℕ) (es : List (SignedEdge n)) :
    (solveTwoColoringM n es).ret = true ↔ SignedGraphSatisfiable n es := by
  unfold solveTwoColoringM
  simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.ret_pure]
  obtain ⟨_, hadj, _, _⟩ := buildAdjM_spec n es
  refine solveTwoColorLoopM_spec hadj 0 (Array.replicate n none) Array.size_replicate
    (fun u hu ↦ by omega) (fun u c hcu ↦ ?_)
  exfalso
  unfold colAt at hcu
  simp [u.isLt] at hcu

end Papers.arxiv_2502_16621
